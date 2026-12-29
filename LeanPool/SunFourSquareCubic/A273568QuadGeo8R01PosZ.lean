/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R01Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R01.PosZ
/-- Packed bitset 0 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask0 : Nat := sunMask% [
  "82af5g13/22af7f6aaf7f03afffffffff17ff5ff2bf5f06afff46ff5ff6ef5ffffffff6ff5ff3ef5f46ff5",
  "fffffff96af5ffeafdf46ef5ff2af7f0fff5f33bf7f32af5ff33f114a3ff1ffffff222f32622ffe13bfff6",
  "22f36fffffff22f100a2f10f6ff5fff6f54ffffff66ff54f36f10cefffcg13/22f10122f10f66f541f6f10",
  "222f3312ff1f822f10ceeffcffffff33ff3f622f3e476fff222f3237ff91f22f3202ef3046ff56g12/66ff",
  "54036f31c6ef54ffffffa62f3ff2ff12222f72f32f50ffffff222f33962f1ff2ef10626ff0ffffff226ff2",
  "6a6ffe236fff2a6f3afffffff37f116aff11fffffff77f55fffffff6ff54abef98666f76ffffffa6ef14f2",
  "6f943f6f1ff36ff22f7f10337f333f6f1faa2f10fa2ff2ffffff2a2ff2eaafbe0b2fff6e6f761fff11faaf",
  "9f8aaf126eff56feefdcg12/4b6f104effd4ffffff8e2f14fe6f54caaf98fa3f588f6f502a3f335e7fff93",
  "3f31f73fffffffff333f33733f7f337fff333f379fffdbfb3f51f33ff157ff5ff77f75ffffff77ff551f7f",
  "11f77f55ffffff973f15f33f11173f11ffffff1f7f11333f33133f1f82af98f22ff8ffffff222ffa722ffe",
  "032fff667fff57ffdff2af9c062f99fffffffe6fdcffffff66ffdcf3fff84e6fdcffffff862ffcf22f9826",
  "2fbaf22fd80f6f9f333fbbffffff8f2ff4432ffcg12/632f3e032fff232f3657ff5fffff15032f14ffffff",
  "f76f54ffffff67ff548feffcg12/872f1cff6f14533f15f32fdc0fff14ffffff932f1f872ff0422ff0ffff",
  "ff222ff2ffffff032fff666ff6f7fff1f22ff0133ff147fffefe6ffcffffff66fff4037ff046fff6ffffff",
  "8eaff4f32ff0022ff0fffff00f6ff0222ff312ffffd77ff5533ff1ffffffaabfbaffffff0f3fff227f3217",
  "ff11f2fff08abf9857ff57f67f56ffffff66fff48fff984e7f54g13/23f10133f11f33fd00f7f346f7f771",
  "23f9f822f52422ff0g18/032fff362f7217ff51ffefdc023f5046ff56f77ff5ffffff66ff7fffffff466f7",
  "4ffffff862f54f2ff50233f50ff2f502f6f5022ff73322f5f9b7f11fb3ff3ffffffbb7f3bfb3fff9b3ffff",
  "b3ff39fff11fffffffb3f33dfff57ff7f57g10/759b7f11dfffddffffff9f3f1dfb3f11bb3f33fb3fd19ff",
  "f11bb3f339f7f1f822f905b3ff1g12/622fbe032fff222f3a17ff11f33ff0022ff046ff5ff66f54ffffff6",
  "6ff543f7f33466ff6ffffff862f14fe2f10022f10f22f506f7f7f222f33f77f5f9fbfb9cafff8ffffffefa",
  "fbaeaaffe8bffffaaffbadfff99faef988aafd8ceffdefffffdfffffffeffdcffffffcefffcffffffceaf9",
  "cffffff9aaf98faafd88fff98bbbfbb9faf9f9bbff8cg11/bbbfbaefffbecfffffabbfbebffffbfbbfd88b",
  "bf98cfffdfffffdcffffffefffdc8fff98cfffdcffffff8ffffcfbbf98fffffffbbfd8afffbffbbfbbbbbf",
  "ff922f11522ff1ffffffb33f33726f3f576fff322f3317ff11f6ff11ffffff56ff57f66f55ffffff7fff55",
  "136f13deeffdffffff963f15f22ff1fffffff32f5f3f6f11b22f33f77f5fba2ffa532ff8ffffff326ffa73",
  "3ffff32fff766ffe17ffdffa2fd8126fdffffffff66fdcg12/9fefdc56efdcffffff962ffcf22fd8322fd8",
  "f22fd81f6fdcbaaffb577fdfa22ff3g19/aafbef72fff2f2f3217ff11faaf98223f3266fff6f7ff54fffff",
  "f66ff5f036f91466f54fffffff73f15f6af11023f51f22f5f8f6f10222ff3122f1f8eefd8faeffaffffffa",
  "aeffafffffffbffffabfffa9fffdffaefd8ffffffdfffdffeffdcffffffeefffe8bffd8deefdcg13/aefd8",
  "caeffffeefdcafeffafaeffb9affdf823f12467ff6ffffff223f32ffffff033fff663f3217ff11f27f1102",
  "3f1046ff5fffffdcffffff66ffd4137f1f467f55ffffffaebf9cf23f30023f12f33f502f7f1aa23ff3f63f",
  "1f8f2f50f26ff0fffffff2ff72f22f7ec7efffa2ff7297ff11f22f1fc22f11cfff56f66f54ffffffe6ff54",
  "b36f10c66fd4ffffff8fafdcf2af3a822f14f22f728f6f14aaafbb9eaf9ffffffffbbff9ffffffabafbfef",
  "afbeabafffabbfbabffffdfbff98abaf9aeffffeffefdfffffffeffffebbff99efefdcffffffffaf9cfbaf",
  "f8abafb8fbafd8afef98abaffbbbaf9f933f11dbbff9ffffffff3f73733f3f333fff337f3b17ff51ff3f33",
  "f37f1357ff57f77f55g10/5f1f7f1157fff5ffffff973f1ff33f11133ff9ffffff9fff13f37f33137f1fff",
  "ffff5f2ff0fffffff22f72722f3e133fff3f7fb317ff31f26f35122f1057ff56f66f56fffffff6ff749bef",
  "985e7f54ffffff973f15f62f10f26f10f22f501f6f10b22f33322f3fffffffff3ff4ffffffff7fbaff3fbf",
  "ff3fffff3fb2ffff99ff3f90ff3ff1fffff6ff7fd4g10/d4ff7f91ff7ff4g10/94ff3f90ffff91ff3fd0g1",
  "0/b7ffffdf826f10422ff4fffffff23f326a2f3e03bfff222fb2ffffffffaf98022f1047ff57ff6f54g12/",
  "036f11c66f54ffffff862f54feefdc222f32ff2fdf1f7f51ffffff922f1ffffffff22ff0ffffffe22ff2ea",
  "bffeaf2fffef6ff2f7fff1f22ff08f2ff0c6fff6f66ff4fffffff7ffff836fffceeffcg13/aaff8822ff0f",
  "23ff29f7ff3b22fff9f2ffff32f1f422g21/07affff22f3f17ff1fffffff0f2f1ffefffff66fdg13/036f1",
  "f4e6f5fffffff866f1ff2af1f2faf3ff22f5f0fef1f222f3f122f1f8aaf984e6ff4ffffff7a2f32eaafbe0",
  "f2fff2a6f321fff9fff6f741b3f114eff5efe6f54ffffff6eff549bff994e6f7cffffffce2f34faaf304ef",
  "f56ff2f500f6f7f3b7f33fa2f1f9f3f917f3ff3ffffff333fbfffbfbff33fff333fb3fffffff33f91133fb",
  "1fffffff77fd5ffffff7fffd59bff99577fd5g13/bbffb137f91f33ff71f7f91777ff7f33fdf"]

/-- Packed bitset 1 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask1 : Nat := sunMask% [
  "82af5g13/22af7f62af7f03afffffffff17ff5ff2af5f02afff46ff5ff6ef5ffffffff6ff5ff3ef5f46ef5",
  "fffffff86af5ffaafdf46ef5ff2af5f0fef5f33bf7f12af5ff33f11422ff0ffffff222f32622ffe133fff2",
  "22f32fffffff22f10022f10f6ff5fff6f54ffffff66ff54f36f10ceefdcg13/22f10022f10f66f540f6f10",
  "222f3312ff1f822f10ceeffcffffff33ff3f622f3e476fff222f3217ff11f22f32022f1046ff56g12/66ff",
  "54036f10466f54ffffffa62f3ff2ff10222f32f22f50ffffff222f33122f1ff26f10626ff0ffffff226ff2",
  "626ffe236fff226f32fffffff37f1122ff10fffffff77f55fffffff6ff54abef98666f76ffffffa66f14f2",
  "6f102f6f1ff26ff02f6f10337f333f6f1f8a2f10fa2ff0ffffff2a2ff2eaafbe0b2fff6e6f761fff11faaf",
  "9f0a2f104eff56feefdcg12/0b6f104eff54ffffff8e2f14fe6f548aaf98fa2f500f6f102a2f335e6fff93",
  "3f11f33fffffffff333f33733f3f133fff333f339fff99f33f11f33ff157ff57f77f55ffffff77ff55137f",
  "11f77f55ffffff973f15f33f11133f11ffffff1f7f11333f33133f1f822f98f22ff8ffffff222fba622fbe",
  "032fff666ffe57ffddf22f98022f98fffffff66fdcffffff66ffdcf3fff8466fdcffffff862ffcf22f9822",
  "2fbaf22fd80f6f9f333fbbffffff8f2ff4432ff4g12/632f3e032fff232f3657ff5fff3f15032f14ffffff",
  "f76f54ffffff67ff548beffcg12/872f14ff2f14133f15f32f540fff14ffffff132f1f822ff0422ff0ffff",
  "ff222ff2ffffff032fff666ff6f7fff1f22ff0133ff146fff6f66ff4ffffff66fff4036ff046fff4ffffff",
  "862ff4f22ff0022ff0fffff00f6ff0222ff312ffffd77ff5533ff1ffffffaabfbaffffff0f3fff223f3217",
  "ff11f2fff08abf9857ff57f67f54ffffff66fff48bff98467f54g13/23f10133f11f23f500f7f106f7f771",
  "23f1f822f50422ff0g18/032fff222f7217ff51feefdc022f5046ff56f77ff5ffffff66ff5fffffff466f5",
  "4ffffff862f54f2ff50022f50ff2f500f6f5022ff73122f5f9b3f11fb3ff3ffffffbb3f33fb3fff9b3fffb",
  "b3ff39fff11ffffffbb3f33dfff57ff7f55g10/559b7f11dfffddffffff9f3f15fb3f11bb3f33fb3f519f7",
  "f11bb3f339b3f1f822f10533ff1g12/622f3e032fff222f3217ff11f22ff0022ff046ff5ff66f54ffffff6",
  "6ff543f7f33466ff4ffffff862f14f22f10022f10f22f502f6f3f222f33f77f5f9bbf99cafff8ffffffafa",
  "fbaeaafbe8bffffaaffba9fff99faaf988aaf98ceffdeffffddffffffeeffdcffffffceefdcffffff8eaf9",
  "cffffff8aaf98faafd88fef98bbbfbb9faf9f8bbff8cg11/abbfbaebbfbecfffffabbfbabfffbbfbbf988b",
  "bf98cfffdeffffdcffffffefffdc8bff98cfffdcffffff8fbffcfbbf98fffffffbbfd8afffbffbbfbbbbbf",
  "bf922f11522ff1ffffff333f33722f3f576fff322f3317ff11f2ff11ffffff56ff57f66f55ffffff7fff55",
  "136f11deefddffffff962f15f22ff1fffffff22f5f1f6f11322f33f77f5fb22ffa522ff8ffffff322ffa73",
  "3ffff32fff766ffe17ffdff22fd8122fdffffffff66fdcg12/9befd8566fdcffffff962fdcf22fd8122fd8",
  "f22fd81f6fd8baaffb577fdfa22ff2g18/eaafbef32fff2f2f3217ff11faaf98222f3266ff76f6ff54ffff",
  "ff66ff5f036f10466f54fffffff73f15f22f10022f10f22f5f0f6f10222ff3122f1f8aefd8eaeffaffffff",
  "aaeffafffffffbefffaaeffa9fffdffaefd8ffffffdfffdffeefdcffffffeefffe8befd8ceefdcg13/aefd",
  "88aefdffeefdcafeffafaeffb9aefdf823f10467ff4ffffff223f32ffffff033fff223f3217ff11f23f100",
  "23f1046ff5ffeffdcffffff66ff54037f1f467f54ffffff8ebf9cf23f10023f10f23f500f7f10223ff3f23",
  "f1f8f2f10f22ff0fffffff2ff32e22f3ec76fffa2ff3297ff11f22f1f822f10cfff56f66f54ffffffe6ff5",
  "4836f10c66f54ffffff8eaf9cf22f32822f10f22f728f6f10aaafbb9aaf9ffffffffbbff9ffffffabafbfe",
  "bafbeabafffabafbabffff9fbff98abaf98efffdeffefdfffffffeffffebbff99efefdcffffffffaf9cfba",
  "ff8abaf98fbafd8afef98abafbbbbaf9f933f11dbbff9ffffffff3f33733f3f133fff333f3317ff11ff3f3",
  "3f33f1157ff57f77f55ffffff77ff5f1f7f11577ff5ffffff973f1ff33f11133ff1ffffff1f7f11f33f331",
  "33f1fffffff5f2ff0fffffff22f32722f3e132fff3f2f3217ff11f22f10122f1056ff56f66f54ffffff76f",
  "f549bef98566f54ffffff973f15f22f10f22f10f22f501f6f10322f33322f3fffffffff3ff0ffffffff3fb",
  "2ff3fbeff3fffff3fb2ffff91ff3f90ff3ff0ffffd6ff7fd4g10/d4ff7f91ff7fd4g10/94ff3f90ffff91f",
  "f3fd0g10/b3ff7fdf822f10422ff0fffffff22f32622f3e032fff222f32ffffffffaf98022f1046ff56ff6",
  "f54g12/036f10466f54ffffff862f14feefdc222f32ff2f5f1f7f11ffffff122f1ffffffff22ff0ffffffa",
  "22ff2eaaffe8f2fffaf2ff2f7fff1f22ff08f2ff0c6fff6f66ff4fffffff7ffff836fffceeffcg13/aaff8",
  "822ff0f22ff09f7ff1a22fff9f2ffff22f1f422g21/032ffff22f3f17ff1fffffff0f2f1ff6fffff66f5g1",
  "3/036f1f466f5fffffff862f1ff22f1f2f2f3ff22f5f0f6f1f222f3f122f1f8aaf984e6ff4ffffff2a2f32",
  "eaafbe0b2fff2a2f321fff1ffe6f541b3f114eff56fe6f54ffffff6eff549bff994e6f54ffffff8e2f14fa",
  "2f104eff54ff2f500f6f1f3b3f33fa2f1f9f3f917f3ff3ffffff333fbffbbfbff33fff333fb3fffffff33f",
  "91133f91fffffff77fd5ffffff77ffd59bff99577fd5g13/bbff9133f91f33ff31f7f91777ff7f33f9f"]

/-- Packed bitset 2 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask2 : Nat := sunMask% [
  "g290/7g22/77g28/efffffeg23/7eg16/67g28/e6g15/eg19/7g75/efeg11/efffffffff7f7fff7f7g27/6",
  "f7fffeg29/bg29/efeg15/eg13/efffffffffef6fff7f7g11/3g23/7g33/7g55/bg15/7g13/bfffffbg10/",
  "efffff77g40/eg47/ebg17/7g17/bg45/7g29/efeg17/6g21/6g25/bg11/3g64/7g42/7fffff7g10/77g51",
  "/befffff7fffffeg10/6g35/bfbfffffffff3fffff6f7g10/77fffffbg46/efffff7g16/eg35/bfbffffff",
  "fffafffffa7g28/bg65/bg29/bfbg15/bg35/7eg29/eg28/3g29/beg10/6g19/bg111/bg17/bg17/eg11/b",
  "fffffeg53/eg23/eg65/7g53/7fffff7g61/bg15/bg113/bg71/7g17/eg35/bg17/6g19/eg58/eg60/eg33",
  "/3f3g33/bg23/7ffffff7g28/bfbg11/7fffb77g35/eg40/eg16/bg19/eg11/efffffffffbfeg23/bfffff",
  "ffffag59/eg35/bg17/afeg33/7f7g28/7ffff7g23/bg18/77fffffffffbg11/bg71/3fffff7g23/bg41/7",
  "g162/7ffffffeg10/e3ffffe6g58/7eg16/77g10/eag47/bffffeg28/bffffff6g22/b7g40/bfffffb7g12",
  "/3g81/2g17/ef7fffffffffbfag15/efeg33/eeg35/efffffeg10/eg24/e6g10/eg12/eg23/bfffffffffb",
  "g59/7fffffbg29/bg11/bfffff777fffffffff"]

/-- Packed bitset 3 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask3 : Nat := sunMask% [
  "g313/7g35/eg41/6g29/eg16/eg95/eg29/7g29/6fffffeg59/eg47/7g174/efffff7g89/eg515/eg22/eg",
  "35/bg11/bfffffag29/bg95/bg54/eg29/eg58/bg143/bg47/bfffffeg77/eg65/7g53/7fffff7g77/bg11",
  "3/bg143/7g173/3g59/7ffffff7g28/bg17/b7g136/bg35/ag59/eg35/bg17/eg35/7g30/7ffff7g42/7g1",
  "0/bg11/bg71/7fffff7g312/7g83/eg202/6g29/bg17/eg35/eg53/eg209/"]

/-- Packed bitset 4 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask4 : Nat := sunMask% [
  "g313/7g77/6g29/eeg15/eg95/eg29/7g29/6fffffeg59/efeg29/eg15/7g13/bg129/7g13/bg16/efffff",
  "7g89/ebg81/7g109/bg184/7g54/bg105/eg35/bfbfffffffffbfffffag29/bg95/bfbg15/bg36/eg88/bg",
  "191/bfffffeg53/eg23/eg65/7g53/7fffff7g61/bg15/bg113/bg143/7g19/eg305/eg77/eg11/effffff",
  "fffbg35/eg59/eg35/bg17/efeg33/7g35/7g42/7g94/7fffff7g235/eg10/ebffffeeg58/7eg28/eag47/",
  "bffffeg59/7g40/bffffff7g94/6g29/bfag17/eg33/eg36/eg16/eg36/eg160/77g10/"]

/-- Packed bitset 5 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask5 : Nat := sunMask% [
  "g313/7g35/eg23/7g17/6g46/eg95/eg59/6g35/bg29/eg47/7g71/7g102/eg95/eg154/7g102/7g59/7g1",
  "43/7g59/7g16/eg35/bg11/bfffffa7g28/bg95/bg53/7eg29/eg28/7g29/bg11/7g131/bg35/eg11/bfff",
  "ffeg77/eg317/bg71/7g71/7g173/3g66/7g28/bg17/b7g136/bg35/ag59/eg35/bg17/ag35/7g35/7g42/",
  "7g10/bg11/bg71/bfffff7g65/7g162/7g83/7g17/7g65/eg35/6g166/6g29/bg17/eg299/"]

/-- Packed bitset 6 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask6 : Nat := sunMask% [
  "g290/7g22/77g76/67g45/eg95/efeg11/eg45/6f7fffeg29/bg29/efeg39/ef6fff7f7g11/3g23/7g119/",
  "bfffffbg10/effffff7g88/ebg17/7g17/bg45/7g49/eg21/7g25/bg11/3g107/7fffff7g70/7g54/bg28/",
  "77g58/7g16/eg35/bfbfffffffffafffffa7g28/bg95/bfbg51/7eg88/bg11/6g19/bg111/bg17/bg29/bf",
  "ffffeg77/eg65/7g53/7g67/bg129/bg71/7g71/7g19/eg119/eg185/eg77/eg11/efffffffffbg25/bfff",
  "ffffffeg59/eg35/bg17/afeg33/7f7g33/7g42/77g21/bg71/3fffff7g65/7g162/7ffffffeg10/ebffff",
  "eeg58/7eg16/7g11/eag47/bffffeg35/6g23/7g47/7g94/6g17/ef7fffffffffbfag51/eg53/eg73/bg13",
  "5/"]

/-- Packed bitset 7 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask7 : Nat := sunMask% [
  "g289/77ff5g13/bfffff22fffff6ffffaag10/afffbffeff3g23/7ffffffffeg10/6bg28/e6ff3f7ffffff",
  "fff5effffdg14/7fffefffffef7g44/7effffdfe7ff7ffffffe6fff7g18/ef7ff5777g11/3ff3g12/2f2ff",
  "3ffafffefafffef6g17/eff3g24/effffb6ffff7ffffffag13/afffffffffaf6ff37f7ff37fffffff3ff3g",
  "20/3fff3g22/3g35/bg24/bg17/3ffff3fffffff3bffffffffdfffffffa7ffbf23fffff3ffff67g10/6fff",
  "ffffffbg31/eg11/63ffdfffffffebg17/7ffbg11/5ffeg21/7ffffffb2g14/77f7g45/bfaffdg18/bffff",
  "5g18/effffdffffffef2ff3g13/7g21/bg24/ebfff9effff7g30/ef6ff5e66ff3feg34/2f3ffffeg11/2ff",
  "f3ffffff77fff7g18/affffbfe7g21/bbbfffffffffbfffff6f7ff7fafffff77ff7g31/73g15/bffffbg31",
  "/7fff7fffffff7fff5ffffffbbbfffffffffbffff3b7fff7b3fffffbg16/bbfffbffbfffffbffffbbg20/b",
  "g24/bffff9fffffdffffffbffffdffffffbbbg15/bffffbbg10/dfffffdg13/6ffff3ffffffag11/bfffff",
  "ffff766g16/eg11/66fff7ffffffaffff5ffffffbag10/efffff3ffffbffffffffbff9g12/efeffffaafff",
  "afffffaag15/bffeffbg30/eefffdfffffffeaffdffffffbag10/bffffdbffffbbg23/bbg10/efffffabbg",
  "10/bfffbbffffbg18/efffffaffffdeg11/ag34/bbbg34/7g29/7ffff7g12/7ffff7bffff3g17/7g23/3bf",
  "fff3ffffffffbffbfffffdffffffff6ffbff7fffff3fffff6g10/effffbf6g34/eeffdffffffbe3ffdg20/",
  "6ffdbfeffbg42/ag12/afffbfffff3feg28/6efffdg11/7ffffffbbg15/72efff33afffffffffdffeg10/e",
  "eg15/eg12/eg41/efffdg30/efefffffeffffeg156/eg17/afffffffffb6g11/6fffffffff7g24/bffff3f",
  "eg10/bfag21/bffff7ffffffbg16/dffffffefeg11/eg16/bffffffeffbeg17/eg13/effdffffffffaffdf",
  "fffffbbag14/defeffbbbg15/dg13/3bfffffbg26/7g24/3ffff377fff5g19/bg22/3bg15/dg18/3g22/73",
  "ffff37g22/7bffffb7ffffdffffffbffff5g23/5ffffff3g28/bff3fffff7fffff7g17/7ff3fffff7g17/7",
  "ffffffff7ff7g11/7g37/7fff1ffeffdfffffffabff3faafffffffffa2g15/bfffffff7fff7g18/23eff1e",
  "eeffdffffffe7fff5ffffffbaag21/beg12/effdffffffefaffbfabfffafafffefeg15/bfeffbeeg22/abe",
  "fffeeeg33/bffffbbeefffbg11/eg23/3ffffff36g15/bf6g27/27ffff7g11/a77fffffffffbfag15/776f",
  "fff3fffffffffdeffffdffffff7a3ffffabfff2fffffbf7g15/3f7ffbeeg16/efffffbbfff96e7g22/eg10",
  "/efffff3f7ffbfafffffffffdg31/7g15/7g29/7fffffdfffffdg37/7fff7f7ffff"]

/-- Packed bitset 8 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask8 : Nat := sunMask% [
  "g290/7g22/66g65/eg10/6g29/e6g35/7g65/7g41/7g35/eg89/ag11/6fffff7g155/bg16/efffff6g89/e",
  "bg17/7g17/eg95/eg59/bg107/7fffff7g41/3g28/7g30/7g23/bg22/eg120/bg59/bg83/bg52/eg89/eg4",
  "62/bg29/bg59/eg203/eg10/eg108/eg10/eg174/eg77/eg71/eg59/eg41/eg41/bg407/eg10/ebffffeeg",
  "34/7g23/7efffffeg22/eag22/eg24/bffffeffffffbg100/eg95/7g17/7g30/effff7g65/eg30/7g22/eg",
  "23/eg137/7fffff7ffff"]

/-- Packed bitset 9 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask9 : Nat := sunMask% [
  "g307/bg29/bg89/7g437/bg17/efffff2g23/6g53/6g269/bg107/ag11/7g29/eg47/eg143/bg197/bg119",
  "/eg77/eg419/eg215/eg119/eg239/eg101/bg89/bg29/bg113/bg311/afffffag65/eg299/7g323/7ffff"]

/-- Packed bitset 10 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask10 : Nat := sunMask% [
  "g289/77g100/6g46/eg23/eg71/eg59/2f3fffffefffeg53/eg17/eg13/efffffffffaf6fff7f7g11/3g23",
  "/7fffbg115/bg16/e7ffffe7g88/ebg17/7g17/eg45/7g49/eg59/3g107/7fffff7g70/7g52/bfbfffffff",
  "ffbg18/77g111/bfbfffffffffbfffffb7g28/bg13/bg81/bfbg15/bg36/effffbg71/eg11/bg11/efffff",
  "bg13/bg27/bg83/bg17/bg29/bg11/eg47/eg23/eg119/7g53/bg13/bg29/bg70/eg28/bg125/bg17/2g19",
  "/eg10/eg108/eg185/eg77/eg21/bg35/eg13/eg45/eg35/bg17/efeg41/bg51/7g89/bg23/3fffff7g228",
  "/7ffffffeg10/ebffffeeg58/7eg16/7g11/eag45/efbffffeffffafbg21/bfffffeeg22/eg41/bfffffbg",
  "41/bg23/bg29/6g17/ef7fffffffffbfag33/eg53/eg17/eg198/7g10/"]

/-- Packed bitset 11 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask11 : Nat := sunMask% [
  "g289/7g17/bfffffbg11/bg21/bg43/7g143/eg27/dg35/7g125/bg139/bfffffffffdfffffffafffbfag7",
  "7/efffdfffffffeg135/dg23/dg35/3g13/7g21/bg145/7g77/efffff7g35/7g65/7g35/3fffffbg21/bg1",
  "3/bg21/bg47/dg73/eg23/eg45/7fffffffeg53/eg11/eg65/efffdfffffffeg15/dg239/7g23/7g23/bg2",
  "15/bfeg45/7g31/ag23/eg119/eg351/bg47/dg23/dg37/3g129/dg71/7g23/7g23/dg71/bg85/7fffbfff",
  "ffdfffffffafff3fag11/ag27/7g19/7g17/7fff5fffffffeg39/dg11/bg275/dg47/bg167/7g55/7ffff"]

/-- Packed bitset 12 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask12 : Nat := sunMask% [
  "f7g16/2fffff6eg16/37g10/2fffff7g18/efffff7g17/6g11/7g10/bfffff37g16/7g11/2effff77g10/e",
  "g17/3ffffffeg17/efffff7g40/3g18/eg23/7g11/eg17/efffffeg17/eg23/6g41/effffeg18/eg10/eeg",
  "16/eeg23/eg22/eg11/bg11/afffffbg29/6g23/bg11/afffff7g23/eg41/efffff3g12/7fffff7g10/bff",
  "ffff7g11/7ffffbg12/7ffff7g23/7g18/7g10/37g47/eg17/6ffff77g10/ag23/eefffff7g28/36g10/3f",
  "ffffbg35/6g17/7g11/6g23/7fffffeg17/eg11/7g11/2g23/77g10/7g17/77fffff7g16/77g23/7g28/7g",
  "11/7fffff7g12/7fffff7g11/eg17/7fffff7g11/efffff7g17/eg65/6fffff7g28/beffffb7g10/6effff",
  "f7g16/6eg22/eeg10/b7g10/2ffffff7g28/bg95/bg30/6ffff7g18/eg11/6ffffbg11/66g28/7g29/3g11",
  "/6fffff37g46/bg77/bg17/bg17/eg11/bfffffeg11/afffffbg59/eg23/ag23/7g29/bfffff3g17/7g17/",
  "7g47/7g143/bfffffbg12/7g40/37g11/7ffff77g22/eg29/37g10/bfffff37g11/eg16/bg23/bg35/eeg5",
  "3/eg161/7g17/6g10/affffff7g10/eeg70/ag35/ag17/afffffbg35/eg53/bg35/7g11/3fffff3g17/77g",
  "22/7g18/7g22/bffffff7g16/7g12/eg22/3g11/36ffff77g17/eg35/6g10/7g162/7g22/6g11/6g17/ag2",
  "9/67g16/e7g11/7g35/7g17/eg17/7g17/6g23/7g64/6g35/bg11/bg29/6g17/eg11/3g17/bg47/6fffffb",
  "g17/7g17/6g35/7g17/3g48/7g17/7g59/7g28/"]

/-- Packed bitset 13 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask13 : Nat := sunMask% [
  "f7g77/efffff7g17/6g58/eg150/7g35/eg17/eg23/6g46/eg47/eeg23/eg22/eg59/6g35/efffff7g23/e",
  "g41/efffff7g71/7g102/eg34/eg23/eeg35/eg82/eg71/7g102/7g59/7g17/eg59/eg65/7g59/7g16/eeg",
  "46/effffff7g155/7g52/e6g28/7g41/6g383/7g269/7g71/7g461/eg59/eg168/7g100/7g65/7g162/7g8",
  "3/7g17/7g65/eg35/6g166/6g17/eg329/"]

/-- Packed bitset 14 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask14 : Nat := sunMask% [
  "f7g23/eg53/efffff7g76/ag107/bg42/7g77/6g46/eg47/eg24/eg22/eg23/afffffbg29/6g35/ag29/eg",
  "41/efffff7g71/7g102/eg59/efffff7g29/eg82/eg29/eg41/6g102/7g59/7g59/7g17/eg65/7g52/efff",
  "fff7g16/eeg46/affffff7g28/bg150/eg58/7g41/6fffff77g142/bg17/eg11/bfffffeg77/eg119/7g19",
  "7/bg71/7g65/bfffff3g29/bg395/bg35/ag59/eg53/bg35/7g35/77g22/7g18/7g94/bfffff7g65/7g162",
  "/7g83/7g17/7g65/eg35/eg166/6g17/eg119/eg209/"]

/-- Packed bitset 15 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask15 : Nat := sunMask% [
  "f7g22/6g29/efffff7g18/efffff7g17/eg11/7g17/7g16/7g11/efffff77g53/efffff7g59/eg23/7g35/",
  "eg41/6g41/effffeg47/eeg23/eg22/eg59/6g41/7g23/eg47/7g12/7fffff7g17/7g34/7g54/7g47/eg34",
  "/eg23/eeg35/eg82/eg96/7g77/7g59/7fffff7g11/eg125/eg76/7g210/6g52/e6g454/7g293/eg60/eg7",
  "6/eeg262/eeg106/eg59/eg215/7g12/eg40/77g227/7g52/eg29/77g16/eg12/7g89/eg88/6g77/6g17/e",
  "g119/7g120/7g88/"]

/-- Packed bitset 16 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask16 : Nat := sunMask% [
  "f7g16/6fffff6g29/efffff7g18/efffff7g29/7g34/7g11/6fffff7g144/7g11/eg112/eg18/eg10/eeg1",
  "6/eg24/eg22/eg59/6g65/eg47/7g12/7fffff7g17/7g34/7g54/7g47/eg17/eg16/eg23/eeg35/eg52/6g",
  "29/eg132/7g41/7g59/7fffff7g11/eg23/7g17/7g83/7fffff7g35/7g10/effffff7g16/6eg22/eeg11/7",
  "g209/eg16/e7g77/7g358/7g17/7g269/7g71/7g89/eeg53/eg179/eg136/eg59/eg89/7g59/7g78/eg41/",
  "7g53/6g173/7g22/6g11/eg47/67g16/e7g11/7g53/eg35/eg88/6g77/6g17/eg77/6g41/eg53/7g155/"]

/-- Packed bitset 17 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask17 : Nat := sunMask% [
  "97g16/27afff6eg16/37ff5fffffff4fefff6eff5g14/efffff7ef5g21/bffff6efdffeafff5fff5ffffff",
  "f36ff5fff7ffbfffff3ffffff2f6f36ffffff9fffffffefbeg22/5g13/6fff7eff7g23/6ff6ff6fb2ff6f5",
  "65f6f7e7f6f779fff1fbf3ff9g12/37g10/7f7fffaeaffabffff9ffffffafeff8g26/6g15/a62ffffffffa",
  "f62ffaffaffag23/9eeeffaffffffeffffeeeeffeffffffafefbag12/efff99g19/efffeefefdg13/eeefd",
  "cffffbeffef9fffeffeefffdcbffffbffffdfbffffbffaff2ffffff2f2ff7efafbe7fffffff7f76bfff37f",
  "fffffffef3aeffffeg44/7f7fffafbfff3f7aef6f7e3f3f337fffffb77ffbffbg16/73f7f3ffffff7bf3fb",
  "ffffbg30/7fff777f7f7g23/b3f73fb3ffffff7f7f7f373fb3ffff7ffffff9ffaff8fffffff62ffefe2ffe",
  "ff7ffff6fffff7ffdfffffffff6fddg19/efffef7g17/66ffcffeffef62fbaf62fd8ff6fdfff3fbbffffff",
  "dffffdcfeffcg12/6fef7edfffffef6ff67fff5fffffff4f6f5g24/eg18/dfefdcff6ff6ff7fd5ffffdc6f",
  "ff7effffffdfff5fd77fffdfbff1ffffff777ff7ffffffdfbffff77ff7f7fff1g12/5g17/7ffff7777g15/",
  "dfbffdff3ff3ff3ff3fffff57f7fff773ff3f7fffff77fffffbff3g30/77ff7g13/7ffff7g44/3f73ff3ff",
  "bf77ff3efff7f7f7f77f6ffff973ffbfeeg23/bfffbeaffff7ff57ffffffcf7f5aceff5eg12/eeff7g19/8",
  "62f56ffff72f7fffaffaf52ef6f5fb7ff73b7ff7fbfffffffbfffffffffbfffbfffbfffffbfffffbffbg16",
  "/bfdfffdg23/dg13/9fbfddffbffbffbfbbffbfddffffddbfbfbb9fffdf9ffff9dffff1g18/5fffffaeff7",
  "a37ff51ffffff4ffff8g18/7ffff77fff7g13/d6ff55ffff32fffff0ffffff6fffff76ff7fffffff9fbff9",
  "fffff9ffffffffbfbfffbfff9fffffbfffffffffddffffff9fffd9g42/dfbfddffffffffbf99ffbfd9dfff",
  "ddbfbfbb9fff9g19/bfbfbeefffffdfffffffbfbfbffffbffffff8fffd8cfffdg23/dg13/affffcffbfbag",
  "10/dcffffffffbffbbfffff9f3fffdg17/7fffbf5f7fffff6fffbfff9g13/7g17/7fffffffeg15/bf3ffff",
  "feg11/2fdfff6fdfbf3fbfffffdfbfbfffffbffcffffffffeffeffffffffbfffffeffebfffdfffffff9fef",
  "dg43/dfbffcffaffeg10/dcdfefdcbfafffdfffdfbffffbg34/b23ffff1ffffff3fffba6efff6g41/7ffff",
  "b3ffffd1feffdfcfffdc3efff39eff9f9ffff9feefffffffffaeeffeg17/ag18/dg49/effafffffffeeffe",
  "fffffffefffb9eg148/bf3ff9feeffag13/6af7effffffbfff72bfff33ffffffdf7f5ddfff57g20/7f5g13",
  "/bfafdcffafbefe2fb4f62f72dfefdcffffff9fff9fffffffffbff9ffffffeg17/effffebffffdffffffaf",
  "effag18/effffeg20/affcffbffbffaff8ffffffefeffcffbffbbffffff73ffbdffffdg12/7f3f3f7f3fff",
  "ffffbb7fff51g12/5fff57g18/7f7g15/dfbfdfff3f33g12/dfffdff77f37d7ff5fffffffdfaff1fffffff",
  "62f77ffffff9f3g10/7ff39ffffffdf6f5effff7eg16/76ffffdg13/bf3f77ff3f73f66fd4f62ff4df7ffd",
  "b73f3fb7ff3g24/eff3fbfff7fffff7fbbffff9fffffffff7ff9fffffeg17/eg22/deff7ffeffff99ff3fd",
  "8g18/977ffbfebffdfffffff63ff76e7fbf9fffffe6fff7g42/67ff5g13/873f5ffffffff63fb3ffffff5f",
  "7f5dffffff9eff9ffffffffeaff8ffffffefaffeeebffebfbfffefeffeg18/eefffeg18/efeg23/affbfff",
  "ffffebfffdfffffbfffff9fffffff3fffcfeg21/1fbfffff2fff3g11/0f7g27/6f6g15/8f6fffffefffffa",
  "g11/efff7g11/dffffdcffffcg12/efbffeffffffaf7f3a3fff9fffffffff7f3b4fff7eg12/efff7eg18/e",
  "f3f7fffbf3affffdeff7f5cffffff3f7f3bffff1fdffffdffbff3ffffff37bfbfffbfbfffbffff7bfbg13/",
  "5ffffdg18/7ffff7ffffdg21/bffbf7ff99f7fff77fffff77fff7f7ffdf"]

/-- Packed bitset 18 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask18 : Nat := sunMask% [
  "97g16/27af7f6eg16/37ff5fffffff4fefff6eff5g14/efffff7ef5g21/bffff6efdffeafff5fff5ffffff",
  "f36ff5fff7ffbfffff3ffffff2f6f36ffffff9fffffffefbeg22/5g13/6fff7eff7g23/6ff6ff6fb2ff6f5",
  "65f6f7e7f6f771fff1fb73ff9g12/37g10/7f7fffaeaffabffff9ffffffafeff8g18/7fffffff6g15/a62f",
  "fffffffaf62ffaffaffag23/9eeeffaffffffeffffeeeeffeffffffafefbag12/efff99g19/efffeefefdg",
  "13/eeefdcffffbeffef9fffeffeefffdcbffffbffffdfbffffbffaff2ffffff2f2ff7efafbe7fffffff7f7",
  "63fff37ffffffffef3aeffffeg44/7f7fffafbfff3f7aef6f7e3f3f337fffffb77ffbffbg16/73f7f3ffff",
  "ff73f3fbffffbg30/7fff777f7f7g23/33f73fb3ffffff7f7f7f373fb3ffff7ffffff9ffaff8fffffff62f",
  "fef62ffeff7ffff6fffff7ffdfffffffff6fddg19/efffef7g17/66ffcffeffef62fbaf62fd8ff6fdfff3f",
  "bbffffffdffffdcfeffcg12/6f6f7edfffffef6ff67fff5fffffff4f6f5g24/eg18/dfefdcff6ff6ff7fd5",
  "ffffdc6fff7effffffdfff5fd77fffdfbff1ffffff777ff7ffffffdfbffff77ff7f7fff1g12/5g17/7ffff",
  "7777g15/dfbffdff3ff3f73ff3fffff57f7fff773ff3f7fffff77fffffbff3g30/77ff7g13/7ffff7g44/3",
  "f73f73ffbf77ff36fff7f7f7f77f6ffff973ffbfeeg23/3fffbeaffff7ff57ffffffcf7f5aceff5eg12/ee",
  "ff7g19/862f56ffff72f7fffaff2f52ef6f5fb7ff73b7ff7fbfffffffbfffffffffbfffbfffbfffffbffff",
  "fbffbg16/bfdfffdg23/dg13/9fbfddffbffbffbfbbffbfddffffddbfbfbb9fffdf9ffff9dffff1g18/5ff",
  "fffa6ff7a37ff51ffffff4ffff8g18/7ffff77fff7g13/d6ff55ffff32fffff0ffffff6fff7f76ff7fffff",
  "ff9fbff9fffff9ffffffffbfbfffbfff9fffffbfffffffffddffffff9fffd9g42/dfbfddffffffffbf99ff",
  "bfd9dfffddbfbfbb9fff9g19/bfbfbeefffffdfffffffbfbfbffffbffffff8fffd8cfffdg23/dg13/affff",
  "cffbfbag10/dcffffffffbffbbfffff9f3fffdg17/7fffbf5f7fffff6fff3fff9g13/7g17/7fffffffeg15",
  "/bf3fffffeg11/2fdfff6fdfbf3fbfffffdfbfbfffffbffcffffffffeffeffffffffbfffffeffebfffdfff",
  "ffff9fefdg43/dfbffcffaffeg10/dcdfefdcbfafffdfffdfbffffbg34/b23ffff1ffffff3fffba6efff6g",
  "41/7ffffb3ffffd1feffdfcfffdc3efff39eff9f9ffff9feefffffffffaeeffeg17/ag18/dg49/effaffff",
  "fffeeffefffffffefffb9eg148/bf3ff9feeffag13/62f7effffffbfff72bfff33ffffffdf7f5ddfff57g1",
  "9/77f5g13/bfafdcffafbef62fb4f62f72dfefdcffffff9fff9fffffffffbff9ffffffeg17/effffebffff",
  "dffffffafeffag18/effffeg20/affcffbffbffaff8ffffffefeffcffbffbbffffff73ffbdffffdg12/7f3",
  "f3f7f3fffffffbb77ff51g12/5fff57g18/7f7g15/dfbfdfff3f33g12/dfffdff77f3757ff5fffffffdfaf",
  "f1fffffff62f77ffffff9f3g10/7ff39ffffffdf6f5effff7eg16/76ffffdg13/bf3f77ff3f73f66fd4f62",
  "f74df7ffdb73f3fb7ff3g24/eff3fbfff7fffff7fbbffff9fffffffff7ff9fffffeg17/eg22/deff7ffeff",
  "ff99ff3fd8g18/977ffbfebffdfffffff63ff76e7f3f1fffffe6fff7g42/677f5g13/873f5ffffffff63fb",
  "3ffffff5f7f5dffffff9eff9ffffffffeaff8ffffffefaffeeebffebfbfffefeffeg18/eefffeg18/efeg2",
  "3/affbfffffffebfffdfffffbfffff9fffffff3fffcfeg21/1fbfffff2fff3g11/0f7g27/6f6g15/8f6fff",
  "ffefffffag11/efff7g11/dffffdcffffcg12/efbffeffffffaf7f3a3fff9fffffffff7f3b4fff7eg12/6f",
  "ff7eg18/ef3f7fffbf3affffdeff7f5cffffff3f7f3bffff1fdffffdffbff3ffffff37bfbfffbfbfffbfff",
  "f7bfbg13/5ffffdg18/7ffff7ffffdg21/bffbf7ff99f7fff77fffff77fff7f7ffdf"]

/-- Packed bitset 19 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask19 : Nat := sunMask% [
  "g162/ag11/bfffffffeg89/efffffeg11/7g29/7ffffeag17/eg46/6g46/eg29/efeg15/eg24/eg22/efeg",
  "11/efffffffffeg35/2f3fffefeg11/7g17/eg59/efffffffffef6fff7f7g11/7g23/7fffbg47/7g73/bg1",
  "0/efffffe7fffff7ffff6g18/7g22/efffff7g17/67g10/ebg17/7g17/eg29/6g15/7f6g47/eg21/7g18/7",
  "ffffffbg11/7g16/77g46/7g42/7fffff7g17/bg107/bg17/7g10/77fffffeg27/beag15/ef7g21/eeg22/",
  "e6g22/efeffff7g28/bg13/bfffffbg77/bg15/bg48/eg65/eg22/6fffff77g12/bg17/bfffffffffbffff",
  "fbg17/bg77/bg29/bfffffeg35/eg41/eg101/7g17/7g53/bg13/bfffffbg23/bfffffeg93/bfeg69/6g71",
  "/3g19/eg305/efffffffffbg67/eg11/eg11/eg23/bfffffffffeg37/eg21/eg47/eg41/7f7fffffbg27/7",
  "g23/7g89/bg139/7fffff7fffff7g17/7g88/7g17/ebfff7eg10/e6g46/67g16/e7g11/ebg45/efbfffeef",
  "fffbfbfffeg23/eeg22/eg47/bg41/bfffffffeg15/af7g27/6g17/ef7g11/ag33/eg17/eg11/af7g17/7f",
  "ffeg17/eg53/3f7g17/bg23/bffff7bg105/"]

/-- Packed bitset 20 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask20 : Nat := sunMask% [
  "g149/bg12/3feff7ffffffbfffffffeg39/6g47/7feg53/affbg14/effbg43/7bg10/7fffbg29/deg29/eg",
  "17/eg24/effffeg17/eefffdg18/effffdg17/bg12/2ffff7ffbg11/7ff7g74/afffffffffef6fff3f3ff3",
  "7fffffff7ffbg20/3fff3g53/7g34/3g14/bff3g11/9fffffdfffffffefffffebg52/eg23/efffdfffffff",
  "ebffbg14/bffbg11/dffeg45/7f6g47/effdffffffff7ff5ffffff7g18/7fffffffffdffffff7f7ff7g13/",
  "77g21/7g17/7fffff77g40/7f7fff773ff3g66/7ffff7g50/bffbg12/7ffff7f6fffff77ffbg26/bfffbfb",
  "g17/7ffbg43/7fff7g11/bffffffff7fffb7fff7b7g22/bfffffffbfffffbfffffbffbg60/bffffdffffff",
  "ffbffbg12/bfbffbbg46/bg36/7ffff7g23/7g11/3ffffff6fffff7g13/bff9g14/bfffffffffbfffffbg1",
  "7/bffffbg44/bffdffffffffbff9g11/dffbffbbg179/7g29/7g17/7g53/bfbg11/bffffffffdffffffffe",
  "g11/bfffffeg65/bffdg20/effdbfag50/bg12/3ffffbfeg57/1ffffffeffffd3efff3bg10/9ffeg10/eeg",
  "20/bg95/bbeg173/6afffffffffbffff3g60/bfag11/bg21/bg23/eg35/bffffbg18/eg25/affdffffffff",
  "eff9ffffffffeffdfffffbbg16/dg14/bfff7fbg32/7g18/7g19/bg34/7g12/effdg18/bg52/7g18/bffff",
  "7g20/7ffdf77fffb7g149/77ffbfffffdfffffff6bff7fe7fffffffffe6fff7g42/77g16/e77g10/63ff3f",
  "fffff7f7ffdffffffbg13/effdffffffefaffffebfffbfbfffffeg21/eeg22/efeg51/bg35/3fffffffeg1",
  "5/af7g27/6g17/af7g11/ag32/deffffdg14/bfffffffffbf7ffbg17/beg17/eg53/3f7ffbg11/dg12/37f",
  "fffffbfffffbffff7bg44/7g31/7fff9g12/7ffff7f7ffff"]

/-- Packed bitset 21 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask21 : Nat := sunMask% [
  "b7g16/6fffff6g17/bg11/6fffff6g18/efffff7g29/7fffffeg24/7ffffffff7ffffffeffff7g14/effeg",
  "41/eg62/3g34/eaffefffffdg38/eg17/ag17/affeg24/eeeffeg12/eeeffeffffffffeffeg12/eg24/eff",
  "feg18/efeffcffffffffefffffeffeffffffbg11/bfffffffeff6ffffff6f7ff7g17/ebg17/effffeg50/a",
  "fffff3ffeffffffbf3ff7ffffffb77g22/7g11/7bfffbg41/7g30/73g16/7g21/dfffffffeg17/eg41/eff",
  "feg19/eeffcfffffffeaffefeeffcffffffffbg33/6feffeffffffff6ff6g12/6f6g47/effcffffffff7ff",
  "dfffffcg29/dffffff777ff7g13/77ff7fffffdg12/7g24/7g21/dffffffff3ffffffff5ffffff7f3ff7ff",
  "fffff77g113/7ffffffff7g11/7ffffffb73fffffeg45/ef7g21/eg23/effffefffffff7fffffffffeg18/",
  "bg37/bg63/bfbffdg17/dffffffbfbg45/bffffebg11/eg28/7g23/7g11/6g60/bg67/bg11/bg17/bg51/b",
  "g59/bffffdg17/dg18/bg37/eg21/7g17/7fffffffeg15/bg19/efffffffffbg22/cg26/effebg61/bffcg",
  "17/effffffbfbfffffffffbg40/6bffffdffffff3fffff6ffffeg55/eg10/3efff7g13/eeg32/eg79/eeff",
  "efffffffeg154/bf7g22/6effeffffffbffff6g14/7ffffffff7g36/bfeffcffffffff6ff4fe6ff6g29/df",
  "fffffeg28/dffffffafeg21/effffeg20/effeg26/bg11/3g21/7g35/7ffff7g18/7g19/bg29/7ff7g25/6",
  "7ff7g32/7ffffffffeg17/6g31/67fffff3ffeffffffff7g47/7g26/eg17/eg23/eg11/dff7ffcg18/b7ff",
  "fffffffdg12/6eg11/6fff7g42/67g17/7bg10/67ff7g31/efffdg13/eg12/eg22/eg24/eg35/bg27/efeg",
  "29/6g15/2f7g27/6feg15/af7g11/ag38/cg24/bffffeg18/6ffffeg12/effffeg35/efffffcffffff3g22",
  "/7fffffff7g17/7bg44/7g35/dfffff7g18/"]

/-- Packed bitset 22 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask22 : Nat := sunMask% [
  "f7g16/6g35/6fffffeg18/efffff7g29/7g39/7ffffffffeff6g14/effeg41/eg32/eff6fffff7ffeffeg5",
  "0/effeg12/efeg45/efeg10/efffeg30/eefffeg26/effeg12/eg24/efffeefeg15/eeeffcffffffffeg14",
  "/eg30/6f6ff7g14/7ff6g18/effffeg50/bfffff3fffff6ffebf3ff7ffffffff7g23/7g51/7ffff77f7g32",
  "/7ffffffff7fffff3ff7g14/effdffffffffeffeg59/eg20/effcffffffffaffeg14/bg15/dfeffeg14/ef",
  "feg24/7f6g45/dfeffcffffffff7ffdfffffdfffffeg13/7ffffdffff7ffffff777ff7g13/77g21/7g17/7",
  "ffff7f77g15/dfbffdffffffff3ff7fffff5ff7fff773ff7g66/7ffff7g50/bffffffff7ffffff7ffff7ff",
  "fffff77g53/7fffdg41/973g17/bfffff7g53/bg63/9ffffdffffffffbffffffffdfffffdbfbg45/bffffe",
  "g12/6g28/7g18/dg16/6g12/7g305/dg53/7g17/7g23/bfbg17/bfffffffffbfbg20/cffffffffeffeg78/",
  "dfbffdg17/dffeffcbfbg50/6g12/3fffff7ffff6g66/3efff7g13/eefffffffffefeffeg17/eg91/eg156",
  "/3g22/6effeffffffbffff6g44/7g15/bfaffefffffffe2ff4ff3ff7ffeffcg30/eg35/bg23/effffeg20/",
  "affcg20/effcg13/73g57/5ffff7g18/7f7g17/bg28/77ff7g12/dfeg10/66ff7g41/eg17/eg18/bf7ff7f",
  "ffffff66ff4ffffffff7ffdff7g154/77ffffefffdfffffff6fff7fe7g10/7fff7g42/77g17/7bg10/e7ff",
  "7ffffffff7ffdg19/efffdffffffefeffffeg12/eg21/eg23/efeg35/bg27/cfeg29/eg15/2f7g27/7f6g1",
  "5/8feg11/ag15/7g17/cffffdg24/bffffeg18/4ffffeg12/effffeg18/eg22/dffffff3g22/7ffffff77g",
  "17/7bg44/7g31/7fffdfffff7g18/"]

/-- Packed bitset 23 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask23 : Nat := sunMask% [
  "8af898g12/aafaaag12/8ff8afffffff8afc9faffaaaaaffcc8afc89cef8c8aafa88fbfa9d8ff888eafaaf",
  "aafaeefefecc8af8989bf999cafc888af888faffaa33f111ddff55ffffff11f11199f999fffffff9f9b9ff",
  "ffff11f911g12/91f111ddfd9931f311f1f11d9ff9d9f9f11111f1d1f3f11113f9115ff55533f73333f333",
  "33ff3b67f6feefff4fffffff20f02820f018ffffff20f028ffffff22fa3afffaba23fffe30f029eff888a8",
  "f89822f01c2ff1282af8082af36af2f00822f2fa31f519f1f5f920f02862f32b67ff5cefffe7ffffff64ff",
  "4464fff4ffffff6fff64ffffff75fff5efffef64ff4464ff45fcffcc74ff44ecffdc6eff44ffffff64ff44",
  "f6ffc466ff5ff5ff5564ff4464ff54ffffff2ff636g12/2ff6662ff636ffffff2ff666ffffff2fff7fffff",
  "662ffe67aff6a7ffffbf2fff26affebe2ff6a63ff737affeeefff6366ff63f3ff7372ff7263ff6267ff77f",
  "3ff232g12/1ff111fff111fffffffff030ffffff3ff8103ff222g15/8983ff0041ff01c1ff0021ff000fff",
  "ffffff00f3ff232ffffff3ff5113ff2a2ffffff8ff999cfffccffffff8ff8888fff98ffffffcffcedfffff",
  "f8ff898affaaaffffffcfffcdcff989aff8888ff89cfff888ffffff8ff8e8fff888cff8ba9ff99f8ffc888",
  "fff88affbab46f4f4ddfff6ffffffc4f4fc4cf4f6ffffff44f4f4ffffff44fcf46ff7f74ffcf444f6f5fcf",
  "ffc64f4f44cfcfc44f4f44cfff4ccfcfcf6f4f4ffffffddfdfd44f4f454f4f4ffffff42f010efff66fffff",
  "f40f01040f012ffffff51f535ffffff44f9106ff22251fbd5c8f8c9c8ff8871f11140f01f42f00f4ff4414",
  "ff060f6f44462f232d9fd9940f40044f010ffffff62ff73efff6fffffff33fff322ff73ffffff22ff63fff",
  "ffff2ff73ffffff23ff6722ff67eaffeb66fff733ff7f22fffb2fff6322ff63f2ff6332ff7333ff7322ff6",
  "f6fffe726ff6b93ff5g31/91f17fffffff99fddfbfffff91f9ff91f15fddfddfb1f17f99fbdf95f15fb9f1",
  "5fd5ff5ff3ff5f93f57f91f15fb3f77f91f35fb3f37f22f63acdff64ffffff00f00080f014fffffff0f028",
  "ffffff00fff0fff22a00f84401f001c8f888ffffff04f01c00f00808f08920ff4ff2f8f802f11055f5d5ff",
  "ffff0ff00022ff2a02f090g12/80f80g13/08f032ffffff00f8186ff62202f84f00f009fafaaa34f0f1f0f",
  "f1cffffff0ff01004f041faf89802f03011f31141fc8008f000aafbaa82f810fdff44ffffff01f02000ff3",
  "0ffffff10f020ffffff08f8102ff26200fa4411f041f8f888b1f11100ff1c0ff04009f18000f840f2ff001",
  "af01093f11111f51100f010aaff2a22ff32cdff54ffffff30ff001ffff0fffffff0ff30ffffff00ff182ff",
  "f2204ffc440ff09eaffae39ff5100ff1f22ff2219fff100ff60f2ff0002ff1155ff5f00fff031fff122ff2",
  "a13f731ddff7fffffff91ff3f31f731g24/7ff77733ff7f11f531fdfdf931f531bbffbf11f7311ff53911f",
  "575f3f53913f53151f53511f53133f73333f73b22f438cfff4cffffff00f20844f45cffffff44f46efffff",
  "f00f8182ff22a00ff4c00f149c8ff882ff00fffffff55fd5d98f8f840f048f2f40822f23a51f11d44ff4c4",
  "0f00a22f32a0af010cdffccfffffffff11f8fff98ffffff0ff122g12/3ff22208faf488f0f1ccfcccf9f00",
  "2ffffff2af23a88f00f08f842faf0001bf5115df11508f40408f8002af32a8aff98fdffccffffffa8ff8ac",
  "cffdcffffff88ffa8ffffff88ff98ffffff8dffcc88ff89f8fff8ffffff88fffc8aff8898ff8888ffc8fef",
  "fcc8bff9addffdd8affcf88ff88aaffaa93f513ddff55ffffff11f115g12/51f131ffffff51f9113ff3731",
  "1f9f555f555d9fdfd35f311f3f3ff11f11399f9ff31ff51f3f11193f11131f59f11f55111f11133f33b23f",
  "051cdff44ffffff20f14000f050ffffff02f060ffffff00f9517ff777ffffff62f363c8f8e87ff54400f05",
  "c00f04f08f04000f84ff6f24002f0df13f15500f44004f4c0aff36a22f672efff66ffffff6ff64030f652f",
  "fffff6ff666ffffffa8fe503ffff3f0fff421f645ecfeccaff64124f65c22fe4028f65120f640faf6622af",
  "e5871f75120f64071f75122f76a22ff3acfff44g12/02ff10ffffff44ff64ffffff22ff3fffffff88ff440",
  "0ff05c8fff9ffffff10ff1c08ff0109ff0089ffd8fafff022ff3211ff9988ff8f45ff4422ff2a9ff0b0ddf",
  "f45fffffff4f44590f014ffffffd6f464ffffff90f811bff22290f844b0f201d8f888b0f00098f89c9ff40",
  "098f1f0b3f3f3f2f00092f010ffffff91f55194f000b2f32ag144/26f010fdff4cffffff00f10018f0f0ff",
  "ffff40f020ffffff01f810ffffff20fff480f081ccf88831f5f100f01c02f00408f00044f444f2f20222ff",
  "3211f51101f41000f00023fb2b8ff89fcfffecffffff8ff8888ff8f8fffffffff8a8ffffffcffefcaffaae",
  "affaee8ff889dffdddafff888ffc9ccffc8a8ff888fffffffff8988ff898dff99f8ffc888ff888affbab02",
  "f0facdfffeffffff80f0faaafafaffffff00f4faffffff44fcff6ff2fa00fffe0ff1fbc8f8fa66f6fe00ff",
  "fe1ff8fa1bf1fb00f0faf6f6fe02f2faf1f5fb40fffa11f1fbffffffaffc9ccfff44g12/9ff898ffffff1f",
  "f020ffffff4ffcf42ff2f24ffcf48fff49dff8a8aff0000ff81c0ff200ffffff2ff26ffff0f00ff112bff9",
  "992ff7221fff112ff33a13f131ddff55ffffff31f11111f119ffffff11f13fffffff95f9117ff77711f955",
  "19f111d9f9f9f1f19111f9fd1ff1111ff13111f35ff3f13133f13931f31113ff1d1ff511f7f33b"]

/-- Packed bitset 24 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask24 : Nat := sunMask% [
  "8af898g12/aafaaag12/8ff8afffffff8af89faffaaa8affcc8af889caf888aaf888faf89c8ff888aafaaf",
  "aafaeafefccc8af8989bf9998afc888af888fafbaa13f111ddff55ffffff11f11199f999fffffff9f9b9ff",
  "ffff11f911g12/11f111d9f99931f111f1f11d9ff999f9f11111f151f3f11113f1115ff55533f73333f333",
  "33ff3b66f67eedff4fffffff20f00820f018ffffff20f028ffffff22fa3afffaaa22fffe20f009eff888a8",
  "f88820f01c2ff00828f00822f26af2f00822f2fa31f119f1f5f920f00822f32a66ff54efff66ffffff64ff",
  "4464fff4ffffff6fff64ffffff75fff5efffee64ff4464ff45ecffcc64ff44ecffdc64ff44ffffff64ff44",
  "f6ff4466ff5f75ff5564ff4464ff44ffffff2ff636g12/2ff6262ff636ffffff2ff626ffffff2ffe3fffff",
  "262ffe662ff627ffffbf2fff26affebe2ff6263ff737affeeefff6262ff63f3ff7372ff6262ff6267ff77f",
  "3ff232g12/1ff111fff111fffffffff020ffffff1ff8103ff222g12/dff8883ff0001ff01c1ff0001ff000",
  "fffffffff00f3ff232ffffff1ff5113ff222ffffff8ff898cfffccffffff8ff8888fff98ffffffcffcecff",
  "ffff8ff898affaaaffffffcfffcdcff888aff8888ff89cfff888ffffff8ff8c8fff8888ff8989ff99f8ffc",
  "888fff88affbaa46f4f4cdfff4ffffff44f4f444f4f4ffffff44f4f4ffffff44fcf46ff6f64ffcf444f4f5",
  "fcfffc64f4f444f4fc44f4f44cfff4ccfcfcf6f4f4ffffffddfdfd44f4f444f4f4ffffff42f010efff66ff",
  "ffff40f00040f010ffffff51f131ffffff40f8106ff22251f955c8f889c8ff8871f11140f01f40f00f4ff0",
  "004ff040f6f44462f232d9f99940f40040f000ffffff22ff73efff67ffffff33ff7322ff73ffffff22ff63",
  "fffffff2ff73ffffff22ff6722ff63eaffeb66fff733ff7f22fff32fff6322ff63f2ff6322ff7333ff7322",
  "ff6f6fff6722ff6b93ff5g31/91f17fffffff99f9dfbfff7f91f9ff91f15fddfddfb1f15f99f9df91f15f9",
  "9f15fd5ff5ff3ff5f93f15f91f15fb3f77f91f15fb3f37f22f232cdff44ffffff00f00000f010fffffff0f",
  "020ffffff00fff0fff22200f84400f001c8f888ffffff00f01c00f00008f00000ff4ff2f0f002f01055f55",
  "5ffffff0ff00022ff2a02f010g12/00f00g13/00f020ffffff00f8102ff22200f84f00f001eafaaa20f0f0",
  "f0ff1cffffff0ff00000f040faf88802f01011f11100f40000f000aafbaa02f010fdff44ffffff00f00000",
  "ff10ffffff00f020ffffff00f8102ff22200f84400f001f8f88831f11100ff1c0ff00008f00000f040f2ff",
  "0002f01011f11111f51100f00022ff2a22ff32cdff44ffffff00ff000ffff0fffffff0ff20ffffff00ff10",
  "2fff2200ff4400ff01eaffaa31ff1100ff1f22ff2219fff100ff40f2ff0002ff1055ff5f00fff011fff122",
  "ff2a13f531ddff7fffffff11ff3f11f531g24/7ff77733ff7711f531d9fdb931f531bbffbf11f5311ff531",
  "11f571f3f53113f53111f53111f53133f73333f73b02f018cdff4cffffff00f00844f45cffffff44f46cff",
  "ffff00f8182ff22a00ff4c00f009c8ff882ff00fffffff55f55d88f8f800f048f2f00822f23a11f11944ff",
  "4c00f00822f32a0af010cdffccfffffffff11f8fff98ffffff0ff020g12/2ff22208f8f408f0f1ccfcccf8",
  "f000ffffff2af22208f00f08f040faf0001bf11119f11108f40008f0002af32a8aff98fdffccffffff88ff",
  "88ccffdcffffff88ffa8ffffff88ff98ffffff88ffcc88ff89f8fff8ffffff88fffc88ff8888ff8888ffc8",
  "feffcc8aff98ddffdd88ff8f88ff88aaffaa13f111ddff55ffffff11f111g12/11f131ffffff11f9113ff3",
  "3311f9f555f555d9f99931f111f1f1ff11f11119f1ff11ff51f3f11113f11111f11f11f51111f11133f33b",
  "02f050cdff44ffffff00f04000f050ffffff00f060ffffff00f8507ff777ffffff22f263c8f8c86ff44400",
  "f05c00f04f08f04000f04ff2f04002f05f11f15100f44000f0402ff36a22f672efff66ffffff2ff64020f6",
  "50ffffff6ff666ffffff20fe503ff773f0fef420f641ecfecc2ff64020f65c20f64028f64020f640f2f662",
  "22f65031f75120f64031f75122f76a22ff32cdff44g12/00ff10ffffff44ff64ffffff22ff3fffffff00ff",
  "4400ff01c8fff8ffffff00ff1c00ff0008ff0088ffc8f2fff022ff3211ff1188ff8f44ff4422ff2a9ff010",
  "ddff44ffffffd4f44490f010ffffffd4f464ffffff90f810bff22290f84490f001d8f888b0f00098f89c9f",
  "f00098f0f0b3f373f2f00092f010ffffff91f51190f000b2f32ag144/02f010fdff44ffffff00f00000f0f",
  "0ffffff00f020ffffff00f810ffffff00fff400f001c8f88831f1f100f01c00f00008f00044f444f2f0002",
  "2ff3211f11100f40000f00022f32a8ff89fcfffccffffff8ff8888ff8f8fffffffff8a8ffffffcffcdcaff",
  "aaaaffaee8ff889dffdddafff888ff89c8ff8888ff888fffffffff8888ff8989ff99f8ffc888ff888affba",
  "a02f0facdfffeffffff00f0faaafafaffffff00f0faffffff44fcfe2ff2fa00fffe0ff0fbc8f8fa66f6fe0",
  "0fffe0ff0fa19f1fb00f0faf6f4fe02f0faf1f1fb00fffa11f1fbffffff8ff898cfff44g12/8ff898fffff",
  "f0ff020ffffff4ffcf42ff2f24ffcf40fff01cff8882ff0000ff01c0ff000ffffff2ff26ffff0f00ff0109",
  "ff9992ff6221fff112ff32a13f111ddff55ffffff11f11111f111ffffff11f13fffffff11f9117ff77711f",
  "95511f111d9f9f9f1f11111f1fd1ff1111ff11111f15ff3f11113f11111f11111ff111ff111f3f33b"]

/-- Packed bitset 25 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask25 : Nat := sunMask% [
  "8af898g12/aafaaag12/8ff8afffffff8afc9faffaaaaaffcc8afc89cef8c8aafa88fbfa9d8ff888eafaaf",
  "aafaeefefecc8af8989bf999cafc888af888faffaa33f111ddff55ffffff11f11199f999fffffff9f9b9ff",
  "ffff11f911g12/11f111ddfd9931f311f1f11d9ff9d9f9f11111f1d1f3f11113f9115ff55533f73333f333",
  "33ff3b67f6feefff4fffffff20f02820f018ffffff20f028ffffff22fa3afffaba23fffe30f029eff888a8",
  "f89822f01c2ff1282af8082af36af2f00822f2fa31f519f1f5f920f02862f32b67ff5cefffe7ffffff64ff",
  "4464fff4ffffff6fff64ffffff75fff5efffef64ff4464ff45fcffcc74ff44ecffdc6eff44ffffff64ff44",
  "f6ffc466ff5ff5ff5564ff4464ff54ffffff2ff636g12/2ff6662ff636ffffff2ff666ffffff2fff7fffff",
  "662ffe672ff6a7ffffbf2fff26affebe2ff6a63ff737affeeefff6366ff63f3ff7372ff7263ff6267ff77f",
  "3ff232g12/1ff111fff111fffffffff030ffffff3ff8103ff222g15/8983ff0041ff01c1ff0021ff000fff",
  "ffffff00f3ff232ffffff3ff5113ff2a2ffffff8ff999cfffccffffff8ff8888fff98ffffffcffcedfffff",
  "f8ff898affaaaffffffcfffcdcff989aff8888ff89cfff888ffffff8ff8e8fff888cff8ba9ff99f8ffc888",
  "fff88affbab46f4f4ddfff6ffffff44f4fc4cf4f6ffffff44f4f4ffffff44fcf46ff7f74ffcf444f6f5fcf",
  "ffc64f4f44cfcfc44f4f44cfff4ccfcfcf6f4f4ffffffddfdfd44f4f454f4f4ffffff42f010efff66fffff",
  "f40f01040f012ffffff51f535ffffff44f9106ff22251fbd5c8f8c9c8ff8871f11140f01f42f00f4ff4414",
  "ff060f6f44462f232d9fd9940f40044f010ffffff62ff73efff6fffffff33fff322ff73ffffff22ff63fff",
  "ffff2ff73ffffff23ff6722ff67eaffeb66fff733ff7f22fffb2fff6322ff63f2ff6332ff7333ff7322ff6",
  "f6fffe726ff6b93ff5g31/91f17fffffff99fddfbfffff91f9ff91f15fddfddfb1f17f99fbdf95f15fb9f1",
  "5fd5ff5ff3ff5f93f57f91f15fb3f77f91f35fb3f37f22f63acdff64ffffff00f00000f014fffffff0f028",
  "ffffff00fff0fff22a00f84401f001c8f888ffffff04f01c00f00808f08920ff4ff2f8f802f11055f5d5ff",
  "ffff0ff00022ff2a02f090g12/00f80g13/08f032ffffff00f8186ff62202f84f00f009fafaaa34f0f1f0f",
  "f1cffffff0ff01004f041faf89802f03011f31141fc8008f000aafbaa02f810fdff44ffffff01f02000ff3",
  "0ffffff10f020ffffff08f8102ff26200fa4411f041f8f888b1f11100ff1c0ff04009f18000f840f2ff001",
  "af01093f11111f51100f010aaff2a22ff32cdff54ffffff30ff001ffff0fffffff0ff30ffffff00ff182ff",
  "f2204ffc440ff09eaffae39ff5100ff1f22ff2219fff100ff60f2ff0002ff1155ff5f00fff031fff122ff2",
  "a13f731ddff7fffffff11ff3f31f731g24/7ff77733ff7f11f531fdfdf931f531bbffbf11f7311ff53911f",
  "575f3f53913f53151f53511f53133f73333f73b22f438cfff4cffffff00f20844f45cffffff44f46efffff",
  "f00f8182ff22a00ff4c00f149c8ff882ff00fffffff55fd5d98f8f840f048f2f40822f23a51f11d44ff4c4",
  "0f00a22f32a0af010cdffccfffffffff11f8fff98ffffff0ff122g12/3ff22208faf488f0f1ccfcccf9f00",
  "2ffffff2af23a88f00f08f842faf0001bf5115df11508f40408f8002af32a8aff98fdffccffffffa8ff8ac",
  "cffdcffffff88ffa8ffffff88ff98ffffff8dffcc88ff89f8fff8ffffff88fffc8aff8898ff8888ffc8fef",
  "fcc8bff9addffdd8affcf88ff88aaffaa13f513ddff55ffffff11f115g12/51f131ffffff51f9113ff3731",
  "1f9f555f555d9fdfd35f311f3f3ff11f11399f9ff31ff51f3f11193f11131f59f11f55111f11133f33b23f",
  "051cdff44ffffff20f14000f050ffffff02f060ffffff00f9517ff777ffffff62f363c8f8e87ff54400f05",
  "c00f04f08f04000f84ff6f24002f0df13f15500f44004f4c0aff36a22f672efff66ffffff6ff64030f652f",
  "fffff6ff666ffffff28fe503ffff3f0fff421f645ecfeccaff64124f65c22fe4028f65120f640faf6622af",
  "e5871f75120f64071f75122f76a22ff3acfff44g12/02ff10ffffff44ff64ffffff22ff3fffffff08ff440",
  "0ff05c8fff9ffffff10ff1c08ff0109ff0089ffd8fafff022ff3211ff9988ff8f45ff4422ff2a9ff0b0ddf",
  "f45fffffff4f44590f014ffffffd6f464ffffff90f811bff22290f844b0f201d8f888b0f00098f89c9ff40",
  "098f1f0b3f3f3f2f00092f010ffffff91f55194f000b2f32ag144/26f010fdff4cffffff00f10018f0f0ff",
  "ffff40f020ffffff01f810ffffff20fff480f081ccf88831f5f100f01c02f00408f00044f444f2f20222ff",
  "3211f51101f41000f00023fb2b8ff89fcfffecffffff8ff8888ff8f8fffffffff8a8ffffffcffefcaffaae",
  "affaee8ff889dffdddafff888ffc9ccffc8a8ff888fffffffff8988ff898dff99f8ffc888ff888affbab02",
  "f0facdfffeffffff00f0faaafafaffffff00f4faffffff44fcff6ff2fa00fffe0ff1fbc8f8fa66f6fe00ff",
  "fe1ff8fa1bf1fb00f0faf6f6fe02f2faf1f5fb40fffa11f1fbffffffaffc9ccfff44g12/9ff898ffffff1f",
  "f020ffffff4ffcf42ff2f24ffcf48fff49dff8a8aff0000ff81c0ff200ffffff2ff26ffff0f00ff112bff9",
  "992ff7221fff112ff33a13f131ddff55ffffff31f11111f119ffffff11f13fffffff15f9117ff77711f955",
  "19f111d9f9f9f1f19111f9fd1ff1111ff13111f35ff3f13133f13931f31113ff1d1ff511f7f33b"]

/-- Packed bitset 26 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask26 : Nat := sunMask% [
  "g148/53ffffdg11/7bfffffbg11/bg10/73g28/77g10/dg17/5fffff57g11/7g35/9fffffag11/bg17/bg2",
  "3/afffffefffffefffffdg17/eg23/bffff5fffffeg12/4f7g14/6ffffffff7fff5ffffeg20/6ff66ffffd",
  "cfeffc4fffffff6ff66f6ffcfffff5ffffffffeg20/77g17/6ffffbeg10/67g10/7fffffeg23/37ffffbef",
  "fffeeg10/eeffff3g18/6g16/73g22/3bg11/3g10/7g29/bfffff3g29/77g173/7fffffefffffff7g17/eg",
  "15/5fffff7fffff5g13/efffeg13/efff5fefffcg19/6fffcg13/3ff73ffffeefffffff3ff12g13/3ff3g1",
  "2/affffbbffffddg13/7ff3bfbffffffffeg11/66f7ff4fffff76fffffffefffeg22/effffffff7fff7g13",
  "/6ff67fffffff2ff73fffffff7fff7g19/7ff7ff6fffffffff7fffffffaffefffff7ffffffff6g11/efffb",
  "ffff5g35/7g11/dg29/7ffbffdff7ffdfffffdff7ff5ff3ffdfffff7ffffffff7g11/3ff7g146/bfffbg13",
  "/aff8g14/affb3fffffffbfff9ffffabffffdg14/6fff3g16/ddffffc5ffff9ffffff6fffffff7fff4ffff",
  "fffefffeffffdg18/dg64/ddffffddffffddg10/dfffffddg11/dg23/cg11/cfffffbg23/8fffffbg23/bg",
  "11/eg11/eg35/bg29/bg34/7g17/33ffffbg17/77g34/7fffff7bffffcefffffffeff8affff7g11/6g53/d",
  "ffeg11/eff1g14/efffeg10/3bfffff7g23/eg10/67g16/e7fffff7g16/66fffffffeg11/effe6g10/d5ff",
  "fffffefff4fffffffeff6g12/cfffffffeg17/eg53/efffcfefffdfffffffeg17/eg11/efffeg145/7ffff",
  "fffffefffffffafffafafffefffffff2fff3fffffff2fffffffff7g25/3fffffeg17/6g17/6fff6g11/ag2",
  "3/0g17/7fffffffbfffffffff3f7fff5g17/bf7fffdg13/7fff4fbfffffffffcfffffff7fff4fffffff3ff",
  "fag10/eeg13/affbg35/5g20/bff1ffefff5ffffc5fffffffbfffffffffefffffffeg11/2ff3g12/dg13/3",
  "ff3eg10/eg11/75ffffabg22/66ffff9fffffe6g11/7fbff8g14/7fff5fffffff3ff3g146/7ff57ffffdcf",
  "ffffff2ff64fafffefffffffeff67g10/dcfffffff7fff5g19/7ff7ef6ffc4ffffddf7ff44faffcfffff76",
  "fffffff7fff4fffffffbffeg11/ecg10/8afffffag10/abg16/bg23/affffffeffffceffffcdg10/9fffff",
  "fdg22/bg12/eg13/bfffafffffff3fffbfffffff7fffffffffbg19/7fffefbfffeg13/7fffef7fffffffff",
  "eg52/bag10/2bg11/cfffffbfffffdg16/eafffffcffffeg23/deg22/3afffffbg13/7ffdffffffbg22/d1",
  "fffffff7ffdg18/3f7ffffffffddfffff5fffffff7fffffffffdg19/7fffb"]

/-- Packed bitset 27 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask27 : Nat := sunMask% [
  "g515/7fffffdfffffdg11/7g41/7g125/7g17/7g287/7g47/7fffff7g47/dg23/dg49/7g27/dg13/7fffff",
  "bg41/eg53/eg11/2fff7fffffff7fff7g25/6g35/eg11/eg89/bg53/bg185/ag11/bg29/eg27/dg31/eg37",
  "5/7g23/7g55/eg107/eg179/eg75/dg31/eg11/eg185/6g11/6fffffffff7g31/eg39/7g61/bg57/dg23/d",
  "fffffffbg29/ag65/efffdg43/eg15/dg41/7g29/7g23/7g23/dg167/dfffffffefffffag39/5g19/7ffff",
  "fefffdfffffff7fff5g47/dg157/bg11/3g41/7g23/7g105/dg23/dg107/7g29/7g11/dg43/7ffff"]

/-- Packed bitset 28 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask28 : Nat := sunMask% [
  "g371/ag11/eg47/bffff5g35/eg17/eg23/e6ffffdfffffdeg10/76ffffefffffdg108/7g88/3g53/bffff",
  "f3g210/eg71/eg23/eg23/eg34/dg14/3ffbg17/bg20/7ff3bfbg20/77f7ff6g71/eg12/bg11/7g77/bfff",
  "f5g77/7ffbffdff7ffdffffffff7fffff3g29/3ff7g167/8g14/bffbffffffffbfffbffffafffffdg41/df",
  "ffffbg18/eg11/eg155/eg41/ag29/bg59/bg82/73g22/77g40/7ffffffeg10/8fffff7g11/eg53/dg17/7",
  "g29/7g156/eg83/eg47/eg155/eg25/3g11/bg77/7fffeg11/ag49/bg11/7fff7g19/7g17/7fff6fbg17/7",
  "fffefffffff3fffag28/bg56/bffbg20/bg32/bg26/3g14/eg41/77ffff9g18/7fbffag26/3ff7g206/7ff",
  "f7g37/7fff7g19/7g185/bg11/3g41/7g23/7fffff7g62/bg11/ag101/7g62/7g21/7f7ffffffffdg14/7g",
  "34/"]

/-- Packed bitset 29 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask29 : Nat := sunMask% [
  "g148/53g16/7bg28/73g28/7g11/dg23/dg66/bg17/bg23/bg64/5g35/7g38/6ff77ffffdfffffd7ffffff",
  "f6ff77g10/dffffffffeg20/77g17/7ffffbg11/77g106/73g22/3g12/bg40/bfffff7g204/7g47/7g91/7",
  "ff73g13/bff33g13/7ff7g17/bbffffdg14/7ff3bg22/7g20/eg65/2fff3fffffff7fff7g61/eg11/effff",
  "ffff5g35/7g41/7fffffdff7g11/7g35/3ff7g146/bfffbg31/affbbfffffffbfffbffffbbg19/6fff7g22",
  "/d7g233/bfffffbg166/b3g23/7g41/bg13/efffbg70/dg32/eg98/7g24/7g10/dffffffffeg11/eff7g20",
  "/eg107/eg11/eg167/efffbg17/3fffffff6g77/eg65/bfffffffffbg79/bg29/affbg35/7g23/7ffffff7",
  "g31/eg11/2ff3g29/3g23/77g28/77ffffdg18/7g34/7g149/dg14/afff7fag15/7g23/7g22/7fffffdfff",
  "fffff7ff57g59/bg17/bg127/bg11/3g41/7g23/7g80/3g77/dg23/3ffffffbg47/3g29/3g60/"]

/-- Packed bitset 30 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask30 : Nat := sunMask% [
  "g148/d7ffffdg11/7g29/7bg28/77g10/dg17/7fffff5g84/bg23/ag35/eg28/5fffffeg12/6g16/efffff",
  "fff7ffffffffeg20/6ff66ffffdfffffdffffffff6ff66ffffefffff5ffffffffeg20/77g17/7ffffbg23/",
  "7fffffeg29/bg17/eeffff3g18/eg40/3g53/bfffff3g29/77g173/7fffffefffffff7g59/efffeg13/eff",
  "f7fffffeg19/efffeg13/3ff77ffffeefffffff3ff16g13/3ffbg12/ag25/7ff3bfbg20/66f7ff6fffff76",
  "fffffffefffeg22/eg41/7bg11/7g35/7g16/7g29/5g77/7ffbffdff7g11/7fffff3ffffffff7g20/3ff7g",
  "164/aff8g17/bffffffffbfffbffffabffffdg14/6fff7g22/c7ffffbffffff6g11/eg167/eg41/afffffb",
  "g23/bg23/eg119/3g64/7fffffdg11/8fffff7g11/eg53/dg17/7g29/3g156/efffffffeg17/eg59/eg11/",
  "eg17/eg11/eg159/efffffffafffefag23/6fffffffff7g25/bg41/efffeg35/6g25/bfffffffff3g25/7g",
  "21/6fbfffffffffeg11/efffffff3g14/eg17/bg71/effffffffbg17/eg11/effbg26/3g14/eg11/7g29/7",
  "7ffff9ffffff7g11/7fbffag26/3ff7g164/2fff7g41/7g25/7fff7fffffff7fff7g11/7g19/bg14/eeg10",
  "/9eg16/ag41/ag11/dfffffeg11/bg56/bg11/3g11/7fffffffffbg19/7fffeg19/7fffef7fffffffffeg6",
  "4/ag77/dg23/7g20/7ffdg30/bg29/3f7ffffffffdffffff7fffffff7g34/"]

/-- Packed bitset 31 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask31 : Nat := sunMask% [
  "g147/bd7ffffdg10/37ffffbfbfffffffffbg13/bg15/773g10/77fffbdffffbdbfff777ffffd7fff77fff",
  "ff5g12/7g33/3g17/3g17/bg11/bfbg11/bfffffffff3fbg15/3eg28/3fbffff5cffffeffffffffdffc4g2",
  "5/dfffdffffefffff77f7ff7ffffffff5ff64fdffdfffffdefffffff7ff66ffffefffff5ffffffffdg20/7",
  "g17/77ffffbg10/7g18/7g10/7f7ffffbfffff37ffffbg10/77g10/73ffff77g53/33g46/bfffffaeffff3",
  "g11/7g18/6g11/7g157/7fff6fffffefffffff5f7feg25/dfffcfff7g11/7f7fffffff5fff4fffffff7f7f",
  "7fffff7fffffcf7f7g15/5fffcg13/3fb75fffffefffffff5f314fff333fffffff3f7fffffffffdfff8fff",
  "77ffffffffbfbfbffff9ff5ff39f1f31ffff3fffff767ffff64f7f76ffff776g11/cg65/bg10/77g34/67g",
  "10/7g30/bffff5g34/3g12/dffffffff7fffff7f37fffffdffffffffdffdff5f3dffffffff5ff5ff7fffff",
  "ff77ffffffff7f7fffffffff7g149/bfbfeg13/7ffag16/3fffffffffbfffafff7aff3fffff3f3bbffffef",
  "f7fff3g15/7fff7f7e7fbfbbffff7f6g11/6fffffffbfbfag149/efffffeg11/dg29/8g11/dfffffbg11/9",
  "g11/ag11/cg23/eg11/bg22/7ffff7fbg39/7f3g10/71fffffffff7f1fff77ffff777ffff7g35/7fffffdg",
  "11/0ffff77g10/7g17/7ffffffdffff77fffff8fffff2g11/dg10/7fffff77ffff77g22/3g435/bfffffff",
  "ffefffffff7f3f6fff3fffffffff3f3fffffffffbfffffff7fffffffff3f3f3fffbfffffffff3f3fffff3g",
  "15/7g17/7f7f6g11/af3ff76ffffeg10/7e6f7f777fffffffff7fffffffff9ffdffffffff1fff5f3f7f7ff",
  "ffcfffff6ff7f77ff3fff2fffffff7f7f4fbf76fffffdcfffffff5fff4fffffff3fffafbfffeg22/bbg19/",
  "bffbffffffffbffffffffbg14/9ffbff9fff9ffffeffffffffbg17/dg41/7fff7g37/bfffbffffbff3ff37",
  "ffffbg14/7fff7fbffag26/3g151/bfdfdfffdfffffff5fffffff3f7fffffffff7g21/1fff5g21/3fff3f7",
  "f5fff7f7f7f7f5f7f3fffffff7fffffff7f7f7fffffffbg14/ecfffffffffb9efffffbfffffffffbg18/ag",
  "17/dfffffa8g10/deffffeg10/bbg18/cfffffffffbfffffbfffdg19/bfffffffff3f7fffffffffdffffff",
  "fbfff3fffffff3fffffffff7g13/bfffffffff7f7fff7f7g60/bg10/7g17/3g18/ag10/bffffffdg16/3ff",
  "fff77g26/7ff75g13/5f75ffffffbfffffffff7g12/d9fff77fffff5fffff73fffffff5fff1f5ffffffffd",
  "1ffff77fffffff7f77ffff77dg24/"]

/-- Packed bitset 32 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask32 : Nat := sunMask% [
  "g148/dfffffdg18/bg23/bg28/77g10/dg17/7fffff5g108/bg59/bffff5g53/efffff7g14/7ff66ffffdf",
  "ffffdeg16/efffff5g108/7g88/33g52/aeffff3g30/6g179/efffffffdg33/eg37/7fffffffff7g25/dff",
  "feg31/dffdg14/3g15/bg25/7ff3bg25/7ff6fffff77g77/bg11/7g35/7g41/bffff5g83/dff5ffdg14/7f",
  "fffffff7g20/7g170/ag26/bfffbffffag24/bg35/eg11/eg11/eg155/eg41/eg119/bg52/73g11/7g52/7",
  "fffffdg11/8fffff7g65/dg17/7g474/eg11/eg13/3g11/bg77/7fffeg11/ag49/bg11/5fff7g43/bfffff",
  "ffffefffffff5fffefffffff3fffag28/bg59/bg11/effffffffbg17/dg41/7fff7g52/77ffffbg20/bffe",
  "g26/3g155/dg11/dfffffffff7g31/5fff7g35/7g17/7fffffff7g11/bg155/dg29/3g41/7g29/7g62/bg1",
  "79/dg14/7g14/dg14/7g34/"]

/-- Packed bitset 33 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask33 : Nat := sunMask% [
  "g154/dg10/bg17/bg29/77g11/77fffbdg10/777g16/5g46/bg17/3g29/bfbg11/bfffffffff7g17/3g29/",
  "7fbffff5fffffeg11/ccg34/efffff7g14/7ff6effffdg29/5g94/7f7g11/7g27/7g60/77g58/3g11/7g18",
  "/6g11/7g167/eg11/eg29/cfff7g11/7f7g11/7fffffff7f7f7fffff7fffffff7g17/dfffcg13/bff7g14/",
  "dffddg13/3g15/9g13/bffffffffbff7ff7bffff1g11/67fffffff7ffffffff77g11/dg65/bg10/77g77/b",
  "ffff5g34/7g12/dg16/7g18/dffff7g24/7g10/7g180/ag30/affffeffbg14/effffffbg25/bfffffffffe",
  "g11/eg11/ag155/eg41/cg11/dg65/eg41/bg52/73fffffffff7f7fff77g53/dg17/7g10/7g17/7ffffffd",
  "ffff77fffff8g34/7ffffff7g22/7g445/eg11/eg13/7f7g17/7fffffffff7f7f7g15/7g39/7f7f6g11/eg",
  "25/7fff7fffffffff7g21/dfffff3f7g17/7g21/bfffffffffcfffffff5fff4g64/bg17/bg17/bg11/efff",
  "fffffbg17/dg41/7fff7g37/bfffbffffbff3ff77ffffbg20/bg185/dfffdfffffffdfffffffff7fffffff",
  "ff7g47/3g11/7f7fffffffff3fffffff7fffffff7f7f7g159/bfffdg29/7f7g21/3fffffff3fffffffff7g",
  "29/7f7g71/7g17/7g29/bg23/3g89/7g21/7g64/"]

/-- Packed bitset 34 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask34 : Nat := sunMask% [
  "g149/7ffffdg11/7ffffffbg23/bg28/77g10/dg17/7fffff5g179/eg12/eg34/efffff7g14/7ff6effffd",
  "fffffdg17/efffff5ffffffffdg39/7g59/7g88/73g46/bg11/3g30/7g169/7fff7fffffefffffffdfffeg",
  "29/eg29/efffffff7fffffffff7fffffff7g17/5fffeg13/3fff7g13/5ff57g13/3g38/bff7ff3bffff1g2",
  "0/7ff6fffff77g77/bg11/7g35/7g41/bg88/dff7g17/7ffffffff7g20/7g167/7ffag26/bfffbffffeg17",
  "/eff7fff3g28/bffffff6g11/eg11/eg317/bg52/73g11/7g58/dg11/8fffff7g35/dg11/8g17/dg17/7ff",
  "fff7g468/efffffff7fff6g13/7g89/7fffeg22/eg11/e6g25/bg26/cfffffefffff7g20/bff6fffffdeff",
  "fffff5fffefffffff3fffafbg86/bg11/effffffffbg17/dg41/7fff7g46/bfffff77ffffbg20/bffag26/",
  "3g155/dg11/5fffffffff7g71/7g17/7fffffff7g11/bg14/eeg10/9efffffbg46/dfffffaeg10/dg56/dg",
  "29/3g41/7g29/7g110/bg17/dg71/dg30/bg29/3g10/dffffff7g42/"]

/-- Packed bitset 35 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask35 : Nat := sunMask% [
  "g154/dg77/dg29/dg218/dg29/5g47/dg188/7g47/bg11/3g248/dg29/dg11/7g17/7g17/dg17/bg20/dg4",
  "4/bffffffffbg11/9g119/7g386/7ffag26/bffffffffeffffffff3ffbfffffeff7g59/bg374/7g71/dg17",
  "/7g35/dg11/8fffff6g35/7g476/7g17/7g29/7g41/7g17/7g17/bffffffffeg38/9ffdg14/7ffffffffcf",
  "ffffefffff7ff3g17/bffffffffdffffffff5g11/3fffffbg47/bffbg17/bg17/bg11/effffffffbg17/dg",
  "41/7g41/bffffffffbff3ff7fffffbg20/bg185/dg11/7g107/7g11/bg14/eg11/9g35/ag17/dfffffeg98",
  "/7g41/7g29/7g110/ag41/7g89/7fffff7g47/7g25/"]

/-- Packed bitset 36 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask36 : Nat := sunMask% [
  "fffffbg30/afffafffffffaeffbfefffeaeeffceg13/efffaffffdf9fff9beeffeffffffffeffee8efffef",
  "fffbbg16/effffff3ffff57ffffff1fff37ffffbbg10/bbffffff3fff3bg24/7fff3bffff5f9fffdbg16/3",
  "7bffff3ffff57ffff7fffffff3fffbff7g34/66fffeffffff77fffffffffeg30/7ffffffeffffeffffef6f",
  "fffe6fffef7fffff7g10/effffff7ffffefffefffffff6ffff6f6fff7ffffff6fff6effffff77ffffefffe",
  "g19/76ff66eeffdf7fff57ffffffe6ff46f6ffe6e6fffff7ff5776ff4eg17/7g12/2ffff7ffffbfffffff2",
  "fff66ffffffbg35/bfffbf7fffb77ffff7afffeeffff36efffffffff3f7fff6effffff7g10/3g12/1ffff7",
  "ffff33g10/37ffffff3fffbg25/7fff373fff3ffffff35g17/bffff3ffffff7fff7g18/bffffceg10/ceff",
  "ffbbg52/aaffff9g17/eeffffeefffffaffff9fffffdg11/effffff7dffffeffffffdffffefffff7g24/7g",
  "28/effffffdfffffdfffffdffffefffff6g12/5ffffeg13/7ffffefff76ffffff66ff16ffff33ffffff77f",
  "f3fffffff66ffbe7fff3357ffd7g12/77ff3766ff1f57ff1fffffffcfff7af6ff76e6fff2ffff9f56ff5g1",
  "9/efff6g38/6fffbffffff77fff7g24/7fffff7ffff7e6fffff6ff63f7fffbf7fff376ff6fffffff67ff7f",
  "f7g34/b7ff7fffffffbfffffbfffffd7g17/7ff7fffffdff7ff7fffffdfd7ff5ff7ff7fbfffffffff5ff7f",
  "f7fffffffb7ff7g150/bg12/a6ff2g13/2eff7affffff37fffb6fff6646ff6g13/76fff7f6ff3fffffff6f",
  "fff786ff63feffba8efff2f7ff3357ffeeg306/dg21/bg31/7g21/bfbfffbf9fffbfdfffffbg21/bg24/bf",
  "fff4effffff06ff8ef7ff7fffffffe6ff6effffffaeffba6fffef66ff4eg12/6fff2fffffff57ff5fdefff",
  "fdffffbf6fffaa6fffef7ffff56ff4effffff37ff2ffffff3cfffceg10/9g13/afffaag12/3fff264eg20/",
  "22ffffff3fff3bceffcf8eff6ffeff669ffff3ffff37deff5fffffff2fff2ffffffbffffeefffffffeff8e",
  "g13/effaeffffffaefffaffffffcfffceg18/aeffff9fff9bdeffcffffffffefffedfffffffffdfdeffcff",
  "fffffafffeg146/7fff3ffff6effffff36ff46f6g10/3ffff2ffffff76ff7f7fff77g24/3fff5f1fff5f5e",
  "ffc7beffdff6ff669efffff7ff7f56ff4effffffbfffeff7fff3fffff7ffffff6ffff6g12/6ffff6ffffff",
  "affffa3ffff3g18/efffffb7ffff37fff36ffff7effff2fffff3affffaffffff77fffeffffff27fffff7ff",
  "fbefff66g16/7fffffffefffeeg18/eefffeg18/7fff7f7fff736fffe7effffffefff2g11/bffffeffffff",
  "f67ff6fffffffdfff57fffffff6ff47f6ffb7fffffffeffeefffffffeg10/dfffceg16/eebeff9fbfff37d",
  "ffff7bffff3feffeag12/d7g10/b7ff3g150/3g13/6fff7fefff3ffffffe6fff7ffffff2ffffbffffff6ff",
  "ff7g18/2fffffd7fff75ffff7c7fff7fefffbbefff3ffffff57g10/a7g10/effffeffffff8g10/bg11/eg1",
  "8/effffeg18/afffffdfffffdg16/ag12/dffffeffffffag10/bdg22/bffffff2ffffag12/6ffffaeffffe",
  "g18/2fffff1ffffbdfffffaffffafffffe8ffffaffffff5g23/cfff6g25/3fff2fffffff6fffff3fffff6g",
  "21/6f7fff5f3fff3fffffffafffefffffff8fffffffff9fffffefffffff2fff3ffffffbffff77ffffff37f",
  "f5ffffffbffffff37ff7fffffffb7ff7f7fff77g23/3b7ffff9fffdb5ffff7fffffff7ff7fb7fffbf7ff57",
  "5fff5ffffffff7ff7f"]

/-- Packed bitset 37 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask37 : Nat := sunMask% [
  "g149/bg12/5fff3g17/bg37/7fff7g30/7fffff7g10/7g11/bg37/eg22/eg42/eg11/effffeg42/6ffff6g",
  "12/efff7g13/eg24/6ff76efffdg13/e6ff76f6fff6g13/eff5eg30/6ffff7ffffbg11/77g60/effffefff",
  "f7feg15/7effffff7g10/bg22/3g53/bf7fff7g30/7g174/dffffeffffffdg35/7g28/eg18/dffffefffff",
  "7g17/eg13/7ffffeffffeffffff67ff16g13/7ff7g19/dfffdg13/77ff3767g16/dfff7ff7ff76f6fff6ff",
  "ffffdeffdg73/77fff7g43/6ff73f7g11/eff7g14/7g38/7g41/7g19/d7fffff7ff7g17/7ffffffff7ff7g",
  "150/bg35/bg17/e4g17/7ffff7g18/effff7ffffbecffff6g11/eg360/7g21/bg72/efffffffeff9eg78/d",
  "ffffffefffeg13/effdeg48/eg17/7ffffefeg52/dffff7ffffffdeffdfffffff7g10/bfffffefffffffeg",
  "89/efffedg11/dg162/7fffffffffefffffffefffef6g15/3g12/7g29/7fff7g20/6ff7efeg11/efffeg30",
  "/eg17/eg22/bg18/eg28/efffffbeffffeg11/eg13/7fffbeffffeg16/7g31/eeg22/7g28/2g24/77ff7g2",
  "6/7ffbg54/effffdg18/7fefffag25/7ff3g150/bg13/6fff7feg10/e6fff7g18/6ffff7g36/c7fff7feff",
  "fbfefff7ffffffdg28/effffffcg41/effffeg18/eg28/bg12/dg23/dg34/bg12/effffafffffeg18/6g17",
  "/effffeffffffeffffeffffffdg23/cg33/3g13/7fffffeg27/dg25/cg23/7fff3ffffffbg12/77ffdg60/",
  "3g25/7fffff7g28/"]

/-- Packed bitset 38 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask38 : Nat := sunMask% [
  "g154/dfffffff5fff7g25/7fff7g25/7fff7g11/dg17/7g25/7g41/eg53/7g23/eg23/eg15/efffffff6ff",
  "ffffeg10/eg11/77ffffefffeg19/76ff6fefffdf7fffdg14/6ffeg14/6ffeg31/6fffffffffbfffffffeg",
  "51/bg23/3feg15/efffffff7g33/3g53/bfffff3fffffff5g197/dg11/dg35/7g41/dg29/dg23/eg11/e7f",
  "f3g14/7g41/7ff3fe7g23/7ff7g14/eg26/eg85/7g15/7g17/eg95/7fffffdff7ffffffffdffffffff7g17",
  "/7g11/7ff7g164/6ffag26/7ffffffffefcg18/6g32/bfeg11/d7ffeg361/7g21/bfffffbg65/dfffffff4",
  "fff8fffff7fffffffeg17/6fffff7fff7g25/7fff5fdg17/eg15/efffffff7fff3g59/eg23/eg44/eg14/e",
  "g20/eg17/eg10/eeg10/eg23/eg11/deg11/effffdg11/deg10/eg168/efffffeg22/76ffff7g29/7g24/6",
  "g17/6g34/7g17/eg11/eg29/effffff7ffff77ffff6g17/eg12/7g10/67g10/efffeg49/eg23/7fffff7ff",
  "f7f6fffeg29/efffffff67ff7g26/6g23/eg38/bfffff7g14/effeg14/7g11/7ff7g164/6g17/6g10/eg11",
  "/6g30/7ffff5g30/7g10/eg23/cg41/eg65/dg11/eg11/dg47/7g35/7g23/dg35/cg41/6fffff7fffff6g2",
  "3/7g45/efffffff6fff7g19/7fffdg71/df5g47/"]

/-- Packed bitset 39 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask39 : Nat := sunMask% [
  "g60/eg18/eg17/eg11/efffffeg46/dg222/effffeffffff6fffff6fffff7g16/eg11/eg11/6g35/eg24/6",
  "ffffeeg16/e6fffff6g11/7g40/6g17/bg101/7g83/7fffff7g11/5g197/dg11/dg35/7g41/dfffffdg47/",
  "eg11/66g17/7g22/7g17/77ffffe6g16/effffff7fffff6g34/eg89/7g12/eg11/7g17/7g40/b7g16/bfff",
  "ffdg18/7g22/d7fffff7g28/b7g184/bg17/eg41/efffffdg335/dg53/7g41/bg60/eg76/dfffffdffffff",
  "efffffeg82/3fffff7g41/9efffffeg28/bg101/deg11/eg28/ag168/efffff6g10/bg17/7g29/7g11/def",
  "fffbffffffeg11/7g16/bg23/eg59/eg59/eg11/eg53/eg23/7g11/6g41/67g10/dg12/6fffff7g70/dfff",
  "ffbg35/b7g167/6fffffeg11/7g58/5fffffc7g11/eg22/ag23/cg41/eg23/eg53/ag11/dg29/bg17/6g29",
  "/7g11/dfffffag47/cg29/bg23/6g77/bg23/77g17/7g16/7g41/5g12/7fffff7g28/"]

/-- Packed bitset 40 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask40 : Nat := sunMask% [
  "g154/dfffffff9g71/bfffdg85/7g101/eg11/eg11/6ffffffeg10/7g17/eg23/76ff7feeffdf7g18/6g17",
  "/6g34/2fffffffffbfffffffbg75/3g25/7g23/1fffffffff3g49/7fff3f7fff7fffffff5g197/dg47/7g4",
  "1/dg53/efff7ffffffff7ff3fffff3ffffffff7g41/7ff3fe6ff7ff7g17/6ff7g14/eg22/eg89/7g45/7g8",
  "0/7g11/7g11/7fffff7g17/7g11/7g170/bg13/bg17/eg30/eg17/effffffffbg379/7g93/5fffffff16ff",
  "9ff7ff7ffffffff7g16/6fffffffff5g13/6fff3fffffff77ff5fdg30/6g11/7ff3g11/dg11/bg35/bg23/",
  "bg11/bffeffdffeg23/eg14/bg23/9g67/bfffbfdfffdg29/dfffffffbg167/76fffffeg10/7g17/7g29/7",
  "g18/efffffeg17/7g34/7g35/7g35/77ffff6g30/7g10/67g14/7g17/7g31/eg23/7fffff7fff7f6g12/eg",
  "28/67ff7g11/7g14/6ffbg61/bg18/eg17/7g10/b7ff3g164/6g17/7g53/7ffff5ffffff7g23/7g10/a7g2",
  "2/8g41/eg77/ag11/dg29/3g17/7g35/bg59/cg29/bg17/7fffff6g77/2fff3g11/7fffffff3fff5g13/3g",
  "17/7fff7g31/bfffff5g15/7g31/"]

/-- Packed bitset 41 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask41 : Nat := sunMask% [
  "g151/dffdfffffff9bfbffbdffdffffffffbfbffffffffdfffdg13/bffffffffdfffdfffff9fbdfbffddff",
  "dfdg38/bbffff7fffffeg11/6ff7g59/dffffffff7g20/7g26/efffff7g17/7ffffffdg10/7g11/75g23/d",
  "ffff75fffffdffff7g18/7g17/7g34/2fff6fffff7fffffff2g11/3fff7fffffff7fff7feff7ffffffbf2f",
  "ff2fafffbfffffff7g14/73g25/7ff77g19/1fffffffff7g19/3g27/bf7fff7f9fff3f7fffff5g191/7fff",
  "ffdg14/7ff6g23/5fffff6ff7ffffffffeg11/effdff4ffffffff5ff4g48/7ffffefff6ffffffff3ff3fef",
  "ff7ffffffff7f7fffffffff7ff3ffff76fffffffebfbffebffaffbfbbfe3f33ff3g17/7f76g17/eg13/7g2",
  "3/eg11/6g15/7g11/7f6fffffeg23/6fffeg11/7g17/eg11/7ff7g37/1fffffffff9fdg21/dfdfff1f1fff",
  "9fbfff7f3g15/3g17/7f7fffffffff3f3g147/7g16/83ff2g13/2ff1ffffffff03fdff6ff7ef5fff7f33f3",
  "2ffbfbaf75f5fff1ff3fffffff5ffdfffffffffbfbbg14/5fdefffffffaffbag307/b3ff3f3dg34/7fff7f",
  "37f73ffdfdfff1ff3fbbffbf31f73f7ffdfffffffffbff3g25/bfffbf7fffffffff5fffffff0ff38fefff7",
  "fffffffeff5ffffffff2ffd1f6ff7ffdfff5fffffffcfff8f2ff12fffffff7ffd5fdg33/eg10/32fffffff",
  "fdffcg47/ag14/dffcff9ffaffffffffbffbffdffcg26/dg11/bffaffffffffdffdfffffffbfff9g14/bg1",
  "0/9dff9g11/dfbffffff9g10/9bffffbbff9fddg32/dfffffffbg149/77fdfffdg10/77f7g15/7f5ffffff",
  "ff55fdff7ff7ffffffff77f7ffddfdfffff5ff55f7fffff5g15/7f7g15/5f5g14/77ffffefff6fffffff7f",
  "f75g16/7ffffffffe9ff5g13/67f76fedffcfffffeff7f77f73ff7f6fffdffffffffbf76g14/5ffcffffff",
  "f63ffef77ffffffff6g13/eg23/73g16/7fff6fedg10/75ffff7bff7f6dffeffffffffbg17/dffefffffff",
  "6fff7g11/6g14/7g11/7g11/7g17/bffefffffaff3ff3fffffbfffff3g14/bffag14/7g11/3ff6g145/7ff",
  "ffffdg10/23ffff3g11/67f5ffffffff8g17/a3f3g21/3f5ff4ffdfffffffff7f3g15/7f7ffffffffa3fff",
  "fdfffffcg11/cffb9feg14/bffffffffcg23/dfffdfbfffbf9fffdfffff9g16/bg18/dfffffffaffbfffff",
  "dffdg11/93g16/33g16/7ff3ffdfffff3g11/77f7ffffffff3ffdg15/7f7g35/dffcg17/bg11/bffdfffff",
  "fffcffdffbff3fffffdffffffffdff9afffffffcfff7g41/efffffffafff3f5fffffdfff5fffffff3fff5f",
  "ffff5fffffff3g11/9ffd7f7fff7g11/7ffffdffffffff9fffffbfffff5g15/7g31/"]

/-- Packed bitset 42 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask42 : Nat := sunMask% [
  "g154/dfffffffdg69/dfffffdg67/7g71/7g47/eg23/7g59/77g10/7g71/eg17/eg39/bfefff2fefffbg23",
  "/3g49/7fffffffff7g47/bg11/3fffffff7g197/dg89/dg53/efffeffffffff3ff3fffff7ffffffff7g20/",
  "7g17/bfffffbfefff3g20/7ff6g127/6fffeg11/7g80/bg41/7g17/3g17/7g11/3g167/bffag26/bffffef",
  "ffeg17/eg11/bg23/bg379/7g27/bfffffff7g15/3g41/dfffffff4fff8fffff7fffffffeg17/6fffffdff",
  "f5fffffffcfff8f6fff2fffffff7fff5fdg497/77g17/7g16/7g29/7g24/7g17/7g34/7g29/ebg22/eg17/",
  "73ffff6g12/bg17/7g10/63g14/eg61/eg11/7fffff7bff7f6fffeffffffffbg28/6g30/7g50/bffbff7ff",
  "fffbfffff7g14/bffag14/7g11/3g166/e3g16/eg11/eg42/3ffff4g12/7g17/7g10/ebg10/cg11/cfff9g",
  "49/dfffdfffffbfdfffffffffdg43/eg11/dg47/7fffffdg29/7g101/eg27/afffffffdg53/eg23/7fff5g",
  "31/7fff7g25/dg11/5g15/7g31/"]

/-- Packed bitset 43 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask43 : Nat := sunMask% [
  "g151/dffdfffffff9ffffffdffdg19/dg17/bg12/dffffffffdffffffffdg40/bg11/eg11/7g71/7g47/eg",
  "23/7ffffffdg10/7g12/dg28/75g10/7g71/afffefffff7fffffffag11/bg27/bfafff6fafffbg349/dg89",
  "/5g53/eg12/bffbg35/effffffffbffffffffbfffffffefffbffbg88/6g27/7g31/6fffeg350/3ffag25/a",
  "fffffefffefffffffb3ffbfffffeff7ffffffffbg20/bg28/ag353/7fffff3g17/bfffff7fffff7g65/4ff",
  "fffffff7fffffffeg17/efffffdfff5fffffffcfffcf6fff6fffffff7g486/7g16/77g17/7g28/77g16/7g",
  "24/7g17/7g17/7ffffffffefffffff7g29/edffdg14/7ffffefffcfffffefffffff73ffff6fffdffffffff",
  "bg17/5g10/63fffff7g64/7fff7feg11/7g11/6dffeffffffffbg17/dg10/6g15/eg14/7g41/bffffffffa",
  "ff3ff7fffffbg20/bg17/7g167/dg10/23g16/6g11/8g47/5g12/7g17/7g10/abg10/cg15/9g49/dfffdfb",
  "g59/ag11/dg29/37g22/dfffff3g11/77g10/7g18/7g82/cg89/eg23/3g17/3g33/7g13/9g11/5g47/"]

/-- Packed bitset 44 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask44 : Nat := sunMask% [
  "g154/dfffffffdfffffbfffdg59/dfbg143/7g47/eg23/7g17/7g41/7g11/7g71/6fffffffff7fffffffbg",
  "39/bg11/bg49/7g299/dg17/6g29/eg23/eg17/cg53/eg15/bfeg51/bfffffbfefffbg119/7g31/7g33/eg",
  "11/7g307/cfffag31/eg21/eg11/bfffffffdg15/bg17/eg325/3g35/7fff7g23/bfffff7g17/3g41/5fff",
  "ffff5fffffffff7g25/efffffffff5fffffffcfff8f2fff2fffffff7fff7fdg45/2g11/cg65/cfffffbg11",
  "/bfffffcg41/ag11/dg11/9g61/dfffffbfffbfdg33/dfffffffbg167/7g53/dg11/5g77/7g53/eg17/7ff",
  "fff6g41/6g15/6g13/eg47/eg11/7fffff7fff7f6fffeg29/efffffff6fff7g11/6g65/ag11/bfffff3g17",
  "/eg193/eg77/dg41/ag11/cg15/9feg47/dfffdfbfffbg11/bg35/dfffffffag11/dg11/dg17/3g23/dg29",
  "/bg59/cg17/bg11/bg35/dfffbg11/7g41/efffffffafff7g11/7fffffff7fff5fffffdfffffff3g21/7g2",
  "5/dfffffbfffff5g15/7g31/"]

/-- Packed bitset 45 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask45 : Nat := sunMask% [
  "g154/dfffffffdffbffbfffdg10/bffffffffdg17/bffffffffdg12/dfbffdg44/bg11/eg11/7g71/7g20/",
  "7g26/eg23/7g17/7g41/7g11/7g71/7fffeg13/ag39/bf2fffffefffbg49/7g299/dg17/eg29/eg23/effd",
  "ff4ffffffff5ffcg53/eg17/eg47/eg11/eg83/eg11/6g35/eg23/6fffeg29/eg52/3g35/dg17/3g47/3g1",
  "64/efffag25/efffffefffeg11/bfffffeg35/bg17/eg325/3g35/7g29/7ff7ff7g41/bg23/4fffffeg11/",
  "eg11/effddfefffffdg11/cfffdf6ffdefffffff7ffdg521/7g11/dg23/dfffffdg11/5g35/7g32/7g20/7",
  "ffffffffeg23/eg17/7fffff6g14/7g26/6g15/eg13/eg41/7fffffeg23/6g33/efffffff6g15/eg65/ag1",
  "1/bfffffbg17/eg325/cg14/b9feg14/bg32/dfffdfbg59/ag11/dg11/dg17/3g23/dfffff3g11/7g32/7g",
  "56/bg11/bg11/cffdffbffbfffffdg11/dffffffffeg45/eg31/7g17/3g47/dfffffbfffff5g47/"]

/-- Packed bitset 46 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask46 : Nat := sunMask% [
  "8efaffffffff0cfff565fef544fef5g12/14faf5f6faf726faff06fff5f4fafd26fafffcfaf7f6faffffff",
  "ffc4faf5ccfefd0ffafff4fef526faf7f7fbf596faf5g12/646cf48cfffd647ff4444cf4ffffff258ffcfc",
  "88fcff2af6f6faff0508f4f408f4373ffffc08f6662affffffff84f8ff44ccf48f08f6f62af68408f4f408",
  "f4g12/8e88ff444cfe0ffffcffffff555dfdffffffac8ffcbeaffef66afeaeeaff1519fdf40fff272afe1f",
  "19ff662fffffffff84f9fc6feefe0f2cfefc0bfc8c88fcf408fcg13/e8fff666ff60cfff4ffffff444ff4f",
  "fffff240ff41e0ff4f73ff62e7fff8c8ffcf40ff4266fff0c0ffe662fffffffff84ffff44cff40f0ff6ff0",
  "fff040ff4fc0ff4172ff5ffffffaefaff4c6cf40cfff46c7cf4g12/2c3ff41f2ff4fe2af6ffffff0c28f4f",
  "fa8ffffffff1f3ff76e2affffffff9cf8f4ffffff0f28fffc3bf4aca8fcff28f61e38f4ffffffaefbff66f",
  "ffe0cfff4e47ff4445ff4fffffff41ff41419f5f73bf6ffffff0699f4f439f5273bf6fc1fff663bg14/ccd",
  "dfc0ff9f6f41bf4465df4f419f4163ff4ffffff9fdbffccecfcccfffeecfefcccccfcfffffffefffc9c8cf",
  "cfeaefeaefafffc8ffcfd8afcfeaafe8f88feeeaaffffffff8cf8fcccccfc8f88feffffff8e88fcfc88fc9",
  "ea8fcffffff8f88ff676ef60dfff4757df5454ff4fffffff54ff45508f4f73bf7676aff1548f5f5f9f5272",
  "bff2d08f6g12/a7fffe45ccfc1f0af6f51afc3519f5f72af61728f4g12/455cf64cfff6657ff6444ff6fff",
  "fff640ff6f408f7feaafeffffff6588fffc88fe666ef65d19f7f62affffffffcff8f6ccccfe4f08fefc4ff",
  "6cff8f6f429f65628f7ffffffce89ff444cf42efff6647cf4ccfcffffffff373ff71408f4ffffff266aff0",
  "40cf7f44cf4362af70c8cf6662affffffff96f8f444ccf4fffffffc0af4444ef4f448ff56fcf4ffffff8e8",
  "8ff4f4cf4fefff4f57df5g18/54cff4fe2aff666fff444cfcf519f5262af60c89f666faffffffff84f8f44",
  "4cff41f08f6f4faf4048afcf688f5fea8fcffffff8efbffe67ff6fcfff4ecfffcc45ff6ffffffac1ff4d55",
  "ff4f63bf6ffffff84fbf6f51bf4a63bf79f3bf7g12/aefbfed5dff58f3bf6f41bf4c41bf4f41bf4963ff4f",
  "fffff8e88ffc4ccf4aefff6e4fcf6dcccfcffffffa48ff49488f4f6aaf6a6eafffffffff688ffb7bff78cc",
  "8f6efaafffffffffefafed4ccf4cf88f6fcfaf4fffffff48ff496a8fcffffffdfdfff5d7dfd3fffff7f7df",
  "fdd5dfdffffff3fffff9d1ffdff3bff3ffbff1d19fdfd1bfd3f3bff1f19ff7f3bffffffffddfffdfdddfd5",
  "ffdfffd1bfdfffffffd19fd1f3fffffffffbf99ff555dff1dffff757ff57f5df5ffffff351fff9f9dfdffb",
  "fff377bff151bf5f519f7373g10/73bffffffff9ff9f5ddddfd1f19fff51bf59519f5ffffff3739f5fffff",
  "f8e88ff445cf40cfff4647df4g12/ad8ffc1409f4f62af626faff040ff4fc0ffc266ff6cfccfe662afffff",
  "ffffefafe44ccf46ffefef40af40408f4f708f41628f4ffffff9f88fffdcffc9dfffcfdfffcdddcfefffff",
  "ffdcffc9d88feffeafebfeafffdccfcffffffbfbbff9d88feffaeffffffff9ff8feddccfc9f88fffd8bfcd",
  "dccfcfd88fc9fb8fcffffff8e8affc64ef40cfff4g18/240ff4144af4feaffe266aff040afcff3bf7262ef",
  "6ffffff66feffffffffc4faf444ceff4f0af6ff0af44c0afcf40aff162af4g12/444df40cfffd657cf4f44",
  "cfcffffff242ff41408f6ff2af62eeaff0408f4ff19f5362af60c88f6g12/94f8f4ffffff8f8afefffbf44",
  "44cf4f73bf7162af4ffffffff99ffff4dfcfffffcfffdfcff5dfeffffffff2ffcffffffff2bfeff6fffff8",
  "ffcff09fcff2ffeff89feff2bg11/bffffedg10/0bfcff89ffff09fcff29ffffffff8e8cffcfcdfe8cfffc",
  "e47cf4f44ef4ffffffaf0ff4fffffff66af6ae6aff8408f4f4acf6a72afe9d19f7f62effffffffc4fcf4d4",
  "ccf48f08f6f40af4f408f6f608f49ea8fcffffff8e8affccdcfeccfffcecfcfcffcefcffffffbd9ffd9c88",
  "fcfeaafeaeeafffcc8feffccfcaeafff8f88fefffaffffffff8cf8fefcccfe9fc8ffffffff8c9ffcfc88fc",
  "9ef8fcffffffdfbfff5d5dfd5dfff57f7df55dfdf5fffffffd9ffdfffffffffbf77f7fff5d59f5fd19ff7f",
  "3bf7dd99ff7f7fffffffffddf9f55ddff55f19f7fd1bf55d1df5fd1ff5ff39f5ffffff9e88ff544eff3eff",
  "f7f47ef4f44efffffffff40ff61f0af4f62af63f6aff3488f4f4f8f4362bf6dc08f6762affffffff97f9f5",
  "55ddf51f28f6f44ef41428f4f45cf51f3bf5ffffff8e88ff664cfc0cfffcffffff444cfcffffff266ffe14",
  "48fcff3bff26faff0408fcf488fe26aafe8cf8fe662bfffffffff6f8fc54cffc4f58fefc0afc0448fcf40c",
  "fc5739fdffffff9ffbff5d5ffffdg10/555ff7fffffff55ff7171bf7f73bffbffbfffffffff51bf7b73bf7",
  "1d1bff777fffffffff95fbfff5dff75f5ff7f73bf735fff7f51bf7g18/cccdfcfcfffcfffdfdccfdfcffff",
  "ffefcffc9f89fcfeabfeffffff8c8dfcfc89fcaeabfe9d99ffefabfffffffffcfbfceeeffe8f89fefceffc",
  "8c89fefddffdg12/8ff9ff454cf60ffff4757df5e54cf4ffffff272ff61519f5f72af6277aff8d88fcff2e",
  "f6273ef69d99ff672afffffffff5f8f4cdccfe0ffef6ff0af4276afff50cf5372cf4ffffff8ef8fff4fcf4",
  "0efff5g18/24fff4fcf8f4f6fbf6f7ffff0ff8f4ffffff27faf60cf8f6g12/84f8f444fcf40ff8f7f4faf4",
  "4ffcf5f4f8f516f8f6fffffffe8fff7f4ff65ffff4757ffd744ff4fffffff40ff4fffffff62ff6366fff1f",
  "0ff4f40ff4373ff71cfff6feg10/9ffff4d4fff49fcffef44ffc140ff4f51ff5g12/"]

/-- Packed bitset 47 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask47 : Nat := sunMask% [
  "8efaffffffff0cfff564fef544fef5g12/14faf5f6faf726faff04fff5f4faf526faf7fcfaf7f6faffffff",
  "ff84faf5ccfefd0ffaf7f4faf526faf7f5fbf516faf5g12/444cf48cfffc647ff4444cf4ffffff240ff4fc",
  "88fcff2af6f6faff0408f4f408f4373bf7fc08f6662affffffff84f8ff44ccf40f08f6f62af60408f4f408",
  "f4g12/8e88ff444cfc0ffffcffffff555dfdffffffac8ffcbeaffef62afeaeeaff1519fdf40fff262afe1d",
  "19ff662fffffffff84f8fc6feefe0f08fef40afc8c88fcf408fcg13/e8fff666ff60cfff4ffffff444ff4f",
  "fffff240ff4140ff4f62ff6266fff8c8ffcf40ff4262fff0c0ff6662fffffffff84ffff44cff40f0ff6ff0",
  "fff040ff4f40ff4162ff4ffffffaefaff4c6cf40cfff46c7cf4g12/2c2ff41f2ff4fe2af6ffffff0c28f4f",
  "fa8fcffffff1d3ff76e2affffffff8cf8f4ffffff0f28fffc2af48ca8fcff28f41e28f4ffffffaebbff667",
  "ff60cfff4647df4445df4fffffff41ff41419f4f63bf6ffffff0419f4f419f4263bf6fc1fff663bg14/ccd",
  "dfc0ff9f6f41bf4445df4f419f4163ff4ffffff9f99ffccccfc8cfffcecfcfcccccfcfffffffcfffc9c88f",
  "cfeaafeaeeafffc8ffcfc88fcfeaafe8c88feeeaaffffffff8cf8fcccccfc8f88feffffff8c88fcfc88fc9",
  "ea8fcffffff8f88ff676ef60dfff4757df5454ff4fffffff50ff41508f4f73bf7276aff0508f4f5f9f5272",
  "aff0d08f6g12/a7fff645ccf40f08f6f50af41519f5f72af61728f4g12/444cf64cfff6647ff6444ff6fff",
  "fff640ff6f408f6feaafeffffff4408fffc88fe666ef65d19f7f62affffffffcff8f6ccccfe4f08f6f40ff",
  "64ff8f6f408f65628f6ffffff8e88ff444cf42efff6647cf4ccfcffffffff373ff71408f4ffffff266aff0",
  "408f4f44cf4262af60c08f6662affffffff84f8f444ccf4fffffff40af4444cf4f408ff56fcf4ffffff8e8",
  "8ff4f4cf4fcfff4757df5g18/544ff4f62aff666eff444cf4f519f5262af60c08f666faffffffff84f8f44",
  "4cff40f08f6f4faf40408f4f408f4fea8fcffffff8efbffe67ff6fcfff4ecfffcc45ff4ffffffa41ff4d45",
  "ff4f63bf6ffffff84fbf4f41bf4a63bf69d1bf7g12/aefbfed5dff58f1bf6f41bf4841bf4f41bf4963bf4f",
  "fffff8e88ffc4ccf4aefff6e4fcf4ccccfcffffffa48ff49488f4f6aaf6a6eafffffffff488ffb7bbf78c8",
  "8f6efaafffffffffefafec4ccf48f88f6f4faf4fffffff48ff496a8f4ffffffdfddff5d5dfd3fffff7d7df",
  "d5d5dfdffffff3fffff1d1ffdff3bff3f7bff1d19fdfd19fd3f3bff1d19ff7f3bffffffffddfdfdfdddfd5",
  "ffdfffd1bfdfffffffd19fd1f3ffdffffff9f99ff555dff1dffff757df55f5df5ffffff351fff9d99fdffb",
  "bff377bff1519f5f519f5373bf7ffffff773bffffffff9ff9f5ddddfd1f19f7f51bf51519f5ffffff1739f",
  "5ffffff8e88ff444cf40cfff4647cf4g12/ac8ffc1408f4f62af626faff040ff4f40ff4262ff6cfccfe662",
  "afffffffffefafe44ccf44ffcf6f40af40408f4f408f41628f4ffffff9f88ffddcffc9dfffcfdfffcddccf",
  "cfffffffdcffc9d88fcffaafebfeaffddccfcffffffbfbbff9d88feffaaffffffff9df8fcddccfc9f88fef",
  "d8afcddccfcfd88fc9fa8fcffffff8e8aff444ef40cfff4g18/240ff4140af4feaffe266aff040af4f73bf",
  "7262af6ffffff66feffffffff84faf444ceff0f0af6ff0af4040af4f40aff162af4g12/444cf40cfff4647",
  "cf4f44cf4ffffff240ff41408f4ff2af6266aff0408f4ff19f5262af60c08f6g12/84f8f4ffffff8f88fef",
  "ffaf4444cf4f73bf71628f4ffffffff89ffff4dfcfffffcff7dfcff4dfcffffffff0ffcffffffff2bfeff6",
  "bffff0ffcff09fcff2bfeff09feff2bg11/bfeffcdg10/0bfcff09ffff09fcff29ffffffff8e88ffcf4cf4",
  "8cfff4e47cf4f44cf4ffffffaf0ff4fffffff62af6a66aff8408f4f408f4a62af69d19f7e62affffffffc4",
  "fcf4c4ccf48f08f6f40af4f408f4f408f49ea8fcffffff8e88ffccccfc8cfffcecfcfcffccfcffffffbd9f",
  "fd9c88fcfeaafeaeeafffc88fcffccfcaeaffe8f88feeefaffffffff8cf8fcfcccfc8f88feffffff8c8ffc",
  "fc88fc9ef8fcffffffdf9fff5d5df55dfff57d7df55dfdf5fffffffd9ffdfffffffffbf77f7fff5d19f5fd",
  "19ff7f3bf7dd99ff7f7fffffffffddf9f55dddf55f19f7fd1bf55d19f5fd1ff5ff39f5ffffff9e88ff544c",
  "ff3efff6747cf4f44cfffffffff40ff41f08f4f62af63f6aff1408f4f4f8f4362af61c08f6762affffffff",
  "95f9f555ddf51f08f6f44ef41408f4f44cf41739f5ffffff8e88ff444cfc0cfffcffffff444cfcffffff26",
  "2ffe1408fcf73bff26faff0408fcf408fc262afe0cf8fe662afffffffff4f8fc44cffc0f08fef40afc0408",
  "fcf408fc1739fdffffff9ffbff555ff7fdfff7ffffff555ff7ffffff755ff7151bf7f73bf7bffbffffffff",
  "f51bf7373bf71d1bf7777fffffffff95fbf7f5dff75f5ff7f73bf715fbf7f51bf7g18/cccdfcfcfffcfdfd",
  "fdccfdfcffffffefcffc9f89fcfeabfeffffff8c89fcfc89fcaeabfe9d99ffeeabfffffffffcf9fceeeffe",
  "8f89fefccffc8c89fcfd9ffdg12/8ff8ff454cf40dfff4757df5454cf4ffffff272ff61519f5f72af6276a",
  "ff8d88fcf72af6272af69d99ff672afffffffff5f8f4cdccfc0ff8f6ff0af4272afff508f41728f4ffffff",
  "8ef8fff4fcf40cfff4g18/24fff4f4f8f4f6faf6f6ffff0ff8f4ffffff26faf60cf8f6g12/84f8f444fcf4",
  "0ff8f6f4faf44ffcf4f4f8f416f8f4fffffffe8fff5f4ff41ffff4757ff5544ff4fffffff40ff4fffffff6",
  "2ff6366fff1f0ff4f40ff4373ff71cfff6feg10/9ffff454fff49f8ffef40ff4140ff4f51ff5g12/"]

/-- Packed bitset 48 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask48 : Nat := sunMask% [
  "ceg16/67ffff4g18/eg10/efffff4g18/efffff7g16/ceffffdg12/eg11/6g16/7g11/eeffff47g10/eg18",
  "/7ffffcg18/efffff7g22/cg36/efffffeg17/7g11/efffffeg11/efffff7g23/7g59/effffeeg16/eg11/",
  "eeg16/eeg23/eg22/efffffeg11/eg23/eg17/6g41/6g17/7fffffeg23/4g11/eg11/7g11/eefffff6g17/",
  "7g34/5g18/effff77g16/dfffffcg11/c6g22/dffffffeg11/effffdg12/efffffeg10/effffffeg16/eg4",
  "1/ceg11/eg10/dg23/6g29/efffff5g17/7g23/cfffff7g41/77g11/7g16/7ffffff7g16/77g23/7g16/df",
  "ffff5g11/dg11/7g18/7g11/eg23/7g11/7fffff7g23/7g47/6g10/ceg41/eg10/eefffffeg16/7g23/cef",
  "fffdg11/ceg124/dfffffdg35/cfffffdg29/eg17/eg29/eg23/eg35/dfffff5g11/7fffffdg11/7g71/5g",
  "23/7g17/dg95/dg17/dg23/dffffff6g11/7g16/effffff6g16/66g16/eg23/ceffff6g11/cg47/dg95/dg",
  "23/deffffd7g29/efffff6g11/effff67g22/67g17/effff4g11/deg10/77g16/6g11/6g24/eg16/5g17/6",
  "eg41/eg10/7eg154/cg24/7g10/eg17/eeffffc6g23/7g22/eg12/6g22/cfffffcg11/eg35/eeg22/eg24/",
  "effffdg24/eg10/dfffff5g17/5g59/7g17/dg42/effff5g12/6g17/eg22/77g46/5g179/dg23/dg18/7g4",
  "0/77g17/7g47/eg53/eg59/eg22/dfffff6g47/eg29/6g17/cg17/eg23/dg35/6g23/dg17/6g23/dg17/cg",
  "11/7g12/eg17/7g17/eg17/6g23/eg64/"]

/-- Packed bitset 49 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask49 : Nat := sunMask% [
  "g18/6g24/eg10/efffff7g18/efffff7g17/eg17/eg11/7g28/eeffff7g11/eg42/efffff7g83/7g11/eff",
  "fffeg137/eg41/eg124/7g108/7g34/7g23/77g35/7g41/eg17/efffffeg10/eg66/eg46/6g29/eg23/7g2",
  "3/eg77/7ffffff7g16/77g23/7g46/7g30/eg23/7g11/7g77/6g88/7g293/eg390/6g16/76g269/7g40/eg",
  "102/eg16/7g17/eeg41/eg10/7g180/7g10/eg17/eeg256/7g59/7g119/77g269/7g40/77g119/eg166/eg",
  "95/6g41/6g53/7g66/7g88/"]

/-- Packed bitset 50 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask50 : Nat := sunMask% [
  "g18/6fffff6g18/eg10/efffff7g18/efffff7g35/eg40/efffff6g11/eg108/eg23/7g11/efffffeg11/e",
  "g89/eg77/eg82/6g41/7g90/7g17/7g34/7g23/77g35/7g41/eg17/efffffeg10/eg66/eg46/6g53/7g23/",
  "eg47/77g11/7g16/7g23/7g24/7g46/7g18/7g11/eg178/eg47/eg239/eg29/eg354/7g52/7eg41/eg185/",
  "eg35/efffffeg11/effff7g23/67g35/eg10/77g16/7g11/6g24/eg34/6eg41/eg10/7eg179/7g29/eg65/",
  "6g40/eg59/eg89/7g59/7g78/7g352/77g17/7g190/6g77/7g17/eg77/6g41/6g53/7g30/7g35/7g88/"]

/-- Packed bitset 51 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask51 : Nat := sunMask% [
  "g43/eg35/efffff7g47/6g34/7g144/7g17/eg41/7g137/eg124/7g47/eg60/7g34/7g23/77g35/7g76/eg",
  "113/6g29/efffff7g17/7g23/efffff7g71/7g23/77g23/7g46/7g30/eg35/7g29/7g47/6g64/eg47/eg26",
  "9/eg390/eg16/76g16/eg29/6g222/eg11/eg28/77g17/effff7g78/eg35/eg53/eg208/eg53/eg168/eg3",
  "4/7g59/7g857/6g53/7g30/7g35/6g88/"]

/-- Packed bitset 52 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask52 : Nat := sunMask% [
  "g19/7g23/eg35/efffff7g82/5g83/dg78/eg11/eg29/7g137/eg124/7g17/7g29/6g60/7g53/efffff7g3",
  "5/7g76/eg113/6g35/5g17/7g23/efffff7g71/7g23/7g24/7g16/dfffff5g23/7g30/eg113/6g64/eg47/",
  "cfffffdg137/dg125/eg77/7fffffdg11/7g95/7g113/dg60/7g58/eg23/eeffff6g59/dg162/eg11/efff",
  "f7g23/77g17/effff5g78/eg35/eg53/eg208/efffffdg47/eg53/eg35/eeg22/eg54/eg34/5g59/7g17/d",
  "g149/dg203/dg347/7g137/6g53/7g30/7g35/7g88/"]

/-- Packed bitset 53 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask53 : Nat := sunMask% [
  "cefag14/67ffff4efff5g12/9eg10/67faff2ffff7g13/efaf7f7g10/c6faffffffffaffafff7fff5f6fbf",
  "7fffffdg20/7df79g11/4f6cf6ffffffffcfffffdffefffffffffag25/e6f7effffffff9ff8ffefeef6af7",
  "ef6ff6af6ff4df6ff6ff6g12/eefeg34/cffdfefffeffffffefeg40/6ffffefeefe7ffefffecffeffdffcf",
  "fcefcg13/e8ffffeeffebffffdffffffeeeffeffffffbf8ffdbefffeffffffag23/eefffeefeg10/effffe",
  "ecffceffffeffafffffcffcffcffcbfbffdffffffeffaff7f6ff6bfffff6f7ef7g12/3f3ff7bfbg15/2ffa",
  "f6g20/7fffffffffbffaffffffff6f7effff3bffffabfeff6ff6bf3bf7fffffffefbfff6fffffffffef77f",
  "f4f67ff4ffffffff1ff5ff9g17/bbf6g13/efffff77g17/ddfcfffbf6f61bf4f65df4ff7ff7f63ff6fffff",
  "fdfdffffefcfdcffffffefefcg17/ddedffeg30/effefeefeeg11/effcecdfceffefefffffffecdfcffcdg",
  "14/dfecffff6efeefffff7f7df54feff4ffffffff4ff5dfdfffffffff7f7fffff5cf7g30/efffffcfccfc7",
  "f7ef6ff5efcfffdf5fffefeg18/5f5df7ffffff777ff77f7fffffffff775ff7ff9g15/7f99g14/7ffbf7f7",
  "7g12/bffdfdfff7f3bffff7ff7fff9f7ff7dff773bf7ffffffdf9fff575ff5effffeffffffceg16/df9ffc",
  "g12/5f1ff7g17/6g32/5ff5f65ff4ff5fff56fff4ffffffcf8fffff4dg32/dfdfffffffff676fffcf5dg32",
  "/97f9ffc7cfff3f3bfff7fbffff8bffffcdffffefffffffffdffbffff7ff7fffffdffffffff7ff7fffffff",
  "f3ffddffffdg12/9ffbf7g30/bffbffdffff5bf3bf7ff3bg10/7ff5bf3ffdffffffdff9fffffff6affffee",
  "ffdg14/bfffff9ffffcffffffeg28/7eg14/bffdffdfcfffbf6fffbf4g11/7dffffcffffffdfdffffffdfd",
  "bfffff7fffffdf7dfdg24/3ffbff1f1bg17/bg14/dfffffffdffdffffffff3bg10/5dfd5f3g11/bbffdfff",
  "ff9g10/dfffdfdffffffff9fff9f9ffdg12/9f9bg32/9ff9ffdfddfdbfbbffff9bfdff99fdffffffbfbbfd",
  "ffffffce8aff575effag23/bf8fff9f9g15/2f1g15/effeffefeg15/e6feff6g13/0fffff4cffb6aag16/d",
  "ffdfffffdfffffddffdg13/ddg11/bffbfffffdg17/bg14/9ffbffdfddfdffbbffffbbfdffddfdffdffd9f",
  "bbfdfffffffeeaffd7fff5fffffdg19/7fff79edffcffffff377aff3f5afeg18/77feffffffffdefeffdec",
  "eff7ffaf6ff4af5fe5fffff4eff166af4g12/76efff9fffff67fdfef6effcfffffff7bffd9edffeg30/6ef",
  "ag14/97f9ffffffffafbafefffffff6cdfcffffff1efafcfffffffff9ffffddfefffffefffdfcff7g29/7f",
  "ffff9ffeg20/7g29/1bfcff99ffff7ffeff7bfffffffffe9cffffffff9ffffcfffffff6eef4ffffffbf8ff",
  "5g14/7effbf7af6g15/bffff6effffffffdefcffdefcfcbfbffef62ff4f62bf6ffcefcdfeefcffffffef8a",
  "ffffddffeffffceffcfcg12/bfbffffedffcffffffafeag20/effffeg12/befafffeecfebffbg16/ccfcbf",
  "fbfdffffffdfbfff7f7g15/7g13/9ffdg18/5f5ff7g18/7f7fffffffffdfffffffdffd7f3ff7ffffffff1f",
  "f5ffdffdff3ff5ffffffdfccffdf4efffffffff67ef5g13/75ff7df9ffcffffffbfeaffbfbafeg15/afeg1",
  "2/9ff9ffffffffbf3bf7f64ef4f72df4ff7df5df3bf5g158/5g15/577ff7fffffff7fff79f9fffffffffbg",
  "41/97fffff7dg10/77ff7ffffffff5ff7g19/efdfdfffffdfffdfdcefdfdffffffffcffdbfbg15/afbg18/",
  "bffefeg10/efbffeeefffeffffffeeffffe99ffffdffdg12/cff9ff5f5cfeffffff7f7ffdg12/3f3fffbfb",
  "fffffffff2f7effffdcfeg18/7f7eg11/8ffcfdcfeffffffff3afeff7bffff5cfd7ffefcffffffcg10/48f",
  "fffdg18/3ffff7fffffcg12/0ffffeg12/6ffff6g18/eg10/7g11/5fffff71ffff6g12/7f7ff7dffffd777",
  "ffd7f7ff5fffffff71ff5g12/777g21/7ffff7g12/9fffffdfffffbffffff7fffdffffffffdff5g12/"]

/-- Packed bitset 54 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask54 : Nat := sunMask% [
  "cefag14/67ffff46fff5g12/9eg10/67faff2ffff7g13/efaf7f7g10/c6faffffffffaffafff7fff5f6fbf",
  "7fffff5g20/7df79g11/4f6cf6ffffffffcfffffdffefffffffffag25/66f7effffffff9ff8ffefeef6af7",
  "ef6ff6af6ff4df6ff6ff6g12/eefeg34/cffdfefffeffffffefeg40/6ffffefeefe7ffefffecffeffdffcf",
  "fcefcg13/e8ffffeeffebffffdffffffeeeffeffffffbf8ffdbefffeffffffag23/eefffeefeg10/effffe",
  "ecffceffffeffafffffcffcffcffcbfbffdffffffeffaff7f6ff6bfffff6f7ef7g12/3f3ff7bfbg15/2ffa",
  "f6g18/7f7fffffffffbffaffffffff6f7effff3bffffabfeff6ff63f3bf7fffffffefbfff6fffffffffef7",
  "7ff4f67ff4ffffffff1ff5ff9g17/bbf6g13/efffff77g17/ddfcfffbf6f61bf4f65df4ff7ff7f63ff6fff",
  "fffdfdffffefcfdcffffffefefcg17/ddedffeg30/effefeefeeg11/effcecdfceffefefffffffecdfcffc",
  "dg14/dfecff7f6ef6efffff7f7df54f6ff4ffffffff4ff5dfdfffffffff7f7fffff5cf7g30/efffffcfccf",
  "c7f7ef6ff5efcfffdf5fffef6g18/5f5df7ffffff777ff77f7fffffffff775ff7ff9g15/7f99g14/7ffbf7",
  "f77g12/bffdfdfff7f3bffff7ff7fff9f7ff7dff773bf7ffffffdf9fff575ff5effffeffffffceg16/df9f",
  "fcg12/5f1ff7g17/6g32/5ff5f65ff4ff5fff56fff4ffffffcf8fffff4dg32/dfdfffffffff676fff4f5dg",
  "32/97f9ffc7cfff3f3bfff7fbfff78bffffcdffffefffffffffdffbffff7ff7fffffdffffffff7ff7fffff",
  "fff3ff5dffffdg12/9ffbf7g30/bffbffdffff5bf3bf7ff3bg10/7ff5bf3ff5ffffffdff9fffffff6affff",
  "eeffdg14/bfffff9ffffcffffffeg28/7eg14/bffdffdf4fffbf6fffbf4g11/7dffffcffffffdfdffffffd",
  "fdbfffff7f7fffdf7dfdg24/3ffbff1f1bg17/bg14/dfffffffdffdffffffff3bg10/5dfd5f3g11/bbffdf",
  "ffff9g10/dfffdfdffffffff9fff9f9ffdg12/9f9bg32/9ff9ffdfddfdbfbbffff9bfdff99fdffffffbfbb",
  "fdffffffce8aff575effag23/bf8fff9f9g15/2f1g15/effeffefeg15/e6feff6g13/0fffff4cff362ag16",
  "/dffdfffffdfffffddffdg13/ddg11/bffbfffffdg17/bg14/9ffbffdfddfdffbbffffbbfdffddfdffdffd",
  "9fbbfdfffffffeeaffd7fff5fffffdg19/7fff79edffcffffff377aff3f5afeg18/77feffffffffdefeffd",
  "6ceff7ffaf6ff4af5fe5fffff4eff166af4g12/76efff9fffff67fdfef6effcfffffff7bffd9edffeg30/6",
  "efag14/97f9ffffffffafbafefffffff6cdfcffffff16fafcfffffffff9ffffddfefffffefffdfcff7g29/",
  "7fffff9ffeg20/7g29/1bfcff99ffff7ffeff7bfffffffffe9cffffffff9ffffcfffffff66ef4ffffffbf0",
  "ff5g14/7effbf7af6g15/bfff76effffffffdefcffdefcfcbfbffef62ff4f62bf6ffcefcdfeefcffffffef",
  "8affffddffeffffceffcfcg12/bfbffffedffcffffffafeag20/effffeg12/befafffeecfebffbg16/ccfc",
  "bffbfdffffffdfbfff7f7g15/7g13/9ffdg18/5f5ff7g18/7f7fffffffffdfffffffdffd7f3ff7ffffffff",
  "1ff5ffdffdff3ff5ffffffdfccffdf4effbffffff67ef5g13/75ff7df9ffcffffffbf6affbfbaf6g15/afe",
  "g12/9ff9ffffffffbf3bf7f64ef4f72df4ff7df5df3bf5g158/5g15/577ff7fffffff7fff79f9fffffffff",
  "bg41/97fffff7dg10/77ff7ffffffff5ff7g19/efdfdfffffdfffdfdcefdfdffffffffcffdbfbg15/afbg1",
  "8/bffefeg10/efbffeeefffeffffffeeffffe99ffffdffdg12/cff9ff5f5cfeffffff7f7ffdg12/3f3fffb",
  "fbfffffffff2f7effffdcfeg18/7f7eg11/8ffcfdcfeffffffff3afeff7bffff5cfd7ffefcffffffcg10/4",
  "8ffffdg18/3ffff7fffffcg12/0ffff6g12/6ffff6g18/eg10/7g11/5fffff71ffff6g12/7f7ff7dffffd7",
  "77ffd7f7ff5fffffff71ff5g12/777g21/7ffff7g12/9fffffdfffffbffffff7fffdffffffff5ff5g12/"]

/-- Packed bitset 55 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask55 : Nat := sunMask% [
  "dg17/6fffff6g17/deg10/6fffff6g18/efffff7g29/7fffffeg30/7ff7g12/7feg11/effffffffeg38/7g",
  "100/efffeg56/eg11/effffffffeg20/bffffeeffeg12/eeeffeffffffffbg15/eg24/eg22/efeffcfffff",
  "fffaffffffffcffffffffbg17/6ff6ffffff6f7ff7g36/6ffff6g50/3fffffbffeffffffff3ff7g13/7g17",
  "/7g12/bg46/77g20/dfffffff73ff7f77ff5fffffff73ff7ffffffdffffffefffdfffffffeg22/defffeg3",
  "0/eg24/eg17/efffcg18/dfffffff7g15/6feffeffffffff6ff7dg11/7f7g45/dfeffcffffffff7ffcffff",
  "f5g26/7ff7ffffff777ff7g12/777ff7g18/7g24/77g15/dg13/7ff7fffff7ffffff7f3ff7ffffffffbfff",
  "f77ff5g35/cg35/7g32/7ff5g17/5ffffffdfbfffff6g33/dg11/6f7fffcg41/c7eg10/7g28/dfffffff7f",
  "f7g26/3g63/dffffdffffffff7g17/3ffdg17/7g30/dg11/eg28/7eg17/dg16/7g12/dg11/dg115/bg15/d",
  "fbg15/dg100/dg17/dg11/dffffffdfffffdf7g51/7g25/eg35/6g11/eg20/dg30/dg59/dffffdffffffff",
  "bg15/dfbffdg47/7defffcg12/7ffffeg18/7g31/7ffffeg10/7f7g16/6efffffffff67g18/bfffdeg34/6",
  "eg41/6effefffffffefffdg17/eg44/7g29/7g29/3ffeffbg11/7g34/6effeg26/7ffffffffeg20/6g20/e",
  "ffffffff7ffcf6fffeg36/eg28/cffffffefeg21/eg25/effeg29/dffffffffbg21/7g13/bg21/5ffff7g1",
  "8/7f7g20/dg26/7ff7g12/df6g10/67ff7g18/dffffeffffffffeffffffffeg49/76ff6ff2ff6ffffffdf3",
  "ff7g158/7g28/7fff7g61/7g11/77ff7g31/efffdg13/eg12/eg47/eg29/efffffbg27/df7g29/3g15/6f7",
  "g27/7f7g15/cg13/3fffff7g32/6g24/7ffff7g18/4ffffeg12/6ffff7g41/5ffffff5ffffeg17/7ffffff",
  "f7g17/7bg16/7g27/7g35/dg24/"]

/-- Packed bitset 56 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask56 : Nat := sunMask% [
  "g24/6g18/eg10/7fffff6g18/efffff7g35/eg30/7ff7g14/6ff7ffffffffeg47/7g23/7ff7ffefffff6ff",
  "7g72/efeg45/efeg11/effffffffdg25/efffeg12/eeeffeffffffbfeffffeg10/eg24/efffeefeg15/eee",
  "ffcfffffeffafffffeffcffffffbfbffdg26/7ff7g12/bf7ff7g18/effff6g44/7fffffbfffffbffefffff",
  "fbf3ff7g32/7ff7ffffffffbff7g44/7g20/dg14/7ff5ffffffff3ff7g29/eg23/eg30/effffeefeg17/ef",
  "fcfffffeffffffffeg29/6ffeg12/6feff6g24/7f7g45/dfeffcff7ff6fffffcfffffdg26/7ff7g24/777g",
  "21/7g17/7ffff7f77g23/7g14/7ffffff773ff7g14/7ff7g48/7ffff7g55/77fffffffff7ffff7g14/6g45",
  "/ef6fffcg41/c7eg65/7ff7ffffffff3g63/dffffdff3ff7ffbg15/bfbffdg42/bg17/eg29/eg17/dffffd",
  "g11/dg12/dffffdg300/df7g51/6g25/eg15/eg19/6fffffffffbg22/dg90/dffffdffbfffffbffffffffd",
  "ffffff9fbg52/efffeffffffbg10/eg47/efffffdg12/9efffcg13/eeg10/7fffef6eg10/7bffffefffeg3",
  "0/eeg30/bffefffffff7effefffffffefffdg175/6eff6ffffffbffff7g14/7g29/7g20/effbffefffffff",
  "62ff6ffffffdfeffeg49/efffcffffffafeg21/effffeg19/eeffeg29/dg30/7g35/dg23/7f7g23/3ff7g2",
  "0/3ff5g12/df6g10/67ff7g23/cg35/eg26/3ff7ffeffcf72ff4ffffffdf7ff5g158/7g15/7f7ff7ffffff",
  "f7fff7g61/7g47/efffdg12/eeg12/eg47/eg29/effffebg27/df7g27/3fbg15/2f7g27/7f7g15/cg13/bg",
  "15/7g22/7g24/3ffff7g18/4ffffeg12/effff6g18/eg22/5ffffff1ffff7g17/7fffffff7ffff7ffff7ff",
  "fffff7bg15/7g23/7ffff7g35/dg24/"]

/-- Packed bitset 57 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask57 : Nat := sunMask% [
  "g155/7dg11/5g82/7fffff7g71/dg65/eg17/dg25/efffeg17/eg11/dfeg35/eg27/efffffeg41/6g29/7g",
  "18/effff6g42/eg28/7g13/6fffffffffef7fffef7g15/dg23/eg13/efffff7g21/eg13/7fffdfffffff6f",
  "ffeg18/dg10/eg23/eg36/eg70/effffff7ffff74ffffcg35/7g36/effffe7ffff6g11/7g24/7ffff7g24/",
  "7g23/7g24/7g22/7g16/7ffffff7ffff7g13/7fff5fffffeg29/eg17/7g67/6g64/6g47/cg52/7fffffdg2",
  "3/dfffffdg54/dffff7g90/eg29/eg17/dg59/7fffffdg29/7g77/7g17/dfffffdg16/dg17/dg12/dg41/d",
  "g48/7g94/eeffff6g24/7g21/dfffffdffffffdg77/dg22/dg24/d7fff5g29/7fefffeg12/7ffffeg18/77",
  "g17/effff7ffff7g18/76g16/76g10/e7fffff7fffdg13/eg34/6eg41/7fffdffffff7eg21/efffffeffff",
  "feg41/eg90/dg148/deffffeg30/eg23/eg89/7g16/dg23/7g18/7g23/7g41/dg16/7g89/7g11/7g11/7g1",
  "91/7g109/efffdfffffdg23/dg108/5ffffeffffff7g17/7g17/7g10/eg18/7g17/cffffeg47/7dg47/5ff",
  "ffeg12/6g46/5ffffff7ffffeg12/7fffffdffffd77ffff7ffffdg24/77g22/7g23/dg41/"]

/-- Packed bitset 58 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask58 : Nat := sunMask% [
  "g155/7dg11/cfeff7g14/dg39/6g23/effff7g84/efeg40/6ffffefeg17/dffdg25/efffeg12/efeffefff",
  "fffffbffffeg10/eg23/eeffffeg17/eecffceffffeg71/7ffbg15/effff6g42/eg13/affeffffffffbff7",
  "g25/7fffdf7g12/bfffff9g40/7g18/dffdg13/7dffdfffffff7bg21/cg10/cg20/dffeg30/eg25/cffdg1",
  "4/cg29/effeg11/d4feg17/dg51/efffffcfcffc7ffff6g11/5g24/7g29/7fffffffbg15/7g17/7ffffff7",
  "g22/7fbg21/77bg17/dff5g50/dff7g55/edg10/efffdg14/dg46/7ffffcfdg33/dfffffc7cfff7fbg11/8",
  "g32/7fffffdg11/7ffffffffbffffffffdg54/dffff5ffbff7g20/bffdg18/eg41/eg29/eg17/dffffdg18",
  "6/dfffffdg16/dg14/9ffdg12/dfdg33/dfffffffdffdffbg11/9ffdffffffffbffdg14/dg75/efeg15/ef",
  "ffff6g13/cg11/eg17/dffdfffffdfffffddg71/dfffffdfdffdg14/dffdffffffdfbg15/dffffdfffffdg",
  "25/edffeg14/dffeg30/deffffdeeffffffffeffffffffdg10/eeg15/76eg10/7fffef6effdffffffffbff",
  "ffedffeg30/eeg16/dg11/efbffefffffff6cffcffffff7efffeg162/dg25/bff7g44/efffffffffdeffff",
  "fefffeffbffeg18/dfeg21/effffdfffffdg14/bg17/eg21/eg18/eg39/dg30/7g35/dfdg21/7g11/dffff",
  "fffdfffffbff7ffffffff9ff7ffffffffbff5g12/dfcg10/6fff5g72/dg28/dffffffdffff5g158/dg16/7",
  "fff7g11/7ff9g51/d7ffffffdg46/efffdfffffdfffffdceg18/bg41/eg10/effffefeg16/e9g27/dfdffe",
  "g11/dg12/7fbfffffbfffffffff7fffffffdg21/7g17/cfdffeg47/7cg47/5ffffeg12/6g46/5ffffff5ff",
  "ffeg17/7dffffdf7fffd7ffff5ffffffffbff7g12/77g22/7ffff7g12/dg47/"]

/-- Packed bitset 59 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask59 : Nat := sunMask% [
  "g331/efffef7fffffeffffd7g22/6g17/6ffffecg11/dffffdg47/cg11/dg37/eg27/efffffeg71/dg18/e",
  "g17/7ffff7g24/6g28/6g25/efffef7g15/dfffffdf7g57/eg13/7fffdg41/eg23/cffffffeg47/eg22/dg",
  "36/7fffff6ffffeg30/dg17/7ffff7g18/effffe7ffff6g11/7ffffff7g34/eg12/7g65/effffeeffffeg1",
  "1/7ffffff7ffff7g25/efffeg23/efffffff7fffff7g17/efff7g19/7fff6g25/6fffeg60/eg29/7g17/6g",
  "17/dg47/dg22/dg54/dg59/eg59/efffffeg77/7fffffdg11/7g47/7g47/7g58/dg54/dg17/dg41/e7g41/",
  "7g16/cg29/6g11/d7g46/dg53/dg23/dg17/dffffdg59/dfefffefffffffefffff7g22/7g17/5effff5g11",
  "/dffffdg37/7fff6f7fffcg11/7feg35/efff7g37/7fff5fffffffefffeg204/efffffcg17/dg29/eg53/e",
  "ffffeg30/effffffeg16/dg29/dg11/dg12/efffeg30/5g16/dg42/7g17/5ffff7g12/dg46/7g25/7g28/d",
  "g29/dffff7g11/7g11/7g30/cffffcg30/dg18/effffeg17/defffefffffeffffffdffffdg59/7fffffff7",
  "g63/7g54/dg16/dg36/dfffffeg17/eefffedg11/dg41/77g29/7fffff7g28/7g28/7fffffff7g11/7fff6",
  "g53/cg30/4g23/7ffff7g12/dffff5ffffff7ffffeg25/7fffffffffdg25/6ffffdg17/deg22/deffffdg3",
  "5/"]

/-- Packed bitset 60 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask60 : Nat := sunMask% [
  "g331/eg179/eg172/eg60/7g95/7g76/eg113/6g35/dg17/7g23/eg77/7g95/7g30/eg35/7g23/eg53/6g6",
  "4/eg47/eg143/dg203/7fffffdg11/7g95/7g131/dg41/e7g41/7g16/eg29/eg11/dg47/dg95/dg66/eg11",
  "/eg28/7g17/5effffdg11/dg66/eg35/eg53/eg208/efffffdg47/eg53/eg35/eg53/dg11/dg12/eg34/5g",
  "59/7g17/5g17/dg131/dg59/cg54/eg22/deg16/dg533/6g23/7g17/dg42/7g35/6g88/"]

/-- Packed bitset 61 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask61 : Nat := sunMask% [
  "g343/eg69/dg47/cg11/dg65/efffffeg71/dg18/eg47/eg28/7g29/ef7g15/dfffffdg59/eg13/7fffdg4",
  "1/eg23/cg114/7fffff6ffffeg30/dg17/7ffff7g18/effffe7ffff6g66/7g88/7ffffff7ffff7g25/efff",
  "eg23/eg85/6fffeg60/eg47/eg88/dg54/dg59/eg65/eg77/7fffffdg107/7g58/dg54/dg17/dg41/e7g88",
  "/6g11/dg47/dg95/dffffdg61/efffefffffffeg28/7g17/5effff5g11/dffffdg37/7fff7f7fffdg11/7f",
  "eg35/efff7g37/7fff5fffffffeg208/efffffcg47/eg53/effffeg30/eg53/dg24/efffeg30/7g16/dg42",
  "/7g17/5ffff7g12/dg46/7g84/dg16/7g11/7g191/7g71/7g71/dg120/7g65/7g137/6g41/dffff5ffffff",
  "7ffffeg25/7fffffffffdg25/6g23/eg23/eg40/"]

/-- Packed bitset 62 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask62 : Nat := sunMask% [
  "g739/efffff7g95/7g184/7fffff6g53/7g23/eg77/7g65/eg29/7g30/eg35/7g47/7g29/6g112/eg65/dg",
  "77/dg59/eg59/efffffeg77/7fffffdg107/7g131/dg42/7g41/7g58/dg47/dg95/dg84/7g22/7g17/5fff",
  "ffdg11/dg102/eg262/efffffeg101/eg35/effffffeg46/dg11/dg12/eg34/5g59/7g17/7g17/dg131/dg",
  "59/cg54/effffeg17/deg16/dg329/7g65/7g137/6g23/7g17/dg42/7g124/"]

/-- Packed bitset 63 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask63 : Nat := sunMask% [
  "g343/eg69/dg47/dg174/eg102/efffff7g21/dg73/7fffdg65/dg54/eg59/7fffff6g53/7ffff7g18/eg2",
  "2/7g54/7g65/eg29/7g30/eg83/7fff7g25/6g112/eg65/dg22/dg54/dg59/eg59/efffffeg77/7fffffdg",
  "59/7g47/7g174/7g100/dg47/dg77/dg17/dffffdg102/7g17/5fffffdg11/dffffdg37/7fff7f7fffdg11",
  "/7g37/efff7g37/7fff5g216/efffffeg101/eg35/eg78/eg34/7g59/7g17/7ffff7g12/dg46/7g84/dg16",
  "/7g11/7g191/7g204/eeg58/7g36/7g28/7g36/7g100/6g28/7g12/dffff5g37/7fffffffffdg49/eg23/e",
  "ffffdg35/"]

/-- Packed bitset 64 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask64 : Nat := sunMask% [
  "g295/7ffff4ffffcg36/eeeg10/4cffff7fffe5fdg16/5ffff6feffedg11/ddfffdg25/eg16/7fcff4ffff",
  "ff7fbg23/dfffffffff7fefff7d9g16/7ffff76cff67faff6g37/dfff4eg28/7ffag15/effffeffeg39/df",
  "ag21/dfbff5g13/6fffefffffcf4fffcf5dffeffffffffbffffcfffdg14/dffff6fffff7g30/dffeg13/7f",
  "ffdfffffff6bffcg18/cg10/cg20/cffcg20/cg11/dg21/cfcg15/dg29/7ffff67ffff5fffff54fcff4g14",
  "/cffcg14/cff7ffffff6fefff7fdg15/efffffefcffe5fcff6g11/5ffffff5g17/7ffffe7g10/eg12/7fbf",
  "ffffag28/7effe7fbfffffeg15/eefffe7faffeg18/76eg16/5fff5fffff6f4fff4fdg17/eaffeg14/cff7",
  "f5dffffffff7ffffffffeg10/efffff7cff6g25/6fffdg12/5g48/7ffffffcffff5dfff67bg21/c5ffff47",
  "cfffffefffffffffddg12/eg20/6fffffcfffffeffdff6ffffffffbfffffdffdg12/dffff6f7fffff7bff7",
  "g24/dfdff7ffbff6g18/d7bffcg18/eg41/efeg21/dfcfffefeg15/dfcfffffcg23/eg15/5dfffd7g11/dd",
  "g34/dfdffffddfff7fffff5fbfff7g11/ddffffffdg27/5g17/55ffff5ffffff5fff57ffff7g14/9ffdg14",
  "/dff7ffdfff77bg21/dfffffdfdfffdfbfffffffffd5g11/7bff5g13/5ffffcffffff6g18/bfffffbfffff",
  "ffff66ffffffeffffdffff66efffffffff7g17/cfdfff7g11/d5g10/5fag16/dfffdfffffdfffffddddg16",
  "/dg18/dg11/bfffdf9g15/dfffffdfdg15/ddfffdffffffdfbg16/efffcg31/eeffeg12/dfdg10/eeg21/d",
  "cffffdeefffdfcfffffffffddfffdfffffffeag15/54g11/5fff5f5cffdffffffffbff7fe8g10/eeg11/df",
  "ff77bff74c8ff7g12/d7g22/d5fff5ffffff7eag20/efffffefffffcffdg29/efffffcffeffffffffeffef",
  "fffffffeg47/eg21/cg25/bg15/efffffcfcfffffefffefbfffdfdfffffefffffffffcg13/ag21/dfag26/",
  "dfcfffdg14/bg23/efffffffffeeafffcfcg15/cdg23/dg39/7ffffff7ffff7ffffffffbg15/7fffffffdf",
  "f7fdffffffbff7ffffff7g11/ddffff7fdff7ffbfffffffffddfff5ffffffffbff5g12/d6g15/5g17/7g20",
  "/effff6fffff7ffffdfcg15/dg11/dfeg21/dffff5g156/7g18/7fff7g11/7ffbg22/7fffff7bg22/7ffff",
  "fffff77ffff7g37/eg36/bg23/efffffbfffffbfffffeg10/efffffeeg45/dffffe4ffffff5fffde5fffcf",
  "fffff7fbfffffbfffffffff77ffffcfdffeffffff67fffedd9fff7g12/5ffffcfdffe7g12/7g29/cfff6cg",
  "23/7g23/dffff6ffffffefffff4eg17/cffffeefff6g12/dffff5ffffff5efffeg12/7ffff75ffff5f5fff",
  "d7fdff5ffffffffbff7g12/77ffffdfdff7ffffff77fff75dfff7g12/dfffffd7fff7dfdg33/"]

/-- Packed bitset 65 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask65 : Nat := sunMask% [
  "g343/eg52/dg11/dffffdg47/cg77/efffffeg71/7g18/eg76/7g25/7fffef7fffeg17/dg59/eg13/7fffd",
  "g30/dg10/eg23/cg108/7g10/74ffffcg48/7g23/effffe5ffff6g11/7ffffff7g23/7g23/7g95/7g54/ef",
  "ffeg85/6g112/4g17/dg40/dg29/dg54/dg30/7g94/eg17/dg53/7g11/dg59/7g47/7g23/dg34/dg54/dg1",
  "7/dg35/dffffff7g82/dfffff7g11/dg11/7g28/dffffffdg77/dg17/dffffdg61/efffeg54/deffffdg11",
  "/dffffdg37/7fff7f7fffdg11/7feg35/efff7g37/7fff5fffffffeg166/dg41/efffffcg100/dg60/eg82",
  "/7ffffff7g59/7g17/7ffff7g12/dg46/7g84/dg28/7g175/7g15/7g71/7g133/eg76/7g17/7g29/7g71/d",
  "g47/dg17/6g41/dffff5ffffff7ffffeg18/5ffffdf7ffff7ffffdg24/77ffffdg17/7g23/dfffffdg35/"]

/-- Packed bitset 66 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask66 : Nat := sunMask% [
  "g343/eg41/7g53/eg18/cg35/dg191/bg23/bg28/5fffff5dg11/bffffdg77/7g11/7bg53/dg125/eg227/",
  "bg22/7g17/dg11/dfffffdg17/eg18/dg70/eg65/7ffffffdg34/5g36/eg239/eg23/dg23/eg160/7g11/7",
  "g90/bg10/7g11/7bg16/7g47/7g65/7g12/eg16/dg18/dg16/dg18/dg71/bg16/eg35/eg53/cg35/eg17/5",
  "g11/5fffff5cg11/bffffedg11/eg22/eg41/7g11/eag71/dg119/bg47/eg23/bg23/eg28/cg186/dg47/b",
  "g23/bg322/7g71/7g132/eg10/eg84/bg23/dg251/dg11/bg105/"]

/-- Packed bitset 67 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask67 : Nat := sunMask% [
  "g305/cg37/eg21/eg19/7g27/dg47/dg77/efffffeg71/7g95/7g25/6fffff7g21/dg59/eg13/7fffdg185",
  "/7g83/efffff6g11/5g41/eg53/eg29/eg55/6fff6g23/eg29/7g25/7fff6g25/6g171/dg29/dg29/7g517",
  "/7g101/7g39/dg107/dg143/dg37/7fff7f7fffdg11/7g13/eg21/7fefff7g13/7g23/7fff5g323/dg143/",
  "7g59/7g29/7g59/7g113/7g175/7g15/7g55/7g15/7g127/efffffeg95/7g21/eg19/7g23/7g101/eg17/e",
  "fffffffff7g25/eg27/df7fffffffffdg73/7g40/"]

/-- Packed bitset 68 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask68 : Nat := sunMask% [
  "g343/eg11/5fffff7g23/7g125/dg227/4fffff7g17/dg23/6g65/6g467/dg41/dg29/eg263/7g377/7g11",
  "3/7g77/dg317/dg65/5fffff5g47/7g377/dg77/dg113/dg29/dg119/7g239/7g71/7g143/eg323/eg154/"]

/-- Packed bitset 69 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask69 : Nat := sunMask% [
  "ffffff1ff51g13/55555g13/15191f15913f5533ff5f555f15f93f1f111ffdb95f55115f37131ff555ff15",
  "111f35113f9d999f15191ff7337f55775f75f55ffffffff99d9fffffff99999f88888fffffffbbaaffcc88",
  "8f98888g13/88889f9f9b9ff8b88fc888cfbb99bfccdcffcccccfccccefafaaaf8c889ffc888f888b8ff98",
  "88fffffff44c6ffffffff44ceffcccfffffffff7ff6ff64ceff44e6ff4ce6fffffffff4ceff44dfffccfef",
  "f66efff75d7ff46d6ff6fe7ff44f6ffccceffc4cefff4c6ff44c6ff4fc6ffffffffa8acafffffff20480f2",
  "0080fffffff7f66ff24080f31931fa8abdf6f444f22089f24f00f20f80fe8888f3111ffffffff22080f200",
  "02fb999bf644c4ff6222f2f060f2f822fffffff222f2fffffff236f2f323f2fffffffbb6fff262f2f22af6",
  "f2f2f3f6fefef222f3f222f2f233f3f622f2ff33fffffffffa22f2f222f2fbbbfbffffffff62f2f333f3f2",
  "32fffffffff3fb73fffffff1f19ff1f111fffffff3f33ff1f999f3fb3ffffffff5f555f1f191fff111f1f3",
  "91f5f111f3f919f5fd5df1f11ff1f113f9ff99f3f5d1fff111f1f171g15/0c0fffffffff888f8f888g13/c",
  "f4c4g13/cf444fcf081f8f400f8f380fcf200fff191fffffffcf454fcf88afffffffcf4c4ffff00fffffff",
  "8f000fffffff4f666fffffff4f6c6f4f666g13/4f6c6f5fe56f4fe67fff66ff4ffeff4f656f5f7d7f4f64f",
  "ffffdffeffeefcf646f4f64efcfecef6ffc6fff6c6f5f777fcfecefffffff6f26ffffffff622fff6222fff",
  "fffff7fe7ff6e3aff62a2ff6222ff7ff7ffeaafff6722ff733bffe222fff333ffffffff622aff6222fffaa",
  "aff66fafff623ff6222g14/40140fffffff40180f40140fffffff7ff2ff6e7f6fc0940f4c7fffff5d5f445",
  "c5f4f148f44380f51191f7f111f64d4cf40140ff89fafc898af445f4ff4100f4556cf45101fffffff0f448",
  "fffffff1f19fffff88fffffff3b33ff05080f118f0f012f5fcf444fffffff455c4ffffffff9400f33333f4",
  "554cf01001f01202faba88f8d88aff5000f01421f11f00fffffff22762fffffff223a2f00104fffffff3f3",
  "2ff441c2f00928f0032ff4f544f00181faababfffffff4ff00f3111ff4454cf20500f2232ffa8b88f445c4",
  "ff4102f20120f911f1g19/c88cef98fcffffffffbbfeff8c8cef888cafccfeffefeeefffffff888cefddfd",
  "ffc88caffb9fbfccdcefccccef888cafa8acaf8c8caffc9caf88aeaf8f9caffffffff00cffffffff8f0fff",
  "c000ffffffff3b2aff444cff2090ff0223ff4f44ff0018ff4444ff00f8ffc98aff7575ff4454ffc88fff00",
  "0fffaafaff0488fff400ff0006ff898fffffffff80040fffffff000cff08040ffffffffb22ff14081f8882",
  "0f00225f4f464f01081f0f020f0038ffd8888ff1111f5554ff00080f8888af9c888f85080ff400ff00021f",
  "09018fffffff014c0g13/10f01g13/04090f00900f04f21f6f446f00181ffffffff038ffc28f0ff5555f55",
  "55df01000f28013f8888cf040c0ff5191f02820f0f080ffffffff0140fffffff10280f00000fffffff3b26",
  "ff445c6f08800f00221fff544f000fff00100f02380fffffff31111f4454ff0f000fffffffaaabaf04088f",
  "f41f1f40f2ff01910fffffff98fe8g31/9cfaff98fa8f98ff9fdfffff99fbbf9afa8f99fbdfd8fe8fbbfbb",
  "fdcfecf98facfdcfeef98fa8f9cfeaffcfaffbafaffd9fa8fffffff20040fffffff810f0f00008ffffffff",
  "b32ff46080f10810f402fffffffff08081f04200f00380fc88faf33111f4cd4df00000f08082f8888af444",
  "cfff4404f22222f01000g151/b6262fffffff90280ff2a22fffffffbba2ff9f0d0fd0804f90221fdf444f9",
  "0881f9f002f91391fd0000fb1111fd454cf92000f988aafffffff94080ff4000fdccfcf910f8fffffff222",
  "6ffffffff0408g14/3f22ff445cff00a0ff1122ffffffff44fcff0180ff8038ffffffff319fff4454ff2a2",
  "2ff11f1ff8899ff444cfff50fff191bff0900ffffffff6f666fffffffc04a6f6f026fffffff7f66ff444e6",
  "f48a26ff02fffcfcfff510a7f44027f423a6f5f826f73337f4456efe88aef40026fe88aef451a7ff5466f4",
  "0026f418a6fffffff04060fffffff000a0f40028fffffff3b22ff4c8a0f64c6cfffffffefeeef008a9f00f",
  "20f003a0fef22af31171f5f56cf02032f00022f8caa8f04fb0ff6024f00f21f01020fffffffa88c8g13/88",
  "a88fffffffbbaaff9cc8afaaaaaf88af9fcfcecfa8889f88c88ffcffcfca88cfb9bfbfccdccf88888f888a",
  "afc8f9af9c888ffc888fc88aff99ff9fffffff1115ffffffff333bff5151fffffffffb33ff1519ff1191ff",
  "1b33ffffffff1119ff1511ff113g10/11fff5555ff1111ff15f3ffbbbbff1d59fff733ff1113ff9111ffff",
  "ffff88fc8fffffff88988fc8888fffffffbbaaff8c8c8f89888f88aa9fefeeef9a889f8f888f88bf9ff889",
  "8fb99f9ffedccf8f88af8cb8ffc888cfcc9c8ffc8c8f88facf8f8c8fffffff8f040fffffff9f191g13/3f2",
  "2ff5f393f1f92ff2f2f3f4f4f4f2f2f3f0f004f0f381f5f000fbf151f4f5ccf8f88ff4f44efdf999f0f488",
  "fff0f0f4ff64g13/005f2fffffff555f5f105f0fffffff3b7fff045f0f0fdf8f007fff6f5f4f22ff3f8f5f",
  "1f007fff667f6f315f1fffffff88df8f205ffff8dfaf045f4ff67f6f005f0f8ddf8fffffffff151fffffff",
  "1f1f1f1f111fffffff3f37ff1ff91f1f911f5f775f5f755f3f3f7f3f513f1f393f5f11ffbfbbbf5fd5df1f",
  "111f1f113fbff99f1f191fff191fffffff1f111f"]

/-- Packed bitset 70 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask70 : Nat := sunMask% [
  "ffffff1ff51g13/55555g13/15191f15911f1533ff5f555f15f91f1f111ff5391f55111f35111ff555df15",
  "111f15113f9d999f15191ff7333f55575f55f55ffffffff99d9fffffff99999f88888fffffffbbaaff8c88",
  "8f88888g13/88889f9f999ff8b88fc8888fb9999fccdcffcccccfccccefafaaaf8c888ffc888f888a8ff98",
  "88fffffff44c6ffffffff44ceffccceffffffff7fe6ff44ceff44c6ff44e6fffffffff4ceff44cfffccfef",
  "f66efff75d7ff44d6ff6fe6ff44f6ffccceff44cefff4c6ff44c6ff4fc6ffffffffa88c8fffffff20080f2",
  "0000fffffff7f66ff24080f31911fa8aa9f6f444f20081f20f00f20f80fe8888f3111ffffffff20000f200",
  "02fb9999f644c4ff6222f2f020f2f000fffffff222f2fffffff222f2f222f2fffffff3b2fff262f2f22af2",
  "f2f2f3f6f6f6f222f3f222f2f223f2f622f2ff33fffffffff222f2f222f2fbbbfbffffffff62f2f333f3f2",
  "32fffffffff3f373fffffff1f19ff1f111fffffff3f33ff1f191f3fb3ffffffff5f555f1f191fff111f1f3",
  "91f5f111f3f111f5f55df1f11ff1f113f9ff99f1f191fff111f1f131g15/040fffffffff888f8f888g13/c",
  "f4c4g13/cf444f8f081f8f000f8f380fcf000fbf111fffffffcf444f8f88afffffffcf4c4ffff00fffffff",
  "8f000fffffff4f646fffffff4f6c6f4f646g13/4f6c6f4fe46f4f667fff64ff4ffcff4f646f5f7d7f4f64f",
  "ffffdffeffeef4f646f4f646fcfecef4ffc6fff646f5f777fcfecefffffff6f26ffffffff622fff6222fff",
  "fffff7f66ff662aff62a2ff6222ff7f77ffeaafff6222ff733bff6222ff7333ffffffff6222ff6222ffeaa",
  "aff66fafff622ff6222g14/40140fffffff40180f40100fffffff7bf2ff667e6f40900f447fffff555f445",
  "c5f4f100f40380f51111f7f111f4454cf40100ff89fafc8988f445f4ff4100f44564f41100fffffff0f040",
  "fffffff1f19fffff88fffffff3b33ff05080f018f0f012f1f4f444fffffff45444ffffffff1000f33333f4",
  "554cf01000f01002f89888f8d888ff5000f01020f01f00fffffff22362fffffff223a2f00100fffffff3b3",
  "2ff04180f00900f0032ff4f544f00181faabaafffffff4ff00f3111ff4454cf00100f2232ff88988f445c4",
  "ff4100f00120f111f1g19/888caf88fcffffffffbbfeff8c8caf888cafcceeffefeeefffffff888cafddfd",
  "ffc88cafb99dbfccdcefccccef888caf888caf8c8caffc8caf888eaf8f8caffffffff004ffffffff0f0fff",
  "0000ffffffff3b22ff444cff0080ff0022ff4f44ff0008ff4444ff00f8ffc888ff7555ff4454ff888fff00",
  "0fffaafaff0408fff400ff0002ff898fffffffff00040fffffff0008ff00000ffffffffb22ff04080f0080",
  "0f00221f4f444f00081f0f000f0038ffc8888ff1111f4454ff00000f8888af88888f04080ff400ff00020f",
  "01000fffffff00040g13/00f00g13/04080f00800f00f21f4f444f00081ffffffff038ff400f0f75555f55",
  "55df00000f00002f88888f04080ff5111f00020f0f000ffffffff0040fffffff00080f00000fffffff3b22",
  "ff444c4f00800f00221fff444f000fff00000f00380fffffff31111f4454ff0f000fffffffaaaaaf04080f",
  "f40f0f00f2ff01000fffffff98fe8g31/9cfaff98fa8f98ff9fdffeff99fb9f98fa8f99fb9fd8fa8fbbfbb",
  "fdcfecf98fa8fdcfeef98fa8f9cfa8ffcfaffbafaff99fa8fffffff00040fffffff000f0f00000ffffffff",
  "b22ff04080f00800f002fffffffff00081f00000f00380fc88f8f31111f4454cf00000f00002f88888f444",
  "cfff4000f22222f01000g151/b2262fffffff90080fb2222fffffffbb22ff9f080f90800f90221fdf444f9",
  "0081f9f000f91391fd0000fb1111fd454cf90000f9888afffffff94080ff4000fdccecf910f0fffffff222",
  "6ffffffff0008g14/3b22ff444cff0080ff0022ffffffff44fcff0000ff0038ffffffff311fff4454ff222",
  "2ff11f1ff8888ff444cfff40fff1113ff0100ffffffff6f666fffffff400a6f4f026fffffff7f66ff444e6",
  "f40826ff02f7fcfceef400a7f40026f403a6f4f026f73337f4456efc88aef40026fc88aef440a6ff4466f4",
  "0026f41026fffffff00060fffffff000a0f00020fffffff3b22ff040a0f44c64fffffffefeeef000a1f00f",
  "20f003a0f6f222f31131f4f56cf00020f00022f888a8f04fa0ff4020f00f20f01020fffffff888c8g13/88",
  "888fffffffbbaaff8c888faaaaaf88af9fcfcccf88889f88888ff8bf8fc8888fb9999fccdccf88888f8888",
  "af88f88f8c888ffc888f888aff89ff8fffffff1115ffffffff333bff1111fffffffffb33ff1519ff1191ff",
  "1133ffffffff1119ff1111ff113g10/11fff5555ff1111ff11f1ffbbbbff1519fff733ff1113ff1111ffff",
  "ffff88fc8fffffff88888f88888fffffffbbaaff8c888f88888f88aa9fefeeef88889f8f888f88bf8ff888",
  "8fb99f9ffcdccf8f888f8888ff88888f8c888ffc888f88fa8f8f888fffffff0f040fffffff1f191g13/3f2",
  "2ff1f191f0f80ff2f2f3f4f4f4f2f2f3f0f000f0f380f4f000f3f111f4f54cf8f88ff4f446f9f999f0f080",
  "fff0f0f4ff64g13/005f0fffffff555f5f005f0fffffff3b7fff045f0f0fdf0f007fff4f5f4f227f3f0f5f",
  "0f007fff667f6f315f1fffffff88df8f005ffff8df8f045f0ff67f2f005f0f89df8fffffffff151fffffff",
  "1f1f1f1f111fffffff3f33ff1ff91f1f911f5f775f5f555f3f3b3f1f111f1f391f5f11ffbfbbbf5f55df1f",
  "111f1f113f9ff99f1f191fff111fffffff1f111f"]

/-- Packed bitset 71 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask71 : Nat := sunMask% [
  "ffffff1ff51g13/55555g13/15191f15913f5533ff5f555f15f93f1f111ffdb95f55115f37131ff555ff15",
  "111f35113f9d999f15191ff7337f55775f75f55ffffffff99d9fffffff99999f88888fffffffbbaaffcc88",
  "8f98888g13/88889f9f9b9ff8b88fc888cfbb99bfccdcffcccccfccccefafaaaf8c889ffc888f888b8ff98",
  "88fffffff44c6ffffffff44ceffcccfffffffff7ff6ff64ceff44e6ff4ce6fffffffff4ceff44dfffccfef",
  "f66efff75d7ff46d6ff6fe7ff44f6ffccceffc4cefff4c6ff44c6ff4fc6ffffffffa8acafffffff20480f2",
  "0080fffffff7f66ff24080f31931fa8abdf6f444f22089f24f00f20f80fe8888f3111ffffffff22080f200",
  "02fb999bf644c4ff6222f2f060f2f822fffffff222f2fffffff236f2f323f2fffffff3b6fff262f2f22af6",
  "f2f2f3f6fefef222f3f222f2f233f3f622f2ff33fffffffffa22f2f222f2fbbbfbffffffff62f2f333f3f2",
  "32fffffffff3fb73fffffff1f19ff1f111fffffff3f33ff1f999f3fb3ffffffff5f555f1f191fff111f1f3",
  "91f5f111f3f919f5fd5df1f11ff1f113f9ff99f3f5d1fff111f1f171g15/0c0fffffffff888f8f888g13/c",
  "f4c4g13/cf444fcf081f8f400f8f380fcf200fff191fffffffcf454fcf88afffffffcf4c4ffff00fffffff",
  "8f000fffffff4f666fffffff4f6c6f4f666g13/4f6c6f5fe56f4fe67fff66ff4ffeff4f656f5f7d7f4f64f",
  "ffffdffeffeefcf646f4f64efcfecef6ffc6fff6c6f5f777fcfecefffffff6f26ffffffff622fff6222fff",
  "fffff7fe7ff6e3aff62a2ff6222ff7ff7ffeaafff6722ff733bffe222fff333ffffffff622aff6222fffaa",
  "aff66fafff623ff6222g14/40140fffffff40180f40140fffffff7ff2ff6e7f6f40940f4c7fffff5d5f445",
  "c5f4f148f44380f51191f7f111f64d4cf40140ff89fafc898af445f4ff4100f4556cf45101fffffff0f448",
  "fffffff1f19fffff88fffffff3b33ff05080f118f0f012f5f4f444fffffff455c4ffffffff9400f33333f4",
  "554cf01001f01202faba88f8d88aff5000f01421f11f00fffffff22762fffffff223a2f00104fffffff3f3",
  "2ff441c2f00928f0032ff4f544f00181faababfffffff4ff00f3111ff4454cf20500f2232ffa8b88f445c4",
  "ff4102f20120f911f1g19/c88cef98fcffffffffbbfeff8c8cef888cafccfeffefeeefffffff888cefddfd",
  "ffc88caffb9fbfccdcefccccef888cafa8acaf8c8caffc9caf88aeaf8f9caffffffff00cffffffff0f0fff",
  "4000ffffffff3b2aff444cff2090ff0223ff4f44ff0018ff4444ff00f8ffc98aff7575ff4454ffc88fff00",
  "0fffaafaff0488fff400ff0006ff898fffffffff00040fffffff000cff08040ffffffffb22ff14081f0882",
  "0f00225f4f464f01081f0f020f0038ffd8888ff1111f5554ff00080f8888af9c888f85080ff400ff00021f",
  "09018fffffff014c0g13/10f01g13/04090f00900f04f21f6f446f00181ffffffff038ffc28f0ff5555f55",
  "55df01000f28013f8888cf040c0ff5191f02820f0f080ffffffff0140fffffff10280f00000fffffff3b26",
  "ff445c6f08800f00221fff544f000fff00100f02380fffffff31111f4454ff0f000fffffffaaabaf04088f",
  "f41f1f40f2ff01910fffffff98fe8g31/9cfaff98fa8f98ff9fdfffff99fbbf9afa8f99fbdfd8fe8fbbfbb",
  "fdcfecf98facfdcfeef98fa8f9cfeaffcfaffbafaffd9fa8fffffff20040fffffff010f0f00008ffffffff",
  "b32ff46080f10810f402fffffffff08081f04200f00380fc88faf33111f4cd4df00000f08082f8888af444",
  "cfff4404f22222f01000g151/b6262fffffff90280ff2a22fffffffbba2ff9f0d0fd0804f90221fdf444f9",
  "0881f9f002f91391fd0000fb1111fd454cf92000f988aafffffff94080ff4000fdccfcf910f8fffffff222",
  "6ffffffff0408g14/3f22ff445cff00a0ff1122ffffffff44fcff0180ff8038ffffffff319fff4454ff2a2",
  "2ff11f1ff8899ff444cfff50fff191bff0900ffffffff6f666fffffff404a6f6f026fffffff7f66ff444e6",
  "f48a26ff02fffcfcfff510a7f44027f423a6f5f826f73337f4456efe88aef40026fe88aef451a7ff5466f4",
  "0026f418a6fffffff04060fffffff000a0f40028fffffff3b22ff4c8a0f64c6cfffffffefeeef008a9f00f",
  "20f003a0fef22af31171f5f56cf02032f00022f8caa8f04fb0ff6024f00f21f01020fffffffa88c8g13/88",
  "a88fffffffbbaaff9cc8afaaaaaf88af9fcfcecfa8889f88c88ffcffcfca88cfb9bfbfccdccf88888f888a",
  "afc8f9af9c888ffc888fc88aff99ff9fffffff1115ffffffff333bff5151fffffffffb33ff1519ff1191ff",
  "1b33ffffffff1119ff1511ff113g10/11fff5555ff1111ff15f3ffbbbbff1d59fff733ff1113ff9111ffff",
  "ffff88fc8fffffff88988fc8888fffffffbbaaff8c8c8f89888f88aa9fefeeef9a889f8f888f88bf9ff889",
  "8fb99f9ffedccf8f88af8cb8ffc888cfcc9c8ffc8c8f88facf8f8c8fffffff0f040fffffff1f191g13/3f2",
  "2ff5f393f1f92ff2f2f3f4f4f4f2f2f3f0f004f0f381f5f000fbf151f4f5ccf8f88ff4f44efdf999f0f488",
  "fff0f0f4ff64g13/005f2fffffff555f5f105f0fffffff3b7fff045f0f0fdf8f007fff6f5f4f22ff3f0f5f",
  "1f007fff667f6f315f1fffffff88df8f205ffff8dfaf045f4ff67f6f005f0f8ddf8fffffffff151fffffff",
  "1f1f1f1f111fffffff3f37ff1ff91f1f911f5f775f5f755f3f3f7f3f513f1f393f5f11ffbfbbbf5fd5df1f",
  "111f1f113fbff99f1f191fff191fffffff1f111f"]

/-- Packed bitset 72 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask72 : Nat := sunMask% [
  "ffffff5ff5g34/dfffffffff7773ff7f57ff57fdff9fd9fffffbfff75g12/7g16/ddff177ffff777ffffff",
  "ff77f7g10/ddg10/ddff8fecg10/eaffffcg21/cfdcff9fdbfffffaffefdcffffffffcffdg11/effffeaff",
  "dfcfffffecg50/7ff6g14/eeeg10/6dfffeg23/6efeffffffffe6f6fffecffffedffff6c6ff76ffffefeff",
  "fffffffeefcg10/ccff6668ffffffff7f6efffeg10/aeebffefccff667dffaef8ff66f8ffeeecg20/a6faf",
  "ffff9ff764ffff66eff3f5eg28/efffbf7fffffffffbf7fffffeg15/eg11/bg13/7g21/af7g17/6fffbf7f",
  "ffbg25/ddffff73g10/73ffffdg36/9ffff55g11/7g11/bfffff9ffff5fffff77ffff77g16/ecg10/ccff8",
  "feg17/cg21/cffdffffcfffcffcffefecg20/effeffffffffdfcg15/ag11/4f66g11/dff4feg17/eg21/df",
  "ffffefedffdffdg14/eg11/ef76fffffcff7fffffff6cff5f77ffefefffffffff6f76fffffffff6efff6f6",
  "fffffffff7ff7fffeg16/7ff7ffeeffffefeaff77fbffe666g20/e672fffeeaff76fffff667ff7662g14/6",
  "67g34/eg18/7fffeeffffeg23/7g12/efffffeffff767ffff6ffff7f7ffff7g10/5f55g17/9ffffffff3f7",
  "3ffffcfffffffff27ffffcf64ffffffffcfdcg10/44ffffffff4ff4ffffffffb7faffffecff9fcffff766f",
  "f17f6ff37f3ffffffff7676fffffffffefeff0671g10/72ffffdfffffffff6672ff6ff7ff575dffaefafff",
  "fffff6ff4ffffffffcef4ffffffffa672fffeffff567ffff65fffbfdfffb7g25/dg14/bg17/eg17/9ffdff",
  "dffdfffffdg29/dg14/dfffffbg299/475eg14/56f4g16/dfffffffff26f6ff6f66ffcedg10/6fcffe6eg2",
  "1/ae77fffeccff174ffff75dff16c6ff6feg153/defeg33/eg10/beffffdfffffdffffffefefffffbfffef",
  "effffffffdefefffffffffefefffffaffdffffffefeffbefafffffbffffffff76eg10/7cffff6eg17/cfff",
  "ffffff6fefffffffff4fdfffbeefff4g17/5eg10/aeg10/d7cffff7dfff3eefffafeg154/777fffffffff6",
  "edfff6e2ffffffffbfeag14/bf73fffffffff7ffffdfecffd7f9ffff77ffffffffdefcffffffffbeg17/75",
  "7ffdfcfffbfefffffffff7f77g11/eg14/7f66fffedfffffffff777g15/efceffeffeg14/6ef6g11/7ffff",
  "dg10/74fff7fffff6fe7ffffffff6f6g15/6f6g11/effffecg15/cfcfff5f5fffcecfffdeffff7g11/4eg1",
  "0/ee7fffffffff5f5fffffcfff7f4fff6fefffffffffcf4g10/6ffffc662g10/76fffecg15/efeeffe6fef",
  "f8ffaffcffag14/dff7ffffffffa672fffefeff97fffff666ffd7fbffa7e3g153/775g15/771g10/77ffff",
  "dfffffffff3f73ffffffff575fff9fd9ff57g16/5ff7ffffffffb7f3fffffbffbffffff77fffffffffb7f3",
  "ffffffffcefeg10/dfffcefag10/eeffffdg15/efeeffdefeff9fdbffdeffffffcg10/efeffffffffaffaf",
  "ffeeaffdedffffefeffffffffafefffffffffcff4g26/3ff6g14/6fffffcfffff6fffffcffcffeffafffff",
  "6ffffffff4ffcg11/7fffff9ff1g11/5ff7g14/4f5g11/dg15/bfffffffdfffffffff7f7fff6f5ffffffff",
  "f8fdfff4g29/ag11/1f5fffff7fff5f5fffbg13/7g11/dfff1g11/7f7g15/7f7g15/bfffff5g17/5g11/bf",
  "7g17/5fffffffffbfffff"]

/-- Packed bitset 73 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask73 : Nat := sunMask% [
  "g54/7g30/7g35/7fffff7g11/7g28/bg155/7g60/eg17/eg11/7g10/eg12/eg16/66g10/7g17/eg23/76ff",
  "ffeeg35/6fffffeffff7g35/bg11/bg23/eg71/bfffffbg227/efffffeg53/ag11/dg17/6g71/eg71/6g11",
  "/7g23/7g17/77fffff6g29/eg11/6ffff76g106/7g18/efffff6fffff6ffff7ffffff7g58/efffffcg35/d",
  "g30/7ffff97g35/7g95/7fffff7ffffbfffffbg41/bg17/eg77/dg305/dg53/7g71/bfffff7g155/deg46/",
  "bfffffdg24/eg10/deg29/effffbeg17/eg11/7fffff6g70/5g24/7g10/3effffag168/efffff6g10/bg59",
  "/deg34/dfffffbg41/7g17/7g23/eg17/6eg40/6g29/7g59/7g11/7g53/dg12/6fffff7g34/eg17/eg17/d",
  "g18/eg11/7ffffdfffffb7g244/5g30/7g10/b7g11/eg16/eeg34/eg60/efffffeg10/ag11/dg29/3g17/6",
  "g41/dg53/dg29/bg23/6g17/eg53/5fffffbg29/3g29/7g23/7g17/5g47/"]

/-- Packed bitset 74 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask74 : Nat := sunMask% [
  "g168/9g14/bg32/dffbg104/7g62/eg38/eg12/eg13/cfffefcffffffff7ffeg33/effff76fefffefcg21/",
  "7g17/6feg50/bg23/eg77/bg170/cff8g53/effeffeffcg50/ag11/dg14/dff4g71/eg32/cg20/eg12/7ff",
  "ff6g11/7g23/7g11/efffff77fbffe6feg21/6g17/6g22/eg89/7g74/dg11/bg23/dg11/dg11/dg11/dfff",
  "ffffff7g23/7fffff7fbfffffffffeg11/efeff86f9g11/ag17/aff6g11/eefaffffffff6ffcfffffffffe",
  "fcfffffffff6g28/bg59/eg383/dg20/dg32/7g18/7g49/dfff7g227/eg11/eg11/eg11/eg17/efffffeg1",
  "7/eg17/6g47/eg22/5eg11/eg23/effffag168/6fdg17/eg32/dg23/defcfffffffffeg17/7g37/eg17/eg",
  "14/7g17/effeffeg17/6efeg27/7g10/6g29/eg35/eg11/eeg22/6eg11/eg28/6g11/eg12/7ffffe6g34/e",
  "g17/eg30/eg17/7fffff7g181/9g44/dffdg20/dg14/bg26/bffbffffffffcg17/cffag11/eg20/effefff",
  "fffffdg56/effffffffag11/dg29/3g17/6fffffeg35/4ffcg50/cg29/bg23/eg11/dg95/1g29/7g41/5g4",
  "7/"]

/-- Packed bitset 75 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask75 : Nat := sunMask% [
  "g153/dg14/affcg16/dg39/effeg11/dg11/eg10/efffffeg69/eeeg52/7fefffffffffefffff6ceg21/ef",
  "eg14/6e68ffffffff7f7ffffeg10/bffbg20/6effffeeecg20/b7fbfffffffff66ffffe6effbffeg32/bg1",
  "1/bf7g21/eg25/7g23/7g17/efffbf7g174/cg22/dg33/effefffffdg34/eg29/eeg11/dff6feg69/eg13/",
  "7effffffff7ffffffffeff7f7g15/7ffeg14/6f6g33/7g17/7ffbfff66eg21/77ag15/66fff766eg14/7g5",
  "5/7g57/7f7fffffffff7g17/7g48/7ffffef7g33/eg11/b7fbffffffffbfeg46/779g10/7g70/77bg15/77",
  "fffbg65/eg32/dg352/dg35/dfffffffff2fffffff7g21/efeg23/7fffffffff3f6fffff7dff7feg162/eg",
  "33/eg43/efffffffffefeg11/eg15/efeffbeg16/76eg10/7fffff6eg17/dfffffffff6feg51/bg12/7eff",
  "ff7dfff3eeg172/efdg59/bffff7g10/efcg27/75fffffeg30/eg14/7f7ffffedfffffffff77g22/eg17/e",
  "efeg28/4g21/7g17/7g37/dg21/7g25/7fffffffff7f7fffffdfffff7g17/cg10/6fffff77g11/7ffffeg1",
  "6/eg17/effeg27/77g10/7fffff67eg183/7g12/7fffffdg63/bg11/bffffff77g39/eefbg16/dg41/cg34",
  "/efffffeg25/cg26/3g17/7fffffeg20/bg14/effcg20/3g31/dg27/bg19/7fff7f5g15/6g29/bg11/7f7f",
  "ffffffff7f7g33/3g13/7g15/7f7g21/7g29/bg19/dg15/"]

/-- Packed bitset 76 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask76 : Nat := sunMask% [
  "g168/affeg11/bg26/effefffffbffffffffeffeffffffffeg32/eg53/7g71/7g17/effffffffeg12/eg16",
  "/7efcffffffff7g41/7efffffefcg21/7g17/efeg38/bg11/bg23/eg47/bg29/bg170/cg59/cfffffdg50/",
  "ag11/7g14/dff6g56/dg14/eg14/7ffffffff7ffffffffcg20/7g12/7ffff6g14/7g20/7ff7ffeeffffeff",
  "bff7ffbffe6f6g21/6f7g15/6f7g20/7g65/eg23/7g23/7g86/7g23/7g11/7fffffffff7g40/7g14/eff2f",
  "f1g11/bg14/effeff6g11/effag20/effcg11/7ffffffff7g17/bg59/eg26/dfffffdg369/6f5g26/3ffff",
  "ffff7fffeg17/6g22/bef7ffffffff7ffffffffdg231/efffffffbfffffefffffffffefefffffffffeg17/",
  "eg13/bfffffffff6g17/6g28/6g11/7ffffffeg22/7g12/eg28/ag168/6g47/7fffffffefffffdg15/efef",
  "ffffffffeg17/7f7g50/7ff7g14/7g17/effeffeg17/6efeg11/7g26/6ff7ffffffff7g17/eg41/7fffffe",
  "efffffeffff7g11/6eg11/eg10/7g17/6g24/7fffff7g34/efffffe6g10/eg30/6g17/6g167/7g17/7g28/",
  "7g11/77g10/7g17/7g11/b7g10/bffffff7g10/b7g28/effbg47/bg62/ag41/3g17/6fffffefffff6g11/e",
  "g17/6ffeg11/7g68/bg23/eg11/eg47/bg47/3g29/7g41/7g11/bg35/"]

/-- Packed bitset 77 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask77 : Nat := sunMask% [
  "g151/dffdfffffffdbfbff9dffdffffffffbfbffffffffdg17/bffbffdffbbff9fbdffbffffffffbfddg41",
  "/bffbfffffff6g11/7g23/efffff6ffffffffeg11/eg20/7ffffffffeg11/7g17/effffffff6ff7fffffff",
  "ffeffefffffff7ffefffcfcffffffff7ff6fffeffff7dffdg10/6effefcfffcffff7cfccffdfddf7df5g17",
  "/7g15/ef6eg31/6fffffffffefffffffbfffffefffff7g11/6fffefafffffffffaf2fffff7fffbg49/2g17",
  "0/eff8g41/cfffffefffff9ffcffeffefffffdg44/ag11/4g14/eff4ff6g20/7fffefeffeffffffffcffef",
  "fffffff5ffdff4ff4fffffdffeffeeg28/cefffffffeg11/eg12/bffffeg17/eg23/eaffffeffffffbffff",
  "eafffffbg17/eg17/eg40/6fffefffffff7fffffeg29/eg15/bfffffff7g33/eg50/bf3g23/5fffffffffd",
  "fdfffffffff9f5fffbf3fffdf5fffffffffbg29/bf3ffffffff7fffafffffff7ffeff0ff1cg10/affeg11/",
  "bffaff6fffef4ff8bfeffabfffffff4ff48f3ff1fffff4cg10/7g26/bg23/cbffffdcfcg20/cefcefeffeg",
  "14/c8fcefddfdfff8fcfffbffbfdffdg27/dfcffffffffefffbg295/4fff8g13/1cf4g15/effffccf4cfaf",
  "feff6ff7ef0cffbffffffff8fcffeaffaffdf5df5ff5dffffffffaf7bg14/dfddfffffffafffbg155/8g32",
  "/eg23/9ffbffeffcff9ffdff8ff8ffbffbffcffcffffffffeffeg14/cg22/6effafffffffcfffff4cg11/b",
  "ffffefffff5cffcg13/1ffffffcffag19/5cg11/effeg14/effcfffffff2fffbg152/eg11/eg19/6ffffff",
  "fffdf7g15/efffffffcfffffdfffcfcfffff5fffcf6fffffffffeg17/df5g32/7g20/6ffeeffffeff6g14/",
  "ecffffedfeffeag10/7bffff6ffefffffffffbf7g15/dg10/6bf7g12/eg13/effaefffffff7ff6ffeeffff",
  "6ef6eg13/79faffecfefffefeeffff7ff7bf3ff6cf7fffffffffaf3g15/df6efffffff6ffbfffffffffeff",
  "ag13/eeffeffffffffbffffeeffbfeeffefffffffefffefaaffbfffffafaaffefffffafbbffbg14/affag1",
  "4/effeg164/dg16/dff9fffffffffbfbffffffffdffffffffbffffffff9bf9ffddf9ff9dg11/9ffffdg14/",
  "bg26/bbg10/cg14/affcffaffffffffbffaffaffffffffeffffffffeffeff9ffebfdfffff9g15/bg34/eff",
  "ffffffag11/dfffbfffffffdg17/3fffffffffbg11/bfdfffcf3fffbfffffff3ffeffffffffbff59f5ffcg",
  "11/7g38/ccg16/9cg10/bfffffffffbfcfffffbfffffefffcfffffffcfffbfffffffeeffeg38/effeg23/d",
  "fffffff7fffff3ff9dfffffff3fffffbg23/3ffffffff9ff9ffbffdffdffbffbff5fffdg10/bg18/dg13/"]

/-- Packed bitset 78 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask78 : Nat := sunMask% [
  "g162/dffbffbg14/bg32/dffffffffbg119/eg41/eg11/7g26/eg23/7ffffffffdffffffff7g41/7ffdfff",
  "ffdfffffdg68/6g17/bg23/7g23/7g53/3g299/dg14/eff6g56/dg11/dffeg53/eg17/eg47/eg11/eg131/",
  "eg23/7g86/3g35/dg11/dfffff3fffff5g41/3g23/effag14/ag17/aff7g11/effeffffffff4ff4ff3ff1f",
  "ffff4g38/bg23/cg35/effeg17/efffffdg47/cg326/3ff5g32/7g20/dg11/7g17/7g17/dffffffffbg317",
  "/7g71/5g41/bg188/6g35/cfffffdg11/5g35/7g32/7g20/6g32/effeffeg11/7fffff6ffeg11/7g26/6ff",
  "7g26/eg47/eg17/7fffff6g41/6g29/eg53/ag11/bg224/9g11/bg32/dffdffbg17/dg14/bg26/bg11/cg1",
  "4/bffeffag11/eg23/effffffffdfffffbg50/effffffffag11/dg11/dg17/3g44/effffffffbffdff5ffe",
  "g11/7g38/cg17/bg11/bg17/bg17/dg89/7ffffffff9ffffffff3g38/dffffffffdffdffbffbff5g14/bg3",
  "2/"]

/-- Packed bitset 79 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask79 : Nat := sunMask% [
  "g154/dfffffffdffbffbfffdg10/bffffffffdg17/bfffffdfffbffffbg12/bfdg53/6g11/7g71/7g20/7g",
  "26/6ff7g20/7g17/7g41/7g11/7g71/7g17/bg23/7g15/af2fffff7fffbg49/3g299/5g17/eff7g50/7ffd",
  "ff4ffffffffdffeg53/eg17/eg47/eg11/eg83/eg11/7g35/eg23/7g33/eg163/7g11/7fffff2g29/bffff",
  "f7fffff7ffbbfefffbfffffff6ff7bf3ffbg68/cg35/eg17/efffeg19/dg41/eg317/7ff5g23/dffffffff",
  "7ff7ff7g26/7g17/7g17/dg168/cg65/cg17/bfffffcg370/7g35/dfffffdg11/5g35/7g32/7g20/7fffff",
  "fffeg41/7fffff6g14/7g26/6g15/eg13/eg41/7fffffeg17/7fffff6g33/efffffff6g15/eg59/bfffffa",
  "g11/bfffffbg17/eg325/cg17/eg47/dfffffbg59/ag11/dg11/dg39/bfdfffdf3fffbfffffff7g15/bg16",
  "/7g38/cg17/bg11/bg11/cfffffbg29/eg45/eg23/dfffffff7ffffffff9dfffffff3g47/dfffffbffbff5",
  "g47/"]

/-- Packed bitset 80 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask80 : Nat := sunMask% [
  "g168/bg14/bg35/bfffffbg191/effffffff6ff7fffffffffeg13/efffcfcffffffff7ff7g23/eg14/7ffc",
  "fffffdfffffdg33/ef6g50/bg101/bg170/effeg56/cg11/dg44/eg11/7g17/7g53/7ffdff7ff4fffffdg3",
  "5/cg38/eg47/eg11/eeg82/eg47/eg23/7g197/7g14/eff2ff1g11/bg14/bffaff6g11/effaffffffff6ff",
  "4ff3ff1g44/bg59/eg26/dg47/cffffffffeg318/df5g32/7ff7fffdg13/dg11/7g35/dg225/dfffffeg23",
  "/cg11/eg17/cg22/7g17/7cg40/7ffffffcg22/7dg11/eg17/eg10/2g168/eg55/efffffdfffdfefffffdf",
  "ffcg11/eg17/df5g53/7g32/edfeffeg11/7fffff6g30/dg10/6ff7g26/eg41/7dffffecg16/7fffff6cg1",
  "1/eg17/dg10/6g12/eg16/eeg34/eg17/eg30/eg17/eg328/effag32/effeg14/bg50/effffffffag71/7g",
  "11/bg14/5ff7g83/bg17/bfffffeg11/eg95/3ff9ffffffff3g38/bffbffffffffdffbffbff7g47/"]

/-- Packed bitset 81 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask81 : Nat := sunMask% [
  "g163/bfbff9g12/bfbffffffffdg17/bg14/bfffbg10/dg42/bg10/6g50/eg80/6ff7g27/dfdffffffff7g",
  "12/dg13/7fffffffffdffff7ffdg11/dg86/bg101/ag299/5g14/eff5ff7g38/dg11/5ffdff5ff6fffffdg",
  "56/eg12/bffffeg42/bffffeg11/eag82/eg11/7g35/eg23/7g197/7g14/eff2g29/bffaff7g11/eg11/6f",
  "f6ff3ff3g98/cfffffeg17/efffffdg59/eg318/cf5g20/dcfdffffffff7ff7ff5g14/dfffefffffff7ff5",
  "g30/dg310/6g17/4cg11/bg28/1g29/5dg11/eg17/eg10/ag168/eg19/7fffffffffdg31/dfffcfefffff5",
  "g15/eg17/dg59/effffeffeg26/eg11/7fffff6g12/bg17/dg10/6bf7g26/eg14/7fffefffffeg16/7bfbf",
  "fecg13/7ff7ff3ff6cg11/ag17/dg10/6ffbfffffffffeg16/eeg17/effffeeg28/eg30/eg17/eg310/cg1",
  "7/cg26/eg26/9g59/ag71/3g29/7g53/ceg28/bg11/cfffffbg17/eg11/eeg41/eg43/9ffffffff3g47/df",
  "ffffbffbff5g47/"]

/-- Packed bitset 82 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask82 : Nat := sunMask% [
  "g152/dg11/dfffffdeg11/bffffcag22/cefffffbg10/eeg22/eg11/eafffffag21/6e6g15/eeg12/7g15/",
  "eeg10/4cefff6fffffefeg15/7dg10/6g13/efff5f7g10/eg10/cfcg15/c48g10/77fffcceg10/bbffffdd",
  "ffff5ffffff7fffdfffffedcg21/77g11/6efffef2ffff66g15/7g17/eg12/7fffffeg11/afffffefffffa",
  "g16/77g22/63g22/73ffff7ag155/cg11/dcg22/ceg23/eg11/cfffffdg34/eeg28/e6g10/7dffff6g17/e",
  "eg17/7fffffeffff77ffff7dffffecg22/6g18/cffff77g17/6fffffffffeffffff2g12/7fffffag17/7ff",
  "feaffff723ffff3bfff666g21/7g13/afff6f3fff666g16/dg11/5fffff9g35/dg11/7fffff7fffff5g11/",
  "dg23/7g17/bg11/e6g10/7g23/eg11/efffffe7fffffffff7g12/66fffffffff7f6fffffffff72g11/abff",
  "fffffff767g17/6g11/efff751g10/73ffffdeg29/bg22/dcfffffffff77g16/7f8fffffffff7g24/dg36/",
  "eg23/dffffccg11/eg34/eeg28/dfffff3g11/3g23/dfffff1fffff7g11/dg11/dg35/7g35/bg18/bg28/b",
  "bffffbbg28/bg11/bbfffffbg10/bbfffffffff5cdg15/5f1g15/ddg12/bffffd5fffd9g16/6cg10/77g10",
  "/e2g11/6ffffff9ffffa3ffffbbg155/eg35/ag23/bfffefbfffdfbfffffefffffffffcfefffffffffeg13",
  "/efffcfbfffefafffffbfffffffff7e6fffffffff57ffff426g10/3bfffeeafffffffffeag11/3bfff623f",
  "ffe7eg15/df7fffffffffe2g11/6efff5f3fffe22ffffbbg155/7fffffffffc7cg16/bg23/d5ffffaeffff",
  "67fffff9ffff66fffffffffcfcfffffffffeag16/df1ffffeg28/5fdg16/77g17/ag15/7affffdf8g15/4f",
  "cfffffffff7g12/7ffffdg12/a3g10/eg17/0g28/eafffffcffffdg11/ebfffffdg10/c5g10/e2g11/3fff",
  "fdfffffe2g16/4cg10/57ffff55g11/7ffffeg18/effff4fffff7fffffcg18/5g10/66g16/6g167/7g17/7",
  "g12/3g34/73g22/77g10/7g17/7g11/7bg23/dffffefbg16/dg10/efbg10/8bffffbbfffeffffffcg10/ed",
  "g23/bffffeg12/ag11/d4g10/5dg34/bfffffdfffff3ffffff7ffff3fffff57g10/5cg22/7bg27/cdg10/d",
  "5g17/7g23/dffffeg11/d7ffffe7g35/7ffffefffffe7g17/d5g10/5fffff51g10/37g23/dg10/73ffff7f",
  "fffff5g11/dg22/bffffff9g10/b3ff"]

/-- Packed bitset 83 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask83 : Nat := sunMask% [
  "g170/deg16/cag22/cefffffbg11/eg35/bg75/eeg10/4cg28/7g11/7g41/efeg15/dccg15/eceg11/bfff",
  "fddg21/edcg21/7g25/eg52/eg23/eg227/dg12/cg22/ceg35/efffffdg64/eeg11/dffffeg17/eeg107/e",
  "g35/ag28/ebfffffbfff6eeg21/7g13/bfffffffff6eeg16/dg53/dg23/dg144/efffffffff7feffffffff",
  "f7g13/bg10/eg34/7dg17/dg30/bg33/7g120/cdg46/eg71/dfffffdg226/5ddg33/ddg17/ddfffddg16/6",
  "eg47/ebg161/eg35/ag27/efffffffbfffffefffffffffcfeg33/eg18/eg10/5fffff5eg18/bg10/eg18/b",
  "fffffeg51/eeag173/cg46/eeg11/bffffeeg11/eg34/eg28/5fdg35/eg16/effffffeg15/4fcfffffffff",
  "7g96/dffffdg29/dg54/cg16/7dg40/6g41/7g203/7g71/7g11/7g78/dg23/cg17/cg66/cg89/cg23/bg27",
  "/cg11/dg65/eg47/eg18/dg17/dg117/"]

/-- Packed bitset 84 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask84 : Nat := sunMask% [
  "g171/eg11/bffffebg22/defffffbg10/eeg35/afffffeg53/7g16/eg11/deg53/eg16/eg10/cfdg15/quadGeo8R01PosZ_c68",
  "g10/77fffceeg22/5g10/dfffffedcg21/77g11/6efffef6ffff66g33/eg12/7fffffeg40/77g22/77g23/",
  "7ffff7eg168/cg59/cfffffdg34/eeg41/dffffeg17/eeg17/7fffffeg11/dg28/7g18/cffff77g17/7g16",
  "/6g12/7fffffag17/7fffefffffffbfffffbfff666g21/7g13/afffff7fff666g70/dg23/5g35/7g174/7g",
  "11/efffff1g11/bfffffeg29/bg23/cg29/eg100/cg95/7g23/dfffff5g17/dg47/7g162/dg15/5f1g29/b",
  "ffffd5fffddg16/6eg23/7g11/6ffffffdffffe3g197/ag27/efffffdfbfffffefffffffffcfeg23/efffc",
  "fffffeg35/4eg29/eg16/eeg22/dg24/eg10/eeg162/7fffffffffcg49/effffeffffff9ffffeeffffffff",
  "fcfeg27/df5ffffeg30/dg17/7g57/7fdfffffffff7g17/dg13/7g28/6g35/cffffdg11/eg17/cg12/7g11",
  "/7ffffdffffff6g28/5fffff57g11/7g23/effff6g11/dg29/77g184/7g17/7g12/7g58/7g11/7g17/7g11",
  "/7g29/efbg40/dffffffbfffeffffffcg40/eg12/eg12/5g89/eg23/bg27/cg11/dg42/dffffeg17/e7g35",
  "/7ffffefffffe7g18/5g16/79g10/77g35/bg11/5g41/dg11/7ff"]

/-- Packed bitset 85 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask85 : Nat := sunMask% [
  "g295/7g47/eeg10/4effff6g23/7g11/7g41/eg48/bg22/dfffffeg23/7g78/eg17/efffffeg41/bg23/bg",
  "197/eg143/eg65/eg107/bfffffbfffffeg47/eg322/7g83/7g120/eg47/eg304/5g59/dg17/7g11/7g36/",
  "bg232/dg17/dg65/5fffff7g12/bg17/ag16/7bffffeg53/eag191/bg29/eg17/eg23/bg23/eg28/5g53/7",
  "bg22/7g113/dg29/dg12/bg23/bg16/6g54/effff6fffff7g36/eg202/7g48/bg22/7g11/7g102/efffffb",
  "g11/eg10/eg102/bg23/bg70/cg11/dg65/eg47/eg48/bg105/"]

/-- Packed bitset 86 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask86 : Nat := sunMask% [
  "g297/7g46/eg11/dg29/dg52/cfdg17/bg35/dg15/dfffffedcg39/ef6ffffeeg46/7g47/7g23/7g23/7g1",
  "74/cg59/cfffffdg142/eg66/7g35/ag17/7g10/7bfffffbffff67g35/bfffff7ffff6eg82/7g11/5g11/d",
  "g198/7g11/efffff1g10/7ffffffeg29/bg23/eg29/eg100/ceg46/eeg46/7g29/5g17/dg11/dg196/dfdg",
  "17/1g29/bfffff5fffddg29/7g11/7g18/dfffffbg197/ag27/efbfffdfbfffffefffffffffcfeg27/cfff",
  "ffeg65/eeg52/eg23/eeg162/7fffffffffcg61/9ffffeefffffffffcfeg27/df5ffffeg30/dg57/dfdg17",
  "/dg27/dg71/eeg10/dg11/eg17/c5g10/e7g16/dfffffe6g16/cg30/7g28/dg30/5g10/e7g215/7g35/7g2",
  "3/7g100/eg19/bfffeffffffeg40/eg25/5g11/dg77/eg51/cg11/dg65/eg41/efffffeg154/"]

/-- Packed bitset 87 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask87 : Nat := sunMask% [
  "g154/dfffffffffdfdffffecg10/bffffebdfffceeg15/dfffffdbdffffbdfffeeg22/eg12/afffffeefff",
  "ebffffeeeg57/eeg10/dg29/dg30/eg10/e6fffffffffcffefffffffffcccffa28cfffffffff7ffffcaedf",
  "fddfdg10/eeffb1fffffffcff8f8cffa9cfffff9g16/3g11/6eeffef6efff26ffffe6eg26/a7feffffffff",
  "f7ffffe6fffffefeg11/effb3ffffeefeffffffffa2g22/a3g16/effefff3fffffeg167/ccg59/cffff75f",
  "ffffdg16/eg11/6g18/eg12/eg10/dffffeeg17/effffefeg10/eg17/dffffecfffffdg29/eeffffceg10/",
  "eeg26/b23g11/7ffff3afffefeffffeefffff7fffbbfffff7bfffbfbfffa26g21/bg13/afffff7fffe66g1",
  "8/cg17/cg21/dfdg11/dfffffffffdfcfffffffffdg11/dfcg28/7cg167/eg10/eeffff0g11/bfffffefff",
  "ffeeffffbffffffeg10/bg11/4fffff1ffffffcg22/eeffffeefffffeg27/dfeffffeg22/cfeg21/8fefff",
  "ffffff8eg41/effffeeeffffeeg27/bg11/7fffff7fffffdfffffbg11/1fffff5g11/9g11/dg11/7g23/3g",
  "163/cg14/ef5g15/d7fdffcddcffcfffffff5effd5g16/ecffffff7fffd5fdfffffffff6g11/6feffdfddf",
  "fee7efffffeg155/cg34/afffefecffeg13/bfffafbcffbfbg11/bfffeg11/effeg10/eeffefffffafag18",
  "/efffffffffefcffag11/bbfffffbfdffffffff8ag16/cafefffffcg14/dg11/eefefffffffffeffffeffc",
  "ffeafefffefeg164/eeg28/ddg30/dfffcecfffffdfffcg29/df5fffeeg29/ddg21/d7ffffffdfffdg11/d",
  "fdfff99ffff9fdg27/bg17/dg13/7g12/effffffffeeeefff67eg10/7fffc6efffcefeff8ag10/9fbfffc4",
  "ffffefeeffff6fffff3fffc5g10/a2g11/3bfffdf6effe2feg14/cffcg11/cffe6fcfffffffff7ffffdfff",
  "ffccfcg11/effdffffffffcffcffcg11/dfff5g10/e6feg14/eg314/efffffffffdffffafaeg14/eaeffff",
  "cefffffafffffeefff9bffff8bfffafffffa8g35/beeffefeefffffffffeeg12/eg10/dg42/cg10/bfffff",
  "fdg10/5g29/eefffffcg20/cffeg11/dg14/bffffffffdfffffcffcffffffffdffbffffffffdffffffffeg",
  "41/effeffeffeg17/dfffffffffdfffff79dfffffffff37g23/5g10/7bg10/15fffffbffffffdfffffffff",
  "3g18/ddg10/7ff"]

/-- Packed bitset 88 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask88 : Nat := sunMask% [
  "g164/dffffffeg11/bffffeg23/dffffffbg10/eeg35/afffffeg70/eg11/dg29/dg41/eg10/cg17/aeag1",
  "5/ceg36/8fffedcfffffdg28/eefffef6g39/b7g11/7ffffeeg23/7ffffeg12/7g22/a7g16/eg12/eg167/",
  "ceg59/cg11/dg28/eg47/eg59/eg83/7g12/7g17/efffff7g11/bfffffbfffe76g21/bg13/afffff7g323/",
  "efffff1g11/bg17/bg17/bg17/1g29/efffffeg34/dg53/eg11/ceg369/ef5g35/7fffddg16/ecffffff7f",
  "fff7g11/7g11/6ffffffdg231/efffffffbg15/eg25/efffeg36/effffag11/bg59/dg11/eg12/eg17/eg1",
  "66/eeg60/dffffeefffffdfffcg29/df5g57/dg37/dg27/bg17/dg13/7g28/67g11/7g27/dg13/efffff7f",
  "ffff3fffc5g10/a7g11/7bfffdf6g21/eg17/e6g11/7g70/e7g348/bg40/dffffffbg10/cg53/eg78/bg17",
  "/dg57/cg29/bg47/eg41/eg36/dfffff79g10/77g35/bg10/75fffffbg50/"]

/-- Packed bitset 89 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask89 : Nat := sunMask% [
  "g183/bg41/bg41/bg77/eg113/bg15/dfffffdg31/9g11/dg117/bfffffeg11/bg23/bg17/eg181/eg59/c",
  "g11/dg261/bg17/ag23/bg343/eg17/bg17/bg29/6fffff1g29/eg107/eg369/ef5g21/cfdg11/7fffdg17",
  "/efffffff7fffdg359/eg11/bg59/dg11/eg197/eg29/dg31/dfffcfefffffdg33/dg59/dfffffffdg15/d",
  "fdg11/dg27/bg17/dg13/7g41/7fffdfffffeg17/9fbfffcfffffffefffff7fffff3fffcg11/ag13/bfffd",
  "g23/eg17/eg23/eg59/eg17/eg355/efffffeg65/eg113/5g29/eg27/eg77/eg41/eg43/9g11/7g23/5g23",
  "/7fffffbg50/"]

/-- Packed bitset 90 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask90 : Nat := sunMask% [
  "g164/dg18/bfffffbg22/dffffffbg10/eeg35/afffffeg70/eg11/dg29/dg41/eg10/cg17/bfbg40/dg16",
  "/edcg34/eefffef6g39/bg12/7g29/7ffffeg35/b7g29/eg167/ccg59/cffff75g34/6g107/eg102/ag11/",
  "efffff7g10/7bfffffbfffe66g35/afffff7g100/dg11/dg210/efffff1g11/bfffffeg29/bg53/eg34/dg",
  "53/eg11/ceg94/7g29/7g246/5g35/5fffddg17/dg11/7g11/7g11/7g210/ag27/afbfffffbg15/eg25/ef",
  "ffeg36/effffbg11/bg17/aeg40/dg11/eg12/eg17/eg166/eeg60/dffffeefffffffffcg29/df7g35/dg5",
  "9/dg27/bg17/dg13/7g57/aeg10/dg29/c5g10/a7g11/7ffffdg23/cg18/7g11/7g28/dg30/5g10/e7g378",
  "/bg17/bfffffffffeg41/eg37/dg129/cg29/bg47/eg41/eg160/"]

/-- Packed bitset 91 in the quad geo8r01pos z certificate. -/
noncomputable def certificateQuadGeo8R01PosZMask91 : Nat := sunMask% [
  "g154/dg17/dg10/bg11/eeg28/bdfffeeg35/ag16/eeeg57/eeg10/dg29/dg52/cg17/bbbg15/dfefffdg1",
  "8/9g12/8fffedefffffdg16/bg11/eefffeg12/e6g28/7g11/7g11/efeg11/efff3ffffeefefffffffffeg",
  "22/b3g16/eg12/eg167/eeg59/cg28/eg11/6g18/eg52/efeg33/eg43/eg39/33g11/7fffffag11/efffff",
  "7g17/bfffe76g35/ag30/cg17/dg21/dfdg23/efffffffffdg11/dfeg29/cg167/eg10/eg17/bg11/eefff",
  "fbffffffeg28/1ffffffeg22/effffffeg33/dg53/efefffffffffceg53/eeg39/7g17/bg11/3g41/7g204",
  "/5g27/dfffffff7ffff5g17/dffffff7ffff5g11/7g11/7ffffdg170/eg34/affffffeg16/bffffffeffff",
  "bg30/eg10/eg30/efffffffffeffffbg11/bbg43/cg26/eefefffffffffefffffffcfffffffffefeg164/e",
  "eg28/ddg30/dfffceefffffdg33/dg67/dg17/dg11/dg27/bg17/dg13/7g12/effffffffeeg28/cffeffbg",
  "26/eg26/a2g11/3ffffdg23/effeg15/7g11/7g10/eefeg11/eg17/eg15/7g10/e6feg383/eg20/eg68/eg",
  "53/eg17/dg47/cg20/effeg26/bffffffffdfffffcffcg29/eg41/effeg157/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R01PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R01PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R01PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R01PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R01PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R01PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R01PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R01PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R01PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R01PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R01PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R01PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R01PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R01PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R01PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R01PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R01PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R01PosZMask17
private noncomputable def m17c0 : Nat := certificateQuadGeo8R01PosZMask18
private noncomputable def m18 : Nat := certificateQuadGeo8R01PosZMask19
private noncomputable def m19 : Nat := certificateQuadGeo8R01PosZMask20
private noncomputable def m20 : Nat := certificateQuadGeo8R01PosZMask21
private noncomputable def m21 : Nat := certificateQuadGeo8R01PosZMask22
private noncomputable def m22 : Nat := certificateQuadGeo8R01PosZMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo8R01PosZMask24
private noncomputable def m22c450 : Nat := certificateQuadGeo8R01PosZMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R01PosZMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R01PosZMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R01PosZMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R01PosZMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R01PosZMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R01PosZMask31
private noncomputable def m29 : Nat := certificateQuadGeo8R01PosZMask32
private noncomputable def m30 : Nat := certificateQuadGeo8R01PosZMask33
private noncomputable def m31 : Nat := certificateQuadGeo8R01PosZMask34
private noncomputable def m32 : Nat := certificateQuadGeo8R01PosZMask35
private noncomputable def m33 : Nat := certificateQuadGeo8R01PosZMask36
private noncomputable def m34 : Nat := certificateQuadGeo8R01PosZMask37
private noncomputable def m35 : Nat := certificateQuadGeo8R01PosZMask38
private noncomputable def m36 : Nat := certificateQuadGeo8R01PosZMask39
private noncomputable def m37 : Nat := certificateQuadGeo8R01PosZMask40
private noncomputable def m38 : Nat := certificateQuadGeo8R01PosZMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R01PosZMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R01PosZMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R01PosZMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R01PosZMask45
private noncomputable def m43 : Nat := certificateQuadGeo8R01PosZMask46
private noncomputable def m43c0 : Nat := certificateQuadGeo8R01PosZMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R01PosZMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R01PosZMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R01PosZMask50
private noncomputable def m47 : Nat := certificateQuadGeo8R01PosZMask51
private noncomputable def m48 : Nat := certificateQuadGeo8R01PosZMask52
private noncomputable def m49 : Nat := certificateQuadGeo8R01PosZMask53
private noncomputable def m49c0 : Nat := certificateQuadGeo8R01PosZMask54
private noncomputable def m50 : Nat := certificateQuadGeo8R01PosZMask55
private noncomputable def m51 : Nat := certificateQuadGeo8R01PosZMask56
private noncomputable def m52 : Nat := certificateQuadGeo8R01PosZMask57
private noncomputable def m53 : Nat := certificateQuadGeo8R01PosZMask58
private noncomputable def m54 : Nat := certificateQuadGeo8R01PosZMask59
private noncomputable def m55 : Nat := certificateQuadGeo8R01PosZMask60
private noncomputable def m56 : Nat := certificateQuadGeo8R01PosZMask61
private noncomputable def m57 : Nat := certificateQuadGeo8R01PosZMask62
private noncomputable def m58 : Nat := certificateQuadGeo8R01PosZMask63
private noncomputable def m59 : Nat := certificateQuadGeo8R01PosZMask64
private noncomputable def m60 : Nat := certificateQuadGeo8R01PosZMask65
private noncomputable def m61 : Nat := certificateQuadGeo8R01PosZMask66
private noncomputable def m62 : Nat := certificateQuadGeo8R01PosZMask67
private noncomputable def m63 : Nat := certificateQuadGeo8R01PosZMask68
private noncomputable def m64 : Nat := certificateQuadGeo8R01PosZMask69
private noncomputable def m64c0 : Nat := certificateQuadGeo8R01PosZMask70
private noncomputable def m64c450 : Nat := certificateQuadGeo8R01PosZMask71
private noncomputable def m65 : Nat := certificateQuadGeo8R01PosZMask72
private noncomputable def m66 : Nat := certificateQuadGeo8R01PosZMask73
private noncomputable def m67 : Nat := certificateQuadGeo8R01PosZMask74
private noncomputable def m68 : Nat := certificateQuadGeo8R01PosZMask75
private noncomputable def m69 : Nat := certificateQuadGeo8R01PosZMask76
private noncomputable def m70 : Nat := certificateQuadGeo8R01PosZMask77
private noncomputable def m71 : Nat := certificateQuadGeo8R01PosZMask78
private noncomputable def m72 : Nat := certificateQuadGeo8R01PosZMask79
private noncomputable def m73 : Nat := certificateQuadGeo8R01PosZMask80
private noncomputable def m74 : Nat := certificateQuadGeo8R01PosZMask81
private noncomputable def m75 : Nat := certificateQuadGeo8R01PosZMask82
private noncomputable def m76 : Nat := certificateQuadGeo8R01PosZMask83
private noncomputable def m77 : Nat := certificateQuadGeo8R01PosZMask84
private noncomputable def m78 : Nat := certificateQuadGeo8R01PosZMask85
private noncomputable def m79 : Nat := certificateQuadGeo8R01PosZMask86
private noncomputable def m80 : Nat := certificateQuadGeo8R01PosZMask87
private noncomputable def m81 : Nat := certificateQuadGeo8R01PosZMask88
private noncomputable def m82 : Nat := certificateQuadGeo8R01PosZMask89
private noncomputable def m83 : Nat := certificateQuadGeo8R01PosZMask90
private noncomputable def m84 : Nat := certificateQuadGeo8R01PosZMask91

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [93897, 298903, 93941, 126919, 52557, 71, 160684, 208480, 205402, 27155, 27085, 284598, 169402,
    27102, 26978, 340515, 63591, 69825, 180190, 136220, 69850, 217456, 205414, 108336, 260659,
    69765, 515, 34551, 52582, 199439, 288, 37593, 10131, 27285, 161249, 42680, 26863, 10445,
    94196, 64520, 107095, 161317, 266368, 10897, 282331, 335483, 64557, 193400, 70145, 104522,
    103264, 100852, 150309, 205605, 199508, 68357, 63600, 94522, 220324, 107232, 125178, 288009,
    303721, 70279, 123109, 284626, 242132, 11290, 286072, 266529, 148689, 104153, 317556, 229292,
    95477, 129901, 79891, 142749, 272184, 12081, 43694, 129799, 68329, 101242, 299960, 128584,
    136438, 303698, 12039, 12052, 267641, 11887, 261007, 39324, 348602, 195819, 61752, 80538,
    101209, 49977, 11079, 266602, 229026, 28068, 285483, 220124, 11923, 272047, 1480, 97337, 1684,
    94767, 2272, 35220, 205700, 95654, 64916, 267671, 266645, 272163, 95670, 53908, 35887, 12142,
    35948, 39380, 290023, 180330, 61724, 151001, 299083, 28406, 151025, 103380, 48603, 29266,
    158110, 80370, 189552, 161369, 12196, 39539, 163792, 1773, 107974, 28243, 198630, 167038,
    299209, 3990, 229484, 54442, 236595, 267055, 136752, 39762, 116745, 163552, 66509, 236625,
    271416, 130326, 123287, 103555, 206291, 142860, 3894, 325764, 101176, 270794, 199853, 2095,
    2800, 82169, 208906, 322313, 123331, 322502, 282433, 288276, 101861, 49795, 65328, 206556,
    348622, 151555, 12509, 82448, 338015, 151385, 14308, 195393, 262322, 294517, 153109, 293482,
    83101, 217850, 180894, 290895, 152051, 55549, 38546, 36859, 105319, 30742, 82812, 221442,
    282372, 303980, 188271, 96173, 223117, 61826, 97362, 205933, 266883, 112402, 170675, 189660,
    80694, 270775, 208860, 28783, 270868, 242023, 322543, 205741, 71182, 123307, 292185, 310215,
    195652, 348634, 266728, 127748, 169607, 321999, 348640, 177038, 197277, 185785, 29652, 97562,
    261196, 113081, 167094, 233655, 44202, 82248, 319448, 223256, 44213, 113098, 301821, 152152,
    272653, 67198, 267038, 96545, 29837, 348656, 266770, 101911, 268189, 72202, 278049, 229128,
    53029, 300108, 127074, 110114, 196600, 279347, 152398, 348684, 50800, 162209, 170838, 4202,
    218330, 137451, 233785, 186936, 322219, 4816, 319497, 82732, 152748, 348703, 110287, 123783,
    153415, 31670, 153434, 267136, 190507, 206077, 83985, 62464, 41253, 65277, 153548, 187835,
    228422, 261465, 67572, 16173, 138850, 338212, 85507, 200737, 55562, 30631, 5185, 152072,
    152092, 31968, 322689, 348706, 273286, 105282, 2316, 180397, 348721, 81791, 322492, 261517,
    104813, 266931, 81131, 166984, 151404, 2560, 109507, 54283, 200134, 81271, 28841, 67148,
    46166, 252857, 218213, 220488, 321162, 161918, 335523, 97647, 143132, 170211, 40782, 31129,
    233866, 113135, 171149, 189749, 29929, 44246, 221377, 170294, 302362, 137150, 83236, 112753,
    244312, 72376, 317775, 83322, 149193, 175922, 291370, 178291, 262051, 48639, 16718, 15215,
    142361, 74420, 128693, 50793, 131935, 262064, 181423, 84714, 44298, 18001, 254704, 164622,
    162264, 337604, 65167, 218304, 262083, 30152, 102205, 55238, 30190, 229605, 237164, 29085,
    250531, 132204, 152715, 221113, 132292, 3481, 181506, 244273, 144255, 105770, 18087, 299583,
    131233, 290847, 85267, 17394, 190291, 229858, 124997, 113470, 132592, 171247, 294358, 209685,
    30368, 228404, 123873, 149342, 139547, 54713, 113503, 17542, 4947, 248029, 85431, 250575,
    218485, 159564, 103859, 5641, 348748, 348761, 108097, 74222, 127689, 84314, 117355, 163956,
    14709, 348774]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 1, 2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [247846, 288107, 267966, 12932, 186909, 28923, 43145, 117597, 180896, 290075, 241066, 97825,
    218289, 46448, 4143, 65077, 299286, 248231, 4249, 16798, 268440, 278019, 267088, 65645,
    109921, 164415, 325068, 228301, 140513, 97089, 209697, 261879, 115169, 128950, 84227, 5176,
    74233, 250790, 348788, 348807, 348822, 320194, 45629, 284955, 36909, 348832, 348849, 348864,
    132914, 329690, 348882, 86197, 133027, 271034, 57029, 189377, 348901, 19291, 309477, 348924,
    19304, 334241, 188694, 348929, 142484, 242524, 267343, 202110, 348955, 67694, 348962, 348988,
    349002, 194544, 19484, 202165, 19578, 202185, 6562, 327585, 349009, 191234, 270482, 349033,
    349054, 57284, 213716, 256460, 64416, 114152, 118622, 19919, 19939, 57399, 322084, 19980,
    57426, 118693, 202358, 150001, 323230, 202596, 207123, 349058, 326922, 124116, 219047, 349085,
    103892, 148836, 146154, 349090, 57748, 172104, 337817, 336070, 299643, 241561, 251562, 305972,
    32580, 178440, 119022, 283284, 224346, 20598, 32607, 159616, 20705, 285090, 172236, 349104,
    349132, 296255, 296288, 153806, 87935, 227210, 166495, 245244, 176266, 74982, 254770, 349146,
    323588, 323626, 126612, 349153, 153942, 153985, 349182, 349188, 349201, 88145, 321493, 224693,
    119210, 349224, 349246, 349249, 188815, 327912, 154178, 323707, 349269, 245677, 349293, 53229,
    347141, 349308, 192376, 349322, 75786, 328267, 225072, 296968, 192483, 197045, 349339, 108159,
    324117, 237894, 349344, 331213, 306868, 314021, 339155, 349362, 89997, 347338, 349391, 324282,
    349398, 324312, 90147, 155461, 349421, 215400, 349428, 177750, 287863, 90243, 259460, 47605,
    349455, 242268, 347458, 99566, 326172, 264461, 328660, 8688, 349471, 293351, 349474, 168079,
    276115, 234434, 272078, 349488, 219487, 60047, 349508, 90736, 349534, 250035, 177780, 349540,
    349558, 349571, 349598, 349604, 264673, 259490, 9395, 193035, 349630, 291139, 165349, 215853,
    269316, 264770, 23829, 260442, 90987, 349633, 349649, 60172, 349678, 264847, 349680, 349703,
    337263, 62725, 47706, 60233, 248791, 337300, 121218, 326573, 346417, 225476, 349723, 337338,
    349734, 187982, 349745, 232356, 349764, 207806, 329054, 33749, 349782, 196374, 349802, 349819,
    349836, 267582, 99971, 336826, 349845, 349857, 347777, 349887, 349898, 216274, 271351, 156678,
    100071, 42114, 315440, 221851, 128379, 156720, 349914, 134346, 276891, 278755, 349926, 301705,
    47896, 24902, 349948, 297975, 265320, 234675, 349962, 42249, 349977, 25015, 291453, 258962,
    53316, 227595, 349992, 350015, 350025, 141578, 126789, 350038, 350062, 350076, 350090, 216977,
    350098, 92901, 25666, 185394, 161753, 141723, 265768, 321643, 265783, 314705, 176711, 135395,
    162958, 350118, 142614, 350133, 350144, 165795, 157408, 326983, 233285, 204734, 350166,
    331285, 42478, 258282, 226134, 350177, 350204, 267591, 93349, 210589, 350218, 226163, 26135,
    93485, 111232, 122749, 246946, 26166, 350228, 350244, 350260, 205160, 176927, 26211, 266096,
    314772, 221940, 325128, 329930, 205218, 136059, 185647, 300078]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 1, 2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26, 26584, 66310, 66868, 45167, 195215, 9964, 69638, 63069, 69627, 34324, 34501, 260651, 26931,
    266340, 34393, 27062, 63977, 233537, 279234, 266365, 383, 10409, 266322, 129677, 737, 34640,
    70015, 68277, 108278, 260732, 48895, 266451, 247944, 103048, 142051, 139296, 10627, 217476,
    103162, 45901, 94466, 147128, 79247, 53570, 66972, 35815, 34925, 10321, 34769, 42945, 94028,
    10462, 94883, 39482, 78916, 44574, 28325, 71086, 112241, 139360, 70248, 54052, 44024, 101007,
    266550, 150624, 227844, 197, 268219, 195828, 266579, 39527, 266638, 37973, 63213, 163775,
    95430, 111529, 793, 111331, 163086, 271473, 266839, 124768, 37635, 79038, 28487, 44601, 80085,
    45229, 3699, 124604, 35969, 140108, 210944, 79619, 105257, 40552, 205873, 28440, 104372,
    266868, 2402, 189312, 196510, 267705, 81100, 136655, 67163, 112472, 73008, 266750, 151480,
    266761, 143118, 273485, 55259, 15715, 85798, 113428, 261775, 176962, 272971, 41305, 68791,
    17643, 131507, 72732, 262402, 267655, 269619, 35845, 79707, 150833, 158046, 35232, 54066,
    199749, 53804, 11711, 44079, 115832, 53897, 49962, 11094, 266494, 3737, 260911, 243315,
    267691, 196147, 271525, 123274, 54097, 116127, 81713, 111571, 169872, 266902, 321293, 266966,
    3969, 185856, 71809, 280126, 151327, 158528, 266981, 14033, 169934, 270755, 115997, 226828,
    164145, 261240, 269673, 14217, 201219, 103696, 66521, 101427, 261395, 211553, 243673, 164223,
    206571, 97627, 81505, 243302, 228105, 269685, 35388, 83659, 5575, 164309, 209292, 189369,
    85763, 46561, 162345, 177428, 53164, 36691, 242461, 181127, 46619, 132370, 41204, 261781,
    55415, 267165, 206102, 267177, 85849, 261472, 84153, 285441, 17730, 85529, 72764, 267210,
    262287, 5282, 201980, 262956, 262990, 182421, 267355, 267384, 19754, 57253, 350272, 20114,
    255440, 350298, 296059, 267767, 350316, 271922, 232168, 350325, 267558, 267804, 9694, 178743,
    350337, 350357, 350379, 265957, 277598, 122705, 319286, 324890, 122892, 185698]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [69611, 109173, 69872, 38753, 37570, 37563, 100710, 66348, 10559, 63164, 64699, 124470, 26782,
    103027, 64077, 266476, 104421, 49862, 261028, 261012, 96115, 70814, 35260, 70544, 94815,
    136677, 111426, 83852, 209356, 123455, 267192, 72701, 346815, 273273, 98411, 264980, 265001,
    266025, 266171]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [37512, 48458, 37563, 109173, 69872, 157994, 38753, 103104, 10559, 100710, 241177, 78904, 63164,
    124470, 26782, 64077, 260951, 96115, 70814, 266476, 11558, 261028, 261012, 80514, 95383,
    112558, 49595, 220400, 261569, 38256, 317466, 74011, 72701, 74063, 273273, 98411, 208588,
    213872, 20335, 264980, 204367, 266025]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [69611, 109173, 69872, 64461, 37570, 38757, 37563, 103027, 64699, 79873, 124470, 298924, 101526,
    35017, 104421, 49862, 35400, 95109, 1518, 96140, 11836, 70544, 39560, 12654, 80717, 282498,
    111426, 83852, 209356, 123455, 346815, 201549, 207033, 20335, 265001, 298644]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [48458, 109173, 69872, 38757, 298924, 103104, 37570, 66348, 103027, 35400, 100953, 260951,
    96115, 49595, 112376, 814, 136677, 260924, 158376, 95109, 147217, 112558, 270565, 95213,
    282498, 272202, 54558, 48936, 250522, 317466, 51050, 83844, 350384, 123455, 181600, 346815,
    201549, 98411, 350406, 213872, 156214, 204367, 266025, 298644, 266171]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [26584, 103001, 66868, 69627, 63069, 34501, 48458, 38757, 34393, 260651, 266340, 27062, 208151,
    272134, 103104, 539, 63977, 106993, 27122, 26834, 383, 266455, 70015, 103071, 241177, 94466,
    142051, 78916, 260732, 247944, 68277, 79487, 197, 100721, 94252, 208464, 10335, 45716, 10462,
    39499, 44574, 10409, 175752, 222516, 10559, 103162, 737, 147128, 45901, 79247, 217476, 10627,
    112241, 11558, 220761, 64731, 53570, 266638, 270565, 111335, 161355, 100953, 180311, 95213,
    70248, 94391, 260951, 150628, 227844, 163775, 95430, 64031, 94873, 94883, 193318, 101048,
    37568, 195828, 101007, 3699, 96109, 79619, 61792, 71086, 37973, 107891, 107077, 111832, 11957,
    54052, 269619, 79707, 266579, 147217, 35232, 95516, 49595, 260911, 112174, 188174, 28487,
    35853, 35096, 158044, 96115, 1454, 101100, 112558, 1644, 189539, 80419, 40550, 53899, 49962,
    147431, 112376, 221998, 81672, 194014, 101414, 115997, 164145, 261240, 282516, 98161, 104736,
    123169, 45229, 270038, 35132, 49921, 1823, 162043, 68527, 268472, 105255, 39622, 260889,
    64944, 158153, 80908, 266868, 209002, 143033, 226778, 266966, 71809, 38256, 169184, 67163,
    158528, 350424, 96417, 350445, 13128, 166281, 321363, 104715, 226828, 208941, 250158, 272202,
    130458, 136750, 108949, 175901, 268573, 163371, 14217, 66521, 101427, 261395, 97627, 81505,
    243298, 350459, 261307, 130074, 335598, 136604, 110083, 142314, 176076, 327205, 185958,
    189369, 290212, 85057, 268453, 261775, 51089, 178210, 350384, 181588, 142435, 267165, 303311,
    206110, 55473, 3538, 40450, 36829, 3617, 144513, 5102, 273273, 72732, 262402, 63256, 16345,
    64770, 64765, 70667, 68503, 150851, 111855, 95383, 1724, 28132, 205873, 64961, 260167, 80953,
    271525, 112600, 243623, 111571, 170121, 209454, 140069, 196510, 13587, 266959, 43037, 14777,
    271513, 35501, 243585, 187058, 42901, 200979, 211097, 321293, 280126, 61880, 281488, 290143,
    293252, 267006, 229457, 290152, 280938, 187605, 208913, 71887, 40067, 55689, 269673, 130002,
    350478, 201219, 211553, 266761, 254982, 301613, 29887, 269685, 152239, 303244, 290188, 261588,
    229679, 268338, 83111, 262336, 273043, 195321, 104988, 112770, 143443, 55217, 250522, 170984,
    164309, 209292, 317466, 102211, 271613, 233928, 261708, 46561, 200581, 171206, 167606, 18075,
    36691, 83830, 259722, 55315, 41204, 261783, 15933, 261794, 261817, 261829, 211181, 97107,
    239921, 85388, 132703, 85825, 273619, 74011, 170578, 17635, 105244, 85529, 40524, 131532,
    50380, 350483, 322676, 278255, 212711, 262287, 201549, 327073, 98411, 267969, 201980, 274367,
    267315, 262962, 262990, 32200, 263018, 350406, 253847, 202200, 87157, 19754, 145823, 350503,
    57488, 213872, 350521, 255440, 66642, 350541, 350559, 43377, 263555, 350575, 263603, 219151,
    163292, 350579, 178549, 328421, 275965, 248755, 276008, 336649, 350601, 350623, 257517,
    271922, 350637, 232168, 156185, 60145, 216009, 156294, 227549, 264980, 267558, 121546, 9694,
    204321, 350643, 350656, 315437, 204367, 148885, 307913, 350682, 350699, 290576, 290605,
    289718, 43478, 350715, 350733, 350744, 350357, 330141, 269826, 290727, 289878, 37378, 253513,
    265943, 62951, 265957, 139766, 350761, 126880, 266025, 350780, 204927, 350789, 350813, 350817,
    100539, 350837, 350857]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 267825, 66310, 45167, 208649, 37533, 266322, 34324, 233537, 42945, 129677, 103048, 63164,
    111529, 266365, 322203, 124470, 37635, 94832, 34769, 64077, 39527, 26782, 284670, 63315,
    208829, 28440, 266750, 206041, 78904, 39073, 260924, 11130, 261012, 266476, 140108, 114892,
    272052, 196471, 266902, 112472, 73008, 83659, 82680, 144142, 3505, 319359, 132370, 55457,
    262913, 262956, 208588, 350868]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26, 267825, 69612, 45167, 199383, 166773, 66348, 94110, 124470, 63164, 26782, 272006, 34769,
    64077, 79919, 150265, 37648, 39073, 272081, 163817, 94416, 78904, 94028, 53981, 261012, 44058,
    1610, 2288, 42875, 196471, 2072, 5329, 168507, 241129, 161939, 271569, 98250, 131258, 153506,
    152933, 350895, 263230, 100382]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 45167, 66310, 69638, 9964, 233537, 266322, 26931, 109173, 34324, 266365, 129677, 168415,
    298924, 103048, 42945, 26782, 66348, 108278, 123230, 111529, 34925, 260924, 35400, 39527,
    266550, 37635, 140108, 150766, 284670, 28440, 139360, 267705, 73008, 266750, 161939, 98181,
    181600, 131507, 35177, 34769, 28325, 35969, 199749, 29293, 53804, 11711, 243315, 272052,
    196147, 116127, 55590, 38194, 266902, 151327, 291541, 158675, 35388, 48936, 83659, 82680,
    132370, 83844, 267177, 124768, 85849, 261472, 68791, 284919, 17730, 262913, 262956, 203634,
    350316, 350337, 122705, 298644]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [267825, 69612, 166773, 69638, 34324, 27021, 69691, 66348, 150378, 321389, 150342, 161480,
    34925, 78904, 64530, 27315, 94110, 229053, 37633, 298924, 272006, 79919, 220395, 109173,
    42875, 179235, 299099, 190557, 266365, 35177, 49275, 95250, 48910, 11711, 28390, 28264,
    115659, 196471, 81749, 193664, 206457, 253626, 293608, 185766, 300611, 137020, 161939, 14321,
    170761, 131713, 17906, 262002, 319410, 153506, 350895, 290543, 297620, 61272, 242767, 290788]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26, 69611, 26584, 66310, 66868, 195215, 69638, 9964, 69627, 10409, 63069, 38757, 34324, 64681,
    383, 69872, 79132, 109173, 233537, 266365, 142051, 129677, 103048, 217476, 298924, 37570,
    79247, 34925, 45901, 35815, 53570, 10321, 103027, 66348, 64049, 48895, 79024, 64699, 139360,
    220765, 254348, 49862, 44024, 158376, 287238, 39527, 140108, 115832, 37973, 124768, 72732,
    74107, 63256, 350899, 3677, 104421, 54052, 35400, 269619, 268219, 101007, 266579, 68502,
    46255, 199749, 12019, 116127, 13550, 261261, 302534, 129503, 123655, 38395, 326525, 46592,
    15829, 261783, 83844, 132563, 176962, 144386, 190557, 237006, 85849, 201454, 117324, 131507,
    85529, 335680, 67336, 337376, 16331, 97222, 327073, 5290, 35017, 267655, 95109, 270038, 35969,
    1429, 101568, 96140, 44079, 95010, 71013, 80454, 39560, 266550, 53897, 80910, 140204, 322466,
    180404, 81713, 209024, 81749, 169872, 267705, 136655, 103578, 13569, 266966, 164045, 71809,
    151327, 163383, 48297, 166332, 82233, 239800, 112472, 266750, 326890, 40719, 54558, 14217,
    254932, 206571, 228109, 72127, 322588, 206588, 130051, 130238, 335598, 180625, 209224, 35388,
    132370, 41204, 188372, 294926, 144323, 350384, 180035, 47133, 177482, 206095, 196669, 126347,
    206110, 113486, 267731, 261852, 123455, 4996, 68791, 195453, 158866, 3645, 153047, 350920,
    72764, 267210, 201549, 350941, 57253, 350958, 20124, 32392, 133882, 133916, 189392, 296059,
    191382, 207276, 267767, 329765, 232429, 350963, 267804, 165929, 166704, 350982, 178743,
    350337, 204321, 350999, 187404, 125457, 122548, 126880, 61290, 293445, 204949, 290788, 122705,
    298644, 233369, 324890, 211393, 324898, 127231, 165955, 208016, 129095, 350855, 235646,
    175653, 142005, 308794, 208061, 208109]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [63941, 45167, 266340, 34393, 27062, 34608, 94374, 247944, 108278, 63977, 315, 10462, 139296,
    101526, 94883, 293634, 770, 64530, 28325, 111331, 70248, 54097, 80717, 267165, 322825, 64461,
    28487, 217742, 80085, 266638, 53804, 70544, 63213, 130095, 196147, 12654, 111571, 196510,
    73008, 163371, 101427, 211553, 111426, 243673, 266761, 46619, 209356, 55415, 326368, 51167,
    266839, 19754, 207033, 350298, 286648]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [34393, 45167, 94163, 27062, 103104, 34608, 266340, 108278, 94374, 70015, 63977, 247944, 139296,
    101526, 10462, 293634, 94883, 208478, 45229, 28325, 233647, 111331, 70248, 54097, 267165,
    267177, 322825, 28487, 217742, 266638, 53804, 112558, 210944, 150624, 227844, 315594, 163086,
    54760, 196510, 38194, 321293, 294437, 280126, 163371, 101427, 211553, 243673, 164223, 142314,
    273619, 262402, 346821, 19754, 350298, 267558, 286652]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [63941, 45167, 58, 34393, 94163, 101526, 115507, 94883, 149889, 64731, 315, 208478, 770, 11442,
    210723, 94028, 64530, 28325, 48901, 294124, 80717, 117855, 295022, 322825, 206218, 64461,
    95316, 30689, 96115, 63293, 1634, 198159, 70544, 210970, 73008, 312853, 163371, 211553, 12492,
    261279, 111426, 243673, 82487, 326696, 105781, 351009, 64252, 19754, 65921, 323206, 350298,
    57670, 93259, 38725, 149873, 228995]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [63941, 58, 94163, 79096, 45878, 109308, 101526, 94883, 63977, 293634, 139296, 315, 208478,
    94028, 64530, 11442, 210723, 217742, 233647, 111331, 48258, 85814, 266638, 96115, 112558,
    79619, 1644, 198159, 79652, 42875, 54760, 189576, 143063, 14957, 163371, 101427, 211553,
    164223, 266761, 253542, 200370, 142314, 326696, 351009, 261817, 63780, 51167, 17688, 123499,
    65921, 350298, 100409, 286648, 104025, 228995]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [66310, 69638, 34324, 48458, 38757, 27013, 94163, 269859, 63977, 272134, 298924, 301746, 125495,
    109173, 266365, 44574, 45716, 129677, 49238, 266455, 42610, 103048, 208464, 103104, 94466,
    70015, 69936, 38879, 193318, 298998, 35177, 293634, 101048, 39499, 142051, 338060, 34925,
    27364, 346684, 150342, 109243, 222516, 26834, 161480, 150303, 321389, 39216, 169493, 217476,
    94732, 79619, 150902, 299031, 109287, 10321, 64049, 125777, 66348, 35400, 96109, 115832,
    310173, 107079, 316025, 129862, 161355, 79024, 28502, 95109, 233647, 158917, 227844, 270565,
    104549, 94883, 70248, 210937, 3699, 95250, 124933, 222572, 220761, 136356, 54052, 101007,
    199749, 140108, 42875, 266550, 150628, 64944, 111331, 289992, 315594, 48258, 129743, 217742,
    158201, 158376, 1454, 112558, 96140, 49921, 12019, 150766, 70748, 53897, 260911, 317544,
    279292, 299099, 68503, 123230, 103324, 105255, 40550, 49962, 282346, 180257, 239800, 123653,
    64770, 150796, 266638, 150851, 46255, 95383, 1644, 80437, 1724, 289977, 312864, 116127, 54760,
    266926, 71537, 193664, 340639, 294437, 164045, 104888, 198512, 14033, 40049, 166332, 290152,
    101414, 280942, 270753, 115997, 269673, 350478, 14217, 101427, 164223, 253542, 38395, 284862,
    48936, 3538, 137619, 40450, 158044, 96115, 1429, 29293, 35132, 243315, 317751, 42976, 266868,
    351039, 130291, 35474, 158305, 292300, 261524, 272117, 12873, 177343, 36262, 268258, 50472,
    248891, 189741, 35583, 193593, 293252, 65305, 2935, 178799, 321363, 292371, 55689, 351054,
    29788, 163173, 272202, 54558, 206588, 299497, 335598, 123694, 139426, 152239, 82497, 291021,
    36436, 15034, 83110, 50677, 123378, 73318, 351058, 319461, 167453, 40213, 116909, 17938,
    139451, 116943, 83517, 152484, 115140, 105088, 320188, 152580, 309120, 98181, 315047, 85115,
    320121, 4912, 149311, 319359, 83844, 190557, 132703, 294963, 124769, 346789, 131507, 131532,
    337376, 74107, 63518, 212711, 31963, 327073, 98411, 5290, 62078, 147246, 70667, 45229, 150833,
    270038, 220458, 66426, 351087, 322466, 116106, 271525, 189707, 200916, 71560, 281654, 96293,
    81215, 81912, 261328, 319433, 293608, 185766, 240738, 321293, 2783, 261344, 71322, 46847,
    109525, 187605, 195860, 185907, 4080, 209526, 130002, 107361, 109730, 151524, 200332, 228109,
    82477, 142314, 35388, 73198, 170761, 111881, 14440, 131774, 143932, 320168, 50764, 338130,
    140395, 116519, 229084, 112806, 294579, 17996, 236862, 304846, 83659, 170984, 168664, 152651,
    290212, 310258, 351101, 171206, 294896, 167614, 229823, 261775, 178159, 83828, 343885, 41204,
    294926, 350384, 137558, 211181, 252928, 206110, 273263, 261852, 273619, 68791, 284919, 5151,
    322672, 123503, 72764, 201549, 74249, 124815, 351108, 48712, 171390, 290318, 351127, 18454,
    351150, 351158, 237601, 313373, 267315, 234145, 305498, 107609, 295801, 351171, 57253, 351191,
    145823, 65921, 57506, 267393, 350298, 296059, 351201, 207276, 323434, 306024, 43377, 179970,
    43394, 227184, 227269, 224608, 309770, 331141, 351225, 88061, 253168, 75163, 166894, 351246,
    173214, 183779, 296886, 59200, 296991, 8371, 219404, 351253, 173420, 155196, 320960, 317379,
    318458, 302397, 99376, 299730, 351270, 351281, 128239, 173713, 120701, 59424, 351308, 264412,
    326806, 23203, 326816, 314241, 215717, 257517, 177805, 336699, 351322, 156212, 302080, 186302,
    207707, 264980, 351335, 24273, 347774, 350337, 121681, 77282, 232554, 351358, 91571, 315437,
    204367, 148885, 91745, 100081, 162806, 307913, 219664, 43480, 350733, 351360, 351387, 225848,
    225860, 351401]
private theorem eq17c0 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 1, 4) (1, 1, 0)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [42179, 300171, 216603, 351408, 257988, 239043, 351431, 351442, 351465, 351478, 93063, 351502,
    125457, 246909, 126880, 351508, 350789, 298644, 324890, 139276, 122798, 298779, 286652,
    351535, 136148, 142007, 314887]
private theorem eq17c450 : m17c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 1, 4) (1, 1, 0)
  c17c450 = m17 := by decide +kernel
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 1, 4) (1, 1, 0) (c17c0
  ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [26, 26584, 66868, 63069, 260651, 69627, 34393, 9964, 233537, 266340, 260724, 10409, 266322,
    737, 94374, 383, 112241, 37570, 139296, 45901, 10627, 53570, 168415, 235143, 42945, 95213,
    100953, 10462, 94036, 247944, 69872, 266579, 163775, 111529, 196510, 78916, 28487, 195828,
    260951, 35969, 11711, 205873, 112376, 139360, 293984, 111832, 81713, 38194, 273485, 102211,
    85798, 164713, 267165, 181600, 85529, 72732, 262402, 63256, 262287, 35017, 269619, 79707,
    254348, 147217, 101100, 95516, 80454, 37973, 11094, 3737, 158155, 80908, 140204, 272052,
    101648, 12753, 266902, 266966, 67163, 166281, 104715, 226828, 164145, 261240, 266750, 163371,
    66521, 211553, 277952, 5575, 143443, 55217, 164309, 189369, 317466, 46561, 85057, 200581,
    15715, 281056, 132370, 261783, 144323, 237006, 117324, 50380, 322825, 201980, 262956, 262990,
    350406, 267382, 19754, 20114, 32538, 350316, 350623, 328885, 350325, 267558, 178743, 350357,
    330141, 351536, 337050, 350857]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [26584, 103001, 66868, 63069, 69627, 34393, 260651, 208151, 157767, 103071, 64530, 10409, 48811,
    100721, 383, 94252, 27062, 10627, 112241, 78916, 49900, 39622, 11558, 235143, 148642, 10462,
    45901, 351563, 94391, 79707, 199760, 163775, 179235, 319336, 94036, 28487, 129959, 254348,
    260951, 79919, 95213, 111832, 108291, 348541, 272145, 195828, 48910, 198159, 49595, 148736,
    38192, 266966, 350424, 281488, 350445, 226828, 261240, 261395, 317466, 160994, 181600, 273273,
    262402, 63256, 262287, 53981, 104421, 123169, 35853, 147217, 111855, 101100, 80419, 28264,
    160812, 95516, 63315, 37973, 260889, 205873, 147431, 158153, 112376, 180311, 351572, 101648,
    12753, 196510, 266904, 206457, 317641, 205947, 291541, 166281, 208941, 266750, 211553, 266761,
    12559, 161832, 280465, 152251, 143443, 250522, 102211, 271613, 46561, 85057, 200581, 149287,
    255963, 15715, 281056, 46591, 261783, 105162, 55473, 85825, 74049, 62056, 50380, 267969,
    201980, 262990, 350406, 267349, 350895, 65912, 19754, 255440, 350559, 221767, 263555, 163292,
    350579, 248755, 176496, 203634, 176523, 336649, 350623, 156185, 351598, 264999, 289718,
    350715, 299847, 350744, 277403, 135387, 351536, 351606, 350837, 350857]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [26584, 26660, 66868, 69627, 58, 195213, 9964, 64504, 44721, 125529, 64530, 208151, 266322,
    94094, 383, 27606, 42945, 27645, 10627, 315, 94436, 266579, 157824, 148642, 103027, 27810,
    260977, 235143, 37570, 94711, 37700, 129959, 240989, 52814, 254348, 115925, 158935, 199210,
    351626, 284640, 179235, 314929, 150482, 210723, 79654, 39560, 49520, 169872, 266904, 136655,
    40719, 69872, 35017, 35969, 101568, 71013, 95431, 293984, 11442, 81713, 266966, 187118,
    351633, 143063, 130238, 40162, 29907, 5575, 96930, 102211, 164713, 85814, 181600, 63794,
    117324, 71505, 11709, 44079, 28390, 198159, 80454, 37973, 28711, 115712, 28727, 2368, 180404,
    81688, 101648, 189576, 169171, 35543, 116283, 322235, 312183, 2793, 294256, 101815, 95808,
    208941, 266750, 200370, 152249, 153163, 190109, 218347, 351651, 271613, 96968, 190442, 351675,
    4903, 181127, 46592, 132370, 322633, 326696, 261783, 144323, 132563, 51167, 113486, 267731,
    237006, 195453, 158866, 304663, 153047, 97222, 351683, 67658, 201980, 351706, 351727, 224004,
    20124, 133916, 329765, 325932, 234286, 90695, 336635, 337577, 350623, 264999, 204219, 178743,
    77277, 187404, 300199, 176599, 219602, 331520, 350715, 77863, 106794, 330141, 351739, 78713]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [26584, 26660, 69627, 34393, 195213, 9964, 285438, 340018, 10409, 94252, 157750, 103071, 157767,
    44721, 64530, 48811, 208151, 100721, 266322, 94094, 157783, 27645, 351563, 125529, 94436,
    79151, 235143, 157824, 148642, 10462, 70910, 199210, 52814, 199760, 108291, 319336, 94036,
    37665, 27315, 37700, 35017, 129959, 115712, 205873, 196510, 266904, 63794, 78916, 210872,
    111855, 48910, 79654, 208245, 39560, 37973, 28711, 95213, 179235, 148738, 35543, 73169, 29907,
    190109, 317466, 164713, 85814, 181600, 117324, 104421, 150813, 147217, 70815, 11026, 28390,
    198159, 71013, 95524, 158155, 112376, 809, 205897, 180404, 196471, 351572, 81688, 101648,
    189576, 252782, 320628, 206457, 322235, 312183, 291541, 187118, 143063, 40674, 303172, 266761,
    287899, 152251, 294557, 162164, 143443, 164309, 160994, 132333, 85057, 50240, 4903, 281056,
    46592, 105162, 113486, 237006, 195453, 74049, 351745, 351683, 67658, 267382, 20124, 316301,
    221767, 351768, 291776, 163292, 296869, 324075, 351785, 176498, 336635, 176523, 336649,
    350623, 351598, 174498, 331520, 351799, 299847, 106794, 106836, 351536, 351606, 351817,
    233205, 351739, 129095, 277777, 78713]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [69612, 34393, 195213, 160684, 48811, 285438, 111822, 94252, 208151, 49506, 340515, 199425,
    34640, 94036, 103071, 27228, 35177, 78916, 208478, 180190, 64530, 38804, 193318, 101048,
    69936, 157886, 27297, 66348, 10462, 125510, 103104, 27315, 260745, 49294, 126942, 94110,
    79151, 10321, 150276, 282331, 249494, 189470, 186891, 39216, 290994, 298953, 94732, 27387,
    103370, 351830, 11236, 281599, 125548, 266417, 103263, 42696, 94917, 193412, 260758, 10797,
    210937, 104361, 115597, 35214, 311421, 45901, 35845, 195357, 42875, 289977, 267641, 103406,
    45973, 291475, 928, 45951, 123251, 289965, 104139, 229053, 176844, 158060, 11933, 180257,
    220761, 302308, 104153, 136352, 48258, 70248, 266638, 158044, 111855, 285475, 220124, 282346,
    290976, 266551, 40550, 37718, 261054, 266645, 94883, 70910, 96109, 158113, 53745, 95524,
    53981, 12142, 39855, 95383, 163887, 79619, 68527, 112285, 1480, 150851, 272081, 115868, 39539,
    272163, 12052, 104736, 96140, 115712, 150902, 64765, 49921, 3737, 100901, 205700, 189566,
    205873, 351087, 260167, 148976, 290800, 54093, 304146, 127052, 243623, 194014, 220476, 254898,
    82849, 193664, 280899, 223176, 123569, 322227, 29652, 96433, 160898, 290152, 208906, 71887,
    338109, 261240, 82366, 136752, 95904, 38395, 217708, 28132, 105315, 170111, 266684, 42976,
    80953, 61826, 211600, 255540, 5316, 293216, 147343, 130133, 148738, 111571, 1963, 110030,
    271489, 266959, 292187, 293498, 250626, 281652, 292300, 266728, 13635, 200961, 243587, 81215,
    211786, 81904, 12873, 67108, 28841, 67148, 159050, 253626, 268258, 50474, 343362, 280126,
    321160, 35583, 241231, 351853, 350424, 187694, 161885, 178051, 198574, 14033, 82169, 290867,
    67177, 226808, 229480, 351856, 351883, 130002, 351899, 226584, 167110, 350478, 272202, 130450,
    54558, 137020, 101911, 338015, 72202, 280465, 158724, 270113, 14338, 131658, 229679, 16507,
    284776, 43155, 270175, 140716, 211971, 249768, 143350, 140395, 84665, 107510, 248971, 67257,
    3221, 161586, 137422, 31466, 186600, 233804, 152894, 240774, 98250, 15933, 293534, 262386,
    166459, 226703, 209697, 239921, 51231, 63518, 5176, 3750, 189605, 28769, 197570, 285490,
    198187, 348634, 261555, 206457, 293608, 36262, 71790, 317641, 299211, 261344, 236518, 350445,
    222849, 14897, 293252, 338086, 39762, 136574, 14217, 66509, 243298, 228109, 272098, 84411,
    168433, 96687, 293480, 273359, 111881, 300441, 261950, 44242, 153180, 124713, 73318, 131785,
    16565, 151701, 118016, 320168, 197644, 300476, 301907, 50772, 170071, 73460, 346049, 351916,
    96912, 3135, 83456, 248231, 179515, 351926, 153279, 17996, 236707, 317805, 301934, 229506,
    74539, 107166, 351936, 288310, 113253, 288210, 105053, 164298, 14506, 31406, 170911, 72619,
    188518, 159419, 15554, 83830, 46591, 290253, 62406, 137525, 83940, 30360, 205785, 65277,
    211183, 303311, 149351, 209407, 126387, 250594, 41305, 55551, 38546, 5102, 17698, 84227,
    131532, 102342, 62056, 322672, 72764, 206852, 148733, 3832, 103585, 13664, 13889, 199853,
    339641, 311506, 108928, 101414, 286871, 12509, 71474, 290188, 82497, 163430, 287899, 291021,
    256092, 176094, 290826, 290891, 16620, 31258, 73426, 162184, 123751, 128693, 273392, 65140,
    222981, 130785, 270189, 138815, 105490, 254704, 270194, 130871, 65186, 72526, 137320, 140460,
    15406, 14483, 48995, 260278, 197493, 151808, 18087, 312649, 47070, 51109, 290046, 288128,
    102274, 144450, 35776, 228422, 69261, 163276, 74049, 82786, 248064, 131438, 85556, 123499,
    327073, 74235, 124815, 321346, 217850]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [131713, 137123, 162164, 40839, 143360, 262375, 229948, 84751, 267874, 151781, 206142, 31823,
    30447, 351964, 43309, 237011, 84185, 348748, 351981, 290257, 290284, 290291, 244423, 48712,
    287913, 351992, 268713, 290937, 110398, 352005, 341205, 352016, 352047, 352050, 352070,
    348864, 132914, 352082, 352105, 351127, 351146, 291399, 352113, 171499, 171518, 352132,
    282852, 303318, 86265, 118367, 177559, 86341, 147987, 352157, 256117, 352174, 352183, 352200,
    352213, 149546, 148039, 352229, 290352, 352241, 213295, 352271, 105929, 352284, 290375,
    218767, 271019, 293116, 113909, 145250, 274233, 352290, 145306, 106090, 262826, 113959,
    352308, 290415, 287536, 309463, 350895, 352329, 87189, 271732, 350958, 202250, 303356, 263186,
    118650, 57376, 352339, 352352, 352379, 300010, 208575, 19986, 352388, 240479, 57529, 326911,
    251422, 352400, 350521, 124116, 251447, 352421, 352438, 332155, 352461, 245088, 352464,
    247413, 352488, 118888, 207217, 351201, 350559, 256608, 274737, 32538, 198969, 352504, 241561,
    352516, 323416, 224346, 280179, 245154, 352538, 179970, 350575, 230883, 352552, 164825,
    191591, 352572, 352588, 74874, 339712, 352595, 323514, 163292, 176264, 352615, 291099, 346578,
    88061, 315337, 352627, 352654, 293553, 352665, 7030, 214332, 102625, 352675, 352695, 256690,
    7101, 352714, 154218, 154251, 227317, 352721, 352744, 172484, 197991, 7295, 286088, 352756,
    326395, 191908, 199313, 127182, 352782, 253270, 275139, 58198, 119542, 7340, 352796, 323835,
    340585, 32782, 346654, 172559, 183265, 352813, 75488, 251818, 352828, 352843, 296669, 47496,
    289171, 352850, 188844, 296690, 319774, 272209, 99111, 172991, 187291, 338868, 22082, 173011,
    291436, 309878, 340832, 219295, 352873, 214894, 75736, 296855, 352884, 167909, 75786, 59142,
    352897, 328279, 275835, 59200, 215065, 173333, 352912, 339030, 352934, 352945, 8332, 215083,
    8371, 264331, 59346, 286056, 178549, 155171, 22703, 339080, 257266, 331507, 247915, 324152,
    352974, 299704, 352988, 328491, 352994, 347323, 353020, 243014, 339196, 22883, 220717, 240110,
    66735, 353036, 161680, 293585, 238186, 353042, 353063, 155551, 353083, 166920, 278543, 353092,
    215487, 90382, 47613, 247486, 173824, 51708, 192640, 353110, 353120, 184271, 248140, 353147,
    353154, 353171, 353187, 120979, 353210, 289379, 23448, 353226, 353238, 264570, 238441, 353263,
    76867, 241752, 45026, 353266, 353292, 203550, 234415, 353302, 174080, 269300, 292847, 339356,
    290543, 353312, 91075, 307427, 353336, 339386, 203968, 204031, 156294, 279469, 66033, 216029,
    184750, 24002, 47713, 91194, 324423, 91246, 353354, 184789, 227549, 340604, 264980, 121511,
    60480, 33749, 276694, 195156, 177824, 353371, 339549, 339556, 44524, 349800, 351335, 353384,
    174579, 91513, 9729, 340790, 347774, 232539, 353407, 347777, 204367, 265133, 279472, 297851,
    91753, 278733, 91796, 91815, 235375, 315456, 350699, 265191, 290576, 353420, 353428, 342560,
    100134, 290612, 353441, 353458, 156804, 299860, 225848, 92120, 24985, 92164, 92213, 319902,
    351403, 42179, 278795, 301722, 42249, 129438, 291453, 353478, 225912, 134594, 53316, 92282,
    289753, 25098, 287667, 238762, 286797, 228905, 278880, 350076, 353503, 353515, 353520, 185198,
    219949, 204449, 92567, 157013, 52182, 25411, 353544, 219971, 134880, 134911, 248542, 353556,
    293427, 146625, 204617, 216882, 286145, 254291, 62951, 353573, 353586, 217140, 291463, 343027,
    148572, 350761, 26042, 353613, 139795, 350780, 353629, 353638, 350789, 93485, 210634, 61344,
    61361, 353658, 157466, 247052, 353672, 220029, 286652, 353692, 353711, 353724, 277772, 353728]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1,
  0) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [353752, 205285, 350837, 266199, 353775, 353779, 308800, 300078, 353802, 353813, 353825, 277796]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1,
  0) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1, 0)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23 : List Nat :=
  [267825, 93897, 126919, 166773, 38757, 67, 63069, 48174, 48462, 260651, 268016, 93959, 268011,
    69691, 48827, 208482, 69850, 94416, 387, 43697, 38879, 269859, 272006, 38944, 129676, 150303,
    78904, 63977, 45716, 108336, 233539, 199383, 129735, 27062, 150265, 142051, 293634, 45809,
    205414, 150378, 277842, 107232, 70277, 10131, 27085, 197, 111297, 205605, 280780, 39023,
    255606, 11957, 217510, 115625, 2288, 64031, 353847, 79891, 279282, 272354, 107077, 147217,
    103380, 220395, 11856, 280964, 11791, 94391, 39630, 227844, 64716, 217576, 49900, 101211,
    63691, 80370, 162043, 80419, 95670, 112376, 107891, 289992, 107058, 46124, 28221, 105255,
    1684, 176005, 11079, 163775, 53908, 221998, 112174, 262336, 128711, 48603, 1584, 290023, 1773,
    1454, 1644, 49595, 158153, 105282, 196471, 270794, 291333, 62256, 348622, 12527, 299497,
    130597, 83236, 170048, 237127, 337604, 123169, 44025, 45229, 3699, 95477, 39380, 260951,
    136438, 28528, 129973, 11982, 96115, 68503, 107974, 35132, 101100, 189539, 169216, 198630,
    71086, 303702, 49962, 260889, 12081, 220458, 209428, 288050, 196481, 148762, 348721, 270868,
    196510, 28796, 14777, 54839, 353856, 261547, 46164, 101176, 13128, 261219, 226828, 55689,
    250158, 151489, 282441, 158184, 136490, 142964, 101427, 261395, 243673, 101888, 73104, 244017,
    269685, 142314, 127810, 14321, 116853, 247168, 113135, 15086, 268338, 180894, 152295, 329987,
    290904, 164536, 348684, 159272, 46462, 96836, 116943, 293271, 170838, 212019, 73520, 116945,
    162264, 65167, 131233, 51089, 178210, 30338, 288242, 273263, 187548, 80085, 195828, 80538,
    2272, 11027, 129901, 293896, 266602, 260911, 107295, 272688, 266868, 205933, 271525, 103555,
    206291, 43037, 50428, 200979, 200112, 81271, 222638, 28929, 205947, 2190, 273305, 261196,
    239801, 101849, 322502, 288276, 136750, 267055, 140153, 159149, 201227, 96591, 266761, 290174,
    81505, 350459, 266770, 268189, 209597, 103470, 195393, 233866, 170236, 136777, 185937, 43145,
    110114, 97725, 143247, 290918, 112770, 143289, 317775, 105437, 152398, 131879, 229084, 228301,
    261829, 85307, 171247, 46652, 288349, 139547, 85388, 181789, 353877, 218601, 218609, 290957,
    41369, 290318, 86184, 320254, 268814, 212978, 195504, 322868, 353895, 353907, 353931, 87237,
    353946, 118622, 145823, 326727, 145978, 47328, 32366, 353962, 353974, 283346, 263555, 341630,
    290460, 353988, 263603, 219151, 263624, 354007, 219173, 354023, 354047, 153985, 288950, 99023,
    327912, 289027, 293342, 354051, 354064, 291412, 354081, 76102, 354096, 276008, 289292, 242268,
    60233, 336737, 62738, 121218, 216040, 252208, 315440, 162806, 302843, 284211, 289718, 354126,
    299847, 354132, 354153, 235228, 290645, 51970, 247612, 61188, 330852, 139766, 207897, 266025,
    354175, 267593, 61272, 204927, 324840, 290788, 226255]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -1, 4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [26584, 103001, 26659, 69627, 52557, 127251, 10111, 69825, 106993, 34769, 79487, 322440, 260657,
    27122, 94873, 34501, 26782, 247944, 272184, 63164, 277865, 64077, 260977, 39073, 269619,
    158110, 95430, 108949, 1610, 29266, 28243, 61724, 268472, 53899, 12039, 268138, 149028,
    266931, 267966, 252857, 322313, 236180, 49795, 116745, 130074, 180644, 168938, 176076, 72376,
    271569, 290847, 132446, 153506, 103812, 299986, 267165, 271713, 60145, 289614, 307913, 232653]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -1, 8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [111282, 34315, 26640, 127251, 34501, 66383, 123052, 27122, 10111, 106993, 94263, 125534, 94089,
    52557, 69918, 124929, 49297, 293168, 38830, 515, 27284, 321389, 129154, 266340, 39073, 100852,
    338060, 11175, 157750, 26782, 34769, 95308, 277865, 241177, 293466, 568, 64077, 94304, 104071,
    27021, 95356, 1096, 48910, 95430, 291314, 54003, 293205, 185784, 286986, 181440, 132446,
    70754, 1610, 70971, 46699, 61792, 1461, 37973, 268138, 150936, 288078, 198658, 96408, 236180,
    116745, 108997, 261588, 160963, 143813, 262012, 176133, 84700, 222967, 271659, 132409, 54673,
    181553, 290049, 252928, 267165, 196782, 273958, 291381, 293060, 215347, 264338, 289342, 60145,
    289614, 232653, 342714, 134695]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -3, 8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [103001, 111282, 298903, 69627, 52557, 266340, 69825, 109173, 100852, 169402, 112227, 107095,
    321389, 322440, 53570, 157750, 260657, 247944, 125777, 272184, 94873, 284626, 299031, 94306,
    515, 69918, 150342, 29266, 12039, 180644, 27285, 28243, 48910, 268472, 291314, 261007, 322313,
    108949, 116745, 12559, 286986, 190557, 64770, 158110, 61724, 61792, 150628, 37973, 147431,
    130326, 187058, 13070, 66481, 49795, 97647, 160962, 300108, 140703, 112761, 244312, 255915,
    4202, 294579, 152484, 181553, 153506, 103812, 267165, 187835, 150001, 183023, 155232, 324282,
    264338, 60145, 329054, 307913, 350682, 219664, 47896, 351387, 219821, 126789, 331285, 126880,
    111232]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -1, 8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [111282, 127251, 112227, 66383, 27122, 49297, 169402, 301746, 100852, 293466, 27021, 338060,
    321389, 129154, 322440, 39073, 312144, 127382, 124933, 157750, 69918, 127370, 34944, 299031,
    10361, 29266, 48910, 190557, 94306, 28243, 29293, 150934, 291314, 54003, 293205, 116314,
    293508, 180644, 286986, 181440, 132409, 54673, 126326, 293548, 290049, 252928, 70754, 64770,
    158376, 1610, 70971, 46699, 158110, 95250, 125777, 199760, 150628, 268138, 38192, 187058,
    96408, 13070, 159132, 116745, 236434, 161957, 193702, 124698, 160963, 83110, 262012, 195880,
    294579, 344177, 181553, 153506, 103812, 291381, 18454, 293060, 262709, 41468, 215347, 66719,
    264338, 289614, 232653, 219821, 289791, 354186, 126880]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -3, 8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [267825, 166773, 52540, 34315, 26599, 157750, 63069, 48174, 48462, 127251, 43564, 260651, 93959,
    268016, 69691, 27122, 48831, 268011, 69328, 10245, 123052, 66383, 43697, 108336, 127370, 387,
    272006, 125534, 233539, 64489, 226454, 69918, 142051, 293634, 68991, 34944, 49297, 38944,
    27021, 69793, 10361, 269859, 39073, 69890, 49261, 112080, 27062, 94416, 208656, 27284, 38830,
    94387, 312144, 163046, 277842, 235423, 61565, 293466, 338060, 39023, 136221, 109474, 260801,
    199383, 217510, 95308, 45996, 11791, 163721, 10190, 124929, 279282, 272354, 217576, 293176,
    125581, 161407, 49448, 46699, 44642, 46068, 290023, 280964, 54003, 277863, 39380, 227844,
    291314, 95477, 63691, 268106, 1684, 39630, 289992, 70754, 80085, 101003, 49900, 260951,
    128711, 101211, 28528, 1096, 1610, 147217, 70971, 48910, 1634, 158917, 158153, 150934, 221998,
    11856, 14777, 291637, 46164, 2891, 62256, 151489, 13295, 50112, 266770, 268189, 130597,
    185937, 160963, 262336, 159272, 147728, 46462, 293271, 181553, 123169, 44025, 254493, 129973,
    70815, 68503, 293031, 158110, 101100, 129901, 189539, 2288, 176005, 266602, 12081, 112376,
    293205, 250199, 114964, 50428, 52945, 179335, 288160, 44841, 2222, 293508, 239801, 236182,
    14149, 158184, 40767, 140153, 140162, 261395, 170723, 101888, 226851, 236434, 180644, 161957,
    142314, 127810, 15086, 151657, 83236, 83261, 262012, 96836, 288196, 212017, 181440, 339693,
    259401, 262126, 105028, 17040, 49192, 312230, 178210, 30338, 15986, 61990, 80538, 158376,
    2272, 266580, 11167, 96115, 1454, 39392, 70830, 123197, 169216, 266494, 64944, 220458, 107295,
    236420, 288050, 292455, 247871, 103555, 206291, 123307, 229635, 261524, 101319, 222638, 49771,
    101176, 96408, 14865, 109699, 2190, 175873, 291541, 261360, 50528, 55689, 209550, 269673,
    248005, 201191, 108020, 288276, 241129, 110049, 116745, 291578, 280084, 299497, 103470,
    193702, 116853, 170236, 136777, 162121, 143851, 180894, 256066, 339676, 312739, 270148,
    111647, 56342, 65117, 226683, 97904, 338246, 222967, 170838, 116945, 117710, 54621, 290082,
    65177, 147773, 84785, 85693, 180670, 273452, 65532, 237139, 212573, 16988, 197704, 55169,
    187140, 126326, 344177, 132505, 255997, 261829, 46652, 103812, 293548, 288242, 304638, 137581,
    187548, 85388, 86079, 291381, 354200, 195504, 293060, 190963, 354209, 295354, 262709, 353931,
    293312, 41468, 291061, 219173, 167734, 291075, 258714, 111481, 293704, 293342, 291412, 354081,
    88991, 289193, 257065, 293575, 33130, 76102, 354237, 354248, 339138, 283885, 339771, 238241,
    242268, 318553, 339860, 293368, 354257, 47651, 155785, 289474, 199107, 269275, 189026, 289614,
    318722, 62738, 216040, 252208, 284211, 232653, 289718, 281995, 354284, 354303, 290645, 354317,
    342814, 298138, 289791, 271943, 291183, 270548, 252512, 238980, 204864, 226255, 93533]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -3, 4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [93897, 111282, 38757, 157734, 26640, 10111, 67, 63964, 94089, 150303, 208482, 94263, 94304,
    42521, 321389, 280780, 27085, 11175, 70277, 45716, 26782, 64077, 103380, 37973, 28221, 1773,
    311063, 237127, 94494, 46124, 95356, 162043, 105255, 1461, 95430, 270794, 291333, 101427,
    38879, 115625, 45229, 3699, 11982, 107974, 74278, 163775, 53908, 268138, 10990, 288078,
    148762, 226828, 101849, 109730, 136490, 322600, 292486, 290904, 164538, 131879, 116943,
    229084, 44315, 271659, 132409, 54673, 131233, 85241, 293301, 153985, 289342, 60233, 354327,
    354175, 267593, 204927]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -5, 8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [157734, 26640, 10111, 208482, 100788, 94089, 129150, 63138, 42521, 26782, 63964, 150303, 45716,
    94263, 115402, 61586, 139828, 235265, 139343, 70277, 272238, 37685, 199749, 11175, 79440,
    107798, 64077, 95356, 311063, 112227, 52889, 103380, 70320, 312123, 73604, 242116, 53937,
    28221, 1773, 101062, 108807, 64389, 10990, 42807, 272650, 142256, 66528, 131879, 115625,
    30712, 34863, 28107, 1461, 74278, 127414, 53908, 49989, 268138, 107891, 279313, 2920, 48347,
    48296, 291563, 109727, 71920, 101849, 223348, 194117, 193716, 233739, 165859, 290904, 244042,
    279638, 159357, 132409, 54673, 85241, 211152, 206127, 293301, 187221, 88164, 215242, 289342,
    291936, 354350, 293624, 291162, 246492, 221340, 354361, 292039, 148475, 265568, 135106,
    293720, 354327, 354373]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, -7, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [93897, 111282, 38757, 157734, 63964, 37665, 94263, 208482, 125491, 157767, 94306, 26879,
    321389, 280780, 63981, 11175, 70277, 129150, 107798, 112227, 45716, 10131, 1773, 105255,
    103380, 53908, 42807, 157783, 46124, 28221, 95250, 162043, 187058, 270794, 291333, 101427,
    337604, 38879, 115625, 1379, 11982, 101062, 28107, 28243, 199749, 29293, 49962, 268138,
    354384, 148762, 48296, 338230, 101849, 109730, 136490, 136750, 96591, 269685, 14321, 152269,
    322600, 290904, 3071, 131879, 116943, 229084, 271659, 132409, 54673, 208529, 85241, 273263,
    181772, 88164, 22768, 76283, 289342, 60233, 247612, 354175, 227701]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -5, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [29, 93897, 157734, 100788, 45743, 124459, 37665, 63964, 94263, 69960, 26879, 139343, 94381,
    235265, 79440, 129150, 125491, 52777, 107798, 280780, 73604, 70320, 79925, 272269, 64077,
    168452, 105255, 199707, 240496, 208529, 1379, 46124, 101062, 150872, 61724, 74278, 268138,
    95800, 48296, 96589, 101427, 66528, 132409, 206127, 140530, 344304, 88164, 289342, 60233,
    241847, 354327]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, -7, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [93897, 111282, 66310, 166773, 126919, 38757, 157750, 157767, 48174, 67, 48458, 10409, 100721,
    112227, 48831, 269859, 125495, 502, 26978, 66383, 38879, 69918, 150303, 63977, 94306, 169402,
    107095, 70015, 34925, 157783, 79024, 107196, 100973, 293466, 205414, 27085, 27021, 298998,
    63600, 338060, 301746, 27364, 94501, 299031, 45716, 108336, 142051, 321389, 217510, 127382,
    280780, 293634, 79356, 10131, 80370, 125777, 124933, 79891, 111331, 95213, 280964, 48603,
    291314, 49900, 158376, 29266, 48910, 162043, 70353, 46124, 28243, 1644, 28581, 272415, 312827,
    101003, 39380, 136438, 233647, 68503, 1454, 101100, 95670, 11546, 289992, 39066, 64770, 70815,
    290023, 158110, 112558, 28390, 198159, 1684, 315586, 196471, 253542, 31972, 158201, 44058,
    29293, 95250, 161328, 199760, 105255, 49962, 150628, 112376, 322470, 54760, 148762, 170130,
    206291, 291541, 62256, 158186, 136750, 116745, 303172, 48530, 244005, 299497, 12559, 152251,
    304450, 243863, 337604, 218485, 95477, 11982, 61724, 189539, 80445, 158917, 12081, 266868,
    209428, 268498, 64817, 208860, 103555, 38192, 242023, 354412, 271513, 54847, 187058, 46164,
    319433, 101176, 209109, 299438, 198512, 82065, 291333, 48296, 159132, 300611, 269673, 299461,
    282433, 288278, 73047, 101427, 142275, 97647, 266770, 268189, 161832, 269685, 142314, 124679,
    31129, 239672, 113135, 160963, 140703, 290904, 151657, 167453, 40213, 159272, 46448, 16698,
    354428, 116519, 170838, 131960, 167482, 162264, 181553, 153506, 190557, 252928, 304638,
    273263, 273619, 144510, 337384, 262287, 74249, 150796, 96115, 129901, 28264, 198630, 64944,
    220458, 96165, 130291, 29390, 205933, 271525, 35474, 123287, 348721, 269989, 270868, 166984,
    96293, 229635, 261524, 211696, 2783, 46847, 13070, 109525, 108028, 169758, 243789, 169772,
    267055, 61926, 96641, 167407, 142326, 73169, 170761, 278049, 294517, 168581, 181337, 170236,
    162121, 322600, 110114, 83110, 268638, 329987, 83236, 317775, 348684, 229084, 241274, 294579,
    152453, 85182, 279405, 105162, 175849, 85814, 15893, 312230, 97033, 228301, 113470, 196669,
    56204, 54713, 167617, 74047, 113550, 62078, 250937, 18454, 212978, 273991, 141169, 98592,
    249628, 218696, 353931, 320502, 145823, 65921, 322084, 245032, 311748, 213937, 354437, 111470,
    148358, 337241, 354459, 323588, 253168, 293342, 224783, 245343, 349322, 183779, 211290,
    338951, 354472, 354488, 354510, 354517, 59300, 155196, 155214, 354532, 317379, 318458, 354248,
    275905, 89837, 354552, 76283, 326103, 354572, 349383, 215373, 8413, 120701, 347992, 99503,
    289292, 238281, 23203, 168079, 179864, 307721, 62829, 354586, 121681, 42114, 162806, 307913,
    219664, 47896, 299847, 24900, 225860, 265320, 216534, 354153, 349977, 298066, 354595, 317227,
    227601, 219821, 317233, 247612, 354614, 351817, 122533, 330852, 354184, 207897, 126880,
    324840, 350228, 350244, 221940, 329930, 205212, 141927, 239416, 354628, 210695, 104025,
    157574]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -1, 4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [63938, 298903, 69638, 34324, 52557, 63069, 103048, 260651, 93959, 69825, 148642, 27062, 45809,
    10559, 69691, 68357, 222516, 150265, 38944, 100852, 161480, 322440, 109173, 94391, 103264,
    107232, 68329, 70277, 129864, 217576, 129735, 150342, 39630, 515, 205605, 12019, 244017,
    128562, 107058, 101209, 11027, 107974, 227844, 11079, 250158, 261395, 243673, 273273, 123169,
    3699, 46255, 63691, 103380, 12039, 299099, 130326, 81672, 2190, 65328, 36436, 17938, 286986,
    237127, 116943, 73520, 190507, 14689, 262402, 115625, 195828, 260951, 270038, 43694, 70971,
    1773, 80419, 70748, 303702, 49654, 53908, 312864, 268488, 196572, 239630, 196510, 266931,
    151404, 43037, 14777, 101319, 185785, 2800, 322313, 66481, 55689, 351054, 151489, 49795,
    211553, 266761, 14321, 233866, 112753, 290918, 164536, 112770, 139451, 116945, 109921, 30338,
    41253, 288242, 85388, 46681, 117290, 85431, 159564, 138850, 30631, 63256, 201549, 74208,
    351108, 354650, 354664, 87237, 118622, 150001, 350503, 47328, 219047, 207276, 354681, 354695,
    354706, 275716, 120388, 324282, 354732, 221851, 351387, 354132, 204927, 242767, 111232,
    122798, 350857]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -1, 8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [29, 63938, 157734, 63069, 260651, 64487, 387, 34944, 61676, 129735, 10559, 93959, 199383,
    259223, 239563, 222516, 27062, 68991, 49297, 38944, 10161, 64731, 38776, 208482, 37665, 26879,
    272354, 205605, 1773, 147166, 70279, 129864, 210728, 150265, 94949, 39630, 217576, 94387,
    79203, 1584, 107058, 129973, 147217, 70971, 2288, 103380, 227844, 11079, 104400, 250158,
    110049, 261395, 244017, 237127, 116943, 228318, 14689, 115625, 123169, 44025, 11167, 279573,
    1602, 169216, 80419, 303702, 105282, 80967, 293205, 209011, 250199, 209068, 354736, 101319,
    293508, 55689, 151489, 266761, 348623, 12527, 73104, 211901, 236434, 273091, 56342, 293271,
    212019, 82626, 181440, 116945, 177418, 178210, 30338, 41253, 293548, 288242, 290049, 132699,
    46681, 117290, 209719, 116591, 3596, 3617, 17733, 85529, 262402, 103487, 200764, 5162, 282707,
    74208, 268814, 293060, 41468, 87237, 353946, 118622, 354754, 47328, 219047, 354779, 210066,
    354789, 354681, 354695, 111481, 347157, 215347, 264338, 290645, 174982, 354317, 138256,
    234962, 280069]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -3, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [26584, 29, 34324, 69638, 94163, 340018, 34551, 148642, 103048, 109173, 27645, 222516, 44721,
    38776, 37665, 69825, 210872, 809, 26773, 68329, 101209, 10165, 80351, 260951, 95109, 1584,
    163810, 270038, 199749, 11026, 140108, 227844, 303902, 244031, 190507, 132703, 131507, 35050,
    1567, 125699, 34852, 150833, 128726, 12019, 1653, 151025, 12039, 11079, 80967, 351039, 196572,
    239630, 196510, 272117, 81271, 185785, 71322, 66481, 229329, 55689, 209526, 107361, 136481,
    235547, 49795, 335598, 236434, 109921, 85431, 209719, 129372, 159564, 117324, 138850, 17733,
    5151, 201549, 74222, 87237, 118622, 354809, 20124, 354830, 267393, 133933, 316301, 305920,
    125457, 239428, 78713]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -1, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [29, 298903, 34324, 48124, 63069, 34416, 340018, 109173, 26773, 260651, 61676, 64487, 387,
    259223, 239563, 193331, 27645, 94381, 37665, 69960, 38776, 68991, 49297, 64731, 93959, 10165,
    37614, 38944, 26879, 272354, 129150, 64157, 210872, 80633, 104433, 129973, 39630, 147166,
    303902, 40532, 279573, 163810, 199749, 11026, 12019, 104400, 242003, 201049, 65328, 65424,
    40252, 4941, 132703, 16258, 282707, 115606, 70754, 80351, 123169, 107058, 11167, 1379, 34852,
    1602, 128726, 294047, 70971, 193515, 80967, 200047, 116127, 198291, 252782, 12816, 178831,
    346711, 151489, 107361, 136481, 103729, 211901, 236434, 42831, 304447, 116943, 195427, 116945,
    177418, 288242, 290049, 3617, 5040, 152993, 17733, 354840, 74222, 353946, 354809, 354848,
    354789, 354866, 354892, 172355, 191862, 107673, 354905, 308020, 138256, 326597, 354921,
    234962, 205218, 354941, 354949]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -3, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [29, 166773, 48124, 157734, 34315, 26599, 63069, 157750, 48174, 48458, 157767, 260651, 93959,
    340018, 10067, 69328, 48831, 68991, 157783, 10161, 64487, 66383, 37665, 387, 94381, 115402,
    61676, 49261, 425, 26879, 124459, 269859, 38879, 129150, 34944, 112227, 49297, 69890, 79024,
    27085, 125491, 301746, 193331, 63981, 38944, 64157, 259223, 69960, 35814, 163046, 239563,
    64731, 672, 260794, 107798, 280780, 39240, 163810, 147166, 111335, 235423, 43655, 70971,
    79816, 289992, 128562, 52777, 49448, 272354, 303902, 11369, 34798, 10689, 125581, 290023,
    150872, 291314, 280964, 312827, 139903, 79203, 109474, 1602, 70353, 311573, 315586, 129864,
    161407, 39392, 70830, 28243, 1634, 61724, 105255, 272415, 39066, 80085, 40532, 129973, 279573,
    123197, 61778, 95250, 199760, 299023, 104400, 209550, 10131, 107058, 11167, 1379, 70815,
    158110, 48910, 80419, 104623, 39630, 266494, 109699, 82065, 2190, 2891, 291541, 236462,
    163410, 73104, 177418, 113470, 4941, 354969, 44025, 80538, 53832, 38111, 46124, 1454, 198159,
    169216, 158917, 303702, 49662, 158153, 3871, 250199, 12816, 187058, 52945, 28929, 49771,
    14864, 13070, 167081, 293508, 62256, 313058, 239801, 300611, 151489, 158186, 136750, 110049,
    116745, 96589, 101427, 50112, 301828, 66528, 291578, 226851, 236434, 42831, 159272, 56342,
    354428, 128933, 338246, 293271, 170838, 82626, 167482, 339693, 84785, 317701, 50184, 105570,
    301948, 187195, 261650, 17040, 241137, 312230, 132505, 288242, 132699, 144506, 113550, 123466,
    50379, 84242, 354840, 74249, 273288, 70754, 123169, 199749, 63691, 112544, 267670, 80445,
    150628, 28729, 150934, 64389, 200047, 205929, 293205, 54760, 123287, 112951, 269989, 242003,
    252782, 271513, 348504, 114964, 101319, 180606, 197273, 116314, 52837, 95800, 201087, 48296,
    322313, 269673, 61926, 142275, 348623, 103729, 152380, 3071, 116508, 125891, 112793, 74454,
    294579, 181440, 40929, 116945, 54621, 290082, 259401, 147773, 113213, 159357, 273142, 197657,
    338261, 65584, 209641, 113356, 319515, 290234, 212634, 15941, 281703, 317617, 51135, 293548,
    290049, 208558, 304638, 273263, 140530, 61990, 56204, 85388, 152993, 164428, 201486, 348143,
    261888, 17733, 85529, 128962, 337384, 112874, 127689, 62078, 340679, 268814, 212978, 293060,
    341335, 41468, 354779, 148358, 41566, 354976, 202702, 182759, 355007, 355017, 355029, 111481,
    293704, 231072, 338503, 293342, 32734, 355040, 338578, 332481, 355058, 338663, 58802, 234376,
    203135, 183808, 338951, 203332, 22537, 66719, 264338, 215373, 340259, 238241, 355074, 318553,
    322409, 293368, 289474, 155987, 289614, 355094, 215912, 318722, 219545, 225454, 174405,
    165462, 307721, 340768, 314374, 355105, 216272, 342689, 138256, 355134, 354595, 138284,
    247612, 52163, 293720, 238980, 253513, 303572, 355137, 350244, 329931, 234962, 106927, 205212,
    141927, 239416, 280069, 355154, 175590, 157574, 355183, 157687]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -3, 4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [93897, 63938, 126919, 38757, 123052, 38776, 43564, 127251, 150303, 226454, 26773, 94306, 63964,
    100721, 268011, 142051, 34925, 222516, 27062, 28199, 95213, 112080, 348, 293634, 260801,
    108336, 94387, 208656, 96115, 2288, 49962, 176005, 247871, 46164, 267055, 261395, 195427,
    162264, 178210, 30338, 64770, 101100, 189539, 162043, 125777, 1684, 64944, 292455, 103555,
    148762, 206291, 55689, 73047, 299497, 266770, 268189, 96836, 229084, 212019, 126326, 103812,
    218485, 248609, 282707, 295354, 353931, 354437, 210066, 150022, 355186, 120775, 60233, 216040,
    354317, 216724, 61188, 354175, 354628, 355206, 93832]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -5, 8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [93897, 43564, 127251, 123052, 63964, 26694, 226454, 100788, 100721, 139343, 10409, 142051,
    235265, 61565, 45743, 268011, 94387, 26924, 112080, 101527, 28199, 27062, 208656, 79440,
    272269, 210728, 68257, 1684, 95213, 100866, 70320, 54003, 166005, 217576, 79925, 139028,
    168452, 96115, 189539, 2288, 176005, 247871, 2222, 338152, 73604, 208529, 5054, 340814, 16371,
    282707, 129931, 294047, 101100, 280360, 292455, 178831, 46164, 101176, 44841, 228193, 55689,
    248005, 13295, 170723, 299497, 266770, 142314, 96838, 195427, 226683, 97904, 222967, 212017,
    170356, 117710, 187140, 126326, 103812, 212095, 248609, 74080, 350941, 293312, 355221, 354437,
    210066, 214069, 150022, 275065, 339793, 216040, 354317, 241847, 26370]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, -7, 8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [93897, 100618, 34324, 66310, 126919, 38757, 150303, 26694, 38776, 293811, 26773, 45743, 29266,
    27645, 312810, 101527, 11546, 157794, 53486, 64770, 96115, 73604, 39288, 139028, 101100,
    49962, 268498, 46164, 101176, 201049, 16656, 195427, 162264, 16371, 12235, 125699, 34852,
    11026, 125777, 95670, 64944, 39329, 35474, 136543, 292455, 247871, 206290, 242023, 178831,
    346711, 35590, 73047, 303172, 266770, 161832, 317767, 304447, 65746, 68780, 5040, 16258,
    133121, 355221, 354437, 191497, 354866, 355240, 215347, 120701, 355186, 120775, 354905,
    355255, 354921, 354628, 354949]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -5, 8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [53382, 100618, 66310, 126919, 34381, 43564, 38776, 272238, 127251, 26694, 150303, 26924,
    161317, 61565, 68307, 26773, 303759, 63146, 293811, 123052, 226454, 10514, 160773, 205414,
    112080, 312810, 48873, 27924, 101527, 39329, 53486, 79440, 70320, 177, 205383, 293784, 46083,
    272287, 79694, 299119, 123210, 189539, 176005, 70410, 338152, 73604, 16375, 94949, 115455,
    64770, 42723, 61696, 129931, 34852, 95333, 168452, 28356, 101087, 150881, 101100, 112335,
    280360, 169568, 206290, 178831, 201049, 107361, 73047, 50582, 304447, 16656, 319379, 96838,
    40899, 140732, 72448, 339705, 30129, 132056, 17000, 5054, 159536, 248609, 340814, 74080,
    123513, 295366, 224291, 150022, 275065, 58156, 120701, 120775, 59639, 63935, 354921, 354949,
    205298]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, -7, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [26584, 26660, 66310, 266310, 9964, 69638, 195213, 208507, 199393, 94252, 94306, 314903, 178923,
    287, 340018, 94163, 52582, 169439, 288, 315, 129677, 233537, 266322, 44721, 208151, 26898,
    244, 49238, 63591, 208478, 69825, 103048, 64530, 94436, 157824, 64681, 94094, 79132, 27013,
    125529, 42758, 150276, 298929, 79456, 322426, 125548, 672, 161289, 312810, 150388, 37841,
    34805, 39499, 64049, 27339, 217476, 210885, 128612, 42945, 235397, 64027, 317544, 272184, 838,
    61620, 266515, 253605, 211533, 39048, 287989, 316025, 39467, 289936, 136352, 28500, 140108,
    11442, 129772, 303721, 80400, 46255, 35435, 267641, 68329, 139990, 128584, 129959, 80437,
    80454, 272163, 355275, 158026, 80254, 293982, 104397, 299960, 35400, 12235, 48601, 299083,
    79654, 39560, 210723, 95109, 43954, 315594, 220765, 35017, 260878, 30728, 71013, 27678, 71505,
    1429, 199749, 115813, 266550, 299124, 303698, 28711, 28727, 64389, 104421, 45229, 52814,
    80511, 270038, 123197, 150872, 169595, 37973, 189552, 266602, 95431, 61754, 96115, 12019,
    198159, 158280, 151025, 80549, 1634, 150833, 71068, 44087, 95250, 158935, 104627, 127052,
    196481, 54760, 299342, 149057, 239760, 267705, 72823, 193663, 266728, 250258, 116283, 211821,
    36052, 317749, 312864, 325687, 61826, 64817, 112402, 355295, 80668, 189650, 226749, 189576,
    81749, 325022, 13569, 71182, 71537, 302523, 35337, 222604, 13752, 218219, 293608, 143063,
    61926, 38370, 73079, 322725, 130061, 226850, 322219, 261668, 152580, 168640, 295043, 15612,
    218091, 166399, 320094, 158866, 117324, 103859, 102362, 127503, 303980, 188281, 269980, 96220,
    288095, 29408, 348721, 2475, 36134, 299187, 300316, 30859, 96293, 179320, 294189, 290121,
    201001, 107988, 50459, 166807, 28891, 217766, 13849, 50472, 299209, 321160, 279334, 355307,
    159093, 2095, 61898, 67397, 293246, 180374, 166332, 178799, 351633, 123331, 201180, 29788,
    272653, 158638, 40678, 40695, 235731, 14957, 312853, 49795, 30979, 200332, 299474, 95918,
    302534, 228109, 151565, 181298, 12519, 206588, 253542, 335598, 302613, 73169, 290184, 293482,
    152249, 137082, 217992, 14413, 355326, 190109, 355341, 166351, 181463, 73803, 4497, 197664,
    211115, 115140, 211129, 309120, 66595, 267901, 47011, 310258, 164713, 299569, 153434, 190486,
    29127, 190507, 47070, 62406, 15984, 206780, 177482, 190557, 123873, 105796, 16076, 84108,
    294392, 209719, 127893, 17698, 223072, 131507, 346821, 304663, 350899, 322672, 45601, 74144,
    153593, 165901, 97222, 117355, 322466, 30782, 130397, 292187, 235529, 169631, 71809, 189741,
    13002, 193593, 299442, 294460, 40028, 221159, 116314, 46178, 95800, 127549, 13110, 109527,
    239800, 208900, 169772, 72061, 40739, 348656, 326525, 14302, 211924, 116823, 96687, 36444,
    31145, 236770, 95980, 242365, 212248, 130693, 190042, 143917, 131774, 256064, 170803, 72376,
    294786, 111662, 272923, 187170, 187795, 15323, 137320, 288318, 68452, 5461, 140456, 84831,
    83598, 270401, 170910, 132046, 113272, 233905, 126030, 294834, 325045, 197705, 49184, 241137,
    194255, 15547, 17083, 98072, 218347, 105727, 181074, 51070, 151916, 96968, 108087, 235680,
    151972, 3481, 15685, 50240, 256105, 181127, 270619, 149311, 132384, 267150, 85814, 41227,
    85267, 293534, 17394, 132513, 51135, 181726, 63780, 152930, 212419, 137551, 136890, 62464,
    97089, 209701, 261447, 209380, 17542, 237006, 63794, 85431, 260108, 51214, 116584, 195453,
    38546, 233972, 55562, 153573, 5151, 67336, 16331, 44352, 350920, 355357, 74584, 317594,
    290143]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [95834, 81397, 158572, 83028, 355367, 244295, 308994, 300441, 299521, 29964, 109857, 222272,
    31264, 252891, 73774, 125988, 260278, 266791, 84927, 73896, 107544, 56028, 319402, 162353,
    46592, 209356, 153470, 327325, 294710, 30368, 228400, 147536, 53184, 68791, 16258, 5160,
    74249, 295113, 147914, 85907, 18196, 171299, 199272, 355379, 355403, 221520, 292538, 295190,
    181935, 144674, 188598, 282768, 190737, 194402, 355415, 355428, 139575, 355441, 320492,
    355467, 105960, 86502, 355480, 218770, 355497, 206890, 247875, 115205, 355518, 355533, 355551,
    355559, 65844, 355576, 148107, 67658, 189377, 235786, 285041, 106147, 32182, 191111, 355595,
    305498, 309522, 145675, 295801, 355613, 263046, 269736, 110553, 87159, 355623, 213668, 337190,
    202279, 244987, 202319, 355639, 106223, 333860, 352379, 202338, 19972, 211244, 299606, 355661,
    355664, 355685, 256515, 87367, 20124, 47329, 57516, 87414, 283173, 213925, 337225, 87522,
    189406, 267393, 352421, 207145, 355701, 146154, 333931, 207203, 171982, 267775, 355727,
    259586, 20561, 119022, 355733, 355745, 234286, 219107, 303663, 355775, 355778, 355797, 296256,
    187221, 355813, 355831, 355840, 355856, 20842, 296355, 248395, 87956, 300981, 230988, 196900,
    74914, 249795, 355887, 153850, 320290, 249813, 20978, 187895, 317414, 191908, 355900, 231177,
    355909, 21074, 355934, 253661, 110756, 306354, 355939, 322118, 355966, 194814, 296620, 325381,
    75617, 326557, 338707, 32927, 275285, 333964, 355969, 44446, 336116, 251975, 355994, 283556,
    347010, 356003, 336217, 356023, 338811, 356046, 333995, 21948, 124164, 119720, 110779, 260598,
    326766, 356054, 356079, 119789, 296718, 356081, 325093, 323964, 58819, 356106, 343536, 203061,
    203151, 332751, 356117, 214789, 176431, 356128, 326955, 356151, 356170, 352877, 356183,
    356203, 168727, 99236, 299695, 33346, 324075, 231811, 356219, 303014, 356224, 339056, 356254,
    356260, 186999, 65973, 356272, 336491, 334517, 241107, 356299, 292756, 203460, 23488, 192848,
    353263, 356304, 356325, 163534, 333001, 354271, 356336, 356361, 59803, 336570, 356372, 189027,
    99678, 195041, 203627, 90695, 60047, 314261, 276357, 187337, 99685, 184493, 90800, 315411,
    161135, 264641, 23742, 356385, 356413, 264702, 189051, 9367, 257517, 186302, 207707, 9531,
    353371, 156505, 115356, 356429, 339572, 257660, 353388, 333226, 204321, 165524, 156626,
    265129, 148885, 356432, 176599, 91753, 331520, 91802, 356452, 278740, 356477, 156720, 302843,
    121812, 128399, 356483, 249341, 299822, 225791, 356506, 168177, 91885, 350715, 350733, 356520,
    302243, 156835, 356528, 331264, 225848, 92091, 225860, 77875, 350357, 239047, 356551, 291203,
    109164, 356566, 335371, 146755, 356577, 102940, 356593, 356608, 315562, 139234, 25828, 356627,
    61199, 52409, 356655, 122533, 125457, 246909, 233205, 122643, 226151, 61252, 293445, 122678,
    93357, 93390, 93394, 226181, 227682, 333583, 139248, 38725, 63045, 234934, 356668, 327067,
    356675, 356691, 136059, 142677, 239515, 267626, 241944, 185721, 326424, 324999, 123029]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 1, 2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 1, 2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [69611, 26, 93897, 126919, 63941, 160686, 71, 52557, 58, 79096, 48124, 38757, 34324, 42680,
    69886, 369, 10445, 45716, 217456, 298924, 148642, 37593, 136220, 205605, 266365, 103027,
    10574, 66348, 115507, 109308, 101526, 79024, 37570, 34925, 63600, 44574, 10321, 64106, 149889,
    220124, 240989, 267655, 49862, 158201, 53833, 39527, 129901, 103380, 53897, 63473, 3645,
    72764, 124569, 5290, 348706, 35054, 299058, 282186, 268242, 39380, 115925, 101209, 128727,
    43694, 80370, 205700, 294124, 270775, 322492, 62198, 103578, 69422, 54558, 82495, 294646,
    15861, 109921, 83892, 180035, 132563, 144386, 153548, 223471, 18136, 250575, 55549, 138850,
    17688, 322849, 30631, 337376, 74107, 327073, 127689, 84314, 28068, 1480, 287238, 35220, 35969,
    290023, 101568, 29293, 43934, 267671, 115832, 1684, 12039, 49977, 27955, 35470, 337179,
    299167, 239605, 116127, 81688, 208860, 210970, 101149, 228169, 169872, 142850, 322543, 136655,
    335549, 2558, 205741, 2560, 185806, 163974, 299351, 196524, 12872, 49753, 13864, 252857,
    197277, 163173, 147389, 335523, 13263, 211553, 14240, 82448, 130238, 38395, 271416, 180625,
    14308, 262191, 132370, 175973, 105781, 144323, 351009, 64252, 176962, 299986, 294733, 200639,
    51167, 164780, 65738, 205822, 187835, 73989, 62014, 152051, 128950, 159564, 72732, 356716,
    223516, 348761, 262299, 3677, 168966, 57253, 64416, 65921, 322084, 224004, 118683, 213784,
    335995, 202432, 57472, 263317, 319733, 210817, 194642, 329715, 66670, 68854, 356726, 220623,
    207276, 202748, 274763, 172148, 141412, 166161, 194840, 356743, 356754, 214924, 300029,
    356768, 186822, 225072, 178541, 356790, 356815, 122548, 100409, 93485, 141917, 176913, 147003,
    266154, 157527, 335396, 300070, 208109]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 3, 4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [66868, 108718, 69627, 38776, 26978, 35815, 53570, 139360, 27810, 125658, 199439, 69850, 70211,
    79891, 229026, 26765, 10131, 95316, 111844, 261261, 12492, 56126, 208315, 262287, 326504,
    125484, 97312, 28325, 124604, 29266, 1153, 158110, 39539, 282372, 3777, 180522, 209024,
    294174, 80717, 236744, 48323, 13542, 206571, 41204, 322633, 350384, 47133, 19754, 103892,
    138160, 210066, 93259, 126880, 327095, 351739, 122903]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 7, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [66868, 69627, 26978, 10409, 109287, 45901, 35815, 27810, 64504, 293635, 142065, 199439, 69850,
    26765, 10131, 79891, 229026, 217742, 233647, 111331, 48258, 18087, 299119, 29266, 11026,
    158110, 39549, 49935, 49962, 11077, 82812, 130326, 35474, 180522, 299176, 209024, 170126,
    142219, 222739, 242023, 116745, 151385, 322633, 350384, 124997, 294680, 113486, 85529, 62074,
    32392, 316297, 210066, 38632, 126880, 351739]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 5, 8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [66868, 108718, 285429, 38776, 94231, 34609, 27223, 243497, 44551, 64504, 69850, 79151, 142065,
    35815, 27810, 293635, 70211, 10131, 95316, 809, 48258, 116000, 12492, 299596, 326504, 125484,
    11684, 1494, 233647, 299119, 1153, 115773, 124524, 3777, 35474, 180522, 299176, 209024,
    236744, 48323, 168530, 136718, 81471, 48530, 164255, 109946, 228301, 117190, 322801, 113486,
    299302, 316297, 93259, 210856, 351739]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 7, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [108718, 38776, 26978, 94231, 37665, 34609, 285429, 44551, 27223, 558, 64504, 243497, 142065,
    35815, 79151, 293635, 27810, 199439, 95316, 217742, 35948, 809, 48258, 116000, 299596, 267192,
    326504, 1494, 233647, 299119, 229057, 115773, 49935, 208245, 158913, 285483, 198335, 35474,
    180522, 209024, 170126, 236744, 142219, 310879, 292300, 261524, 116745, 103731, 164255,
    304994, 295075, 338212, 316301, 299671, 93259, 351739]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 5, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49c0 : List Nat :=
  [126919, 71, 38757, 48811, 34324, 94196, 26978, 301746, 64504, 303687, 266365, 269859, 64470,
    45716, 48895, 298924, 109173, 136220, 34551, 298998, 52563, 37593, 199425, 37665, 27315, 558,
    401, 49294, 157783, 266455, 101048, 293635, 35177, 104522, 148642, 346701, 66348, 94501,
    45818, 189447, 199573, 338045, 94067, 199225, 157886, 292412, 180196, 205605, 27645, 104273,
    11026, 163879, 266502, 45878, 79024, 63600, 64944, 34925, 29260, 101209, 53897, 199210,
    142775, 42742, 286072, 279292, 10321, 28068, 217742, 95479, 208245, 150628, 27810, 809,
    302308, 39588, 210872, 72770, 28243, 148693, 220120, 199661, 63716, 35054, 115925, 205700,
    129901, 125777, 267671, 158917, 49962, 111331, 285483, 319321, 48258, 129726, 158201, 158376,
    233647, 70815, 29293, 80370, 112544, 49935, 293886, 115832, 1325, 151055, 266618, 310173,
    288009, 128726, 105255, 42875, 40550, 61775, 37917, 169568, 312827, 62196, 252857, 150813,
    125699, 163810, 43694, 299119, 39549, 28390, 70989, 12052, 319336, 351087, 268488, 35474,
    81688, 170126, 242023, 103578, 39929, 158305, 261524, 196524, 81904, 104848, 54124, 261328,
    35543, 319433, 311551, 197277, 167057, 299423, 2800, 340654, 282433, 54558, 116745, 111881,
    315119, 105219, 72707, 141010, 35220, 195357, 29266, 96140, 11709, 267691, 96173, 180404,
    351039, 117368, 116127, 139395, 62191, 266904, 322543, 205741, 166984, 151404, 101310, 258458,
    272117, 126056, 321346, 292386, 177038, 71782, 321293, 294437, 198512, 293252, 48296, 101815,
    300419, 113081, 187118, 130002, 351054, 299461, 107361, 243762, 288278, 101427, 278049,
    153109, 53029, 40177, 291021, 137150, 73329, 290904, 284774, 16586, 31220, 85683, 55116,
    105028, 132010, 55134, 151797, 15564, 83659, 102197, 320188, 14544, 161998, 15639, 194300,
    290212, 4903, 356819, 113428, 61971, 15861, 290046, 153548, 63472, 262242, 144510, 338196,
    138850, 131501, 337376, 74107, 31946, 123503, 98394, 199990, 327073, 124815, 5290, 35948,
    1290, 139359, 163792, 290023, 42976, 46259, 189605, 130291, 200839, 205933, 208860, 142219,
    101149, 13564, 1963, 110030, 271489, 71582, 292300, 179303, 254691, 72881, 179426, 178932,
    159061, 46164, 312183, 29652, 209109, 2793, 13070, 14041, 290152, 322313, 270753, 335523,
    350478, 235547, 127003, 303172, 54571, 151594, 170761, 181337, 273359, 15034, 162154, 280110,
    163198, 167167, 212286, 261985, 356844, 181671, 319461, 279347, 113213, 291033, 147498, 54646,
    346771, 211021, 261650, 85709, 250495, 50199, 48936, 4815, 168664, 36649, 132333, 144255,
    262191, 105781, 15893, 346076, 351009, 294733, 200639, 304638, 239921, 201436, 149351, 304994,
    128950, 315126, 63518, 5176, 223516, 3677, 74222, 322689, 62078, 250786, 356854, 351127,
    18454, 356872, 351683, 221626, 267914, 106002, 356888, 244741, 356897, 274328, 19296, 32144,
    197879, 142484, 234145, 107609, 348988, 202165, 202185, 351706, 356913, 351727, 256460, 64416,
    65921, 335995, 263317, 356932, 356949, 263402, 133933, 57647, 316301, 356974, 283222, 146277,
    141414, 230868, 283312, 227210, 166495, 270289, 191589, 356987, 323514, 187644, 245244, 58156,
    119473, 183184, 355040, 67790, 352813, 323857, 88610, 326743, 296669, 287762, 289099, 356996,
    183405, 291825, 169005, 234333, 357015, 267491, 270700, 33073, 357030, 89312, 296869, 356768,
    338975, 59200, 225150, 22610, 285132, 215083, 8371, 357055, 241697, 357064, 23404, 334036,
    278571, 203425, 8986, 156015, 107680, 179987, 276345, 336635, 107699, 207604, 207681, 174498,
    264999, 357087, 179055, 121681, 77282]
private theorem eq49c0 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 1, 4) (1, 1, 0)
  c49c0 = m49c0 := by decide +kernel
private noncomputable def c49c450 : List Nat :=
  [265118, 299794, 252208, 284204, 351799, 219664, 276891, 43480, 353458, 265320, 111785, 357093,
    185503, 357119, 351478, 93063, 320031, 135582, 354614, 122548, 126880, 122739, 266096, 351739,
    266154, 357120, 208109]
private theorem eq49c450 : m49c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 1, 4) (1, 1,
  0) c49c450 = m49 := by decide +kernel
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 1, 4) (1, 1, 0)
  (c49c0 ++ c49c450) = m49 := (fastChain eq49c0 eq49c450)
private noncomputable def c50 : List Nat :=
  [93897, 93941, 63941, 58, 69627, 160684, 52557, 63977, 108336, 64520, 10131, 205414, 260659,
    26863, 69886, 107232, 94711, 79282, 94732, 69850, 27285, 299058, 161249, 142051, 37570,
    221078, 293984, 94883, 103027, 27606, 103125, 54052, 35887, 240989, 254348, 136438, 198630,
    229026, 284640, 179235, 314929, 150482, 357147, 161355, 49977, 11079, 112241, 35470, 299497,
    130238, 180625, 369, 1480, 35969, 101568, 28406, 1684, 79891, 260977, 130326, 136655, 299351,
    348640, 177343, 14240, 36418, 29907, 74358, 196600, 105075, 96930, 18087, 4947, 171121, 55549,
    2272, 43934, 35132, 158110, 95383, 95654, 53745, 95670, 103380, 12039, 299167, 222739, 261121,
    71560, 293498, 281654, 206444, 36262, 28929, 101414, 54442, 195298, 72017, 163173, 14217,
    36353, 151385, 303244, 357154, 233866, 29929, 153163, 170294, 73318, 357178, 186936, 190442,
    152748, 132370, 322633, 294646, 326696, 109921, 144323, 144386, 299986, 51167, 113486, 250575,
    152051, 159564, 30631, 273286, 168966, 41323, 334636, 334241, 218819, 267974, 188694, 349002,
    6582, 350298, 6856, 323434, 325928, 20598, 357198, 224986, 296886, 186822, 178541, 8332,
    219487, 337581, 216365, 128379, 351387, 351442, 351502, 204949, 93485, 141917, 335396]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 3, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [93897, 93941, 58, 38776, 160684, 52557, 266351, 340515, 79096, 27085, 157767, 37614, 157750,
    108336, 10131, 48458, 205414, 34528, 260659, 26863, 193318, 94732, 357210, 64520, 27285,
    10462, 221078, 161249, 142051, 79151, 1567, 161355, 35887, 205873, 289977, 44642, 26773,
    103104, 94466, 103125, 1480, 136438, 53745, 199760, 299497, 164255, 4947, 10165, 210937,
    111855, 48910, 95670, 103380, 49977, 227844, 11079, 150482, 28204, 101414, 142275, 287899,
    196600, 96930, 4816, 152748, 18087, 171121, 55549, 150796, 39380, 140016, 1454, 158110, 95383,
    79619, 193466, 49721, 1684, 28581, 70248, 105315, 130326, 271525, 299176, 293498, 281654,
    320628, 177343, 241231, 291541, 226808, 164166, 226584, 163173, 14217, 357221, 36353, 151385,
    162099, 130610, 158724, 311601, 73318, 112753, 143932, 16624, 186938, 317466, 197717, 261756,
    40411, 109921, 51167, 250575, 5040, 159564, 41323, 41397, 357239, 351745, 351158, 334241,
    267382, 357256, 213716, 350298, 68854, 305920, 6856, 186762, 323416, 323434, 187843, 351768,
    357279, 357198, 183779, 351785, 189069, 321089, 264980, 336826, 128379, 299847, 351536,
    351442, 93485, 286652, 236038]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 1, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [69611, 93897, 63941, 48124, 260650, 58, 38776, 52557, 217456, 285429, 285989, 79096, 260659,
    70160, 27223, 69886, 49520, 103027, 142065, 79282, 115507, 195230, 109308, 221078, 107232,
    34968, 28204, 79151, 26773, 243497, 369, 299058, 150990, 48488, 164255, 10165, 293942, 158389,
    1494, 101568, 35134, 49721, 199760, 48841, 260977, 149889, 14240, 103731, 36418, 304716,
    196600, 17895, 299596, 171121, 17688, 295075, 3645, 295022, 124569, 11146, 240989, 268242,
    1480, 140016, 35261, 193466, 1783, 28264, 103380, 12039, 28605, 299167, 127032, 180522,
    209024, 308929, 127514, 299351, 206429, 151280, 294201, 186392, 39722, 303637, 147389, 13261,
    36353, 299495, 81568, 163432, 287899, 130610, 116832, 158724, 74358, 109824, 311601, 83218,
    222900, 16624, 132370, 294646, 144323, 250575, 55549, 326504, 112877, 334636, 348788, 351745,
    323163, 356728, 357293, 332340, 357300, 357198, 299671, 186822, 216365, 297805, 297823,
    357319, 299847, 93259, 93475, 100603]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 3, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [93897, 37512, 63941, 48124, 58, 38776, 260650, 205414, 157750, 37614, 10131, 79096, 48458,
    34528, 69886, 94231, 27085, 79282, 49520, 10165, 112509, 104615, 221078, 80055, 142051, 79151,
    109308, 357210, 27254, 11146, 150990, 205873, 289977, 150482, 26773, 293942, 240989, 1494,
    136438, 48841, 44642, 11470, 28204, 339676, 282304, 158389, 111855, 158110, 112298, 292418,
    357337, 357356, 312049, 299351, 206429, 294201, 142273, 103729, 162099, 287899, 171121,
    295075, 304648, 295022, 124569, 61696, 40540, 39380, 115868, 140016, 48910, 35261, 193464,
    140326, 49721, 293896, 199760, 103380, 150925, 124610, 28605, 12066, 3737, 169542, 299167,
    299176, 209024, 180569, 80782, 226570, 320628, 206444, 186392, 288184, 226808, 357221, 36353,
    299497, 164255, 81568, 36418, 303244, 130610, 236763, 109824, 311601, 83218, 244042, 222900,
    137174, 16624, 186938, 311184, 294646, 40411, 109918, 117216, 18144, 5040, 123513, 112877,
    273722, 357369, 137786, 357239, 351745, 317975, 349002, 267382, 356728, 357380, 186762,
    323416, 224323, 187841, 357279, 191624, 357198, 357394, 260562, 296886, 297282, 189069,
    216365, 297823, 300192, 357319, 299860, 93259, 357422, 126873, 240945, 236038, 357438]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 1, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [69611, 93897, 126919, 63941, 108718, 160686, 52557, 71, 48124, 58, 38757, 34500, 260650, 94114,
    285429, 38776, 94231, 64504, 217456, 310115, 298924, 69886, 79096, 260659, 136220, 70160,
    37633, 558, 128532, 44551, 285997, 44574, 298994, 243497, 37593, 148642, 142065, 79282,
    205605, 37771, 109308, 27315, 115507, 139865, 10574, 127389, 101526, 66348, 79024, 66320,
    107232, 26765, 79151, 104491, 27810, 48895, 10165, 95316, 1807, 809, 49520, 149889, 35054,
    53833, 115925, 267671, 208245, 158913, 69732, 49862, 299058, 282186, 158389, 299119, 150990,
    28407, 124524, 103380, 303120, 198335, 48488, 70232, 48258, 63473, 299302, 34642, 10335,
    72770, 35948, 11684, 64792, 1494, 101568, 63293, 229057, 11026, 129901, 95417, 199760, 105257,
    40552, 39349, 189625, 299167, 3777, 299176, 130367, 127514, 49753, 71955, 162065, 299461,
    13373, 130238, 271416, 164255, 116810, 304716, 50677, 280110, 83218, 17895, 180035, 304362,
    105832, 128950, 85498, 138850, 295075, 3645, 11146, 268242, 40532, 287238, 163792, 195359,
    101057, 43934, 35134, 205700, 115773, 115939, 293886, 1783, 28264, 299023, 115832, 42875,
    53897, 268488, 223138, 127032, 38145, 292418, 35474, 81688, 30794, 208856, 243623, 12688,
    209024, 210970, 170126, 236744, 268516, 101149, 196049, 2560, 185806, 310879, 292300, 299351,
    72848, 179345, 299364, 81904, 54124, 261330, 206429, 151280, 294201, 180607, 168530, 243762,
    272202, 116000, 54558, 61915, 303172, 48530, 14240, 299495, 180625, 17826, 228237, 163432,
    158724, 15034, 74358, 109824, 170294, 115069, 187781, 102034, 236812, 181368, 294644, 109946,
    105781, 144323, 117190, 200631, 299596, 16120, 294369, 18136, 267192, 17688, 287248, 85555,
    74099, 295022, 262299, 3677, 348788, 357450, 295908, 305775, 288839, 335995, 57472, 57693,
    172083, 357293, 357300, 303379, 214281, 300029, 299671, 75839, 356768, 186822, 216365, 297805,
    297823, 299849, 174852, 299866, 93259, 122548, 357457, 93475, 351739, 240945, 266154, 300070]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 45716, 369, 125484, 103027, 34324, 103018, 37570, 11312, 64106, 266365, 63159, 35815,
    28068, 39380, 1480, 101209, 39527, 35103, 80237, 29293, 1153, 49977, 48323, 312947, 81471,
    12492, 15869, 228301, 62014, 338190, 223516, 263317, 296888, 210856, 93630]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 7, 8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [48811, 45716, 369, 34324, 266365, 37665, 103027, 34925, 37570, 101209, 34968, 293942, 29266,
    112298, 49721, 70255, 149044, 28068, 158201, 293917, 140016, 49935, 302308, 28204, 267691,
    116127, 312947, 113115, 287899, 236763, 111881, 15861, 351009, 62014, 171121, 338190, 31946,
    223516, 295960, 263317, 296138, 191591, 225150, 357319, 233425]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 5, 8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [26, 45716, 369, 34320, 103027, 34487, 103018, 34925, 79262, 124477, 64106, 94047, 63159, 37570,
    125196, 286845, 294005, 294021, 39380, 39527, 1455, 29266, 1153, 101101, 27774, 149044, 48323,
    15869, 228301, 267177, 3580, 62014, 338190, 304648, 31946, 295960, 296138, 296869, 296888]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 7, 8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [103001, 48811, 45716, 103018, 369, 198491, 34320, 37665, 79262, 34487, 124477, 252744, 10153,
    94047, 63159, 125196, 293942, 1455, 29266, 286845, 80055, 294005, 12115, 294021, 49935, 28390,
    112298, 103585, 294416, 235473, 287899, 3580, 4970, 5054, 304648, 31946, 295960, 296869,
    225150, 228013, 93630, 233425]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 5, 8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [93897, 37512, 63941, 58, 48124, 34500, 48811, 34324, 38776, 260650, 285429, 94231, 205414,
    303687, 37665, 69994, 64504, 42544, 94291, 94067, 69886, 298998, 558, 252744, 37614, 27315,
    148642, 10165, 285997, 243497, 128532, 10926, 69732, 34528, 27085, 199425, 79038, 109173,
    79151, 104522, 48895, 79096, 199573, 186665, 79262, 70160, 37771, 139865, 109308, 10574,
    205605, 79282, 125658, 220120, 80055, 49520, 115507, 299119, 199210, 169542, 34968, 302308,
    48262, 809, 28204, 27254, 293942, 150990, 28407, 208245, 158917, 27810, 27848, 125182, 35177,
    157783, 103025, 29260, 35054, 72770, 158389, 123233, 11026, 103380, 1807, 48841, 42740, 80308,
    43826, 299058, 11146, 268242, 115925, 140016, 101057, 112298, 293886, 28605, 177871, 49407,
    40540, 1494, 70815, 1513, 195357, 29266, 150818, 39549, 49935, 35261, 140326, 49721, 115834,
    105255, 42875, 12066, 236159, 54124, 151280, 294201, 35543, 14137, 167407, 31232, 312981,
    61696, 35948, 39841, 290023, 150970, 71102, 52894, 300569, 112544, 11709, 193464, 293896,
    125777, 104615, 40550, 143003, 267691, 236431, 127032, 292418, 35474, 81688, 180522, 147343,
    45428, 292460, 188316, 357482, 294138, 30794, 243619, 12688, 142219, 46786, 148781, 322543,
    142875, 29504, 357337, 357356, 127514, 196049, 161841, 103585, 2560, 299351, 206331, 206429,
    206444, 292386, 186392, 39722, 81321, 299461, 13261, 228219, 130520, 163432, 280110, 300452,
    319461, 16624, 188557, 327220, 179607, 56096, 351009, 179939, 164725, 200639, 117216, 299596,
    271678, 140530, 105219, 102332, 72707, 74047, 132736, 44336, 295075, 3645, 304648, 84264,
    124569, 1290, 125699, 46124, 163810, 128726, 48910, 28390, 70989, 1653, 199760, 351087,
    268488, 130291, 117368, 223138, 299176, 239751, 209024, 268516, 269660, 66414, 312049, 310879,
    123321, 292300, 221128, 299391, 211792, 272117, 267966, 104866, 2750, 178932, 209472, 319433,
    311547, 107340, 82904, 299438, 82050, 303144, 101372, 178051, 255632, 200194, 107204, 13240,
    247686, 125808, 303172, 48530, 164216, 50153, 243302, 164255, 201247, 140292, 36418, 303244,
    228237, 287899, 130610, 236763, 116832, 158724, 181337, 109824, 218281, 294541, 85626, 102034,
    167159, 222900, 181671, 294629, 319501, 161998, 271613, 212382, 295057, 304530, 15638, 300547,
    50227, 161464, 40397, 294646, 117154, 105781, 15895, 247147, 262387, 83964, 294660, 294680,
    17485, 252928, 30386, 201436, 4970, 18144, 304994, 144510, 85490, 181187, 17688, 105245,
    131501, 40525, 337376, 31946, 295022, 223516, 309262, 199990, 112877, 322693, 357490, 334636,
    348788, 357369, 301635, 319574, 102403, 291399, 274328, 142484, 317975, 319660, 357515,
    357530, 319665, 107607, 348988, 349002, 124038, 295908, 240536, 295926, 65921, 295960, 141303,
    357544, 357565, 224046, 356932, 357580, 352464, 356728, 357380, 32506, 323416, 357592, 303379,
    214281, 357612, 191624, 357198, 245244, 332580, 172692, 357394, 306444, 260562, 306489,
    119792, 231656, 192231, 207516, 59115, 296869, 299671, 75839, 225072, 225150, 285132, 357618,
    357633, 107680, 297282, 219534, 297362, 357662, 189069, 216365, 307886, 299794, 297823,
    297827, 300192, 357319, 297899, 100121, 24900, 241974, 225817, 135582, 93259, 122721, 357670,
    127203, 240945, 233425, 357688, 357708, 357438]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 1, 4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [69611, 108718, 126919, 71, 52557, 217456, 260659, 94114, 45716, 38757, 298924, 136220, 195230,
    266365, 37593, 107232, 94047, 34925, 44551, 61775, 48488, 66348, 49862, 101209, 293917,
    267671, 34642, 129901, 95417, 151055, 271391, 149889, 299167, 3777, 197570, 271416, 31220,
    171121, 138850, 101048, 66320, 95316, 101568, 35134, 96140, 205700, 115773, 101149, 193538,
    185806, 320628, 303637, 168530, 243762, 54558, 103731, 299495, 117463, 111881, 15034, 14345,
    15861, 144323, 294369, 63473, 18136, 267192, 128950, 315126, 85555, 57472, 263317, 224323,
    357293, 356768, 297805, 297840]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 3, 8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [267824, 29, 157732, 71, 38757, 94204, 154, 34925, 292412, 163355, 189447, 199225, 66348, 10131,
    10153, 94466, 26879, 210924, 34640, 266365, 277815, 235466, 11470, 45716, 49962, 266618,
    150482, 153548, 101048, 298924, 112122, 28243, 111855, 35134, 95383, 3737, 53690, 268498,
    148733, 197570, 179303, 167057, 226808, 322313, 242155, 164166, 14308, 38416, 168664, 144192,
    294883, 30275, 290099, 190531, 118665, 254126, 319733, 319774, 264117, 357422]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 1, 8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [69611, 267824, 126919, 108718, 208664, 63084, 260659, 38757, 217456, 107232, 124477, 37593,
    136220, 48488, 298924, 293466, 34642, 63159, 27777, 66320, 125196, 49862, 94047, 95417,
    199740, 124610, 271391, 299167, 226616, 104176, 10153, 294005, 79723, 293917, 286845, 129901,
    52653, 3777, 49753, 164166, 303637, 299495, 131615, 15034, 14345, 15120, 144323, 290046,
    117200, 357717, 297805, 297840, 228013]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 3, 8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [69611, 267824, 29, 108718, 199366, 157732, 34925, 26879, 124477, 63159, 94047, 277815, 66320,
    125196, 11470, 104176, 103089, 150248, 290976, 150856, 27265, 26765, 10153, 294005, 115868,
    70971, 107963, 49633, 49962, 254472, 197570, 2601, 151450, 74304, 164166, 303200, 143627,
    31723, 190292, 190531, 32303, 357422, 298591]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 1, 8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [29, 195213, 160684, 38776, 48458, 112227, 205414, 48831, 27085, 266351, 340018, 199439, 169439,
    10131, 34741, 10165, 101048, 208464, 37633, 37614, 26773, 94381, 35177, 157783, 150303, 94448,
    401, 34925, 79151, 64487, 37665, 293784, 94466, 38879, 66383, 26879, 79024, 10462, 161317,
    259223, 312810, 104273, 320147, 150367, 175770, 27645, 266440, 37963, 357735, 94538, 293168,
    312142, 44005, 64557, 79356, 210872, 37870, 48873, 27924, 293847, 160773, 53612, 39288,
    101087, 280780, 109308, 40532, 158044, 49962, 291314, 70353, 109342, 109396, 319336, 299960,
    37999, 61778, 270565, 39048, 148689, 111331, 809, 163709, 189277, 43964, 169568, 210924,
    220120, 39066, 269964, 195357, 299119, 48910, 315586, 312827, 220765, 272081, 267670, 105255,
    103143, 294047, 299124, 27810, 29260, 1567, 161328, 28581, 115712, 104750, 80511, 115868,
    52894, 11026, 28390, 150910, 35017, 49580, 163810, 53981, 290976, 1634, 80437, 303698, 39841,
    29293, 53745, 163879, 46124, 112544, 28264, 34852, 199749, 151039, 199760, 13487, 149057,
    28769, 233613, 103578, 293490, 96293, 29568, 161539, 294201, 346732, 2750, 319433, 218219,
    167057, 14864, 239571, 201049, 311506, 62256, 247686, 136481, 350478, 116028, 272851, 66509,
    320033, 243302, 221197, 167407, 1653, 351087, 142995, 267691, 180503, 357754, 205897, 130291,
    357770, 148733, 116127, 2475, 36134, 325022, 357337, 252782, 354412, 292185, 101310, 310879,
    346531, 187058, 178831, 197596, 127528, 320066, 13752, 81904, 158511, 357777, 206457, 211817,
    211696, 321293, 299209, 82002, 321162, 322235, 312181, 237059, 261344, 299438, 71322, 46847,
    229451, 13070, 255634, 95800, 127549, 14033, 48296, 127557, 300419, 113083, 242155, 194091,
    229329, 240965, 74325, 123331, 13240, 107361, 169758, 40674, 299229, 136750, 142964, 279889,
    48530, 142275, 258522, 43159, 127640, 195427, 72420, 139471, 98027, 259401, 130871, 301934,
    147773, 229506, 107506, 147498, 17000, 144091, 301952, 82675, 164309, 311184, 212382, 85018,
    315049, 218141, 175849, 290847, 261795, 171087, 253991, 31723, 83964, 171098, 252928, 228400,
    206142, 113550, 74249, 124815, 104627, 136543, 127052, 81688, 208860, 243619, 303667, 357356,
    271489, 250199, 266730, 12816, 200112, 272117, 346711, 163594, 355307, 101815, 2943, 288184,
    226808, 322313, 294482, 151524, 73047, 95904, 315603, 161939, 317767, 357793, 42831, 5370,
    270175, 211971, 250338, 288300, 317683, 40252, 50772, 3098, 179515, 82619, 97951, 181422,
    83507, 176167, 167482, 268381, 270194, 162285, 291033, 357821, 343856, 4469, 113253, 180726,
    357831, 164298, 30129, 15457, 72606, 260278, 167518, 85709, 268440, 48936, 304846, 322217,
    30190, 195328, 17130, 294863, 170093, 63448, 108083, 56433, 189908, 85092, 4903, 144280,
    319532, 123783, 109918, 15895, 97033, 15941, 149316, 226520, 137558, 271678, 16076, 201438,
    65746, 228318, 74047, 105832, 117326, 103859, 237011, 36839, 16258, 131501, 85507, 206837,
    3677, 123513, 322689, 285718, 80668, 1923, 222604, 348504, 280899, 45473, 35543, 38256, 82065,
    82208, 137020, 73145, 149193, 3071, 143350, 301907, 125891, 83439, 142365, 248231, 165876,
    111922, 82626, 189857, 4355, 304801, 68452, 62310, 197657, 301948, 150110, 126005, 200420,
    143392, 41123, 241137, 244349, 320188, 14544, 189367, 317466, 319501, 162015, 267131, 320090,
    85053, 98155, 110287, 113444, 319359, 282136, 85814, 317617, 36787, 101489, 132659, 152973,
    209719, 129372, 14675, 259281, 137663, 5040, 17733, 5162, 337376, 63518, 62074, 292371,
    189844]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [300131, 105558, 130929, 212573, 295030, 17038, 218091, 137474, 144192, 197717, 226703, 98318,
    97054, 68780, 357853, 16200, 250594, 355357, 357865, 212978, 190884, 86242, 113751, 18534,
    213004, 221232, 171583, 357873, 357898, 322050, 357909, 133104, 133121, 144974, 258543,
    218696, 274096, 213219, 141187, 201769, 357927, 320492, 69279, 269723, 309370, 105960, 106002,
    18948, 356890, 290383, 19019, 115205, 316604, 317122, 244683, 317912, 86667, 309425, 355533,
    357950, 209816, 285025, 220222, 19270, 19285, 19304, 309500, 262922, 310369, 295718, 357530,
    319665, 357952, 319685, 32215, 357981, 344529, 357989, 19513, 87080, 19557, 202185, 267349,
    191269, 351171, 344658, 320502, 230597, 358004, 358019, 124038, 242530, 358044, 87259, 141325,
    357544, 358060, 358071, 357565, 148242, 20124, 209979, 356932, 358089, 234220, 256541, 358107,
    191323, 118833, 118864, 316301, 352461, 358126, 296086, 354990, 357380, 358141, 305949,
    358145, 355017, 214036, 358160, 305957, 274737, 358187, 267775, 358196, 354866, 88009, 318146,
    354459, 57858, 258717, 358211, 358234, 358242, 358258, 358273, 172350, 358295, 349182, 7042,
    251624, 296475, 358315, 352695, 358323, 358349, 108563, 253241, 358359, 183025, 321710,
    301013, 224783, 219262, 322256, 199313, 358381, 127182, 167854, 358394, 358406, 245419,
    358419, 172545, 21199, 110764, 259839, 197321, 358437, 309854, 231278, 154369, 114397, 334274,
    259210, 168978, 245491, 346985, 88734, 315993, 172692, 267449, 358461, 358479, 335337, 358493,
    358499, 332650, 338762, 255247, 235596, 347037, 88914, 254855, 224817, 347083, 358521, 22018,
    358529, 275458, 347117, 319774, 172991, 89091, 110784, 22075, 126688, 231628, 192231, 310396,
    224942, 358555, 173060, 336278, 22127, 207516, 349289, 357030, 356201, 108125, 167909, 187905,
    347157, 347180, 349322, 120097, 99236, 306695, 296869, 59142, 347949, 183810, 215002, 338951,
    338975, 22440, 59248, 296972, 225150, 339056, 358574, 241623, 155461, 66735, 161680, 358591,
    337834, 316057, 358597, 76446, 330234, 347992, 99503, 59527, 23149, 358621, 307058, 120775,
    238235, 351308, 173808, 8641, 343231, 173838, 264412, 358634, 358653, 59639, 358671, 358680,
    322272, 358690, 320362, 23404, 343203, 285192, 358710, 355074, 246051, 353238, 37200, 221805,
    76924, 358729, 155861, 162710, 207540, 358736, 192891, 192906, 358763, 179987, 358779, 203627,
    276322, 257459, 336649, 156104, 357662, 215810, 358793, 189049, 189069, 336699, 9467, 358802,
    348561, 358829, 358845, 156214, 264819, 290543, 358851, 176557, 111081, 318722, 91155, 184706,
    184750, 33654, 303728, 340293, 178714, 320541, 204174, 348049, 278695, 358864, 9531, 121511,
    195156, 265014, 9577, 358885, 216175, 349832, 222344, 307770, 121681, 329094, 77277, 77282,
    232554, 297786, 121715, 355105, 355255, 347799, 358896, 184996, 216542, 302858, 319894, 42216,
    358925, 232750, 358942, 134643, 52004, 321933, 298043, 52038, 42315, 308088, 354595, 134747,
    278870, 317233, 292782, 358949, 358972, 246756, 141586, 60814, 188038, 25316, 25368, 358981,
    271943, 314581, 185247, 359001, 359014, 359039, 359044, 359056, 269793, 141654, 138347,
    359076, 317496, 359097, 301496, 111785, 258134, 359116, 319968, 319986, 320013, 359121,
    359150, 359156, 345972, 48031, 279016, 359171, 146755, 356593, 359191, 359203, 359216, 185514,
    357115, 289878, 351478, 359240, 271965, 298499, 226107, 356815, 25988, 303573, 354184, 357422,
    122593, 61243, 359253, 267819, 93331, 204974, 359266, 350218, 359281, 122696, 239311, 337374,
    242782, 350244, 359303, 63045, 239382, 357688, 359313, 354921, 258353, 350817, 239428, 353692]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64c450 := by decide +kernel
private noncomputable def c64c900 : List Nat :=
  [329546, 357120, 61513, 227744, 354949, 241944, 308800, 160632, 100603, 359337, 357438, 247057]
private theorem eq64c900 : m64c450 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1,
  1, 0) c64c900 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1, 1, 0)
  ((c64c0 ++ c64c450) ++ c64c900) = m64 := (fastChain (fastChain eq64c0 eq64c450) eq64c900)
private noncomputable def c65 : List Nat :=
  [26584, 48131, 126919, 157732, 66310, 34324, 157767, 157750, 63135, 69634, 48811, 79096, 34528,
    49506, 111822, 301746, 64470, 69975, 94163, 126942, 49294, 157886, 447, 27155, 64504, 178923,
    42758, 558, 66348, 193318, 10321, 42861, 35004, 322203, 94252, 208151, 94204, 266455, 64049,
    346701, 269859, 27364, 94501, 266502, 109173, 44721, 148642, 292412, 311421, 66967, 211431,
    293635, 10797, 64530, 12019, 64944, 311573, 63716, 11442, 48258, 28204, 61754, 291475, 158201,
    112509, 96115, 150970, 111855, 928, 64765, 39549, 95250, 95524, 282346, 303902, 104421,
    129959, 217742, 35050, 128726, 70815, 35261, 28711, 104139, 319321, 80075, 125699, 270038,
    1454, 158110, 95383, 49935, 198159, 71013, 285475, 242023, 164166, 45605, 158376, 107963,
    158113, 28243, 96140, 49721, 42875, 158917, 40550, 205873, 193515, 271525, 54760, 147343,
    255860, 111571, 266904, 80782, 123569, 320628, 335527, 116745, 142267, 170723, 226850, 255766,
    273107, 325045, 186938, 233972, 80351, 28500, 150818, 123197, 80400, 12060, 150628, 3750,
    317751, 312864, 266868, 268488, 268498, 35474, 30782, 148738, 268516, 142219, 180569, 299187,
    300316, 266959, 158305, 200916, 35337, 320468, 13664, 194045, 12873, 351853, 303144, 116718,
    178051, 109525, 290152, 217957, 300611, 299461, 65328, 38370, 228109, 103729, 253542, 109857,
    84779, 195897, 105028, 54646, 359357, 181463, 197705, 159419, 139529, 98072, 236905, 63430,
    51070, 151890, 132270, 194300, 181112, 320121, 171056, 190531, 304638, 239921, 273263, 153548,
    132703, 304994, 5176, 295022, 327081, 150813, 29266, 140108, 125777, 158935, 3737, 243692,
    180397, 170111, 44125, 299342, 123287, 194014, 29472, 110030, 71582, 200961, 81215, 46164,
    212162, 294437, 29652, 193593, 130002, 29780, 235547, 303172, 200332, 96591, 101427, 301828,
    348656, 61926, 302613, 355341, 288318, 241371, 211021, 261650, 190196, 178317, 170984, 196228,
    261668, 131047, 4816, 309120, 168664, 335417, 167576, 300687, 334338, 47011, 15639, 15685,
    83828, 186600, 18087, 40411, 310284, 17295, 209356, 281703, 30360, 51135, 65709, 164780,
    194304, 116584, 51231, 5102, 123503, 355480, 218759, 359368, 352290, 206908, 206912, 287530,
    262787, 247373, 287536, 274328, 197879, 106147, 234145, 202165, 295801, 110553, 87157, 267382,
    352329, 334949, 357256, 57284, 351191, 65921, 202296, 333881, 355685, 213925, 352421, 354437,
    148358, 251497, 333931, 224237, 210038, 38632, 191527, 58156, 231228, 75452, 318301, 340585,
    32782, 251784, 194814, 88610, 287762, 289099, 192031, 359381, 169005, 21660, 359401, 306448,
    7770, 359417, 359437, 337542, 356038, 166137, 275768, 124268, 359451, 59200, 241697, 353210,
    334517, 203550, 238494, 322143, 229211, 174498, 353371, 354905, 340790, 359465, 121733,
    359487, 359492, 238877, 33825, 308198, 148480, 219971, 204617, 359514, 239144, 93063, 135582,
    291463, 126880, 293445, 233376, 281365, 258329, 141927, 48447, 327016, 354628]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [93897, 69612, 38757, 71, 26978, 340515, 49238, 142051, 37593, 45716, 94732, 199573, 108336,
    34393, 103104, 288, 210937, 70248, 94036, 128584, 35400, 78916, 70881, 293942, 28068, 11982,
    290023, 150851, 79619, 205700, 129901, 208245, 272415, 239630, 153434, 144510, 138850, 64770,
    100901, 70910, 101003, 163792, 68503, 80370, 79654, 80454, 28132, 189552, 220458, 42976,
    148976, 211600, 127008, 117368, 200839, 112402, 242003, 322543, 1963, 179320, 293252, 13110,
    160925, 351054, 13190, 244031, 164255, 46592, 228422, 69261, 17542, 195453, 55549, 131507,
    85556, 5151, 223516, 74222, 64416, 247413, 6856, 359528, 25940, 61199, 93485, 139276, 266096,
    359551, 286652, 277777]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [69612, 266310, 38757, 63069, 48124, 100657, 340515, 45716, 94036, 260650, 64157, 125510, 69890,
    249494, 236394, 157794, 94732, 27228, 103104, 425, 34393, 129150, 38944, 125658, 26694,
    103071, 78916, 49297, 94110, 303843, 68991, 61676, 210937, 12312, 39392, 139028, 104623,
    272415, 139903, 35845, 150851, 288036, 80370, 79619, 205700, 39329, 64817, 223176, 236434,
    126257, 105053, 74028, 144510, 84227, 313138, 53639, 70754, 79694, 100901, 42723, 61696, 1379,
    11982, 1610, 70963, 261054, 68503, 42976, 148976, 189632, 229404, 242003, 38192, 241231,
    187694, 14897, 338086, 209550, 13190, 158186, 54558, 163410, 273134, 107166, 161586, 55134,
    187195, 55168, 319360, 317731, 159536, 74049, 44336, 85556, 5151, 354969, 149553, 274213,
    323060, 352488, 219059, 207203, 354892, 352516, 43432, 354472, 155714, 155927, 359528, 359563,
    355137, 354941, 359572, 353779]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R01.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo8R01PosZ_c68` for the quad geo8r01pos z case. -/
noncomputable def quadGeo8R01PosZ_c68 : List Nat :=
  [66867, 266310, 71, 38757, 9964, 48124, 37593, 260650, 26694, 288, 142051, 94231, 109232, 79262,
    154, 199573, 128612, 150248, 49297, 199225, 335497, 34805, 45716, 27254, 42945, 37841, 836,
    208729, 142777, 128584, 129718, 189447, 104623, 26898, 217476, 80370, 239616, 68307, 35400,
    42723, 79618, 44087, 79654, 208245, 236431, 292418, 236744, 304648, 72770, 61696, 43694,
    124922, 80454, 37973, 266618, 64817, 71231, 143063, 14137, 316715, 85683, 250678, 55134, 4689,
    102197, 153434, 82768, 295075, 53656, 293942, 158389, 1610, 71068, 290023, 46255, 115813,
    112327, 272167, 1325, 12066, 351039, 189632, 127008, 117368, 112402, 299176, 209024, 71537,
    179320, 293608, 107340, 82904, 189741, 299442, 35590, 160925, 269673, 282433, 244031, 164255,
    132010, 55168, 218347, 38416, 50227, 320103, 50240, 152025, 46592, 35763, 17485, 105796,
    317731, 17542, 55515, 109976, 195453, 131507, 5137, 223516, 97222, 124569, 235786, 359589,
    351706, 224046, 47329, 254126, 57647, 356728, 58341, 359613, 333995, 307669, 359619, 357093,
    359643, 359657, 25940, 61199, 111233, 139248, 357670, 234934, 359670, 359688, 208109]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -1, 8) (1, 1, 0) quadGeo8R01PosZ_c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [69612, 66867, 166775, 48124, 260650, 125510, 69890, 34593, 64157, 129718, 79262, 26694, 199366,
    249494, 236394, 199573, 94231, 129150, 49297, 38944, 78912, 125658, 34393, 199395, 103104,
    94110, 303843, 217476, 71068, 838, 142777, 229033, 139903, 150248, 27876, 104623, 208729,
    27250, 10514, 70881, 139028, 42723, 1610, 140016, 49633, 79654, 208245, 37973, 39329, 236431,
    292418, 46736, 239616, 250678, 55134, 209407, 82768, 53656, 79694, 53832, 61696, 70963,
    288036, 150881, 272167, 12066, 189632, 117368, 355294, 80702, 299176, 229404, 3857, 242003,
    291637, 236518, 228189, 35590, 359697, 13190, 40739, 322004, 201698, 304498, 118087, 14483,
    229554, 322022, 187195, 170945, 55168, 35763, 179939, 319360, 105796, 317731, 322253, 228422,
    54718, 72669, 55515, 109976, 144506, 44336, 206173, 38078, 17688, 295075, 85556, 5137, 313138,
    74235, 319620, 359724, 149553, 182199, 310836, 219059, 231202, 296531, 48376, 339556, 271237,
    301439, 106749, 25940, 359563, 61199, 359731, 111233, 234934, 359754, 359670, 359688, 359572,
    228995]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [69612, 157732, 63069, 166775, 100618, 53382, 48124, 157767, 63135, 48811, 157750, 260650,
    26694, 340515, 78834, 177, 111822, 193318, 129150, 78912, 125510, 126942, 103104, 69890,
    27228, 53435, 64157, 112108, 69960, 94110, 63146, 301746, 49294, 68991, 34593, 49506, 38944,
    387, 10321, 94252, 64466, 269859, 157794, 64508, 49297, 61676, 249494, 425, 189255, 101527,
    236394, 125658, 104265, 311421, 43655, 293819, 70145, 150851, 220350, 139903, 48262, 107798,
    1610, 319321, 11369, 68307, 52777, 49448, 79816, 303843, 272415, 45743, 79440, 64572, 270038,
    151001, 147166, 311573, 282346, 291475, 46083, 10514, 70963, 142777, 285475, 280964, 928,
    193454, 104433, 1407, 123197, 39539, 95250, 40550, 104139, 303902, 139028, 35845, 11684,
    288036, 28243, 61724, 123251, 266494, 205873, 39329, 200047, 64530, 70754, 79694, 42723, 1454,
    111855, 198159, 299023, 104623, 39630, 12066, 250175, 198291, 3857, 71231, 13664, 46322,
    320628, 71674, 187195, 51135, 74028, 354840, 103502, 64765, 44025, 53832, 12235, 70815,
    150881, 158110, 193464, 112335, 272167, 150628, 193515, 189632, 268498, 29388, 35474, 54760,
    46736, 147343, 112625, 282395, 127057, 269989, 242003, 206290, 82849, 81215, 167272, 123569,
    282627, 291637, 252856, 236518, 115008, 14897, 178051, 95808, 112458, 73118, 16656, 348524,
    40899, 112793, 288196, 270189, 294579, 40929, 254704, 177418, 195897, 107166, 359357, 118087,
    181463, 14483, 322022, 338263, 68724, 159419, 281703, 144408, 317731, 132699, 144506, 51231,
    62027, 304665, 5176, 354969, 16371, 112874, 61696, 1379, 124922, 205700, 49921, 95656, 163895,
    64916, 158917, 266551, 12060, 268488, 355294, 123287, 148738, 38192, 114964, 54283, 12873,
    28841, 223198, 293608, 241231, 303144, 52837, 339641, 35590, 166328, 169935, 209550, 322004,
    116745, 200328, 50582, 301828, 61926, 236434, 304423, 152380, 140716, 50764, 249768, 319379,
    116508, 162184, 338244, 3105, 221208, 50845, 54621, 65186, 72526, 159357, 50184, 5479, 261650,
    17040, 170945, 55168, 229979, 319515, 290234, 312230, 288128, 83940, 113470, 123431, 65709,
    17485, 142435, 304638, 200655, 319360, 273263, 322253, 223487, 152045, 159536, 17688, 294737,
    85556, 340814, 347862, 67336, 50379, 123503, 327081, 68819, 113762, 251013, 322393, 344368,
    149553, 149581, 352290, 359775, 247373, 271733, 240536, 354848, 352421, 148358, 251497,
    310836, 219059, 333930, 224237, 41566, 359779, 182759, 191462, 359806, 191527, 352675, 289000,
    293704, 275065, 154194, 318275, 32734, 231228, 296531, 338578, 251824, 289171, 318383, 231609,
    359815, 183636, 234376, 203135, 196999, 275768, 347953, 283735, 231809, 352912, 66719, 351281,
    340259, 359827, 328624, 340550, 359844, 322409, 48376, 215601, 322143, 347590, 121267, 219545,
    225454, 174577, 210469, 340790, 91624, 271237, 301439, 219971, 345862, 106749, 106927, 141927,
    359754, 353752, 359870, 175590, 353761, 226415]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [26584, 34315, 38757, 126919, 66310, 34324, 157886, 93959, 34393, 260786, 94036, 34798, 96115,
    35814, 282331, 94732, 80075, 193331, 115455, 125699, 29266, 4677, 104361, 129973, 35261,
    42875, 35337, 223176, 109525, 300611, 84785, 161586, 197705, 84242, 64770, 100901, 80538,
    79619, 125777, 28711, 64944, 104400, 3750, 271525, 180569, 299187, 101319, 187694, 338086,
    248942, 268566, 136574, 101427, 253542, 226851, 273134, 288310, 126387, 74049, 43309, 84227,
    354437, 352488, 352516, 58156, 231202, 58198, 359875, 354472, 352934, 359897, 134880, 359908,
    354628, 353779, 157624]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [26599, 34315, 126919, 66310, 43564, 34381, 34393, 303759, 66770, 93959, 157886, 69373, 150276,
    123052, 128562, 94036, 124459, 272238, 260786, 61565, 205383, 79203, 193412, 208151, 49217,
    42696, 94917, 35814, 282331, 104400, 10689, 115455, 897, 69328, 226454, 260745, 293198,
    109474, 11167, 266638, 150818, 61739, 188388, 1019, 339705, 4677, 84246, 53486, 27876, 142826,
    100901, 123169, 107058, 125699, 95333, 35214, 28356, 196101, 35261, 169216, 281641, 49662,
    180257, 3750, 42976, 112951, 223176, 187694, 226851, 338152, 143961, 84665, 96912, 290082,
    84785, 273134, 142381, 30071, 105570, 3233, 260624, 74063, 152993, 348143, 5105, 62056,
    352488, 224291, 352516, 7030, 58156, 58198, 125070, 120701, 293368, 265591, 139287, 205298]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [26584, 66867, 66310, 34324, 61565, 34393, 34381, 66770, 157886, 205383, 94036, 27155, 125133,
    34528, 267994, 148642, 66348, 199573, 94231, 95206, 28204, 49217, 69821, 293635, 293792,
    44721, 27250, 208641, 29266, 49633, 188388, 42875, 292418, 299342, 109525, 248942, 161586,
    197705, 35763, 179939, 125699, 150818, 150970, 35261, 125777, 71013, 64944, 3750, 117368,
    299187, 300316, 266904, 268566, 142267, 38370, 226850, 30069, 229554, 211021, 65671, 38501,
    260624, 233972, 313138, 359724, 230469, 118613, 359934, 354437, 359943, 20457, 58198, 359875,
    119720, 231641, 265579, 359514, 354628, 139287, 228995]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [26584, 34381, 66770, 61565, 125133, 93959, 205383, 34661, 34528, 140014, 79096, 148642, 220096,
    123052, 34798, 267994, 69373, 27250, 49217, 35814, 95206, 94231, 208641, 303772, 10689,
    229033, 128512, 71013, 28204, 34819, 208729, 115890, 150660, 897, 11476, 129973, 29266,
    196101, 150818, 49633, 188388, 67135, 248942, 339705, 4677, 227968, 74063, 348143, 84242,
    313138, 142826, 261054, 35261, 281641, 260084, 117368, 67086, 170130, 142219, 299187, 266904,
    35337, 108392, 209088, 187694, 109525, 268566, 161586, 30071, 229552, 200438, 206026, 31425,
    55871, 170917, 65671, 178197, 217918, 38501, 260624, 5105, 356716, 359724, 253030, 87603,
    348096, 231641, 293368, 322145, 359908, 354628, 139287, 233524, 228995]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [267824, 26584, 66310, 157732, 34324, 69634, 48124, 63135, 48815, 260650, 300209, 26694, 267994,
    154, 111818, 199395, 315, 27265, 69890, 107840, 49294, 301746, 277815, 49297, 136221, 157886,
    10153, 109173, 64504, 44721, 217458, 199366, 129718, 94231, 150248, 148642, 293635, 109232,
    208151, 163355, 42945, 308867, 836, 64530, 94252, 69732, 311421, 104126, 48192, 217476,
    243575, 80308, 211431, 53656, 49633, 42740, 303843, 310163, 125182, 11442, 359958, 140016,
    37973, 311573, 80273, 80190, 235466, 27254, 104623, 208245, 208729, 125677, 35402, 112509,
    150970, 124922, 12019, 49721, 28711, 12066, 319321, 43826, 64765, 42723, 95244, 115813,
    150990, 188388, 79654, 71013, 40550, 49407, 236159, 295057, 70881, 61754, 68486, 270038,
    71068, 70815, 39549, 112298, 193464, 355295, 80702, 266904, 302523, 320468, 123569, 164166,
    40739, 180705, 250678, 325045, 140868, 15685, 139028, 95457, 80351, 293942, 104421, 129959,
    28500, 72770, 53832, 61696, 35948, 128726, 29266, 150818, 150881, 11709, 44087, 35261, 80400,
    293896, 42875, 272167, 158935, 1807, 193513, 312872, 148987, 189632, 117368, 236431, 292418,
    35474, 130133, 236744, 268516, 142219, 239616, 3857, 36177, 35337, 206429, 294210, 81321,
    95757, 82904, 359969, 116710, 294474, 109525, 217957, 235547, 163552, 286211, 142267, 348656,
    302613, 164255, 109871, 355341, 195897, 30069, 55134, 181463, 229554, 322022, 126030, 197705,
    55168, 4689, 55204, 38416, 67539, 51070, 259745, 190230, 166399, 334338, 83743, 300547,
    152025, 320121, 56096, 132384, 35763, 179939, 179117, 304638, 317731, 71505, 11684, 12235,
    158389, 140108, 79618, 299083, 293886, 260889, 317749, 36072, 325687, 223146, 29390, 198652,
    147343, 299342, 147304, 357482, 299176, 266719, 12688, 206284, 299187, 300316, 226570, 71231,
    304680, 294189, 252856, 107340, 222849, 200194, 17773, 199903, 13110, 95808, 304257, 299461,
    43118, 303172, 200332, 38370, 226850, 144006, 41068, 166351, 130920, 288318, 211021, 149080,
    178317, 218347, 168640, 38063, 161008, 47011, 31564, 107544, 50227, 320103, 131198, 209356,
    294660, 181726, 17450, 17485, 136890, 109965, 317820, 113875, 319620, 221261, 359368, 247373,
    271034, 313346, 285041, 197879, 237601, 317975, 359999, 359589, 267382, 334949, 118613,
    359934, 202296, 295960, 141303, 333881, 299608, 224046, 118665, 202494, 319733, 318301,
    253661, 7671, 306489, 360001, 119720, 231641, 124179, 323936, 58819, 192848, 289415, 33486,
    333001, 320517, 360016, 360033, 360050, 318626, 322143, 345487, 314179, 297282, 360071,
    360091, 360101, 319837, 297353, 219534, 297362, 360118, 360142, 234500, 360150, 169105,
    291183, 301439, 219971, 336997, 360166, 359514, 360178, 175244, 106808, 290748, 234816,
    360196, 234856, 25817, 320031, 337350, 135582, 25940, 359563, 61199, 135739, 100431, 111233]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [37512, 48131, 266310, 58, 9964, 285429, 288, 45716, 34805, 178923, 49506, 42758, 292412,
    335497, 115507, 157767, 266320, 243497, 64944, 266502, 266515, 27848, 303721, 27155, 26898,
    447, 189447, 96115, 80454, 169861, 94436, 300569, 111855, 95250, 293982, 291475, 54760, 45428,
    80782, 293608, 316715, 153548, 125699, 123197, 123233, 198159, 140326, 103380, 158917, 127008,
    112402, 30782, 81215, 178051, 143063, 73803, 244090, 151797, 261650, 151891, 267901, 132270,
    50248, 256105, 171056, 190531, 177482, 299596, 38501, 206908, 65844, 274328, 234145, 357515,
    110553, 351706, 65921, 333860, 47329, 296531, 192081, 333995, 119792, 332751, 174030, 139248]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [48131, 66770, 49506, 126942, 94291, 38944, 178923, 269859, 34805, 322203, 94204, 68995, 292412,
    335497, 346701, 104176, 66967, 281601, 63716, 157767, 447, 66907, 34593, 266502, 79048, 96115,
    111855, 153548, 27155, 95250, 96140, 163895, 115890, 291475, 169861, 54283, 291637, 322004,
    316715, 170945, 116528, 144296, 65671, 239921, 319360, 322253, 158201, 1379, 125699, 1610,
    70971, 28243, 198159, 109994, 272347, 158917, 205873, 64944, 54760, 197556, 242003, 29529,
    81215, 194045, 178051, 103729, 261650, 158793, 63419, 167223, 151890, 15639, 294893, 341024,
    171056, 190531, 38501, 206908, 317950, 213564, 352331, 65921, 32734, 231202, 296531, 318383,
    271237, 106749, 298228, 320548, 93063]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [93897, 37512, 93938, 58, 9964, 66770, 78814, 288, 42544, 66320, 10926, 335497, 266320, 94291,
    27848, 34500, 94047, 243497, 303721, 124477, 125196, 308888, 293984, 104176, 268242, 198159,
    28407, 45428, 96115, 70971, 123197, 300569, 95250, 272347, 115834, 80454, 222037, 112402,
    54760, 169861, 142875, 293608, 299442, 290143, 239800, 136693, 188557, 159499, 3481, 144367,
    293534, 303200, 190531, 299596, 267731, 38501, 274328, 213564, 318383, 119792, 303552]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [48131, 100618, 93921, 66770, 34500, 126942, 61565, 94291, 78814, 42544, 27110, 64527, 26856,
    9964, 447, 63712, 38944, 266417, 104079, 26898, 94437, 68995, 292412, 285429, 104176, 346701,
    34805, 79766, 157767, 94047, 66320, 308888, 28317, 252744, 125196, 70073, 322203, 27153,
    38822, 94204, 70505, 28381, 111855, 28407, 115890, 291475, 179321, 322004, 316715, 170945,
    144367, 1379, 1610, 70971, 123233, 109994, 272347, 163897, 70852, 103380, 222037, 54760,
    29529, 317615, 159155, 186004, 16989, 200438, 294629, 45556, 151891, 132148, 294893, 116528,
    144296, 303290, 171056, 299596, 239921, 319360, 344395, 145222, 213564, 231202, 296531,
    318335, 318383, 119792, 271237, 165759, 320548, 308519]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [267824, 157732, 114813, 100618, 53382, 157767, 48124, 63135, 48815, 66770, 34381, 260650,
    26694, 300209, 154, 94291, 111822, 267994, 177, 34468, 61565, 126942, 107840, 44721, 66907,
    69890, 277815, 64527, 217458, 125512, 205383, 447, 148642, 293635, 129150, 34593, 49297,
    38944, 208, 94204, 79048, 301746, 104176, 387, 112108, 49217, 94231, 27265, 208641, 94437,
    27250, 104079, 189255, 281601, 308867, 220350, 123052, 104126, 346701, 322203, 129676, 293792,
    46083, 199366, 28317, 211431, 109389, 80190, 150568, 52703, 208729, 303843, 310163, 63712,
    193454, 52777, 266425, 64572, 109994, 109445, 108291, 270038, 311573, 115890, 308886, 104421,
    208245, 291475, 28500, 300283, 124922, 71013, 104623, 319321, 95457, 293942, 68486, 35402,
    35050, 112509, 11684, 1379, 1610, 70971, 140016, 70505, 111855, 39539, 193464, 163895, 150628,
    80273, 236159, 189632, 112625, 67086, 299187, 300316, 123569, 71674, 82904, 293508, 109525,
    140801, 109871, 195897, 322022, 140868, 151890, 161008, 295057, 171056, 139028, 242860, 53832,
    61696, 321878, 128726, 1454, 150818, 49633, 140108, 35261, 198159, 299083, 80400, 49721,
    188388, 105278, 193513, 222039, 81652, 292418, 147283, 147304, 170130, 197556, 169861, 142219,
    242003, 206290, 36177, 108392, 291637, 67135, 252856, 236518, 115008, 52837, 17773, 151206,
    268305, 322004, 40213, 348524, 249768, 294783, 40929, 18009, 317701, 30069, 229552, 170945,
    67539, 83743, 294893, 15685, 15708, 181112, 35763, 281703, 179939, 83987, 123431, 79694,
    158201, 71505, 299061, 12235, 104433, 1407, 70815, 29266, 150881, 61724, 125777, 299023,
    317749, 254472, 44117, 200774, 268488, 260084, 117368, 200047, 54760, 46736, 286901, 282395,
    266904, 29529, 82848, 35337, 71231, 46322, 320628, 188320, 294289, 113041, 212162, 294437,
    61898, 199903, 35590, 112458, 250149, 235547, 43118, 248942, 268566, 286211, 38370, 226850,
    126141, 304781, 170047, 140716, 16656, 17948, 319379, 116508, 125880, 250658, 84701, 229948,
    116944, 162265, 48654, 125916, 118087, 181463, 200438, 206026, 31425, 338263, 55871, 55168,
    55204, 149080, 178317, 167223, 38063, 167576, 166399, 132314, 301989, 282242, 348541, 244275,
    341024, 65671, 178197, 294660, 244140, 144408, 179117, 17485, 132636, 273263, 109965, 38501,
    317731, 322253, 320254, 303318, 302181, 237361, 251013, 319620, 359724, 317950, 344447,
    262859, 313346, 237601, 317975, 213564, 360222, 360237, 312346, 224065, 20108, 202494, 348581,
    289000, 349232, 191800, 110674, 275065, 154179, 301034, 159762, 318275, 347882, 253661,
    251824, 7671, 360252, 346995, 359401, 313804, 289171, 318383, 231641, 124179, 248139, 322409,
    48376, 320517, 360016, 322143, 291972, 320370, 234500, 195143, 246216, 318712, 23950, 99787,
    322294, 360256, 156930, 169105, 271237, 265579, 322145, 359514, 106749, 298228, 25774, 360281,
    320548]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [26584, 48131, 34324, 166775, 125133, 103104, 27110, 199395, 64466, 157750, 27155, 94110,
    311421, 292412, 64508, 836, 79766, 68991, 43655, 109173, 49506, 64530, 71068, 115813, 40550,
    37973, 107126, 193318, 64765, 95244, 150970, 28243, 35474, 302523, 320468, 178051, 325045,
    49294, 53656, 70754, 80351, 95130, 35239, 95250, 96140, 205700, 272347, 42875, 46259, 148987,
    36072, 29390, 147343, 268516, 12873, 340935, 360289, 142267, 144006, 72526, 55134, 211021,
    38416, 190220, 335417, 320121, 116528, 144296, 303290, 17416, 227968, 304638, 247373, 359934,
    207108, 318335, 88785, 7770, 119720, 23461, 175213]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [69612, 26584, 166775, 34661, 34798, 63146, 103104, 125133, 27110, 425, 94110, 140014, 27228,
    220096, 10689, 68991, 64466, 311421, 43655, 49448, 4677, 897, 303772, 125196, 11476, 196101,
    40550, 208522, 252913, 227968, 70754, 64765, 35239, 123197, 151001, 272347, 5303, 29388,
    35474, 127057, 12873, 28841, 144296, 142435, 226718, 253030, 360310, 318335, 119720, 23461,
    342849]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [26584, 48131, 34324, 166775, 93921, 78814, 69634, 125133, 26856, 157886, 199395, 27110, 27153,
    106968, 311421, 292412, 94252, 836, 79766, 109173, 94047, 125196, 103380, 37973, 71068, 95244,
    280342, 250678, 27359, 64765, 28381, 150970, 28407, 70852, 40550, 35474, 302523, 320468,
    49294, 53656, 80351, 72770, 35948, 44087, 115813, 150990, 272347, 5303, 79583, 46259, 148987,
    36072, 206429, 317615, 142267, 144006, 55134, 211021, 108058, 335417, 321415, 152027, 320121,
    116528, 144296, 132384, 303290, 17416, 360310, 359934, 299608, 224046, 318335, 119720, 192848,
    322180]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [166775, 93921, 78814, 199395, 34661, 26856, 68991, 124451, 106968, 94047, 125133, 157886,
    109173, 27110, 53435, 123075, 142037, 220096, 140014, 836, 303759, 10596, 205700, 79766,
    125196, 10689, 43655, 28381, 280342, 49506, 68520, 37973, 281578, 897, 4677, 253589, 28080,
    45286, 71068, 35239, 95244, 64916, 107126, 79583, 303979, 148753, 127057, 144006, 53656,
    100910, 97305, 95130, 115813, 66999, 272347, 112564, 70852, 5303, 43826, 36072, 111418, 71657,
    12873, 320650, 310192, 2689, 46350, 152380, 310487, 201333, 159476, 164658, 167237, 218106,
    255963, 320121, 116528, 144296, 211137, 17416, 226718, 139626, 295345, 145059, 322393, 320822,
    237629, 360328, 213581, 360310, 360340, 320929, 318335, 231483, 322329, 360367, 320315, 23461,
    177780, 322180]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,7,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,5,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,7,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,5,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,3,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,3,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,1,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,3,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,1,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,1,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,7,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,5,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,7,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,5,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,3,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,3,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,1,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,3,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,1,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,1,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-1,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-3,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-1,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-3,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-1,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-5,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,-7,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-5,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,-7,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-3,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-1,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-3,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-1,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-3,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-1,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-5,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,-7,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-5,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-7,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-3,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,-1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,7,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,5,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,7,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,5,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,3,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,3,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,1,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,3,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,1,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,1,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,7,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,5,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,7,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,5,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,3,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,3,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,1,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,3,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,1,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,1,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-1,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-3,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-1,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-3,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-1,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-5,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-7,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-5,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-7,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-3,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-1,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-3,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-1,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-3,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-1,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-5,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,-7,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-5,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,-7,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,-3,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,-1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (0,4,4) (0,0,1) (1,1,0) R01.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (0,4,4) (0,0,1) (1,1,0) R01.union 0 :=
  done0

end Sun273568.Quad.Geo8.R01.PosZ

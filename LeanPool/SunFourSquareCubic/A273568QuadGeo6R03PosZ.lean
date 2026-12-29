/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R03Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R03.PosZ
/-- Packed bitset 0 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask0 : Nat := sunMask% [
  "1b1b996e4f4e2a3ffa1a09cd1f1999bf999f6b2f2ffaf90f8b99f8ffffff4b0f180b0f08fbfb88aa2f2aff",
  "fffffa490a0a8fb82f8f2cca2f08ffffff131f9f464fdff6ffff020f8f0f0f8f371f9fcb8faff2ffaf8bcf",
  "ff2fffaf63ffbf8f9f8fffef8fb22g10/24f8f131fffa20f8fe22fffffffff131ff5575f55021fff222fe7",
  "4f4ff4f71f1ffffffff7ff458b8ffe23ff2ef30f54030f04f36f04a22f26fffffff26f6effffff2f0f0fd3",
  "ff15g12/ce4fc49f1ff19a0881ff1991ff199fcb0ccfffffff8bf8f8affaa2db0a929b1b9ffbff80ba2eb2",
  "fffffffa6baa9bffb1eeffc4ce2fa0g12/464f44021af00228894f4dc4g13/2fa21ffffffa7fa2f4f08100",
  "30e00f37f00a22ea2ffffffff694f0a0f10ffffffcf2b00ffffff131f91676f6702faf10288818f8c89ff9",
  "f99472c0ffaf9f98b8ff9ffffffcb8899030a11f76885b22ea3fffffff26909020f15ffffffe22b23fffff",
  "f331b9146ff44f23af0222881ff8888371919fffffff2f909g12/4309103b0a00f36f20f32e26fffffff24",
  "909f20f1062ff00g12/9bbb9f575f55323af21208811f0f80371919530c2fffff019b88fcb3fe62574cfd1",
  "f0a0ff3f800b22e6ffffffff26b2a120f30330f00d22b0cffffff535fd15f5fd59bdff9175df11ffdd1775",
  "dfb535d5ff3ff739fdff933ff73ffffff135f5ff37d51f37f77ffffffffdd59337f73335f59d37f71fffff",
  "ff31b93f74f4e8ffafa8b8f8bffffff77fdff430c0ff7fcc78b88fa23fa76ffffff838a03f768f2g13/349",
  "0a474f76230f02d32b02ffffff1f3b914fff6c0ffbff0f8ff10f08807f5d5d5f0d0ffff90d8f88f82ffaf2",
  "4f0af41f1b11ff68f4af6ff2fffffffffd090f0f102f0f20cf2b00ffffff1fbf9d57cffc539ffc1389d9g1",
  "2/538d9ffbf9999bfdffbfffba538dd81fabb8f3e998f7effefffffff3c99833afba33ffbfdbbb99ffffff",
  "1f5f91cfefcd4f1ff00f0f850f2f813f1ff9ffff2fffff018ffff86fff665f0f100f8ff1ff6f48af3f2ag1",
  "0/880f0ff02fff0fcf2f00ffffff17ff99464f6c021ff8ffffff0f0f88ffffff4b0f0ff2ff0defcffc2fff",
  "facf8f98030f4cf36f08a22f2afffffff24f08fb2f1822af2ac22f0fffffff139bb346cf64ffffff23aaa3",
  "ffffffbf99b943ac2ff2f821dfddfd33fb336fccf4139b31ffffffe6ee66fffffffac928028f30228f20f2",
  "af22fffffff7fffd66ff664efff402a8894fecf437b999f3ac0ffaf889ffffff67fe6643a91f03ae00f3e8",
  "00aaae22fffffff6e9f802ef1066ef44g18/575f55ff1bf11319911f1fbf775d5d531d1ff3f9919fd9f977",
  "ff775359119b9bb9ff7911f77f77fffffffbfb3b135f31f31f11dfff11ffffff9bfb99decfcc8adaf88aa8",
  "8b8f8988ffdddddbfd9ffefccd8b88ffabfaaaefccfc8b8b89fbe888faafbafffffffac988faaf99aecf8f",
  "cffba8ffffffbb9b9bcecfdc9b9bfb8a8af98f8898bfd999ebaebffefcfd9bf9f9abfabacfc8988b8ff8fb",
  "e8d8aaafbafffffffecdb98acf98aa8f98cafb98ffffff171b917e7fe7125af01218811f1ff1bf9999531c",
  "8fffff819bf8ff33faa2db98f8131aa0f37880g13/25f88ffffff321f82d67fc4ffffff575ff5f64f46821",
  "ef0828ea31f1d91771d19fffffff2fc018b8cfaf3fe2f430c10270e00f76c44a22e22fffffff6ed09f31f1",
  "1230f0fc22f30ffffff171fb3575f5f331ff3931b935f1b93bf9f9bf31f1ff3fb139bfffbb3fb73575f579",
  "b9b9bfbfb9g14/35bfff31f1bb71f13d77b13ffffff9b1ff1f65ff4821ff0820fff8f8ff8bf1ffbc70ffff",
  "3fff3ffffffb3fff2c30fff830ff0f36ff0a62ff2fffffff64fffc65ff4a24ff0c62ff4ffffff7fffb376f",
  "ff606fef00efc890ffc9877fd5d4ffc0ffffc0f9ffff927fe2f47fc10f7fe04fffffff6fe22fffffff6fd0",
  "817ff1337fff1c6ff04ffffff13dfd9ffefe6139bf1828cc12f88c0379959438ccff3f8f1fb88f823fa6f4",
  "3a850078a50f3eb62abbe62ffffffffd94802ff51228f40g12/331f91464f54021aff0208ffffffff3f1b1",
  "9430d8ff7ff55fb88f823faf2430c50030a40f36f00g13/24908464f54664ff4f22b04ffffff335f91764f",
  "45f31ff0220ff12f0f80bfdf99630f0ff3ff01abfff823ff23634f103b9f10f36ff0e6ff7g13/22ff11320",
  "f00eaff80ffffff9b9b99fecfcc8a9efc9a88898fc8c8ff99d9cb8c8g13/bbfbbbffffff9b8a88fbe88aaa",
  "eeaafffffffac9cf9b9f99ffffffcbfb89ffffff131ff3ffffff575ef40f08810f088437d9194f0d0ffff8",
  "0f8b88f923ff72c30810270a80fbe888g13/34d08030f10674f64g18/465f44ffffff0208814f4cc43f191",
  "9f30c0ff2f8018b88faffffff430830232aa2f36800b22e22fffffff64d5c0f0f10fffffff22b00ffffff"]

/-- Packed bitset 1 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask1 : Nat := sunMask% [
  "1b1b994e4f4c2a3bfa0a09891f1999bf999f6b2f2ffaf90f8b89f8ffffff4b0f180b0b08fbe988aa2f2aff",
  "fffffa49080a0f182f0f08ca2b08ffffff131f9f464fcff2ffff020f8f0f0f8f371f9fcb8f8ff2ff8f8b8f",
  "ff2fffaf63ffbf8b8f8fff6f8fa22g10/24f8f131fff220f8fc22fffffffff131ff5575f55021fff222fa7",
  "0f0ff4371f1dfffffff2ff058b8ffc23ff26f30f14030f04f36f04a22f26fffffff26f2effffff2f0f0fd3",
  "ff15g12/ce4fc49b1bf18a08819f1991bf199fcb0c8fffffff8bf8f8abfaa2cb08909b1b9ffbff80aa2ea2",
  "fffffffa6baa9bff91eeffc4ca2b80g12/464f44021af00208814f4cc4g13/2f801ffffff23fa2f4f08100",
  "30a00f36f00a22e22ffffffff490f020f10ffffffcf2b00ffffff131b91666f6702faf10208818f8889bf9",
  "f99430c0ffaf8f98b8ff9ffffffcb8899030a01f36801a22e23fffffff24909020f11ffffffe22b23fffff",
  "f131b9146ff44f21af0020881ff8888371919fffffff2f801g12/430810030a00f36f00a22e22fffffff24",
  "908f20f1022ff00g12/9b9b9f575f55323af21208811f0f80371919530c0fffff019b88f833fa22574cf41",
  "f0a0ff3f800b22e2ffffffff26b2a120f10320f00d22b00ffffff135fd1575f559bdff9135dd11ffdd1375",
  "df9535d5ff3ff739bddf933ff73ffffff135f5ff37d51b37f73ffffffff5d59337f73335f51d37f51fffff",
  "ff31b93f74f468bfafa8b8f8bffffff77fdff430c0ff7fc478b88fa23fa22ffffff030a02f368f2g13/349",
  "0a474f56230f02c32b02ffffff1f1b914fff440ffaff0f0ff10f08807f5d5d4f0c0ffff8018f88f82ffaf2",
  "4f08f01f1b11ff68f0af2ef2fffffffff9080f0f102f0f00cf2b00ffffff139b9957cfdc139bf8138999g1",
  "2/538d9ff3f9999bf9ff3ffbba5389981f8b98f3e998f7effefffffff3c99833afba33ffbfd3ab98ffffff",
  "1f1f91cfcfcc0f1ff00f0f810f0f803f1ff9ffff0fffff018ffff86fff664f0f100f0ff0ff6f00af2f22g1",
  "0/080f0ff02fff0fcf2f00ffffff13ff99464f4c021ff8ffffff0f0f88ffffff430f0ff2ff09cfcffc2fff",
  "facb8f98030f08f36f08a22f2afffffff24f08f20f18222f2ac22f0fffffff139bb146cf64ffffff22aaa3",
  "ffffffbf99b9438c2ff2f821dfddfd33fb3347cc74139b31ffffffe6ee66fffffff2c928028f30228f20c2",
  "ab20ffffff57ffd566ef6646fef402a8814fecf437b919f3ac0ffaf889ffffff67fe6643a81f03aa00f3e8",
  "00a2ae22fffffff2e9f802af1066ef44g18/575f55ff1bf11319911f1f9f775d5d531d1ff3f9119b99f977",
  "ff775319119b9b99ff7911f77f77fffffff37b3b131f11331f11dffb11ffffff9bfb99cecfcc8a9af88a88",
  "898f8888ffdddddbfd9ffefccd8b88ffabfaaacfccdc8b8a88fbe888aaaeaafffffffac988fa8f98aa8f8f",
  "cffb88ffffff9b9b99cecfdc9b9bf98a88f98f8898bf9999ebaebffefcdd9bf9f9abfabacb88988b8ff8fb",
  "e898aaaebafffffffac9988a8f98aa8f98cafb98ffffff131b91767fe6121af01218811f1ff0bf9999531c",
  "8fffff819bf8ff33faa2db98f8131a80f37880g13/25988ffffff321f80d67fc4ffffff575fd5f64f44021",
  "ef0020c811f1d91371d19fffffff2fc018b8cf8f3fe2f430c10030e00f76c44a22e22fffffff24d08f31f1",
  "1220f0fc22f00ffffff131b93575f57131bf3131b931f1b93bf9b9b531f1ff3fb139bfbfb33fb33575f579",
  "b9b9bfbfb9bg13/35bfbf31f13331f13d33b13ffffff931ff1c64ff4821ff0820fff8f0ff0b71ff9c30fff",
  "f2fff1ffffffa3fff2c30fff830ff0f36ff0a22ff2fffffff24fffc64ff4a20ff0c22ff0ffffff37ffb366",
  "fff606fef006fc810ffc8077fd5d47fc0ffffc0f9ffdf927fe2f47fc10f7fe00ffffffa6fe22fffffff6fd",
  "0817ff1137fff1c6ff00ffffff139bd166ef66139bf10288c10f88c0379959438c4ff2f8f1fb88f823fa6f",
  "438850038a40f3ea62a2ae62ffffffffc94802ff50228f40g12/131b91464f44021aff0208ffffffff3719",
  "19430c0ff7fd55fb88f823faf2430810030a00f36f00g13/24908464f54664ff4c22b00ffffff331f91664",
  "f44f21ff0220ff12f0f80bf9f99630f0ff2ff01abfff823ff22630f10230f00f36ff0e6ff6g13/22ff1022",
  "0f00e2ff00ffffff9b9b99cecfcc8a9af88a88898f8888bf9999cb8c8g13/bbfbbbffffff8b8a88fbe888a",
  "aaeaafffffffac98f9b9f99ffffffcafb88ffffff131bf1ffffff475ef40f08810f08803719194f0c0ffff",
  "80f8b88f823ff22430810030a00fbe888g13/34908030f10674f44g18/464f44ffffff0208814f4cc43719",
  "19f30c0ff2f8018b88f8ffffff430810232a22f36800a22e22fffffff64d4c0f0f10ffffffc22b00ffffff"]

/-- Packed bitset 2 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask2 : Nat := sunMask% [
  "dfffdfeeefeeabfffe9ac9ddffffffbff99g13/cbg10/dfff9f8bcf8dfbff8cafefeffffffffadf8efffff",
  "fafeffeffefccffffff57ffdfd6efdff6ffff160f9f3f2fbf3fff9g15/cfffbfffef7fffbfffffffffefcf",
  "ff6g10/6cg10/78fcfff6fffffffff5f5ff7dffffd231fff776ff76f6ff6f7g16/ebaffeebfffeff1ffd03",
  "0ff6f36g17/6g15/d7fff5g13/eefecffdffd9a8aa9ffbffbfffbffffdg15/affabaffbbbf9b9bbfffffff",
  "bfbffbg18/efffeeg18/defffcfffff01ffcd97fffeg28/eeffffffff7fe4ff3ff40bffef2g28/66ffffff",
  "777ff7e7ef67fffff3aaaaabafafbbffffff7fff7ffffffffbaffbfffffffffbbb232a3bf7ffb7ff6ef7ff",
  "fffff27f3g13/eeefefffffff7ffff7efff6eff7ff76f6ef7g36/7f7f7f7f6e67ffef6eff6f66ffffffff6",
  "f6g33/7f5ffefffffa0eafff2fafffff1fff5g10/bfafffbfeefff5fffff1a0ffbff1fff2efffffffffbef",
  "2fffffffffdfcffe6f5g24/dd77df7ffffff77fdg14/dg17/577f7ffffd75ffff77g10/7fffffff77ff7fd",
  "ffffdfffffff77fd7f77f7fffffffdbbf9bffffff7ffffffffddffffffffbbbfbg12/dbbbbbf77df7g13/3",
  "7f5bffffff73bf7bdf7f5g13/efffeeffffff4fcff56f2ff2fffdddfffddfffffffcfcefcg12/5f1fd1ff6",
  "cffef6ffeg10/89ffffffefafeag18/dg11/9fbbg38/dfffff9fbbg38/dg137/df7f7f3bg12/3fbfffffff",
  "7f5f5fffffffffdfffbfffffffbfbf131f5ff37f1fffbg10/37fffffffff33ffffdfff5g13/d7fff7fffff",
  "fb3aab3ffffffbff9b977ff7fffffffdfdffdbbfbbbffffff9b9bb9fffffffffe67g18/bfef6bg25/efff4",
  "aea9996feff637fbbbg30/47ef44ffed0fafff62g18/67ef4cg18/dffffdffffffbb9b99ffbfbffffdddff",
  "dddfffffffffdff9ffffffdbdb9dbbbbbbfffd9dg13/bffbffffffffbffdbg17/dfffffcffffff9baefbbf",
  "fffbfffdfdfffdffffffffcfdeffabfafaffffffcb9bg21/acffaffffffafeg21/dfffffbfbfff9f8affbf",
  "affffffbg17/bfffffaffdfdg12/dffbg13/cfffffffffbfffffdg11/57ffdfff7fff3ffff3931b97g24/d",
  "ffbffbbfbffdb9bfbbbdbbbg19/75fdfffffff3f9fdbd77fd7ffffffdffffffeffeeaefff8cfbfffbffffb",
  "fffffbg13/bfefafbfeeffbbfffbfbfddfffcccffbffeg11/9g12/cefffcfffffff7fff7ffffff33bff3b3",
  "bbb37fbffbbfffbbffff7g14/bfbfbffffffbbbbbbfbffbg14/3g17/7ff77ffffffdffffdfffff4af3ff08",
  "f2fffbfbffbffffffff7g15/bffffbff3fff8ffff0ffeff8g14/6fffffffffafeff9g12/7ffff7ffffff26",
  "fff2cefefb2g11/7g17/affeffdffff9f7fef4fffffffffef2g11/9g12/c6fff4ffffff5fdfddffffff3f9",
  "ff5cfccff3fbfff7ff95d7g13/9afcfffeef5ffb5d8f8adcfffff7ffbf7fffffffffdf4eg26/5fffc66f7f",
  "771g15/bffbffffddg10/8efffffeff5f1fff0f0a7g20/ecfbg15/6f7fffffff77fffff66feff3fffa333f",
  "f3ff2fa2ffffbb77ff7g12/bbbffbf7bff3f3bbf7ffbfffag24/33bfffeeffe6g16/dfbbffff9b9999g10/",
  "d9ffdddg25/9b9b9bfbfd9ffffffbfffffffbffdg13/dfffddg18/775ff58f28f72ffff63ffffdfffdffff",
  "ffffcf9afdaffffedf5ffdefcefefbfdfdg24/67cffcg18/e6ff5fffffffaaaabbff6ffefffffff7ff7fff",
  "ffffebaafaffffff7b1b39232abaffffffbf2e7afffffff64f5cg24/"]

/-- Packed bitset 3 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask3 : Nat := sunMask% [
  "dfffddeeefeeabfffe9ac9ddffffffbff99g13/cbg10/dfdf9f8bcf8dfbff8cafefeffffffffadf8efffff",
  "fafeffeffefccffffff57ffdfd66fdff6ffff160f9f3f2fbf3fff9g15/cfffbfffaf7fffbfffffffffef8f",
  "ff6g10/64g10/78fcfff6fffffffff5f5ff5dffffd231fff776ff76f6ff6f7g16/ebaffeabfffeff1ffd03",
  "0ff4f36g17/6g15/d7fff5g13/eefecffdffd9a8aa9ffbffbfffbbfffdg15/affabaffbbbf9b9bbfffffff",
  "bfbffbg18/efffecg18/deffdcfffff01ff8d97fffeg28/eeffffffff3fe4ff3ff40bffef2g28/66ffffff",
  "777ff7e76f67fffff3aaaaabafafbbffffff7fff7ffffffffbaffbfffffffffbbb232a33f7ffb7ff6ef7ff",
  "fffff27f3g13/eeefefffffff7ffff7efff66ff7ff76f6ef7g36/7f7f7f7f6e67ff6f66ff6f66ffffffff6",
  "f6g33/7f5ffefffffa0a8fff2faffffb1fff5g10/bfafffbfeefff5fffff1a0ffbff1fff2efffffffffb6f",
  "2fffffffffdf4ffe6f5ffffffff7g15/d577df5ffffff77fdg14/dg17/577f7ffffd75ff7f77g10/7dffff",
  "ff77ff7ddffffdfffffff77fd7f77f5fffffffdbbf9bffffff7ffdfffffddfffffffdbbbfbg12/dbbb9bf7",
  "7df7g13/37f1bffffff73bf7bd77f57g12/efffeeffffff4f8ff16f2ff27ffdddff5ddfffffffcfcefcg12",
  "/5f1f91ff6cffef6ff6g10/89ffffff6fafeag18/dg11/9fbbg38/dfffff9fbbg38/dg137/df7f7f33g12/",
  "3fbfffffff7f5f5fffffffffdfffbfffffffbfbf131f5ff37f1fff3f7ffffffff37fffffffff33ffffdf7f",
  "5g13/d7fff5ffffff33aab3ffffffbff9b977ff7fffffffdfdffdbbfbbbffffff9b9bb9fffffffffe67g18",
  "/3faf6bg25/efff48aa9996feff637fbbbg30/47ef44ffed0fafff62g18/67ef4cg18/dfffddffffff9b99",
  "99ffbfbffffdddffdddfffffffffdbf9ffffffdbdb99bbbbbbfffd99g13/bffbbfffffffbffdbg17/dffff",
  "fcffffff9ba8fbbffffbfffdfdfffdffffffffcfdeffabfafaffffff8b9bg21/acff8ffffffafeg21/dfff",
  "ffbfbfff9f8affbfafffbff9g17/bffbffaffdfdg12/dffbg13/cfffffffffbfffffdg11/57ffdfff7ff73",
  "ffff3131b93g24/dffbffbbfbbbdb9bfb9b9bbbg19/75fdfffffff3f9fdbd77fd7ffffffdffffffeffeeaa",
  "fff88fbfffbffffbfffffbg13/bfefafbfeeffbbfdfbfbfd9fffcccffbffag10/d9g12/cefffcfffffff7f",
  "ff7ffffff33bff3b3bbb37fbfb3bfffbbf7ff7g13/bbfbfbffffffbbbbbbfbffbg14/3g17/7ff77ffffffd",
  "ffffdfffff4af3ff08f2fffbfbffbffffffff7g15/bffffbff3fff8ffff0ffeff8g14/6fffffffffafeff9",
  "g12/7ffff7ffffff26fff28efef92g11/7g17/affeffdffff9f7fef4fffffffffef2g11/9g12/c6fff4fff",
  "fff5fdfddffffff3f9ff5cfccff3fbff73ff95d7g13/9afcfffaef5ffb5d8f8adcfffff7ffbf7fffffffff",
  "df4cg26/5fffc66f7f371g15/bffbffffddg10/8afffffaff5f1fff0f0a7g20/ecfbg15/6f7fffffff77ff",
  "f7f66f6ff3fff2333ff3ff2fa2ffffbb77ff7ffffffffbfffbbbffbb7bff3f3bbf3ffbfffag24/33bfffee",
  "ffe6g16/ddbb9fff9b9999g10/d9ffdddg25/9b9b99fbfd9ffffffbfffffffbdfdg13/dfffddg18/775ff5",
  "0f08f52ffff637fffd7ffdffffffffcb9afdaffffedf1ffdefcefcfbfdfdg24/67cffcg18/e6ff5fffffff",
  "aaaabbff6ffefffffff77f7fffffffebaafaffffff7b1b39232abaffffffbf2e7afffffff64f5cg24/"]

/-- Packed bitset 4 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask4 : Nat := sunMask% [
  "ffffdfefffeefffffeg46/dfefffddffffceg34/ccffffff77fffff7fffff6ffff76ffffff7fff7g29/7g1",
  "9/7g11/dg11/dfffff7fffffffff7f5ff7fffffd775fff77fff76f7g27/effffeff5fffef7ffef77g17/7g",
  "16/7fff5g13/efffdffdffdg20/dg88/efffcg12/7fffeg29/eg11/4ff7ff57fffff6g42/e7ffe7fffffff",
  "effefeg41/ef7f7ff7fff7g13/77g27/7ffff7efff7efffff77ffff7g36/7fff7fffff67fffffeffff66g1",
  "0/7g33/7f5ffeffffffffefff7fefffffffff5g19/efff5fffff7f5fffff5fff7g13/7g14/e7f5g24/df7f",
  "ff7fffffff7g36/7fffffff77g43/77fd7ff7f7g19/7fffffffffdg32/7fff7g13/77f5g15/7f7g25/7fff",
  "ff6ffffeg10/dg12/dg14/7fddff7fffef7ffeg10/ddg272/7f7f7g23/7fdf5g27/7f5ff77f5g14/77g19/",
  "5g60/dg17/dg10/67g53/4ffffff6ffff67g39/e6ffffcfefffe6g22/ddg466/dg11/dg20/effeefeg56/d",
  "dffffeefffffeg24/eeg11/7fff7ffffff77fff7f7fff77g15/7g50/7g17/7ff77g11/dfffffefffffdg20",
  "/7g27/effffcfffffeg14/7g32/7g13/effff6g11/7g17/eg10/dfffff4g11/6g11/dg38/dffdg35/dffff",
  "efffffffeffffcg20/dg29/5fffee7fff7f5g23/dg21/7f5fffef7f7g39/7f7g14/67feff7fffe77fff7ff",
  "7fe6ffffff7fff7g19/7fff7g43/efffe6g16/dg59/dfffffdg17/dg17/ddg30/7fffff7g95/e6ff5g26/7",
  "ff7g19/7f7f7fef7g22/75f5g25/"]

/-- Packed bitset 5 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask5 : Nat := sunMask% [
  "ffffffefefeebffffefffbffffffffbffbg14/eg15/bfafffafffffafafefeg11/bfffffffafeffeffffee",
  "ffffff7ffffff7fffffeffff37bfbfff2fbf3g23/bfffef7fffbg15/6g22/7afefff6fffffffff7f7ff7ff",
  "ffff3f3fff77fff76f6ffff7g21/eebfffeff3fffabbffef36g17/7g16/7fff7g13/eg10/bbfffbfffffbg",
  "24/eg23/bffffbg18/eg24/efffeffffffbffffb7fffeg29/eg11/eff3ff7fbffff2g36/777ff7e7efe7g1",
  "2/afafbg21/affbfffffffffbbbabbabbf7ffbg14/3g28/7ffff7efff7efffff77ffff7g36/7fff7ffffee",
  "fffefffffeffeg10/7g33/7f7ffefffffbbfffff3g11/7g12/afffbfeefff7fffffffeffbff7fff2eg12/7",
  "g11/effe6f7g26/7fff7fffffff7g50/77g18/77g18/7ff7ff7f7ffffffffbbffbg27/bfbg16/bbf7g17/3",
  "7f7bg14/7f7g13/efffeeffffff7g29/efeffeg14/bffbffffffeffffeg10/bbffffffefafeag32/bbg46/",
  "bg179/7f7f3g13/bg13/7g13/bfffffffbg11/7f7fffbg21/3fffffffff7g25/b3fbb3ffffffbffbfb77ff",
  "7g25/bbfbbbfffffffffe67g18/bfffebg29/ebfbffb6feffe3ffbfbg30/efffeeffffafaffffag18/6fef",
  "eeg143/effffffbbbffbbffffbg18/effeffabfafaffffffffbbg25/bffffffffeg135/77ffffff7fffbff",
  "fffb7bg41/bfffbg35/bfbffff77g16/effeebeffffffbfffbffffbg36/bfbfffffffefffbffeg24/eeg11",
  "/7fff7ffffff7bbff3f3bbb37fbffbg10/7g14/bfbffffffffbbbbbbffffbg14/3g17/7ff77g17/effbg11",
  "/bffbffffffff7g23/3fffeffffeffeg17/7g11/effbg17/7g18/ag29/affefffffffbfffefefffffffffe",
  "f2g11/bg77/effffefffffffeffffeg22/7g31/eeeg21/bffbg16/eeg10/bfffafbag57/66feffbfffe33b",
  "ff7ff2ff6ffffff7fff7g19/7bff3ffbbffffbg28/37bfffeeffeeg19/bffffbbbbbbg11/bg30/bbbbbbfb",
  "ffbffffffbfffffffbg40/7f7ff7bfbbf7fffffeg18/efbaffaffffeffffffeffefeg30/6feffeg18/e6g2",
  "9/7g10/effffeffffff7b3bbbabbabag19/77g27/"]

/-- Packed bitset 6 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask6 : Nat := sunMask% [
  "ffffdffffffffbg34/dbg10/dfff9ffffffffbfffdg34/ddg12/d7fffff7g77/7g39/df3g35/bfffffbg11",
  "/7fffff7g34/d7fff5g17/dfffffdg11/bg29/bg23/bg53/bg49/7ff7ff3ff73fffff3g28/7g14/7ff77ff",
  "fffbg10/bg20/bfffbg10/bbf7fffff7ffb7fffff7fffffff3ff3g35/7g53/7fffff77g10/77g10/7g35/7",
  "g17/bg41/7g23/3g11/dfffff5g38/7g44/77g28/7fdg15/dfffff7g29/dffffffffbfffbg19/7fff7g13/",
  "3ff5g17/7g36/bg10/dg12/dg40/99g11/bg262/7ffbg14/bg11/7g29/7fffff9g14/3g16/dfff5g13/d7g",
  "27/9g12/dffffdg28/77g22/7g30/dg11/7f7fffbg31/7ff77ffff1fffff77g22/ddg312/dg47/dg28/bg4",
  "7/bg28/dg11/dbfffff7g23/bg11/bfffffbg17/bfffffffbg14/ddg17/9g12/dg24/3g15/bfffffbffff7",
  "g14/bfffbg13/bffbg14/3g17/7ff77g11/dfffffdfffffdg59/dg29/9g83/7g11/3g24/d7fff5g23/dg17",
  "/dg17/dg28/7g43/dg53/dfffffffff7g23/bg42/bg11/3fffffbffff7g12/bffffbfffff3g12/bg210/dg",
  "24/bg53/7ff5g38/bfffbg37/7ff5dg24/"]

/-- Packed bitset 7 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask7 : Nat := sunMask% [
  "g12/bbfffffbg13/99g13/dg11/dfff9fbbffbffbfffdg13/bff9fffffffbfffffffffddffffffdfffdfd7",
  "ffdff7ffffbfbfbfbfbfbfbfff9g15/dfffbfffffffffbg11/dg27/dfdg13/df5ff7dffffdb31ffff7fff7",
  "ff7ff7f7g18/bffffbffffff3ffdb33ffff77g17/7g15/d7fff5g17/dffdffdffbfffffbg11/dg15/bg11/",
  "bfbfffffffffbfbg45/dffffdffffffbffffbg43/7ff7ff3ff51bffff3g28/7ffffffff77ff7f7fff7ffff",
  "f3bbbbbbbfbfbbg10/7fffffffffbffbfffffffffbbfb33b3bf7ffb7g13/37g32/7ffff7fff7ff7fffff7g",
  "38/7f7fff7f77g20/7f7g33/7f5ffffffffbbfffff3fffffff5fff5g12/bfffbffffff5fffff7b7ffbff5f",
  "ff3g10/bff7g15/7f5g24/df7fff7fffffff7fdg33/77f7ffffd77ffff77g22/7fdffffdfffffff7ffd7f7",
  "7f7g28/ddfffffffffbbfbg14/bbfff7fdf7g13/37f5fffffffffbf7bff7f7g46/ddfffffffffdffdg14/3",
  "ff3ffffffff7g13/99ffffffffbffbg18/dg11/bffbg38/dfffffbffbg178/7f7fbg13/3g11/5f5fffffff",
  "ffdfffbfffffffbfffff7f7fffffdfffbg21/bfffffdfff5g25/b3bbb3ffffffbffbb9f7ff7fffffffdfdf",
  "fdbbfbbbffffffbbbbbbg10/77g22/7g30/5bffbfffffff7f7fbbbg31/7fff7fffd9ffffff7g22/ddg18/d",
  "ffffdffffffbbbbbbffbfbffffdddg14/dff9ffffffdfdfddbbbbbbfffd9dg13/bffbg11/dbg256/dg12/3",
  "f7g31/bfffffbffff9bfbfffbbbg19/75fdfffffffff9fdbff7fd7ffffffdg11/bffff9ffbffffffffbfff",
  "ffbg19/bfffffbffffbfbffffffffdffbg27/dffffdfffffff7fff7ffffffb3bfffb3bbb3fffffbbfffbbf",
  "fff7g14/bfbfbg16/bg14/3g17/7ff77ffffffdffffdfffff5ffbffdg20/7g20/bffbffffffff7fffff9g1",
  "4/7g14/9g17/7ffffffb7fff3fffffbbg29/bg16/7g11/3g24/d7fff5g20/dff5g17/dg17/dg10/ddg11/7",
  "ffff7fffffffffdg29/5g10/71g15/bffbffffddg10/9fffffffffdf1fffbf3b7g23/bg15/7g17/7ffffff",
  "ffbbfbfffff3ff7g10/7g12/bbfffbfffff7fbfff7g31/bg27/dffbffffbbbbbbg10/d9ffdfdg26/bbbbbf",
  "bff9ffffffbfffffffbffdg13/dfffddg24/bfbbffffffffbffffdg12/dfbbfdbg10/dfffffffbfffdg29/",
  "dg19/7g10/bbbbbbg13/7ff7fffffffffbbfbg12/b33bbbffffffff3ffbfffffff75f5dg24/"]

/-- Packed bitset 8 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask8 : Nat := sunMask% [
  "ffffffefefeebfffffffdfddffffffffd99g13/8fdff9ffffffcfdf988fcf88fffb88afefeag10/8ffffff",
  "fafcffcffefeaffffff5f5fdfd75fdffeffff161f8f3f2faf3fdf9fdg11/9bcfff3fffaf7bffbf9fffafff",
  "efffbag11/a4f8fffffffb28f8fff6fffffffff5f5ff5ffffff1b9fff777fe76f6ff6f79f1g15/9ffe63ff",
  "2eff3f5c131f15f36f1fab3f36ffffffff6ffeffffff2f8f0ff3ff37g12/efdfccffdffdba9f89ffbffbff",
  "9fdfffdfdg13/afffbaffff9abb9f9ffbff88babffafffffffeffeeffffffeeffccefffeag12/cfcfccfff",
  "fff0af9d9ffefe6g24/e7ff6f4fdd5c279f40f3ff51baaff2ffffffffef4g16/b7ffffffff77ff7e7efe7b",
  "afff322baa3afffbbffffff7fff7fffffffabaffbffffffefbabfa36a33f76fa7g13/2g16/e26b23ffffff",
  "77fff7e7ff76ffbff327beb3ffaaff37bb3g25/6fbb3a3faa33f7ef32ffeffefffffff6ef3ffffffff6ffb",
  "g19/dfdfdffeffff9abeefbfbfffbf9bdfdfdfffffffff9b8affbbfeefdfdeff9fcacffbffcffeeeefffff",
  "fffaefefffffffbbafeffaebefffffff5f7ffdffffff9bfff9177ff13ffff3f7fdfbffff5fffffff9ffff9",
  "b3ff7bffffff137f5ffffffffbff77g10/dfffffffb3ff59ff7ff3fffffff75fd7f74f4effffff9b9f8bg1",
  "2/dfdddffffffffb8afab3fa7effffff9f8e03f7ecf6g13/36f2effffffb78f0af36b22g12/cfff6cfffff",
  "f1f9ff1g12/5ffddfffffffcfcffc2ffffe6f3afe5f1f11ffffffef7ff6g10/afffffffafaf2aef6f22g12",
  "/d7dffddfdffcbb9dd9g12/d7dddg17/badfdddcbfafbafbedd8g13/3efbeg13/bffbbffffffff5fd7ffff",
  "dfffbff3ff1f97ffffb3ffbffbffff7g12/bffff7fff1f1bff9ff3ffff5bff3fbg11/9g11/3fff7ff3g10/",
  "dfcf4fee1fdffbffffffff2febffffff5f5f5g13/2ffffaff9fda5f4f4effefceffbf7bffffffff6f6efff",
  "fff2ffffaef6f7fffffff5ffff7g12/23bab3g12/57fd7fffffffdfdffd33fb3bffffff57df75ffffffeee",
  "eeeg18/2a8f68g13/7fffdfffffffefffc42bf896feffe37f999f7fddg21/b99f33afaaf3e988aaafaafff",
  "ffff6effcffffff66efccg18/dfdfddff9ff99b9b99ffffffffdddddfdddfffffff9fdbf9ffffffdfdddd9",
  "b9bb9fff99dg13/bffbffffffffbff99g12/dffffddffffc9fdff9bafafbaffbfaffddffdffdffffffff8b",
  "caffabfafaeffefc9fbbf9fbf9f9fbfffbfffffffefffcfffffffeeg135/575ffdff7fef1ffff0565fcf3f",
  "bff3ff9f99ff5fdg14/7ffaaffffff171fa0g19/edfccffffffbfff8af67fe6ffffff577ff5ff6f469ffff",
  "896ffb33fffb377fffbg19/3ff2f4f7f5c2f2f00f76f6cba2f22fffffff6ef0g13/e26f32fffffff75ff7f",
  "fffff3b9ff3933b937f7ff7bf9f9bf75f5fffffff9bfffbf3fbfbffffff9b9b9bfffb9g14/35g16/77b33f",
  "fffffdf5ff5f75ff4dabffcca5fffefaffaff9ffbd75g16/3fffbdb1fffd39ff5f36ff0ee2ff2fffffff64",
  "g10/afff8g17/7ffffffbefff28efcafaffebfffffffdfffdg13/a7fe2fdffd19fffe04fffffffefe22fff",
  "ffff7ff1fffffffb7fff9e6ff76ffffff5fdffdffffffffdff5cfdfcf6fefee7fdffdg14/cffcffff6f6ff",
  "fdd4fcf74ffffffefff66ffffffffdf4cffffff6fcf4cg14/dfddffcfde9edg15/bf9bf9fffddfffffffff",
  "cef8ffffffcf9cf88f8ac8ffefc9g13/eefcdffffffeecffcg19/76f67fbbffa233ff3ff2ff6ffffff777f",
  "7fffffffeffffaffffff6f7f7f3fbf3bf37ff7feg22/36afffeaffaag14/dfcfdefffcdfddddefeeefffdd",
  "dddfdddg25/dfceceffecceeeeeeefffffffecfcg17/efffffff7f5ff7ffffff5fdff40f1af1ff2af6fffb",
  "f9dg11/8f9af92ffffadffffcaf8afcfffbf9g14/4ffcffffff6fcffcg18/c7fffcffffffeabaabff7eeef",
  "ffffff75d7fffffffcb9bfaffffff4b183b633aaaf77d5dff3e2afffffff65f5cg24/"]

/-- Packed bitset 9 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask9 : Nat := sunMask% [
  "ffffffefefeebfffffffdfddffffffbfd99g13/8fdff9ffffffcfdf988fcf88fffb88afefeag10/8ffffff",
  "fafcffcffefeaffffff575fdfd75fdffeffff121f8f3f2faf3fdf9fdg11/9bcfff3fffaf7bffbf9fffafff",
  "efffbag11/24f8fffffffb28f8fff6fffffffff5f5ff5ffffff1b9fff777fe76f6ff6f79f1g15/9ffe23ff",
  "2eff3f5c131f15f36f1fab3f36ffffffff6ffeffffff2f8f0ff3ff37g12/efdfccffdffdba9f89ffbffbff",
  "9fdfffdfdg13/afffbafbff9abb9f9ffbff88babffafffffffeffeeffffffeeffccefffeag12/cfcfccfff",
  "fff02f9d9ffefe6g24/e7ff6f4fdd5c239f40f3ff51baaff2ffffffffef4g16/b7fffffff777ff7e76f673",
  "afff322baa3afffbbffffff7fff7fffffffabaffbffffffefbabf236a33f76fa7g13/2g16/e26b23ffffff",
  "77fff7e7ff76ffbff327beb3ffaaff37bb3g25/6fbb3a3faa33f7ef32ffeffefffffff6ef3ffffffff6ff3",
  "g19/dfdfdffeffff9abeefbfbfffbf9bdfdfdfffffffff9b8affbbfeefdfdeff9fcacffbffcffeeeefffff",
  "fffaefefffffffbbafeffaebefffffff577ff5ffffff9bfff9177ff13ffff3f7fdfbffff5fffffff9ffff9",
  "33ff7bffffff137f5ffffffffb7f77g10/dfffffff33ff59ff7ff3fffffff75fd7f74f4effffff9b9f8bg1",
  "2/dfdddffffffffb8afab3fa7effffff9f8e03f76cf6g13/36f2effffffb38f0af36b22g12/cfff6cfffff",
  "f1f9ff1g12/5f7d5fffffffcfcffc2ffffe6f3afe1f1f11ffffffef7ff6g10/2fffffff2faf2aef6f22g12",
  "/d7dffddfdffcbb9dd9g12/d7dddg17/badfdddcbfafbafbedd8g13/3efbeg13/bffbbffffffff5fd7ffff",
  "dfffbff3ff1f97ffffb3ffbffbffff7g12/bffff7fff1f1bff9ff3ff7f5bff3f3g11/9g11/3fff7ff3g10/",
  "dfcf4f6e1fdffbffffffff2febffffff5f5f5g13/2ffffaff9fda5f4f4effefceff3f7bffffffff6f6efff",
  "fff2ffffaef6f7fffffff5ffff7g12/23bab3g12/57fd7fffffffdfdffd33fb3bffffff57df75ffffffeee",
  "eeeg18/228f68g13/7fffdfffffffefffc02bf896feffe37f999f7fddg21/b99f33afaaf3e988aaafaafff",
  "ffff6effcffffff66efccg18/dfdfddff9ff99b9b99ffffffffdddddfdddfffffff9fdbf9ffffffdfdddd9",
  "b9bb9fff99dg13/bffbffffffffbff99g12/dffffddffffc9fdff9bafafbaffbfaffddffdffdffffffff8b",
  "caffabfafaeffefc9fbbf9fbf9f9fbfffbfffffffafffcfffffffeeg135/575ff5ff7fef1ffff0565fcf3f",
  "3ff3bf9f99ff5fdg14/7ffaaffffff171fa0g19/edfccffffff3fff8af67fe6ffffff577ff5f76f469bfff",
  "092ffb33fffb377fffbg19/3ff2f4f7f5c2f2f00f76f64ba2f22fffffff6ef0g13/e26f32fffffff75ff7f",
  "fffff3b9ff3933b937f7ff7bf9f9bf75f5fffffff9bfffbb3fbfbffffff9b9b9bfbfb9g14/35g16/77b33f",
  "fffffdf5ff5f75ff4dabffcc25fffefaffaff9ffbd75g16/3fffbdb1fffd31ff5f36ff0ee2ff2fffffff64",
  "g10/2fff8g17/7ffffffbefff28efcafaffebfffffffdfffdg13/a7fe2fdffd19f7fe04fffffffefe22fff",
  "ffff7ff1fffffffb7fff9e6ff76ffffff5fdffdffffffffdff5cfdfcf6fefe67fdffdg14/cffcffff6f6ff",
  "f5d4fcf74ffffffefff66ffffffffdf4cffffff6fcf4cg14/dfddffcfde9edg15/bf9bf9fffddfffffffff",
  "cef8ffffffcf9cf88f8ac8ffefc9g13/eefcdffffffeecffcg19/76f67fbbff2233ff3ff2ff6ffffff777f",
  "7fffffffabfffaffffff6f7f7f3bbf33f37ff7feff7g19/36afffeaffaag14/dfcfdefffcdfddddefeeeff",
  "fdddddfdddg25/dfceceffecceeeeeeefffffffecfcg17/efffffff7f5ff7ffffff5fdff40f1af1ff2af6f",
  "ffbf95g11/8f9af92ffffadffffcaf8afcfffbf9g14/4ffcffffff6fcffcg18/c7fffcffffffeabaabff7e",
  "eefffffff75d7fffffffcb9bfaffffff4b183b633aaaf77d5dff3e2afffffff65f5cg24/"]

/-- Packed bitset 10 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask10 : Nat := sunMask% [
  "ffffffefefeebg20/bg14/eg11/efffbfafffaeffffbfafefeeg10/bg18/effffff7f7ffff77ffffeffff3",
  "73fbfff2fbf3g18/befffbfffef7bg16/bg12/bffbffffffff7afefff6fffffffff7f7ff7ffffff3bbfff7",
  "77ff76f6ffff7g18/bffeeffffeff3fffbbbffffb6g17/7g11/bffff7fff7g17/efffffffbbfffffbffbg2",
  "4/effffefffffbg14/bffag18/effffeg22/eeffffff3bfffbffffe6g28/ef7fff7fffffeafbff7fbffff2",
  "g37/77ff7e7efeg13/afffbbffffff7fff7fffffffebaffbffffffeffeffabfabbffffbg14/3g16/e66f67",
  "ffffff77fff7e7fff6ffbff33fbff3ffaeg32/6fbf3bffbebbffefffffeffefffffff7g41/efffffbbffff",
  "fbg22/bfbfffbfeeffffeffffffeffbffefffeeeffffffffbg12/afeffeeg27/777ff7fffffff7g50/77g1",
  "9/7ff7g15/7ff7f77f7fffffffbbbffbg25/bbbfbg12/bfffbbg19/37g11/bffbg30/7ffff3g44/bfbbg11",
  "/7g10/bfffffffffbffbg19/7fffffffffeg19/7g33/eg176/7fff3ffffbffffffff2ffbffffffff7f7g18",
  "/afffffbfffffeffefffffbffbg18/2ffffaef6f7g25/b3fbb3g12/77ff7g13/bbfbbbg21/eeg19/bbff6b",
  "g29/e7fbffb6feffe3ffbfbg26/bbbfbfbfaaffffafaffffag18/6fefeeg143/effffffbbfffbbffffbg18",
  "/efffffbbfffbffffffbfbffbg32/eg135/77ffffff7fff3ffffbf77g38/bffffffbfffbg31/bffffbf77g",
  "17/efeeg12/bfffbbfffffbg32/bffaffefefbfag13/bg13/eeeffefffffff77ff7ffffff7bbff3f33bb37",
  "f7ff7bffffbff7f7g14/bfbffffffffbbbbbbffffbg14/37g16/77f77g13/77ff6fabffefb7fffefaffaff",
  "fffff7g23/b3ffffbffffff6g16/77g10/bfffag17/7ffffffbefff2ffffbfaffebg25/affeafffff3bfff",
  "eaefffffffffe22g36/7g23/7fffff7g19/effeffffef6fffffeffffeg10/7g21/ef6eg23/eg18/bffbg16",
  "/eefaffffffffbefbbfbaefffffeg25/efeffeg19/76feffbbffef7fff7fffff6g10/7g12/effffffff7f7",
  "fffbffffb7g28/7bffffeffeg17/eg15/efeg40/eefffeeefefeeeeg48/7ffff63f3bf3fffff6fffffbg12",
  "/efbaffaffffaffffffeffefeg30/6feffeg18/e7fffeg14/7efefffffff77fffffffffeffffeffffff7b3",
  "bbbebbabaffffffff3efafffffff77g27/"]

/-- Packed bitset 11 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask11 : Nat := sunMask% [
  "ffffffeffffeg36/eg29/eg41/7g59/7g42/7g47/7g21/eeffffeg18/effffeg25/7g16/effffeg42/efff",
  "feg19/efffeg18/effffeg18/effffeg42/efffff7g18/efffeg42/eg29/7g11/eg42/7g16/e6fff7fffff",
  "f77ffffe7fff6fffff7g42/7g22/eg19/6g29/eg43/eg21/efeg27/eg39/7g73/7g21/7f7g83/7g141/7g1",
  "3/7fffffffffeg19/7g87/7g11/7g11/7g102/7g46/eg42/6ffffeeg11/7ffff7g30/77g41/efeg20/7eg1",
  "7/7g15/eg12/77fffff7g40/effffefffffff7g10/67fffeg143/eg91/eg136/77g129/eg101/eg133/7ff",
  "f6feg23/7g40/eeg11/7g11/efffeg17/7g11/6g36/eg24/efefeg24/e7fff6ffffff7g29/7g22/eg24/ef",
  "fffeg18/6ffffeg23/eg39/efeg48/eefffeg19/7fff7fffffeg11/7g23/eg49/6fffffeg23/efffeg57/e",
  "ffeefefeg36/7ffff7ffffff7ffff6g11/7g18/efffffeffffeg42/6ffffeg18/e7fffeg25/7g10/effffe",
  "ffffff7g20/efefffffff7g28/"]

/-- Packed bitset 12 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask12 : Nat := sunMask% [
  "g12/bg20/99g13/dfdff9ffffffdfff9fbfffbbfffbf9bffffbg10/9fffffffbg17/dfffdfdfdfdfffffff",
  "b7bfbfbfbfffffff9g13/dfdfffbfffffffffbg29/bfffffffffdfdg13/dfdff7ffffffbbdffff7fff7fff",
  "ff7f7g18/9ffffbffffffbffdb3bff7f3ffffbbg29/7fff7g14/dffdffdffdffbfbfffbg11/dg15/bfffbf",
  "ffffbfbfbfbfffffffbfbg45/dffffdffffffbffbfbfffff7g30/dfff5df7ff73f3ff51bbfffbg28/7ffff",
  "ffff77ff7ffffffbffff3bbbbbbbfffbbg10/7g22/bbfb37b3bf7ffb7g13/3g17/77f77g11/7ffff77ffbf",
  "f3ffbfbbg38/bb3bbfbb33ffff3bg16/7g33/dfdffffffffbbfffffbffffffbdfffdg11/bbfffbffffffdf",
  "fffffbfffbffdg14/bg11/bbg32/df77ff7fffff7g18/dffffdg13/77f7g35/7dg13/77fd7ff7g30/ddfff",
  "ffffffbbfbfbfbg10/bffbf7fff7g13/37g11/bffbf77g15/dfff7dg27/ddfffffffffdffdg14/3f73g22/",
  "bfffffffffbf7bff7f77g12/dfdfffffdfffbg19/dg21/dfdfffbg181/5fffbg13/3fffffffffdf5f5g13/",
  "bfffffff9fdfff7f7fffffdfffbg21/bfffffffff7g25/b3bbb3g12/d7g10/dfdffdbbfbbbfffffff7fff7",
  "g35/dg29/dfbffbbffffffb7fff9g30/b7ffbbffff9bg28/ddg18/dffffdff9ffdbbbbbbfffffffffdddg1",
  "4/dff9ffffffdfdfddbbbbbbfffb9dg13/bffbffffffffbffdbg253/75g14/3f77g47/bfbbg20/dfdg11/d",
  "ff77ff7ffffffdg11/bfffffbfffbfffffbg26/bffbfffffdfbfffbfffffffbg15/9g147/5ff5fffff5ffb",
  "ffdff7g15/d7dg20/bff1ffff7fff7f77ff1g13/77g14/9g17/7ffffffbffff3ffffbfbfffbfffffffdfff",
  "dg13/bfffbg11/37g10/bbg25/7ff77g20/dff5g17/dg14/dffdg10/ddffff7g21/df5dg10/7g21/dg21/b",
  "ffbfffffdg10/dfffffffffdf9fffbfbbg34/dg23/7ffffbbffbb33ff3ff3ff7fffffff7ff7g21/7f7ffff",
  "f7bf37ff7g24/bfbg23/dfdg23/ddffdfdg35/dg17/dg42/7bf3bf7fffff7fffffddg11/df9ffdbfffffdf",
  "fffdfffffffffbfdg26/dffdg38/7g10/77f7fffffffffbbfbffffffff5f7ff33bbbffffffffbfbbffffff",
  "f75f5dg24/"]

/-- Packed bitset 13 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask13 : Nat := sunMask% [
  "g23/dfffffffffdg26/dffffdg11/ceffffeg36/5fffffdg11/7g17/dg17/7fffff7g59/5ffff5ffffff7f",
  "ffff77fff7fffff7f7g21/e77fffefffffdf7g10/effffeg18/6ffffff7fff7g12/effffcg42/effffeg17",
  "/cfffffeg18/effffeeg17/cg11/4efdg32/efffff5ffdfff7g11/eg46/eg11/76fef7g12/7g30/7feg21/",
  "7g16/e7fff7ffffff7ffff7effff6fffff7fffeg38/7ffffffffefffffffefffffeg49/efffffefeg29/ef",
  "ffffeg11/efffffffffefeg27/eg10/dg11/dffffd57fff5fffff7g37/7g39/dfffff7g11/7g12/dg17/df",
  "fdg11/efefffefefffffffffefffffefeg13/7g15/ef7fff6g17/effffff7g17/7g17/6ffffeg18/effffe",
  "g24/effff6g27/dg224/dfffff5g46/eg42/6ffffeeg30/7fff7g12/57g16/77g11/7g10/eefefeg18/6ff",
  "ffcg25/efffccefffdffffff77fffdg27/dfff7fffffffffceefffefffffff7g10/7ffffdg132/dffffddf",
  "fffcdffffdfeg16/dg40/dg17/eg145/7g15/7f7fffffffff7g37/7g41/7fff7ffffff57g17/eg10/77g23",
  "/7ffffdg18/eg11/7g17/6g135/7fffff6ffffffdg17/d7g29/7fffffffffeeg12/7g15/eg17/7g11/6cef",
  "cg14/dg17/effeg11/efffffffffefefeg24/effff6ffffff5ffffdg11/5cg11/7ffffdg17/eg11/dg12/e",
  "ffffeg11/cffffff6ffffeg23/eg23/dfffdg11/efefffffffffdfdfffeg32/eefffcg23/7fffffe67fff7",
  "fffff7g30/7g18/eg22/7efffffeg23/efffcg15/dfddg32/efffffefeeefefeg36/7ffff7ffffff7ffff6",
  "4ffff5g11/ddg17/6ffffefffffffffefffffffdg17/cffffff6ffffcg18/dffffdg25/7fdg20/7ffffff7",
  "feg11/efefffffff7fffcg24/"]

/-- Packed bitset 14 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask14 : Nat := sunMask% [
  "44fdf4c7f7f4ffffff64f7f4cff5f6ccfdfc44f5f6cff5f44cfdfc46fff65ff5f545f5fcccfdfcc4f5f7ff",
  "ffff45f5ffcffffcffffff66f7f645f5ff44f6f6c7f6f45cf5f445f4f4cff4fe44f6fd44f5fec4f4f444fc",
  "fc6ff4f777f7f7ffffffccfcfcc4f5f6ffffff45f4f46ffff644fff466f6f645f6fcc4fffcfffffffefffe",
  "c4fffcfffffec4fffce4fffec4fffdc4fffcc6fffef5fffdd5fffdccffffc4fffeffffffc5fffccfffffcc",
  "fffcf7fffff7fffcg13/cfcfdfcfcfefffdfeffffffecfcfefffffffdfdffeefefefdfdfdeefcfcecfcfce",
  "cfcfeffffffeffcfceffffcecfffceefefeeffcfc4ff4f6effef65ff4f64ff4f6ffffffcff4fe4ffff6cff",
  "4f64ffcfe4ff4ff5ff5fffff4fedffffffff6f6g17/64ffff6fff6ff7ff6f6ccfffcc7f6fedcfcfc54f4f4",
  "g12/44f5f6ffffff4cfcfcffffffddfdfde6f6feccfcfcg12/45f4f45ffff444ffff66f6f655f4f444f4f4",
  "e7fef45cf4f46ff6f6cff4f655f5fd45f5f6c4f4ff44fcfcf6fff655f5ff5df5fdccfcfcc5f4f6ffffff4f",
  "fff45ffff4f4ffff6ff6f647f4f4fcfcfcfffffdfcfcfcfcfcfcfffcfefdfcfefefcfefcfefdfefffcfefc",
  "fefdfdfdfcfcfefcfcfcfcfcfefffffffdfefcfffffffcfffefefefefdfcfccdfdfec7f7f4ddf5f445f7f4",
  "cff5f64ff5fc45f5f6c5f5f455fdfcffffff77f7f745f5fcffffffc5f5f6g12/dffffcc5ffff67fff645f5",
  "f4cff4f4f7f7fdffffffc4fffccff4f6ffffffc4f4f6c4f4f4d4fcfccef4f6d5fffdc4f4fdccfcfcc6fcf6",
  "ffffffe7f6ffcffffdc4fff4e6f6f6e7f7f6ffffffc7fff45cf4f44cfff4cff4f6fff4fc55f5f7c4f4ff55",
  "fffd46f5f655f5f544f4fcccfcffccf4feffffffe7f7f6fffff4c4fff466f6f655f5fdg13/cfefefcfcfef",
  "ffcfefcfcfefcfcfefcfcfefdfdfffefefefdfdfffffefefefcfefcfcg11/cfefffffeg13/dfcfe5ff4f4d",
  "ff7f57ff6f65ff5f4dff4f65ffcfcdff4f6dff4f45ffcfc5ff4f65ff5f55ffcfcdffcfcdffcfeffffff5ff",
  "4ffdffff4g12/5ff5f46ff5f6cff6f65ffcf6ffffffcff4f7cffcfe4ff4f6cffcf66ffcfefff4f65ff5f74",
  "ff4feffffffcff4f6ffffff4ff4f6fffff64ffff66ff6f64ff4f64ff4f6cffefffff4f467f6f6cff4f664f",
  "cff44f4f6ccf4ff44fcfc57f5f7ffffff54f4fcffffffccfcfeffffff6ff6f65ffff444fff466f6f645f4f",
  "445f4fcc7f6fcfdf4fccdfefccff4fe45f4fef7f6feg12/47f4ff55f5ff77f6feeffcfce5f4feffffff45f",
  "5fccffffd45fffc77f7ff77f6fed5fdf5c7fef4dcfcf4c4fcf4cffcffc4fefcd4fcf6ccfcfcc4fcfcc6fef",
  "6d5fdf5ffffffeffcfcc4fcffffffffc5fcf4cffff5f4fff4f6fef6c5fdf454fff4cffff4defff454fff6c",
  "ffff644fffc44fff6cffff464ffff57fff7ffffffd5fffdccfffcc4fffefffffffdfff44ffff4c4fff4fff",
  "fff47fff46ffefee7f6fe7ff6f767f6f6eff6fe6ff6fe77f7ffe7f6f6f7fefe67f6f6ffffff67ffffeffef",
  "ee7f7f6ffffff67f6f66ffffe67fff667f6f667f6f655f5fdf7fff5dffdfd75f5f5fff7f755fdfd55f5f7f",
  "5f5f5g12/77f7f755f5fdddfdfdd5f5f7ffffff5df5f55ffff555fffdffffff5df5f5c5fffcc7f6fcfdf5f",
  "df7f6fefff7ffc7f4fdc5f4fec5f4fce5fcffc7f4fed5f5fdf5f4fccdfefcc5f5feffffffc5f4fccffffcc",
  "5fffce7f6fec7f4ff44fff4fffefc5cf6f566f6f6cffef6c4f4fc6cf4f6defcfc5cfcfcffffff55fff555f",
  "dfdccfefcc4f4f6g12/dffffc44fff666f6f645f4f444fff6c7fff65cffff4cfff6dffff6c4fffe44fff6f",
  "4fff6f7ffff46fff755fff746fffeccfffec4fffeffffffc5fff6cffffe44fff66ffff6cdfffe45f4f4fff",
  "fff5ff4f4ccfcffcff4f644f4fc44f4f6fffffff4fcfd46fff6d5f5f54df4fdcefffcc6f4f6ffffff47f4f",
  "fffffff54fff467f6f645f6f44cf4f4fffffffcf4f444f4f5eff4f646f4fcf6fef6d5f5f5f4fcfc46f4fef",
  "5f5f544f4fcffffffe4f4f6ffffff45fff4cffff444fff477f7f745f6ff44fffcc7fefe5dfdff4cfcfccff",
  "ffe44fcfcecfcfeeefeff4cfcfcffffff55fdfd44fffccffcfdg12/45fcfc4ffffc44fffcffffffcdfcfc6",
  "7fff6e7fef67ef6fe66f6f6eff6f666fefef7f7f7e6fef666fffe66f6f677f7f777f7fffefefee6f6f6fff",
  "ffffffefe6ffff666fffffefeff67f7fec4f4fcc7f6fefcf6fcfffffffff4fec4f4fcc4fcfec4f6fcfffff",
  "fd7f5ffd5f5fdc4f4fdeefefec4f4feffffffc5f4fcdffffdc4ffffeef6fec5f4fc6ff4f4cff6f47ff4f44",
  "ff4f4cffff6fff4fc4ff4f6cff4ff4ffcff4ffff6ffffff4ff4fcdffdfdcffff6ffffff4ffcf44ffff44ff",
  "ff47ff7f74ff4g14/5ffcfc44f4fccff4fe44fffc64f4ffd5fdfd45fcfc46f4ff55f5ff44f4fcddfdfdcff",
  "4feffffffc5f4fc4ffffc46fffcfefefeffffff"]

/-- Packed bitset 15 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask15 : Nat := sunMask% [
  "44f5f4c7f7f4ffffff44f5f4cff5f6ccfdfc44f5f6cff5f444fdfc46fff65ff5f545f5fcccfdfcc4f5f7ff",
  "ffff45f5ffcffffcffffff66f7f645f5ff44f4f6c7f6f45cf5f445f4f4cff4f644f6fd44f5f6c4f4f444fc",
  "fc4ff4f777f7f7ffffffccfcfcc4f5f6ffffff45f4f46ffff644fff466f6f645f6f4c4fffcfffffffefffe",
  "c4fffcfffffec4fffcc4fffec4fffdc4fffcc6fffef5fffdd5fffdccffffc4fffeffffffc5fffccfffffc4",
  "fffcf7fffff5fffcg13/cfcfdfcfcfefffdfeffffffecfcfefffffffdfdffeefefefdfdfdecfcfcecfcfce",
  "cfcfeffffffedfcfceffffcecfffceefefeedfcfc4ff4f6cff6f65ff4f64ff4f6ffffff4ff4fe4ffff6cff",
  "4f64ffcfe4ff4ff5ff5f7fff4fedffffffff6f6g17/64ffff6fff6ff7ff6f6ccfffcc7f6f6dcfcfc54f4f4",
  "g12/44f5f6ffffff44fcfcffffffddfdfd66f6feccfcfcg12/45f4f45ffff444ffff66f6f655f4f444f4f4",
  "c7f6f45cf4f46ff6f6cff4f655f5fd45f5f6c4f4ff44fcfcf6fff655f5ff55f5fdccfcfcc5f4f6ffffff4f",
  "fff45ffff4f4ffff6ff6f645f4f4fcfcfcfffffdfcfcfcfcfcfcfffcfefdfcfefcfcfefcfefdfcfffcfefc",
  "fefdfdfdfcfcfefcfcfcfcfcfefffffffdfefcfffffffcfffefefefefdfcfccdfdfec7f7f45df5f445f7f4",
  "cff5f645f5fc45f5f6c5f5f455fdfcffffff77f7f745f5fcffffffc5f5f6g12/dffffc45ffff67f7f645f5",
  "f4cff4f4f7f7f5ffffffc4fff4cff4f6ffffffc4f4f6c4f4f4d4fcfcc6f4f6d5fff5c4f4fdccfcfcc4f4f6",
  "ffffffe7f6ffcffff5c4fff4e6f6f6e7f7f6ffffffc7fff45cf4f444fff4cff4f6fff4fc55f5f7c4f4ff55",
  "fffd46f5f655f5f544f4fcccfcffc4f4f6ffffff67f7f6fffff444fff466f6f655f5f5g13/cfcfefcfcfef",
  "ffcfefcfcfefcfcfefcfcfefdfdfffefefefdfdfffffefefcfcfefcfcg11/cfefffffeg13/dfcfe5ff4f4d",
  "ff7f57ff6f65ff5f4dff4f65ff4fc5ff4f6dff4f45ffcfc5ff4f65ff5f55ff4fcdffcfcdffcfeffffff5ff",
  "4ff5ffff4g12/5ff5f44ff5f6cff6f65ff4f6ffffffcff4f7cffcfe4ff4f6cff4f64ffcfefff4f65ff5f74",
  "ff4feffffffcff4f6ffffff4ff4f6fffff64ffff66ff6f64ff4f64ff4f6cffefffff4f467f6f6cff4f644f",
  "4ff44f4f6c4f4ff44fcfc57f5f7ffffff54f4fcffffffccfcfeffffff6ff6f65ffff444fff466f6f645f4f",
  "445f4fcc7f6fcfdf4fccdfefccff4fe45f4fef7f6feg12/47f4ff55f5ff77f6fecffcfcc5f4feffffff45f",
  "5fccffffd45fffc77f7ff77f6fed5fdf5c7fef4dcfcf4c4fcf4cffcffc4fefcd4fcf6ccfcfcc4fcfcc6fef",
  "6d5fdf5ffffffcffcfcc4fcffffffffc5fcf4cffff5f4fff4f6fef6c5fdf454fff4cffff45cfff454fff6c",
  "ffff644fffc44fff6cffff444ffff57fff7ffffff55fffdccfffcc4fff6fffffff5fff44ffff444fff4fff",
  "fff45fff467f6f6e7f6f67ff6f767f6f6eff6f66ff6fe77f7f7e7f6f6f7fefe67f6f6ffffff67ffffeffef",
  "ee7f7f6ffffff67f6f66ffff667fff667f6f667f6f655f5f5f7f7f5ddfdfd55f5f5dff7f755f5fd55f5f7d",
  "5f5f5g12/77f7f755f5fdddfdfdd5f5f7ffffff55f5f55ffff555fff5ffffff55f5f5c5fffcc7f6fcfdf5f",
  "df7f6fefff7ffc5f4fdc5f4fec5f4fcc5fcffc7f4fed5f5fdf5f4fccdfefcc5f5feffffffc5f4fccffffcc",
  "5fffce7f6fec5f4ff44fff4fffefc5cf4f566f6f6cff6f644f4fc44f4f6dcfcfc54fcfcffffff55fff555f",
  "5fdccfefcc4f4f6g12/dffffc44fff666f6f645f4f444fff6c7fff65cffff44fff6dffff644fffe44fff6f",
  "4fff6f5ffff46fff755fff744fffeccfffec4fff6ffffff45fff6cffffe44fff66ffff6cdfffe45f4f4fff",
  "fff5df4f4ccfcffcff4f644f4fc44f4f6fffffff4fcfd46fff655f5f545f4fdccfffcc4f4f6ffffff45f4f",
  "fffffff54fff467f6f645f6f444f4f4fffffffcf4f444f4f5cff4f644f4fcf6f6f6d5f5f5f4fcfc46f4f6f",
  "5f5f544f4fcffffffc4f4f6ffffff45fff44ffff444fff477f7f745f6ff44fffcc7fefe5dfdff44fcfccff",
  "ffe44fcfcccfcfee6feff44fcfcffffff55fdfd44fffccffcfdg12/45fcfc4ffffc44fffcffffff45fcfc6",
  "7fff6e7f6f67ef6f666f6f6eff6f666f6fef7f7f7e6f6f666fffe66f6f677f7f777f7fffefefee6f6f6fff",
  "ffffffefe6ffff666fffffefeff67f7f6c4f4fcc7f6fedcf4fcfffffffff4fec4f4fcc4f4fec4f6fcfffff",
  "fd7f5ffd5f5fdc4f4fdeefefec4f4feffffffc5f4fcdffffdc4ffffe6f6fec5f4fc4ff4f4cff6f45ff4f44",
  "ff4f4cffff6fff4fc4ff4f6cff4ff4ffcff4ffff6ffffff4ff4fcdffdfdcffff6ffffff4ff4f44ffff44ff",
  "ff47ff7f74ff4g14/5ff4fc44f4fccff4fe44fffc44f4ffd5f5fd45fcfc46f4ff55f5ff44f4fcddfdfdcff",
  "4feffffff45f4fc4ffffc44fffcfefefeffffff"]

/-- Packed bitset 16 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask16 : Nat := sunMask% [
  "ffffffeffff6g11/4ffffffcffdff4ffdffeffff7g12/dffff5fffdffcffffccffdffffffff5fffffeffff",
  "eg12/cfffffddg11/dfffefffffedffffffdfffdddffffddg29/dfffcddg23/dfffcfffffeddfffcd5fffd",
  "g12/e7fffeffffffc5ffffe5ffffc5fffffffffef7fffefffffff5ffffcdffffcdfffefffffff7fffeffff",
  "ffeffffcf7fffff7fffeg13/dfffffcfffeg48/edfffcecfffeg11/cffffffecfffceffffeeffffdffffff",
  "effff65ffff74ffdfeffffffcffdfecg10/7ffffff7fffff5ffdfffffdffdg10/eg17/6fffff6g11/6ddff",
  "ffdffeffdcfffcf6fef6g12/56fdg13/effffffdffdfdf7feffddfffcg12/55fffc7ffff6ffffff76fff6d",
  "5fff5f7ffffe7fef67ffff76ffeffffffff77fffff7ffffe6fefffffefefffff777g10/effffeeffffefff",
  "fff7g10/6f6g10/effff6g11/dfefffefcfefcfffffffdfefefffffffefeg11/efefffffffffefffdfefcf",
  "cfeg25/efefffefdfffdddfdffffffffdffffd55fff5dffff7ffffff5ffdffd5fdf7g12/77fff7f7g35/5f",
  "fff7ffff7d5fff5dffff7f7g10/ddfffeg12/d5fdffc5fcf7fffefefffef6d5fffffffcffcdfefecffcfef",
  "ffffff7ffffefffffe5fff6e7fff6e7fff6fffffff7fff4ffffff5cfff4g12/55fdffc4fcffffffff7ffff",
  "6d5fdf5fdfdffffffffccfcfefffffff7fffffffff6f7fff76efff6d5fffdg13/efffefffdfffffdfffeff",
  "fefefcfffffdg11/efefffffffffefffffefeg17/eg23/efffff5fffff5fffff7fffff5fffff7fffffdg23",
  "/7fffff5g11/dg23/7g17/dfffdf7cffef65g11/dffdf7ffffff6ffcffcg14/ef65ffdf7g12/cffdfeg11/",
  "efffff66ffff66ffffecfffffdffff7g11/477fff7fffffff4ffff44ffffecg10/77fff7fffffff5g10/cc",
  "fffeg12/7ffff664fff4ffffffc5fff4fdfdfdfffffffdffffcdfffcdffdffcdfffeg27/dffffffffeffff",
  "cedfdfeffffffddfffcefffffedfffcg11/eddfdfddffffdfdfffcdffffcffffffdcfefcddfcffdcfcffff",
  "fefefffefeddfdfdfffffffffefcdcfcg13/efffffffcfffcg13/dfff5effff4fffffdfefff6fffff7ecff",
  "fffdffffeffff7g11/7g12/edfffdfdg11/dfffcfffff7fcfff5g11/5ffffffeffefe7ffff76ffef6g18/e",
  "ffef7ffffff7ffff6g12/effefeeffffeffffff7fffffeffffeffffff6ffff6effff6f7fffff7ffffdffff",
  "df5fffffffff7ddfffd55fffffdfff7g19/5g22/ddfffdfffffff5fffdg11/7d5fffffffffefdfffff7fff",
  "effffffc7ffffe5ffffc5g11/7ffffd5g15/ecdg10/d5ffffeg12/7fffec7g125/dfff7c7fff6ffffff5cf",
  "ff6dffffffcfffe44fffff4fff7ffffff77fff755fff7f7ffffeffffeccg10/d5ffffeffffef4fff6fffff",
  "fcdfffeddfdf5ffffffdffff4ccfcffdfffffc4fcfeccfcg20/d5fdf5fdffffcffffccefcfeg19/5fff5e7",
  "fff6c5fff4dffdfdg11/7cffcf5fffdff4ffcfcffffffdffff7fffefffffefefffdf5fffcffffffffeffcf",
  "effffff5ffffceffff6fffff47ffff7dg16/eg18/ecfffcecfcffeefefffffefefffffffffdfdffffffeff",
  "ffdg13/dfffceffffeecfffcffffffedfffdffffffe7fff6fefffe66fff6fffff766fffeffffffe7fff7g1",
  "2/77fff7f7g10/eeg16/efffff66fffffeg16/cffefffcfffcfffffffffdfffefcfcccfcfffcg16/ddfdfd",
  "fffcffeffefeeefefefffffffdg16/effffeg11/7cffefd7ffff44ffff4fffff7fffefc4ffeg11/eff7fff",
  "f6fffffffffefffffffdcg11/5ffffc6ffff6fffff4ffffffdg17/dffffdffffffdffdff6efffff4fcffd5",
  "fdffffffff7ffeff55fdfff5fcg11/efeffffffd5fffc6ffffe6ffffcg12/"]

/-- Packed bitset 17 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask17 : Nat := sunMask% [
  "g23/dffffffdffdffffffffeg17/dffffdffffffcffffceg41/ddg11/dg10/dffffffdg71/dg10/dfffffd",
  "ffffdg36/eg10/efffffeg12/cfffffeffffeg11/effffffeg89/effffceffffeg11/cffffffeffffdeg17",
  "/eg11/4ffdffffffffdffdg13/7g12/5ffdfffffdffdg66/6fef7g13/7g29/7feg21/7g17/7fff7f7fff7g",
  "11/7fffff7g12/7g102/efffffcfefffffffffdg13/eg11/eg11/efffdfffffefeg27/efffffdffffddg10",
  "/dffffd55fff5dffff7g17/7g19/7g35/dfffffffff7d5fff7fffff7g12/ddg22/effef7fffefefffefedf",
  "fffffffeffcdfefeeffefefffffff7g10/edffffe7fff6f7fff7g18/7g17/7g17/7g78/efffefffdfffffd",
  "g29/efefffffffffeg25/eg149/7ffffff5g16/7g12/eg14/ef6fffff7g29/effffff7fffffefffffdg24/",
  "7fff7g12/77ffffeg11/77fff7fffffff5g10/eefffeg18/6ffffdffffffd5fff7fffffdfffffffdg10/df",
  "fdffddg31/dg13/ceffffefffffffdg11/dfffdg137/5effff4fffffdfefff7fffff7g12/effff7g11/7g1",
  "3/dfffdg13/dfffcg11/dg11/7g139/7fffffffff7g37/7g51/7d5fffffffffefdg17/7g10/eg12/7ffffd",
  "dg15/eg13/5g17/7fffed7g129/7fffff6ffffff5dg11/dffff77g16/77fff7ddfffff7ffffefffffeg12/",
  "5g22/ddfffffffff7g11/6cefcffdg54/efefeg23/deffff6f7fff7dffffdg12/cffff5ffffff5ffffdg29",
  "/5g12/effffeg11/cg11/dffffffdg16/eg19/dfffdffffffeffffffffefefffffffffdfdffffffeffffdg",
  "24/ecfffdfffffffdg15/6fffffe67fff7fffff7g12/effff7g12/7ffffff7g34/7g30/cfffcfffffffffd",
  "fffffdfdg33/cffeffefeg13/dg33/7cfffff7ffff64ffff5g11/d7g17/7ffff6fffffffffefffffffdg17",
  "/cg11/dffffffdg42/7g22/7ffffff7feg11/efefffffff7fffeg24/"]

/-- Packed bitset 18 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask18 : Nat := sunMask% [
  "g23/dg18/eg17/dffffdffffffeffffeg12/dg30/dg11/dfffefffffedffffffdfffdffffffdg34/dg25/d",
  "fffdfffffefffffddffffdg12/effffeffffffcg11/eg10/efffffeg12/dg22/effffffeffffdg25/dffff",
  "fcfffeg48/effffcg17/cffffffecfffdeg10/dg12/5ffff7g12/dg16/7ffffff7fffff5g11/dg34/7g13/",
  "dg11/cfffcfefef6g39/dfdg11/cg13/dg21/7fffff5g11/7fffff7g41/7g73/efffffdg13/eg11/eg29/e",
  "g33/efffffdfffffdg15/d7dfff5fffff7g30/7ffff7g42/7ffff7g29/eg18/effef7fffefefffef6g12/e",
  "ffefeg24/eg16/7g54/7g92/dg215/df7ffffff5g16/7g12/dg14/efe5ffff7g36/7ffff7fffffeg23/eg4",
  "9/dg34/eg12/dfffdfffdfdg12/cffffcfffdg44/effffeg29/dg12/ddfffdfffffffdfffcdffffcffffff",
  "ddfefcffffffdffcfffffefffffffefffdg11/efcg17/eg29/5effff6fffffdfefff6fffff7eeg10/eg16/",
  "7g35/cg11/5g11/dg132/dffffdfdg10/ddg58/ddfffdfffffffdg16/dg10/eg11/effffffeg11/cg17/dg",
  "16/eg12/dg22/eg127/dfff7fffff6ffffff5dfff6fffffffdfffeg11/7g11/7ddfff7ffffffeg17/ddg15",
  "/7fffffffdffffddfdf5g11/7ddfdffdfffffddfdg26/ddfdf5ffffffdffffdg25/dfffffffff7fffff5df",
  "fdfdg12/cffcf5fffdff4ffcfcffffffdffffffffefffffefffffdf5g24/7ffffeg35/eg18/ecfffcfffff",
  "feffefffffffefffffffffdfdffffffeffffdg13/dfffcfffffffcfffdfffffffdfffdg11/6fefffefefff",
  "6fffff76efffeffffffeffff7g12/7ffff7g36/6ffffffeg23/cfffeg15/efeg24/ddfdfffffdffeffefeg",
  "13/dg21/eg11/7eg10/6cffff4fffff7fffffdg23/6g30/dffffcg11/5g66/7ffeff7g34/effffff6g17/"]

/-- Packed bitset 19 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask19 : Nat := sunMask% [
  "fffff7effff6ffffffeefffcg12/eefffeeff7f6fffffe5efff6dff7f5fff7ffeffffeg12/cff5ffcffffe",
  "g15/dfffdg10/ddfffeeffffedfffffcfffffefffffcffffeg24/effffeg12/cffffeeg16/eg23/ecffffc",
  "ffffffcffffdeffffeeg10/eg18/dg17/cffffcefffffeffffdg25/cfcfffcfcfeg31/efefffdfffdfffff",
  "feffeg17/cfcffffffeffffdeffefefffdfddffdf7fffff75ffdf7g12/dffdffffffffdffdf7ffffff5ffd",
  "ff5ffdffffffffdg29/7ffff7g13/dfffdfffefffdfffcfff6f4g27/efeg11/dfff7fffffefcg13/df6f4f",
  "ffffcfffffffff6f7fffff5fff7f7fffff7fff7f7fff7g41/7g53/7f7fdfffdfffffffcfffcfcfeg11/eff",
  "fefffefffeg29/efcg31/efefefdfffdg17/46dfff4fffff7g12/effffe7ffffeffffff7ffff7fdg34/eff",
  "fff6ffff6ffffffdffffdg12/dffffcdffdg14/cffcfefffefedffcfedffffffffdffcffcfcg12/effefff",
  "ffffdeg164/dg17/dg71/dg125/5f7fffefe5ffcg13/7dffcfefffefedffcg11/4fe5ff7f7fff5g20/5ffe",
  "fffffffe7ffffffffefefff5f7g123/dfdfffefffffcffcffefcg15/eg14/dffcffdffdffffffffeffefeg",
  "12/cffdfccffffdfffffdg12/ddfdf5g17/effffffcefefcfffefecffcfefffefffefef6fffdffffffffef",
  "fcfcg13/dfcf4cffffdfffff5fffff7g11/5effff7fffffc7ffff6fffff76fffffeffffeeffffeg24/eg22",
  "/4fffffcfffff5g11/dffffffeff6fe7ff7f76ff6f6g18/eff6f6fffefe7ff7f7g12/effffeg12/6ff6f6f",
  "ffffeffffff6ff6f6fffff7ddf5fffffff7dffdfffdf5ffffffffdffdg33/dfdg20/5df5f75fffff7g12/d",
  "f5f7dffffffff6fefff5fffff6feffffffeff6ffeffffecff6fefffeffdff4fedff5fffffdfffffefeg12/",
  "cff4fecg16/efff5g123/dfff7effff6ffffff5dfff6dffff7fffffeeffffefffff6g11/7dffff7ffffffc",
  "g17/cdfff6g19/dffffddf7f7ffffff7ff7f7ffffffdffff74ef4feg15/effdefffeddf5f7fffdffcffffe",
  "g24/7ffff76ff6f6ffffffddfdf5fffffffefeff4cfef5fffdff4efcfcffffffdffdf7fffeg11/df5fcg22",
  "/6ffff6cffffcg13/dg13/efeffffffecfefeffffffeefefceefefeeffefffffffefffffffdfdfdffffffe",
  "ffcfdg12/edfffcffffffeffffdfffffffdfdfdg11/efefffefefffefffffffefffeg19/eg39/eg13/eg23",
  "/cfefefffffffffdffeef6feeefeffcff6g14/dff5ffffffffeffefeg12/cdf7g15/ef6fefdfffffffdf7e",
  "ffef6fffef6cffff4dffff7fffcfceffefefffcffffffffdffff6fffffffffdg20/cffcffdffffdfffff5f",
  "ffffffffdg14/dffcfcffffffdfffff4efffcefffffdffdff7ffefe5ef4ff5dfdfffcf5g26/cffffc6g17/"]

/-- Packed bitset 20 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask20 : Nat := sunMask% [
  "g18/eefffeg18/eg29/effffeg18/effffeg19/dg10/ddfffeeffffedg17/cg29/effffeg17/eg41/eefff",
  "feffffffcffffdffffffeg10/eg18/dg22/cffffffeffffdg25/cfffffcfffeg48/eg22/cffffffeffffde",
  "g10/ddffff7ffffff5ffff7g12/dg11/dffff7ffffff7fffff5g11/dg34/7g13/dg11/dfffcfffff6g41/d",
  "fff7fffffffcg13/df7f4g23/5g11/7fffff7g45/7g69/eg19/eg11/eg29/eg61/46dfff4fffff7g12/eg1",
  "0/effffff7ffff7g36/efffff6g11/dffffdg12/dffffcdffdg14/cffcfffffefefffeg11/dffcffefcg15",
  "/efffffffdeg182/dg197/5f7ffffff5g16/7g12/dg14/6ff5ff7f7fff5g20/7ffefffffffe7g16/7g123/",
  "dfdg17/eg39/dg13/eg15/dfcfffffdfffffdg12/dffffdg24/dffffcffffffdg34/cg17/edffffdfffffd",
  "g17/5effff7fffffd7ffff7fffff76g11/eg52/4fffffdfffff5g11/dffffffeff6ff7ffffffff6g20/eff",
  "eg11/7g14/eg17/7ff6g14/6g11/ddf5ffffffffdffffffdf5ffffffffdffdg33/dg22/ddfdff5fffff7g1",
  "2/dffffdg22/effffffeg11/cg17/dg16/eg18/cg144/dfff7fffff7ffffff5dfff6g11/eg11/7g12/dfff",
  "f7ffffffcg17/ddfff7g19/dfffffff7f7g11/7g15/7g29/7f7g54/ddfdf5fffffffeffffcffef5fffdff4",
  "ffcfcffffffdffffffffeg11/df5fcg22/7ffff6cffffcg13/dg22/eefffeffffffeefefcffffffeffefff",
  "ffffefffffffffdfdffffffeffffdg17/cg11/dg11/dg13/efffefefffefffffffefffeg73/eg23/cfffef",
  "ffffffffdffeef6ffffffffcff6g14/dff5ffffffffeffefeg12/ddg17/efffffdfffffffff7effef7ffff",
  "f6cffff4fffff7fffffdg54/dfffffdffffdfffff5g42/6eg22/7ff6ff7ffffffef7g26/effffe6g17/"]

/-- Packed bitset 21 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask21 : Nat := sunMask% [
  "g11/7ffffffeefffeg18/effff6g45/7ffeffffeg19/dg11/dfffeeffffeg18/effffeg42/effffeg41/ec",
  "ffffcg11/dffffffeg10/eg36/effffeffffffeffffdg25/cfcfffefcfeg31/eg37/cfcffffffeffffdg11",
  "/ddffff7ffffff5g17/dg16/7ffffff7g47/7ffff7g13/dfffdfffffffdfffcfffff4g29/eg15/7g21/dff",
  "f4g23/dg11/7fffff7g101/7g13/eg123/4fffff6fffff7g17/efffffeg13/dg52/dffffdg17/edffdg14/",
  "effffefffefefffeg11/dg20/effefffffffdeg380/7fffffeff5ffcg14/dffcfeg21/6g11/5g20/5ffeff",
  "fffffe7g140/dfdfffffffffdffeffffeg66/cffffcg11/dg12/dffffdg24/cffffcg11/eg47/ccffffdff",
  "fffdg17/5effff7fffffc7ffff7fffff76g64/4fffffdfffff5g11/dffffffeff6ff7ff7fffffeg20/eg14",
  "/7g32/6ff6g14/6g11/ddf5ffffffffdffffffdfdffffffffdffdg33/dg22/ddf5ffdg18/dffffdfffffff",
  "f6g11/efeffffffeff6ffffffffeffffefffffffff6g35/6ffcg148/7g12/5dfff6g11/eg11/6g43/dfff6",
  "g19/dfffffff7f7ffffff7ff7f7g11/7fff7g74/7g11/ddfdf5fffffffefeff6ffef5fffdff4ffcfcg11/7",
  "g19/cg28/cffffcg13/dg13/effffffffecfffeffffffeffefdffffffeg10/eg36/edfffcg11/dfffffffd",
  "fffdg13/efffefefffeg11/eg97/cfefefffffffffdfffff7g56/cdg17/efffffdfffffffdffeffefffffe",
  "fecffffcdg44/dg20/cffcffdffffdfffffdg24/dffcfcffffffdfffff4ffffcg15/eff7ff6fffffffffef",
  "dg32/6g17/"]

/-- Packed bitset 22 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask22 : Nat := sunMask% [
  "g12/54c454cccfdc446cf444f6d6c4c4d4ef6676efefffffffff466674ffffffccfefeeeeffe4e4454cf4c",
  "5645c4f44c5f556666765f5fd5fcefdccccfdcdcefdcefeffecceffefcfffcdddfdfcfcffeffffffdccfdc",
  "cceffcffffffccdfdeeefffedfdfdfefeffedcefdedddfddeeeffedddfdd4f4c544ffc545fcd544f4dd4ff",
  "7cf44ffdf5cfcc546f6e76effffeff4cd4g12/dfdedfefeefe4f4c5f4f6e54ffffff4f5f556f6f765f5f55",
  "f5f4f454645454e4564464f4f46ef444f55444f654ff645fffffffdcefdccceffcffffffcdfedeeeeefe66",
  "6676fd6c544464d44c7f576e6677777f77dfdddfddddddddddddddddfdffffffddfddddddddddfdddfffff",
  "ffddddddg12/dddfdfffffffdffdfdffffffddfddddddfddffffffdfdfdff4645cf44c54f4c45cf666f6ff",
  "6cfff4ff54f4d45fff4456g13/56c74fffffffcdfdefeeefef6c4f4f54c5cf4f4dcffffffff66f6f5ff55f",
  "7e6f767e677ffe77667e6fe67efff67f67667e6766fe676ffeefefffffff7e676ffffffeffefeefeffe67e",
  "67667ee766fe6f6g12/7fff7744565f44467f54c65f5577df44ffff44f6ff44c75f4f565fffeeff5456df4",
  "4677fffffffecdedfeefeffcfcfdf454ffff446df6f7f7f66667f555f5f644c54ecfcdf74d4546444d4646",
  "ff4f4f4546ff4546f4456fffffffcccfc646474g12/eeeefeg12/74ccf46e7f776fe676775f55454654555",
  "55f76e6765444d4456cf444f656ffffff4f4456efeefe5444d444647fffffffccfedeeeeefeffffff676e7",
  "6eccfdd4c5fff666676555f55676e7ef66ffeffffff766eff66fefe6efe7e66ef7e6f6e7fffffff766effe",
  "66e7effffffeefefeeeeefef66ffe676e7e6e6efeff7f7f666f7e777f7fcfcffcfeccfcdecffcceccfccee",
  "cfccefcfccfdcfcdfddfffffffffeeefeceeffcffffffdfdffffeeefececcfcefeefedeccfccedffdfffff",
  "fdfdg123/44f454ffffff54cc5fffffff4c6ff444f45454c65c5fc45fffffff54f4fc546675g18/474f546",
  "76e7f4444f44cff55eeeefe555f55ffffffccccdc54c4d44466d4f4fff4ffffff54c4d5ff4fd6efeefe555",
  "5d56464f4ffffffccdeffeeeefe4644f4454cd4456cd56f7ff7ffffff555fd5cfeddcfccddfdccddffffff",
  "fccedfceefffecccddccffddfefeffedccddcdffdfdffffffcfdffeeeeffecfcdfccdeddfcccddcdddfdde",
  "feffedfdfddcdcddcfdccdcddccfccfccdccdecfccdfcdccdccdccfccdeefeefeddccdcedecfcffffffcdd",
  "edeefeefecfdcdcefeffeddcedccddfddg12/6444f4644c54fccfdd6666f6646cf46cf45f66c5546f4456f",
  "fffff7555d5646474fffffffddfdfffffff7f5555f5fc54eeecfdff5f55fff676755f75cfecfc4ff4f47fe",
  "6f64f66f65f7df56ff6f64fe4f64f6cf6efeffe5f75f5cffcfcffffffcffefeffeefe4f64f44f6cfcff64f",
  "4ffffff6f66f65f7ff5ccccdcffffff54c65c4444dc446cfc44f45c5cc45cffffffeffefe5444dc5df57df",
  "fffffccdedeeeeeff464f5c45cc5d4ff4dc4c5f7f77f77f555f5dc4445fcc5454d5f5f5e666f6c56df5e7f",
  "67ff4c454cff456efeefef4c4d4c464f5fffffffefefefeeeffd75555c54c56c564d4ce5f75f66676dfdg1",
  "23/54c674544476ffffff5e44f4f46ff4fcf47444f4744f4476ffffff5444f4c46474ffffffcedeffeeeef",
  "e46447645cc74ffffff6eff77ffffffdddffdc4f454c4fff4f6f676c4f4d4ccfff4c4f4ffccfcdccff456f",
  "fffffdcfedcc5f474ffffffccfedefefefec6f47cg12/cdff5fe6fe76dfff55c4fcf4644cd456cd54cf4cd",
  "4446cfc44fc5444ce7f4fcc56efeeffdcccdcf5fd74g12/eefefe464c5fffffff454cd46f5ff5667ef6555",
  "ff7eeccdcecccdefdddffecccdeecfefcecfedeecccfcefccdeefeefefdddddecedfcffffffecdfdefeeff",
  "eeeccdcedfcdeecccdcecdfddfffffffddfdd666ef66666f676e6766666f6666ef666f67677f7776fff77f",
  "fffff7777f7666676ffffffeefefeeeeefe777777ffffff6666f76e7f776e6ef6g12/44cc5654c45654d6d",
  "644ecf6ffffffcceedf4fc456efeffe5fc4d6c4e4f6ffffffccdedeffffff46c45645cf5ff5c4d7fcdf5f7",
  "ee67655ff774c545d4c44fd7fe67e4f4fdc4f6cfc4cf47c4cc45cff445eefeffe5d44deg12/ccdedeeeeff",
  "e4e44fc4f4f5c5d55ddfcff5dff667e7d5f5fe67676ffffff76fe7fffffff667ef666fe7666f6766ff676e",
  "ffeff7776f6f676f6g12/eefefe6f76f6677f766676f66eff77667776ffffff"]

/-- Packed bitset 23 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask23 : Nat := sunMask% [
  "g12/54c454cccfdc446cf444f45444c4546f6676efefffffffff446474ffffffccdedeeeeefe4644544f4c",
  "544444f44c5f556666765f5f55fccfdccccfdcdccfdcefeffecceffcfcfffcdddfdfcfcfdeffffffdccfdc",
  "cceffcffffffccdfdeeefffedfdfdfefeffecccfdcdddfddeeeffedddfdd4f4c544ffc545fcc544f4cd4ff",
  "6cf44ffcf54fcc546f6e76efeefeff4cd4g12/cfdedfefeefe4f4c5f4f4c54ffffff4f5f556f6e765f5f55",
  "f4f4f444645454e4544464f4f46cf444f45444e454ff645fffffffdcefdccceffcffffffccfedeeeeefe66",
  "6676f56c544464d44c7f55666677777f77ddddddddddddddddddddddfdffffffddfddddddddddfdddfffff",
  "ffddddddg12/dddfdfffffffdffdfdffffffdddddddddfddffffffdfdfdff44454f44454f4c454f666f6ff",
  "6cfff4ff54f4c45fff4456g13/46474fffffffcdfdefeeefef644f4f54c54f4f4d4ffffffff66f6f5ff55f",
  "7e6f667e676f7e67667e6f667eeff67f67667e6766fe676efeefefffffff7e676ffffffeffefeefeefe67e",
  "67667ee7667e6f6g12/77ff7744465f44465f54c65f5557df44feff44f6ff44c65f4f465fffeeff5446df4",
  "4667fffffffccdedfeeeeffcfcfdf454ffff446df6e7f7f66667f555f5f644454ecfcdf74c4546444d4646",
  "cf4f4f4546ff4546f4456fffffffcccfc646474g12/eeeefeg12/6444d46e7f776f6676755f55444454555",
  "55f76e6764444d4446cf444f454ffffff4f4456efeefe5444d444647fffffffccfedeeeeefeffffff676e7",
  "6cccfdd4c5fff666676555f55666e7ef66e7effffff666eff66fefe66fe7e66ee7e6f6e7fffffff766eff6",
  "66e7effffffeefefeeeeefef66f7e676e7e666efe7f7f7f666e7e777f7fcfcffcfeccfcdecffcceccfccee",
  "cfccefcfcceccfcdfddfffffffffeeefeceeffcffffffdfdffffeeefececcfcefeefececcfccedffdfffff",
  "fdfdg123/44f454ffffff54c45fffffff446ff444f45444c4544f445fffffff54f4f4446475g18/464f546",
  "76e7f4444f44cff55eeeefe555f55ffffffccccdc54c4d44444d4f4fff4ffffff44c4d5ff4fd6efeefe555",
  "5d54464f4ffffffccdeffeeeefe4644d4454cd44444d56f7ff7ffffff555fd5cfcddcfccddfdccddffffff",
  "fccedfceefffecccddccffddfefeffedccddcddfdfdffffffcfdffeeeeffecfcdfccdcddfcccddcdddfdde",
  "eeffedddfddcdccdcfdccdcddccdccfccdccdecfccdfcdccdccdccfccdeefeefeddccdccdecfcffffffcdd",
  "edeefeefecfccdcefeffecdccdccddfddg12/6444f4644454fccfdd6666f6646cf464f45f64c4546f4456f",
  "fffff7555d5646474fffffffddfdfffffff775555f5fc54ecccfdff5f55fff676755f55cfecfc4ff4f47fe",
  "6f64f64f45f7df56ff6f64fe4f44f64f6efeffe5f75f5cffcfcffffffcffefeffeefe4f64f44f6cf4ff64f",
  "4ffffff6f66f65f7ff5ccccdcffffff54c45c4444dc446cfc44f45c44c45cffffffeffefe5444dc55f57df",
  "fffffccdedeeeeeff464f5c454c5d4ff4dc4c5f5f77777f555f5dc4445fc44454d5d5f5e666f6c46cf5e6f",
  "67ff4c454cff456efeefef444d4c464f5ffffffeefefefeeeffd75555c54c54c444d4cc5f55f66676dfdfd",
  "g121/444474444474ffffff4444f4f46ff4f4f47444f4744f4476ffffff5444f4446474ffffffccdeffeee",
  "efe464474454c74ffffff6eff77ffffffdddffdc4f454c4fff4f6f676c4f4d4c4fff4c4f4ffccfcdccff45",
  "6ffffffdcfcdcc4f474ffffffccfedefefefec6f454g12/ccff5fe6f676dfff5544fcf4444c5454cc544f4",
  "cd4446cf444fc5444cc5f4f4c56efeeffdcccdcf4fc74g12/eefefe464c5fffffff444cd44f5ff5666ef65",
  "55ff5ecccdcecccdcfdddffecccdcececfcecfcdcecccfcefccdeefeefefdddddececfcffffffecdfdefee",
  "ffeeeccdcedfcdcecccdcecdfddfffffffddfdd6666766666f676e6766666f6666ef666f67677f7776fff7",
  "7ffffff7777f7666676ffffffeefefeeeeefe777777ffffff6666f76e7f77666676g12/44c45654c45644c",
  "4d644ecf6ffffffccccdf4fc456efeffe5fc4d644e476ffffffccdedeffffff46c45645cf5ff4c4d7fcdf5",
  "f66e67655df574c445c4c44fd7ee67e4f4fdc4c6cfc4cf45c4cc45cff445eefeffe5c44dcg12/ccdedeeee",
  "efe4e44fc4d4f5c5d55ddfcff5dff667e5d5f5f667676ffffff76f67fffffff667ef666f67666f6766ff67",
  "6effeff7676f6f676f6g12/eefefe6f76f6677e766676f66eff77667676ffffff"]

/-- Packed bitset 24 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask24 : Nat := sunMask% [
  "g18/cccfddffffffccfedfeefefeefeeffffefffffffffdffffdffffffcdfefeeeeffeg10/deffffffeg18",
  "/dffdfdddfdfddffdfefefffdffffffdg10/efeg27/efdfdfeg13/eg10/ddfdfffffffdfdfffdfdef4ffff",
  "ff5fcf565fcdf4fffdf7dffdfdffee76ffee7ffffffefffff6g12/dfffdffffffeffffffffeff5ffffff7f",
  "df557ffff6fffffffffefefffffefffffffefefeffffffeefffeeffffeg30/effefeeefefeg11/effffffe",
  "effffeg17/dddddddddfdfddddfdffffffddfdfdg36/dfdfdg39/dffffcffdcfcecdcfcefdef676f6g13/6",
  "f67g21/7d75fffffffdffdg14/5ffdg15/67f6f5fff7fff6f7ffee77fff777g15/efefff777ffe6ffffeef",
  "eg21/efeffeffeg36/ddffdfdddffffeeefffdffffddffffcdfeg11/effffeefffffeg14/eddfdffefefff",
  "ffffffdg10/eg11/dddffff55fddffffffffdfdf755ff5f77ff7fffffffff7777ff777g12/7d7575g40/77",
  "7fff7777dff7d557d7f555dfffffffdccfdeg18/ef76f7ffeefefffefedd7fffffffffcdfefeeefefeffff",
  "fff76ff6ffffffecdfffe667f6f77ff7e7fffef66ffeffffff7e6g15/7fff7f6f6e7fffffff77feffff7f7",
  "g13/eefefefffffff76ffeg10/7fee6f7e77g12/ddfdg15/dfffffffdg29/dffffffffdg166/4f7d4fffff",
  "f55ce5fffffffdf7ff7ffffff7fe67e7fee7fffffff77f6fe5df775g25/76fffffffff7eff77ffeffe5d5f",
  "f7g12/76eff6f57fd5fdg10/76eff7ff6fffffeffe77fff7g18/eeeffefffffff74fdfffffff6ffff7ffff",
  "ffdddfffcfffdcffffffdccfdfffffffdffdffeefffefeeg11/effeg18/efdffeeeeffefffffffdeg10/dd",
  "fddffeffeffffffddffdcfdddfdfdcefedfcfdcffffffddfcdcffeefefffeffffeefefffffefdfdfdfffff",
  "fdddedeffeeg10/effefffffffddfddg13/4f6f4ef5e54ffcfdf6666f6f7fff7eefedf66f7766f6e77ffff",
  "ff77f7f77f7775fffffffddfdg14/5ffd4ffffffffdf55ffffff755ff7cffefccff4fc7ff7f76f66f6df7d",
  "ffffffff6fe6ffef6ef7ffffff7ff7f7dffdfdffffffcffefeffeefeffffffff6ffdg12/efeffe7f7ff7g1",
  "2/76f6fee666fff77fffeefefe7ff7g35/efeg13/7efffffffff6fffff77f7ff7fffffd5ffdffcff76d5ff",
  "f7f6fff6d5fff7efffffffff76efff7ffffffff7fff6dffff7g11/efeg11/5ffd6g13/6ff76dg127/d7f4d",
  "55d76ffffff5f4dfcfffffffdfffc67f776ff677fffffff77fff7dd7f75ffffffefdfffefeg10/5fff4fff",
  "fff6fff77ffffffdddfffc6f6f6fffffffff676cefcdcdffff7cefcffeefefeeffeg11/eg14/dffffffefe",
  "feg18/efffffefff76fffff7ccfefcffffffffdf57cfccd4fdfdffccfcfcffff7f6fee7ffffefffffefefd",
  "fd75g12/effffeg18/6fdff56efffe5ddff7eefffefeccfeg18/ecfffeeeeefeefeeffffeefefffffffffd",
  "fdffffffeg18/dg11/cfffdfffffffddfffeffffee77ff677fffeeffffef77ff7effffef7fff76ffff7fff",
  "fff77fff77f7fffffffffeffffefffffeg18/6g10/6g12/c4dcdf74e6de56d6defdfdffffffffeeeg21/dd",
  "f5ffffffffeffefeg13/5cfdffffffffdff5f7ef77e55ffffef56ffcf56fd7ff67e4f5fdcff7ffffffefc6",
  "ff7feff767ffffffe7ffffeg18/effffeffffffff5ffcg10/5dff777e7f5ffff6f6feffffff7ffe7ffffff",
  "fff7fffffffff66f67e6ffe7fffffff7ff6ffff7g18/efefffffff77ffeffffff6eff7g13/"]

/-- Packed bitset 25 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask25 : Nat := sunMask% [
  "g18/ecfffdffffffcg11/eg17/dffffdffffffeffffeg17/eg25/dg10/ddffffefffffdffffffdg10/eg35",
  "/eg41/dffffdg11/efffffeffffffdffffdg17/eg18/dg10/eg23/dg31/efffeg48/efffffeefffeg11/ef",
  "fffffefffffeg23/dfffffdg11/dg41/dg60/efffefef6f6g107/7fffff7g27/7g87/efffffdg11/dfeg11",
  "/eg33/efeg33/dfffffdg16/7ffff7fffff7g30/7ffff7g41/77g11/dg22/eg18/effefffffefefffeg14/",
  "cffefefffefeg18/eg28/efffffffeg25/eg35/efeg11/eg13/efffeg249/7f7ffffff5g11/dffff7g12/7",
  "g14/6ff5ffff7g36/7ffff7fffffe7ffff7g17/eg61/efffeg18/eg94/eg42/ddfffdfffffffdfffeg12/d",
  "dfcfcfffffffffefffffefffffffffdfdffffffffdffefefffeg13/eg11/dg17/5effff6ffffff7efff6ff",
  "fff7eeg10/6ffff7ffffff7g40/4g11/5g18/efffff7fffffeff6g20/effeg11/7g14/effffffffeg26/ef",
  "ffff7g26/7g80/7g11/7fffffdg10/efdfffffefffeffffffeg11/eg17/dg16/efeg11/dg17/efffeg131/",
  "7fffff6ffffff5ffffefffffffdfffeg18/7fffffdffff7ffffffefffffeg12/dfff7ffffff6ffff7fffff",
  "ffdfffffff7f7g11/6eefeffffffffeefeg45/efefeg24/effffefffff7ddfffdg12/cffcf4fffdffcefcf",
  "cffffff7ffffffffefffffefffdfdf5g12/effffeg24/7fffff7dg15/eg18/ecfffeffffffeffefffffffe",
  "fffffffffdfdffffffeg18/dg15/dfffffffdg16/7ffffefffffefffff7effffeffffff6ffff7ffffff7ff",
  "fff7g16/eg24/6g30/cfffefffffffffdg32/ddf5ffffffffeffefeg13/dg17/efffefdg10/eg10/ecffff",
  "cg11/dg42/effffeg11/cg11/dg24/7g29/6ffeffffffff7ff6g23/efeg11/effffff6g17/"]

/-- Packed bitset 26 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask26 : Nat := sunMask% [
  "g18/eefffeffffffeffffeffffffef6ff6g14/7777ffffffeffffeg12/ef7ff6effffeg19/dfffdffffffd",
  "dfffeeffffeddfffffffffdffffffefeffeg24/efffffeg11/effffeddffffffdfdfffefffffdffdffff75",
  "g12/cffdd4fffdf7fffdfdffffffefee7ffffffeg18/dfffdfefeefeffffff6ffef6ffffffefdfddg10/7f",
  "fffdfdfffffffcfcdefcfcfefffffffffdfdg19/efffffdfffdffffffeffedg14/dfcdcecffdceg17/dfdf",
  "ffffffffdddfdfdffffdffffffdg41/dfffdg20/dffddfffffdg13/dfffdffeffffcdfdefefff6g10/dcg2",
  "6/7ff5g25/dffdcg14/effffffffdg10/77ffff77fff7g41/7g54/77fddg10/cdedffdfffffdg19/effffe",
  "g24/edffefeg15/ddfdg14/ddffffdddfdffffffffdd566ffff6ff7ff7g12/effffeg12/7d7d77g12/efef",
  "feg13/ddfff6fff776fef7fffffffdffffdfffffffffefefffffeddfdffcffefeffffffefeefeffeefefff",
  "eg14/cffefefffefeffffffeffefefddfddefdg135/dfdffdfeefffdg11/dfffffcffeg21/efeffdg11/df",
  "fffffeeefeffffffeffefefedffeg141/5f7ffffff5fdc5fffffffff7ff7dffcdeffffffffeeffffffff7f",
  "f6ff5fff77g24/7f7eff5f5ff67fff57ffefffff5f77g170/effeg23/eg42/ddddfdffffffddfefeg12/cf",
  "fcdcffffffeffefefffffffffefffdfdffffffffcffedeeffeffffffffeffffedfdfdcffdffdg17/5efff7",
  "7feffff7efff6fffff7efffdg41/dg17/d4fefffdffff55g10/7dffffffeff6ff7ff7fffff6g20/effeg11",
  "/7g22/eeffffffff7g17/6fefffffffffddddffffffffdfdeff5cfcffff7fffcffcg17/eg23/effeeeefff",
  "fffff4ddcff4fffff6g12/ddfffdffffffff676dff7fffff6f6fffff7effeffffffffeffe76fffefffff6f",
  "fddf7f7fffffffffefeg12/cdfedfcg15/7g128/dd777ff7776ffffff5ff5f6fd7ffffffdfeffffffff6f7",
  "6ffffff7ff7ffdf7f77ffffffcfffffefeffefffffffdfdf6ffffff6fff77fffffffddffffff7fffffff6f",
  "ff676eef6f6fffff7g25/efffffff777ffffffeffefefefefeg24/efffffffff77ddfdf5ff7efefefdffcf",
  "fcf4df7dffcffcfcffffffeffef6fffffffefefffdfdf5g12/eefeg14/cffff4g13/d5g10/efefeffffffe",
  "cffdefdffffeffefeffffffefeeffffeffefffffffdfdfdffffffeg17/edfdfeg10/ddfffffffddffdffff",
  "f7fffffffefff6fefff6ff7ff7fffffeg11/7g14/7ff7g11/efeg17/e7g10/eg23/cdcdedfffdefdfdg29/",
  "effdff5ffffffffeffefeg12/cddfdg11/5ffeff7ffdffffffddfdef7efffffe7ecfffdcdf7g17/7e7efff",
  "ffeg24/effffeffffffcf5ffedf5fddffff5dff7f7fff5fffff777fffffff7ffeg10/7fffeg15/7ffffeff",
  "7ff6ffff7g15/eefeg14/eeffff6g17/"]

/-- Packed bitset 27 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask27 : Nat := sunMask% [
  "g18/eefffeg11/effffffeg29/effffeg12/eg30/dg10/ddfffeeffffedg10/dffffffeg29/eg17/effffe",
  "g29/dg17/eg11/dffffffeg10/eg18/dg17/effffeffffffeffffdg15/dfdfffffffcfcfffcfcfefffffff",
  "ffdfdg19/efffffdfffdfffffffffeg15/dfcfcffffffeg17/dg11/dfffffdg11/dg41/dg48/dg11/cfffe",
  "fefff6g41/dg25/dg39/7fffff7fff7g111/cfffffdg55/eg39/dg21/76ffff7fffff7g12/eg17/7ffff7g",
  "36/efffff6g11/dffffdg17/edffdg14/effffffffefefffeg14/cffefeg12/effeffffffffeg170/eg21/",
  "efeg35/efeg147/5f7ffffff5ffeg13/7g27/6ff5ffff7g24/7ffeffffffff7ffff7g11/7g197/eg42/ddf",
  "dfdfffffffdfefeg12/dffcfcg25/dfdffffffffdffefeg17/eg11/dg17/5effff7feffff7efff6fffff7e",
  "g64/4g11/5g18/eff6ff7ff7fffff6g20/eg14/7g32/7g17/6g11/ddfdffffffffdffffffdfdffffffffdf",
  "fdg56/5dfdffffffff7g12/dffffdg22/effffffeg11/eg17/dg16/eg12/cg150/dfff7fffff7ffffff5ff",
  "ff6g11/eg11/7ffffff7fffffdffff7ffffffcg18/dfff7ffffff6ffff7fffffffdfffffff7g11/7f7eefe",
  "g33/efffffff7f7g42/eg11/ddfdf5fffffffefdffdffcf4fffdffcffcfcg25/dfdf5g49/dg13/efffffff",
  "ffdg10/effefeffffffeg10/efffffffdfdfdffffffeg17/edfdfeg11/dfffffffdg17/efffefefff6ffff",
  "f7fffffeg11/7g17/7g11/eg31/eg23/cfcfefffffefffdg32/dff5ffffffffeffefeg12/cdg17/efffffd",
  "g10/effefffffefecffffcg66/cffffeg11/dg27/eg35/eff7ff6g44/6g17/"]

/-- Packed bitset 28 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask28 : Nat := sunMask% [
  "g18/effffeg18/effff6g15/7f7g30/effffeg19/dg15/efffffefdg21/eg90/cffdfcfffdfffffdfdffff",
  "ffeg10/eg36/effefeffffffeffffdg15/dfdfffffffffcfffffcfefffffffffdfdg19/eg35/dfefcfffff",
  "feg17/dg11/dg17/dg70/dfffffdg13/dfffdg11/efffff6g67/dfffcg23/dg11/7fffff7fff7g41/7g55/",
  "7fdg17/dfffffdg89/dg21/66ffff6fffff7g12/effffeg17/7g36/6fffffeg11/dffffdg17/edffdffcff",
  "efeg11/efffefefffeg32/effffefffffdeg170/eg21/efeg35/efefeg145/7f7ffffff7ffeg13/7dffcfe",
  "g21/6ff7ffff7g24/7ffeff5g22/7g240/ddfdfdfffffffffefeg12/cffefcffffffeffffefffffffffeg3",
  "8/dffffdfffffdg17/5effff7ffffff7ffff6fffff7eg64/4fffffdfffff5g11/dffffffeffeff7fffffff",
  "feg20/eg65/eg11/ddfdffffffffdffefffdfcffffffffcffdg56/4dfdff5fffff7g12/dffffdffffffff6",
  "g11/6ffffffffeffeffffffffeffffffffefffff6fffff7g29/effcg144/dg16/5ffff7fdg21/7g17/7g25",
  "/dfff7g19/dfffffff7g11/7f7g11/7g25/efffffff7g44/eg11/ddfdf5fffefffffdffdffcf4fffdffcff",
  "cfcg11/7g17/7g35/cg13/dg13/effffffffedfffeffffffeffeffffffffeg10/eg36/edfdfeg19/dfffdg",
  "17/efffffeg11/eg61/eg37/cfefffffffdfdg35/7g26/cdg17/efffffdfffffffdffeffefffffefedffff",
  "ddg22/eg42/cfffffdffffdfffffdg27/eg14/eg20/eff7ff6g44/6g17/"]

/-- Packed bitset 29 in the quad geo6r03pos z certificate. -/
noncomputable def certificateQuadGeo6R03PosZMask29 : Nat := sunMask% [
  "g18/effffeg11/effffffeffff6g15/7f7g29/eg41/efffffefdg21/eg90/cffffcg11/dffffffeg10/eg3",
  "6/effefeffffffeffffdg27/efefffefeg11/dg19/eg35/dfefcffffffeg35/dg11/dg112/6g11/cg29/7g",
  "65/7g127/dfffffdg89/dg21/7fffff7fffff7g12/eg22/7g36/efffffeg275/dffffffffeg21/efeg32/e",
  "ffefeg159/eg13/7fffeg23/6fffffff7g27/eg281/efeg12/dffefcg11/efffffffffeg49/dg18/effff7",
  "g11/6fffff7g65/cg11/5g18/effeg11/eg20/eg65/eg26/efffdfeffffffffcg20/eg38/cdg23/dg13/6f",
  "ffff7fffffff7fffff7effeffffffffeffffffffeg11/7f7g24/cffeg157/7ffffffdffff6g11/eg11/6g1",
  "7/7g25/dfffeffffffeg12/dg15/7fff7f7effef6fffff7g25/efffffff7f7g42/eg20/eg11/ef4dfffffc",
  "ffefcffffffeffffeg17/7g49/dg141/6g11/7fffffeg29/7g79/dg31/eg33/dg17/efffffdg10/effefff",
  "ffefedfffffdg22/efffffeg36/eg44/eg35/efffff6g44/eg17/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R03PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R03PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R03PosZMask2
private noncomputable def m4c0 : Nat := certificateQuadGeo6R03PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo6R03PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo6R03PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo6R03PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo6R03PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo6R03PosZMask8
private noncomputable def m9c0 : Nat := certificateQuadGeo6R03PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R03PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R03PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R03PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R03PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R03PosZMask14
private noncomputable def m14c0 : Nat := certificateQuadGeo6R03PosZMask15
private noncomputable def m15 : Nat := (sunMask% ["g3600/"])
private noncomputable def m16 : Nat := (sunMask% ["g3600/"])
private noncomputable def m17 : Nat := certificateQuadGeo6R03PosZMask16
private noncomputable def m18 : Nat := (sunMask% ["g3600/"])
private noncomputable def m19 : Nat := (sunMask% ["g3600/"])
private noncomputable def m20 : Nat := certificateQuadGeo6R03PosZMask17
private noncomputable def m21 : Nat := certificateQuadGeo6R03PosZMask18
private noncomputable def m22 : Nat := certificateQuadGeo6R03PosZMask19
private noncomputable def m23 : Nat := (sunMask% ["g3600/"])
private noncomputable def m24 : Nat := (sunMask% ["g3600/"])
private noncomputable def m25 : Nat := certificateQuadGeo6R03PosZMask20
private noncomputable def m26 : Nat := certificateQuadGeo6R03PosZMask21
private noncomputable def m27 : Nat := (sunMask% ["g3600/"])
private noncomputable def m28 : Nat := certificateQuadGeo6R03PosZMask22
private noncomputable def m28c0 : Nat := certificateQuadGeo6R03PosZMask23
private noncomputable def m29 : Nat := certificateQuadGeo6R03PosZMask24
private noncomputable def m30 : Nat := (sunMask% ["g3600/"])
private noncomputable def m31 : Nat := certificateQuadGeo6R03PosZMask25
private noncomputable def m32 : Nat := (sunMask% ["g3600/"])
private noncomputable def m33 : Nat := (sunMask% ["g3600/"])
private noncomputable def m34 : Nat := certificateQuadGeo6R03PosZMask26
private noncomputable def m35 : Nat := certificateQuadGeo6R03PosZMask27
private noncomputable def m36 : Nat := certificateQuadGeo6R03PosZMask28
private noncomputable def m37 : Nat := (sunMask% ["g3600/"])
private noncomputable def m38 : Nat := certificateQuadGeo6R03PosZMask29
private noncomputable def m39 : Nat := (sunMask% ["g3600/"])
private noncomputable def m40 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [9074, 30931, 102197, 219406, 50714, 48197, 22455, 75508, 144228, 100608, 144823, 33581, 40863,
    136159, 214852, 100686, 54880, 54906, 22535, 50756, 143020, 83531, 37841, 219463, 100653,
    146646, 29903, 9422, 75913, 214890, 27574, 118888, 111526, 261606, 127316, 85887, 225985,
    48270, 9459, 9866, 175641, 82113, 23226, 164478, 236548, 40970, 170150, 256237, 164455, 83274,
    50267, 137164, 307419, 226005, 163064, 83237, 9606, 271080, 109629, 63612, 91623, 188637,
    154028, 37240, 80367, 256856, 276157, 83408, 23031, 100714, 55123, 241985, 134838, 119703,
    41048, 109719, 1371, 55704, 1659, 129448, 38582, 232145, 56030, 235679, 56036, 51648, 28126,
    80399, 28353, 55886, 53034, 221480, 100362, 206330, 77195, 91012, 51115, 101095, 251600,
    35611, 81044, 144856, 55831, 265264, 303376, 120235, 22906, 41248, 56065, 170397, 76643, 984,
    10954, 146854, 195249, 196369, 23628, 28735, 53993, 99628, 64484, 183531, 38506, 76610,
    247057, 80798, 136906, 266927, 10083, 76151, 103419, 219562, 127480, 240198, 118002, 55422,
    100338, 102222, 33664, 144689, 181382, 213696, 134655, 86040, 316190, 10390, 1024, 241189,
    63980, 31328, 215088, 250798, 879, 236076, 111998, 80574, 183829, 10410, 23866, 1247, 219677,
    164620, 130281, 64211, 83589, 75981, 64301, 211782, 165142, 89743, 159394, 243133, 98652,
    309562, 196262, 65799, 42170, 201605, 81241, 235509, 243767, 103841, 2603, 147105, 11685,
    25263, 130437, 243338, 230028, 262169, 128116, 261865, 66578, 151985, 131524, 147168, 155552,
    102911, 154130, 225113, 51818, 249103, 87420, 65539, 78233, 114271, 183209, 92541, 89471,
    1724, 43089, 85598, 93562, 165244, 287252, 89654, 81122, 155696, 232686, 243151, 39185,
    207377, 12149, 303625, 12169, 290474, 232773, 144908, 251145, 162665, 215677, 121325, 83489,
    38959, 262302, 265367, 196814, 56400, 147151, 120705, 122878, 11310, 260817, 33941, 12429,
    185374, 104711, 121572, 183635, 132299, 104014, 57953, 105923, 115037, 186167, 135162, 226841,
    14364, 86349, 39418, 43372, 233005, 39462, 14508, 251631, 39565, 29196, 68721, 106444, 166445,
    248749, 119295, 102547, 207366, 37473, 105880, 164799, 159148, 184671, 51200, 64943, 210099,
    28876, 54408, 120748, 120780, 176487, 28488, 102878, 261285, 1972, 56375, 226373, 215700,
    57146, 112396, 121993, 269950, 104877, 176503, 263359, 12539, 231468, 112523, 144990, 284332,
    25472, 15259, 132374, 267658, 227001, 92978, 293616, 222313, 286873, 76738, 138492, 92994,
    248958, 153787, 122138, 153188, 36287, 14415, 66772, 176884, 66806, 176589, 2761, 51966,
    250514, 110078, 81430, 176605, 34565, 58312, 243387, 14632, 58831, 51994, 260841, 13552,
    25651, 166828, 297741, 295171, 221850, 166872, 118084, 243915, 200374, 111282, 4700, 14792,
    13625, 13637, 114685, 115366, 118360, 153938, 161803, 66278, 263414, 121849, 77608, 68810,
    88771, 68246, 215589, 122637, 78624, 165029, 114839, 165866, 165906, 290189, 81595, 58621,
    67461, 297534, 127951, 93436, 136786, 165965, 163662, 24239, 103013, 220391, 188839, 226329,
    28274, 191635, 197874, 305008, 112418, 207264, 110024, 189083, 181581, 115193, 13396, 14481,
    192312, 235099, 192361, 148300, 247575, 176945, 15419, 57400, 211085, 135048, 147622, 41792,
    196846, 191723, 132083, 173534, 279788, 159581, 171455, 25735, 166903, 219863, 4053, 211992,
    219877, 43622, 207517, 106517, 67096, 177066, 42818, 303639, 316406, 89832, 177132, 166965,
    290978, 256948, 132150, 172839, 84345, 82456, 66327, 101391, 257387, 78661, 112924, 66371]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [114904, 78733, 224389, 90362, 202265, 272892, 281501, 68456, 284648, 118454, 303886, 123322,
    24248, 91158, 12975, 147028, 137448, 90050, 15185, 276215, 276492, 155963, 3676, 242368,
    271197, 12669, 119177, 207467, 48763, 267620, 41823, 162418, 210707, 25685, 138694, 225142,
    112811, 177364, 156281, 265324, 59027, 173559, 156435, 43668, 32540, 173609, 230743, 32552,
    172926, 128650, 30292, 203895, 162783, 192433, 68953, 159726, 68985, 275868, 321832, 306241,
    78873, 294021, 278898, 319202, 207602, 216299, 163708, 90506, 69306, 197301, 303958, 296929,
    69396, 115941, 100116, 330915, 202160, 36516, 260964, 344317, 346776, 177959, 207809, 52207,
    16086, 16098, 278056, 313080, 346790, 295297, 346804, 328413, 343100, 346825, 69861, 346838,
    69913, 90609, 212153, 300750, 212177, 161002, 278065, 5385, 154613, 116484, 276661, 253842,
    315339, 321526, 346565, 16516, 5668, 149083, 78996, 220497, 300833, 116729, 320795, 346860,
    182176, 309836, 320823, 263950, 186618, 167701, 294158, 5731, 315439, 186668, 297007, 5782,
    248837, 139899, 227926, 149423, 221672, 345994, 81775, 5897, 5938, 309883, 190587, 341182,
    244644, 227968, 217053, 94991, 130604, 152298, 152334, 160169, 313951, 123408, 189427, 17286,
    340341, 137037, 291656, 296554, 249761, 294202, 17473, 264169, 346877, 178793, 285807, 266206,
    186919, 211185, 81812, 342445, 44844, 263031, 103648, 196869, 259396, 287169, 71155, 204471,
    123525, 44930, 258007, 290221, 6301, 346887, 283237, 346907, 187001, 307859, 59743, 209634,
    6402, 190759, 59745, 326688, 346918, 258157, 276818, 143616, 59899, 280383, 312753, 343171,
    303455, 84756, 324959, 233774, 129795, 346928, 172023, 307978, 124038, 212636, 145758, 128908,
    124085, 17988, 206947, 341957, 193779, 346951, 18225, 332900, 46132, 7598, 323360, 329551,
    26681, 168478, 292069, 144061, 346964, 321014, 46301, 72564, 190880, 124590, 245328, 314926,
    307244, 86178, 200522, 145449, 277120, 310110, 259871, 321034, 338294, 96092, 319575, 254677,
    295840, 293383, 268914, 275144, 187541, 330197, 318624, 320434, 335022, 248289, 346981,
    212952, 324839, 286971, 273998, 217935, 311839, 304511, 259980, 274000, 319636, 252057,
    128947, 283775, 346994, 204896, 314769, 96495, 204916, 79665, 325044, 199042, 224647, 310217,
    154964, 154984, 221017, 277271, 299972, 347016, 133024, 96717, 332179, 8360, 298765, 280869,
    290550, 19354, 168767, 213069, 225878, 307299, 324602, 320328, 298837, 225529, 239467, 313678,
    258408, 315843, 316600, 347028, 141381, 174843, 347044, 292381, 229114, 79708, 144660, 283974,
    347066, 26849, 187586, 213137, 19757, 162382, 312524, 347074, 347099, 255000, 205135, 277437,
    325862, 169089, 255071, 347110, 347120, 245877, 145307, 335393, 332773, 125797, 20002, 241913,
    47173, 335949, 264751, 218359, 321154, 153874, 317875, 221224, 153462, 97366, 169336, 61895,
    20264, 158841, 307338, 73783, 191077, 129008, 218669, 62126, 300177, 250634, 239680, 97555,
    341595, 107969, 20401, 345348, 151276, 260306, 20465, 341660, 347149, 108093, 341610, 197174,
    281212, 20703, 62441, 313537, 308409, 223991, 347159, 108233, 213378, 336610, 318075, 328123,
    102079, 305180, 234658, 232070, 341784, 299192, 255589, 74726, 307190, 108869, 119490, 108996,
    288882, 341672, 200725, 199951, 21730, 21782, 142601, 277835, 296344, 173025, 316961, 265119,
    266805, 265154, 277908, 195065, 111039, 111817, 297160, 336068, 347180, 277935, 21914, 181234,
    169867, 200071, 314462, 205943, 126879, 181271, 126881, 126908, 109459, 118860, 62974, 219375]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9070]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9070]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4c0 : List Nat :=
  [27465, 75400, 71, 219431, 169965, 22435, 163212, 40795, 80236, 131333, 145406, 100698, 75694,
    104107, 54916, 82208, 214691, 119933, 9318, 237, 80243, 75711, 55007, 31083, 31008, 27690,
    209092, 214869, 131707, 83160, 340, 9428, 85359, 158916, 31423, 169977, 52729, 246932, 83257,
    143029, 9545, 224031, 34240, 55206, 129903, 27754, 22765, 22954, 27766, 31137, 104141, 63401,
    197346, 76124, 30043, 31272, 31291, 63348, 111089, 35351, 31155, 38414, 27824, 34449, 80306,
    164665, 153565, 31427, 170998, 30181, 89438, 34488, 64091, 112047, 143084, 120725, 260724,
    76789, 170292, 10198, 1153, 88934, 37292, 30065, 196600, 120464, 161226, 164486, 64577, 86310,
    225674, 155262, 243087, 88877, 226149, 24279, 64703, 103988, 236702, 249221, 10058, 117825,
    103966, 303367, 275101, 127581, 49626, 103472, 51693, 104512, 23599, 84065, 91846, 257070,
    1296, 170514, 214250, 181324, 82506, 31524, 160917, 1381, 160483, 51670, 48459, 51323, 111582,
    55685, 1313, 104240, 173239, 219602, 37973, 258542, 111076, 119089, 38163, 261898, 1334,
    76426, 28749, 219644, 64523, 37624, 76845, 219648, 82382, 685, 55316, 173711, 160620, 82390,
    121424, 56548, 252745, 317092, 147761, 241243, 226981, 247209, 1351, 1674, 1208, 104419,
    219616, 104558, 250463, 64229, 23519, 243098, 64553, 303596, 155813, 215221, 114274, 93512,
    77993, 265355, 155860, 215623, 3396, 308654, 171163, 133636, 127633, 135087, 56353, 161629,
    3447, 11717, 129588, 197867, 137769, 147341, 100027, 24057, 109944, 210036, 12471, 13114,
    32259, 223645, 156116, 203242, 251061, 250817, 242363, 165731, 133763, 219888, 144552, 156361,
    200973, 284557, 238309, 3137, 315141, 219905, 48388, 41366, 111561, 104542, 152017, 10231,
    202449, 76130, 82224, 23503, 131778, 114178, 159389, 35872, 101455, 98787, 104989, 197716,
    159165, 89996, 25147, 293946, 173735, 90041, 83674, 170702, 145880, 121411, 147306, 41675,
    181430, 121054, 145819, 153589, 133738, 207150, 220149, 137407, 81353, 53412, 284205, 57234,
    207256, 39382, 164071, 164061, 58139, 122172, 207424, 210181, 232842, 14616, 186270, 93920,
    119232, 13615, 66971, 66161, 138294, 156351, 81461, 4192, 266977, 87646, 111357, 39622, 14866,
    29276, 146045, 156656, 105765, 78757, 263021, 262731, 114975, 53020, 4299, 251544, 135390,
    147753, 25067, 209383, 105073, 104482, 86840, 38933, 114158, 104410, 55569, 114213, 215418,
    50348, 3351, 130412, 23973, 57689, 176772, 12327, 207234, 252704, 23781, 197822, 134236,
    137752, 38640, 131983, 50647, 15214, 188999, 189038, 58053, 13218, 13237, 93693, 289252,
    36256, 267552, 226880, 144921, 203143, 303124, 153802, 98933, 281796, 272917, 101733, 133745,
    159236, 118247, 181770, 256345, 67946, 112750, 223707, 198014, 93222, 121720, 161783, 66187,
    121800, 39596, 159614, 249404, 4083, 232926, 3030, 278735, 106507, 221867, 200405, 263092,
    122498, 67140, 230006, 34868, 48876, 156371, 122530, 122552, 122579, 38108, 326548, 165836,
    247622, 177151, 24862, 230139, 34404, 114824, 247634, 211623, 123259, 287205, 99020, 225188,
    148219, 166621, 68380, 145730, 81602, 209824, 121872, 43013, 24991, 276461, 216128, 100001,
    283059, 43045, 224492, 32139, 112499, 3212, 57630, 347196, 341002, 325892, 192494, 341011,
    139211, 320677, 330812, 216379, 267820, 227280, 233172, 139399, 261547, 204047, 198429,
    330412, 340508, 203274, 341640, 347208, 295032, 312124, 347228, 280058, 26072, 164120, 347242,
    167291, 84525, 16632, 149094, 44524, 70471, 274804, 278629, 190568, 123361]
private theorem eq4c0 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 3, 4) (1, 1, 0) c4c0 =
  m4c0 := by decide +kernel
private noncomputable def c4c450 : List Nat :=
  [186770, 70884, 29458, 276743, 140031, 140076, 59300, 59321, 310917, 299724, 291666, 274583,
    204453, 313993, 299774, 341237, 262010, 347250, 103675, 347277, 341545, 157458, 271724,
    208543, 307950, 333086, 239065, 160231, 196436, 341571, 347285, 263049, 298541, 270784,
    273871, 271881, 152454, 187440, 233907, 182531, 262502, 189644, 60532, 268967, 308118, 257319,
    345218, 343391, 338873, 125072, 260037, 347311, 179680, 254869, 264398, 231886, 160368,
    295972, 150675, 155133, 260084, 330736, 8604, 320358, 294542, 133108, 344282, 187683, 150977,
    73506, 279099, 184964, 347319, 304615, 347336, 347354, 301412, 347360, 54758, 241493, 117117,
    246154, 151138, 326226, 316301, 342242, 108072, 341398, 113373, 103887, 326968, 182844,
    126469, 331148, 264936, 86248, 266650, 197223, 136026, 260607, 126690, 341452, 299288, 113577,
    117593, 319940, 272437, 103725, 35255, 117719, 29790, 98323, 270939, 103741, 246878]
private theorem eq4c450 : m4c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 3, 4) (1, 1, 0)
  c4c450 = m4 := by decide +kernel
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 3, 4) (1, 1, 0) (c4c0 ++
  c4c450) = m4 := (fastChain eq4c0 eq4c450)
private noncomputable def c5 : List Nat :=
  [88363, 75420, 75391, 52896, 170072, 49488, 110, 27537, 236766, 49468, 30947, 54983, 297193,
    127230, 279721, 102362, 63197, 50209, 35295, 232534, 63335, 48274, 10000, 10276, 117850,
    33640, 91589, 224053, 158948, 104180, 89918, 112110, 170210, 50745, 111885, 113789, 104397,
    104375, 76262, 37957, 64737, 111925, 35686, 247001, 81338, 214033, 34169, 127245, 99632,
    37316, 98514, 37902, 80776, 34256, 101116, 119732, 114161, 30201, 1288, 237734, 261711, 41182,
    219975, 81182, 12258, 242115, 137853, 101670, 147926, 58270, 113823, 82319, 100808, 120595,
    89396, 55638, 103507, 237114, 37585, 76254, 11456, 28860, 1792, 90003, 181415, 144321, 163326,
    81321, 51886, 66042, 181529, 105983, 337514, 3574, 58197, 215784, 186053, 58365, 148011,
    274886, 257649, 110299, 118414, 171698, 114985, 271252, 77114, 48994, 324675, 207783, 309604,
    338184, 337799, 341490, 162058, 178685, 267071, 6233, 291776, 315949, 180649, 117482, 322719,
    337631, 74892, 286795, 113729]
private theorem eq5 : m4 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [37181, 9183, 83080, 110, 49469, 34169, 22858, 9255, 127088, 127245, 50249, 279721, 229981,
    98514, 143118, 10276, 111885, 37316, 99632, 119964, 63859, 80488, 237114, 261252, 117850,
    236673, 85524, 173132, 10000, 91054, 181357, 326490, 161045, 158948, 104397, 89918, 80776,
    91886, 55405, 224053, 83312, 129422, 80327, 113789, 104180, 120571, 63788, 103507, 76262,
    237734, 146793, 232559, 84085, 37338, 202487, 77856, 52548, 22608, 23368, 100926, 55638,
    215160, 114161, 38759, 76254, 1288, 203624, 111925, 247001, 161584, 257349, 1792, 222521,
    2104, 263315, 165498, 307477, 137853, 101670, 58197, 58270, 99692, 219837, 251155, 284578,
    271252, 86332, 64155, 89396, 127408, 101116, 75828, 23602, 114111, 184613, 10900, 51046,
    35686, 38418, 219975, 81114, 28860, 230715, 151971, 11225, 56565, 101232, 51886, 66042,
    181533, 242115, 105983, 215749, 13290, 295155, 51947, 313042, 67731, 89805, 42606, 226636,
    4724, 53188, 214444, 138971, 213816, 39102, 270342, 118414, 166594, 181626, 77835, 121901,
    82733, 114985, 153637, 4312, 338184, 16167, 212192, 318767, 295816, 190957, 79561, 280800,
    307402, 223952, 290751, 8712, 86610, 158669, 272048, 150936, 174910, 347388, 47244, 20247,
    73733, 97673, 180649, 142400, 117482, 337631, 74892, 286795, 322844, 256058, 133615]
private theorem eq6 : m4 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [38266, 54771, 27442, 50205, 75391, 261387, 91365, 127066, 49468, 63105, 127245, 63164, 50209,
    9632, 102362, 54983, 75727, 98474, 63335, 80543, 10019, 23824, 104375, 51079, 22608, 1045,
    91054, 127366, 144138, 99632, 80486, 1569, 98514, 37902, 10276, 64737, 91886, 111925, 35686,
    41182, 170210, 155236, 171246, 206109, 121115, 127504, 81338, 147926, 36326, 206192, 120595,
    23245, 55638, 76359, 114161, 100876, 54591, 195411, 197932, 2616, 28527, 230715, 11225, 81321,
    242115, 37360, 337514, 222402, 137853, 226867, 122188, 43294, 58270, 4490, 99692, 58365,
    201570, 67282, 110299, 118414, 190183, 77852, 14168, 173313, 333440, 103187, 6233, 45028,
    6430, 104057, 248142, 79561, 347398, 277418, 269296, 141924, 315949, 206549, 50155]
private theorem eq7 : m4 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [38266, 261387, 170072, 127066, 102362, 34169, 75727, 9255, 50209, 51079, 279721, 10019, 229981,
    63859, 206192, 51135, 326490, 261252, 119964, 99632, 143118, 56049, 64737, 226122, 185135,
    91886, 247001, 1045, 243017, 37951, 76262, 1288, 197265, 164981, 152918, 165498, 121257,
    27962, 1569, 80776, 120571, 100866, 236604, 340966, 196738, 155236, 81182, 197932, 2616,
    222521, 188950, 206109, 181533, 105983, 102733, 226867, 147926, 58197, 36326, 190294, 93784,
    129422, 53968, 64155, 120595, 34256, 215160, 76359, 103507, 31449, 258520, 90003, 256906,
    144321, 196785, 186133, 50456, 11225, 11917, 35975, 37360, 307547, 274504, 93069, 43294,
    147596, 58270, 243571, 99692, 313042, 132421, 42549, 156255, 274886, 112871, 105555, 68788,
    143251, 258588, 270342, 114929, 106756, 262275, 94108, 190183, 77852, 77856, 201730, 4312,
    293931, 14168, 231676, 291776, 318692, 179159, 248142, 60353, 295816, 201862, 145262, 141032,
    79561, 347406, 250020, 280858, 218086, 307402, 152612, 8712, 174910, 269296, 218597, 292622,
    163985, 20247, 315949, 180649, 117482, 322719, 109072, 74892, 50155, 322844]
private theorem eq8 : m4 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9c0 : List Nat :=
  [27465, 75400, 34169, 219431, 169965, 40795, 80236, 22475, 83149, 127088, 9255, 82208, 200147,
    237, 22712, 119933, 214869, 31008, 83160, 209092, 158916, 55007, 34778, 52729, 229981, 197611,
    246932, 197254, 85524, 155101, 119964, 173111, 215020, 129901, 37316, 158948, 173132, 22765,
    38414, 35546, 27824, 226149, 143118, 31155, 34449, 30181, 76262, 83312, 52548, 184803, 80776,
    129422, 9545, 111089, 86804, 243087, 170998, 76124, 1288, 145703, 164486, 164665, 127408,
    63788, 215160, 117825, 86310, 114135, 37338, 9649, 160483, 120571, 48368, 89706, 176354,
    215197, 326490, 82506, 91886, 131622, 261252, 247001, 155262, 1210, 1153, 214250, 232559,
    55316, 224053, 103472, 86332, 41366, 51142, 75828, 104419, 37951, 104498, 170514, 184613,
    183010, 111076, 84085, 50445, 135071, 28749, 76845, 173239, 146793, 224956, 340966, 675,
    38163, 1334, 105073, 219616, 131774, 202449, 38933, 64523, 10058, 236604, 10900, 64229, 10607,
    28185, 38418, 51725, 77255, 89954, 101568, 243323, 226530, 164981, 129588, 152005, 152918,
    307477, 120611, 152017, 64189, 76130, 37624, 114144, 51046, 114178, 35874, 92559, 215221,
    93499, 209231, 49613, 42033, 306107, 12262, 170639, 133636, 243447, 121002, 50456, 134236,
    154288, 188950, 197867, 133738, 137769, 252745, 241243, 12471, 32259, 203240, 210181, 58197,
    35810, 148269, 93784, 165762, 111357, 12903, 121901, 77856, 315141, 251544, 1351, 41235,
    160511, 104402, 82532, 11456, 219975, 81114, 257349, 215418, 87160, 25147, 81182, 23973,
    225756, 147081, 329757, 65364, 176772, 252704, 198152, 23781, 197822, 222521, 41675, 137752,
    263315, 86408, 165498, 206109, 37360, 284205, 161648, 164071, 58122, 58139, 13290, 307547,
    31945, 263289, 186010, 203143, 303126, 106076, 190294, 99692, 177507, 156220, 128468, 42606,
    138933, 290659, 78402, 13615, 161783, 28597, 4724, 274886, 290945, 249379, 105555, 138294,
    221867, 200405, 266120, 176651, 67140, 34868, 68215, 39622, 29276, 203366, 270342, 195531,
    251155, 15022, 332853, 114975, 77835, 39133, 78795, 82467, 284578, 4299, 115608, 4312, 77891,
    135390, 293931, 3212, 77933, 114213, 1792, 242008, 127633, 176795, 2032, 56353, 186133, 11225,
    56565, 11330, 197755, 121237, 181533, 330891, 105983, 25489, 58053, 290810, 114491, 226410,
    122936, 51947, 281796, 226573, 101733, 51977, 159236, 102762, 148011, 38036, 67946, 243813,
    314581, 24099, 106477, 106507, 114745, 42765, 220278, 41893, 232946, 195382, 263092, 81461,
    173899, 32475, 156652, 39102, 226690, 177151, 230139, 270131, 132539, 123217, 211623, 287205,
    105765, 231246, 166621, 78757, 181626, 251100, 209824, 181841, 136783, 114985, 340754, 216246,
    249557, 192494, 331277, 327593, 329192, 69244, 332978, 69295, 347409, 198336, 186427, 202766,
    216377, 267820, 233172, 261547, 198419, 340508, 341640, 204173, 16167, 178115, 270393, 212192,
    266166, 167256, 347242, 318767, 198650, 282914, 320847, 186600, 269994, 347436, 227876,
    162062, 26198, 346684, 157240, 278544, 278629, 311848, 190568, 140031, 59300, 295507, 347450,
    291776, 257775, 209589, 128797, 289452, 103675, 59776, 320021, 328346, 233724, 333086, 334861,
    347457, 84796, 318692, 135553, 196436, 325403, 300573, 124067, 347285, 223030, 283543, 179159,
    347482, 259833, 324996, 296586, 60353, 187440, 140900, 295816, 145262, 286050, 152841, 141032,
    79561, 245509, 60664, 270996, 153842, 347499, 260037, 141157, 305559, 280800, 264398, 234225,
    150675, 295999, 145688, 307402, 303063, 223952, 305645, 229098, 8712, 314252, 86610, 213098,
    158669]
private theorem eq9c0 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 1, 4) (1, 1, 0) c9c0 =
  m9c0 := by decide +kernel
private noncomputable def c9c450 : List Nat :=
  [218212, 272048, 174910, 340081, 133108, 19916, 187683, 275614, 20031, 73506, 245976, 184964,
    304615, 53816, 292597, 292622, 292631, 261197, 347517, 326226, 342242, 180367, 189819, 62345,
    62397, 194558, 218840, 255355, 97673, 117307, 240736, 180649, 86252, 266650, 142442, 117482,
    114012, 260607, 21646, 126690, 347531, 206161, 74892, 50155, 240088, 169755, 240112, 272437,
    322844, 256058, 35255, 98216, 281685, 248893, 117719, 172700, 191573]
private theorem eq9c450 : m9c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 1, 4) (1, 1, 0)
  c9c450 = m9 := by decide +kernel
private theorem eq9 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 1, 4) (1, 1, 0) (c9c0 ++
  c9c450) = m9 := (fastChain eq9c0 eq9c450)
private noncomputable def c10 : List Nat :=
  [37181, 83080, 110, 9183, 71, 22435, 75694, 22858, 49469, 131333, 82091, 100698, 9318, 169977,
    31083, 113789, 50249, 27688, 9814, 82050, 99632, 429, 145406, 225674, 203215, 127245, 9428,
    63597, 260724, 34240, 10000, 64703, 236673, 340, 31272, 257070, 237114, 76254, 80327, 22954,
    11041, 75881, 249221, 861, 30065, 181357, 64577, 265283, 55405, 82390, 202487, 35351, 63292,
    1381, 23368, 76789, 55638, 1296, 104240, 181324, 38552, 49626, 31524, 173711, 102835, 3447,
    200897, 147306, 13114, 144552, 211934, 22609, 82319, 88877, 10231, 88934, 1313, 23503, 23519,
    31662, 129969, 93512, 196991, 51742, 237939, 265355, 215293, 230715, 2104, 181430, 247450,
    147346, 53412, 122093, 93673, 137853, 101670, 153802, 295155, 58270, 134241, 219837, 176973,
    66161, 118128, 160659, 52996, 67481, 271252, 89918, 51670, 120725, 64155, 197346, 236702,
    23599, 100926, 111561, 104482, 84065, 55685, 91846, 23602, 11124, 161584, 159165, 164956,
    145880, 28527, 11717, 121054, 134955, 38640, 127785, 318892, 188999, 215749, 105215, 156159,
    267552, 252916, 235079, 78320, 192336, 181586, 289279, 313042, 67731, 58330, 232887, 93920,
    163647, 154345, 226636, 156325, 53188, 39596, 133763, 84299, 214444, 154399, 219888, 278735,
    13792, 106691, 166594, 68380, 25930, 24167, 3137, 82733, 283059, 203727, 165109, 153637,
    340030, 201731, 121907, 25067, 209383, 100424, 296476, 320677, 267785, 227280, 347208, 293601,
    84525, 347547, 237441, 334299, 262418, 60369, 293361, 79546, 308118, 320448, 125072, 155133,
    320358, 272003, 347559, 278959, 281046, 234265, 301412, 54758, 73733, 260320, 326968, 182844,
    264936, 347580, 27253, 278401, 286795, 113577, 103725, 270939, 103741]
private theorem eq10 : m9 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [88352, 37181, 22260, 54776, 82039, 27445, 163214, 110, 119, 164261, 131333, 75694, 82091,
    27474, 22858, 9318, 22405, 242945, 27688, 82050, 222231, 83386, 309310, 109656, 251592,
    203536, 38572, 11041, 88877, 75881, 76254, 23503, 23519, 42016, 102833, 147346, 260866,
    243375, 317107, 31792, 82319, 85859, 1569, 48388, 249221, 104482, 266031, 23711, 23602,
    226041, 237939, 247450, 127785, 53412, 92854, 122093, 164054, 13336, 101670, 138240, 225038,
    32481, 32510, 33797, 84373, 166594, 270224, 24952, 67481, 82733, 283059, 48957, 100424,
    253496, 325893, 295344, 263961, 237441, 229410, 338435]
private theorem eq11 : m9 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38266, 261387, 27474, 127066, 170072, 71, 102362, 75694, 22435, 169977, 145406, 31083, 22405,
    131333, 80243, 9428, 235955, 83257, 34882, 50884, 31137, 111826, 131605, 265260, 27754, 35351,
    256883, 31272, 1045, 120464, 185135, 197265, 27766, 63401, 51079, 55036, 63859, 34240, 197347,
    237115, 64091, 303367, 275101, 40482, 2616, 147132, 340, 27962, 1569, 170292, 243017, 91846,
    104542, 56049, 37973, 197932, 1381, 51693, 120725, 249221, 84065, 76426, 257070, 1296, 64737,
    196600, 103966, 303596, 49626, 99927, 101015, 3447, 317092, 53935, 53968, 164423, 104512,
    64155, 1674, 260724, 23599, 76789, 248911, 266031, 100866, 23711, 82224, 1313, 146847, 196738,
    293944, 256906, 171163, 144321, 196785, 129578, 121424, 13114, 13237, 93069, 36326, 203790,
    216059, 144552, 230006, 146045, 76237, 55685, 86840, 104558, 31449, 82382, 258522, 243098,
    130408, 57689, 303392, 207234, 215685, 164956, 121411, 121054, 109944, 137407, 243375, 32285,
    36256, 122172, 267552, 207424, 153802, 185730, 202617, 225038, 42549, 93920, 119232, 39596,
    112870, 133763, 4083, 278735, 156361, 131229, 266985, 200973, 284549, 174027, 3137, 121876,
    43013, 276461, 77852, 293306, 283059, 48957, 30304, 201731, 14168, 145610, 209383, 123361,
    70884, 320218, 313993, 347277, 341545, 157458, 299841, 239065, 145072, 160231, 302137, 337241,
    345218, 343391, 125072, 326867, 231886, 29595, 320358, 347590, 141518, 347613, 163985, 301412,
    241493, 246154, 327823, 151138, 188080, 126469, 347580, 278401]
private theorem eq12 : m9 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [88352, 54776, 22260, 129382, 104175, 163214, 119, 40823, 164261, 49469, 235955, 27474, 51098,
    34882, 50884, 22405, 27688, 63218, 158941, 111826, 242945, 119822, 429, 71, 63401, 256883,
    120260, 22609, 9428, 76285, 309310, 120297, 27962, 51079, 75883, 1045, 237115, 55860, 1313,
    271272, 34762, 101116, 266031, 23711, 109735, 76254, 28761, 82224, 345729, 89446, 51742,
    103901, 235969, 102833, 181415, 144321, 137407, 317107, 181681, 132509, 67481, 82733, 30304,
    85859, 1381, 1569, 64155, 24279, 197347, 103988, 31299, 111561, 76237, 80429, 258522, 120178,
    342885, 118046, 101015, 171179, 65353, 121307, 270283, 215685, 42316, 102645, 251748, 118073,
    262673, 243375, 92854, 12570, 112552, 147822, 118179, 198217, 164054, 93069, 156159, 207424,
    138238, 225038, 42549, 216059, 148089, 67186, 14866, 166487, 84373, 300153, 166594, 236796,
    24952, 121876, 128614, 81616, 203727, 48957, 121907, 77146, 145610, 100424, 341002, 253496,
    297992, 149355, 139920, 332378, 198808, 70884, 276743, 285768, 295591, 217824, 188080, 181118,
    333527, 347616, 103741]
private theorem eq13 : m9 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [88352, 22260, 54776, 30931, 163214, 22475, 164261, 54906, 22543, 214822, 143020, 27688, 209094,
    163385, 34756, 83149, 246932, 127324, 429, 48256, 52548, 229981, 118888, 9493, 22609, 9428,
    242903, 86818, 321810, 143065, 158948, 242883, 100230, 271080, 50267, 52770, 242945, 129901,
    210832, 51098, 173111, 86003, 170082, 27823, 134874, 173132, 183010, 10563, 50413, 164620,
    111078, 250940, 262666, 300120, 84085, 109656, 85395, 55494, 120260, 215197, 34489, 120297,
    119063, 248692, 154010, 38418, 251592, 188662, 91726, 83378, 50429, 170514, 321723, 76789,
    10433, 109637, 152017, 56065, 120246, 120603, 80776, 76815, 183523, 160511, 55860, 75883,
    120320, 38506, 76610, 127449, 38929, 81066, 1674, 91012, 135071, 251614, 1210, 75828, 51164,
    55886, 64523, 37624, 63976, 1090, 55677, 55774, 188699, 10083, 86332, 1334, 91661, 127408,
    101116, 111561, 41235, 31792, 63879, 31299, 89706, 114158, 38574, 109974, 92525, 92559,
    321448, 161074, 155229, 43089, 85584, 311031, 155659, 261407, 119754, 89490, 272828, 161062,
    155720, 284168, 80660, 2362, 225756, 147081, 225857, 12262, 103977, 144259, 56316, 226329,
    196214, 258207, 65351, 251145, 248778, 11225, 53127, 101050, 114271, 102645, 50647, 92854,
    317107, 105073, 160599, 170530, 88963, 203845, 165142, 215221, 219975, 81114, 89962, 51742,
    11504, 25116, 247267, 98652, 159161, 118046, 133642, 171179, 176795, 270283, 297380, 40396,
    86408, 25357, 176511, 137403, 260866, 109886, 81345, 28578, 138396, 131996, 121601, 118173,
    161648, 183890, 330891, 34979, 25489, 92994, 14314, 203680, 176528, 166784, 52621, 119185,
    41792, 138240, 42543, 267635, 119219, 176973, 243915, 200374, 265316, 59020, 203366, 28673,
    165056, 320261, 231246, 166594, 15022, 248749, 68400, 115577, 15063, 3137, 67481, 145591,
    127949, 102563, 284578, 347641, 92541, 53086, 33904, 243151, 312664, 87022, 161606, 329747,
    131387, 2462, 128139, 104667, 230864, 121484, 37988, 13080, 210036, 38027, 296625, 37360,
    198183, 284205, 105121, 147822, 115043, 156116, 203240, 189064, 222313, 89001, 76738, 34998,
    153787, 13290, 13336, 122187, 37435, 138876, 135046, 128456, 249361, 253055, 159531, 58523,
    12683, 48603, 177364, 3992, 170803, 36446, 33797, 156422, 166965, 34404, 66325, 106691, 66363,
    251831, 90344, 57528, 272892, 52996, 24952, 247653, 24991, 43036, 136783, 136786, 165115,
    210245, 77891, 135390, 67563, 82297, 297409, 282935, 135144, 226841, 25583, 93029, 25651,
    225127, 90272, 28634, 341692, 146041, 256948, 132549, 99020, 224389, 236796, 173307, 58621,
    81618, 303886, 201731, 121907, 25050, 220389, 100424, 68975, 102273, 197025, 325893, 216246,
    296476, 94322, 326602, 278906, 211472, 139073, 262356, 183934, 216299, 347659, 249570, 347678,
    139128, 181930, 69244, 78901, 26035, 241075, 265455, 241723, 90527, 192656, 154546, 192685,
    167050, 174041, 309432, 347693, 204130, 87793, 211514, 244296, 69897, 263705, 69945, 167167,
    184366, 148788, 295344, 320795, 193055, 347707, 238703, 294134, 275437, 320823, 342853,
    263961, 113232, 178466, 347723, 341128, 107660, 227832, 157167, 298077, 314679, 178559,
    345968, 107674, 227876, 320852, 162062, 256512, 94777, 291456, 237797, 315453, 161431, 347731,
    278544, 278629, 198808, 191306, 129745, 95032, 298149, 140094, 295507, 264143, 70944, 347744,
    298207, 296554, 341521, 149645, 274579, 347448, 308718, 178793, 316439, 230155, 321745,
    217151, 231059, 279411, 257192, 281854, 302742, 6786, 271679, 17664, 143647, 6895, 228263,
    222981, 223000, 71649, 268432]
private theorem eq14c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -1, 2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [314016, 6920, 217285, 347765, 329056, 347785, 295626, 320969, 87999, 273682, 189532, 132829,
    145139, 150050, 150066, 288049, 195793, 347807, 153052, 162358, 150103, 217662, 150178,
    347816, 340727, 280666, 168247, 228600, 86737, 326767, 347826, 46108, 291987, 60149, 132988,
    217775, 26681, 18338, 347849, 347482, 248103, 292021, 344816, 168478, 245290, 347868, 152421,
    212805, 217824, 301834, 60279, 324996, 236433, 317967, 292656, 62041, 182719, 269499, 277680,
    187975, 218689, 117110, 327964, 110775, 324045, 142028, 330111, 307017, 255278, 246233,
    342242, 62315, 341660, 260320, 189819, 260351, 347876, 240771, 74470, 194776, 346428, 255510,
    50543, 262915, 246482, 133310, 108670, 108673, 269714, 347891, 344696, 202210, 286629, 223501,
    30844, 50127, 205541, 302362, 325259, 74795, 347913, 347923, 229813, 37131, 322775, 99473,
    50155, 266805, 347950, 334603, 246723, 240074, 308568, 271043, 40717, 113577, 336050, 169734,
    240088, 47931, 176236, 169793, 80103, 335161, 35253, 98216, 109325, 304897, 304919, 293062,
    53903, 22034, 281687, 136066, 126928, 111040, 109428, 347953, 126965, 328260]
private theorem eq14c450 : m14c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -1, 2) (1, 1, 0)
  c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -1, 2) (1, 1, 0) (c14c0
  ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [9070]
private theorem eq15 : m14 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9070]
private theorem eq16 : m14 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [219406, 27478, 40823, 48197, 119, 104175, 144823, 214865, 75811, 52729, 90934, 129382, 119933,
    48168, 9545, 144228, 100608, 22405, 37316, 82208, 41084, 34778, 9866, 219463, 52959, 22712,
    119703, 302051, 127096, 129422, 22799, 158941, 256883, 40991, 188637, 231175, 137164, 302002,
    119964, 9469, 80367, 256856, 100653, 9606, 117825, 99679, 63348, 154028, 237115, 120178,
    225985, 173239, 146793, 54027, 267331, 685, 38513, 76855, 261606, 85524, 76124, 76130, 64229,
    309310, 37338, 243087, 75981, 103419, 340966, 200889, 55704, 31342, 170331, 48443, 155262,
    28353, 85859, 226149, 127541, 120571, 63788, 1475, 37951, 266031, 109735, 76845, 219649,
    236604, 82138, 78113, 184582, 28735, 23656, 197347, 51142, 129557, 241191, 164709, 241176,
    143118, 56036, 202449, 226041, 76643, 89446, 35874, 77283, 12149, 54408, 275797, 209163,
    131160, 196278, 162665, 121307, 144242, 34449, 51648, 1351, 129448, 1569, 164665, 51115,
    64016, 131774, 64189, 56030, 1288, 104402, 81073, 183209, 1724, 82532, 261794, 287252, 154252,
    87388, 103901, 215418, 3333, 25147, 284395, 127617, 92100, 173743, 146958, 176487, 215685,
    42316, 269950, 307477, 156568, 156111, 144990, 66060, 290810, 276215, 189083, 307547, 85643,
    85459, 226410, 66101, 138615, 209323, 252930, 206627, 36094, 13773, 156652, 270342, 123217,
    25882, 68331, 160664, 181626, 118956, 310540, 24997, 198133, 93436, 127964, 128642, 284819,
    30570, 4312, 103013, 78809, 77146, 38582, 53997, 76237, 219616, 80798, 10452, 136924, 23711,
    77209, 1689, 156035, 11456, 159394, 137984, 104582, 165244, 237939, 272475, 81122, 11558,
    232686, 207089, 81182, 65364, 31720, 48670, 263315, 197755, 112183, 252763, 121574, 119594,
    236886, 166774, 132299, 243210, 243375, 284332, 105983, 163137, 112418, 122093, 15259, 92978,
    118179, 297706, 58095, 164071, 58122, 36287, 263289, 200942, 260841, 13552, 156220, 83924,
    138238, 297741, 49717, 51545, 166854, 138685, 148089, 87297, 186281, 68215, 32475, 215589,
    198075, 171593, 138749, 165826, 39102, 132158, 177151, 190324, 84373, 195531, 270224, 251155,
    81595, 119295, 262275, 99035, 53261, 12903, 114975, 48957, 77856, 43058, 24239, 293931,
    145610, 12975, 329769, 139006, 184274, 273037, 295009, 154448, 159726, 238335, 275868, 321832,
    192459, 253496, 100436, 347981, 300366, 156843, 329192, 347993, 244036, 177730, 332978,
    334665, 343729, 341640, 233310, 16167, 148728, 149083, 220497, 346860, 291397, 348012, 332378,
    311848, 295046, 103118, 320899, 285768, 344395, 17487, 264169, 348019, 144621, 340360, 309987,
    280383, 193560, 212605, 283476, 217604, 295688, 348033, 254475, 45860, 273797, 305783, 248055,
    132928, 248076, 258074, 348048, 348079, 81845, 46285, 346964, 239634, 326236, 188094, 260306,
    347149, 338435, 199921, 21744, 208972, 255873, 182921, 29681, 113614, 111821, 240112, 21914,
    181242, 256058, 181257, 269858, 133549, 182961, 109459, 297177]
private theorem eq17 : m14 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat := [9070]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9070]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [49469, 27465, 82068, 50718, 34169, 75508, 152979, 40795, 164230, 237, 33538, 119822, 307419,
    71, 22771, 197576, 31102, 136159, 82091, 63218, 83312, 91357, 31155, 111826, 27824, 55007,
    9422, 27962, 23178, 229954, 50884, 31008, 83274, 248715, 250798, 176345, 35681, 55123, 1024,
    22906, 1045, 91930, 34531, 27574, 63401, 28749, 221480, 76262, 76285, 119529, 1371, 35611,
    99628, 48368, 28761, 1313, 345729, 64389, 77255, 92573, 176772, 1972, 12429, 112552, 181681,
    67186, 14866, 332853, 123322, 51079, 444, 28126, 77195, 64484, 64629, 76446, 30181, 100866,
    23602, 76254, 271272, 93497, 35931, 211801, 84133, 127633, 144321, 43189, 114242, 251748,
    121186, 262673, 32259, 242314, 12539, 112523, 58053, 135162, 227001, 122912, 198217, 153188,
    177507, 225038, 25685, 132509, 290988, 92466, 166580, 251100, 281501, 263020, 82733, 82467,
    118454, 251544, 30304, 37473, 188839, 203895, 241683, 216258, 297992, 269994, 294158, 329028,
    5806, 190568, 341182, 17154, 291681, 72042, 309456, 307991, 288130, 79375, 341976, 7335,
    18421, 36926, 246750, 109264, 211292, 126908, 103741]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [80222, 40256, 53, 27465, 34169, 232086, 152979, 33538, 197576, 71, 119822, 22628, 22771, 30037,
    158876, 33532, 82091, 109523, 55007, 164230, 444, 170012, 48221, 31058, 113789, 35681, 31008,
    55091, 86682, 27574, 203536, 99613, 308615, 120350, 111979, 31102, 76549, 11041, 30181,
    170312, 10208, 76285, 35671, 49592, 28126, 31292, 48368, 112082, 248715, 28761, 263226,
    315113, 65201, 225739, 89995, 256248, 257077, 176772, 215742, 181681, 15214, 289305, 76768,
    203228, 63964, 248911, 64629, 100866, 10040, 1313, 271272, 93497, 215235, 161584, 101464,
    35931, 299520, 12247, 84133, 252802, 196611, 188914, 127633, 35947, 144321, 56789, 318238,
    43189, 30436, 25364, 311893, 12026, 32285, 105950, 226784, 226817, 57208, 135039, 122122,
    35392, 181791, 106259, 225038, 67967, 215881, 154345, 210869, 211875, 77655, 68226, 338081,
    67186, 25842, 300244, 77821, 105857, 58681, 43073, 310885, 241683, 348080, 341620, 278538,
    269994, 17154, 320219, 206787, 311661, 275466, 72042, 348105, 326346, 288171, 18245, 273841,
    314140, 348126, 319103, 36926, 229410, 230475, 108127, 342964, 211292]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [80222, 40256, 127021, 52748, 27478, 71, 48197, 40823, 164230, 82068, 119, 100634, 104175,
    214865, 75811, 50209, 22771, 129382, 232086, 31058, 48221, 33532, 30037, 172812, 152979, 444,
    52959, 197576, 9866, 224036, 49592, 9469, 302059, 275269, 231177, 9216, 170012, 302002,
    158941, 55477, 31102, 237115, 685, 55565, 261606, 120068, 226060, 196607, 120178, 99679,
    120514, 127096, 111936, 38345, 55091, 170985, 219644, 267331, 111979, 99613, 35671, 234889,
    230650, 86682, 82048, 85859, 1577, 100955, 10208, 23902, 76285, 155061, 203536, 113789, 1475,
    170312, 82162, 29978, 48443, 155262, 31292, 23656, 120447, 117870, 241176, 266031, 112082,
    10040, 80811, 219649, 309310, 38513, 56346, 76549, 34449, 104779, 127541, 64272, 320514,
    197347, 203228, 51142, 51323, 63964, 131774, 64629, 76446, 202449, 109735, 76845, 164770,
    86986, 272475, 256248, 257077, 31720, 56806, 30436, 24075, 147519, 28126, 222227, 109704,
    55691, 64189, 23711, 226041, 101124, 1724, 100285, 53059, 131160, 92100, 146958, 188914,
    127633, 155748, 121307, 144321, 176772, 215685, 43133, 226725, 173783, 42316, 241218, 112535,
    226784, 57208, 136732, 135039, 58095, 290810, 121639, 35392, 85643, 85469, 154177, 93808,
    200286, 148091, 165826, 132158, 68397, 81595, 166647, 53261, 77821, 185410, 284829, 76768,
    51648, 226149, 131669, 129557, 64480, 76237, 80798, 1080, 104537, 156020, 11456, 215235,
    237939, 207089, 98559, 65769, 306107, 327386, 92711, 31706, 84133, 162409, 196611, 35947,
    88909, 318238, 48698, 224448, 57161, 25364, 311893, 269950, 170766, 119594, 133684, 166774,
    243375, 25453, 57986, 105950, 156111, 128194, 161674, 163137, 226817, 106013, 32297, 297706,
    145920, 112587, 98870, 67701, 58122, 307547, 66101, 200942, 3785, 181791, 121679, 138238,
    146002, 67967, 68023, 66952, 166854, 210869, 36094, 87343, 77655, 198075, 170879, 266763,
    177143, 122682, 93331, 25882, 52136, 270232, 66395, 68331, 306233, 251155, 32114, 43058,
    58670, 293931, 103015, 78809, 145610, 43073, 310885, 296449, 207600, 300366, 340918, 296837,
    110407, 338105, 328704, 346494, 285362, 148628, 322108, 69796, 307706, 216522, 113948, 256448,
    16615, 298050, 174320, 182237, 332378, 295054, 70920, 320219, 17405, 285768, 264169, 146486,
    325647, 289504, 204576, 208524, 311661, 340360, 332098, 280383, 271729, 225304, 344478,
    308749, 348143, 348154, 212605, 275466, 72042, 348105, 162184, 162200, 326346, 287132, 273797,
    348161, 273841, 314140, 187370, 319103, 229410, 188080, 324784, 225566, 325222, 264846,
    239915, 248622, 133476, 211292, 182961]
private theorem eq22 : m14 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -3, 4) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [9070]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9070]
private theorem eq24 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [53, 129422, 33538, 52729, 75710, 109548, 41084, 144228, 83131, 134121, 33599, 48168, 54349,
    22628, 31008, 137164, 86279, 35529, 257564, 55007, 119964, 209819, 340966, 31342, 173239,
    54027, 308615, 76501, 263246, 37338, 82208, 263315, 100608, 256883, 136680, 164654, 263226,
    89366, 315113, 65201, 173743, 162665, 252930, 105735, 48957, 118157, 38582, 53993, 63789,
    241189, 248911, 164709, 104477, 31449, 248715, 28761, 11438, 25089, 93497, 12149, 23975,
    56755, 2489, 78113, 43189, 252763, 215742, 105983, 118179, 164071, 37396, 43502, 37413,
    260841, 110187, 58493, 43557, 48583, 87297, 190326, 173609, 147734, 118956, 248812, 77856,
    90442, 159726, 159754, 329192, 347993, 181916, 115824, 332978, 16167, 328275, 17154, 348019,
    309987, 283476, 302895, 132928, 348126, 36926, 230475, 97858, 175159, 269772, 237097, 109459]
private theorem eq25 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [50674, 63095, 53, 100730, 144228, 109548, 83131, 48166, 134121, 75710, 91357, 91483, 111551,
    35529, 22628, 54349, 206193, 33599, 200191, 257564, 55007, 103446, 120631, 111135, 173239,
    209819, 263246, 184880, 82208, 111884, 38714, 155493, 308615, 240198, 41139, 303832, 136680,
    241189, 131131, 164654, 89366, 65201, 54409, 2489, 282992, 154280, 105735, 175871, 248812,
    118461, 118157, 48360, 53993, 49662, 63789, 76350, 1246, 104477, 236604, 263226, 11438, 25089,
    65056, 117914, 1823, 42114, 54425, 57936, 215742, 105982, 118179, 37413, 13490, 165609,
    110187, 243631, 87555, 58493, 43557, 48583, 13584, 30539, 32575, 236336, 48957, 90442, 91160,
    329192, 238484, 115824, 100493, 332036, 328275, 118686, 228292, 168167, 290538, 251399,
    199237, 20400, 333195, 230475, 302336, 346453, 237097, 151880, 321965]
private theorem eq26 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9061]
private theorem eq27 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 1, 2) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [88352, 246881, 82044, 27474, 71, 22475, 75508, 40823, 22405, 164261, 100608, 164230, 33538,
    209092, 119822, 214865, 127096, 82208, 52959, 34762, 169999, 75811, 31058, 54906, 145406,
    152979, 55007, 444, 214890, 63348, 31102, 50863, 48166, 9469, 197576, 163398, 9701, 302059,
    158948, 9216, 51098, 261770, 91586, 231175, 256883, 22966, 144447, 27798, 91613, 137224,
    63608, 252546, 226060, 88388, 86804, 111826, 31449, 248715, 28761, 219649, 1313, 236604,
    173239, 320514, 101400, 222016, 76446, 55886, 120178, 99679, 85558, 35681, 37338, 248700,
    120631, 120595, 241189, 109735, 184613, 263226, 243049, 31657, 35350, 101116, 91908, 48368,
    209135, 38513, 86682, 38582, 183523, 685, 64131, 41330, 224053, 100262, 91661, 129557, 64629,
    35671, 241052, 102413, 55477, 183849, 211749, 155262, 243087, 1577, 91930, 188699, 235733,
    28353, 53993, 237115, 99927, 55704, 135071, 31299, 127408, 64480, 76130, 127541, 1674, 12149,
    23975, 147081, 65353, 144321, 83804, 30436, 220124, 258647, 120246, 48441, 86324, 137929,
    203845, 101124, 265772, 184636, 161267, 34531, 35874, 77255, 11500, 89490, 118046, 89995,
    256906, 127633, 135086, 65364, 78113, 121307, 176772, 42236, 297380, 232028, 184239, 38833,
    118073, 285190, 348180, 24075, 166774, 28578, 53439, 51670, 197347, 76237, 23866, 131774,
    120611, 80429, 1153, 55774, 164770, 119081, 93497, 92573, 41488, 104989, 51193, 51742, 85598,
    42016, 65154, 261794, 156067, 147224, 65201, 159161, 53086, 133697, 35931, 299520, 81182,
    306107, 28915, 127617, 303235, 185254, 196611, 146958, 87050, 101050, 65559, 197755, 56668,
    219616, 248911, 100285, 2275, 165314, 12327, 42316, 25505, 195437, 106013, 159127, 112587,
    12587, 290810, 222409, 85459, 226881, 222468, 224359, 39526, 196846, 148089, 25714, 4030,
    131538, 28597, 68143, 130120, 224181, 314766, 88771, 25803, 220351, 123217, 216107, 105735,
    68331, 306233, 14015, 68397, 207325, 67404, 24952, 185410, 224909, 54206, 284819, 90442,
    210152, 303886, 210251, 236126, 271272, 89446, 156016, 215742, 105950, 144990, 181681, 226784,
    58095, 13263, 240385, 58122, 37396, 85643, 66101, 241339, 66746, 58169, 234943, 237132, 4446,
    132031, 200776, 14578, 267494, 138546, 78357, 2823, 15419, 102754, 216190, 215996, 115259,
    43502, 37413, 138238, 146002, 243631, 328074, 166854, 109958, 68611, 210869, 138933, 57505,
    225142, 59037, 177384, 279788, 283104, 161783, 42692, 249404, 226507, 195510, 78558, 106477,
    4164, 257649, 147688, 68199, 118398, 122572, 282496, 171567, 303639, 68215, 68226, 270211,
    67186, 307513, 323620, 146041, 112920, 166580, 137911, 43884, 251155, 15063, 224474, 3164,
    166670, 302619, 211954, 114985, 48957, 67576, 78809, 77132, 77146, 113069, 43073, 138396,
    296625, 251666, 242314, 198185, 32285, 102460, 122093, 144520, 138435, 203240, 118179, 241293,
    203680, 98870, 93069, 14364, 81412, 252905, 3613, 115171, 66829, 94168, 66832, 66862, 267393,
    257880, 232860, 147615, 110078, 138139, 105359, 266101, 105395, 4592, 88521, 202617, 58841,
    58894, 249494, 279763, 87549, 58446, 260841, 156220, 225038, 175760, 58493, 198014, 128496,
    290659, 170798, 130551, 165762, 138947, 253424, 119763, 219877, 243707, 308871, 177635,
    132143, 14866, 165821, 123140, 25882, 253141, 78733, 270232, 78770, 281491, 263020, 39705,
    84014, 67460, 57588, 37487, 241683, 106912, 192437, 159726, 253471, 197025, 163680, 216258,
    325905, 203940, 319153, 156843, 329192, 296839, 110407, 348203, 346494, 258214, 332978,
    334665]
private theorem eq28c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -1, 2) (1, 1, 0)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [161924, 156895, 211122, 244163, 16015, 69632, 178065, 348216, 341640, 256436, 329952, 225213,
    259134, 167128, 113162, 346838, 348225, 348244, 346512, 192754, 192769, 221914, 348269,
    346252, 119632, 192784, 178183, 70013, 70043, 107303, 348287, 157050, 110584, 318767, 304128,
    327664, 209865, 304156, 220458, 119413, 261996, 211562, 348297, 178258, 233413, 348304,
    182136, 220497, 182146, 87902, 208109, 273242, 175944, 214156, 280174, 282956, 299431, 195680,
    100493, 113964, 110665, 273337, 333910, 287738, 167598, 300582, 348335, 149297, 300881,
    269994, 313907, 139840, 178559, 328275, 44674, 17005, 32805, 270462, 139939, 348350, 317602,
    273462, 5899, 332378, 311848, 295054, 17154, 313299, 113337, 240561, 70884, 258436, 319969,
    291519, 152298, 309900, 338672, 70979, 348364, 346299, 95154, 348374, 17405, 326042, 285768,
    347448, 348397, 189450, 132680, 290504, 285784, 345490, 291725, 287788, 310936, 289067, 6275,
    283239, 283248, 305361, 273566, 6430, 244911, 249870, 311661, 340360, 6779, 271705, 157589,
    323090, 348410, 280383, 208543, 276871, 327787, 324937, 344478, 311730, 343171, 299830,
    228292, 268464, 212605, 171971, 338721, 303441, 330639, 236940, 332672, 259508, 140382,
    210522, 133884, 204687, 124075, 325660, 280563, 278211, 72008, 54728, 72027, 162161, 187106,
    95639, 195776, 285919, 295692, 239211, 268515, 168238, 309162, 95701, 343779, 337194, 124325,
    306685, 341341, 150268, 273841, 329551, 60242, 348424, 319739, 73832, 296136, 319103, 213285,
    326236, 188080, 117256, 180381, 199424, 341610, 189848, 348446, 348456, 143905, 328123, 74374,
    338511, 169403, 169412, 97854, 348470, 151358, 97858, 110930, 202210, 286625, 239984, 85136,
    119694, 172566, 302436, 319234, 21367, 126536, 232070, 197523, 21438, 288831, 184842, 129211,
    151717, 321365, 199921, 347923, 199951, 117562, 97977, 275824, 292980, 189904, 74970, 277875,
    246750, 111821, 29718, 181173, 200043, 47908, 240088, 169775, 240112, 35253, 133476, 144126,
    211292, 133549, 142975, 129371, 310504, 109459, 221420, 27409]
private theorem eq28c450 : m28c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -1, 2) (1, 1,
  0) c28c450 = m28 := by decide +kernel
private theorem eq28 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -1, 2) (1, 1, 0)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat :=
  [30931, 27465, 82068, 144228, 119, 163214, 91398, 91357, 83149, 63218, 246932, 136159, 219463,
    31008, 170266, 30043, 129422, 249169, 50756, 119933, 53935, 9422, 137164, 143065, 22799,
    188637, 27824, 261606, 634, 158941, 64523, 55091, 229954, 55123, 63597, 52550, 119703, 80367,
    242945, 214943, 100714, 9866, 91623, 89706, 38418, 111089, 34449, 31342, 76124, 1288, 111906,
    224207, 250940, 22609, 302002, 38933, 81066, 37624, 176345, 54027, 89281, 111076, 1045,
    160511, 10900, 76285, 265260, 63401, 129901, 203228, 109637, 56036, 10058, 309310, 64091,
    23178, 98509, 226149, 1208, 104463, 152017, 119571, 98493, 183837, 132299, 1334, 85859, 1659,
    80776, 251614, 51323, 30181, 37951, 266031, 100866, 34526, 302521, 40482, 195249, 335229,
    272475, 66470, 272828, 103901, 243151, 65741, 293944, 225857, 56789, 176487, 51469, 166219,
    341792, 121574, 243375, 120571, 1475, 64189, 202449, 76845, 99613, 340966, 11434, 185842,
    35727, 87388, 109916, 332928, 81122, 155696, 232686, 3333, 314650, 12090, 80660, 210099,
    252802, 35947, 2560, 114242, 251748, 48571, 50647, 109886, 307477, 317107, 147807, 99020,
    105073, 51142, 38506, 41235, 64016, 55677, 23711, 114144, 267331, 103419, 215418, 1792,
    100580, 284168, 207089, 225073, 92100, 226331, 215685, 163137, 15214, 305294, 176884, 53154,
    249361, 41792, 49717, 36090, 200374, 243813, 263398, 159591, 4724, 274886, 42818, 132509,
    192058, 275371, 66363, 300153, 195531, 92466, 236796, 24997, 43036, 284578, 77891, 103015,
    76761, 104419, 127449, 143118, 31836, 93512, 114213, 232985, 43189, 284205, 112552, 115043,
    58053, 92988, 122912, 14314, 293873, 189083, 307547, 263289, 43795, 176563, 39410, 106076,
    42481, 39462, 191912, 232879, 110090, 190294, 13441, 251805, 57400, 131418, 211077, 58453,
    203437, 177507, 32443, 115291, 106259, 41829, 42549, 138911, 166378, 206627, 243915, 165703,
    14765, 3994, 226936, 2984, 132093, 111292, 171455, 127886, 253275, 262716, 154399, 68790,
    201716, 207507, 171506, 200405, 81461, 121849, 24141, 38108, 89834, 290988, 170891, 38127,
    177151, 190324, 87349, 67346, 77735, 152279, 190175, 24891, 90344, 39639, 66395, 300244,
    262275, 251100, 29400, 106839, 81618, 136783, 82467, 77856, 165115, 67542, 201731, 293931,
    220389, 283164, 145610, 275868, 341002, 253496, 216246, 211472, 300366, 273046, 338105,
    341620, 16167, 116201, 346825, 148728, 256448, 307751, 148788, 52868, 212192, 266166, 184409,
    210325, 309222, 198650, 16516, 116651, 16615, 16651, 208116, 116729, 275437, 82815, 280255,
    274561, 278544, 191306, 264169, 348489, 149696, 103675, 304287, 258021, 157659, 135506,
    304333, 347285, 223938, 146418, 346951, 72042, 288028, 239171, 338791, 288130, 86149, 45909,
    228581, 140732, 273797, 315643, 341976, 137044, 191470, 7335, 248076, 291987, 258068, 168470,
    268731, 217824, 343867, 324996, 236433, 265665, 231302, 36926, 326928, 341599, 307017, 200802,
    239767, 342242, 62315, 347139, 62345, 348498, 208819, 347876, 239915, 255510, 288766, 262915,
    172534, 175159, 151505, 50127, 294660, 342675, 194936, 347913, 277784, 21744, 181158, 109203,
    332325, 47931, 342964, 98216, 348513, 329729, 270943, 103741]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -1, 4) (1, 1, 0) c29
  = m29 := by decide +kernel
private noncomputable def c30 : List Nat := [9061]
private theorem eq30 : m29 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -1, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [54776, 22260, 53, 80222, 48197, 33532, 83131, 52729, 27688, 75710, 50209, 27574, 22771, 54349,
    52942, 237, 224036, 88661, 429, 50227, 300120, 109656, 163385, 109523, 9428, 55860, 48221,
    143020, 173111, 120260, 134121, 48256, 229973, 31210, 31292, 111979, 251592, 127324, 119964,
    113789, 9493, 86279, 111561, 1090, 104477, 1191, 164620, 75980, 120350, 119063, 92525, 155326,
    56316, 311893, 34882, 76549, 164709, 10433, 164654, 215197, 120297, 308615, 76069, 86986,
    119754, 315113, 56755, 282992, 154280, 162665, 156490, 51648, 38574, 75883, 23656, 63964,
    76610, 41186, 170312, 10040, 109974, 56065, 104402, 120514, 41130, 88963, 165142, 12050,
    161584, 237939, 54408, 257077, 2462, 251145, 270281, 114271, 260866, 131996, 105983, 147822,
    136732, 135039, 164071, 13290, 35392, 200942, 154323, 138240, 67967, 252930, 266763, 251831,
    166594, 4217, 67481, 289305, 121907, 100424, 310885, 159754, 115705, 216299, 340918, 322108,
    87793, 91223, 157167, 79089, 79116, 320852, 278629, 316439, 193578, 347816, 187196, 152421,
    300160, 199237, 237097, 324206]
private theorem eq31 : m29 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -3, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [9061]
private theorem eq32 : m29 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, -1, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat := [9061]
private theorem eq33 : m29 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, -3, 8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [53, 30931, 80222, 127013, 144228, 119, 48197, 33532, 163214, 52748, 91357, 91398, 224036,
    22543, 9297, 257564, 83149, 246932, 52942, 91483, 22771, 109548, 54349, 83131, 134121, 48221,
    50209, 232086, 75710, 50756, 82048, 83237, 53935, 63509, 154045, 111884, 429, 9428, 31312,
    76200, 158941, 143065, 48248, 131070, 261606, 63597, 9583, 242945, 163385, 229981, 214943,
    75923, 9866, 52770, 129901, 111906, 250940, 33837, 86279, 64272, 104477, 81066, 50413, 111078,
    265260, 302002, 85859, 31292, 109637, 111135, 10040, 75980, 50429, 309310, 120260, 215197,
    120350, 183010, 49918, 52550, 113789, 76549, 34449, 75883, 136680, 203228, 51142, 1246, 10433,
    1191, 89706, 251660, 209819, 224207, 188660, 99613, 155493, 155061, 109760, 111979, 119063,
    155822, 282992, 28126, 226149, 111561, 104463, 131131, 266031, 109972, 164620, 112319, 76285,
    308615, 98493, 120514, 155326, 77283, 154280, 270281, 55091, 111089, 105073, 131669, 91012,
    80776, 100830, 64189, 23711, 23270, 226041, 10685, 41130, 80660, 56755, 35947, 215685, 134954,
    311893, 111613, 92854, 128194, 112535, 175871, 252672, 23656, 114337, 63964, 38506, 63976,
    1475, 202449, 80811, 164654, 119571, 86986, 11438, 165142, 65080, 12050, 101448, 261407,
    146892, 185458, 11545, 207089, 225857, 2462, 121484, 133684, 260866, 243375, 317107, 105982,
    293873, 115107, 35392, 53154, 2919, 48583, 14792, 4724, 15497, 105767, 4246, 29400, 118461,
    118157, 77891, 76761, 76768, 38574, 1334, 109704, 170312, 1276, 55677, 76845, 10896, 267331,
    88963, 25089, 297409, 215235, 225073, 92100, 11225, 230878, 121469, 215346, 109886, 131996,
    284205, 340905, 156111, 161674, 163137, 115043, 136732, 92930, 135039, 226855, 189064, 89001,
    25583, 176528, 105244, 36285, 200942, 132005, 43795, 176884, 37680, 36292, 197018, 147906,
    106076, 39462, 35810, 15388, 232878, 339091, 159236, 192361, 13441, 110122, 58341, 57400,
    131418, 122321, 154323, 41792, 138240, 67967, 58933, 93906, 159523, 119219, 176973, 43557,
    200374, 13584, 261306, 132093, 127886, 78402, 289280, 122426, 263398, 154399, 43622, 3025,
    67085, 138728, 53220, 48876, 77655, 132509, 348537, 266763, 177143, 105680, 42961, 105701,
    68305, 66363, 300153, 114904, 99020, 166594, 265298, 30539, 66395, 32575, 272892, 81595,
    166647, 115577, 43036, 165115, 251544, 201731, 77917, 293931, 24248, 129718, 103015, 101853,
    145610, 166676, 102273, 115705, 348551, 100436, 216246, 340918, 181930, 285366, 241723,
    233259, 309432, 216522, 184366, 155373, 347547, 16516, 16615, 16856, 186618, 79116, 278544,
    79144, 278629, 348560, 283168, 340943, 135414, 341521, 307825, 348576, 268189, 103675, 270629,
    271743, 223000, 53651, 259490, 135506, 228363, 337567, 206851, 223948, 7323, 344575, 72042,
    281941, 273708, 162184, 305500, 189558, 273797, 187196, 315678, 302895, 258068, 245290,
    217824, 236433, 300160, 199237, 265665, 20400, 180367, 250099, 272111, 301434, 325791, 209774,
    37014, 110860, 231967, 239915, 74609, 269772, 325238, 47602, 40126, 279254, 27363, 248622,
    109325, 182961, 237097, 281698, 37165]
private theorem eq34 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -3, 4) (1, 1, 0) c34
  = m34 := by decide +kernel
private noncomputable def c35 : List Nat :=
  [54776, 22260, 27465, 40256, 129422, 27688, 100730, 137164, 22609, 127324, 143020, 35529,
    300120, 31008, 48256, 229954, 31342, 160511, 54027, 109656, 49592, 35727, 1777, 203550,
    173111, 100955, 152017, 38933, 11100, 120297, 53059, 162665, 88909, 50647, 15214, 43058, 9493,
    51323, 76610, 30181, 64523, 37624, 56065, 114144, 104402, 340966, 251592, 119754, 56316,
    226725, 43189, 114242, 114271, 119594, 236886, 307477, 118173, 147822, 25489, 164071, 13290,
    106259, 201022, 67481, 77856, 121907, 24239, 159754, 216299, 265455, 113948, 332615, 118713,
    190568, 264169, 348019, 230155, 29541, 168478, 262612, 36926, 98216]
private theorem eq35 : m34 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -5, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [54776, 22260, 40260, 50674, 40800, 9237, 100730, 197628, 127324, 249, 172812, 22609, 22559,
    170060, 63246, 23902, 300120, 35529, 223561, 230650, 1724, 88909, 173111, 120068, 83277,
    104779, 103446, 28377, 100955, 152017, 10208, 112082, 38929, 100253, 119754, 173353, 53059,
    25489, 115565, 248812, 43058, 49592, 203536, 111936, 38345, 48360, 160914, 51323, 41235,
    76610, 232144, 37624, 56065, 114158, 99719, 190089, 98559, 190101, 54425, 43133, 226725,
    114271, 119594, 57936, 57986, 118173, 181666, 147519, 105215, 36249, 236336, 216127, 77821,
    67481, 121907, 68975, 216299, 265455, 181977, 339224, 313388, 113948, 233436, 79072, 171953,
    118713, 264169, 149738, 6895, 29541, 290538, 168478, 262612, 204793, 62204, 269554, 346453,
    335173, 325479]
private theorem eq36 : m34 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -7, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [9061]
private theorem eq37 : m34 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, -5, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [54776, 22260, 27424, 27465, 40260, 50674, 40282, 261387, 27497, 22392, 9237, 40800, 100730,
    82097, 197628, 200191, 75577, 22559, 35529, 172725, 229954, 38490, 11100, 54027, 223561,
    63247, 127316, 100955, 1494, 91789, 100253, 64249, 173353, 53059, 209328, 94141, 15574,
    203550, 48360, 1659, 28377, 1594, 54048, 30181, 100866, 55866, 230644, 114359, 12073, 78059,
    290829, 226725, 43189, 121981, 114242, 28575, 156568, 307532, 57986, 118173, 147511, 147562,
    236260, 15299, 186179, 121721, 12877, 236337, 43058, 261754, 181977, 313388, 113948, 233436,
    332615, 233574, 290538, 326928]
private theorem eq38 : m34 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, -7, 8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [9061]
private theorem eq39 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, -1, 4) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat := [9061]
private theorem eq40 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, -3, 4) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R03.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,3,4) (1,1,0) R03.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,1,4) (1,1,0) R03.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,7,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,5,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,7,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,5,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,3,4) (1,1,0) R03.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,3,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,1,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,3,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,1,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,1,4) (1,1,0) R03.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,-1,4) (1,1,0) R03.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,-3,4) (1,1,0) R03.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done18 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,-1,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,-3,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-1,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-3,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-1,4) (1,1,0) R03.union m14 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,-5,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,-7,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-5,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-7,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-3,4) (1,1,0) R03.union m14 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done27 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,1,2) (1,1,0) R03.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done30 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-1,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-3,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,-1,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,-3,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done29 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-1,4) (1,1,0) R03.union m28 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-5,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-7,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,-5,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,-7,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done34 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-3,4) (1,1,0) R03.union m28 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done39 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,-1,4) (1,1,0) R03.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,-3,4) (1,1,0) R03.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done28 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done34
    done39 done40
private theorem done0 : Certified 19 29 dirs19 dirs29 (1,2,4) (0,0,1) (1,1,0) R03.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done28

theorem complete : Certified 19 29 dirs19 dirs29 (1,2,4) (0,0,1) (1,1,0) R03.union 0 :=
  done0

end Sun273568.Quad.Geo6.R03.PosZ

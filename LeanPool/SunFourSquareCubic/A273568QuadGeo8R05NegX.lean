/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R05Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R05.NegX
/-- Packed bitset 0 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask0 : Nat := sunMask% [
  "g291/bff8c90f3dd57f5cc44ff8c98f3bf22ffcc64f59c54f18c58ff9f1ff19dddf9cd23f3dc74f5fdf5f3",
  "acf8f9ac03f58d10f19dfff18c02f9g12/dddfff8c83f1ffffffbbfbff88f01f99171f980011ffffffff40",
  "19ccf455884c1188d01f9f1f518c8fd98b63119fd411f9fd9b88b8998803f9990091aa2233988211881159",
  "aaa7f3eeffff8aa151fb713fbbfbg14/b9ff1fa8581fb8011fffffffa8409fac503fbf3f5fac8f9fab273f",
  "ba545ff9f11fb9bb9fa883fffd44ffaa22ffa9231fa8095faa263fffdfffa8895fbb733feefffffe7677ff",
  "ffffec6c5ffd5cdffcf4ddfc64d5ec4457ecf67fff7ff7eccdfdg13/df557efecdfec4fffef66f7fd5f55e",
  "c4655ec4555eeeeffefdfdfeccdddff7575eeffff881193df17f5cc4455c81c13990019cc7c5f894811885",
  "09f9fbfd9888d99f92b11d85611f9f113a8f89b880bf1ff029189001188a211880ff1aa2f33dddffffffff",
  "f9971f1fbffff993ff3993ff7991ff3df5ff7991ffbdd7ff79d5ff3995fffbf3ff3bb9ffb993ff399dff3f",
  "9fff399bffb99fffb995ff7991ff7f91ff3991ff3fb3ff3dddfff999ff3997ff3fefbfbae3233ff3737bff",
  "333aebabbfe667feeeeffae6233aef2ffbf3f73feaefbg15/77faebabfae6ff7af2fbbaea6f3ae2273ef67",
  "77af263beeffffbfa3fbffffffbbfbff99f15f99f75f99f17f99f95f99f37fdff55f9ff15f99ffdf9fff5f",
  "99fddf99fb5f99f55ffdf55fddf9df99f3ff99f1df99f15fb9f35f99f55fbbf77fdffffffbf37f99f57faa",
  "fbfbfffffff91715a88a99ffffffb80299ec6655a84211a8521fff1f53a8ae9ff92391b85e11f9fbffa8ba",
  "99ef67ffbf1399af0251aa0f1fef4f55aaf633ecdfdfacc351b97331aafbff8f9013fd1717cc0113883a13",
  "98041bcc6f77cc445799795f9f1f53aaaebbf923939fd4f3f9ff1388af9b880bf3ffffff8800138a02339f",
  "11f3aaaebffcdfdff8815f9f713faefbfbfef2339d5715fc4013ac5a13fd5199cc6f55ccf0f1fe76ff9fdf",
  "ff8ccd998de3119f5419fff1538cecf98c43f18d40998cc8998c4211ffffffae6633ccdfdfffffff9f7131",
  "fffffffb3bb3fffffffb3b33fbbbbfff3b3bff7f77fbfb33fbfbbfffbf73ffffbbfb3b33ff7f77fbfb33ff",
  "fffffb3ff3fb3fb3fb3b33fb3b33fb3b73ff3f33fffffffbfb73fb7f33affbfbf9115ff917f58800518f18",
  "f3ffffffccecfdc8405588d05f9fff5188fcd9f92b5f9f5459f9f153ccecdd9997f38920d1aa1051aa2273",
  "f80951aaf677ccdfff88c551bf7171fag11/91f15f9ff15f81f17f8fffdff6f75fcff15f85fffff5f55fff",
  "ffffd6f57f8df1ff9ff17faafbfffffffff1f95fc4fd5f80f15f80f55fa2f37fcffdff88f55g12/dfd557d",
  "ff755dfd555dfdf57dff55dfff555dfd555dff55fdfdf55fffffffff777dfd555fffd57ffffdddfdffdffd",
  "5d5dfd555dfdf55dfd55dfff777ffffffdfddfdffffffaffffb8ff033ffffffaff23b8ff833fff139cff47",
  "58ff031ffffff9fff71cffcfd8ffbf1bff673fff333ffffff8ff3ff8fffbf9fff31afff31fffffffff637c",
  "fffff8ff1719ff131baffff881f17ffffffcccf55ed5f57bfff7fce6f55984f1d995f1ffffffff88fff896",
  "f15d85f17fdff57c8af9f888ffdfd4fd58f9ff5880ff5980ff5aa2f37ccffdf888fd5997f35ffffffcd5c5",
  "7dddfdfcd4477ffffffdd545fcd645fdd7577ddf55fdfff77cdcfdfdd6777dd5457fdf557cdecdfcdcfffc",
  "df4d7ef6677cdc657cd4557ffffffefffffcfc557dd757faafffb89f03f99f735f8f93f88f83bbff23bccf",
  "47588f03f88f8bfbfff738afcf98bf37198f631ffffff8ff8ff99f3f1fdfff7aafa3389f2b188f171eaf63",
  "3cdffffbef373g12/881813d91f15a808f3g12/cc6c5588481ff8f91fbf3f73888c99ffffffd85c1ffbfdf",
  "388a8998f9bf98928918f0811890a11ac4957ffffffccdfdf8889f1997931feffffba3273bb37f7fe6677f",
  "a3a73ba2f7bffffffba6a73bafaffbf3f73baaefbbb2373bb7677fbff77bafafbbb3ff3bb23f3ba2277bb3",
  "777baa373ba26f3g12/bbfbfbfefbfb88f0139ff7f5aaf23399fffbfaf23bccf45fffffff88f11fdfff5d8",
  "aff9d99f31198f411fdf55fcefcfd98f3f1ffffff98f113aaf23388f9d9ffffffccffdf88f15199f331aaf",
  "bfbac9273999715f8801188981f988419ffffff98c011f8d99fdfbf5f888c998ba3f1fffffffdf55788a89",
  "98f9ff1ffffff8c805f8882f1888151aaa633g12/9bf131aafffb889f9b995f15891f51881f13g12/cc4f5",
  "5895f1fbf3ff3eaafbf892f11995f11fbffb3c8ffb9881ff1cf4fd5cc4f55ffffff880f51aa2ff3efdfdf9",
  "9ffdff97f3fffffffaa72f3bb77f7abfefbaa7af3bae2fbee66f7bbf3f3aaffffbf7ff3aaeffbab63f3ba7",
  "6f3fbf7f3eaeafbfaf3f3af62f3aaf3ffaae6f3be63f3aa66fbefffffaae3f3bbf3f3feffffed565fdd5f5",
  "fcc5fffcc5e5ffc465fcc66dfcc6e5fcf5f5fdf7f5fcecedfcd675fdc565ffdf75fccfedfccffffcd4edfd",
  "cefdfdd5f5fcc475fee667fffffffccc75fdd777feefffffc74f7dd77f5cc6cf7ccfcf7dc64ffffffffcc6",
  "4fdcc76ffffffffcceffdcd67f5fe76fffdfdf7ccecfdcc77f5cd64f5df75f5cc66f5dd75f5ff77f7eefff",
  "ffdf7f5ddf5f5eeffffbb373fbb3f3ffb373fbf7f3fba263fff777faa663faa773fbfbf7faaaebfef67ffb",
  "a763fffffffaafebfaa67ffab26ffaaa67faa26bfaf277fffffffeeffffaaaf7fbb773f"]

/-- Packed bitset 1 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask1 : Nat := sunMask% [
  "g288/bffbfb8c10f3dd57f5cc44ff8c18f3be22fbcc64f58c40f18c50ff9f1ff19d9df98d23f1dc54f5fdf",
  "1f38ca8f98c03f18d00f19dfff18c02f1g12/dddfff8c81f1ffffffbbfbfb88f01f99171f880011ffffff9",
  "f0019cc645588401188501f9f1f51888c998923119f5411f9f99b88a8998803f1890091aa2233880211880",
  "151aa26f3eeffff88815199713fbbfbg14/b9ff1fa8181fb8001fffffffa8401fa8501fbf1f5fa88c9fab2",
  "33fb8541ff9f11fb9b99fa803ffed44dfaa22ffa8021fa8015faa263ffddfdfa8815fbb733feeffffee767",
  "7ffffffec445fec5c57fcf45dec6455ec4455ec545fff7f77ecccddg13/df557ececddec47ffef66f7fd5f",
  "55ec4655ec4555eeeeffecdfdfeccdddfd7575eeffff8810139917f5cc4455881813980019cc645f884011",
  "88501f9f9fd9888c99f92311985411f9f11388a8998803f1f90091880011880211880ff1aa2f33dddfdfff",
  "ffff9971f1bbfffb991ff3991ff7991ff3dd5ff7991ffbdd7ff7995ff3995fffbf3ff3999ffb993ff3995f",
  "f3f9fff399bffb99fff3991ff3991ff3991ff3991ff3bb3ff3dddfff999ff3997ff3aefbfbae3233bf3737",
  "bf3333aebabbfe667feeeeffae6233ae72ffbf3f73aeaebbg15/777aeaabbae23f3af2fb3ae22f3ae2233e",
  "e6777ae2633eeffffaea373ffffffbbfbff99f15f99f75f99f15f99f95f99f15fddf55f99f15f99ff5f9ff",
  "f5f99fddf99f35f99f55ffdf55f99f9df99f3ff99f1df99f15f99f35f99f15fbbf77fddffdfbbf37f99f17",
  "faafbfbffffffb91715a88a99ffffffb80219ec6655a84211a8521fbf1f51a88e9fa92311b85611f9fbfba",
  "8aa99ee67f7b91391af0211a80f1fec4755aaf633ecdfdfa88351b97331aafbfb8f1013991717880013881",
  "81398001bcc6f57cc445799511f9f1f53aaaebbf923139f54f3f9ff1388af9b8803f3ffffff88001388021",
  "39911f3aaaebbccdfdff8815f99713faefbfbae72339d5715fc40118c58139d5119cc6f558cf0f1ee767f9",
  "fdfdf8ccc998d63119c5411fdf1138ce8f98c43f18d40918cc8998c4211ffffffae6633ccdfdfffffff9d7",
  "131fffffffb3b33fffffffb3b33fbbbbbfb3b3bff7f77fb7b33fbfbbfff3f73fbbfbbfb3b33ff7f77fbfb3",
  "3fffffffb3bf3fb3bb3fb3b33fb3b33fb3b73fb3f33fffffffbbb73fb7b33aafbfb99115f9917f58800518",
  "f18f3ffffffccecdd88405188505f9fff5188fcd9f9235f9f5451f9f153ccecdd9913f18900d1880051aa2",
  "273f80151aaf673ccdfdf888151997171fag11/91f15f8ff15f81f17f8fffdfc6f55f8ff15f85fffff1f55",
  "fffffffd6f55f85f1ff9ff17faafbffffffff90f95fc4f55f80f15f80f55fa2f37fcdfdff88f55g12/dfd5",
  "57dfd755dfd555dfdd57dfd55ddff555dfd555dfd55fdfdf55fffffffff777dfd555fff557dffddddfdffd",
  "dfd5d5dfd555dfd755dfd555fff777ffffffdfddddffffffaffbfb8ff033ffffffaff2338ff8339ff039cf",
  "f4758ff031ffffff9fff71cffcfd8ff3f1bff633fff133ffffff8ff3ff8fffbf8fff318fff31ffffffaff6",
  "33cfffff8ff1719ff131aaffff881f17ffffffcc4f55cc5f57baff3fcc6f55884f15995f1ffffffff88ffd",
  "892f15985f15fdff5788af9d888ffdcd4fd58f0ff5880ff5880ff5aa2f37ccdfdf888f55997f35efffffcd",
  "5457dddfdfcd4457ffffffdd445fcd6457dd5557dd555fdf5f57cdccdfcd6757dd5457fdf557cdecdfcdcf",
  "ffcdf4d7ef6677cd4657cd4557ffffffefffffcdc557dd7577aafbfb88f03f99f735f8f03f88f833baf23b",
  "ccf47588f03f88f8bfbfff7388fcb989f33198f431ffffff8ff8bf99f3f1cdfff5aaf23388f23188f171aa",
  "f633ccffffaaf373g12/881813991f158808f1g12/cc6c5588481ff8581fbf3f73888c99ffffff985c1ff9",
  "f9f388a8998f8bf98908918f0811880a11880951ffffffccdfdf8889f1997931feffffba3273bb3777fe66",
  "77ba3a73ba2f7bffffffba6273bafaffbf3f73baaefbbb2373ba7673fbf373baaafbbb33f3bb22f3ba2273",
  "bb3373ba2373ba2673feg10/bbfbfbaafbfb88f01399f7f5aaf23399f9f3baf23bccf45fffffff88f01fdf",
  "ff5588fc9989f31198f411fdf557ccfcdd88f3f1ffffff88f011aaf23388f9d9ffffffccffdf88f15199f1",
  "31aafbfb889013999715f8801188981f988019ffffff88c011f8d89f9f9f5f888c9989a3f1fffffffdf557",
  "88a8998f83f1ffffff88801f8882f1888151aaa633g12/99f131aafffb889f9b991f15880f11881f13g12/",
  "cc4f55885f1fbf3f73aaafbb892f11985f11fbff3388af99880ff1cd4fd5cc4f55ffffff880f51aa2ff3cc",
  "dfdf999f5f997f3fffffffaa72f3bb77f7aaeafbaa7af3ba62fbee66f7bb73f3aa7fffbf7ff3aaeefbab63",
  "f3ba76f3fbf3f3aaeafbaa63f3ab62f3aa62ffaa62f3aa63f3aa66f3eeffffaae3f3bb73f3eeffffcc565f",
  "dd575fcc46ffcc5e5fdc465fcc665fcc465fcc565fdf5f5fcccedfcd675fdc565ffdf75fcceedfccf7ffcd",
  "46dfcccedfdd575fcc475fee667fffffffccc75fdd777feeffffcc74f7dd77f5cc64f5cc7cf7dc64fdffff",
  "ffcc64f5cc74ffffffffccecfdcd67f5fe76f7fdf5f7ccecfdcc67f5cd64f5dd75f5cc66f5dd75f5ff77f7",
  "eeffffddf5f5dd75f5eeffffbb373fbb373fbb373fbb3f3fba263fff777faa663faa763fbf3f7faaaebfef",
  "677fba763fffffffaaaebfaa27ffab26bfaa263faa263faa277fffffffeeffffaaa77fbb773f"]

/-- Packed bitset 2 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask2 : Nat := sunMask% [
  "g291/bff8c10f3dd57f5cc44ff8c18f3bf22ffcc64f59c54f18c50ff9f1ff19dddf9cd23f3dc74f5fdf5f3",
  "acf8f9ac03f58d10f19dfff18c02f9g12/dddfff8c83f1ffffffbbfbff88f01f99171f980011ffffffff40",
  "19ccf45588441188501f9f1f518c8fd98b63119f5411f9fd9b88b8998803f9990091aa2233980211881159",
  "aa27f3eeffff8aa151fb713fbbfbg14/b9ff1fa8581fb8011fffffffa8401fac503fbf3f5fac8f9fab273f",
  "ba545ff9f11fb9bb9fa803fffd44ffaa22ffa9231fa8015faa263fffdfffa8815fbb733feefffffe7677ff",
  "ffffec645ffd5c5ffcf45dfc6455ec4457ecf67fff7ff7eccdfdg13/df557efecdfec47ffef66f7fd5f55e",
  "c4655ec4555eeeeffefdfdfeccdddff7575eeffff881113df17f5cc4455c81c13990019cc745f894011885",
  "01f9fbfd9888d99f92311d85611f9f113a8f89b8803f1ff0291890011882211880ff1aa2f33dddffffffff",
  "f9971f1fbffff993ff3993ff7991ff3df5ff7991ffbdd7ff79d5ff3995fffbf3ff3bb9ffb993ff3995ff3f",
  "9fff399bffb99fffb995ff7991ff7f91ff3991ff3fb3ff3dddfff999ff3997ff3fefbfbae3233ff3737bff",
  "333aebabbfe667feeeeffae6233ae72ffbf3f73feaefbg15/77faebabfae6ff7af2fbbae26f3ae2273ef67",
  "77af263beeffffbfa37bffffffbbfbff99f15f99f75f99f17f99f95f99f37fdff55f9ff15f99ff5f9fff5f",
  "99fddf99f35f99f55ffdf55fddf9df99f3ff99f1df99f15fb9f35f99f55fbbf77fdffffffbf37f99f57faa",
  "fbfbfffffff91715a88a99ffffffb80219ec6655a84211a8521fff1f53a8ae9ff92311b85611f9fbffa8ba",
  "99ef67ffbf1399af0251aa0f1fef4f55aaf633ecdfdfacc351b97331aafbff8f1013fd1717cc0113883a13",
  "98041bcc6f77cc445799715f9f1f53aaaebbf923139f54f3f9ff1388af9b8803f3ffffff8800138a02339f",
  "11f3aaaebffcdfdff8815f9f713faefbfbfef2339d5715fc4013ac5a13fd5119cc6f55ccf0f1fe76ff9fdf",
  "ff8ccd998d63119f5419fff1538cecf98c43f18d40998cc8998c4211ffffffae6633ccdfdfffffff9f7131",
  "fffffffb3b33fffffffb3b33fbbbbfff3b3bff7f77fbfb33fbfbbfff3f73ffffbbfb3b33ff7f77fbfb33ff",
  "fffffb3ff3fb3fb3fb3b33fb3b33fb3b73ff3f33fffffffbfb73fb7f33affbfbf9115ff917f58800518f18",
  "f3ffffffccecfdc8405588505f9fff5188fcd9f9235f9f5459f9f153ccecdd9917f38920d1aa1051aa2273",
  "f80151aaf677ccdfff88c551bf7171fag11/91f15f9ff15f81f17f8fffdff6f75fcff15f85fffff5f55fff",
  "ffffd6f57f85f1ff9ff17faafbfffffffff1f95fc4f55f80f15f80f55fa2f37fcffdff88f55g12/dfd557d",
  "ff755dfd555dfdf57dff55dfff555dfd555dff55fdfdf55fffffffff777dfd555fff557ffffdddfdffdffd",
  "5d5dfd555dfdf55dfd55dfff777ffffffdfddfdffffffaffffb8ff033ffffffaff23b8ff833fff139cff47",
  "58ff031ffffff9fff71cffcfd8ff3f1bff673fff333ffffff8ff3ff8fffbf9fff31afff31fffffffff637c",
  "fffff8ff1719ff131baffff881f17ffffffcc4f55ed5f57bfff7fce6f55984f1d995f1ffffffff88fff896",
  "f15d85f17fdff57c8af9f888ffdfd4fd58f1ff5880ff5980ff5aa2f37ccffdf888f55997f35ffffffcd545",
  "7dddfdfcd4477ffffffdd545fcd645fdd7577ddf55fdfff77cdcfdfdd6777dd5457fdf557cdecdfcdcfffc",
  "df4d7ef6677cd4657cd4557ffffffefffffcfc557dd757faafffb89f03f99f735f8f13f88f83bbff23bccf",
  "47588f03f88f8bfbfff738afcf98bf37198f631ffffff8ff8ff99f3f1fdfff7aaf23389f23188f171eaf63",
  "3cdffffbef373g12/881813d91f15a808f3g12/cc6c5588481ff8f91fbf3f73888c99ffffffd85c1ffbfdf",
  "388a8998f9bf98928918f0811890a11ac4957ffffffccdfdf8889f1997931feffffba3273bb3777fe6677f",
  "a3a73ba2f7bffffffba6273bafaffbf3f73baaefbbb2373bb7677fbff77bafafbbb3ff3bb23f3ba2277bb3",
  "777ba2373ba26f3g12/bbfbfbfefbfb88f0139ff7f5aaf23399fffbfaf23bccf45fffffff88f11fdfff5d8",
  "aff9d99f31198f411fdf55fcefcfd98f3f1ffffff98f113aaf23388f9d9ffffffccffdf88f15199f331aaf",
  "bfbac9273999715f8801188981f988419ffffff98c011f8d99fdfbf5f888c998ba3f1fffffffdf55788a89",
  "98f9ff1ffffff8c805f8882f1888151aaa633g12/9bf131aafffb889f9b995f15891f51881f13g12/cc4f5",
  "5895f1fbf3ff3eaafbf892f11995f11fbff33c8ffb9881ff1cf4fd5cc4f55ffffff880f51aa2ff3efdfdf9",
  "9ffdff97f3fffffffaa72f3bb77f7abfefbaa7af3ba62fbee66f7bb73f3aaffffbf7ff3aaeffbab63f3ba7",
  "6f3fbf7f3eaeafbfaf3f3af62f3aaf3ffaa66f3be63f3aa66fbefffffaae3f3bbf3f3feffffed565fdd5f5",
  "fcc5fffcc5e5ffc465fcc665fcc665fcf5f5fdf7f5fcecedfcd675fdc565ffdf75fccfedfccffffcd46dfd",
  "cefdfdd575fcc475fee667fffffffccc75fdd777feefffffc74f7dd77f5cc64f7ccfcf7dc64ffffffffcc6",
  "4fdcc76ffffffffcceffdcd67f5fe76fffdf5f7ccecfdcc77f5cd64f5df75f5cc66f5dd75f5ff77f7eefff",
  "ffdf7f5ddf5f5eeffffbb373fbb3f3ffb373fbf7f3fba263fff777faa663faa773fbf3f7faaaebfef67ffb",
  "a763fffffffaafebfaa67ffab26ffaa267faa263faf277fffffffeeffffaaaf7fbb773f"]

/-- Packed bitset 3 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask3 : Nat := sunMask% [
  "g297/dfffffffdfffffffff9g11/dfdfffffffff9fffffffdfffdfdg11/dfffffffff9fdg47/dg26/cab9g",
  "15/dg10/dg23/ddf9ffffbbfff8ffff8g24/bffffbg11/eg37/bg33/9fbfffffbg11/bfffbfbfff9g23/bf",
  "ffffbfbfffffffff9fffffffbg153/dg18/eg11/dg11/8ffffffddff8fffffbb9g22/bg10/ca9dg14/bg41",
  "/dg29/7fffff7g47/dg29/dfffff7g162/7fffffbfffffbg53/7g11/7g11/bg185/bg17/bbffffbg22/7bf",
  "fff7fffffffbfff7bbg11/bfffffbffffbg11/bg18/bg184/bfffffbg37/bff3bg11/bfbffffffff3g12/b",
  "bbffffffff3bffff3fbg10/bfbfffffbg20/dg20/dffffffffdffffffffdfffffdffffffffd7fdfff7ffff",
  "fffdffd7g10/dffdg20/dfffffdg23/7fdfffffdfff9g47/dfffffffbg21/cfdfffffffffafffff2g11/cg",
  "17/d5ffffffdfffdfddffdfdg10/5fdfffffffff5ffffdfdg15/d5g12/dg15/dg29/dg18/cg11/afbfffag",
  "11/4g19/dfffffffffbg37/bg27/9fffff7fbg20/dfddff5fdg21/7f9fffffffff9fffff7f9g15/bfbfff9",
  "ffdg20/3g17/bg71/eg12/eg10/efffffeg11/eeg10/6g18/7g17/5g17/dg23/9bg10/dfdfffffffff7f9f",
  "ffffffff9fffff7f9fffffffffbbbg27/3fbg15/eg10/eag17/eg11/bbg11/bbffffffff7efffffffbfffe",
  "fffffffbffffffffebbbffffffffeg17/ebfbff7bfbfffffffff6g10/eeffff7g24/eg11/effffeg18/eg5",
  "9/bg17/bg29/1g13/dfff7fffffcfdfffffffffdfdfffbg23/bg17/5fdfff7g11/effffd7dfffdeddffded",
  "g23/dfffffdfffefffffe7g18/ddffdffdffffffffceg10/efffffeg29/dfffff7g11/3fbg21/dg11/bfbf",
  "ffafbfff7g13/bfff1g11/dg23/dg312/6g58/e7ffff76g11/eg28/7g24/7g11/7ffff7g47/efffff67fff",
  "f7eg40/6g27/"]

/-- Packed bitset 4 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask4 : Nat := sunMask% [
  "g305/dg23/dg47/dg75/af9g26/dg32/bfffag46/eg73/bg59/bg17/bg172/eg30/dfffcg30/bg10/cf9g8",
  "7/7fffff7g47/dg29/dfffff7g162/7fffffbfffffbg53/7g11/7g197/bg17/bbffffbg22/7fffff7fffff",
  "ffbg17/bfffffbffffbg221/bg53/bg10/7g29/7g12/bg58/dffffffffdfffffdg15/7fffffffdfff7g10/",
  "dffdg20/dfffffdg23/7fdfffffffffdg79/dg15/6g11/eg35/dg12/7g11/7ffffdg77/dg32/bfffeg11/6",
  "g95/bfffff7fbg52/bg35/bg264/dg29/dg339/bg17/bg29/7g13/dfff7g19/dfffbg43/dfff7g160/7g13",
  "/bg21/dg13/bfffffffff7g13/bfff7g11/dg23/dg372/7g17/eg53/7g16/7g47/eg11/7g69/"]

/-- Packed bitset 5 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask5 : Nat := sunMask% [
  "g315/bg13/dg35/dg11/dg75/afbg26/dg26/9fffffbfffbffffeg41/eg73/bfffffbg53/bfffffffffdg1",
  "80/eg23/effffffdfffdfffffff9g22/bg10/cfdg616/bg17/bbffffbg22/7fffff7g11/7fbg11/bg10/bg",
  "30/bg184/bg46/7g12/bfbffffffff7g14/bg14/7fbg10/bfbfffffbg41/dffffffffdffffffffdg15/7fd",
  "fff7g11/7g10/dffdg20/dfffffdg23/7fdfffffdg83/dg15/7g11/eg25/dfffffdfffdfdg10/7fdffffff",
  "fff7ffffdfdg16/7g28/dg62/bfffeg11/7g67/bg33/7fbg26/dfdg23/9g15/7f9g17/bg264/dfffffffff",
  "7f9g17/9g39/bfbg297/bg17/bg29/7g17/7fffffffdg11/dfffbg47/7g160/7g35/dg13/bfffffbfff7g1",
  "7/7g11/dg23/dg372/7g17/eg118/eg11/7g69/"]

/-- Packed bitset 6 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask6 : Nat := sunMask% [
  "g329/dg17/dg17/dg11/dg75/ef9g26/dg23/dffdfffffbffffffffbg29/bg11/eg71/bfbfffffbg51/bfb",
  "fffffffff9fffffffbg172/eg30/ddff9fffffff9g33/cfdg15/bg71/7fffff7g47/dg29/dfffff7g457/b",
  "g27/7fffff7g25/bg297/3g13/bfffffffff3fffff3g62/dffffffffdffffffffdg14/dffffff7fffffffd",
  "fff7g10/dffdg26/dg23/7fdfffffdfffbg77/eg11/afffff2g11/eg25/dffffffdffdg12/7fdfffffffff",
  "7ffffdfdg29/dg45/dg32/bfffeg31/dg81/7fbg22/ddg28/bg17/bg17/bffffffdg269/dg17/9g39/7fbg",
  "27/eg30/bg11/bfffffffff7g20/bffffffffefbbffffffffeg20/bff7ffbg21/eg29/eg11/eg23/eg133/",
  "dg11/dg47/dg164/7g11/bfbg21/dg11/bfbfffffbfff7g13/bfff7g11/dg23/dg372/7g46/7g24/7g16/7",
  "g54/7ffff7g41/6g27/"]

/-- Packed bitset 7 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask7 : Nat := sunMask% [
  "g305/dfffffffff9g11/dfdg35/dfffffffffdfdg75/afbg15/dg37/9ffffbbfff9g46/eg73/bfffffbg11",
  "/bg41/bg190/eg11/dg11/dffffffdg10/bbg22/bg10/ef9g340/7fffffbfffffbg53/7g11/7g215/bbfff",
  "fbg22/7fffff7fffffffbffffbg12/bg10/bg30/bg190/bg37/bg15/bfbffffffff7g13/bg15/7fbg10/bf",
  "ffffffbg59/dg21/7g11/7g13/dg50/7fdg65/bg23/dg27/eg18/5g13/dg15/5g11/5g101/cg11/efffffe",
  "g11/4g67/bg27/dfffff7fbg26/7fdg23/9g17/bg135/eg23/efffffeg11/eg91/bg12/dg11/dg17/dg10/",
  "bbg327/bg17/bg29/7g13/dfff7fffffffdfffffffffdfdfffbg41/dfdfff7g11/efffff7dffffeddffffd",
  "g23/dg16/7g19/dfffffdffffffffeg67/bg35/bfffffbg370/6g59/7ffff7g66/7g11/7ffff7g59/7g69/"]

/-- Packed bitset 8 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask8 : Nat := sunMask% [
  "g294/dcf6ffffffffdcfeffdffeffffffffdffffddcf6fdg12/ddg11/cf6fdfdf7fffcfffdfff7fdffffff",
  "dfffffdcf6fdg13/dg16/bg11/9ff7ff9ffafbffffffff5fffeffffd8f5ef9cff2ffffffff8fffff8f6ff9",
  "ffd6f9fffffb9fffffcf47f9bfffffafebfb9fcaf98ffbf9eg11/afebfbff7fffbg18/bg22/ab6fbfff7fb",
  "fbf7fffafffbfaf6fbg13/bbg16/abefffab6fbfab6ffffbffbffffffffbeg160/8df9ffff7fffcdedffcd",
  "edffdfffffefffff9ca9ffa729fffffdff9ffffff6b9ff8f69ffffffff8fffffa4ffffff3fff9cfdff8e39",
  "ffffffffeffbffdg11/97g451/bfbbfbbbffffffbb7ffffff7ffaa7fbbaf72ffff7ffbaafebfffebbbfa7e",
  "bbffffffafffffef6fffbff3ffafeafbae6fbfef6fffeaffbbffffffbffbfbffffffaeffffaff3bfffffff",
  "feebbfbefabfff7fffeeffffee66ffbb7bffff7fffaafeffff63bffff6fffbffffaaffffeaebffffffffaa",
  "eaffaa7fbffffffffaffbg13/bg12/ef6fffffffffccedffddfdffd5fffceffddecf6fdfef6fffffffffcf",
  "fffcfe7ddffdeddfff7dfcceffdfc47ffddf7ffdddfddccf7ddffffffff7g20/dfffffffbfbbbfffffffbf",
  "bg10/7g10/bfbbbfbfbbffffffbffffbfffffffff7ffffbfbfbfffffffb7ffbfbfffffbfbfbfb7bbbfb7ff",
  "fff7fbbfffffffbfbfbfbffbbg13/dffffccceg14/cffffdccf7fdcedeffdfffffccffffff6fffff56fdff",
  "f7ffccefffddd7fffff7ffefdefdee66fffc5ffdeeffffecffffedcffdg22/9fffffdfffdf9ffbg11/effb",
  "ffe5fffff5fdg14/affbffbfffffeeg16/ecfdffb4f9ffacfdffe7ffffefffffbeg15/dff7ffdfffdddfdf",
  "dfdfdfdfdffffffff7dddfd7dddff7dfdfdfdg10/7g12/dffffffddfdffdfff7ffdfdfffdfdfdddfdfddg2",
  "4/efffffcffafbffffffeffafbdffeffffffffeff7ffdff2f9ffffffdfffffeffeffcffffdfffffffff3fb",
  "ffffffeff3ffdg10/beffffdg21/bf9fffff9feffff8ag10/dfdfdfffdfdg13/9affdf9b5f9ffffffffaff",
  "ff8f7f9g13/eag16/8fdfff9f5g15/eg11/bb7fbffffffffddeffffffdffdcg10/d5ffffff7dffd7ffffff",
  "7dffffffffdffdfff77g15/defffffcffffdf7ffffeeffffc6dffd4fdg20/d7ffffeg10/ddf7fdf8fbg21/",
  "9f3g14/ceg11/8f7f9ffffffcfffffd9f3f9fffffffbfbfbc9fffbc8g10/effffffffbfbg18/ddff9da9da",
  "fbg12/dfffdd894a9ffbfb9fbfffffa9fe9fffffffff5efffbfffbcdeffdcfdbf99bfbff9ffa99f94abdad",
  "4g10/dffffb9dbfbbbfffbffffffbff2fbbff7ffffeeffffffffbf7g11/6afbfffaffffffffbffeg10/77f",
  "fffffffbffffbff7ffbbff3ffbffaffbff7ffbfebffff7ffbg17/bffffffa8fefbbffffdaafefbbdfffffb",
  "g16/aaf7g14/bff7f9f8f7f9fff7fffefffdfbf7ffffffffb8fffbaaf6fff8fff9ffffffedffffa9fffffd",
  "fffdbfffffbcf2ffddffdff9cf999ddbdfd9dfffffffff9fc2bdfadb9fdfffdfbafebfffe3fffffffffdff",
  "ff9ceff9dfdff9ffffff9ccbdf98c2f9fffffffbffbbg12/bbffb9beffff8fff9fbfffbf8dffdf9cg16/cc",
  "6fffdf7fffff7fffefffbf8f7f9ffd7f9g13/cc7fffdfffffccefdfffffff8cefdg13/bdfffffdffbg289/",
  "eefffffff6ffffffffdcfeffffffffdd7fffffffffeef6g14/ccg11/e76fffdffffefffffcc77fdfff7ffd",
  "fffffcceffddd7ffdff7fffeefffffdfffdfdfffdeeffffbbf7bfbfffbffbffffbfffbfff7ffffff7ffaaf",
  "ebfaa77bfbffffffeffffef67g14/aag10/bbf7ffabefffee6fffff6fffffffffeeg16/"]

/-- Packed bitset 9 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask9 : Nat := sunMask% [
  "g294/dcf6ffffffffdcfeffdffeffffffffdffffddcf6fdg12/ddg11/cf6fdfdf7fffcfffdfff7fdffffff",
  "dfffffdcf6fdg13/dg16/bg11/9ff7ff9ffafbffffffff5fffeffffd8f5ef9cff2ffffffff8fffff8f6ff9",
  "ffd6f9fffffb9fffffcf47f9bfffffafebfb9fcaf98ffbf9eg11/afebfbff7fffbg18/bg12/7fffffffffa",
  "b6fbfff7fbfbf7fffafffbfaf6fbg13/bbg16/abefffab6fbfab6ffffbffbffffffffbeg160/8df9ffff7f",
  "ffcdedffcdedffdfffffefffff9ca9ffa729fffffdff9ffffff6b9ff8f69ffffffff8fffffa4ffffff3fff",
  "9cfdff8e39ffffffffeffbffdg11/97g451/bfbbfbbbffffffbb7ffffff7ffaa7fbbaf72ffff7ffbaafebf",
  "ffebbbfa7ebbffffffafffffef6fffbff3ffafeafbae6fbfef6fffeaffbbffffffbffbfbffffffaeffffaf",
  "f3bffffffffeebbfbefabfff7fffeeffffee66ffbb7bffff7fffaafeffff63bffff6fffbffffaaffffeaeb",
  "ffffffffaaeaffaa7fbffffffffaffbg13/bg12/ef6fffffffffccedffddfdffd5fffceffddecf6fdfe76f",
  "ffffffffcffffcfe7ddffdeddfff7dfcceffdfc47ffddf7ffdddfddccf7ddffffffff7g20/dfffffffbfbb",
  "bfffffffbfbg10/7g10/bfbbbfbfbbffffffbffffbfffffffff7ffffbfbfbfffffffb7ffbfbfffffbfbfbf",
  "b7bbbfb7fffff7fbbfffffffbfbfbfbffbbg13/dffffccceg14/cffffdccf7fdcedeffdfffffccffffff6f",
  "ffff56fdfff7ffccefffddd7fffff7ffefdefdee66fffc5ffdeeffffecffffedcffdg22/9fffffdfffdf9f",
  "fbg11/effbffe5fffff5fdg14/affbffbfffffeeg16/ecfdffb4f9ffacfdffe7ffffefffffbeg15/dff7ff",
  "dfffdddfdfdfdfdfdfdffffffff7dddfd7dddff7dfdfdfdg10/7g12/dffffffddfdffdfff7ffdfdfffdfdf",
  "dddfdfddg24/efffffcffafbffffffeffafbdffeffffffffeff7ffdff2f9ffffffdfffffeffeffcffffdff",
  "fffffff3fbffffffeff3ffdg10/beffffdg21/bf9fffff9feffff8ag10/dfdfdfffdfdg13/9affdf9b5f9f",
  "fffffffaffff8f7f9g13/eag16/8fdfff9f5g15/eg11/bb7fbffffffffddeffffffdffdcg10/d5ffffff7d",
  "ffd7ffffff7dffffffffdffdfff77g15/defffffcffffdf7ffffeeffffc6dffd4fdg20/d7ffffeg10/ddf7",
  "fdf8fbg21/9f3g14/ceg11/8f7f9ffffffcfffffd9f3f9fffffffbfbfbc9fffbc8g10/effffffffbfbg18/",
  "ddff9da9dafbg12/dfffdd894a9ffbfb9fbfffffa9fe9fffffffff5efffbfffbcdeffdcfdbf99bfbff9ffa",
  "99f94abdad4g10/dffffb9dbfbbbfffbffffffbff2fbbff7ffffeeffffffffbf7g11/6afbfffaffffffffb",
  "ffeg10/77ffffffffbffffbff7ffbbff3ffbffaffbff7ffbfebffff7ffbg17/bffffffa8fefbbffffdaafe",
  "fbbdfffffbg16/aaf7g14/bff7f9f8f7f9fff7fffefffdfbf7ffffffffb8fffbaaf6fff8fff9ffffffedff",
  "ffa9fffffdfffdbfffffbcf2ffddffdff9cf999ddbdfd9dfffffffff9fc2bdfadb9fdfffdfbafebfffe3ff",
  "fffffffdffff9ceff9dfdff9ffffff9ccbdf98c2f9fffffffbffbbg12/bbffb9beffff8fff9fbfffbf8dff",
  "df9cg16/cc6fffdf7fffff7fffefffbf8f7f9ffd7f9g13/cc7fffdfffffccefdfffffff8cefdg13/bdffff",
  "fdffbg289/eefffffff6ffffffffdcfeffffffffdd7fffffffffeef6g14/ccg11/e76fffdffffefffffcc7",
  "7fdfff7ffdfffffcceffddd7ffdff7fffeefffffdfffdfdfffdeeffffbbf7bfbfffbffbffffbfffbfff7ff",
  "ffff7ffaafebfaa77bfbffffffeffffef67g14/aag10/bbf7ffabefffee6fffff6fffffffffeeg16/"]

/-- Packed bitset 10 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask10 : Nat := sunMask% [
  "g315/eg13/dg33/6fdg11/dfff7g17/efdg45/7fffffafbg17/dffdefffffeg16/6ffffff6f9fffffbffff",
  "ffff6ff9g14/caf9fffffbg14/ebfbg50/efbfff7g13/bfff6fbg53/bfffffffffeg163/dg15/dedg15/ca",
  "9ffff69fffffdfffffffff6f9ffff6g16/eg11/cfdfffebg12/bg15/7g456/bfbg15/7fffffffbfffeg11/",
  "eg11/eg31/bg27/bfbg15/7g11/bbffffbbg21/7fffff7g11/77bffff7g17/bg18/bg53/dfffdfdg39/eg1",
  "7/efffffeg11/dfdfffffdfffffffff7g42/bg23/bbbg11/bffffbg16/bg10/7ffbg11/bfffbfbff7fffff",
  "7fbg10/bfbfffffbg47/dffdg17/7fffff77fdfff7g11/7g10/dffdffffffff7g17/dffdg22/dfffffdfff",
  "ffbg57/eg17/cfdfffdf9fffefffff7g11/eg18/7ffffffdfffffdfffdfdg10/7fdffdfdffff7dfffdg25/",
  "dffffffdg14/dfffffdfddg39/eg11/afbfffeg11/7fffffbf9g15/eg43/bg29/dfffffbg26/dfdg17/dff",
  "f5f9g17/9g39/dg31/bg69/77g16/efffffeg11/effffffeffff6g44/dg27/bg31/9g15/3f9g17/bg21/bf",
  "bg159/6g11/eg22/effffffeg11/eg10/77g77/eg11/efbg53/9g11/dg17/bg11/bg178/dg11/dg41/bfff",
  "ff9g33/efdfffffffffeg324/6g35/eg64/efffff7g36/7g35/eg64/efffff6g27/"]

/-- Packed bitset 11 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask11 : Nat := sunMask% [
  "g453/bg10/5g11/5ffffff6g16/6fffffd6g16/67g10/ebffffdbg22/ebffff7g306/7ffffdeffffdeg16/",
  "dbffff76g16/6bfffff6g16/6ffffff3ffffdffffff3g485/bbbffffffff7ffffff7ffff7fbbfffeffffff",
  "fbffffffffebbfff7g24/3ffffebfbff7g13/bbg27/bbg10/bfffffabg16/7g29/6g29/bg58/dedfffffff",
  "ff5fffffffddfff7g23/7ffffdefdffffdfffffffffeffffff7ffffdfddfff7ddffffffff7g31/bbg20/7g",
  "14/bg11/bg47/bff7fbbg28/bbg20/dg47/6g35/dfffff7fffffdffdg14/cffdg110/efffff7g11/7g11/e",
  "g25/ddffffdg22/7ddg34/dg16/7g12/dfffffddg45/efffffeg11/7fffff7g124/dfdg17/dfff7fbg15/7",
  "g71/7fbg17/dfffcg11/5g11/7ffffff7g16/77g22/eg11/efffffdfdfffdfdg40/7fdg57/7g17/7fdg17/",
  "bg21/bfbg22/dg23/dfffdfdg27/5g31/dfff7fffffdg36/bfbfffffffffeg23/bfbfffeg22/77g16/7fff",
  "fff3fffffafffff7g31/bg11/bfffffffffeg85/bg11/bg33/bg13/bg21/7g23/3g41/bfbg11/bg17/bg10",
  "/dg11/dg81/eg13/dg334/eg10/7g12/7g53/7g22/7g53/7ffffff7g59/7ffffefffff7g33/"]

/-- Packed bitset 12 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask12 : Nat := sunMask% [
  "g294/dg17/dg11/dffffddg34/dg15/7g14/dff7g32/bg17/9ffbg10/dfffefffffdf5fffdffaffffffffc",
  "fffffafffffffd7g16/67g14/dffeff9fffffeg11/bfeg305/dg17/deg16/dbfffff2g16/7bfffff7g16/6",
  "g11/dffffff7g28/7g457/bbg22/bbg16/bfffffbg36/bg16/bbg18/bffffffff7g10/ebbfbffbbg15/77f",
  "fbf7bg16/63fffff7g16/ebg44/bg25/cfdfffffffffdfffcg37/dg17/eg11/dfdfcfffdfffffffff7g42/",
  "bg23/bfbfffbfffffffbffffbg27/7ffbg11/bg14/7ffbg11/bfffffbg18/dfcg15/cfffffdff7fdcfdeff",
  "dfffffefffffff6g24/7g10/dffdeff6fffffffdffffffefffffffdffdg62/dg47/cg11/cfffff7g11/eg1",
  "8/7ffffffdfdfffdfdfffdfdffffffff7ffdff7dfffffdfdfffdg10/7g12/dg29/dfdfffddg24/efffffdg",
  "17/dffeffffffffeff7ffdg11/dfffffeffeffeg41/eg41/dg19/dfdg17/df9f5f9g13/af7fbg33/dfffdg",
  "17/eg11/bf7fbfffffffffdfffffffdg15/dg11/7g23/77g22/eg18/6dfffcfdg42/dg42/cg16/dg15/3f9",
  "g12/dfffffcg11/eg10/bg22/ddfffag19/dff5bdfffffffbfffffafff9fffffffff5ffffffffbffffffff",
  "fbf9g10/99fffeg26/bffffbg15/7fffffeg29/eg11/eg10/77g35/7g53/efbg24/eg58/beg10/9ffffffe",
  "g16/dg144/bfffffffffdfffffffbfffdg37/efffffafffbfff7g17/7g11/efdfffffffafefdg13/bg317/",
  "dg11/dg77/dfffffdg38/7g14/bg21/bfaf77bfbg11/ef67g38/efffffffeg27/"]

/-- Packed bitset 13 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask13 : Nat := sunMask% [
  "g447/7fffffbg22/7ffffff6g16/7fffffd7g16/4g17/dbfffffbg16/ebg51/b7fffff7g19/bg38/bfffff",
  "bfffffbffbffffffffbg161/9g17/dfefffffffffefffffbefffff76g16/7bfffcg11/afffffbcffffffbf",
  "ff9dffffbf3fffffffffefffffdg469/bfbg15/7fffafffbfffeg17/bg29/bfffffafbg13/ag23/effffff",
  "ffbg10/bbffffbbg14/e6fffff7g24/6fffbfffffefffffaebfffffffffbfafffb7fbffffffffag44/dg17",
  "/ddg35/dg11/dg16/ddffffddg37/bffbbg35/bg11/bg14/7ffffbfffbg11/bfbfffffbfffbfb7ffbff7ff",
  "fff7g10/bfffbfffffbg13/dg36/deg16/7fffff56g15/dd7g10/defdff77ffff7g10/dfffffddffdg49/e",
  "g29/efffffbfffffeeg22/bfffffbfffffe7ffffefffffbeg25/dfffffdfffffdg10/7dg10/7dg29/dffff",
  "ffdffdg11/dfffffdfdg40/ag11/afffffeg11/7g41/bg63/efffffag20/dg14/bffffff5f9g17/bg14/ag",
  "56/bg45/7g23/77g16/efffffeg11/eg35/7ffffeg11/df7fdfffbg21/bg29/cf7fdg13/9f3f9g17/bfbg1",
  "9/bfbg159/afbg32/6ffbfffeg22/77g23/bg11/7fffffbg25/bfffffffcfefbfffffffffefbfdg25/7g17",
  "/7fffcfffdfffffffeg17/dfffbg11/bfffffffdg29/dffdfffff99g20/efffffdf9fffffdg10/3fffffff",
  "ffdfffffcfff9g14/cfffffd3fbg10/bg17/bbfeffffffff9fffffbfffffdg20/eg47/eg12/efdg334/eg3",
  "3/eg29/e76fffdg11/c77fdg17/dff7g16/dg17/bg35/bg53/bfffffbg40/"]

/-- Packed bitset 14 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask14 : Nat := sunMask% [
  "g315/bg13/dg17/dfffffffff7fffff7fdfff7fffffffdfff3g17/bg25/dfffffffffbg12/7ffffaf9g17/",
  "dff4f7fffdaffff3ffbg14/dffdfffffbfffbf9ff2bf9g15/affffff79ffbg11/affbfffffffffbg40/66b",
  "fff733fffff7fffbfbfffafbg10/77fffffffffb3g10/ag17/2f3fffffffffafffff733g171/9e9fffffff",
  "ff7fffffca99fff29fffffddff9fffff3f1ffff7fdfffffffffbfbff2ffbffffffff8fdffffadfff7ffdff",
  "bf3bg14/77f9g20/dg17/7fffff5fffff5fffff3g11/3fffffdg11/bg17/9g17/bg11/bfffff7g19/7ffff",
  "fbfffffbg17/3g11/7g59/7g191/99g17/dffff39g10/5fffff9fffff9ffffffdg10/bg18/bffffdfffff5",
  "dffff3bg10/dg10/bg17/bbffffbbg15/7f7fff7b7fff7g11/67fffff7ffffff3fffefffffebg22/7bffff",
  "efbg16/33g17/dfffcfdg15/6g23/dfdfffefffffdg11/efffffeg11/cfdfffffdg52/bg16/7ffffffbfbf",
  "ffbffffbf7bffffbfff3f7g10/b7fffffffff3ffbffffffffbffbfffbffff3f7fff3f3bg11/bffffbbfffb",
  "fbg14/dbdfff9bg13/dffd3fdffd35ffffff9ffffdfffbf5fffd7fdfff37fffffddffb7fbffffffff9fd9g",
  "10/59g14/dfd9g22/dfffffdfffbfbg17/1fff5fffff5f5fffffffff6g13/7fffafbg15/cfdfffffffff8f",
  "5fff2f3fffffffffafdg23/dfffdfddffdfdg10/7fdffd75ffff75fffdf5dfffffffff7fffff7g12/dg15/",
  "dfdfffffdg11/7fffffffffdg36/eg11/7ffffff7dg10/7dfffefffffffdg52/7g12/dfff7g28/dfdg15/d",
  "f7dffff1g15/7f1dg16/bfffbffdffffffff9ffdffffffff3ffdff3f3g15/7f3g53/7fffff7g10/77g11/7",
  "g35/7g22/77g18/dfffffffffag23/eg11/efffff7fdfff7fdfffffffffafffff3f9g41/bg27/ag16/6fff",
  "ff6a7ffffb3fffbf7fffffbfffffffff7ffffffffbfffffffffbfbffffffffafbbfffaffff6f7g15/bffbf",
  "ffbfbg15/7fffffeg22/effffffeffffff7ffffeffffefffff77g11/eg77/ag29/bfffffffdg11/dfffffd",
  "fffffffffefdfffbg23/bfdg23/dg160/5fffffdfffbg17/4fffffdg11/bfbfffaf1fff7fffffffbfffffb",
  "fff3g11/cfdfffffffff0f5fffffffffdfffffffdfffff7g304/7g28/e6ffff77g16/77g17/eg28/7g24/7",
  "g30/bg16/63fff77bfffff7fffbfbfff67ffff77g28/bg11/2f7g25/"]

/-- Packed bitset 15 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask15 : Nat := sunMask% [
  "g329/dg17/dg17/dg11/dg70/7ffffef9g26/dg23/dffdfffffbffffffff7g25/7g15/eg71/bg18/7g10/b",
  "7g40/affffff7g172/dg24/effffffddff9fffffff9g21/ag11/cfdg17/bg69/7g23/dg29/dg35/7g457/b",
  "g27/7f7fff7g18/7ffffff3g33/7fffffffbg41/dg39/dfdfffffffffdg11/efffffeg11/cfdg101/bffff",
  "f7g11/7fffffffff3g23/3f7fff7f7g24/bg14/dfffffbg14/dffffffffdffffffffdg14/d7fdfff7fffff",
  "ffdfff7fbffffffffdffdg26/dff9g22/dfffffffffbg23/5g31/7g21/eg11/af7fff7g11/eg25/dfffffd",
  "dg17/dfffffffff7ffffffddg15/7g12/dg94/7g19/dg11/dg65/dfff7g54/3g17/3g17/bffffffdg11/dg",
  "16/bg71/7g29/7g35/7g23/7g52/eg11/efffffffdfffffdfffffffffefffffff9g41/bg27/eg52/7fffff",
  "fffbg11/bffffffffeffbg29/bfffffbg21/eg29/effffff7ffffeg23/eg127/dg15/efdg214/5ffffffff",
  "fbg23/dg19/3fff7g13/bfff3g11/dfdg21/dg13/7g405/7g24/7g54/bfffff7fffffbfffffffff77g40/6",
  "f7g25/"]

/-- Packed bitset 16 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask16 : Nat := sunMask% [
  "g315/bg13/dg35/dfff7g11/3g71/af9g20/dg29/dffdfffffbffffffff6bf9g15/efffffffbg14/eg53/6",
  "6bfff7fbg11/bfffbfbg10/7g10/bg11/ag17/7fbg15/77bg171/deg16/cafdfffag16/3ffffff7fdg14/2",
  "g11/9g35/7ffdg454/99g17/dffffb9g16/9fffffbffffffdg29/bffffdg11/bbg39/bbffffbbg15/7ffff",
  "f7bffff7g11/6ffffff7g16/ebg23/bffffffbg16/3bg21/dfdg69/eg11/dfdg82/bfbfffbffffbffbffff",
  "bfffbg12/bg10/3ffbffffffffbffbffffffffbfffff7fbbg11/bfffffbg20/dfffffdg14/dfff7fdffdg2",
  "3/d7fdfff7g11/7g10/dffdg26/dffdg28/dfffbg19/bfff5fffff5g11/6g35/cfdfffffffffafffff7g11",
  "/ag25/dfffffdg22/7dfffffdfffffdg53/dg70/7g23/eg77/7g28/dg25/9g15/7fbg33/9g11/bfffffffb",
  "g15/7fbg142/7g19/dfffffffffbg49/dg15/3f9g41/bg27/ag22/6afffffbg22/7ffffffffbfffffffffb",
  "fbg11/bfffeg22/bffbfffbfbg15/7fffffeg22/effffffeg11/eg10/77g89/eg121/dg160/dfffffffffb",
  "g17/6g23/bfbfff7g17/3g13/dfffffffffag360/eg22/7g103/bg17/bfff7fbg11/bfff6fffff7g29/bg1",
  "1/eg27/"]

/-- Packed bitset 17 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask17 : Nat := sunMask% [
  "g329/dg17/dg17/dfff7g11/3g43/dg29/9g22/7fffdg23/dffdfffffbffffffff7bg25/bg68/77ffff7g3",
  "0/7g10/b7g28/6g18/7g172/dg24/effffffdg11/dg21/affbg28/bbg17/9g160/7g29/7g407/bfffffbg1",
  "5/7f7fff7b7fff7g11/6ffffff7ffffff3fffffffffebg23/bffffefbg35/dfffdfdg15/6g25/dg27/eg96",
  "/bg18/bg16/b7fffffffff3g23/bg53/dg14/dfff7ffffd3fffffffdg14/d7fdfff3g10/b7fbg23/bg14/d",
  "ff9g52/3fff5g17/6g13/7g33/bfffff7fbfffffffffeg25/dfffffdg18/dfff77fffff5fffffddg123/7g",
  "23/eg77/7g48/7fffff7g17/7g53/bg71/7fffff7g23/7g58/77g52/eg11/efffffffdfffffdg15/bf9g41",
  "/bg27/eg16/6fffff7ag28/7ffffffffbfffffffffbfbg41/bfffbfbg21/eg22/effffffeffffff7ffffef",
  "fffeg96/eg29/bfffffffdg11/dg21/bg49/dg160/5g27/6g25/7fff7g17/3g23/ag19/dg339/eg127/bg1",
  "7/3fff7fbfffff7fffffbfff6fffff7g41/eg27/"]

/-- Packed bitset 18 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask18 : Nat := sunMask% [
  "g315/bg13/dg17/dg15/7fdg11/dfff3g71/af9g17/dg32/dffdfffffbfffbffff6ff9g23/bg14/eg73/bf",
  "ffefbg53/bfffffffffeg179/dedg22/2ffffffdg11/9ffff7g16/eg11/cfdg17/bg69/7fffff7g17/dg29",
  "/dg35/7g438/bg17/bbffffbbg21/7bffff7g11/77fffff7ffffffbg10/bg22/7bffffffbg39/cfdg41/df",
  "ffeg17/efffffeg11/dfdg58/bg42/bfff7g12/bg10/7ffbg11/bffffffff7fffff7fbbg11/bfffffbg20/",
  "dfffffdg14/dffffffffdffffffffdg14/d7fdfff7g11/7g10/dffdg26/dffdg22/dfffffdfffffbg21/5g",
  "53/cfdfffffffffefffff7g11/eg25/dfffdfdfffdfdg10/7fdfffffffff7dfffdfdg29/dg15/dfdg27/dg",
  "36/eg11/7g97/dfff7g28/dfdg23/9g15/7f9g17/bg268/7fffff7fdg15/3f9g41/bg27/ag29/bbg11/bff",
  "fffffff7ffffffffbg11/bg10/bbffffffffeg20/bfffbfbg21/eg29/eg11/eg23/eg77/bg29/bfffffffd",
  "g17/dg11/dfffbg23/bg234/bfffffbfff7fffffffbfffffffff7g13/dg394/7g17/eg28/7g95/67ffff77",
  "g40/6g27/"]

/-- Packed bitset 19 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask19 : Nat := sunMask% [
  "g302/57f5fffcfffffcg11/4f5ffffffff5dffff7ff7g15/cfdfffff7fffdfdff57f5g14/66fdg14/dg24/",
  "7bfff779ffff8fbg15/dd5ffcffbfff4dfffffffffdfdfff7fbffff5f1ffffbbfff9ffff4ff9g14/ca99ff",
  "fffffff7g10/e9f9g34/bg15/dfffff5fffff7fffffffbfff7fbfff7fffffffbg41/bfffffffffdg20/7g7",
  "1/7g23/dfffff5g23/dfffff7g10/97g15/cdg10/dffffcfffffd49fffffdfffdf9ffffbbg10/5dfffffff",
  "ffcbg10/cf9ffff2f7g10/bfffdg14/7g303/7fffff9fffffdg11/dg23/dfffffbfffff5fffff5g11/3g11",
  "/bfffff3g11/7g41/afbg23/bfffeg11/efffffbfffffeg11/bfbg15/afbg15/6g19/bg10/93fffffffff9",
  "9bfffb9bg20/7ddfff5ff7ffffbbff7bbffffdf3ffff9ffffffbff5bf3ffffffffdbfbff5bbg11/bfffdfd",
  "fffd9g18/b3g10/dffffffbg10/d5fffffbg17/dffffbffffff9fffff3fffff9g16/99ffff95g10/bg40/b",
  "fbfffbg13/7fffffbg17/bff7fffff7ffffffbb3ffffffff7ff3fffffffffbbbff7bf3ffffffff7fbg10/b",
  "fbfffffbffffffffd7ffff5ff5g21/efdffffffffdefffffff5fffeffff7fffff76fffff7g10/d7f7fffff",
  "fffdffdfff7f7g14/dfffffdffdg20/7g13/bg12/7g34/bfffffb7ffeg25/b7ffffffff7g11/eg18/5f7ff",
  "ffddfffddfffffdg10/5d5ffdffffff5dfffdff7g15/5f7fffdd7fffffdffdg11/dfffffdfdg10/7g29/8f",
  "3fffffffffafbfffcfbfffffffff4f5g17/7fffcfdfffffffff6fffff3f3fffffffff3g13/bfffff1g21/d",
  "fdfffffbg28/dg21/5f9fffffffffcfffff7fbfff7fbfffffffffefffffeg41/cfffffffbg63/efffff77f",
  "ffffefffffff7ffefffffeg11/effffffeg28/7g12/5bffff7f5fff9bg16/5f5fffffffffdbg12/dffffff",
  "fff7b1g17/1g15/bb7g21/bfbg161/7ff7ff7g41/7g14/7ff7fffff7g11/7g51/bfffff0f3fffff7fffafb",
  "fffffbg21/5fffffffdfffffdfff7fffffcf1fffffffffdfdfffbg13/bfff2g23/dfffffff3fffffffff6f",
  "7ffdfdffffcddfffddg15/cfffffdfdfffffdg10/7g11/df7fffffdffdff5ffffffffcfffffc6f7fffffff",
  "ff6g28/dfbfffffbg33/dg11/efbfffffbfffffbfffffbfffffffffdg11/cg336/4f7fffffffffdg46/77f",
  "fff76fffffff7fffdfdff77fdg14/6ff5g23/dg15/7ffff7g47/eg11/77g16/77g16/6eg28/7fff"]

/-- Packed bitset 20 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask20 : Nat := sunMask% [
  "g302/7g12/cg22/7dffff7g30/dg77/afbg17/dfffffffffcg25/9ffffbbfff9ffffeg42/bg72/bfffffbg",
  "11/bg41/bg174/7g15/eg23/7ffffffdg10/bbg22/bg10/ef9g36/7g303/7fffffbg47/bg23/7g71/afbg2",
  "7/eg11/efffffbg17/bfbg17/bg57/bbffffb9g21/7fdfff7fffffffbfff7bbg11/bg10/bg11/bg18/bfff",
  "ffdffffdg217/bff7g13/bbffffffff7g13/bbg16/bg18/bfffffffff7g31/dg17/5ffffffff7g12/7g11/",
  "7f7g11/dg50/7g13/bg47/bfffffbg39/7g30/5f7g27/7f7fffffffff5fffffff7g17/7g11/dg63/cf7fff",
  "ffffffefffffeg11/7g19/7g33/3g41/dfffffffbg28/dg23/9fffffffffefffffffbfffffbfffffffffef",
  "ffffeg113/eg20/7ffefffffeg11/eg61/bg18/dg10/bg12/dg11/5g17/5g203/7fffff7g41/7g35/7g51/",
  "bg13/7fffbfbg27/5g13/dfff7fffffff5g15/bg41/dfffffff3g16/dffffedfffffdg23/dfffffdg10/7g",
  "34/eg101/efbg11/bg364/6f7g56/77g13/7fffffdfffffdg57/7ffff7g129/"]

/-- Packed bitset 21 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask21 : Nat := sunMask% [
  "g302/77fdfffcg17/7fdfffffffffdffff7g18/dfdg11/dfff7fdg14/66fdg45/7bffff9g29/4g16/7fbff",
  "ff5g16/cg17/cabg21/ebg58/5fffff7g13/bg53/bfffffffffdg163/dg16/eg16/efffffd69fffffdg10/",
  "bbg33/cf9ffffbg485/bfbg27/eg53/bfbg57/bbffffbbg21/7fffff7g11/7bbg22/bg11/bffff7fbg11/b",
  "g10/bg30/dg17/ddfffffbg22/bffffffdg11/9g16/99ffff9dg10/bg66/bg35/bg11/bg11/bff7ffbg29/",
  "bffffffffdfffff5ffdg23/dffffffffdeg16/7ffffff6fffff7g10/d7g10/dffdfff7g22/dffdg20/7g71",
  "/eg35/7g30/dffffffdffffddfffffdg10/7ddfffffffff5dfffdg18/dfffffddffffffdffdg17/dfdg40/",
  "cg11/afbfffcg11/7g35/6fffff3g11/3g13/bfffffdg21/dg36/dg21/5f9g17/bg63/dfffffffbg69/77g",
  "16/efffffeg11/effffffeg28/7g12/dfffff7fdfff9g19/dg33/7fdg17/9g39/bg166/7g138/cg13/bg27",
  "/5g17/7fffffdfdg33/6g23/dfffffffbg14/dfdfffffdffffddg15/efffffdfdfffffdg10/7g22/dg11/c",
  "fffffc6g48/bg87/eg336/eg11/dg47/7fffff6g13/dfff7fdg17/dg23/dg81/7g34/eg33/"]

/-- Packed bitset 22 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask22 : Nat := sunMask% [
  "g315/eg13/dg33/efdg11/dg75/afbg17/dfffffffffeg16/7ffffffff9fffffbffffffff4g41/ebfbg56/",
  "5g13/bfff7fbg11/bg41/bfffffffffdg163/dg16/eg23/69fffffdfffdffffffbbg33/cf9g17/bg322/7f",
  "ffffbg47/bg11/7g11/7g71/bfbg27/eg11/eg11/eg13/bg15/afbg57/bbffffbbg21/7fffff7g11/7bbg1",
  "1/bg10/bg11/bg18/bg10/bg173/bfbfffbg37/bg15/bfbffffffff7ffbfffffffffbfbg14/7fbg10/bfbf",
  "ffffbffffffffd7g31/dffffffffdffffffffdffffffff7fffff77fffff7g10/d7g10/dffdg20/dfffffdf",
  "fdg20/7g13/bg93/7g11/eg18/7ffffffdfffffdfffffdg10/7ddfffffffff7dfffdg18/7g13/dg14/dg48",
  "/eg11/afbfffeg11/7g53/3g13/bg29/dfffffbg28/dg21/5f9g15/7fbfff7g131/eg23/efffffeg11/eg1",
  "04/dfffffffff7f9g17/9g39/bfbg317/bg27/7fffffffdfffffffff7fffffffdg11/dg63/effffdfdffff",
  "fddffffdg23/dfffffdg10/7g19/dffdffdffffffffcg47/dg41/dg13/bfffffbg11/bfffffffffdg11/dg",
  "336/6g58/77ffff76g77/7g52/eg11/7g69/"]

/-- Packed bitset 23 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask23 : Nat := sunMask% [
  "g302/7g24/6g10/7dffff7g36/7g16/77g48/9g23/ddfffffffffcdg24/bfffffbffffffffeg42/bg36/bg",
  "21/5fffff7g13/bg11/bg41/bg132/7g29/7g10/dg39/d7ffffffdg10/bbg22/bg12/9ffffff7g513/eg37",
  "/bg15/bfbg15/6g19/bg10/dg16/b9g21/7ddfff5g11/7bbg11/bfffffffff5bg16/7g13/bg10/bg234/bb",
  "g11/3g11/bff7ff7g10/bg18/bffffffffdg30/efdffffffffdefffffff5ffffffff7ffffff6fffff7g10/",
  "d7f7g11/dfff7f7g23/dg20/7g71/eg35/7g30/dg41/5ffffdff7g29/dg20/dg42/dg17/eg11/7fdg17/7g",
  "15/6g17/3g19/5g58/dg21/df9g17/bfffffbfffffffffefffffeg126/efffffff7ffefffffeg11/efffff",
  "feg73/dg35/7g17/7g17/7g188/7ff7g41/7g23/7g11/7g57/cg19/bg21/5g17/7fffffff7g33/6g31/3g1",
  "4/dfdg11/dg21/dfdfffffdg10/7g34/efffffc7g11/6g36/bg33/dg25/bfffffbfffffffffdg11/eg336/",
  "eg59/7fffff6fffffff7fffffdfff7fdg17/5g23/dg117/eg32/"]

/-- Packed bitset 24 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask24 : Nat := sunMask% [
  "25ff8aa8998900f08822a2aea2908c88f89aff90ffffffff26f2aaeccdccffffff988c8cca89af889ba8ff",
  "ffffc4c5cf0080c966f6eeffffff8899880ff58f14ff880081a88f8f8821ff88889988f8f888666fee0018",
  "8c00089af03ff8ffffff2a3afa88d98cffffffca98fc89a8a8aebaaaffffff644fcc888fc9444cecffffff",
  "8c9998ff09ff34ffc84c09a8000f88g720/65fffcefbffe44fff8662ffa441ffcd40ffaf49ff8ffffff666",
  "ffecccff8ffffffcc8fff4c0ffaccfff9g12/44cffc644ffcg14/1ff954fff8460ff8440ff8g144/23ff8f",
  "ffffff22f08f26f2af62f08f22faaffff19g13/aaff9fffffffa2f0cfaaf8ffaafa8fffffff66f6ef2bf0c",
  "f66f4cffffffffefdef2ff98f36ffaf22f1af22ff8f23ffaaffffff02ffa8322faa001f8c040f8ef09f9cf",
  "fffff222ffa8acff8ffffff000f8c002fa8889f88ffffff444fcc0f9fc8444fccffffffacdff8ffffff14f",
  "fc8555ffd8f8ff929ff8c88f98cf0f18c22f2fe10f09c44fcceg12/33f3bf8af9fcg12/40f0fc88faadfff",
  "fff4ff4ec8afaec44f5ccfffffffcfdcc0ff1cdg12/44ffcc21ff8aacfb8ff8f89f22f2aa33f3bff0f98ag",
  "12/22f2aa88f988ffffff00f48c00f0a8c8fa8fffffff44f4cf20f0e845f4ccg12/0ff9a954ffcc00f1a84",
  "0ff8c63ffaaefbbaa62f2fa62a2ae6232ae622aaaff32baffffff6a22aaeaebaaffffff6222ae6622aag12",
  "/66e6eee2a2ea6e66eeffffffeabfaafffffff6ffaa6223afeaafaaffffffafbfaa22ffaa223faaffffffc",
  "8cfaef01fbafffffff22fae88cfbcffffff020fafffffffc89fafffffff555ffd22afea444fefffffff889",
  "fa8ffffff94ffa8010fa90f1fa835ff9dffffff02ff8c22f2ae447fccfffffff030fcffffff2f22aecce98",
  "cg18/8aba8cffffff6464ccffffffd464ccfffffff8b98c6ff7ff14ff8f2021ae0f2ffc6fffcccefdcccef",
  "ccce666ee4654fc4e4cceg12/666eeeg12/6644cc4644eccedeccffffffc644cc46c4cc464cecfffffffed",
  "dccff45cd56ffcc4645ec464fcf21fff88f9da8f0f4af2b26aa0414ecfffffff67fffffffff2626aac8cda",
  "8g18/aa9ea8fffffff444ecffffff444fecg12/0f05af35ffb922f7aa40ffa825ff9fa8f99f22f09f2222b",
  "fffffff222abff050bfffffff3232bfaae99fffffff2004ff71f1bfa89ebfffffff64ffdff080dfe66g21/",
  "35ff9f2fa3bf331f9fa1ff98ffffff82f898e66ffea23fbe88089af01898ffffffb22abag13/308dc8029b",
  "f889a98ffffffc64cdc84f8dacf4edcffffff8899998f29999eff98b22fbb800f9835fff9ffffff55f1f96",
  "ef6fff45cfd0f08fbg12/26fffb8ce9fdffffff171ffd0420ffcc9ef9ffffff4545fd44c4fd4444fdfffff",
  "f8c9ff90f03fd34fff9ffffff440ff92fff8ffaf9fa12f18f3373bb0f118e02fd8ag12/2223af8ac9fafff",
  "fff464fce4745ee8a9b8affffff4655ce02f1ca6667eeffffffaabbaf0ff18bffffff4201aa0e8f8ae9ff8",
  "988999908f089fae2ab4df4dd288fcbf89499ffffff6aa2ab88c989ffffff0894fd5f80abg12/4dc4cd888",
  "0c96ef6eg13/0f81891cff894cf5ed488f892fffaaabbbaaaafaaae6e6ee22f2ae222aag13/2222aaaaebf",
  "affffff2222ae22a6aaaebaaaffffffeeeeee26a6eaf6f6feffffffaabbaaaf23af37ffbb6223aa222faaf",
  "fffffccddfce0f8c86676ee4210cc401fcaf01fd8ffffff6233eac8d9c8ffffff7232ee62f2eac89acffff",
  "fff4454fc40bfc85557ddffffffcf9fcffffffff4fff8f011e8411ff875ffddccddcc44f4cc6f6fef4654c",
  "c646ccefc54fcffffffeeeeeeeccdccffffff446ccc4444ecccdecfffffff4444cc44c4fc6e6eeeffffffd",
  "cddccfffffff4ffcc444feccccfcc65ffcc889d8e00f48f2336aa00ff8c080c8af236baffffff2326aaaae",
  "faaffffff0f04cc000fa8g12/4644cf88acc84444ccffffff889d880f0d8914ff88ffffff010fca21ff888",
  "8b98810f0ca2222aaffffff88ac8af0b098ffffff6222fag12/00f08cf020aaccfeccffffff5464cc80a0c",
  "85465ccffffff88b9e84f65cd36ffaa00ffa8002ff8fffffff8d9aff0f0a9fef6eff250fdfceceff111b9f",
  "ffffff3f7bbfccdedg13/804a9f8faa9fffffff454fdf888e9f646edfffffffa99a9ff0fa9fcffa9f113b9",
  "f40fabafff9ccf999c2ff0dc6f62be1f519d8f889efff09cffffff2f23bf8fcf9cffffff8f209cffffffaf",
  "babeffffff5f7fddafaefeef6ffeffffff8f9bfc1f119dffffff4f03bf0f0f9c"]

/-- Packed bitset 25 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask25 : Nat := sunMask% [
  "21ff8888998800f08822a2aa00908c00f88aff90ffffffff22f2aacccdccffffff88888c8888af889a88ff",
  "ffff44c4cf0080c866f6eeffffff8899880ff18f14ff880081a80f8f8821ff88889988f0f888666fee0018",
  "8c00088af01ff8ffffff222afa88c988ffffff8888fc8888a8aabaaaffffff444fcc008fc8444cccffffff",
  "889988ff09ff14ff880009a8000f88g720/65fffcefbffa44fff8662ffa441ffc440ffaf41ff8ffffff666",
  "ffecccff8ffffffcc8fff440ff8ccfff8g12/44cffc444ffcg14/1ff954fff8440ff8440ff8g144/23ff8f",
  "ffffff22f08f22f2af22f08f22faaffff19g13/aaff8fffffff22f08faaf8ffaafa8fffffff66f6ef22f0c",
  "f66f4cffffffffefdcf2ff18f36ffaf22f1af22ff8f23ffaaffffff00ff88222faa001f8c000f8af01f98f",
  "fffff222ffa88cff8ffffff000f8c000fa8889f88ffffff444fcc0f8fc8444fccffffff889ff8ffffff14f",
  "f88555ffd8f8ff921ff8c88f98cf0f08c22f2fe00f08c44fcceg12/33f3bf88f9fcg12/00f0fc88fa8cfff",
  "fff4ff4cc88f8cc44f4ccfffffffcfdcc0ff18dg12/44ffcc21ff8888f98ff8f88f22f2aa33f3bff0f88ag",
  "12/22f2aa88f988ffffff00f08c00f0a888fa8fffffff44f4cf00f0c844f4ccg12/0ff18954ffcc00f1a80",
  "0ff8863ffaaefbbaa62f2fa6222aa6232ae622aaaff32baffffff6222aaeaebaaffffff6222ae6222aag12",
  "/6666ee62a2ea6666eeffffffeabfaaffffff76ffaa6223afeaafaaffffffafbfaa22ffaa222faaffffff8",
  "88faaf01fb8fffffff22faa88cfa8ffffff000fafffffff889fafffffff555ffd22afea444fefffffff889",
  "fa8ffffff14ffa8000fa90f0fa831ff9dffffff00ff8c22f2ae447fccfffffff030fcffffff2f22ae88e98",
  "cg18/88ba8cffffff4464ccffffff4464ccfffffff8b98c6ff7ef14ff8f0021ac0f2ffc67ffcccefdcccef",
  "ccc6666ee4654fc464cceg12/6666eeg12/4644cc4644eccedeccffffff4644cc46c4cc4644ccfffffffed",
  "dccff45cd56ffcc4645ec464fcf21fff88f9da8f0f4af2226aa0014acfffffff67ffeffffff2226aa88cda",
  "8g18/889ea8fffffff444ecffffff444fecg12/0f05af15ffb922f7aa00ffa821ff9fa8f99f20f09f2222b",
  "fffffff222abff0109fffffff2222bfa8c99fffffff2000ff31f1bfa89a9fffffff64ffdff080df666g21/",
  "35ff9f2f23bf311f9fa1ff98ffffff80f898e66efea23fbe80089af01898ffffffa22abag13/0089c8008b",
  "f889a98ffffffc44cdc80f8d8cf4cdcffffff8899998f099994ff98a22fbb800f9835fff9ffffff15f1f96",
  "6f6fff454fd0f08fbg12/26fffb8cc9f9ffffff151ffd0400ff8c9af9ffffff4444fd44c4fd4444fdfffff",
  "f8c9ff90f01f914fff9ffffff040ff92fff8ffaf9fa02f18f3333bb0f118e02f98ag12/2223af8ac9fafff",
  "fff464fce4645ee8a9b8affffff4645ce02f1ca6667eeffffffaabbaf0ff18bffffff0201aa020f8a29ff8",
  "988998908f089faa2ab4cf4cd088f8bf89099ffffff2aa2ab88c989ffffff0880fd0f80a9g12/4cc4cd088",
  "0c96ee6eg13/0f81891cff894cf5ed088f892fffaaaabbaaaafaaa6666ee22f2ae222aag13/2222aaaaebf",
  "affffff2222ae2222aaaabaaaffffffeeeeee22a2eaf6f6eeffffffaabbaa2f23ab37ffbb2223aa222faaf",
  "fffffccddfc40f0c86676ee4010cc401fcaf01fd8ffffff6232eac8d9c8ffffff6232ee62f2eac89acffff",
  "fff4454fc409fc85555ddffffffcf9fcffffffff4fff8f011e8401ff875ffddccddcc44f4cc6f6fee4454c",
  "c444ccef454dcffffffeeeeeecccdccffffff4444cc4444ecccdecfffffff4444cc44c4fc6666eeffffffc",
  "cddccfffffff4ffcc444feccccfcc65ffcc889d8800f48f2226aa00ff8c000c8af236baffffff2226aaaae",
  "faaffffff0f048c000fa8g12/4444cf0084c84444ccffffff889d880f058914ff88ffffff000f8821ff888",
  "8b98800f0882222aaffffff00288af03098ffffff2222fag12/00f08cf020a8ccfeccffffff4464cc00a0c",
  "84464ccffffff88b9884f65cd36ffaa00ffa8002ff8fffffff899aff0f0a9f6f6eff010fdfccceff111b9f",
  "ffffff3f3bbfccdedg13/000a9f8faa9fffffff444fdf888e9f444edfffffff899a9ff0fa9fcffa9f111b9",
  "f00fa9afff9c8f999c0ff09c2f22be1f119d8f889efff09cffffff2f22bf8fcf9cffffff0f009cffffffaf",
  "babeffffff5f5fddafaafe6f6ffeffffff8f99fc1f119dffffff0f01bf0f0f9c"]

/-- Packed bitset 26 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask26 : Nat := sunMask% [
  "fffffffffbfbfffbfbffeafefffffffffafaffdeg11/afffffffeffffffffeefeffcg17/c7ffffc2fbfffe",
  "feg11/ag14/cffeffdffbg10/cffffbdfffefeffffaefff4adg15/7ag17/affffeeefffffefffffffffcff",
  "fffcfcfffceefffffffffdfdfffebg16/dfdg1169/bbffffbbffffffff6feffffffeffffffffeffffffffa",
  "ffffffff6faeff7fffffffebffffffff6ffeffffeaffefeeg11/eg28/affffbag16/abffffeg17/bbffffb",
  "g17/6ffffffeg10/6fffffag23/3g30/eg10/eeeg10/ceg15/6efffffdefffffffff7fffff6ecffffcg10/",
  "efffff6feffffddg16/eg17/ddfffffffffbabfffbfffffaaefffaafff7bfbff7efeffffffff6aefffffaa",
  "g14/6g17/eeffffebeaffeg14/bg11/ag10/bbg32/cfffff5g11/6ffffffffeffffffff6g11/dg11/dffdf",
  "feg17/dffcg11/cffcffdg27/efeff7g12/7g19/eg23/effffffff66feffffffffeffefffffffffbfeg15/",
  "7feg10/cfffffdfffffddfffeg10/deceg14/eeg17/6g12/ccffffffffc6feffd7dfffcfecffffffffdfdc",
  "ffe7efffffffffcffcffdg11/dfeg10/eefff7feg21/66efffffeg23/eg21/efeg15/7g12/7g12/bg11/bf",
  "ffffbg15/5g11/7fbfffffbfffffffff7g29/dg41/5fbfffff9g10/b99ffeffeffffffff4bdaff5ffcg10/",
  "bg15/6afeg11/9ffffffffdffffffefag14/dfd9ffffbffffff8ffffffff5fbbg15/3fdg15/bg41/7fffff",
  "ffdfffffffff7fdg11/dg15/3fffffffdg11/dffffaffffbfafff39ffffbfbff7bafffffcg24/bffffffff",
  "6feeff47eeffdfcaffffffff57fefff3daffefeeg10/effff3abg14/dffbffff8ffffb9bfff3ddg14/efcf",
  "fffffdfffffffffbffffff9g15/c6eg18/dffd2cbfffeeg16/3affffff9ffffffffdf99g10/aaffffbbffe",
  "eeffffeafffefeg16/6affffffbg10/afffe7feffffefffffffffeefeffefeafffefeg14/6feffffffbfff",
  "7ffff7fbbg11/efffbdffffeeeffffffff5fcbff5fdcffffffff73effffbcaffffffff72eefff6eeffffdg",
  "18/affdfdfffffffffdfcg12/cffd7fcff5ff9ffffdg10/7ddffefefff7ffffffecefff6feffffffffeeef",
  "fffffeffffffff7eeffffffcffffdfffffffff6ffcfffefeffeefeg10/ccg14/effcffffddg296/dbaffff",
  "7bbfffeefffffffffeeeg16/7bfffffeg15/46efffffe9ffffffff56fdffcaefffceedffffffffdfedff6f",
  "abffffffffd7fdff7fbbfffffffffbbefff7ddffeabeff7bbfffcafefff6dcffffffff63bfffff9effffff",
  "ff62feg11/effffffff7ffdffeefeffeffeffffffffdbfcg20/7fdd"]

/-- Packed bitset 27 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask27 : Nat := sunMask% [
  "fffffffffbg10/ebg29/bg16/eg23/e7fffff3g34/eg36/effff5g17/7eg23/eg16/dg11/deg10/dg1195/",
  "bfffffbbffffffff7ffffffffeffffffffeffffffffbffffffffefaeff7g17/6g11/efeeg40/effffbbg40",
  "/bg23/7g23/bg65/eeeg27/6g17/7fffffeecffffdg10/efffff7ffffffddg16/eg18/dfffffffffbbbfff",
  "ffffffaaeffffffff7ffbfffffeffffffffeafffffffbg32/eefffffffbffeg37/bbg32/dg35/7g23/dg23",
  "/dffdg11/eg116/effeg29/eg22/ddfffeg12/dg15/eeg30/dfffffffffcefffff7dfffcfecffffffffdfd",
  "dffffeg40/eefffffeg131/bg33/7fbg15/7g71/7fbg17/ddffeffeffffffff5fdffffffcg26/6ffeg44/d",
  "fddg20/7g18/7fdg57/7g17/7fdg47/dg16/9ffffffbg10/dg33/efeeff5feeffffdbffffffffdfffffffd",
  "bffffeeg45/bbbfff7g59/6eg22/3fbfffeeg17/ag17/bbg10/bbffffffffeeeffffeg23/7bg17/affff7g",
  "17/eg13/eg14/7feg15/7fbbg22/eeg10/dbg15/bffffffdbfffffffff3eefffeeeg23/bffffdg36/9g15/",
  "7ddffffeg16/7feffffffffeg17/7ffffffffcg14/7ffdffffffffeefeg10/ddg14/eg306/bbg10/eeg29/",
  "bg22/6effffffbfffffffff6fdfffffffffeeg12/dffffabg11/dffffbbg10/bfffffddffeffeffffbg11/",
  "dcffffffff6fbfffffdfffffffff6ffeg23/dffffffffeffeffffffffdffdg24/"]

/-- Packed bitset 28 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask28 : Nat := sunMask% [
  "fffffffffbfffffbfffffbg29/bg22/dg17/dfffffdg35/dfffffdg18/bg11/bfffffbg17/bg17/bg22/dg",
  "11/dg11/dg23/dg1303/bffffbbg40/bbg246/bfffbfffffbbffffbbffffbfbg15/bffffffbbg41/bg17/b",
  "g22/bbg92/dffdg20/dffdg11/dg129/bg36/dfffffddg16/dg47/ddffffffffdfffffdfdfffdffdg10/dg",
  "15/dffdffdg11/dg139/bg11/bfffffbg15/dg13/bfffffbg39/dg43/bfffffbg10/bbg35/bg16/bg91/dg",
  "15/bg49/dg11/dg11/dg15/bfffffffdg11/dg16/dg63/dg19/dg117/dg20/dg35/dffffffffdffdg179/b",
  "g21/bg85/bg441/bffffffbbg34/bg21/dffffffff9g14/dfffffdffdg17/bffffffffdfffffffbbg16/dd",
  "fffbbffffbfffffbffffffdg17/9g10/bg25/dg20/dg25/dd"]

/-- Packed bitset 29 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask29 : Nat := sunMask% [
  "fffffffffbfffffbffffeag29/ag16/eeffffcg17/d7g40/cfffffdg30/aeg21/7ag17/ag12/eg40/bg132",
  "5/bbg17/bg22/bbg29/eg40/3g175/bfffbfffffaaeg11/bff7g11/eaffffffebg33/eg49/bg50/7ffffff",
  "ffeg20/dg11/dg74/eg35/eg23/eg35/eg17/eg22/ddg16/ceg14/eeg17/6g12/cfffffffffdefeffffdg3",
  "3/cffcffdg11/dg12/eefffffeg21/66ffffffeg23/eg77/bg21/5g11/7fbg87/7g23/effeg14/7g13/bg1",
  "5/6afeg52/bg34/3fdg75/7fdg27/3g19/dfffffffffbfbfff3bffffbfbffffbfffffeg35/eeff47eeffdf",
  "fag17/bg21/bbbg52/eg39/e6g78/bbffffffffeeffffffbg22/ebg21/effeffffeg10/efefffffbg41/bg",
  "15/bffffffeeg10/ebg15/3fffffbeafffffffffaeefff6eeg59/efffffbg15/7ddg16/eeg14/effffffff",
  "effffffff7ffffffffcg14/7ffcg22/dcg17/cfffffdg296/dbbfffffbbfffeeg11/eg17/bfffffeg15/4e",
  "effffff9ffffffff7eg28/7ffbg11/dfffffbg10/bfffffddffeffeg11/effffdfffffffff6fbfffffdeg2",
  "3/eg11/dg23/eg23/d"]

/-- Packed bitset 30 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask30 : Nat := sunMask% [
  "g38/dg20/eg14/cg17/c7g40/cffeg21/bg11/ag22/7bg17/affffeeg16/cg11/ceg10/dg23/dg1350/bff",
  "fffbg24/eg10/7g209/bg11/aaffffffbg14/ebeffffffag14/6g17/eeffffffeag40/bbg38/5g20/eg32/",
  "dffdg20/dffdg17/dg65/eg23/effffffff66g10/effefffffffffbg19/eg22/dg33/eg31/deffffffffce",
  "ffffffdfffcfecg10/dffff7g16/dg13/eg17/eg29/eg23/eg23/eg53/bg21/5g11/7fbg87/5fbg69/6eg3",
  "1/eg57/7g77/7fdg27/3g19/dg16/dg11/eg39/6feeffcfeeffdfceffffffff5fffffffdeffffeeg32/dg4",
  "4/dg32/c6eg18/dfffffffffeeg16/7g30/abffffbg11/ag22/7ag17/affff7ffffffeg10/effffffeeg38",
  "/7fbbg34/dfffdfddg15/bcfffffffff72eeffffeeg23/effdfdfffffffffdfdg18/dff5ffdg16/dg17/dg",
  "15/efeffffffefffffffffeeg21/effdffffffffeeg12/ddg17/dg304/efffffbg35/bfffffeg23/ebffff",
  "fffff6fdffffeffffeeg12/dfffffbg16/bbg16/dg11/bg10/7dfffffffffe7ffffff9fffffffffe2feg11",
  "/eg11/dfffffeffeffeffffffffdbfdg22/dd"]

/-- Packed bitset 31 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask31 : Nat := sunMask% [
  "ffffffbbbbbbffffff77bbbfbbbbfffbfffbg12/37fbbbg12/bfbfbffbbbfffbbffbfffffff7g23/bbffbb",
  "g12/7g16/dffddg13/7g12/dg10/7fffffdffddfffffffdfddfffdfdfdg12/75dfdddfffdf77ddfdffffff",
  "ddddddg12/ddddg765/dg10/77fffffdfffdg19/dfffdg23/dg17/dfffffff7g176/bf7g15/bg13/bfffbg",
  "19/bfffbfffffff77g28/bg171/bffffbg41/bbffffdfdg17/dg40/ddg169/bffbg16/bbffffbbf77fbfbf",
  "fbbbbfffffffbbbbbffffbbffffffffbfbfffbbg22/bffb7g13/bfbbg13/7g20/bbg58/bfffffffffbfbff",
  "fffffffdffdg20/dg14/dg36/7g23/7fbbg27/bbfffffffff77g11/7g11/bbbg35/dddfffffff7ffff7fff",
  "fffffddg33/ddfffffdfdffffddffffffdfdddd77dfdfffdffdg14/dddddffffdffdffdg12/dfddfffffff",
  "f7g29/77ffffdffdg33/7ddg39/7g14/bffdfdfffffffff3ffbfffffff73fbfff9fbbfffffff3bfbbfbbfb",
  "bg17/bfbfffbg20/7g44/bg47/bg15/bbddffffffdffffdffffffdfffddffffdfffffddffffffdfbb9ddff",
  "fdfdffffdg30/7g36/dfffdg11/dffffffdddffdffffffd5dffd57dfff5ffffdffffffbfbfff9fdffdffff",
  "fdg30/73fbbbffbbbg19/33bbbf9bf9ffffffff5fdfffffffff9f9ffbg10/df9bffdbf7g10/bbbbbf9ffdd",
  "bfffffff7fdfffffffffbffbffbddb9g10/bbg11/bfbfffbfffffffbffbbfbffbg15/ddbbg17/dg35/dg16",
  "2/ddddfdffffff7fffff7fbfffd9ffdbf9bfdbg11/bf9f9dg14/3fbffd99fffffffff55ddfdffffff57dfd",
  "dg26/ddfdg160/bfffffffffbfbbffffff99fddbfbbfbbfffffff7bfbbg12/1f9dddf99fb9g12/77fffffd",
  "bffb57dffdffffff999d999fddd9dffffdg13/bffbf99b999ffffff73fbbfffffffbffddff9bb9bffffff7",
  "7g16/9ff99df1b9bbg12/7ffddd99bfdbfffdddg11/ddffdddg25/9f9g15/bfbfffdfdfffdbfbffffffff7",
  "ffbffdfffdg13/9bfbdf9ffbdfffffff7fffff99ffff7dffdg14/dffdffffffffdffdg24/7ffbbffffbbf9",
  "ff9fffffbbfffffff7fffff9fffbdffffff9ffdbdffffffbfffbfffffff7ffffdbfbg15/9f9fffbffdfdff",
  "ffffdfdfffffffff"]

/-- Packed bitset 32 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask32 : Nat := sunMask% [
  "ffffffffbbfbffffffffbbffffbbfffffffbg15/bg64/bffbg33/ddg81/dfffffffdfffddg10/dddg15/dd",
  "g787/dg23/dg41/dg202/bg17/bg23/bg209/bffffbg41/bbffffdfdg17/dg40/ddg189/bbffffbbffffbf",
  "bffbbbfffffffffbbffffffbbffffffffbfbg27/bffbg14/bffbg34/bbg58/bfffffffffbfbfffffffffdf",
  "fdg20/dg14/dg62/bg29/bg35/bbg35/ddg22/ddg40/dfdffffddffffffffddffffdfdfffdffdg14/ddfdf",
  "fffffffdffdg14/ddg47/dg35/dg54/bg35/bg11/bfffffbg23/bg65/bg47/bg15/bbg46/bg86/dg23/dg1",
  "1/dg29/dfffffdg33/bbbffbbbg28/9g22/9ffbg16/dbg21/dfbg27/dg64/ddg19/dg35/dg190/dbffbfdg",
  "16/9dg21/9g23/dfddg26/ddfdg447/9g17/bfffffdffffbfbg11/bffffffdg22/bdg14/9fffffdffdg14/",
  "dffdffffffffdg30/bbffffbfffff9fffffbbg17/bdg22/bg12/dffbg17/9ffffffdfdffffffffdfffffff",
  "ff"]

/-- Packed bitset 33 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask33 : Nat := sunMask% [
  "g18/7fffffbbbffffbg21/bg20/bffffffffbg32/bffbbg32/ddg26/dg20/dg10/dg24/dfdffffff7g28/d",
  "dfdg776/77fffffdg23/dg53/7g178/7g29/bg23/bg11/77g247/bfffffdg231/bg19/bfffffbfff7fffbg",
  "13/bfbfbg14/bg29/bffbg14/bffbg13/7g90/bg11/dg102/bg27/bbg10/7g24/bbg35/ddg13/7ffffffff",
  "ddg40/dg14/dfdfdf7fffdfffdg21/dfffffffdg17/ddg38/7fffffdffdg34/dg58/dfdfffffffffbg10/7",
  "3fbfffdfbg14/bbfbg20/bg24/7g108/bbg92/7g36/dg22/dddg15/57dfffdg11/bfbfffbfdg47/bbg21/b",
  "fbff9bfdg10/dg11/dg13/df9bffdg13/bfbbff9ffdg11/dg82/ddg219/dddg16/bfffd9fffbf9bg14/bff",
  "fbg17/bffd9bfffffffffdfdg41/ddg182/99fddbg13/7fffbg14/9ddfffbffbg12/77ffffffbffbf7dg15",
  "/bffffbdg18/bg16/7ffbg11/ddffdffdfffffff77g19/ddfffb9fbg12/7fffdf99bfdbg67/bfbfffdfdff",
  "ffbg16/dg18/bffff9g11/7fffff99ffff7g18/dg11/dg27/7ffffffffbff9ff9fffffbffffffff7fffff9",
  "g14/dffffffffbg17/bfbg24/dffffffffdfdfffffffff"]

/-- Packed bitset 34 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask34 : Nat := sunMask% [
  "g20/bbbfbbbbfffbg16/bffbbg13/bfffbffbfffffbg40/bg47/7g23/7g41/7g810/dg10/77fffffdg77/7",
  "g176/bf7g15/bg13/bfffbg19/bfffbfffffff77g28/bg171/bg46/bbg65/dg170/bg19/bbffffbbff7fbf",
  "bffbbbffffffffbbbfbffffbfffffffffbfbg30/bg16/bbg13/7g20/bg59/bfffffffffbg11/dg75/7g23/",
  "7fbg28/bbfffffffff77g25/bg36/dg13/7fffffffffdg33/dg21/dfdfffffffdg25/dfffffffdg15/dfdg",
  "39/77ffffdg36/7dg40/7g14/bffdg11/bg10/73fffffdffbfffffff3bffbfbbffbg17/bfbfffbg65/bg47",
  "/bg15/bbg92/7g36/dg22/dddfffffffffd5dfff57g22/9fdg47/bbg20/bbfbbf9bg10/dfdg11/9g15/9bf",
  "fdg23/dg20/bffffffdfbg24/bfbg11/bffbbffffbg15/dfbbg241/bfffbg17/bfbg17/bfffffbg218/bff",
  "fffffffbfbfffffff99ffdffbbfbg11/bg13/bfbffff9dfbg13/77fffffdg22/9fdfdfdg18/bffbf9dbf9f",
  "ffffff73ffbg11/dffdffdfffffff77g16/9fff9ff1ffbbg12/7fffff99ffdbg49/9fbg21/dffffffbfbg1",
  "1/bffdg17/9ffbff9g11/7fffff9g24/dg48/bff9ffbfffffbbg13/9fffbfffffff9g11/bfffbg13/bg23/",
  "bg23/"]

/-- Packed bitset 35 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask35 : Nat := sunMask% [
  "g49/7g41/7g41/7g47/dg16/dg11/dffffffdfffdg13/ddffddfffffffddfdg24/ddddg765/dg10/77ffff",
  "fdfffdg19/dfffdg23/dg17/dfffffff7g178/7g53/bg11/77g28/bg218/bfffffdg19/dg41/dg169/bg25",
  "/bfffffffbg13/bfbg23/bg25/bg17/bg13/7g21/bg80/dffdg35/dg36/7g23/7ffbg27/bg10/77g23/bfb",
  "g36/ddg12/7fffffffffdg40/dfdfffffdffffffdfdddf7fdfdfffdffdg14/ddfddfffffffdffdg14/dg39",
  "/77ffffdffdg33/7fdg39/7g40/73fffff9fbffffffff3bfbffbbfbg20/bg24/7g109/bddg11/dffffffdf",
  "ffddffffdg16/bfddfffffdg72/dfffdg11/dffffffddfffdffffffd5fffd57ffffdg11/bfffffbffffdff",
  "fffdg66/dg11/dg11/dg15/dfdfffdg117/ddg19/dg35/dg186/d9fffbfffffbg15/9g15/bfbffd9g10/dd",
  "dffdg38/ddg182/99ffdbg13/7g16/1fffddf9fff9g12/77fffffffffb57fffdffffffb9fdf9bffffbdfff",
  "fdg13/bg28/bffffff9fbfbffffff77g16/9ffbfdfdfdg19/d99fffbfffdfdg11/ddffdfdg49/dfffffdg1",
  "7/dfffdg13/9fffff9fffdg13/9dg23/dffdffffffffdg39/9ffffffffbffffffff7fffff9g11/9ffffdff",
  "ffffbg16/dbg17/9fdffffffdfdg18/"]

/-- Packed bitset 36 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask36 : Nat := sunMask% [
  "bfffffbf9bff1ff3ffffbbffbfbfffdg17/3ffbg14/bfbfffffdg17/d7g23/bff5ff7ff5fffff9fd3ffff9",
  "fffffffffbfffbbfffbbfffffff3fbbbffffbfbg12/3fbbfbbg13/bbffffffbbbffffbffffff7g10/bg21/",
  "bff7ffffffffbbfffbfbbg732/5ffffdffffff7fffffdg17/7g10/dg65/ddffffdg11/dg156/7fffbfffff",
  "bf7fffbf3fffffffffbg13/bfffbfffffffbg11/bg11/7g29/bfffbf7g161/bfffbfbffbfffff7ff7fffff",
  "3fffbf7g17/3ff3bg43/bg23/3ff3g172/bffb7ff3ff7ffbbfffbbbf7ffbfbffbbbfffffff7fb3fbffffbf",
  "ffffffffbbbg30/bg17/bg15/bbfffffbbffffffbfffbbbfffbbg12/dfffffffffbfffffffffbfbfbffffd",
  "g10/bfffffffdf9g11/dffdbffffbg12/dg16/dffffbfffbffbg18/7ff3ff7g23/7fbfffdffffdg20/bfff",
  "ffffff7ff7g23/bg17/7fffffffdg10/ddffffddffffff7ff7ffffffdg34/7fffff7ffffdfddffffffdfd7",
  "fd5fffdg21/dfdd5fffffffdffdffdfdfffffffdfdffffff7ff7ff7g26/7ff7ffdg65/5fdfff7g17/bfffb",
  "fffffff3fffbf7g11/3fffffffffbfffffff3fffbfbfffbg17/bfbg53/bfffbfffffbfbfffbfffffffbffb",
  "bfffffffffbg21/bfffbg15/bbffffffbfbg17/bg20/bffbfffbg11/bfffbfbfbg11/5ff7fd7ff7g11/bfb",
  "g12/3ffffbg24/df9ff9ffffff5fd7fd5g22/91fd3fdfffffdffffffff9ff9fffffffffbfffff3bf7ff3bf",
  "3fb3bg19/3ff3bf9ffbg20/9f9fffffffffdfffff9g23/dff3bg27/9f99ffffbg17/dfffbg11/bfbbffff9",
  "dfffffffff7ffffd7bbg17/dg26/d79ffffffdg10/99g159/bfbg17/bg15/bfbfffbfbfffffffffbg65/bf",
  "ffffffbg440/dbbfffffbbg20/bbbg11/bbfffffdg16/b9fffff9g38/dffdfffffdfffbfdff9fbbffffffd",
  "fbfbf7ff7fd7ff7fffff3ff9ffbfffffbbfffffff3fb3bf9fffbdffffffbff3ffffffffbg11/5ffffdbg17",
  "/dfffff1ff3fdg10/bfff9fbd"]

/-- Packed bitset 37 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask37 : Nat := sunMask% [
  "bfffffbfbbffdfffffffbbffbfbfffdg17/3ffbg16/bfffffdg17/d7g40/dbffff9fffffffffbg17/3fbg2",
  "1/7ffbffbg13/bbg20/7g32/bg16/bg1299/bfffbfbffbfffff7ffffffff3fffbf7g17/3ffbbg43/bg23/b",
  "ff3g172/bfff7fffff7ffbg13/bg12/7ffbfbg65/bg15/bfffffffbg30/dg47/df9g11/dffdg18/dg16/dg",
  "30/7fffff7g55/bg79/ddffffff7fffffffffdg34/7g10/dfddffffffdfdffddfffdg25/dfffffffdffdff",
  "dg11/dg12/7g29/7g92/bfffbfffffff7fffff7g11/7g17/3fffbfbg89/bfffbg64/bg54/bg19/bg17/7g1",
  "6/bg12/3ffffbg36/5ff7fd5g22/9fff7fffffffdg11/9fffffffffbfffff7ff7ff3ffffbg27/9ffbg20/d",
  "f9g15/9g26/bg28/bf9bg22/dg18/bffffdg10/7ffffd7g19/dg28/bg17/d9g729/bbg41/bbg29/9g47/df",
  "ffbfdg14/bfbffffffdg12/9g17/bfffbf9g35/dffffdbg23/bg22/d"]

/-- Packed bitset 38 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask38 : Nat := sunMask% [
  "g20/bbffbg92/bg50/7g65/7g803/dg281/7fffbg11/bg13/bfffbg19/bg11/7g29/bg171/bg304/bfffff",
  "fff7ffbfbffbbbg17/bfffffffffbfbg30/bg17/bg34/bg59/bfffffffffbg11/dg72/bff7g65/7g26/bg3",
  "6/dg13/7fffffffffdg45/dfdfffffffdfdfffdfffdg21/dfdfdfffffffdg131/dg21/bfffbg25/7ffffff",
  "fffbg13/bfffbg19/bg69/bg63/bbg74/bg17/7g59/dfdfffffffffdfdfff5g56/bg14/7ffbg26/9ffbg20",
  "/9f9g15/9g23/dg31/dfbg23/dg23/9g15/dfbbg795/bg28/bfbg35/bg45/dg27/dg20/bff9ffbfffffbbg",
  "13/9fffbfffffffbg11/bg17/bg23/9g23/"]

/-- Packed bitset 39 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask39 : Nat := sunMask% [
  "ffffffbf9bffdff7ffffbbffbfffffdg37/bfffffdg17/d7g26/dg13/d3g32/7g65/7g1073/7g11/7fffff",
  "7g23/bg35/7g29/bg167/bg23/3g71/bg23/bg175/bg24/bfbg22/bfffffffffbbbg48/bg15/bbg77/bfff",
  "ffffffbg87/7g29/dg99/dfffffdfffffff7ff7ffffffdg34/7g10/dfdg13/dfffdg21/dfdfffffffffdg3",
  "0/7g100/dg21/bfffbg25/3g23/bfffbg73/bfffbg11/bg64/bg26/bg39/bfffffffbg77/df9fffffffff5",
  "fdfff5g56/bfffff7fffffbg32/9ffbg20/df9g15/dg23/dffbg28/bfbg23/dg23/9g10/7ffffdg47/df9g",
  "748/bg73/bg38/dg27/dg47/9fffbg37/bg23/9g23/"]

/-- Packed bitset 40 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask40 : Nat := sunMask% [
  "ffffffffbbg10/bbffffbg24/bg16/bfffffdg17/dg41/dg35/bbg22/bbg16/bbg1374/bffffbg41/bbg24",
  "3/bffbfffffffffbbg10/bfbg14/bbfbffffbg42/bg17/bg94/bfffffffffbg11/dffdg35/dg92/bg36/bg",
  "36/dg23/dg45/dfddffffffffdffdffffdg21/dfddffffffffdffdg14/dg113/dg25/bg47/bfffffbg89/b",
  "g47/bg15/bbg154/dffdffffffffdffdg35/dg21/bg11/bbfffbbbg28/bg22/9g73/dg23/dg23/dg15/dg2",
  "0/dg26/dffffffffdg191/bg17/bfffbg527/bg42/bg30/dg38/dffdg11/dg33/bfffffbg24/bg36/dg29/",
  "dg18/"]

/-- Packed bitset 41 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask41 : Nat := sunMask% [
  "f7g13/dddffffffffdffdffffdfffdg10/7fffffdffdg11/ddffddfffdg11/5dddfffdfdg14/dffddg13/5",
  "ddfdffdffdf3ffffffdffffff9fffffffff95bfffffffff37g11/7bg17/bfffdfdg15/5dffffbffffffddf",
  "ffffffffdd9fffffffffdfffffdfdfff15g724/7g35/dfffdfffffff7fffffdg17/dfffffdfffdg13/5fff",
  "ffffffdg17/dfffffff7fffdf7fffdg145/bffbg11/bg23/bg41/bffffffff7fffffbg35/7fffff3ffbg14",
  "9/bffbfffffffddg12/dfdffdg16/bbffbf9g19/dfdffbg10/dfdfbg17/dffddfffffdg13/dffddg145/3g",
  "13/bfbfffffffffbbff3fffbfffbbbfffffffb7bbffffbbbffffffff7fffff7g26/bg16/bbg13/77ffffff",
  "fbbg31/dfffff55g52/55ffdf7fffff7g11/ddg10/dfffdf5fffdff7ffff7g35/3fbg39/bg11/77g10/77g",
  "10/bfbg22/7g13/dfffffddffffffffdffdffffdg39/ddfdfffffdfffffff75ddff7dfdff7dffdffffffff",
  "fddfffddfdffffffffddfdf75g11/dfffffffbfffffffff7g22/77ffffffdg21/bffbffffffff7fdffffff",
  "fff75g28/7g14/bfffff9ffff99g14/3fffff15bbffffffff37bbffbf99g32/5ffdfffdfdff77g22/dg11/",
  "37fbfffffbg11/99g20/7bf9g10/bg15/7bddff7fffffffb9fffffffffdddfffffbg15/999fffdg19/dg17",
  "/dfffffffdfffdg25/dg15/dfffffffdfffdfffffff5fffdf5fffff7g21/dfdfffdfffffff5fffdg16/dff",
  "fffffffdg47/dfffffdfdfffffffffdfdfffffdg39/dfdfffffffffdffffffdfdg11/dfdfffffdfffdg13/",
  "dg15/dffddg15/dfffdg31/dfffdfffdfffddffdg175/9fffffb5ffdfffffffbfffff9f9g21/9dg10/55ff",
  "dfffffff75ffdffffffffdg16/55dfdff5ffdg439/bfffffff9bdg11/dfdfffff15fbffffffff3ffbffdg1",
  "7/d5ffff9ffbdfffffff55dfdf9dffff77g10/bfdfdffdffdffffffff5ffff77fbfffffbg10/9ddfffffff",
  "fdfbg10/bbg17/9g11/9dg10/bg11/ddg20/dbfdffddfdg16/dd"]

/-- Packed bitset 42 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask42 : Nat := sunMask% [
  "g15/dg22/dg10/7g24/ddfffdg11/7dg22/dg17/5fdg23/9g10/dbg22/7bg17/bfffffdg15/5dffffbffff",
  "ffddfffffffffdddfffffffffdfffffdfdfffbg1304/bffbg43/bbffbf9g39/bg191/bg13/bg11/bbffbff",
  "fbg13/bfbbffffbbbg14/7g26/bg31/7ffffffffbbg31/dfffffd5g52/5dffdf7g17/ddg10/dfffdf5fffd",
  "ff7g95/7g11/7g12/bg36/dfffffdfffffffffdg64/7dfdfffffdff7dg12/dg21/7g61/dg45/7g29/7g14/",
  "bfffff9fffff9g14/3ffffff7g10/37fbg38/5ffdfffffdff7g23/dg32/9bg23/dg10/bg15/7bffff7ffff",
  "ffffbg10/dffffffbg15/dd9g103/dg11/5fffdf7fffff7g23/dfffdfffffff7g189/dg32/dg52/dfffdg1",
  "87/9ffffffdg16/bf9g21/9dg22/75g11/dg18/dffff7g451/bg14/dfffffdg11/bffbg26/9g11/dfffdf9",
  "g19/dfdg22/bfffffbg21/dfbg29/9g35/ddg20/dffdg24/"]

/-- Packed bitset 43 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask43 : Nat := sunMask% [
  "g49/7g83/7g18/dg95/ddg27/dg767/dg11/7fffffdg23/dfffdg41/dfffffff7fffdg247/bg241/bfffff",
  "dg19/dg41/dg169/bg25/bfffbfffbfffbfbfffffffbfbfffffbfbg41/bg17/bg13/7g141/dg51/bg114/d",
  "g23/dg40/dfdfffffdg13/7dfdfffdg17/ddfdg26/dg40/7g54/dg28/7g41/3g17/bfbfffbfbg45/7g23/d",
  "g85/bddg11/9g17/bg15/bfdg79/dg23/dfffdg13/7g27/dfdfffdg230/ddg55/dg187/9fffffbg17/9f9g",
  "21/9dg35/dg16/7dg472/dfffff9g17/dg17/dfffff9fffdg13/9dg16/bffffffdffdffffffffdg48/bg31",
  "/dg44/dffffffdfdg18/"]

/-- Packed bitset 44 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask44 : Nat := sunMask% [
  "g74/ddg16/ddg40/ddg35/bg23/bg17/bfffffdg16/dg11/ddg10/ddg17/dg1308/bg46/bbffffdg19/dg2",
  "37/bbffffffbfffbbbfffffffffbbffffbbbg41/bg17/bg116/dffdg20/dg14/dg51/bg77/bg36/dg23/dg",
  "48/dffffffffdddfffdfdfffdffdfffffffffddg33/dg48/dg90/bg46/bbffffbbg89/bg34/bg12/bg16/b",
  "g13/bg17/bg17/bg107/dg11/dg35/dg92/dg13/dfffffdg117/ddg19/dg35/dg213/9g22/dg23/dffdfff",
  "fffffdg17/ddfdg478/bg11/bg30/dg14/dg35/dg37/bg10/bbg17/bg36/dg20/dg27/"]

/-- Packed bitset 45 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask45 : Nat := sunMask% [
  "g49/7g83/7g36/5bfffffffffbg12/7bg17/bfffffdg21/bffffffddfffffffffdd9g15/dfffffb7g760/d",
  "g11/7g29/dg17/7g35/7fffff7g493/dg19/dg237/bfffbfffbfffbfbg15/bfbg14/7g26/bg17/bg13/77f",
  "fffffffbg31/dfffffdg89/dfffff5g49/bg64/7g49/dg15/dffdg44/ddfdfffffdg14/dfdg16/dg105/bg",
  "53/7g41/3g17/3fbfffbf9g69/dg55/bf9g27/bffff7ffffffff9g17/bg15/dfdg49/dfffdg49/dfffdg13",
  "/5g29/dfffdg185/dfdg42/dg56/dg187/bfffffbdg16/bf9g21/9dg23/dg11/dg23/7g466/dfffff9g41/",
  "9fffdg31/bg67/bg18/dg57/dg27/"]

/-- Packed bitset 46 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask46 : Nat := sunMask% [
  "afafffbf33ff5ff6ff8f02ff0f0fff1f2fff4ffbff0f0fff2f62ff4f46ffcfffffafaaffcf46ff2ff2ffff",
  "ffff0f02fffff3ffffffff6f66ff0f02ffcf46ff0f0affff82ff1f13ffffffff9f9b99fff6449f0a900f0f",
  "025f0f004f0f141f1f194f42501f0af2cffacfafaaaaffffff0f8208ffffff4f0ff8fff311ffffff4f4ec5",
  "8f02008fc2120ffa884fc64f7f3b3bffffff9f3313g12/9f33133f3f335f33155fff5fffffffff3353dffb",
  "dfbf33335f77551fb311ffffff1f73f11ffb11ffffff5f7757ff33f19ffb99ff3b995ff7d5fff311bfafaf",
  "9f1311dffedf8f2280ffffff1f4f104f43140fff080f4f10ff0262cfff8faf22224fc6640f8200ffffff0f",
  "42f81ff715ffffff4f46451f0600cf4644ff0a882fa2225f1311ffafafff33bbffffffff22aaffffffff2f",
  "2affebbeffaf2affe23bff236afffaafff333bfffeeefff66effffffffaafag14/66efffffffff622affba",
  "eafff32aff333bffafffff1b195ff6449f02891f3f139f8f885f03141f0f981f42113f0242dffa8g13/1f8",
  "6f0ffffff1f0ff89ffb99ffffffdfeecd1f02009f42001f0a891f82001f1331ffafafff17f1fff6c4ff028",
  "0ff06c2ff4fc4ff03bcff8f88fffa98ff9acbfffaffff22a2ffc6c4ff8281ffffffff0ff0fff391fffffff",
  "f67e7ffffffffc280ff0af8ffa2a2ff139g155/337ffff7efffa2g10/226fff366fffaa7fff336fff6afff",
  "fbfefff227ffff76fff2fffffff6fffff7fff33ffffff6fff676fff66efff626fffaaefffaa7fff33fffff",
  "fbf33f37ff7ffbf33f3ff33f33f3fff7f33ff3f3ffbffffff3f33f3fffbffbf33f37f7ff73fb3f3ffffff3",
  "f33f73ffff3ffffff7f77f77f77f7bffbfb3fbbfb3fb3f33fb3ffafafafff57555ff6449ffb990f02125f0",
  "f214f131c0f0f080f62500f02f2cffa8faf22a24f46540f8200ffffff0f02ff1ff35fffffff4f464d4f564",
  "48f52080f0a890f8208ffffffafafafbfb33b7fff6eaf23aaaf222a7f2f2a6f233e2f2f2a3f637a2f326ae",
  "fffffaf22ff6f667eaffa2fffffffafaafa3ff33bffffff6f766f2f226aaf622a2f2aaa2fa22a3f333fbff",
  "fbf9ff3117ff6448ff380fff3223fff004ff3144fff8f8ff2100ff242fffbbfbff3f3cffecc4ffa00fffff",
  "f9ffef81ff311ffffff4ff747fff6108ff2800ffaf8ffffffdfffddefafffdf13157ff7f6cf2a84ffffffd",
  "f0f004f03344f1ff8ffcad84f0f43cffa8fefaaaa4f4e4c4f820fffffff5f02f05ffb19ffffff6f66674f2",
  "a00ffffff4f0a89fffa005f1399afafafffffff5ff6468f02820f92025f4f44cf8bbc4fcfcc0f42104f02f",
  "2cffa8fff22a25f57550f820fffffff1f13f35ff755ffffff4f66450f12008f4210af0a8d1fdf111f1311f",
  "fffff9f1fff5fff448f0fc40f0ff6ffffff5f1f150f0f0c0f4f144f4f46ffffffff2ff6ffffff2f8f04g24",
  "/4f4f47ff1f048f6f040f0f8c2faf261f3f15afafbfbf1335dffecc9f139f4f4f461f0f00ffffff0f1f080",
  "f4a100f0242cffeefaf623affffff6f820fffffffcfcefc1ff31fffffff4f46451f0240ff42480f0a888f8",
  "208ffffffefefefdfdfdfffffffeff6cf4f464f5f4f4f6f677f5f4f5f4f465f4f464fcffecfefeeeffffff",
  "f6fe66g25/4f464fffffffcf5f4f4fcecf4fc66f5f57ffafafbf9f1f517fff76ef6fff8f0f1f1fff31ffff",
  "140f8f181f5f112f2f72ffffffaf2f32ffffff0ffff0g12/1fff11g12/0f2f109fcf980f0f98ffffff3f3f",
  "3bafafaf9f13f15fff44cf46e66f22621f0f004f03342f3f2b0ff215ffffffcffaffaf2222ffffff0ff310",
  "ffffff0f02f49ff331ffffff4ff6450f0600ffff002f1a882fa2321f9311bfafafdf577f5ff7edcf23a8ff",
  "fb2a9f8fa86f2f3effffff0f47380f036acffbafffffff4f476c0f87f8ffffff1f53f91ff739ffffff4f47",
  "6f8f03288f43280f0ba81f93399f13f9ffffff9f13915ff6c48f1290ff1f82ff0f805f0f942f0fdf0f42b0",
  "2f82f2cffa8fefffef4f46c40f82f0ffffff8f8af81ff3d1ffffff6f6ee7ff46e4cfcecc0f0e88cf8a8a9f",
  "9bfbafafff9f9b997ff6458ff2c00ff2231f0f044f03140f8f28afca980f024fcffecfaf222a4f4654g12/",
  "0f2ff01ff351ffffff5f4745ffffff8fca8cff0a8fffffff1ff311ffefefdf9331ffffffcf82805f82027f",
  "8ff24fa3744f8f0c4fe218cf8fcaffffffefa2a24fe6f64fc200ffffff4f82f85ff311ffffff4fc6455f93",
  "11ffc20fcf8a885f92005f9311ffffaffff75dffffccffff8cfff35fffff08ffff1effff08fff298fffa4a",
  "fffa8ffff22afff64cfff64cg27/64dfffffffff7ccfffa88fff22cfffb19efefefdf77555ff644cf66c4c",
  "f664eff6f664f675fffffff4fe6546f7666cffecfff77774f6e54g12/4f76f47ff755ffffff4f66f74f664",
  "4cffff46f6fccdfffdd5fff55afafafdf13ffdff66f9f1bbf1f022fdf8faf6f233f1f0f2f8fcabf3f137fc",
  "ffbafaf226fcf467f0f822fffffff0f02ff9ffbbfffffffcfff6f1f133f8f632f0f0aaf0f822f1f13g154/",
  "1b117ffe669f0a80ffffff1f0f00ffffff1f0f2f1ffa101f0a42dffa8fbf3b33ffffff1fca40ffffff1f1f",
  "f01ffb15ffffffdfdfcd1f4a289f5a001f1ac81f8a009ffb99ffffffdf1f11dfff44cf4fc48f0ff29fff00",
  "cf0f148f8f8f8f4f189f2f42ffff8faf6f22ff4f4f8f8f80g12/9fff19ffffffcf6f45ff4f009fff808fff",
  "88ffffff9fbf99"]

/-- Packed bitset 47 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask47 : Nat := sunMask% [
  "afafffbf33ff5ff6ff8f02ff0f0fff1f0fff4ff3ff0f0fff2f62ff4f46ffcfffffafaaff4f46ff0ff2ffff",
  "ffff0f02fffff3ffffffff6f66ff0f02ffcf46ff0f0affff82ff1f13ffffffff9f9b99fff6448f02800f0f",
  "021f0f004f0f141f1f190f42100f02f2cffa8fafaaaaffffff0f8200ffffff0f0ff0fff311ffffff4f4645",
  "0f02008f42000ffa884fc64f3f3333ffffff9f3311g12/1f33133f3f335f33155f7f5fffffffff3353dffb",
  "9fbf33335f77551fb311ffffff1f33f11ff311ffffff5f7755ff33f19ffb99ff3b995ff755fff311afafaf",
  "9f1311dffecf8f0280ffffff1f0f004f03140fff080f4f10ff0242cfff8faf22224f46440f8200ffffff0f",
  "02f01ff311ffffff4f46450f0200cf4644ff0a882fa2221f1311ffafafff333bffffffff22aaffffffff2f",
  "2affabbeff2f2aff623aff226afffaafff333bffeeeeffe66effffffffaafag14/666fffffffff622aff2a",
  "aafff22aff333bbfafffff13115ff6449f02801f1f139f8f885f03141f0f081f42101f0242dffa8g13/1f8",
  "2f0ffffff1f0ff09ffb99ffffffdfcecd1f02009f42001f0a881f82001f1311ffafafff13f1fff6c4ff028",
  "0ff0282ff4fc4ff0394ff8f88fffa98ff8acafffaffff22a2ff46c4ff8280ffffffff0ff0fff391fffffff",
  "f66e7ffffffff4280ff0af8ffa2a2ff139g155/337ffff6efffa2ffffff7fff226fff366fff2a7fff336ff",
  "f62ffffbfefff227fff776fff2fffffff6fffff7fff33ffffff6fff676fff66efff226fffaaefffaa7fff3",
  "3ffffffbf33f37ff7ffbf33f3ff33f33f3fff7f33ff3f3ffbffffff3f33f3fffbffbf33f37f77f73fb3f3f",
  "fffff3f33f33ffff3ffffff7f77f77f77f7bffbfb3f3bfb3fb3f33f33ffafafafdf57555ff6449ffb990f0",
  "2021f0f004f03140f0f080f42100f02f2cffa8faf22224f46440f8200ffffff0f02ff1ff31fffffff4f464",
  "54f46448f42000f0a880f8200ffffffafafafbf333b7fff6eaf22aa2f222a3f2f2a6f233e2f2f2a2f623a2",
  "f226aefffffaf22ff6f666e2ff22fffffffafaafa3ff33bffffff6f666f2f222aaf622a2f2aaa2fa22a3f3",
  "33bbfffbf9ff3115ff6448ff280fff2221fff004ff3140fff0f0ff2100ff242fffbbfbff3f3cffecc0ff20",
  "0ffffff8ffaf81ff311ffffff4ff645fff2008ff2000ffaf8ffffffdfffddefafffdf13117ff6f6cf0280f",
  "fffff5f0f004f03144f0ff8cfca984f0f42cffa8fefaaaa4f46444f820fffffff4f02f05ff311ffffff6f6",
  "6674f0200ffffff4f0a88fff2005f1311afafafffffff5ff6448f02800f02025f4f44cf8b9c4f4f4c0f421",
  "00f02f2cffa8fff22225f57550f820fffffff1f13f15ff755ffffff4f46450f02008f42000f0a881f9f111",
  "f1311ffffff9f1fff5fff448f0f840f0ff6ffffff5f1f150f0f0c0f4f144f4f46ffffffff2ff6ffffff0f8",
  "f04g24/4f4f45ff0f048f4f040f0f8c2faf261f1f15afafaf9f1311dffecc9f139f4f4f461f0f00ffffff0",
  "f0f080f42100f0242cffecfaf2222ffffff0f820fffffffcfcefc1ff31fffffff4f46450f0200ff42000f0",
  "a880f8200ffffffefefefdfdfdfffffffcff6cf4f464f5f4f4f6f677f4f4f4f4f465f4f464fcffecfefeee",
  "fffffff6fe66g25/4f464fffffffcf464f4f4ecf4fc64f5f57ffafafbf9f1f117fff76ef6fff0f0f1f1fff",
  "10ffff140f0f181f5f112f2f72ffffffaf2f32ffffff0ffff0g12/1fff11g12/0f0f108fcf980f0f98ffff",
  "ff3f3f33afafaf9f13f15fff44cf46c42f22221f0f004f03142f2f2a0ff210ffffffcffaffaf2222ffffff",
  "0ff200ffffff0f02f01ff311ffffff4ff6450f0200ffff000f0a882fa2221f1311afafafdf577d5ff76c8f",
  "03a8fff32a9f8fa86f2f3effffff0f43380f036acffbafffffff4f476c0f83f8ffffff1f13f91ff339ffff",
  "ff4f476d0f03288f43280f0ba81f93391f13f9ffffff9f13915ff6c48f0280ff0f82ff0f804f0f940f0f8f",
  "0f42900f02f2cffa8fefffe64f46c40f82f0ffffff8f8af81ff391ffffff6f66e7ff46c4cfcecc0f0a888f",
  "8a889f9bf9afafff9f9b995ff6448ff2800ff2021f0f004f03140f0f088fca980f024fcffecfaf22224f46",
  "44g12/0f0ff01ff311ffffff4f4645ffffff8fca88ff0a8fffffff1ff311efefefdf9311ffffffcf82804f",
  "82025f8ff04f83144f8f084fc210cf8fcaffffffefa2224fc6f44f8200ffffff4f82f05ff311ffffff4fc6",
  "455f9311ffc20f4f8a884f82005f9311ffffaffff75dfffeccffff88fff31fffff08ffff1cffff08fff218",
  "fff24afffa8ffff22afff64cfff64cg27/64dfffffffff64cfffa88fff208fff319efefefdf77555ff644c",
  "f66c44f66467f6f664f675fffffff4f66546f6666cffecfff77774f6644g12/4f66f45ff755ffffff4f66f",
  "54f6644cffff44f6eccdfffdd5f7755afafaf9f13ff5ff66f9f13bf0f022f9f8faf6f233f0f0f2f8fcabf1",
  "f137fcffaafaf222f4f466f0f822fffffff0f02ff9ffbbfffffff4fff6f1f133f8f422f0f0aaf0f822f1f1",
  "3g154/1b117ffe669f0a80ffffff1f0f00ffffff1f0f0f1ffa101f0a42dffa8fbf3b33ffffff1f8a00ffff",
  "ff1f0ff01ffb11ffffffdfcecd1f0a009f4a001f0a881f8a009ffb99ffffff9f1f11dfff44cf4fc48f0ff2",
  "9fff00cf0f148f8f8f8f4f108f0f42ffff8faf2f22ff4f4f8f8f00g12/9fff11ffffffcf4f45ff0f008fff",
  "008fff88ffffff9f9f99"]

/-- Packed bitset 48 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask48 : Nat := sunMask% [
  "g312/9ffbffffffff5ffffd7g15/5bfffbdfffff7f5ffffd1ff75bfffffffff3ff1ffbffffffff5fff5g17",
  "/dbffffddffffffbfbfffffffffdffffffffaf9ffffff3fcff9efefff3fff699fcfffffbafbcfffefeffff",
  "f5fd7fd3ff36bffffff0f62ff1g11/4ff66fbffeebefefffffffffafaaebfff379ffbg29/afffffeg18/3f",
  "ffffag17/7g10/aag17/7g10/6fffffbg11/33g148/eg17/eebbff9eefffcfffff6fffffff89fffe9ffffe",
  "cfffffffff7ffffff7fdg14/2ff9fff7g11/7g12/bbffffffffbfbbff3g159/7fffffffffbg13/7fffff6f",
  "ffaf7fff3f7fffffffffbg13/7fff6fffffff6g17/6fff6fefffefefffefefffbfefffag167/7ffffb99ff",
  "dffffffff9ff5ffdffffb9ff7bffff1bfbfffb9fffffffff5ffdg34/5g11/3bff9fdbffffddffffffafefa",
  "g16/bbfaffaaf7fefffffffff3fff3f3f637f2f726fffffffff6fff7ff7ffbffb6fffffffafeaff3ff3fff",
  "fffff6fff6faffaffef6f2fffffbfffffff3f733g13/7ff7dfffffdfffffff7fffff4fffff6g39/eg13/7f",
  "f7ffffffffcff7fffffeg47/ebfffffffdfdffd4f5ffd6ffff9ffdadf4f9f6bfffa9feg11/dffb5fffffff",
  "ff3ff9fffbffffffff6fffffefffag17/89dfbff9efafeg17/dbcf9aff5fcffdffcffdffffcd4fc25ffff2",
  "fbcffacfffefff5f57fd5ff35fffffff5f37fb5ff7ffffffff6ff66ffffaeffffffbefbfffffdfd9g18/df",
  "fffdffdfddefbfffffffffdfdffdffff1dcf4f7fcf5f7fffffffff6g13/5g25/cfffdfffffbfefff3fefff",
  "bfefag11/efffffffffdfffddffffdfcfffeffffffdffffff6fff4dff7f5fcffecfffffffef6f7g10/74g1",
  "3/7ff7ffffffff6g13/efefffffffefeecfffffffffefeg27/cfffff6fffffff5fffcedfffd7fffffecg16",
  "/76g28/6g10/7f6fffdfdffffeefff77ffffffbg19/afffbf7ffffbffffff3fff7f3fff7f2f7f7bffffffe",
  "f7f7fffffff7g35/afffffffffbbffbffbffffff3f3f3bffffafffffff5fff5ffffeffffffff1ffffbffff",
  "ff2fffab0fff1fffffffcffag14/1ff35fffffff8ffaff9g11/4ff64feffeefffffffeg11/1ff77bffbg14",
  "/dfffffffffbffffaffbg14/eg26/dg50/bffbffbbfbg18/7ffffffffag10/8fff5f4fff2fffffff5aff2f",
  "beffeg11/5f5fff9ffbffffffff8ffaffdg11/6ffefffffeffffffffafdfffef9affdfffffffeg12/7ffff",
  "feffbffbaf3fafffffffff3ffffbbffaffbff26ffffeefffefff7f77g14/3f2fff7ff3ffffffff7ff77fff",
  "ffffffeg18/bbbffefeg15/cad9df9ffffffffbeg11/efeadfcfdfefffffffffefffdg17/dfaaf9g12/cff",
  "feg13/ef9fdbff9bdbdffffdg146/efeg16/efdg14/efffffffff7fe67g10/eefff7f7f7f7g15/7f7ffd7f",
  "f7g18/eg18/dfffffdbg11/dg11/9fffffdfffffefffffbfffff8fffffbfffffdfffffeg11/9g11/bfffff",
  "9g11/efffffbfffffefffffbfffffafffff9g161/7fffffffeedfffffff5g11/7fffefffffdg15/7ffffff",
  "fff5fffcfffffffdfffff7g11/dfffcfffffffff7g13/dfdg17/dg11/9f9fff9fffffef6fffafff8f8f4f1",
  "f9fff6fffffbfef6f7fff5fffdg17/dg11/cfffffffffafffffffbg17/"]

/-- Packed bitset 49 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask49 : Nat := sunMask% [
  "g312/9ffbffffffff5ffffd7g15/5bfffbdfffff7f5ffffd1ff75bfffffffff3ff1ffbffffffff5fff5g17",
  "/dbffffddffffffbfbfffffffffdffffffffaf9ffffff3fcff9efefff3fff699fcfffff32fbcfffefeffff",
  "f5fd7fd3ff36bffffff0f62ff1g11/4ff66fbffeebef6fffffffffafaaebfff379ffbg29/afffffeg18/3f",
  "ffffag17/7g10/aag17/7g10/6fffffbg11/33g148/eg17/eebbff9eefffcfffff6fffffff89fffe9ffffe",
  "cfffffffff7ffffff7fdg14/2ff9fff7g11/7g12/bbffffffffbfbbff37g158/7fffffffffbg13/7fffff6",
  "fffaf7fff3f7fffffffffbg13/7fff6fffffff6fffff7g11/6fff6fefffefefffefefffbfefffag167/7ff",
  "ffb99ffdffffffff9ff5ffdffffb9ff7bffff1bfbfffb9fffffffff5ffdg34/5g11/3bff9fdbffffddffff",
  "ffafefag16/bbfaffaaf7fefffffffff3fff3f3f637f2f726fffffffff6fff7f77ffbffb6fffffffafeaff",
  "3ff3ffffffff6fff6faffaffef6f2fffffbfffffff3f733g13/7ff7dfffffdfffffff7fffff4fffff6g39/",
  "eg13/7ff7ffffffff4ff7fffffeg47/ebfffffffdfdffd4f5ffd6ffff9ffdadf4f1f6bfffa9feg11/5ffb5",
  "fffffffff3ff9fffbffffffff6fffffefffag17/89dfbff9efafeg17/dbcf9aff5fcffdffcffdffffcd4f4",
  "25ffff2fbcffacfffefff5f57fd5ff35fffffff5f37fb5ff7ffffffff6ff66ffffaeffffffbefbfffffdfd",
  "9g18/dffffdffdfddefbfffffffffdf5ffdffff1dcf4f7fcf5f7fffffffff6g13/5g25/cfffdfffffbfeff",
  "f3fefffbfefag11/efffffffffdfffddffffdfcfffeffffffdffffff6fff4dff7f5fcffecfffffffef6f7g",
  "10/74g13/7ff7ffffffff6g13/efefffffffefeecfffffffffefeg27/cfffff6fffffff5fffcedfff577ff",
  "ffecg16/76g28/6g10/7f6fffdfdffffeefff77ffffffbg19/afffbf3ffffbffffff3fff7f3fff7f2f7f7b",
  "ffffffef7f7fffffff7g17/7g17/afffffffffbbffbffbffffff3f3f3bffffafffffff5fff5ffffeffffff",
  "ff1ffffbffffff2fff2b0fff1fffffffcffag14/1ff35fffffff8ffaff9g11/4ff64feffeefffffffeg11/",
  "1ff77bffbg12/7fdfffffffffbffffaffbg14/eg26/dg50/bffbffbbfbg18/7ffffffffag10/8fff5f4fff",
  "2fffffff5aff2fbeffeg11/5f5fff9ffbffffffff8ffaff5g11/6ffefffffeffffffffafdfffef9affdfff",
  "ffffeg12/77ffffeffbffbaf3fafffffffff3ffffbbffaff3ff26ffffeefffefff7f77g14/3f2fff7ff3ff",
  "ffffff7ff77fffffffffeg18/bbbffefeg15/cad9df9ffffffffbeg11/efeadfcfdfefffffffffefffdg17",
  "/dfaaf9g12/cfffeg13/ef9fdbff9bdbdffffdg146/efeg16/efdg14/efffffffff7fe67g10/eefff7f7f7",
  "f7g15/7f7ffd7ff7g18/eg18/dfffffdbg11/dg11/9fffffdfffffefffffbfffff8fffffbfffffdfffffeg",
  "11/9g11/bfffff9g11/efffffbfffffefffffbfffffafffff9g161/7fffffffeedfffffff5g11/7fffefff",
  "ffdg15/7fffffffff5fffcfffffffdfffff7g11/dfffcfffffffff7g13/dfdg17/dg11/9f9fff9fffffef6",
  "fffafff8f8f4f1f9fff6fffffbfef6f7fff5fffdg17/dg11/cfffffffffafffffffbg17/"]

/-- Packed bitset 50 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask50 : Nat := sunMask% [
  "g312/9g11/5ffffdg16/5fffffdfffffff5ffffd3ff77g10/3g42/ddffffffbg22/9g18/3fff7f9fdfffff",
  "bbfbdg11/5fdffdbffffbffffffff7bg25/bg21/bg59/7g23/7g10/ag48/7g166/eebbffdg11/6fffffffb",
  "bfffe9fffffdfffffffff7ffffff7g16/2ff9g28/bbg184/bg19/efffbf7fffff7fffffffffbg49/efffff",
  "eg11/eg299/bg21/bfffffbg13/3fff3f3f7b7f7f73g10/7fff7ff7ffbffb7fffffffffebg23/bffffefbg",
  "34/7dfffffdg13/4fffff6g143/7ffffffffbffffbg24/b7fffffffff3g73/dbdfdg14/dffffff5fd35fff",
  "fbfbdg11/5fd7fd7ff37fffffffffb7fbg21/bfffffffbffffffffdfdg24/dffffddg17/dffff3fff4f7ff",
  "f5f7fffffffff6g13/7g41/3fffffffffag31/dg19/7fff7fffff7fdfffdg11/7g65/dg45/7fffffff7fff",
  "fedffff7fffffedg57/7f7g16/7g26/afffbg13/bfffff3fff7f3fff7g11/7g53/bg13/7fff3g43/7fffff",
  "7fff7g10/eg14/7fff7g55/7ff77g78/dg59/bg27/eg14/7f6fff2fffffff7eff3fbfffeg11/7f7fffbg47",
  "/efffffffbg30/eg20/7ffffffffefffff77ffffeffffeg96/efddg11/eg11/effbffdg17/dg20/bg32/eg",
  "11/dffffdg182/efffffffff7fef7g15/7f7f7f7g17/7g359/efdg19/7fffffffffdg15/7fffffffff7g57",
  "/dfdg149/"]

/-- Packed bitset 51 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask51 : Nat := sunMask% [
  "g312/9g33/5bfffbdg12/d1fff5bfffffffff7ff3ffbffffffff7fff7g17/dffffffdg38/cffdg10/6dffc",
  "g13/efffffffffdffdffff6g29/efffffeg15/efffffff7g291/eg20/bffffffffcfffff7ffffffff9g27/",
  "7fdg14/effdfff7g11/7g13/bg14/3g461/dg19/b9ff7ffffffffbfffbdg12/dg34/7g11/3bffdfdffffff",
  "dffffffafefeg22/eef7feg15/3f6f7f2ff6g10/7ffffff7ffffff6fffffffefeeffbff7ffffffffefffef",
  "ffffffff7g15/3f777g16/7dg13/7fffff5g45/eg13/7ff7ffffffffdg71/7f7g12/bfffffffbg39/bffff",
  "ffff7g28/bfffffbg23/bcf9fffffefffffdfffffffcd6ffe7ffffafbdffaefffefffff5ffddfffdffffff",
  "f7fffff5g11/effe6ffffbeffffffbg30/dg13/bfffffffffdg11/cf6fffcg13/6g39/eg25/ag11/eg13/d",
  "dg17/dg11/dff7f7g15/6f7g11/4g53/eg11/eg27/dg13/5fffdedffff7fffffecg17/6g28/6g12/7g11/e",
  "fff77ffffffbg23/bf7ffffbg12/3fff7f2fff7bg18/7g35/efffffffffbg13/bf3f7bffffefffffff5fff",
  "5ffffeffffffff5g15/ef5fffdg10/eg14/dfffdfffffffcffeffdg11/4ff66fefffeg19/5ff77g18/dg17",
  "/bg41/dg57/bfbg27/eg10/afff5f5g11/5affffffffeg13/5fff9g17/dg14/eg16/dfffef9bffdg20/7g1",
  "4/3fag14/bfffaffbff26ffffeefffefffff77g14/7fefff7ff3ffffffff7fff7g30/bg20/def9ffbfffff",
  "fffbg12/effaffcfffefffffffffeg21/dfeefdg12/cfffeg15/dfdfff9bffdffffdg146/efeg16/efdg24",
  "/7fe67g10/eefff7f7fff7g20/d7ff7g18/eg25/bg53/bg11/eg41/eg29/bg195/efffffdg15/7g13/eg29",
  "/efffffffff7g33/dg11/9fffff9fffffff7fffffffff8f4f1f9fff7fffffffef6fffffffffdg17/dg11/c",
  "fffffffffeg25/"]

/-- Packed bitset 52 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask52 : Nat := sunMask% [
  "g312/9g33/5ffffbdfffffff5ffffd1ff75g10/7g43/dg38/eg13/7fffcg26/dffff7g29/7fffffffffeg1",
  "1/efffffff7dg311/bffffffffefffff7ffffffffbg27/7g16/effdg15/7g13/bffffffffbffbffbg159/7",
  "g23/7fffffefffbf7fffff7g23/7fff7fffffff6g17/6fffffefffffeg15/bg295/bg29/7fefffffffff3f",
  "ffff3f77ff7ff7g10/7fff7ff7g16/eg15/7g13/7g15/7f77g14/7ff7dg19/5fffffeg65/dff7fffffeg62",
  "/5f7fff6ffffffffaffefffffffffdfeg28/dg12/6fffffeg21/bddfbffdg24/dfdfff7fffffffdfffffff",
  "ff7ffb7ffffbfbdffbffffffff5fdffddffbdfffffff7g21/7ffffbfffffffbg41/dg24/cf6fffcg13/6g3",
  "9/eg11/eg13/ag59/7f7ffffedfffffffff6f7g10/7dg39/eg12/eg46/7fffffff7ffffedffff7ffffffdg",
  "46/eg12/7fffffdffffeffff77ffffffbg23/bf7g11/bfffffffff7f2fff7g19/7g35/efffffffffbg15/3",
  "f7fffffbfffffffdfffdffffeffffffff3ffffbffffff3fffbb1fffbg10/ag14/9ffbdfffffffdffeg14/5",
  "ff77ffffeg20/5ff77bg27/bffffaffbg41/dg56/bffbg27/eg10/afff5f5fff2fffffff5affffffffeg11",
  "/5f5fff9ffbg29/efffffeg10/dfffff9fffdg20/7g14/7fefffffffff7ffffffffefffff67ffffeffffeg",
  "21/7feg15/7fff7fffffffffeg41/defdg24/effaffcg13/efffdg17/dfeefdg12/cg25/9fffdffffdg192",
  "/7fef7g21/7g20/dg41/dfffffdbg11/dg11/dg17/bg11/bg11/eg41/eg11/eg17/dg201/dg15/7g87/dg1",
  "1/9fdfffbfffffff7fffffffff9f5f1g15/7fffffdfffdg29/dg35/"]

/-- Packed bitset 53 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask53 : Nat := sunMask% [
  "g312/9g11/5ffffdg16/5bg10/7ffffffd1fff5bfffffffff7g14/5fff5g18/bffffddg27/eg10/cffdeff",
  "fffffff7ddfcfffffffffcfffffefffffffd7fdg14/67g14/dffeffffffffeg13/effffff77g309/eeffff",
  "deffffcfffff7ffffffff9fffeg16/7ffffff7fdg14/6ffdg15/7g13/bg14/7g169/bg19/efffbf7fff3f7",
  "g53/6fffffefffffefffffefffffeg177/99g17/dffffb9g11/bffff9g12/dg34/5g11/3bg11/dffffffbg",
  "21/bffffbbfffefffffffff7fff7f3f6b7f7ff37fffffffff6ffffff7ffbfff7fffffffffeg15/7fff7fbf",
  "fbffffffbg13/7f733g23/dg13/4fffff6g65/cff7g68/7f7fff7ffffbfffbff7fff7bffffbg27/7g15/7g",
  "28/bfffffbg22/dbdf9bg13/dfffffd5fd75ffff3fbdfffdfffffffff5ffddfffdg10/7g14/7ff77ffffbg",
  "10/bfffffdfd9g28/dfffbg19/1fff4fffffff7fffffffff6g13/7g29/dg11/3fffffffffag25/dfffffdf",
  "dg10/dffffff7fff5dffff7fdfffdg23/dg25/7g27/dg39/eg13/5fffeedffff7fffffeg18/7g28/eg12/7",
  "g16/7g30/bg17/7f3fff7g25/7g35/bfffffffffbfffbfffffffff7f7f3g17/dg13/dg11/7fffff5g11/cf",
  "feg14/5fff5g25/5ff75feg11/eg11/5ff77g18/dfffffffffbfffffffbg41/dg53/bfffffbg27/eg10/af",
  "ff5f6fff6fffffff5bff3fffffeg13/5fff9g32/eg16/dfffef9fffdg20/7g16/efffffffff7ffffffffef",
  "ffff77ffffeffffeg23/7g15/7ff77g52/efbdg10/bg12/efffffdg53/eg17/eg11/dffffdg192/7fef7g1",
  "5/7f7fff7g17/7g87/eg11/eg17/eg41/eg11/eg11/eg175/eedfffffffdg21/dg15/7fffffffff7fffdg2",
  "5/dfffdfffffffff7g13/dfdg29/bfffffbg11/efffbfaf7f3fffff7fffffbfef6fffff7g33/eg17/bg17/"]

/-- Packed bitset 54 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask54 : Nat := sunMask% [
  "ffafffbfbbff5ff7ffffaaffbfafffdg17/3feaff7ff6ffffffffbfaeffffdg15/5fd7fffff7g20/dfdfff",
  "7feeffffe3ff7f9fffffffffbfffbbfff66fffbbfb3faf2f7ffffbg12/6f72fb3ffffffffbffffbaffffff",
  "ffefffebffffff6g10/bg12/efffffffff3fffffffefefefffbffbg28/bfffff7fffff1g16/3dbfffbdfff",
  "fbbffffffdffffd9g11/dfffbdbg15/bfbffff99fffffffff7fdg296/effffffffd7fffffff2ffd3f3g21/",
  "3fffff3ffffeg20/dffdffffff7fdffcg23/cbf5ffd7f6fffbfcffd3f1g447/7ff7fffff3fffff3ff3ffff",
  "f7g17/3ff3fffffbffbg23/7ff7g32/7g11/3fffffefeg13/6fffffffef6e7fdfffefdfff7fffffffef6ff",
  "fcffffedfffdfef66ffffffffcfdfdcffffffffdeg26/df5fdfcf7ecdg12/afffafbfffbg17/3f7fff6eg1",
  "2/3ff77f6ff6eeffffffaffeg26/bff77g17/eebfffff6ffefeffffff7fff7g11/ddfff6cfeff7fcfff7ff",
  "ffffcc5fffdfffffffeff6fe6ff6deg18/cfffccffffffdffefc7ff7g18/dcg22/ddefafffffbbbfffffff",
  "effefeg10/6a7f3b3fffffffffeafa6fffebffffefffbbbg22/6fefffb7g13/efffaaffffffff7ffbfffb2",
  "efffffbg15/eefffffff7fbfffdfffccdffbg10/7e7ffffafadffacfffaabeffffffdf9fdfffffff7fffff",
  "5fff5g13/cffb9fffffffff7f9dffffbg13/dfbfffdffffdeffffc7f2fffffffff5f3fffffffff6f6ffe4f",
  "fffeg59/eg14/effe7f7ffdffeffffffffdffffcdffffff6fefffffffccg12/6f6e7g13/ef667fffffffef",
  "ffcfffffffcffefcdfffdg13/dfffddffffddcfeecfcfe76dg10/efffdg12/7g28/667ffff6effffeeffff",
  "eg12/eg39/df7fffefefffff6fff7fffbfbfbg13/ef6fffff6f7f3fff7bffff3fffffff3f7f3b2g23/efff",
  "fag12/3fff7bg12/efffbabfffbg13/3f3f7bafffbfbffbff7fff7feffefe6fffff3fff7g13/3ffbbg16/a",
  "feg18/effefebffbg24/3g11/3ebfffffbfbg12/7fdeff7feffffff9fffe8ff7f7fffffff2f7f7affffffc",
  "ffbeg12/dcf9ff8ffffff5fd7fd5ff77g13/cfffe8g12/9fd37dbf1ffbfffffffffbff7ff6ffef9affff3f",
  "ffffffff5g11/2f62fffff3ffeffaffefffffff57ffcf9g15/dg23/dfffffff6effcfcbg10/afffffbfb9f",
  "ff67g17/cdff9bbfffffffffefbafff2cffffecfff223fff57fdg21/35bg20/df9dg16/59ffffffdfdffdf",
  "fffffef8af9fffaaffffffaffbbffffffffeffafacffffaffffffefbffeffffffcfffcfffffffcfdefcfff",
  "bdbg20/df9fdfff99dfdbbffffff9g146/efefffffdfffffffff6ffcff7f6g11/5fffffffffeefefffffff",
  "ffecfffff7fff7ffdg15/6fcffffdg17/ccg10/ccfffffdffffddefefefffbfffdfff7fff9fff3fff2fdff",
  "fef7fbf3fffffffffefbf3fffffcfffefafaf7g19/5fdg27/9fffff6fefafffffffff9g156/bbffffe6fff",
  "fefdg10/69g16/3bfffeeffffbffff3b3fffffffffdffdg15/bg22/5f7dff7ff9fffbbffffffbffffffdf9",
  "f9ddfff4def6ffcbf7fff9fff5dff3f3fffffffaf6f3f9g11/efff3effffffcfffccg12/bfffdg18/e9fff",
  "fdg12/bfbfdd"]

/-- Packed bitset 55 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask55 : Nat := sunMask% [
  "bfafffbfbbff5ff7ffffaaff3fafff1g17/3fe2ff7ff6ffffffffbfaaffffdg15/5fd7fffff7g20/dfdfff",
  "7feeffffe3ff3f9fffffffffbffbbbfff66fffbbfb3f2f2f7ffffbg12/6f72fb3ffffbfffbffffbaffffff",
  "ffefffebffffff6g10/bg12/efffffffff3bffffffefefefffbffbfffffffffbg18/3fffff7bffff1g16/3",
  "dbfffbdffffbbffffffdffffd9fffffffff7fdfffb5bg15/bfbffff99fffffffff7fdg296/effffffffd7f",
  "ffffff2ffd3f3g21/3fffff3ffffeg20/dffdffffff7fdffcg23/cbf5ffd7f6fffbfcffd3f1g447/7ff7ff",
  "fff3fffff3ff3fffff7g17/3ff3fffffbffbffbg20/7ff7g32/7g11/3fffffefeg13/6fffffffef667fdff",
  "f6fdfff7fffffffef6fffcffffedfffdfef66ffffffffcfdfdcffffffffdeg26/df5f5fcf7ecdg12/afffa",
  "fbfffbg17/3f7fff6eg12/3ff77f6ff6eeffffffaff6g26/3ff77g17/eebfffff6ffefeffffff7fff7ffff",
  "fffdfffddfff6cfeff7fcfff7ffffffcc5fffdfffffffeff6fe6ff6deg18/cfffccffffffdffefc7ff7g18",
  "/dcg22/ddefafffffbbbfffffffeffafeg10/6a7f3b3fffffffffeafa6fffebffffefffbbbg22/6fefffb7",
  "g13/efffaaffffff7f7ffbfffb2efffffbg15/eefffffff7fbfffdfffccdffbbfffffffff7e7ffffafadff",
  "acfffaabeffffffdf9fdfffffff7fffff5fff5g13/cffb9fffffffff7f9dffff3g13/dfbfffdffffdeffff",
  "c7f2fffffffff5f3fffffffff6f6ffe4ffffeg59/eg14/effe7f3ffdffeffffffffdffffcdffffff6f6fff",
  "ffff4cg12/6f6e7g13/ef667fffffffefffcfffffffcffefcdfffdg13/dfffddffffddcfeecfcfe76dg10/",
  "efffdg12/7g28/667ffff6effffeeffffeg12/eg39/5f7fffefeffff76fff7fffbfbfbg13/ef6fffff6f7f",
  "3fff7bffff3fffffff3f7f3b2ffffbg18/effffag12/3fff7bg12/efffbabfffbbg12/3f3f7bafffbfbffb",
  "ff7fff7feffefe6fffff3fff7g13/3ffb3g16/afeg18/effefebffbg24/3g11/3ebfffffbfbg12/7fdeff7",
  "feffffff9fffe8ff7f7fffffff2f7f7affffffcffbeg10/7fdcf9ff8ffffff5fd7fd1ff77g13/cfffe8g12",
  "/9fd37dbf1ffbfffffffffbff7ff6ffef9affff3fffffffff5g11/2f62fffff3ffeffaffefffffff57ffcf",
  "9g15/dg23/dfffffff6effcfcbg10/afffffbbb9fff67g17/cdff9bbfffffffffefbafff2cffffecfff223",
  "fff57fdg21/35bg20/df9dg16/59ffffffdfdffdffffffef8af9fffaaffffffaffbbffffffffeffabacfff",
  "faffffffefbffeffffffcfffcfffffffcfdefcfffbdbg20/df9fdfff99dfdbbffffff9g146/efefffffdff",
  "fffffff6ffcff7f6fffffffff7f5fffffffffeefefffffffffecfffff7fff7ffdg15/6fcffffdg17/ccfff",
  "fffff7fccfffffdffffddefefefffbfffdfff7fff9fff3fff2fdfffef7fbf3fffffffffefbf3fffffcfffe",
  "fafaf7g19/5fdg27/9fffff6fefafffffff3f9g156/bbffffe6ffffefdg10/69g15/b3bfffeeffffbffff3",
  "b3fffffffffdffdg15/bg22/5f39ff7ff9fffbbffffffbffffffdf9f9ddfff4def6ffcbf3fff9fff5dff3f",
  "3fffffffaf6f3f9g11/afff3effffffcfffccg12/bfffdg18/e9ffffdg12/bfbfdd"]

/-- Packed bitset 56 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask56 : Nat := sunMask% [
  "g346/dbfffbdg12/dffffd9g11/dfffbg19/bg17/dg1030/6fffffffeg11/dg11/efffffcffffedfffffef",
  "eeg52/7fffff7fdg13/afffeg23/bf7g17/bfffff6ff6ffffffffeffeg26/bff7g38/7fff7g16/6cffff7f",
  "eg11/c7g11/effefe6ff7feg22/ccg11/c7ff7g65/efeg11/a7f7g12/afeg41/efffbg14/efffaeg16/eef",
  "ffffbg26/bffffffffcg15/efffffafafffaefffeefeffffffff9fdfffffff7fffff5g17/cffb9ffffffff",
  "f7fbfffffbg13/dfbg17/bfffffffff5g11/efffff4g79/eg11/eg13/cdg17/cg32/667g11/cg10/efcg22",
  "/ddg10/dfffffeg15/dg12/7g29/effffffefffffeffffeg12/eg41/7g11/efff7fffffffbg15/7fffffff",
  "ff7ffffbg12/bfffff2g28/ag12/bg17/effffag18/bf3f7bffffbfbffbffffff7ffffefeffffffbg17/bg",
  "20/efeg18/effeffbffbg24/3g13/bg20/7fdg17/ag17/effffffdg16/dg18/5g17/dg38/bff7ffffffffb",
  "ffffbfffffffff5g20/bffeg13/5fffff9g15/dg31/7fffcfdbg16/bfbbfff67g36/efff2effffeeffffff",
  "fff57fdg21/3g42/79ffffffdg13/8af9fffafffffffbg12/effafecffffeg11/eg10/cfffffffdffefcg3",
  "4/dfdffbbffffff9g146/efeg18/cg27/efefffffffffeefffff7fff7g18/efcg22/eg18/dfffffdg297/b",
  "bffffe6ffffeg35/eefffffffff7g53/7f7fff7ffffffbg14/df9f9fdg11/bfffffbg17/ag17/eg15/cg13",
  "/bg47/"]

/-- Packed bitset 57 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask57 : Nat := sunMask% [
  "ffffffbfbfffdfffffffbfffbfbg41/bfffffdg17/dg47/9fffffffffbfffffffff7fffbbfbbfbf3ffffff",
  "bg32/bbg13/bg17/bg22/3g15/bg459/bfbg27/bg37/dg27/bg13/dfffff9g489/bg11/bg221/bg95/bg23",
  "/bg21/7g153/bg26/bg32/bbbg29/7g17/bbg15/b7ffffffbg34/dddg22/bg10/bfffffffff9g15/dfff5g",
  "13/dfffdg51/bfffffffffdg17/dg88/dg11/dfffffdg16/ddg33/7g12/dg13/dfffdg34/7fdg27/7g102/",
  "7g11/7fffffffbfffbg23/7fbfff7g19/bg41/bfff7g41/7fffffbg11/7g52/bg26/bg27/3g11/3fffffff",
  "bg16/dg17/dg44/9ffdg12/dg17/dffffdg20/9g12/bfffff7ffffbbffffbfffffffffdg20/bg22/9g15/d",
  "g55/bfbdg46/dg10/b3fffd7g48/bg17/59g729/bbfffff7g18/dg32/bbbfffffffffdffdg40/7g25/df9f",
  "bddfff7dg12/bfff7dg18/9g28/dg12/bg23/bg22/d"]

/-- Packed bitset 58 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask58 : Nat := sunMask% [
  "g150/bffffbfff77ffffbfbbfff3ffffffbg18/bg13/bbg13/bg40/3g15/bg60/bfbfffbdffffbbffffffd",
  "fffff9g11/dfffbg17/bfbffffbbg11/dg318/bg95/bg17/bf9g595/7g19/dg17/dfffffdg83/bg27/bg28",
  "/7g38/bff7g20/bg21/7g11/ddfff7fffff7fffff7fffffffdg47/dg11/dg22/dg60/bffbbg28/bbbg28/b",
  "g18/bbg23/bg35/dfffbg17/bfbdffbdffffbbfffffffffdg15/dg17/dffb9g11/bfffffbg15/bg17/bg27",
  "/dg100/dfffffdg17/dg33/77g47/ddg17/dg130/7g19/bfffbg23/7ffffffbg18/bg28/bg12/bg22/bg18",
  "/bfbf7bffffbfbffbffffff7g13/bg65/bffbg24/3g13/bfffffbg16/dg12/bffffdg41/dfffffdg12/dg1",
  "7/dg23/bfbg12/bg11/bffffbfffffffffdg20/bfffffbg10/dfffff9g15/dg35/dffbg16/bfbbfff77g21",
  "/bg30/b3fffd7fdg21/bg42/79g316/7g108/dfffffdg297/bbfffff7g51/bbbg53/7g25/df9fbddg17/bf",
  "fffdffbg44/dg12/bg23/bg23/"]

/-- Packed bitset 59 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask59 : Nat := sunMask% [
  "ffffffbfbbff7ff7ffffbbffbfbg21/3ffbg14/bfbg21/7ff7g41/bff7fbg1443/bfffbfbfffbg17/bf7g1",
  "7/3ff7g44/bg41/7g15/dffff7dffff7g12/ddg15/7ffffffdg23/ddg12/7ff7g42/ddffffffffbg26/bg1",
  "5/bfbg14/bbbg28/bg35/bbffffffbg30/dffffddg22/bg18/df9fffffffff7fffff7g17/dg83/dg105/dd",
  "g16/ddg33/7g12/dfffffffdffffddfffdg25/dg10/dg27/7g29/7g92/bfffbg25/7g17/3fffbfbg83/3fb",
  "fffbfffbg25/bg17/bffbbg16/bg26/bffbg24/bg13/bg20/7fdg17/9g12/7ffffbg42/5ff7g14/dffff9g",
  "23/bfffffffffbff7ffffffffbffffbfffffffffdg20/bg16/dfffdf9g15/dg55/bfbbg22/ddg17/bffffd",
  "g10/7ffffd7g23/3dbg22/bg17/d9g298/dg29/dg36/dg17/dg22/ddg17/dffffddffffffffbfffdffffff",
  "fbfffffffbfdg21/bg37/5fdg47/9g156/bbg41/bg46/bg50/df9f9fdfffddg12/9fffddg12/bfffbf9g41",
  "/bg47/"]

/-- Packed bitset 60 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask60 : Nat := sunMask% [
  "g150/bfbffbfff666ffffffbfffaaff2ff2g12/ef6676bffff6effaeffffeg12/2fffffffefeffefff3fff",
  "fffffeffeffeff22fafe236fffeffefefefff3f7fffffffffbbg14/9fbffbffffffff7g19/5bdffbdfffff",
  "ffdf7ff5ffbf91fffffffff7f59ffbg28/7fffdffffdfff753ffffffffdffdg11/6ffffffffeff4g10/6cf",
  "fcffeg10/effffffefffffdffcf64g28/6fffff6dff6ff6ffffffffefeeff5f75g155/dfffefeffdefdfff",
  "fffffeffcg10/defffefffffeceg20/cffcffffffffeffcg22/ddffefeeffceg10/dg579/bfffbfffdfddf",
  "fff77ffffff9f9bbbff7fffdf5fffffffb99f7ff59ffff7dffbg44/dfff7fffffffbf7b3bffdfdffffffdf",
  "fffffafefeg12/efffffafffeebff6ffag10/7bbf677faff6faffffffef7effff77g16/eefebff7fffffff",
  "feff66ffff66bbf777bfffeffffffffbf777fffffbfffff9bfff6c6fff7f2ffffbbbffff6dfffffffff8fa",
  "ff6f6aff6e6g22/82g11/efff7ffffffffdffffffff6d3bfffb7fffeg20/dfffddg20/2ff8df7ffffffffe",
  "ffeadcg10/dfeffefeg20/effcfffbffffffffefffefcfff2dg16/e8fffff9efag21/cf9ffaff6ff4ffdff",
  "fffffccef7a3ffffaf2dffaefffeefedf5ff5ff9f9g12/7dg11/effe6fcffaffff6a32ff6fffffffbg13/d",
  "fbg11/7ff5ffbg20/def6ff7cffff7ffffffff7g39/eg11/effff7ffffffffag11/efffffbfbdfffeccfff",
  "7g13/0g11/cff7f7ffffecfffffffff6e7fffffffffef4fffffffffeefcg21/751ffeeeaffeedfffffeg11",
  "/efffdfdg10/7g10/7fffff7fffffff5fff5e5ffff6cfffffcffffeg12/6g28/6g12/6g10/eefff77ffbff",
  "fbfbg13/7fffffbfbffffff7g10/bebf7f37afff77g23/6g12/bg17/effff7bfffbfffefffffffffbf3f7f",
  "ffffaf9ffbfddfff5ffff6f6ffffffbffffddfffffffff2fbff697fffffffffafffffff6g10/9fffffffdf",
  "f6ff9ffbffffffffdffeeg25/bff755ffbg14/dfffffffffbfaffaff8g17/dg23/dfffffag27/7fffff7g1",
  "6/bbfbg15/bg16/9fffff2fffdf5fffffffff8f4bfffffbffeg13/5fffff8g15/dg31/4fffdf9bg14/bfbf",
  "bbfff667ffffffbffbbbbf2ff7ffdffffffffcbfdabfbff26ffffeefff6f7fff57f5g14/effffff3g12/7f",
  "ffffffbfeafeg15/779ffffffdg13/deffffbfffffbg15/effaffcfffcfffffffffefffdfffffffef8ffff",
  "fffdfeefffffbffffffffcfffeg15/dedfdf9bbg153/efefdg14/6f4dfffeeffffffdg11/dfe674ffffffd",
  "ffeefffffffff7g15/dffef4fff7g11/effdfff6ffffffeff7fffdffffdfffffdg297/b9ffffeefffdeg10",
  "/ag13/affffb9ffffecfffffffff7g11/efeg29/eg10/befff5fdffffaefffffdfffffffdfbf9fdfffffff",
  "5fff9f9fffbfffffff7fffffffff8f4f1g13/ef6f7fffffffff9f8g13/dg11/cfff6fffff0fbfffag19/"]

/-- Packed bitset 61 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask61 : Nat := sunMask% [
  "g150/bfbfbbfff666fffffbbfffaaff2ff2g12/ef6676bffff2effaeffffeg12/2fffffffefeffefff3fff",
  "fffffeffeffeff22fafe232fffeffefefefff3f7bffffff9fbbg14/9fbffbffffffff7g19/53dffbdfffff",
  "ffdf7ff5ffbf11fffffffff7f59ffbg28/7fffdffffdfff753ffffffffdffdg11/6ffffffff6ff4g10/6cf",
  "fcffeg10/effffffefffff5ffcf64g28/6fffff65ff6ff6ffffffffefeeff5f75g154/ddfffefeffdefdff",
  "ffffffeffcg10/defffefffffeceg20/cffcffffffffeffcg22/ddffefeeffcedfffffffffdg579/bfbfbf",
  "ffdfddffff77ffffff9f9bbbff3fffdf5fffffff999f7bf59ffff3dffbg44/dfff7fffffffbf7b3bff5fdf",
  "fffffdffffffafefeg12/efffffafffeebff6ffag10/7bbf677faff6faffffffef7effff77g16/eefebff7",
  "ffffffffeff66ffff66bbf777bfffeffffffffbf777fffffbfffff9bfff6c6fff7f2ffffbbbffff2dfffff",
  "ffff8faff6b6aff6e2g22/82g11/efff7ffffffffdff7fffff693bfffb3fffeg20/dfffddg20/2ff8df7ff",
  "ffffffeffeadcg10/dfeffefeg20/effcfffbffffffffefffefcfff09g16/a8fffff9efag21/cf9ffaff6f",
  "f4ffdfffffffccef7a3ffffaf2dffacfffeefedf5ff5ff9f9g12/7dg11/cffe6fcffaffff6a32ff6ffffff",
  "fbg13/dfbg11/7ff5ffbg11/7ffffffffdcf6ff7cffff7ffffffff7ff7g36/eg11/effff7ffffffffag11/",
  "efffffbfbdfffeccff77g13/0g11/cff7f7ffffecfffffffff6e7fffffffffef4fffffffffeefcg21/751f",
  "feeeaffeedfffffag11/efffdfdg10/7g10/7fffff7fffffff5fff565ffff64fffffcffffeg12/6g28/6g1",
  "0/7f6g10/eefff57ffbfbfbfbg13/7fffffbfbfbffff7g10/bebf7f37afff77g23/6g12/bg17/effff7bff",
  "fbfffefffffffffbf3f7fffffaf9ffbfddfff55fff6f6ffffffbffff5dfffffffff2f9ff217fffffffffaf",
  "ffffff6g10/9fffffffdff6ff9ffbffffffffdffeeg25/bff755ffbg14/dfffffffffbfaffaff8g17/dg23",
  "/dfffffag27/7fffff3g16/bbfbg12/bfbbg16/9fffff2fffdf5fffffffff8f4bfffffbffeg13/5fffff8g",
  "15/dg31/4fffdf9bg14/bfbbbbfff667ffffffbffbbbbf2ff7ffdffffffffcbfdabfbff26ffffeefff6f7f",
  "ff57f5g14/efffbff3g12/7fffffffbfeafeg15/771ffffffdg13/deffffbfffffbg15/effabfcfffcffff",
  "fffffefffdfffffffcf8fffffffdfeeffdffbffffffffcfffeg15/dedfdf9bbfffffdg147/efefdffffdff",
  "fffffff6f4dfffeeffffffdg11/dfe674ffffffdffeefffffffff7ff7g12/dff6f4fff7g11/effdfff6fff",
  "fffeff7fffdffffdfffffdg297/b9ffffeefff5eg10/2g13/affffb9ffffacfffffffff7g11/efeg29/eff",
  "fffffff7bafff5fdffffaafffffdfffffffdf9f9fdfffffff5fff9f9fffbfffffff7fffffffff8f4f1g11/",
  "dfef6f7fffffffff9f8g13/dg11/cfff6fffff0fbfffag19/"]

/-- Packed bitset 62 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask62 : Nat := sunMask% [
  "g312/dg33/dfffffdfffffffdffffdg15/7g43/dg38/eg13/eg17/eg12/dffefeg35/efffeg11/efffffff",
  "fdg1008/efeg29/eg21/eff6g10/7ffffff7g16/eeg14/effffffffeffff7g17/77g17/7g20/dg71/dffff",
  "ffffeg64/7g12/efdg10/dfeg28/dg12/efffffefffeg18/dfffffdffeg21/cfdg11/dfffffffffeffefff",
  "ffeffdffeffffefffdfdffdg30/effeefffffffffeg69/efffffcg13/7g39/eg11/eg13/eg11/eg14/dg39",
  "/ecfffffffffeg11/efeg39/eg85/cg17/eg28/6g12/eg10/effff77g56/eg59/eg25/7fffffffeg41/eg1",
  "6/eg26/dffeg14/dg32/7dg18/dg14/eg44/dg98/efffdf5fffffffffcg11/eg13/5g53/dfffffdg24/7g1",
  "6/eg18/efffff6effffeefffefffffdffdg14/eg29/eg18/7fdg20/dg27/efffffcfffefffffffffefffdg",
  "17/dfeg15/cg25/dg155/efeg46/efdfffffffffeefffffffff7g18/eg17/eg25/dfffffdg320/eg13/eg2",
  "1/7g11/efeg29/eg17/dg11/dg13/dg11/dfdg11/7fffffffffdg19/7g39/dg35/"]

/-- Packed bitset 63 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask63 : Nat := sunMask% [
  "g150/bffffbfff667ffffffbfffaffffff3g18/bffff7effeeffffeg12/eg16/bffffffffeffeffefffffb",
  "ff337ffffffffefffffbg61/5bfffbdg12/5fffff9fffffffff7fdfffbg37/dg14/dg26/7g28/eg47/6fff",
  "ffefff7ff7ffffffffeffeff5ff7g284/dg589/dfffff7fffffffdfdfffffffffdg17/dfffffdg47/dfff7",
  "fffffffff7f7g19/afffeg23/eg25/eff6feg14/7g21/bff7ffffffffeff66fffffebbf77fbfffeg10/777",
  "g11/dffff7effff7f6g11/6dg17/effef6g22/eeg11/efff7g25/7fffeg20/dfffddg23/8ff7g25/dg30/c",
  "fffbffffffffefffefefffag18/cfffff9g24/cfdffffffffeg21/afadffaeffffeffff5ff5ffdg14/7dg1",
  "1/effe6feg37/bg14/5ffbg27/cffff7g48/eg25/eg11/effffffffdfffefdg17/4g32/6e7g58/edg17/ef",
  "ffffdg47/cfffffcffffeg12/eg28/6g12/7g10/effff77ffbfffbg15/7g14/7g18/afff77g23/eg12/bg1",
  "7/efffffbfffbg13/bf3f7fffffffbffbffffff7ffff7f6ffffffbg62/effbffbg11/eg26/bfffffffbg14",
  "/dg17/eg41/dfffffeg51/bg17/bg16/9fffffffffdg20/bffeg13/5fffff9g15/dg35/dfdbg14/bfbfbbf",
  "ff67g13/bg23/bff26ffffeefff6f7fffdffdg21/bg12/7fffffffbffbg17/77dffffffdg13/dfffffbg27",
  "/cfffeg23/efffffffdg17/cg25/dg157/eg16/7f7ffffeg34/eefffffffff7g36/effffffeg322/bbffff",
  "eeg40/eefffffffff7g13/eg29/eg22/ag14/dfbf9fdg11/dfffffbfffffff7g69/dfff7fffffffbg23/"]

/-- Packed bitset 64 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask64 : Nat := sunMask% [
  "g159/6eg11/eg19/effeg30/eg25/effeffeff6effff7fffffeffffefffff7g27/dg13/7g19/dfffffdfff",
  "ffffdf7ffdfffffdfffffffff7fddg40/dfff7dg65/eg12/dffffedg34/eg15/effffffffdg1008/eg56/6",
  "g17/7g32/eff6fffff6ffff77fffffeg10/77g17/7effff7g14/dg11/effefffffeeg58/6g11/eg52/7g12",
  "/efdg10/dg30/dg12/efffefefffeg18/dfffffdg24/cfdg21/effefffffeffdffeffffffffdf5ffdg18/d",
  "g11/effeefefffffff7g41/7ffdg24/efffffcg13/7g39/eg25/eg11/eg12/efdfff7g35/edfffffffffeg",
  "48/7g84/cfffffcg17/eg28/6g23/effff77g22/7g33/eg59/eg25/7g24/7g29/eg41/6g17/eg49/dg59/d",
  "g102/df7fffffffffdg11/eg35/dg37/dg24/6g41/6effffeefffefffffdffdg63/7fdg20/dg27/efffffc",
  "fffeg13/dfffffffffefffffffdg17/cg25/dg157/eg16/7ffffffeg22/eg11/eefffffffff7g18/eg17/e",
  "ffffffeg328/eeg40/ecfffffffff7g13/eg29/eg17/dffffeffffffdg13/dg11/dg23/dg59/dg35/"]

/-- Packed bitset 65 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask65 : Nat := sunMask% [
  "g346/5bfffbdg12/dfffffbfffffffff7fdfffbg37/dg14/dffdg23/dg10/7dg16/eg12/dffff6g29/6fff",
  "ffefff7g11/efefffff7dg874/dfffff7fffffffdfdfffff7fffdfffffffffb99ffffd9fffffdffbg44/df",
  "ff7g11/3fffffdg13/afffeg22/eefff7g15/bfffffeff6ffffffffef7fffff77g17/effbff7ffffffffef",
  "ff6fffffffff7g15/bf777g16/7cg19/dg11/effeg30/eg16/7g50/dfffddg20/3ff9df7g12/afdg10/dg3",
  "0/dfffbffffffffefffefefffag17/edfffff9g24/cf9g11/dg12/efffffafbdffaefffefffff5ffdffbg1",
  "5/dg11/effe6ffffbffff7f3bg10/bg13/dfbg17/bg21/efffffcg13/7g39/eg25/eg11/effffffffdffff",
  "fdg17/dg32/6f7g11/6g10/efdg40/eg11/efffdfdg35/5ffffeffffffcfffffcg17/6g28/6g12/7g10/ee",
  "fff77ffffffbfbg19/bfbg25/afff7g55/efffffffffbg13/bf3f7fffffbfbffbffffff7ffffeffffffffb",
  "g15/bfbg14/bg29/effbffbg11/eg26/bfffffffbg14/dg14/bffbg41/dg33/7g23/bg17/bg22/bfffdf5f",
  "ffffffffaffbfffffbffeg13/5fffffbg15/dg37/dbg14/bfbfbbfff6g14/bf3g21/bff26ffffeefffefff",
  "ff57fdg21/3g12/7g28/779ffffffdg13/deffffbg21/effaffcfffeg23/efffffffdffeg14/cfffeg17/d",
  "fffdbg154/efeg16/efdg27/efdfffffffffeefffffffff7g18/efdfff7g11/effffffeg18/dfffffdg303",
  "/eeffffeg35/eefffffffff7g13/eg29/eg22/eg14/dfbf9fdg11/9fffffbfffffff7fffffffff9g31/bg2",
  "7/dfff7g31/"]

/-- Packed bitset 66 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask66 : Nat := sunMask% [
  "bfbfffbfb3ff7ff7ffbfabffbfafff7fafff7g11/3febfffff7ffffffffbfabfffff7ffbg11/7g17/7fe7f",
  "fbffbffffffff7fefffffeg159/9ff7dbg12/9fff9fffffff5fffddg16/dbdffbdfffffbffffffd9fffdbf",
  "ffffffff7fd3ffbffffffff5fffdffffbf9g11/bdffffdg440/afffff57fffff6fdffdefcffceffff4ffef",
  "f5ffcffdff9fffeffff9ffbfffbffff22fefff6fcg14/4ffcfff3g10/67g10/effaffeffaffefffff3g450",
  "/6ef9ffb9bcfcfdfdf0fafcff7fcff5fb98f62ff8f8ffadffbdfafaaaeff5efcg12/cf46ff9ff3ffffffff",
  "cf4fdffffffcefffaadf7ffbg12/afefefbff3bfffffffffebbfbffabf7f6feg13/3f6bff2f72efeffffff",
  "f7affff76ffafffefffffffefeeff3ff3ffffffff6f7fffbfffefff7g15/3f7fbg10/7fffff6ddcfffdeff",
  "ffefffffcc4fffdcfffffffff6df4ff6g11/7fffffeeccfffcefffffffffefc5ff7ffffffff5ff7cg25/df",
  "fffdffffffff3bbf7fffffeffabeffffffff2faa6f7ffeff7ffbffeaff6f2febefffffefaaeeffffffefaf",
  "ffffffff7f6efefffbffffffff6f6feg15/6ffbfffbaaffffbbg15/6ff8f9afa8f9fffdfcffcdfdffcffdf",
  "ffffd6ff5ff2faeffbffff2affffffffcf8fffffffff5fd7ff5ff7ffffffff6f66fffffbffff6ffeef6fff",
  "bffffbg12/df1fff5fffff8f8ffeffefffffffff5fdfffff7fff4f4fff4f5ffeffffffff6ffeffffffafaf",
  "feg24/cf4ffffffffefffffeff6fffffaffeffffffefeffffff7ffdfffcddfffdfcfefffffffccg10/dd4f",
  "eedf4fe6cfcfffefeff6g10/efcfffffffcfeefc5ff7ffffffff4fefdddfffdcffefee5fffffcfefecffff",
  "ffefefefdfdfdfffffffeffedfcffecfffefefffffffffdfdf4fc6df4fc6cfeffeeffffeefffffffefefeg",
  "25/cfc6cg13/4fefffdfffefdfffffbfbfffbf1fffffffffefffffff9f9f7fffbfffffffffdfdf3f5f9f2f",
  "3g21/ag17/bg27/bf6f7fffffffff3f3fbfafafef9f1bfbdfffcdcfcffeffffff9f0f88cf57fcff7fbb9ff",
  "39fffffffcffaffef22eeffffff9ffffbffffffcfceff9g11/cff6cd8fffc8ffffaaef7ffaffffff9ffffb",
  "g12/5ff7fdcffffcffffffdffff8g12/cg11/cg14/7fdg12/5ff7fd5ff7ffffffffdfffffcg11/4ffffbff",
  "fbfbfffff9fffffffffbbb5fffdf8f9afaff9f9fffff8f5f5fdeff5fdfffffff2faeffeffaefefffefff5e",
  "ee8f8ffaffffffcfcefe5g13/6eefffffefffffffff6ffacf8bfadfffffbfafffbfbbbbfff6eg13/bfafee",
  "g10/bbfffaffbf33fffffeefffffffff77feg12/7f7fffbff3ffffffff7ff7g12/aeff6fffffffff7fffbb",
  "ffffffdf93bbffffffcf8a99dffaff7ffffaffffffffdfff6ff2bfcfcffefffffffff3aefff7fecfffceff",
  "ffffcfcefcdff3ffffffff4fc6cddffbd9ffefefdffffbdffbaf5fbfb9fffffffff7ffffffefffffdcg10/",
  "c9g10/d9fff3dffffacafffbcffff2eefff6ecffffdeg27/ecdg10/eeg17/defefefdf77df7ff6ffcfffdc",
  "cfefffffffeecfffdfffffff4fe6dfff7ffeeffeefff77ffff7ffcg12/4f7ffc7g17/dfffccg12/dffffdf",
  "fffffeg35/6g11/efffff7fffffefffffeg23/7g29/efffff6fffffeg163/5bbf7ffeeffffeffffffff5f8",
  "fafffffffff5fbf5ffabf5f4eefdffaffff3bbfffffffdfffefffffffdf5fff5ffbffffffffdfdg11/7faf",
  "5f7ffffffbbfdfffbfffffffff1f9fffffcfffffffbfdfffbfff8fefffffffdf9faf4f9fbfafdfffffefaf",
  "6fffffffffaf8fcg13/bg11/ef6g15/eg17/"]

/-- Packed bitset 67 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask67 : Nat := sunMask% [
  "bfbfffbfb3ff7ff7ffbfabffbfafff7fafff7g11/3febfffff7ffffffffbfabfffff7ffbg11/7g17/7fe7f",
  "fbffbffffffff7fefffffeg159/9ff7dbg12/9fff9fffffff5fffddg16/dbdffbdfffffbffffffd9fffdbf",
  "ffffffff7fd3ffbffffffff5fffdffffbf9g11/bdffffdg440/afffff57fffff6fdffdefcffceffff4ffef",
  "f5ffcffdff9fffeffff9ffbfffbffff22fefff6fcg14/4ffcfff3g10/67g10/effaffeffaffefffff3g450",
  "/6ef9ffb9bcfcfdfdf0fafcff7fcff5fb98f62ff8f8ffadffbdfafaaaeff5efcg12/cf46ff9ff3ffffffff",
  "cf4fdffffffcefffaadf7ffbg12/afefefbff3bfffffffffebbfbffabf7f6feg13/3f6bff2f72efeffffff",
  "f7affff76ffafffefffffffefeeff3ff3ffffffff6f7fffbfffefff7g15/3f7fbg10/7fffff6ddcfffdeff",
  "ffefffffcc4fffdcfffffffff6df4ff6g11/7fffffeeccfffcefffffffffefc5ff7ffffffff5ff7cg25/df",
  "fffdffffffff3bbf7fffffeffabeffffffff2faa6f7ffeff7ffbffeaff6f2febefffffefaaeeffffffefaf",
  "ffffffff7f6efefffbffffffff6f6feg15/6ffbfffbaaffffbbg15/6ff8f9afa8f9fffdfcffcdfdffcffdf",
  "ffffd6ff5ff2faeffbffff2affffffffcf8fffffffff5fd7ff5ff7ffffffff6f66fffffbffff6ffeef6fff",
  "bffffbg12/df1fff5fffff8f8ffeffefffffffff5fdfffff7fff4f4fff4f5ffeffffffff6ffeffffffafaf",
  "feg24/4f4ffffffffefffffeff6fffffaffeffffffefeffffff7ffdfffcddfffdfcfefffffffccg10/dd4f",
  "eedf4fe6cfcfffefeff6g10/efcfffffffcfeefc5ff7ffffffff4fefdddfffdcffefee5fffffcfefecffff",
  "ffefefefdfdfdfffffffeffedfcffecfffefefffffffffdfdf4fc6df4fc6cfeffeeffffeefffffffefefeg",
  "25/4fc6cg13/4fefffdfffefdfffffbfbfffbf1fffffffffefffffff9f9f7fffbfffffffffdfdf3f5f9f2f",
  "3g21/ag17/3g27/bf6f7fffffffff3f3fbfafafef9f1bfbdfffcdcfcffeffffff9f0f88cf57fcff7fbb9ff",
  "39fffffffcffaffef22eeffffff9ffffbffffffcfceff9g11/cff6cd8fffc8ffffaaef7ffaffffff9ffffb",
  "g12/5ff7fdcffffcffffffdffff8g12/cg11/cg14/7fdg12/5ff7fd5ff7ffffffffdfffffcg11/4ffffbff",
  "fbfbfffff9fffffffffbbb5fffdf8f9afaff9f9fffff8f5f5fdeff5fdfffffff2faeffeffaefefffefff5e",
  "ee8f8ffaffffffcfcefe5g13/6eefffffefffffffff6ffacf8bfadfffffbfafffbfbbbbfff6eg13/bfafee",
  "g10/bbfffaff3f33fffffeefffffffff77feg12/7f7fff3ff3ffffffff7ff7g12/aeff6fffffffff7fffbb",
  "ffffffdf93bbffffffcf8a99dffaff7ffffaffffffffdfff6ff2bfcfcffefffffffff3aefff7fecfffceff",
  "ffffcfcefc5ff3ffffffff4fc6cddffbd9ffefefdffffbdffbaf5fbfb9fffffffff7ffffffefffffdcg10/",
  "c9g10/d9fff3dffffacafffbcffff2eefff6ecffffdeg27/ecdg10/eeg17/defefefdf77df7ff6ffcfffdc",
  "cfefffffffeecfffdfffffff4fe6dfff7ffeeffeefff77ffff7ffcg12/4f7ffc7g17/dfffccg12/dffffdf",
  "fffffeg35/6g11/efffff7fffffefffffeg23/7g29/efffff6fffffeg163/5bbf7ffeeffffeffffffff5f8",
  "fafffffffff5fbf5ffabf5f4eefdffaffff3bbfffffffdfffefffffff5f5fff5ffbffffffffdfdg11/7faf",
  "5f7ffffffbbfdfffbfffffffff1f9fffffcfffffffbfdfffbfff8fefffffffdf9faf4f9fbfafdfffffefaf",
  "6fffffffffaf8fcg13/bg11/ef6g15/eg17/"]

/-- Packed bitset 68 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask68 : Nat := sunMask% [
  "g872/5g12/effffdeffffcfffff7ffffffff9fffefffffffbffffffff7ffffff7fdg14/6ffdfff7g11/7g1",
  "3/bg14/7g456/bbbg17/dffffb9fffafffffffbffffdffffbfffffffdg34/dffffffdffffabg18/afffefb",
  "ff3bfffffffffebbfbffabfffeg15/3febff3ff3g11/bfffff7ffbg11/efeg15/6g29/3fffbg10/7g26/4g",
  "32/7g26/7ff7ffffffffdff7g26/dg13/7g13/bg13/7f7ffffffffbfffbff7ffffbfffffffffbg22/7ffff",
  "ffbffffffff7g28/bfffffbg18/dfdfffcfdfffffffffdffffdffffffffd6fffff7ffefffffff6ffffffff",
  "fdg11/5ff7ff7ff7ffffffff6ff6g14/eg25/dg41/4g17/6g65/eg18/7ffffffdddfffffdg10/dg11/dfff",
  "fdfdfffdg10/7g12/dfffffffdffffd7ff7ffffffff7fffdfdfffddg24/efffefdfffdg13/cffecg17/dff",
  "fffff5ff7ffeffeeg43/cg17/eg23/bg19/df9g17/df3f5f9g71/bg13/3f7fbfffffeg11/dg35/dg58/6cf",
  "ffffcg37/5ffffdg12/dffffbg12/cg11/cg16/dg12/5ff7fd5g11/dfffffcg11/effffffffbfbg18/5fff",
  "fffffag14/5fffffff7fffffffff3fffffeg13/5fff9ffffbg12/dg14/eg26/dg11/bffbfbfff7g14/bfeg",
  "14/bfffafffff3fffffeefffffffff77g14/7f7fffbff3ffffffff7ff7g31/bg11/bfffffffffefbg11/bg",
  "12/6g46/dg12/6g34/dg152/7fff7g10/dg24/7feg17/7fffff7g17/7ffdg23/dg60/eg11/efffff7g11/e",
  "g59/efffffeg163/5g12/eg10/dg11/7g23/7g53/7g29/5f9g13/bfdg19/9faf4f9fbfffdfffffefef6g39",
  "/eg35/"]

/-- Packed bitset 69 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask69 : Nat := sunMask% [
  "bfffffbffbg10/ebffbg23/3ffbg14/bfefffffffffbg11/7g43/eg746/dg14/dg26/bg35/dg35/bffeg45",
  "7/efffffbbffffffff7feg13/bf6fffbffffaffffffbfeefeg21/6g25/eg24/bfffefbffbbg13/bfffbf7f",
  "ffeg13/3ffbfffffeeg16/7ffbfffeg10/effbffbg38/7g20/edffffffeg10/ccg15/6fffffeg20/dfffce",
  "fffffffffeff7ff7g38/dffffdfffffffffbbg10/abeffffffff7feaff7g11/eaffffffebfffffffffbg23",
  "/efefffbg31/bfffbfffffffbg23/affffffdfdffcg23/affffffffefffffffffdfdfffffffff7fffff7g5",
  "9/dg10/eg30/dffffeg23/eg35/eg14/effeg22/cdg16/ccg12/7feeg17/6g12/cfffffffdffefcdg17/df",
  "ffddffffff5fffffdfeg15/dfdg19/eg19/7fe6ffdffeeg10/eg12/eg43/7g11/dg11/bg23/7g17/3f7fbf",
  "bg23/bg59/3f7fffbg19/effeffffffbf7fffff7fffffffffbffbbg15/6afeffffffbg14/effbg27/bffff",
  "ffeffffffbg17/5ff7fdg12/dffff9g54/5ff7fd5ff7g14/dg11/5ffffbg11/9fffffffffbff7ffffffffb",
  "g35/eg16/5fff9fdg15/dg56/bbbfff6g18/eg22/bg17/7g23/3g24/bg18/bffffffdfdg11/eefbfffeg23",
  "/effdffffeg11/effffffdfffcfffffffdffefcg30/dffffbdfffffdffff9g154/dffff6g34/eg17/7ffff",
  "f7ffdg14/7ffcg22/ccg17/dg303/bbffffeeffffeg12/eg16/ebffffeeg33/7ffffffbg22/7g12/bg16/d",
  "f9fffffcfffffffbfffffbfffdg13/bf6fbfbg23/bfffeg13/bg47/"]

/-- Packed bitset 70 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask70 : Nat := sunMask% [
  "g299/bg46/dbfffbdg12/dffffdbfffffffff7fdfffbg31/bfffffdg440/efffffdg14/effffffffdffeff",
  "dg20/bg11/eg20/effcg29/bfffffaffefffffbg461/dfdfff7g17/7ffffffffbffffdg54/dg11/bg12/af",
  "ffefbfffbg16/ebf7g17/3fffff2ff6eg16/7ffbfffefffffffeffeffbff7g38/7g20/7dffffffeg12/4g4",
  "5/cefffffffffefe7ff7g38/dg27/bfffffffff3ffb7f7g12/bff7ffffbg39/bg37/bfffffbg23/acf9fff",
  "dfdffcffdg12/efffffafaeffbffffefffffffffdg11/7fffff5g20/bffff7fffeg10/bg12/dfbfffdg23/",
  "5g11/6f6fff4ffffeg23/eg35/eg14/effeffffffffeg13/cdffffffcg10/cg30/eg15/cfffffffcfeefcd",
  "g17/dfffddg12/efefeg11/efffdfdg40/efffff6cffffeeg17/eg53/eg13/bg21/bf7g17/3f7fbf2g23/b",
  "g45/bg13/3f3fffffffefbffbffffffeffffffeffffffbfffffeg11/bffbbg18/effffffbg11/effeffbg1",
  "7/efffefffffbg13/bg20/7fdg12/dffffag12/eg11/cg35/5g17/cg20/bfbg15/bff7ffffffffag14/5g2",
  "3/eg13/5fff9g17/dg35/efdbg14/bfbfbbfff6g14/bfbffeg18/bff3fffffeefffffffff77g14/7ffffff",
  "ff3g43/bffffffdg13/8af9g11/bg12/effaffcffffeg11/effffffdfffceffffffdfeefcg35/bfffbffdf",
  "fff9g146/efefdg16/cdg11/dg13/eeg11/eefffffffff7g15/5ffffcg18/dfffecg60/6g17/7g11/eg23/",
  "7g35/6g176/eeffffeg10/dg24/eefffffffff7g53/7g29/9f9g13/bfffffbfffffeg11/af6fbfbg11/ef6",
  "g57/eg17/"]

/-- Packed bitset 71 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask71 : Nat := sunMask% [
  "fffffffffbg10/ebg10/eg18/bg16/effffff7g58/eg744/7fdffdefdfffeg23/efffffffbffffffffebff",
  "fff6g16/effdfff3g25/bg468/bffbbbffffffff6fffeff7feffffffaf62fffffffbffffffafebaeff7g15",
  "/ef66ffbff3g19/eg24/afffefbffbbg10/bffbffabg19/bffbffbffbg17/7g14/effeg72/deg11/eg15/6",
  "ffdg14/7fffffeecffffdg10/efffff7g43/dfffffffffbbg10/bbfffffffff7ffbg15/bfffffffbg39/bg",
  "37/bffffbbg18/cfdg15/dg17/dg13/6g21/dg172/eg14/effeffffffeg15/dddfffdfeg10/eg30/eff7g1",
  "2/dfffffffcfeeffdff7g14/dfffdcffffefffffffefeffeffffffefffffdg11/effeffeffeeg25/dg95/b",
  "g21/bg19/bf7fbg85/bf7fbfffffeg11/dfffcffeffffffff5ffeg32/6feeg21/eg24/cg37/dff7fdcffff",
  "dffffffdffffbg54/dff7fddg17/cg41/dfffdffffbfbg12/dffffeg12/bg11/efffefff5eeefffffbg12/",
  "dg21/eg12/eg18/bffbfbfff7g14/bfeg18/affbg20/7feg18/bff3g24/eg18/bffffffffdfbbffffffefe",
  "ebbfffefffffffag12/efffbg18/efffffeg14/eefdg23/bg22/b9g23/eg11/bg15/bfffffbfbfffffffff",
  "3eefff6eeg70/efdfffdffff7ffcfffdfeg23/efeeg16/7fffff7ffcg12/cf7ffdg18/dfffccg320/dbg11",
  "/eg10/eg59/7ffffffbg22/7g12/bg16/df9fffffdfffffffbfffffbfffffeg11/af6fbfbfffdfffffffef",
  "6g27/bg47/"]

/-- Packed bitset 72 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask72 : Nat := sunMask% [
  "f0cf88f84000f7d5d5fffffff26af2ff5f11f84a41f2e23af2f08ff04880g13/cccccf1c04ffacffaf2420",
  "3f3f000f9c009f1f191f9d999f2f021fffffff0f040ff6f22f0c0fff040fff151g10/48ffff5ffffa62fff",
  "666fff040fff44g10/a62fffcccfff262fffafffff446fff1f4fff840fff0f0fffd55fff2dffffcfcfff0f",
  "0fff36fffffcdceffffffff55d5ffffffff5fc4ffffffff46c4ff66feffcccfff6fe6ffffffffefeeff55d",
  "5ff54c6ffcffcff4ed5fff4c4ff44ccfffcc4ff55ddffdeedfffcfcg14/c08fffffffff51f9ffffffff4c4",
  "cff5f19ff4a08ff767efff00fff4818ffffffff6a2aff444cffc9daffcfffffcf89fff22aff4008fff888f",
  "f711fff50adfffcfcff604aff6f2affd599ff551fff5f11fffffff37f3bf1df11f9df99f37773f1571ff15",
  "d11fffffff37733fd5555ff5553fbdffbfffffff5f555fffffff3fff3f95551f35531fffffff95551fffff",
  "ff6ffccf6ff66f7ff55fffffffeffccf7ff55feff46f6ff76f6fffff6fff4fffffff7ff7ffeff44f6ffc6f",
  "ffffdf7ff55ffff44feff4cf6ffccffff55f6ff65g13/7ff7fffc088f16000f35111fffffff44c44f17f31",
  "fa6222f26232f0428ff04800fffffff26a26fc4444ff4046fafff8f0f201f1f201f84408f0ff80f95111f2",
  "5221fdfcfcfffffffbeffbf5dddff7777ff55dfffffffff55d5ff5ff5ffddfdff7777ff5557ff55d5fffff",
  "fff7f77ffd555ff5555fffdg10/5f5fffd555ff5f5dffd555ff755g10/555ff77ffff1c098f14000f15115",
  "fffffff14800f9df99f94200fbeebaf1f08ff1680g20/54042fbcff8f14211f9f888f94098f1f089ffd191",
  "f35021fffcfff1f551f36f22g145/0cf8fff6f01fbffbbg13/15f11f84f08f27f72f9ef8ff2cf00fffffff",
  "aefaafd5f5ff04f42ffdffdf84f01f5ff00f85f08f2fff8f95f11f25f21fdfffdff5f44f76f22fcc0b8f04",
  "100f15111fffffff1fb11f37f33f84201f26632f1515ff048f0fffffff37333ff444cf2404ffacff8f0420",
  "1f3f222f84048f2faaafffffffad8adfcfcfcf04940f36f62f0c098f26322g13/04880f15ff3f84380f262",
  "b2f040fff04800fffffff26223fc444cf0404ffacff8f04603f3f014f9df99f0f080ff7333f251a1fcfcfc",
  "f04041f36f22f0c088f14002g13/84880f15ff1ff4282f26232faeaaff648f0g13/c46c5f04042faeffef0",
  "c201f1f000f951f9f0f180fd5135fffffffcfcfdf2f262fbefaaf4c4ccf444c6f555f5fffffff44cc4f55f",
  "d5fc46c4f667f6fccccffccff4fffffff666e7fc44fff445c6fefffff556c7f7f4c4fc54ccf4f4c4fd5dd5",
  "f654e5fcfcfcfc44c4f7ffe6f2eafafffffff373fffffffff26af6fffffffaf3f2f262f2fffffff66ef6g1",
  "3/eeefef262f2faeffaf262f3f3f2f2fe6ffaf3f2f3fbfbfbf676f7fefefef262f2fffffff2c098f2c400f",
  "35199ffffffffcf00f3df91fffffff66676f3400ff248f0fffffff2e2a2feccccf2f052facff8ffca8bfbf",
  "000fac428f2f18ffb5131f25025fefcfffffffff77f6ff0f0a8fff120f1f531fffffff4fc64fffffff8f62",
  "0f2f272fffffff4f820g15/46ff2f262fffffff0f221fffffff8f02af0f0a0f9f1fff3f131fffffff0f06f",
  "f3ff22f0d08cf85084f9519ffffffff15995f17f95f85284f272f6f1539ff0788ffffffff272a6fffffff0",
  "50c6fadffcf07285f9f88cfa548cfffffffb73f7f6f4e5fdfcfcffdfc4f37fbeffc0f8fffffff15f11g13/",
  "15f13f8caa8f37232f0f40g14/26223fc44c4f040f2faeffafcca89f1f020f84f0af0f884f9d999f25021f",
  "cfcfff04f54f76f32f0f089f0f401f5f5d5g13/1ff11f9fa89g13/0ff0g14/cf445f4f447fffffff1f311f",
  "1ff15fef6fff0f881f9f113ffff21fcfcfdf8f0f1f7ff67ffcf88ffffffffdf91ffffffff4fa4ffffffff7",
  "faaff6fb2ffffffff6fa2ffffffff6fa2ff4fc4ffcfc2ffcff8ff4f89ffff80ffffa8ffff80ff7fb3ffffe",
  "1fffffcff5ff3ffffaaf4c188f06000f15911fffffff44c45f95f15ffff00f26f32f0402ff05f01g13/c44",
  "44fffffffacffff04f31f1f000fa626ef4f5d4f9511ff25025fcfcfcf64446f3ff22f6f6aaf26622f3ff33",
  "fffffffbffbbf77f33faff2ff2667ff2672g14/2e623ff7777f66766faeffaf26e23fff666fa662affffff",
  "fb7733f276f3fefefefa66e2f36f22f0e088ff622ef9d9dffffffffac8c8f15f1bfaeaaaf6e67ef8c88ff0",
  "480ffffffff2622afefffef4484ffacff8f0420dfff008f84109f4f0fbf95119f3f029fffffffff148f36f",
  "2afac888f35911f35911fffffff34900f35f11ff4af0f26a32f2488ff24a00fffffff26e6ffe4c4cfaf8ca",
  "fffffff24e81f7f84ffa4808f2f8a0fb5915f25c27fffefef34840g151/0c0fcf151f5f151fffffffff048",
  "f4f9dffdf856f4fafff6f040fff048f4fffffffa62f7fc44f6f551f7fadffcf8cafdfbf8fcf9d1fdf1f0f4",
  "fb51fff654f5fcfcfcf140f4fb6ff6f8ff88fff200f9fd99g13/9ff91f9ff08faf632fffffff8f808fffff",
  "ffff2f2fcf644f9f442fffff8f8f281f9ff00faf22af8f8f8fbf111faf021fffffff8f04ffbff22f1c18af",
  "1c284f9df99fffffff1c800f1df31f9c300fbfbbaf1f10ff1ca02g13/dd555f1c042fbcff8f1cf01f1f000",
  "f9c008f1f0f4ffd111g19/7ef66"]

/-- Packed bitset 73 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask73 : Nat := sunMask% [
  "f0cf88f04000f55555fffffff26af2ff5f11f84200f26232f0f00ff04800g13/cccccf0404ffacff8f0420",
  "1f1f000f84008f1f191f9d999f2f021fffffff0f040ff6f22f0c0fff040fff151g10/48ffff5ffffa62fff",
  "666fff040fff04g10/262fffcccfff262fffafffff446fff1f0fff840fff0f0fffd55fff25ffffcfcfff0f",
  "0fff36fffffc4ccffffffff55d5ffffffff4fc4ffffffff46c4ff66f6ffcccfff6ee6ffffffffeeeeff55d",
  "5ff44c6ffcffcff46c5fff4c4ff44ccfff4c4ff55d5ffdcedfffcfcg14/c08fffffffff51f9ffffffff4c4",
  "cff5f19ff4208ff667efff00fff4808ffffffff622aff444cffc8caffcfffffcf89fff22aff4008fff888f",
  "f511fff5029fffcfcff4048ff6f2affd599ff551fff5f11fffffff37f33f15f11f9df99f37733f1551ff15",
  "d11fffffff37733fd5555ff5553fbdff9fffffff5f555fffffff3f7b3f95511f35531fffffff15551fffff",
  "ff6ffccf6ff66f7ff55fffffffeffccf7ff55feff44f6ff76f6fffff6fff4fffffff7ff7ffeff44f6ff46f",
  "ffffdf7ff55f7ff44feff4cf6ffc4ffff55f6ff65g13/7ff6fffc088f04000f15111fffffff44c44f15f11",
  "fa6222f26232f0400ff04800fffffff26222fc4444ff4042fafff8f0f201f1f000f84008f0ff80f95111f2",
  "5021fcfcfcfffffffbeffaf5d5dff7777ff555fffffffff55d5ff5ff5ffddfdff7777ff5555ff55d5fffff",
  "fff7777ffd555ff5555fffdg10/5f5fffd555ff5f5dffd555ff755g10/555ff77ffff1c088f14000f15111",
  "fffffff14800f9df99f94200fbeabaf1f00ff1480g20/14042fbcff8f14201f9f888f94008f1f080ff5111",
  "f35021fdfcfff1f151f36f22g145/0cf8fff4f00fbffbbg13/15f11f84f00f26f32f8cf8ff04f00fffffff",
  "aefaafd5f5ff04f42ffdffdf04f01f1ff00f84f08f0fff0f95f11f25f21fdfffdff4f44f36f22f0c088f04",
  "000f15111fffffff1f911f37f33f84200f26232f1511ff048f0fffffff37333ff4444f0404ffacff8f0420",
  "1f3f222f84008f2f2a2fffffffad8a9fcfcfcf04040f36f22f0c088f26222g13/04800f15ff1f84200f262",
  "32f040fff04800fffffff26222fc4444f0404ffacff8f04201f1f000f9df99f0f080fb7333f25021fcfcfc",
  "f04040f36f22f0c088f04000g13/04800f15ff1ff4200f26232faeaaff048f0g13/c4444f04042faeffaf0",
  "4201f1f000f951f9f0f080f95111fffffffcfcfcf2f262fbefaaf4c4ccf444c4f555d5fffffff44cc4f55f",
  "d5fc46c4f666f6fccccff44ff4fffffff666e6fc44fff444c6fefffff446c5f5f4c4fc44ccf4f4c4fd55d5",
  "f654e5fcfcfcf444c4f7ffe6f2e2fafffffff373fffffffff26af2fffffffa62f2f262f2fffffff66ef6g1",
  "3/eeefef262f2faeffaf262f3f3f2f2fa6ffaf2f2f2fbfbfbf676f7fefefef262f2fffffff2c088f24000f",
  "35111ffffffff4f00f35f11fffffff66676f2400ff248f0fffffff26222feccccf2f042facff8faca89f3f",
  "000fa4008f2f08ffb5111f25021fefcfffffffff76f6ff0f0a8fff020f1f131fffffff4fc64fffffff8f22",
  "0f2f232fffffff0f820g15/46ff2f262fffffff0f221fffffff8f028f0f0a0f9f1fff3f131fffffff0f06f",
  "f3ff22f0d08cf05084f1519ffffffff15995f15f95f85284f272b6f1519ff0588ffffffff272a6fffffff0",
  "50c6fadffcf05285f9f88cf8508cfffffffb73b7f6f4e5fcfcfcff5fc4f37fa6ffc0f8fffffff15f11g13/",
  "15f11f8ca88f26232f0f00g14/26222fc4444f040f2faeffaf8ca89f1f000f84f08f0f080f9d999f25021f",
  "cfcfff04f40f36f22f0f089f0f001f5f555g13/1ff11f8fa89g13/0ff0g14/cf445f4f447fffffff1f311f",
  "1ff01fef6fff0f081f9f111ffff21fcfcfdf0f0f1f7ff67ffcf88ffffffff5f91ffffffff4f80ffffffff6",
  "fa2ff6fb2ffffffff6fa2ffffffff6fa2ff4fc4ff4fc2ffcff8ff4f81ffff80ffff88ffff80ff7fb3ffffa",
  "1fffffcff5ff1ffefaaf0c088f04000f15111fffffff44c44f15f11ffff00f26f32f0400ff04f00g13/c44",
  "44fffffffacffff04f01f1f000fa622af4f4c4f9511ff25021fcfcfcf44444f3ff22f2e6aaf26622f37733",
  "fffffffbffbbf37f33faff2ff2663ff2662g14/26622ff7777f66666faeffaf26623f7f666fa662affffff",
  "fb7733f276f3fefefef26662f36f22f0c088ff622af9d99ffffffff8c888f15f19faeaaaf6667ef8c88ff0",
  "480ffffffff2622afeff6ef0404ffacff8f04209fff008f84008f0f0f8f95119f2f029fffffffff048f36f",
  "2af2c888f35911f35911fffffff24800f35f11ff4af0f26a32f2480ff24800fffffff26a2ffe4c44faf8ca",
  "fffffff24a01f3f80ffa4808f2f880fb5911f25821fefefef24840g151/0c0fcf151f5f151fffffffff048",
  "f4f9dffdf842f4f2fff6f040fff048f4fffffff262f6fc44f4f151f7facffcf8cafdf9f8fcf951fdf0f0f4",
  "f951fff654f5fcfcfcf040f4f36ff6f8ff88fff000f9f999g13/9ff11f8ff00faf232fffffff8f800fffff",
  "ffff2f2fcf444f8f042fffff8f8f201f9ff00faf22af8f8f8f9f111faf021fffffff8f04ffbff22f1c088f",
  "1c000f9df99fffffff1c800f1df11f9c200fbeabaf1f00ff1c800g13/dd555f1c042fbcff8f1cf01f1f000",
  "f9c008f1f0f0ffd111g19/7ef66"]

/-- Packed bitset 74 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask74 : Nat := sunMask% [
  "g291/dg10/55g23/6ffff7fffffccffff7g23/5fffffcg12/cg23/efffffdg29/5g11/dddff7fffffffddf",
  "f7ffffff49g15/7fbffff7ffffeffaffffffffeff9fffaffffeeddffff98fffffffff6fffffeffffe9feg1",
  "0/dbg22/bbf1dg10/3fff3ff5ffff17fd3fffffff3ffbffffff7ffffd3ffdffbg19/7g11/3ffbffffffff9",
  "dg10/efffdfefffeg13/efffcfffffffefffef6fff6f6fffff7fff6g19/7fffffffffdf7fff5g11/df6fff",
  "cfffffff7g17/7g11/defdeff5f97fffffffcccdef1fffffefefff26ff6f046fff55fd6fffffff37bbffef",
  "fffffcddffafffef9fafff5fa9fffcf9ff5ff96fffffffefefffdfdfffffffffbg444/eg22/77g10/a7g14",
  "/eg37/7fffffffffbf6g11/2g17/77ffbfefdffffcffeg15/b9bf37fffffffdff66ff6f375dff35ff3ffff",
  "fff373bffffeffff4fdffacffaf24af3f3fabfffffdbffffbafffffffffabffefcfefac9g11/9dbg22/bbg",
  "10/d5fffff3g21/3bfffffffffd1dfffdff9ffd7ffffff9fffdf99ffff9dfffffffff3bg10/bfffffff7g2",
  "5/eeefaf77ffffffefef6g12/7ff2g13/ef6f7faeffafffffffff7f3ffffbffffffbf6ffb2g15/efffafff",
  "efbffbbfffffdfccffff557f5g13/55ffffef6f4f6fff6fccefffddff6fffffff77ffffff6fff447f6ffff",
  "fff556f7f7feffffdffdf5fff5g13/cfefcfccffcfffffffffbfbffffffff77g10/effefffffffff7f6ff6",
  "g11/7ff6g20/7bffffeffaffeafbfffag13/3fffffffff6fffffefeg19/efffcfbfd9g11/98ffdg10/6fff",
  "ffff59ffbdff3g13/efffff2f9d6ffcff9ffcbfbfbfbbfffeffdf6ff9ffffffff2f3bg20/efffdfffffdg1",
  "3/efcfffffffffefff5fafffbg11/3g15/6fffaf3f7fffffffaf2f7fffffffffbbbffffb1fffffffbfbbff",
  "ffffffefdfffbffbffffddg21/dddg41/bg22/efffffcdg28/dffffdfffffffbg15/dfddg13/75ffffffef",
  "ff77ff7f5f4g15/777fffffefffd4ff6ffeffefdcffff5fcffffeffff5ffdg16/efffddffcff7ffffffddf",
  "fcfffff5f5d5g22/ddg13/7g17/ef7f7f4f7d7fffffff5fff7f7ffdffffffff5fff7g17/dfcfffdg151/ef",
  "ffffeeffef17fd7g13/9g11/26ff2f8cffff15ff3g25/acffff0fff1f1ffdfffeffff4ffdcg17/cfffffff",
  "3fff3g11/effffbg11/bff77g16/7f7bg14/7f7fffff7f7ffffffffeffef76ef7ffffffffefbg16/efffff",
  "efeg13/cfbffffeffffbg11/ec9fffbg11/6effff8cffff9dg10/3f3fffffffff4edfffeffffffc3fffff8",
  "ffffcffff4g11/3f2g15/7fffffef9dbfffffffbffbfffffffffd9dbg13/afffefbcc9g14/bfffffffefff",
  "afbfefffffffecefbffffdfffca9bg13/efffffffefefbf9g153/dfffffdfffff9g11/cfffff9fffffefff",
  "ffefffffdfffff9g17/efffffdfffffbfffff8fffffbg11/dg11/efffffdfffff9fffffbfffffdffffffff",
  "fcg19/bg11/ag11/bg13/3fffef6f7f9fff6fffffdf8f2f1f9g11/cfff8fffffffef6fffffffff9f9fffbg",
  "17/bg15/bf7fffffff7fffbfffafbfffff3fffag15/7g19/bf3ffffffeefbf7fffeg25/7ffff"]

/-- Packed bitset 75 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask75 : Nat := sunMask% [
  "g291/dg10/55g23/6ffff7fffffccffff7g23/5fffffcg12/cg23/efffffdg28/75g11/dddff7fffffffdd",
  "ff7ffffff49g15/7fbffff7ffffeffaffffffffeff9fffaffffeeddffff98fffffffff6fffffeffffe9feg",
  "10/dbg22/bbf1dg10/3fff3ff5ffff17fd3fffffff3ffbffffff7ffffd3ffdffbg19/7g11/3ffbffffffff",
  "9dg10/efffdfefffeg13/efffcf7fffffefffef6fff6f6fffff7fff6g19/7fffffffffdf7fff5g11/df6ff",
  "fcfffffff7g17/7g11/defdeff5f97fffffffcccdef1fffffef6fff26ff6f046fff55fd6fffffff37bbffe",
  "ffffff45dffafffef9fafff5fa9fffcf9ff5ff96fffffffefefffdfdfffffffffbg444/effffbg17/77g10",
  "/27g14/eg37/7fffffffffbf6g11/2g17/77ffbfefdffffcffeg15/b9bf37fffffffdff66ff6f375dff35f",
  "f3fffffff373bffffeffff4fdffacffaf242f3f3fabfffffdbffffbafffffffffabffefcfefac9g11/9dbg",
  "22/bbg10/d5fffff3g21/3bfffffffffd1dfffdff9ffd7ffffff9fffdf99ffff9dfffffffff3bg10/bffff",
  "fff7g25/eeefaf77ffffffefef6g12/7ff2g13/ef6f7faeffafffffffff7f3ffffbffffffbf6ffb2g15/ef",
  "ffafffefbffbbfffffdfccffff557f5g13/55ffffef6f4f6fff6fccefffddff6fffffff777fffff6fff447",
  "f6fffffff556f7f7feffffdffdf5fff5g13/cfefcfccffcfffffffffbfbffffffff77g10/effefffffffff",
  "7f6ff6g11/7ff6g20/73f7ffeffaffeafbfffag13/3fffffffff6fffffefeg19/efffcfbfd9g11/98ffdg1",
  "0/6fffffff59ff3dff3g13/efffff2f1d6ffcff9ffcbfbfbfbbfffeffdf6ff9ffffffff2f3bg20/efffdff",
  "fffdg13/efcfffffffffefff5fafffbg11/3g15/6fffaf3f7fffffffaf2f7fffffffffbbbffffb1fffffff",
  "bf3bffffffffefdfffbffbffffddg21/dddg41/bg22/efffffcdg28/dffffdfffff7fbg15/dfddg13/75ff",
  "ffffefff77ff7f5f4g15/777fffffefff54ff6ffeffefdcffff5fcffffeffff5ffdg16/efffddffcff7ff7",
  "fffddffcfffff5f5d5g13/7ffffffffddg13/7g17/ef7f7f4f7d7fffffff5fff7f7ffdffffffff5fff7g17",
  "/dfcfffdg151/efffffeeffef17fd7g13/9g11/26ff2f8cffff15ff3g25/acffff0fff1f1ffdfffeffff4f",
  "fd4g17/cfffffff3fff3g11/effffbg11/bff77g16/7f7bg14/7f7fffff7f7ffffffffeffef76ef7ffffff",
  "ffefbg16/efffffefeg13/cfbffffeffffbg11/ec9fff3g11/6effff8cffff9dg10/3f3fffffffff4edfff",
  "effffffc3fffff8ffffcffff4g11/3f2g15/7fffffef9dbfffffffbffbfffffffffd9dbg13/afffefbcc9g",
  "14/bfffffffefffafbfefffffffecefbffffdfffca9bg13/efffffffefefbf9g153/dfffffdfffff9g11/c",
  "fffff9fffffefffffefffffdfffff9g17/efffffdfffffbfffff8fffffbg11/dg11/efffffdfffff9fffff",
  "bfffffdfffffffffcg19/bg11/ag11/bg13/3fffef6f7f9fff6fffffdf8f2f1f9g11/cfff8fffffffef6ff",
  "fffffff9f9fffbg17/bg15/bf7fffffff7fffbfffafbfffff3fffag15/7g19/bf3ffffffeefbf7fffeg25/",
  "7ffff"]

/-- Packed bitset 76 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask76 : Nat := sunMask% [
  "g302/7g36/cffff7g23/7g103/ddfffffffff49g15/7ffffff7fffffffbffffffffeff9ffffffffeeddfff",
  "fddfffffffff6g11/bg36/bbg20/5ffff57ff7fffffff3ffbg12/3fffffbg31/3ffbffffffff9g17/eg17/",
  "eg11/eg41/7fffffffffdf7g15/dfefffdg40/dfffdg35/d7fffdffdffffffff3fbbfffffffffdddffbfff",
  "ff9fbg12/9ff5fff7g13/dg555/bf6g11/2g18/7ffbffffffffdg18/bfbg10/dfffffffff7ddff75ff7fff",
  "ffff37bbfffffffffdfdffbfffff35bf3g10/dbg16/bffffffffbfbg181/bg47/7fbfffbg11/7g11/bf7ff",
  "f7g38/dg30/efdffffffffdefffddff7fffffff77ffffff7fff757fffffffff5d7f7g11/df5fff5g13/dff",
  "fffffffdg20/7g24/7f7g38/7fffffeffbffeffbg17/7fffffffff7g71/5ffffdff7g21/dg10/dg16/7g61",
  "/cg13/5g17/7g15/6fffff3f7fffffffff2f7g10/bbfffff5g10/bg17/bg29/dg41/bg148/effff7ff7ffe",
  "fffffeg11/effff7g47/7fff5g23/dg35/7f5fff7fffffff5fff7g13/dg23/cfffdg163/77ff7g37/7fff7",
  "g26/effff7fff7g13/7g85/7g15/7f7fffff7f7g13/7fef7g27/eg21/eg25/dg27/dg11/7f7fffffffff5f",
  "dfffeffffffe7g10/effff4g11/7f6g21/eg11/bffbg33/dg16/bg11/bg11/edg11/efbg14/eg11/bg455/",
  "bg15/bg25/7g19/7g19/bfffffffffefbf7g34/"]

/-- Packed bitset 77 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask77 : Nat := sunMask% [
  "g447/5g16/7fffffffdfff7ffffffebg15/7fbg28/affffffdfffff9g10/7fffffeg19/bg22/bff5dg10/7",
  "fff7ff7ffff1ffd3g10/bg11/d3ffdffbg43/9g165/efffff7fffffffffeg19/eg11/6fffffffffbbg18/e",
  "fffafffffabg11/b6g493/77g10/bg15/eg37/7g23/3g18/7ffbffffffffdffeg19/3ffffffffdffeeff6f",
  "7fffffbfffbfffffffff3bffffeffffcfdffbcffef6eff7fffeffffffdfffffbafffffffffbfffffffffaf",
  "9g11/bfbg22/bg11/d5fffff7g22/bg11/dfffdffbfff7g18/9dg21/bg37/eg29/2g15/6f7g15/7f7ffffb",
  "g11/bg16/eg12/bbg13/577f7g13/d7ffffff7fffefffefeeefffffff6ffffffff7ffffff7fff46g10/5f6",
  "f7f7feg27/cfefeffeffeg20/77g13/eg11/7ff6g14/6g20/7fffffeffaffebfbfffbg13/3g17/eg28/dg1",
  "1/dfffdg10/7g38/dfffffffffdg28/7f7g47/cg15/eg31/6fffag11/af6g27/bg13/dfffbg30/dfdg41/b",
  "g29/dg41/bg17/dg14/75g10/7fff7f7feg16/77fffffefffd4ff6ffeffeffcffff5fcg12/dg27/7g10/ef",
  "ffffdf5d7g23/dg13/7g23/4ffd7fffffff5fff7f7ffdg30/dfffffdg157/efffef37ff7g13/bg11/26ff6",
  "faeffffbfffbg26/effff3fffbf3ffffffeffffffffeg17/efffffff3fff3g11/eg19/77g19/bg16/7ffff",
  "f7f7ffffffffeffef76ef7ffffffffefbg22/efeg15/bfffffffffbg11/ed9fffbg12/eg10/9g13/3g15/e",
  "ffffffc3fffffcffffeg16/3f3g23/bfbfffffffbffbfffffffffd9g15/afffefbeebg22/efffafffeffff",
  "fffecfffffffdfffeb9g28/dg165/dg29/eg29/efffffdg47/dg27/eg19/bg11/ag11/bg17/ef6fff9fff7",
  "fffffff8f2f1f9g25/7fffffffff9fffffbg43/7fffffffeg11/eg15/7g19/bg17/eg30/"]

/-- Packed bitset 78 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask78 : Nat := sunMask% [
  "g447/7g24/dfff7ffffff6bg15/7fbffff7g16/effffffaffffeeffffff9g10/7g10/ebg12/dg23/bbg13/",
  "3fff3ff7ffff1ffd3g10/bffffff7ffffd3g37/3ffbffffffff9g11/efffffeg17/eg11/efffff6g35/7g1",
  "1/7fff5g11/dfefffdg44/7ff7fffffffffefffffffffefffffbefffff76g16/7bbffeg11/afffffbfafff",
  "ffabfffefffffffb7fffffffeg497/a7g62/bf6g11/2g25/dffffdg18/b9bg13/77ff7ff7ffffbfffbffff",
  "fffff3bfffffffff5fdffbfffbf37bf3g10/dbffffbg11/bffffffffbd9g36/bg11/d5fffff3g22/bg11/d",
  "ffffff9g16/99ffff9dg10/bg48/bg13/7g15/bg19/bfffbg11/7ffffbffffffbf7ffb3g19/bfffffffffb",
  "fffffffddffff757f5g23/df7fff7fffefffdfff7ffffffff7ffffff6fff75ff7fffffff5d6f7fffefffff",
  "ffdf7fff7g13/dffffffdffdg20/7g26/7ffeg14/7g20/7fffffefffffeefbfffeg13/3g46/dg11/dg14/7",
  "fffffff7g27/7ffd7fffffdffdg16/7ffdffffffff7f7g47/cg13/5fffffbg11/7g15/6fffffff7fffffff",
  "ff2g13/bfffff1g21/dg12/dg23/dg41/bg29/dg33/dfffffffbg44/77ff7fff7g23/effff7ff7ffefffff",
  "effffffefffffffff7g30/7ffffffdfffdfffff7f7f5g23/dg13/7g35/5fff7g17/7g23/dg151/efffffef",
  "ffff37ff7g25/37ff3fffffff3fff3g25/aeffff3fffffbg11/7g33/bg51/7g17/7fffff7f7g13/7fef7g5",
  "1/bfffffffffbg11/ef9g16/eg10/9g13/3fffffffff5fffffeffffffd3fffffcffffeffff6g11/3f6g21/",
  "eg11/bffbg26/eg35/bg11/effffffffdfffefdg26/bg179/eg11/efffffeg29/eg17/eg29/eg23/dg41/e",
  "g25/7fffef6fffffff7fffffdfcf7f5fdg11/efffdg19/dg23/bg15/bfffffffff7fffbfffbfffffff7fff",
  "bg15/7g19/bfbffffffeefbg36/"]

/-- Packed bitset 79 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask79 : Nat := sunMask% [
  "g447/dg11/ddg11/dfff7ffffffebg15/7g30/effffffdfffffdg10/7g48/bg21/7ffff17ff3fffffff3ff",
  "bg12/3ffdffbg43/9g17/eg21/dfffffffefffff6fffff6fffff7fff7g19/7g11/7g17/efffdfffffff7g1",
  "7/7g20/b7fffffffffeg11/efffffff7g11/7g10/bg22/afffffeg13/7g470/eg34/b7g64/eg11/3g17/77",
  "ffbffffffffdg31/dffffff7f7fffffbdffbfffffff3fbbfffffffffdfdffbdffff7dff7f7g25/bfffffff",
  "ffbfbg178/eg12/eg16/7ffbg15/6f7ffeffbfffffffff7f7g61/777g23/7fff7fffffffeg15/77ffffff7",
  "fff77g10/577fff7fefffffffff5g17/dg21/bffffffff77g10/eg14/7ffeg35/7ffffffffbffeffbg17/7",
  "fffffffff7g27/efffffbfdbg11/bdg13/6ffffffffbg20/efffffefffffffffbffcg16/6g11/3f7g47/cf",
  "ffffffffefffffeg31/6fffag11/af6g12/bg64/ddg41/bg28/cdg33/dg48/efff7fff7f7feg23/effff6f",
  "f7ffefffffeffff7fefffffffff7g30/7g10/efffffff5f7g23/dg13/7g23/4fff7g11/7f7g11/dg21/dff",
  "fffdg158/effff37fd7g25/37ff7fbeffff9dffbg26/cffff1fffdf5ffdfffeffff5ffddg17/dfffffffbf",
  "ffbg16/bg11/bg23/bg16/7g21/7fef7g51/bffffeffffbg13/9g16/eg10/9dg10/3f3g15/effffffc3fff",
  "ffcffffeffff4g11/3f3g33/bffbg10/9g15/afffffbeebg14/bfffffffefffag11/ecg11/ebbg194/bg23",
  "/efffffeg29/efffffdg29/dg17/dfffffbfffffbg47/bg11/bg13/bfffff7g15/9f3f1fdg25/7ffffffff",
  "f9fbfffbg79/7g19/bg48/"]

/-- Packed bitset 80 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask80 : Nat := sunMask% [
  "fffffffefffffffddffffffffefefeffffdffffff5fffffff6fffffeffdeg14/cdfff5ffffffdffff647df",
  "f7ffdfffdddffffffffdffddg13/5fcf4ff6ff6f7eefffffffff7f9g10/5effff7ffffbfbfffffffff37bg",
  "17/bfffdecfff76g10/5cefffbffffffccfffffffffdddg11/cfffdfcfff37g299/dfdg15/7fbfffdfdbff",
  "ff99g10/bfffff9bg10/bfffdffdff5fdbffdffbg11/7g23/1g11/dg295/7g11/5g35/77g22/dfffff55ff",
  "fffdg10/5ffffff5g16/7g12/5ffff77ffff7f6ffffffaff5f1fffffffffdfabffffffffdf3bffffffff7f",
  "baffffbbg20/5ffeffffffff5g13/4bg11/bg10/efff5f5fff7g158/abffffbbg13/77g16/befaffaffaag",
  "19/66febfffffffe6fefffffaafe7fag11/bbf3fffbffffffff7fffff6ffafff7b9fadff9g17/df3fff3g1",
  "3/7fffffbf9fbg14/ccedffcfcffbcffaffe7f7fbffaag19/bdg10/7fdffffeffefae7bag31/bf3fbfffff",
  "fffebfffafbabg13/e66fffaffeffbfffbfef6fffbfffeg19/bfff7fefefffee6f7fffff6faeefafbffbbg",
  "13/a7eb6fbfffbffffbbfffffffaefaffefffag13/e66f7g13/6e6f7ffffaag16/bg10/efff6feffffffba",
  "f6efefffffeef7fff7g13/d7ff7fdg35/ceffff66feefffffff57ff7f7ffe6g13/dfffdfffffffcfffcfff",
  "ff5fffffffffefefffffffff7g13/6fffffffffbf7g17/eg14/efffff6ffeffeffeff66f7ffffffff7g12/",
  "bg13/eg15/7dffeffccffffdfffffffffdfe4ffdff7g14/6feg21/ddfdf6ffdefffffeffcecfffffc6feef",
  "efffffffffddfdf7d5f5fefcg24/eff7f7bg10/eeg50/2ffeffffffff6f6effffffffeffaffffffffbfdff",
  "f3f5fffffffff7f4fffbffbffffffffaff8efdf1dffffffff95bb7f37ff7g13/37bbffaf98g11/bg14/adf",
  "fef4f7c7f9ff8efe7feg16/7f7fdfdg10/7fbg17/93g14/5fd3fffbb9g26/73bfff44f5ff4ffaffeffafff",
  "ecdffffbag15/d9dffd9fdfffcg10/6ff7fffffffeffcdf5f5d7g13/5ffd7fdfffdg13/effcg20/4g11/5f",
  "7d5f5ffd7fef6g19/5fdfdfdfff6f7g163/dg14/e5fddffffffff5fffffffeefeg21/cfeg14/5dffdf5fff",
  "7feefeffffffffddg10/cfffdf6fffff7fff7ffffaaffffaaffffbbg10/bffffffbg14/6fag16/7bffffff",
  "7ffffffffeffaffeeeg10/6ag12/bfffff3fffefefff7f6ffffffffe6g21/adafffbfffffbg17/af9g10/7",
  "3fffeffffff5ffffecffff446fffffffffec9g10/dffff3g13/5fff76ffffbff99g10/9ffffffffbdbfdff",
  "dfdbfffbf9fffffffaebaffafffag13/efdeffaffcffffffffecfcfffffcffec89ffffffffbfbbfffddg10",
  "/cffcg151/6fefcfffffffff9g21/9g11/3fbg21/cfcf7f5fffffafffefffefdfbfffefff9g11/dfff7fdf",
  "5fefefef5fff4fbfff7g10/effdfdbbg13/dfffbf9ffbg14/affaag13/effe5f9g11/cf6f5f9ffb3fef6af",
  "fffffffbf9b9fff5f5fffffffdf7fffbffb2fff79g11/dfffffffffdffdffdffffff3b7g15/bbg15/d5f5f",
  "feffeffdfffffffd5ffff96ffefbfffffffffdffdg20/eff6"]

/-- Packed bitset 81 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask81 : Nat := sunMask% [
  "fffffffefffffffddffffffffefefeffffdffffff5fffffff6fffffeffdeg14/cdfff5ffffffdffff647df",
  "f7ffdfffdddffffffffdffddg13/5f4f4ff6ff6f7eefffffffff5f9g10/5effff7ffffbfbfffffffff37bg",
  "17/bfffdecfff36g10/54efff3ffffffccfffffffffdddg11/cfff5fcfff37g299/dfdg15/7fbfffdfd3ff",
  "ff99ffffffff7fbfffff9bg10/bfffdffdff5fdbffdffbg11/7g23/1g11/5g295/7g11/5g35/77g22/dfff",
  "ff55fffffdg10/5ffffff5g16/7g12/5ffff77ffff7f6ffffffaff5f1fffffffffdfabffffffffdf3bffff",
  "ffff7fbaffffbbg20/5ffeffffffff5g13/0bg11/bg10/efff5f5fff7g158/abffffbbg13/77g16/befaff",
  "affaag19/26febfffffffe6fefffffaafe7faffffffffbffbbf3fffbffffffff7fffff6ffafff7b9fadff9",
  "g17/5f3fff3g13/7fffffbf9fbg14/ccedffcfcffbcffaffe7f7fbffaag19/bdg10/7fdffffeffefae7bag",
  "31/bf3f3ffffffffebfffafbabg13/e66fffaffeffbfffbfef6fffbfff6g19/bfff3fefefffe66f7fffff6",
  "faeefafbffbbg13/a7eb6fbfffbffffbbfffffffaefaffefffag13/e66f7g13/6e6f7ffffa2g16/bg10/ef",
  "ff6f6ffffffbaf6efefffffeef7fff7g13/57ff7fdg35/c6ffff66feefffffff57ff7f7ffe6g13/dfffdff",
  "fffffcfffcfffff5fffffffffefefffffffff3g10/7ff6fffffffff3f7g17/eg14/efffff6ffeffeffeff6",
  "6f7ffffffff7g12/bg13/eg13/7f7dffeffccffffdfffffffffdfe4ffdff7g14/6feg21/ddfdf6ffdeffff",
  "feffcecfffffc6feefefffffffffddfdf7d5f5fefcg24/aff7f7bg10/eeg50/2ffeffffffff6f6efffffff",
  "feffaffffffffbfdfff3f5fffffffff7f4fffbffbffffffffaff8efdf19ffffffff95bb7f17ff7g13/37bb",
  "ffaf98fffffffff7fbg14/adffef4f7c7f9ff8efe7feg16/7f7fdfdg10/7fbg17/93g14/5fd3fffbb9g26/",
  "73bfff44f5ff4ffaffeffafffecdffffbag15/999ffd9f9fffcg10/6ff7fffffffeffcdf5f5d7g13/5ffd7",
  "fdfffdg13/effcg20/4g11/5f7d5f5ffd7fef6g19/5fdfdfdfff6f7g163/dg14/e5fddffffffff5fffffff",
  "eefeg21/cfeg14/5dff5f5fff7feefeffffffffddg10/cfffdf6fffff7fff7fff7aaffffaaffffbbg10/bf",
  "fffffbffffbfffffffff6fag16/7bffffff7ffffffffeffaffeeeg10/6ag12/bfff7f3fffefefff7f6ffff",
  "ffffe6g21/adafffbfffffbg17/af9g10/73fffeffffff5ffffecffff446fffffffffec9g10/dffff3g13/",
  "5fff76ffffbff99g10/9bfffffffbdbfdfbdfdbfffbf9fffffffaebaffafbfag13/efdeffaffcffffffffe",
  "cfcfffffcffec89ffffffffbfbbfffddg10/cffcg151/6fefcfffffff5f9g21/9g11/3fbg21/cfcf7f5fff",
  "ffafffefffefdfbfffefff9g11/dfff7fdf5fefefef5fff4fbfff7g10/affdfdbbg13/9fffbf9ffbg14/af",
  "faag13/cffe5f9fffbfffffffcf6f5f9ffb3fef2affffffffbf9b9fff5f5fffffffdf7fffbffb2fff79g11",
  "/9fffffffffdfbdffdffffff3b7g15/bbg15/d5f5ffeffeffdfffffffd5ffff96ffefbfffffffffdffdg20",
  "/eff6"]

/-- Packed bitset 82 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask82 : Nat := sunMask% [
  "g586/dg17/bfffdg19/bfffff9bg10/bg11/dbffdffbg805/77g19/afffffaag19/67feffffffffeefefff",
  "ffafff7feg14/7g18/6ffafff7fdfadff9g17/df3g17/7fffffff9fbg14/eeefffcfcfffcffeffefffffff",
  "ag34/dg11/7fbg33/7g33/eeefffaffeffbfffffeg29/bg11/efffffffff6fffffbffffbbg17/eg20/efaf",
  "fffffag14/66f7g22/ag28/eg12/bag13/7fff7g13/d7g40/eeffff66g10/dfffff7g29/cfffefffffdg21",
  "/7g13/eg11/7g17/eg14/effffffffefffffeffeg11/7g12/bg33/effecffffdg11/eeffdg19/eg39/cfef",
  "ffffcfffefeg14/7f7g47/eg51/2g11/eg23/bfdfff3g13/dg15/bg23/3g38/bg14/bffffffffefffffcg3",
  "9/7fbg17/97g14/5g35/73bfffffffff4ffeffeffeffffeg22/dddg20/6ff7fffffffeffcffdf5d7g13/dg",
  "26/cg20/4g11/dfffff7ffdffff7g25/dg169/dg17/ddffffffff5fffffffeeg23/efeg14/dfffffdfffff",
  "fefeffffffffddg14/dg11/7g11/effffbg11/bg21/efag16/7fffffff7ffffffffeffeffefeg11/ag22/e",
  "feg15/7g21/adbfffbg25/9g11/3g10/dffffeg18/dg11/dffff3g13/dfff7fffffffffbg10/9ffffffffb",
  "dffdg19/befaffffffag16/effaffeffffffffecfefffffdfffc89ffffffffbg18/cg328/dg27/ag13/eg1",
  "7/cfffffdg17/bf9f9g13/dfffffbfffffff7g22/dg12/7f7g33/7ffffeffeg20/eg11/dffdg20/eff6"]

/-- Packed bitset 83 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask83 : Nat := sunMask% [
  "g15/dg18/dffffff5g16/dg15/ddg24/dfffdddffffffffdg17/dfdf5fffff7g15/9g35/bg17/bfffffdg2",
  "9/dfffffffffdfdg15/dfdfffbg797/dfffffdg79/9g11/bfffffffffdg13/bg27/dg53/dfdg303/bfffbg",
  "19/bfff3g21/9g19/dffffdg17/bbg19/bg192/7fbffbfffbg23/bg14/7g25/bbg16/bg23/bg18/7g13/df",
  "ffffdg89/dg45/7g11/7g62/7g49/ddffffdfffffffffdff7fffff7g38/ddfdg22/dg16/dg42/bg62/bg41",
  "/bg13/dg15/bffbffff9g15/bg25/9bg41/bg26/dg14/bg17/93g23/dg26/7bffffdff5fffffbg33/dbdg4",
  "1/7g13/dfff7g43/dg17/dfff7g25/dfffdfffff7g179/5fdfffffffff5g32/dg56/dg11/7g175/bg25/9g",
  "22/dg23/ddg10/dffffbg13/dffff7g451/bg14/dfffffdg20/bg20/9g17/dffb7g13/bf9bdg19/bffb7g4",
  "1/7g15/bbg15/ddfdg22/bg15/dffdg23/7"]

/-- Packed bitset 84 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask84 : Nat := sunMask% [
  "g157/7fdg10/dg22/77g22/dfdg15/5dg11/ddfffffffffdddg15/dfdfff77g1171/bbg13/77g25/bbg23/",
  "bffffffff7fffffffbbff7g14/bg20/7ffbfffffffbg23/7g17/7fffffbf9g24/dg14/bffbg20/bg167/bg",
  "26/bffbfffbg13/bffbffffffbg14/7g25/bbg40/bbg13/7g17/dg59/57ffff7g17/dfffdfffffffdfffdf",
  "ffffdg98/7g11/7g55/dfffffffffdffdffdg41/ddfdg14/dfdfffffdg16/dg105/bg71/bff9fffffdg14/",
  "37g58/7ffdfffff9g39/7fbg17/9bg14/5fdbfffffdg26/7bffff7ffffffffbg10/dfffffbbg15/dddg37/",
  "5fdg63/dg11/5fffdf7g29/dfffdg169/dg17/ddffffffffdg32/dg16/ddffdfdg29/dfffdg22/bbffffbb",
  "g10/bg23/bg17/bg48/bfffffbg49/bg23/bf9g11/bg10/dg23/dg11/dffffbg13/dfff7g307/9g33/3fbg",
  "43/dfbfffffffdg11/dg19/dfbg35/dg47/9g11/dfffdf9ffbbg13/bf9f9g19/bffbbg32/dg62/dg20/dff",
  "dg24/"]

/-- Packed bitset 85 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask85 : Nat := sunMask% [
  "g15/dg25/5g16/dg15/ddfffdg20/dfffdfdffffffffdffdg14/dfff5ff7ff7g440/dfdg17/bfffdffffff",
  "fddg10/bfffff9g11/bfffdffdffdfdfffdffbg499/df9g21/dg95/dg165/bg40/bfffffbg41/bfff7g13/",
  "bbg14/7fffff7ffffffffdfbdff9g17/dfbg25/bg16/dffdffdfdffbdffbg10/bg21/dg100/bfffffbg35/",
  "bg21/7g10/bbg16/bg45/7ff7g22/bg17/bg23/bg18/7g13/d7ffffdg42/7g46/dfffffffffdg47/7g112/",
  "ddffffdg15/dg41/ddfdg22/dg21/ddg99/bg37/dg17/dg15/bfffffdfdg15/bg26/bg11/bg26/dffbg26/",
  "dg14/bg17/97g14/dg35/7bbfffdff5g39/dddfffdg16/7ff7g10/dffdfdd7g13/dg26/dg20/dg20/dg26/",
  "dfffdfffff7g163/dg17/ddffffffff5g55/dg17/ddg14/dg11/7g16/bg11/bg108/7g31/bdffffbg25/9g",
  "11/bg10/dfffffdg17/dg11/dffffbg13/dg471/dfffffdg20/bg38/dffbg14/bf9bdfffdg15/bg45/7g32",
  "/ddfdg38/dffdg23/7"]

/-- Packed bitset 86 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask86 : Nat := sunMask% [
  "g145/7fefffddg18/eg15/77efff7fffffdg12/7ffffddcffff7g10/5defff7fcfffddcfffffffffd5dfff",
  "7fffffdfdfffdfcfff77g150/ecg10/5g11/effff5ffffffecfff76fffff2ag15/6fafff44effff9dfffdf",
  "ffffeffffff2efffebaffffb9fff73fffff3affffcffffeaffff6fbfffffdfffdf9g14/bffbff5dg10/3ff",
  "fbff7fbff9ffdbg10/bffffffdffffdbfbdffbg25/97fdbf3ffbbfffffff9fff9g739/bffbg14/37g10/37",
  "ffaffefaffaffeaffffffffefaeff7ffff26g11/6ffbffffaafaffebffffffff7ffff2ffabg11/eff6fbbf",
  "ef6ffffdg16/dffdff37ffffff6eff666fff37bfffaf8g16/c4fff34fcffedfffff6bfffbfaaff8c9cffff",
  "bfffffffffbfbaffffffff8f9ffff6ffffbf7dfffffag20/95ffffeffccfaf2fbfa62g16/e3affcccecf8f",
  "8cffbdffbf846fffbf0fcf9dfd9fff39dfffffffa7faffffffffafafbff6ffef3fffffbffabg13/afeaef3",
  "7ffffffeeef2febbfaeeaffffefag13/e6ffff26efafafffef2eefbffffaafbfffbffffbbff7g10/efefff",
  "afefffbffbafffffffdfffef5f7fdg13/55ffffff7fff6f7fffeeefffcfffeffffffff67ffffc7fff447fe",
  "fefffff5d6fff7f6feffdefdfffffffd5ffdfffffffcfefefdcffdfffffff2fefffffffffbg11/bfffeg13",
  "/a6afafffffffefefeg14/effef26afafeeffef26afbfffefefeeffbfffbfbfbfbfbfffffffefefefaeffa",
  "fffffffff6dg11/ddffffffffdfccffdg10/6f6fef7e6effefcg15/ecceef6f4defeffffffcefffff4ccfe",
  "cfedfff7dfffd5fdf6f7eg14/7fffffff6ffffffeg16/ceg11/effaf2fffffffffcfceg16/6eff2f3effff",
  "ffff2f2fffffffff8f8effff7fffbf1fff3fbg11/efff3fffff2ffdffaffffffff9fffffffffdfdff37g10",
  "/bfffff37fbg15/7fbg14/afffffafffffbff8ffaffag32/37fbffff6fffffffff7ffddg13/d5fffffffec",
  "f77ffff7f7g16/77effffffffd55ffffeffeffcffffdfceeg10/ddfdddddfffffffdfcg10/6ffef6f7ffff",
  "fffff5f5fdg13/dfffffffffdg13/cg23/4f5fffffffff5f3f9f7fffdfefffffffbfbfdf1fffffffffdfdf",
  "ffff9f9g22/bg23/eeffefbag10/ebffffffff6faeff4feeffcfcaffdffaff5ffbffff9affffabffff9bff",
  "7g26/efef7cff8ff8af9ffdg14/9ffffffffccfa6fbafaeafff9ffdg14/e44eefffffffacffff95ff9f9f0",
  "88fafaeffff7ddf9d1dffa73affcfcfefffffffbffbafffffffbffaag13/bffbff7g17/2f7ag16/7afff77",
  "fffff7effeeffef26efbffffeefaffabfffffffb77fbfafffbfefefefafefff76ffffff6cffffffefbg11/",
  "ad8cff3g12/e6fefaeaeff8f8cfffffffffe3eefefffef4ecfffecffeg11/8f8c9cffff3fbffdfddf3f3eb",
  "fffffffff9f9f3fffbfbffdffbdf9bf3fd9dfffffffbdffcfb5ffffffefef26abafaeaaffaffeaffffffff",
  "7fefff5fecfafaeffffffff64ffdf7ffcffac899fffbfffb59ddg13/bcg154/6g23/eg11/eg11/7g23/eff",
  "fff7fffffefffffeg29/6fffffeg17/eg29/dg11/ef6fffffffffcf8fag13/cf6fffdfcfbfffffefcf2f9f",
  "dfff8fffffffffbf9fff1f9feg11/dfbfffffffaf3f7fffffffffbfffdffffffffdffdf3dffffff7fcfbfb",
  "fffbf3fffbfffeg14/d5fdf3e2fefbcffff3cffdf3f8fcffeffffff3fdffd3fdg19/7effe"]

/-- Packed bitset 87 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask87 : Nat := sunMask% [
  "g145/7fefffddffff7g13/eg15/77efff7fffffdg12/7ffffddcffff7g10/5defff7fcfffddcfffffffffd",
  "5dfff7fffffdfdfffdfcfff77g150/ecg10/5g11/effff5ffffffecfff76fffff2ag15/6fafff44effff9d",
  "fffdfffffeffffff2efffebaffffb9fff73fffff3affffcffffeaffff6fbfffffdfffdf9g14/bffbff5dg1",
  "0/3fffbff7fbff9ffdbg10/bffffffdffffdbfbdffbg25/97fdbf3ffbbfffffff9fff9g739/bffbg14/37g",
  "10/37ffaffefaffaffeaffffffffefaeff7ffff26g11/6ffbffffaafaffebffffffff7ffff2ffabg11/eff",
  "6fbbfef6ffffdg16/dffdff37ffffff6eff666fff37bfffaf8g16/c4fff34fcffedfffff6bfffbfaaff8c9",
  "cffffbfffffffffbfbaffffffff8f9ffff6ffffbf7dfffffag20/95ffffeffccfaf2fbfa62g16/e3affccc",
  "ecf8f8cffbdffbf846fffbf0fcf9dfd9fff39dfffffffa7faffffffffafafbff6ffef3fffffbffabg13/af",
  "eaef37ffffffeeef2febbfaeeaffffefag13/e6ffff26efafafffef2eefbffffaafbfffbffffbbff7g10/e",
  "fefffafefffbffbafffffffdfffef5f7fdg13/55ffffff7fff6f7fffeeefffcfffeffffffff67ffffc7fff",
  "447fefefffff5d6fff7f6feffdefdfffffffd5ffdfffffffcfefefdcffdfffffff2fefffffffff3g11/bff",
  "feg13/26afafffffffefefeg14/effef26afafeeffef26afbfffefefeeffbfffbfbfbfbfbfffffffefefef",
  "aeffafffffffff6dg11/ddffffffffdfccffdg10/6f6fef7e6effefcg15/ecceef6f4defeffffffcefffff",
  "4ccfecfedfff7dfffd5fdf6f7eg14/7fffffff6ffffffeg16/ceg11/effaf2fffffffffcfceg16/6eff2f3",
  "effffffff2f2fffffffff8f8effff7fffbf1fff3fbg11/efff3fffff2ffdffaffffffff9fffffffffdfdff",
  "37g10/bfffff37fbg15/7fbg14/afffffafffffbff8ffaffag32/37fbffff6fffffffff7ffddg13/55ffff",
  "fffecf77ffff7f7g16/77effffffffd55ffffeffeffcffffdfceeg10/ddfdddddfffffffdfcg10/6ffef6f",
  "7fffffffff5f5fdg13/5fffffffffdg13/cg23/4f5fffffffff5f3f9f7fffdfefffffffbfbfdf1ffffffff",
  "fdfdfffff9f9g22/bg23/eeffefbag10/ebffffffff6faeff4feeffcfcaffdffaff5ffbffff9affffabfff",
  "f9bff7g26/efef7cff8ff8af9ffdg14/9ffffffffccfa6fbafaeafff9ffdg14/e44eefffffffacffff95ff",
  "9f9f088fafaeffff7ddf9d1dffa73affcfcfefffffffbffbafffffffbffaag13/bffbff7g17/2f7ag16/7a",
  "fff77fffff7effeeffef26efbffffeefaffabfffffffb77fbfafffbfefefefafefff76ffffff6cffffffef",
  "bg11/ad8cff3g12/e6fefaeaeff8f8cfffffffffe3eefefffef4ecfffecffeg11/8f8c9cffff3fbffdfddf",
  "3f3ebfffffffff9f9f3fffbfbffdffbdf9bf3fd9dfffffffbdffcf35ffffffefef26abafaeaaffaffeafff",
  "fffff7fefff5fecfafaeffffffff64ffdf7ffcffac899fffbfffb59ddg13/bcg154/6g11/7g11/eg11/eg1",
  "1/7g23/efffff7fffffefffffeg29/6fffffeg17/eg29/dg11/ef6fffffffffcf8fag13/cf6fffdfcfbfff",
  "ffefcf2f9fdfff8fffffffffbf9fff1f9feg11/dfbfffffffaf3f7fffffffffbfffdffffffffdffdf3dfff",
  "fff7fcfbfbfffbf3fffbfffeg14/d5fdf3e2fefbcffff3cffdf3f8fcffeffffff3fdffd3fdg19/7effe"]

/-- Packed bitset 88 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask88 : Nat := sunMask% [
  "g447/7g16/7fffffffdfff7ffffff6bg15/7fbffff7ffffffdfffffffffeffffffaffffefffffff9ffff3f",
  "ffff7g10/ebg885/bg17/77g10/b7g29/7g41/7ffff2g23/eg29/77g10/66ffff37ffffbg19/6ffff7ffff",
  "effffff6bfffffffffbfbg15/bffbffffffffafbg18/bg29/dcfffffbg22/bfffdfffffffdffffffbffcg1",
  "1/dfddffff9dg10/bg26/bffbbg19/77g10/7fffbfbffbffffffbg14/7ffffbfffbg11/bffffbffbffffff",
  "ffbfff7g16/bffffffffbbg13/5fffdg25/6fffffefefffdg12/7fffffdffff55g10/5defffffeffffdefd",
  "fffffffd5ffdfffffffcfffefdcffdfffffffeg41/ag35/37ffffeeffeg23/bfbfffbfffffffefffefaeff",
  "ag22/dg11/dfffdg10/7fffffff7g22/dffff7ffdfffffffffdg14/dffffdffff7fff7f7g47/eg47/6g17/",
  "2g23/bg27/efffffag18/dfdff3g11/bfffff37fbg17/bg14/afffffafffffbffdg38/3ffbg17/dg14/d5g",
  "10/77ffff7f7g16/77g10/5fffffeffeffcffffdfeg12/dffddfdg21/7g16/5f7fdg23/dg49/5f3f9g17/b",
  "fdg19/bf9g161/ag32/6ffag47/bg35/eg11/bg10/bg40/7bg16/7fffff7g15/7feg12/bg10/7g21/7g17/",
  "bg17/bg12/eg10/9ffdg10/3fffffffff5fffffeg18/cffffff7fffffffff3g17/3g20/bg26/6ffffffffb",
  "g38/6ffffffffdfffefdg11/dg170/eg23/eg47/efffff7g11/eg29/eg65/eg29/ef6fffdfffbfffffefcf",
  "2f9g17/9fff3f9g13/dfbg47/7g35/7g23/bffffeffffff7fffff3g26/"]

/-- Packed bitset 89 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask89 : Nat := sunMask% [
  "g171/eg21/7fffffdg17/dfeg15/5dg11/defffffffffddg10/dfffffdg158/dg22/eg24/bg29/dg16/bg4",
  "2/bg878/bffbg14/77g17/effffbffeag20/eg11/6fffffffaaffffeg33/effbg31/7g17/7fffffbfbg17/",
  "effffffcg14/bfbafffffcg47/eg39/6g22/deeeffdffcffffffffdf6fffff7feffffddg35/ef3fffffbff",
  "bbg13/bfefffbg17/befaffffffag14/6g16/7eeffffffaag40/bag13/7g17/ddg17/effffdfffefffffff",
  "f7g11/effefffffff5dffff7fffeg13/ddffdfffffffdfffefdfffdfffffff7g11/bg45/eg14/effffbeff",
  "efffffff76eg21/bfbg19/eg10/dg11/dfffffffffdfffffdg17/efeg21/dfffffffdeffffffffcefffff7",
  "ceffcfedffffffffdffdfff7g30/eg16/eeg29/eg20/bffeg23/eg32/bfffff3ffdffbffffffff9g14/37g",
  "16/37fbg44/bff9g38/37fbg17/dg15/5ffffffffdg26/7g11/dg20/eg14/dfddg20/6g16/5f7g39/dg23/",
  "dg11/5f7fdf7g17/dg176/effffffffdg17/dfffffffffdffffffffeffffdg18/c6eg14/ddffdfdf7fffff",
  "eeg16/7fffdg26/aag16/bg22/7ag16/7bffff7g17/eg25/bg20/6g34/bg23/9fbg11/3g10/eg23/dg11/d",
  "g22/7fffffbffdffffffffbff9ffffffffbg23/befaffbfffag16/effbffefffffffffeg11/eedffffffff",
  "bfbg16/eg328/dg23/dfffeg19/dg11/df6fdfdfffbg15/bf9g13/dfffffffffag26/dfffffdffffff7g11",
  "/7g28/effeffffffffeffdfffffeffeg11/dffdg20/effe"]

/-- Packed bitset 90 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask90 : Nat := sunMask% [
  "g171/eg40/7ffffffeg16/dffffffeffffdeg10/dg203/5fffffffdg10/ebg15/6fffffdeffffffdffffff",
  "fffeg11/ebbg27/efffff7fbg881/bg15/7g17/effffffffbffffffffefaeff7ffffbg12/6fffffffeffff",
  "febg85/bg25/6fffbg23/afbg15/bg32/eg20/d5g16/e66g17/7fffcdeecffffdffffffffc46fffff6fffd",
  "dfddg13/e7feg26/bffabg13/efeeffb7ffffffffefffffffaeefffffffbg13/e7g25/effbfffbg19/efff",
  "ffeffffffffbbg49/eeg17/7g10/ddg10/ddg11/dg10/ddffdfffffffcfffefdcffdg85/bg23/eeg10/bg1",
  "1/efffffeeffeg22/ddg10/dfffdg49/dfffffffffdffffff7dfffdffdffffffffdffdg34/eg16/eeg122/",
  "ag23/bg17/b7fbg44/bffdffaffbg32/b7fbg17/dg14/d5ffffffffeg26/7feffffffffdg12/cffffdfeg1",
  "5/ddfdg21/7g16/df7fdg73/df7fdg19/dg21/dg74/6feeff5feeffdfdfffffffffdfffffffdfffffeg48/",
  "ag38/eg24/6eeg21/3effffaeg24/eg11/bfffffffbffaag37/af7bg16/7affff7g15/eeefffffffffafff",
  "bfffffffbfffbg11/efeffffff7fffffffeffffffeg19/bg26/dfffffffffe3eefefffefdg24/dfdg14/bf",
  "feg14/bfffbg10/dfffff9dg32/eebg17/efffffeg14/efffdffffcffeeeddfffffffffbddg14/eg328/dg",
  "41/ef6fffdfffbfffffffcf6fdfdg19/bf9feg11/dfffffffffbg26/dfffffdffffff7g11/7g47/effffeg",
  "11/dbg26/"]

/-- Packed bitset 91 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask91 : Nat := sunMask% [
  "g436/cg10/dg11/eg12/dg10/eag23/efffffdg16/befffffeg10/bfffffbfffffeg18/dg23/bfffdg17/7",
  "fbfffffdbg10/bg11/dbffdffbg28/dg758/bg17/77g17/efefffffeag46/eg14/2g18/7ffbfeffffffdg1",
  "9/dff3fffffff7fffffffff7fffffbg19/effffcfcffedfffffeffffbfbafffffcg16/bfffffffffaf9g12",
  "/dfffffbg71/dffffffbfff7fffff7g35/bfbg13/bffbbg13/efefefbg17/aeeaffffffag13/eg26/ag28/",
  "efffaffffffffbag13/7g17/d7g16/eeffffdfffeffffffff7g10/46ffefffffff5fffff7g17/dfffdffff",
  "fffcfffeffeffdg35/eg29/eg20/6ffaffeffeffeg24/bfbg11/eg28/dg11/dfffdg46/7ffdfffffffffdf",
  "fffff5dffffffdg13/7f7g30/eg16/eeg29/eg20/2ffeffffffff6f6g21/bfdfff3g17/bg11/ag18/dfdff",
  "3g53/afffffefffffbffcg39/7fbg17/dg15/5g16/7g18/77fffffffffd5fffffeffefffffffdfdeg14/df",
  "dddg20/6g16/5f5g25/dg13/dg23/4g11/5f7fdf7g17/dg21/dg157/efffefdg17/dfffffffffdfffffffe",
  "effffdg20/eg14/ddffdfdffffffffeffffffffddffffefffffffffeg11/efffffffbffaeg37/3ffag16/7",
  "g16/effeffeeg12/affffffffbfffffbfffffffefefbg35/edbfffbg23/9g13/3g15/eg18/cg11/dffff3g",
  "17/7ffffffffdffffffffbff9fffffffffdg22/beeaffbffeag16/effaffeffffffffecfffffffdfffc89f",
  "fffffffbg173/6g47/7g23/efffff7g41/6g23/eg71/ef6fffdg11/cf6fdfdg19/9f9feg11/dg49/7g35/7",
  "ffffeffeg15/bffffeg35/effe"]

/-- Packed bitset 92 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask92 : Nat := sunMask% [
  "ffeffffe4ff4fff5f7fffffffefefeff5ffffc4e65feeffffefeeffffff4g14/effffdff6ffecffefe6667",
  "fff44g14/dfddg14/dffccff6f66g435/7g10/7f53fffffffbffbff9dg17/7f3ffffd19fffffffbf73g11/",
  "d3fbdffbg26/ddfffff7fffffffff9fddg161/b6fff337fffffffffeeefffffffff66ffffff6fffffffffa",
  "26g10/bfffffeg12/efffaeffffe2fffff6fffffa6fffbbg171/eaffffffbbfffbg23/eeefffffffffeaff",
  "ffaag21/efeaffffffffeffffffeafffebbfffffebffffbg21/efeg147/efffff6f5bg20/7ffffdff7dfbf",
  "fffffffefffff48g19/c6f6efffffffc6f6ffdff6fff7f4ffffff8ffffd9fbfffffffffdffffddff6f6aff",
  "f6fffacg20/dfbffffffc645feeff6ffff7ffff9f9fffffffbf33fffeeefffcf4ffbcffefec7f5fff62g11",
  "/aafffffffffbfffefcfffaf9cg10/bfbg22/bffffffffdd7d5fbfff7g31/9ff7ffbdffff9f73ffff7g12/",
  "9dfffbbbfbf3fffdfffdf9d9ddffff77ffeefbff7f13g17/effffffffeeceffffffffeeaffffef2g14/e6f",
  "7ffeffafffffffff7f7ffff0fff7fffffffaffffdbdfffffffffeg10/efaaffefffff6fd6fd77f7g13/d7f",
  "fffd77d7fe6ff6ffeeeg15/77fffee7fffc6fcffffffffd76f7fff6cfffffcfffffd7g13/cfefeffefdeff",
  "ffeg15/77g10/effeg11/6ff6g14/6g14/efffff6ffafffffaffe3f3fff7ffff7ffffffff3fffbfbfff7ff",
  "fffffeg19/affb4ffff9g11/8effdg10/efffefffeag20/eefeg12/bffceabfff48g11/effbffbbfbf7g47",
  "/cfffffffffeff7ffeg31/7fffaff7ffffffffef67g10/73fffffbffbfdg17/dg16/7g17/dddg15/7g13/c",
  "g11/bg23/bffffc8g28/dffffdfcfffffbg15/7f97g14/5ffffdceeffffff7fffeg16/733ffff6f7fd4ff6",
  "ffeffefdcbfdfdf47g11/affdfdddfffbfffffffffddfddff6f76fffefffeff7ffdf5f7g13/dfffffdfffd",
  "g16/6g20/cff77fffffffdf775ffff7ffff7ffffffedfdg11/dfffdfffdfdg163/d7f33g13/9dg10/beffe",
  "fb6ffffffff9g16/6fffffffffcffffd6f79fdffbfff6f6ffffff4f9dfbffbfffffffffcfffffffbfff3ff",
  "f7fffbfff6ffffbffffffffbffbfff7fffffffefffeffffbef2g16/7g15/beffefb6e27ffffffff6f2ffff",
  "ffffbfffffbfffffffefefbffeefffffffff2g21/bd9fffbg25/8g11/3g10/dffffefffff8d2fffff4g16/",
  "dffffbf3g11/9g10/ebfbg19/bd9fdffdg10/afffefbeefffffef8fffffffbfffffffefffafffafffffffe",
  "cffffffdffffebfffffffffbg19/dg307/0g19/bfffffdfffcfafff6fffffffff9f8g13/ef6f7g13/8f2f1",
  "fdfffffff3fffffffffbfdf9fff7fffffffff9f9fffbfffffff3fbg11/bffffffffcffeffffffffdffefff",
  "ffefffffffffefeg15/7ffffeffaffffffffdff9fffcffffebfffffffcffdff9g20/effe"]

/-- Packed bitset 93 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask93 : Nat := sunMask% [
  "ffeffffe4ff4fff5d7fffffffefefeff5ffffc4e45feeffffefeeffffff4g14/effffdff4ffecffefe6667",
  "fff44fffffdffffffffdfddg14/dffccff6f66g435/7g10/7f13fffffffbffbff9dg17/7f3ffffd11fffff",
  "ffbf73g11/53fbdffbg25/9ddfffff7fffffffff9fddg161/36fff337fffffffffeeefffffffff66ffffff",
  "6fffffffffa26g10/3fffffeg12/efffaaffff62fffff2fffffa6fffbbg171/eafbffffbbfffbg23/eeeff",
  "fffffffeaffffaag21/efeaffffffffeffffffeafffebbfffffabffffbbg20/efeg147/efffff6f5bg20/7",
  "ffffdff5dfb7fffffffefffff48g19/c6f4efffffffc6f6ffdff4fff7f4ffffff8ffffd9fbfffffffffdff",
  "ffddff6f6afff6fffacg20/dfbffffffc645faeff6ffff7ffff9f9fffffffbf33fffeeefffcf4ffbcffafe",
  "c7f5fff62g11/aafffffffffbfffefcfffaf9cg10/3fbg22/bffffffffdd7d5fbfff7g31/9ff5ffbdffff9",
  "d73ffff5g12/99fffbbbfbf3fffdfdfdf9d9ddffff77ffeefbff7f13g17/effffffffeeceffffffffeeaff",
  "ffef2g14/e6f7ffeffafffffffff7f7ffff0fff77ffffffaffffdbdfffffffffeg10/efaaffefffff6fd6f",
  "d77f7g13/d7ffffd77d7fe6ff6ffeeeg15/77fffee7fffc6fcffffffffd76f7fff6cfffffcfffffd7g13/c",
  "fefeffefdeffffeg15/73g10/effefffffffff7f6ff6g14/6g14/efffff6ff2fffffaff63f3fff7ffff7ff",
  "ffffff3fffbfbfff7fffffffeg19/aff90ffff9g11/8effdg10/efffefffeag20/eefeg12/bffceabfff48",
  "g11/affbffbbfbf7g47/cfffffffffeff7ffeg31/77ffaff7ffffffffaf63g10/73fffffbffbfdfffff7g1",
  "1/dg16/5g17/dddg15/7g13/8g11/bg23/bffffc8g28/dffffdfcfffffbg15/7f17g13/d5ffffdceefffff",
  "f7fffeg16/733ffff6f7fd4ff6ffeffefdcbfdfdf47g11/affdddddfffbfffffffffddfddff6f76fffefff",
  "eff7ffdf5f7g13/dfffffdfffdg16/6g20/cff77fffffffdf775fdff7ffff7ffffffedfdg11/dfdfdfffdf",
  "dg163/d7f33g13/9dg10/beffefb6ffffffff9g16/6fffffffffcffff94f31fdff3fff6f6ffffff4f9dfbf",
  "fbfffffffffcfffffffbff33fff7fffbfff6ffffbffffffffbffbfff7fffffffefffeffffb6f2g16/77g14",
  "/beffefb6e27ffffffff6f2ffffffffbffbffbfffffffefefbffeefffffffff2g21/bd9fffbg25/8g11/3g",
  "10/dffffefffff8d2fffff4g15/dddfffbf3g11/9g10/ebfbg11/bfffffffbd9fdfbdg10/afffefbeeffff",
  "faf8fffffffbfffffffefffafffafffffffecffffffdffffebfffffffffbg19/dg307/0g19/bfffffdfffc",
  "fafff6fffffffff9f8g13/ef6f7g11/bf8f2f1fdfffffff3fffffffffbf9f9fff7fffffffff9f9fffbffff",
  "fff3fbg11/bffffffffcffeffffffffd7fefffffefffffffffefeg15/7ffffcffaffffffffdff9fff4ffff",
  "e3fffffffcffdff9g20/effe"]

/-- Packed bitset 94 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask94 : Nat := sunMask% [
  "g604/bg21/7g16/bffbg12/bfffffbg43/bg165/effffbg10/eg11/eg17/efeg10/bg18/efffffffffeg13",
  "/eg470/eg34/bg77/bg18/7g42/efffeeffeg19/bfbbffffeffffeffffbeffffeeg30/bfffffefffafbg19",
  "1/eg17/efeg15/effffeffag45/eg12/bfffffffffefffff77g23/7fffeffffffeeg16/7ffffff7fffe6g1",
  "8/eg27/efeg28/77g10/eg14/eff6g14/eg29/ag61/efffeffffbg11/bg14/effffffffbg20/eg15/bffef",
  "bg28/7g47/efffffffffefffffeg31/7fffag11/eg122/bg28/eg42/bg15/7fbg22/eg11/eg17/bbffffef",
  "fff6ffeffeffeffeffffffeg40/7g10/efffffff7g63/eg222/7ffbg25/bfffffbeg35/eg26/eg17/eg28/",
  "bg11/bg15/efffffeg18/7g16/effeffefbg34/efeg15/bg23/bg41/3g15/efffffafffffffeg21/bf3g47",
  "/bg15/afffffbfeg15/bfffffffefffafffefffffffeg13/bg369/bg31/7g15/bg31/7fffffffffbfbfffb",
  "fffffffffbg11/bg29/efffffffffefeg15/7g23/eg13/eg30/"]

/-- Packed bitset 95 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask95 : Nat := sunMask% [
  "fffffffefffffffdg11/effffdffffd5f75feeg14/eg14/effffdff7ffeeffeg10/5g14/dffdg14/dfffcf",
  "f6f76g460/bfffdg17/7fbfffff9g11/3g11/d3ffdffbg209/efff37g10/eeg10/77ffffff6g41/eg10/7g",
  "16/bg185/bg274/eg29/7fffffff7g11/efffffeeg19/eef6g17/6fff7f6g12/bfbg18/7ffefffffffeg23",
  "/bg11/eeff6ffff7ffffbg11/33fffefffffcfcffbcffeg10/eg32/afbg47/7f7fbfff7g31/bfffffbg33/",
  "bfbg11/bfbfffffff7ffeffbg68/e6f7g22/2g17/bg10/eg10/efbfffefffffffdeff77f7g13/d7ffffd77",
  "dffe6ff6g21/7fffffffffe6feg44/cfffefffffeg20/77g10/eg14/7ff6g14/eg14/effffffffafffffag",
  "29/bg11/eg19/efffcffff9g11/afffdg10/efffeffffag36/bg10/8g14/bffbbfff7g47/eg15/eg35/aff",
  "7g23/3g10/dg17/dg34/dg31/eg11/bg29/eg28/dg12/bg15/7fb7g14/dffffddffffffff7g21/bbffff6f",
  "7fd4ff6ffeffefffffffdg17/dfdddg20/6ff7fffffffefffffdf5f7g13/dfffffdfffdg16/eg20/cff77g",
  "16/7ffff7g21/dfffdg169/dg17/ddg11/efffffeg46/dffffff7f6ffffffffddg26/7g11/eg32/eg24/7g",
  "16/effeg14/7f7g24/efffffeg31/bdbfffbg25/9g11/3g10/dffffeg30/dffffbg13/9g35/bg15/afffff",
  "bfffffffffeg19/afffeg21/bfffffffffbg19/dg333/dfffffbfff7g49/dg17/bfdf9fff7fffffffffbff",
  "fffbg30/cg20/eg11/eg15/7ffffeffeg32/dffdg20/effe"]

/-- Packed bitset 96 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask96 : Nat := sunMask% [
  "g604/bfffdg17/7fbfffffdg11/bg11/d3ffdffbg209/effffb7fffffffffefefffffffff7fffffff6g11/",
  "6g10/bg18/eg10/bg11/b7fffbbg489/7g26/eg31/eeg28/bg18/7ffaffffffffdg20/dfbfffffff7d5fee",
  "ff6fffffffffdg11/3bffffeffffcfdffbcffeffeg30/bfffffffffaf9g13/bg35/5fbfff7g31/9fffffbd",
  "ffff9ffbffff7g12/9dfffffbfbg11/bfbfffffff7g29/eg20/efbffffff6g15/6f7g22/bg17/bg10/eg12",
  "/bg14/d77f7g13/d7ffffff7fffefff6ffeg17/77fffef7fffe6g10/dfffffff7g27/cfffeffeffeg20/77",
  "g10/effeg11/7ff6g14/6g23/afffffaffeg20/3fffbfbg11/eg19/efffcffff9g11/beffdg10/efffefff",
  "fbg36/bffcfbffff59g14/bffbbfbf7g47/eg15/eg31/7fffag11/eg23/bfdg17/dg34/dg17/7g25/bg28/",
  "ddg28/dg12/bg15/7f97g14/5g14/7g20/73bffffefffd4ff6ffeffefffffffdf5g15/dfdddg20/6g10/ef",
  "ffffdf5f7g23/dg37/cfff7g31/dg15/dfffdfdg163/dg17/ddg11/efffffeg35/dffffdfffffdffffffef",
  "fffffffdfddg14/dg11/7g11/effffbg11/bfff7g11/efffffefbg16/7g16/effeffefbfffffffffefbg22",
  "/efeg38/dbfffbg25/dg11/3g10/dffffefffffcdffffffdg16/dffffbf3g25/bg20/dbg15/afffefbefff",
  "fffffeg19/afffefffffffecg11/ebfffffffffbg19/dg339/bfff7fffffffffdg33/9fffffdg17/bfdf9f",
  "ff7fffffffff9fffffbg30/eg20/eg11/eg15/7ffffeffeg20/eg35/effe"]

/-- Packed bitset 97 in the quad geo8r05neg x certificate. -/
noncomputable def certificateQuadGeo8R05NegXMask97 : Nat := sunMask% [
  "ffeffffe6ffefff7g11/eg10/7ffffeeg14/eg31/eeg44/eff6ffeg446/7ffbg10/bffbg18/7fbfffffbff",
  "ffffffbf7bg12/bfffffbg33/7fffffffffbg165/effffbg10/eg30/beg10/bg18/eg488/efffff6g71/ef",
  "fefffffffeeg11/7g16/bg18/7ffefffffffeg23/bfffffff7fffeeffeg19/bf3bfffffffffeffffbeffff",
  "eeg40/afbg160/7g66/effffeffbg20/7g24/eg10/efbfffefffff6fffff77g22/77fffe6g23/7g11/6g46",
  "/eg30/77g10/eg17/6g14/eg23/afffffag61/efffeffffbg11/bg14/efffeffffbg36/bffefbg28/7g47/",
  "eg15/eg31/7fffag11/eg13/7bg107/bg71/bg15/7fbg52/bbffffeffff6ffeffeffeg50/6g10/efffffff",
  "7g63/eg25/7g226/efffff6g41/eg11/7g50/eg32/efffffeg18/7g16/effeffeg11/7g26/efffffeg33/b",
  "fffbg53/efffffbg29/bf7g47/bg15/afffffbfffffffffefffffffbg11/afffefffffffeg13/bg369/bg4",
  "7/bg41/bfffffbfffffffffbg11/bffffffffeg20/eg11/eg15/7ffffeffag56/effe"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R05NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R05NegXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R05NegXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R05NegXMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R05NegXMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R05NegXMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R05NegXMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R05NegXMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R05NegXMask8
private noncomputable def m7c0 : Nat := certificateQuadGeo8R05NegXMask9
private noncomputable def m8 : Nat := certificateQuadGeo8R05NegXMask10
private noncomputable def m9 : Nat := certificateQuadGeo8R05NegXMask11
private noncomputable def m10 : Nat := certificateQuadGeo8R05NegXMask12
private noncomputable def m11 : Nat := certificateQuadGeo8R05NegXMask13
private noncomputable def m12 : Nat := certificateQuadGeo8R05NegXMask14
private noncomputable def m13 : Nat := certificateQuadGeo8R05NegXMask15
private noncomputable def m14 : Nat := certificateQuadGeo8R05NegXMask16
private noncomputable def m15 : Nat := certificateQuadGeo8R05NegXMask17
private noncomputable def m16 : Nat := certificateQuadGeo8R05NegXMask18
private noncomputable def m17 : Nat := certificateQuadGeo8R05NegXMask19
private noncomputable def m18 : Nat := certificateQuadGeo8R05NegXMask20
private noncomputable def m19 : Nat := certificateQuadGeo8R05NegXMask21
private noncomputable def m20 : Nat := certificateQuadGeo8R05NegXMask22
private noncomputable def m21 : Nat := certificateQuadGeo8R05NegXMask23
private noncomputable def m22 : Nat := certificateQuadGeo8R05NegXMask24
private noncomputable def m22c0 : Nat := certificateQuadGeo8R05NegXMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R05NegXMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R05NegXMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R05NegXMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R05NegXMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R05NegXMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R05NegXMask31
private noncomputable def m29 : Nat := certificateQuadGeo8R05NegXMask32
private noncomputable def m30 : Nat := certificateQuadGeo8R05NegXMask33
private noncomputable def m31 : Nat := certificateQuadGeo8R05NegXMask34
private noncomputable def m32 : Nat := certificateQuadGeo8R05NegXMask35
private noncomputable def m33 : Nat := certificateQuadGeo8R05NegXMask36
private noncomputable def m34 : Nat := certificateQuadGeo8R05NegXMask37
private noncomputable def m35 : Nat := certificateQuadGeo8R05NegXMask38
private noncomputable def m36 : Nat := certificateQuadGeo8R05NegXMask39
private noncomputable def m37 : Nat := certificateQuadGeo8R05NegXMask40
private noncomputable def m38 : Nat := certificateQuadGeo8R05NegXMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R05NegXMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R05NegXMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R05NegXMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R05NegXMask45
private noncomputable def m43 : Nat := certificateQuadGeo8R05NegXMask46
private noncomputable def m43c0 : Nat := certificateQuadGeo8R05NegXMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R05NegXMask48
private noncomputable def m44c0 : Nat := certificateQuadGeo8R05NegXMask49
private noncomputable def m45 : Nat := certificateQuadGeo8R05NegXMask50
private noncomputable def m46 : Nat := certificateQuadGeo8R05NegXMask51
private noncomputable def m47 : Nat := certificateQuadGeo8R05NegXMask52
private noncomputable def m48 : Nat := certificateQuadGeo8R05NegXMask53
private noncomputable def m49 : Nat := certificateQuadGeo8R05NegXMask54
private noncomputable def m49c0 : Nat := certificateQuadGeo8R05NegXMask55
private noncomputable def m50 : Nat := certificateQuadGeo8R05NegXMask56
private noncomputable def m51 : Nat := certificateQuadGeo8R05NegXMask57
private noncomputable def m52 : Nat := certificateQuadGeo8R05NegXMask58
private noncomputable def m53 : Nat := certificateQuadGeo8R05NegXMask59
private noncomputable def m54 : Nat := certificateQuadGeo8R05NegXMask60
private noncomputable def m54c0 : Nat := certificateQuadGeo8R05NegXMask61
private noncomputable def m55 : Nat := certificateQuadGeo8R05NegXMask62
private noncomputable def m56 : Nat := certificateQuadGeo8R05NegXMask63
private noncomputable def m57 : Nat := certificateQuadGeo8R05NegXMask64
private noncomputable def m58 : Nat := certificateQuadGeo8R05NegXMask65
private noncomputable def m59 : Nat := certificateQuadGeo8R05NegXMask66
private noncomputable def m59c0 : Nat := certificateQuadGeo8R05NegXMask67
private noncomputable def m60 : Nat := certificateQuadGeo8R05NegXMask68
private noncomputable def m61 : Nat := certificateQuadGeo8R05NegXMask69
private noncomputable def m62 : Nat := certificateQuadGeo8R05NegXMask70
private noncomputable def m63 : Nat := certificateQuadGeo8R05NegXMask71
private noncomputable def m64 : Nat := certificateQuadGeo8R05NegXMask72
private noncomputable def m64c0 : Nat := certificateQuadGeo8R05NegXMask73
private noncomputable def m65 : Nat := certificateQuadGeo8R05NegXMask74
private noncomputable def m65c0 : Nat := certificateQuadGeo8R05NegXMask75
private noncomputable def m66 : Nat := certificateQuadGeo8R05NegXMask76
private noncomputable def m67 : Nat := certificateQuadGeo8R05NegXMask77
private noncomputable def m68 : Nat := certificateQuadGeo8R05NegXMask78
private noncomputable def m69 : Nat := certificateQuadGeo8R05NegXMask79
private noncomputable def m70 : Nat := certificateQuadGeo8R05NegXMask80
private noncomputable def m70c0 : Nat := certificateQuadGeo8R05NegXMask81
private noncomputable def m71 : Nat := certificateQuadGeo8R05NegXMask82
private noncomputable def m72 : Nat := certificateQuadGeo8R05NegXMask83
private noncomputable def m73 : Nat := certificateQuadGeo8R05NegXMask84
private noncomputable def m74 : Nat := certificateQuadGeo8R05NegXMask85
private noncomputable def m75 : Nat := certificateQuadGeo8R05NegXMask86
private noncomputable def m75c0 : Nat := certificateQuadGeo8R05NegXMask87
private noncomputable def m76 : Nat := certificateQuadGeo8R05NegXMask88
private noncomputable def m77 : Nat := certificateQuadGeo8R05NegXMask89
private noncomputable def m78 : Nat := certificateQuadGeo8R05NegXMask90
private noncomputable def m79 : Nat := certificateQuadGeo8R05NegXMask91
private noncomputable def m80 : Nat := certificateQuadGeo8R05NegXMask92
private noncomputable def m80c0 : Nat := certificateQuadGeo8R05NegXMask93
private noncomputable def m81 : Nat := certificateQuadGeo8R05NegXMask94
private noncomputable def m82 : Nat := certificateQuadGeo8R05NegXMask95
private noncomputable def m83 : Nat := certificateQuadGeo8R05NegXMask96
private noncomputable def m84 : Nat := certificateQuadGeo8R05NegXMask97

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [103007, 298897, 100617, 315675, 34508, 260642, 150, 78848, 269858, 43588, 42562, 252736, 327,
    161794, 10173, 195232, 239538, 10229, 26912, 293775, 94138, 119, 63109, 27032, 78879, 69703,
    124437, 314909, 129714, 126939, 115418, 27116, 260720, 68249, 94472, 10478, 48881, 129667,
    100674, 235264, 140009, 107815, 310428, 94206, 49266, 44585, 260736, 38875, 10119, 199445,
    103105, 27007, 34662, 68228, 42518, 27291, 193348, 107097, 280764, 280782, 157905, 94591,
    217547, 115500, 148686, 27705, 53641, 249565, 235671, 259177, 250099, 109217, 311035, 27861,
    221963, 28463, 235288, 43800, 286020, 299049, 150433, 272376, 112221, 104472, 335141, 198329,
    79733, 94675, 39062, 11894, 180266, 235418, 115658, 79575, 299147, 11793, 125692, 188148,
    268066, 43834, 53457, 53521, 291497, 279858, 37728, 10883, 303810, 115440, 189115, 115475,
    70659, 29250, 12149, 104759, 105249, 38976, 61658, 95160, 108816, 95294, 211451, 79470,
    168389, 27663, 180220, 195794, 277826, 53547, 300176, 277845, 186588, 199468, 66946, 163345,
    269896, 269914, 104173, 233587, 30701, 112525, 53784, 68538, 272175, 28143, 266577, 196084,
    150966, 205875, 94928, 70126, 1168, 11426, 70584, 158195, 142801, 39882, 35040, 107955,
    300561, 124514, 1359, 28494, 70903, 242859, 261037, 11413, 272425, 266652, 163789, 49663,
    49907, 266625, 68508, 70524, 158126, 53795, 205710, 123249, 53973, 271383, 68464, 35892,
    80422, 70626, 260840, 44016, 12207, 260858, 266594, 53917, 14774, 168500, 185792, 151275,
    229304, 97498, 354738, 320638, 186378, 270014, 97516, 113037, 243635, 311545, 311499, 350417,
    2124, 294462, 209151, 187752, 13992, 82108, 38284, 166322, 196538, 222393, 158081, 79635,
    103540, 268490, 299159, 80996, 200824, 35484, 239774, 268520, 222726, 130389, 242006, 46282,
    222768, 252831, 39931, 252776, 45314, 299349, 28812, 104846, 206393, 2646, 82878, 211819,
    13017, 169692, 71828, 291339, 361552, 292880, 351858, 210989, 167287, 4062, 71929, 82314,
    82327, 95888, 209557, 201200, 316690, 65351, 250306, 223317, 31297, 179535, 51085, 152803,
    35413, 12263, 105324, 13418, 272542, 193928, 97350, 200843, 288069, 170695, 142904, 140073,
    247118, 239624, 272604, 320458, 187066, 81214, 177312, 314986, 81294, 254973, 281503, 360460,
    255640, 180018, 186924, 325272, 152155, 211875, 35653, 40684, 229354, 48980, 48365, 226836,
    254991, 209176, 116441, 164465, 259198, 140359, 360509, 131581, 212459, 164520, 73237, 131651,
    261919, 299529, 15071, 304406, 226892, 116894, 170304, 127326, 309020, 96802, 55796, 312701,
    299545, 97981, 50870, 109009, 181449, 170359, 55843, 73663, 188505, 40350, 107157, 144061,
    72538, 179546, 161611, 30088, 115129, 291610, 140853, 15503, 72631, 73871, 255837, 96935,
    162317, 143493, 67067, 286232, 209657, 132234, 143564, 179591, 287464, 171208, 348543, 15787,
    368903, 152859, 97012, 226959, 147834, 132445, 31727, 346288, 179941, 16018, 209699, 317822,
    123453, 105200, 141008, 367118, 315569, 206171, 261891, 143720, 30577, 5657, 108101, 282714,
    369330, 96145, 148977, 189960, 85592, 12358, 67082, 81107, 375440, 29491, 96262, 271501,
    54257, 35530, 180361, 327249, 359979, 222851, 279304, 40051, 201684, 270767, 96535, 130472,
    29814, 261109, 158664, 96596, 104949, 40145, 109820, 185936, 73295, 167437, 127573, 190340,
    212264, 180898, 290076, 294571, 244318, 130740, 226906, 72374, 163647, 138788, 97838, 226922,
    175920, 218296, 273668, 346269, 127881, 188336, 40903, 65108, 84671, 83485, 212018, 17987,
    40990, 278183, 48651, 272933]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [147487, 31315, 317697, 136863, 83604, 181009, 270415, 368305, 248042, 312203, 390701, 261661,
    110223, 131059, 189877, 51062, 55955, 151901, 250536, 3395, 56013, 221117, 403201, 313027,
    137513, 164679, 178357, 201385, 98221, 212412, 326690, 267716, 105152, 51115, 31707, 346077,
    372498, 40447, 164738, 201405, 111693, 186446, 250734, 153526, 30426, 31831, 97128, 123908,
    162377, 41283, 382979, 212128, 30512, 200668, 35793, 65788, 36853, 72741, 38563, 84279,
    165899, 97228, 98410, 112882, 168963, 178418, 130328, 322490, 189293, 338095, 312891, 159161,
    153130, 290822, 84483, 195851, 127076, 168601, 127449, 268618, 187789, 137157, 181374, 341128,
    212315, 258524, 258474, 48553, 190383, 46199, 189816, 53099, 55837, 236692, 372249, 50804,
    162219, 170840, 367344, 360519, 229535, 252889, 339710, 73752, 72568, 229588, 36568, 198245,
    186022, 212584, 181495, 46570, 181098, 229772, 152733, 131179, 370732, 259077, 36751, 132368,
    110291, 105136, 188375, 144315, 290237, 187526, 97050, 14660, 273601, 200635, 267173, 84116,
    229098, 3599, 208808, 117950, 159587, 196241, 72766, 161637, 84313, 208989, 322949, 409657,
    18929, 391215, 18952, 344379, 213359, 313335, 201876, 86626, 372653, 309418, 376185, 209837,
    274281, 287540, 401056, 409475, 405521, 292614, 415996, 427983, 218859, 171760, 191128,
    191147, 404223, 19389, 348966, 317973, 381355, 6567, 334681, 419949, 191267, 270490, 390192,
    320499, 271716, 47303, 332022, 408513, 360304, 369183, 213732, 367506, 352394, 202429, 133820,
    271791, 344832, 325158, 376366, 148275, 414124, 271085, 219026, 213905, 202654, 118803, 20328,
    427996, 141390, 138136, 408838, 87568, 358164, 191453, 335106, 274725, 420909, 134034, 57809,
    87718, 74690, 270282, 389046, 368957, 263625, 274876, 377355, 403261, 296277, 408873, 166485,
    128023, 303402, 161062, 230982, 75032, 57847, 393071, 394671, 393084, 256707, 176274, 397960,
    405941, 407945, 88250, 183058, 214424, 129549, 159787, 301047, 373764, 58097, 334992, 313649,
    67784, 398867, 258787, 335280, 401327, 75533, 21377, 318307, 306387, 365951, 325720, 259446,
    287095, 335020, 345137, 166534, 234347, 7684, 418102, 359410, 21748, 21768, 183488, 361503,
    165088, 33005, 255243, 275372, 179719, 428012, 367783, 154644, 207394, 428029, 382068, 321716,
    336270, 154671, 372943, 406743, 33099, 258891, 207449, 203012, 325113, 214706, 400485, 173047,
    173062, 293579, 58866, 186140, 271875, 403341, 154834, 59096, 33224, 283682, 371502, 106400,
    296890, 214950, 155029, 316460, 397099, 285583, 203372, 328342, 363214, 22578, 364791, 339066,
    22696, 405354, 173408, 420086, 403435, 406153, 22709, 360767, 399082, 378503, 421968, 227409,
    377982, 120509, 403469, 351274, 297077, 324347, 302820, 120728, 59448, 23033, 378359, 369491,
    297227, 411897, 76535, 240130, 76611, 403512, 215540, 287616, 386533, 345398, 404517, 373024,
    332969, 69150, 76846, 307151, 428034, 334064, 121030, 194954, 174002, 192845, 155764, 360030,
    343283, 413593, 393238, 192916, 421204, 189029, 345505, 314189, 179997, 203638, 9183, 33537,
    184443, 413629, 360126, 23757, 321258, 234510, 195151, 301199, 91076, 178668, 347685, 333112,
    184640, 60254, 121229, 60327, 207733, 211358, 396436, 378380, 307522, 297624, 204186, 289664,
    399930, 162784, 169087, 91481, 402976, 77166, 51793, 403623, 234581, 219572, 297744, 121643,
    68118, 350347, 423589, 370341, 44541, 24537, 156623, 77446, 317334, 156636, 386637, 225656,
    249270, 77596, 424492, 174748, 249324, 363463, 284208, 381276, 216428, 252267, 232654, 299816,
    286564, 265214, 426481, 134432, 381601, 403713, 174868]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [374575, 413331, 384771, 403794, 134580, 265404, 299914, 292038, 317225, 269420, 342773, 314530,
    403870, 373710, 238786, 277150, 403876, 388106, 238862, 403918, 242690, 374100, 377001,
    371816, 157012, 185246, 265598, 359007, 424533, 399445, 343677, 359027, 25504, 25523, 292112,
    204547, 249394, 277247, 426716, 204627, 428061, 378634, 216834, 258124, 260015, 324755,
    216954, 375580, 403928, 403938, 37373, 33972, 25683, 403962, 403969, 141725, 392012, 277425,
    319086, 188093, 92974, 168269, 92989, 407467, 364291, 265872, 397419, 157249, 377494, 141760,
    378700, 265914, 163690, 425959]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, 1, 1) (0, 1,
  1) c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [38, 267832, 26616, 53386, 69631, 34397, 52551, 195205, 87, 66773, 110, 26700, 78769, 26643,
    169, 208155, 106981, 10199, 69370, 196408, 293786, 112120, 124430, 10108, 78946, 42528, 45722,
    100712, 69988, 10390, 64538, 298916, 313, 37595, 100745, 163755, 111810, 269584, 69972, 34454,
    69931, 123065, 150452, 312840, 364358, 235462, 44610, 43696, 37686, 109240, 80123, 247961,
    43660, 316994, 142763, 287445, 285657, 142791, 114818, 196416, 109384, 150506, 69911, 299002,
    286005, 104088, 80038, 361412, 160704, 377310, 632, 27918, 80638, 39660, 197616, 159106,
    48500, 106997, 64486, 519, 142831, 368556, 39519, 142175, 124587, 46241, 95232, 12323, 71090,
    123201, 64889, 129891, 193873, 48926, 66989, 44813, 406946, 956, 357333, 84371, 404017,
    255671, 250375, 17011, 261709, 375461, 70753, 64767, 260917, 35883, 80098, 80503, 128708,
    48593, 28669, 129989, 109995, 28115, 70985, 71079, 53891, 95542, 95567, 44109, 1728, 1749,
    116059, 303673, 36197, 188439, 110054, 400903, 167349, 63748, 36424, 162142, 243839, 292488,
    74426, 223005, 170860, 116954, 166352, 190415, 159368, 190218, 82717, 82734, 27151, 10493,
    147236, 103281, 35021, 108366, 150725, 1538, 112503, 293911, 34889, 95231, 70708, 30732,
    180334, 229067, 79622, 101613, 226544, 115909, 11516, 71023, 1797, 208838, 79795, 112375,
    80939, 2400, 188310, 80692, 229406, 42889, 71172, 123561, 43030, 206374, 114999, 123608,
    151096, 357785, 383290, 151113, 71760, 252861, 66440, 206475, 266970, 371376, 67167, 200187,
    193610, 272773, 96472, 2996, 226822, 4107, 55688, 240969, 35635, 223290, 327305, 14172, 96548,
    317603, 73068, 181281, 301838, 181302, 160929, 72170, 14283, 272984, 71483, 81586, 294507,
    300637, 365492, 168943, 368833, 31181, 143805, 402382, 341117, 44706, 104986, 107414, 110132,
    386708, 73370, 46456, 181391, 73456, 143980, 179503, 73517, 97967, 170339, 40953, 18015,
    164630, 84766, 344115, 84769, 30039, 346777, 181692, 229562, 158759, 130968, 267062, 64214,
    113307, 5528, 4697, 369553, 68745, 30163, 209290, 260315, 267092, 152634, 385188, 140901,
    110254, 161016, 337419, 304901, 255964, 365473, 152019, 409679, 240461, 274187, 274209,
    428069, 201868, 305397, 6128, 344440, 191098, 410690, 218823, 202126, 145479, 274399, 87055,
    19449, 389837, 318103, 74756, 413742, 191590, 87936, 219195, 197297, 311340, 114351, 21225,
    326458, 32875, 326559, 426972, 407883, 361704, 220241, 267486, 367796, 290484, 311406, 428095,
    257340, 370942, 342037, 23152, 353098, 173849, 210266, 240870, 189408, 422345, 340282, 194931,
    9054, 176500, 301173, 336625, 192983, 386449, 66108, 92546, 204488, 416237, 403142, 342936,
    378678, 428111, 92856, 363622, 161169, 380947, 409528, 138982, 135458, 146860]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 3, 3) (0, 1, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [52543, 48129, 48814, 34412, 48122, 108712, 199401, 27163, 220105, 34443, 79173, 94279, 160766,
    34572, 80134, 236340, 157872, 61602, 49367, 161397, 38836, 10086, 94330, 388, 61574, 484,
    43815, 288025, 72640, 109874, 303881, 79397, 298967, 39307, 35406, 72782, 95488, 44679,
    108814, 70506, 150828, 300280, 293900, 39564, 39634, 36037, 1965, 67104, 250254, 321402,
    46824, 160834, 169260, 175823, 86676, 244838, 224411, 352570, 299663, 245311, 363245, 299725,
    8548, 418949]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 7, 7) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [52543, 48129, 48814, 34412, 48122, 108712, 79173, 94279, 26680, 37546, 49367, 161397, 100829,
    61567, 157872, 61602, 104344, 272394, 38836, 10086, 94334, 388, 108814, 150828, 43815, 288025,
    379745, 199475, 136326, 12182, 35404, 95488, 1298, 320588, 11024, 79950, 71028, 39566, 39634,
    61764, 250168, 240490, 272113, 189151, 67104, 250254, 201626, 3976, 221155, 160834, 35357,
    169260, 152236, 362115, 340993, 153278, 137385, 313019, 323084, 142494, 364501, 224411,
    399776, 339728, 21487, 154509, 361266, 367886, 347419, 418949, 369053, 428127, 249697, 146847]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 5, 5) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [43537, 52543, 48814, 34572, 108712, 34443, 220105, 94116, 61602, 49367, 236340, 27756, 26680,
    48467, 10086, 79173, 388, 379745, 189444, 79397, 288025, 261534, 160834, 229822, 303881,
    161495, 35404, 72782, 189310, 95488, 44679, 108814, 79950, 49975, 61764, 136293, 250168,
    123306, 96310, 272730, 304678, 189151, 201626, 81988, 169260, 217796, 379857, 12557, 74364,
    160968, 188454, 44281, 163574, 73603, 140832, 72640, 320127, 86676, 86830, 244838, 209906,
    21487, 88912, 363245, 8548, 367886, 418949, 428134, 51744]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 7, 5) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [93939, 48129, 34412, 160766, 48122, 220105, 34443, 214, 157872, 161397, 80134, 100946, 37546,
    69329, 38836, 94279, 94334, 79190, 199475, 298967, 43815, 67104, 107948, 151724, 39307,
    136326, 101205, 320588, 150828, 293900, 5301, 39564, 39634, 36037, 64956, 221975, 240490,
    211782, 250254, 3976, 186682, 35357, 116712, 201080, 223588, 82280, 235475, 169795, 222196,
    330177, 43147, 300340, 262074, 337614, 15325, 109874, 218402, 56848, 86676, 6220, 244838,
    224411, 352570, 399776, 245311, 370868, 338654, 163298, 369053]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 5, 7) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [26616, 53386, 52543, 48129, 78769, 26643, 26680, 37546, 110, 26700, 150254, 45196, 69370,
    196408, 34770, 70012, 101053, 157779, 107032, 178922, 293786, 112120, 34937, 64679, 124430,
    10108, 100745, 163755, 108738, 38899, 64513, 272, 123085, 94055, 94116, 214, 69972, 34454,
    27098, 45208, 303693, 69775, 34911, 196045, 160747, 100937, 150452, 364358, 35918, 12076,
    53684, 39414, 44610, 43696, 254334, 115532, 43815, 288025, 38836, 10086, 94330, 388, 379745,
    199475, 260816, 68258, 188227, 112257, 11201, 266563, 396009, 27627, 79892, 35286, 107892,
    177930, 125582, 27519, 49453, 272316, 37686, 109240, 142763, 287445, 199506, 10656, 79423,
    64589, 287350, 222490, 79448, 11016, 377870, 80499, 142175, 28365, 310434, 28377, 123199,
    49600, 147419, 193873, 111868, 1745, 94092, 268014, 70893, 294015, 39519, 1405, 129989,
    109995, 70575, 66989, 104621, 311103, 10876, 368878, 70753, 136326, 35021, 112503, 163822,
    101593, 49627, 63692, 115909, 71009, 95567, 61764, 189323, 325013, 27151, 10493, 28055,
    115791, 368556, 80098, 279569, 12323, 123201, 169219, 48926, 101621, 1728, 28429, 178816,
    197616, 2685, 383290, 66440, 247999, 159106, 315714, 273133, 126018, 144112, 218127, 84028,
    104722, 103281, 161495, 35404, 42733, 299109, 30732, 180334, 115767, 5301, 39566, 79795,
    268143, 351075, 331691, 116617, 198337, 116139, 1929, 45441, 38003, 177013, 43030, 179362,
    67346, 2597, 116213, 272730, 67090, 339632, 201080, 290135, 44176, 164096, 13143, 14059, 2996,
    148997, 152190, 164188, 404885, 152236, 280466, 168943, 243825, 222995, 73517, 153278, 73664,
    16897, 105029, 151724, 239873, 229562, 41148, 4697, 260315, 284910, 161016, 212611, 56055,
    36675, 229822, 15930, 273569, 227867, 199975, 267733, 143637, 40505, 16171, 17727, 261492,
    269616, 44604, 35854, 150860, 124926, 12082, 158158, 260908, 250168, 240490, 1964, 36205,
    221120, 280907, 206374, 81254, 81278, 250254, 266988, 169260, 96472, 35588, 103657, 302606,
    175822, 188447, 109540, 240969, 351876, 223290, 327305, 270092, 96548, 181302, 270096, 72152,
    14281, 229110, 272984, 71483, 223339, 405698, 236761, 111879, 247191, 96718, 282574, 362115,
    107414, 386708, 340993, 233760, 255916, 218021, 169275, 292953, 40965, 241296, 188487, 4370,
    115111, 270212, 310483, 180725, 346777, 158759, 149253, 341142, 187204, 48311, 140901, 337419,
    300551, 167233, 56437, 3510, 309205, 36688, 124977, 31687, 83876, 273556, 144361, 17420,
    153517, 240443, 38489, 261868, 36814, 85830, 186720, 109061, 363959, 152035, 131442, 117930,
    294745, 153049, 248250, 208335, 396061, 113903, 365668, 382955, 247881, 309407, 86571, 255079,
    425341, 295621, 395696, 369679, 32174, 222085, 295671, 269017, 19403, 202157, 6527, 133613,
    32230, 428153, 415106, 414106, 98728, 398317, 254067, 383695, 202357, 344810, 389224, 428168,
    365784, 428186, 398810, 148311, 397469, 172047, 228506, 299633, 134048, 428200, 312729,
    188114, 127981, 162413, 283367, 364193, 191590, 219194, 399776, 74899, 323625, 420321, 176888,
    360589, 183029, 402108, 176297, 162579, 292227, 383909, 231591, 172943, 318373, 428208,
    312532, 428228, 348195, 89113, 154879, 173241, 99276, 75966, 183899, 110886, 399035, 332827,
    188910, 215231, 398563, 299750, 324315, 351293, 257340, 342036, 367886, 257391, 405115,
    269244, 241667, 192649, 312103, 286753, 23457, 345577, 425492, 232236, 404990, 382347, 77101,
    359463, 103978, 220726, 365217, 297765, 314391, 77362, 417341, 91655, 219979, 232896, 33916,
    381581, 265671, 265705, 233011, 138430]
private theorem eq7c0 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 1, 1) (0, 1, 1) c7c0
  = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat := [397406,34089]
private theorem eq7c450 : m7c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 1, 1) (0, 1, 1)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 1, 1) (0, 1, 1) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat :=
  [38, 267832, 48814, 34412, 103020, 64510, 169, 208155, 52551, 195205, 79173, 94279, 272225,
    34579, 313, 37595, 78946, 42528, 179239, 11929, 69988, 10390, 49367, 161397, 27756, 100946,
    69911, 286005, 104344, 272394, 46241, 108814, 150828, 129891, 111810, 269584, 48500, 64486,
    189310, 80638, 95122, 68512, 39660, 64956, 201626, 3976, 110054, 63748, 311611, 43177, 66471,
    64767, 1538, 35883, 95488, 48593, 95119, 35984, 150866, 226544, 70985, 53891, 39634, 28717,
    158421, 44109, 40578, 211575, 116059, 12709, 303673, 12368, 147315, 244213, 12497, 13335,
    164509, 368833, 320702, 101959, 95615, 284837, 302366, 131764, 110132, 73370, 316166, 302160,
    140391, 299565, 293273, 170339, 113180, 152447, 61948, 30039, 30109, 267062, 84848, 294842,
    113307, 68745, 222066, 41160, 267092, 41199, 304901, 288238, 224487, 356040, 243033, 334058,
    122320, 378678, 92856, 239134]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 3, 3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [38, 267832, 78941, 10223, 43582, 93980, 109196, 112110, 10027, 284601, 66926, 150268, 100640,
    63074, 27305, 79051, 210899, 233569, 266347, 27065, 69003, 303785, 69329, 94307, 208481,
    48467, 49367, 161397, 27756, 100946, 69911, 286005, 319303, 873, 100759, 303749, 27172,
    147114, 71507, 108814, 70843, 150828, 49641, 1777, 111810, 269584, 69796, 26934, 94974,
    402492, 268246, 95488, 10941, 61743, 80404, 39634, 71712, 107330, 110054, 147315, 63748,
    12497, 66471, 68492, 158369, 95122, 35984, 150866, 68512, 28574, 158421, 129907, 200021,
    200054, 217652, 196583, 103584, 327143, 29538, 199250, 338101, 222060, 170180, 158583, 29007,
    43089, 136589, 35669, 277955, 209606, 397532, 261585, 101959, 117543, 241232, 389397, 131764,
    316166, 211970, 143319, 74453, 293273, 159326, 255923, 54634, 15325, 351942, 113307, 68745,
    115156, 320127, 152840, 244649, 311740, 305579, 312350, 74672, 364181, 423219, 427289, 7164,
    22686, 419799, 370957, 343595, 23310, 45119, 345847, 366841, 428241]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 1, 1) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [38, 48814, 43582, 100640, 284601, 260700, 52551, 34425, 34628, 208155, 109196, 112110, 26807,
    79173, 132, 69329, 42528, 150268, 303749, 34579, 64150, 272225, 38893, 269584, 94218, 100829,
    49367, 266347, 268021, 210899, 150677, 27756, 48467, 247741, 179239, 11940, 64486, 69796,
    26789, 69911, 593, 692, 70843, 136398, 177857, 150419, 27279, 285616, 100759, 68492, 1838,
    300597, 10390, 402492, 79950, 68512, 80404, 95542, 39660, 266687, 217652, 71712, 273487,
    65655, 30450, 64759, 1538, 35883, 158369, 95488, 80638, 95122, 161506, 108814, 35984, 95657,
    226544, 70985, 53891, 28717, 158421, 44101, 1231, 266525, 127491, 222041, 116059, 200021,
    303673, 196583, 111409, 255629, 201626, 107330, 127784, 110054, 147315, 13335, 209606, 151382,
    14304, 320702, 101959, 284837, 302366, 190364, 131764, 110132, 73364, 316166, 140391, 300339,
    65464, 61948, 197648, 267875, 267062, 68745, 162299, 267092, 304901, 115156, 320127, 302684,
    30563, 285457, 56244, 323084, 251200, 202005, 6354, 274399, 118763, 41516, 219054, 87636,
    427289, 352573, 75174, 154150, 356764, 228700, 89536, 8292, 311406, 428095, 8547, 370957,
    176482, 155581, 334058, 384185, 355262, 204358, 122320, 345847, 252529, 398468, 378678,
    409528, 138982, 428241]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [267832, 34412, 93980, 63074, 10027, 64478, 195205, 38935, 169, 78838, 112110, 109196, 61593,
    94279, 68214, 48467, 78946, 66926, 100759, 272225, 148648, 34579, 266463, 111810, 26952,
    61567, 161397, 27065, 103079, 233569, 150555, 100946, 69329, 10847, 94742, 11929, 48500,
    26934, 139835, 286005, 346691, 281590, 49641, 46012, 142739, 161357, 160733, 38818, 303749,
    279596, 28574, 54871, 69988, 94974, 268246, 128708, 80638, 95122, 320588, 200054, 180557,
    107330, 359349, 273469, 201420, 66471, 64759, 70685, 1538, 35883, 68379, 48593, 95119, 150828,
    150866, 68512, 63696, 226544, 70985, 39634, 39660, 44101, 129907, 266543, 116059, 200021,
    169867, 303673, 196583, 335537, 197594, 71712, 3976, 220163, 2863, 170180, 97604, 322498,
    244213, 63748, 12497, 309002, 188449, 284837, 131764, 110132, 73370, 316166, 302160, 16670,
    140391, 293273, 113180, 15325, 351942, 30039, 267062, 113307, 55881, 267092, 152641, 164338,
    288238, 54682, 98255, 211149, 98306, 274209, 251191, 251200, 142494, 6354, 415254, 202473,
    219006, 323244, 355715, 306044, 423219, 352573, 197297, 311340, 356040, 331036, 325172,
    413227, 376724, 428260, 8547, 419799, 406226, 246262, 290558, 174434, 45119, 204488, 403142,
    92856, 107743, 425610, 366841, 239134]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38, 267832, 26616, 52543, 195205, 108712, 52551, 48814, 78769, 26700, 26643, 260700, 26680,
    10108, 124430, 10390, 272, 45196, 34579, 103020, 106981, 150268, 38893, 42528, 112120, 163755,
    63145, 10086, 69370, 268021, 64486, 61602, 38836, 79173, 100745, 45784, 101053, 94116, 317,
    272225, 388, 100829, 69972, 69931, 150452, 189444, 235462, 44610, 247961, 288025, 69911,
    287445, 179239, 78946, 94340, 379745, 94491, 593, 272394, 37686, 107892, 361412, 27756,
    269584, 49367, 27918, 80067, 45722, 103281, 114818, 48467, 268014, 402493, 189310, 129989,
    39660, 217571, 70753, 70893, 294015, 3697, 123245, 266525, 377310, 159106, 27151, 64767,
    368556, 80638, 142175, 80404, 71028, 39566, 300597, 160834, 167349, 348658, 73517, 218021,
    260315, 35021, 35883, 158369, 46241, 108814, 30732, 11024, 158097, 79622, 226544, 66989,
    115909, 281632, 44813, 79795, 44109, 61764, 303673, 72854, 52973, 96310, 117412, 201626,
    71712, 68432, 169260, 109540, 240969, 110054, 270096, 14281, 280466, 74364, 311611, 74426,
    97915, 223005, 180987, 169275, 4243, 65464, 153278, 149223, 61948, 105029, 162299, 190218,
    161016, 375461, 41199, 313019, 304901, 56437, 229822, 28055, 115791, 150725, 35191, 1538,
    39122, 95488, 293911, 161506, 261045, 150860, 310434, 12323, 101072, 35984, 79950, 124926,
    115765, 61735, 169219, 70985, 71009, 71079, 1462, 53891, 95542, 1797, 158421, 208838, 28429,
    331691, 200008, 260213, 116059, 46722, 250168, 81035, 136964, 269994, 12709, 222704, 2484,
    71118, 3905, 259729, 36205, 123306, 49737, 43030, 115001, 66440, 107334, 54155, 371378,
    211835, 220163, 35357, 217796, 2996, 268545, 226822, 351876, 158607, 82367, 14172, 147315,
    96548, 46402, 236450, 152190, 13335, 294507, 223339, 168943, 320702, 143805, 96710, 302325,
    101959, 282574, 284837, 302366, 104986, 110132, 386708, 394215, 340993, 16684, 299565, 97943,
    118056, 170339, 56360, 164630, 40305, 200408, 4370, 16897, 115111, 273133, 340080, 166352,
    310483, 290200, 140832, 346777, 158759, 267875, 267062, 84848, 389175, 149253, 369553, 187204,
    137458, 267092, 152634, 140901, 82717, 56421, 337419, 56022, 18044, 320127, 4880, 274187,
    6056, 344440, 323084, 86830, 410690, 218823, 6354, 145479, 274399, 209906, 381891, 186615,
    162413, 318103, 330847, 291750, 224487, 191590, 219194, 263664, 251616, 164955, 331399, 21487,
    395253, 426191, 183411, 214546, 399035, 22841, 311406, 276001, 428095, 363315, 367886, 347419,
    120758, 418949, 23152, 353098, 176482, 405107, 240870, 334046, 334058, 269260, 195009, 23630,
    365026, 192983, 403851, 324642, 385485, 134761, 33916, 252529, 33932, 398468, 378678, 265705,
    363622, 233011, 25651, 409528, 359655, 138982, 138505, 428241, 382546, 394115]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [34397, 43537, 66773, 34443, 43696, 94260, 167, 64538, 34572, 100712, 115383, 316994, 69631,
    34454, 150292, 198457, 110, 210899, 236340, 129891, 364358, 37595, 115397, 61574, 303881,
    79397, 142831, 124587, 142791, 111810, 106997, 10493, 104088, 53952, 95232, 193873, 956,
    150506, 261534, 304678, 404017, 127784, 188447, 223290, 63748, 162142, 243839, 273487, 35404,
    95119, 71090, 64889, 11831, 109995, 28115, 11516, 49975, 95565, 136293, 80939, 2400, 229406,
    344229, 250234, 357785, 104864, 63366, 13218, 379861, 280799, 116401, 124960, 181302, 130223,
    402382, 44706, 304455, 73456, 97967, 170860, 116954, 18015, 140427, 17011, 113307, 111732,
    334244, 244838, 312350, 427289, 87936, 182963, 220241, 267486, 88936, 179205, 257336, 8548,
    176500, 301173, 336625, 257498, 249937, 249360, 66108, 359210]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 7, 3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [53386, 100640, 37546, 196408, 167, 112110, 69329, 266347, 115383, 64513, 34454, 287350, 198457,
    210899, 34628, 43696, 42755, 11201, 364358, 266563, 45945, 150419, 110, 10493, 94330, 150292,
    199475, 109995, 142763, 37629, 100759, 79397, 79448, 404017, 17011, 62340, 284910, 35404,
    1405, 101593, 49600, 193873, 80446, 311103, 2400, 189323, 200021, 180429, 180541, 344229,
    346713, 13837, 127784, 188447, 13218, 140150, 116766, 181302, 12542, 130223, 362115, 73364,
    384833, 262376, 116954, 244079, 197648, 151790, 273487, 82698, 397872, 300551, 167233, 212611,
    56055, 218127, 113903, 133613, 312350, 427289, 352573, 110672, 402108, 289030, 257340, 155981,
    60036, 249937, 360270, 122320, 345847, 360282]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 5, 1) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [157731, 66773, 100640, 266347, 37546, 78833, 69631, 94260, 167, 64538, 27163, 43696, 115383,
    115397, 34572, 100712, 64513, 10726, 34795, 198418, 150292, 198457, 163900, 236340, 37629,
    42755, 79533, 142831, 129891, 210899, 150419, 205439, 100759, 104088, 71507, 45945, 79397,
    53952, 11201, 97406, 404017, 168546, 116766, 162143, 170860, 62340, 94092, 49897, 290024,
    101593, 112542, 71090, 62097, 136293, 319312, 956, 180429, 1964, 250234, 13837, 104864,
    127784, 177399, 55686, 13218, 379861, 280799, 116401, 124960, 130223, 291357, 209606, 402382,
    83130, 362115, 73364, 304455, 244322, 116954, 244079, 197648, 64214, 151790, 17011, 113307,
    239739, 273487, 397872, 304560, 162341, 111732, 218834, 19509, 312350, 427289, 182963, 289030,
    342075, 370969, 203529, 176500, 301173, 249941, 249360, 345847, 380947, 317455, 360286]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 7, 1) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [53386, 48129, 34397, 66773, 69631, 196408, 169, 293786, 34454, 43696, 37595, 69988, 142763,
    364358, 270385, 286005, 142831, 129891, 43815, 11201, 142791, 110, 100712, 10493, 64513,
    94330, 199475, 39519, 124587, 95232, 123201, 193873, 63748, 243825, 170860, 17011, 111810,
    136326, 35404, 377870, 95119, 101593, 49600, 71090, 180334, 64889, 109995, 28115, 49975,
    95567, 311103, 80939, 2400, 189323, 229406, 250234, 357785, 383290, 151113, 206475, 404017,
    221155, 268173, 255671, 188447, 223290, 181281, 301838, 181302, 362115, 73370, 30039, 250375,
    30109, 64214, 113307, 284910, 200550, 167233, 240461, 19403, 364193, 224411, 413742, 374951,
    220241, 257340, 422345, 9054, 249697, 66108, 360270, 92856, 161169, 380947]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 5, 3) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [38, 267832, 53386, 48129, 52551, 48122, 195205, 34412, 26643, 110, 78769, 64478, 37546, 124430,
    10108, 69988, 108738, 150254, 272225, 64510, 66926, 10199, 266463, 78946, 293786, 100745,
    94843, 38836, 196408, 48500, 103079, 157872, 10086, 94279, 163755, 49258, 157779, 214, 37599,
    34579, 94334, 61567, 34454, 123065, 364358, 79190, 312840, 43696, 43815, 80123, 286005,
    142763, 11929, 42528, 107830, 199475, 70181, 104344, 346691, 109240, 80038, 177930, 100946,
    111810, 632, 161397, 270385, 100712, 79795, 196416, 69329, 94092, 94975, 80638, 109995, 64956,
    46049, 28191, 104621, 95567, 311103, 260883, 266543, 160704, 197616, 10493, 12182, 35404,
    268246, 193873, 48926, 39660, 44109, 67104, 54871, 400903, 217680, 168943, 247191, 4697,
    103281, 142831, 136326, 64767, 1538, 112503, 39519, 39122, 1298, 124595, 70708, 150828,
    180334, 129891, 70985, 71023, 129907, 116059, 250254, 293602, 3976, 107330, 13078, 223588,
    81375, 200260, 240971, 270082, 63748, 72150, 14283, 268581, 152236, 236761, 309002, 167409,
    243839, 84505, 176105, 292488, 43177, 337614, 73664, 115111, 151724, 137385, 30039, 250375,
    30109, 159368, 229562, 55881, 288238, 56055, 66471, 147236, 35011, 260917, 115791, 35883,
    260948, 128708, 48593, 293911, 10933, 279569, 320588, 150860, 299111, 49600, 125762, 150866,
    123201, 124926, 11831, 63696, 226544, 281632, 101621, 39634, 1797, 28429, 112375, 158949,
    321270, 211575, 250130, 217750, 3800, 288089, 240490, 170128, 308903, 1929, 303673, 39690,
    250195, 71172, 43030, 211782, 111409, 189151, 177337, 28873, 71716, 383290, 71760, 272773,
    381627, 236579, 188447, 2996, 272796, 211859, 82280, 244213, 164188, 124960, 255312, 181302,
    12497, 123661, 136509, 229110, 81586, 273005, 16474, 365492, 368833, 302325, 143210, 95615,
    362115, 244046, 107414, 228277, 73370, 302160, 46456, 233760, 140391, 179503, 255908, 293273,
    97945, 73517, 113180, 292953, 40953, 15325, 36542, 407634, 190415, 377575, 346777, 250676,
    158759, 130968, 267062, 255936, 341142, 30163, 48311, 222066, 38437, 267092, 140901, 152641,
    170506, 218402, 337419, 82734, 167233, 56437, 212611, 218127, 190242, 36688, 261754, 56848,
    274209, 428069, 305397, 6128, 6220, 251200, 191098, 142494, 19449, 57114, 306044, 127981,
    74756, 364501, 415400, 224411, 413742, 224509, 399776, 197297, 311340, 274963, 214379, 176297,
    67820, 21225, 321776, 251981, 269214, 290484, 337548, 356040, 317385, 120389, 285154, 245870,
    257340, 243033, 342036, 120781, 120792, 173849, 428285, 412873, 241667, 428288, 369053,
    386887, 378525, 381121, 420171, 91791, 349904, 225769, 375933, 156999, 375180, 45119, 204488,
    160361, 403142, 342936, 381581, 265671, 111165, 92856, 138430, 107743, 277378, 425610]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [69631, 93939, 87, 220105, 44610, 79158, 208149, 298916, 160766, 45722, 10277, 43660, 34397,
    69972, 123094, 663, 26700, 80134, 233569, 46241, 150452, 313, 52615, 484, 298967, 39307,
    64889, 44813, 285657, 269584, 27151, 519, 299002, 142175, 71090, 79538, 406946, 109384, 36205,
    197594, 84371, 116712, 107948, 110054, 272984, 223005, 170860, 273469, 70753, 108366, 101205,
    28669, 124587, 261045, 129989, 95232, 39564, 28717, 221975, 2400, 229406, 42889, 2740, 200187,
    187426, 375672, 223607, 40109, 96548, 46402, 38355, 53021, 169799, 54944, 233845, 36424,
    300637, 31181, 162142, 44706, 102025, 73456, 143980, 68745, 261709, 311740, 86676, 352310,
    323066, 191590, 352570, 191643, 309844, 88527, 326458, 32875, 326559, 215361, 370942, 419799,
    189408, 76826, 194931, 276962, 333348, 135458]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 3, 7) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [26616, 63074, 26680, 69370, 208149, 109196, 48467, 27065, 10277, 69972, 38899, 663, 79448,
    233569, 78838, 44610, 94433, 150452, 11201, 208795, 266563, 161357, 26700, 27151, 123094, 388,
    379745, 129989, 287445, 300223, 303749, 287350, 298967, 84371, 17030, 41148, 261709, 70893,
    267660, 142175, 310434, 49627, 70575, 39566, 378831, 140223, 229406, 325013, 196583, 36205,
    197594, 312191, 158555, 223607, 40109, 96548, 248940, 130492, 261300, 54944, 217725, 36424,
    143818, 16531, 110138, 340993, 16897, 105029, 273133, 310483, 180725, 46482, 73784, 273469,
    50220, 164338, 113903, 311740, 133613, 191590, 88527, 256890, 374927, 188910, 283780, 314034,
    8547, 419799, 49060, 366841, 239134, 335072]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 1, 5) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [26616, 52543, 69631, 87, 34397, 69370, 208155, 112120, 69972, 44610, 313, 10390, 287445,
    150452, 80067, 69911, 46241, 44813, 288025, 266563, 285657, 26700, 45722, 27151, 38899, 388,
    379745, 142175, 12323, 71090, 64889, 66989, 110054, 162142, 223005, 261709, 269584, 70753,
    70893, 101205, 28669, 124587, 129989, 95232, 310434, 30732, 49627, 39566, 28717, 61764,
    111868, 2400, 229406, 325013, 42889, 357333, 36205, 272113, 209071, 84371, 151113, 66440,
    206475, 200187, 375672, 96548, 317603, 73068, 272984, 110132, 340993, 310483, 41148, 170948,
    68745, 385188, 375461, 41199, 304901, 247881, 87055, 191590, 426972, 407883, 418949, 23152,
    257391, 194931, 51717, 416237, 378678, 428111, 146847, 135458, 335072]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 3, 5) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [100625, 87, 63074, 27065, 26680, 34627, 34397, 79158, 208149, 298916, 199401, 44610, 52615,
    10277, 160766, 45722, 38899, 266404, 27241, 129136, 123094, 663, 300366, 80134, 300223, 94433,
    104275, 46241, 44813, 233569, 161357, 349, 299002, 303749, 1777, 208795, 298967, 79538,
    266563, 211596, 84371, 130492, 206544, 162142, 170861, 17030, 268014, 95232, 293027, 49627,
    61788, 48906, 54043, 221975, 406946, 53712, 378831, 310877, 197594, 312191, 187426, 375672,
    175822, 170180, 167327, 40109, 46402, 38355, 53021, 169799, 54944, 72164, 217725, 36424,
    236768, 102025, 110138, 340993, 65128, 143980, 248967, 253922, 46482, 243177, 273469, 68745,
    385188, 261709, 50220, 164338, 331815, 311740, 352310, 133424, 392215, 162437, 88527, 326458,
    32875, 267451, 283780, 215361, 419799, 276962, 49060, 160373, 416237, 366841]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 1, 7) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [69620, 100640, 63074, 34390, 26616, 53386, 110, 93956, 26700, 43582, 69654, 93980, 94307,
    260660, 233542, 208481, 68989, 161802, 157823, 26920, 266347, 160733, 27279, 27065, 108738,
    34663, 37629, 300223, 272, 68229, 199367, 107785, 26877, 199411, 27305, 38890, 27116, 266456,
    79051, 10478, 94330, 49266, 388, 260736, 331053, 100975, 45917, 79219, 104428, 1595, 125706,
    12323, 101072, 125762, 123201, 39144, 280393, 267678, 180205, 249565, 61694, 69003, 303785,
    357740, 79327, 28463, 70102, 312132, 53641, 221963, 79391, 37820, 100861, 39500, 28039,
    147209, 243515, 129789, 125213, 129877, 963, 42963, 49347, 94974, 402492, 279277, 54059,
    70843, 49641, 198633, 319303, 103215, 112221, 266671, 873, 150653, 11807, 163085, 28063,
    261037, 53879, 28365, 123199, 210949, 101629, 49663, 222511, 176941, 158377, 261051, 11833,
    129915, 112196, 217561, 208704, 11716, 217643, 94866, 11454, 53820, 35869, 112525, 72799,
    28143, 294025, 112331, 317045, 903, 39515, 39123, 66985, 281633, 150433, 94675, 104232,
    279841, 180310, 229295, 35854, 368556, 377870, 97338, 169592, 48926, 111868, 260908, 11119,
    11293, 268212, 71507, 291512, 11498, 1777, 161366, 258403, 185729, 112277, 266487, 123182,
    185756, 327143, 45462, 13632, 67090, 285680, 72927, 343373, 187682, 339632, 338101, 340884,
    38306, 13429, 330343, 288075, 170697, 12743, 3861, 35325, 357358, 294420, 300374, 217940,
    330281, 81940, 71712, 107330, 30886, 95803, 36310, 72980, 268319, 255724, 294486, 217751,
    45434, 2440, 136965, 259701, 206317, 116186, 346533, 29546, 67346, 81245, 112685, 97516,
    54341, 116285, 243999, 255703, 2799, 294462, 2927, 35615, 164096, 4039, 222052, 67016, 116727,
    169781, 348615, 343706, 243926, 51024, 344146, 369572, 83800, 319530, 178357, 305042, 178166,
    36761, 31707, 294670, 144457, 73975, 29232, 72741, 355351, 98388, 140588, 165899, 128984,
    308917, 105314, 42979, 140201, 247104, 54231, 286929, 69419, 198217, 402515, 185851, 112433,
    55686, 240969, 40742, 73070, 242303, 17808, 301836, 116770, 208285, 44852, 72164, 14281,
    84445, 152281, 302331, 143818, 159204, 159223, 131777, 143262, 340925, 113145, 293678, 147708,
    4127, 170011, 16643, 105004, 198694, 3109, 340667, 97945, 262376, 317779, 41037, 185989,
    31297, 239893, 30030, 105597, 159368, 400133, 55165, 41095, 72631, 105667, 4661, 48929,
    144103, 229743, 67541, 143493, 143511, 190218, 252899, 140940, 83767, 144231, 15695, 152803,
    362013, 199928, 271590, 140946, 304614, 309234, 97050, 186446, 97088, 317737, 158834, 113516,
    84116, 110343, 30512, 109608, 131456, 270856, 348758, 340531, 242836, 82822, 357333, 310188,
    223574, 29668, 101390, 255671, 136471, 150071, 139099, 55705, 54965, 304085, 72210, 143159,
    397532, 131618, 153114, 109783, 317834, 217823, 261585, 170242, 247191, 40812, 73311, 117543,
    15071, 131696, 262345, 117640, 304729, 84577, 117671, 107435, 147721, 180947, 15194, 84635,
    312701, 112786, 74453, 3165, 139456, 218021, 126206, 102164, 255416, 73541, 294585, 159326,
    255923, 40992, 243917, 65152, 29994, 374438, 188487, 270212, 31290, 253922, 273152, 310503,
    117819, 143400, 139498, 31446, 17049, 55892, 378152, 279927, 131109, 136874, 83701, 304560,
    69058, 162024, 3510, 348696, 110260, 309205, 200651, 278232, 252949, 149352, 205819, 327286,
    55493, 45595, 51190, 72677, 312876, 325684, 81750, 143054, 176854, 82292, 269666, 269680,
    268633, 96827, 144024, 4370, 194254, 83692, 50250, 36688, 137572, 153560, 421516, 171266,
    262416, 287013]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [126459, 310521, 409631, 293308, 144745, 417810, 392706, 230183, 428316, 182028, 191021, 86418,
    310599, 222309, 428332, 191054, 248082, 293323, 18929, 244649, 256240, 282972, 428342, 230442,
    310621, 86630, 372643, 145357, 295621, 404190, 420636, 295671, 426063, 171764, 404209, 182356,
    310687, 57124, 305506, 288718, 191267, 305579, 138027, 428355, 369161, 263149, 150204, 227056,
    305689, 141327, 223974, 19916, 148246, 254091, 325158, 254098, 312383, 374217, 311757, 20328,
    230780, 332148, 220606, 332189, 404276, 309650, 305941, 382766, 6839, 263503, 399769, 374305,
    118950, 318058, 118979, 44421, 274892, 224387, 114272, 364210, 74893, 404301, 379087, 408899,
    318160, 389485, 358253, 176888, 384570, 119176, 224640, 316329, 416479, 224698, 407146,
    325976, 327926, 338519, 20975, 335000, 412856, 75302, 75399, 191935, 269155, 75435, 172644,
    58379, 254199, 210100, 385599, 306458, 428375, 363003, 327977, 330065, 202828, 58563, 414808,
    382060, 58663, 281186, 289156, 224860, 319756, 89054, 177136, 183591, 172974, 428228, 320439,
    203036, 99135, 173047, 345314, 423734, 210197, 320957, 196972, 41821, 386301, 197003, 126729,
    275597, 154865, 264140, 259891, 356130, 214855, 260139, 371211, 22302, 349327, 299667, 211281,
    306745, 426825, 192432, 411518, 361938, 426467, 8151, 192477, 194861, 235168, 383160, 89635,
    120247, 227381, 351258, 155176, 231933, 283844, 404504, 321003, 314066, 411090, 184058,
    299750, 184072, 379215, 225311, 66707, 367857, 47549, 343580, 401507, 276034, 163517, 347454,
    303433, 393421, 342152, 45012, 404542, 423781, 281824, 419002, 370033, 339859, 278590, 370053,
    307176, 219465, 241755, 155837, 348009, 203573, 168086, 375562, 207638, 403557, 234502,
    393585, 168809, 9469, 271921, 403576, 264818, 91066, 276543, 33601, 396565, 184661, 396239,
    340464, 425313, 246332, 320530, 91259, 60391, 178735, 321573, 208605, 324461, 207801, 232409,
    91372, 77101, 264958, 358865, 336752, 395455, 174505, 264987, 276687, 316543, 310062, 60623,
    366432, 234581, 184916, 216199, 121629, 404606, 316085, 68140, 220726, 392437, 257714, 385010,
    187034, 307868, 210494, 326407, 345820, 210498, 400058, 315492, 253871, 277223, 345847,
    291197, 298270, 298272, 66163, 366841, 175257, 351545, 366914, 100316, 350113, 61156, 320026,
    271954, 404786, 62961, 93256, 426899, 395667, 146868, 122583, 247650, 142651, 353639, 407820,
    290785, 277638, 334213, 303605, 279133, 210610, 217268, 93505, 390181, 93572, 350227, 406436,
    387078, 422518, 324913, 128435, 356678, 379395, 394199, 359541, 277732, 302903, 249471,
    122864, 136025, 404862, 314816, 373465, 391169, 373478, 61541, 208076, 185722, 78701, 271308,
    229011]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [38, 267832, 52543, 48129, 78769, 26643, 26680, 37546, 10374, 48516, 94138, 27032, 150254,
    45196, 108347, 10041, 94092, 268014, 124430, 10108, 69796, 26934, 69329, 48467, 100757,
    303749, 150, 43588, 100674, 235264, 44610, 43696, 126939, 68249, 157913, 94583, 27151, 10493,
    287350, 79448, 11201, 266563, 179928, 308854, 101593, 49627, 66926, 69370, 150268, 196408,
    44699, 272357, 108830, 95280, 1291, 279596, 1838, 40553, 142763, 287445, 252756, 248838,
    168389, 53547, 95122, 68512, 68492, 35040, 124514, 28574, 13513, 3819, 103281, 35021, 71009,
    79795, 189323, 29374, 200054, 217652, 112956, 325013, 28494, 70685, 269616, 115791, 42733,
    108756, 266652, 1231, 12082, 268143, 28429, 64390, 321270, 2351, 69401, 189960, 12358, 2484,
    201581, 201595, 46175, 3997, 46443, 108998, 195851, 167140, 50696, 107414, 386708, 279386,
    372249, 46934, 3177, 66564, 14470, 357809, 105609, 130958, 304819, 288325, 41118, 194231,
    218364, 17115, 411333, 273212, 144177, 166395, 30243, 351092, 70893, 161495, 49883, 161408,
    80098, 150860, 124926, 1657, 63298, 5301, 311103, 1728, 2335, 54094, 109670, 199820, 197464,
    272717, 188417, 43030, 189293, 55604, 71760, 311545, 68653, 13902, 208884, 101772, 371378,
    311499, 38031, 338081, 2996, 81395, 209542, 282117, 152155, 277903, 229352, 209178, 116429,
    116441, 287380, 242423, 152236, 304719, 15041, 127449, 84522, 211946, 14421, 239859, 362115,
    244046, 124725, 107447, 340993, 16684, 280129, 153239, 73480, 53099, 3096, 279651, 304797,
    153278, 15266, 16895, 281045, 285750, 140434, 72538, 31325, 31354, 15460, 3255, 4652, 244101,
    301966, 294631, 309142, 364405, 309160, 403215, 301997, 287464, 85088, 159520, 3524, 30295,
    288372, 321471, 190669, 197757, 295223, 196719, 391195, 327446, 282800, 351120, 144775,
    394453, 325826, 352152, 129390, 123989, 409633, 295353, 368595, 18671, 18737, 282938, 5971,
    271013, 247881, 133410, 305422, 262834, 325887, 351165, 309488, 145420, 19344, 19403, 202199,
    274433, 274789, 167692, 43382, 423219, 274930, 368464, 75094, 364568, 7180, 231130, 202758,
    108601, 162563, 67963, 172744, 289131, 406034, 120326, 410296, 339102, 363300, 379586, 8508,
    370957, 238360, 276107, 393202, 417568, 238425, 286457, 76890, 270529, 59876, 59963, 52143,
    48781, 375933, 410633, 249394, 345876, 366706, 345948, 392012, 366874, 160487, 61139, 394115,
    428385]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -1, -1) (0, 1, 1)
  c23 = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [220086, 42612, 327, 10229, 42755, 94433, 119, 63109, 68214, 132, 27172, 147112, 161252, 78998,
    69972, 34454, 115418, 94472, 27500, 94914, 259177, 311035, 53521, 115475, 38836, 10086,
    311021, 242111, 211451, 79470, 300176, 277845, 12182, 71028, 199614, 45932, 78848, 269858,
    107032, 178922, 53457, 10883, 158195, 142801, 310428, 94206, 379745, 199475, 70753, 70659,
    49911, 123253, 105249, 95567, 54830, 292444, 212459, 181449, 66471, 12207, 35918, 290024,
    299109, 35984, 150866, 48906, 115767, 158421, 12076, 53917, 266687, 378831, 180429, 180557,
    299349, 253633, 221143, 3954, 2752, 279603, 72949, 167287, 136741, 96535, 29814, 96548,
    152190, 164188, 101879, 261109, 181302, 96596, 272905, 111879, 40965, 73707, 36542, 137334,
    252889, 206028, 41148, 284910, 169294, 131156, 131179, 18044, 305082, 190828, 392258, 98692,
    313308, 410822, 182243, 309418, 191128, 242525, 417780, 19470, 368957, 311358, 176297, 399035,
    311388, 76611, 168236, 405602]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -1, -1) (0, 1, 1)
  c24 = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [49209, 266319, 37505, 78931, 10209, 78953, 42539, 34369, 78787, 92, 66782, 291318, 259572,
    161252, 78998, 205389, 161231, 27129, 100811, 150802, 28284, 54830, 271510, 55668, 292444,
    78848, 269858, 240980, 12149, 28086, 196109, 12015, 151030, 104759, 28692, 71118, 103606,
    292393, 249739, 359704, 272796, 131609, 217829, 304406, 55796, 159291, 137275, 53114, 212551,
    130966, 15506, 113376, 152628, 15656, 138821, 129004, 183402, 360244, 259474, 161718, 174072]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -3, -3) (0, 1, 1)
  c25 = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [157735, 220086, 92, 66782, 161231, 327, 42755, 78931, 42539, 78953, 161252, 107032, 132,
    243483, 285435, 205389, 205456, 259572, 27129, 115418, 10086, 63178, 94914, 302465, 150419,
    111548, 178922, 147112, 43739, 103256, 260757, 277845, 28210, 71028, 300267, 379745, 300176,
    3706, 95373, 78848, 269858, 38836, 211451, 53457, 49911, 35956, 35984, 158421, 38161, 180429,
    233606, 54830, 271510, 151460, 44875, 261945, 412965, 105625, 4685, 170092, 132219, 15656,
    45856, 150802, 12149, 290024, 68508, 300287, 151030, 28692, 205854, 266687, 198648, 71118,
    253633, 2752, 40051, 359706, 30943, 167287, 66482, 229338, 201158, 158583, 105328, 167326,
    136741, 29814, 280798, 80828, 96596, 125828, 280815, 55796, 300486, 159291, 152481, 294596,
    137275, 390694, 170942, 41148, 194261, 113376, 132111, 110212, 65624, 18044, 392200, 144975,
    247287, 118518, 182243, 19462, 129004, 368957, 176297, 399035, 311388, 337837, 174072, 377839]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -1, -3) (0, 1, 1)
  c26 = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [100629, 42612, 66782, 92, 205389, 10229, 94433, 78953, 10209, 42539, 78998, 178922, 68214,
    280297, 94233, 161231, 139922, 291318, 100811, 94472, 38836, 157800, 27500, 303119, 161357,
    107032, 125518, 27172, 43739, 268038, 260757, 211451, 12182, 1808, 187493, 199475, 79470,
    196143, 260888, 78848, 269858, 10086, 10883, 277845, 66471, 150866, 123253, 112310, 124548,
    354387, 378831, 340038, 55668, 292444, 130663, 40919, 259273, 53114, 125982, 105625, 334863,
    132219, 34734, 240980, 80620, 28086, 70509, 48906, 205710, 104759, 28284, 302506, 180557,
    292301, 299349, 54257, 103604, 3954, 279603, 272796, 201158, 29814, 152162, 53020, 101879,
    96596, 80850, 35669, 291356, 130244, 130512, 125828, 131609, 217829, 15030, 294755, 140372,
    304406, 166045, 36542, 125962, 4621, 390694, 15506, 244343, 110212, 30156, 284910, 389769,
    212792, 287265, 144934, 313300, 242525, 332339, 311358, 176297, 183402, 399035, 76611, 259474,
    368241]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -3, -1) (0, 1, 1)
  c27 = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [49209, 9967, 160685, 266319, 37505, 92, 66782, 34369, 78785, 108347, 10041, 311014, 242100,
    78848, 269856, 66926, 150268, 272007, 26745, 78879, 314909, 79127, 777, 34605, 69859, 205389,
    161231, 123085, 94051, 49285, 34695, 208137, 161275, 179928, 308852, 128479, 69725, 34556,
    10402, 160757, 34567, 69796, 26932, 198490, 150308, 150802, 12149, 104759, 28284, 291318,
    259572, 193321, 35175, 186663, 293813, 70262, 27445, 290008, 108791, 100757, 303749, 27943,
    38117, 70328, 179071, 287370, 268049, 94944, 661, 312146, 198459, 96343, 13941, 37735, 303813,
    293936, 35884, 35918, 3706, 136942, 1405, 163799, 95253, 70575, 70990, 123228, 70850, 12076,
    260888, 111367, 271510, 12838, 55668, 290868, 167301, 28086, 196109, 70509, 12015, 300287,
    28692, 252756, 248838, 280891, 43015, 303921, 218208, 261170, 280937, 82981, 163939, 38476,
    227976, 137670, 163650, 28494, 240980, 233640, 125643, 35956, 195358, 11708, 112310, 151030,
    158293, 266652, 1322, 150574, 112060, 54830, 71538, 43030, 198197, 50055, 292444, 2996,
    236592, 109559, 272197, 142235, 331070, 244012, 291593, 56293, 271415, 304406, 14421, 55796,
    153239, 15380, 105625, 132182, 132219, 222686, 177447, 152882, 171058, 262215, 331408, 206111,
    267185, 209726, 170585, 107552, 62028, 152089, 350912, 70685, 1231, 261323, 185897, 189293,
    103606, 163914, 67382, 161876, 127544, 338095, 359704, 71899, 195305, 73023, 152155, 243782,
    208264, 317603, 142250, 181281, 242308, 266781, 116441, 143760, 84416, 96678, 44875, 168613,
    84516, 211946, 73480, 226677, 3094, 190132, 236850, 259273, 311170, 84766, 212551, 281045,
    255338, 285750, 31315, 343865, 125962, 16953, 304819, 132039, 15460, 63391, 130966, 267069,
    130986, 371585, 167172, 98070, 40360, 220419, 267103, 152628, 15605, 309142, 47005, 144177,
    65624, 295067, 220187, 403201, 255964, 309176, 3524, 138821, 30295, 109924, 153450, 147825,
    293533, 351022, 303222, 83966, 51139, 123848, 212433, 226964, 85370, 206784, 250742, 30371,
    322806, 206115, 109961, 65729, 147558, 67316, 3582, 69431, 5007, 85432, 194321, 250568, 85453,
    143663, 388285, 140566, 302584, 294400, 287251, 153024, 143715, 262282, 354836, 357595,
    129004, 327854, 195934, 332330, 372804, 358280, 75087, 311358, 326384, 420710, 154487, 283576,
    379128, 224810, 360658, 428208, 348102, 428405, 75739, 7942, 306735, 33307, 219313, 397082,
    203372, 8292, 311388, 184045, 332890, 428426, 358612, 155536, 353072, 337941, 259474, 289430,
    370074, 155957, 328894, 384056, 246260, 60254, 121347, 60344, 60441, 234553, 345652, 307645,
    412359, 77362, 166740, 307832, 69584, 298519, 217110, 233236, 122555, 142628, 252660, 389722,
    377256, 234966, 175606, 298853, 205300, 243464, 300073]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -3, -3) (0, 1, 1)
  c28 = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [38, 267832, 78769, 26643, 78953, 42539, 69329, 48467, 126937, 68251, 10374, 48516, 100674,
    235264, 168389, 53547, 279596, 1838, 27129, 100811, 71760, 371378, 68492, 28574, 131609,
    108998, 270115, 123706, 127449, 53099, 159291, 73585, 84744, 66564, 3251, 267085, 28655,
    364401, 423219, 367616, 358424, 406034, 120418, 370957, 417568, 156134]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -5, -5) (0, 1, 1)
  c29 = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [111287, 114809, 78953, 42539, 208671, 52577, 100992, 63202, 37632, 69826, 111558, 79060, 27129,
    100811, 199380, 43626, 93999, 42845, 180222, 66944, 158001, 53985, 27523, 176003, 248813,
    139887, 140002, 107820, 128762, 96292, 43064, 40086, 79181, 94287, 150797, 101544, 199246,
    35984, 150866, 95265, 74284, 3722, 11966, 94908, 243700, 116374, 288131, 291617, 208959,
    302545, 153007, 282477, 125522, 69754, 199192, 46032, 272294, 103172, 104826, 292301, 30943,
    54472, 107398, 125892, 125995, 3251, 309111, 40373, 364401, 63449, 132430, 109040, 171097,
    142442, 136910, 158852, 97164, 131385, 346830, 159580, 21279, 67952, 336185, 224884, 389624,
    163531, 286450, 219521, 24090, 397670, 405303, 226281, 61483, 157589]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -7, -7) (0, 1, 1)
  c30 = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [111287, 52543, 157735, 243483, 78931, 111548, 78953, 178922, 217596, 69826, 100992, 189557,
    37632, 199468, 43064, 93999, 161252, 126937, 115440, 248813, 371378, 115363, 27129, 235264,
    147112, 103172, 74280, 117392, 199380, 107116, 150799, 101544, 40553, 11966, 236353, 158444,
    243700, 201120, 30943, 4972, 153007, 125522, 70200, 158001, 1762, 1529, 94908, 54472, 286872,
    103723, 72427, 53099, 159291, 311154, 73585, 73707, 66560, 126012, 267085, 261661, 364401,
    63449, 288131, 171097, 142442, 256002, 159580, 206859, 283472, 289285, 370957, 163531, 286450,
    121098, 381257, 333084, 207759, 24090, 400211, 387556, 226281]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -5, -7) (0, 1, 1)
  c31 = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [114809, 48129, 100629, 280297, 10209, 125518, 42539, 107032, 165982, 37632, 254343, 63202,
    69826, 195794, 128762, 42845, 78998, 68251, 279858, 139887, 71760, 248193, 100674, 100811,
    27174, 272294, 199242, 303138, 43626, 11486, 1291, 95265, 3722, 409795, 94908, 158434, 292301,
    116374, 201134, 291617, 256002, 46032, 10810, 44064, 49931, 176003, 11966, 104826, 360297,
    109754, 131609, 311136, 272905, 108994, 270115, 127449, 14441, 125995, 3251, 131059, 28655,
    131134, 109941, 132430, 158852, 4972, 131385, 282477, 423219, 283381, 191951, 167842, 355976,
    67952, 336185, 389624, 259313, 75766, 75853, 289490, 61483]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -7, -5) (0, 1, 1)
  c32 = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [49211, 38, 52543, 37505, 26643, 78769, 66782, 92, 78785, 34369, 157735, 243483, 78953, 108347,
    169419, 150268, 78931, 269856, 777, 69370, 48516, 69329, 161252, 49285, 126937, 34695, 111548,
    94051, 178922, 303749, 78848, 27129, 205389, 161231, 314909, 161275, 742, 259572, 69796,
    93999, 79448, 94758, 34567, 308852, 115440, 70328, 150419, 193321, 26932, 42673, 199468,
    107116, 293813, 300267, 252756, 70398, 100757, 147112, 53547, 198459, 70200, 268049, 69725,
    179928, 68492, 112060, 37735, 298966, 312146, 63184, 150802, 35984, 70990, 40553, 54830,
    163939, 129363, 278250, 163650, 84257, 235264, 94944, 28494, 260917, 49883, 3706, 28084,
    136942, 95122, 35956, 1529, 196109, 147419, 151030, 28692, 1231, 53917, 64390, 104812, 158444,
    271510, 81262, 96310, 180361, 292393, 50032, 2752, 38031, 293259, 359704, 280937, 30943,
    81395, 272796, 194110, 167301, 331070, 116441, 250335, 304719, 44875, 190132, 367358, 267085,
    4685, 41118, 194231, 209256, 364405, 273622, 311682, 152089, 115756, 12149, 1405, 195358,
    300287, 63298, 28574, 5301, 205854, 189283, 55604, 255896, 371378, 338081, 201120, 351053,
    167326, 104941, 142235, 280798, 116766, 244012, 82474, 271415, 82493, 125828, 140295, 108994,
    14376, 168615, 228353, 124725, 123734, 241071, 278159, 50746, 53099, 180979, 46934, 159291,
    105514, 73585, 137275, 259273, 73707, 66564, 262088, 84766, 16895, 212551, 31315, 343865,
    105625, 63391, 3255, 206028, 267069, 188517, 18023, 113376, 3301, 132111, 40360, 152628,
    15605, 309142, 200570, 65624, 295067, 132219, 403215, 15656, 3524, 30295, 132705, 67316,
    248030, 5007, 126384, 144548, 367104, 153024, 3659, 199991, 138890, 357595, 129004, 274816,
    162563, 283576, 7852, 367022, 264232, 188865, 377651, 159937, 75868, 183861, 8292, 128137,
    339102, 89935, 363300, 379596, 76385, 382188, 337837, 370957, 418488, 161718, 59876, 168110,
    59961, 174125, 333084, 384056, 177831, 412359, 384236, 166740, 307832, 9882, 353525, 33823,
    375933, 345876, 308314, 298790, 277695, 235624, 271292, 298853, 353822]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -1, -3) (0, 1, 1)
  c33 = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [269584, 150, 26680, 42755, 37546, 43588, 48800, 48467, 302465, 10493, 10374, 61675, 66946,
    115418, 68249, 287350, 94510, 1838, 70226, 300176, 79545, 78879, 107032, 150292, 43696, 10564,
    68508, 49627, 71028, 53741, 42595, 66926, 168389, 157913, 103281, 272357, 108830, 360412,
    54155, 67420, 242423, 311678, 350914, 10677, 294015, 70701, 108756, 161408, 101544, 158212,
    28210, 49911, 101593, 68512, 70626, 1728, 46175, 68653, 208886, 164037, 211855, 158583,
    105328, 286872, 29814, 280815, 127449, 107447, 279651, 170942, 186022, 138820, 18119, 40505,
    143663, 248250, 176297, 202758, 406034, 401497, 322134, 9722, 225618, 333243, 77362, 52143,
    249394, 260015, 410797]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -1, -5) (0, 1, 1)
  c34 = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [34335, 160685, 111287, 9967, 266319, 242100, 10041, 26745, 311014, 69859, 78879, 112508, 48800,
    259, 150308, 108791, 128479, 285988, 103172, 10677, 303813, 189557, 124536, 115363, 35884,
    123228, 71028, 74280, 287370, 290008, 66926, 150292, 160757, 158001, 101544, 125643, 28377,
    11768, 71538, 114973, 103606, 125252, 161876, 67396, 127544, 82981, 292444, 14107, 286872,
    56293, 130986, 63449, 49014, 138821, 262282, 206859, 354069, 219313, 155536, 90551, 259474,
    289430, 370074, 225618, 77362, 91584, 60741, 234966, 205300, 300073]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -3, -7) (0, 1, 1)
  c35 = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [34335, 111287, 9967, 242100, 269584, 43588, 128479, 340017, 42755, 53590, 48467, 69859, 48800,
    160757, 115418, 94510, 37546, 259, 123065, 285988, 150292, 61675, 103172, 112508, 161507,
    115363, 71028, 79545, 260858, 11768, 170942, 311678, 5194, 350914, 10677, 35011, 158001,
    101544, 158212, 28210, 49911, 140027, 101593, 158289, 39874, 70626, 1728, 53741, 236353,
    243584, 103606, 125252, 212167, 340052, 211855, 127544, 54470, 286872, 168553, 105345, 280815,
    49014, 138820, 18119, 143741, 354069, 406034, 219313, 336351, 173749, 358630, 90551, 259474,
    128342, 155981, 9722, 225618, 392461, 60741, 278930, 410797]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -1, -7) (0, 1, 1)
  c36 = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [267832, 266319, 9967, 160685, 43588, 10041, 42539, 48467, 287350, 10374, 303813, 123065,
    248838, 49627, 71028, 55668, 37546, 168389, 150308, 1838, 1728, 287370, 272357, 166991, 82188,
    160757, 70685, 101544, 125643, 12015, 38117, 266652, 103606, 68653, 161884, 292444, 2996,
    127449, 304406, 190372, 281045, 130966, 49014, 138821, 167692, 406034, 90551, 259474, 289430,
    420131]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -3, -5) (0, 1, 1)
  c37 = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [49209, 267832, 48129, 266319, 78769, 26643, 92, 66782, 34369, 78787, 100629, 280297, 42539,
    10041, 94069, 66926, 10209, 78848, 79127, 196408, 10374, 48467, 78998, 34695, 49285, 68249,
    125518, 123085, 107032, 100757, 269858, 100811, 205389, 161231, 78879, 208137, 43640, 291318,
    26932, 42845, 287350, 222532, 160757, 179928, 279858, 287370, 161357, 35175, 69798, 49327,
    195794, 186663, 11486, 187493, 248838, 139936, 303749, 27174, 168389, 661, 10810, 179071,
    128479, 308852, 28574, 150574, 94944, 79396, 303813, 288002, 35884, 1291, 150866, 28284,
    303921, 292444, 85151, 278212, 38476, 331549, 100674, 312146, 70685, 12207, 108756, 240980,
    28086, 28377, 12015, 49931, 68512, 112310, 1657, 28694, 123228, 266652, 71079, 260888, 188417,
    71118, 104812, 280891, 111367, 292301, 200137, 103604, 3954, 68653, 249739, 95582, 359979,
    223588, 35596, 55668, 201134, 194110, 152155, 233709, 244012, 96678, 304797, 259273, 3255,
    110202, 334863, 218364, 411333, 28655, 370732, 177447, 132652, 62488, 68492, 161495, 161408,
    80620, 70509, 11708, 70575, 104759, 128750, 158434, 189293, 69466, 71760, 208884, 338081,
    201158, 209525, 272197, 312863, 256056, 331070, 130492, 53020, 291356, 101903, 291593, 13407,
    131609, 262312, 272905, 108998, 105386, 217829, 44875, 270115, 84497, 167140, 127449, 85624,
    242445, 143277, 107447, 176132, 194179, 226677, 4186, 66560, 53114, 281045, 285750, 31325,
    125960, 16953, 105625, 132039, 15460, 65576, 130966, 130986, 4621, 15506, 118103, 142407,
    217893, 267103, 169294, 47005, 364405, 132219, 220187, 403201, 301997, 255964, 138821, 105765,
    374453, 364964, 351022, 346302, 212426, 250558, 252943, 85370, 97104, 65729, 423219, 332339,
    176242, 368464, 182989, 75094, 75117, 129275, 7180, 420710, 167842, 395235, 202758, 428444,
    108601, 360244, 418584, 426136, 224810, 348102, 406078, 428405, 328165, 337941, 259474,
    110990, 377998, 289430, 270529, 246260, 394023, 47731, 393358, 60369, 346172, 405587, 264938,
    308356, 366874, 394115, 106849, 329339, 135566, 298519, 329420, 93386, 226205, 298708]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -3, -1) (0, 1, 1)
  c38 = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [111810, 43588, 37546, 94433, 26680, 150, 34402, 69329, 303119, 27151, 48516, 142053, 180220,
    126939, 94472, 109372, 79448, 279596, 125168, 79470, 53963, 314909, 178922, 123094, 44610,
    109302, 12182, 101593, 205710, 189267, 49393, 150268, 53547, 94583, 79795, 44699, 95280,
    348510, 28873, 56286, 282117, 222684, 217904, 70171, 68464, 80098, 95122, 49627, 1808, 123253,
    63298, 104621, 3722, 68390, 169247, 64390, 261165, 196167, 55604, 3997, 38031, 96596, 80850,
    35669, 109754, 15041, 124725, 53099, 166045, 212550, 229588, 30156, 83876, 196665, 212433,
    199975, 405915, 259204, 428208, 22073, 340824, 306592, 399035, 417568, 59876, 403969, 392012,
    428385, 149839]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -5, -1) (0, 1, 1)
  c39 = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [69645, 9967, 114809, 160685, 37505, 311014, 108347, 272007, 242100, 34605, 314909, 115918,
    34402, 161297, 198490, 27445, 69725, 129734, 70171, 272294, 37735, 254343, 205674, 248193,
    12182, 199242, 136942, 70990, 70328, 70262, 150268, 123094, 34567, 147419, 158293, 176003,
    3722, 250122, 54830, 43015, 293497, 163914, 67382, 169606, 54390, 359704, 103359, 236592,
    109559, 109754, 212551, 365428, 125995, 40360, 109924, 109941, 129004, 224345, 327854, 283576,
    379128, 345276, 291899, 428208, 306592, 120359, 121347, 217110, 122555, 252660]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -7, -3) (0, 1, 1)
  c40 = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [38, 37505, 160685, 9967, 150, 108347, 78953, 69329, 79448, 48516, 37735, 69931, 252756, 12182,
    101593, 271510, 26680, 198490, 53547, 80098, 279596, 44699, 70328, 52942, 29725, 34567, 28494,
    27943, 196109, 158293, 3722, 1231, 54830, 43030, 67390, 38031, 359704, 187782, 55796, 53099,
    212551, 365428, 152628, 30295, 129004, 224345, 176333, 283576, 393202, 417568]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -5, -3) (0, 1, 1)
  c41 = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [69645, 114809, 160685, 311014, 111810, 150, 69725, 94159, 94433, 243124, 69329, 34605, 34402,
    34567, 94472, 109372, 26680, 161297, 69931, 123094, 129734, 142053, 272294, 63697, 115918,
    248193, 53963, 260840, 12182, 250122, 30156, 222684, 55364, 217904, 70171, 70576, 68464,
    80098, 125647, 49627, 45385, 1808, 123253, 71009, 176003, 3722, 68390, 189267, 409795, 104820,
    163914, 151078, 261165, 116261, 54390, 359704, 284706, 43075, 206555, 109754, 166045, 212550,
    365428, 85187, 196665, 332280, 346840, 129004, 224345, 338389, 87953, 374927, 291899, 369887,
    340824, 306592, 120359, 417568, 121347, 278960, 149839]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -7, -1) (0, 1, 1)
  c42 = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [38, 52543, 157731, 100640, 78769, 37546, 94138, 220086, 132, 34628, 48467, 269584, 124437,
    314909, 69329, 78848, 235264, 10119, 285616, 157823, 150268, 178922, 272, 94116, 64473,
    107032, 64513, 42673, 70012, 44628, 69370, 193321, 10173, 282293, 161252, 48516, 147114,
    266456, 100759, 101053, 37629, 45784, 42755, 126937, 115418, 63145, 94092, 123065, 239566,
    272266, 94914, 79219, 321381, 293827, 94583, 330946, 10564, 70200, 53590, 94735, 104249,
    300176, 142722, 114860, 27705, 195218, 198457, 66946, 10774, 100882, 379745, 287350, 94928,
    158369, 220346, 299047, 28494, 261045, 71023, 71028, 38976, 316023, 357151, 52725, 46023,
    71507, 11833, 103405, 11201, 208795, 11940, 220754, 142085, 242129, 42963, 136398, 94675,
    150419, 64089, 70226, 30701, 1777, 142763, 11807, 260840, 70893, 35011, 294015, 80499, 310434,
    101593, 95373, 80404, 280393, 107955, 158112, 124514, 1728, 1405, 290024, 108814, 101072,
    147419, 169219, 261037, 189310, 142175, 49911, 28377, 12323, 39566, 28717, 35918, 268246,
    95657, 158421, 125706, 95122, 103377, 12149, 63692, 169592, 70626, 61764, 279596, 1231, 53917,
    158158, 64390, 1589, 34860, 53795, 163789, 185756, 13418, 266687, 2351, 333742, 180429, 36158,
    325013, 400368, 164037, 371378, 311499, 95803, 71884, 340884, 101830, 50085, 373552, 209176,
    96596, 316700, 11024, 407614, 272695, 288075, 81035, 217652, 180541, 12343, 303906, 3839,
    299189, 71118, 409995, 35325, 1964, 36197, 103584, 13629, 115983, 300597, 270787, 163597,
    237060, 2799, 211855, 96434, 169260, 177399, 71381, 44207, 30943, 167287, 229338, 109540,
    351876, 312891, 158583, 29783, 148997, 71455, 96535, 29814, 152190, 116766, 116770, 290173,
    103723, 169965, 14281, 209606, 151382, 396470, 116472, 153134, 261945, 302331, 101959, 236681,
    65464, 300486, 159291, 116954, 84968, 46523, 194303, 85039, 29102, 131156, 287464, 50250,
    85074, 115156, 311678, 39814, 186720, 110341, 171118, 126404, 350914, 355351, 356711, 95427,
    85594, 247862, 198296, 67082, 2484, 45441, 158960, 163970, 189283, 67382, 168910, 112677,
    253633, 113037, 72927, 55606, 186397, 28885, 316676, 71828, 36310, 302606, 67014, 261239,
    66482, 160924, 223625, 105328, 13218, 104941, 71433, 147315, 96548, 286214, 36323, 254977,
    12542, 130228, 242308, 54586, 250306, 71483, 147636, 143760, 84402, 177056, 340972, 16498,
    168601, 151627, 14421, 123717, 196607, 226892, 389397, 278097, 85652, 362115, 304777, 48553,
    226922, 73435, 282656, 55796, 55007, 212722, 149209, 97915, 300339, 65147, 223005, 180987,
    262376, 46934, 241296, 140795, 16895, 31325, 310483, 201262, 273152, 63389, 17011, 170942,
    221225, 41118, 41148, 209254, 294631, 40360, 17115, 67527, 222066, 309142, 55971, 364405,
    304560, 403215, 159520, 281084, 31859, 163269, 18119, 113516, 40505, 30450, 30466, 126384,
    129363, 85567, 337377, 278250, 112375, 243628, 127066, 140236, 81197, 346713, 206393, 112656,
    81942, 68653, 255896, 13017, 71844, 293241, 338081, 268545, 140150, 208275, 404887, 72152,
    400924, 84505, 31194, 85634, 290921, 130740, 16617, 212332, 386708, 82578, 394215, 299565,
    223418, 340667, 40992, 82651, 140774, 287230, 73707, 66564, 50943, 344115, 222278, 117791,
    137348, 152513, 310505, 322017, 248040, 170908, 144068, 243922, 367303, 408614, 55165, 244101,
    181042, 110196, 163237, 186030, 201339, 62340, 115143, 132166, 170092, 304901, 163260, 286276,
    201470, 228066, 367104, 117930, 240523, 128984, 97228, 84313, 71712, 270096, 190364, 236802,
    290076, 97807]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [226906, 96881, 115111, 17205, 335415, 55569, 5289, 168963, 190592, 305082, 199279, 98432,
    407970, 389569, 392200, 348854, 329689, 86074, 132937, 310327, 419848, 288437, 268770, 357723,
    397558, 292561, 141148, 259778, 391617, 221244, 248684, 118441, 302188, 409633, 144975,
    258539, 105841, 258552, 65797, 171651, 227020, 223833, 313240, 213242, 305273, 5853, 98692,
    334977, 428462, 402757, 69094, 365600, 365625, 396061, 113903, 335152, 253031, 19059, 376207,
    425341, 407043, 401070, 415948, 290418, 6306, 374714, 182262, 149590, 244819, 32151, 237588,
    218834, 32174, 348936, 182290, 222085, 171764, 191128, 234195, 235798, 413151, 344555, 87076,
    115240, 414781, 198932, 237700, 32230, 118763, 423212, 20277, 220912, 219054, 133889, 379012,
    148311, 20363, 191383, 371397, 102534, 194666, 172047, 228506, 172095, 41580, 221772, 428200,
    271162, 312729, 188114, 227170, 352533, 127981, 214118, 393009, 159619, 368957, 427289,
    191581, 245217, 397945, 219194, 74899, 320292, 404316, 253144, 6972, 258709, 323625, 75094,
    423875, 387338, 291823, 418385, 424347, 162558, 371689, 7164, 183066, 114313, 316376, 376495,
    313642, 380541, 159781, 354056, 176297, 202758, 289072, 287104, 21493, 395253, 413876, 21532,
    332584, 398008, 162563, 374935, 88844, 313832, 363065, 328046, 166548, 21919, 347026, 381563,
    338772, 33224, 53224, 264232, 7987, 159937, 120149, 75868, 347247, 22405, 75933, 410263,
    59250, 228700, 155092, 33395, 106421, 188179, 173388, 8292, 114460, 349332, 22647, 22682,
    339102, 297027, 184002, 428472, 283867, 173607, 363300, 187937, 299750, 402885, 401497,
    155468, 349429, 391888, 363315, 178628, 285855, 347397, 238160, 409126, 289285, 276034, 76564,
    243055, 370957, 76611, 292362, 418478, 176482, 417975, 269244, 238338, 370969, 293352, 276091,
    393202, 417661, 417568, 59695, 334058, 67993, 395826, 342203, 419006, 192818, 269260, 192912,
    41968, 345505, 60036, 375845, 420747, 249937, 378414, 297328, 366377, 307363, 418260, 189065,
    321102, 321258, 285201, 340610, 264987, 348337, 160153, 60623, 9787, 333243, 370341, 220744,
    386250, 334811, 384236, 385293, 184978, 307868, 69584, 77490, 134072, 228808, 216340, 77530,
    77542, 102901, 176595, 254236, 396285, 141439, 387930, 350687, 331260, 232654, 141456, 219666,
    225769, 342559, 221343, 293404, 121914, 279977, 160186, 24880, 409327, 302446, 92058, 77881,
    387944, 404670, 42204, 232735, 174930, 141525, 216618, 92277, 298041, 405221, 292038, 246659,
    122083, 142574, 141564, 278872, 277162, 246742, 353504, 60766, 242079, 33823, 375933, 396529,
    148464, 428491, 122267, 219979, 318998, 375642, 122319, 232924, 314607, 285360, 333373,
    345847, 366706, 291197, 252550, 308314, 398215, 286814, 265705, 366764, 175181, 387457,
    350380, 359640, 233011, 345948, 169346, 168269, 359655, 138982, 386403, 428241, 382546,
    329322, 425403, 138521, 346021, 163690, 61345, 298724, 78559, 422518, 247033, 124328, 146974,
    353671, 423483, 302939, 415635, 147048, 410797, 93783, 335392, 425005, 353788, 399608, 428501]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44c0 : List Nat :=
  [103007, 26616, 26700, 34508, 108712, 260642, 48800, 26680, 27163, 69773, 64150, 148, 266347,
    26860, 167, 195232, 68312, 10086, 45208, 43590, 106971, 26912, 100829, 327, 260700, 45196,
    38836, 94206, 34535, 103066, 69972, 107097, 61675, 100674, 10108, 78877, 34662, 61602, 63178,
    303693, 315975, 388, 94260, 150292, 64486, 115383, 27032, 198418, 111548, 10390, 93999, 42518,
    193425, 138720, 109217, 39373, 193384, 211451, 272146, 103281, 311053, 79448, 53457, 346679,
    45856, 95054, 44610, 53607, 79468, 49367, 27910, 95160, 150677, 44585, 112120, 221967, 79423,
    150605, 11894, 288025, 42595, 27151, 94340, 79397, 68464, 28055, 79645, 115765, 150452,
    319312, 221058, 268021, 53521, 27519, 272316, 984, 243573, 179239, 210899, 235462, 79876,
    208475, 70584, 1359, 161495, 35826, 79622, 124926, 61735, 80124, 112060, 115686, 104173,
    69911, 53987, 161506, 70708, 35984, 44813, 235288, 259372, 108816, 70753, 35892, 299109,
    129989, 229067, 107971, 68538, 281632, 266652, 53891, 54030, 287445, 272376, 107334, 116401,
    30577, 53973, 35191, 11133, 53784, 10941, 80422, 208830, 80446, 1462, 1797, 44101, 217571,
    105324, 82814, 140596, 13837, 46345, 66440, 2752, 325728, 82035, 239813, 82327, 151561, 13335,
    291373, 402665, 243862, 56360, 267062, 151790, 132234, 144534, 335682, 279439, 35413, 35040,
    70903, 158195, 242859, 49897, 266577, 1168, 68508, 300561, 66989, 105249, 39882, 79795, 12263,
    28429, 317748, 331691, 272542, 28746, 228321, 222704, 375440, 123561, 123306, 185792, 180601,
    201626, 38267, 340052, 359971, 40051, 163601, 222393, 71929, 82314, 55686, 240969, 167326,
    110054, 229352, 280799, 167349, 66535, 158664, 67468, 46854, 162143, 320702, 55727, 190383,
    175920, 302160, 384833, 126160, 244322, 118056, 218021, 50870, 4276, 40305, 244079, 294790,
    4370, 229521, 273133, 43227, 357809, 49838, 267875, 211015, 390701, 105689, 84953, 144101,
    105087, 378156, 255837, 152634, 56421, 337417, 56022, 41199, 162341, 123908, 85850, 162377,
    252963, 110359, 220439, 322857, 223097, 285457, 181228, 63511, 152091, 143741, 208335, 38106,
    112542, 70524, 150966, 62097, 79950, 11426, 260858, 127491, 303978, 97350, 96180, 293219,
    322517, 299174, 136964, 269994, 169865, 142216, 194009, 222765, 247850, 247104, 12743, 322490,
    379809, 143054, 222768, 271501, 39931, 179366, 179389, 35342, 250646, 115001, 2015, 267959,
    2646, 117412, 270014, 254973, 163862, 54155, 201031, 169692, 128791, 96472, 103657, 82365,
    109741, 96588, 36343, 164188, 292496, 294507, 280466, 44875, 194112, 162155, 83130, 212264,
    104986, 73364, 138790, 325290, 170040, 73412, 218296, 143384, 279651, 153278, 181449, 17987,
    152470, 223047, 144033, 74532, 61948, 105029, 247134, 72538, 239873, 130930, 197648, 4652,
    186931, 181495, 96935, 161016, 65655, 313019, 206692, 131179, 18044, 320127, 4880, 229822,
    282601, 302684, 105200, 357854, 388284, 302572, 131457, 315569, 30563, 309258, 86291, 248699,
    177578, 144948, 171622, 106024, 313335, 344440, 323084, 86830, 410690, 6456, 274399, 213569,
    344523, 19724, 240849, 138136, 182760, 87636, 191485, 283265, 381891, 191601, 128036, 377912,
    263664, 153914, 424324, 349243, 418786, 191801, 110672, 119278, 222327, 331399, 154217,
    338519, 367097, 253703, 203250, 338924, 356764, 275728, 162633, 22435, 120236, 287726, 173443,
    399035, 241585, 241600, 416930, 367861, 343346, 342075, 405107, 342164, 386541, 334046,
    307151, 192845, 286457, 155981, 387520, 420766, 174280, 41990, 179789, 321820, 77101, 420601]
private theorem eq44c0 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 3, -1) (0, 1, 1)
  c44c0 = m44c0 := by decide +kernel
private noncomputable def c44c450 : List Nat :=
  [77362, 406934, 385485, 388106, 360270, 254459, 378678, 375580, 188093, 421247, 364291, 317455,
    265872, 394115, 142660, 26313, 26335, 387099, 353708, 382660]
private theorem eq44c450 : m44c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 3, -1) (0, 1,
  1) c44c450 = m44 := by decide +kernel
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 3, -1) (0, 1, 1)
  (c44c0 ++ c44c450) = m44 := (fastChain eq44c0 eq44c450)
private noncomputable def c45 : List Nat :=
  [69631, 298897, 195205, 93934, 66773, 52551, 26641, 26807, 161794, 34795, 317, 260720, 42528,
    63109, 269856, 10229, 45722, 78833, 68228, 26789, 48881, 106981, 107815, 129667, 142831,
    115397, 78946, 235671, 139967, 236340, 100745, 163755, 129714, 34572, 249565, 593, 189115,
    10726, 177857, 80067, 70126, 186588, 79533, 107116, 211424, 884, 247961, 79739, 45945, 404017,
    168546, 268014, 68249, 53641, 37728, 53547, 277845, 29250, 49573, 109461, 361412, 95294,
    377310, 95888, 103710, 46402, 236450, 48365, 124960, 292465, 291357, 131581, 300637, 212018,
    267092, 248816, 1538, 35883, 28210, 150860, 95542, 36037, 136293, 351076, 12677, 170695,
    220779, 14024, 54893, 291583, 65351, 223317, 168943, 402382, 110132, 97943, 140756, 346777,
    113307, 152803, 124791, 150115, 223509, 309418, 383652, 295803, 407074, 202654, 182963, 7109,
    89574, 275998, 194954, 174002, 203529, 359463, 185309, 249394, 302988]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [110, 142075, 79099, 208481, 43582, 161794, 78915, 10229, 303751, 94233, 26932, 112110, 150279,
    285435, 129667, 94051, 94003, 53434, 69796, 199415, 252736, 11768, 68249, 79391, 148657,
    11908, 70430, 293753, 249565, 100974, 27129, 293171, 266371, 5301, 260908, 136344, 53641,
    42954, 291003, 10726, 271361, 107116, 28210, 300287, 11498, 299074, 109461, 107892, 258403,
    201602, 362088, 50855, 85520, 302465, 53547, 104428, 28357, 208242, 12059, 12082, 54830,
    13588, 201014, 178120, 303643, 355374, 31006, 124960, 239859, 97943, 171170, 291693, 233668,
    104722, 285443, 62028, 30660, 45610, 223509, 242125, 1388, 1116, 291512, 112562, 1657, 70860,
    104621, 40553, 208834, 136293, 130099, 12358, 49737, 282734, 2597, 243584, 128781, 308958,
    220779, 322344, 14024, 82180, 2928, 270092, 286872, 291583, 292465, 44852, 360509, 131581,
    152236, 300637, 316166, 53099, 159326, 149223, 43209, 260277, 17030, 3301, 82672, 334337,
    30243, 51181, 140588, 303326, 255020, 424012, 383652, 19462, 374744, 182661, 62647, 358180,
    428516, 399776, 7109, 386758, 416555, 428538, 173697, 353265, 234510, 232495, 220726, 134719,
    142586, 249394, 377825, 359917, 100490, 258320, 329920]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [298897, 66773, 52551, 142075, 208481, 43582, 317, 301589, 78915, 269856, 42528, 45351, 78833,
    94233, 303751, 150279, 94003, 26932, 68228, 53434, 199415, 139967, 177857, 11768, 199432,
    112110, 79391, 148657, 70430, 100666, 79533, 27129, 129714, 100974, 248816, 80572, 291512,
    266525, 136344, 79739, 236340, 42954, 291003, 593, 107116, 28210, 300287, 286847, 258403,
    247961, 201602, 355374, 168546, 85520, 62028, 293171, 53547, 10726, 129534, 94611, 299074,
    150926, 109461, 884, 280344, 361412, 54830, 201014, 103706, 31006, 124960, 292465, 223317,
    212018, 104722, 149088, 30660, 45610, 302465, 266464, 208242, 40553, 1697, 36037, 208838,
    136293, 377310, 351076, 2335, 260213, 130099, 112626, 170695, 54252, 49737, 243584, 128781,
    211761, 308958, 220779, 322344, 14024, 170181, 351888, 140190, 291583, 129492, 300637, 402382,
    110132, 53099, 50855, 140756, 43209, 295027, 171170, 17030, 82672, 55942, 85013, 334337,
    30243, 285443, 150115, 72741, 223509, 255356, 424012, 383652, 358188, 179658, 399776, 182963,
    7109, 154150, 154171, 338977, 225135, 232495, 359463, 355118, 397681, 388195, 134719, 52152,
    377825, 359917, 100490, 329920, 142674, 302988]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [298897, 52551, 78915, 43582, 26807, 161794, 317, 42528, 10229, 260720, 63109, 42562, 94051,
    208481, 34579, 107815, 48881, 69796, 365066, 26789, 94218, 129667, 112110, 268014, 26932,
    68228, 252736, 68249, 249565, 235671, 177857, 79739, 100745, 129714, 38893, 692, 107892,
    163755, 53641, 199475, 37728, 53547, 593, 189115, 10726, 186588, 300287, 205710, 226544,
    269914, 884, 52914, 270092, 70126, 277845, 248816, 29250, 311103, 95280, 260213, 95888, 31006,
    236450, 48365, 168546, 239859, 85830, 104722, 45610, 42733, 11413, 48926, 1657, 40553, 95542,
    266525, 266563, 189960, 12358, 142904, 45314, 81262, 81278, 220779, 243635, 71823, 82180,
    166322, 188447, 168500, 46402, 381190, 65351, 223317, 131581, 152236, 168943, 110132, 97841,
    65095, 53099, 3096, 55837, 97981, 4243, 164630, 149223, 84842, 137513, 152803, 200732, 56244,
    179124, 150115, 223509, 309418, 376185, 287834, 6567, 41516, 202654, 118803, 399776, 214410,
    154150, 386758, 89506, 405354, 269289, 234510, 359463, 397681, 134719, 52152, 249394, 392012,
    138688]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c49c0 : List Nat :=
  [26616, 34390, 69654, 69620, 93956, 43582, 48800, 110, 285435, 26932, 266347, 94307, 161231,
    161236, 208481, 160733, 26912, 100829, 45196, 243483, 94233, 27065, 161802, 107830, 777,
    111548, 78953, 53434, 93999, 108347, 315975, 199415, 303749, 49258, 108279, 63182, 150292,
    79051, 61675, 198418, 27151, 108738, 69796, 376, 61602, 10390, 69972, 94051, 10478, 282306,
    357740, 128627, 94510, 115618, 335141, 112120, 249565, 10877, 271361, 43899, 1711, 11575,
    402492, 302465, 279277, 308852, 266422, 266371, 148657, 28063, 236322, 53605, 205456, 179928,
    161294, 45856, 103281, 104428, 112198, 11718, 27129, 53641, 79448, 107116, 39123, 124926,
    243515, 357211, 259572, 217643, 11768, 70247, 49266, 222481, 293813, 112508, 300287, 11498,
    70430, 271480, 742, 161275, 123182, 115756, 80092, 158063, 104232, 229295, 70701, 266850,
    115791, 97299, 49897, 43910, 5301, 80446, 40553, 54030, 260908, 150433, 210899, 112060,
    217571, 79391, 298966, 291003, 150802, 53879, 140027, 63298, 963, 42979, 1345, 80529, 38106,
    28210, 123201, 107971, 79622, 70990, 1674, 294274, 260162, 170672, 82180, 164119, 3510,
    152803, 260917, 101546, 35956, 291512, 70843, 281633, 151030, 11426, 12175, 104621, 208177,
    28143, 81714, 392637, 117955, 54830, 116164, 180601, 271553, 38031, 351859, 222052, 167301,
    116727, 282117, 286872, 44875, 195850, 180947, 294889, 3524, 85830, 85520, 335682, 101006,
    158212, 195358, 28365, 1657, 205854, 39882, 260858, 266487, 12082, 258403, 42595, 317748,
    142112, 28746, 109670, 293219, 294146, 142842, 302506, 12358, 247104, 233606, 143054, 12769,
    206317, 35342, 271510, 243584, 49177, 292393, 198217, 96343, 319426, 2752, 340052, 2927,
    294486, 201158, 240969, 54520, 143086, 167326, 277903, 142235, 108401, 291583, 348615, 253539,
    44852, 105345, 73165, 108994, 194112, 84577, 211961, 50746, 229928, 316166, 143382, 84699,
    3165, 280816, 164607, 159312, 17991, 73641, 285731, 239893, 130958, 260277, 3255, 206028,
    16999, 4652, 31446, 4685, 17030, 17049, 311466, 170458, 132111, 144101, 15605, 159497, 65626,
    313027, 15656, 233668, 15695, 162024, 348696, 138820, 110260, 162362, 132705, 209726, 311682,
    378427, 131456, 123475, 62028, 270856, 152091, 223509, 153613, 340531, 260873, 35984, 112542,
    79936, 11055, 12059, 198648, 95704, 2520, 12743, 80761, 151246, 258443, 158308, 354409,
    348639, 250646, 267959, 36248, 104678, 159051, 163862, 185851, 2155, 166319, 167084, 201106,
    14024, 359706, 107930, 81432, 55686, 73023, 150071, 139097, 43089, 229352, 248923, 17808,
    36343, 170726, 277955, 82493, 250335, 140295, 226601, 152236, 95599, 180849, 280815, 212247,
    211946, 268633, 261958, 312971, 239859, 113145, 102061, 16597, 31261, 73386, 125892, 412965,
    3109, 218021, 126206, 105514, 396687, 212531, 144024, 188485, 4370, 105625, 197648, 241372,
    31375, 400133, 315734, 149253, 171170, 113376, 3301, 369572, 378156, 200570, 190229, 132205,
    30243, 30295, 51181, 97164, 73971, 51190, 252963, 110359, 322857, 128967, 72741, 45610,
    199991, 140588, 165899, 113570, 177499, 196700, 426547, 118217, 18360, 364162, 425021, 273926,
    351128, 86237, 315791, 428316, 197828, 368595, 402726, 191054, 423920, 148058, 319630, 282972,
    255356, 424012, 355506, 323084, 402013, 312310, 428552, 191163, 310687, 317990, 19462, 288718,
    394508, 362708, 240849, 62647, 358180, 6863, 118950, 417850, 355716, 227157, 129004, 274816,
    128067, 349243, 364568, 228644, 354069, 259427, 58519, 252146, 428012, 406034, 33285, 296902,
    75917, 426467]
private theorem eq49c0 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 1, -3) (0, 1, 1)
  c49c0 = m49c0 := by decide +kernel
private noncomputable def c49c450 : List Nat :=
  [89633, 128137, 428538, 418137, 242227, 404504, 155346, 337837, 372306, 388642, 412247, 241755,
    155837, 155981, 121114, 342340, 59961, 174125, 234502, 99870, 392775, 174552, 9722, 166740,
    60741, 77987, 229237, 78082, 134719, 406332, 238786, 419119, 353525, 175101, 122320, 92585,
    345876, 92778, 278985, 377825, 61139, 106849, 428385, 428566, 324913, 258320, 61541, 208076]
private theorem eq49c450 : m49c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 1, -3) (0, 1,
  1) c49c450 = m49 := by decide +kernel
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 1, -3) (0, 1, 1)
  (c49c0 ++ c49c450) = m49 := (fastChain eq49c0 eq49c450)
private noncomputable def c50 : List Nat :=
  [34508, 260642, 26641, 26700, 123045, 69773, 26680, 148, 27163, 10086, 64486, 26996, 45208,
    94003, 293753, 42518, 43588, 530, 34535, 68249, 38836, 69911, 53410, 340017, 310714, 129796,
    11119, 80124, 196045, 303693, 138720, 221967, 168389, 376015, 53987, 299109, 44064, 44610,
    109217, 272316, 70753, 68464, 54059, 112525, 68508, 1838, 12263, 111330, 291325, 104173,
    14106, 167349, 280466, 40305, 388, 49367, 64771, 161495, 242859, 286847, 1462, 53891, 150926,
    44813, 28429, 53812, 255629, 54470, 164188, 95958, 181449, 49834, 200431, 211015, 18044,
    320127, 143741, 35826, 35854, 39515, 290985, 10933, 150966, 229067, 80422, 266652, 287445,
    107892, 272063, 380110, 140596, 247850, 123306, 128781, 115001, 346240, 12916, 186906, 311545,
    71821, 48285, 96472, 40051, 71929, 294507, 15041, 190383, 218296, 53099, 222976, 97943,
    153278, 152470, 65152, 294790, 30012, 72538, 130930, 304824, 267875, 295027, 301966, 82672,
    295067, 83767, 31640, 357854, 302572, 63511, 208335, 248699, 171622, 230464, 424017, 86830,
    374744, 138136, 128036, 230982, 341908, 399035, 155421, 173697, 128342, 281824, 270534,
    321820, 77362, 238721, 419120, 394115, 359917, 26335]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [49211, 315676, 34335, 78785, 37505, 93980, 26641, 92, 66782, 34369, 148, 43588, 63074, 205389,
    49285, 111558, 54059, 169419, 111323, 70328, 68229, 94330, 260660, 27279, 69725, 293753,
    26996, 376015, 53987, 248839, 27305, 68492, 3706, 28084, 94944, 103172, 39515, 161507, 196109,
    28692, 129915, 49663, 284635, 80288, 186906, 50032, 212167, 54470, 125828, 53099, 269856,
    340017, 388, 34567, 53510, 37735, 377870, 101070, 49641, 158289, 101629, 279841, 125252,
    360412, 72980, 16427, 40742, 331070, 54940, 54965, 117543, 228353, 72427, 343408, 137275,
    15460, 18023, 218059, 295067, 132219, 67316, 181609, 144548, 346830, 163650, 143741, 224387,
    354234, 336351, 173697, 90212, 358630, 340557, 128342, 225618, 392461, 307832, 409339, 138322]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [49211, 315676, 34335, 78785, 37505, 260642, 26641, 148, 64486, 26680, 45208, 69773, 38836,
    260660, 293753, 26996, 109485, 111323, 94003, 54059, 80124, 303693, 68229, 69911, 376015,
    70753, 53987, 248839, 94944, 53510, 27918, 291325, 293995, 104173, 80288, 14106, 49367, 64771,
    49858, 39515, 95344, 299109, 111850, 286847, 150926, 259372, 212167, 54470, 15460, 340017,
    37735, 68464, 161495, 290985, 161507, 101070, 71090, 49641, 229067, 44064, 303697, 70328,
    108830, 128781, 115001, 346240, 12916, 186906, 35549, 125252, 46352, 280939, 221198, 95958,
    375269, 83266, 190383, 218296, 222976, 152470, 294790, 73784, 200431, 288331, 331670, 295067,
    152798, 282253, 357854, 200744, 50395, 63511, 143741, 167693, 349254, 397759, 373001, 354234,
    173697, 238237, 340557, 128342, 77362, 307834, 422799, 238721, 289746, 409339, 216763, 416172,
    326300, 138322, 285922, 418541]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [49211, 53386, 37505, 78785, 26700, 34508, 93980, 26680, 66782, 148, 43588, 27279, 63074, 43696,
    69911, 68249, 260660, 10086, 311021, 94330, 222515, 54059, 68229, 168389, 272316, 70753,
    53987, 1838, 196045, 268014, 27305, 68492, 3706, 68508, 123199, 365066, 53820, 81245, 38836,
    53547, 68464, 112525, 112331, 129907, 49663, 104173, 50032, 212167, 30512, 37735, 161495,
    269616, 35826, 35854, 39515, 27948, 49641, 68512, 101629, 53891, 108830, 123306, 300374,
    67346, 95737, 125252, 255724, 380992, 40742, 244012, 125828, 117543, 228353, 15194, 53099,
    198694, 279651, 137275, 357809, 15460, 18023, 131109, 295067, 132219, 67316, 38533, 220435,
    163650, 20708, 224387, 173241, 399035, 370053, 203727, 271921, 77362, 307834]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54c0 : List Nat :=
  [315676, 26641, 93956, 260642, 43582, 48800, 26680, 110, 269856, 103066, 27163, 293775, 148,
    26932, 69773, 111548, 27065, 243481, 10086, 128507, 78915, 26860, 93999, 69911, 45208, 42518,
    64486, 53434, 26996, 34535, 100829, 79099, 94233, 260700, 208481, 69796, 303751, 94407, 68312,
    94003, 303693, 38836, 61602, 198418, 340017, 293753, 150292, 388, 43590, 150279, 27129,
    142075, 63178, 268021, 199415, 61675, 10390, 138720, 43868, 42954, 293171, 103281, 79498,
    10726, 101546, 335141, 11119, 272412, 70430, 221058, 49367, 310714, 302465, 242125, 27918,
    148657, 28063, 129796, 179241, 53605, 221967, 79391, 54030, 95054, 150452, 79397, 222481,
    45856, 299109, 95160, 139967, 259572, 79739, 115686, 27921, 291512, 44064, 44813, 109461,
    291325, 259372, 210899, 258403, 49130, 269965, 11768, 104173, 291003, 49858, 112508, 300287,
    79622, 40553, 1711, 80124, 280344, 11908, 112060, 42595, 217571, 376015, 70584, 161495, 70903,
    35892, 43910, 266577, 286847, 208830, 53891, 36037, 235462, 2335, 107334, 68464, 70701, 35826,
    242859, 150802, 49897, 140027, 229067, 124926, 109995, 11426, 266652, 289945, 108816, 331691,
    201602, 262042, 50855, 107116, 70753, 11133, 80572, 38106, 28210, 1116, 35984, 94611, 299074,
    68538, 64927, 80446, 39882, 150926, 12263, 140596, 54830, 49177, 158510, 271553, 164117,
    14106, 167326, 66543, 291583, 116401, 13335, 294507, 44875, 194112, 15041, 162155, 239859,
    56360, 40305, 132111, 131179, 128627, 266850, 80092, 53987, 195358, 28357, 107971, 205694,
    12059, 12082, 317748, 351076, 127711, 200794, 28746, 221100, 130099, 2386, 293219, 112626,
    222704, 12743, 233606, 320601, 12769, 375440, 13588, 123306, 128781, 115001, 346240, 308958,
    220779, 186378, 180601, 201014, 270884, 35549, 206462, 2752, 340052, 161899, 54470, 71929,
    187105, 55686, 151516, 280799, 108401, 36343, 164188, 158664, 302621, 82493, 95958, 280466,
    50629, 193709, 72328, 153177, 312969, 190383, 175920, 218296, 402665, 243862, 236692, 97943,
    218021, 4276, 181449, 17991, 73641, 285731, 218307, 294790, 74532, 4370, 229521, 211015, 3255,
    390701, 171170, 170458, 3301, 82672, 278024, 378156, 331670, 200570, 320127, 138820, 322857,
    85520, 335682, 45610, 223509, 112882, 64771, 290985, 10933, 112542, 150966, 79936, 66989,
    281632, 1672, 63298, 260858, 142112, 188256, 357475, 322517, 136964, 247850, 2520, 247104,
    143054, 222768, 54252, 49737, 35342, 243584, 267959, 36246, 186906, 201626, 292393, 163862,
    201031, 220499, 96472, 14024, 291546, 267007, 313069, 82211, 300431, 2928, 13187, 143086,
    299470, 282440, 261389, 43089, 286872, 355374, 31006, 292465, 292496, 67468, 253539, 226601,
    300637, 212247, 211946, 14406, 261966, 73351, 31261, 73364, 55727, 17936, 143384, 222976,
    159312, 152470, 46212, 343437, 61948, 43209, 72538, 49834, 130930, 197648, 130958, 304824,
    15434, 267875, 295027, 260277, 4652, 17030, 268419, 240722, 113376, 144103, 186931, 85013,
    65655, 30243, 313027, 282253, 18044, 229822, 31640, 309207, 162362, 126374, 51181, 236993,
    302684, 51190, 18131, 104722, 252963, 110359, 357854, 144534, 131419, 302572, 123475, 285443,
    50395, 63511, 30660, 143741, 180764, 190716, 118217, 199291, 18360, 273926, 198386, 310345,
    171622, 428332, 313258, 372606, 357924, 319630, 310925, 428582, 106024, 255356, 201876,
    344440, 323084, 235781, 244861, 319690, 383652, 310687, 213569, 19462, 374744, 138000, 138136,
    6715, 62647, 358188, 6863, 371287, 162461, 371175, 380475, 20799, 224470, 166485, 399776]
private theorem eq54c0 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 3, -3) (0, 1, 1)
  c54c0 = m54c0 := by decide +kernel
private noncomputable def c54c450 : List Nat :=
  [166111, 227260, 128067, 214311, 57878, 254381, 7109, 331399, 224790, 259427, 58519, 7851,
    347208, 296902, 8098, 411886, 348244, 354234, 285832, 418137, 399035, 248756, 406769, 404504,
    428592, 397660, 155421, 162670, 173697, 337837, 428612, 372306, 369993, 340557, 334046, 59765,
    270534, 353265, 121114, 41990, 339343, 321820, 351599, 420601, 77362, 340413, 403679, 289700,
    249314, 100123, 246575, 168176, 409304, 383253, 260487, 235381, 406934, 134719, 142586,
    419120, 175135, 350358, 234734, 377825, 394115, 93011, 148529, 385353, 163343]
private theorem eq54c450 : m54c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 3, -3) (0, 1,
  1) c54c450 = m54 := by decide +kernel
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 3, -3) (0, 1, 1)
  (c54c0 ++ c54c450) = m54 := (fastChain eq54c0 eq54c450)
private noncomputable def c55 : List Nat :=
  [111275, 103007, 26616, 53389, 34508, 26701, 530, 108712, 66773, 52551, 167, 27032, 78833,
    10108, 199432, 109485, 301589, 272146, 150677, 78877, 10486, 53410, 115383, 266347, 123045,
    34662, 69972, 45351, 369527, 109217, 150352, 115765, 100666, 53518, 161506, 79645, 69899,
    112120, 79468, 1359, 129534, 70708, 61735, 243573, 272376, 377310, 260213, 228321, 168546,
    273133, 84953, 35413, 63264, 80606, 80422, 70990, 1657, 105249, 1462, 49953, 136293, 235288,
    405464, 321431, 158998, 107985, 229352, 167349, 320702, 180881, 170044, 304455, 127620,
    302160, 50870, 153278, 105029, 200431, 267062, 113275, 370676, 105200, 315569, 30563, 334619,
    186077, 182008, 244474, 41451, 376170, 247372, 383208, 179658, 418784, 191801, 375580, 62901]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [34335, 34390, 161231, 285435, 266347, 45196, 161236, 78953, 167, 27151, 111323, 160733, 10486,
    376, 205456, 199432, 112120, 108279, 357740, 109485, 79448, 39123, 26912, 69899, 109217,
    10877, 1345, 42792, 78877, 27320, 49258, 282306, 249565, 37735, 742, 95344, 112198, 369527,
    161507, 49641, 11498, 5301, 260908, 357211, 355272, 248839, 139919, 170672, 201166, 94051,
    107830, 53518, 35956, 71090, 35104, 158289, 1462, 208177, 963, 199358, 293995, 376055, 38031,
    359706, 351859, 282117, 212489, 200431, 15605, 64048, 298966, 129534, 97299, 49883, 158001,
    28338, 101070, 123201, 123245, 1657, 104621, 266558, 303697, 205854, 39041, 80288, 116194,
    107985, 362088, 185851, 46352, 167301, 95875, 277903, 229352, 44852, 113145, 170820, 50746,
    316166, 127620, 185989, 200415, 105625, 4685, 65626, 294889, 233668, 30295, 16133, 300747,
    221558, 417810, 428316, 368595, 148058, 244793, 191163, 417780, 145719, 128036, 57838, 418784,
    259844, 416555, 428004, 283643, 379971, 33285, 373001, 219362, 342340, 234502, 307834, 141445,
    307936, 422799, 416172, 210540, 216801, 285922, 314673, 301561]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [111275, 103007, 26616, 53389, 26701, 530, 108716, 161231, 66773, 285435, 78953, 167, 78833,
    199432, 10486, 115383, 108279, 205456, 109485, 301589, 78877, 26952, 123045, 189250, 357740,
    355272, 53410, 100666, 45351, 69899, 109217, 150352, 369527, 10877, 37735, 163872, 199358,
    161356, 53518, 161507, 49641, 963, 80288, 168546, 200431, 84953, 159487, 129534, 35956, 28338,
    63264, 35104, 1657, 1462, 266558, 303697, 39041, 272063, 170672, 112956, 193978, 321431,
    160885, 116194, 107985, 201166, 167349, 180881, 127620, 124736, 200415, 113275, 370676,
    229801, 30563, 84230, 186077, 244474, 148058, 247372, 244793, 191163, 417780, 145719, 32263,
    408861, 418784, 416555, 33285, 285922, 375580, 62901]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [34508, 103007, 26616, 26700, 530, 53410, 45196, 285435, 78953, 266347, 167, 10108, 27621,
    199432, 195232, 44610, 108279, 376, 112120, 109485, 26912, 27151, 115383, 189250, 205456,
    357740, 79448, 272316, 78877, 123045, 34662, 69972, 109217, 10877, 150352, 742, 1345, 115765,
    112198, 239813, 249565, 11498, 5301, 260908, 94051, 79468, 27519, 298966, 80606, 28429, 963,
    107892, 201158, 167349, 140756, 273133, 200431, 206028, 84953, 233668, 229801, 43899, 1168,
    68508, 112562, 80422, 1657, 104621, 1462, 39041, 272376, 150605, 170672, 142842, 12358,
    160885, 116194, 186363, 362088, 311545, 169688, 359706, 82180, 229352, 123665, 44852, 95599,
    180881, 302357, 50746, 316166, 180947, 50870, 153278, 118103, 96935, 65626, 105200, 149088,
    270856, 208335, 86237, 248699, 148058, 244793, 191163, 391720, 128036, 403274, 418786, 416555,
    379971, 33285, 405107, 342340, 174280, 234502, 220726, 422799, 385485, 388106, 383218]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59c0 : List Nat :=
  [53386, 26616, 69654, 26700, 34508, 43582, 26680, 110, 148, 79099, 106971, 26912, 161794, 45196,
    268014, 111548, 327, 100674, 208481, 68249, 69796, 284601, 43588, 10086, 43696, 42518, 112110,
    69972, 69911, 94051, 34662, 315975, 94330, 10108, 303749, 266347, 108738, 44610, 38836,
    107097, 388, 311021, 27151, 45208, 303693, 160733, 112120, 252736, 43899, 236322, 211451,
    266371, 163345, 361608, 365066, 299109, 49600, 210899, 166010, 282306, 193425, 53641, 249565,
    79327, 1838, 196045, 229295, 311035, 10876, 112198, 79470, 168389, 271361, 95160, 873, 235462,
    95280, 70243, 402492, 272316, 103281, 161495, 199614, 208704, 52914, 53812, 53457, 94974,
    53784, 124926, 287445, 319303, 53547, 79448, 68464, 28063, 48926, 266652, 28429, 79391, 53521,
    291003, 269616, 300287, 5301, 40553, 107892, 104173, 108830, 70659, 115791, 35854, 158195,
    68508, 129989, 70843, 35984, 80422, 208830, 1462, 28143, 260908, 239813, 132234, 83800,
    270856, 277845, 70753, 1345, 150802, 377870, 112525, 28365, 66989, 1657, 12263, 42979, 272063,
    331691, 2335, 69401, 81714, 197464, 54830, 72898, 383284, 271553, 2752, 178120, 294486,
    168500, 67468, 223651, 152236, 280466, 44875, 181449, 260277, 132111, 149291, 162024, 110260,
    85830, 273622, 105200, 12207, 35040, 368556, 242859, 27948, 112562, 142801, 28574, 79795,
    111868, 12082, 380110, 321270, 97350, 189960, 109670, 12358, 247104, 308935, 222768, 185792,
    97498, 267959, 81278, 308958, 180593, 201626, 3952, 311545, 82006, 340052, 2927, 40051,
    255724, 222060, 346179, 240969, 107363, 169781, 229352, 164188, 158664, 277955, 44852, 15041,
    50696, 239859, 97838, 180947, 291373, 53099, 3165, 50806, 72494, 153278, 159326, 170359,
    229521, 273133, 107157, 357809, 73797, 15447, 250396, 211015, 171170, 301966, 144101, 378156,
    131109, 4869, 166395, 233668, 351092, 320707, 3510, 3524, 97128, 51181, 73944, 29225, 104722,
    144534, 315569, 294745, 208808, 152091, 45610, 248250, 84279, 340531, 161412, 53879, 104621,
    39882, 222041, 240490, 82846, 142889, 2597, 81262, 2015, 255629, 2646, 48285, 54155, 180018,
    96472, 14024, 103657, 82180, 229456, 164096, 188447, 71980, 29007, 43089, 360509, 131618,
    217823, 164520, 211946, 15071, 110117, 190340, 282448, 241232, 316166, 211970, 153239, 65095,
    96913, 372249, 279651, 218021, 50870, 16820, 188487, 4370, 180681, 30052, 105609, 197648,
    31405, 140853, 149253, 4652, 17049, 118103, 68745, 3301, 244343, 96935, 193805, 161016,
    132205, 309160, 304548, 30243, 131179, 365473, 18044, 139159, 267173, 84099, 181620, 302684,
    84142, 252963, 388284, 302572, 305021, 181201, 36853, 72741, 309258, 140588, 149439, 408432,
    387577, 396706, 391195, 327446, 351128, 86237, 394453, 374665, 268845, 195509, 237241, 123989,
    171622, 255020, 118518, 191054, 213262, 248082, 106024, 247881, 309407, 218798, 428069, 86571,
    255356, 372653, 424017, 295621, 309488, 383652, 145601, 213569, 19462, 305579, 428153, 365784,
    311749, 182661, 383820, 240849, 62666, 392167, 358180, 6839, 87718, 274789, 377912, 230982,
    280949, 88058, 331399, 401239, 327926, 228650, 373764, 340425, 245328, 51410, 173241, 76061,
    231884, 405354, 399035, 339149, 311388, 241600, 163517, 353098, 405107, 303433, 90573, 59704,
    238425, 286457, 269289, 342340, 234502, 403576, 77101, 392775, 310048, 403636, 297744, 220726,
    77362, 166740, 310083, 386151, 359027, 25523, 92585, 249394, 345876, 216834, 216954, 138430,
    392012, 407467, 93000, 265872, 63580, 394115, 93011, 428566, 135955, 387078]
private theorem eq59c0 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 1, -1) (0, 1, 1)
  c59c0 = m59c0 := by decide +kernel
private noncomputable def c59c450 : List Nat := [100464,399574,26292,302903,26335,363815,382660]
private theorem eq59c450 : m59c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 1, -1) (0, 1,
  1) c59c450 = m59 := by decide +kernel
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, 1, -1) (0, 1, 1)
  (c59c0 ++ c59c450) = m59 := (fastChain eq59c0 eq59c450)
private noncomputable def c60 : List Nat :=
  [103007, 48129, 93980, 48814, 260642, 63109, 64679, 48881, 69773, 64150, 119, 260700, 129667,
    34579, 61602, 199411, 107815, 10229, 163755, 195232, 27032, 78877, 26932, 160747, 196408,
    150292, 247741, 281602, 123253, 150677, 266563, 100829, 269858, 94218, 129714, 260720, 235671,
    259177, 109217, 68492, 95054, 179239, 27756, 68228, 70043, 235288, 221058, 27584, 49367,
    37728, 269896, 269914, 80124, 39062, 94206, 53607, 221967, 79423, 189115, 28210, 115765,
    61735, 222009, 268021, 10493, 94472, 199475, 27519, 70584, 49897, 80098, 158081, 205710,
    53891, 311103, 44101, 12076, 319312, 46345, 14106, 116401, 402665, 384833, 40350, 152803,
    309205, 335682, 285457, 64486, 45856, 29250, 38106, 150966, 229067, 107971, 79950, 193873,
    105249, 272175, 44813, 260858, 266594, 127491, 12623, 299174, 222726, 222765, 12743, 177013,
    179389, 67346, 35342, 115001, 243635, 66440, 201031, 169692, 359979, 361552, 44176, 163601,
    71929, 82327, 277903, 110054, 212459, 180898, 73364, 170040, 190383, 140391, 50792, 50855,
    40305, 294790, 61948, 72538, 15434, 267875, 270407, 267062, 390701, 4697, 255837, 143564,
    152733, 294887, 320127, 137604, 85850, 105175, 200668, 14687, 110359, 220439, 282714, 208335,
    309418, 323084, 251200, 274399, 138136, 128036, 191801, 356764, 22578, 421160, 311406, 155981,
    33802, 204358, 122320, 204547, 378678, 363703, 246970, 142660, 26313, 26504]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [285615, 69620, 48129, 48800, 93980, 34390, 260660, 27279, 63074, 78953, 94307, 285435, 300223,
    108347, 27065, 100829, 26932, 27305, 150254, 199415, 107785, 93999, 79051, 64539, 27129,
    150292, 27621, 108279, 266563, 63178, 10493, 777, 205456, 357740, 259572, 221963, 260775,
    302465, 308852, 53605, 49367, 293813, 11188, 136344, 68492, 49897, 11498, 963, 189497, 298966,
    107116, 123199, 123201, 68512, 104232, 170672, 26643, 294025, 38106, 28210, 49641, 11426,
    129907, 49663, 125213, 150433, 319312, 180310, 81245, 359706, 164119, 286872, 40742, 331070,
    242423, 247191, 117640, 206028, 16999, 4685, 311466, 65624, 294889, 198418, 45856, 54059,
    115756, 42733, 39515, 39123, 80098, 158212, 112542, 79622, 112331, 39144, 101629, 260858,
    258403, 112060, 28746, 198648, 2520, 12743, 3861, 286929, 357358, 13588, 67346, 35342, 243584,
    185851, 351859, 54542, 142235, 108401, 17808, 36343, 348615, 140295, 304085, 287890, 195851,
    117543, 113145, 412965, 50792, 294596, 255923, 65152, 31375, 194231, 334337, 69058, 15656,
    310263, 152803, 138820, 152840, 248030, 30512, 85520, 335682, 199991, 208335, 177499, 250771,
    287013, 273926, 417810, 402726, 148058, 182243, 325887, 323084, 323412, 396912, 349243,
    325976, 58663, 423746, 296902, 75917, 283756, 337837, 372306, 241755, 155837, 9722, 122320,
    277223, 290732, 61541]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [69620, 48800, 260642, 34390, 103066, 129667, 26932, 78953, 34535, 69773, 27163, 94307, 285435,
    61675, 27065, 300223, 94206, 199415, 100829, 115383, 376, 195232, 93999, 61602, 79051, 64150,
    27129, 64539, 150292, 193384, 11498, 259572, 63178, 70043, 49367, 95054, 11768, 27621, 302465,
    148657, 49897, 115765, 179239, 70430, 221058, 221967, 27519, 128627, 28210, 53987, 136344,
    150605, 189497, 198418, 64486, 53605, 266577, 123201, 107971, 80446, 54030, 258403, 140596,
    164119, 14106, 85520, 79423, 742, 107116, 70584, 266850, 294025, 1168, 61735, 105249, 53891,
    12059, 109461, 80124, 319312, 42595, 142842, 322490, 49177, 46345, 71929, 286872, 348615,
    294507, 126160, 152470, 40305, 267875, 206028, 390701, 105691, 294889, 320127, 162343, 85850,
    335682, 153613, 143741, 45856, 104428, 35413, 35826, 150966, 229067, 79936, 79622, 11426,
    208242, 44813, 260858, 44101, 112060, 317748, 28746, 198648, 299174, 136964, 247850, 2520,
    140073, 12743, 379809, 35342, 243584, 115001, 201014, 163862, 185851, 201031, 169692, 128791,
    201106, 82314, 277903, 142235, 108401, 36343, 151561, 140295, 117543, 190383, 84699, 255923,
    285731, 294790, 72538, 170458, 190229, 334337, 152803, 138820, 31640, 309207, 126374, 110359,
    220435, 131457, 62028, 285457, 63511, 223509, 199991, 208335, 113570, 287013, 248699, 148058,
    424012, 323084, 244793, 86830, 374744, 138136, 428516, 396912, 128036, 349243, 253703, 416555,
    423746, 173697, 155981, 121114, 41990, 179789, 321820, 420601, 122320, 308256, 258320]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [69620, 315675, 48129, 63074, 63109, 34390, 93980, 119, 69775, 64679, 94307, 129667, 150254,
    27065, 300223, 27032, 27279, 108347, 10229, 27007, 27305, 79051, 34454, 160747, 107815, 45917,
    266563, 26643, 78941, 193348, 34617, 259177, 68492, 11188, 269858, 196408, 68228, 199411,
    221963, 49367, 10493, 26934, 27500, 100975, 49347, 112331, 199475, 294025, 28210, 123253,
    269914, 27756, 270384, 94206, 222490, 27519, 79423, 269896, 123201, 11413, 311103, 12076,
    235288, 198439, 150433, 39062, 104232, 140596, 3861, 94472, 70576, 54059, 80098, 123199,
    11498, 193873, 68512, 125213, 180310, 200054, 322490, 243635, 185851, 131764, 83250, 412965,
    36675, 282714, 64486, 29250, 35869, 70903, 39519, 158212, 158081, 125762, 49627, 49641,
    205710, 70575, 11426, 105249, 101629, 272175, 129907, 49663, 12615, 12743, 38003, 177013,
    67346, 361552, 348615, 261109, 229110, 242423, 212459, 247191, 117543, 180898, 244046, 255923,
    65152, 294790, 72538, 15460, 255837, 169292, 69058, 320127, 152803, 309205, 152840, 30512,
    208335, 396031, 287013, 86119, 273926, 410822, 309418, 334681, 138136, 134048, 74672, 423219,
    396912, 58663, 211281, 22586, 421160, 241755, 350347, 204358, 210494, 122320, 277223, 204547,
    366841]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [267832, 48129, 63074, 100625, 26643, 26680, 68214, 42612, 27032, 111810, 69329, 78838, 78879,
    69703, 269858, 48467, 100674, 199445, 38818, 68989, 66926, 108738, 107032, 214, 38899, 260699,
    178922, 49327, 34770, 38954, 196408, 35175, 293775, 69943, 78998, 10374, 27172, 38890, 303749,
    157779, 300223, 49258, 94433, 68251, 94472, 94843, 268014, 69931, 128600, 161484, 45917,
    27500, 136241, 52791, 10524, 157913, 279261, 243124, 10810, 109302, 79470, 211467, 64636,
    189250, 79344, 217547, 180220, 663, 11216, 79588, 199475, 70126, 79448, 129907, 303864, 79733,
    35021, 12182, 29250, 11831, 266652, 142085, 127277, 124887, 46069, 261051, 1777, 64127, 94742,
    150576, 266563, 45945, 316023, 42803, 125213, 46012, 150433, 107255, 161357, 125168, 71507,
    272175, 287445, 112221, 268246, 1595, 49600, 49627, 196143, 71009, 104621, 260858, 311103,
    1745, 35040, 80098, 70514, 300561, 279569, 28377, 150828, 125762, 48906, 70575, 35404, 95119,
    147419, 123201, 193873, 123253, 49663, 64956, 66471, 68379, 80404, 12076, 49859, 68512, 39144,
    68464, 136324, 97338, 163822, 104759, 70685, 12207, 44604, 108756, 1838, 1345, 123182, 266625,
    280393, 208830, 267852, 189323, 378831, 255868, 239624, 180557, 201581, 124638, 81828, 255879,
    45462, 330281, 243714, 196167, 71760, 311545, 95902, 229354, 29814, 381186, 1298, 243341,
    116032, 3783, 64821, 288089, 200054, 140223, 170697, 205724, 38197, 310873, 364375, 292301,
    299349, 179325, 250254, 261536, 201007, 54134, 261165, 271553, 116285, 198237, 54871, 199250,
    300431, 268319, 175822, 188439, 272796, 128841, 240971, 170180, 97604, 38036, 129331, 360297,
    61919, 130492, 17808, 164188, 261109, 96596, 404887, 35669, 130229, 123693, 159161, 130244,
    72150, 229110, 131609, 36424, 309002, 140372, 378843, 293273, 40919, 97945, 170844, 74474,
    144024, 36480, 117741, 248956, 153325, 351942, 137334, 72538, 372518, 36601, 222684, 36761,
    179397, 416298, 217904, 317739, 16064, 16088, 36814, 195825, 351075, 321270, 85592, 38154,
    80676, 67080, 261141, 116180, 221120, 217940, 2646, 321350, 208884, 211695, 185783, 343373,
    321164, 243991, 279603, 209151, 161876, 338081, 169728, 198578, 29782, 327305, 201200, 243782,
    140136, 248940, 48355, 371265, 291572, 181302, 12497, 80850, 54944, 101903, 67483, 143150,
    142987, 130512, 405698, 29913, 143193, 243839, 143818, 84505, 167140, 176105, 188449, 282539,
    304406, 101968, 29949, 282450, 212264, 72393, 304747, 212315, 102070, 153219, 291373, 270167,
    127326, 143319, 340993, 153239, 281685, 162219, 82636, 343410, 40286, 236850, 414038, 55072,
    140434, 253922, 31325, 15460, 294609, 3255, 117029, 84848, 130986, 288325, 244101, 110196,
    30156, 218364, 304859, 284910, 261709, 47007, 403201, 132316, 167233, 69058, 301997, 56127,
    278212, 327313, 196665, 309234, 331549, 250558, 381661, 144466, 199975, 201420, 148704,
    327355, 150725, 380110, 130344, 239614, 250195, 2614, 175867, 189283, 69466, 211819, 30884,
    38031, 291522, 158555, 291339, 71407, 109546, 148997, 242289, 261300, 72210, 226601, 272905,
    108998, 170765, 46868, 293484, 176088, 152281, 95615, 300462, 107414, 356832, 228277, 138788,
    102123, 73451, 125872, 112488, 180987, 113198, 15342, 30039, 125982, 161972, 14517, 17030,
    229596, 35737, 209254, 280519, 294631, 385072, 346549, 369568, 29044, 229743, 36623, 250538,
    3422, 140486, 83707, 143539, 304589, 206692, 98166, 365473, 178166, 190261, 326690, 188375,
    273556, 175996, 346288, 153488, 103818, 107330, 270082, 273379, 228397, 97838, 198592]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [218296, 16670, 73797, 211015, 56437, 98221, 83847, 15903, 290275, 317882, 305082, 367243,
    362237, 132802, 188580, 305127, 141095, 380310, 149986, 196719, 287265, 300741, 86031, 390727,
    190771, 196754, 268780, 365586, 396744, 86223, 137858, 259788, 310345, 337989, 253786, 256123,
    322871, 86356, 282903, 144934, 322920, 244543, 18652, 98692, 113857, 372590, 405822, 5894,
    368614, 244607, 365625, 373626, 106022, 365668, 383617, 188628, 240829, 86630, 309418, 417760,
    255079, 56913, 113989, 428630, 395712, 133424, 247386, 395696, 381732, 133460, 114004, 133486,
    285024, 369679, 415996, 202017, 202093, 65877, 86993, 360322, 344555, 6527, 133613, 211223,
    19572, 344594, 360227, 171900, 305645, 422142, 414106, 271752, 98728, 126516, 398317, 274526,
    145879, 274548, 398777, 87269, 145990, 202357, 263247, 405870, 114231, 202473, 260114, 323244,
    51276, 188124, 392215, 227157, 167692, 306044, 287078, 179973, 423219, 368957, 20708, 153728,
    98938, 320897, 274892, 283387, 405886, 224509, 20910, 199003, 428648, 291073, 341658, 323522,
    323547, 405915, 57879, 388453, 191683, 176888, 75094, 288953, 167792, 166868, 7160, 7180,
    296497, 323686, 106290, 364581, 38640, 315351, 67784, 110749, 379946, 296574, 345063, 371189,
    88527, 400704, 365951, 7547, 256890, 259442, 168994, 269214, 414812, 252080, 363065, 21819,
    385616, 406034, 379981, 356040, 256991, 411439, 88976, 89054, 360658, 33099, 347088, 296698,
    58776, 359817, 406078, 22073, 306585, 22123, 41821, 22147, 126729, 290499, 89232, 155135,
    368507, 22686, 339083, 173416, 320970, 228714, 399035, 378185, 397132, 406151, 406173, 318472,
    380723, 406184, 286397, 406193, 363300, 414378, 22878, 90126, 228743, 324315, 351293, 309971,
    315910, 406215, 342036, 411567, 419799, 76611, 173867, 405115, 59576, 389667, 264429, 90492,
    269244, 312103, 413997, 353148, 173952, 384025, 360918, 396502, 318554, 342203, 192814,
    197125, 270529, 373118, 162708, 371750, 203538, 410391, 59876, 284098, 386887, 232070, 349665,
    66014, 246262, 290558, 23959, 318746, 276545, 414533, 177216, 121261, 91163, 216047, 318795,
    47731, 393358, 342465, 399930, 324474, 264938, 134072, 234628, 91809, 396284, 278746, 168162,
    406273, 100123, 286564, 128407, 124283, 77799, 406296, 428670, 390141, 24880, 91996, 413930,
    302268, 174930, 122029, 336891, 412424, 280267, 257880, 78104, 277133, 363565, 122062, 403851,
    232768, 325485, 227614, 269420, 406306, 142575, 386167, 326849, 265485, 406328, 238824,
    350052, 277162, 246714, 78278, 232830, 366587, 374100, 375180, 45119, 92564, 373735, 386149,
    204488, 175101, 160361, 204547, 204572, 381581, 366706, 265671, 345906, 216915, 61071, 141682,
    334550, 66163, 345948, 234784, 370456, 308356, 428681, 366841, 290750, 48019, 359169, 62898,
    141745, 383172, 93000, 285952, 100293, 394115, 93029, 34089, 106849, 329346, 308536, 314737,
    157379, 406391, 337346, 387055, 329374, 239226, 149839, 141797, 138582, 122649, 62977, 405657,
    208444, 126901, 298630, 329491, 378107, 26186, 205085, 406436]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65c0 : List Nat :=
  [298897, 53386, 110, 260642, 48122, 34508, 34412, 37546, 199401, 303695, 148648, 43588, 27065,
    267998, 208149, 42562, 79014, 38836, 27098, 148, 157865, 161794, 61567, 10229, 64478, 150254,
    10086, 310428, 26889, 26824, 34454, 27291, 142053, 235264, 124430, 314909, 68228, 157872,
    157800, 69775, 437, 94334, 79158, 123094, 48500, 10277, 94138, 129136, 125518, 69988, 42845,
    193348, 27487, 115582, 311055, 250099, 45882, 277845, 39244, 79795, 39375, 287350, 10883,
    178757, 34734, 353852, 43696, 142105, 632, 300176, 161397, 61658, 150555, 38875, 293786,
    53645, 64589, 355267, 43800, 43815, 49393, 10493, 107830, 298967, 158081, 299111, 101621,
    70626, 53714, 364358, 139996, 103079, 125582, 115475, 49453, 195254, 855, 312840, 11929,
    233569, 94886, 125481, 10933, 70708, 150860, 5301, 39882, 163789, 49984, 150574, 247966,
    48484, 233587, 286005, 142831, 150866, 79622, 27521, 63696, 39062, 11758, 95280, 139036,
    28494, 39122, 53784, 48593, 34889, 35217, 115765, 109995, 80422, 95567, 142763, 235418, 71716,
    38355, 226959, 64759, 267660, 35892, 260948, 293911, 34860, 61743, 68538, 271383, 187055,
    158949, 46049, 12634, 247118, 196508, 312055, 383290, 3954, 35549, 36258, 312191, 272475,
    267051, 244213, 223317, 16474, 196607, 83147, 102004, 30088, 267092, 50220, 279393, 153468,
    199940, 70584, 103281, 70659, 35413, 115791, 39519, 107955, 205710, 124514, 11413, 142801,
    272425, 11426, 54043, 205875, 12263, 369330, 250130, 81011, 1929, 206262, 272604, 286920,
    39931, 252776, 151275, 179379, 54257, 180353, 151078, 160825, 3976, 189739, 166322, 4107,
    82280, 39614, 220804, 130474, 400903, 143093, 53021, 63748, 209178, 291356, 72164, 14283,
    272995, 217725, 164520, 36438, 247191, 143210, 236768, 181650, 302366, 16531, 187789, 180898,
    273069, 170861, 113180, 248967, 377575, 346779, 250676, 30109, 130968, 337629, 139502, 15503,
    4663, 159435, 110223, 261689, 152641, 17205, 30243, 98140, 218127, 152723, 273529, 294900,
    36688, 85187, 124977, 325753, 29138, 177445, 137527, 98255, 164407, 132589, 17465, 230029,
    30430, 187832, 31831, 260840, 1168, 320588, 196084, 293027, 61788, 158126, 160808, 105324,
    13429, 136515, 312876, 193899, 222043, 123546, 130328, 29359, 209432, 217750, 3800, 97367,
    223140, 286897, 142904, 272566, 335537, 2552, 280907, 206374, 340629, 28873, 272741, 82878,
    220484, 281503, 2124, 82077, 54405, 71828, 13078, 199876, 272779, 44180, 163615, 104716,
    351858, 270767, 71929, 167118, 152190, 320037, 130018, 130195, 136509, 212459, 152236, 40145,
    286676, 130601, 15041, 186708, 73322, 102038, 110138, 130740, 226906, 112776, 226922, 46456,
    65128, 300137, 241250, 40953, 73664, 259273, 222278, 15325, 36542, 407634, 151724, 252889,
    137385, 359349, 229562, 140853, 270957, 198245, 301966, 164338, 331724, 288238, 56055, 338284,
    287464, 36675, 266819, 31640, 309220, 211149, 303202, 140947, 31727, 51138, 144432, 98306,
    317822, 187543, 406856, 199290, 406836, 405773, 44389, 235762, 365689, 305347, 413768, 274209,
    6128, 6220, 191098, 142494, 317973, 87082, 288735, 344703, 415254, 330426, 211251, 352394,
    127981, 162437, 416060, 228542, 379083, 343164, 57903, 256753, 176297, 428691, 58146, 231226,
    428712, 186096, 37086, 374927, 67963, 361503, 33005, 363094, 367791, 337548, 428208, 165163,
    154879, 227381, 120389, 188923, 366101, 324185, 89788, 314034, 89820, 235067, 406774, 393176,
    245870, 59407, 184106, 371222, 428285, 346203, 37189, 345554, 292876, 193057, 346427, 276626,
    232334, 174434]
private theorem eq65c0 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -1, 3) (0, 1, 1)
  c65c0 = m65c0 := by decide +kernel
private noncomputable def c65c450 : List Nat :=
  [307648, 225656, 91791, 134260, 375933, 265598, 343677, 134945, 160373, 25523, 216834, 92856,
    298341, 335072, 66214, 329454, 406810, 205019, 125117, 93461]
private theorem eq65c450 : m65c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -1, 3) (0, 1,
  1) c65c450 = m65 := by decide +kernel
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -1, 3) (0, 1, 1)
  (c65c0 ++ c65c450) = m65 := (fastChain eq65c0 eq65c450)
private noncomputable def c66 : List Nat :=
  [34397, 103007, 52551, 9996, 87, 195205, 78771, 61593, 26912, 27241, 37599, 129714, 78946, 119,
    78850, 327, 100712, 34627, 34662, 139835, 129667, 10199, 140009, 48881, 44813, 52615, 42528,
    27861, 95037, 80134, 100745, 163755, 160766, 260720, 28463, 266404, 291497, 346691, 142739,
    270385, 94928, 104275, 277826, 11486, 48190, 80123, 299049, 208795, 934, 84371, 206544, 94092,
    126939, 221963, 211451, 168389, 303810, 299015, 38976, 208727, 80038, 108816, 160704, 167327,
    107363, 46402, 163420, 124960, 254991, 255312, 316690, 185936, 18015, 73663, 267062, 381634,
    128708, 44679, 124926, 1808, 226544, 70985, 221975, 288069, 344215, 45446, 293658, 229449,
    82327, 209557, 286221, 36383, 143750, 302325, 73370, 143980, 73517, 31297, 68745, 337419,
    334203, 361437, 253993, 218745, 201798, 191128, 414124, 425152, 88124, 267451, 21768, 183488,
    89113, 173527, 215361, 247524, 392012, 407779, 303598]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [26700, 79141, 49237, 94307, 93980, 26912, 260705, 327, 100757, 285435, 69798, 109196, 48229,
    94233, 48881, 123085, 277821, 114840, 26934, 26873, 239538, 250122, 126939, 100861, 115599,
    180234, 27584, 125499, 28463, 331052, 100811, 125597, 228017, 161495, 35854, 11562, 254648,
    221963, 285669, 266404, 11486, 125539, 53824, 291512, 70509, 1808, 208727, 177930, 185729,
    206490, 29680, 137061, 262206, 303119, 168389, 160796, 269616, 287241, 123191, 267678, 29626,
    96392, 292444, 272630, 46402, 81500, 201708, 73081, 302325, 280129, 46214, 31375, 362160,
    262180, 334203, 171002, 152882, 290845, 84028, 39215, 147232, 293950, 294015, 49883, 12288,
    1291, 11498, 161342, 28546, 221975, 189960, 65281, 81842, 52934, 293658, 81930, 308976,
    229449, 14047, 284706, 381627, 112460, 13143, 107363, 40742, 286221, 270110, 109754, 268581,
    397532, 127449, 131764, 153278, 18015, 55843, 73663, 357809, 118083, 31458, 118103, 62340,
    152663, 197515, 305042, 303299, 171362, 302688, 145178, 313300, 201798, 368398, 331990,
    428725, 312391, 248399, 124136, 334992, 256947, 428228, 347133, 173527, 367886, 238330,
    198057, 393220, 390461, 368255, 392012, 139240, 324834, 383336, 319250, 334895]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [103007, 195205, 260705, 93980, 61593, 26912, 37599, 78946, 327, 129714, 119, 195232, 123085,
    94307, 272225, 140009, 129667, 26934, 10968, 139835, 26952, 48881, 109196, 94092, 34662,
    69798, 239538, 126939, 27861, 28463, 142739, 299049, 163755, 260720, 266463, 281590, 177930,
    100745, 379745, 221963, 168389, 277826, 266404, 291497, 346691, 303810, 1538, 269896, 68508,
    70509, 934, 375420, 270110, 211451, 94928, 381634, 70893, 38976, 108816, 308903, 206544,
    201708, 254991, 255312, 316690, 280129, 262180, 84028, 261864, 368556, 70903, 49883, 128708,
    1291, 268143, 266543, 11201, 97350, 189960, 12358, 36205, 185792, 14774, 52934, 16397, 350417,
    229449, 266988, 35596, 292880, 82327, 209557, 373556, 124960, 268581, 167409, 365492, 261919,
    84483, 127449, 84522, 110117, 190083, 73370, 73517, 153278, 73663, 48651, 31297, 288120,
    334203, 54682, 229850, 361437, 233954, 322949, 293096, 191128, 191147, 202429, 219006, 414124,
    214424, 334992, 58331, 89113, 376724, 377380, 367886, 393220, 246336, 390461, 134451, 249394,
    392012, 395510, 419138]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [103007, 87, 195205, 79141, 94307, 93980, 37599, 48823, 260705, 78850, 78946, 79109, 34627,
    285435, 100757, 48229, 277821, 34662, 69798, 114840, 26873, 95037, 142739, 250122, 64458,
    109196, 100861, 115599, 27584, 38916, 104275, 100811, 260720, 331052, 381634, 11498, 70734,
    266543, 11562, 299049, 80134, 254648, 285669, 346691, 11486, 70961, 70509, 1808, 80123,
    185729, 29680, 206544, 81500, 152882, 262206, 168389, 266404, 228017, 103500, 53824, 115873,
    127420, 208727, 80038, 49130, 934, 96392, 292444, 82327, 107363, 46402, 163416, 201708,
    185936, 262180, 171002, 312238, 84028, 303119, 147236, 160796, 1291, 44679, 80579, 1614,
    221975, 160704, 208208, 288069, 308903, 65281, 272717, 45446, 293658, 81930, 308976, 229449,
    14047, 48339, 284706, 381627, 217678, 147382, 286221, 54940, 29858, 209607, 143750, 137061,
    127449, 73370, 143980, 18015, 357809, 118083, 14491, 200468, 31458, 362160, 62340, 132145,
    197515, 334203, 361437, 31707, 290845, 201798, 413134, 368398, 331998, 330508, 89113, 347133,
    376724, 275929, 173527, 215361, 380772, 367886, 353341, 225411, 390461, 104001, 134451,
    368255, 395510, 303598, 298576, 324834, 383336, 334895]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c70c0 : List Nat :=
  [53386, 69620, 93956, 34390, 69654, 93980, 34412, 26700, 94233, 69798, 27065, 208481, 205389,
    112086, 94307, 27279, 161794, 61567, 150254, 280297, 285435, 266347, 26920, 94340, 79127,
    125518, 42539, 114840, 42845, 10041, 437, 26877, 100757, 45784, 247945, 157804, 123094, 27305,
    142053, 129136, 10493, 26932, 272, 10326, 157872, 69988, 34454, 123085, 27116, 104268, 61694,
    28721, 109372, 150320, 79575, 293786, 28463, 125539, 368879, 80589, 42869, 129461, 179930,
    49347, 303119, 94974, 125597, 208676, 115599, 101629, 369008, 142105, 139922, 308852, 335484,
    34734, 267678, 79795, 112196, 11716, 100811, 221963, 287350, 11486, 150860, 281633, 129877,
    236317, 291318, 217561, 250122, 39477, 260736, 186663, 11011, 291512, 70509, 115918, 27558,
    27584, 43640, 208137, 185756, 128750, 147438, 150513, 279841, 180310, 139036, 161495, 267660,
    35854, 1291, 54043, 115720, 163760, 169247, 28429, 1233, 150574, 94675, 233569, 46049, 285669,
    79396, 100861, 161408, 210949, 45385, 28284, 129789, 286929, 35884, 70920, 35217, 70708,
    12323, 1808, 160808, 163779, 28435, 29410, 3872, 211632, 292181, 52934, 270212, 31297, 294015,
    39123, 240980, 112525, 103507, 1168, 46125, 49641, 11498, 112310, 71079, 3720, 46129, 266880,
    375439, 222769, 259701, 111367, 29546, 68653, 270787, 189739, 64182, 292444, 109754, 242423,
    84577, 372248, 259273, 68715, 285750, 262206, 153468, 261864, 70584, 260840, 269616, 49883,
    112277, 80620, 123199, 11708, 63212, 68390, 49393, 185729, 105324, 193507, 312876, 124548,
    189960, 62112, 29380, 198648, 197464, 286897, 206262, 286920, 130434, 294420, 81245, 151078,
    3954, 249739, 185851, 13941, 209104, 311131, 55668, 284706, 35615, 104716, 82351, 83025,
    43075, 40742, 169781, 286221, 169939, 291356, 291593, 116429, 258506, 125828, 14283, 151612,
    310891, 397532, 40149, 291009, 140658, 256093, 130633, 73311, 186708, 85624, 142346, 131764,
    163467, 180947, 241250, 66560, 41037, 29994, 46214, 53114, 212550, 374438, 187800, 31290,
    317697, 125960, 4491, 132039, 4621, 4661, 167192, 147800, 301966, 55892, 334863, 62340,
    279927, 169294, 153333, 152663, 364405, 273212, 144231, 319507, 334203, 362013, 177445,
    152882, 271590, 140946, 36797, 31765, 331408, 132652, 252943, 287241, 320578, 163837, 150866,
    61788, 95515, 64811, 13429, 46154, 302506, 103562, 379418, 180808, 49152, 293658, 103604,
    29597, 125806, 68613, 198217, 220484, 13924, 236532, 239577, 54405, 199876, 116396, 322573,
    71913, 314998, 83019, 209525, 233709, 312863, 43089, 320037, 110068, 116770, 209178, 350453,
    55705, 54965, 277955, 266781, 72164, 372237, 262312, 262321, 247191, 40812, 130663, 159223,
    107398, 153192, 170011, 244255, 55767, 83375, 280129, 96827, 16724, 317689, 140405, 73480,
    84733, 193747, 166045, 153278, 82651, 281045, 357809, 291671, 83599, 65576, 243926, 139502,
    15506, 118103, 362160, 320180, 48311, 143511, 212370, 291693, 132219, 164338, 50250, 309205,
    36688, 178357, 105765, 305042, 262180, 309068, 31657, 31707, 164407, 17465, 136910, 144461,
    230029, 303299, 278232, 144590, 305060, 262416, 415912, 197757, 230122, 380083, 320225,
    392706, 325834, 428739, 118376, 213094, 343500, 244503, 405693, 288549, 182114, 425518,
    341462, 18996, 313300, 282972, 426777, 310621, 6228, 19226, 413471, 142494, 335936, 413134,
    368398, 288718, 315308, 331990, 188717, 428725, 211251, 194748, 374780, 332339, 228624,
    372833, 407146, 129275, 124136, 183083, 335000, 395233, 395976, 168710, 108601, 374927,
    385599, 423269, 327977, 291899, 348102]
private theorem eq70c0 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -3, 1) (0, 1, 1)
  c70c0 = m70c0 := by decide +kernel
private noncomputable def c70c450 : List Nat :=
  [340824, 402426, 173132, 386805, 120326, 285832, 120359, 324185, 90065, 417975, 155578, 342152,
    413284, 259474, 110990, 417568, 413552, 76846, 155801, 405569, 33603, 184703, 425313, 184823,
    297588, 408193, 387934, 284208, 390461, 47895, 319872, 307985, 33823, 52143, 48781, 368255,
    278951, 216964, 366874, 157227, 239134, 386403, 329339, 404786, 122583, 319250, 61316, 350227]
private theorem eq70c450 : m70c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -3, 1) (0, 1,
  1) c70c450 = m70 := by decide +kernel
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -3, 1) (0, 1, 1)
  (c70c0 ++ c70c450) = m70 := (fastChain eq70c0 eq70c450)
private noncomputable def c71 : List Nat :=
  [260642, 34508, 78771, 110, 34711, 303695, 37546, 199401, 43588, 38836, 48500, 103114, 27098,
    277821, 125499, 193348, 148, 79072, 26889, 126939, 10086, 286005, 78976, 94159, 53480, 235130,
    11293, 34911, 247966, 69775, 115582, 53645, 53547, 248573, 1762, 115767, 27521, 43696, 250099,
    125582, 35413, 279596, 205710, 198633, 95567, 70626, 28143, 115840, 259583, 233587, 293496,
    400903, 272995, 73664, 94334, 161397, 103500, 142831, 115791, 260948, 48593, 70961, 272425,
    5301, 52897, 11446, 104820, 2863, 152190, 212459, 378436, 15325, 36542, 315037, 17205, 98136,
    85187, 28494, 35892, 34889, 196084, 61735, 66985, 44763, 49984, 260908, 142763, 177930,
    209432, 12634, 3901, 140236, 39931, 206374, 54257, 194063, 16399, 338074, 311499, 71336,
    82158, 272779, 14047, 82280, 152236, 286676, 131618, 284754, 302325, 127449, 187789, 226906,
    279651, 40953, 185989, 74538, 16953, 4652, 31458, 152641, 132145, 144186, 331724, 287464,
    294900, 393438, 124977, 325753, 303202, 144432, 406856, 44389, 145178, 6220, 425139, 110498,
    352394, 346840, 306115, 248399, 362954, 176297, 58146, 162564, 281186, 428208, 59448, 184106,
    232659, 375933, 175310, 125117, 334895]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [49209, 100622, 69645, 34371, 266319, 43582, 78771, 66782, 92, 78787, 43590, 150, 100640,
    161231, 34695, 79060, 198633, 94069, 161321, 287370, 34663, 388, 233542, 128479, 160733,
    125499, 103114, 248573, 27521, 252757, 79051, 28694, 28574, 260888, 272294, 312146, 158377,
    261037, 28086, 12015, 63697, 66985, 289945, 63726, 104820, 116261, 95582, 71336, 201158,
    127449, 78850, 94159, 94330, 160757, 186644, 303813, 28063, 125647, 70843, 12028, 111868,
    229295, 378297, 300374, 56286, 54390, 150071, 140190, 244012, 44852, 217829, 177058, 14441,
    194179, 74453, 16953, 105625, 243961, 217893, 309142, 85187, 38476, 109040, 212426, 85370,
    304631, 332280, 346840, 20611, 248399, 87953, 172330, 183144, 224808, 369887, 306592, 163517,
    219589, 284476]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [49209, 26616, 266319, 34371, 110, 260642, 43582, 37546, 92, 43588, 150, 160733, 100640, 44610,
    286005, 126939, 233542, 38836, 242111, 388, 37697, 198633, 34663, 125582, 53547, 279596,
    27521, 95567, 34911, 94092, 79051, 28365, 205710, 28574, 260888, 10968, 11454, 2927, 10086,
    168389, 294025, 158369, 261037, 70626, 28143, 233587, 116261, 95582, 186446, 303813, 28063,
    48593, 95122, 70843, 66985, 38126, 5301, 12082, 49984, 260908, 95280, 357358, 29643, 54390,
    72980, 164096, 82280, 201158, 331070, 44852, 36386, 217829, 15041, 127449, 159204, 117640,
    194179, 74453, 16953, 105625, 117819, 217893, 309142, 30243, 38476, 132589, 85370, 16107,
    176297, 191935, 179153, 428375, 224808, 428208, 163517, 292362, 382347]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [49209, 100622, 69645, 34371, 266319, 34508, 78771, 43590, 48500, 37546, 303695, 27098, 10086,
    233542, 125499, 103114, 94863, 161321, 277821, 198633, 247966, 69775, 34663, 286005, 248573,
    27521, 95567, 252757, 624, 186644, 312146, 293973, 259583, 233587, 63726, 293496, 161397,
    103500, 270040, 70961, 115767, 136610, 66985, 103376, 52897, 11758, 104820, 116261, 309142,
    94159, 303813, 97315, 34889, 1762, 95232, 70843, 12028, 63697, 44763, 5301, 70626, 287370,
    95280, 280889, 71234, 338074, 82035, 54390, 71336, 82158, 272779, 14047, 286188, 286676,
    284754, 187789, 226906, 239696, 378436, 147751, 56396, 167503, 16953, 72596, 17109, 315037,
    82698, 294900, 85187, 40409, 325753, 54698, 144432, 346840, 20615, 296239, 248399, 183144,
    224808, 428208, 324196, 393203, 184349, 425211, 390245, 219589, 232659, 413645, 284256,
    291212, 185455, 284476, 146814, 351458]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c75c0 : List Nat :=
  [26616, 53386, 93956, 110, 260642, 93980, 37546, 26700, 43588, 49237, 157865, 161794, 26912,
    150254, 94092, 125518, 10229, 235264, 94307, 126939, 26934, 10027, 150, 38836, 44610, 109196,
    193348, 34454, 286005, 123085, 68228, 437, 388, 124430, 100757, 27065, 272, 43696, 10086,
    27291, 94330, 242111, 10493, 27098, 69775, 27279, 293786, 239538, 42869, 369008, 27663,
    125597, 277845, 10968, 79562, 310434, 115767, 330900, 233569, 27487, 104268, 180205, 221963,
    28463, 279596, 34911, 279841, 259177, 368878, 11716, 125539, 53547, 300176, 61658, 319303,
    312840, 108830, 39473, 94974, 125582, 5301, 79795, 45932, 94866, 375420, 11446, 402492, 10883,
    150860, 68538, 142763, 873, 287350, 168389, 28494, 115791, 368556, 101629, 70626, 285669,
    100861, 115475, 161495, 1291, 70509, 12082, 177930, 233587, 95280, 35854, 35892, 112525,
    260948, 34860, 150866, 49641, 205710, 109995, 142801, 105249, 260908, 28429, 312055, 343706,
    30088, 271590, 211451, 35413, 39519, 49883, 123199, 95567, 163779, 28284, 111868, 28143,
    266880, 109670, 272717, 1929, 201595, 286929, 3901, 294420, 14774, 29626, 3954, 66438, 270787,
    169696, 292444, 39614, 129473, 212459, 153278, 73664, 259273, 29994, 374438, 180681, 4621,
    152663, 317822, 261868, 62488, 103281, 68492, 269616, 158195, 377870, 12288, 124514, 48926,
    272425, 38126, 53917, 107269, 105314, 189960, 197464, 12358, 142904, 2484, 140236, 357358,
    180481, 29546, 81245, 54257, 151078, 103636, 2754, 3976, 189731, 311499, 308976, 54405, 13992,
    266988, 166322, 351858, 43089, 40742, 130474, 152190, 348615, 209178, 292465, 14281, 152236,
    397532, 159180, 73237, 73311, 127076, 127449, 196607, 290076, 84577, 279386, 280129, 279651,
    105009, 46214, 270212, 285750, 14470, 105609, 117819, 15447, 139502, 4652, 4663, 362160, 4869,
    17205, 267134, 335415, 30243, 218127, 152723, 179591, 201385, 262180, 362013, 83876, 177445,
    187526, 144359, 31727, 199940, 84028, 303299, 153526, 48679, 186054, 70584, 294015, 210949,
    63302, 46715, 29328, 250168, 169867, 36205, 67346, 280907, 52934, 109506, 206374, 293658,
    177312, 194063, 28873, 82077, 2863, 71828, 35596, 13143, 136589, 277955, 36414, 117478,
    164520, 15041, 247191, 73267, 195851, 14421, 110117, 241232, 131764, 282656, 211970, 65095,
    65110, 73480, 312701, 50870, 55843, 243917, 65152, 344115, 36542, 252889, 357809, 55126,
    83599, 31354, 229562, 65599, 140853, 113307, 118103, 194261, 3301, 301966, 96935, 48311,
    279927, 270591, 166395, 164338, 218102, 149291, 309205, 36688, 309220, 305042, 51115, 31707,
    143615, 303202, 143619, 51138, 218464, 299997, 65274, 98306, 230029, 200635, 16061, 181756,
    421516, 212792, 262416, 406856, 171362, 391195, 18371, 18415, 86087, 380083, 144775, 381687,
    325834, 352152, 123989, 118476, 404103, 256193, 404126, 244649, 382955, 305347, 313300,
    392963, 201798, 133410, 425139, 295671, 404223, 145479, 413134, 269017, 397580, 19403, 202157,
    87076, 331990, 369161, 271716, 393461, 288788, 211251, 202414, 344810, 312375, 312391, 274835,
    127981, 44423, 224391, 74756, 228542, 311358, 231071, 214424, 106286, 176297, 335000, 75302,
    58331, 168710, 67963, 289131, 267498, 260241, 428208, 348102, 428228, 421718, 214706, 196962,
    154879, 386805, 155176, 285832, 120347, 420086, 331202, 120389, 416597, 22904, 280923, 59448,
    371230, 276107, 120992, 422447, 382347, 260498, 375933, 291181, 265598, 399445, 318998,
    249394, 33916, 375580, 403928, 392012, 366874, 157227, 188093, 92989, 425401, 66214, 343045,
    26120]
private theorem eq75c0 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -1, 1) (0, 1, 1)
  c75c0 = m75c0 := by decide +kernel
private noncomputable def c75c450 : List Nat := [377218,124310,125117,303605,61316,233357,93572]
private theorem eq75c450 : m75c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -1, 1) (0, 1,
  1) c75c450 = m75 := by decide +kernel
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -1, 1) (0, 1, 1)
  (c75c0 ++ c75c450) = m75 := (fastChain eq75c0 eq75c450)
private noncomputable def c76 : List Nat :=
  [298897, 52543, 43582, 34412, 34508, 119, 34937, 129667, 303695, 148648, 63109, 64478, 48881,
    272225, 157872, 26877, 140009, 327, 100745, 42562, 94138, 314909, 69798, 100937, 69370,
    123094, 10847, 27872, 49911, 11201, 150555, 61567, 78848, 26952, 129714, 260720, 250099,
    311035, 27861, 28574, 353852, 11929, 100946, 34662, 103273, 39062, 70430, 139996, 303810,
    161397, 269896, 269914, 235288, 247966, 310428, 142105, 53645, 291497, 64589, 10933, 299111,
    1808, 48839, 27151, 103079, 115418, 379745, 49453, 70893, 64759, 35918, 48593, 68508, 79635,
    39882, 54043, 1728, 53714, 293496, 272475, 38355, 83147, 16531, 188485, 31297, 143564, 98255,
    153468, 48500, 34734, 260840, 142831, 70659, 30701, 44016, 142175, 34889, 320588, 35217,
    196084, 160808, 38976, 13429, 103540, 29359, 223140, 208877, 335537, 39931, 179362, 179379,
    104846, 180361, 272741, 82878, 383290, 350417, 272779, 163615, 164096, 104716, 14059, 63748,
    116429, 223317, 272995, 137061, 212218, 284837, 73322, 187789, 110138, 175920, 181449, 68709,
    40350, 229535, 15325, 15503, 110223, 260315, 267092, 152641, 151893, 167544, 288238, 287464,
    294900, 124977, 97012, 132589, 164738, 147841, 17465, 210809, 126362, 187832, 274209, 142494,
    6354, 191128, 352394, 311340, 374927, 325172, 415448, 235067, 184106, 121162, 184640, 174434,
    342889, 92856, 168269, 239134, 374554, 406810, 205019, 205064]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [34317, 34390, 52543, 34412, 43582, 69620, 233542, 160733, 100640, 42539, 208481, 94233, 37629,
    10041, 266347, 61567, 69798, 79051, 45196, 26877, 199367, 42845, 27305, 298917, 100811,
    123094, 396007, 247945, 11201, 157800, 27151, 79127, 61694, 139922, 291318, 53641, 136373,
    179930, 303119, 142105, 186663, 161397, 115802, 11562, 291512, 28574, 54043, 129789, 27547,
    79396, 11486, 95122, 28365, 12323, 180310, 29410, 78769, 158369, 261037, 1168, 70843, 1808,
    112331, 160808, 42963, 53714, 94675, 104232, 292181, 103604, 2927, 282117, 244012, 44852,
    109754, 15194, 218021, 68715, 125962, 147800, 334863, 169294, 153333, 129136, 34734, 260840,
    28063, 294025, 125706, 70708, 61788, 66985, 281633, 198633, 1728, 68390, 128750, 268143,
    150574, 185729, 13429, 42979, 330343, 46154, 302506, 286920, 222769, 198217, 284706, 164096,
    104716, 255724, 272630, 209525, 136471, 169781, 320037, 169939, 116770, 291593, 272508,
    131618, 15030, 261585, 130663, 212218, 170011, 74453, 372249, 181424, 53114, 310245, 212550,
    54634, 31297, 273152, 118083, 411333, 291693, 105765, 124977, 262206, 153468, 186446, 97104,
    305060, 415912, 182028, 118376, 118541, 288549, 293323, 351165, 142494, 242525, 374780,
    332339, 385599, 327977, 340824, 351258, 324185, 51678, 328662, 423781, 184594, 184703, 297588,
    197232, 162878, 175257, 239134, 122583]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [34390, 100617, 52543, 100640, 119, 69620, 43582, 63109, 303693, 34937, 208481, 48881, 45196,
    266347, 37629, 94138, 160733, 10041, 327, 103105, 27305, 79051, 69972, 100937, 140009, 79219,
    11201, 78769, 10223, 42518, 293643, 311035, 28574, 115802, 78848, 69370, 34662, 26877, 53641,
    161397, 27151, 69796, 94914, 331053, 279277, 294025, 379745, 269896, 49911, 1808, 112331,
    80066, 100946, 310428, 49453, 11016, 64589, 70893, 70903, 35918, 12323, 269914, 235288, 11861,
    94675, 39062, 180310, 330343, 12634, 115418, 142175, 95122, 291512, 28365, 198633, 39874,
    1728, 42963, 104232, 130328, 217652, 198217, 350417, 130663, 316166, 40832, 239873, 97012,
    48500, 70659, 30701, 28063, 158369, 261037, 1168, 1405, 68508, 101593, 101072, 70843, 79635,
    11413, 72799, 66989, 38976, 68390, 13429, 198337, 208869, 104846, 164096, 14059, 351876,
    282117, 169781, 96535, 131618, 261585, 175920, 16684, 74453, 218021, 181449, 188487, 54634,
    15325, 31297, 273152, 206030, 15503, 309142, 287464, 294900, 124977, 186446, 213001, 118376,
    293323, 396793, 344379, 191128, 417780, 415106, 352394, 327977, 319756, 325172, 325113, 51678,
    370957, 23310, 423781, 121162, 184648, 178735, 345847, 175257, 168269, 239134]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [34390, 34412, 34508, 69620, 26824, 48881, 69798, 42539, 26889, 303695, 199401, 208481, 94233,
    142053, 266347, 37629, 310428, 26877, 61567, 10277, 10326, 42562, 42845, 157872, 27305,
    148648, 100811, 298917, 123094, 45882, 291512, 291318, 157800, 103273, 161397, 353852, 250122,
    396007, 303119, 115599, 299111, 54043, 11929, 139996, 27584, 53645, 49453, 1808, 27521, 28721,
    11562, 355267, 27547, 129136, 48500, 142105, 139036, 267660, 35217, 12323, 205875, 185729,
    12634, 292181, 293496, 262206, 43640, 11486, 64589, 70659, 48593, 287241, 10933, 112331,
    11426, 39882, 163760, 208727, 53714, 49393, 247966, 130328, 29380, 39931, 272475, 311131,
    169781, 109754, 272995, 286676, 181650, 40953, 68715, 15325, 248965, 110223, 261689, 169294,
    152641, 319507, 85187, 153468, 187832, 34734, 260840, 142831, 64759, 160796, 1168, 34889,
    320588, 70708, 196084, 267678, 49984, 12263, 150574, 13429, 136515, 209432, 46154, 200843,
    217750, 223140, 302506, 206262, 286920, 252776, 49152, 340629, 272741, 82878, 198217, 220484,
    96392, 272779, 284706, 104716, 209525, 267051, 320037, 169939, 291593, 116429, 291009, 261585,
    130633, 187789, 74453, 212550, 74538, 188485, 31297, 291671, 118083, 167192, 287464, 294900,
    105765, 334203, 124977, 309068, 325753, 152882, 98255, 140947, 132589, 17465, 317716, 305060,
    44389, 293323, 145178, 6220, 171723, 142494, 368398, 352394, 248399, 428691, 58146, 428712,
    395976, 374927, 165163, 324185, 184106, 51678, 238330, 198057, 37189, 197232, 308414, 239134,
    319250]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c80c0 : List Nat :=
  [100622, 78771, 69654, 34508, 93980, 34412, 37546, 26700, 78850, 26824, 199401, 10173, 43590,
    69798, 303695, 125518, 266347, 280297, 38836, 66377, 260705, 267998, 42845, 286005, 27098,
    193348, 48500, 114840, 26889, 103114, 61567, 49237, 285435, 64478, 94307, 26934, 100757,
    45733, 79014, 277821, 69775, 10086, 157872, 129136, 94159, 125499, 123094, 94334, 148, 48229,
    100811, 79141, 157800, 103079, 26873, 142053, 69988, 115582, 109250, 254648, 228017, 79795,
    266404, 115432, 3720, 79575, 11293, 115646, 139996, 27584, 303119, 53480, 624, 39215, 161397,
    115599, 101629, 235130, 11927, 142105, 53645, 100861, 139036, 353852, 364358, 298967, 11011,
    34734, 115765, 95037, 61658, 291318, 299049, 48484, 94607, 142831, 1762, 11498, 208727,
    250122, 280344, 42671, 259583, 11758, 185729, 233569, 233587, 285669, 1291, 80589, 70708,
    70509, 115918, 103376, 180234, 150574, 49393, 247966, 49130, 46049, 248573, 48593, 44679,
    34860, 70961, 11413, 80422, 5301, 39882, 115720, 205875, 312840, 272717, 71716, 28494, 1168,
    34889, 150860, 129989, 45385, 272425, 70626, 28284, 54043, 169247, 49984, 284635, 95280, 1929,
    29680, 137061, 143924, 11486, 70584, 103500, 267660, 35413, 53824, 53784, 45245, 115873,
    150866, 1808, 161342, 70734, 160808, 95567, 187055, 12634, 292181, 293496, 270787, 101356,
    311131, 292444, 244213, 38355, 143101, 286221, 291356, 272995, 16474, 280129, 300137, 279651,
    241250, 40953, 259273, 252889, 4621, 269616, 1372, 287241, 35217, 123191, 11708, 27521,
    163760, 28721, 147438, 130283, 13429, 193507, 369330, 250130, 124548, 208208, 286897, 65281,
    101696, 189709, 304376, 206262, 45446, 286920, 110014, 39931, 229427, 104820, 71257, 151078,
    3954, 211098, 96392, 189739, 285516, 82035, 308976, 229449, 187752, 82158, 272779, 14047,
    272630, 82280, 40703, 312863, 130474, 152190, 320037, 53021, 169939, 140270, 72164, 310891,
    212459, 40149, 195681, 291009, 36438, 247191, 290822, 302325, 83147, 102004, 187789, 180898,
    226906, 65067, 317689, 181418, 378436, 73664, 379431, 110175, 212550, 15325, 72596, 65576,
    139502, 31458, 167192, 118103, 126298, 110223, 362160, 17205, 364405, 152723, 294900, 31640,
    36688, 262180, 334203, 105152, 164407, 262206, 153468, 260840, 39519, 39122, 70922, 161408,
    320588, 196084, 61788, 61735, 44763, 52897, 105324, 312876, 209432, 46154, 217750, 97367,
    248877, 130434, 138770, 36225, 81842, 13629, 113005, 114991, 206374, 293658, 13704, 272741,
    44145, 220484, 249739, 3976, 13924, 71336, 54405, 284706, 381627, 104716, 351858, 217678,
    39614, 83025, 107363, 167118, 81500, 201708, 130506, 229375, 299500, 277955, 109754, 161953,
    151612, 397532, 286676, 284754, 186708, 163196, 110138, 273069, 406965, 83375, 16732, 140405,
    73480, 185976, 18015, 82651, 167503, 74538, 188485, 187800, 36542, 151724, 357809, 317697,
    359349, 14491, 4661, 270957, 15506, 131009, 301966, 62340, 288352, 152641, 132145, 152663,
    273212, 167544, 144186, 164338, 98136, 331724, 288238, 197515, 233670, 152767, 287464, 85187,
    271650, 40409, 325753, 171002, 290845, 303202, 36797, 132469, 17465, 144432, 199940, 84028,
    177473, 98306, 230029, 303299, 326383, 317716, 278232, 317860, 171266, 406856, 310327, 86252,
    118376, 213094, 244503, 144949, 171586, 145178, 320482, 305347, 313300, 315192, 201798,
    310621, 283023, 19191, 191098, 142494, 413134, 348966, 87082, 182404, 380412, 331958, 315308,
    310831, 331998, 188717, 428725, 352394, 376345, 20615, 374780, 421675, 332339, 306115, 248399,
    357600, 403274]
private theorem eq80c0 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -3, 3) (0, 1, 1)
  c80c0 = m80c0 := by decide +kernel
private noncomputable def c80c450 : List Nat :=
  [368718, 228608, 424323, 102630, 407146, 228650, 183083, 183144, 176297, 58146, 326433, 183153,
    428712, 395976, 162564, 256947, 183431, 337548, 192207, 368733, 428208, 165163, 194868,
    120389, 245807, 173527, 90065, 402884, 366181, 173681, 428762, 424408, 324347, 367886, 416953,
    173781, 364849, 399139, 8761, 377993, 155801, 405569, 365190, 384124, 428780, 99802, 297588,
    390461, 134260, 134423, 134517, 225895, 403834, 228866, 298041, 238749, 78246, 403904, 375933,
    134839, 25409, 291181, 149743, 135104, 368255, 185352, 386001, 175310, 139240]
private theorem eq80c450 : m80c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -3, 3) (0, 1,
  1) c80c450 = m80 := by decide +kernel
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-4, -3, 3) (0, 1, 1)
  (c80c0 ++ c80c450) = m80 := (fastChain eq80c0 eq80c450)
private noncomputable def c81 : List Nat :=
  [48105, 298897, 26623, 53386, 260642, 111, 79072, 48122, 87, 195205, 208149, 94138, 34627,
    124430, 64458, 94863, 48823, 39244, 150555, 314911, 78976, 27140, 10277, 34711, 27065, 34454,
    68228, 79109, 250099, 136261, 331586, 299111, 38916, 186652, 158095, 63696, 293786, 27189,
    300178, 10933, 79622, 163789, 127420, 855, 235418, 160704, 81011, 308903, 206544, 159435,
    218127, 70659, 35884, 35892, 49883, 44044, 260948, 44671, 43938, 12263, 221975, 39062, 180505,
    109498, 279331, 62260, 400903, 209178, 152236, 164520, 159238, 302366, 73326, 102025, 40867,
    113180, 180998, 267092, 218393, 315037, 56055, 229973, 346275, 211149, 31727, 317822, 391289,
    408468, 351142, 370746, 150190, 374232, 89788, 235065, 380772, 232923, 216832]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [69645, 69620, 205389, 94233, 27065, 112086, 150254, 42539, 208149, 10493, 161321, 27279, 27140,
    10326, 139922, 64458, 293786, 247945, 61694, 287350, 94863, 281633, 161794, 27189, 250099,
    368879, 163779, 163062, 314911, 53450, 45784, 104268, 28463, 43640, 303813, 136610, 11716,
    136261, 161495, 35854, 291512, 70843, 63697, 236317, 252757, 150598, 221053, 29410, 125836,
    123085, 94340, 186652, 260948, 103507, 125647, 70946, 95232, 112310, 129789, 369104, 293973,
    112933, 222769, 103604, 68653, 242423, 48635, 132039, 315037, 115506, 79396, 294015, 49883,
    39388, 97315, 80620, 12323, 28191, 12028, 168464, 1657, 176003, 127420, 1233, 104211, 63726,
    165853, 111367, 71234, 198217, 279331, 206490, 178784, 40742, 209178, 116429, 159238, 85624,
    131764, 181670, 170011, 68715, 46212, 281045, 125960, 334863, 132219, 83767, 261757, 290059,
    305060, 197757, 392706, 182028, 383544, 258533, 398693, 426777, 410822, 171723, 428784,
    335000, 168710, 224808, 89790, 114508, 184106, 198057, 289353, 59681, 76838, 59782, 425211,
    184823, 413645, 308050, 25175, 52183, 319023, 291212, 382851, 146814, 93042]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [260642, 298897, 53386, 110, 79072, 78976, 150254, 94233, 42539, 27065, 208149, 124430, 396007,
    64458, 42562, 43696, 247945, 10326, 293786, 94863, 161794, 10493, 10277, 114860, 61694,
    139922, 287350, 125582, 34711, 314911, 34454, 68228, 250099, 43640, 331586, 368879, 299111,
    163789, 11716, 312055, 28463, 161495, 35854, 291512, 123085, 79396, 300176, 49453, 115791,
    44044, 129789, 177930, 400903, 125828, 143750, 41051, 46214, 159435, 169294, 315037, 218127,
    294015, 35892, 49883, 12288, 260948, 205710, 11426, 42869, 104211, 355267, 235418, 189960,
    29380, 29410, 52934, 103604, 82874, 311499, 206490, 384889, 178784, 351639, 169763, 40742,
    209178, 152236, 164520, 85624, 131764, 84577, 302171, 40867, 84733, 125960, 140853, 3301,
    124977, 312238, 271590, 317822, 305060, 380083, 44389, 426777, 171723, 127981, 335000, 231226,
    168710, 428228, 89788, 428612, 59418, 184106, 198057, 59681, 184823, 225656, 91791, 413645,
    404748]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [48105, 298897, 26623, 53386, 111, 79072, 48126, 205389, 87, 94233, 42539, 208149, 34627, 64458,
    27140, 10277, 247945, 139922, 94863, 48823, 34711, 94218, 314911, 114860, 61694, 150598,
    78976, 38916, 79109, 27189, 250099, 331586, 136261, 303813, 368879, 150770, 369104, 150418,
    186652, 70843, 63697, 129789, 63726, 206544, 252797, 159435, 315037, 49883, 39388, 260948,
    97315, 70946, 43938, 112310, 168464, 127420, 104211, 180505, 415800, 29374, 29410, 3901,
    279331, 178784, 351639, 400903, 125836, 110098, 159238, 40867, 41051, 180998, 218393, 261757,
    346275, 211149, 18104, 305060, 408468, 398693, 310773, 426777, 410822, 171723, 150190, 409503,
    89790, 198057, 184823, 232923, 216832, 291212]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R05.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,7,7) (0,1,1) R05.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,5,5) (0,1,1) R05.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,7,5) (0,1,1) R05.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,5,7) (0,1,1) R05.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,3,3) (0,1,1) R05.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,3,3) (0,1,1) R05.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,1,1) (0,1,1) R05.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,3,1) (0,1,1) R05.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,1,3) (0,1,1) R05.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,1,1) (0,1,1) R05.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,7,3) (0,1,1) R05.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,5,1) (0,1,1) R05.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,7,1) (0,1,1) R05.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,5,3) (0,1,1) R05.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,3,1) (0,1,1) R05.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,3,7) (0,1,1) R05.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,1,5) (0,1,1) R05.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,3,5) (0,1,1) R05.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,1,7) (0,1,1) R05.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,1,3) (0,1,1) R05.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (2,5,5) (-2,1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-1,-1) (0,1,1) R05.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-3,-3) (0,1,1) R05.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-1,-3) (0,1,1) R05.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-3,-1) (0,1,1) R05.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,-1,-1) (0,1,1) R05.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-5,-5) (0,1,1) R05.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-7,-7) (0,1,1) R05.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-5,-7) (0,1,1) R05.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-7,-5) (0,1,1) R05.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,-3,-3) (0,1,1) R05.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-1,-5) (0,1,1) R05.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-3,-7) (0,1,1) R05.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-1,-7) (0,1,1) R05.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-3,-5) (0,1,1) R05.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,-1,-3) (0,1,1) R05.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-5,-1) (0,1,1) R05.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-7,-3) (0,1,1) R05.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-5,-3) (0,1,1) R05.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-7,-1) (0,1,1) R05.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,-3,-1) (0,1,1) R05.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (2,5,5) (-2,-1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,7,-1) (0,1,1) R05.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,5,-3) (0,1,1) R05.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,7,-3) (0,1,1) R05.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,5,-1) (0,1,1) R05.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,3,-1) (0,1,1) R05.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,3,-5) (0,1,1) R05.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,1,-7) (0,1,1) R05.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,3,-7) (0,1,1) R05.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,1,-5) (0,1,1) R05.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,1,-3) (0,1,1) R05.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,7,-5) (0,1,1) R05.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,5,-7) (0,1,1) R05.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,7,-7) (0,1,1) R05.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,5,-5) (0,1,1) R05.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,3,-3) (0,1,1) R05.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,3,-1) (0,1,1) R05.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,1,-3) (0,1,1) R05.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,3,-3) (0,1,1) R05.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,1,-1) (0,1,1) R05.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,1,-1) (0,1,1) R05.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (2,5,5) (-2,1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-1,7) (0,1,1) R05.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-3,5) (0,1,1) R05.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-1,5) (0,1,1) R05.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-3,7) (0,1,1) R05.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,-1,3) (0,1,1) R05.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-5,3) (0,1,1) R05.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-7,1) (0,1,1) R05.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-5,1) (0,1,1) R05.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-7,3) (0,1,1) R05.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,-3,1) (0,1,1) R05.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-1,3) (0,1,1) R05.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-3,1) (0,1,1) R05.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-1,1) (0,1,1) R05.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-3,3) (0,1,1) R05.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,-1,1) (0,1,1) R05.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-5,7) (0,1,1) R05.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-7,5) (0,1,1) R05.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-5,5) (0,1,1) R05.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (2,5,5) (-8,-7,7) (0,1,1) R05.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (2,5,5) (-4,-3,3) (0,1,1) R05.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (2,5,5) (-2,-1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,0,0) (0,1,1) R05.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,0,0) (0,1,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo8.R05.NegX

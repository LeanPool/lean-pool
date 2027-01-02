/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R06Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R06.PosX
/-- Packed bitset 0 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask0 : Nat := sunMask% [
  "f1ff0ff1af0ff9fffff7ff4ff19f1fffafaff1ff8fffcffff98ffff19f1ff98ffff18f0ff5cf4ff18f0ff1",
  "ff0ff58f6ff99f9fffffffff9ffff5cf5ff98f0ffdcfcff5cf0g151/0f820f2fa2849fb20e4ff6440fc204",
  "6fa22f1ff31d4fc6c40f8fff5fd757cf8afcefd7ff5fef440f8244ffa2279fc266cf8aaeffdfdd1f9ff54f",
  "c6c40f8f244fc6458fca8c0f8206g15/eeefdfeccf99cc8fbaeaafdfcc8fdcfcff98ff8f99d9bfbaefaf98",
  "c88fdffdff9fcfcfbfeabg14/9f99fffdf9fddcccffaeaafdecccf9cfccg12/bdafff99bff8fdfffc998ff",
  "8bbaffad9fff8ddcffc99affadd9ffbd98ff8998ff8ddcffc9f8ffff98ff99d8ffad9cffa999ff99f9ff9d",
  "deffeb98ff8fdcffc99effc9faffa638080ffffffb9b98075f5d52580802fafa2b9f888ffffffa98ff177d",
  "5d7fbbbff21818875dfdd61c086f180912580e2edcfce3191913f9ff567e6e62184f065c4c429e884f1808",
  "ff3e222e3a226fbbf26ffffff67a2366bf222fbffaa67efe66baff2ffffffefaafa63a26f77ff7773f226f",
  "3a32fffffffffeeeef3b3b37fbbf377f77763a262f7e66663e2f663a32a41f308ffffffd9f0904ff446c9f",
  "8ff73f3fbffffffcdfecc4dfff453f113c9fafcf1f40845ff44c9f8cdf1f41145f062ddfddf51f9915ff1f",
  "967f66651f2104df4c445ff44f3f62201881021a80ffbba22ffffff418c00abfaab11f808cdcecc0d8ff01",
  "399fbc98af889888845cf4545cc4cf38c110f8872c9888a15f9959f99fb4fcfc5019800e7ee6745cc44018",
  "80821f92023a326b9f10075f54521910423e3227ff54cedefcc69cff0319593fbaffaa1891865df4c2181f",
  "ff1f109259166ffffff3191913f91f165c7c42181f067e76621c1042181000f80202fa004ffb4404ffc4f1",
  "f91112fa2621ff0084fc6f40f8ff03fb333ff8af81f911f4fff442fa226ffaa234fcf66cf889a1f91913f9",
  "1f1ffc4440f80104fc4648fc1040ff0f0f7a2f267a2f6bfb2f267f6f627a2f627a2f23ff2fb67e6f6ffeff",
  "677f3f3efaaff27a2fe77fff767e6f6f7baf327a2f2efaafe37bff3ffffff67e6f6e7f6f667e6f727e2f6f",
  "fa2f203a0ff61a4f4ffffff45f4f689a8ffb3a2f2ffffffe7e6f609aff0ffffffebaafa01a0f8ffffff11b",
  "9f5f1b1f185a2f2ffffff11b1f15ff1f1c5e4f4ffffff55ecf4a3e3f601a0f921a20229b204ffffff5fff4",
  "401f2002ba222fdfa8845c6c409fff011931fc98aff09920fcdcfed23a226f18f010f8262cf8aaa1197b11",
  "f93f145e644ffffff45c64441c20c119331bd9f99ffffffb9bf98fdffddb9cf98ffffffb9ff98fdcfdcb9c",
  "ffcb99f9ff98ff9b98f98fdcfdcbfafbfffffffbd8ffaf9dfbbb99f99bf9ff9ffffffb9bf9fffcfdeb9cfd",
  "cffffff238f0333b3f7fbb88acffccef3c002abaaaadffccf47e6c60bfff2139193dbfffb4fc44e57df570",
  "39426f7c4474f8062cb888a1391bf3fb3f347c4460380f247cf4613d1170b900201800021a2f4bfb222fff",
  "fff21808023a22f11f00945e7c5498ff011b113fd8aff11931945cfcc018204ffffff0f8062cff88a11919",
  "1ff91f155f5f509800045e44401c004218020ffffff79a00499b000ffffff19802f3ba222ffffff5dc6c41",
  "98ff0ddf557ddcefc19f2085fff441f8044f9ff111d8f72d9888a9b9b991f91f17fe6661f84045dc4ff19c",
  "00419d0802fa22affffff9db0f045f44f05804827a2221ff11845c6f71d9ff1d5d557cdcffc0d900845cf4",
  "435840ff5f111058062cdcccebd999fffffff45ef6405808045e46405cf04fffffff1e0f921a20d9db8a96",
  "5f44dffffff2baa2b53f20955e6cd0daff911b11bffffff11b1194feffd01a00df3a01905b06bc9a88bg12",
  "/45e46d41a00f67e6ef03f00dg13/5e44ffdfc0ff5ff5ff5cc4fffaf2ff1f40ff7c7cff98fffff959ffbae",
  "fff1948ff5cf4ff5840ff1842ff595fff99d9ff1959fff95fff5cf4ff1d51ff7e66ff3c4ffffffff418f14",
  "fffffff9b200c5f64427a26227a32311f2f877f7f7098fff319333c98af8018f08c5cff401822cffffff05",
  "826fcdcecf3f9391ff93f545cf44a98e8ccdcecc01e60403f20011f48021a084fdbf9445f4cf01c08f23a2",
  "a3f9f88845c6c4ffffff119193efeefe01808a4fcfcc018086f988adffffffc988ff1191915ff5f5ffffff",
  "01a0824dccc481e08411908019840f39f51f99b40fc5f44ff1f63f2ba62f39f40f55dfff198fff15951fcd",
  "ceff11951f45cf4g13/05846fffffff5dd5ff9f9dff65c44f01840f4dc4cfc5c44ff1c4ff3ba6263ba226b",
  "bb2abffffff3ba3223bb33bbbfa3a7fe6e6bbaff23bb3f3fbaafafffeee7fff773fa2a6fba22f3fa26afbe",
  "fae3fb3b33fb3f37fe6763ba2227fe6e63be2263fa22ff1f03021a014ddf454ffffff03a011ffffff11f01",
  "8c5e6d409aff4f1f11bddfffd89a8df55ff7513e034f7eef725a07fd9b99b11f1913fb9f145e45645e55f4",
  "5eff405f01cf3b333g144/63a22f63a227fbba2277f67f67e6766fa222f3f2fa6fefe67baff273b3b3ffff",
  "ff63e26a67ef6ef3af26fba23367f262ebaafffbbbfb7ff3fb67e66677ef66f7ee6663e2f66ba232018050",
  "21a0c4d9b04045f44403f84023a2f25df44c45c6c409aff855d55fcd8ef923aa6a45cf6461844ff9804f05",
  "806ad9c8ca5191f1ffffff45c446019140cdcecc13d15523a26265cf5fe5ef44ffffff65ff446dcf4c67ef",
  "6675ff4c65ffc46dcff475df57efeffe65cffff5df5ffffffff5ff6565cf66fdcfcf75fff57fdffd65df44",
  "67eff665cf6465ffcf65cf44"]

/-- Packed bitset 1 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask1 : Nat := sunMask% [
  "f1ff0ff1af0ff9bffff5ff4ff19f1ffbafaff1ff0ff5cfcff98ffff19f1ff98ffff18f0ff5cf4ff18f0ff1",
  "ff0ff58f6ff99f9fffffffff9ffff5cf4ff18f0ffdcfcff1cf0g151/0f820f2fa2049fb2044ff6440f8204",
  "2fa2261ff31d4fc6c40f8fff5fd757cf8afc4fc6ff4fcf440f8204ffa2270f8266cf8a8edfdfdd1f93f54f",
  "c6440f8f044fc6448fca8c0f8204g15/eeefdfcccf98c88fbaeaaf9fc88fdceccf98ff8f99d9bfbaefaf98",
  "c88fddfddf9fcfcfbaeabg13/99d99ff9df9fdccccfbaeaafdccccf9cc8cg12/b9affc99bff8ddfffc998f",
  "f8bbaffa99fff8ddcffc998ff8999ffbd98ff8998ff8ddcffc998ffff98ff99d8ffad98ffa999ff99f9ff9",
  "ddcffc998ff8ddcffc99cffc998ff8218080ffffffb9b08075f5d521808023afa2b9f888ffffff298ff075",
  "d5d7fbbbfb21808875dfd5218084f180812580e2edccce3191913f9ff167e6e62180f065c4c421c084f180",
  "8f63a22263a226fbbf22ffffff63a22263a222fbfaaa67e6e66baff2ffffffebaafa63a22f77ff7763a226",
  "f3a22fffffffefeeee73b3b37fb3f377f77763a22267e66663e2f663a22241f000ffffffd9f00045f444c9",
  "f8ff73f333ffffffcdfecc4dfff451f113c9faf8f1f00845ff44c9f88cf1f00145f062ddfddf51f1915ff1",
  "f167f66641f00045f44445ff4463f22201880021a80fbbba22ffffff018800abaaaa11f808cdcecc098ff0",
  "1199f3c98af889888845cf4445cc44f18801058862c9888a1199919f99f945cc4401880067ee6645cc4401",
  "880021f10023a326b9b10065f54421810023a32275f54cedcfcc298ff0319113ebabfa21810865cf442181",
  "fff1f101258162ffffff3191913f91f165c5442181f067e76621c1042181000f80002fa0049fb0004ff44f",
  "1f91112fa2221ff0084fc6c40f8ff03fb333cf8af81f911f4fcf442fa226ffa2234fcf66cf888a1f91911f",
  "91f1ffc4440f80004fc4440fc0040ff0f0f7a2f227a2f6bfb2f267f6f627a2f227a2f237f2fa67e6f66fef",
  "f637b3f3efaaff27a2fa77fff767e6f6f7a2f327a2f2efaafa37b3f3ffffff67e6f667e6f667e6f627e2f6",
  "f7a2f201a0ff21a0f4ffffff45f4f489a8ff23a2f2ffffff67e6f609aff0ffffffebaafa01a0f8ffffff11",
  "b1f5f1b1f105a0f2ffffff11b1f11fb1f145e4f4ffffff45e4f423e2f601a0f001820021a204ffffff45f6",
  "4401f20023a22299fa8845c6c409fff0119313c98aff01820fcdcfcc23a226f18f01058262c98a8a119391",
  "1f93f145c644ffffff45c64401c204119311b99f99ffffffb9bf98fdffdcb98f98ffffffb9ff98fdcfdcb9",
  "8ff8b99f9bf98ff8b98f98fdcfdcbbafbeffffffbd8ffaf99f9bb99f99bf9ff9ffffffb98f9ffdcfdcb9cf",
  "9cffffff038f0233b1f79bb88acffccef38002abaaaadffcce47c6c60bfff2139113db9bfb47c44e57df57",
  "038006f7c447078062cb888a13919f3fb3f347c4460380f247cf4613d11703800201800021a0f4bbb222ff",
  "ffff01800023a22f11f00845c6c4098ff0119113c98aff11911945cf44018004ffffff058062c9f88a1191",
  "91ff91f155d55501800045c44401c004018000ffffff39a00499b000ffffff19800f3ba222ffffff5dc6c4",
  "198ff05dd557ddcefc19f0085dcf44198004f9ff011d8f62d9888a9999991f91f17fe6661980005dc4ff19",
  "c00419800027a222ffffff9db0f045f44f05800027a22215f00845c6c41d9ff155d557cdcefc05800845cf",
  "4405800ff5f001058062cdccce9d999fffffff45cf4405800045c44405cf04fffffff1a0f921a00d99b889",
  "45f44dffffff23a22b11f00945e6cd09aff911b11bffffff11b11945effd01a00df1a00905a06bc9a88bg1",
  "2/45e44d01a00f67e66f01e00dg13/5e44ff9b40ff5ff4ff5c44ff3a62ff1f40ff5c6cff98fffff951ffba",
  "efff1840ff5cf4ff1840ff1840ff5957ff99d9ff1959fff95fff5cf4ff1951ff7e66ff1c4ffffffff018f0",
  "0ffffff99b20045f64423a22223a22211f2f877f7f7098fff119313c98af8018f0845cff4018204ffffff0",
  "5826fcdcece1f9391ff93f145c644898a88cdcecc01c20401f20001f08021a08499bf8045f4cf01808f23a",
  "2a299f88845c6c4ffffff119193efeefe01808845cfc4018084f98889ffffffc988ff1191915fd5f5fffff",
  "f01808045c4c401c08401808001840f31b51f99b40f45f44ff1f40f23a62f11f40f55d7df098fff11951fc",
  "dceff11951f45cf4g13/05846fffffff55d5df9f9dff45c44f01840f45c44f45c44ff184ff3ba2223ba226",
  "bbb222ffffff3ba2223bb3333bf22a7fe6e63baff23bb333fbaafaffeeee7fff773ba226fba22f3fa262fb",
  "aaaa3bb3b33fb3f37fe6663ba2227fe6663be2263ba22ff1a01021a014ddf454ffffff01a010ffffff11f0",
  "1845e6d409aff0f1b113ddfffd89a89f55ff5501a014f7e67705a07fd9b99b11b1911fb1f145e45445e45f",
  "45ef5401e01433b333g144/63a22f63a226fbb22267f66667e66663a22273f2fa67e6e66baff273b333fff",
  "fff63a22a67ef6663af26f3a22367a262ebaaaffbbbbb7fb3f367e66667e66667e66663e2f663a22201804",
  "021a04499b04045f44401f04023a26255f44c45c6c4098ff055d557c98af823a26a45cf4401804ff1804f0",
  "58062c988ca1191d1ffffff45c444018040cdcccc11d15523a26265cf4f65ef44ffffff65ff4465cf4467e",
  "f6675ff4c65cfc46dcff475df57efeffe65cfff75df5ffffffff5cf4565cf66edcfce75dfd57fdff565cf4",
  "467ef6665cf4465cf4f65cf44"]

/-- Packed bitset 2 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask2 : Nat := sunMask% [
  "f1ff0ff1af0ff9fffff7ff4ff19f1ffbafaff1ff0fffcffff98ffff19f1ff98ffff18f0ff5cf4ff18f0ff1",
  "ff0ff58f6ff99f9fffffffff9ffff5cf5ff18f0ffdcfcff5cf0g151/0f820f2fa2049fb2064ff6440fc204",
  "2fa22f1ff31d4fc6c40f8fff5fd757cf8afc6fd7ff5fef440f8244ffa2271fc266cf8aaeffdfdd1f9ff54f",
  "c6440f8f244fc6458fca8c0f8206g15/eeefdfeccf99cc8fbaeaafdfcc8fdcfcff98ff8f99d9bfbaefaf98",
  "c88fdffdff9fcfcfbfeabg14/9f99fffdf9fddcccffaeaafdecccf9cfccg12/b9afff99bff8fdfffc998ff",
  "8bbaffa99fff8ddcffc99affa9d9ffbd98ff8998ff8ddcffc9f8ffff98ff99d8ffad9cffa999ff99f9ff9d",
  "deffeb98ff8fdcffc99effc9faffa238080ffffffb9b18075f5d52180802fafa2b9f888ffffff298ff177d",
  "5d7fbbbff21818875dfd521c086f180912580e2edcfce3191913f9ff567e6e62184f065c4c421e084f1808",
  "ff3e22263a226fbbf26ffffff63a23663f222fbffaa67efe66baff2ffffffefaafa63a26f77ff7773f226f",
  "3a32fffffffffeeee73b3b37fb3f377f77763a262f7e66663e2f663a32241f300ffffffd9f0104ff446c9f",
  "8ff73f3f3ffffffcdfecc4dfff453f113c9fafcf1f40845ff44c9f8cdf1f41145f062ddfddf51f1915ff1f",
  "167f66651f21045f44445ff44f3f62201881021a80ffbba22ffffff018c00abfaab11f808cdcecc0d8ff01",
  "399f3c98af889888845cf4545cc44f38c110f8872c9888a15f9959f99fb4fcf4501980067ee6745cc44018",
  "80021f12023a326b9f10075f54521910423e3227ff54cedefcc29cff0319513fbaffa21811865df442181f",
  "ff1f101259166ffffff3191913f91f165c7442181f067e76621c1042181000f80202fa004ffb4404ff44f1",
  "f91112fa2621ff0084fc6f40f8ff03fb333ff8af81f911f4fff442fa226ffa2234fcf66cf889a1f91913f9",
  "1f1ffc4440f80104fc4640fc1040ff0f0f7a2f227a2f6bfb2f267f6f627a2f627a2f237f2fb67e6f6ffeff",
  "637f3f3efaaff27a2fe77fff767e6f6f7b2f327a2f2efaafe37bff3ffffff67e6f667f6f667e6f727e2f6f",
  "fa2f203a0ff21a4f4ffffff45f4f689a8ff33a2f2ffffff67e6f609aff0ffffffebaafa01a0f8ffffff11b",
  "1f5f1b1f105a2f2ffffff11b1f11ff1f145e4f4ffffff55e4f423e3f601a0f121a20221b204ffffff5fff4",
  "401f20023a222fdfa8845c6c409fff011931fc98aff01920fcdcfed23a226f18f010f8262cf8aaa1197b11",
  "f93f145e644ffffff45c64401c204119331b99f99ffffffb9bf98fdffddb9cf98ffffffb9ff98fdcfdcb9c",
  "ffcb99f9ff98ff9b98f98fdcfdcbfafbfffffffbd8ffaf9dfbbb99f99bf9ff9ffffffb9bf9fffcfdeb9cfd",
  "cffffff238f0333b3f7fbb88acffccef3c002abaaaadffccf47e6c60bfff2139113dbfffb47c44e57df570",
  "39426f7c4470f8062cb888a1391bf3fb3f347c4460380f247cf4613d11703900201800021a2f4bfb222fff",
  "fff21800023a22f11f00945e7c5098ff011b113fd8aff11931945cf44018204ffffff0f8062cff88a11919",
  "1ff91f155f5f501800045e44401c004218020ffffff39a00499b000ffffff19802f3ba222ffffff5dc6c41",
  "98ff05df557ddcefc19f2085fff441f8044f9ff111d8f72d9888a9b9b991f91f17fe6661f84045dc4ff19c",
  "00419d0002fa222ffffff9db0f045f44f05804027a2221ff11845c6f71d9ff155d557cdcffc05900845cf4",
  "435840ff5f111058062cdcccebd999fffffff45ef6405800045e46405cf04fffffff1e0f921a20d99b8a96",
  "5f44dffffff23a22b13f20955e6cd0daff911b11bffffff11b1194feffd01a00df3a01905b06bc9a88bg12",
  "/45e46d01a00f67e66f03f00dg13/5e44ff9f40ff5ff5ff5c44fffaf2ff1f40ff7c7cff98fffff951ffbae",
  "fff1940ff5cf4ff5840ff1842ff5957ff99d9ff1959fff95fff5cf4ff1d51ff7e66ff3c4ffffffff018f14",
  "fffffff9b20045f64423a26223a32311f2f877f7f7098fff319333c98af8018f0845cff4018224ffffff05",
  "826fcdcecf3f9391ff93f545cf44a98e8ccdcecc01e60403f20011f48021a084f9bf9445f4cf01c08f23a2",
  "a3f9f88845c6c4ffffff119193efeefe01808a4fcfc4018086f988adffffffc988ff1191915ff5f5ffffff",
  "01a08245c4c401e08411908011840f31f51f99b40f45f44ff1f63f23a62f31f40f55dfff198fff15951fcd",
  "ceff11951f45cf4g13/05846fffffff55d5ff9f9dff65c44f01840f45c44f45c44ff1c4ff3ba6263ba226b",
  "bb223ffffff3ba3223bb3333bf23a7fe6e63baff23bb3f3fbaafafffeee7fff773fa226fba22f3fa262fbe",
  "fae3fb3b33fb3f37fe6763ba2227fe6663be2263fa22ff1f03021a014ddf454ffffff03a011ffffff11f01",
  "845e6d409aff4f1f113ddfffd89a8df55ff7513e034f7e6f725a07fd9b99b11f1913fb1f145e45645e55f4",
  "5eff405f014f3b333g144/63a22f63a227fbb22277f67f67e6766fa222f3f2fa6fefe67baff273b333ffff",
  "ff63e26a67ef66f3af26f3a23367f262ebaafffbbbfb7ff3f367e66677ef6677e66663e2f663a232018050",
  "21a04499b04045f44403f04023a2f255f44c45c6c409aff055d557cd8ef923a26a45cf6421844ff1804f05",
  "8062d9c8ca1191f1ffffff45c446019140cdcecc13d15523a26265cf5f65ef44ffffff65ff4465cf4467ef",
  "6675ff4c65ffc46dcff475df57efeffe65cffff5df5ffffffff5ff6565cf66fdcfcf75fff57fdff565df44",
  "67eff665cf6465ff4f65cf44"]

/-- Packed bitset 3 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask3 : Nat := sunMask% [
  "g741/5ddg26/bff97ff5d7fffbff3g11/7fffbg12/bg10/9d7ffff5g11/5fffffffff9d5g153/7fcg15/5g",
  "25/cfffffdfffdg29/5fdfffffffffdfffffdf9fff5g11/7fdg15/7faffdf55g27/bg14/8f8ff19f9dffff",
  "fbfbff8bf9g14/ddd5ffff7fffffffdffddddffdffffdffffffd75g12/9fb959fffffcefeg12/5dfffd5f7",
  "ffe7767ffd5fffeffc6fefffffddg11/dfcffffffffe7fffff7ddffff76ffffff7g13/effffff5fdffffff",
  "ffdddcffd755fffdeg13/efff5fffd1dbffe36f1ff90ffff7fdffdg11/dg15/7ff33g13/efc9badfd999ff",
  "ffffffcg17/e54cfffffffff7fe7fbfffffffffeffffefff7f7ffb3f23ffbg17/bfbfffbff2fbg20/7ffff",
  "f2effbfe7fbg30/3f6fff7f7g27/9fffff3fafffffffff7fe0ffffbg12/6ff7ffffffff7ffbfffffdfdfff",
  "ff3ffffff5ff1f37ffff5dg22/60ffff9ffffefffffbg11/dcffffdbffeffag17/ddfdf9fdfdfffdfdg19/",
  "ddffffffefefbadffff9ffdfffefeg17/dfdddfdff9g28/dbg14/cfdcffcffdff9f9fffdffbff9ff8fffff",
  "fffbg14/bffdfffffdf9fffdffdg20/efdcffffffffdfdfbfbfffffffffefffdfffd9dfffbbaffffddg15/",
  "bbbfffffffcfddg10/bf3fffdddfffffffeff99fdf99bfffffffffdffffffdg10/d9ffff9b0fffdfdg22/7",
  "ffffffff5fff5ffff7df4fdfffdfff7fffdfffdfdfffffffff6ff77g19/5fd7ffffd7g11/7g12/5f6fd77g",
  "149/6eg12/effd7ffffddfffffeefff99fffffff7ffffdfffd7fffffff6ff9f9g10/2fffffdfffffffefff",
  "defff9dg16/dfdg26/bf3g10/77g11/efffff7ffff7ffffbffffff7g22/abg34/eg18/54g156/eg12/efff",
  "fefffffffffbfffffbffffffffbffffffffbbbfffbfbbffffbffffffefffag13/effffffffbbfffffffeff",
  "feg17/efaffbaffff5ccg15/5dfffd5dg15/c7dfffffffffd5d7ffffffeff7feffffff7ff7ffffddfdffff",
  "ffefedff7fd5d57ff5f5fffffffff7f7ffffffffe5cc7ff5c4ffd5ff3g14/5g10/e7ff3g11/9f8fff9f9df",
  "fffffff1fb5g32/5fd5ffffffff7fcffffff7g16/cdffffff66g30/bfffbfffffffbfeff3bg10/bfffffef",
  "fffffffefaeg10/eag10/bffffff7ffefffffff77g10/77bfeg30/1ffffffff9ffffffff7ff9ffffffffbf",
  "fdfffff8febg10/e7g17/9fffff5ff7g14/5g11/dfffff7g149/76fffbg30/bffffeffeffaffb7ff3b3fff",
  "fff6ff3faffffffffefeffff7ffffff62efafffffbbfbffffff7fff7g15/e7f66fb332g288/"]

/-- Packed bitset 4 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask4 : Nat := sunMask% [
  "g741/5ddg26/bff97ff5d7fffbff3g11/7fffbg12/bg10/9d7ffff5fffffffff7f5fffffffff9d5g153/7f",
  "cg15/5g25/cfffffdfffdg29/5fdfffffffffdfffffdf9fff5g11/7fdg15/7faffdf55g27/bg14/8f8ff19",
  "f9dfffffbfbff8bf9g14/ddd5ffff7fffffffdffddddffdffffdffffffd75g12/9fb959fffffcefeg12/55",
  "fffd5f7ffe7767ffd5fffeffc6fefffffddg11/dfcffffff7fe7fffff7ddffff76ffffff7ff7g10/efffff",
  "f5fdffffffffdddc7fd755fffdeg13/efff5fffd1dbffe36f1ff90ffff7fd7fdg11/dg15/7ff33g13/efc9",
  "ba5fd199ffffffffcg17/e54cfffffffff7fe7fbfffffffffeff7fefff7f7ffb3f23ffbg17/bfbfffbff2f",
  "bg20/7fffff2effbfe7fbg30/3f6fff7f7g27/9fffff3fafffffffff7fe0ffffbg12/6ff7ffffffff7ffbf",
  "ffffdfdfffff3ffffff5ff1f37ffff5dg22/60ffff9ffffefffffbg11/dcffffdbffeffag17/ddfdf9fdfd",
  "fffdfdg19/ddffffffefefbadffff9ffdfffefeg17/dfdddfdff9g28/dbg14/cfdcffcffdff9f9fffdffbf",
  "f9ff8ffffffffbg14/bffdfffffdf9fffdffdg20/efdcffffffffdf5fbfbfffffffffefffdfffd9dfffbba",
  "ffffddg15/bbbfffffffcfddg10/bf3fffdddfffffffeff99fdf99bfffffffffdffffffdg10/d9ffff9b0f",
  "ffdfdg22/7ffffffff5fff5ffff7df4fdfff5ff77fffdfffdfdfffffffff6ff77g19/5fd7ffffd7g11/7g1",
  "2/5f6fd77g149/6eg12/effd7ffffddfffffeefff99fffffff7ffffdfffd7fffffff6ff9f9g10/2fffffdf",
  "ffffffefffdefff9dg16/dfdg26/bf3g10/77g11/efffff7ffff7ffffbffffff7g22/a3g34/eg18/54g156",
  "/eg12/effffefffffffffbfffffbffffffffbffffffffbbbfffbfbbffffbffffffefffag13/effffffffbb",
  "fffffffefffeg17/efaffbaffff5ccg15/5dfffd5dg15/c7dfffffffffd5d7ffffff6ff7feffffff7ff7ff",
  "ffddfdffffffefedff7fd5d57ff5f5fffffffff7f7ffffffffe5cc7ff5c4ffd5ff3g14/5g10/e7ff3g11/9",
  "f8fff1f95ffffffff1fb5g32/5fd5ffffffff7fcffffff7g16/cdffffff66g30/bfffbfffffffbfeff3bg1",
  "0/bfffffeffffffffefaeg10/eag10/bffffff7ffefffffff77g10/77bfeg30/1ffffffff1ffffffff7ff9",
  "ffffffff3ffdfffff8febg10/e7g17/9fffff5ff7g14/5g11/dfffff7g149/76fffbg30/bffffeffe7faff",
  "b7ff3b3ffffff6ff3faffffffffefeffff7ffffff62efafffffbbfbffffff7fff7g15/e7f66fb332g288/"]

/-- Packed bitset 5 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask5 : Nat := sunMask% [
  "g770/bffd7ff7ffffffffbg11/7g34/dg23/5g197/dfffffdfffdg29/7g17/dfdfff5g34/df5g43/9f9fff",
  "9f9g29/dg15/dfffdfdfffffffdg21/dfbfdg167/7g16/dg38/7ff77g19/dffddfffffffffdg18/5g44/bg",
  "29/bg37/bg84/7ff9g17/7ff7ffffffff7g23/5ff5f77ffff7dg22/7dg27/ddffffdg24/ddfffffdffffff",
  "fdg38/dffdg26/ddfdffdg50/dffdg14/9ffdffffffffbg23/dfdfffdg26/dg14/bg71/bg23/bg35/bg49/",
  "dfdfffffdg11/dg35/dg206/d7ffffdg29/dffffffff7ffdg12/7g22/dg59/7g18/7ffff7g89/5g442/d5g",
  "17/dg14/3g11/9f9fff9f9dffffffff3fb5g32/5fd5ffffffff7g25/dfffffff77g42/bfffffbg58/7g57/",
  "dffffffffbffffffff7ffdg17/9g14/7g23/5ff7g26/dg160/bg41/bfff7g11/7g31/bfffffbg327/"]

/-- Packed bitset 6 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask6 : Nat := sunMask% [
  "g741/7g31/9fffdg49/dfffff5g21/df5g153/7fcg15/5g31/dfffdg29/7g17/df9fff5g36/75g42/8f8ff",
  "b9f9g11/cff9g14/dff5g12/dffffddg29/dg10/cefeg12/dfffffdf7ffef76g12/efefffffddg31/dffff",
  "7g42/cg10/eg17/7fffffffffe76fffffcffff7ffffdg27/7ff77g21/dfdfffffffffcg17/e7g14/7fbg20",
  "/7ffbffb3g29/2g22/7ffffffeg40/7g41/eg12/8ffffbg12/6g11/7g10/dg12/5ffdf77ffff5g23/6cfff",
  "ffffffeg23/dbffeffag18/dfdfffffffffdfdg27/efffffdffff9ffffffefeg17/dffddg33/dbg14/dfdf",
  "ffcffdffdffffffffbffdff8ffffffffbg23/dfdfffdffdg23/dg14/bg23/bfeg21/bg23/bf7g13/eg45/e",
  "fffdfdg35/dfffffdfcfdfffdg11/dfdg33/dfdfffffdg27/eg153/6eg15/dfffffddfffffeefffddg12/d",
  "fffdffffffff6ffdf9g10/7g13/effffffffddg45/bf7g10/7g18/7ffff7ffffbg29/bg35/eg18/5g157/e",
  "g59/bbffffbg24/eg41/eg151/dg29/eg15/9f8fff9f9fffffffff3g35/dfdfffffffff7fcg23/efffffff",
  "77g44/eg43/eg21/eg23/eg30/dffffffffbg11/9g17/8g38/dff7g26/dg155/7eg45/afff7ff7ffffffff",
  "6ff7fag15/7ffffff6befffffffbffbffffff7fff7g16/7f6eg293/"]

/-- Packed bitset 7 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask7 : Nat := sunMask% [
  "g741/7g31/9fffffffffbg49/dg179/cg41/efffffdfffdg47/df9fffdg31/effdf75g27/bg14/8f8ff19f",
  "9ffffffbfbg20/dg15/dffffddg15/75g12/dffffdfffffcefeg20/7ffeffe7fffffffefff6fefffffdg32",
  "/dg35/dffffffffdffcfffffdg22/7fffffffffe37ffffdg10/dg30/bg14/effffadfd9d9ffffffffcg17/",
  "e7fefffffffff7feffbg20/7ffb3fb3ffbg17/bffffffffag22/7ffffffeffffeffbg30/7f6g39/3feg12/",
  "0ffffbg12/eg11/7g23/5ff1f77ffff7g23/6cg27/ddffffdbfffffbg18/dfffffdfffffdfdg38/9g26/df",
  "fddffffdg50/cffdff9fffffdfffff9ff8ffffffffbg23/dfdfffdg23/effcg14/bg24/beg21/bbfffffff",
  "feg13/bf7g13/effbffffbbg36/efffffdg35/dfffffdfcfffffdg11/dg71/eg153/6eg15/d7ffffddffff",
  "feefff9dfffffff7ffffdfffdffffffff6ffdf9g10/7g13/effffffff9dg16/dfdg28/7g10/77g17/7ffff",
  "7g11/7g58/eg18/5g185/bfffffbg17/bfffffbfbfffffbg24/effffffffbffffffffefffeg19/efffefff",
  "fdcdg15/dffffdddg15/efdfffffffffddg28/ddg16/dfd5fffff7g11/7ffffffffedfcfffdccffdg29/eg",
  "15/9f9fff9f9fffffffff1fbg33/7fdfffffffff7fcg23/efffffff66g47/7g17/eg52/77g45/9ffffffff",
  "bg11/dg11/dfffff8feg36/dff7g14/dg11/dg156/eg45/afff7g11/6ffffag24/efafffffbffbg324/"]

/-- Packed bitset 8 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask8 : Nat := sunMask% [
  "g773/dfffdffffffffbg11/7g28/dfffff5g21/df5g155/dg47/dfffdg29/5g17/dfdfff7g36/5g43/9f9f",
  "ff9f9g11/dg17/dg15/dfffdfdg29/dfffdg167/dg13/bffdg38/7g20/dffffdddg28/57g43/bg29/bg122",
  "/7ff9g17/7ff7ffffffff7g23/5ff5f77ffff5g23/7g34/dg24/ddg47/dffffdg29/ddffffdg46/dfffdff",
  "dg26/bg23/df9fffdffdg23/dffffffffdfffffbg13/dfffdfdg11/dg39/bfffffdfdg11/9fdfffbg33/df",
  "dg41/dfffffffdfdfffdg11/dfdg33/dfdfffffdg29/dg168/dfffffdg12/dg16/dffffffff7ffdg18/dg1",
  "1/dffffddg58/7g18/7ffff7ffffbg29/bg54/57g217/bg223/ddg17/dg14/3g11/9f9fff9f9dffffffff3",
  "ffdg32/5fddg34/dfffffff77g30/bg11/bfffffbg27/bg23/bffffff7g57/dffffffffbffffffff7ffdg1",
  "7/9g38/5ff7g26/dg155/77g49/7ff7ffffffff7ff7g17/7g16/bg30/7f7g294/"]

/-- Packed bitset 9 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask9 : Nat := sunMask% [
  "f9ffcfffafeff9ffffffffdff9bfdfffafeffdffcfffffffffbffff9ffffffefffffefffffefcff9affff9",
  "fffffdffeg26/9fffffdefcffdffcg151/1f9f5f2fafefbfff7fdfff5fffdfdf6fffff1fff5fffffdf1fbf",
  "ff7fdfdfffffffefdfffdfeg13/7fffffffcfffffffdfffffffff6fcfcfffffff6fcf4f9fcfcfcfefcg290",
  "/3bff1fffffff9fffff7f7f7ffb7fbffbg17/eff1g15/dfcf5fffdf1g11/5fdfffffffff1fdf1fffff5f7e",
  "g10/5f5f4fbefffffe5g146/5ff7f8ffffffd9fff9dff5fff9g21/e5ffffd5bfffbdg11/7g10/dfbf7g15/",
  "dfff9dffdff7ffffff9fffc5df5fcg12/03ff5063afefffff73fffffff9df51afffef91ffc9cdffce0f8ff",
  "1179fffefeffe8fcfcc45cf4565effcf3dff5ffff77ffffda55ffddffdfffffffff01ffd8f7ff7755cf4fc",
  "5efcf23ff662fafffbbff73f7f77ff3b77f27e76f7ff7eeeffffe6fefff33bffbg12/6fff6eb3affffbf77",
  "ff7ff67g24/63f7fa67e766ffffffffe7ffaff76fffef6fffff59ffff7fff975f2fa77f7ff74e6ff7f7bfb",
  "ffbffbf73ffcffcffffff6fff44g11/7ffffffefffdaff97dfffffffffcfcfffffff7fcf64ffcf4fefffff",
  "f7bffb6fb7ffbffff3f7fff7f7f7f73fb7ff3ff7ff6ff7f7fffffff7fff3efffff2fffff77fff767fffff7",
  "fff7ffffffefffff77fff7ffffffe7ffffe7ffff67f7f737g10/03bfff63g10/ddfdf7f9bdffbfafffffff",
  "ffe7fffe4ffff9ffffffefefff2feffeffffff33bffff5fff5f5fff7ffffff55fdf77ffdfde7efffffffff",
  "55edf4b3efffc5ffff21bfcfabbfeg14/1ff593feg15/2ffff711df5fcfcfff1fdf5fcddfed23affef5df5",
  "5ffff6fcffffa51dff1ffffff6fef4fffffff6fcf4573ef6ff7ffffbd9fdffffffffbffd9fdffdff9ffd9f",
  "fffffb9ffd9ffffdeffcffdb9dfdfffcff9bfdfddfdffdcbfag10/dg11/9dfd9ffdffdffffffb9ffdfffff",
  "fef9efdfffffffa3bff3f3bffffbfffbg22/efffffffaffff3f3fff3fffffbefef6ef7ff77b3bffff7ff77",
  "ffff67effffafbg11/7ef6ff7fffae7ef6fffffffefffef6dfd4f6fffffffff7ffffffffddddfffffff5df",
  "dcf5dffdf4fdfff5dff5fffdfffdfdfff4ddfcf6ddg12/deffffdff5ddddfffdffffdfffffffddf4dfd4f5",
  "ddf4fedfdeffffffffbffef99fffdfffffff9ddffbbg10/ddfffe9fdffdddffdfdfcffc9fffccffffdfbfe",
  "ffcfffffffdfffffffddedbffdddfdffdffefeffffdfcdfcffffbcdcfddffcfafffeag11/9fffdfffffdff",
  "efffefbffdd8efffffbffff9g11/cefffeeeffffcg18/effddffffdg14/bffdf9efffecbfffdg13/b3b76f",
  "fffffffdf75fffffffbbff7fdff74fdff7ff9fbfffd5ff5g13/dfffffb1affff3fffff5fd6fdffddg14/5f",
  "ffff1f5dff7e7ff93fd4g14/7e76g11/7ff5df7fffaf6ff1f56ff7f7ffff8g11/efffffd5effdff6ff58ff",
  "fffd57ff5fffffffdfff1f5fffff7fffddfeff9f5fff7f76ff3cdffffffff6fff56g10/53g10/732ff76f1",
  "ff7fa7ffff7ffffff3fff73cffffabfffdfcffff66g15/efcfffdf7fffd3fff7f76fff4fafffdecfffce1f",
  "ff4fffffff11f5cfabafeffdffd5d5f5dff1dddf2ba7efffffffc7f7c7ffffff519fd3effffe8ff5ceffff",
  "ff218ffef9fdfdffffffdffdg11/5f5fffffff1ffdadfdfdf91edcfd5f5cff9954f7bf77fd9ff5fdff55ff",
  "3f77f6ba76fffffff55ffff5f8fff5f9fdfdg11/cdcfcg14/5fd6fffffffddd5ffffffff65cf4f51f5df4d",
  "c7ffd5cd4ff5edff3bb7f6bfefeg14/bbfff7fb77fbbfffe7ff7f6bffffbbbbffffffffaffffef7fff773f",
  "affeg10/6fffffffffbff37ff7ff7fef7f7bf7fa7fe7e63bff6fffe7eff7fff8ffffffdffffdfffffffffd",
  "f9ffffff17fffff7ffff8ffffdffffffdffffd8fffff57fffd77fffcg12/dffdfbffffff7ffdffffffff47",
  "fdffdffffcf7fdfff7g148/eff76fefa76ffbfffbfffffff7f77ffffffff3f7fafffff7fffffff3bffffff",
  "fffeff76ef7ff6efffffffbf777f7ff67effffffbbfffffffffe7ef6g14/7ffffefe7ff01f7f02fffffd9f",
  "ff9f5f7fff3fff1b3ffffddf7fce7f7f64ffffb55ffffcffffd2ffffe75fff461fffff9g10/dffffaf1f7f",
  "fffffff65ffff01f7f8cdffff9bfffff7f7g146/"]

/-- Packed bitset 10 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask10 : Nat := sunMask% [
  "f9ffcffbafeff9ffffffffdff9bfdfffafeff9ffcfffffffffbffff9bfffffefffffeffffdefcff9affff9",
  "fffffdffeg26/9fffffdefcffdffcg151/1f9f5f2fafefbfff7fdfff5fffdf5f6fff7f1fff5fffffdf1f9f",
  "ff5fdf5fffffffefdfff5feg13/7fffffffcfffffffdfffffffff6fcfcfffffff4fcf4f9fcfcfcfefcg290",
  "/3bff1fffffff9fffff7f7f7ffb7f3ffbg17/aff1g15/5fcf5fffdf1g11/5fdf7fffffff1b5f1fffff5f7e",
  "g10/5f5f4fbefffffe5g146/5ff7f8ffffffd9fff9dff5fff9fdg19/e5ffffd5bfffbdg11/7g10/dfbf7g1",
  "5/9fff9dffdfd7ffffff9fff85df5fcg12/01ff5023af6fffff73fffffff19f51afffef11ff49cdffce0f8",
  "ff1139fffefeffa8fcfcc45cf4565cffcf3dff5ffff77ffffda55ffd5ffdfffffffff01ffd8f7ff7755cf4",
  "fc5efcf23ff622fafffbbff73f7f77ff3b77723e76f7ff76eeffffe6fefff33bff3g12/6fff6e23affff3f",
  "77ff7ff67g24/23f7fa67e766ffffffffe7ff2ff76fffa76fffff51ffff5fff975f2fa77f7ff74c6ff7f7b",
  "f9ff9ffbf73ffcff8ffffff6fff44g10/77ffffffefffda7f97dfffffffffcfcfffffff7fcf64ffcf4feff",
  "ffff7bff36fb7ffbffff3f7f7f7f7f7f737b7ff3ff7ff6ff7f7fffffff7fff3efffff2fffff77fff767fff",
  "ff7fff7ffffffefffff77fff7ffffff67ffffe7f7ff67f7f737g10/03bfff63g10/d5fdf7f9bdffbfaffff",
  "fffffe7fff60ffff1ffffffefefff2feffeffffff33bffff5fdf5f5fff7ffffff55fdf55ffdf5e5effffff",
  "fff55edf4b3efffc5ffff21bf4fabbfeg14/1ff512fag15/2ffff3119f5fcfcfff1fdf5fcddfed23affef1",
  "df55ffff6fcffffa519ff1ffffff6fef4fffffff4fcf4573ef6ff7ffffbd9fdfffffffb9ffd9fdffdff9df",
  "d9ffffffb9ffd9fdffdeffcffdb99fdfffcff9bfdfddfdffdcbfag10/dg11/99fd9ffdffdffffffb9ffdff",
  "ffffeb9cfdfffffffa3bff3f3bffffbfffbg22/efffffffaffff3f3bff3fffffbefef6ef7ff77a3bffff7f",
  "f77ffff67effffafbg11/7ef6ff3fffae7ef6fffffffefffef4ddd4f6fffffffff7ffffffffddddfffffff",
  "5dfd4f4dffdf4fdfff5dff5fffdfffdfdfdf4ddfcf6ddg12/deffffdff5ddddfffddfffdfffffdfddf4dfd",
  "4f5ddf4fedfdeffffffffbffef99ffddfffffff9ddffbbg10/ddfffe9fdffdddffdfdfcffc9fffccffffdf",
  "bfcffcfffffffdfffffffddedbdfdddfddfdffefefdffddcddcdfff9cdcfddffcfafffeaffffffbffff9ff",
  "fdfffffddfefffefbffdd8efffffbffff9ffffdffffffcafffeeeffffcg18/effddffffdg14/bffdf9efff",
  "ecbfffdg13/b3b76ffffffff5f55fffffffbbff7fdff74fdff7ff9fbfffd5ff5g13/dfffffb1affff3ffff",
  "f5fd6fdffddg14/5fffff1f5dff7e7ff93fd4g14/7e76g11/7ff5df7fffaf6ff1f56ff7f7ffff8g11/efff",
  "ffd5eff5ff6ff58fffffd57ff5fffffffdfff1f5fffff7fff5df6ff1f5fff7f76ff3cdffffffff4fff56g1",
  "0/53fffffffff7732ff76f1ff7fa7ff7f7ffffff3fff73cffffa9fffdfcffff62g15/6fcfffdf7ff7d3fff",
  "7f76fff4fafffdecfffce1fff4fffffff11f5cfabafeffdffd5d5f5dff1d5df23a7efffffff45f7c7fffff",
  "f119fd3effffe0ff5ceffffff218ffef9fdfdffffffdffdg11/5f5fffffff1ffdadfdfdd91edcfd5f5cff9",
  "954f7bf77fd9ff5fdff55ff3f77f6ba76fffffff55ffff5f8fff5f9f5fcg11/cdcfcg14/5fd6fffffff5dd",
  "5ffffffff65cf4f51f5df4dc5ffd5cd4ff5e5ff3bb7f6bfafeg14/bbf7f3bb77fbbfffa7ff7f6bffffbbbb",
  "ffbfffffaffffef7fff773faffeg10/6fffffffffb7f37ff7f77fef7f3bf7fa7fe7e63bff6fffe7eff7fdf",
  "8ffffffdffffdfffffffffdf9ffffff17fffff7ffff8ffffdffffffdffffd8ffdff57fffd77fffcg12/dff",
  "dfbffffff7ffdffffffff47fdffdffffcf7fdfff7g148/eff76fefa76ffbfffbfffffff7f77ffffffff3f7",
  "fafffff7fffffff3bfffffffffeff76ee7ff6efffffffbf777f7ff67effffffbbfffffffffe7ef6g14/7ff",
  "ffefe7ff01f7f02ff7ffd9fff9d5f7f5f3fff123f7ff5df7fc67f7f60ffff955ffffcffffd2ffffe45fff4",
  "61fffff9g10/dffffaf1f7ffffffff65ffff01f7f8cdffff9bfffff7f7g146/"]

/-- Packed bitset 11 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask11 : Nat := sunMask% [
  "g294/efffeg17/dfffffff5fff5fffffdf5fffff7fffdfffffffeg29/eg17/efefeg15/efffcfefcg294/5",
  "g15/7g31/3g15/dg43/5g174/dff7fcg15/dg26/5ffffdffffffdg26/7g20/dffdff7g10/dg18/dfff74ef",
  "afeg15/dff5g18/8f8ff19f9fffffffffafcffcg14/dff5g20/dfffffffffcffffdg12/dg10/6afag12/7f",
  "ffff7ffffe76g13/6feg27/bfbffffff7fffffff7g24/6ff7g16/e7ffffffeg17/7fffd7dfffe77f7ff74f",
  "fff7ffbffffbfffffbg36/effffag14/cg17/cfffeg11/6fbg20/7ffbfff3g29/2g22/7ffffffeg23/eg11",
  "/3g11/5g25/bfffffag15/cffffbg24/3fbffffffff5fffff7g12/7ffffdffeg17/efffcfffffffffefeff",
  "feg17/dbffeg21/dfdfdfdfffffdfdg19/ddffffffeffffag12/efeg17/eg31/dfffffd9g16/dfffcffdff",
  "dfdffffffbffdffdffffffffbg29/dffdg20/eg14/7ffbg50/7g18/bfbffffffff7fffff7effffag42/7ff",
  "d7g31/5ffdcfffffdf4fdfff5g11/dfdfffffffff7g31/dg12/ddfffffff7fdffffffdeg11/eg15/dg23/d",
  "fffffffdg51/dfffffefeg23/cfffffeeg15/dfffffdffffffeffffddg12/9g12/eg29/eg26/dfdg26/bf7",
  "g10/77g11/7fffff5ffff7ffffbfffffffdg21/bg54/dg157/eg53/bfffffbbg29/eg23/eg11/bg157/dff",
  "f7g25/eg15/df9fff7f9g57/6fcfff5g19/effffff7f7g27/7ffbg11/bffffbbfbffffffffbg12/bfbg30/",
  "7ffffeffffff7ffffffffbfffffffe7g29/dffffffff1g11/9g11/dfffff8g41/7g11/dffdg11/dg155/7f",
  "fefff6g28/7g26/eff7feg15/7f7fffff7eg21/7g19/eff7ff5ff7f52g14/7fffffff3ffffffdg16/b5fff",
  "ffdfffff2g11/7g41/4ffffdffffffbg155/"]

/-- Packed bitset 12 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask12 : Nat := sunMask% [
  "ffffffffeg17/bfdfffafffffffdg27/efffffffdg51/efdg157/dfdfffefag17/dfff6fffff5fff5fffff",
  "dfffffff7fdfdfffffffefdfffdfeg21/cg19/cfdfffffff6fcf5fffffffcfeg296/dg17/7ffb7ffffbg38",
  "/efffffdg38/eg12/5f6ffffffffe5g146/dffffdffffffdffff9dg28/effffff5fffffdg47/dg16/cfffd",
  "feg12/dffffd7fffffffff73g10/51g10/dbfffffeffffff7g11/dfffff5fff75g11/5g11/ag18/5ffff8f",
  "fff775fff7fdfffdg155/7fffff7g10/77ffff77f7ff77f7ffff7g10/77g12/7fff7g12/7g36/7fff77fff",
  "f7g13/6fbg14/7fffff7ffb7ff7ff7ff6ff7f7g18/6fffff7ffff7g11/7ffffffeg23/efffffefffff7g11",
  "/cfffffeg16/7g18/effffeg41/5g24/efefffffffff5feffeg12/efffffefbg20/9ffeg21/dfdfffdfdff",
  "fdfdfffcfdffdffffffffdffdffffffcffffeg14/efffffffffefcg17/dg14/9g11/9g17/eg20/dffdg38/",
  "dg20/eg12/efffffffbffffffffbg41/7g17/7g11/7fffff7effffag23/befeg18/dg12/7fffffffffdfdg",
  "10/ddfffffdg11/dfffffffffdfffffdfdg46/ddffffd5fffdffffffdg14/dffffdffffffffddg14/dffff",
  "effffffdfffdfffffffdffffcffffdg24/effffffdfdfffffeffffffdfcdfcfffffddffffffdg18/9fffdf",
  "ffffdffeffffffffdd9eg23/eg10/eg18/efffdg22/df9eg25/bg12/7g23/7g77/7fffff7g53/dg46/ddg3",
  "5/dg10/dfffffffffeffffeg10/5bg10/7f6ff77f5ff7fb7g11/7fff7bdg11/dffffeg33/7ffefff5fefff",
  "decfffde5fff7g13/efag21/efbfffffffffeffff7ffffff7ffff7ffffffeff7feg53/ag15/7ffffdg13/5",
  "g11/7fffef7g21/dg17/cfdg39/cf5fffffdg15/effffffffeg27/77g12/effffffffbg54/7ffffeffffff",
  "7fafff7feffffffffe7g14/dffffdfffffffffdfdffffff5g23/dfffffcfffff5ffffdg18/dffffbffffff",
  "fffdffffffffeg177/7ffffffbfffffffff77g10/7fbfffff7ffffffffbg12/77effff7g10/7g28/eg23/e",
  "7ffcffffc6g29/dff7fdeff7f6ffffff5g11/6ffffe7ffff4g23/eg18/4ff7fcffffffdffffffff7g146/"]

/-- Packed bitset 13 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask13 : Nat := sunMask% [
  "g28/dfffbg35/eg225/efefffffffffdfffffffffdfffffff5fff5fffffdfffffff7fffdfffffffeg29/eg",
  "19/efdg19/cfeg293/bff9g63/dg71/5g146/dffff8g12/dff7g25/effffffdffffbdg47/dg16/dg18/9ff",
  "ff87fffffffff73g10/77g12/dffffeffffff3g11/9g27/77g24/1ffff9g12/dfffffefffffafaffffffff",
  "bg24/effffeffffffffbffbg60/effffbg14/eg25/7ffff7ffffe77f7ff77feg46/7ffffffeffffeg14/eg",
  "21/efffffffbfff6fbg20/7ffb7ff3ff7ffeg23/ag22/7ffffffeg23/eg23/9fbg15/dg13/bg56/5g18/7g",
  "35/efffffeg21/dbffeg21/dfffdfdfdfffdg19/dfddffffffeffffeg16/dg25/bf9g14/bg10/dbg16/def",
  "fffffbfdfdfffdffbbffffdg38/dg33/affffbffbg50/7ffffffefeffeg17/7fffff7effffag14/effffff",
  "ffbg18/effdg12/7g19/5ffddfdfffdfffffff5g11/dg43/dg12/ddg45/ddg30/dg51/dfffffeffffffdg1",
  "1/dffffffdg18/9fffdfffffdg11/dd9eg23/eg29/eg26/df9g26/bf7g10/77g16/75g17/dg35/7g28/7dg",
  "163/effffeg11/bg23/bg17/bfffffbbg47/efffffeg26/dffffbfffffffddfffffffffddfffbg13/dg12/",
  "7fffffffff5g17/dfdg21/5g12/dg10/dfffff7dfffdfff7fff7fdfff5fdfff7fffffffffef7g19/7fffff",
  "dg33/7g21/cfdf5fffdg15/effffffffeg26/b77fbg17/bfbffffffffbg28/7g13/7ff7ffffefff7ff7fbg",
  "14/e7g14/dg14/dffffffff1g23/dfffff8g41/7ffdffffffffcffdg164/efffffefaf7ffffffbg21/7fbg",
  "24/eff7g17/7ffffffffeg17/efef7g19/efe7ff8ffff82fffffdffff9g11/bffffffdffffdeffffefffff",
  "f5fffffdfffff2ffffeg29/ag18/1ffff9g162/"]

/-- Packed bitset 14 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask14 : Nat := sunMask% [
  "g288/5fff7feg21/dfffffff1fff5fffffdfdfffff7fffdfffffffefffffdg23/cg17/eg11/7fff5ffffff",
  "fcfffdg294/5g13/7f7g47/dfcfdfffffbg11/7g11/1fff1fffffff7eg171/dffffeg42/dffffdffffffdg",
  "26/7g19/9dffdff7g10/cg18/dffff5f3g17/9ffd1fffffff1ffdg13/b7g10/bfffffd5ff75fffffefbfff",
  "5g12/d5ffddg12/dfffdcf7ff77dfff7fd5ffdg148/77g21/97dfffb77f7ff75ffff7ffffbfffffbf77g12",
  "/7fff5g27/97dfffffffffdg11/dffdffdf7ffffffff7ffff6fbg16/7fff7ffffff3g23/efffff2fffff77",
  "g11/7fff7ffffffeg17/efffffefffff67fff77g11/67fffff7g18/bg16/7fffffffffbffffffefeg17/bf",
  "fff7fff7f7fff7ffffff77fff77fffffefefffffffff77efffffffffefffffefffffebg17/bffdbffeg21/",
  "dbdf5fffcfffdfdfffcfdffdg18/cffffedbfff9ffffffefef7fffffffefcf5dg13/ddg16/dfffffdfff9f",
  "fffffb9g15/dffffffffcg14/dffag22/9ffffffdg20/eg12/e7fffff3bg46/3g17/7ff7fffbffff7g10/e",
  "ffffffbg22/efef7g16/d7g32/dfdffffffdffffffffdff7fffdfffffdffffddfdg26/ddddg16/ddffdfd5",
  "fffdffffdfdfffffffffbg17/9dffffbg11/dg11/dffdg41/dfffffdfffdfffffeg11/cfffffdffffdffdf",
  "fffffeg15/dfffffdg11/ddg12/9g12/effffefffffcg18/effddffffdg17/dfdfffffcg19/7f77fffffff",
  "fdf7g12/7fdfff5ffff7ffdfbffff5ffdg20/bbffff3fffff7ffffdffddg14/7g11/7e7ffdffd7g151/6ff",
  "ff6g23/3fff7fffff7g18/73dg16/6g18/cfffdf7fffdffff7ff7fffffefffdecfffdf5fff7g152/dfdfff",
  "bg13/dfff3fffffbag10/7g12/9g17/cg16/7g11/ddg11/cffffffdffffcfffffddffffedfffff7g22/bff",
  "ffff7g20/bbbg23/eg23/bffffff7ffffeg12/7g10/e7g29/dffffffff17fffff7ffffcg11/dfffff8ffff",
  "f57g22/dffdffffffff7ffdg23/dfff7g148/eff77fefff7g26/bf7g15/bbfffffffffeff7feffff7effff",
  "fffbf7ffffffffeffffffbg14/7g19/eff7ff4ff7f52g18/3fff3fbffffddfffff7fffffffffb55ffffcff",
  "fff2fffff75fff5fffffff9g15/bf1f7ffffffffefffffcffffdcdffffdffffff7f7g146/"]

/-- Packed bitset 15 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask15 : Nat := sunMask% [
  "ffffcfffbfeg11/5fffff5fffbfefffffffffcfffffag17/cg11/bf7g11/6g15/9g13/5g597/bff9g15/5f",
  "dg15/df9ffffffffdff9ffffffffbfffffddg31/effffffff9ff5fffef7g21/5g146/dfffe8g12/5ff55g2",
  "2/eee5ffff5dffdfbdffeg23/77g19/5ff5f97ffe67fff65g12/4fff6e69f9ff83fag17/df77fffeffffff",
  "ffcfcefc0f8ff11f9fffcfaefa8fcefcffffff7fff7fffdf7fffff77g12/dfdffbffffffaffe71g12/dfff",
  "fdfffde92fafffffffff7ffd5dfffdf7ffef6f7ffd5defefcc6fcfffff9ddbg18/3fbfffffff5dffff67g1",
  "5/dff6fcff5affdf9ffffffffddfcefedc4bfffefefef66ffffff7fff7ffff7f3ffe76f7ff76ffff6fe2ff",
  "ff3fffffbffeefffff7g19/7ffffffeffffag11/bffeef7g14/e7f6effff6ffbffa7fbff7ffffff7ff7fff",
  "ffff7ffb7ff3ff6fbeff6feg12/efbeffaffffeg17/7fffff7effffeg15/effeffeg11/6f6fff6f69fbfff",
  "ffeff7g14/bdffffa7g14/4ffff1ffffffefaefaafeefeffffff3fbffffff7f5g18/5ff7f5ffecf5g14/ef",
  "f6cffffdffbfdbg12/dfffddffffdbg24/dfffdfdf9fffdfdg19/ddg11/bg17/dg14/dffdg34/dbg14/cfd",
  "cffcffdffdfdfff9fffffcffcffffffffbg20/bffffffff9ff9g20/effcffffffbffffbffbff7g20/bg21/",
  "bfb7f3ffffffeff7feffffffffb7g14/effffag17/7bffff3fffffffff7f7fff7f6fffddg22/7ffffffff5",
  "ff44fdff7df4fdfff5g11/dfd7ffffffff7fff7g16/eg10/d5ff7ffdffeff45g13/eff6efffffffffbfeg1",
  "5/95ffffe6efffffffffd6ffffdffffff5dffffeg17/7g28/97ffffefeffff4g10/e6ffffffcfffffeag15",
  "/dfffffd5ffffeef7ffdd9effeff7ffff1fffd7fffffff6ffcfdg10/7ffffdf5ffffffeffeg23/cf1g26/b",
  "f7g10/77fffffffffefeffff67ffff7ffffaffffff55g21/bf7g11/7g21/effffff45g10/4g191/efbffff",
  "ffbg10/beffefbg12/bg15/efeffeg14/efffefeffeg14/effeeefffdcdg15/ddfffdddg15/c6cffffffff",
  "fd5f7ffeefeffc4fefffffffff7ffffddfdfffffffffeg11/5f7fffffffff4f7ffffffffe4f4fff6c4bfdf",
  "ff3g11/dg13/eg15/9fdfff1fffffcfffff1fdg45/6fcfffag19/effffffffeg27/77ffffe7fffe6ffffef",
  "f7fffffffffefefffeg11/7fffff7g23/7ffffeefffff677fffffffff6feffe7g29/dffffffff1ffcffffe",
  "eff8fefffffffffdfffff8feeg38/7fbffffffdfffffdg11/dg156/efffaf67g20/e66ffff6fbffffffffa",
  "fff7ff7ffffffff6ff6feg15/777ffff67eg16/b6fee67fffff7g12/eff6ff9fffd82fffe6ffffff7ff75f",
  "ffffd7fffeffdffecdcffecc2ffff95ff75fcffeff2ffefeffffff7ff77ffff77g28/effbfff51g11/dg15",
  "0/"]

/-- Packed bitset 16 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask16 : Nat := sunMask% [
  "ffffcfffbfeg11/5fffff5fffbfefffffffffcfffffag17/cg11/bf7g11/6g15/9g13/5g597/bff9g15/5f",
  "dg15/df9ffffffffdff9ffffffffbfffffd5g31/effffffff9ff5fffef7g21/5g146/dfffe8g12/5ff55g2",
  "2/eee5ffff5dffdfbdffeg23/77g19/5ff5f97ffe67fff65g12/4fff6e69f9ff83fag17/df77fffeffffff",
  "ffcfcefc0f8ff11f9fffcfaefa8fcefcffffff7fff7fffdf7fffff77g12/dfdffbffffffaffe71g12/dfff",
  "fdfffde92fafffffffff7ffd5dfffdf7ffef6f7ffd5defefcc6fcfffff9ddbg18/3fbfffffff5dffff67g1",
  "5/dff6fcff5affdf9ffffffffddfcefedc4bfffef6fef66ffffff7fff7ffff7f3ffe76f7ff76ffff6fe2ff",
  "ff3fffffbffeefffff7g19/7ffffffeffffag11/bffeef7g14/e7f6effff6ffbffa7fbff7ffffff7ff7fff",
  "ff7f7ffb7ff3ff6fbeff6feg12/efbeff2ff7feg17/7fffff7effffeg15/effeffeg11/6f6fff6f69fbfff",
  "ffeff7g14/bdffffa7g14/4ffff1ffffffefaefaafeefeffffff3fbffffff7f5g18/5ff7f5ffecf5g14/ef",
  "f6cffffdffbfdbg12/dfffddffffdbg24/dfffdfdf9fffdfdg19/ddg11/bg17/dg14/dffdg34/dbg14/cfd",
  "cffcffdffdfdfff9fffffcffcffffffffbg20/bffffffff9ff9g20/effcffffffbffffbffbff7g20/bg21/",
  "bfb7f3ffffffeff7feffffffffb7g14/effffag17/7bffff3fffffffff7f7fff7f6fffddg22/7ffffffff5",
  "ff44fdff7df4fdfff5g11/5fd7ffffffff7fff7g16/eg10/d5ff7ffdffeff45g13/eff6efffffffffbfeg1",
  "5/95ffffe6efffffffffd6ffffdffffff5dffffeg17/7g28/97ffffefeffff4g10/e6ffffffcfffffeag15",
  "/dfffffd5ffffeef7ffdd9effeff7ffff1fffd7fffffff6ffcfdg10/7ffffdf5ffffffeffeg23/cf1g26/b",
  "f7g10/77fffffffffefeffff67ffff7ffffaffffff55g21/b77g11/7g21/effffff45g10/4g191/efbffff",
  "ffbg10/beffefbg12/bg15/efeffeg14/efffefeffeg14/effeeefffdcdg15/5dfffd5dg15/c6cffffffff",
  "fd5f7ffeefeffc4fefffffffff7ffffddfdfffffffffeg11/5f7fffffffff4f7ffffffffe4f4fff6c4bfdf",
  "ff3g11/dg13/eg15/9fdfff1fffffcfffff1fdg45/6fcfffag19/effffffffeg27/77ffffe7fffe6ffffef",
  "f7fffffffffefefffeg11/7fffff7g23/7ffffeefffff677fffffffff6feffe7g29/dffffffff1ffcffffe",
  "eff8fefffffffffdfffff8feeg38/7fbffffffdfffffdg11/dg156/efffaf67g20/e66ffff6fbffffffffa",
  "fff7ff7ffffffff6ff6feg15/777ffff67eg16/b6fee67fffff7g12/eff6ff9fffd82fffe6ffffff7ff75f",
  "ffffd7fffeffdffecdcff6cc2ffff95ff75fcffeff2ffefeffffff7ff77ffff77g28/effbfff51g11/dg15",
  "0/"]

/-- Packed bitset 17 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask17 : Nat := sunMask% [
  "g741/7g40/bg78/7g150/eag39/efeg70/effffe7g16/eeeffbffbbfeg20/7fffeg11/effefeff7ffffffe",
  "g62/ef3g23/b2fafffffffff7g10/7ffffff7g11/6fefffffbg21/bfbg33/6feffffffffbg11/efffff7g1",
  "8/7ffffffff7f3ffe77f7fff7ffffeff6g13/eeg32/effffag14/eg17/e7f6ffffffffbffe7fbfffffffff",
  "7ff7fffffff7ffb7ff3g23/efbfffag22/7ffffffeffffeg21/eg11/6f6fff6f6g33/7g14/6g17/effefff",
  "fffff3ffffffff7f7g21/7f7g23/6eg34/bg164/eg11/bfffffeffeffffffffbg53/effeg60/bfbfffffff",
  "ffeg13/bg15/effffag23/3g11/7fffff6g36/7ffe6fffffff6g29/7fff7g40/e7g13/effeeg149/eag27/",
  "eef7ffffffffeff7g17/6ffeg12/7g16/eg25/bg28/7g10/7g18/7g16/7g36/7g21/efffffff7g10/7g191",
  "/eg20/effeg50/efffeffffeg14/effeefffffeg39/eeg11/7ffffeefeg15/7g31/7fffffffff7g10/e6f6",
  "fff6e6g32/eg21/bg11/bg49/eg207/3ffefffffeffffeg15/afeeg38/7g183/efffag41/efff7ff7g29/7",
  "ffffffefeg335/"]

/-- Packed bitset 18 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask18 : Nat := sunMask% [
  "ffffefffbfeg21/bfeg59/eg627/bffbg15/7g79/eg11/7g179/ag16/7g24/eg11/bg27/77g25/7fff6fff",
  "f77g19/bffffbffag20/7g17/effffffbg10/ebfeffeg23/7g24/bffff3g22/ebafag47/bffbg54/efefff",
  "effffbg14/efeg23/7ffff7ffffe76f7ff76ffffffeg11/bffeg33/effffag14/eg18/7g10/bfff7fbg20/",
  "7ffb7ff3ff7ffeg17/efffffag22/7ffffffeg23/eg14/7ffffffffbfbg29/bg33/bg20/7f7g21/7g205/b",
  "g17/eg20/effeg72/bffffbg60/effffeg24/effffag23/3g54/7fffeg13/7g65/efff7g13/efffeg11/eg",
  "22/7g23/7g53/7ffffffeffff7g24/eag28/effffffbeg15/7fffffff6g22/7ffffffeg28/3g26/bf7g10/",
  "77g16/77g16/77g35/7g28/77g10/7g193/bg17/beg33/eg19/efffefeg80/7f7fffffffff7g41/7f7ffff",
  "fffff7g11/7g14/7g25/eg21/7fffffefffff7g49/efffeg203/3g29/ag229/af7g28/7fbg12/7ff7fffff",
  "fff6ff7g17/77g25/6fef7g19/efffffbffffa2fffeg10/77ffffff7g10/efefffeeffffff7ff77fefffff",
  "2ffffeg16/7g31/bfff7g163/"]

/-- Packed bitset 19 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask19 : Nat := sunMask% [
  "ffffffffbg23/bg77/bg13/7g616/7g19/bg68/bff7fffff7g173/ag12/7g26/efeg40/7g19/7ffffb7ffe",
  "e7fffe7g19/bfbffbffeg20/7g15/efeg17/bbfeefeg23/7g17/bfffffffffef3g22/ebafag47/bg57/eg1",
  "0/bg12/efffefffffffefef66ffffff7ffffffff7ffffe76f7ff76ffffefeg14/eg33/effffag11/bfffef",
  "7g26/bffe7ffff7ffffff7ff7fffffff7ffb7ff3ff7g20/efbfffaffffeg17/7ffffffeffffeg15/efffff",
  "eg20/bg10/7g54/bg20/7f7g29/7g215/eg14/bfffffeffeg29/bffffffffbg33/bg10/7g42/bff7g38/ef",
  "fffag17/7fffff3g45/7ffffffff7ff66g73/7ffffffff67g13/effeeg149/eag28/effffffbeffeg20/6f",
  "feg19/7g33/ef3g347/bg18/effeg50/effffffffeg170/bg47/bfffffefffffbg257/3ffefffffeg20/af",
  "eeg40/bg185/ag23/e7fffff7fbg12/7ff7g29/7g25/b7g317/"]

/-- Packed bitset 20 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask20 : Nat := sunMask% [
  "g741/7g31/9ffffffffbg50/5g27/5g151/cg12/dff5g25/e5ffffddffdffdg26/7g20/dffdff7ffffffff",
  "7g25/dffag17/dff7g18/8f8ff19f9fffffbfffffcffdg10/7fffdg21/dfdg13/75g12/dg10/d2fag20/7f",
  "fef6f7g10/e6fcfffff9g21/bfbffffffffdffff67g44/efffffffeg17/7ffff7ffffe76f7fff6ffff7g50",
  "/effffag14/eg17/e7f6g12/7fbg20/7ffb7ff3g25/bfffag22/7ffffffeg38/7f7g33/dg20/4ffffbg12/",
  "effffeffffff3g10/5g18/5ffffdg23/6cg33/dbg24/dfffffdf9fffdfdg19/ddg11/bg70/dbg16/deffcf",
  "fdffdfffff9fffffcffcffffffffbg29/dffdg20/effcg14/bg47/bfffffffffeg13/bg15/effffag23/7g",
  "22/dg31/5fffcfffffdf4fdfffdg11/dfdfffffffff7fff7g27/dg13/7g13/efffeg149/eeg15/dfffffdd",
  "fffffef7ffddfffffff7ffffdfffdffffffff6ffdfdg10/7ffffdffffffffeg26/dfdg26/bf7g10/77g17/",
  "7ffff7ffffbffffff5g22/bg13/7g21/effffffd7g10/5g217/bg12/bg35/efffeg19/efffeffffdcg16/d",
  "dfffdddg16/7cfffffffffd5g11/7feg14/ddfdg21/5f7fffffffff7f7ffffffffe5f4fff7cfffdg29/eg1",
  "5/dfdfff7fffffdfffff5fdg45/6fcg23/effffffffeg27/7g11/7ffffeg30/7g29/7ffffeffffff777fff",
  "ffffff7ffffe7g29/dffffffff1g11/9g11/dfffff8g41/7g14/dg11/dg156/efffaf6g39/afff7ff7ffff",
  "ffff6ff7feg15/7ffffff67eg17/6fef6g19/eff7g290/"]

/-- Packed bitset 21 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask21 : Nat := sunMask% [
  "g288/5fff6fafffag11/7fdfff95ffffff3fff5fffffd79fffff5fffd7ffffffeg21/a7ffffffcfffag13/",
  "cfffefffffff7fff45ffffffcfffdg27/bg13/efffffffffafffffffbfffffffffefag17/eg15/bg25/eff",
  "fefeg151/6feff4g15/7f7g26/effbg12/2ffdf8ffffff6ffff6fffff3g12/7ffff1fffff56feg15/6fedf",
  "5g150/dff7fcg15/5g26/cffffc7fffffdg17/effffffff5fffffdfbg11/95ff5ff6g29/cfff7g19/dfdf9",
  "g11/cfffffff8f8fff9f9g11/cfafffffffefffffff9g15/dfff9fdfffffcfcfffffffffefef6fffffffdf",
  "cfdfeffffeg15/7ffbfb7g20/efeffag12/afefffffffffafaffffff7abffbff7g30/efe7666fff66ffeff",
  "fffcfedg16/dfbf9791ffffff3fff4ffff7f7bf9ffb3fbf33g18/3fbff7ffafaffffff7ffffffff97d1fff",
  "fffffcfefffffffffcfedffcf64g12/6fbg14/7bffff7ffffff3g10/7g18/2g22/3ffbffbeg17/eg11/6ff",
  "ff76ffff7ffffff4fefff7ff7g11/dff9fbg18/7f78faff8g12/4fe7fdffffff3fbff7ffffffffbff3ffff",
  "ff5ff5f77ffff5cfefffffffff5fedf5efeff6cfefffefefefefff2g17/9bg10/cfffffdfdffffcdfdf1fd",
  "fffffdfdf3g25/cffffadffff9ffffffefefffffffffefcf4cefcf6cdg27/ddffdf99g16/dfffcffcffdf9",
  "ffffffbg14/ag11/bffbffffffffdf9bffdffdg17/effcffdffffffefcfffffbg13/dfffdf9g11/dg15/bf",
  "bg19/2fbfffffcfcfffafffefff8fdfffbfffffff4fefefffffff4fef6f7fff7fffdfdfcfcdfeg22/bbfff",
  "ffffffdffffffdfcfcffedfbfbbffffffdfdfbbffffffefeffeffffffffedfbffffffdfdddfffdg15/efef",
  "feefcdfeffcg13/ag15/d7bg17/dfffdfffffff5g10/72g17/dg11/8fffff9fffd7ffffef6fffffffffc7g",
  "12/dfefffeeg15/dfffffdg11/ddg12/9g12/effda8g10/bffffd9ffffdfbeffdcffffddfffffffeg14/df",
  "cfffffdffffffffe5fffff76g10/7g18/4ffff7dfffbfffffffdg21/afffffafbfffbdg22/ef6fffffffff",
  "e7effffd6g151/effffeg18/bffffbg29/bfffffbbffffbffffffaffffeg12/eg29/effffeeffffeeg152/",
  "dff3g14/dg14/3g11/9f8fff1f9fffffffff3fddg22/afffffffff5fddffffffff6g13/edffefcdffffcff",
  "f7ff777g18/bfb7g19/7bfaffb3fbff7fffffbg12/7feff7ffe7g16/bfbb7ff7f77fefffffffff7ff7ff7f",
  "ffe7ffefffffffff6ff77g13/9ff59fffffff3fffdffff7df9fffffffff3fdfffff8g11/7g17/dffdff5ff",
  "5ff7ffdg20/6ffd7g151/6ff76feff73g36/7fffffa7fbfbfffffff6fe76affffffffafbfffa7b3fffff3e",
  "fffffffbfffffffff7fff7g11/67ffeff6efffff6ff7f56g14/7fffffff7g17/7fffffd5fffffdfffff6g1",
  "1/6ffffffff7ffffffffdfffff7ff7ffffffff4g11/cg10/dg150/"]

/-- Packed bitset 22 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask22 : Nat := sunMask% [
  "g294/afffag13/dfffdfffffff7fff7fffffdfffffff5g11/eg71/cfffdg339/eg15/2g11/6ffffeg29/7g",
  "18/6fedf7g237/5g104/8f8fff9f9g11/cg17/dg15/dfff9fdg29/dfcfdffffffeg15/7g26/eg38/7g44/e",
  "ffffeg42/bfffeg37/7g26/7g28/ef6g13/eg29/bg29/ag25/bfffeg35/eg17/7g14/dff9g20/7ff8g17/6",
  "ff7ffffffff7g23/5ff5f77ffff7g18/effff6g12/efffag17/dg11/eg13/dfff9g37/dfffffdg35/dg31/",
  "dfdg17/dfffcfffffdf9g21/ag11/bg11/df9g45/bg19/dg27/bfbg21/bfffffffdfffffffefff9fffffbg",
  "35/dfffdg43/dfcfcfffdfffbfffffffdfdfffffffffefeg21/dfdfffffdg21/efcfffffcg29/dg23/dfff",
  "ffffdg10/7g30/9fffffbfffd7g30/dffffffeg15/dfffffdg38/effdfeg16/dfffffffefffdffffddg58/",
  "7g18/7ffff7dg88/d7g156/eg60/bg11/eg17/eg35/efffffeg152/dff3g14/dg14/3g11/9f8fff1f9ffff",
  "fffff3ffdg22/efffffffff5fddg34/cffffff777g18/bfbg23/efffbfbg23/effffff7g16/bfbffff7f7g",
  "26/eg27/9ffdffffffffbffffffff7df9fffffffffbfffffff9g11/7g17/dffdfffff5ff7g23/effdg155/",
  "7fffff7bg43/7fbfbfffffff6ff7feffffffffeffffff7ffffffffeg37/eff6eg293/"]

/-- Packed bitset 23 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask23 : Nat := sunMask% [
  "g288/5fff7fafffag13/dfffdfffffff3fff7fffffdfbfffff5g11/eg29/cg29/7fff4fffffffcfffdg289",
  "/6ffff6g60/2ffdfaffffff7g28/3g24/6feg153/dffffeg15/dg65/5g19/bg64/9g77/9g23/7g11/dfeff",
  "ffeg15/7ffbfb7g20/eg17/afefffffffffbfaffffff7bg37/efefe66fffefffeg27/bfb7b3ffffffbffff",
  "ffff7f7bfbffbg24/3fbfffffffbg15/b7f3g20/efefffef6g13/6fbg14/7bffff7ffffff3g10/7g18/2g2",
  "9/eg29/6ffff77g11/6fffff7g17/bfbg26/ag24/3fbg27/7g17/7feff7efefffffffffefffefefffag17/",
  "9bg23/edfff1fffffffdg29/cffffedffffbg18/efff4g39/dfdbg16/dffffffeffdfdffffffbg14/ag23/",
  "dfdg24/effefffffffffefffffffbg19/9g29/bg19/bfbfffffffdfffffffefffbfffffbg19/efef6g11/d",
  "fffddfeg40/dffffffeg14/dg11/effeg20/dddg21/effeffcfffffeg13/ag15/dg19/dg11/dg29/dg11/9",
  "fffff9fffdg17/dg13/dfffffeeg15/dfffffdg25/bg15/dfbg16/bg16/ddg24/eg15/5fffff7g11/7g23/",
  "7g12/dg70/7fffffd7g151/effffeg23/bg29/bfffffbg12/eg17/eg29/efffffefffffeg152/dff3g14/d",
  "g14/3g11/bfbfff1f9g45/dfdg23/edffefcdffffefff7ff77g19/bfbg27/bfbg21/7feg23/bfbffff7g14",
  "/7ff7ff7fffffffeg27/9ffdbfffffff3ffffffff7dfbfffffffff7fffffff8g11/7g17/dffdfffff5ff7f",
  "fdg20/6ffd7g151/efffffefffbg42/affbfbfffffffefeffaffffffffafffffffbfffffffeg37/efffeff",
  "fff6ff7ff6g47/5g11/6g11/6g17/dfffff7ff7g20/cg161/"]

/-- Packed bitset 24 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask24 : Nat := sunMask% [
  "g294/afffeg17/dfffffff7fff5fffffdfffffff5fffdfffffffeg29/eg17/efffeg19/cfffdg342/bg12/",
  "3ffdffffffff7g28/9fffff5g18/7ffff7g153/7fcg15/dg31/dg33/5g19/9fffdg36/7g35/dfffffff8f8",
  "fff9f9g11/cfffffffffefffffffdg15/dfffdfdg29/dfefdffffffeg15/7ffffb7g20/efeg27/bfafffff",
  "f7fffffff7g44/efffffffeg21/d7d3g10/cffff7ffffdg27/3g25/d7d1ffffffffcg17/ef64g12/6fbg20",
  "/7ffffff3g29/2g22/7ffffffeg35/7ffff7g27/dg26/8ffffbg12/6g11/3g16/7ffffff5ffdf77ffff5g2",
  "3/6cfffffffffefefffeg17/dbg10/cg13/dfdfdfffffffdfdg27/effffadffff9ffffffefeg49/dfffdfd",
  "bg16/dfffcffdffdfdffffffbg14/ag14/bffffffffdfdfffdffdg23/dg14/bg69/bfbg15/eg49/dg43/df",
  "cfdfffdg11/dfdfffffffffeg23/dfdg49/eg15/dg23/dfffffffdg51/dfffffffeg23/dfffffeeg15/dff",
  "fffdg11/ddg12/9g12/effdf8g15/ddfffffffeffffffffddg46/77g10/7g18/5ffff7ffffbg29/ag54/d6",
  "g156/eg53/bfffffbbffffbffffffeg17/eg41/eg152/dff3g14/dg26/9f8fff1f9fffffffff3ffdg32/df",
  "ddffffffff7g25/effffff777g20/bg21/bfaffbbfbffffffffbg14/eg23/bffffff7ffffeg20/7ffeg30/",
  "dffffffff3ffffffff7ff9g17/8g38/5ff7g23/7ffdg155/7fffff77g42/b7g11/6ff7faffffffffefffff",
  "f7fffffff3efffffffbfffffffff7fff7g15/eff6eg293/"]

/-- Packed bitset 25 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask25 : Nat := sunMask% [
  "g288/5fff7fafffag13/dfffdg11/7fffffdfffffff5ffff7ffffffeg21/e7g40/67ffffffcfffdg27/bg3",
  "1/bfffffffffefag33/bg25/efffeg153/efeffeg63/dfag60/efeg201/efffff7g23/effffffff7g19/bg",
  "62/dfdg21/9fffff9g11/dfag35/dg23/6g11/dfeffffeg18/bg23/effffag12/ag11/afffffffffeg37/e",
  "fffeeefffeg43/bffffffff7f7g30/3fbff7ffefeg15/b7f3g20/efefffef6g13/6g16/7bg11/3g29/2g29",
  "/eg29/6ffff76g11/6fffff7g17/bg22/7affffag12/eg11/3ffff7g24/7g17/7ffff7eg11/efffffefff2",
  "g17/dbg16/dfdffffedfff5g11/3g25/dfffffdffffbg18/efff6g39/dfdbg16/dfffdffeffdfdg21/ag23",
  "/dfdg24/effdfffffffffefefffffbg19/dg29/bg19/3fbfffffffcfffffffefff8g25/6fef6f7fff7ffff",
  "fdfffcffeg23/bg16/dfffdffeffbfbbffffffffdfbbffffffffeffeffffffffeg35/effeffdfffffeg29/",
  "dg31/dg11/ag17/dg11/8fffffffffdg38/eg15/dfffffdg25/bg15/dfbg15/dg17/ddg24/eg21/7g11/7g",
  "23/7dg82/7fffffd7g151/effffeg53/bfffffbbffffbffffffeffffeg12/eg29/efffffefffffeg155/bg",
  "29/bg11/bfbfffbfbg35/eg35/efffffefffffefff7ff77g19/bfbg27/3fbg21/7fefffffe7g16/bfff7ff",
  "7g14/7ff7ff7fffffffeg27/9ffdffffffffbffffffff7df9fffffffff3fffffff9g11/7g17/dffdff5ff5",
  "ff7g23/6ffd7g583/"]

/-- Packed bitset 26 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask26 : Nat := sunMask% [
  "ffffffffaf7bf0cb13f0111df08513f0011ffff33bg13/10ff5fbbbbbf44555fcffd7fffffff015d9f51f1",
  "1ff03f9f005f5f001fffbf11ff8f999ff0793fffffff4c555fffffff22b3ff0c310f00314f09312f0031ff",
  "ff33bg13/23f33fd9b9bf5f754fcf7f6fffffff11359f99b9df00318f207f4f00b1ff20f90fafb9cff471a",
  "f3373ff403f1ffffffffabbaf4c554ff0114f48112f4019ff7ff3bg13/44f11fd99dbf455f4fcf756fffff",
  "ff491f8f40911f40318f4f5f4fffffff68310feffffff1513f7333ffc4111ffffffff2b3bf3f37bff2336f",
  "2a3b3fbabbff3f33bg13/22f37fbfbbbf66776fe6776g19/2373afbfffff6677ff62332fffffffff732f33",
  "3fff62333fffffff23ffbf0cff0f00ff6f4cff6f00g22/00ff5fffffff64ff4g13/09ffff24ff1f00ff8f4",
  "0ff4f23ffff21ff0ffffffff0ff6f33fffff2ff7fffffff62b3bf6e333f42b15f59513f5111g20/45f55fd",
  "ddfffefffffc4757fffffffff15bf44931f48319f405f5f5091ff60f3fffffffff0513ffbbfff40515g152",
  "/2bbaffc998ff0f94ff91b2fffffffff3bbg14/0ff1ff999bff45d4ff4fd7fffffffff3f8ff2dd3ff039df",
  "ff5f4ff4ddfff8990fffddcff8d9aff33bffff191g295/3bbfff1d115f31115f1b117f1191ffff33g14/33",
  "f3ff9999ff5f55ffd5f57fffffff3197dfffffff1131df115f5fd999ffbf195f9f9ffff1517f7777ff5511",
  "5fffffff22b3af2e336f22336f2a332f333bff3fb3g15/2f3ffffffff66776fe6776fffffff23b7af22b33",
  "f2233ef227f6f2233ff23332fafbbafff732f333ffffbbbbfffffffa2b3efffffffa23f6f8a19ffc21g27/",
  "9b9dfff6556fcf756fffffffe355cffffffff2f1cf865f4fc755ffa2336f9ff9dff255efb333g14/aaffaf",
  "0c5f2fffffff085f2f4c7fff7f7g15/4cff5f9fdfbfcc5f4fdf7f7fffffff095f8f08df1ff87f8f885fff1",
  "95fffffffff9fdf8ff85f3f3b7fff487f1fffffff67ffef4d5fcf475fcf4f5ffff5g22/45g10/555fcg13/",
  "4d5fcfe5dfdf557fdf4f5fcf45g10/cfdfcff55fef777fff455fffffffff22bfaf0c110f44556f09112f1f",
  "11ffbfbbg14/00f15f9999bf44554fc4756fffffff0f158f00915f4677cf045f6f0411ffa8d98f8f999ff0",
  "513f3333g14/aafbbfaebbff8899df88f9bf8899g20/88f9dfffffffdddddffcfdffffffff89dd9f88999f",
  "b9b99fffffff99b9ffa8b99f8ff99fffd9bfbbbbffd9d99fffffff22bfaffe9f4f001f4f0c1f2f201g21/4",
  "4ff5fffffffc4ffffccffefffffff011f8f009f1f083f9f88ffcf889fffffffffcfffeff0ffff333fff401",
  "f9fffffff26b3af2e3f2f22336f2a3f2f223bff3f33bg13/22f33fbbbbbf6f776fe6776fffffff2f37afff",
  "ffff3333bf337f7f333fffffffffafbbaff2733f3333ff63f33fffffff22bfaf2c3f0f403f4fffffff013f",
  "ff3f3fbg13/10ff1fffffff4f7f4g13/2f3faf55ffff8fbf8f007f4f00ffff203f0f9fbf8ff17fff333fff",
  "403f1g13/4c554f00514f3b773f0051ffbff3g20/99d9bf44554fd575ffffffff21558f10d11f20718f107",
  "fffc8d9fff2510f8fd98ff2712f33f3ff60531fffffff22b3ff0c315f22b3ff08917f4011ff3f3bg14/22f",
  "37f9999ff44f55fc4757fffffff011ddf04915f003fdff05f5f1111ff64555ffffffff8d9ff7777ffc8b9g",
  "14/4c1b8ff4194fcc99af6f3bff7ffbbg13/44f95fddf9bf4f5d4g13/451dcfe6bb3f64399f445fcf6419f",
  "f64f90ffffffff4592ff77fff4439g14/0c118ff0114f08132f1111g20/01ff1f99f9ffffffffc47d6ffff",
  "fff01378f00b1ff00318f005f4f0f11ff28110f9fb9aff1513f7333ff44555fffffffaebfaf9cff8fccdfc",
  "f8cf9bfc899g20/88f99fffffffecddcfccfdffffffff8d9d8f9b999f88b98fffffffc899ffb8998f8f998",
  "ff8f9afbbbfffec99ffffffff3ff7af5fd74fffffff1f912f5f91g26/9f99bf5fd54fdff56fffffff1fd58",
  "f9f9dff9fb9cfffdf5fbf99ff3f910g13/7fffffdf999fffffff22f3ff9f93ff8a99ff2a9fff0291ff7ff7",
  "g14/02f1ff9bb9ff5fddffc6f5ffffffff0b95ff9a99ff13b1ff22dfff2291fff291ffeffdfff2f7ff37f3",
  "ffc7f7ffffffffeeffef1f551f03f54f6e77ff0855ff3f77bg13/20f51fbbffbfccddffc475ffffffff0f5",
  "5ff00d71f047d8f01dfffffffff205f0f9fdd9ff0552ffffffff2551fffffff22b3ffffffff0f134ffffff",
  "f0011ff7f37g14/80f15fffffff44f54fc4756fffffff0115cf04915f00f1cf005f4fc655ff22336f8fbfc",
  "ff0716f3333ff41115fffffff23ffaf3c5f0f005fff899faff11fff3f3g21/dddfffc45f4ff57f6fffffff",
  "01ffcf019f1f043f8fffffff001ffff01f0f8f9f8ff8dfafffffffd01f1"]

/-- Packed bitset 27 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask27 : Nat := sunMask% [
  "ffffffff2f3bf0c111f00115f08113f0011ffff33bg13/00ff1fbbbbbf44555fcf757fffffff01159f11f1",
  "1ff03f9f005f5f001fff2f11ff8f999ff0513fffffff44555fffffff22b3af0c310f00314f08312f0031ff",
  "ff33bg13/22f33f99b9bf4f754fcf7f6fffffff11359f99b99f00318f007f4f0031ff20f10f8fb98ff0712",
  "f3333ff403f1ffffffffabbaf4c554ff0114f48112f4011ff7ff3bg13/40f11fd999bf445f4fcf756fffff",
  "ff411f8f40911f40318f4f5f4fffffff60110feffffff1513f7333ff40111ffffffff2b3af3f333ff2336f",
  "2a333faabbff3f33bg13/22f33fbfbbbf66776fe6776g19/2233afbbffff6677ff22332fffffffff732f33",
  "3fff62333fffffff22ffbf0cff0f00ff4f4cff6f00g22/00ff1fffffff44ff4g13/01ffff00ff1f00ff8f0",
  "0ff4f22ffff20ff0ffffffff0ff2f33fffff0ff1fffffff62b3bf6e333f40115f59113f5111g20/44f55fd",
  "ddfffefffffc4757fffffffff159f40911f40319f405f5f4011ff60f1fffffffff0513ffbbfff40111g152",
  "/2bbaffc998ff0f94ff8192fffffffff3bbg14/0ff1ff999bff45d4ff4fd7fffffffff1f8ff0991ff0399f",
  "ff5f4ff45dfff0190fffddcff8d9aff33bffff191g295/33bfff1d115f11115f19117f1111ffff33g14/33",
  "f37f9999ff5f55ffd5f57fffffff1115dfffffff1131df115f5f9999ff3f115f9f9fdff1517f7777ff5111",
  "5fffffff22b3af2e332f22336f2a332f3333ff3f33g15/2f3ffffffff66776fe6776fffffff2337af22b33",
  "f2233af227f6f2233ff22332fafbbafff732f333ffffabbbfffffffa2b3efffffffa23f6f8a11ff821g27/",
  "9b99fff6554fcf756fffffff8315cffffffff2f1cf825f4fc655ffa2336f9ff9dff2516fb333g14/aaffaf",
  "0c5f0fffffff085f2f4c5fff7f7g15/4cff5f9fdfbf4c5f4fdd7f7fffffff095f8f08df1ff87f8f085fff1",
  "95fffffffff8fdf8ff85f3f3b7fff485f1fffffff67ffef4d5fcf455fcf4d5ffff5g22/45g10/455fcg13/",
  "455fcf45dfdf557fdf4f5fcf45g10/cfdfcff55fef777fff455fffffffff22bfaf0c110f44554f08112f1f",
  "11ffbfbbg14/00f11f9999bf44554fc4756fffffff0f158f00911f4475cf005f4f0011ffa8998f8f999ff0",
  "513f3333g14/aafbbfaebbff8899df88f9bf8899g20/88f99fffffffdddddffcfdffffffff899d9f88999f",
  "99b99fffffff9999ffa8999f8f999fffd9bfbbbbffd9999fffffff22bfaffc1f0f001f4f081f2f001g21/4",
  "4ff5fffffff44ffffccffefffffff011f8f009f1f003f9f88ffcf889fffffffffcfffcff05fff333fff401",
  "f1fffffff22b3af2e3f2f22336f2a3f2f2233ff3f33bg13/22f33fbbbbbf6f776fe6776fffffff2f37afff",
  "ffff3333bf337f7f333fffffffffafbbaff2733f3333ff62f33fffffff22bfaf0c3f0f003f4fffffff003f",
  "ff3f3fbg13/00ff1fffffff4f7f4g13/2f3faf55ffff0f3f8f007f4f00ffff203f0f8fbf8ff17fff333fff",
  "403f1g13/4c554f00514f3b733f0051ff3f73bg19/99d9bf44554fd575ffffffff01558f00d11f00718f00",
  "5fff88d9fff0510f8fd98ff0512f3373ff40511fffffff22b3ff0c115f2233ff08117f0011ff3f33g14/22",
  "f37f9999ff44f55fc4757fffffff0115df00915f003fdff05f5f1111ff64555ffffffff8d9ff7777ffc899",
  "g14/4c190ff4194fcc99af6f3bff7ffbbg13/44f91fddf9bf4f5d4g13/451d8f66bb3f44399f445f4f4419",
  "ff64f90ffffffff4592ff77fff4419g14/0c110ff0114f08112f1111g20/00ff1f9999bfffffffc4756fff",
  "ffff01158f0091ff00318f005f4f0f11ff20110f8f998ff1513f3333ff44555fffffffaabbaf8cff8fccdf",
  "cf88f9bf8899g20/88f99fffffffccddcfccfdffffffff899d8f99999f88b98fffffff8899ffa8998f8f99",
  "8ff8d9afbbbbffc899ffffffff3fb3af5fd54fffffff1f912f1f91g26/9f99bf5fd54fdff56fffffff1f95",
  "8f9f99ff9fb98fffdf5f9f99ff3f910g13/7fffffdf999fffffff22f3ff1f91ff8a99ff0a9fff0291ff7ff",
  "7g14/02f1ff9b99ff4fd5ffc6f5ffffffff0395ff8a99ff13b1ff02dfff0291fff291ff8ff9fff2f3ff33b",
  "3ff46f5ffffffffeeffef1d551f00f54f6e77ff0055ff3f77bg13/00f51fbbffbfccddffc4757fffffff0f",
  "55ff00d51f00758f005fffffffff205f0f9fdd9ff0552ffffffff0551fffffff22b3ffffffff0f114fffff",
  "ff0011ff3f33g14/00f15fffffff44f54fc4756fffffff0115cf00915f00f1cf005f4f4455ff22336f8f9f",
  "cff0516f3333ff40115fffffff22bfaf0c1f0f001fff889faff01fff3f3fbg19/dddfff445f4ff47f6ffff",
  "fff01ff8f009f1f003f8fffffff001ffff01f0f8f9f8ff8dfafffffff401f1"]

/-- Packed bitset 28 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask28 : Nat := sunMask% [
  "g154/7g10/7fcfff773fff77g23/7bffffdffff774fffff7g10/d9g10/dbg10/5fffffd5fffffefff75eff",
  "ff7ffff7f3g165/7f6ffb7f3fffffffff7fbg14/ag11/67feffeff6g23/affffffff77ffff67f6ffffffff",
  "f7f6ff3fffff3ff3g152/affffff7g10/95dffffdg22/dfdg15/4fdg21/afdfff6fffff5ddfff6g11/e5ff",
  "ffbfffff05dg153/2ffaffdff9fffff6ff95f3fffffffff7fbg14/0ff1ffddg10/7ff7g11/bff2ff3g11/6",
  "ffdfffffcff5fffffcffedfeg316/7ffffff7fff77fffff7fffff7g17/7g10/77fffff7g28/7g23/777fff",
  "f7ffff777ffffffff2ffbfff777fff7f7fffff3fff7ffffff7g17/7g17/77ffffffff3f7bffffffffbffff",
  "f27f7ffffffff77fffffffbfff777ffbg32/6ffbg49/77ffffffff7f7dffffffffbfddff6ff6ffff5fff6f",
  "76ffffdfffef5eff3f7g15/affaffdffbg11/bg26/cffdffffffffcffcg14/9ff9ffaffbffeffcffefffff",
  "dg14/cg14/9ff9g17/dg50/5ffdg35/effdg14/cffdfffff7fffff7g11/3ffbffff7bfffff7ffff73g26/7",
  "ff7ffffffff6f76ff6f7g11/7bffff77ffeffeff6g11/effefffffbffef7g34/dfdffdfdg27/dfdfffffff",
  "ffddfdffdfdg10/dddg22/dfffdfddffffddfffddfffffffffddddg17/dffffffffdg29/dg11/dfffffdg1",
  "1/dffdg11/dfffffeffddg13/effdg11/ddfdg10/7bfff7f3fff7f6ffb7f3fffffffff7fbg14/6ff3fffff",
  "ffff776ff6f76fffffffff77bffffffffbffbff37f7g17/affef77ff3f7fff3f7bffffffff2ffffff7ffff",
  "f7g11/7fffff7g16/2g12/7g22/7g11/2fffff7fffff77g11/7ffff7fffff2g24/5f4ffb777fff57fffff7",
  "g21/ddffff457fff5f7fffffffff957dff3fffffaffcfff7ffffdfffff7774fffdfcfff776ff3f7fff05f5",
  "g15/757g15/57ffff7g18/77fffddg11/77fffffffff5fdffff7ffffffdfff7f7fff55ffff55dfffffffff",
  "ddg27/dffdfff7f6ffdddbfff7fffffffbg14/4fd5ffdffffff5d6g15/5ddffeffbffefdbffffffff5fdff",
  "f6g11/c5d6ff7fffff47dg16/75ffff5ffffb77ffff57g21/3g17/efdfffffffff3f7fff2f7fffffffff27",
  "g10/ed5fffffdfffffffff3f7fff6dg13/ag14/dfdbfffdg22/8fd9ffffffffcddfffdg11/dddfffbffbff",
  "efdcffffffffddffffedfcfffdf8fffffeffffffffcdg12/7affff7dfffffffffdfffffd7g28/ddfffffdc",
  "ffff7eg23/cfffffffffddffffd5eg21/df9ffffffff3f7fffff7fffffffffbfffffff7fffff7g15/7f5ff",
  "fffdfffffdfff7f5fffffffffbf5fffbfffffbg25/dfffff7fff7f7fff7f7fffffffffeffefff7f1ffffff",
  "fff77ffff57ffff77bg14/0f53fffffffffddfffff5g10/55ffffffbffefd8ff3g11/45fefffddbfffddff",
  "fffffff2559ffffffff2f7g22/dfffff77g15/1fddg10/54ff7f57ffffffff9ddfff7f77ffefdcff67ffff",
  "775g12/cffe776ffbf7fff1555g144/"]

/-- Packed bitset 29 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask29 : Nat := sunMask% [
  "g172/7bg28/7g11/7g18/bg11/bg23/effff7eg470/b7g28/dg17/cg35/dfffff6g12/dffffbfffffeg155",
  "/7ffffffff9fffff7ffd5g11/7fbg17/3ffdg14/7g32/dffffffffdfffffcfffdfeg316/7g10/77fffff7g",
  "23/7g17/7g53/77ffff7g15/7g12/7f7fffff3g10/7g17/7g17/77g10/7g27/7g13/77ffbg32/7ffbg50/7",
  "ffffffff7g47/bg17/bffffffffbg11/bg41/dg14/9ff9g11/cg59/dg50/7ffdg38/dg14/cg26/3fffffff",
  "fbg50/6ff6g23/7fffffeg23/bffeg41/dfdg29/dg15/dfdg35/dfffffdfffffdffffddg10/ddg18/dffff",
  "ffffdg29/dg44/dffffffffddg13/effdg32/bffffffffbg14/bg32/effeg11/bg11/bg23/affefffffbg1",
  "7/3g12/7g17/7g16/bg59/7g12/7g41/777g10/7g27/77ffffdf7fffffffff957g12/cffffffffdfffff7f",
  "fdfffdfcfff777ffbf7g23/57g16/7g23/77g17/7g16/7g23/5dg10/dg30/dffffffffddfffff7g22/dff7",
  "fffffffff5f6g15/5fdg38/d5f7ffffffffeg19/5ffffdffffff7ffffd7g41/dg17/7g23/5fffffdg11/7f",
  "fffdg31/bg26/affbffffffffeg56/afffffeffffffffeg20/dfffffffffdfffffdg37/cfffffeg23/cfff",
  "ffffffdg29/dg154/effffff7f1fffffffff77g10/77bg14/8f5g10/ddfffff7g10/77g12/ag14/4ffffff",
  "fdbfffddfffffffffedg10/3f7g22/dfffff77g15/9fdg11/76ffff77ffffffff9fdg12/cg23/cffffffff",
  "bffffffddg145/"]

/-- Packed bitset 30 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask30 : Nat := sunMask% [
  "g203/bffffdg47/dfffffddfffffeffffdg180/eg17/bg14/ag17/effeg243/dg40/cg23/ag12/dg22/bff",
  "fffeg158/bffdffffffffeg35/9ffdg26/bfffffbg23/dfffffffffdg532/bffbffffffffbg35/bg107/bg",
  "35/bg20/bffdg41/cffdg26/dffdg35/eg89/dg53/cg190/dg40/dg17/dg24/dg11/dffffdg11/ddg57/dg",
  "68/effdg12/dfdg11/bg29/bg17/bg29/bffffffffbg26/bg322/dg47/dg53/ddg38/dffffffffefffdg31",
  "/dfffffffffdg19/dffeg35/effeffffffffeg19/dg39/bg19/dfffffffffbg30/ddg15/bfffffeg14/eg1",
  "6/dffffdg22/dfddfffffffffdffffdg11/ddg12/dg10/dfffffdfdfffdfcfffffeffffffffedg204/dfff",
  "ffdg21/bfffffbfffffbg25/dg75/dfdg10/ddg24/bffeg18/dfffffddffffddg10/dfdg33/dg22/9ffdg1",
  "0/dfffffdfffffffff9g25/dg21/bg153/"]

/-- Packed bitset 31 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask31 : Nat := sunMask% [
  "g165/7fdfffffffff7g24/7g10/774g16/dg23/7ffffff5g10/5eg470/b7g46/4g23/ag11/5fffff6g12/d",
  "g10/edg157/ag14/d5g11/7fbg14/eff1ffdg29/eg17/dfffffeffdfffffffffdfeg316/7ffffff7fff77f",
  "ffff7fffff7g17/7g10/77g59/77g23/bg11/7fffff3g59/bffffffffbg17/77g13/7g35/7ffbg59/7ffdf",
  "fffffffbg56/bg17/bg26/effdg11/cg14/9ff9ffeg119/7ffdg38/dg198/dffffdfdg40/dffffffdg10/d",
  "dg29/dfffffdffffdg11/ddg27/dg83/dg17/dg25/7ffff7fffff7f7ffbg12/7fbg17/3fffffffff7f7ff7",
  "g12/77bffffffffbg31/77g27/7g23/7g29/7g46/77g11/7g35/dg18/7g27/7d7fff5f7fffffffffd57g21",
  "/dfffff77fffffdfffff77g29/5g16/dg30/dg29/7g16/d7ffffd5dfffffffffddg27/dffffffff7ffdddg",
  "29/ddfffffffff5d7g15/7ddffeg17/7fffff7g11/e7f6ffffffffefdg16/75ffff5fffff77g47/dg17/7g",
  "22/d5g36/eg14/dfdffffdg22/efddffffffffeddfffdg11/ddg12/dg10/dfffffdfcfffdfffffffefffff",
  "fffedg305/7g11/77ffff57ffff77g15/bf5g10/ddfffff7g10/75g27/65fefffddffffddg10/ddg11/7g2",
  "2/dfffff77g15/bffdg10/54g14/9fdg11/dfffffffff77g29/ddg145/"]

/-- Packed bitset 32 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask32 : Nat := sunMask% [
  "g178/7g23/7bffffdg35/dbg10/dg12/effff5g478/dg40/cg23/bfffff6ffffffdg22/bfffff67g154/bg",
  "14/7g15/7g19/7g17/7g29/effffffffcg12/dg325/7g10/7g23/7g46/7g23/777ffff7ffff77g22/7f7ff",
  "fffffff7g24/7g17/77g39/7g11/777g35/7g52/77ffffffff7g11/bfffff6ff7ffffffff6f7effffffffe",
  "f7fff3f7g15/affag44/cg29/9ffbg11/effeg107/5g38/eg17/eg218/dg11/dfffffdfdg35/dfffdfffff",
  "ffdffffdg11/ddg57/dg11/dg17/dg20/efffdg13/effdg12/dg13/bg29/bg32/effeg11/bg14/bg20/eg2",
  "6/affffff7fffff7g11/7g22/2g35/7g11/2g24/7ffff7g30/5g11/57fffff7g27/7fffffdg11/d5g13/ef",
  "ff7g10/7f7efffffefff77fffff7g23/5g17/7g29/dg11/7g17/7g12/7ffffdfffff5g94/5f7g15/5fffff",
  "ffbfffffbg27/7f7fffffffff7g18/5ffffdg12/7g21/3g17/efdfffffffff7fffffff7fffffffff3g11/e",
  "d5g21/6dg121/efffffefffffeffffffffeg14/ag21/d7g29/dg11/7eg23/efffffffffddffffd5g22/dg6",
  "0/dfffffdfffffdg21/bfffffbg25/dfffffffff7fffff7g14/eg44/cfdg10/ddg16/dg12/dag14/cdfeff",
  "ffdbfffddfffffffffedg10/ag24/dffffff7g15/1fdg11/d7ffff57ffffffff9fffff7f77fffffeffffff",
  "ff7fdg12/effef7fffbfffff7f7g145/"]

/-- Packed bitset 33 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask33 : Nat := sunMask% [
  "g13/ddfdffdffdffdffdffdfddg20/ddffdfffffffdfdddfdffdffffffffdddfdfddfddg25/dfffdg13/dd",
  "dddfffffffefbg21/cfbdg20/efffbfdffdfffffdeg15/bfffdffddg11/eg11/9fefbfeffffdbfffffffeg",
  "12/effeg13/cfdfffcfdg27/dfffffdfdfcfcg11/dfdfffccg14/effffffffdffffeg17/ccdfdffffffffe",
  "ffbg29/bg14/bg10/efffefeeffeg38/bffbg37/deffffdg48/effcg13/dffffffeffdg20/bffdffffffff",
  "affeffbg30/bfffffddffff99g39/cg12/bfbfffbfbg38/bbfffffdddg152/efffffdb9fffffdg17/bg18/",
  "9ffbfffffefffffefdg10/bfaffafdg21/9fbdffffffffbf9bffbfbffffdddg321/bbffffbbg17/bfffffb",
  "g22/bg30/bg11/bg20/efffbfeebbffffffffeg47/efffeffffffffbffaffabfffffffffefffeffffffffb",
  "bbg12/affbbg15/efffeg16/dffcg38/dg18/cg13/eg30/bg22/eg11/eg60/ddfdff9g10/eg19/df9g13/e",
  "cg16/eg11/dfdg28/dg10/dddfcg17/effddfdfffffffeg17/efffcg13/cddg153/eg13/bfffcffdffefd9",
  "g20/ceg10/dfddg14/dbdfbfcfdfbg20/bffbfeffdbffffbbffbfbffffddg10/bfffffbfffffbg64/bbfff",
  "ffdg13/eg27/bfffffdfdg152/ebfbfffbg15/dfbfffffbfbg14/8g10/dfffcg15/bfbfdg15/effffffff9",
  "bfbffffffffbfffffbbg159/eg23/dffdg26/dffdffcfffdfcdg10/ddffdffdf9g62/ccfffffffdffcfdg2",
  "7/cfffdffffdffcfddg16/dfdfeeg35/eg10/ccfdg34/bg22/bfffffbg23/bbfffffbg13/effffffffb9fb",
  "fffbfbffffffffbbffffeffdfffffffefffeg16/dffcf9g21/d9ffdfffffffecddcfccg10/dd9g29/9fdfc",
  "fddcffffdeffbbfffecddg152/eeffffdffbg14/cff9g20/deffffdbf9ffdg18/bffffdbf9ffffffffeg17",
  "/effdfffafffffffbffcg17/dg11/efffffcffdg21/bff9ffbffffeeddffcg13/dfffcadf9g21/df9fdfdd",
  "dffefdbfffffffffdddfffffffefbg11/bfffffffffcf99ffffbg15/dbfbdfffffffddfdefcdfdefffffff",
  "d99fcfcd9ddg20/bfbffefbffffbffeffbbbg14/effffffcffffdfffffffdfffff9fffffbg27/ccdg15/d9",
  "g29/9bfffcf9ffffag10/dddff"]

/-- Packed bitset 34 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask34 : Nat := sunMask% [
  "g153/bg23/bg25/bg47/eg11/bfffbfeg29/eg15/dfffffdg35/dg17/dffffeg14/eg32/edg58/bg17/eff",
  "eg38/bffbg189/bfffffddffff9dg39/cg18/bg40/bbfffffddg159/dbg24/bg18/bffbg26/effag23/bfb",
  "g11/dfffbfbffffddg322/bfffffbbg17/bfffffbg53/bg36/bffebbg60/eg11/effabg13/effffffffbbb",
  "g12/effbbg19/eg16/dg41/dg18/eg140/ddg145/eg35/eg183/bffffffdffffddg21/eg12/dg17/dfffff",
  "ffbg20/bfffffffdbffffffffbfbffffddg16/bg125/dg155/bfbfffbg17/bg82/bbfbg14/bbg216/dg21/",
  "dfffffffbg63/cg12/dg36/dffffddg21/eg35/eg13/dg34/bg22/bfffffbg30/bg13/effffffffb9fbfff",
  "ffbfffffffffbffffeg14/eg16/dffffdg35/ddfffdg11/ddg29/dfffffdfeffffdeffffffffedg162/bg1",
  "7/dg21/efffffbf9g27/bfbg29/dfffefffffffbg41/dg27/bffffffddg16/dfffffffbg21/dfbfffddfff",
  "ffdg10/ddg34/9dffffbg16/bfbg11/dfffffdfffffffffdffefffbg29/bg10/bbbg151/"]

/-- Packed bitset 35 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask35 : Nat := sunMask% [
  "g13/dfffffdfffffdg29/dg30/dfffffdg28/dg29/efbg23/bg21/efffbg11/eg35/eg11/bfefffeg29/eg",
  "13/cg35/dfffffdfffefcg11/dg69/bg44/bg10/efffeffeffeg79/deffffdg51/eg13/dffffffeg35/ag4",
  "3/dffffb9g39/cg18/bg209/bg24/bg18/bffbg29/eg25/bfffffffffbfbbffffbg328/bbffffbbg23/bg2",
  "30/efffeg16/dg60/eg13/eg53/eg11/eg60/dfffff9g10/eg53/eg11/dg41/dg21/eg13/eg17/efffeg16",
  "9/eg13/bfffeffffffff9g20/ceg10/dg17/dfffffffffbg25/effdbffffbbffbfbg16/bfffffbg281/bfb",
  "fffbg23/bg27/dg49/bfbg232/dffeg17/ddfffffdfdg62/dffffffffdg32/cffffffffdffcg109/bg22/b",
  "fffffbg30/bg13/efffffffffbg17/bg19/eg16/dg26/dg17/ddg10/ddg34/dffdfffffdeg163/efffffff",
  "fbg17/9g20/deffffdff9ffdg24/bf9ffffffffeg17/effdfffafffffffbg20/dg11/effffffffdg27/bg1",
  "0/cg18/ag26/bffffdfffffdbg19/efbg11/bg11/bg21/dbfbffffffffdfffefcffdeffffffffdffeffdbd",
  "g26/eg12/bfbg21/cg18/bfffffbg27/eg17/ddg57/"]

/-- Packed bitset 36 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask36 : Nat := sunMask% [
  "g13/ddfdffffffffdffdffdffdg32/dfdfffdffdg14/ddg28/dg17/ddddffffffffefbg21/cfbg21/eg15/",
  "eg19/dg27/dfefbg15/eg15/eg13/cfdfffcfdg33/dfdfcfcg65/ccdg13/bg44/bg10/efffeffeg82/deff",
  "ffdg48/effcg20/eg35/affeg39/ddffff9dg39/cg18/bg41/bfffffddg159/dbffffffdg36/9ffffffffe",
  "fffffffdg15/eg37/dbfffffffffddg322/bfffffbg111/efffbffebfffffffffeg51/eg14/abg23/bg13/",
  "bg19/efffeg16/dffcg137/eg66/9g46/eg17/eg11/dg41/dfffdg67/ddg154/eg13/bfffefffffffddg20",
  "/ceg10/dfdg21/cfdg27/effdfffffffffbffffffddg16/bfffffbg119/dg177/dg35/dfffdg19/dg203/e",
  "g23/dg32/dffcfffdg20/dg64/dffffffffdffcfdg27/cfffdffffdffcfdg69/cffdg57/bfffffbg30/bg2",
  "3/9fffffbg10/bbffffeg14/eg16/dffdfdg34/edfcfddg44/dffffdfffffdfffffffffcddg158/dg17/df",
  "fdg20/dffffffbfdg26/dbg31/dfffbg10/dg17/dg11/efffffcffdg21/bff9ffffffffedfffcg17/cadg2",
  "3/df9fffddfffffdbfffffffffddffffffffefbg11/bfffffffffefbfffffbg15/dbffdfffffffdfffefcf",
  "fdeg13/cd9g27/efbg27/eg11/dfffffffdg11/bg27/cfdg47/bg21/dfdff"]

/-- Packed bitset 37 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask37 : Nat := sunMask% [
  "g178/dg24/bg34/dg12/eg11/bfffffeffffdg24/eg49/dfffffdfffffcg11/dfffffdcg14/effffffffdg",
  "83/bg10/effffffeffeg231/bg11/bdg39/cg18/bg48/dg159/dbg24/bg21/bg11/eg14/effffdg21/9fbg",
  "11/dfffffbfffffdg322/bfffffbbg17/bfffffbg53/bg176/efffeg58/dg18/eg13/eg30/bg95/dg16/eg",
  "35/eeg59/dg10/ddg20/effdg10/eg17/efffeg13/cg155/eg13/bg12/dg20/ceg10/dg17/dfffffdfffbg",
  "20/bffbfeffdbffffffffbfbfffffdg16/bg91/eg27/bg161/bfbfffbg40/bg34/dg24/bbfbg202/dg26/d",
  "ffdffeg17/ddfffffdf9g63/cg77/eg35/eg48/bg22/bfffffbg30/bg13/effffffffbbg17/bffffeg14/e",
  "g21/bg21/d9g11/dffffddg10/ddg30/bffffffdfffffdfffbbffffeg154/eeffffdffbg17/dg20/deffff",
  "dff9ffdg23/dbf9ffffffffeg17/effdfffefffffffbffcg17/dg48/bg10/dg17/dfffbg23/bffffffffeg",
  "22/efbg11/bg11/bdg20/dbfbffffffffdffdffddfdfffffffffdffefddbdg21/bffffefffffffffeffbbb",
  "g14/effffffdg18/bfffffbg27/edg16/ddg29/dffffeg22/"]

/-- Packed bitset 38 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask38 : Nat := sunMask% [
  "g14/df7fffffffffbd53fffbfffffbfbg20/bffbfffff7ffffdfffffffff1dffff1ff3ffbbg10/3fffffff",
  "5ffffbdfffbff7ffffffffdfdg10/bffffdbdffff7ddffdbfefff37fffff7g17/7fffdffffff7f4g14/d3f",
  "fffdg25/d5fffbffffcf5ffff77fffeg158/bfff7fffff7f6ffaff3fffffffff7g16/ag14/eff6g23/bg18",
  "/7f2g11/6ff77ffffeg17/effffffff6fffff6g38/effcg38/3g17/bff6g33/bf7ff957bfff17g27/dg11/",
  "4g12/3fbff4bf3ffag11/3f7fffff7fffffffff9ff3ffbbfffffdg157/bffcbdfffffdcffd5f6fffffffff",
  "3g16/eff1ffdffbffedfdg15/bfbff6ff3fffbg10/effffff9d9fffddfffffdaff77fffffddg305/7fffff",
  "f7fff37ffffb7ffffb7g28/7g29/bg17/bg12/77fff77g18/affe7fffffff6fffbf3g47/effffffff3ffbf",
  "f6fffffbbg10/27fffff3g13/3ff3g32/7ffbfdg42/7ffff7fffffffff7ffdffffffffbg11/7f7g21/3f7g",
  "18/affeg11/affbg29/dfffffbfffdfcg14/9df9ff8ffbg14/bg12/dffffag26/eg56/7ffdg38/7g20/eff",
  "ffffffdg168/dffffdfdffffdg35/dg17/dffffddg24/dfffffdg15/dddg16/bfffff9fcffdg59/bbg10/b",
  "bg28/dg30/3fffff3f7fffff7fffffffff37bg17/3ffbffbffffffff7f7g10/7fbffffffffbbg10/3g12/b",
  "ffffff73ff777g21/c7g23/7g19/5fffffffff7f4g15/7ffff5g17/effffff7f5g14/77g161/bg23/dffff",
  "fbg24/dfffeffdff4g17/5977ffabg10/3f7ffffdd5ffffffff9fdfff7f7fffffdg16/7fffff7f6fffddeg",
  "28/ddffffdffff5g17/7fdfffff7g15/7ffffffdg12/6fff7ffffffdg15/d37ffffdddffcd77g26/bg19/d",
  "fffffffff17f9ff2b7fffeg18/d57fffbg10/337fffcg14/eg11/dffdfdffffdg24/ddffffffffedffffcg",
  "11/ddg22/effffffdfcfffddfffcffeffffffffcddg160/b7ffff9dfffabfffffb7fffff7g15/afffffbfd",
  "fffffffffeg11/b9ffffa9ffffbbg12/7fffff5fffffdfffaf7fff7g24/7fffffff6ffe77ffff57ffff77g",
  "15/bf51ffbffbffedffff4f7g10/7ffff8dfbffeg18/5f0fffddfffffdbfffffffffddg22/9f4fffffffff",
  "9fffff77g15/bf7dffffffff7ff4ffffdeffffffff1ffdff59f7g14/77g11/bg10/777fffdddg145/"]

/-- Packed bitset 39 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask39 : Nat := sunMask% [
  "g165/7fdfffffefff77g23/7g10/7f4g46/d5g10/5g468/7ffb77ffff77g27/dg11/4g17/eff7ffag11/7f",
  "7fffff7fffffffffbff7fffffffffdg157/bffffdfffffdcffd7f6fffffffff7g16/eff1ffdffbg26/eff7",
  "g21/dddfffddfffffdeg316/7ffffff7fff77fffff7fffff7g28/7g60/77g23/ag11/6fffff3g56/3ffbg2",
  "7/7g13/3g35/7ffbg59/7ffdffffffffbg56/bg14/effbg29/dfffffbfffffeg14/9ff9ffeg119/7ffdg23",
  "7/dffffffdg40/dg17/dg30/dfffffdg16/ddg27/dg71/bg29/dg30/7fffff7fffffff7fffffffff77bg17",
  "/3g14/7f7g10/7g10/bg31/73g364/dg29/7g17/7ffffdddg39/7fffffff6ffffdeg28/ddfffffffff5g17",
  "/7fdfffff7g15/7g19/6g10/dg15/d77ffffddfffff7g27/bg37/7g22/d5g21/dg14/eg14/dfdg29/ddg14",
  "/cg11/ddg29/dfcfffdg16/cddg166/dffffag29/ag17/eg11/bdg10/bg29/ag30/7g10/e77ffff77ffff7",
  "7g17/d3fffffffffdffffcf7g10/7g29/5fcfffddfffffdbfffffffffddg40/77g15/bf7dffffffff7ff4f",
  "fffdfffffffff1ffdg20/77g28/dddg145/"]

/-- Packed bitset 40 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask40 : Nat := sunMask% [
  "g14/dg13/dg47/dg15/dg31/dg15/dfdg10/bg17/bfeg89/dfffbg175/bg14/affbg26/bg17/eg44/bg11/",
  "eg26/eg14/eg98/bffeg33/bffff9ffffffdg28/dg11/cg18/bfbg14/bg30/dg160/cbdfffffdfffdffeff",
  "fffffffbg19/9g32/eg37/dbfffffffffddg316/bg11/bg115/affeg12/bfbg47/eg14/eg17/bffffffbg5",
  "2/bfdg141/affbg62/9g17/bg12/dg160/dg175/dffffdg90/dg16/ddg16/bfffffbffffdg132/bfffffbg",
  "37/bffbg60/bfffffffbg364/dg27/dg17/bg31/dg30/eg29/dffffdg66/eg10/dg27/eg29/bg35/abg29/",
  "bg16/eg14/eg14/dfdffffdg40/cg44/dffffdg15/cddg167/dfffbg35/bfdg105/eg29/bffbg14/eg17/a",
  "dg23/dfdfffddfffffdbfffffffffddg22/bg34/bg20/eg15/bg29/bg164/"]

/-- Packed bitset 41 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask41 : Nat := sunMask% [
  "g14/dg13/dg10/bfbg34/dg18/7g14/3g13/dfffbff7ffffffffdfdg10/bg16/dffeg32/dg56/5fffbg16/",
  "eg456/bffffb77ffff77g27/dg11/4g17/eg17/3f7g15/9ff7fffffffffdg157/bfffbdfffffdfffdffeff",
  "fffffff3g19/1g32/eff7g27/ddfffffdag316/7g11/7fffff7fffff7g76/bg12/77g23/ag15/bf3g80/37",
  "fffffbg13/7g38/bg83/7g188/eg98/7g203/dfdg89/dfffffdg15/dddg22/9ffffdg101/dg30/3fffffbf",
  "ffffff7fffffffff37g18/3g50/3g12/bffffff73g309/bg54/dg47/7ffffdd5g39/7g13/eg28/ddffffdg",
  "30/7g15/7ffffffdg12/6g10/dg15/d3g13/7g26/bg66/bg16/dg14/eg14/dfdg45/cg44/dfffddg15/cdd",
  "g160/bfffffdffffbbg28/bg102/7g10/e77ffff77ffff77g18/1g14/4g17/eg24/dfdfffddfffffdbffff",
  "fffffddg22/bg34/bg20/eg45/bg164/"]

/-- Packed bitset 42 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask42 : Nat := sunMask% [
  "g153/bg12/dg10/bg37/cg47/dfffbffffffdg213/bg14/effeg44/bg189/bg11/9g40/cg18/bg40/bbfff",
  "ffdg157/bfffbdfffffdg16/bg19/9ffdg29/eg26/dg10/dbfffffffffddg322/bfffffbg115/ag65/eg39",
  "/bg13/bffbg37/dg60/dg44/bg80/eg14/ddfdffbg30/dg91/dg68/dg175/dffffdg35/dg17/dg36/dg16/",
  "ddg129/dg30/bfffffbg37/bg63/bfffffffbg71/dg11/cg280/dg54/dg51/dg30/ddffffdffffdg19/dg4",
  "1/eg10/dg57/bg36/bg23/dfffffbg10/bbffffeg14/eg16/dffffdg24/ddffffffffedffffcg11/ddg29/",
  "dfdfffdfffffffeffffffffcddg167/dg33/efffffffdg27/bg31/dfffag71/bfdbffffffffedg25/bg21/",
  "df9fffddfffffdbfffffffffddg34/9g22/bffdg11/effffdfffffffffdffdg33/bg164/"]

/-- Packed bitset 43 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask43 : Nat := sunMask% [
  "g167/eg10/dg20/effffffff9g20/bfffffbffbffeffdefaffffffffdffbffbbfaffbeffffdffffffffeff",
  "fbfffffffffbfaffffffffcffefffffffff9fffffffbg13/ccffffddffffdfdfffcg11/c99fbffeffffccf",
  "fefefffeffffffff9bfffeffffffddffffbbg21/bffffffeffeg13/bffbbg14/afbffffffffeffffffeffe",
  "g19/abffafbg12/bfbg24/bg159/bbffdeg12/9dg20/dffdg14/dcfdg16/bbfff8g10/dfdg22/bbffffeg1",
  "55/bfffffdbffffdffeg38/dg11/cg12/bg19/efffdffff9g11/ddg11/dg303/9g19/9dffffbbg14/bffbf",
  "fbffbffdffdg16/dg15/bfffffdfddffbfdbg10/dfffffffffdf99g16/bbfffeffefffffffffbg43/effff",
  "ffffbffbffbbbbffaffefffffeffffffffbbbbfffbbffffffeffbbg15/eeg11/effeg52/dffffffffebg11",
  "/afdefefffefdffdfffbg11/efdfffbg16/aaffaffdg41/cg28/eddg10/cffefag17/bfffag17/bg13/dg5",
  "3/dddg15/eg12/dffffefffefdg11/efffeg13/eg155/aaffffffbbfffeg12/9dg20/cdg10/dddffffcg10",
  "/dddfffbfffbfb9fdbfffffffdffdfff9ffbfaffdbfffdffffbbbffdfd9bfffffffbbffffffbg17/bg21/d",
  "dg11/dg16/a9ffffbfbfffcdffffafffefdfdfffffffffefffeffdffffbfbfffcf9g153/eabfafbfbffffe",
  "ffeg31/daffbfffffffdg17/afbfbg13/afffefffffffbbbg16/bbfffcebg153/bbfffffffbg17/dffbg23",
  "/dffdffffffffcdfdffffffffc9ffffbffbff89g10/dffdg45/dfffffcg41/dffffffdg16/ddffffefffff",
  "cg29/cg28/bffffffeg12/bg21/abffffbg11/eeg10/abffffbfbfffffffffbfffffffdfffbb9g11/dffff",
  "fbfffeeg14/eg21/9g21/99fdfffffffffddfffddfdffffffff9d9fffffffffddfdg10/dfffbf9bffbf99e",
  "ffffdefbfbffffedbg152/aeffff9ffbfffeg13/dg20/defdff9ff9ffdffdffeeg10/8bffffbbfbffbbfff",
  "feg14/bffeffdfffefffffffbffcg11/efffef9ffdg17/dffbg17/eefdffbfffffcfddffcg13/dffffffff",
  "fcefdafeg11/bbdfbfbfddffffddfffffffffedfbfffffffeag24/9dg20/98f9ffffffffdffdffdffdffff",
  "ffff89bfffbfbbff88ffefffffffdfddffbbfbffafbffffcfdefbbbbffefbbg145/"]

/-- Packed bitset 44 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask44 : Nat := sunMask% [
  "g167/eg10/dg29/9g29/bfffffdg11/dg11/beffffdg22/bfag11/efffffffff9g21/ccfffffdffffdfdff",
  "fcg11/cbbfbfffffffdfffefeg12/dg11/ddffffbbg21/bg42/ag10/effffffeffeg19/afffag219/9dg23",
  "/dg15/eg23/9g12/dg22/bbg160/bffffffbfffffffeg63/bg19/effffffffdg11/ddg335/bfffffbbg14/",
  "bffbfffffbg38/bg37/bbg17/bg16/bg89/bbg10/bg31/eg83/eg20/efffffbg16/baffbg44/cg29/dg11/",
  "dffffag53/dg53/dddg15/eg12/dffffefffefdg15/eg169/baffffffbbg38/cdg10/dddffffcg12/dffff",
  "fffbg13/dffdfffdfffffffdbfffdffffbbfffdfddffffffffbfffffffbg17/bg21/ddg11/dg16/adffffb",
  "fbfffddffffffffefdfdg13/effdffffbfbfffcf9g155/bfafbfbfffffffeg31/dfffbg25/afbfbg45/bff",
  "fcfbg180/dg29/dffffffffdg11/dfffffbfffffdg14/dg100/dg17/dg69/bg19/bg21/abg16/eeg10/bbf",
  "fffbfbfffffffffbg31/bffffeg36/bg22/9fdfffffffffdfffffdg10/9dbg35/bbfffffdffbfbffffeg16",
  "0/9ffbg17/dg23/dfffff9ffdffdg14/9fffffbbfbffbbg37/bffdg15/ef9g20/dffbg18/efdffffffffdf",
  "ddffdg13/dfffffffffdffdag22/dffffddfffffffffedg10/ag25/dg20/99f9ffffffffdffdffdffdffff",
  "ffff89bfffbfbbff89g10/dfddg10/bffffeffffbbbbffffbbg145/"]

/-- Packed bitset 45 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask45 : Nat := sunMask% [
  "g178/dg68/bg15/bfbfffeffffdg22/bfag21/bg21/cfffffdfffffdg17/d9bfbffeg14/effffffffdffff",
  "eg12/bbg45/bg18/bg10/eg253/bdg267/dbg58/dg12/bg19/effffffff9g348/bfffffbbg14/bffbg44/b",
  "g11/bffbg176/eeg77/bg16/efffeffffdg21/bg65/cg29/dg16/ag17/bg35/dg53/ddg34/eg17/efffeg1",
  "3/eg155/eg25/bdg20/cg11/dg17/dfffffffffbg13/dffdfffbffbfeffdbffffffffbfbfffffdg16/bg17",
  "/bg52/bg20/eg17/efffffffffbg159/efbfbfffbg39/dg31/bfbg13/eg13/bg204/dg26/dffdffffffffd",
  "dg10/d9fffffffbg14/dffdg45/dg47/dg29/eg35/eg48/bg21/bbffffbg23/bbffffbfbfffffffffbg12/",
  "bbg17/bffffeg36/bg21/d9g11/dffffddfdffffffff9dbg27/bfbfffbffdfffffdffbfbffffeg154/efff",
  "fffffbg17/dg21/effffbff9g21/bffffbbfbffffffffeg14/bffeffffffefffffffbffeg17/dg42/effff",
  "bg11/dg41/bfffbfbg29/eeg25/dg21/8g10/dffdffdffdfffffffff9bfffbfbg15/dffdffbbffffafffff",
  "feffeg156/"]

/-- Packed bitset 46 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask46 : Nat := sunMask% [
  "g178/dg29/9g29/bg29/beffffdg22/bfag21/9fffffffbg20/dffffffdg17/bfbffeg14/effffffffdg17",
  "/bbg49/bg14/bg17/effeg243/9dg23/dg15/cfdg225/dbg46/dg24/bg19/effffffffdg24/dg323/bffff",
  "fbbg17/bfffffbg94/bbg16/bg43/effffffffbg36/bbffffffeffbbg142/bg23/dg41/cg29/ddg124/ddg",
  "37/eg17/eg195/9dg34/dffffeg12/dfffffffbg28/dbffffffffbfbffffddg34/bg22/dg11/dg17/9g20/",
  "eg17/efffffffffbfffffdg154/ebfbfffbg40/ag30/bfbg17/eg26/bbg186/dg29/dg29/bg63/dg47/dff",
  "ffffdg17/dffffeg35/eg48/bg22/bg29/bffffffbg23/dg17/bffffeg14/eg21/dg22/dfdfffffffffddf",
  "fffdg11/ddg29/dfffffdfeffffdeffffffffedg162/bg17/dg29/9g21/bfffffbfbg29/dg11/bg63/eg12",
  "/dg17/dg29/dfffffdg17/dg10/eg24/ddg21/8fbg11/dfffffdfffffffff9bfffffbg29/bffffeffeffbb",
  "bg151/"]

/-- Packed bitset 47 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask47 : Nat := sunMask% [
  "g178/dg59/bfffffdeg22/beffffdg22/bfaffffffffeg12/bg21/ccfffffdffffdg17/e9bfbffeffffcff",
  "fefffffeg20/dfffffbbg45/bffbg15/bg20/eg20/bffag206/eg12/bdg63/9g35/bbg166/dbffffdg66/b",
  "g19/eg20/dg316/dg19/bdffffbbg14/bg47/bg35/dfb9g153/eg77/bg47/bg23/dg41/cg29/dg11/dffff",
  "ag53/dg53/ddg16/eg12/dffffefffefdg15/eg169/bfffffffbffffeg12/bdg20/cg11/dg27/bfbbfdbff",
  "fffffdg14/dbffffffffbbfffdff9bfffffffbfffffffbg17/bg21/dg29/abffffbfffffdfffffffffefdg",
  "15/efffffffbfbfffcfbg155/bfbg43/dg29/afbfbg45/bfffcfbg180/dg29/dffffffffeg11/eg11/eg22",
  "3/bg21/bbg34/bfbfffffffffbg31/bffffeg36/bg22/9g11/dffffdg11/9dbfffffffffddfdg23/bfffff",
  "dffbfbffffeg163/bg17/dg29/9fffffdg21/bfbfffbg37/bg18/efdg42/eg16/dg23/dfffag38/effbg28",
  "8/"]

/-- Packed bitset 48 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask48 : Nat := sunMask% [
  "8f1df00f2c408f0f600ffe40ffad41af3e6f1f4cf0cffdccffffff3f9dff6f7e664f6c548fcfccffffff5f",
  "1d5f7fee668ffec8ffffff0f1c400f0c430ffc400f8c46ffffffffeccf0f55f0ff6cf0eff44f0ff4f0ffcd",
  "602f666f1f5553g12/3fdf7f5f4f440f65744f5ff0ffffff1f5551efeeeeffefdaffffff0f74440fce430f",
  "f4400fc542ffffffffeccg435/15ffff7c60ff0662fff771ffa762ff377fff446ffffcecffffffffdf71ff",
  "c778ff2cffff4ff0ffffffff1571ffe666ffaee8ffffffff1f60ff2663ffffffff84e6ffffffffecef1f1f",
  "f00f2ff08f0ff48ffffcff9ff0ffffffffdff8cffffcg12/8f4ff10ffff60f5ff0ffffff9f1ff1ffffff8f",
  "effcffffff0f9ff00f0ff30ffff01f9ff3g12/1f55f01f6c429fffc05ff640ffc540ffffff1f5540fffefe",
  "ffffff3fdd511f46c1ffe45f1f5f55ffffffbfffff7ff7f79feec8ffffff1f5e489fcccb5ff4445fc546g1",
  "2/1f15ff1f2c409f0c42ffffffffc544bfffff3f4441dffcccffffff3f9d5f1f46401f24f61f4f41ffffff",
  "1f15f57fe676ffaeeaffffffff14401f15531ff4601f8442ffffffdfefcfefffff8fadcc9f8cc89ffdd9ff",
  "8dcfffffff9fccc8cffcfcffffffbf9dd9g12/8fdfc8ffffff9f9dd9efeeefffeec8ffffffff9cc8cfecdf",
  "effeea8fcceaffffffcfeccfffffffef6e66af6e626ffe66ffe76f2f6f6f7f6766effeeeg10/732f66622f",
  "67762f7f62ffffff7f7777ffffffafefeaffffff2f7662affeeb2ff6622fef62g12/2f3ff20f6cf2ffffff",
  "2ff6f2fffff03fbfff1f64f0cffcfcffffff3fbff30f46f00f24f41f5ff1ffffff3ffff1ffffff8faef8ff",
  "ffff0f14f0ff16fb8ff4f00f84f3g12/1f35ff5f7df5ffffff1ffff5ffb5f53f37ff1ff5f5dffdfdg12/bf",
  "77f51f35f71ffff5ffffff5f35f5ffffff9fbffdffffff1f35fd1f35f7fffff51ff5g14/0f95f11f3dd9af",
  "27620ff441ffc5402f666fffffffcffcccffffff3f9d510f56400f245f0f5f40ffffff1f15516fe6668fae",
  "f8ffffff1f95510f04434ff44f0f8446ffffffeffeef2f15f9ff3f48af9cc83ff55dffb5586f7f6fffffff",
  "effcccffffff3f9d5fffffffbf355cg14/95596ff67eafbec8ffffffaf9cf8ffffff3ff4f82ff46ag12/2f",
  "f5f2ff2df2ffffff4ff5f6ffc5f26f27ff1f4df2cffdfeffffff7fddff0f47f20f25f61f5ff3ffffff3f15",
  "f36fe7ffafaffag12/0f85f31ffdf30f85f2ffffffdffdff4f55f44f7c44ef546f7ff666ffd5446ff6ff5f",
  "5445dffdddffffff7fdf55ffffffcf76d4cfffccffffff5ff55f6ff666cffefeffffffcf54444f54474ff6",
  "444fd44efffffffffccf8f9df88fbcc88f8ccc8ffcc8ff8dcfafaeefffeeeecffcfcffffffbf9dd98fcec8",
  "8faedcffffc8ffffff9f9dd9ffffff8faec8ffffff8f9cc88f9ccbcffcec8f8ccaffffffcffecfffffff2f",
  "2e62ef26623ff662ffaf622f266fbff663effefeffffff3fff736f666e2f26772f6f62ffffffbf3773ffff",
  "ffafaefbffffff3f37f36f2ff33ff6622fef63g14/57ff6f3e6fcf064feff66g13/7f666fdg11/7f9f5f6f",
  "f67f4f275g13/5f175f6fe66fcfafdg13/5f17df5ff64f4f864g13/1f35f19f6c619f0f619ff461ff8561f",
  "fffff1ffc61fffdfdg12/bfcee91f34751f5f61ffffff1f157f7fef67g14/14611f24e39ffcef3fa663fff",
  "fffdfefef0f15f00f2c408f04420ff44fffc5446fae6f1f5551dffcccffffff3f9d710ffe400f2cd40f4ff",
  "4g12/6fff66g14/14400f24434ff4440f84c2g12/4ffdf08f2d40ff05483ff762ff8d482f276f9f45c0cff",
  "fccffffff7ffd554f47408f2554g12/1f15516fe766g12/0f15401f15530ff540cfcddeffffffefffcfff5",
  "5f00f7cf09f55514ff444fff762ffffff3ffe62dffdddffffff3fdd510f56410f74748fdfc8ffffff1f5f5",
  "16ff6668ffec8ffffff8ffec80f5c431ff4400fd642ffffffcffcefcfddfccfecccffffffcffcfcffcdc8a",
  "faeef9fcfcccffcccffffffbf9dd9ffffff8facdf8fcfc8ffffff9f9ddfefeeee8faec9ffffff8f9cc88f8",
  "cfb8ffce88f8cfaffffffcfeccf0f1df02f2eff8f0cf00ffff0fffdf46f2eff1f4cf0cffcfcg12/5ffff58",
  "facff4f4ff0ffffff1f1dffffffff8faef8ffffff1f1cf08f0cf30ffcf4g12/cfecffffffff0f2cf1ff04f",
  "00ff4f0ffa7f22f26ff7f44f0g14/9df50f46f40f3ff4g12/3f15f17ff7f78faffcffffff0ff5f0cf05f3f",
  "ff4f42fa6f6ffffffcffcff0ff7f40f2d718f05f0ffffffff85506f677fff4558g12/3ffd510f47d00ff55",
  "f8f4f50ffffff3ff773efeffebfbffbffffff0f1f5c4f455f0ff5529ffddbffffffcfeddf0f15f00f3f408",
  "f9cc83ff559ff9d402f3eff1f5444cffcccffffff3f9d510f56410f34542f5f40ffffff1f1f51ffffff8ff",
  "ec8ffffff0f14cfffffff0ff440g12/dffcdf8ff7f84ffe4cfff6488ff648ffffd8bfff7f3fffddcfffcdf",
  "fffff3fff596ff66a0ff65e0fff48ffffff5ff77f6ffe6e8fffc8ffffff2ff66a6ff6cf0ff6488ff6fafff",
  "fffdfffdf"]

/-- Packed bitset 49 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask49 : Nat := sunMask% [
  "f1df00f2c408f0f400ffc40ff8d412f2e6f1f4cf0cffcccffffff3f9dff6f6e664f6c548fcfc8ffffff1f1",
  "d5f6fee668faec8ffffff0f1c400f0c430ffc400f8c42ffffffffeccf0f55f0ff6cf08ff44f0ff4f0ffc54",
  "02f666f1f5551g12/3fdd5f4f4f440f64540f4ff0ffffff1f5551efeeeeffefc8ffffff0f54400f44430ff",
  "4400fc442ffffffffeccg435/15ffff2c60ff0460fff571ffa762ff377fff446ffffcecffffffff9f71ff4",
  "660ff24ffff4ff0ffffffff1571ffe666ffaee8ffffffff1f60ff2663ffffffff8462ffffffffecef0f1ff",
  "00f2ff08f0ff08ffff8ff8ff0ffffffff4ff0cffffcg12/0f4ff10ffff40f4ff0ffffff1f1ff1ffffff8fa",
  "ff8ffffff0f1ff00f0ff30ffff01f9ff3g12/1f55f01f6c409fff401ff440ffc540ffffff1f4440fffefef",
  "fffff3fdd511f4641ff645f1f5f51ffffffbfffff7ff7f79feec8ffffff1f54409fcccb5ff4445fc446g12",
  "/1f15ff1f2c409f0440ffffffffc544bfffff1f4441dffcccffffff3f9d5f1f46401f24f41f4f41ffffff1",
  "f15f17fe666ffaeeaffffffff14401f15531ff4401f8442ffffffdfefcfeffffe8facc88f8cc89ffdd9ff8",
  "dcfffffff9fccc8cffcfcffffffbf9dd9g12/8fcfc8ffffff9f9dd9efeeefffaec8ffffffff9cc8cfcccfa",
  "ffeea8f8ccaffffffcfeccfffffff6f6e66af66626ff666ffe76f2f666f7f6666effeeeg10/732f66622f6",
  "6762f6f62ffffff7f7777ffffffafefeaffffff2f7662affeeb2ff6622fef62g12/2f3ff20f2cf0ffffff2",
  "ff6f2fff5f03f3fff1f44f0cffcfcffffff3fbff30f46f00f24f41f5ff1ffffff1ffff1ffffff8faef8fff",
  "fff0f14f0ff04f30ff4f00f84f3g12/1f35ff5f7df5ffffff1ffff5ffb5f53f37ff1ff5f5dffdfdg12/1f7",
  "7f51f35f51ffff5ffffff1f35f5ffffff9fbffdffffff1f35f51f35f7fffff51fb5f7g12/0f15f01f3d51a",
  "f26620ff441ff85402f266fffffffcffcccffffff3f9d510f46400f245f0f4f40ffffff1f15516fe6668fa",
  "ef8ffffff1f15510f04434ff44f0f8442ffffffeffeef2f15f8ff3f48af9cc83ff559ff95486f7f6ffffff",
  "feffcccffffff3f9d5fffffff2f345cg14/15596ff66eafbec8ffffffaf9cf8ffffff2ff4f82ff44ag12/0",
  "ff5f2ff2df2ffffff4ff5f6ff85f22f27ff1f45f2cffdfeffffff7fddf70f47f20f25f61f5ff3ffffff1f1",
  "5f36fe7ffafaffag12/0f05f31ff5f30f85f2ffffffdffdff4f55f44f7c44cf544f6ff666ffd5446f76ff5",
  "f5445dffdddffffff7fdf55ffffff4f7454cfdfccffffff5ff55f6ff666cffefcffffff4f54444f54474ff",
  "4444fd446fffffffffccf8f9df88facc88f8cc88ffcc8ff8dcfafaeefffeeeacffcfcffffffbf9dd98fcec",
  "88facdcffffc8ffffff9f9dd9ffffff8faec8ffffff8f9cc88f8ccbcffccc8f8ccaffffffcffccfffffff2",
  "f2e62af26622ff662ffa7622f266f3ff663effeeeffffff3fbf736f66662f26772f6f62ffffff3f3773fff",
  "fffafaeebffffff3f37f32f2ff32ff6622faf63g14/17ff6f2e6fcf064f6ff66g13/7f666fdg11/7f9f5f6",
  "ff66f4f265g13/5f175f6fe66fcfaecg13/5f175f4ff64f4f864g13/1f15f11f2c619f0f611ff461ff8561",
  "ffffff1ff461fffdfdg12/9fcee91f24751f4f61ffffff1f157f7fef67g14/14611f04639ffcef3fa663ff",
  "ffffdfefef0f15f00f2c408f04400ff44fffc5442f266f1f5551cffcccffffff3f9d510ff6400f24540f4f",
  "f0g12/6fe666g14/14400f04434ff4440f8442g12/0ff5f00f2d40ff05402ff762ff85402f276f1f4540cf",
  "fdccffffff7ffd550f47400f2554g12/1f15516fe766g12/0f15401f15530ff540cfcdceffffffcfedcfff",
  "55f00f7cf09f55514ff444fff762ffffff3ff662dffdddffffff3fdd510f56410f74548fdfc8ffffff1f5f",
  "516ff6668ffec8ffffff8ffcc80f54430ff4400fd442ffffffcffccfcfddfccfecccffffffcffcfcff8dc8",
  "afaeef9fcfc8cffcccffffffbf9dd9ffffff8facdf8fcfc8ffffff9f9ddfefeeee8faec9ffffff8f9cc88f",
  "8cfb8ffcc88f8cfaffffffcfeccf0f1df00f2cff8f0cf00ffff0fffdf42f2eff1f4cf0cffcfcg12/5ffff5",
  "8facff0f4ff0ffffff1f1dffffffff8faef8ffffff0f1cf00f0cf30ffcf0g12/cfecffffffff0f2cf0ff04",
  "f00ff4f0ffa7f22f26ff1f44f0g14/9df10f46f00f2ff4g12/1f15f17ff7f78faef8ffffff0ff4f00f04f3",
  "fff4f02fa6f2ffffffcfecff0ff5f00f2d508f05f0ffffffff85506f677fff4550g12/3f9d510f47500ff5",
  "5f0f4f50ffffff3ff773efeffebfbffbffffff0f1f504f45570ff5509ffddbffffffcfeddf0f15f00f3f40",
  "8f9cc81ff551ff95402f36ff1f5440cffcccffffff3f9d510f56410f34540f5f40ffffff1f1f51ffffff8f",
  "bec8ffffff0f144fffffff0ff440g12/cffccf0ff7f84ffe4cfff6480ff648ffffc82fff6f1fff59cffecd",
  "ffffff3fff592ff66a0ff65c0fff48ffffff1ff75f6ff66e8fffc8ffffff2ff66a4ff64f0ff6480ff6faff",
  "ffffdfffdf"]

/-- Packed bitset 50 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask50 : Nat := sunMask% [
  "afffffbfbf7fefefefffff7fffff7fafbfefbfeg21/efffefefffffbg21/6g15/bg13/7g597/bg14/6fff7",
  "fffff7f7fffffffff7g19/3fffffffffeg25/7fffffeffffffffbff7fffef7g179/2ffffff7ff7g19/bfff",
  "efeffffff7fff73fffeefffffff7fff7g31/7ffffbfffeeffff67g19/bfbfff3fbff3fffef6fffffffff7f",
  "7bg14/efeffffff3g10/b3fe6f63ffff3ffffff7ff7ff7ffff7ffaeg10/bff3fffffffff6g16/efffeffff",
  "fafaffeffffeeg20/eg17/bffbg16/eaffffffbg25/bffbeg23/efefefffffffefef76ffeff67fff7ffff7",
  "ffafef7f7fe76ffffeeeg11/3efefff7ff7f73ffff7ffffff7ff7f7ffffffaffffag11/bfffeeffff67g19",
  "/afbfff3ffff7ffffff7ff7fffffff7bfbfff3ff6ffeffeg14/effeffaffff67ffff7g11/7ffffffeffffe",
  "g15/efffffeg20/bfbffffffff7ffffff7g11/bfbfffbg29/bg17/7ff7f7g24/7g173/bfbfffffbf7affff",
  "fe7fff7fffff7bg17/eg10/7fffffffbffffeg24/bffffbffffffffbffbg30/afffffffbff3g18/efaffff",
  "feg27/bff7f7fffff3g18/afaffag17/7g24/eg11/eff7ef7ff77ffff7ffffffff7ff66g28/7ffefffefff",
  "ffff7fff7fefffeg19/6ffffffff67g16/eefffbfffffbffaffeeeeffffffffbffffffeeg10/efefffffff",
  "fbfffffeeeeffeffeg38/bffbfffeeffffeg26/7fff77eff6effff7ffffbf7fefb66ffff7ebeffefffffff",
  "f7fff77ffffff6ff6f76fff76fffffffff7f7ffffffffbg24/6g175/3g17/3g35/bfff7f7g15/7fffffff7",
  "g17/3fffff7g24/eg11/eff6fefff7fffff7ffffffffbffffbfffeffffffffbffffbeffeffaffffeaffffe",
  "g12/eg22/beffffffffeg170/2ffff6ffffff7fff7g31/3fff77efffef3ffff6g18/7fff7feffffeg16/ef",
  "ffff7g13/eg149/afbfffffffffeffefeg18/3ffefbfffefeg18/afeeff7feffaffffff7g11/bfaefaffff",
  "ffffbffbeffeg170/bfffff3faf7befe7fefffffffff77feff77fffe7fbg12/3g14/7ffbfff7bffffff3ff",
  "77fefffffbfbg15/6fff7fffff7g13/eg11/2fbff2efffee7ff77fffbf73affeffbffeefeffeeeffffff7f",
  "ff7feffeef2ffef66fff62ffffff7fff7fffffffbffffag21/67g19/bfffffeffffeffffeg12/bbfff7f3f",
  "ffffffffefffffffbffffbefffee2ffffe7fff7bffffff7fff7f6fff6faffffbg11/b6fffefffff7g19/"]

/-- Packed bitset 51 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask51 : Nat := sunMask% [
  "ffffffffbf7g17/7fffbfeg29/eg59/7g597/bg26/7g39/eg43/7fffef7g179/6g33/efeg65/bfffffffff",
  "e7g21/bfff3fbg20/7g15/efeg17/bbfeef63ffff3ffffff7g10/7ffaeg13/bfffffffffeg28/affeg44/b",
  "g20/eg60/efffefffffffefef7effffff7g13/ef7f7fef6ffffefeg14/efffffffff3g11/7g11/eg16/bff",
  "fefffffe7g21/bfff7g11/7g13/bfff3ffeffeffeg14/efffffaffffe7g23/eg20/efffffeg20/bfbfffff",
  "fff7ffffff7g13/bg33/bg17/7ffff7g24/7g220/eg23/eg29/bg42/ag10/7g59/7fffff3g41/7g24/eg35",
  "/7ffe6g31/eg41/7ffffffffe7g16/eeg151/7fff77g16/7fffffeffffffbeffeffffffff7g11/6ffef7ff",
  "fff6g11/7g33/eg308/eg40/bfffeg14/effeffffffffeffffeg45/eg170/bg47/bg11/bg27/7g29/7g199",
  "/3ffefffffeg20/afeeff7g25/eeg194/7fag29/effbg12/7g22/bg20/bg15/7g184/eg34/eg17/eeg22/7",
  "fffff6g23/efffff7g19/"]

/-- Packed bitset 52 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask52 : Nat := sunMask% [
  "g28/7fffbfeg29/eg29/6g29/7g597/bg14/7g21/7g29/eg25/7g21/ef7g226/73g16/7g46/67g21/bg14/",
  "7g27/efeg17/bffeeg17/7fffffff7ffaeg23/6g16/eg59/bffbg17/eg62/eg35/ef7ffff77fffffeeg11/",
  "bffeffffff7g17/7g35/67g21/bg29/bffffff7fffffeg25/6fffff7g11/7g33/eg22/bg29/bg54/7f7g24",
  "5/eg165/7f7fffff3g41/7g100/eg17/eg28/eg17/eeg27/bffffffeeg10/efeffffffffbg14/eg45/eeff",
  "ffeg35/7g10/bf7fffb7fffff7fbg17/7fffffffff7f7ffff77fffffffff7f7ffffffffbg24/7g193/bg35",
  "/bfff7g17/7fffffff7g23/7g39/7g25/bfffeg17/efffffffefffffeg45/eg228/eg29/7g29/7g165/bg4",
  "2/efeg20/eefffffffag20/eefbg15/eg185/7g17/7fffff7g29/7fffffffbfffffffff7g82/bffbfffeg1",
  "1/eeeg10/7ffffefffffef6ffffe2g10/7g12/bg21/77g53/7g11/eg17/eefffffeg22/6g23/efffff7g19",
  "/"]

/-- Packed bitset 53 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask53 : Nat := sunMask% [
  "eg13/eg13/7fefbg91/7g597/bg14/6g41/7fffffffffeg47/ef7g291/e7g21/bg14/7g12/bg14/efeg17/",
  "b7feef63g11/7fffff7fffffffaeg23/eg97/effffffbg53/eg19/effe7fff7fffffffbfef7fffff7fffff",
  "eeg14/efff7fffff3g11/7g11/bg26/e7g21/bg29/bg12/eg25/eg45/efffffeg20/bg29/bfbfffbg47/7f",
  "fff7g24/7g173/bfbg19/7g24/eg23/eg24/bffffbg42/ag29/eg40/7fffff3g66/eg11/efffeg55/efffe",
  "g46/eg17/eeg157/effeg12/7fefff7ffffffbeffeffffffff7fff77ffffff6ffef77ffff6g11/7g33/eg1",
  "93/bg35/bg29/7g23/7g24/eg14/efeg23/bfffeg14/effeffeffffeeffffeg12/eg32/eg182/7fff7g31/",
  "7ffff7ffffef7ffff6g18/7fff7g29/7g163/bg14/eg52/eeff7g23/bfeeg17/eg182/efeg15/eg23/7g22",
  "/bg12/eg23/7g41/effffe7fff7fffbffbag23/7fff7feffefffffef6fffff2ffffff7fff7fffffffbffff",
  "bg22/7g19/bg15/eg12/bbfffffbfffffffffeg13/efffeefffffefffffbg12/efff6fbg21/efffff7g19/"]

/-- Packed bitset 54 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask54 : Nat := sunMask% [
  "g10/7g11/7fffff7fffbfeg29/eg29/6g15/bg13/7g597/bg14/7fffffffff7f7g39/eg31/effffffffbff",
  "ffffeg181/6fffffffff7g23/efeg11/bg16/7g46/67g19/bfffff7fbffffffff7fffffffff7f7g15/efef",
  "fffff3g11/3feefe3ffff3ffffff7ff7fffffff7ffaeg10/bg12/6g26/afag47/bffbg17/affffffbg29/e",
  "g46/77fff7ffff7ffffef7f7ff77ffffefeg11/3ffeffffff7ff3ffff7ffffff7ff7f7ffffffeffffag15/",
  "eeg27/bfff7ffff7ffffff7ff7fffffff7ffbfff3ff6ffeffeg14/effeffaffff77ffff7g11/7ffffffeg2",
  "0/efffffeg20/bfbffffffff7ffffff7g13/bg33/bg17/7ff7f7g24/7g175/bg26/bg17/eg62/bg33/ag10",
  "/7g59/7fffff3g18/efeffag42/eg38/eeg31/efffeg17/eg28/eg17/eeg34/eeg10/eg72/effffeg48/7f",
  "fffeeffffffbeffeg13/7ffffff6ffef7ffff76g11/7g33/eg233/7g17/7g56/eg40/bfffeffffffffbfff",
  "fbeffeffeffffeaffffeg36/effffffffeg170/7g15/7g31/7fffffefffff7g27/7g29/7g199/3ffefffff",
  "eg20/afeeff7feg23/aeg10/bfffeffeg176/7faf7g16/77fffff7ffff7fbg12/7g14/7ffffff7bffffff7",
  "ff77fffffffffbg15/6fffffffff7g13/eg11/2ffff6ffffff7ff77ffffffbfffefffffeefeffeeeffffff",
  "7fff7feffeef2ffef66fff66ffffff7fff7g12/ag22/7g25/effffeg24/7fffffffffeg13/efffee6fffff",
  "ffff7fffffff7fff7fffff6g19/6fffefffff7g19/"]

/-- Packed bitset 55 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask55 : Nat := sunMask% [
  "g14/5f7g11/53fffefffffffbfffddg18/7fffcf7ffffdfffffffff1dfffffff7fffeg10/7d7ffffe77fff",
  "cdfffbef7g10/dg10/efeffff5ffffffcffdffefffe7fffff77g16/7fffcff4fff7f4g14/dfffffeffeg22",
  "/d7fffeffffc75effffffffeeg443/effff667ffffffbffaf7ffff77ffff77ffffdfdg14/cff9ffeeffff4",
  "ffbffffffff77fbffeff7ffeg11/3f7ffffe73ffffffff95f7fffffffffcg25/cff9ffeg56/3ffbg20/9ff",
  "ffffffbffffffff9g26/affffdfffffdcffcff6fffffffff7fffffefeg11/1ffcef1ffecg25/7g14/deg11",
  "/4dfffe5d6g167/eff8dg10/9g14/bfffdfdg11/9g17/affffffffbg11/eg11/9dfffffdg10/cffaffffff",
  "fffdg18/7g17/7ffff777g21/7f7fff7g17/7g23/7g11/7ffffff77g21/efeg17/7g39/efeg38/36fffffe",
  "g13/7g35/dffbg14/7g44/7ffdffffffffbg200/eg10/ddg22/dcg10/dfffffffff7ffdg14/dg23/dg19/7",
  "eg35/efffffafff7g28/eff2ff67f6ff7g11/37ffffefffffag20/bffffffffeffag21/efffffeg10/dfdg",
  "16/ddg40/dg22/dfffffffdffffedffffcdg10/edg10/efefffcfffffdf8ffcg20/cffffffffbffffffff9",
  "ffeffcg26/ag11/9ffffffdfbffffffffceg28/37fffffffbffbff3fff77ffff773g17/3fffffffff7f7ff",
  "7f7g10/7fbffffffffbg11/7g12/7ffffff77g172/7ffffdffff9g13/7ffffdg16/dfffff7dffff7f7g10/",
  "5ffffff7g15/9dfffffdg10/b77g24/bffd75g16/efffffff3fffcdcg10/7ffffed8ff6df4fffffeg32/77",
  "7ffffcd7ffffffffd7d3g165/efaff577fffffdcffff76g10/7fffffddg11/1ffd6d5g20/7ffbffff7ffff",
  "eg23/7g17/eg11/efeg11/cffcfdffffeg11/dddg10/ddffffffffedffffcg17/effeg14/dcfffffcg10/d",
  "g11/ecdg15/5dfffffffbg21/dfdg17/5fffdffff5g11/1dg29/df3g21/dg157/bff05g10/ef7ffff77fff",
  "f77g17/d1ffe7f2fffdffff4f5efffffffff7fbffeffeg14/9ffffffdfffff5dffffddbfffffffffddg22/",
  "dfdfffffffffefffff777fffdddffffffffbf7fffd6f5ff7ff4ff7fdeffffffff1ffdg20/16g11/6g17/dd",
  "g10/efeffff5fffffdfffffdaffff7g12/dg11/bfff6fafff6fefffffag16/7eg15/67ffffedffffedffff",
  "efag10/df"]

/-- Packed bitset 56 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask56 : Nat := sunMask% [
  "g14/7g13/7ffffeg52/3g12/eg12/7g10/eg610/7g11/ef7g10/77g24/bffffffff6g20/7ffeg13/7ffffe",
  "7g22/eg185/7fffffefeg11/3fffeg47/eg11/6g178/eg44/bg17/effffffffbg91/7ffff77g28/7g17/7g",
  "35/7ffffff7g42/7g155/7g44/7g248/eg20/7g61/7g46/7g31/eff77f7g14/bg180/eg17/eg17/eg10/eg",
  "20/effffffffbg41/ag59/77g10/bffffff7fffff773g17/3fffffffff7f7ff7f7g10/7fbffffffffbg24/",
  "7ffffff7g183/bg13/7g27/7fffff7f7g10/7ffffff7g34/7g29/7g17/efffffffbfffefeg15/eg13/eg22",
  "4/7g79/7g75/effffffeg40/eg36/efffffeg100/7g11/3g215/67g10/ef7ffff77ffff77g21/eg11/ef7e",
  "fffffffff7fbg87/eg24/7fffffffff7ff7ff7ffeffffffffbg36/6g49/affff7g30/eg11/bg16/7g17/7g",
  "31/"]

/-- Packed bitset 57 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask57 : Nat := sunMask% [
  "g14/5g18/efffffffbg53/7fffeg28/bff7g35/cffdffeffff7fffff77g16/7fffdg56/7g10/7fffffffff",
  "eeg460/af7ffff77g27/dffbffffffff4g23/eg13/7ffffe7fffffffffbff7fffffffffcg168/dcffdff6f",
  "ffffffff7g19/1fffffbg29/7g15/eg11/ddffffddeg316/7g17/7ffff777g88/77g41/7g81/6g19/7g35/",
  "dg74/bg212/dg107/eg171/eg10/dfdg89/dfffffdfffffdg11/dg16/efffffdfcffdg71/ag29/ceg28/7g",
  "18/77ffff773g17/3g38/bg31/77g172/7ffffdffff9g13/7g21/dg11/7f7g17/7g22/dg10/bg48/efffff",
  "ff7g35/eg39/cf7ffffffffdg173/577fffffdg71/7ffffeg67/cffcfdffffeg40/cg36/efffffcg10/dg1",
  "2/cdg303/77g10/ef7ffff77ffff77g18/1fffffbffffffff4g42/dfffffddffffddbfffffffffddg34/eg",
  "22/bg20/eg33/eg109/eg33/7fffffeg11/efeg12/"]

/-- Packed bitset 58 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask58 : Nat := sunMask% [
  "g14/7g18/eg65/eg28/beg48/7fffff77g16/7ffffff7g53/7g10/7g471/ef7g10/77g24/bffffffff6g37",
  "/7ffffe73ffffffffbff7fffffffffeg28/bffeg89/bffffffffbg38/eg15/7g19/3ffeeg31/7g15/eg11/",
  "7fffffff6g170/eg11/bg32/bg17/eg20/eg29/effag46/7ffff77g82/7ffffff7g124/efffffeg13/7g53",
  "/7g376/7eg35/efffffffff7g31/6g62/effag141/eg11/eg17/efffffffeg32/bffffffffbg32/ag20/bf",
  "fffffffeeg28/7g19/7ffff773g17/3g38/bg24/7ffffff77g182/bg13/7g33/7g19/7g33/bg48/effffff",
  "fbg21/efag11/eg53/bg179/eg16/7g24/7g28/7g75/effffffeg40/eg20/eg15/efffffeg328/77g10/ef",
  "7ffff77ffff77g18/bfff7faffffffffeffeg53/bg45/eg22/bffffffeg13/eg33/eg126/7eg16/7g18/eg",
  "12/"]

/-- Packed bitset 59 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask59 : Nat := sunMask% [
  "g14/5f7g11/5g47/dfffffffff1dg22/7dg11/ddfffbg605/777fffffffffbf7ffff77g27/dffbffffffff",
  "4ffbg14/eff7ffeg11/3f7fffff7fffffffff9df7fffffffffdg157/affffdfffffddffdffefffffffff7g",
  "19/1ffdffbg29/7g14/dg12/ddffffddeg316/7g17/7ffff77g28/7g17/7g23/7g18/7g24/eg17/7g101/7",
  "g98/7ffdg209/eg56/7ffdg38/dg20/eg77/bff6ff6ff7g11/bfffffefffffeg29/effbg38/dfdg58/dg22",
  "/dfffffffdfffffdffffddg11/dg16/dg10/cg41/effcg26/ag11/9g17/cg29/37g17/7fffff773g17/3ff",
  "fffffff7f7ff7f7g21/bg31/77g177/dffff9g13/7g21/dfffff7dffff7f7g10/5g22/9ffffffdg10/bf7g",
  "28/75g24/7g22/dg12/eg33/77ffffdd7g10/dg171/777fffffdg41/dg29/7g60/eg14/cfdg29/ddffffff",
  "fffdffffcg36/dfffffdg10/dg11/eddg303/35g10/ef7ffff77ffff77g17/d3fffffffffdffffcf7g10/7",
  "g29/dfffffddffffddbfffffffffddg22/dfdg15/777g16/7fffffffff7ff4ff7fdeffffffff1ffdg51/dd",
  "g12/eg17/ag29/bfffffffff7fefffffag33/7g19/ag12/"]

/-- Packed bitset 60 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask60 : Nat := sunMask% [
  "ffbg11/6g11/ef7fbfbeffbg23/7f7f7ffffeffbfeg11/bf7f7fff7fbffeg20/3ffe7g49/7f7fff7f7777g",
  "12/7fff7f7f7f777f77f77f7ff7ffffff7f777g19/7fff7f7fff777ff77f7fff7g459/7fe6ffffffffef6e",
  "ffffffff777fffffeeg10/7bffff7affaeffff6g14/bfffffefffffbg10/7ffffe67g22/eg15/7ffefffff",
  "fffbffag17/eg14/7ffb7g19/3ffbg18/7fffff7ffffbg62/777ffffefeg11/3ffeeffffeeg41/eg11/66f",
  "fff77g15/bg14/7g12/bfffff3f77f3g12/3fffff3ffff37ff7g14/7f37ff7fffffffbffbg18/3ff7ff3ff",
  "7g28/effeg36/bfbffbg17/effffffbfbg11/effbg38/eg17/effeffffffffefefbfef7ffff77fffffeeg1",
  "2/3fe7ff7fe7fe3ffffbffffff7ff77fffffffbg14/effffffffbff76f3fff7g15/bg35/77fffffeg17/7f",
  "ffffefeg27/eg11/efffffeg26/bg29/bf3fff3ff7f7g20/77f7ffbffffffff7ffffff7f37f7g24/bg11/7",
  "ff7g158/bg46/eg20/3g19/7fffffffbfbg21/3fffffffff7g13/bg31/67ffbffff3g23/6ff77f7g42/bg1",
  "1/bg33/eg11/eg40/effffffeg17/eg28/eeg16/eefbfbg12/eeeffffffffag18/efeffffffbfbffffffef",
  "affaffeg24/bfeg15/bffeebffffffbg31/76g10/bf7f3f377fbff773fffefeffffff3ffff3ffffff7ff6f",
  "77f7ff6ffffffbf3773ffffffbfbg21/3ff6ffffff7g186/bffffff3fff73g18/bffffbff77ff3f7ffffff",
  "fff3ff77fffff7g17/7f3ffff3ffffff3ff7g16/bg11/e6feg14/eeffff7ffbfffefeg15/efffffefeffff",
  "feg17/eg27/eg218/3ffff7ffff677f7ff7g12/3f7fff7fff7fbg23/7fff7g165/bg11/eef6g11/eg15/ef",
  "eg12/7fffffffeefffffff2ffffff7f3g11/eefbg15/eff7ffeg16/eeg17/ef6g11/a3ff6ff7ff7f7g24/7",
  "ffff6g12/3ff7f3ffffffbg11/7g10/3fff6fffff7g11/eg16/67g10/ef7b7f777fff777g13/3fffff3f67",
  "fafff7ffff6ffeffffffbff77bfffffeg18/7fffff3fff7fbg33/eeffffffffbffebffeg11/eeeffffff3f",
  "bf773f76777f36f67f7feeffffff7fbf77ffffffbffeg11/effffffff3ff66g16/effbg28/abfff7f3ffff",
  "fffffeg13/7fff6efffffe7ffffbffffff7fffff7fff6ebffffbg12/7fffef3fff6g19/"]

/-- Packed bitset 61 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask61 : Nat := sunMask% [
  "ffbg11/eg13/7fffbg31/7fffffffffeg49/7g611/e6g10/7g11/7fffffeg12/bffff7fffbg26/eg21/ef7",
  "g22/eg185/7g18/3fffeg47/eg11/e7g21/bg14/7g36/3fffff7ffff37g17/7fffff7fffffffbg101/bffb",
  "g17/effffffbg73/effeg12/bfef7fffff7fffffeeg12/7fefff7fffff3ffffbffffff7g11/bg14/eg12/7",
  "g21/bg42/eg71/eg26/bg29/bfbfff3g28/7ffbffffffff7ffffff7ffff7g198/bg46/eg20/bg19/7fffff",
  "ffbfbg45/bg35/bffffbg29/7g88/eg59/eg17/eg28/eg17/eeg160/eg12/7fffff7ffffffbfffefefffff",
  "f7ffff7ffffff7ffff77ffff6g11/7ffffffffbg24/eg193/bg35/bg53/3g26/bg12/efeg23/bfffeg17/e",
  "g13/eg17/eg27/eg228/677ffff7g12/bfffff7fff7g29/7g177/eefeg42/7g16/eg20/eeg17/eg43/7g12",
  "/bg35/7ffff7g12/bffff7ffffffbg22/7fffeg17/eg16/eg14/bg24/7fffff7feg32/eg18/7g46/efffff",
  "fffbfffbg14/eeeffffff7fff777ffe77ffbff77fffeeffffff7fff7fffffffbffeg11/eg11/e7g19/bg28",
  "/bbfff7f3fffffffffeg13/7fff6effffff7ffffbffffff7fffff7fff6fbffffbg12/7fffefffff7g19/"]

/-- Packed bitset 62 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask62 : Nat := sunMask% [
  "g14/7g15/bffeffbg23/7g11/bg13/bfffffffffbffeg20/3ffeg50/7fffff7ff777g12/7fff7f7ffff7g1",
  "8/7ff7g26/7fff777fff7f7fff7g471/ef7g10/77g17/7ffffffbffffffff6g14/bg22/7ffffef7g50/bff",
  "ag35/bg20/3ffbg18/7fffff7ffffbg63/77ffffeg13/3fffeg59/67ffff77g49/3ff7f3g12/3g29/7f37g",
  "10/bg21/3ff7ff3ff7g73/bg17/effffffbfbg11/eg75/bfff7ffff77ffffffeg12/3ff7ffffffff3ffffb",
  "ffffff7ff7ffffffffbg14/eg11/77fbg56/7g71/efffffeg62/7ffff7g42/7f7g27/bg11/7g257/bfbg21",
  "/3fffffffff7g49/bg28/6g60/bg140/eg17/eg17/eg10/eg29/bffffffefag30/bfeg18/efbffffffbg31",
  "/7g13/7fffff7ffff773g12/7ffff7g26/37fbffffffffbg21/7ff7ffffff7g193/3fff7g31/3f7fffffff",
  "ff3ff7ffffff7g17/7f7g11/3ff7g29/6g17/efffffffbfffefeg15/eg13/eg17/eg257/7g18/3f7ffffff",
  "f7fbg23/7g227/7g23/7f7g33/7g38/eg20/7ff7g44/3ff7ffffffffbg11/7g20/7g11/eg16/67g10/ef7f",
  "fff77ffff77g13/3fffff3ff7faffffffff6ffefffffffff7fbg24/7fffff3fff7fbg47/bffeg20/3fbf7f",
  "3ff6f7ffffff7f7ffeffffff7fbfffffffffbffeg11/effffffffbffeg17/eg31/effff7f7g23/7ffffeff",
  "ffff7g21/7eg18/7fffff7fff7g19/"]

/-- Packed bitset 63 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask63 : Nat := sunMask% [
  "ffbg11/eg15/bfbg39/bfeg11/bfffffffffbffeg23/eg50/7g34/7fffff77g35/7fffff7g11/7g465/eff",
  "fffffffefeeg16/eg18/bffffffffeg20/eg21/eg24/eg30/ag35/b7g19/bg21/7fffff7ffffbg83/3fffe",
  "g59/e6fffff7g67/3g11/7g17/7fbfff7fffffffbg27/3g73/bffbg17/effffffbfbg11/eg71/efefbfef7",
  "g11/eeg14/efff7fffff3ffffbffffff7g11/bg14/eg12/6fbg116/eg17/eg26/bg29/bfbg35/bg15/7g29",
  "/bg11/7g161/bg67/bg27/bfbg31/7g13/bg64/6fffff7g42/bg11/bg111/eg28/eeg16/eeg171/bf7f7ff",
  "f7g19/7ffff7ffffff7ffff77g25/bg31/7g229/3g11/3fffffffff7g17/7f7g31/bg12/eg29/eg17/eg13",
  "/eg17/eg27/eg228/777ffff7g12/bfffffffff7g207/eeg68/7g13/eeg17/eg23/eg68/7ffff7g12/bg34",
  "/3fffeg17/eg16/eg11/ef7fffff7g19/3g10/ag29/eg18/7fffffffff7fbg47/bg15/eeffffff3fbf7fff",
  "fe77ffbff77fffeeffffff7fbfffffffffbffeg11/eg11/eg20/bg28/abfff7g11/eg17/6effffff7ffffb",
  "ffffff7fffff7fff6fbg21/efffff6g19/"]

/-- Packed bitset 64 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask64 : Nat := sunMask% [
  "ffbg11/eg17/beg40/eg24/eg23/eg612/eeg10/7g10/77fffffeeg17/affbfffffeg20/eg21/ef7g22/eg",
  "184/77ffffefeg11/3fffeg47/eg11/67ffff77g15/bg36/7fbg23/bfff7g17/7g10/bg24/7fffff7g28/e",
  "ffeg38/bffbg17/eg83/eg14/ef7ffff77fffffeeg14/effffff7fffffffbfffffffff7g23/eg11/77ffff",
  "f7g52/7g77/eg58/bg35/bg287/bg19/7fffffffffbg31/7g82/7f7g88/eg59/eg17/eg28/eg17/eefffbg",
  "12/eeeffffffffbg18/efeffffffffbffffffefaffbg29/eg18/eebg39/7g10/bf7fffb7fffff7fbg17/7f",
  "ffffffff7f7g15/77fffffffffbg24/7ffffff7g186/bg10/7g24/bg21/77fffff7g24/3fffffffff7g16/",
  "bg11/e6feg14/effffffffbfffeg17/eg13/eg17/eg27/eg228/effffff7g22/7g207/eefeg27/efeg50/e",
  "eg17/efffffeg178/e7g12/7ffff77ffff77g21/effffff7g17/77ffffffeg28/7g52/eg11/eeeg10/7fff",
  "feffffbff7ffffeeg10/7g34/67g16/eg31/bffff7g11/eg17/eeg11/bg16/6eg22/efffff7g19/"]

/-- Packed bitset 65 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask65 : Nat := sunMask% [
  "ffffffffef7fff5f7fffff5fffbd5fffbfffffcdffffffdfffffffffdg11/6f7fffefdfffffffff1ddffff",
  "f7fffffdfffffffff3dg11/ddfffcddg591/9g11/5ff3fffff7ffb7fbff3g23/dffdffcff8ffefffff4ff0",
  "g15/7f7ffaff8ffffffff9fffff6ff7ffffffffc5f6ffffffffedg151/9ffff7afffff9fff775fff5fbfff",
  "ffffff570fffffeg10/71g16/77g23/ag15/dfffff7fffff576g164/afffff9df9fffdfdff9dg10/cffcff",
  "fffcffffffff9ffbg17/affffffffbdf9g20/9dg16/cdfeffffffffedg16/7f77ffff7ffff77fff7f7fff7",
  "777g16/77ffffffff777fffff77ffffffff77f7g20/77g18/77g14/bfffff7g12/7f7fffff7ffbfffff77f",
  "7g17/7ffffffff7ff7fffff7g11/7g26/7g14/7g14/bg20/7fffff7ff3ffffffffdfffffdg38/7ff5g26/7",
  "g32/9ffbffbffbffbg10/dbffeg25/d9ffdfdfffefdfffdffdffffffff9fd9ffffffffeffcffffffffdfff",
  "ffefdfffffffffcfdg15/9ff9ff7f7eff9fd9ffff5fffbf5bffff7g11/dcffffffffdfdfffffffff7fddg3",
  "8/9g20/eg17/bff3ffbg11/7ffffffff3fffff6ff6g20/effaff6ff6ff7ff3ffffffff3ff3ffffffffaffa",
  "g14/eff7ffffffffeg18/dg22/dddfffffffffdddfffffdg11/dg17/dg10/ddg21/dfffffffdfffffdffff",
  "ddg11/dfffddf8fffffefffdfdffffffffdddfffeg14/effffffffdfdfffffffffefdcffffdg21/eff8fff",
  "fffffddffffdddffffdffffcg13/dfffffffff3f7bff37fbfff7f7ffbfffff27fffff7f3g17/7ffeffefff",
  "777ff6f72fffffffff773ffffffffag24/7ffffef77g20/3fffffb75ffff77g15/67g16/bfdg27/3f7ffff",
  "77fffafdg15/7fdffff7dffff7g22/ef7bfffff9ffff75ff9573fffffffffd71fffffdg14/effbff757fff",
  "5f71ffffffff957ffffff7g14/9dffff7ff7fffdffffe777ffffffffeffffffdf8fffffffff75bg16/7fff",
  "f7f9ffffdcg10/7bffffd8ffffdcfffffcg33/5fffffd5ffff5dffffddeg15/dffff3ffaff1dddfffff7ff",
  "9ddfff37ffff55f0ffffdcg10/d5fffffcff75d6g15/5d1fff7f7g14/15g11/5dfffdddeg10/dfffddffff",
  "7fffff755ffff55ffff77g27/dfdfffffdfff75ffffdfdg16/77g21/dd5ffff5dg16/dffffddfcffeffeg1",
  "4/dfdbffafffffefdcffffdcffffffff9fd9ffffffffeddfffcff9ffffffff9ddfffffffffefdfffffffff",
  "9dffffcdg10/cdfeffffffffedfffffff8fffffffffdfdfffffdfffdg13/8fffffdg17/dg11/8fffffffff",
  "dg13/8fffffffffdfffffdfffffdg17/dg151/cff2f7bffb5f1fffffffff77fffe77fff6558g16/5fffeff",
  "ffff55fffcf50fffffffff77fffffffffbffbg14/4dfffff5dffffddfffffffffeddffffdf9ff3f7bfffff",
  "ffffd5dff9ddbff3fffff5554ffffdeffffffffdf5dffdfddfff776ff7f74ffffffff1f5g11/d8g21/7g17",
  "/ddg12/eg16/dfffff7fffffddffffddg10/5dfffffeffff5effff5dg10/7fffff7fffffdcg16/dfffffdf",
  "fffffeg10/df"]

/-- Packed bitset 66 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask66 : Nat := sunMask% [
  "ffffffffef7g11/7fffff5fffbg41/efdg17/7g29/dg597/bg14/3fffffffff7g28/dg17/dg26/efffffff",
  "fdg30/dg151/9fffffefffffffff7g17/df9fffffeg11/3g63/7g325/7ffff7ffff7ffffff7ffff77g17/7",
  "7g17/7g11/7g56/bg18/7fffffff7ffbffffff7g31/7fffff7g11/7g56/bg29/bg56/5g200/dff9fffffef",
  "fbfd9g10/dbg16/dcffffffffdfdg12/dg38/dg38/bffbg59/eff6fffff3g20/affag45/dg22/dddg10/dd",
  "fffffdg29/dg33/dg13/dg34/dg10/dddg27/dfdg17/dg33/ddg11/dg34/bg11/bfffffbffffffffbg110/",
  "bffffff75ffff77g16/7g16/bfdg35/7fffag24/7dg27/eg17/ddg11/dg22/effffff5g16/d5g61/cfffff",
  "ffff75bg21/7f9g16/7bffffdffffffdfffffcg33/7ffffff5fffffdg22/dffffbfffffbfddfffffffffdd",
  "fffbg13/dg12/7fffffffff5f7g17/dg21/5g11/5dg17/dfffdg13/5fffff7g35/dfffffdg29/7g23/5fff",
  "ffdg24/eg26/bg23/bffbffffffffeg29/eg41/effffffff8g21/dg19/dg17/dg11/8g23/afffffffffdff",
  "fffdfffffdg172/af7fffb7f3fffffffff77fffef7ffff7fbg27/7ffffff73fffffffff77fffffffffbg53",
  "/bg13/7dffffdbffbfffffffddfffffeffffffffdf5fffdfddfffff6ffff74ffffffffdf7g12/ag21/7g18",
  "/dg12/eg22/7ffffffdfffffdg17/eg10/7g11/7fffff7g49/"]

/-- Packed bitset 67 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask67 : Nat := sunMask% [
  "g14/5fffffffdfffbf5g41/7fffffdfffffffff1ddg21/7dg11/dg610/7ffbfffff7ffb7g37/bffffffff4",
  "ffbg17/7ffag30/5f7ffffffffedg157/afffff9fffff5fff7g11/7fbg17/1g69/dfeg316/7g10/7ffffff",
  "7ffff77g17/7g10/77g16/7g23/7g18/77g35/7fffff7g101/7g35/7g62/7ffdg209/eg56/7ffdg38/dg20",
  "/eg77/bff6ff6ff7ffbffffffff3g11/eg29/eg41/dfdg47/dg10/ddg21/dfffffffdfffffdffffddg11/d",
  "g12/efffdfdffffffffdg41/eg29/eg11/dg17/cg25/7fff37fffff7ffffbffffff7fffff7fbg17/7fffff",
  "ffff7f7ff7f7bfffffffff77bffffffffbg24/7ffffff77g173/dfffffdff9dfbg10/7bg23/bff7d7fff7f",
  "7fffffffffd57g21/dffffffff7fffffffff777g27/75g41/7fffffdg46/5fffffd5g10/ddg28/dfdfffff",
  "7fffddffff7g24/d5fffffffff5d7g15/7ddg21/7g30/dg15/775ffff7dffff77g35/dg29/7g23/5ffff7g",
  "31/eg14/dfdg30/dffffffffeddfffcg11/ddg12/dfffffffffddfffffdg13/effffffffedg17/dfdfffff",
  "ffffdg59/dg29/dg23/dg160/b5f9fffffffff77ffff77ffff77g17/dg10/d5fffff5efffffffff77g28/d",
  "fffff5dffffddg10/ddg11/7g10/dfdg15/77g29/76ff7ffeffffffff1f5g11/dg22/7g17/ddg145/"]

/-- Packed bitset 68 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask68 : Nat := sunMask% [
  "g14/7f7fffff7fffff7fffbg41/eg19/7g639/7g12/7g34/efffffefffff6g20/7ffeg11/bffffffff7g17",
  "9/afffffffff7g19/bfffffeg11/3g63/7g220/bffbg17/ag32/bg29/eg25/7ffff7ffffff7ffff77g28/7",
  "g17/7g42/7g42/7ffbfffff77g37/7g98/3g53/7g212/eg35/eg128/bg35/7ff7ff7ff3g20/eg20/7g179/",
  "eg35/eg20/effeg82/7fff77fffff7ffffbfffff37fffff7fbg17/7fffffffff7f7ff7f77fffffffff7g10",
  "/bg24/7ffffff7g183/bffbg11/bg23/bff7fffff7g12/7g22/bffffffff7fffffffff7g29/77g24/bffff",
  "feg10/7g12/efffffeg40/7g183/7f7g77/7g23/7g36/eg20/eg35/efffffeg23/eg41/eg302/bfff7g11/",
  "77ffff77fff77g22/eg13/77fffffffff77g77/7g24/eg10/7g12/6ff7ff6g10/7g34/7g31/eg22/7g30/e",
  "fffffeffff7g17/7g49/"]

/-- Packed bitset 69 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask69 : Nat := sunMask% [
  "ffffffffeg17/bfdfffbg35/efffffffdg11/dg39/efdg603/7ffffffff7ffb7ffff3g23/dg17/cg20/7ff",
  "fffdffffffffdfffff6g12/5f7ffffffffedg163/9fffff7fff7g13/bfffffeg11/3g17/7g51/dfeg316/7",
  "fffff7ffff77fffff7ffff77g17/77g16/7g53/77g20/7g12/7f7fffff7ffbg44/7g38/7g14/7g35/7ffff",
  "ffff3g53/7ffdg26/7g35/bg20/bffeg29/dg23/9ff9g11/cg14/eg74/effffffffdg14/dg38/dg20/eg20",
  "/3g59/6ff6g14/7g14/eg14/eg11/eg41/dfdg17/dg11/dg17/dg41/dfffffdffffddg30/dffffffffdfdg",
  "18/effffffffdfdg11/dfffffdg24/dffffffffddg16/cg13/dg27/bfffffaffffffffbg32/effag11/bg3",
  "8/eg23/3g12/7g17/7g16/bg29/3g29/7ffffff7fffff7g40/d5f7g11/bg26/75ffffdff7ffffffff95g28",
  "/7ffffffdfffff7f7g28/5g17/7ffff7ffffffdg11/7fffffdg46/7ffffff5ffff7dfffffdg21/3fffff7f",
  "fdfffff7ffdddfff37g12/deg10/d7fffffffff5d6g15/dfdg38/dddg11/dg15/7f5g11/7g27/dfffffffd",
  "fffffffffdfdg39/df5fffffdg27/eg20/bffag14/effffffffbffbffffffffeg47/eg14/effffffffeg20",
  "/dfffffffffdg49/eg23/cfffffffffdg29/dg154/affffffff1fffffffff77fffef7ffff7fbg16/dg10/d",
  "dfffff52fffffffff77g12/bg14/4dg11/ddfffffffffeddfffffffff3g23/3ffffff77ffffffeffffffff",
  "dfdg11/76ffff76ffffffff9fdg11/dcg21/7g17/ddg145/"]

/-- Packed bitset 70 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask70 : Nat := sunMask% [
  "g150/6fff665fff53fffff67fff336fff02ffffff5fff034fff025fff135fff924fff0f4fff466ffff24ff",
  "f026ffff24fff0a4fff0fdfff1f6fffffffffaa4fff46fffff34fff2f54566f63a222f15f33f6e6f6dbdb9",
  "b400206402202511313513313515f13f082d2cf4342c4e6f6700ff2622222632af248f20a400242ffffffe",
  "f8a8eeaeaaf410302733b3344220f4c4466ffffff591d33fc44f6d99d9b4804f248040248140348f4f2593",
  "f175894964f640f4cc566690ff34a2642efaffac89c8a48068f5d551f6e040fc88c8b4814067b3f3bfd351",
  "fcfcceeffbbbbdddddffdcefedf999bc9889ac9ac8ac998fbcd988fdddfdfffffffcffc8affffffe98ffac",
  "9f89afbaafacb988acf888bffffffef9f8ee9888fd998cad99fbbefafaf45466f77f77fd9999ff564ff711",
  "13f45084fcf898f511f1f63723f511f1f51809f4f414fc5c44f711fff4f210f633affffffff412c0ff1911",
  "f67006fcdecff63f2ff733b3fffffff666ff667aff377bffbf66ff67f3ff36e2ff2f6affa663ffbf6fff27",
  "73ff376aff26f6ff277eff666affa662ff2672ff27efffaffffff7f3fff662ffeeeaffa662ff2773ff3672",
  "fff4c44667bbf33d999bbfc5ff65911334801f24ff02268122b4990235d7f775880b24f4062ddd5776a4ff",
  "2482422effefeffffffc900225d557f6e062ef88faa580022ffffff6e222fff7f77f3baa2f11933f45ff6f",
  "15913f01f82f09802f23a23f01812f51f1bf69893ffd88af5dd57f0fff2fbfdf7f33af2f8182af0f802f11",
  "91ff6b80ef9f88af01803f11933f47c4fff6f66ffffff7f3337ff67ff7f333bffabaaffffff6f3f336f33f",
  "f7fff7fffffffefebaf6fe7666f2ff26f2322efabfag12/7f3b3fffbbbfefabaa6f23367fff337f233f444",
  "466f3a22f5555ffff44f651111b600002480082401003401802513f33f08092ffffff44c44e610ff2446c4",
  "67ffaf24818fa400002fffffffe888ec8f88a480022515d3b44600fe66e6667a222fd999bf444f675f1f3f",
  "41102640027641003f41012f51f1f748fd26f4f4f77d55f640ff264280f773bf36d100ag12/66000eec888",
  "a64f082751933ffffff6e6f666fefe7fffffffe6ff6ffbf736eff6effffff6e3f73feffea7f3f737eaff2f",
  "fffff6eff666e3ff36e2f626f6ff2ffffff7e6f667f7f7f6e2f6effffff6e2f637f3f736e2f6fc4f4e6e3a",
  "222d19113fcccfed19f13c080f2e08006c4d447c09186d5df57f18092dfd113c4c466e08ffff1b113e7eff",
  "fccdcfec8cf02f3b33fefa22eeaaaaacf8003d1993bf7f33f4444feffffff5311fbf544ff5513fbffffff4",
  "060faca9cfb4456feffffff5288fa4f44feffffff600ffa4020faebaafa4911fac0f0fa5191ffffffffce8",
  "8fa62f2fadb99fbffffff444de6f3aaa251191bf44cf6511913ffffff444cc6413803c8988a737fb3f0889",
  "24f4f0244fc46600fff60f80663faf268180e48880af51f1fffffffe8888a40080f5119337f2a2ff44466f",
  "3a262ff1113fc44f6f11193f00042f000fff21403f8988af11f1ff19f93ffca8afccccef00ff2f4f446ff2",
  "af2f8100af00082f1f31fff011ef8889af44446f119f3f4200fdccffefbbafad999fbffffffd9d9fbdb99f",
  "fff88fad898fbd999fbdddfffd888fadfcafeddccffff9ffbd8b8fafbfafad998fadf88fad999fffe88fed",
  "888fad898fad999fbfce8fffccceeefbfabfd99dbfcccfefd99bbec888afcf88aec988bfc98aafddfdffca",
  "89aeff88aecccfeee8ffaffbbbfefaafaec988aec998affffffeee8aeececceec8c8afd99bbeeaacf44446",
  "f67e66e51915bfc46fe511ffb51f55bcfccce50304fc410cb555fdf58f0dadfdbfb4fe44f601ffa62f27a7",
  "77fff48104a4f00cfffffff77115fffffffc0404a53197b44204f44446663f2f2fffffff555ff711333408",
  "02a44002642102b409022f13f33ffffff6f72a244c466ffffff40a022fbbbfb48102a44012f51f13f7f1f6",
  "ec8c8aa40f0235119336f222f75f5f7ffffff59f113f6f7f671f13340f1024ff1f353f113ffffff51ff135",
  "0f192ffffff54f54664fff244f54673fbf36cf54f64f10253f11f66f10ee8f98a4ff9cf55fff76cf10f4ff",
  "5666ff7665fff13fff5f6dff99b4ff547ffffffcff1f35ff1025fff135ff5f64ff182fff5666ffff24ff12",
  "6effbfa5ff11bffffff5fff5f7ff30fffff8a5ff313dffd334ff10ffc4c6673fb33511f13ff5cf6733b336",
  "a3b22c0080f40190b403882531ff350f892ffffff4cccc660fff2402f02632af2ffffff411f4253191f6f0",
  "80ed8cc8ad8889addddff4428ff7ef66673b333511f9bffffff51119b500022ffffff501f035cf102511f1",
  "35080925f444f57d557744ff6702006733ff3fffffff8a88a51f11f7600fed8888a50201251d9f3f4244ff",
  "fffff63e22a51719bffffffd9f9bb41f00affffffc0700f40700af17ffb50e09ecf604a44e44e706ffa446",
  "44effffff48780a4f60fb59711f7662aee8ea8affffff55793bc5680f5d5fff7fff33591f17fd7ff7591f9",
  "3d99ffb591f1359ff3fffffff5fff57599f935f5f9f5ddf57791ff359fff3fbbffb5b1f1b59ff53591f1ff",
  "fffffd99f9b793f13591f3f5d3f1fefeefeebfafad9999bfdecffdf9b9bdd9f9be988cac998fbcf9f8ad9b",
  "f9bd9889fefc8cacdcceeed8ffac9a89bffffffc9d88ac9f88addf9dfef8a8ef9888ad999dbf99fbbcfa8f",
  "f4544f667a233519113ffffff733b33400416c8889ac4545749f112511f9350a0926ff01255f557602ffac",
  "8aa9a736bf248103a40005251111f67001ec888fac0021f51193375311g145/"]

/-- Packed bitset 71 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask71 : Nat := sunMask% [
  "g150/6fff665fff13fffff67fff334fff02ffffff4fff034fff025fff135fff924fff0f4fff466ffff24ff",
  "f026ffff24fff0a4fff0f5fff1f6ffffeefffaa4fff465fff334fff0f44466f63a222511313f666f6d99b9",
  "b400202400202511313511313511f135082924f420244c6f6600ff2622222632af248f20a400202ffffffe",
  "e8a8eeaaaaf400202733b3344220f4c4466ffffff591513fc44f6d99d9b4804f248040248140348f4f2591",
  "f135884924f440f4cc446680ff2482402ebaefac89c8a48040f59151f6e040ec88c8a4804027b3f335d351",
  "fcdcceefbbbbbdddddffdccfed9999bc9888ac9888ac998fbc9988fdddfdfffffffcfc88affffffe98ffac",
  "9a88aebaafac9988ac9888affffffef8f8ec9888fc9888ad999bbefaaaf45446f77f77fd9999ff544ff511",
  "11f41000fc9888f511f1f63322f511f1f51809f4f400f45c44f711fff4f200f632affffffff41000f51111",
  "f67000fcdcccf63f2ff733b3fffffff666ff667aff2773ff3f66ff6773ff3662ff2662ff2663ff3663ff27",
  "73ff376aff26f6ff266eff6662ff2662ff2672ff26e3ffaffffff773fff662ffeeeaffa662ff2773ff3662",
  "fff4c44667bb333d999bbfc4ff65911334800f24ff0224810234810225d5f775880b24f40225dd577680ff",
  "2482022efeefeffffff4800225d557f6e002ec88faa480022ffffff6e222ff77f77f3ba22f11913f45cf6f",
  "11913f01f02f01802f23a23f01802f11f13f09892ffd88af5dd57f0fff2f139f3f33af2f8180af0f802f11",
  "91ff6180ef8988af01802f11933f47c4f6f6766ffffff7f3333ff67ff7f3333efabaaffffff6f33236f33f",
  "f7f7f77ffffffefebaf6fe7666f2ff26f2322efabfag12/7f333fffbbbfefabaa6f23227f3b336f232f444",
  "46663a22f555557ff44f6511113400002400002401003401002511f13508092ffffff44c446600ff244644",
  "663faf24810fa400002ffffffee888ec8f88a40000251193344200f66666667a222fd999bf444f675f1f36",
  "40002640002641003641002751f1f748f926f4f0f75d557640ff264200f773bf36c100ag12/66000eec888",
  "a64f002751933ffffff6e6f666fef66fffffffe6ff67f3f736eff62ffffff6e3f63eebfea7f3f737eaff2f",
  "fffff6eef666e2ff26e2f626f2ff2ffffff6e6f667f3f7f6e2f6effffff6e2f627f3f736e2f6fc4c466e3a",
  "222d19113fcccfed19f13c080f2c08002c4d447c09002d5df57d08092dfd113c4c446e08fffd1b113e7eef",
  "fccd4fec08f02f3b33fe6a22eeaaaaacf8002d19933f7b33f4444feffffff5111fbf444fe5111fbffffff4",
  "000fac898fb4454feffffff5080fa4f44feffffff600ffa4020faebaafa4810fa40f0fa5111ffffffffc88",
  "8fa62f2fad999fbffffff444c6663aa22511913f44cf6511913ffffff444c46401803c8988a733f3350889",
  "24f4f0244cc46600fff40f80263faf248180a40080251191fffffffc8888a40080f511933662a2ff44466f",
  "3a222ff1113f444f6f11113f00002f000fff01003f8988af11f1ff19f93ffc88afccccef00ff2f46446f32",
  "af2f8100af00002f1f11ff6000ef8888af44446f11933f4200fdcccfefbaafad999fbffffffd999fbd999f",
  "bdf88fad898fbd999fbdddfffd888fadfc8fadcccfef99ffbd8a8fafbaafad898fadf88fad999fffe88fed",
  "888fad888fad999fbdca8ffeccceeefaaaafd999bfcccfefd999bec888aecf88aec988bec988afddfdffc8",
  "89aefc88aecccceec8ffaffbbbbefaafaec988aec888affffffee888eecccceec888afd99bbeca88f44446",
  "e67e66e51115bf444fe511f5b51f15bccccce40104b40104a555f5f50f0dadfd9db4fc44e600ffa62f26a7",
  "77fff48104a4f004fffffff77115fffffff40004a51197b44204f44446663a2f2fffffff555f7511133400",
  "022400022401023401022511f33ffffff6f622244c466ffffff402022fbbbfb48102a40002f51f13f660f2",
  "ec888aa40f02251193366222f55f577ffffff51f113f6f7f651f11340f1024ff1f251f113ffffff51ff135",
  "0f192ffffff44f54660fff244f54673fbf34cf54e40f10251f11f66f10ec8f98a4ff10f55fd7744f10f4ff",
  "5666ff7665fff13fff5f6dff99b4ff546ffffff4ff1f34ff1025fff135ff5d64ff102fff5466ffff24ff10",
  "2effbfa5ff11bffffff5fff1f6ff10ecff98a5ff1135ff9334ff10ff44c6673bb33511913ff4cf6733b336",
  "22a2240080f401803401802511ff350f892ffffff44cc4660fff2402f02632af2ffffff400f0251191f660",
  "80ec8888ac8888addddff4428ff76666673b333511f13ffffff511113500002ffffff501f0350f002511f1",
  "35080925f400f55d557744ff6502002733bf3ffffffd8888a51f11f7600fed8888a50000251193354200ff",
  "fffff63e22a51711bffffffd9f99b40600affffff40700b40700a517ffb50e09a4f600a44e44e606ffa446",
  "44effffff48700a4f60fa51711f66622ec8e88affffff51793b44600f5d5f777bbf33591f13fd5ff7591f1",
  "3d99f9b591f1359ff1fffffff5d5f57599f935f5f1f5ddf57791ff3593ff3fbbffb591f1b59ff13591f1ff",
  "fffffd99f9b591f13591f3f5d3f1fefeeeeebaaaad9999bfdccfed9999bd9999bc9888ac998fbc99f8ad99",
  "f9bd9889fcfc88acdcccee98ffac9a88affffffc9988ac9f88ad9999fef888ec9888ad9999bd999bbcda8f",
  "f44447663a232511113ffffff733333400012c8889a44545740f012511f135080924ff01255d557600ff2c",
  "8a89a632af248101a40001251111f66001ec8889a40001f51193355311g145/"]

/-- Packed bitset 72 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask72 : Nat := sunMask% [
  "g150/6fff665fff53fffff67fff336fff02ffffff5fff034fff025fff135fff924fff0f4fff466ffff24ff",
  "f026ffff24fff0a4fff0f5fff1f6fffffffffaa4fff467ffff34fff2f54566f63a222f11f33f666f6db9b9",
  "b400206402202511313513313511f13f082d24f434244e6f6700ff2622222632af248f20a400242ffffffe",
  "f8a8eeaeaaf410302733b3344220f4c4466ffffff591533fc44f6d99d9b4804f248040248140348f4f2593",
  "f175894964f640f4cc566690ff34a2642efaffac89c8a48060f59551f6e040fc88c8b4814067b3f33fd351",
  "fcfcceefbbbbbdddddffdcefedf999bc9889ac9ac8ac998fbc9988fdddfdfffffffcffc8affffffe98ffac",
  "9f89afbaafacb988acf888bffffffef9f8ee9888fd998cad99fbbefafaf45466f77f77fd9999ff564ff711",
  "13f41004fcf898f511f1f63323f511f1f51809f4f414f45c44f711fff4f210f633affffffff41240ff1111",
  "f67006fcdecff63f2ff733b3fffffff666ff667aff3773ff3f66ff67f3ff3662ff2f62ff2663ff3f6fff27",
  "73ff376aff26f6ff277eff6662ff2662ff2672ff27efffaffffff7f3fff662ffeeeaffa662ff2773ff3672",
  "fff4c44667bbf33d999bbfc5ff65911334801f24ff0226812234910235d7f775880b24f40625dd5776a0ff",
  "2482422effefeffffff4900225d557f6e062ef88faa580022ffffff6e222ff77f77f3ba22f11933f45ff6f",
  "11913f01f02f01802f23a23f01812f11f13f29893ffd88af5dd57f0fff2f3fdf7f33af2f8182af0f802f11",
  "91ff6380ef9f88af01803f11933f47c4fff6f66ffffff7f3337ff67ff7f3333ffabaaffffff6f3f336f33f",
  "f7f7f77ffffffefebaf6fe7666f2ff26f2322efabfag12/7f333fffbbbfefabaa6f23367fff337f233f444",
  "466f3a22f5555f7ff44f6511113600002400002401003401002513f33f08092ffffff44c446610ff244644",
  "67ffaf24810fa400002fffffffe888ec8f88a400022515d3344600f66666667a222fd999bf444f675f1f3f",
  "41102640027641003f41012f51f1f748fd26f4f4f77d55f640ff264200f773bf36d100ag12/66000eec888",
  "a64f002751933ffffff6e6f666fef67fffffffe6ff67f3f736eff66ffffff6e3f73febfea7f3f737eaff2f",
  "fffff6eff666e3ff36e2f626f2ff2ffffff7e6f667f7f7f6e2f6effffff6e2f637f3f736e2f6fc4f466e3a",
  "222d19113fcccfed19f13c080f2e08006c4d447c09106d5df57f18092dfd113c4c466e08ffff1b113e7eff",
  "fccdcfec0cf02f3b33fefa22eeaaaaacf8003d19933f7f33f4444feffffff5311fbf544ff5113fbffffff4",
  "020faca9cfb4456feffffff5280fa4f44feffffff600ffa4020faebaafa4911fa40f0fa5111ffffffffca8",
  "8fa62f2fadb99fbffffff444d66f3aa22511913f44cf6511913ffffff444c46413803c8988a733f33f0889",
  "24f4f0244fc46600fff60f80663faf268180e400802f11f1fffffffe8888a40080f5119337f2a2ff44466f",
  "3a262ff1113f444f6f11113f00042f000fff21403f8988af11f1ff19f93ffca8afccccef00ff2f4f446ff2",
  "af2f8100af00002f1f31fff011ef8889af44446f119f3f4200fdccffefbbafad999fbffffffd999fbdb99f",
  "fff88fad898fbd999fbdddfffd888fadfcafeddccffff9ffbd8b8fafbfafad998fadf88fad999fffe88fed",
  "888fad898fad999fbfce8fffccceeefbfabfd99dbfcccfefd99bbec888afcf88aec988bfc98aafddfdffca",
  "89aeff88aecccfeee8ffaffbbbfefaafaec988aec998affffffeee8aeececceec8c8afd99bbeeaacf44446",
  "f67e66e51115bf446fe511ffb51f55bcfccce50304f40104b555f5f50f0dadfdbfb4fe44f601ffa62f27a7",
  "77fff48104a4f004fffffff77115fffffff40404a53197b44204f44446663f2f2fffffff555ff711333400",
  "022400026421023401022f13f33ffffff6f722244c466ffffff402022fbbbfb48102a40012f51f13f7f1f6",
  "ec8c8aa40f0235119336f222f75f5f7ffffff51f113f6f7f671f13340f1024ff1f353f113ffffff51ff135",
  "0f192ffffff54f54660fff244f54673fbf36cf54f60f10253f11f66f10ee8f98a4ff14f55ff7764f10f4ff",
  "5666ff7665fff13fff5f6dff99b4ff547ffffff4ff1f35ff1025fff135ff5f64ff102fff5666ffff24ff12",
  "6effbfa5ff11bffffff5fff5f7ff30fffff8a5ff3135ffd334ff10ff44c6673fb33511f13ff5cf6733b336",
  "23b2240080f401903403802531ff350f892ffffff44cc4660fff2402f02632af2ffffff411f4253191f6f0",
  "80ed8cc8ad8889addddff4428ff76f66673b333511f13ffffff511113500022ffffff501f0350f102511f1",
  "35080925f444f57d557744ff6702006733ff3fffffff8a88a51f11f7600fed8888a5020125159f3f4244ff",
  "fffff63e22a51711bffffffd9f9bb41f00affffff40700f40700af17ffb50e09e4f604a44e44e706ffa446",
  "44effffff48700a4f60fb51711f76622ee8ea8affffff51793b45600f5d5f7f7bff33591f17fd7ff7591f1",
  "3d99ffb591f1359ff3fffffff5fff57599f935f5f1f5ddf57791ff359fff3fbbffb5b1f1b59ff53591f1ff",
  "fffffd99f9b793f13591f3f5d3f1fefeefeebfafad9999bfdecffdb9b9bd99f9be988cac998fbcf9f8ad9b",
  "f9bd9889fefc8cacdcceee98ffac9a89bffffffc9d88ac9f88ad9f9dfef8a8ef9888ad999dbf99fbbcfa8f",
  "f4544f663a233511113ffffff733333400416c8889a44545741f112511f1350a0926ff01255f557602ff2c",
  "8aa9a736bf248103a40005251111f67001ec888fa40021f51193375311g145/"]

/-- Packed bitset 73 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask73 : Nat := sunMask% [
  "g289/7ff6ffffffff3fff3f7fffffbff9bfffffff7ff73fffffffbg21/6f6fff6f2fff2ffffa3g13/3ffdg",
  "20/7ff67g10/3g26/b9d9bg11/bf99f9ffafffaffffffffdffeffedaffffffffbaffbfafffbg13/bbfffff",
  "fdg15/efdfeg158/6g10/9fffff5f5g27/bg12/e7fffff5fffdfffff33g10/7g11/73dfffff5g177/d4g10",
  "/9fffbff5g22/957fbf99g17/cg11/effbf827g15/91ffbffddg39/3ffaff3ffbffffffffd5f1ffffffff3",
  "ff7g27/dfaff5df7ff6fffffbg11/affaff5ff9fffffdg14/75f6fffdf7ffcff5ffffffeg22/bg17/bbg22",
  "/bfffffeffffffaffffabg41/eg10/bff7f777g17/7fbbffbg11/3fbb7f3fbbffbffffffffe7fbfffffff7",
  "efeef3bff3f7efe7g13/3b7f3g20/efefffff7ffff7ffffff6fffff2fffff9bfffdf7fffdf3g10/7g29/7f",
  "ffff5ffffff7fffd8g11/ag28/de7ffff7fffffffffef67g14/7ff7ffbg17/7ff3fffffaffffffffeffeg1",
  "0/67ff3ff3ffffffffeg17/7f7g15/6f67ffff7ffffffff7ffeffbff2ff1ffbbfffffff1ff9bg10/77fdff",
  "dff8fffeg11/affff33ffffeeg23/efbfff3ffff7g17/67g10/7ff5d5fffffffff3fffbfd5ffff557fbfff",
  "ffff3fffbfb9ffbfcdffeffffffffcffeg13/22ffaf17dfbfffffffdfdfff1fffbfff7g15/6fffeffddfff",
  "ffffff76ffff3affffbfffbfffffffb3f13fffffff7fffffb3f93g25/7ff47f73ffff7ffc7f7fffffbff8f",
  "fbffbbg20/ef6fffff7fffff3fff4d76g10/b3ffffffff7fb3g14/1f93fcdffeffffffffdfffffffaafccf",
  "cefeeff6g20/7fb3ffff7g14/e4d66ffddfffcff1ffffffffbfffffbg11/9dg16/9dg17/effeffcg16/8g1",
  "1/9fffeffffffffdg16/edfffffdffffcffffffefeefffffffdfffbfdddfffdfdg13/bfddfbffddffbg15/",
  "dfbfcdffefeeffaffffffffeg10/ddddg20/efdfeffdg10/5f5fff7f7fffffffffdf7g21/9f7dffdg26/cf",
  "f6fffff2fffff7fffff9fddg26/6f56ffffd7ffcff7g146/5f7f7fffffff9g13/7fbg11/3fbf7f3g17/aff",
  "fffff4fff6f6fff2fcf7f7fffffffcfffffff7fffff7g27/cg155/bg17/bbg10/bfffffbbffffabg23/eg1",
  "0/eefffffeg10/bbg22/eeg18/77ffbf73ffbg12/37g16/7fffffffefffffffffe7fffff76fffffffff6ff",
  "ffb27ag14/bbfbffff7g17/7g11/77g17/9bfffffffffdbbg15/79ffffffafffffffff7feffffeaffff7ff",
  "ffffeg15/d9ffff5fbfffdg23/d7fffff1g150/efbfffffdffdfffffffffdf9ffffffffbffffff9ffbffff",
  "eaffffffffcfffffcdeafdffeeffaffff9ad9bfffffffbfdcff9fd9g27/dg10/dfdfff7fffff1g11/3g18/",
  "7ffff9g19/dfff5ffffff7ffff9fffff7fffff9fffff95dfffffdg16/dfffffdg153/"]

/-- Packed bitset 74 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask74 : Nat := sunMask% [
  "g292/7g23/9g11/7g36/6fffff6ffffa7g40/77g37/bbfbg14/bffbffag20/bffffffffbaffffag17/bbg2",
  "2/eg162/eg46/bg19/dfffdfffffbg251/bfffbg38/a7g15/bbffbg62/df9ffffffff3ff7g27/dfbff5dg1",
  "0/bg11/affaff5ffdg20/7ff7fffff7fffffdffffffeg22/bg18/bg28/eg11/abg41/eg38/bffbg11/bfff",
  "ff7ffbffbg11/bffffffffefeeffbff7ffefe7g14/bff3g20/efffffff7g17/2g12/7g46/7fffff7g11/ag",
  "42/7g16/77g20/bg20/7fffffag22/77ffbff7g44/ef77ffff7g14/bff2g14/9ff9bg10/7ffdffdffcfffe",
  "g16/3fffffeg24/efbfffbg22/7g32/dfffffddg16/bfffffcdg28/aaffffbg11/dfffff9g23/effffffdg",
  "10/7effff7g17/bff9g44/7ff5ff7bfffffffcffffffffbff8ffbg24/ef7fffff7fffffffffcdfeg22/bbg",
  "16/9bfcdffeg16/bbg62/ddfffeg11/bg17/9dg16/9g41/8g11/9g12/dg16/eg11/cfffffffffeg13/dfdf",
  "ffdfdg13/bfdfffffdfffbg15/dfbfcfffeg25/dfddg20/efffeg13/5f5fff7f7fffffffffdg23/9f7dffd",
  "g26/cff6fffff6g41/6f7fffffd7ffeg177/bg11/bfffffbg17/bfffffffefffefefffeg13/eg41/eg155/",
  "bg17/bg11/bfffffbfffffbbg23/eg10/eefffffeg10/bbg42/77g21/bg42/7g10/efffffe7g16/bffffff",
  "7g17/7g41/dg17/7dg52/dg11/dg23/d7g583/"]

/-- Packed bitset 75 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask75 : Nat := sunMask% [
  "g289/7ff7g14/7g17/7ff7bfffffffbg21/7f6fff6f2fff2fffff3g16/dg35/7g42/bfffffffefffafffff",
  "fffdffffffdfffffffffbfffbg20/bffffffdg17/dfeg158/6g18/7g47/5g10/7g23/3dfffff7g178/6g17",
  "/5g22/ddffffdg30/effffcf7g63/bfffffbffbg20/3ff7g32/5ff7ffffffffbg11/affbg29/7fffff7ffd",
  "ff5g146/7fff7g43/bg23/7fffff3fff7f7fff7g17/7g28/7g23/bffffff7g16/7g35/7ffffff7g16/bg30",
  "/7g16/77g14/7ff7g20/7ffffffffaffffffffeg13/77ff7ff3ffffffffeg19/7g15/ef77ffff7g14/bg41",
  "/efffeg47/eg43/5d7g15/d5g16/3ffffff9ffffcg12/dg16/2effff9g25/7g33/76ffffbaffffbfffbg55",
  "/7ff77fffffff7fff7fffffffbffbfffffbg21/ef7g11/3fff4d77g11/3g26/1f9bfcg33/7g22/bg21/cd7",
  "7fffdffffff3ffffffffbg35/ddg23/dg16/8g11/9fffeg26/dg10/cfffffffffeg11/bfffdg19/bffdfff",
  "fffffbg19/efffefeeffaffffffffeg11/dddg24/eg15/5g15/dg23/df7g33/6fffff2g43/7fffffdfffcg",
  "149/7f7f7fffffffdg27/bg31/4fff6f6fff2fcf7fffffffffcfffffff7fffff7g183/bg29/bg11/bg24/e",
  "g10/eefffffeg11/bg42/77ffbg61/77fffffffff6ffffb27g16/bfbffff7g17/7g11/77g46/79ffffffag",
  "29/eg15/ddg10/dg23/dffffff5g150/efbfffffdffdg20/bffffff9ffbfffffbffffffffcffffffdfffdf",
  "fffffeffff9adg11/ddffffdg326/"]

/-- Packed bitset 76 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask76 : Nat := sunMask% [
  "g292/6g23/dg11/7g89/6g38/b9fbbg11/bf9ffbffefffag15/deffffffffbfffffafffbg13/bbffffffdg",
  "15/efdfeg158/eg66/5g33/7bffffff7g178/cg40/9fffbfdg35/8a7g15/99g46/3g17/dff1ffffffff3ff",
  "7g32/5fffffefffffbg11/affaff5ffdg20/7ff7fffff7ffcffdg148/777g20/bffbg11/bfffff3ffbffbg",
  "26/bffffffff7g14/b7f7g28/7g11/6fffff6g12/7fffff7g10/7g29/7fffff7g23/ag30/7ffff7g11/77g",
  "20/bg20/bfffffag22/77ffbg11/eg35/ef77ffff7g11/effbffeg14/bff9bg10/7ffffffffefffeg16/7f",
  "ffffeg24/efbg26/6g32/dfffffddffbg13/bfffbfcfffeg26/ag16/dfffff9g23/efffeg13/7effff3bg1",
  "6/bff1g44/7ff4fffbffff7g11/bffaffbffbg21/ef6g15/cdfeg22/bbg16/9bfcfffeg16/effffffffeef",
  "feg43/ecdeeffddfffeg11/bg17/9dg16/dg41/8g11/9fffeffffffffdg16/edfffffdffffcffffffffeeg",
  "15/dfffdfdg13/bfdfffffdfffbg19/efffeg25/dfddg20/efffeg15/5fff7f7fffffffffdf7g21/9f7dff",
  "dg26/dffefffff2g41/6f7effffd7ffcg149/7fff7g21/7fbg11/bfbf7f3g25/4fff6fefffeg13/cffffff",
  "f7fffff7g27/cg155/bg17/bg11/bfffffbfffffbg24/eg17/eg10/bbg23/eg18/77g21/bg43/effffffff",
  "fefffffe7g16/bfbffff7g17/7g41/dg17/7dg29/7g22/dfffff5fffffdg23/dg159/bg29/bfffffffffbf",
  "ffffag16/efffffeeffaffffbaffbfffffffbffeffbg41/dfdfff7g17/3g23/9g23/5g11/9g11/9fffff9f",
  "dg182/"]

/-- Packed bitset 77 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask77 : Nat := sunMask% [
  "g289/7ff6g14/7g17/7ff73g29/7f6fff6f2fff2fffff3g97/bbg24/dfffffffffbg24/bffffffdg245/5g",
  "238/dg22/9d7fbf9bg32/bf8g95/3ff7g32/5g11/bg11/affag26/7ff7fffff7ffdffdg146/7fff7g17/7g",
  "17/3fbfff3fbfffbg19/7ffeff3fff3f7fff7g17/7g28/7g11/efffff6g10/df7g16/7g35/7ffffff7fffd",
  "g43/7g16/67g47/ag11/eg10/67fffff3g46/77ffff7g11/effbff6g29/7g12/eg16/7fffffeeg23/eg28/",
  "7g14/5d5g15/ddg22/b9ffffdg29/2fffff9fdfffffffffdg13/7g15/6fffffffdfffffffff7fffff7g29/",
  "7g35/7ff6g20/bffag29/7g11/bffffdg42/9bfdg89/effbffffffffbg35/bg21/eg19/ag11/bg41/effff",
  "ffffeeg14/ddg19/bg11/bg15/dfffefffefffffbg20/dddg20/efffeg15/5fff7f7fffffffffdg23/bf7f",
  "ffdg26/eff6fffff6g41/6f7fffffd7ffeg149/5f7f7g35/3g23/bfffffff4fff6f6fff2fcf7fffffffffc",
  "fffffff7fffff7g27/cg155/bg29/bfffffbfffffbg35/eg18/bg42/77ffbff7g59/7g14/bb7g16/bfffff",
  "f7g17/7g59/7dg64/dg23/d7fffffdg152/bg29/bffffff9ffbfffffbg15/dfffdffeefffffff9bdg11/de",
  "ffffdg326/"]

/-- Packed bitset 78 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask78 : Nat := sunMask% [
  "g167/6g10/5g17/deg10/9g18/afffff3g10/beffff3fffff5g11/beffff5ffffff3g25/7eff7fffffffa4",
  "bdff77g10/dffdfffffffffdfdfffffd7f4fff6f04ff2f23bf3f3abfafcfffaf62ff6g15/bffffdfd7f33b",
  "f3g19/95ff3fff7fffffffffa67fffb173bff37f7fcfffeffffffffdf9fff7f5fffe776f9fff3g13/8fffa",
  "ff67bffd775g11/9bffd7fffb3f3bfd775g158/ddb9ff565g11/95fff99bfff1g24/ddff7e7fff55g10/7f",
  "bfffffffff72fbff5f55g21/bbbg159/bfffffdbffff5ff6g15/5g40/6ff7fff7f7fffffeffffffff6ffef",
  "f75g28/67g299/bfffdf7fffff5f7fffffffbf15ffbf9bffffffffdffdg20/5fffff1fff7f7fdf7g15/77g",
  "22/dfff7fd7ff5f11g17/bbfffdf6fffffffff1ffffff3ffff9fbfffdg23/57ffffff7fffffffffbffffff",
  "beg21/9bbfff5f6fff9f7g14/eg11/6ff6g20/3ffbfffffeg22/77ff7ff3ff3ff3fffff6g32/ef7fff3f73",
  "g13/bafffffdg16/ecfffff9dffffddfffffdfeg19/ecdfefffffffbbdg10/dffefeeg20/eg32/53fbf55d",
  "g15/37fffff9ffbfcfffeg14/5dfffffffff14ffffabbfbfbabfaffdffbf6fffeg15/dfafff7feg20/efff",
  "ff7g29/7ff7g20/7f7ff7ff7ffffffff7fff7f7fff6ffffffffef7ef77f7g15/ef7g20/bafffffdbfbffeg",
  "16/b9fffff9dfbg20/dfffffeffff8cffffffdfffffbfbfb9f9bfeffbffdffdg10/d9bffcdffffb9fffdfd",
  "9ffffffffbbffffffbg15/bfbffff99ffff99g16/dfffffdg16/abffffbfbfefddffeffaffefdfdg11/dfe",
  "ffdffffbb9fffce9g17/bfbfffdg10/d9dffffdfbffb9fffffdg17/dg10/dffbfffbffffbbg10/bg18/ddg",
  "10/9fbfffbdg16/7fffdfffefffffffff7g11/7g33/2fffbf2fbfbf7g37/7fffffbfbf4f3g11/bg10/d5g1",
  "0/d1ffff193fff11fbfffdg16/77f7ffd5f7ffffffffb1f3ffbbfbffffffff773ffff77g16/777fff933g1",
  "9/9fff3g13/afffffffffbg31/4fffff6fff7f4fff7f3fffffcfffffefff7f7g15/bg169/bfbfffbffbg14",
  "/bfbfffbbbbffffffffeg14/bfffffffffeffffeg11/bebg46/ebfffffffffbfbg22/43g18/dg15/57ffff",
  "f7dffd4ffff973g16/afbffff7g11/bbffff75ffbfbfffd677g18/bg15/15g10/1ffffffdeg10/dg10/55f",
  "fffffag16/defffffffffddg11/bbfffffffffdfffff9dg152/bfffff9db9bffeg11/dffffbf9g22/df9ff",
  "fdddffdfdfffffffaf9b9g10/df9affffbg16/99bg14/e9g17/bg15/e4f5fffffffff7ffffdfddg16/ddff",
  "5fd5ff86ffff8bbfff3fbfff89fbff62f7ffdfd5g10/bffffdf7ff33b3ff77b3g145/"]

/-- Packed bitset 79 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask79 : Nat := sunMask% [
  "g167/6g10/5g17/deg10/9g18/afffff3g10/beffff3fffff5g11/beffff5ffffff3g25/7eff7fffffffa4",
  "bdff77g10/dffdfffffffffdfdfffffd7f4fff6f04ff2f23bf3f3abfafcfffaf62ff6g15/bffffdfd7f33b",
  "f3g19/95ff3fff7fffffffffa67fffb173bff37f7fcfffeffffffffdf9fff7f5fffe776f9fff3g13/8fffa",
  "ff67bffd775g11/9bffd7fffb3f3bfd775g158/ddb9ff565g11/95fff99bfff1g24/ddff7e7fff55g10/7f",
  "bfffffffff72fbff5f55g21/bbbg159/bfffffdbffff5ff6g15/5g40/6ff7fff7f7fffffeffffffff6ffef",
  "f75g28/67g299/bfffdf7fffff5f7fffffffbf15ffbf1bffffffffdffdg20/5fffff1fff7f7fdf7g13/7f7",
  "7g22/dfff7fd7ff5f11g17/bbfff5f6fffffffff1ffffff3ffff9fbfffdg23/57ffffff7fffffffffbffff",
  "ffbeg21/9bbfff5f6fff9f7g14/eg11/6ff6g20/3ffbfffffeg22/77ff7ff3ff3ff3fffff6g32/ef7fff3f",
  "73g13/bafffffdg16/ecfffff9dffffddfffffdfeg19/ecdfefffffffbbdg10/dffefeeg20/eg32/53fbf5",
  "55g15/37fffff9ffbfcfffeg14/5dfffffffff14ffffabbfbfbabfaffdffbf6fffeg15/dfafff7feg20/ef",
  "ffff7g29/7ff7g20/7f7ff7ff7ffffffff7fff7f7fff6ffffffffef7ef77f7g15/ef7g20/bafffffdbfbff",
  "eg16/b9fffff9dfbg20/dfffffeffff8cffffffdfffffbfbfb9f9bfeffbffdffdg10/d9bffcdffffb9fffd",
  "fd9ffffffffbbffffffbg15/bfbffff99ffff99g16/dfffffdg16/abffffbfbfefddffeffaffefdfdg11/d",
  "feffdffffbb9fffce9g17/bfbfffdg10/d9dffffdfbffb9fffffdg17/dg10/dffbfffbffffbbg10/bg18/d",
  "dg10/9fbfffbdg16/7fffdf7fefffffffff7g11/7g33/2fffbf2fbfbf7g37/7fffffbfbf4f3g11/bg10/55",
  "g10/d1ffff113fff11fbfffdg16/77f7ffd5f7ffffffffb1f3ffbbfbffffffff773ffff77g16/777fff933",
  "g19/9fff3g13/afffffffffbg31/4fffff6fff7f4fff7f3fffffcfffff6fff7f7g15/bg169/bfbfffbffbg",
  "14/bfbfffbbbbffffffffeg14/bfffffffffeffffeg11/bebg46/ebfffffffffbfbg22/43g18/dg15/57ff",
  "fff7dffd4ffff973g16/afbffff7g11/bbffff75ffbfbfffd677g18/bg15/15g10/1ffffffdeg10/dg10/5",
  "5ffffffag16/defffffffffddg11/bbfffffffffdfffff9dg152/bfffff9db9bffeg11/dffffbf9g22/df9",
  "fffdddffdfdfffffffaf9b9g10/df9affffbg16/99bg14/e9g17/bg15/e4f5fffffffff7ffffdfddg16/dd",
  "ff5fd5ff06ffff8bbfff3fbfff89fbff62f7ff5fd5g10/bffffdf7ff33b3ff77b3g145/"]

/-- Packed bitset 80 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask80 : Nat := sunMask% [
  "g307/7fff7ffffffff5fdff7g14/dg18/7f6fff6f24ff2ff7ff3fffffefffffaff7g23/dff7g53/bffffff",
  "fefffeffffffffdf9fff7ffffffff6f9fff3g13/8fffaff7g19/9bffdfffffbffffdg161/dfffff7f7g11/",
  "dg35/dfff7f7fff57g10/7g12/3ffff7f5g22/bg173/5g18/5g40/6g14/eg15/dg343/7g10/dffbffbffff",
  "ffffdffdg20/7fffff1fff7f7fff7g16/7g29/7ff5ff3g165/7ff7g20/3ffbfffffeg23/7ff7ff3ff3ff3f",
  "ffff6g32/ef7fffbf7g14/bag23/dg20/eg23/efffffffbg15/eg61/57g16/3ffffff9ffffcg18/5g10/1e",
  "ffffbbg42/7g22/eg59/7f7ff7g11/7fff7f7fff6g32/ef7g20/baffffffffbg26/9dfbg58/bfffffdg10/",
  "d9bfffdfffffdfffdff9ffffffffbg36/ddg22/dg16/afffffffffefdfffeg21/dfeffdg10/cg21/bfffdg",
  "10/dddffffdfbfffdfffffdg31/bg20/bg18/dg11/dg27/dg13/7g11/7g33/6fffff2fffff7g37/7ffffff",
  "fff4g24/d5g10/ddfffffd3fff15fbg20/77f7fff5f7ffffffffbdg17/73ffff77g16/777fffd3g20/9fff",
  "3g23/bg31/dfffff7fff7f5fff7f7g15/7g17/bg175/bffbg20/bffbffffffffeg42/eg58/bg24/77g18/d",
  "g16/7fffff7fffd7ffff977g16/bfbffff7g12/bffff77ffffffffdf77g18/bg15/7dg10/5fffffffeg10/",
  "dg10/5fffffffeg16/defffffffffddg22/dffffffdg152/bfffff9ff9bg19/bfdg22/df9ffffdfffdfdff",
  "fffffaf9bdg12/9affffbg325/"]

/-- Packed bitset 81 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask81 : Nat := sunMask% [
  "g167/eg10/dg66/eg23/eg38/eg11/cbg28/dg22/ebbfbffeffffffffbfeeffeg20/dfffffbbg21/bg18/e",
  "ffffbffbg36/eg19/afffaffefbg194/ddbbffdeg12/bdg35/dg33/affffdg24/bbg166/dfffffdffeg87/",
  "dg28/eg304/dg19/9dffbfbbg88/dfffffffffdf99g153/eg14/eg62/bffbfffffeg38/bg16/bafffffdg1",
  "7/cg40/efdg22/dffffeg54/dg53/ddg15/eg12/dffffeg191/bafffffdbffffeg74/bfb9f9bfffffffdg1",
  "3/d9bfffdffffbbfffdfd9ffffffffbbffffffbg17/bg34/dg16/abffffbfffefddfffffbffefdfdg11/df",
  "effdg10/cfdg169/eg61/afbfbg45/bfffcfbg219/eg11/efffffbfffffeg203/bg19/bg57/bfbg46/eg35",
  "/cbg34/dg16/9fbg16/afbg17/bffffffffbfbffffeg304/dffffffeg48/dfffdfdg25/ag21/dfbg14/edg",
  "290/"]

/-- Packed bitset 82 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask82 : Nat := sunMask% [
  "g208/bg35/beffffbg17/beg49/ecg29/dg10/eg11/ebffbffbffffffffafeeg23/dfffffbg22/bfffbg13",
  "/befffffffbbg32/effeg19/afffaffefbg194/dff9g16/ddg34/ddfffeg29/afffffffdg21/bg161/bg11",
  "/dg83/effefffdg351/bffdffbffbg32/dg65/dffbg17/bffffdg11/dg41/dg24/bg22/dg106/bffbg38/e",
  "fffffbg16/bag23/cg52/bbg16/eeg60/dg46/ddg15/eg17/efffeg17/eg169/baffffffffbg27/dg28/eg",
  "20/bg16/dg10/d9bfffdffffbffffdfd9ffffffffbg23/bg13/dg22/dg16/afffffbfffffdfffefffffeg1",
  "5/dfeffdffffbfffffcfdg231/ag53/cg24/ddg11/dg11/dg28/ddg11/dg73/bg13/bg41/dg11/dfffffbf",
  "ffffdg27/bg175/bffbg14/bg32/bfffffffffeg16/bg48/eg10/bg24/cg35/dfffffffdffffffff9g18/a",
  "fbg17/bffffffffbffffffeg36/ddg10/dg18/dg10/ddg23/defffffffffddg28/ddg158/9ffdbg19/bg31",
  "/ddffdfdfffffffff9fdg12/dag38/edg33/effdg35/dffdfddffffffff8bffffbfffff8ffbffeaffffffd",
  "dg15/dffffbbfbfffffbg145/"]

/-- Packed bitset 83 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask83 : Nat := sunMask% [
  "g320/cbg45/bdffbfffffffbfffffefffbffeffeg15/bffffdffffffbg21/9fffbg14/efffffdfffffbfff",
  "fefffeg23/ef9fffbg13/8fffaffeffffdg18/dg10/dg164/bg16/bdfffbbbg63/afbg27/bbg191/dg55/e",
  "g15/dg353/bdffbfbbffffffffdffdg26/9g59/dfb9g189/bffbfffffeg29/bffbffbfffffeg55/bag23/c",
  "fffff9fffffdffffffffeg19/efffefffffffbg78/ddg15/bffffff9ffffcg18/ddfffffffff9fffffbfbg",
  "35/dg148/eg22/baffffffffbg26/9dfbg31/9g13/bfbg13/dg13/ddbffcdfffffbfffdffdffffffffbbg2",
  "4/bffff99ffff99g22/dg16/afffffbfffefdfffeffbffefdfdg11/dfeffdg10/cg167/dg63/bfafbfbg45",
  "/bfffcfbg22/dg12/dffff99bfff99fbfffdg23/dg16/bbfbg10/bg28/bfbg23/bg55/eg11/eg39/bg175/",
  "bffbg16/bfffbfbbg50/bfbg47/bg11/bg22/eg19/dg26/dfffff9fbg16/afbg16/bbg10/bfffdg21/bg16",
  "/dg10/dg18/dg10/dg24/dg10/dg30/dg152/bg56/bffffdfffdfdfffffffbg17/affffbg325/"]

/-- Packed bitset 84 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask84 : Nat := sunMask% [
  "g168/7fff3b6g11/7fff3f6ffffaffff3b7fffbf6fffff6g10/efffffbfffffbffffba6fff3fffff7f6fff",
  "ffffffba6fff7effffff7fff3f557f7fffaf7g12/7dfdfdf402f7f53ff3b55ff13593ffb515f13ffdfdfcf",
  "5ff7d4fff6f04ff2f23f33fbbffbc9ffbac00f5fffffffffcfdffaffbf6f4f5773bf3f466f3g25/d99d9bc",
  "9adfffffdfbffffffcefffaf9bf9fdfdf9feffddfcceffef9fffbg13/8fffac89f9fdffddfeecfdfd8fd9b",
  "cffddefbbffffdbdbg145/7f6g10/dfffff7f7ff7535ff6f3g17/7ffffdg10/effdffe5effff57g10/7g11",
  "/52dfff7f5ff676fffffffff6fffffffbg153/4f47ffffffffdffffbff5fff5f15g11/5fbeffffb4fffff5",
  "f7fff5ff7g16/4ffbff37g14/cf4ffedfddff6g10/effedfeg17/7f3fffff9ff33fffffff9ff13fffffff3",
  "ff3bf6ff33fffffff7fffbg10/dffdff77f4fffefbfff7fffffff8ffbaf4ff56f7ff5ffeffdff9ffffffff",
  "77ffff7ff4ff5g145/75f777fff7ff7g10/771f71ffff77f7bf7bf75ff1779fff771ff37fff7bfffffff75",
  "ff5ff1fff7f7fff7fffff7f9ffff79f71g11/dfffffff7ff77775ff7f75f73fe77f7fffb77fffffbbf77ff",
  "7f7fff3ff37ff77ff3feff733fe3ffbffff7f7g11/77ff7ff67ff7f63f3ff73ff3efffbg13/667fffeefff",
  "f6ff7f777bfffffffff6f6f77g14/7ff7ffbfff6eff7fffffff6fff7bfefffa7f3f7f7g11/6eff77ff7ff3",
  "fe7f77ff6ff3ffffff7eff767fff7fef6f7fffffff6f6f7fffbf7f6e6f7feffffffbafffdfff9bffffffdb",
  "ff9bdfaffffbffbfffffffcefffedfdfdfffdf9fdfdfdfcfcffffacffffbbf9bffefffcffffecacffeffff",
  "ffefeg25/bf55d7ffffffffdbfffbfd77ff5517fbffffff53ffffcefffbccfffeffffff5fdfff5f5g10/16",
  "ffff8bffbfbfffbc9ffffc0fffe77d7fffffffffefffa6ff7fedbbfffffffff454ff7f3affff9ff1bfffff",
  "ff95f13ffffffdfffffcdff9bc8bffa737fb7ffff9f5f5f5744ff57f8dffff4ff57f3fff3eaffbe48ff3eg",
  "13/cfffb4f6f5g16/d76fbaf7fffff33fffffffd1f93fffffffbffffffff13fffffff91f1fffffffffdfff",
  "ffcfdefeeffeffffffff3ff3ffff9bfafd9fffffdfff6f5ff8fddafffd56f9ddfffdbd1fdddffffbffffdb",
  "g10/d9ddffdbg10/dcffffd9ffffdddfffffffffdfdfffdfcg10/8fffffbfffff9fdfedfeffedfdffffecf",
  "fffcfdfedfddfff9ddfffcfdffffcffefffffffdffdbfdfdfffd9dbbedadfffffdbbecff9ffcbffafddfdf",
  "ffff9fffffffeefffefeefffffffbfffaffffeffbbec9dfeg13/dfddeeffffefd9dffeebg10/7e7fffffff",
  "ffdf7fff73fffd1f7ffdfffffdff7ffdd3fffd57g22/27ffff2fffff77fffffffffdf2g10/77g11/67ffdf",
  "ffffd4g11/7f7g10/55fff7ff774faf7f57f53f46f73b48bff2g12/6f77ff45cf76fffffff2b53ffbbfffe",
  "affba44f53f57f57f7f5f7fe8fdba4ff777d3dd3fffffff77f5f7ffffff59ff13ffffff71fdf345f57f5ff",
  "7fb57f713ffffff73ff335ff79ffffffff5ff76f5fff2fffffff7ffffedfddf6ff516f7f55f67ff5fe9fd9",
  "acffddf55g10/4ff5fffff7ff7fffb7fffdffdffd9f6ff5ffffffffcff7f35ffff27fff9f5ffffffff5d7g",
  "11/2fff5b7fffffbdffd9bg10/dg11/9a5fffd7dffdff4ff59ffdcf7ff3ff7ff9ff1fffddfff3bf3ffabf7",
  "ffffffff4ff1ff9fffff39fffffffbffffffffccfdffffffffeff7ff3ag10/99f5fffffffffcf5ff8fd9ff",
  "fcfdffddffff4adfffff7fffbf77g14/b3fbffe67fffffffffeff7ffffffffb3g22/e6ffffbbfbfff3g10/",
  "aafbffff7ffff6ffffbffbffff7fffbfffffe277ffffffff7f77f5g11/dffdfb4ff57fffffffc6f71f4eff",
  "faf7ffff5ff79fcfffff57ff5ff6fffeg12/cefd9effffff7ffd5fffffffeeffdffffffff7fdfff7fd1g14",
  "5/effffefbffffdbff9bg19/bfdfbdg11/dfbf9fdfdf9fefdddfcffffefffffffbbd9ffffffffbfd9afbfd",
  "9fffffffefefffffffffdffddfffdfffcfadff4ffdfff7afff59g10/73ffff402dffdffdffe6ffff49ffff",
  "5d1fffffffff6fffff55fffff1effff8bffff37ffff8ffff400dff5ffdff676fffceffffcf4fffdb9dff77",
  "3dg146/"]

/-- Packed bitset 85 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask85 : Nat := sunMask% [
  "g168/7fff3b6g11/7fff3f6ffffa7fff3b7fffbf6fffff6g10/efffffbfffffbefffba6fff3fffff7f6fff",
  "ffffffba6fff7effffff6fff3f555f7fffaf7g12/7dfdfdf402f7f53ff3b55ff13593ff3515f13ffdfdfcf",
  "5ff7c4fff6f04ff2f23f33fbbffbc9ff9a400f5fffffffffcfdffaffbf4f4f5773bf3f442f1g25/d99d9bc",
  "8adfffbfdbbffffffc8fffaf9bf9fdfdf9fcffddfcccffef9fffbg13/8fffac89f9fdffddfeecfdfc8fd9b",
  "cfdddefbbffffdbd9g145/6f6g10/dfffff777ff7535ff6f3g17/7ffffdg10/effdffe5effff57g10/7g11",
  "/52dfff7f5ff676fffffffff6ff7ffffbg153/4f45ffffffffdffffbff5fff5f15g11/5fbeffffb4ffffb5",
  "f7fff5fd7g16/4ffbff35g14/cf4ffedfddff6g10/affcdfeg17/7f3fffff9ff33fffffff1ff13fffffff3",
  "ff3bf6ff33fffffff5fffbffffbfffffdff5ff57f4fff6fbfff7fffffff8ffbaf4ff56f7ff5ffeffdff9ff",
  "9fffff57ffff7ff4ff5g145/75f777fff7ff7ffffffff7f771f71f7ff77f7bf7bf75ff1779fff771ff37ff",
  "f7bfffffff75ff5ff1fff7f7ff77fffff7f9ffff71f717g10/dfffffff7ff77771ff3f75f71fe77f77ffb7",
  "7fffffbbf777f777f7f3f7377f77ff3f6ff733fe3ff3ffff3f7g11/77ff7ff67ff7f63f3ff73ff3efffbbg",
  "12/667f7feeffff6ff7f777bfffffffff6f6f77g14/7ff7ffbfff6eff7fffffff6eff73fefffa7f3f7f7g1",
  "1/6eff77ff7ff3fe7f77ff6ff3ffffff7eff767fff7f6f6f7fffffff6f6f777fbf7f6e6f7feffffffbafff",
  "dfff9bffffffdbff9bcfaffffbffbfffffffcafffedfdfdfffdf9fdfdfdfcfcffffacffffbbf9bffefffcf",
  "fffecacffeffffffefeg25/bf5557ffffffff5bfffbf557ff5517fbffffff53ffffcefffbccfffeffffff5",
  "fdfff5f57fffffffff04ffff8bffbfbfffbc9ffffc0fffe57d7fffffffffefffa6ff7fedb9fffffffff454",
  "ff7f3affff9ff1bfffffff11f13ffffffdfffffcdff9bc8bffa737fb3ffff9f4f5f5744ff57f8dffff4ff5",
  "7f3fff3eaffbe48ff1eg13/8fffb4f4f5g14/dfd76fbaf7fffff33fffffff91f93fffffffbffffffff13ff",
  "fffff91f1fffffffffdfdfffcfdefe6ff6ffffffff3ff3fffd9bf8fd9fffff5fff4f5ff8fd9afffd56f99d",
  "fffd3d1fdddffffbffffd9g10/d9ddffdbfdffffffffdcffffd9ffffdddfffffffffdfdfffdfcg10/8ffff",
  "fbfffff9fdfedfcffedfddfffecfffdcfdfedfddfff9ddfffcfdffffcdfefffffffdffdbfdddfffd9dbbec",
  "adfffffdbbecff9ffcbffafddfdfffff9fffffffeefffefeefffffffbfffaffffeffbbec9dfeg12/edfdde",
  "efffdefd9dffeebg10/7e7fffffffffdf7fff33fffd1f7ffdfffffdff7ffdd3fffd57g22/27ffff2f7fff7",
  "7fffffffffdf27fffffffff77g11/67ffdfffffd4g11/7f7g10/55fff77f774faf7f57f53f46f73b48bff2",
  "g12/6f77ff44cf76fffffff0b53ffbbffbeaffba44f53f57f57f7f5f7fc8fdba4ff577519d3fffffff75f5",
  "f7ffffff59ff13ffffff71f5f341f57f5ff5fb57f713ffffff73ff335ff79ffffffff5ff56f5fff2ffffff",
  "f3ffffedfddf6ff516f7f55f67ff5fe9fd9acffddf55g10/4ff5fffff7ff5fff93fffdffdffd9f4ff5ffff",
  "ffffcff7f35ffff25fff9f5ffffffff5d7g11/2fff5b7fffffbdffd9bg10/dg11/9a5fffd7dffdff4ff59f",
  "fdcd7ff3ff7ff9ff1fffddfff3bf3ffabf7ffffffff4ff1ff8fffff39fffffff9ffffffffccfdffffffff6",
  "ff7ff3ag10/19f5fffffffffcf5ff8fd9fffcddffdddfff4adfffff7fffbb77g14/b3fbffe67fffffffffe",
  "ff3ffffffffb3g19/7ffe6ffffbbfbfff3g10/aafbffff7ffff6ffffbffbffff77ffbfffffe277ffffffff",
  "7f77f5g11/dffdfb4ff57fffffffc6f71f4efffaf7ffff5ff79fcfffff57ff5ff6fffeg12/cefd9affffff",
  "5ff55fffffffeeffdffffffff7fdfff7fd1g145/effffefbffffdbff9bg19/bfdfbdffffbffffffdbbf9fd",
  "fdf9fefdddfcffffefffffffbbd9ffffffffbfd9afbfd9fffffffefefffffffffdffddfffdfffcfadff4ff",
  "dfff7afff59g10/73ffff402dffdffdffe6ffff49ffff511fffffffff6fffff55fffff06ffff8bffff37ff",
  "ff8fdff400dff575dff676fffc8fdffcf4fffd99dff753dg146/"]

/-- Packed bitset 86 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask86 : Nat := sunMask% [
  "g288/577f7g19/dfdfdff73f7f57ff7ff7ffdfffbfff575fdfffffffef5fffdeg11/eg10/cffffff75g21/",
  "6f4f7fffffff4fff7g291/6g10/dfffff7f7g10/3g36/dfffffffff77g10/7g11/7bg183/4f4fffffffffd",
  "ffffbg30/efffff7fffffdg25/37g16/5fffdffdg39/3fffffbg11/dff5ffffffff3ff7g14/7g17/dff7ff",
  "7fffffbg11/bfffff5ffdg23/7fffff7ff4ff5g145/7ff777g18/7ff75ffff77f7ff7fffffff7ffffff7ff",
  "f77g12/7fffdg12/7fffff7fffffffff7dg29/7f7ff7ffffff7fffff7ffffffbfffff7fffff3ffffff7fff",
  "7ffffff7g24/7fff7g19/eg23/efffff6ffff77g11/6g22/7ffbg26/aff7g23/7g14/3ffffff7ffff77g17",
  "/7f6fffffffff6effffeffffffbg17/bffdbg23/edfffdfffffffdfffffcg23/cffffedbg40/dddg10/bff",
  "fbfdffffddfffbfffffffbg15/effffffdfdfffdfdg11/eg10/bfffbdfffffd9g27/edg11/e76ffff3bfff",
  "fbffdbfffffffb7f53g25/37ff7g12/e7ff57fffffff7fff7fffff3ebfffffbg21/befef7g16/d76g11/7f",
  "fffffff7ff7g16/d7fffffffdff5g15/dfdefffffeg21/ddg16/ddefffd76fffdfffdfd5ffffffffbfffff",
  "bg10/d9dffffbg11/dg10/ddg10/dfdg16/8fffffbfffff9fffedg23/dfdg10/cfffffffffeg11/bfffdff",
  "fffdg11/dfbg11/bg18/eefffeg27/dg17/dfffffffeg19/7f7fffffffffdf7g14/dffffffff7ffffffffd",
  "5g23/3fffff2fffff7g37/7ffdfffffd4g148/7ffff7g11/3g11/3fff7fffff7fbfff7f7g11/3dg16/6g18",
  "/efffff7ff7fffff7ffffffffeffffacfffffdg156/dff7ff3ff7ffdfffffffdfff3ff7ffbbf7ffffffff5",
  "ffdfffffffff9g17/cfdg14/7g11/99g18/dffffcg12/dfffff7fffbf77g15/3fffff77g22/3g23/6ffffb",
  "bg17/bffffff7g17/7g11/77ffffffff7f77fdg11/dffdfbg13/7f7dfeffffeffffffdfffffcfffff5fff7",
  "ff7fffeg12/dffddfffffff7ffdg12/dg10/dfff7ff5g145/effffffbffffffffdg20/bfdg16/bfdffffff",
  "feffdffeffffefffffffbbdfffffffffbffdffbfddg31/effdff4ffdffffeffffbg10/73fffff37fffdffd",
  "fff7g10/5d5fffffffff6fffff55ffffffeffff8fffff3fffff8fffff15dg14/efffffcfcfffdfffff77g1",
  "48/"]

/-- Packed bitset 87 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask87 : Nat := sunMask% [
  "g233/bg35/effff7g44/46ffff7g24/dfdffffffffcg11/6g11/dfffff62g11/cfdfffffffffdfdff7bg40",
  "/beffffffffbg32/effeg19/afffafbg12/eg16/bbg172/7g12/7g40/7eg16/7g11/72ffff7fdg22/bg192",
  "/5g47/7g16/6ffeg43/bffffffff7bg19/3fffbg31/dff7ffffffffbg11/bfffbfffffff7g20/7fffff7ff",
  "5ff5g168/7fffffffff77g38/5g11/7g17/bf7g12/dg14/7ff7ff5f77g18/bfffff7fffffffff7ffffff7f",
  "fff7g30/7g52/7f7g35/7g49/eff77fffffffe7fffffeff7fffffffefff6ffffffffeg11/ef7fffbf7g14/",
  "baffffffffbg14/eg29/dfffffdfffffdg10/bbffbg11/efaeg58/dg48/5g34/6fffef7g15/eg25/bbffff",
  "fff7g51/7f77f7ff7ffffffff7fffff7fff7fbfffffbg21/bffef7g20/bbffffffffbg19/bg30/dg43/dg1",
  "0/ddbfffdfffbfffffdfddffffffffbg23/bg36/dg16/ag11/9fffefffffeg15/dfeffdffffbfffffcfdg1",
  "9/bfdfdfffffffffdedfffffdfbg22/dffffffffefffeg14/eg11/bg18/ddeg13/eg23/df7fffffffff3f7",
  "g51/2fffff7g23/7g13/7fffffffff4g25/5g12/7ffffd7ffff7g22/77ffffdg12/5g13/efff7g10/7f7ff",
  "ffffefff77fffff7g23/73g13/5ff7ffffffbg22/dffffffffdg17/7fffffdffdffffff7f7ffdff7ff5fff",
  "ffdbg175/bg17/bg42/eg10/effffffeg10/bbg11/eg23/eg10/bg24/67g51/bg25/7ffff6g12/7fffbfff",
  "fff677g34/d7g29/dg11/7g23/defffffffffddg28/d5g152/bfffffbffdbg19/bfdfbg27/dg15/bfdffff",
  "fffffbffdafbg12/eg23/edg10/ag22/46g40/5g11/8bffff7fffff8fffff22g10/76g11/effffbbffff77",
  "g147/"]

/-- Packed bitset 88 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask88 : Nat := sunMask% [
  "g172/7bg28/7g30/bg11/bg23/affff7eg10/7fffffffffag17/dfdff52ffff7ff7ff5ffdffffffff55fdf",
  "ffffffff5ffffdg11/7g11/dfffff77g11/cfdfffffffff4f5fffbfffffef7g308/7ffffffb7ffff3g40/5",
  "g17/7g11/77ffff7fffff76g17/bg170/bffffffff95g11/5fbg14/7g29/bg17/7fffffdg14/efffdfeg19",
  "/3ffffffff73fffffff9ff53fffffff3fffbg13/7fffbg13/dff77fffffffbfff7fffffffbfffaf7fff7g1",
  "3/9fffffffff7ffff7ff5ff5g172/75ffff77ffff7fffffff7g10/77g16/7g12/7g15/7g12/dg11/77ffff",
  "7ffff77fffffffffbffffffffbf7fff7f7fff3ff37ffffff7ffff7f7g10/7g14/7ff7ffffffff73g28/77g",
  "12/7f7f7bg32/7ffbg59/7ff7g17/7ffffffff6g11/6fffffbg16/bag16/bfffbffeg23/dfffffdfffffdf",
  "ffffdg26/efbg12/eg40/bfffbfffffff5bffbg38/5g28/bfffff3ffffffdg22/bbg16/3bffffffffbffff",
  "fffbfff3g25/37ff7ffffffff7ff7f7fff7fffffff7fff7f7fff7fbfffefbg21/bff6g40/ddfdg17/dffff",
  "ffffdffdfffffffffdfffffdfdg23/dg17/dffffddffffddffddffffdfddffffffffbg17/bfffffbg11/dg",
  "11/ddg11/dg16/9g11/9fffeffffffffdg12/dfeffdffff9ddfffdfdg19/bfffdffffbdffffadfffffdfbg",
  "35/eg26/bg18/ddfffffffffbg16/7eg12/7fffffffffbg23/57g28/3fffff7g23/77g11/77fffffffff5g",
  "36/affffffdg33/ddg10/bbdfffffffffbfffag19/bfffefffffffbdg25/53g16/7ffffffbg16/73g17/7g",
  "29/7g10/5fffffdbffffdg46/7g13/7g21/7f7g69/7g15/bff5ffffdfff3bf7ffbbf7ffffffff5ffdfffff",
  "fff7bg16/defdg14/7g11/bbg11/ef5ff9fddfffffdffdfffff5edfffffffffbff7g14/bffffff67g22/bg",
  "28/bg25/7ffff6ffffbfffffff7fffbffffff677g28/dfffffdg67/efffffffffdg23/dg169/bg21/dfbg1",
  "6/dg10/dfffffffeffffffffbddg11/dg15/eg12/ddfffdfffffedg10/bg22/13dfffffdfff7g11/d1g16/",
  "5g11/9bg10/9fffff33g28/b9dfff77dg146/"]

/-- Packed bitset 89 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask89 : Nat := sunMask% [
  "g311/7fffffff37ffff7g30/5ff7f6fff6f24ff2fa3ff3fffffffbffbaf71fdg21/5ff7g43/9fdfffffdfb",
  "fffffffefffeffffffffdffffffdfffffffff9fffbg13/afffaff9ffffffdg11/d9bfffdg171/dfffff7f7",
  "g10/7g36/dfffffffff57g10/7g11/73dfffff7g196/5g59/cffffff7g16/5ffffffdg39/bfffffbffbbg1",
  "9/3ff3bfffffbg25/dff7ff5fffffbg11/bffbg29/7fffff7ff5ff5g168/7fffffffff77ffff7bffdfff7f",
  "dg23/5fffff1fff7f7fff7g13/df7dg29/7ff5f73g17/bbfffff7g16/3g35/7ffffff7g16/bg30/7g32/7f",
  "f7g23/bfffffeg22/77ff7ff3ff7ff7ffeg19/7g15/6f7fffff7g14/bag40/efffeffffffffdfffffdffff",
  "fdg26/effdg56/bfd7g16/3fffffffffbfcfffeffffffffdfffff5g10/3eg22/5g21/afffffeg19/baffff",
  "bfffbg29/bg20/7f7ff7ff77fffffff7fff7f7fffffbffbfffffbg18/bffef7g20/baffffffff3g19/bfff",
  "ffffff3g26/effffeeg25/bfffffdg10/ddbfffd77fffdfffdfd1ffffffffbg23/bg11/cg24/dg16/8g11/",
  "9fffeg23/effdg10/cg21/bfffdg11/dfffffdfbfefffffefffeg19/efffefeeg11/eg11/ddg17/dg15/eg",
  "23/dg11/7f7g11/7g33/6fffff2fffff7g37/7fffffffff4g161/9fff3g13/5fffffffffbg31/dfff6f7ff",
  "f6g13/dfffffffff7g17/bg169/bg23/bg11/eg30/eg10/effffffeg11/bg46/bg24/77g46/6ffffbg18/b",
  "fbffff7g12/bffff7g11/77g46/7fffffffeg22/7ffffffeg16/defffffffffddg11/dg10/dffffff5g152",
  "/bffffffffdg20/bfdg22/dfffffddg15/bbdfffffffffbff9ffffdg35/dg33/17g10/efffffdg23/5ffff",
  "ffeffff8fffff7fffff8fffff55dfffffdg16/cg10/7g148/"]

/-- Packed bitset 90 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask90 : Nat := sunMask% [
  "g289/7777g12/7f7f7g10/57dff6665eg22/dfff5777f6f7f6f24ff2ff6ef2ffeeg10/5f57g15/eg21/dg1",
  "5/bg14/75ffff5d57ff3777fffdfbffffffff9fdfff7d7ffff7f7f9fffbff37fffffffffbfffbff3ffffff",
  "57fffffffff9ddbffd5f7ff3ffbfdf75g147/67fffff7g11/5g10/7dffffadg28/75fffff7ffff7g23/3df",
  "ffff5g22/3g155/7f6g14/d5g11/5g11/567ffdffefffffffffeg10/dd57fff6ffefcfffffffeg16/757g3",
  "20/5fdf7g15/df7fffffffffdfff9fdd7ffff5ff9fddg20/7ffdff1fff7f7fff7fffff7g10/77g21/dffff",
  "fd7ff5ff5g149/67fffff7ffffffff7ff7g20/3f7bfffffeffffffffeg13/66ff7ff3ff2ff6ffeff7g32/e",
  "f7fff3f73fffffff7f6e6fbf66ffffff7g15/7fffffe06fff6f7ffffceg15/777fffeeefffffff3f7f7fff",
  "ffffefffeffff77fbff7g10/eaefff677fffffffff77ff5c4fffffffff7fffffd5g16/06fffff9ffffdfeg",
  "10/cfffff77fffffffff0effff9fdg34/acfffff6ffffbdfffffffff76ffffbafebfbfffbfffff7g13/76f",
  "f7ff7f77g20/7f7ff7ff67ff7ffff7fff7f7fff7ffffefffffbfff3f7fffffffffaffbffef7g14/76667fb",
  "a6e3fffff3g26/351bfdfccg30/7g11/7fffffffff7bffbff5g10/c9bffe477ff7dfff4f60ffdfffefbbeg",
  "28/ddffff9cg16/8fffffdfffffeefffffffff8fffefffefffdfffeffbdfffbbg11/8cfeffddfffffffffc",
  "feffffffeg12/bffdg11/dfdffefffbffdfdfffbfabffffffffafbffffffffefffffecffbffbfffffeg11/",
  "9f9g32/effeffff5fffff6fffffffffdg13/5fffffdfffff7fffffdfbg21/efff6fffff2fefbf7g37/4fff",
  "ffdfff6fffffd5577fbf7fbfffffffd55g10/ddfffd153fff353bfdfdg16/77f7ffd577fffffffbbdg16/3",
  "53ffff57g16/577fffd73fffffff5f5f7fffffffdfff3g15/dfffff7f3g31/6f7f6f6fff2f4f5fefffffff",
  "cfffffff5f7fff5g11/dfbg13/cg151/eeffbfffffbffbg20/afeafffffbffbffag21/eeeffefffffeefff",
  "ffeeg10/bffffbbg12/eg17/efffff67ffbbf7g21/77g18/8g17/7ffff7dffd7ffff966g16/bf9ffbf7dff",
  "fffffffbfbffff77g10/66g18/bg27/51ffffefag21/dfffffffeg16/cefffffffffddg11/bg10/dffffff",
  "dg147/eefefbfffafdffdg20/98cceff9dfbffffbbffffffff8f9ffffdfffdccefffeffaf9acg13/efffd9",
  "g27/bffbfffeg290/"]

/-- Packed bitset 91 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask91 : Nat := sunMask% [
  "g289/7777ffffffff7fff7f7f7g10/57dff6665eg22/dfff5777f6f7f6f24ff2ff66f2ffeeg10/5757g15/",
  "eg21/dg15/bg14/75ffff5557ff3777fffdfbffffffff9fdfff757ffff7f7f9fffbff37fffffffffbfffbf",
  "f37fffff57fffffffff9ddbffd5f7ff3ffbfdf75g147/67fffff7g11/5g10/7dffffadg28/75fffff7ffff",
  "7g23/3dfffff5g22/3g155/7f6g14/d5g11/57g10/567ffdffefffffffffeg10/dd57fff6ffefcfffffffe",
  "g16/757g320/5fdf7g15/df7fffffffffdfff9fdd7ffff5ff9fddg20/7ffdff1fff7f7fff7fffff7g10/77",
  "g21/dfffffd7ff5ff5g149/67fffff7ffffffff7ff7g20/3f7bfffffeffffffffeg13/66ff7ff3ff2ff6ff",
  "eff7g32/ef7fff3f73fffffff7f6e6fbf66ffffff7g15/7fffff606fff6f7ffffceg15/777fffeeeffffff",
  "f3f7f7fffffffefffeffff77fbff7g10/eaefff677fffffffff77ff544fffffffff7fffff55g16/06fffff",
  "9ffffdfeg10/cfffff77fffffffff06ffff9fdg34/acfffff6ffffbdfffffffff76ffffbafebf3fffbffff",
  "f7g13/76ff7ff7f77g20/7f7ff7ff67ff7ffff7fff7f7fff7ffffefffffbfff3f7fffffffffaffbffef7g1",
  "4/76667fba6e3fffff3g26/351bfdfccg26/77ff7g11/7fffffffff7bffbff5g10/c9bffe477ff7dfff4f6",
  "0ffdfffefbbeg28/ddffff9cg16/8fffffdfffffeefffffffff8fffefffefffdfffeffbdfffbbg11/8cfef",
  "fddfffffffffcfeffffffeg12/bffdg11/dfdffefffbffdfdfffbfabffffffffafbffffffffefffffecffb",
  "ffbfffffeg11/9f9g32/effeffff5fffff6fffffffffdg13/5fffffdfffff7fffffdfbg21/6fff6fffff2f",
  "6fbf7g13/7g23/4fffffdfff6fffffd5577fbf7fbfffffffd55g10/ddfffd153fff353bfdfdg16/77f7ffd",
  "577fffffffbbdg16/353ffff57g16/577fffd73fffffff5f5f7fffffffdfff3g15/dfffff7f3g31/6f7f6f",
  "6fff2f4f5fefffffffcfffffff5f7fff5g11/dfbg13/cg151/eeffbfffffbffbg20/afeafffffbffbffag2",
  "1/eeeffefffffeefffffeeg10/bffffbbg12/eg17/efffff67ffbb77g21/77g18/8g15/7f7ffff7dffd7ff",
  "ff966g16/bf9ffbf7dfffffffffbfbffff77g10/66g18/bg27/51ffffefag21/dfffffffeg16/cefffffff",
  "ffddg11/bg10/dffffffdg147/eefefbfffafdffdg20/98cceff9dfbffffbbffffffff8f9ffffdfffdccef",
  "ffeffaf9acg13/efffd9g27/bffbfffeg290/"]

/-- Packed bitset 92 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask92 : Nat := sunMask% [
  "g289/7ff7g14/7g17/7ff7g30/7f6fff6f6fff6fffff7g16/5g327/77g17/dg47/5fffff7ffff7g23/7g18",
  "5/7g17/5g23/57fffdg25/7ffff7ffffeg347/7fff7g17/7g17/7g31/7fffff7fff7f7fff7g52/7g149/67",
  "g14/7ff7g20/7ffffffffeg26/7ff7g52/7ffffffff7ffefffff6g29/77g11/eg16/77g29/efffff7ffff7",
  "g17/77g10/7ff5d5g15/d5g23/dffffdg29/6fffffdfdg47/dfffffffff77g34/77fffff7g28/7ffffff7g",
  "49/7g16/777fff7g35/5dffdg62/7g26/ef7g87/eg53/effffffffeg15/dg31/eg20/efffffeg24/dfdg32",
  "/efffffff5g15/dg25/7g33/7fffff6g43/7fffffdfffeg149/5f7f7g35/7g31/6f7f6f6fff6fcf7g17/7f",
  "7fff7g27/cg233/eg61/77fffff7g59/7ffff7fffffffffdf7g23/7g17/7g12/7g46/5dffffffeg29/eg27",
  "/dg23/dffffffdg150/eg38/ddg23/dfffdfdfffffffffdfdg17/ddg325/"]

/-- Packed bitset 93 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask93 : Nat := sunMask% [
  "g289/77g16/7g12/5fdff77g32/7f6fff6f24ff2ffffffffeeg10/5fd7g15/eg52/7fffff7fffff3ff7g20",
  "/7ffffffff7f9fffbg13/bfffbff3g17/bffbffdffffffffbfdg150/67g17/7g16/bg36/7ffff7g23/3g29",
  "/bg173/7g59/6g12/eg17/dg357/bg35/7fffff3fffff7g20/7g29/7fffff7g149/77g17/7g20/3ffbffff",
  "feg23/6ff7ff3ff2ff6fffff7g51/efefbfeg30/bg11/deg21/efefffffffbg15/eg21/ebg20/5d4g15/dd",
  "g16/3ffffff9ffffdg29/0effffbg36/bcg22/6g34/77fffff7ff7g25/7g11/7fff7f7g18/7f7fffffffff",
  "efffffef7g14/76677fbaffffffff3g26/bdfbfffeg31/7g28/dg10/cdbg15/7fffffffefbbg35/9dg22/d",
  "ffffffefffffffffag15/effbdg16/ecfeffdg10/cfeg34/dfdg45/dfffffbg17/9f9g40/7g15/dg13/7g1",
  "1/7g33/7fffff2fffbf7g37/6fffffffffeffffff5f77g14/dg11/dfffff373fff37fbg21/7f7fff7f7g26",
  "/773ffff7g17/777ffff7bfffffffdfff7fffffffdfff3g23/bg31/6fff6f6fff6f4fffeg17/7g17/bg165",
  "/efffbfffffbffbg20/bffbg34/eg10/efffffeeg29/eg17/efffff67ffbg24/77g18/dg22/7fffd7ffff9",
  "67g16/bf9ffff7dfffffffffbfbffff77g10/67g18/bg27/5g29/dg24/dg10/ddg22/dffffffdg147/effe",
  "fbfffag61/dfffffffffaf9ag19/bg325/"]

/-- Packed bitset 94 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask94 : Nat := sunMask% [
  "g289/77g16/7g17/7g30/5ff7f6fff6f2eff2ff6ff3g14/5fdg81/3g19/dfff7ffffff7f7fbfffbg13/bff",
  "fbff3ffffff7g10/9fdbffd7g160/67g17/5g47/dfffff7ffff7g23/3dfffff5g178/7g17/5g23/57g29/7",
  "ffff6g30/dg321/7fff7g17/7g13/bg35/7fffff3fff7f7fff7g16/77g28/7fffff7g149/77g14/7ff7g20",
  "/7ffffffffeg23/7ff7ff3ff2ff7ffeg35/ef7fffff77g13/bg32/bg11/deg23/eg23/eg22/beg19/5d7g1",
  "5/d5g16/3ffffff9ffffdg18/7g10/2effff9g36/bg22/76ffffbfffffbfffbg19/7ffffff7ff7g25/7fff",
  "7fffffff7fff7g16/bg15/affbffef7g17/77g11/3g27/dfbfdfddg30/7g22/bfffffdg10/d9bfffffffff",
  "dffffff3ffffffffbg36/dg23/dg16/8g11/dfffeg20/effeffdg10/cg21/bg23/bg22/bg18/bg20/dfdg4",
  "0/7g15/dg25/7g33/6fffff2g43/7fffffffffeg149/7fff7fffffffdfff3g23/bg31/6fff6f6fff2fcg21",
  "/7g17/bg169/bg29/bg47/eefffffeg11/bg42/77ffbg44/dg22/7ffff7ffff967g16/bf9ffff7g10/bfbf",
  "fff77g10/77g18/bg27/5fffffffeg29/eg16/defffffffffdg23/dffffffdg147/effefbfffffdffdg20/",
  "bffffff9dg16/ef9ffffdfffdfdfffffffaf9adg17/dbg325/"]

/-- Packed bitset 95 in the quad geo8r06pos x certificate. -/
noncomputable def certificateQuadGeo8R06PosXMask95 : Nat := sunMask% [
  "g289/7ff7g12/7f7g17/7ff7eg29/7f6fff6f6fff6g22/57g326/77g17/5g47/dfffff7ffff7g53/7g173/",
  "7g23/5ffffdg23/dfdffff7ffefeg347/7g71/7fffff7fffff7g50/7g155/77g17/7g20/7ffffffffeg26/",
  "7ff7ff7ff6g59/eg35/eg11/eg47/eg43/5d5fffffffff7fffffddg16/7ffffffdffffdg29/6fffffdfdg4",
  "7/dg10/7g20/7g13/77ff7ff7g28/7ffffff7ffffffff7f7g18/7f7g17/7g14/7f77g12/7g27/5fffdfddg",
  "59/dg28/7fffffffeg79/eg53/eg24/dg52/efffffeg24/dfdg40/5g15/dg25/7fffffdg27/7fffff6g43/",
  "7fffffdfffeg149/5f5f7fffffffdg27/7g31/6f7f6f6fff6fcf5feg15/5f7fff7g27/cg295/7g48/dg22/",
  "7fffffffffdf7g23/7dg16/7g59/5g65/dg23/dffffffdg150/efffffeg61/dfffffffffefdg15/eg330/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R06PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R06PosXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R06PosXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R06PosXMask3
private noncomputable def m2c0 : Nat := certificateQuadGeo8R06PosXMask4
private noncomputable def m3 : Nat := certificateQuadGeo8R06PosXMask5
private noncomputable def m4 : Nat := certificateQuadGeo8R06PosXMask6
private noncomputable def m5 : Nat := certificateQuadGeo8R06PosXMask7
private noncomputable def m6 : Nat := certificateQuadGeo8R06PosXMask8
private noncomputable def m7 : Nat := certificateQuadGeo8R06PosXMask9
private noncomputable def m7c0 : Nat := certificateQuadGeo8R06PosXMask10
private noncomputable def m8 : Nat := certificateQuadGeo8R06PosXMask11
private noncomputable def m9 : Nat := certificateQuadGeo8R06PosXMask12
private noncomputable def m10 : Nat := certificateQuadGeo8R06PosXMask13
private noncomputable def m11 : Nat := certificateQuadGeo8R06PosXMask14
private noncomputable def m12 : Nat := certificateQuadGeo8R06PosXMask15
private noncomputable def m12c0 : Nat := certificateQuadGeo8R06PosXMask16
private noncomputable def m13 : Nat := certificateQuadGeo8R06PosXMask17
private noncomputable def m14 : Nat := certificateQuadGeo8R06PosXMask18
private noncomputable def m15 : Nat := certificateQuadGeo8R06PosXMask19
private noncomputable def m16 : Nat := certificateQuadGeo8R06PosXMask20
private noncomputable def m17 : Nat := certificateQuadGeo8R06PosXMask21
private noncomputable def m18 : Nat := certificateQuadGeo8R06PosXMask22
private noncomputable def m19 : Nat := certificateQuadGeo8R06PosXMask23
private noncomputable def m20 : Nat := certificateQuadGeo8R06PosXMask24
private noncomputable def m21 : Nat := certificateQuadGeo8R06PosXMask25
private noncomputable def m22 : Nat := certificateQuadGeo8R06PosXMask26
private noncomputable def m22c0 : Nat := certificateQuadGeo8R06PosXMask27
private noncomputable def m23 : Nat := certificateQuadGeo8R06PosXMask28
private noncomputable def m24 : Nat := certificateQuadGeo8R06PosXMask29
private noncomputable def m25 : Nat := certificateQuadGeo8R06PosXMask30
private noncomputable def m26 : Nat := certificateQuadGeo8R06PosXMask31
private noncomputable def m27 : Nat := certificateQuadGeo8R06PosXMask32
private noncomputable def m28 : Nat := certificateQuadGeo8R06PosXMask33
private noncomputable def m29 : Nat := certificateQuadGeo8R06PosXMask34
private noncomputable def m30 : Nat := certificateQuadGeo8R06PosXMask35
private noncomputable def m31 : Nat := certificateQuadGeo8R06PosXMask36
private noncomputable def m32 : Nat := certificateQuadGeo8R06PosXMask37
private noncomputable def m33 : Nat := certificateQuadGeo8R06PosXMask38
private noncomputable def m34 : Nat := certificateQuadGeo8R06PosXMask39
private noncomputable def m35 : Nat := certificateQuadGeo8R06PosXMask40
private noncomputable def m36 : Nat := certificateQuadGeo8R06PosXMask41
private noncomputable def m37 : Nat := certificateQuadGeo8R06PosXMask42
private noncomputable def m38 : Nat := certificateQuadGeo8R06PosXMask43
private noncomputable def m39 : Nat := certificateQuadGeo8R06PosXMask44
private noncomputable def m40 : Nat := certificateQuadGeo8R06PosXMask45
private noncomputable def m41 : Nat := certificateQuadGeo8R06PosXMask46
private noncomputable def m42 : Nat := certificateQuadGeo8R06PosXMask47
private noncomputable def m43 : Nat := certificateQuadGeo8R06PosXMask48
private noncomputable def m43c0 : Nat := certificateQuadGeo8R06PosXMask49
private noncomputable def m44 : Nat := certificateQuadGeo8R06PosXMask50
private noncomputable def m45 : Nat := certificateQuadGeo8R06PosXMask51
private noncomputable def m46 : Nat := certificateQuadGeo8R06PosXMask52
private noncomputable def m47 : Nat := certificateQuadGeo8R06PosXMask53
private noncomputable def m48 : Nat := certificateQuadGeo8R06PosXMask54
private noncomputable def m49 : Nat := certificateQuadGeo8R06PosXMask55
private noncomputable def m50 : Nat := certificateQuadGeo8R06PosXMask56
private noncomputable def m51 : Nat := certificateQuadGeo8R06PosXMask57
private noncomputable def m52 : Nat := certificateQuadGeo8R06PosXMask58
private noncomputable def m53 : Nat := certificateQuadGeo8R06PosXMask59
private noncomputable def m54 : Nat := certificateQuadGeo8R06PosXMask60
private noncomputable def m55 : Nat := certificateQuadGeo8R06PosXMask61
private noncomputable def m56 : Nat := certificateQuadGeo8R06PosXMask62
private noncomputable def m57 : Nat := certificateQuadGeo8R06PosXMask63
private noncomputable def m58 : Nat := certificateQuadGeo8R06PosXMask64
private noncomputable def m59 : Nat := certificateQuadGeo8R06PosXMask65
private noncomputable def m60 : Nat := certificateQuadGeo8R06PosXMask66
private noncomputable def m61 : Nat := certificateQuadGeo8R06PosXMask67
private noncomputable def m62 : Nat := certificateQuadGeo8R06PosXMask68
private noncomputable def m63 : Nat := certificateQuadGeo8R06PosXMask69
private noncomputable def m64 : Nat := certificateQuadGeo8R06PosXMask70
private noncomputable def m64c0 : Nat := certificateQuadGeo8R06PosXMask71
private noncomputable def m64c450 : Nat := certificateQuadGeo8R06PosXMask72
private noncomputable def m65 : Nat := certificateQuadGeo8R06PosXMask73
private noncomputable def m66 : Nat := certificateQuadGeo8R06PosXMask74
private noncomputable def m67 : Nat := certificateQuadGeo8R06PosXMask75
private noncomputable def m68 : Nat := certificateQuadGeo8R06PosXMask76
private noncomputable def m69 : Nat := certificateQuadGeo8R06PosXMask77
private noncomputable def m70 : Nat := certificateQuadGeo8R06PosXMask78
private noncomputable def m70c0 : Nat := certificateQuadGeo8R06PosXMask79
private noncomputable def m71 : Nat := certificateQuadGeo8R06PosXMask80
private noncomputable def m72 : Nat := certificateQuadGeo8R06PosXMask81
private noncomputable def m73 : Nat := certificateQuadGeo8R06PosXMask82
private noncomputable def m74 : Nat := certificateQuadGeo8R06PosXMask83
private noncomputable def m75 : Nat := certificateQuadGeo8R06PosXMask84
private noncomputable def m75c0 : Nat := certificateQuadGeo8R06PosXMask85
private noncomputable def m76 : Nat := certificateQuadGeo8R06PosXMask86
private noncomputable def m77 : Nat := certificateQuadGeo8R06PosXMask87
private noncomputable def m78 : Nat := certificateQuadGeo8R06PosXMask88
private noncomputable def m79 : Nat := certificateQuadGeo8R06PosXMask89
private noncomputable def m80 : Nat := certificateQuadGeo8R06PosXMask90
private noncomputable def m80c0 : Nat := certificateQuadGeo8R06PosXMask91
private noncomputable def m81 : Nat := certificateQuadGeo8R06PosXMask92
private noncomputable def m82 : Nat := certificateQuadGeo8R06PosXMask93
private noncomputable def m83 : Nat := certificateQuadGeo8R06PosXMask94
private noncomputable def m84 : Nat := certificateQuadGeo8R06PosXMask95

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [34312, 37518, 26650, 34509, 301599, 269865, 69687, 48464, 10049, 44726, 10030, 43615, 63108,
    26955, 124436, 161377, 78932, 69361, 260704, 241169, 136210, 205444, 298922, 53418, 139071,
    94190, 128504, 285985, 161263, 53451, 111567, 68310, 34616, 34451, 279565, 49242, 220097,
    100791, 139336, 38949, 42760, 34696, 142067, 27296, 293777, 45347, 94269, 94278, 311437, 745,
    330329, 27646, 195221, 63984, 298969, 320568, 103169, 260809, 199535, 10771, 39210, 39192,
    115608, 236290, 53565, 210889, 49336, 107899, 53473, 94980, 95454, 80484, 53962, 71510,
    266655, 147439, 53691, 361609, 80206, 222502, 335146, 104135, 169579, 179933, 222461, 287353,
    35268, 80263, 53859, 12071, 3743, 222014, 45297, 109444, 11204, 27538, 123147, 168451, 70709,
    286168, 217618, 35295, 27833, 37925, 157920, 69376, 39456, 94895, 267937, 308868, 28499,
    158032, 199762, 802, 179056, 266568, 49482, 79674, 136428, 294038, 1662, 260859, 361418,
    247829, 330148, 158370, 11435, 64749, 27689, 34837, 1282, 205849, 163080, 70585, 64761, 70798,
    44050, 128733, 162039, 161526, 112334, 158934, 104097, 311098, 128747, 158953, 1169, 115860,
    158089, 115762, 303710, 103286, 53825, 268249, 38961, 1750, 95005, 35116, 28387, 28442, 80558,
    1117, 320581, 112530, 39648, 1733, 11058, 44036, 233645, 269915, 299133, 44773, 2284, 188416,
    379423, 344042, 320064, 280449, 13935, 151158, 180027, 35599, 240431, 30957, 105308, 105325,
    218177, 28737, 200004, 28762, 189656, 198496, 29484, 12393, 180445, 211086, 39930, 176863,
    81144, 14751, 281658, 364397, 13709, 288105, 2696, 236104, 151311, 159065, 30885, 340053,
    2134, 13952, 221152, 266991, 360463, 2924, 30907, 280936, 13130, 30912, 269675, 30967, 105337,
    101437, 142295, 109771, 81562, 147253, 209430, 407903, 116121, 288086, 140122, 188309, 256038,
    193963, 294052, 112604, 206247, 239758, 197567, 200884, 130376, 285488, 42895, 312062, 125712,
    81129, 353858, 52972, 103613, 179334, 176029, 164011, 325032, 82903, 322239, 198236, 200177,
    239790, 169680, 29671, 187745, 201098, 127783, 71847, 186921, 291561, 82239, 14079, 170193,
    40685, 82411, 317604, 13291, 96610, 13346, 130054, 291355, 40137, 123686, 326523, 226604,
    262342, 290908, 187155, 130765, 3051, 170014, 102073, 82603, 96797, 128703, 129203, 278162,
    418601, 83550, 55077, 36485, 175937, 166364, 125911, 113306, 113367, 229617, 44356, 313147,
    62089, 143740, 101252, 68575, 85599, 142203, 211627, 96231, 29429, 67087, 12725, 49736,
    200114, 2012, 346718, 320655, 126060, 291638, 303993, 266964, 322345, 199912, 284715, 255666,
    101827, 82422, 241125, 371565, 80823, 95914, 381185, 253546, 136502, 140296, 130564, 143154,
    73178, 294527, 163424, 152271, 167125, 130630, 109835, 117522, 72306, 282540, 302339, 143868,
    131739, 31206, 97756, 190082, 339678, 212296, 290924, 291650, 137192, 220544, 229916, 228369,
    149183, 304324, 42820, 176124, 319376, 65120, 97890, 140414, 53096, 320667, 244331, 153263,
    4302, 140788, 278013, 383532, 236879, 188482, 206635, 111592, 137404, 3225, 180704, 310498,
    4606, 170952, 159429, 118127, 113391, 144082, 40372, 4838, 66599, 147817, 193815, 267127,
    132198, 82726, 83758, 370727, 162017, 255957, 206733, 153381, 178153, 368900, 110332, 211045,
    137621, 29218, 104729, 164792, 294403, 294738, 74256, 255548, 242387, 266885, 236494, 212153,
    104850, 95773, 164072, 101387, 54529, 158182, 168538, 12582, 223321, 96677, 46894, 124689,
    179463, 50645, 278067, 226870, 16522, 151620, 212237, 250428, 282546, 130701, 143222]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [228360, 311608, 137161, 389549, 72396, 304753, 50745, 115072, 348515, 262078, 50847, 163204,
    102152, 102187, 101464, 67496, 186011, 153294, 187793, 247131, 248973, 343699, 149959, 117038,
    113294, 309093, 117826, 85698, 46509, 168660, 271605, 67064, 51066, 195720, 17186, 190427,
    291694, 153351, 56446, 139127, 36676, 181129, 369548, 40401, 188374, 144321, 212648, 177444,
    343457, 98254, 178212, 304950, 327318, 140955, 206750, 299990, 97055, 331411, 186439, 97083,
    228402, 206112, 97129, 72670, 38522, 143669, 16265, 3637, 220878, 340102, 31947, 309259,
    84262, 3684, 102356, 150128, 29333, 36103, 198664, 54216, 209096, 130040, 229883, 220519,
    170267, 249588, 105440, 40837, 152427, 36544, 370712, 4503, 16966, 117067, 389169, 4740,
    168649, 55909, 181072, 335663, 300699, 67300, 56069, 147524, 31647, 85136, 201388, 102270,
    14638, 262197, 18099, 175991, 218469, 31786, 208236, 370690, 201469, 17734, 30637, 326505,
    103874, 365523, 144592, 85922, 137717, 418669, 392058, 293311, 380317, 288412, 380137, 364146,
    86067, 295295, 113664, 181963, 190770, 273925, 144761, 330019, 295305, 390781, 133008, 320223,
    273979, 133059, 341272, 408296, 234012, 197811, 226979, 352162, 86367, 383556, 198848, 262648,
    343769, 335750, 198869, 305214, 230219, 404110, 244557, 247294, 335826, 400991, 148063,
    305285, 315814, 392653, 223858, 405819, 145107, 145163, 113872, 428585, 230397, 295549, 6051,
    300877, 287528, 309434, 300889, 69119, 374267, 6208, 213439, 344468, 145369, 408509, 313345,
    407686, 244818, 182285, 258637, 6333, 405533, 57065, 262997, 269020, 256400, 148154, 198923,
    87012, 319693, 230555, 269047, 430506, 243246, 87464, 36955, 383797, 202610, 375658, 418743,
    224200, 146136, 207170, 110592, 208339, 310835, 41553, 358134, 118906, 302725, 371934, 389499,
    242568, 369797, 138198, 182825, 74606, 371284, 346841, 224327, 224348, 367567, 274832, 323470,
    327830, 426809, 172258, 327853, 368970, 355842, 230979, 167742, 263687, 296403, 411973,
    313555, 327880, 255470, 57825, 418753, 159738, 358237, 153925, 7002, 387748, 423700, 429439,
    338423, 57983, 167771, 166508, 224686, 99039, 331153, 352677, 397616, 275006, 348085, 154180,
    7212, 275075, 428792, 430527, 275103, 346082, 88329, 285807, 88355, 360605, 231232, 338620,
    321327, 7394, 317169, 355948, 296639, 365958, 418820, 296678, 364654, 388041, 397752, 88697,
    58324, 287099, 231392, 231408, 418839, 407744, 395260, 183393, 413883, 168713, 418863, 418103,
    410236, 412128, 220271, 357019, 51417, 263940, 380116, 383904, 224815, 334736, 172897, 406825,
    177709, 22080, 224912, 289212, 229191, 203092, 291907, 418891, 22201, 318417, 386302, 196996,
    395345, 399821, 390117, 411034, 109100, 168729, 155006, 222119, 279949, 306708, 372966,
    198001, 219332, 89518, 395377, 361359, 22412, 120229, 89576, 374355, 418900, 418916, 409058,
    22691, 332816, 403449, 249911, 215179, 406629, 428471, 428259, 197089, 365006, 173585, 241572,
    321006, 22889, 339203, 401485, 379591, 332917, 307005, 215336, 336342, 173727, 370938, 329809,
    23138, 418970, 238217, 388638, 419804, 8596, 23236, 391906, 409577, 337750, 372320, 393946,
    210273, 173945, 367939, 23395, 285191, 163302, 231980, 339241, 192805, 370046, 23472, 386564,
    215625, 232011, 373141, 203594, 23595, 419032, 410409, 425735, 60010, 9077, 60055, 9141,
    307316, 307332, 178890, 409173, 378413, 297352, 307357, 386474, 391944, 379835, 264660,
    297413, 160055, 215847, 269318, 33578, 280201, 186570, 186292, 339361, 187463, 156265, 178702,
    227480, 339442, 165437, 321145, 179821, 303474, 388676, 184791, 427222, 121396]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [156332, 24145, 400800, 156380, 184832, 193210, 419542, 264902, 216092, 91342, 265003, 361914,
    339583, 349817, 232476, 156588, 286525, 359471, 315630, 307797, 365055, 347787, 9808, 184956,
    361212, 225645, 9918, 204398, 384274, 114774, 77491, 410574, 246469, 430534, 321591, 421229,
    324541, 420779, 138215, 349906, 377783, 24764, 91835, 289716, 185073, 403038, 216435, 216460,
    377465, 124272, 121898, 121919, 174828, 51923, 111122, 156812, 302249, 330696, 246579, 156902,
    409715, 232719, 404654, 146412, 265359, 329200, 371240, 174913, 219768, 336884, 345664,
    258972, 308032, 284335, 278843, 301378, 78156, 232766, 78162, 47967, 399425, 298153, 308136,
    326271, 227632, 277195, 301392, 314575, 185192, 25353, 49068, 254257, 336964, 134935, 47994,
    318995, 382511, 292115, 411990, 424170, 399469, 291192, 260623, 252571, 378682, 252584,
    345933, 406392, 418639, 374510, 388014, 329383, 354321, 373371, 343014, 330848, 217177,
    417376, 359259, 61253, 412694, 141842, 419181, 333572, 205032, 303606, 226218, 416221, 338021,
    52474, 52485, 373440, 176915, 430547, 217309, 160547, 162988, 61426, 217313, 363755, 34281,
    337130, 205226, 391166, 373462, 26404, 233472, 427653, 26433, 175617, 26455, 389092, 122979,
    42511, 185717, 266281, 205349, 308836]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, 1, 1) (0, 1, 1)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2c0 : List Nat :=
  [39, 26603, 9994, 93983, 127252, 48, 160676, 69, 93965, 93922, 43577, 10009, 69657, 260649,
    10069, 26923, 69848, 26803, 100662, 52688, 42532, 78813, 69829, 26984, 129695, 106977, 34639,
    45718, 10139, 64036, 109179, 79079, 34479, 10352, 100751, 79100, 299006, 163749, 94428, 69672,
    10401, 27126, 66376, 100720, 260747, 106995, 125511, 64687, 34568, 104332, 100695, 34678,
    42548, 266459, 10336, 460, 180170, 46052, 139843, 94574, 46126, 39046, 236088, 375423, 107841,
    45910, 285632, 70884, 28558, 49949, 199345, 315688, 35139, 300293, 260770, 94509, 12313,
    70996, 103382, 222182, 360373, 220131, 169529, 158065, 79887, 70113, 280320, 45867, 53597,
    28134, 208707, 39590, 10599, 189253, 193432, 211459, 139345, 61780, 43944, 114900, 272409,
    147198, 150329, 375973, 104746, 12229, 101578, 11591, 166954, 576, 104524, 94935, 272293,
    248593, 161291, 107805, 293836, 294006, 64797, 136404, 95136, 293884, 158400, 1673, 1720,
    3721, 150941, 114919, 11792, 64735, 69856, 317030, 236142, 28469, 294026, 104542, 377869,
    1404, 195353, 71097, 208759, 12164, 54036, 11174, 190330, 304156, 294126, 378053, 12894,
    35891, 68368, 12144, 1408, 10930, 28238, 68521, 80421, 61809, 260905, 11538, 170653, 36054,
    30750, 357744, 38232, 185842, 311130, 162049, 400363, 223265, 14953, 201701, 236633, 107432,
    153246, 131968, 55096, 181485, 54705, 132770, 107767, 28078, 150790, 129934, 49913, 97341,
    140098, 158270, 112561, 293890, 11250, 150610, 267669, 28567, 1692, 280361, 267643, 188404,
    169822, 13471, 220795, 101666, 194026, 286925, 253964, 189197, 67365, 2723, 249721, 101796,
    211854, 187689, 180368, 236571, 261194, 2945, 187603, 261370, 351864, 292447, 95899, 140245,
    13266, 181288, 81587, 200389, 81604, 304103, 74339, 261594, 14346, 16499, 273380, 117615,
    115054, 239858, 304736, 83331, 128900, 65061, 50912, 343415, 15269, 113244, 272937, 5467,
    31390, 4545, 55179, 201313, 159456, 300660, 98116, 101484, 43271, 45588, 51197, 153553, 63801,
    364113, 337380, 116603, 112880, 260876, 28209, 161516, 53796, 272350, 115826, 71076, 288066,
    375260, 170679, 193972, 12367, 142899, 2487, 140092, 127518, 377553, 223537, 14767, 206423,
    36247, 127431, 187090, 96395, 107335, 350420, 226791, 408602, 176944, 62281, 164088, 65036,
    312888, 81454, 235737, 175895, 130021, 81524, 348608, 72109, 80857, 49701, 31082, 180648,
    137066, 96690, 117497, 239666, 137098, 147652, 160964, 378836, 278095, 244045, 299266, 164530,
    233758, 73372, 279624, 46458, 340994, 72416, 4227, 46947, 329650, 163226, 84757, 4465, 132008,
    5509, 105068, 209263, 268694, 85769, 3375, 270580, 252896, 295064, 85776, 36625, 288228,
    40395, 333765, 110338, 261486, 249750, 97168, 82780, 200705, 43322, 85505, 85521, 85550,
    200754, 50376, 50391, 348753, 230067, 190584, 137767, 86022, 196734, 250906, 374656, 373596,
    408686, 398678, 315149, 239986, 108521, 368412, 417777, 57151, 430563, 110539, 182640, 315326,
    313487, 397463, 269076, 263628, 393036, 182930, 228619, 75210, 425835, 389961, 306257, 318263,
    346335, 110696, 75271, 187235, 411406, 251764, 345024, 172536, 345064, 423512, 367730, 367759,
    417726, 263874, 245480, 263897, 365974, 256932, 395274, 412127, 21674, 364703, 249846, 159908,
    214926, 423552, 306885, 237914, 89919, 366167, 319793, 102732, 418937, 406895, 120911, 186992,
    280605, 264549, 379252, 250045, 174258, 430591, 297807, 401665, 156699, 413958, 353455,
    307966, 51942, 92116, 24987, 358919, 257870, 363551, 216684, 407923, 398436, 419100]
private theorem eq2c0 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 3, 3) (0, 1, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [299936, 226064, 188076, 292100, 317357, 246802, 289807, 185292, 92624, 61024, 241932, 363795,
    383451, 185573, 136121, 147033, 266212, 147060, 104031]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 3, 3) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 3, 3) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [49212, 48221, 43539, 26662, 26678, 114814, 66925, 103054, 63067, 44568, 235248, 10484, 94341,
    473, 195203, 127372, 157859, 317577, 136229, 248820, 272169, 227840, 123054, 10226, 64512,
    27295, 27325, 298955, 686, 80602, 179237, 235272, 70149, 70939, 96111, 35222, 300563, 49981,
    150525, 189132, 303901, 158461, 373559, 123651, 132236, 10090, 125525, 150372, 310147, 280310,
    70665, 129893, 140330, 101620, 49994, 28417, 97492, 177278, 185829, 273303, 399622, 64191,
    259249, 151592, 31095, 181317, 123748, 237123, 195439, 175962, 337631, 294633, 196236, 288119,
    107536, 331720, 68816, 362870, 124152, 401268, 306388, 330487, 419581, 328275, 407303, 358843,
    78221, 386972, 375916, 412031]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [48221, 43539, 114814, 66925, 63067, 235248, 10484, 114, 66908, 103054, 69889, 284606, 43847,
    27325, 127372, 10201, 169403, 123054, 125525, 63148, 557, 28289, 188155, 11406, 136229,
    178927, 64512, 53526, 10925, 280310, 125789, 129462, 107260, 70443, 160716, 27503, 70182, 686,
    150882, 272169, 222543, 163118, 150289, 279879, 80583, 35222, 48925, 36036, 43770, 266678,
    158461, 123651, 280808, 68816, 107827, 27195, 303805, 79705, 35936, 101213, 101553, 140304,
    123214, 1825, 199538, 104471, 193907, 96167, 2519, 261541, 304235, 29687, 64191, 255323,
    137132, 123748, 73597, 175962, 218348, 109878, 256103, 18079, 281062, 124560, 295144, 98685,
    249653, 354001, 422896, 7299, 401268, 306388, 328275, 89774, 360802, 106542, 428601, 9320,
    321079, 225700, 161141, 301326, 78221, 386972, 302894]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [114814, 66925, 235248, 66908, 10484, 103054, 49292, 114, 69889, 11391, 129679, 157859, 43847,
    127372, 123063, 473, 208486, 125525, 300563, 272169, 317576, 10201, 136229, 780, 557, 80602,
    107260, 70463, 10226, 235272, 27503, 280310, 129462, 10038, 147104, 70182, 53526, 686, 293945,
    94656, 179237, 189132, 48978, 107827, 272392, 272090, 12138, 70939, 35222, 150882, 151021,
    193465, 48925, 101628, 42874, 303901, 178773, 158461, 64191, 169946, 123651, 72240, 290829,
    68816, 281600, 303805, 70665, 79705, 35936, 101213, 96111, 28513, 28083, 79617, 140330, 28691,
    80453, 129828, 96167, 97383, 200853, 81768, 344235, 101325, 261541, 177278, 163118, 206491,
    273303, 373559, 301797, 255323, 330791, 280376, 113119, 181313, 280808, 143194, 137132,
    123380, 123748, 43211, 31278, 381010, 322019, 4674, 151831, 212755, 288119, 181091, 107536,
    51081, 256103, 18079, 124560, 295144, 405786, 430598, 420883, 228643, 235312, 401268, 119674,
    33265, 419581, 89774, 382133, 428601, 203479, 321079, 161141, 301326, 217430]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [49212, 48221, 43539, 26662, 26678, 63067, 103054, 44568, 66908, 235248, 136229, 94341, 48112,
    195203, 115413, 10422, 79386, 63148, 107827, 10925, 272169, 11925, 27759, 123054, 178927,
    64512, 27325, 686, 10503, 227840, 255323, 235272, 69799, 150289, 70182, 279879, 302489,
    280310, 64778, 70665, 35222, 147221, 123214, 52865, 36036, 49981, 49994, 150525, 223262,
    123651, 109878, 132236, 68816, 10090, 125525, 310147, 281600, 267657, 80583, 28513, 136935,
    129893, 1825, 95014, 140330, 101620, 260893, 28417, 104471, 124651, 359973, 273303, 151592,
    31095, 84468, 74400, 237123, 195439, 83562, 175962, 337631, 132272, 331720, 18079, 281062,
    124560, 228643, 124152, 306388, 328275, 407303, 321079, 358843, 78221, 403903, 326588, 375916,
    147005, 412031]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [26603, 43539, 114814, 93922, 43577, 93965, 69657, 193314, 180176, 26802, 66925, 78813, 66908,
    37605, 10352, 34479, 123078, 42549, 193356, 78969, 107767, 178927, 100720, 34639, 46034,
    106995, 27089, 49320, 79161, 260747, 94432, 26923, 460, 557, 43847, 310421, 26861, 27039,
    169403, 61592, 69799, 34568, 38806, 142044, 107827, 34678, 66376, 37674, 180170, 100695, 254,
    139843, 233557, 64058, 70064, 27503, 79887, 285632, 10925, 94574, 34904, 208707, 11967,
    148963, 53815, 208486, 283, 260770, 128707, 104471, 63148, 10599, 402485, 10909, 317031,
    319310, 299042, 188155, 360375, 94751, 70403, 61576, 189457, 272250, 79329, 293885, 11353,
    317092, 175794, 576, 282329, 39046, 406952, 70443, 115413, 107841, 27195, 303805, 150329,
    373912, 249578, 53597, 95241, 48925, 114900, 139958, 158079, 70182, 294026, 12138, 261022,
    1150, 80429, 95209, 53526, 260922, 101213, 136404, 11951, 107260, 79705, 299116, 63282, 71097,
    61780, 61809, 1673, 28558, 280398, 28289, 199653, 100942, 53945, 35936, 64797, 163798, 150882,
    272350, 80453, 74276, 36036, 169238, 267657, 266628, 95136, 112548, 61726, 1825, 11250, 54036,
    107054, 149034, 124633, 180921, 304736, 39839, 161627, 28070, 104542, 158209, 68368, 12229,
    80573, 10930, 1161, 150618, 1694, 44793, 11526, 136516, 301869, 96167, 220795, 2466, 206383,
    158461, 163907, 304687, 38232, 189197, 151451, 163118, 71325, 162049, 269615, 17803, 128683,
    151391, 111886, 131636, 278100, 178273, 102050, 233758, 286691, 132440, 31849, 113511, 150123,
    5292, 150790, 377869, 136935, 104432, 95352, 1404, 35960, 97341, 79625, 124925, 79546, 200795,
    2361, 29455, 170679, 101666, 170135, 2519, 211063, 29488, 229422, 110026, 123299, 2574,
    299373, 261541, 2680, 233616, 71729, 186676, 64191, 73020, 54920, 130000, 128659, 29798,
    46391, 50585, 181288, 130021, 255323, 12502, 200346, 304298, 195407, 131617, 176108, 44243,
    105420, 178267, 117615, 290073, 85661, 163458, 40212, 170068, 237123, 351910, 181407, 4225,
    83519, 343415, 137284, 16819, 83562, 5450, 218033, 85733, 161997, 159502, 98105, 295064,
    36625, 220186, 82742, 31582, 259072, 333765, 281062, 343880, 309059, 46624, 211162, 63786,
    294701, 223445, 65723, 299599, 392927, 199976, 140539, 103832, 61984, 139539, 181743, 181623,
    84115, 18151, 84149, 131364, 229091, 62531, 304655, 227886, 168968, 142822, 100909, 1254,
    53840, 260876, 27951, 163821, 243687, 223126, 46155, 14726, 147303, 12367, 181245, 200874,
    116142, 272575, 272712, 81768, 301873, 201023, 321290, 107335, 29644, 54404, 13047, 226791,
    108929, 82189, 400363, 292311, 13258, 29817, 268569, 65332, 348608, 261114, 103442, 130527,
    159177, 143782, 72276, 31183, 160964, 147670, 236779, 393646, 378836, 278095, 159232, 102033,
    15127, 244045, 299266, 107471, 5363, 311616, 128900, 96811, 152411, 143347, 176150, 181421,
    223428, 374604, 74492, 73597, 365416, 55096, 262124, 84757, 187171, 313073, 369146, 15286,
    130897, 137384, 31391, 4545, 167173, 261643, 113334, 159456, 53136, 147793, 30155, 304852,
    250520, 149274, 178342, 109878, 151898, 259747, 252896, 85776, 218407, 43271, 365474, 164718,
    230051, 85184, 83963, 179623, 14671, 55443, 84070, 84093, 201413, 317813, 18124, 45588,
    110338, 178801, 144488, 250577, 82780, 385436, 261896, 85550, 84239, 124560, 305087, 295144,
    268739, 250906, 247268, 212976, 405795, 282910, 213153, 133223, 108495, 221584, 249653,
    267983, 86976, 145562, 19442, 241519, 110539, 87137, 309632, 118779, 32433, 256552]
private theorem eq7c0 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 1, 1) (0, 1, 1) c7c0
  = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat :=
  [315327, 313487, 352490, 365866, 419743, 194679, 6813, 331474, 32581, 20661, 269078, 415124,
    182930, 129233, 303403, 354450, 346314, 75210, 124152, 422896, 430608, 256782, 251699, 419476,
    263751, 401268, 345024, 154376, 301085, 367730, 263897, 357395, 315364, 291848, 363068,
    338752, 267479, 33066, 21971, 214621, 192179, 341864, 99132, 412761, 58953, 219299, 154914,
    371427, 154979, 166182, 214926, 125061, 215015, 415512, 76050, 264308, 264335, 195639, 22822,
    106542, 89919, 309908, 129049, 316495, 250045, 328707, 380060, 379289, 9320, 361060, 328787,
    321079, 9442, 391953, 373180, 156215, 345578, 51763, 23992, 121333, 193159, 193182, 24126,
    47766, 430632, 9559, 24204, 186306, 430591, 33805, 60628, 216235, 314386, 77422, 374369,
    47831, 161141, 363440, 307907, 331261, 134403, 353455, 285261, 276976, 156820, 403720, 259933,
    308005, 24987, 129439, 278814, 382418, 176636, 391084, 382453, 252361, 415007, 373714, 265492,
    419112, 78303, 240258, 240571, 430644, 247629, 366623, 138318, 430662, 385960, 92730, 232955,
    207846, 61024, 398607, 135158, 122486, 351500, 377201, 410670, 126910, 135870, 419563, 368287,
    343099, 423614, 302894, 363795, 383451, 205279, 185573, 138695, 421252, 106930, 359677,
    371878, 160670]
private theorem eq7c450 : m7c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 1, 1) (0, 1, 1)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 1, 1) (0, 1, 1) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat :=
  [39, 48, 48221, 69, 157743, 160676, 10009, 10484, 10069, 64036, 69829, 260649, 114, 94428,
    127372, 235273, 79100, 27126, 69848, 163749, 129695, 69889, 69672, 385410, 100754, 61671,
    284606, 100751, 64686, 45910, 64735, 106977, 157776, 129462, 208787, 147198, 64512, 303756,
    27517, 293836, 52881, 11792, 160716, 34530, 69856, 104524, 220380, 375973, 68521, 287985,
    300293, 45718, 79079, 272293, 236142, 280320, 95317, 35891, 123214, 125789, 70996, 49949,
    1720, 28134, 70649, 243506, 188404, 357744, 2723, 127553, 223102, 125511, 104746, 28469,
    12315, 46126, 44080, 280353, 43960, 169529, 193907, 97621, 81604, 273380, 293278, 262091,
    18079, 228309, 112880, 79689, 294006, 140304, 195353, 53796, 293890, 12164, 28567, 260905,
    43770, 114915, 200853, 158505, 249721, 250290, 294441, 338088, 176944, 187603, 164086, 261370,
    97594, 81454, 40125, 236633, 81524, 72109, 103732, 272104, 161838, 81587, 14310, 169971,
    107432, 279616, 46947, 50912, 329660, 185994, 113244, 117041, 241389, 55171, 270580, 256103,
    242455, 4940, 54705, 51197, 97168, 43322, 85521, 149089, 364113, 50376, 337380, 138882,
    137767, 374656, 408686, 398678, 18869, 98701, 239986, 393905, 182640, 397463, 393036, 248376,
    357608, 99007, 199319, 306388, 361780, 257205, 225119, 174258, 415539, 398436, 299936, 386972,
    92667, 254275, 226341, 147041, 217453]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [39, 298902, 63948, 34325, 157743, 26685, 34353, 334, 314908, 94430, 128572, 94012, 10069,
    150253, 94022, 69849, 103059, 45789, 39276, 69889, 43699, 63101, 94119, 79386, 80022, 147196,
    268030, 94456, 53439, 303756, 208114, 64686, 211444, 220380, 270730, 94232, 187743, 235273,
    272228, 52881, 287364, 111504, 193444, 10530, 28540, 123214, 70368, 300293, 316016, 73027,
    280320, 35006, 64779, 28465, 70674, 269623, 129532, 150814, 64892, 293891, 158132, 71018,
    95558, 79804, 127418, 28728, 70264, 335519, 71157, 123577, 211793, 163845, 290128, 29763,
    277960, 193726, 14435, 151836, 209316, 18079, 30473, 68469, 95475, 45290, 35201, 140304,
    229060, 107978, 43925, 11706, 266549, 61773, 1722, 127400, 11574, 95694, 112396, 46743,
    333733, 127734, 258463, 277921, 346724, 243741, 250290, 40029, 338088, 176958, 187603, 268532,
    261370, 40073, 40080, 163557, 167366, 137092, 95614, 137217, 357799, 116491, 164564, 84602,
    294778, 3162, 105553, 222273, 43212, 117041, 84853, 126025, 244098, 84985, 164330, 105757,
    229825, 137615, 170574, 270973, 51197, 363936, 72716, 82798, 212709, 41340, 137767, 381240,
    137961, 422585, 374794, 367602, 88168, 255178, 376509, 355908, 357003, 356190, 415496, 155081,
    409208, 392479, 396307, 257832, 277122, 298077, 409395, 314651, 324752, 226341, 185541,
    284523, 377291, 93875, 266300]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [39, 48, 298902, 34325, 69, 34353, 157743, 314908, 10009, 64036, 100664, 94430, 10484, 127372,
    64511, 270369, 52608, 69829, 780, 26819, 69889, 69849, 45789, 150253, 100754, 61671, 220380,
    129695, 100751, 45910, 45811, 157784, 268022, 70032, 80022, 106977, 70996, 208787, 64686,
    94937, 293891, 28728, 129462, 11792, 111506, 300, 125511, 303756, 272228, 104524, 279867,
    236142, 49949, 79804, 124617, 70368, 335519, 300293, 2723, 280320, 150814, 52881, 44082, 1720,
    280353, 28134, 28422, 287985, 70264, 160868, 198222, 290128, 54174, 81454, 360294, 97621,
    272104, 290819, 193726, 273380, 293278, 16162, 30473, 79689, 68469, 64779, 28540, 35201,
    107978, 53796, 123223, 12164, 28567, 115826, 150922, 70649, 217634, 206423, 294298, 54371,
    163585, 35572, 40029, 169716, 338088, 261370, 40073, 97594, 40080, 236604, 14165, 163557,
    81524, 103732, 277960, 49701, 101904, 161838, 137092, 273009, 50687, 137217, 73413, 300130,
    73536, 149219, 170368, 185994, 262148, 337422, 107536, 50249, 256103, 412516, 241413, 4940,
    270973, 51197, 85521, 97186, 50376, 325324, 112880, 268707, 137767, 149496, 378995, 333806,
    311304, 374297, 418791, 251681, 415172, 376509, 355908, 416507, 315385, 257205, 415496,
    174258, 166633, 367206, 396307, 78040, 398436, 325517, 314651, 258123, 61015, 324752, 226341,
    217430, 266300]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [48221, 298902, 26685, 10009, 160676, 10069, 260649, 94012, 112090, 64036, 64650, 199360, 27004,
    128572, 45789, 103059, 123100, 112113, 163749, 299006, 27126, 100754, 79090, 100751, 43699,
    61671, 111504, 123054, 94119, 272324, 217484, 45718, 10038, 69672, 128471, 79386, 80022,
    129695, 195824, 35222, 27759, 94899, 63093, 235273, 79033, 243506, 160716, 11603, 147196,
    64721, 53439, 220380, 293836, 375973, 52881, 108775, 129762, 284606, 268030, 272293, 375997,
    11244, 291517, 11706, 43960, 2723, 27868, 236142, 280320, 104746, 95475, 80583, 52865, 44080,
    61802, 49949, 266549, 70368, 115661, 11792, 223262, 62299, 50376, 34530, 35891, 123214,
    158404, 142802, 1720, 289950, 357744, 101841, 117497, 261594, 95614, 193726, 84787, 151836,
    262148, 209316, 18079, 240508, 206145, 170574, 131410, 322854, 85521, 223102, 201531, 68469,
    38086, 35392, 269623, 129934, 45290, 140304, 310445, 12324, 150969, 68521, 12164, 28134,
    127418, 169529, 193907, 136531, 127734, 258462, 101325, 158505, 206423, 103619, 40029, 169716,
    71831, 176944, 187603, 49782, 206521, 40125, 110069, 81524, 103732, 54960, 272104, 14310,
    117477, 137092, 406656, 294538, 357799, 258512, 84602, 362070, 117688, 46947, 50912, 16833,
    409843, 222273, 36535, 272937, 117041, 241389, 250509, 84985, 164330, 144138, 411337, 268694,
    30240, 47035, 55293, 113440, 116539, 117854, 175828, 233956, 281701, 31726, 344204, 226961,
    132672, 85845, 72716, 82798, 84205, 208811, 337380, 208326, 43358, 408459, 268707, 362312,
    239986, 234160, 263349, 393905, 430683, 371402, 323392, 182843, 357608, 414167, 88168, 425835,
    296763, 33195, 356190, 361780, 415496, 225119, 283881, 204066, 333199, 403670, 392479, 415539,
    384764, 277122, 398436, 92667, 396577, 359553, 266023, 405639, 100433, 207989, 93875, 217453]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12c0 : List Nat :=
  [39, 43539, 114814, 48, 93983, 160676, 157743, 69, 93922, 93965, 43577, 10009, 69657, 114,
    78813, 100664, 314908, 150253, 129679, 45718, 208486, 69848, 66925, 64036, 10484, 100754,
    10352, 127372, 42549, 43847, 129695, 79079, 66908, 100720, 69829, 27089, 125511, 106977,
    100751, 64686, 180170, 780, 69889, 34479, 10201, 94432, 61671, 178927, 163749, 109179, 557,
    34568, 26923, 139851, 66376, 460, 303756, 107827, 79273, 37695, 45910, 27503, 250102, 10925,
    136285, 43866, 10570, 107767, 285632, 45811, 10599, 260770, 385410, 402485, 11406, 70996,
    208707, 236088, 293836, 79329, 408041, 79705, 39046, 406952, 317576, 300293, 129859, 42532,
    69856, 576, 53526, 150329, 208732, 107260, 111506, 94937, 10748, 373912, 294026, 150882,
    114900, 79887, 42781, 236142, 79689, 12315, 49866, 12138, 377869, 49949, 1720, 129462, 160868,
    11792, 104524, 303805, 293945, 35936, 136404, 95136, 193465, 80421, 54036, 260905, 287985,
    335519, 188404, 272293, 53840, 46126, 28238, 299116, 1161, 44082, 43758, 151021, 272350,
    293884, 208759, 11250, 3721, 95209, 147198, 97621, 81524, 294006, 158209, 1404, 10930, 97341,
    61809, 28567, 80453, 11538, 114915, 80943, 142899, 158461, 38232, 233616, 2723, 147385,
    103732, 272104, 113119, 97711, 117615, 365416, 55096, 84765, 28469, 104432, 161516, 124591,
    163798, 195353, 71097, 11031, 107978, 48925, 280353, 220795, 140092, 229422, 357349, 261541,
    206423, 81963, 249721, 64191, 97594, 73020, 95899, 81454, 206521, 140241, 169946, 130021,
    236633, 255323, 13314, 130546, 169971, 290829, 273380, 178267, 378851, 115054, 162166, 304736,
    176131, 128900, 123748, 293278, 83519, 73536, 163226, 73597, 137284, 262124, 206010, 210996,
    201307, 55171, 304852, 3322, 36625, 262148, 107536, 82742, 256103, 228317, 97168, 35801,
    16280, 227886, 282713, 116603, 112880, 49913, 35201, 266628, 53796, 79617, 150610, 12164,
    71076, 169238, 112396, 169822, 229324, 415799, 200853, 193972, 181245, 81745, 81768, 301873,
    101751, 127431, 163585, 62216, 408602, 108929, 180368, 2262, 162049, 82986, 117431, 268532,
    261370, 292447, 28972, 50086, 223265, 223291, 348608, 72109, 54960, 49701, 304317, 128888,
    84468, 393638, 105420, 378836, 137132, 278095, 50687, 85661, 195325, 244045, 107432, 362052,
    190381, 5371, 338136, 300130, 392836, 4227, 50912, 40982, 16819, 16865, 15269, 185994, 137341,
    381010, 108038, 5467, 200458, 5509, 261656, 159456, 85733, 180736, 147793, 30155, 248643,
    270580, 30215, 252896, 218409, 344256, 101484, 40399, 164718, 412518, 63651, 51197, 17574,
    152964, 229091, 82780, 113551, 85521, 304655, 97186, 30621, 50376, 206198, 262277, 124560,
    138882, 190584, 295144, 137767, 388315, 418686, 381682, 405786, 430598, 149496, 374656,
    400969, 182045, 335796, 133223, 408686, 398678, 98701, 410675, 256219, 321761, 211210, 230404,
    425063, 370739, 288607, 395133, 425781, 145352, 63838, 108521, 38599, 383676, 87069, 331940,
    333806, 110539, 87137, 311304, 430703, 374297, 20278, 182640, 194679, 287569, 420883, 354450,
    99007, 111484, 343967, 75208, 346335, 167822, 251681, 415172, 199319, 419476, 420048, 401268,
    251764, 345024, 367730, 245480, 263897, 108614, 315385, 88865, 166571, 33066, 172867, 306791,
    76050, 385703, 264335, 382133, 309908, 238035, 23667, 174258, 9320, 422396, 328814, 321079,
    425571, 297401, 9442, 166633, 367206, 388734, 216235, 225700, 401665, 161141, 331261, 24846,
    307966, 363537, 216684, 382418, 404727, 419100, 25221, 270354, 325517, 78289, 342816, 260541]
private theorem eq12c0 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 3, 1) (0, 1, 1)
  c12c0 = m12c0 := by decide +kernel
private noncomputable def c12c450 : List Nat :=
  [246802, 92590, 430662, 92667, 232955, 314651, 61015, 37463, 217430, 331321]
private theorem eq12c450 : m12c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 3, 1) (0, 1, 1)
  c12c450 = m12 := by decide +kernel
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 3, 1) (0, 1, 1) (c12c0
  ++ c12c450) = m12 := (fastChain eq12c0 eq12c450)
private noncomputable def c13 : List Nat :=
  [48108, 9994, 48810, 127252, 260649, 186, 266459, 26984, 123063, 34639, 106995, 125525, 70403,
    100695, 34678, 27126, 10401, 161312, 70939, 300563, 28558, 375423, 70463, 64511, 79100, 10336,
    280310, 45867, 140098, 28134, 48269, 64735, 53428, 27935, 272090, 70884, 11174, 94656, 61616,
    39590, 158079, 129828, 170653, 97383, 10226, 136229, 189253, 28540, 12021, 80602, 112561,
    28691, 150941, 53711, 302307, 114940, 351641, 109039, 200696, 10139, 280320, 375973, 139027,
    28078, 28083, 129932, 28209, 1616, 63685, 158102, 123223, 101628, 217634, 200795, 12367,
    211854, 311130, 373559, 74339, 304718, 280808, 273009, 14384, 325784, 153246, 131968, 43211,
    322019, 181091, 288228, 229782, 16162, 45588, 304995, 68816, 86022, 196730, 250906, 400159,
    253052, 247349, 352431, 397463, 106542, 155392, 90922, 358821, 23841, 415539, 353455, 77771,
    326843, 219925, 383451, 147033]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [48108, 26603, 34325, 34353, 48810, 235255, 78969, 270369, 26819, 34639, 300, 100695, 64511,
    169403, 317031, 222466, 26861, 189474, 11951, 70403, 157753, 38806, 161312, 53597, 28134,
    28289, 80022, 63101, 115413, 28558, 114940, 338088, 53945, 123223, 28422, 217634, 199653,
    64735, 2519, 211063, 29798, 360294, 226611, 178273, 16162, 27195, 375973, 139027, 103499,
    70884, 100909, 95317, 150790, 28540, 35960, 321881, 61780, 1673, 280398, 42874, 247980, 2361,
    211611, 1901, 211854, 72046, 338004, 304718, 137092, 273009, 325784, 166857, 339845, 243950,
    151831, 109039, 281062, 181623, 18139, 304995, 354203, 380346, 188690, 309632, 106542, 419698,
    358821, 24204, 47831, 363440, 415539, 188015, 382449, 61024, 100566]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [48108, 34325, 9994, 166770, 48218, 48810, 34353, 127252, 48449, 26819, 270369, 235255, 26976,
    169403, 125525, 157753, 26861, 189474, 53711, 302307, 129828, 111542, 161312, 266459, 27935,
    112561, 236318, 70463, 48269, 53428, 150288, 12021, 80022, 150488, 114940, 64511, 10139,
    314927, 375973, 150049, 53945, 100909, 28540, 123223, 28422, 150941, 217634, 117367, 357487,
    178273, 109039, 200696, 136229, 272090, 139027, 142822, 70884, 129932, 35960, 321881, 140098,
    158102, 10956, 64735, 357745, 211611, 1901, 50535, 181313, 273009, 325784, 311594, 166857,
    322019, 56403, 367311, 243950, 98051, 15627, 16162, 18139, 304995, 168960, 287822, 354201,
    380346, 390551, 247349, 155392, 358842, 23841, 47831, 363440, 415539, 326843, 147033, 100566]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [26603, 9994, 127252, 260649, 10069, 169403, 94428, 106995, 26984, 260747, 26861, 49292, 266459,
    34639, 27126, 125525, 70403, 100695, 136229, 79100, 115413, 28289, 222543, 35139, 69672,
    45867, 53597, 28558, 28134, 11951, 64735, 10401, 70182, 280320, 260922, 28078, 36038, 11174,
    360373, 39590, 70443, 132770, 34678, 27195, 211459, 375973, 140304, 96167, 2519, 124633,
    253964, 163118, 261194, 29798, 12502, 178273, 142822, 70884, 100909, 267657, 150790, 28540,
    260876, 28209, 35960, 61780, 140098, 1825, 112561, 1673, 280398, 150941, 158079, 36054, 12367,
    101666, 377553, 101731, 223537, 189197, 187090, 211854, 311130, 236571, 128659, 46391, 261114,
    80849, 96690, 137098, 14384, 299266, 180921, 153246, 374604, 46947, 262089, 136856, 181485,
    4545, 295064, 281062, 45588, 85550, 348746, 68816, 250906, 212976, 309632, 397463, 263628,
    393036, 257205, 106542, 47831, 363440, 415539, 353455, 382449, 252361, 299936, 219925, 61024,
    383451, 147033]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 26603, 63067, 43539, 195203, 160676, 48221, 69, 93922, 93955, 43579, 10009, 260649, 26802,
    284606, 10069, 78813, 235248, 66908, 45718, 103054, 193314, 106995, 106977, 180176, 34639,
    64512, 27126, 69829, 94341, 178927, 100754, 193356, 205598, 64687, 163749, 260747, 100751,
    34530, 107827, 61671, 112113, 10038, 100695, 310421, 94432, 299006, 34678, 235273, 123054,
    79100, 115413, 34568, 94428, 43847, 460, 107767, 27503, 94574, 169403, 139843, 27195, 233557,
    109199, 293185, 10925, 70064, 195244, 69799, 63148, 79386, 27517, 243552, 188155, 360373,
    150289, 193444, 302489, 280320, 375973, 39046, 289950, 94899, 61576, 10503, 28134, 266480,
    220399, 406952, 208707, 104471, 107841, 49366, 45867, 150729, 195824, 129934, 35222, 1720,
    222182, 104269, 123214, 52865, 49949, 43770, 199538, 27759, 160716, 64721, 26861, 104524,
    70182, 272293, 220380, 686, 101213, 147221, 291517, 61780, 28289, 43960, 199653, 831, 158065,
    69856, 12315, 64797, 46126, 95198, 63282, 243506, 11792, 310147, 95317, 28078, 35392, 104542,
    80573, 80583, 139345, 71097, 199345, 169529, 127553, 62299, 81604, 269623, 68368, 12229,
    279599, 195353, 44080, 68521, 125789, 36036, 280353, 127418, 147612, 357744, 96167, 160895,
    13618, 12894, 2723, 4026, 71831, 304103, 131699, 41265, 132770, 1254, 293908, 12144, 136935,
    260876, 1408, 140304, 1825, 142802, 1673, 71076, 1692, 260905, 294126, 220795, 170679, 101666,
    123299, 81223, 103619, 249721, 163118, 250290, 71325, 211854, 54404, 226791, 161898, 311130,
    162049, 266998, 351864, 95864, 223262, 73020, 236633, 255323, 272104, 209589, 71480, 111887,
    340975, 130647, 84468, 147652, 194140, 178267, 290073, 195325, 279616, 102129, 15199, 74400,
    362070, 237123, 83562, 113244, 272937, 218033, 50973, 159456, 85733, 196236, 109878, 131099,
    132272, 18079, 55293, 281062, 54705, 16113, 131364, 85550, 223102, 200754, 124560, 168968,
    104746, 1571, 53840, 53796, 140098, 112548, 158404, 293890, 243687, 193907, 375260, 111394,
    136531, 12367, 181245, 170135, 1961, 293500, 158995, 189197, 158505, 206446, 36243, 180368,
    176944, 62281, 28968, 206521, 292311, 128659, 40125, 13258, 268569, 170721, 103732, 65355,
    14310, 195407, 96690, 143782, 117497, 31160, 85651, 299264, 244316, 233758, 325285, 84602,
    218295, 279375, 340994, 118035, 338136, 153246, 72416, 299543, 117688, 244049, 262091, 130897,
    137372, 126249, 117041, 4545, 344149, 3296, 218348, 143455, 84987, 149274, 268694, 85769,
    28654, 188536, 294857, 255854, 85776, 152717, 365474, 164718, 69078, 4940, 85845, 103844,
    144488, 82772, 43322, 85521, 149089, 50376, 337380, 201531, 262421, 196697, 18195, 43358,
    199276, 295144, 86024, 334649, 108478, 362573, 392945, 98685, 239986, 114028, 309483, 202088,
    86976, 110539, 87137, 420377, 309632, 423673, 263349, 397463, 371402, 323392, 141418, 419750,
    283350, 269078, 182930, 357608, 341685, 341755, 231068, 75210, 425835, 124152, 318263, 263751,
    345024, 51328, 306388, 287772, 58340, 315903, 256932, 357395, 371427, 154979, 249846, 214926,
    186967, 324017, 328275, 225119, 391013, 8322, 285136, 364820, 89919, 418937, 59449, 23092,
    59494, 418954, 379630, 347445, 337936, 250045, 156070, 9320, 321079, 281880, 391953, 430591,
    424227, 281938, 156699, 265199, 415539, 156820, 24987, 121985, 257870, 398436, 391084, 126797,
    78221, 326588, 299936, 240258, 247629, 430662, 92667, 252534, 398603, 298775, 363795, 383451,
    357432, 142709, 217453]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [48, 48112, 26658, 111286, 10401, 9986, 129695, 69657, 205412, 109179, 180170, 44568, 266459,
    107805, 150246, 27325, 10471, 10336, 285632, 10090, 260770, 260762, 94509, 43944, 61607,
    10422, 576, 293836, 28469, 54037, 35139, 258406, 300293, 147198, 69848, 78980, 53439, 10352,
    150329, 35086, 103382, 30750, 223265, 52688, 79161, 279879, 64778, 70665, 52852, 49981,
    227840, 1335, 150941, 269933, 79887, 126970, 187689, 103353, 14953, 123651, 151592, 379427,
    201313, 63801, 206188, 158239, 1404, 161516, 97341, 266628, 136404, 101578, 293884, 140330,
    70996, 272169, 95424, 70649, 315688, 114919, 104410, 129859, 266678, 81021, 180418, 14767,
    185793, 43031, 38232, 67365, 384873, 201047, 359973, 261192, 337863, 261370, 292447, 312888,
    130021, 137098, 160964, 273380, 46458, 83519, 241303, 4465, 181485, 36579, 144138, 252896,
    131142, 200705, 116603, 190584, 259789, 408686, 313487, 349261, 191828, 411406, 263897, 21674,
    407303, 59259, 358843, 141505, 216774, 386974, 104031]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [48112, 111286, 125477, 69657, 78969, 45789, 139297, 129695, 205412, 112090, 78980, 34479,
    94012, 180170, 150246, 123100, 10422, 27868, 43944, 26923, 61607, 37605, 79161, 260770, 79432,
    94232, 111504, 272228, 576, 375997, 279879, 189457, 52852, 1150, 54037, 258406, 53439, 69908,
    150329, 38086, 42652, 52881, 11897, 79887, 268030, 46034, 53526, 10909, 64778, 287245, 150969,
    227840, 95209, 104410, 52604, 95699, 355280, 206383, 103353, 123651, 117615, 241303, 63801,
    208811, 267657, 136404, 293885, 266549, 95424, 243542, 46138, 136516, 301869, 81021, 142930,
    29488, 229422, 110026, 185793, 302514, 40029, 344276, 228190, 5337, 65332, 46391, 130021,
    81524, 35673, 103442, 304298, 117477, 261594, 110110, 160964, 357807, 107471, 4227, 40294,
    84757, 313073, 36535, 167173, 250509, 164330, 144138, 350915, 208326, 305087, 268729, 259789,
    18869, 394477, 313487, 349261, 191828, 263897, 283881, 348299, 379289, 388050, 186306, 285261,
    134818, 254275, 93690, 302894, 175537]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [48, 114814, 9986, 10401, 66925, 100720, 69657, 34479, 180170, 266459, 10336, 64058, 109179,
    10352, 127372, 129695, 66376, 285632, 260770, 293836, 43944, 37605, 35139, 147198, 79161, 576,
    150329, 79705, 114900, 300293, 70443, 69848, 79079, 53526, 28469, 150882, 54037, 150941,
    287985, 103393, 79887, 30750, 169822, 223265, 273380, 94935, 303805, 279879, 236142, 48925,
    103382, 169238, 70649, 2361, 124633, 110026, 38232, 261541, 261194, 14953, 123651, 63801,
    206188, 26923, 294006, 267657, 377869, 1404, 10930, 97341, 266628, 136404, 293884, 227840,
    315688, 11538, 267643, 36054, 266678, 229422, 43031, 67365, 304235, 29687, 187689, 64191,
    337863, 261370, 29798, 46391, 130021, 103442, 161838, 261594, 137098, 160964, 236779, 117615,
    244045, 304736, 128900, 46458, 4227, 83519, 164330, 252896, 333765, 51197, 261486, 97168,
    116603, 112880, 190584, 334627, 374656, 408686, 398678, 18869, 188690, 182640, 315326, 313487,
    393036, 422896, 199319, 245480, 263897, 365974, 21674, 306885, 174258, 379289, 186306, 161141,
    386972, 92754, 254275, 302894]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [78777, 48112, 111286, 9994, 68977, 208488, 94408, 139297, 109179, 78969, 205412, 112090, 94012,
    150246, 270374, 266459, 107805, 104060, 123100, 27868, 10090, 10422, 43944, 61607, 10471,
    94232, 100770, 63173, 37605, 39218, 272228, 260762, 42652, 35086, 54037, 35139, 258406, 53439,
    272169, 107122, 355280, 261192, 111504, 78980, 108721, 53526, 52852, 44677, 287245, 1335,
    30750, 126970, 95699, 103353, 261370, 123651, 241303, 379427, 201313, 141040, 206188, 30667,
    268030, 46034, 291488, 64778, 96111, 1150, 123261, 112561, 28417, 95424, 267643, 104410,
    269949, 266678, 250171, 81021, 180418, 229422, 110026, 14767, 185793, 43031, 67371, 2248,
    200240, 243602, 46374, 169947, 206576, 35673, 117477, 261594, 280810, 110110, 394216, 357807,
    153208, 107471, 123759, 83519, 164330, 218395, 132155, 167242, 261752, 163268, 208326, 305073,
    268729, 259789, 394477, 349261, 191828, 407303, 283881, 359839, 379289, 186306, 254275,
    104031]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [267839, 298902, 26603, 34353, 34325, 34394, 38775, 26685, 103, 93965, 217463, 205423, 107763,
    48464, 27154, 128469, 124442, 268030, 27089, 34548, 196411, 37638, 103049, 198430, 69361,
    205589, 63093, 94430, 94232, 42549, 199196, 310421, 27195, 79033, 282288, 286010, 39276,
    104091, 94456, 94269, 293777, 78969, 34451, 103059, 43699, 139976, 27503, 111303, 169457,
    103274, 338048, 266419, 10718, 112130, 188214, 39116, 351837, 95454, 10622, 233557, 10530,
    94704, 28172, 10815, 211444, 222021, 104525, 94937, 270730, 293803, 11244, 103229, 79678,
    52663, 68469, 64779, 35201, 71018, 95558, 311096, 64688, 80167, 369466, 37790, 103309, 299150,
    266536, 49463, 157920, 233576, 290012, 139316, 107250, 95075, 261032, 10930, 124925, 115762,
    70264, 303840, 377869, 80565, 39389, 1136, 168422, 35922, 1254, 266655, 36036, 169543, 94625,
    302145, 211534, 27538, 70368, 39478, 1404, 1117, 286838, 158936, 127400, 287364, 255610,
    35978, 111867, 368555, 35872, 199244, 95241, 80232, 107978, 79625, 150618, 247970, 217743,
    158200, 12138, 2284, 44686, 310437, 229060, 3726, 269623, 30731, 64892, 48925, 35014, 293945,
    49572, 11151, 70842, 35116, 11408, 1673, 79947, 101098, 1662, 112334, 348497, 211793, 288174,
    151297, 270881, 169705, 109551, 82336, 327302, 142244, 164201, 142802, 1776, 71566, 97479,
    71662, 101751, 2643, 176029, 46801, 186902, 261559, 346724, 243741, 66447, 211711, 108919,
    107337, 371379, 247092, 62220, 372203, 322712, 315713, 209519, 4046, 2993, 30957, 211876,
    30967, 107362, 147384, 82420, 254496, 136767, 110091, 149079, 288363, 248643, 316574, 162310,
    143494, 51080, 3517, 368908, 177444, 179415, 337404, 299599, 30409, 43925, 282406, 201560,
    117367, 170660, 80652, 249509, 46756, 62180, 255886, 2611, 268279, 96395, 29644, 308968,
    201663, 294244, 35599, 243610, 240431, 109532, 30912, 29749, 272789, 201687, 4083, 55695,
    151478, 29771, 370665, 267032, 108955, 206540, 130054, 266774, 73108, 259185, 14967, 14311,
    127812, 272908, 73178, 103790, 212206, 143782, 270121, 330176, 168928, 137092, 136795, 327372,
    83246, 243348, 279916, 226655, 5376, 3162, 181413, 40273, 105494, 115103, 117767, 290205,
    151836, 167525, 278025, 193781, 152587, 46565, 132155, 84992, 131099, 167568, 344169, 105757,
    295064, 198170, 66608, 117113, 369548, 326695, 55355, 261779, 102248, 290251, 372507, 47112,
    55424, 30369, 273248, 206821, 50297, 132664, 293891, 105287, 42978, 148978, 36079, 331680,
    130298, 116614, 3773, 112581, 127023, 13504, 255544, 415804, 29375, 243150, 85601, 109653,
    28762, 247845, 81768, 101724, 3836, 117384, 258432, 364374, 343364, 116372, 54438, 163608,
    282445, 277892, 270914, 130564, 152267, 15044, 273009, 250428, 14435, 15127, 190082, 268659,
    153208, 170035, 190384, 164564, 309019, 282682, 304473, 320667, 392842, 40936, 73620, 74511,
    278166, 140788, 147755, 83573, 170402, 46213, 84806, 140824, 4387, 137341, 73742, 30063,
    137409, 310502, 210996, 339900, 288322, 149262, 105633, 167173, 244098, 261656, 15507, 411341,
    151928, 4846, 82691, 300680, 65647, 166063, 181091, 273528, 118147, 303223, 273239, 288248,
    126346, 144453, 95680, 272580, 304298, 74339, 310892, 15023, 117542, 170267, 249588, 102041,
    112763, 110131, 97819, 189805, 142360, 236701, 97991, 300655, 40333, 31300, 46483, 15394,
    62329, 15546, 4708, 85776, 375470, 201388, 374458, 132631, 30443, 41340, 212803, 305073,
    181802, 126418, 262465, 396034, 320414, 408650, 113653, 305140, 362416, 290319, 365578,
    351752, 32109]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [291394, 86204, 288624, 148142, 271037, 6274, 36932, 32177, 396810, 237606, 201981, 256375,
    335945, 213536, 230555, 385210, 133588, 57131, 419922, 334672, 295817, 19647, 191257, 359594,
    419950, 419953, 267361, 333809, 390402, 351722, 349051, 401113, 57302, 344680, 318007, 326729,
    251350, 305680, 344740, 358064, 411245, 333890, 413522, 382732, 331556, 271796, 74606, 278287,
    420011, 325940, 420024, 20735, 74748, 420656, 332357, 369189, 391732, 426632, 413188, 312449,
    374828, 229177, 348578, 161082, 393083, 402214, 7212, 427110, 251672, 75232, 183103, 194791,
    251681, 338548, 374884, 88329, 119467, 58147, 251699, 88348, 383890, 248625, 315886, 346349,
    88380, 263751, 414224, 256808, 382787, 417918, 172569, 409542, 296585, 378472, 271832, 407737,
    346937, 364654, 391775, 357003, 430713, 207316, 267450, 332614, 365991, 267479, 21888, 252163,
    275380, 428015, 330964, 172827, 428030, 172884, 275428, 407908, 326774, 326021, 47513, 378739,
    306574, 22043, 428211, 296717, 257117, 421703, 348353, 224896, 411471, 400490, 372957, 347124,
    275541, 416925, 292692, 214825, 154864, 394814, 99292, 401443, 418134, 377715, 406629, 360758,
    411069, 332840, 227404, 428259, 120498, 89926, 228731, 249122, 240057, 44994, 429621, 120550,
    363293, 242240, 341994, 413277, 301130, 430735, 215395, 8487, 155493, 173801, 429753, 76567,
    292725, 264453, 59629, 23311, 287621, 284006, 203409, 414863, 192685, 368795, 285862, 289345,
    395835, 173996, 375550, 203467, 334067, 419531, 23515, 412592, 430019, 412620, 430745, 168100,
    333015, 108196, 270323, 347620, 430752, 314215, 215712, 90771, 60066, 195100, 289563, 60087,
    267549, 203666, 376817, 51745, 405167, 349560, 409208, 311556, 373180, 307417, 353322, 430768,
    337277, 290557, 339389, 232233, 203997, 33646, 225405, 396634, 60432, 297597, 193182, 156332,
    247538, 66088, 420160, 392479, 246483, 24666, 185073, 77735, 329191, 241971, 396307, 225835,
    363534, 363551, 225887, 252324, 25033, 404727, 246641, 281325, 25047, 257900, 25221, 388794,
    373715, 350053, 219832, 175053, 252424, 160328, 286604, 148483, 428492, 25394, 353550, 134931,
    47994, 366630, 359509, 106751, 78454, 207846, 426877, 324752, 45125, 216932, 279800, 377112,
    410927, 33955, 381309, 320012, 62876, 162938, 322189, 430790, 350112, 135512, 165787, 252617,
    321957, 139021, 93245, 277497, 100346, 426904, 384450, 148574, 204768, 139799, 226156, 412694,
    334433, 282078, 321870]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [39, 43539, 114814, 93983, 260649, 93922, 43577, 94286, 161225, 111506, 460, 26955, 66925,
    150253, 79063, 139843, 128504, 78828, 269865, 27039, 69687, 78813, 53439, 69849, 37605,
    111324, 272228, 27296, 26923, 34580, 330329, 10030, 178038, 70064, 52637, 136428, 220097,
    53500, 94119, 260747, 124456, 299042, 34639, 115413, 277831, 28289, 109466, 258391, 317031,
    95136, 53397, 315980, 107841, 199653, 150814, 35960, 52881, 29301, 179056, 248837, 107054,
    317092, 100909, 163821, 49632, 266549, 79546, 114900, 129532, 68368, 128717, 150969, 105256,
    267657, 100993, 61705, 1183, 136935, 136404, 63305, 1694, 299133, 44793, 269615, 303632,
    360294, 65332, 405697, 96738, 161997, 218387, 259747, 137486, 132248, 259072, 15788, 142822,
    28078, 35825, 268249, 53854, 1474, 129932, 11706, 1733, 136516, 200039, 354392, 12393, 271492,
    103436, 373826, 126060, 294298, 254966, 217785, 40029, 292309, 233702, 200314, 243309, 111886,
    124693, 278071, 167428, 393646, 244045, 3051, 153271, 229696, 43212, 84985, 67064, 429398,
    151898, 370684, 252896, 255957, 309212, 53945, 38086, 140101, 11250, 280398, 105308, 69218,
    294285, 2361, 272545, 312628, 177381, 85599, 211619, 147303, 29455, 123291, 322483, 62195,
    104809, 409996, 281658, 228087, 158461, 163907, 201023, 112702, 13047, 71358, 338088, 268534,
    178012, 247689, 29798, 12470, 163557, 17803, 13291, 255323, 31074, 168569, 131617, 127840,
    40186, 131636, 233885, 72276, 167125, 130630, 176108, 95614, 35704, 110118, 178273, 16561,
    130749, 82583, 147724, 160982, 84606, 127321, 15199, 136816, 18000, 317780, 259266, 310235,
    68696, 313073, 15286, 130897, 117002, 105068, 311471, 30155, 143455, 250520, 164330, 144121,
    131086, 17176, 365474, 31609, 32021, 341165, 375324, 362347, 118240, 381682, 267983, 145608,
    309543, 412900, 420232, 367567, 47376, 119043, 327853, 420273, 167742, 167756, 368687, 251576,
    401217, 430377, 88136, 397616, 327889, 360584, 405929, 346314, 119231, 403302, 316348, 245279,
    422886, 75357, 260204, 381363, 127183, 355908, 400454, 345024, 425840, 32864, 413212, 339916,
    58407, 416976, 283572, 369427, 379591, 107687, 328707, 380060, 307324, 420757, 215847, 185024,
    134077, 257728, 278721, 187993, 234648, 124272, 399350, 354138, 92067, 308005, 287728, 416708,
    258972, 382418, 429614, 368161, 238773, 232758, 419100, 265480, 52084, 240571, 60828, 375194,
    138318, 62836, 66764, 366688, 92730, 378663, 314651, 345913, 249435, 298301, 298310, 345961,
    168262]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [157743, 69657, 26650, 235255, 78932, 180176, 34479, 178927, 66908, 100695, 27173, 243486,
    53451, 66376, 94359, 169403, 34678, 303756, 53526, 10641, 43847, 107827, 43866, 94582, 208486,
    10352, 10295, 279865, 94605, 70674, 287353, 222466, 53825, 109422, 335519, 27759, 26819,
    267937, 39210, 28558, 158132, 79804, 351630, 150501, 109357, 112090, 136244, 70585, 71510,
    158370, 104432, 128733, 266628, 158032, 61780, 80453, 3743, 149034, 170679, 361631, 169888,
    320064, 151443, 167366, 178267, 339678, 170305, 170952, 55911, 294856, 107536, 279565, 95475,
    112514, 80558, 12144, 28083, 28540, 294038, 71097, 111851, 80429, 205849, 49956, 11526, 68391,
    270560, 39046, 136635, 286925, 3908, 71120, 123299, 13618, 123577, 322239, 266991, 30907,
    255666, 73020, 142968, 272887, 73284, 84468, 233743, 229689, 290908, 85661, 291650, 147703,
    126140, 97890, 164596, 369146, 186011, 111592, 339845, 5509, 139513, 4606, 178342, 30183,
    98090, 190427, 259772, 147513, 131142, 408447, 137767, 198923, 360323, 6511, 110539, 420328,
    182999, 352677, 402090, 7394, 183393, 280557, 183485, 173533, 358842, 188015, 129439, 278843,
    146497, 169108, 188060, 258182]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [8, 10002, 34373, 303692, 157743, 266331, 94296, 68222, 66908, 157950, 26637, 94359, 193340,
    53526, 34870, 10200, 215, 265, 10352, 27173, 289999, 112090, 27385, 279865, 26819, 66965,
    266384, 1408, 188416, 3442, 42531, 43653, 70674, 195824, 150704, 210896, 130092, 165854,
    13661, 38279, 48351, 226611, 222891, 55932, 286239, 337422, 56006, 129711, 80484, 268222,
    45218, 11983, 294036, 12330, 49623, 270560, 149928, 223127, 46159, 209039, 109501, 233612,
    286925, 229422, 71120, 284801, 361631, 250655, 270013, 151443, 404024, 43068, 130607, 233743,
    405416, 143920, 147703, 153220, 115083, 83454, 299536, 293269, 130855, 339845, 255811, 83655,
    212377, 344263, 426397, 320223, 98571, 413115, 381026, 274946, 355033, 420328, 182999, 402090,
    365350, 75188, 419482, 318292, 420439, 154371, 280557, 404477, 173419]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [157743, 69657, 26637, 26650, 34373, 235255, 166770, 48509, 303692, 94296, 157950, 66908,
    285990, 208486, 53451, 175765, 53526, 226465, 10641, 193340, 107827, 279865, 70300, 104166,
    26819, 169403, 293175, 148665, 70674, 10200, 10352, 351630, 43847, 124491, 129144, 129711,
    266384, 128733, 10956, 158132, 312114, 165854, 217703, 42531, 112514, 28083, 104432, 294036,
    266628, 101614, 335519, 150509, 151443, 228216, 211894, 178267, 85661, 294856, 56006, 80484,
    80558, 11983, 12330, 28101, 11489, 208764, 95545, 79804, 271376, 68391, 270560, 149928,
    189614, 40577, 211611, 223127, 209039, 286925, 3908, 123298, 161842, 13618, 361631, 104850,
    28894, 43068, 210982, 167311, 14165, 142968, 81502, 244026, 73124, 84468, 222891, 153220,
    244259, 97890, 72466, 50912, 164596, 130855, 259402, 255767, 369146, 40341, 111592, 339845,
    5505, 139513, 4606, 194225, 30183, 110247, 337422, 14598, 195472, 320223, 310646, 413115,
    319692, 355033, 341738, 352677, 402090, 75188, 318292, 420439, 45673, 379135, 280557, 315480,
    129439, 247596, 388981, 174994, 188060, 122216, 185279, 301447, 61015]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [111286, 34340, 69657, 26637, 180176, 125477, 78932, 26725, 27173, 215, 79050, 169403, 123135,
    27064, 186587, 43847, 10200, 157950, 94359, 27385, 37957, 53526, 34870, 107827, 10297, 94605,
    94757, 150428, 112090, 129144, 222466, 136244, 70585, 27759, 3442, 129711, 66965, 195824,
    1408, 55932, 286239, 39210, 70781, 260945, 80583, 42642, 61780, 101614, 3743, 130092, 136644,
    188416, 123577, 48351, 163164, 167366, 312898, 195407, 244237, 68736, 12285, 268218, 45218,
    71510, 150704, 80558, 12144, 45290, 158032, 12330, 95366, 71089, 49623, 111851, 80421, 281635,
    208764, 149034, 312867, 109501, 101284, 71120, 166988, 250655, 270013, 321405, 266964, 321152,
    322239, 13987, 30907, 73020, 379870, 142968, 81502, 35673, 272887, 262327, 95965, 110110,
    222891, 233743, 142340, 170305, 143920, 147703, 126140, 153220, 115083, 244259, 131914,
    185974, 226928, 293269, 376080, 149220, 186011, 188482, 255811, 262130, 83655, 30183, 144136,
    170489, 83728, 147513, 344263, 18079, 4899, 426397, 48719, 201996, 355033, 182999, 402090,
    187884, 88391, 7394, 255225, 156731, 302429, 238728, 278843, 336903, 146497, 409367, 185279,
    278970, 234770, 258182]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [8, 66313, 52558, 26637, 10002, 43554, 34373, 78824, 266331, 301745, 161225, 66908, 94286,
    68222, 150253, 157950, 34639, 157784, 280295, 69756, 265, 10030, 10265, 140010, 42531, 163748,
    42527, 79062, 10453, 205614, 10867, 34748, 315980, 27173, 157995, 208168, 272228, 272358, 215,
    38868, 108775, 34659, 43653, 27851, 27136, 129711, 277831, 10673, 42708, 272292, 279599,
    140041, 109466, 188224, 258391, 176827, 353849, 220399, 210896, 69380, 124456, 142166, 49623,
    270574, 61653, 891, 27671, 187502, 94119, 195824, 35891, 72779, 70553, 208841, 317051, 871,
    188416, 34580, 53945, 80484, 115784, 28499, 150708, 129941, 44078, 198152, 167012, 61773,
    29300, 260890, 129777, 373826, 299399, 268222, 35825, 70781, 95366, 49632, 140101, 101614,
    44080, 70747, 1318, 271376, 3742, 222795, 327276, 40831, 3442, 129532, 52813, 112514, 260945,
    28244, 281635, 63305, 158303, 1733, 369116, 69218, 130092, 12629, 209035, 109501, 236747,
    409996, 81812, 103436, 198179, 123615, 236108, 223237, 340931, 321405, 3960, 13007, 38279,
    371542, 71358, 291549, 3008, 130607, 261908, 31172, 278071, 222891, 44709, 233895, 217871,
    83348, 40888, 346761, 209268, 84985, 30183, 55932, 337422, 164703, 147829, 40444, 126034,
    200638, 226970, 326375, 45218, 35063, 128707, 12330, 95385, 188396, 208764, 38985, 299133,
    1705, 28136, 39573, 1848, 243687, 149928, 44124, 3790, 147269, 288066, 64991, 117964, 320600,
    165854, 354415, 158461, 81219, 226752, 270013, 72899, 200169, 177258, 163118, 178931, 179448,
    404024, 151147, 159105, 13047, 321368, 338098, 340890, 67023, 226611, 40186, 357165, 167125,
    322599, 320695, 218284, 212243, 35704, 101999, 405416, 178987, 72396, 211957, 311620, 115083,
    317680, 354421, 97890, 83454, 279632, 165873, 129203, 46955, 159305, 130855, 84765, 310470,
    36508, 365434, 286245, 49837, 50187, 161600, 255811, 188527, 197708, 41109, 194225, 105068,
    63398, 311457, 239731, 144100, 169284, 28654, 429398, 151898, 41178, 3400, 259747, 212377,
    170095, 397879, 55995, 63443, 82716, 83712, 344263, 17256, 50260, 31609, 18079, 177431,
    259072, 261747, 271591, 218460, 209353, 229867, 178398, 14671, 97090, 226706, 206803, 18195,
    426397, 420449, 48719, 293280, 137728, 110377, 45622, 375324, 398634, 86024, 416306, 320223,
    282842, 320227, 98571, 67678, 295719, 283107, 258676, 290433, 351178, 230631, 407067, 394384,
    32300, 299603, 389413, 325145, 148284, 187696, 74687, 20595, 405428, 381026, 195922, 355033,
    402090, 327889, 405929, 365350, 403287, 418623, 420699, 75311, 58186, 263800, 400454, 355948,
    423264, 280557, 254842, 214566, 192179, 257039, 119810, 389518, 58850, 382101, 220955, 89173,
    219304, 404477, 89749, 173466, 401457, 391895, 176454, 393949, 76761, 199100, 353212, 360942,
    386559, 322405, 416995, 347576, 249210, 430815, 163548, 44502, 211338, 156070]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [39, 111286, 109168, 93922, 260649, 111506, 269865, 43577, 27385, 10200, 94296, 53526, 308863,
    79007, 27296, 66965, 266384, 279865, 175765, 53439, 104250, 150814, 48351, 113192, 67064,
    56006, 111324, 70674, 1408, 196099, 266549, 1750, 105308, 261068, 354392, 211619, 284801,
    163907, 2945, 104917, 152240, 50912, 339845, 72648, 152553, 301954, 143455, 110247, 145374,
    251576, 401217, 346314, 420435, 283572, 369427, 155207, 120925, 357059, 427197]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [52536, 111286, 9961, 48160, 109168, 26836, 208654, 111542, 129695, 104055, 48519, 10200, 94296,
    66965, 79007, 26734, 279865, 175765, 303815, 199632, 34641, 196099, 104250, 161499, 123183,
    70674, 35041, 28664, 210945, 5309, 247958, 2722, 185867, 111324, 150814, 1579, 293916, 101553,
    70533, 28274, 176837, 195376, 29455, 261096, 242016, 12854, 272736, 39995, 68667, 13974,
    16425, 162083, 84420, 152240, 84469, 65404, 105000, 262374, 50912, 113192, 236706, 130990,
    72648, 301954, 62347, 143455, 110247, 56006, 43287, 62386, 273557, 45569, 179946, 166456,
    325241, 218525, 145537, 64425, 283572, 119869, 119914, 203054, 415722, 89152, 155209, 313997,
    99579, 120925, 174057, 427197, 374425, 276317, 314276]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [100646, 114814, 10226, 111542, 157743, 48509, 129695, 53394, 169403, 26734, 222461, 53473,
    199632, 10200, 94296, 37674, 27296, 279865, 175765, 35041, 28664, 150509, 10352, 79007,
    196099, 312114, 272736, 34641, 123183, 70674, 101013, 28586, 44698, 208781, 2722, 212165,
    159402, 3296, 111324, 104250, 189302, 1579, 95123, 101553, 10952, 247958, 189597, 29333,
    29455, 253879, 261096, 284801, 71268, 16425, 104917, 111383, 178962, 50912, 113192, 109866,
    68717, 62347, 143455, 110247, 65616, 164362, 62386, 85245, 346289, 179946, 166456, 294657,
    212691, 144594, 397805, 145537, 382716, 64425, 87393, 288873, 183156, 281465, 283572, 338852,
    120925, 427197, 186278, 366308]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [52536, 111286, 48160, 260649, 109168, 26836, 34340, 269865, 43577, 34942, 27385, 53526, 308863,
    199632, 165968, 94359, 66965, 37803, 303815, 369010, 34641, 11231, 1344, 196099, 10297,
    104250, 161499, 1579, 1408, 1750, 179056, 27465, 247958, 354392, 185867, 68667, 48337, 113192,
    67068, 286239, 53439, 111324, 123183, 303696, 94757, 211619, 253879, 46299, 242016, 136644,
    12854, 161442, 39995, 2945, 176131, 299536, 72466, 130990, 301954, 137486, 242460, 131211,
    273559, 179946, 166456, 117242, 102387, 218525, 145374, 64425, 206993, 251576, 172408, 346314,
    119231, 119869, 345312, 174057, 210347, 374425, 314276]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [39, 114814, 93983, 26637, 10002, 157743, 93922, 34373, 161225, 94286, 111542, 235255, 157950,
    94296, 127372, 26955, 301745, 66908, 150253, 48509, 303692, 34659, 10200, 26923, 215, 272228,
    26734, 129695, 10226, 10641, 69849, 42531, 37605, 27296, 175765, 52637, 180170, 129711,
    222461, 226465, 169403, 279865, 272271, 27064, 193340, 26819, 34580, 53500, 27873, 109466,
    220097, 53473, 70300, 105256, 169562, 69380, 310166, 242276, 124456, 277831, 70674, 294036,
    312114, 150509, 129532, 208841, 270560, 289999, 10352, 150814, 95123, 114900, 27671, 104166,
    189302, 101614, 198152, 10956, 95545, 28586, 271376, 48846, 115784, 300359, 44698, 351554,
    13661, 294298, 29687, 39751, 351865, 360294, 140617, 301839, 66539, 217703, 405697, 40186,
    212243, 44709, 339845, 143455, 67526, 212377, 110247, 80484, 112514, 68368, 34851, 11983,
    101553, 12330, 140101, 44082, 48611, 158303, 1705, 3742, 255869, 3908, 354415, 373826, 272112,
    177258, 223237, 212165, 331620, 193594, 279610, 210982, 167311, 104917, 269615, 292309,
    228216, 208268, 50589, 53016, 348665, 255323, 54960, 259258, 14303, 393646, 187165, 97890,
    198613, 229696, 109866, 113227, 281046, 55162, 188527, 194225, 105068, 311471, 113391, 3296,
    209268, 62347, 29084, 370684, 82716, 365474, 17256, 12275, 38086, 28499, 72779, 279599, 70872,
    28101, 95366, 80381, 11489, 281635, 208764, 74276, 28136, 189559, 149928, 136516, 195279,
    189614, 2361, 223106, 223127, 272545, 195372, 29455, 209039, 109501, 189668, 233612, 116155,
    13563, 62195, 409996, 165854, 123298, 103436, 158461, 81219, 163907, 12930, 72899, 97534,
    163118, 198213, 28894, 404024, 236500, 299435, 40029, 151147, 13047, 158546, 164072, 82239,
    43068, 242146, 321368, 338098, 14165, 151514, 29798, 110033, 163557, 81502, 243309, 80888,
    12584, 73124, 84420, 341095, 278071, 40831, 222891, 360468, 35704, 101999, 229689, 389149,
    405416, 178273, 72396, 147724, 153220, 84606, 96826, 354421, 311594, 242369, 83454, 279634,
    165873, 72466, 262374, 50912, 130855, 74514, 36508, 273427, 149958, 322789, 273155, 161600,
    229545, 5505, 41147, 273198, 152553, 55878, 158798, 239731, 144100, 17137, 250688, 17176,
    63443, 56006, 147513, 144592, 341165, 397805, 416306, 18432, 198398, 420465, 320223, 282842,
    98571, 310646, 149593, 300939, 413115, 319692, 258676, 380186, 267353, 74687, 128072, 355033,
    402090, 327889, 405929, 75188, 422886, 7219, 389081, 183143, 420699, 336090, 286740, 318292,
    420439, 7432, 281465, 231383, 269185, 413212, 408965, 283572, 379135, 166563, 328423, 419506,
    120925, 76761, 422030, 203446, 347576, 402974, 318640, 358772, 44502, 307316, 328787, 174762,
    124272, 403720, 354138, 385452, 51966, 384765, 247596, 238773, 60828, 366688, 314639, 301447,
    314651, 269798, 258123, 92980]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [43539, 260649, 166770, 69657, 48449, 43577, 111506, 460, 107090, 208486, 79063, 301585, 128733,
    148665, 34639, 43636, 266549, 351630, 10030, 27039, 128504, 53451, 107841, 317031, 95136,
    69687, 100909, 35825, 136404, 1694, 210896, 189597, 254966, 53945, 103286, 268222, 45218,
    268241, 104432, 35960, 115878, 150969, 52881, 11031, 63305, 299125, 79804, 29301, 1733,
    211611, 147269, 354392, 96231, 286925, 67101, 13773, 201023, 151443, 360424, 317593, 247689,
    167125, 130640, 84468, 179484, 16561, 212048, 273132, 84985, 144121, 45559, 67064, 252896,
    335652, 14598, 420273, 401217, 430377, 316348, 339916, 329789, 375358, 60105, 174258, 234523,
    257728, 278721, 426701, 301378, 66764, 61015, 363653]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [8, 100646, 38766, 52558, 69756, 280295, 252735, 272292, 79062, 166770, 48449, 27173, 53394,
    43636, 115461, 94119, 43653, 10867, 68222, 10030, 79007, 176827, 95332, 258391, 210896,
    163748, 268222, 35825, 195824, 150704, 196099, 260890, 317051, 189597, 111383, 346761, 429398,
    45218, 49901, 52813, 101013, 44078, 29300, 1733, 69218, 130092, 12629, 236747, 13936, 236514,
    71358, 54453, 3008, 178962, 31172, 322599, 83157, 229932, 159305, 68717, 282200, 255811,
    63398, 63437, 164362, 3442, 164703, 420273, 183156, 255230, 400732, 375358, 353212, 215675,
    269265, 77021, 174178]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [100646, 38766, 166770, 69756, 52558, 69657, 157753, 111506, 208486, 48449, 107090, 43579,
    79007, 252735, 248199, 163748, 115461, 148665, 301585, 53394, 43636, 112276, 94119, 317031,
    10101, 53451, 292404, 268222, 196099, 351630, 222552, 68222, 37695, 100909, 49901, 28373,
    101013, 79804, 29300, 189597, 194082, 96532, 109772, 15218, 31475, 46516, 14598, 63108, 53945,
    103286, 45218, 70781, 35960, 196114, 163710, 114886, 139944, 243975, 201023, 151443, 13936,
    64191, 54453, 83157, 190122, 159305, 69246, 321302, 63437, 84985, 151947, 183156, 352839,
    255230, 400732, 329789, 375358, 360036, 322140, 284107, 257728, 331254, 388740]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [8, 260649, 52558, 109168, 265, 69756, 111506, 43577, 266331, 272292, 315980, 460, 79063, 27173,
    10030, 27039, 34639, 94119, 43653, 68222, 27136, 317031, 195824, 95136, 258391, 188416,
    163748, 35825, 150704, 29301, 260890, 13773, 346761, 84985, 67064, 55932, 259747, 111324,
    53945, 268222, 45218, 104432, 35960, 129941, 150969, 95385, 44078, 266549, 1733, 179056,
    210896, 69218, 130092, 147269, 12629, 354392, 236747, 197597, 201023, 151443, 71358, 178012,
    31172, 322599, 83157, 159305, 255811, 197708, 72648, 63398, 429398, 3442, 14598, 319564,
    20595, 381026, 420273, 401217, 89749, 353212, 215675, 284107]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [8, 34340, 111286, 26637, 10002, 260649, 93922, 43554, 43577, 34373, 44726, 111506, 161225,
    34639, 68222, 269865, 26836, 78824, 27039, 79063, 10030, 10265, 42531, 163748, 260747, 38868,
    34607, 129711, 34580, 205391, 34942, 128504, 315980, 27173, 27385, 208168, 53526, 330329,
    11231, 215, 66965, 37803, 34870, 279269, 308863, 186587, 94359, 272228, 43653, 277831, 42708,
    258391, 27465, 94757, 10297, 140041, 109466, 199632, 27851, 108775, 187502, 317031, 103244,
    69380, 157950, 53439, 272292, 1344, 317051, 115661, 94119, 139344, 179060, 107054, 111324,
    53945, 195824, 35891, 1183, 45290, 279599, 1408, 12330, 150969, 101614, 299133, 142822, 45218,
    35825, 294026, 70781, 260945, 38101, 136935, 49623, 11706, 44080, 303696, 44793, 29301, 3742,
    1750, 129777, 39573, 354392, 188416, 71120, 373826, 14012, 38279, 48351, 71358, 291549,
    304000, 2945, 3442, 218460, 38086, 28078, 268222, 150708, 136404, 95366, 95136, 140101, 95385,
    80381, 281635, 63305, 266549, 61773, 1733, 28136, 105308, 69218, 136516, 130092, 223127,
    62195, 136644, 104809, 228087, 250655, 49183, 101325, 321405, 404024, 217785, 177366, 40029,
    344287, 400895, 158546, 371542, 67023, 217972, 143920, 149220, 346761, 84985, 30183, 55932,
    286239, 337422, 261747, 242460, 40444, 132537, 294687, 212106, 65731, 28499, 52813, 80558,
    52881, 35133, 177381, 147269, 290804, 143021, 211619, 109501, 228328, 54220, 242016, 284801,
    198179, 12784, 270013, 72899, 223237, 340931, 81336, 198553, 28972, 262327, 130607, 343332,
    293476, 357165, 233885, 320695, 222891, 229894, 142340, 389549, 178987, 147703, 126140,
    115083, 127321, 126159, 40888, 299536, 293269, 129203, 46955, 130855, 310470, 365434, 286245,
    43212, 50187, 117002, 161600, 73787, 255811, 63398, 311457, 152553, 158799, 301954, 144100,
    28654, 429398, 259747, 137486, 55995, 82708, 344263, 15734, 31609, 18079, 36742, 55321, 15834,
    294643, 325792, 361649, 41220, 403219, 179946, 206803, 17499, 31786, 117242, 426397, 355382,
    375324, 398634, 381682, 145374, 283107, 182371, 19693, 309543, 394558, 399698, 394384, 19915,
    32300, 299603, 389413, 98796, 251576, 355033, 57829, 390899, 164890, 182999, 402090, 191719,
    346314, 119231, 106284, 187884, 154276, 88391, 400454, 283572, 173006, 219387, 404477, 336335,
    391895, 283989, 8823, 210273, 357059, 353212, 386559, 37207, 289480, 416995, 174057, 210347,
    430815, 316839, 9109, 156070, 378406, 328882, 257558, 203963, 179802, 156300, 227532, 121468,
    333204]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [69687, 150253, 94286, 199360, 53397, 26725, 37674, 293644, 37957, 255596, 460, 61607, 45895,
    112090, 169403, 129932, 28289, 64017, 79050, 10453, 68977, 123100, 12144, 35960, 11250,
    369116, 79895, 69908, 124456, 148644, 39210, 38961, 95198, 271376, 176834, 199653, 271492,
    104656, 212338, 199933, 175828, 291622, 107841, 100909, 104746, 71510, 71089, 72795, 12069,
    243687, 312628, 40611, 147303, 123291, 163907, 220480, 340055, 13047, 337856, 4069, 31149,
    233870, 110110, 143243, 212482, 258512, 229927, 186011, 131086, 401981, 170489, 17176, 259072,
    240508, 178356, 144330, 343457, 164413, 83993, 230534, 182554, 402047, 383718, 401217, 327889,
    360584, 418623, 326387, 355908, 7352, 67940, 255225, 231569, 377540, 8388, 318642, 121396,
    193231]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [52558, 52536, 48160, 66908, 100820, 94286, 140010, 205614, 150253, 61607, 69756, 157995, 11017,
    165968, 80178, 10867, 260890, 210896, 10453, 176827, 108365, 64017, 369010, 272358, 124456,
    891, 94548, 112161, 303815, 80484, 115776, 95198, 167012, 271376, 353849, 871, 104656, 185867,
    180375, 190447, 273559, 123834, 161499, 112514, 1579, 293025, 188396, 208841, 369116, 208699,
    236347, 243687, 149928, 236747, 101284, 152137, 37950, 123615, 233689, 337856, 233895, 143243,
    83348, 229927, 176131, 97890, 72466, 179519, 30009, 166363, 212338, 209268, 151898, 83712,
    164703, 4899, 117854, 249784, 144330, 209353, 294933, 102387, 218525, 113633, 420449, 320223,
    282842, 351178, 230631, 405929, 365350, 214566, 245609, 58850, 176454, 307122, 211338, 420578,
    396560, 342397, 276577, 384741, 193231]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [39, 52558, 69687, 301745, 66908, 94286, 150253, 69756, 157995, 10200, 165968, 34659, 10867,
    210896, 53397, 35960, 460, 260890, 112090, 124456, 95198, 70553, 167012, 271376, 185867, 3400,
    80484, 115776, 80583, 95123, 208841, 369116, 149928, 147303, 236747, 271492, 163907, 13047,
    110110, 233895, 97890, 198613, 84765, 209268, 151898, 212377, 259072, 48719, 320223, 282842,
    351178, 401217, 327889, 365350, 75188, 7352, 369427, 176454, 412269, 284107]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [9986, 52536, 48112, 48160, 94104, 199360, 26725, 61609, 293644, 165968, 69756, 460, 311038,
    260890, 64017, 100784, 136226, 37957, 11017, 891, 210896, 103209, 53397, 10385, 148644, 10453,
    353849, 123100, 157989, 45965, 38961, 45895, 115776, 95198, 293025, 61780, 271376, 369116,
    236347, 176834, 13987, 72466, 199933, 175828, 177463, 291622, 61555, 27721, 303815, 103286,
    104746, 64797, 287245, 71097, 108872, 188396, 72795, 12069, 40611, 236747, 196585, 163907,
    104656, 123615, 250290, 220480, 248885, 340055, 337856, 151463, 235490, 31149, 233895, 143243,
    258516, 229927, 166363, 401980, 170489, 189925, 144330, 147829, 343457, 164413, 282842,
    393780, 351178, 230631, 182554, 401217, 172758, 173023, 58850, 23268]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [39, 114814, 43539, 166770, 157743, 34353, 34325, 43577, 69657, 93983, 180170, 63108, 111506,
    301585, 235255, 26955, 64511, 42549, 94278, 100720, 26819, 198430, 150253, 37638, 37605,
    270369, 66908, 208486, 10049, 27089, 125496, 220097, 139851, 557, 312788, 107090, 66376,
    303756, 45347, 112105, 43717, 169403, 26861, 26923, 53451, 43866, 303771, 250102, 292404,
    260770, 27646, 402485, 199471, 317031, 195996, 211444, 157960, 270730, 267937, 53526, 178038,
    279865, 39192, 27431, 10515, 10530, 52637, 148665, 10641, 94704, 49336, 53609, 299046, 289999,
    70674, 150814, 2284, 43925, 293891, 61809, 189474, 111334, 80022, 95209, 108788, 48495,
    125208, 53711, 140052, 208732, 107899, 331600, 70266, 247980, 95241, 70842, 107978, 79804,
    107260, 242276, 294036, 104097, 44793, 266601, 351630, 269623, 53840, 1694, 150922, 114900,
    80206, 335519, 300293, 150501, 310166, 255610, 80556, 28540, 129950, 80232, 1161, 270560,
    27538, 28083, 150882, 12138, 1404, 10930, 310445, 124925, 158132, 28691, 28728, 266538,
    129974, 104432, 79617, 64919, 10956, 150610, 311096, 28422, 53945, 35960, 28387, 266655,
    80484, 100909, 95352, 115762, 151021, 70606, 123223, 284656, 103286, 142822, 95123, 44050,
    286925, 169888, 158461, 36247, 112676, 28894, 292309, 14165, 158182, 163557, 222645, 53962,
    70884, 2361, 116614, 112581, 147269, 288055, 112604, 197567, 116685, 189575, 414023, 303664,
    54216, 197571, 116155, 101731, 101751, 233616, 201023, 294298, 321404, 268256, 2020, 269615,
    130000, 72014, 247689, 360294, 136767, 17803, 130489, 17813, 123686, 130527, 189356, 130617,
    190063, 112763, 189779, 16606, 167454, 196182, 105176, 51197, 104727, 124560, 62079, 168968,
    35201, 1848, 136516, 369329, 40577, 13471, 211611, 140122, 96231, 147303, 142899, 222735,
    81768, 209047, 101724, 285488, 229422, 258446, 125712, 39701, 361631, 258463, 2012, 169907,
    321992, 127431, 97534, 151443, 2749, 38257, 13936, 2784, 290128, 338088, 67023, 54174, 236604,
    13291, 73158, 117506, 73292, 360468, 273009, 302339, 131699, 273380, 378836, 229689, 389149,
    187165, 178273, 256065, 110131, 55726, 73413, 97890, 304465, 73536, 212056, 378439, 116980,
    111592, 229545, 268423, 177295, 67526, 294856, 252896, 334339, 82708, 152736, 320104, 365474,
    14598, 167254, 164718, 206733, 412516, 47140, 105813, 152964, 178801, 311693, 126396, 385436,
    294403, 30637, 16328, 158883, 74159, 309259, 98403, 143740, 64779, 2304, 1870, 112396, 116128,
    281658, 249721, 402240, 360424, 163585, 29644, 308968, 68668, 158546, 50065, 127783, 199912,
    46357, 2262, 64191, 117431, 44196, 261370, 97594, 4046, 338098, 2993, 200281, 14087, 28972,
    50084, 266772, 73150, 168588, 14379, 73276, 278071, 143799, 282540, 393646, 170267, 130761,
    147724, 84606, 218295, 125840, 143347, 74400, 237123, 279634, 84674, 181421, 83515, 374604,
    102187, 166036, 97987, 229696, 259402, 143990, 313073, 369146, 46213, 206635, 15308, 137384,
    339845, 117006, 161600, 110183, 243921, 159402, 105633, 17052, 55179, 273198, 152553, 369350,
    143455, 149274, 46565, 17176, 190427, 3424, 273219, 85024, 4940, 65745, 69250, 68799, 56235,
    304655, 302514, 39984, 268532, 162118, 84468, 309023, 105481, 222956, 4227, 166857, 229725,
    381010, 239888, 201307, 200458, 147783, 139513, 53136, 344157, 3296, 152587, 248643, 82691,
    337422, 206699, 85048, 139127, 56223, 62531, 153042, 74104, 41340, 144592, 362269, 295144,
    288412, 137767, 380137, 41402, 282773, 391557, 18372, 362352, 181963, 247264, 171471, 341236]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [320223, 124819, 398650, 331803, 149496, 171505, 139617, 400969, 118375, 357889, 239966, 213101,
    86367, 285537, 295405, 5786, 402735, 237447, 274139, 148068, 230379, 105949, 430824, 237488,
    305343, 368355, 256262, 145323, 316035, 426595, 201880, 417769, 6115, 395125, 256279, 63838,
    290421, 86771, 148142, 145369, 188690, 36932, 288665, 404218, 357518, 145562, 357523, 148154,
    333789, 148161, 310792, 198923, 274409, 383676, 19590, 6568, 333806, 19659, 110539, 87137,
    393806, 354820, 256552, 296025, 20278, 424314, 372732, 395762, 182729, 327782, 210050, 420644,
    38617, 329769, 354877, 107625, 172169, 412900, 303660, 119043, 417416, 420658, 429998, 291753,
    127996, 167756, 292219, 187639, 172329, 163288, 128072, 75025, 349148, 401217, 354450, 323579,
    57983, 301005, 119231, 348085, 367625, 422886, 418807, 183143, 318272, 251681, 371479, 256782,
    315886, 420705, 278336, 231161, 355908, 321323, 7394, 254398, 408937, 365948, 416507, 378472,
    88600, 21420, 323878, 32906, 88715, 357003, 414275, 385583, 379135, 21749, 430420, 267479,
    166571, 183570, 59078, 167910, 383999, 120142, 199048, 125061, 215030, 286116, 129569, 275853,
    155081, 76050, 421161, 382125, 332810, 418908, 89709, 328423, 329789, 419506, 406138, 368500,
    348486, 318453, 225173, 423573, 247427, 198018, 89840, 120467, 22813, 353012, 120550, 339172,
    129049, 414330, 276002, 90062, 242240, 332917, 373023, 354729, 358772, 232119, 195042, 307324,
    370186, 215737, 392408, 174258, 420753, 422704, 9442, 409208, 215845, 234523, 90981, 358842,
    156230, 186570, 24204, 9568, 349776, 156528, 60596, 9709, 307754, 430362, 339614, 91540,
    349866, 179907, 176994, 184941, 168831, 77422, 77484, 210493, 236260, 392479, 257728, 409283,
    420779, 363440, 138215, 219714, 401742, 188015, 146381, 409318, 100167, 259933, 396307,
    240208, 363496, 51966, 420820, 129439, 129303, 247596, 25059, 403854, 314506, 92338, 411280,
    372389, 308136, 238861, 260541, 60828, 204461, 286604, 270557, 134910, 207835, 430662, 146652,
    391104, 359509, 368240, 92730, 141621, 78454, 399469, 232955, 301443, 314651, 277288, 260623,
    430841, 204680, 126836, 25648, 157164, 157169, 33969, 162932, 141752, 356615, 157286, 383223,
    93024, 430851, 319132, 363737, 217313, 420877, 93652, 161776, 48082, 208633, 401936, 185573,
    37463, 400772, 284553, 37487, 139280, 100566, 37488, 61536, 185710, 106957, 378113, 210715,
    281395, 331321, 168347, 157718]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [48108, 48, 37518, 157753, 48218, 34509, 26650, 48810, 93965, 48449, 10030, 124442, 48509,
    43847, 269590, 78813, 26976, 314908, 69687, 161263, 44726, 94093, 124491, 150288, 161312,
    107827, 61671, 79079, 10352, 125511, 68310, 42760, 69889, 460, 10909, 10748, 95454, 10925,
    168407, 129695, 45811, 10599, 109249, 189457, 10771, 236142, 399, 27296, 576, 37695, 150049,
    287985, 187743, 236365, 111565, 287446, 247965, 217634, 160868, 28147, 79887, 27503, 109440,
    163080, 100791, 111542, 284608, 70996, 27833, 302307, 34479, 54036, 39046, 317092, 34696,
    268249, 128733, 115878, 11058, 11031, 53796, 44082, 48925, 11435, 71076, 12071, 377869,
    158209, 44036, 70798, 136934, 124591, 12324, 112530, 1662, 11250, 80453, 42874, 124617,
    280353, 3743, 185749, 45297, 314933, 147253, 288086, 46743, 200057, 375284, 357487, 189656,
    2924, 169946, 103732, 101892, 294538, 200696, 103499, 95005, 79705, 53825, 129932, 38961,
    101553, 321881, 97341, 136404, 95136, 43758, 272350, 161526, 12164, 115830, 117367, 311454,
    28762, 114940, 39917, 12393, 140094, 110007, 12407, 206491, 13952, 280936, 13130, 30912,
    109720, 167311, 147385, 29817, 266759, 116407, 80877, 158703, 131659, 16488, 117542, 325784,
    117591, 85661, 356847, 115072, 83645, 218372, 35744, 16162, 129371, 386189, 132727, 335688,
    49913, 320581, 269915, 158934, 158425, 255548, 112972, 130445, 62216, 279604, 151337, 50524,
    315713, 108929, 186921, 180368, 30907, 105337, 95899, 272651, 140241, 142293, 331076, 244299,
    40174, 375277, 179463, 168928, 130630, 290819, 95983, 143222, 105422, 178267, 226890, 117616,
    3051, 5371, 123748, 185969, 222988, 102152, 153263, 73597, 149219, 73687, 186011, 153294,
    286245, 137341, 149959, 73747, 310498, 210996, 56403, 367311, 243950, 170952, 243954, 311457,
    180736, 168649, 212755, 167566, 63443, 109039, 40399, 256103, 309040, 147520, 301849, 178153,
    110338, 29218, 18139, 304995, 97186, 227886, 30621, 16290, 278251, 262277, 102356, 112880,
    97259, 126442, 418686, 287822, 295295, 147953, 376145, 300839, 108495, 237484, 256219, 230397,
    425063, 370739, 288607, 390551, 69119, 425781, 374267, 402008, 57155, 425289, 224200, 355216,
    274680, 408840, 182782, 41586, 134035, 403449, 221327, 410331, 354555, 363286, 178890, 9320,
    419698, 9438, 166633, 184868, 402979, 197448, 307729, 372187, 184904, 91530, 114774, 124272,
    78040, 382418, 404727, 301378, 52063, 419100, 176667, 399425, 325517, 216738, 326271, 382511,
    92590, 291192, 342944, 217430]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [9994, 266316, 160676, 127252, 37580, 64036, 285985, 100749, 34616, 129828, 260696, 128504,
    94854, 125698, 247829, 10394, 53428, 79245, 103169, 52723, 46052, 48269, 241169, 136229,
    69856, 10337, 303901, 34568, 217505, 79273, 1733, 199535, 112276, 158032, 158102, 12021,
    101620, 11850, 114915, 150488, 220795, 311594, 82798, 97247, 62089, 74256, 109179, 314927,
    136285, 272088, 139027, 1169, 161516, 163821, 112334, 199762, 205849, 260905, 188404, 80943,
    147444, 81745, 42895, 116301, 200195, 180027, 168538, 175895, 81524, 255323, 181313, 212237,
    137192, 163204, 39807, 322019, 98051, 273215, 29098, 181129, 35801, 43313, 3637, 138882,
    374656, 332816, 249922, 376802, 384274, 387423, 24846, 25221, 48442, 26391]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [267839, 108710, 27039, 94232, 10101, 268022, 103049, 260696, 217507, 193340, 129828, 115403,
    107243, 46052, 241169, 64892, 128504, 125698, 136210, 123068, 43904, 112276, 70525, 158102,
    139075, 193724, 49901, 79947, 11408, 101620, 147439, 150488, 29455, 200195, 240431, 43068,
    255323, 101904, 72276, 96738, 282573, 405408, 273393, 3162, 126025, 273215, 132198, 237374,
    428585, 352275, 6619, 249922, 60087, 376802, 203895, 277118, 246624, 238773, 25221, 135036]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [108710, 266316, 127252, 94232, 100704, 268022, 26738, 10758, 103049, 100751, 260696, 217507,
    79245, 129828, 70234, 107243, 125698, 46052, 10337, 221347, 112297, 236318, 247829, 11818,
    123068, 267632, 199541, 52723, 314927, 43904, 112276, 158102, 11408, 101620, 42975, 303901,
    290815, 139075, 81524, 117559, 248610, 74575, 272088, 49901, 12021, 95651, 44810, 199731,
    114915, 150488, 63187, 188404, 1901, 169680, 200195, 82239, 43068, 175895, 116006, 250333,
    50631, 229883, 16500, 96738, 405408, 311594, 338151, 3162, 39807, 294576, 243883, 185994,
    322019, 111613, 98051, 273215, 123469, 136913, 153596, 84262, 138882, 18466, 141146, 237374,
    113978, 418743, 333921, 220629, 118932, 134057, 249922, 60087, 376802, 297385, 179787, 349637,
    203909, 387423, 277118, 240669, 48442, 247934, 353805]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [27039, 103049, 268022, 64036, 241169, 285985, 26802, 34616, 103169, 236088, 100751, 128504,
    199535, 136210, 34451, 28136, 199653, 247829, 100754, 10337, 69829, 34568, 294026, 64892,
    35268, 150488, 11951, 123068, 94432, 69856, 222466, 112276, 158102, 1733, 28289, 11850, 81524,
    101904, 185994, 82798, 62089, 74256, 115413, 139027, 1169, 163813, 199762, 1673, 280398,
    188404, 28737, 29455, 147444, 42895, 201059, 180027, 240431, 82239, 40080, 255323, 72276,
    212237, 250428, 162166, 137193, 163204, 39807, 255811, 98051, 3322, 132198, 181129, 281062,
    201469, 35801, 3637, 50376, 63248, 138882, 47232, 211210, 309632, 418743, 106542, 388734,
    384274, 47831, 331261, 134336, 399399, 176636, 238773, 25221, 135036, 324752, 252571, 233472,
    185717]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [267839, 298902, 103, 157753, 48218, 38775, 26650, 48449, 48509, 268022, 157950, 205423, 111542,
    303692, 27064, 107763, 10101, 94232, 103049, 161225, 115403, 94296, 193340, 103059, 129695,
    285990, 27296, 215, 169434, 222021, 66925, 124491, 69361, 272228, 94937, 226465, 27154, 79079,
    175765, 48201, 34451, 293175, 351837, 127372, 10200, 196411, 10352, 369525, 249576, 217634,
    310421, 123157, 150440, 129532, 211534, 109440, 303840, 312114, 123068, 37695, 1136, 71018,
    302153, 169562, 49901, 105256, 287364, 52663, 34580, 79947, 95558, 163710, 70368, 317567,
    158200, 112276, 53789, 30706, 115878, 28188, 44110, 114886, 101628, 150639, 44698, 351554,
    189597, 195279, 30799, 354415, 13661, 376035, 81223, 71662, 107362, 140617, 282573, 101999,
    15127, 83246, 137409, 158811, 159473, 56069, 254994, 35867, 35063, 11693, 136934, 101553,
    12330, 140101, 44082, 11408, 74276, 44810, 71051, 189559, 189614, 223127, 272545, 101681,
    54192, 308930, 242018, 81812, 243975, 103586, 206364, 197593, 167277, 163907, 29592, 340636,
    261559, 151297, 317593, 142954, 140245, 96532, 169946, 223648, 217703, 73178, 53036, 168936,
    341112, 35704, 84531, 212263, 249588, 405408, 164564, 273393, 3162, 74514, 255767, 286247,
    40341, 229528, 212738, 229587, 194270, 278025, 4838, 103499, 112504, 68368, 129932, 11983,
    321881, 28101, 28684, 11031, 11489, 43758, 272350, 193467, 39139, 269915, 243687, 149928,
    170650, 44124, 130298, 195372, 28762, 29455, 240483, 114940, 180560, 36163, 12393, 409996,
    103436, 166016, 389750, 50441, 211793, 357778, 163118, 159045, 270881, 371379, 97555, 351848,
    206491, 13047, 303143, 151337, 104896, 164072, 43068, 30912, 39751, 210982, 30957, 163146,
    167311, 104917, 151478, 304266, 95899, 327302, 49777, 29798, 301835, 164201, 255323, 80888,
    12584, 211894, 326522, 222891, 130670, 168621, 250428, 117616, 180907, 16581, 279348, 153220,
    354421, 311594, 83454, 96914, 165873, 72466, 3141, 262374, 392842, 50912, 40936, 278166,
    222277, 84806, 273427, 137341, 179534, 149958, 290205, 210996, 197681, 170907, 367311, 55162,
    4584, 41147, 158798, 209276, 167525, 206056, 370684, 110247, 344169, 105757, 65647, 288119,
    66608, 63443, 262159, 85104, 362347, 362416, 198398, 351744, 56812, 211204, 365654, 145294,
    149574, 234073, 320845, 19647, 359594, 364192, 327889, 389736, 427118, 251672, 389081, 415172,
    119471, 309831, 251699, 372030, 381363, 271832, 413212, 408258, 283572, 253394, 192530,
    377709, 219416, 129008, 401485, 375358, 371715, 228755, 44502, 426676, 427317, 60087, 376802,
    366355, 232154, 184537, 311556, 280201, 246491, 354353, 124272, 77735, 302447, 281989, 403720,
    363534, 384765, 225887, 290651, 246624, 301378, 238773, 240669, 257900, 325517, 376989, 66764,
    252496, 185279, 423842, 175104, 243443, 308535]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [48108, 34509, 108710, 61556, 293757, 260696, 124442, 93965, 37555, 284608, 128504, 161263,
    42760, 69889, 43847, 69687, 44726, 34479, 150049, 269590, 300212, 27503, 136404, 71076,
    187743, 103732, 150288, 158209, 125698, 12164, 80453, 54553, 179484, 325784, 178267, 85661,
    83645, 34696, 53825, 38961, 97341, 128733, 101078, 229060, 64892, 286833, 48925, 115830,
    42874, 317092, 46052, 268504, 288086, 200195, 315713, 343377, 2924, 13130, 109720, 30967,
    29771, 50585, 103790, 294538, 105422, 123405, 107496, 186011, 153294, 273132, 268433, 153344,
    15631, 410675, 352275, 402008, 429665, 215864, 25221, 135354, 363653, 395931]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [38766, 100646, 34394, 260696, 108710, 26685, 26637, 94430, 124442, 34373, 286010, 93955, 48519,
    252735, 248199, 150288, 180193, 104525, 128469, 241178, 142720, 271376, 34479, 27503, 301745,
    43699, 338048, 48907, 115830, 150476, 168422, 269590, 277831, 261032, 158208, 28373, 101013,
    1673, 208841, 46714, 158312, 272112, 351865, 103790, 84560, 190122, 229515, 48464, 64892,
    45386, 48925, 112334, 42874, 124617, 48846, 284652, 104166, 105287, 382673, 46756, 30967,
    29771, 14303, 178131, 242441, 85661, 123405, 15218, 69246, 321302, 268433, 421584, 110456,
    352275, 310646, 19624, 191257, 289088, 255230, 330964, 331254, 308207, 246848]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [48108, 38766, 100646, 108710, 260696, 27231, 248199, 284608, 161262, 34394, 34373, 69889,
    241178, 180193, 142720, 34479, 107243, 150049, 44726, 269590, 48519, 221347, 28240, 187743,
    46052, 150288, 125698, 48907, 12164, 115830, 80453, 71076, 302307, 351865, 105422, 83645,
    187519, 158208, 38961, 28373, 101078, 42874, 158425, 208841, 382673, 180788, 288086, 2538,
    46756, 200195, 343377, 13130, 109720, 50631, 178962, 294538, 242441, 123405, 39800, 186011,
    153294, 31420, 368569, 268433, 164362, 153344, 15631, 290970, 410675, 295477, 415337, 402008,
    310646, 19624, 331254, 246848, 363653]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [26603, 34509, 34394, 26685, 34373, 93965, 124442, 128504, 286010, 94430, 161263, 128469,
    150969, 104525, 43847, 142720, 53825, 168422, 69687, 44726, 43699, 115413, 460, 27503, 136404,
    27039, 1254, 95136, 1673, 80453, 46052, 351865, 303646, 95005, 261032, 158209, 268241, 38961,
    279599, 128733, 320581, 229060, 64892, 101614, 48925, 112334, 115830, 42874, 299125, 255869,
    3836, 243741, 169705, 315713, 2924, 35599, 4083, 30967, 29771, 116025, 54553, 103790, 137092,
    130640, 179484, 85661, 16575, 244045, 279908, 72648, 45557, 67064, 335652, 85776, 36625,
    212803, 408650, 362445, 310646, 191257, 420273, 402090, 127183, 7432, 45673, 330964, 192149,
    315480, 258968, 25221, 277165, 363653]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [48108, 285613, 108710, 157753, 48218, 48810, 48449, 37555, 314908, 10101, 48509, 94232, 268022,
    269590, 103049, 111542, 43847, 266364, 27231, 293757, 260696, 44726, 94093, 26738, 124491,
    150288, 161262, 106967, 10337, 10758, 107243, 242104, 42760, 69889, 217507, 10748, 27296,
    236318, 129695, 161312, 79887, 115403, 150049, 28147, 79079, 300212, 129749, 576, 37695,
    284608, 11031, 247965, 217634, 330148, 187743, 221347, 109440, 303901, 46052, 161431, 123068,
    124591, 266478, 287446, 287366, 228033, 52723, 317567, 34479, 49901, 70525, 11435, 39139,
    71076, 42975, 302307, 103732, 10352, 43904, 79705, 158208, 125698, 101078, 28188, 286833,
    11408, 48925, 269915, 12164, 101628, 314933, 163375, 169946, 108755, 112276, 45246, 136934,
    101553, 266628, 115878, 12324, 43758, 115830, 80453, 124617, 13299, 294538, 170088, 288119,
    103499, 95005, 35063, 38961, 95332, 105256, 158425, 44810, 185749, 150488, 180788, 311454,
    288086, 200057, 357487, 253879, 303139, 151337, 200195, 343377, 13130, 109720, 236184, 128876,
    272651, 140241, 147385, 175895, 80888, 54960, 12584, 244299, 50631, 117542, 325784, 405408,
    85661, 356847, 222988, 294576, 83645, 3375, 273215, 159473, 65647, 63443, 153344, 47008,
    256103, 97142, 85842, 248063, 43306, 43313, 335688, 272088, 12221, 112504, 268249, 11693,
    129932, 97341, 44082, 158303, 42874, 128747, 45297, 44124, 80962, 130298, 117367, 193957,
    29455, 240483, 142220, 114940, 112440, 48279, 166252, 315713, 81370, 82239, 43068, 109532,
    321368, 71910, 142954, 105337, 95899, 220813, 223291, 29798, 301835, 164201, 335572, 211894,
    217703, 217808, 53036, 375277, 179463, 220543, 131659, 72276, 168936, 16500, 327271, 176095,
    290819, 222891, 95983, 96738, 193724, 282546, 136800, 143222, 105422, 178267, 282573, 117616,
    180907, 3051, 123405, 5371, 354421, 248228, 165873, 3162, 262374, 392836, 164592, 40289,
    149219, 255767, 107496, 85681, 186011, 153294, 286245, 40341, 229528, 210996, 4505, 56403,
    126025, 367311, 4584, 243950, 243954, 311457, 209276, 212755, 206056, 158811, 370684, 110247,
    36625, 109039, 15631, 300552, 268459, 254994, 301849, 41274, 38522, 181623, 18139, 38547,
    400646, 123469, 200696, 273279, 418686, 410936, 198398, 18466, 394457, 237374, 108495, 256219,
    56812, 221250, 425063, 262790, 390551, 213361, 320845, 423128, 402008, 6485, 425289, 195570,
    429665, 306837, 249922, 129008, 22822, 354555, 406783, 60087, 376802, 276411, 366355, 385404,
    232154, 276429, 90862, 9320, 419698, 271915, 166633, 203895, 203909, 186292, 207700, 347725,
    265032, 184868, 197448, 307729, 372187, 387423, 60739, 187993, 413634, 415556, 399399, 277118,
    52015, 301378, 238773, 240669, 325517, 279528, 92590, 385948, 243443, 400103, 279778, 135354,
    424586, 412464, 394116, 395931, 308535, 168291, 363756, 102977, 234961, 48442, 61498, 38742,
    247934, 42511, 377291]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [266316, 37518, 127252, 34509, 61556, 26976, 48, 78813, 93965, 68310, 10909, 95454, 10599,
    160868, 129828, 399, 314927, 189457, 10771, 11818, 157813, 168407, 48907, 70996, 111565,
    104194, 70798, 53796, 95651, 199731, 140046, 317092, 236365, 46741, 139075, 117379, 2924,
    179484, 117591, 111644, 100791, 34696, 44036, 70855, 287985, 147253, 272579, 13007, 209123,
    279604, 13952, 30907, 67194, 39774, 16488, 130630, 226890, 311594, 123748, 243883, 339686,
    110338, 48588, 74575, 97186, 62051, 222416, 194413, 230397, 370739, 363286, 297385, 179787,
    340789, 340397, 382418, 404727, 284364, 419100, 66297, 227956]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [38766, 298902, 169434, 157950, 38775, 161225, 215, 241178, 34451, 285990, 123157, 48201,
    160868, 193340, 303692, 26802, 272228, 351837, 226465, 46700, 108373, 302153, 48519, 34580,
    48907, 169562, 351892, 157813, 30706, 28369, 71018, 70855, 236169, 351554, 101681, 62298,
    249588, 170402, 34696, 104194, 158204, 140101, 79947, 199731, 44110, 140046, 81661, 272545,
    13007, 67164, 13047, 12449, 351865, 242288, 142293, 178962, 83092, 101999, 84531, 15127,
    153220, 111644, 212738, 368573, 164362, 187519, 105195, 50325, 48588, 252985, 72725, 97186,
    159578, 177534, 288425, 123952, 234073, 242229, 184537, 311562, 60517, 156525, 378584, 340397,
    124272, 376989, 246848, 176804]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [266316, 37518, 45165, 127252, 61556, 26976, 108726, 157950, 215, 94415, 79007, 193340, 303692,
    189457, 285990, 48519, 314927, 351837, 226465, 160868, 157813, 48907, 104194, 128633, 39397,
    46700, 95651, 108373, 71018, 70855, 140046, 139075, 62298, 34696, 1386, 140101, 150897, 95558,
    199731, 95432, 11841, 81661, 239758, 272579, 117379, 67164, 279604, 116324, 13047, 351892,
    39774, 193711, 130670, 101999, 226890, 84531, 15127, 153220, 111644, 83454, 159320, 140764,
    339686, 273132, 190186, 85777, 261723, 85104, 270612, 40509, 48588, 74561, 123477, 97186,
    159578, 222416, 288425, 194413, 295305, 419859, 230397, 234073, 62569, 370765, 242229, 297385,
    340397, 124272, 146964, 217382, 404850, 66297, 385042]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [267839, 37518, 61556, 26650, 34509, 124442, 78813, 93965, 10909, 193340, 303692, 10599, 95454,
    48519, 272228, 189457, 351837, 226465, 38996, 100791, 104194, 95558, 46743, 130670, 179484,
    111644, 34696, 53825, 70798, 53796, 48907, 71018, 147253, 272545, 2924, 30907, 280936, 235304,
    255323, 142293, 101999, 226890, 15127, 153220, 273132, 137341, 137409, 270612, 288425, 234073,
    374267, 6619, 370767, 363286, 124272, 382418, 419100, 25221, 185275]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [267839, 26603, 298902, 103, 34509, 26650, 93965, 268022, 48509, 124442, 128504, 107763, 69849,
    103049, 161263, 27195, 460, 314908, 78813, 27039, 69687, 269865, 100791, 66925, 69361, 34696,
    27296, 272228, 103059, 10352, 10925, 44726, 94937, 308868, 10622, 109336, 310421, 249576,
    34479, 123068, 107827, 79674, 43847, 107841, 37695, 217634, 199653, 187743, 27503, 136404,
    241169, 42760, 115413, 28289, 158209, 320581, 64892, 95558, 177297, 39046, 179056, 317092,
    158370, 53825, 266628, 71097, 1673, 70368, 129532, 128733, 105256, 74276, 128745, 95005,
    377869, 1254, 268249, 95136, 293885, 1469, 44773, 12071, 3743, 320064, 71662, 261559, 254964,
    72276, 223352, 130630, 176108, 131739, 178267, 180921, 151898, 56069, 38961, 112530, 161526,
    1662, 80453, 299133, 36038, 28136, 1226, 39917, 12393, 50441, 104850, 151297, 197614, 40029,
    2924, 30912, 44223, 107362, 303646, 142968, 169946, 12584, 101904, 131617, 128888, 137092,
    96738, 179484, 105422, 35704, 85661, 107471, 164564, 129203, 170952, 144121, 4846, 65647,
    107536, 55270, 241413, 71510, 294026, 101553, 272350, 48925, 95694, 268504, 288086, 80652,
    29455, 335542, 13610, 222605, 2611, 163907, 211793, 346718, 2643, 243741, 163118, 61899,
    206491, 13047, 201059, 108929, 71847, 30907, 240431, 280936, 13130, 40073, 30957, 104917,
    40080, 30967, 164201, 255323, 80877, 80888, 270914, 158703, 73178, 375277, 250428, 170291,
    15127, 290908, 244045, 291650, 162166, 42820, 249760, 294778, 412964, 190143, 40936, 4302,
    73597, 278166, 241303, 286247, 229528, 310498, 4547, 315740, 4606, 167173, 85733, 167525,
    83673, 45557, 370684, 291694, 137486, 36625, 131142, 132248, 63460, 255957, 254994, 259072,
    56080, 178153, 305087, 113649, 397903, 351752, 273979, 381240, 267983, 6619, 327853, 87918,
    368457, 357278, 251576, 75052, 423700, 352677, 327889, 275006, 346314, 358342, 316348, 154180,
    430608, 415172, 251699, 383890, 285807, 75357, 88355, 345024, 7432, 183299, 271832, 367730,
    296678, 183393, 413883, 408258, 283548, 283572, 287150, 280557, 260580, 69529, 330964, 192149,
    221327, 225196, 379591, 307332, 178890, 9320, 328787, 430865, 280201, 124272, 315480, 403720,
    401748, 331279, 42167, 363534, 278814, 258972, 382418, 404727, 405228, 176636, 398436, 238773,
    240669, 246679, 419100, 25221, 277165, 169108, 430644, 62836, 92590, 258123, 61015, 324752,
    345913, 252584, 377112, 258182, 345961, 363653, 350112, 269564, 333511, 356628, 165787]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [37518, 48, 26685, 157753, 78932, 161377, 180176, 285985, 69889, 129695, 100754, 34451, 70327,
    127372, 45811, 34639, 193340, 111542, 399, 103169, 10909, 95454, 236142, 260747, 111565,
    287353, 287985, 406952, 300, 136210, 70032, 39210, 80429, 104135, 294538, 79079, 189457,
    53796, 71076, 325784, 117591, 222466, 136935, 158032, 115878, 124617, 1722, 185749, 147439,
    46743, 344042, 2574, 2696, 13952, 109720, 371565, 103732, 278100, 370727, 50249, 70577,
    103499, 112504, 168451, 163813, 124591, 61780, 11058, 44082, 43758, 193465, 280398, 12164,
    115826, 42874, 158934, 35268, 211627, 220795, 198496, 200884, 211063, 180445, 14751, 389750,
    179334, 126060, 2680, 169680, 151337, 243755, 255666, 105337, 147385, 266759, 101892, 277960,
    229883, 179463, 151620, 168621, 95983, 212237, 50687, 115050, 356847, 229916, 128900, 115072,
    170068, 185969, 300130, 293278, 102152, 153263, 50912, 149219, 418603, 186011, 255811, 113306,
    180736, 55909, 218372, 193815, 132198, 63443, 40399, 321449, 352578, 167742, 263658, 411973,
    111484, 167771, 343967, 420439, 424079, 315385, 172867, 215336, 166633, 203895, 331261,
    301378, 325517, 326271, 47994, 382511, 291192]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [38775, 26685, 157753, 93922, 48449, 205423, 34394, 161225, 303692, 94296, 111542, 94232, 26734,
    94430, 43699, 226465, 95454, 222021, 175765, 10200, 260747, 351837, 150440, 163710, 196411,
    34451, 104525, 272271, 71018, 193340, 34580, 168422, 34639, 300, 42531, 79079, 38996, 35872,
    158200, 150969, 169562, 354415, 211894, 124491, 115878, 1136, 49632, 229060, 44810, 111867,
    169543, 302153, 165854, 340636, 29771, 130670, 327372, 84985, 259747, 112504, 261032, 112276,
    53789, 27951, 28101, 11489, 44082, 11408, 158934, 189559, 287364, 149928, 189614, 223127,
    161842, 166016, 389750, 126060, 270881, 169705, 303143, 43068, 210982, 272789, 4083, 167311,
    327302, 200314, 223648, 326522, 244026, 81562, 14967, 103790, 117542, 101999, 356847, 153220,
    311616, 311594, 3162, 50912, 418603, 222277, 40333, 15286, 40341, 137409, 288322, 367311,
    188527, 244098, 194225, 151836, 85776, 63443, 341738, 384609, 251672, 194791, 119471, 127183,
    420439, 154376, 422220, 339916, 219416, 375358, 228755, 60087, 156084, 187993, 77735, 426701,
    246624, 174994, 368161, 301378, 325517, 252496, 185279]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [48108, 48218, 48449, 94296, 38775, 37555, 303692, 269590, 94232, 111542, 157753, 399, 10200,
    95454, 236142, 193340, 293757, 129695, 69889, 34580, 52663, 136210, 10909, 351837, 196411,
    189457, 38996, 53796, 103732, 294538, 124491, 150049, 12164, 71018, 71076, 46052, 46743,
    357487, 109720, 140617, 211894, 130670, 117542, 325784, 117591, 63443, 268459, 79079, 124591,
    1136, 44082, 11408, 115830, 42874, 189559, 287364, 149928, 114940, 351848, 169705, 303143,
    151337, 43068, 101831, 167311, 29771, 105337, 266759, 130054, 101892, 142293, 14967, 95983,
    282573, 50687, 123748, 185969, 262374, 153263, 50912, 149219, 186011, 137409, 367311, 209276,
    218372, 193815, 256103, 425289, 274419, 228755, 60087, 366355, 166633, 187993, 277118, 246624,
    301378, 325517, 430892, 326271, 188059, 252496, 185279, 61026, 92922, 135354]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [38775, 26685, 93922, 205423, 180176, 78932, 94119, 100695, 94232, 178927, 69889, 38806, 43699,
    39276, 399, 254, 34451, 94456, 222021, 95454, 34639, 260747, 70190, 112130, 94430, 111567,
    34580, 287353, 351837, 71018, 39210, 94605, 266549, 169543, 104135, 11574, 196411, 222466,
    233557, 150790, 35872, 261032, 302145, 11353, 168422, 136210, 70032, 35825, 136935, 158032,
    150969, 49632, 61780, 229060, 80429, 280398, 79546, 2574, 266991, 255666, 29771, 65332,
    142244, 14967, 167428, 327372, 170319, 43212, 178342, 55909, 259747, 235273, 70585, 104542,
    35936, 64797, 27951, 168451, 163821, 1150, 158934, 44810, 260859, 127400, 111867, 35268,
    287364, 107054, 149034, 211627, 170679, 211063, 14751, 126060, 2680, 169705, 239795, 371565,
    223648, 101892, 326523, 81562, 168621, 95614, 228360, 14435, 339678, 356847, 102050, 311620,
    3162, 102152, 153263, 222273, 40333, 15286, 137409, 255811, 244098, 151836, 84985, 250520,
    164330, 193815, 105757, 295056, 85776, 396034, 6457, 167742, 411973, 167763, 194791, 32864,
    154376, 365991, 377715, 428259, 301111, 375899, 405167, 160055, 187993, 377465, 308005,
    368161, 301378, 430892, 326271, 47994]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [111286, 63948, 93922, 260649, 63093, 10030, 63108, 78813, 27039, 128471, 111504, 107763, 48464,
    44726, 10071, 125477, 180176, 37605, 205444, 53397, 112090, 193314, 260704, 46034, 69799,
    123078, 26725, 460, 79063, 43699, 10295, 34942, 293644, 169403, 235273, 34530, 310421, 53439,
    94012, 139297, 111324, 315980, 49307, 272228, 43717, 104091, 112105, 268030, 248857, 125629,
    35812, 10925, 188214, 79777, 79213, 37957, 27868, 199229, 37803, 45895, 79386, 220380, 11244,
    303805, 282329, 222466, 39116, 95075, 53526, 291488, 123157, 269623, 80583, 11408, 142802,
    280398, 109437, 39478, 175794, 125230, 94899, 27759, 53859, 94605, 48201, 109241, 12144,
    169579, 375423, 1183, 136935, 208707, 243542, 39573, 69376, 39456, 255610, 260876, 111851,
    1825, 140052, 109444, 11204, 49415, 166954, 27687, 115661, 163729, 70064, 233557, 104746,
    61780, 269915, 11116, 810, 299042, 109336, 49482, 317092, 142822, 95475, 1150, 107122, 64017,
    188224, 35891, 79546, 94649, 35293, 10785, 64797, 127418, 103244, 103286, 28078, 2274, 80558,
    80565, 128707, 101213, 68511, 150969, 101098, 80429, 125789, 1750, 44038, 70842, 189549,
    12069, 266480, 70798, 112334, 266549, 299133, 1733, 39522, 95352, 30731, 63305, 150948, 38961,
    52881, 1161, 11706, 158934, 45290, 28499, 100993, 268249, 303696, 64393, 311096, 2361, 123278,
    40611, 96231, 147303, 2519, 43077, 65332, 103732, 161943, 312898, 105308, 69218, 136516,
    354392, 211627, 294052, 170679, 170135, 143025, 42881, 136644, 36190, 158307, 284815, 13618,
    158505, 270013, 103619, 201023, 266964, 280120, 40029, 14012, 158546, 103673, 2933, 280936,
    4069, 163392, 163164, 236188, 292311, 40125, 170729, 244013, 222265, 35673, 136502, 330796,
    103442, 236439, 270914, 272887, 243687, 96167, 85599, 29375, 143021, 111394, 247869, 209013,
    272575, 211063, 198664, 101284, 104799, 147365, 127734, 211667, 229422, 96269, 110026, 36202,
    123299, 71566, 2611, 12880, 163845, 38249, 325203, 108919, 321152, 159100, 294244, 340055,
    322712, 229455, 13974, 221152, 159107, 71358, 243602, 176958, 62241, 82189, 2945, 223262,
    14119, 128659, 176060, 379870, 130489, 206554, 181288, 350457, 73078, 242317, 73108, 3051,
    84602, 244269, 102129, 362070, 138807, 56365, 129203, 117686, 343411, 48569, 188482, 291039,
    31391, 322024, 117041, 200501, 250520, 278027, 411337, 4878, 3496, 30320, 309059, 102248,
    199933, 226693, 149034, 46155, 415804, 136531, 181245, 198496, 310450, 211086, 71157, 101308,
    206383, 200114, 123577, 268270, 178097, 211089, 71831, 71847, 162051, 30899, 35599, 127553,
    151216, 292375, 300093, 267032, 12470, 140350, 142968, 248935, 95914, 56300, 195407, 117477,
    131617, 270121, 411217, 233885, 110110, 147670, 101966, 393646, 31199, 143853, 233743, 117615,
    212263, 294554, 284848, 147703, 160982, 74400, 96844, 237123, 286691, 372246, 3162, 4196,
    392791, 236832, 101468, 18000, 82660, 15286, 158737, 43212, 36535, 117002, 181469, 31400,
    312196, 407831, 31449, 31464, 151836, 15507, 113306, 149274, 178342, 96936, 304344, 196636,
    164330, 144136, 131060, 271605, 401980, 218387, 188536, 151928, 132155, 255854, 137486, 36625,
    273223, 304563, 220186, 167242, 235562, 85024, 43271, 209316, 365474, 175828, 372507, 206746,
    65265, 136901, 299597, 271676, 31786, 181192, 168960, 195372, 95699, 101145, 103438, 292189,
    103637, 288174, 250290, 166822, 71325, 294465, 28968, 3035, 200314, 170214, 31104, 15023,
    31149, 31183, 130674, 194140, 179484, 110118, 14435, 290890, 127289, 299264, 228369]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [357799, 258512, 126140, 170035, 176124, 351910, 212045, 105509, 149220, 131979, 65169, 41030,
    144038, 5450, 273450, 73852, 255811, 241139, 63398, 243173, 5547, 158799, 198249, 218348,
    322221, 168649, 206056, 28654, 170489, 17176, 267113, 41178, 259772, 65643, 164350, 83728,
    304898, 351089, 18079, 229825, 69078, 241413, 83838, 319523, 117854, 261779, 325792, 46624,
    152868, 343457, 187533, 304950, 164737, 223453, 294726, 226706, 131358, 123911, 209403, 39839,
    84115, 313050, 103844, 295078, 3637, 30560, 294742, 107555, 220878, 141086, 16328, 212709,
    74206, 124560, 5292, 138885, 254908, 198236, 62220, 217807, 12449, 43116, 405697, 293472,
    220519, 130647, 159203, 406656, 159232, 389549, 170305, 118020, 143379, 55044, 16833, 16867,
    190149, 147484, 49839, 30046, 73908, 3296, 82691, 4899, 31647, 117113, 322650, 229853, 164398,
    83993, 199962, 16113, 29218, 144488, 322854, 84239, 149089, 208811, 337380, 74104, 208326,
    408447, 305087, 43358, 85922, 218529, 341165, 126418, 137728, 390498, 341203, 379456, 319580,
    287817, 329692, 268729, 230159, 190770, 273921, 291391, 351744, 118240, 381682, 351681,
    315745, 212976, 108478, 421021, 373572, 233994, 394450, 383558, 198856, 373920, 310570,
    223789, 223802, 18718, 331351, 230242, 18869, 235761, 105954, 270461, 423980, 421051, 293101,
    295568, 274211, 300877, 287528, 355505, 372646, 369652, 201901, 425781, 305419, 256299, 6191,
    148814, 394477, 149593, 309483, 267983, 32177, 201996, 292617, 408757, 251254, 334661, 234160,
    288678, 198923, 57119, 428906, 421067, 393780, 19693, 267923, 87137, 6671, 350883, 148196,
    393816, 47304, 393849, 394558, 251339, 182554, 242534, 344726, 409489, 295959, 133735, 373638,
    421080, 57432, 32313, 133779, 332098, 263303, 227917, 430702, 309632, 20244, 419972, 327736,
    256552, 62597, 311758, 305886, 67714, 267398, 146136, 391706, 6729, 313469, 110592, 146175,
    422585, 219098, 87612, 302725, 372751, 421101, 419750, 417111, 57829, 358237, 374828, 182999,
    341716, 167763, 402090, 407160, 275006, 423882, 316344, 370839, 164932, 119286, 214423,
    231093, 191828, 323687, 124152, 369036, 388500, 402124, 344000, 414206, 88329, 187884, 323730,
    326387, 278322, 260204, 263751, 278361, 88391, 421131, 346912, 321327, 7394, 358443, 154355,
    32836, 355959, 245468, 301085, 231336, 321541, 381224, 387789, 210091, 287130, 395260, 291835,
    192046, 410203, 361480, 283572, 428370, 418103, 7768, 245530, 253695, 21749, 58566, 183467,
    183485, 41784, 313827, 338752, 275375, 51417, 424646, 202894, 418865, 252163, 259881, 428015,
    289163, 172911, 384640, 257031, 360685, 231569, 347105, 406048, 224912, 231646, 323941,
    406085, 377540, 186801, 110802, 397026, 203078, 336299, 418891, 296763, 58953, 275541, 192296,
    203210, 219299, 275645, 296826, 423753, 89296, 410241, 356190, 109100, 245698, 168729, 306708,
    8002, 324017, 287331, 120142, 278449, 128109, 120164, 120198, 75980, 22487, 339011, 8222,
    51590, 313935, 103941, 264308, 237890, 245775, 22758, 398032, 428259, 219417, 247427, 366120,
    377981, 237969, 44994, 309908, 245838, 363293, 299733, 430905, 328538, 99401, 155353, 238073,
    184089, 99446, 215363, 414937, 114518, 349434, 249159, 103953, 22967, 392329, 90238, 380778,
    76467, 59494, 388624, 419796, 424460, 403489, 23182, 314125, 257386, 76567, 245947, 314156,
    192620, 413288, 386875, 246011, 8831, 155618, 241709, 400260, 357059, 373047, 367984, 231980,
    339241, 192873, 155771, 360980, 336563, 318619, 412269, 174057, 60010, 270323, 316839, 179988,
    276317, 156061, 9073, 37275, 207572, 360093, 328707, 60087, 267549]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, -1, 1) (0, 1,
  1) c64c450 = m64c450 := by decide +kernel
private noncomputable def c64c900 : List Nat :=
  [393578, 33563, 379289, 349560, 388050, 321079, 345531, 311556, 391953, 33578, 174297, 339361,
    373862, 345619, 400748, 23937, 412302, 328989, 121262, 60306, 370266, 121333, 342443, 388676,
    396443, 421436, 187978, 319858, 24163, 333185, 121468, 193231, 216092, 421229, 77539, 265168,
    381328, 126772, 406903, 426312, 134407, 121919, 351372, 185133, 91965, 149680, 409318, 284287,
    51940, 168195, 100180, 156820, 330696, 92067, 308005, 253453, 287728, 363496, 389003, 428940,
    78071, 384327, 430922, 246641, 25055, 390312, 278843, 368161, 398436, 232758, 354599, 134710,
    134725, 259979, 146497, 280677, 345772, 265494, 399429, 430930, 298153, 413351, 52084, 78303,
    373297, 226064, 240258, 353509, 279528, 148903, 138318, 25438, 430944, 134935, 47994, 204580,
    238920, 378671, 399469, 249435, 135177, 52250, 234799, 277387, 258182, 289819, 345961, 298338,
    430970, 165742, 135405, 289872, 157286, 350143, 157341, 402342, 233176, 333511, 25876, 271953,
    330732, 371851, 405296, 426896, 266023, 277576, 277584, 370614, 93381, 248178, 205032, 416221,
    368287, 233337, 93542, 298702, 373440, 207989, 350245, 430547, 127229, 122806, 122816, 327061,
    26249, 357681, 284523, 324960, 205279, 277764, 26404, 329592, 138695, 26453, 421252, 34292,
    123005, 168361]
private theorem eq64c900 : m64c450 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, -1, 1) (0, 1,
  1) c64c900 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (2, -1, 1) (0, 1, 1)
  ((c64c0 ++ c64c450) ++ c64c900) = m64 := (fastChain (fastChain eq64c0 eq64c450) eq64c900)
private noncomputable def c65 : List Nat :=
  [267839, 43539, 195203, 26603, 63067, 48112, 10009, 37521, 26650, 43579, 93955, 48221, 34509,
    37674, 10038, 43601, 269865, 205412, 94232, 123054, 150246, 298922, 283, 78932, 63173, 43847,
    78980, 272142, 68977, 112113, 100695, 193356, 79050, 270374, 10311, 150289, 107827, 61607,
    49242, 260747, 34607, 94341, 284606, 220097, 178927, 69908, 10422, 254, 279565, 45718, 64648,
    123100, 107841, 208488, 34639, 128504, 26959, 331046, 317031, 34451, 139843, 27195, 267937,
    10471, 330329, 308868, 157893, 64456, 139071, 61576, 187412, 236290, 333721, 158065, 70403,
    163749, 104269, 94945, 193444, 280320, 258406, 53691, 107054, 63148, 303887, 129934, 115860,
    150428, 161431, 123147, 11967, 115413, 310147, 52750, 42652, 35086, 123214, 71076, 49949,
    28134, 302489, 150729, 35222, 147221, 104135, 43960, 361589, 348594, 112170, 78969, 115608,
    284609, 94590, 148664, 217494, 158032, 52865, 68521, 158953, 28289, 27815, 360373, 199653,
    160716, 148644, 158102, 61802, 49715, 205849, 64950, 104484, 109402, 45867, 163821, 112561,
    158404, 161534, 104105, 11526, 54037, 147439, 129805, 11925, 29429, 344224, 2723, 64761,
    53840, 1282, 38101, 291517, 12324, 11031, 123261, 266655, 74276, 37969, 67087, 142930, 14783,
    199256, 304244, 14079, 62299, 317606, 221191, 81562, 131099, 350394, 97093, 53962, 100909,
    195824, 1256, 287245, 70709, 53796, 112548, 1694, 35268, 286168, 3743, 95424, 189596, 209430,
    229324, 63634, 294126, 142197, 355280, 12367, 101666, 142854, 212153, 259708, 185793, 179324,
    163907, 35517, 2680, 13987, 266991, 161898, 266998, 269675, 282445, 168538, 29798, 301839,
    326523, 117497, 233870, 179463, 147652, 131699, 304728, 233758, 340994, 320667, 244068,
    241303, 83550, 140788, 55077, 407636, 130897, 126249, 241365, 105688, 250509, 198749, 131049,
    195720, 259747, 335663, 85776, 132272, 36695, 55271, 368908, 177444, 233958, 211162, 236950,
    218469, 309237, 132672, 64778, 35396, 101562, 1408, 140304, 199762, 36036, 199739, 255548,
    290804, 81021, 256036, 188416, 112643, 258462, 364389, 189197, 39725, 151311, 159065, 164011,
    187090, 226791, 322345, 360463, 201098, 2248, 284715, 82239, 14923, 109547, 46374, 268569,
    101437, 46107, 229661, 229112, 73178, 143782, 46894, 84468, 112733, 327373, 143868, 143222,
    31206, 311608, 249588, 102033, 15127, 85651, 190082, 164558, 341133, 170012, 325285, 118035,
    123759, 74460, 73510, 170836, 244049, 74511, 278162, 170375, 83562, 262091, 310229, 36485,
    50973, 267880, 85733, 84987, 140872, 168660, 109878, 370727, 206714, 131196, 164718, 55293,
    85136, 240508, 319347, 147826, 262197, 281701, 262208, 288248, 226961, 206112, 208236, 199276,
    137717, 293311, 375324, 418686, 379785, 194452, 144913, 341312, 305214, 18662, 86434, 98685,
    98701, 244832, 327575, 368420, 182507, 126535, 368473, 388457, 309784, 245252, 7002, 397616,
    88168, 164949, 410150, 334995, 88302, 127187, 417918, 21465, 231408, 357395, 202843, 378167,
    328106, 390051, 257073, 430985, 296700, 340163, 231711, 33195, 377715, 41869, 406629, 76252,
    89972, 241592, 429818, 339203, 179209, 418937, 297125, 337750, 111021, 385404, 346513, 346605,
    271915, 281880, 269318, 373180, 178702, 331234, 418292, 66047, 204066, 121396, 64301, 343841,
    228828, 276976, 301328, 421367, 24987, 146412, 134559, 277122, 363560, 228883, 289747, 238817,
    25296, 62836, 134916, 260623, 233004, 374122, 93134, 375838, 359553, 277514, 207915, 405639,
    355147, 419563, 253526, 233358, 52485, 122783]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [78781, 160676, 37518, 9994, 69829, 94428, 104060, 38949, 61555, 26861, 235248, 136210, 139336,
    205598, 103054, 79107, 138729, 94408, 34568, 320568, 100770, 299006, 101596, 100751, 109199,
    66908, 10090, 106977, 69361, 260762, 27296, 39218, 139345, 1720, 222182, 289950, 221067,
    100791, 35421, 361418, 96204, 54404, 124436, 64512, 208645, 95454, 96111, 227840, 260905,
    28417, 42978, 54109, 200091, 101387, 95814, 81410, 15199, 226667, 164277, 187811, 325060,
    54696, 53418, 94278, 94980, 95317, 44677, 293908, 294038, 195353, 293890, 1335, 94547, 129762,
    375260, 140122, 299332, 180445, 280980, 373827, 206446, 82090, 127539, 62281, 112366, 178793,
    227811, 13346, 130054, 108983, 209589, 54991, 131660, 72306, 302339, 131731, 291650, 268663,
    299543, 50839, 374604, 44300, 153271, 132198, 162017, 4914, 15794, 102270, 304624, 380317,
    256151, 288701, 149914, 231195, 202967, 22889, 90457, 307357, 215845, 329200, 384793, 176799]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [34340, 298902, 9994, 26885, 69849, 34548, 26685, 94119, 27154, 79107, 10452, 64546, 61555,
    34580, 27064, 215, 39276, 37848, 103274, 315700, 101596, 69361, 34902, 221067, 45789, 375997,
    42708, 61773, 94625, 312835, 70368, 66924, 129711, 95454, 80521, 139345, 35978, 150977,
    108775, 94757, 176933, 284693, 95814, 360438, 84992, 34870, 52639, 281567, 210889, 53945,
    80542, 261022, 150749, 96194, 200091, 49773, 30957, 272860, 299473, 147405, 13346, 54696,
    16093, 103059, 267656, 52852, 49632, 95136, 80232, 107978, 95385, 158270, 293885, 44793,
    288028, 45994, 94547, 105287, 188415, 42978, 30799, 63731, 116669, 39930, 250214, 277921,
    304687, 163118, 84398, 112366, 227809, 130054, 54991, 365489, 137092, 291650, 97819, 268663,
    376080, 212530, 144121, 105124, 267127, 252898, 30240, 30259, 15794, 55379, 41220, 144420,
    30409, 325302, 408650, 380317, 241521, 149914, 162520, 186090, 231195, 291121, 367830, 341994,
    428086, 329809, 411566, 23268, 328844, 203819, 370278, 368071, 174468, 139714, 279998, 285261,
    366572, 280036, 398207, 258216]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [160676, 37518, 161377, 26685, 26861, 79161, 38949, 215, 235248, 136210, 94119, 64512, 139336,
    27154, 103054, 34568, 299006, 320568, 101596, 103059, 100751, 69361, 45789, 103274, 217484,
    66908, 124436, 27296, 66965, 42708, 150329, 281567, 139345, 294038, 227840, 289950, 100791,
    94432, 375997, 320581, 272350, 1720, 376029, 108775, 53418, 94278, 27385, 95454, 52852,
    128733, 293890, 260905, 150456, 103309, 129762, 54109, 200091, 54404, 101387, 80823, 15199,
    267127, 18099, 16093, 267657, 53825, 293908, 95136, 293885, 222014, 301869, 14726, 12393,
    110000, 180445, 39930, 302514, 277921, 104656, 320064, 304687, 4026, 101796, 62281, 381618,
    30912, 5337, 13346, 130054, 209589, 304298, 291650, 229906, 97819, 211966, 50847, 153271,
    313073, 272937, 126017, 167173, 118127, 132198, 30240, 162017, 15794, 116539, 102270, 392058,
    380317, 341331, 288701, 149914, 231195, 318330, 263897, 165170, 367830, 409029, 22889, 329809,
    90457, 307357, 215847, 368071, 285261, 329200, 384793]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [34340, 160676, 93914, 37518, 26885, 9994, 215, 26685, 61555, 235248, 27154, 157852, 79107,
    138729, 103054, 473, 109199, 10452, 315700, 100770, 103274, 79369, 39218, 101596, 100751,
    299006, 37848, 42708, 139345, 150977, 94625, 34902, 289950, 221067, 66924, 100791, 64512,
    34580, 375997, 80542, 222182, 284693, 95814, 34788, 45789, 281567, 52852, 12249, 80521, 96111,
    67005, 293890, 227840, 198473, 108775, 54109, 116669, 200091, 200940, 49773, 81410, 226667,
    164277, 54696, 16093, 1344, 12178, 267656, 35421, 150749, 293908, 49632, 95136, 199751, 80232,
    108872, 95385, 169218, 112027, 236351, 288028, 129762, 188415, 42978, 140199, 96204, 12669,
    64143, 226737, 277921, 115980, 82090, 62281, 112366, 272860, 227809, 108983, 209589, 54991,
    137092, 95614, 229906, 268663, 15199, 212530, 4427, 142377, 252789, 84992, 252898, 30240,
    55379, 116549, 396035, 162518, 57950, 58021, 202967, 428086, 90457, 328844, 368071, 139714,
    285261, 329200, 384793, 428102, 176799, 93299]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c70c0 : List Nat :=
  [267839, 26603, 298902, 34340, 103, 48112, 38775, 37521, 26650, 43577, 93965, 48221, 26685, 186,
    269865, 26972, 78824, 103049, 49223, 123054, 94430, 66924, 69849, 199360, 103072, 79050,
    34580, 27064, 27089, 34639, 215, 129711, 94232, 34548, 68977, 42549, 205391, 63173, 61607,
    10310, 27154, 243496, 27173, 94119, 193341, 69908, 34607, 100695, 150289, 61555, 79033,
    123100, 103059, 128504, 39276, 27187, 94456, 260747, 277831, 45965, 330329, 27721, 10718,
    317031, 271470, 79602, 112130, 26959, 169457, 103274, 308863, 186587, 315700, 335482, 80150,
    1344, 255596, 123147, 37848, 322429, 125573, 61773, 94625, 112027, 107054, 150428, 285660,
    124480, 148644, 375997, 42708, 95454, 70264, 233576, 124442, 208168, 298956, 52637, 35978,
    11250, 108775, 70368, 34870, 247673, 150729, 42652, 95410, 49715, 124525, 150610, 44793,
    199632, 104484, 46078, 148664, 210889, 70577, 12285, 287245, 139344, 136404, 95136, 151021,
    49956, 169543, 94757, 337856, 284609, 293945, 267656, 38086, 112511, 294026, 129981, 1117,
    12330, 95366, 94614, 2296, 36036, 64950, 34902, 103309, 96305, 104656, 68469, 115759, 35825,
    80232, 107978, 95385, 158270, 29301, 236347, 45994, 188416, 259708, 321405, 96395, 151463,
    211876, 62299, 272860, 164201, 126025, 149244, 15500, 267127, 171207, 229815, 53945, 38101,
    279599, 10930, 163821, 49623, 229060, 108872, 61726, 123261, 150981, 105287, 148978, 373826,
    13674, 277921, 163907, 35517, 2680, 72899, 223237, 186390, 39725, 177368, 13987, 351875,
    160927, 282445, 299473, 73089, 130054, 130607, 167125, 341088, 302334, 167428, 74368, 212482,
    243348, 268663, 325226, 127321, 131888, 185974, 299536, 243883, 376080, 4395, 161600, 46483,
    249528, 167186, 262134, 105124, 131086, 84992, 162011, 259747, 55993, 17226, 138827, 36742,
    278045, 55379, 41220, 164413, 55404, 144420, 322665, 195824, 150704, 12138, 261022, 1408,
    310437, 49632, 43925, 35133, 180386, 42978, 95680, 140199, 36079, 13518, 255544, 177381,
    290804, 243150, 142197, 169826, 247845, 54220, 81812, 200913, 54281, 116212, 284693, 178931,
    248885, 29644, 337973, 291328, 112065, 322345, 199919, 163608, 360438, 95864, 55695, 136767,
    294504, 262327, 143782, 330190, 304397, 137092, 95972, 14384, 278095, 170291, 142340, 131765,
    112763, 97819, 153220, 167470, 96811, 131914, 279632, 74460, 50892, 255744, 46955, 124761,
    222273, 15308, 407636, 130897, 15394, 17006, 338259, 117061, 127121, 212338, 152553, 15546,
    83655, 84985, 131049, 144121, 429400, 4846, 143528, 30215, 167568, 85776, 261433, 309212,
    240508, 55321, 131230, 361649, 144330, 177444, 281701, 303223, 179946, 262216, 181591, 344203,
    239934, 273248, 30409, 16075, 426397, 421531, 181802, 327389, 389198, 424792, 409622, 293311,
    408650, 375324, 133003, 374715, 213521, 256400, 383718, 106179, 251576, 254778, 355033,
    401217, 338421, 313604, 346314, 119231, 191784, 418805, 334995, 58147, 251699, 127183, 400454,
    417918, 355066, 296585, 390022, 172758, 255225, 283616, 21861, 291121, 296717, 173006, 411471,
    419440, 418134, 377715, 406629, 76188, 399855, 332840, 89817, 275997, 428086, 99456, 364847,
    59449, 411566, 99513, 23268, 59629, 203417, 210273, 285862, 120972, 37207, 413701, 215675,
    416995, 318642, 121088, 210347, 430815, 176526, 421330, 195100, 178890, 198115, 156070,
    405167, 328844, 373180, 178671, 276565, 427223, 184829, 193182, 174468, 246483, 258930,
    156731, 141454, 219669, 302429, 285261, 366572, 345703, 386934, 277132, 238728, 336903,
    373703, 388794, 375194, 62836, 25520, 204560]
private theorem eq70c0 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -3, 1) (0, 1, 1)
  c70c0 = m70c0 := by decide +kernel
private noncomputable def c70c450 : List Nat :=
  [359509, 366688, 398207, 319028, 61024, 425643, 100346, 354191, 329399, 388911]
private theorem eq70c450 : m70c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -3, 1) (0, 1,
  1) c70c450 = m70 := by decide +kernel
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -3, 1) (0, 1, 1)
  (c70c0 ++ c70c450) = m70 := (fastChain eq70c0 eq70c450)
private noncomputable def c71 : List Nat :=
  [43539, 9986, 48160, 34509, 43601, 34451, 208488, 283, 26844, 107827, 78969, 79107, 150280,
    43847, 272142, 10273, 188155, 10385, 178927, 64648, 107841, 199653, 125159, 221067, 42620,
    310147, 281593, 150790, 129934, 79895, 361591, 26885, 193444, 94590, 53854, 161534, 28402,
    312835, 249966, 68302, 158065, 350394, 254, 139843, 94945, 129451, 112548, 96194, 71614,
    163118, 13935, 14079, 29798, 322008, 147405, 167525, 100909, 95317, 71510, 80521, 101562,
    158032, 70709, 63685, 64892, 293885, 1662, 1776, 1673, 28558, 127400, 286168, 360375, 63634,
    188291, 142854, 71109, 200130, 304687, 164011, 226791, 161898, 84398, 13258, 268569, 54581,
    110091, 209605, 233870, 73292, 153208, 5371, 118045, 73510, 310229, 142377, 400140, 168666,
    161997, 270580, 252898, 206714, 17298, 212628, 236950, 117888, 230534, 402047, 224613, 88013,
    245252, 419476, 424865, 423255, 202843, 275380, 423021, 340163, 23236, 366290, 66047, 121396,
    258216, 335368, 207937]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 34353, 9986, 34394, 10002, 43554, 34325, 48160, 34373, 205589, 196411, 205423, 26836, 10273,
    34451, 26637, 78969, 165968, 317051, 369466, 49471, 157950, 79107, 38868, 10695, 95317,
    189127, 103209, 272358, 100784, 163748, 293025, 369116, 299150, 404024, 217463, 35171, 94945,
    43653, 303815, 11151, 44686, 80521, 48925, 1673, 127400, 109466, 38279, 67023, 320695, 167525,
    218460, 10385, 158200, 101562, 95198, 64892, 80381, 188386, 72795, 1662, 1776, 28136, 361591,
    46271, 233689, 304245, 4083, 322595, 143243, 189805, 72466, 130855, 310470, 166363, 50187,
    55932, 46565, 189925, 368900, 206803, 17499, 212106, 396034, 181829, 234132, 402047, 255187,
    202843, 275380, 428030, 423021, 329826, 210257, 386559, 379277, 378406]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [8, 43539, 34353, 34325, 43554, 205423, 26861, 205589, 196411, 43847, 129144, 178927, 217463,
    34451, 27503, 39210, 78969, 79895, 188155, 369466, 26637, 243486, 38868, 281593, 129934,
    199653, 299150, 10057, 107841, 150790, 80652, 404024, 11151, 44686, 48925, 28289, 109466,
    361591, 71662, 163118, 13935, 322239, 167525, 268459, 212106, 139843, 94945, 100909, 45218,
    71510, 158032, 64892, 80381, 112561, 72795, 1776, 281635, 1673, 28558, 127400, 266536, 142854,
    29520, 271558, 233689, 30957, 4083, 233870, 320695, 189805, 310470, 111599, 137409, 55932,
    46565, 252896, 143574, 14671, 206803, 17499, 309281, 398634, 230534, 402047, 382732, 224613,
    419476, 365991, 202843, 275380, 428030, 341994, 329826, 379267, 121396]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [8, 9986, 43554, 48160, 34509, 114, 79107, 26844, 124463, 43847, 10273, 283, 188155, 254,
    178927, 272142, 26885, 38868, 150790, 70811, 151043, 80263, 189127, 217463, 64648, 10452,
    310147, 27806, 129934, 101562, 103209, 361591, 100784, 10695, 188386, 1776, 165968, 249966,
    360375, 260996, 241188, 68302, 268175, 242153, 169434, 10385, 70113, 95317, 30690, 368555,
    80521, 293025, 127400, 317051, 49471, 316109, 404024, 320695, 218460, 35171, 94945, 193444,
    115784, 11151, 28209, 95198, 63685, 136612, 161534, 72795, 111867, 28136, 109466, 63634,
    142854, 96335, 226791, 187603, 211920, 222206, 14379, 348516, 73510, 166363, 170947, 55932,
    46565, 270580, 206699, 143574, 4924, 212628, 17499, 212106, 117888, 31986, 309281, 181829,
    234132, 230534, 255187, 424865, 172739, 423255, 202843, 423021, 340163, 210257, 192744,
    413799, 366290, 176978, 385406, 66047, 289671]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c75c0 : List Nat :=
  [43539, 26603, 298902, 26650, 93965, 43577, 26685, 298922, 78932, 37674, 69849, 269865, 94232,
    69361, 34580, 94119, 94190, 27089, 193352, 26861, 26959, 100695, 34548, 43847, 53418, 283,
    42549, 128572, 45789, 69908, 107827, 103059, 128504, 79033, 34639, 78969, 220097, 69687,
    34451, 27004, 139071, 123100, 243486, 43624, 260747, 254, 39276, 26802, 27154, 34678, 178927,
    27195, 267937, 308868, 64546, 317031, 108775, 330329, 331046, 315700, 10971, 94751, 104471,
    123147, 147196, 94430, 106995, 103274, 128747, 11967, 61576, 27503, 27385, 169457, 308863,
    188155, 158079, 79674, 70403, 64086, 53815, 63148, 66965, 79490, 125573, 267657, 179056,
    335146, 109357, 42708, 53565, 312835, 107054, 150428, 139843, 115413, 107841, 298956, 53490,
    375997, 281593, 210889, 53945, 124925, 360375, 70368, 100942, 94590, 70585, 294038, 11250,
    150618, 169238, 103309, 95454, 95136, 28402, 158953, 79895, 70264, 68469, 100909, 150790,
    71510, 163821, 158032, 2296, 61802, 61773, 28289, 139958, 199653, 38086, 35825, 68368, 53840,
    261022, 35978, 61726, 48925, 205849, 49956, 294026, 139344, 140304, 136404, 163798, 70709,
    49632, 293885, 39046, 255666, 147405, 161997, 105124, 186439, 55443, 12138, 104542, 377869,
    1254, 1117, 107978, 161534, 74276, 104105, 37969, 11526, 29301, 142197, 212153, 126983,
    300387, 2643, 261559, 321290, 13987, 30912, 5337, 14079, 29771, 29798, 268569, 46391, 272860,
    80823, 164201, 255323, 244331, 68736, 167525, 98090, 109878, 55270, 56080, 132371, 212648,
    294701, 97071, 30556, 158370, 95241, 310445, 229060, 80232, 35116, 64892, 95385, 28558, 44793,
    3743, 105287, 321424, 151394, 302514, 197597, 52972, 71614, 277921, 163907, 304687, 2680,
    346724, 72924, 163118, 164011, 13935, 322239, 101796, 266991, 13047, 161898, 360463, 187603,
    30957, 73020, 211876, 376117, 299473, 181305, 13346, 130054, 326523, 167366, 248262, 365489,
    233870, 72276, 167125, 73292, 117522, 302334, 14422, 190349, 180921, 97813, 268663, 82607,
    96811, 340994, 131888, 116935, 226928, 320667, 262078, 311152, 130897, 241365, 117826, 84985,
    198749, 142426, 17163, 429400, 267127, 259747, 132248, 370727, 255957, 36742, 368908, 303223,
    179623, 14671, 97083, 392927, 16075, 30443, 206145, 132672, 97121, 31849, 302675, 18151,
    104727, 267188, 262235, 72716, 294387, 262252, 131410, 200754, 350908, 313147, 3684, 71097,
    1662, 1673, 1694, 36036, 286168, 68391, 30755, 177381, 116121, 355280, 29455, 12367, 2466,
    116687, 81768, 39930, 97479, 116212, 200130, 320064, 101325, 189197, 151311, 187090, 270796,
    343366, 82903, 29644, 337973, 226791, 322345, 2186, 228190, 240431, 82239, 101827, 167310,
    30967, 73178, 294527, 143782, 304399, 137092, 84468, 96738, 178267, 170291, 74368, 131765,
    290908, 190082, 339678, 233758, 169992, 196544, 153208, 127321, 304473, 3118, 46955, 164596,
    153271, 376080, 147755, 16819, 409843, 310229, 187171, 313073, 31300, 407636, 239886, 125911,
    339900, 126017, 249528, 149244, 15500, 4606, 167173, 261643, 244098, 85733, 344149, 4740,
    143455, 144121, 168666, 4846, 30215, 167568, 153351, 30240, 83758, 30259, 319405, 259072,
    164718, 177444, 226956, 175991, 236950, 47112, 262216, 84056, 206821, 117242, 117888, 317813,
    208236, 181743, 170574, 181623, 161627, 30473, 30513, 250577, 126403, 168955, 355348, 137717,
    181802, 295144, 397551, 293311, 423632, 380317, 375324, 362347, 273979, 379785, 381240,
    271037, 258663, 67678, 230534, 256400, 327575, 241519, 357258, 57302, 371621, 402047, 126535]
private theorem eq75c0 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -1, 1) (0, 1, 1)
  c75c0 = m75c0 := by decide +kernel
private noncomputable def c75c450 : List Nat :=
  [398768, 106179, 355641, 149914, 213804, 224143, 382728, 57567, 20278, 274662, 57646, 41553,
    133980, 331474, 207307, 224613, 88013, 417095, 255456, 214300, 323578, 7002, 338423, 360584,
    88168, 346314, 403302, 194791, 249820, 256782, 58147, 383890, 419476, 127191, 355054, 417918,
    183299, 425840, 306407, 21465, 296678, 263897, 58340, 413212, 231408, 183393, 430713, 357395,
    423255, 418859, 255225, 291121, 275380, 69547, 186122, 341801, 224815, 334736, 334030, 166582,
    348353, 229191, 340163, 173142, 367830, 33195, 154979, 389622, 166182, 222119, 347203, 120181,
    177734, 192478, 188184, 195639, 377715, 406629, 399050, 249122, 89972, 76289, 379591, 364847,
    391895, 363316, 76550, 364869, 427627, 23236, 347620, 302075, 366290, 215847, 373180, 178671,
    361097, 345578, 411271, 322290, 33666, 370279, 368071, 121396, 156332, 210451, 165445, 392479,
    258930, 301288, 289716, 392112, 324572, 285261, 24987, 146412, 416708, 280036, 382418, 277122,
    388794, 188060, 25353, 375194, 62836, 25520, 207846, 314651, 61024, 260623, 359093, 92899,
    408016, 374122, 351473, 271249, 93134, 100346, 330848, 329399, 325551, 399532, 334433, 135870,
    355147, 419563, 253526, 423469, 217309, 363755, 236010, 333688, 314843, 377291, 353785,
    334236]
private theorem eq75c450 : m75c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -1, 1) (0, 1,
  1) c75c450 = m75 := by decide +kernel
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -1, 1) (0, 1, 1)
  (c75c0 ++ c75c450) = m75 := (fastChain eq75c0 eq75c450)
private noncomputable def c76 : List Nat :=
  [10009, 114814, 69657, 48221, 48112, 43601, 34509, 139336, 136210, 199360, 61592, 79090, 64036,
    49320, 79161, 26923, 94341, 34568, 150289, 10422, 272142, 79050, 64650, 61607, 53451, 34607,
    45718, 124436, 34479, 147120, 79432, 284606, 42620, 301599, 123054, 236290, 299150, 215,
    123214, 71076, 104135, 53691, 10049, 279565, 557, 43960, 34904, 361589, 150667, 109402,
    100791, 94945, 37848, 115608, 320581, 104410, 79887, 10038, 94286, 150329, 284609, 49336,
    112530, 68521, 160716, 62299, 193444, 34870, 320568, 150729, 53825, 147221, 63282, 12324,
    199762, 260859, 147439, 114900, 104484, 27833, 209430, 2723, 240508, 49242, 53962, 35396,
    42652, 35222, 11435, 258406, 55605, 304244, 163424, 179463, 341088, 111592, 181051, 3398,
    131142, 55293, 15794, 319347, 14638, 233958, 281701, 63786, 84070, 84149, 50376, 150704, 1282,
    129934, 128733, 291517, 11058, 112548, 79625, 44080, 272350, 158404, 61809, 266655, 28134,
    129805, 200795, 256036, 67087, 12393, 142864, 188416, 259708, 81812, 258462, 104656, 81281,
    39725, 198222, 159065, 239790, 284715, 14923, 160927, 269675, 29817, 101437, 14310, 153107,
    117497, 160964, 85661, 291650, 229906, 164558, 130765, 170012, 153220, 5371, 40837, 152411,
    50847, 163204, 278162, 83550, 54617, 36485, 272937, 5509, 118127, 250509, 252896, 67300, 3442,
    162017, 85136, 102270, 18099, 303209, 291622, 226961, 199976, 85845, 63656, 131364, 85521,
    262406, 223088, 63508, 350915, 84262, 74256, 288701, 421406, 383799, 371402, 397616, 75210,
    389080, 334995, 231205, 202843, 267479, 430985, 58779, 371493, 198001, 361359, 225119, 391013,
    241572, 429818, 321244, 269318, 345539, 378235, 418292, 63891, 204066, 204149, 343841, 228883,
    391084, 233004, 138447, 320131, 207920, 405639, 204844, 303606, 160547, 363795]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [267839, 34340, 114814, 34353, 37521, 34325, 38775, 78828, 48221, 199360, 26972, 208486, 103072,
    217463, 27064, 205589, 128484, 68977, 243496, 196411, 27173, 66925, 79161, 103049, 79050,
    34607, 115608, 215, 61607, 271470, 186587, 266364, 94286, 136244, 299150, 63173, 1344, 80059,
    10310, 52637, 64779, 199244, 104484, 46078, 124442, 129144, 205391, 94456, 27296, 34870,
    351827, 148664, 150729, 261032, 70781, 169543, 94625, 114900, 62299, 193444, 44686, 42652,
    129934, 38101, 320581, 12330, 95558, 199632, 94757, 107260, 282406, 170660, 259708, 96305,
    71662, 186390, 49782, 185974, 84992, 3398, 55995, 212106, 84093, 268218, 115759, 150704,
    11151, 35922, 150749, 1408, 10930, 43925, 124525, 293891, 61809, 127400, 109466, 42978,
    294285, 148978, 201560, 312628, 80652, 247845, 2507, 140064, 12393, 142864, 188416, 271492,
    200913, 166988, 250214, 104656, 211793, 270881, 160927, 107362, 244237, 130607, 124689,
    330176, 341088, 117542, 167428, 243348, 115083, 279364, 131914, 17973, 40273, 212338, 83655,
    46565, 252896, 240508, 190504, 41220, 281701, 179946, 288248, 30409, 126361, 426397, 389198,
    408650, 355033, 397616, 106284, 251699, 381363, 127183, 355908, 357003, 419496, 173006,
    165153, 418134, 76188, 379611, 195100, 405167, 378235, 184829, 302429, 92319, 148483, 33913,
    359509, 366688, 324752, 207937, 204844]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [267839, 114814, 34312, 34353, 38775, 69657, 34325, 94022, 78828, 208486, 49320, 139336, 43601,
    334, 66925, 103049, 26923, 79161, 66376, 27173, 53451, 10057, 34479, 236290, 34904, 299150,
    94286, 303756, 100791, 94456, 34922, 10310, 115608, 10530, 94704, 66908, 258391, 279565,
    27296, 320581, 270560, 124436, 270730, 280320, 35222, 127400, 94625, 114900, 80276, 222827,
    193444, 52774, 64779, 70674, 35872, 150814, 261032, 199244, 1282, 35960, 150981, 293891,
    71018, 105256, 266655, 95558, 169543, 107260, 170660, 166988, 151451, 170193, 371565, 163557,
    381185, 163424, 179463, 111592, 3398, 190427, 84093, 79705, 53825, 28540, 42642, 104432,
    35201, 10930, 112530, 11058, 43925, 112548, 61809, 260859, 109422, 42978, 95680, 294285,
    200795, 312628, 80652, 256038, 12393, 2574, 211793, 239790, 48351, 48289, 163608, 268534,
    130000, 247689, 168538, 130021, 14311, 50645, 229689, 85661, 291650, 97890, 50847, 17973,
    222403, 229696, 278162, 259266, 105553, 36485, 84765, 369146, 84853, 5509, 170952, 252896,
    131142, 40401, 291622, 98311, 84070, 30409, 126361, 140996, 199976, 41340, 362889, 75210,
    331404, 172507, 251699, 355908, 357003, 267479, 192179, 58779, 419496, 291907, 165153, 59009,
    155181, 380060, 405167, 409208, 179821, 396307, 421474, 391084, 33913, 324752, 139226, 308450,
    139021, 204844, 303606]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [267839, 34340, 10009, 37521, 38775, 48112, 48221, 103072, 43601, 199360, 68977, 34509, 208488,
    186, 27064, 279565, 64648, 272142, 66924, 150289, 215, 27173, 42620, 335482, 79050, 34607,
    10038, 61607, 10310, 271470, 361591, 266356, 63173, 34902, 80059, 46078, 78980, 94456, 37848,
    333721, 320581, 104484, 43960, 49242, 148644, 94945, 115608, 148664, 291517, 94625, 94757,
    123054, 129711, 193444, 34870, 284609, 64761, 1344, 150729, 150749, 42652, 129934, 35222,
    112561, 11435, 109402, 29429, 337856, 304244, 62299, 233958, 205391, 38101, 12324, 150981,
    49715, 199762, 64950, 129805, 160716, 344224, 96305, 14923, 179463, 118035, 185974, 84992,
    41220, 322657, 64778, 115759, 150704, 287245, 1408, 112548, 123261, 158270, 124525, 236347,
    348594, 42978, 148978, 127710, 200795, 80652, 256036, 189693, 188416, 259708, 250214, 258462,
    221131, 54281, 104656, 35517, 186390, 159065, 112065, 282445, 168538, 101437, 130607, 16495,
    14384, 153220, 5371, 404040, 50892, 244068, 54617, 36485, 4395, 212338, 105688, 138827, 85136,
    240508, 144330, 147826, 262197, 17397, 281701, 144420, 309237, 288248, 30409, 408650, 245252,
    162520, 397616, 334995, 231195, 202843, 430985, 89109, 165153, 429818, 428086, 329809, 59449,
    411566, 23268, 405167, 66047, 204149, 174468, 373703, 25296, 398207, 265724, 233004, 258216,
    207920, 207937, 405639]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c80c0 : List Nat :=
  [267839, 43539, 9986, 103, 48160, 34340, 48112, 37521, 43577, 26650, 93965, 48221, 26685, 34509,
    43601, 103059, 66924, 37675, 26974, 34788, 124480, 269865, 68977, 26844, 215, 63173, 43847,
    123054, 35171, 199360, 61555, 94119, 129711, 34580, 61607, 64648, 10422, 150289, 42620,
    208488, 26885, 272142, 39276, 34548, 107827, 205391, 283, 10311, 123100, 126936, 254, 178927,
    27088, 79107, 10452, 128504, 27154, 210896, 27195, 331046, 64950, 255596, 80263, 107054,
    115413, 315700, 271470, 150729, 150790, 1776, 94625, 11925, 288028, 221067, 79369, 103274,
    1344, 80542, 35086, 49725, 34971, 129805, 360373, 108775, 158065, 189253, 193444, 310147,
    281593, 129934, 249966, 123147, 70113, 94492, 308863, 129451, 158032, 101596, 54037, 34902,
    70368, 359965, 94945, 375997, 169218, 199762, 37969, 217618, 253615, 138729, 37848, 42708,
    284609, 52639, 148664, 109203, 210933, 100909, 267656, 35396, 80521, 129981, 42652, 136404,
    95136, 158270, 205849, 104484, 361591, 236351, 148644, 27502, 34870, 112511, 150704, 139344,
    163821, 80232, 123261, 150977, 11250, 44793, 11526, 68302, 159122, 266998, 103656, 317606,
    36401, 70577, 68469, 287245, 291517, 94614, 107978, 53796, 11435, 74276, 35268, 45994, 30763,
    63634, 142197, 193994, 177313, 35517, 284693, 49773, 84398, 95814, 242153, 304244, 272860,
    348516, 73510, 50892, 142377, 149244, 350394, 309237, 26959, 64778, 294006, 95317, 44017,
    115759, 294026, 12138, 1256, 38109, 101562, 35133, 95385, 161534, 28558, 28134, 94547, 147253,
    189596, 42978, 140199, 200795, 290804, 188291, 96194, 116669, 142854, 29488, 344224, 72849,
    14783, 221131, 52972, 123594, 72899, 223237, 211826, 169705, 13987, 161898, 337856, 360438,
    201687, 62299, 282445, 268569, 322008, 227809, 294504, 294527, 243824, 83280, 153220, 82607,
    3121, 65467, 376080, 310229, 4395, 164277, 407636, 125910, 338259, 127121, 105688, 250509,
    262134, 105098, 105124, 84992, 267127, 83723, 206699, 85122, 15794, 85136, 55379, 41220,
    17397, 30409, 117888, 117253, 16093, 38086, 268218, 195824, 1408, 63685, 108872, 286168,
    127708, 81021, 256036, 12367, 169826, 142899, 116687, 97440, 71117, 200913, 13602, 151276,
    54281, 116212, 277921, 104656, 123615, 115980, 321352, 186390, 317645, 127775, 96395, 177368,
    266991, 226791, 291328, 2248, 81370, 55695, 109551, 160927, 13258, 294102, 54581, 108983,
    209605, 211920, 262323, 365489, 167125, 137092, 73292, 84468, 14384, 97735, 217871, 164558,
    341133, 97819, 325226, 5371, 404042, 170836, 102172, 244076, 83562, 212530, 222273, 229528,
    252789, 5500, 126017, 144121, 309130, 168666, 109878, 30215, 167568, 252898, 132272, 30240,
    152802, 206714, 55293, 262170, 240508, 105775, 54677, 147826, 116549, 211162, 281701, 253989,
    236950, 262216, 144420, 322814, 117242, 325302, 408650, 379785, 197783, 410072, 98685, 282992,
    209780, 410841, 133415, 415089, 310671, 197877, 327575, 241521, 383490, 126535, 251576,
    245252, 387748, 397616, 191784, 161099, 313647, 418807, 410150, 419476, 410168, 281143,
    183236, 355066, 75592, 119648, 318345, 407758, 154480, 357395, 256974, 423255, 390022, 417207,
    21861, 390051, 202967, 348353, 231664, 310384, 387405, 423021, 340163, 430280, 33195, 249115,
    377715, 348469, 341959, 324248, 275997, 429818, 428086, 431001, 411566, 370952, 23268, 366290,
    405167, 176982, 385406, 328844, 426235, 66047, 370278, 368071, 174468, 139714, 356487, 279998,
    285261, 366572, 383274, 301328, 225858, 146391, 418517, 134559, 345703, 277122, 228883,
    122077, 259987, 138300]
private theorem eq80c0 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -3, 3) (0, 1, 1)
  c80c0 = m80c0 := by decide +kernel
private noncomputable def c80c450 : List Nat :=
  [375194, 314583, 185206, 62836, 333340, 78364, 204560, 359068, 381583, 315531, 428102, 374122,
    258216, 335368, 93120, 406580, 253526, 233358, 319264]
private theorem eq80c450 : m80c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -3, 3) (0, 1,
  1) c80c450 = m80 := by decide +kernel
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (4, -3, 3) (0, 1, 1)
  (c80c0 ++ c80c450) = m80 := (fastChain eq80c0 eq80c450)
private noncomputable def c81 : List Nat :=
  [111272, 10009, 26603, 93918, 69662, 195203, 150246, 157852, 94232, 205412, 10385, 112113,
    160676, 63067, 107841, 299006, 236290, 61576, 260747, 330329, 35421, 199345, 104135, 45718,
    78980, 100695, 473, 303887, 217494, 52852, 163907, 279564, 139071, 163749, 104269, 27806,
    94590, 281567, 53840, 12249, 28322, 35222, 147221, 123214, 52865, 67005, 293890, 233593,
    209430, 200091, 212216, 233758, 212628, 100770, 10273, 136308, 45867, 12178, 43902, 115776,
    44677, 125705, 70709, 35985, 293885, 129909, 3743, 147439, 11967, 109679, 226737, 151423,
    200940, 180627, 233870, 179463, 147652, 261948, 340994, 320667, 170343, 140788, 268375,
    105602, 85776, 177444, 396035, 293311, 388457, 323639, 309784, 311336, 207463, 214809, 375147,
    146412, 25296, 207915, 176799]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [298902, 69849, 205412, 94232, 103072, 150246, 150280, 186, 27173, 189527, 49223, 157867, 34639,
    27064, 27325, 124463, 94430, 10273, 35421, 70811, 285660, 193341, 10385, 243496, 79033, 30690,
    70264, 189127, 169434, 279564, 27806, 317031, 46078, 284606, 94324, 95454, 94590, 217494,
    151021, 260996, 70456, 377297, 220778, 260747, 79196, 53945, 293945, 12285, 45218, 115784,
    35978, 123214, 188386, 150610, 151043, 353849, 105287, 200091, 373826, 164201, 229361, 55993,
    304596, 212628, 136308, 210889, 12178, 35825, 368555, 310437, 67005, 49956, 61773, 111867,
    129909, 1335, 158953, 165968, 109679, 62195, 81151, 322556, 163907, 96335, 177025, 29644,
    268175, 112065, 14079, 14198, 29798, 29817, 299473, 81603, 130607, 189357, 179463, 14379,
    40831, 167428, 178987, 299536, 130890, 111599, 166363, 170947, 15546, 3286, 247200, 143528,
    132178, 171207, 189925, 4924, 177444, 293311, 19087, 283085, 213521, 32262, 41734, 291121,
    173006, 176526, 421330, 373180, 375147, 403796, 315490, 25520, 425643, 205093, 217289]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [10009, 26603, 298902, 69849, 195203, 205412, 103072, 94232, 186, 150246, 27173, 10038, 34639,
    473, 27064, 193341, 34451, 45718, 10273, 61576, 79033, 80150, 199653, 70403, 78980, 100695,
    10385, 330329, 27806, 95454, 64761, 70264, 43960, 312835, 46078, 317031, 94590, 217494, 35421,
    35978, 125159, 29798, 163749, 281567, 53945, 53840, 123214, 147439, 348594, 200091, 112366,
    164201, 4924, 212628, 139843, 260747, 210889, 35222, 70709, 140101, 112548, 49956, 61773,
    158953, 112170, 11967, 105287, 30799, 63731, 163907, 13935, 14923, 14079, 299473, 130607,
    233870, 179463, 311608, 233758, 127321, 299536, 105602, 143528, 177444, 293311, 375324,
    283085, 230534, 145578, 32262, 388457, 162520, 41734, 283616, 291121, 367830, 76289, 418937,
    373180, 280036, 25296, 25520, 378635, 66181, 207915]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [111272, 10009, 26603, 93918, 69662, 298902, 69849, 150246, 195203, 157852, 205412, 103072,
    112113, 27325, 63067, 27064, 157867, 285661, 10385, 210864, 35421, 52852, 45718, 169434,
    78980, 439, 473, 373907, 217494, 30690, 377297, 279564, 217537, 12249, 70811, 123214, 151043,
    1335, 353849, 70456, 233593, 200091, 96335, 164201, 212216, 100770, 10273, 27806, 45867,
    235392, 12178, 115776, 44677, 28322, 35985, 67005, 308926, 105287, 109679, 190001, 103589,
    151423, 200940, 14198, 229344, 40831, 261948, 167428, 83149, 304728, 299536, 320667, 170343,
    268375, 105602, 189925, 212628, 396035, 388457, 162520, 311336, 207463, 342671, 146412,
    388846, 25296, 25520, 207915, 176799, 217289]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,7,7) (0,1,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,5,5) (0,1,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,7,5) (0,1,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,5,7) (0,1,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,3,3) (0,1,1) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,3,3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,1,1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,3,1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,1,3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,1,1) (0,1,1) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,7,3) (0,1,1) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,5,1) (0,1,1) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,7,1) (0,1,1) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,5,3) (0,1,1) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,3,1) (0,1,1) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,3,7) (0,1,1) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,1,5) (0,1,1) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,3,5) (0,1,1) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,1,7) (0,1,1) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,1,3) (0,1,1) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (3,0,1) (2,1,1) (0,1,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-1,-1) (0,1,1) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-3,-3) (0,1,1) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-1,-3) (0,1,1) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-3,-1) (0,1,1) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,-1,-1) (0,1,1) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-5,-5) (0,1,1) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-7,-7) (0,1,1) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-5,-7) (0,1,1) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-7,-5) (0,1,1) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,-3,-3) (0,1,1) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-1,-5) (0,1,1) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-3,-7) (0,1,1) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-1,-7) (0,1,1) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-3,-5) (0,1,1) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,-1,-3) (0,1,1) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-5,-1) (0,1,1) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-7,-3) (0,1,1) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-5,-3) (0,1,1) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-7,-1) (0,1,1) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,-3,-1) (0,1,1) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (3,0,1) (2,-1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,7,-1) (0,1,1) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,5,-3) (0,1,1) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,7,-3) (0,1,1) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,5,-1) (0,1,1) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,3,-1) (0,1,1) R06.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,3,-5) (0,1,1) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,1,-7) (0,1,1) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,3,-7) (0,1,1) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,1,-5) (0,1,1) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,1,-3) (0,1,1) R06.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,7,-5) (0,1,1) R06.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,5,-7) (0,1,1) R06.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,7,-7) (0,1,1) R06.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,5,-5) (0,1,1) R06.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,3,-3) (0,1,1) R06.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,3,-1) (0,1,1) R06.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,1,-3) (0,1,1) R06.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,3,-3) (0,1,1) R06.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,1,-1) (0,1,1) R06.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,1,-1) (0,1,1) R06.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (3,0,1) (2,1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-1,7) (0,1,1) R06.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-3,5) (0,1,1) R06.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-1,5) (0,1,1) R06.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-3,7) (0,1,1) R06.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,-1,3) (0,1,1) R06.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-5,3) (0,1,1) R06.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-7,1) (0,1,1) R06.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-5,1) (0,1,1) R06.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-7,3) (0,1,1) R06.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,-3,1) (0,1,1) R06.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-1,3) (0,1,1) R06.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-3,1) (0,1,1) R06.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-1,1) (0,1,1) R06.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-3,3) (0,1,1) R06.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,-1,1) (0,1,1) R06.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-5,7) (0,1,1) R06.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-7,5) (0,1,1) R06.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-5,5) (0,1,1) R06.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (3,0,1) (8,-7,7) (0,1,1) R06.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (3,0,1) (4,-3,3) (0,1,1) R06.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (3,0,1) (2,-1,1) (0,1,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,0,0) (0,1,1) R06.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (3,0,1) (1,0,0) (0,1,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo8.R06.PosX

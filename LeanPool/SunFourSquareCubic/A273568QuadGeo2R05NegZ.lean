/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R05Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R05.NegZ
/-- Packed bitset 0 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask0 : Nat := sunMask% [
  "ffffff99f11599ff9dbbfbfffff95577f77g13/11f35599fffdfff115f1f1f513f13fd5f11dg12/9ff1951",
  "ff11f13f11599fff11391119b99993fbb3355d755g12/51bb11d5df5553b113f591f1139139519119g12/5",
  "fd5551ff1f9g108/11f151f9f11115d111bfbbbb9ff91177f777g12/19f391919f11539111f1f3f333b33b",
  "519119g12/1f99111fd1191ff311ffffff1393139b9f997fbbf3fddfddg12/91b311999f11f3b333f393f1",
  "ffffff59b31g13/55d755ffff5d51f11199f13111f1119bffddg24/11f71991ff1153f19ff1f1f113f1f95",
  "1f119g13/1f1311ff11fd9f99fd9f99ff99b9f9b999f9fbf9ffddddg13/b9bb9f99df9ffff99ff999ff9b9",
  "99fd9999g13/bbbbbfdfdddf55f555fdf55555d555dfddddffffff55d555g12/55f775d5dff5d7d775ffff",
  "ff77d55d55d7g14/55d555dfddddf9fbfd99fbf999fbf99bfbf99ffbf9g18/99fbf999fffbfbfbfbf9fbff",
  "ffffffd9fbf9g12/99fbff9ffbf9f5f7f5bbff33b3b7339b9d99bfbd99d7dd55g12/91b711919f11dfdddd",
  "f995f1939719f99519g12/d5d5759fdd9977f777bff33333b333bbbbbb3fbbb37fff7g19/b7bf33fbbbbbf",
  "7f7ffbbbbbbf3bbg14/33b3733fb3bb13f5519ff9dfffffffbbb9d91fb9d557f555g12/9bfbd99bbfd9fff",
  "ffff3b3f19fb159ffbbfbg12/13b951fffffff1f5f399ff931195f39bdd9bffffff5df5dg13/15f793919f",
  "93f3b7f3ffffff13bf9bd9fd9bg12/119593fffffff1f1f1fdf1f1f1d1f3fb99f9fff9f1f5d5f5g13/3b3f",
  "5fbbff3f391f1fffffff3b3fbf191f9g13/193f1ff93f9ffffffbbf33311bb5fffffff5fff5f57d75dg13/",
  "1b3f1939f1957d755f19bf333f319519319g12/1793111f9319f1f11399f1371191139bd99b3fb95f75d5d",
  "7g13/5f7f7d5df57539113ffffff13911b51911bg12/9999db1f95fbf7ff55ffffffdddfdddfffddffffff",
  "57df55g12/55ff55dfdfdd57df55f5dfff77df5d55df5dg12/55df555fff5d31f111bdf999b9dfb9bbdbf9",
  "3fb91b75d555g12/31b391b19f9173931ff1f1f3339119759139g12/3191113f911915f31199f111g12/1f",
  "b911ddfdddg12/11b315f19f11f39911f191f9fffffff5d55dg12/1191111f91191ff31bfff319g12/bfbb",
  "3ffff77g13/1fb3199fbf9b5f931fff93f91f971f5f9319g12/1f97199f9b19ffffff9ff1993ff3bf9f999",
  "f1ffd195fd55dg12/5ff75d9f9f397fb33bff9ff91f911d5f9119g18/3f91191ff1119ff9991fb111bfb99",
  "f1fb9115g17/1fb311bfbf995fb911ffb1f15fb1195ff119g12/1fb1111fb1fb3fff339dff11559f519f9f",
  "993fbf1177ff77g13/5bff1959f15fffffffd9ff9179f9955ff19g18/5f9ff9g108/"]

/-- Packed bitset 1 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask1 : Nat := sunMask% [
  "ffffff99ffff9fffffbbfbg26/bbfbff99fffffff1fffffffff7f3ffd5f9g20/dffdff3ff1ffffffff1ff5",
  "1f9b9dff3fbb77ddd7d7g13/bbbf7dddf575bb15fffffff1fd1ff59f11g19/5ff5g110/bbfbfbfbfffb7g1",
  "1/bffbff77g16/bbfbfbbffffbf7bbfbg12/73fbfbg24/1ffffbffffff1ffffb9bfffb7ffffbfdg16/bfff",
  "fb99fffbf3fffbg12/59g29/dfffb99fffb1ff1339bffdg28/7ffffffff73f1dfffffff77f1fbg24/7ff77",
  "fd9f9ffd9ff9fffff9ffb99df9fbf9ffdfddg13/bbfbffddffdg15/d9ffdffd9g19/dfdddg218/5f7ffbbf",
  "fbffff7ff9bbddfffffffd7fddg15/b7bff1bf9fdffddfffffff97f7fff9f59g19/dffddfffffffbfffbb3",
  "fffb3fbbfffffffff7g24/7bf37g17/bg24/7fffff33fdfbbg17/3fbbff77f5f7g12/bbfbfbbbbffbg17/b",
  "fffbfbg25/dfdffddffd75ffdf7g13/dfddg19/d5ffdff7fff7ffffff57ffffddfddg36/3fff1f3fbbffff",
  "ff9f7f5d5f7g13/bb3ffffbff3f7f5f7fffffff7f3fbf5f5g23/7g111/9f9fb99ff3fffffffbbdfdf3fb95",
  "g31/53b153ffffff17dg27/dfd5fff7g10/dfffdfdfffdfffffffd7ffdg19/dfffdfd7ffd7g12/ddffdg19",
  "/dg113/15fffbg18/dffd5fddfddg13/bbbbbff3bf7bf3b953g13/7f75g19/5fdf5f1fffffffff9bg12/bf",
  "bbbg25/9fbf9bdfffdfffffff1fd7ffdffb9bg30/bfff9f3ff3bf9fdbdfffffff5fd7dg16/77f9fdf3bfff",
  "37bffffff5fd7ff7ff33g19/7fd7ffdff5ffffffff1ff513bfbfff7fbf73g18/bfb73bbfbf9b7fbd5g10/5",
  "fb5ff53g19/5ff5g14/5fff57dfdfdf7fffd777fff7g18/d5df77g12/5fdfff55ff5g19/5fdg111/"]

/-- Packed bitset 2 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask2 : Nat := sunMask% [
  "ffffff99ffff9g35/bbfbg11/3fffffffff7f3fffff9g29/5g11/57g10/b77fff7f7g14/bff7fffffffbbg",
  "18/1bg22/5g115/bffffff7g11/bffbg20/bffbfbfffffff7g16/77fbg26/1ffffbffffff1ffffbdg10/bf",
  "dg16/bffffbfffffff7g16/59g29/dfffb99ffff3ff37bg33/7ffffffff73f5ffffffff77f1g29/7ffdff9",
  "g16/ddff9fffdffdfddg13/bbfbg23/9ffffff9g23/dg218/dffffbbffbg10/ddg10/dg18/bg10/dffffff",
  "fff7f7fffbf7g23/ddg13/3fffb3g117/bg23/bg29/bg32/dfffffdffdf7g54/dffffffffdg41/3g11/bf7",
  "fdd7f7g13/bbbg11/7g11/7fffff7g23/7g117/9ff3fffffffffdffffffbdg31/77f7ffffffff57dg29/dg",
  "15/dfffdfdfffdg11/dg25/d7g154/bffffbg21/ddffffddg13/bffbbg10/9g18/dg23/5f1fffffffffdg4",
  "9/dg11/1fd7g42/9fbfffbfdfdfffffffffdfdg39/dfdfffffffbg25/dff5ffffffff5ff5f7ffffff7fff7",
  "7g21/7g11/dg11/5ffdffdg23/5g14/5fff57g12/7ffff7g38/dfffd5g24/dg111/"]

/-- Packed bitset 3 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask3 : Nat := sunMask% [
  "fffffff9ff9fffff9g10/957fff7g15/3f3g11/b57fff3f7f7f3ffffffbg28/13fffffffffd577ffffffff",
  "bb73fdffd7g14/bb33fddffff3bf73ff93f3f7ff3ff3f1bbg21/5g114/7bffffff3ffbffffffffbffbbg19",
  "/bffbbbffbfbbffbf7bf7fbfb37fb3f77fbbg23/7f1fff3bffffff1ffb33dfffff7ffbf3g18/bff33fffff",
  "bbfbff73fff3f3ffffff5bf3bg25/7ffffbbbfff73ff333g30/b7f7fbffffff73f3fffbfbfb77f3g29/77f",
  "dff9bg13/dfdddfdffffffddddg13/bbbbg11/9dfffdfff9ff9bfdbf99g244/7ffbbff3fbff73fffdddfff",
  "fdffffdddg17/3fffdffffffddfffd7fff7d7fffff7g22/dddf7ff7ffffffff3ff333ffffff3fbbb37g25/",
  "bfbg16/bbffffbg27/bff7g21/bbg21/bfbffffbg10/bb7f7fffffffffbg32/dfffd7dfd5g14/dfffdg16/",
  "7ffffdffffff7f7ffffffdfffffdffddg26/9f1fbfffff7ffd1fffffdfffff9f3fdd5f7g13/bbbg10/b3f3",
  "fffffffff3fffff5g23/7g12/7fffff5fffffffdfff5fdff7dg14/7f7f7ffffff77f777fdfffff7f77ffff",
  "fdg22/75fffffff99ff37ff93b7ffdfdfffbb5g26/ddfff57f7d7ffffff17d3ff53f39bg20/dg15/dfffdf",
  "dfffdfffffff7fffdg21/dfff57fff7f5dfffffdfdf7fffdg23/dfffffffbdffffffdfffffdfff3fbffffd",
  "dg16/7bff7fffffff7fffff5fff737dffff7g24/dfffbfffbbbfff17g15/ddffffddg13/bffbb7fffffbff",
  "f95ffffffbfffffffff7dg22/55f1fff3fffff1g13/bfbb3g27/bfbbdfffdffff7ffffd71fdffb9g23/7g1",
  "1/9fbfffbfdfddffffffffdfddg22/dfbbffbffbff9ffbdfdd9fffffbg25/dffdffffffff1fb133ffffff3",
  "fbf73g21/7f7ffbfbbffb973fffffffff13ffff9bg22/5ffffffffddfff75fff57g10/dffffff7g19/ddg1",
  "6/7dfdfd7g24/dg111/"]

/-- Packed bitset 4 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask4 : Nat := sunMask% [
  "fffffffbffbfffffdg11/77g19/bg14/57g16/bg29/bg12/7g43/3fff3fffbf3ffffbff3fbbbg159/bbg19",
  "/bffbbfffffbffffffff7fbffbfff3f7ffbbg25/bg16/bg11/7g41/bffffff7bg39/7g41/bffffff73g10/",
  "7ffbg30/7ffffdbg15/ddfffffffffdddg15/bbbg11/dg11/9fffbfbbg251/3fffff3fffdddfffffffffdd",
  "g22/dffffffddfffffffffdg50/3g11/7g46/bg57/bbg28/bg62/7ffddg40/dg62/7g17/7fdg19/bg23/bg",
  "48/5g11/5fffffdg18/7g13/dg38/7g139/7fffdg21/dfff57fffff7g47/dffffffdg11/bffffddg17/bff",
  "7fffffff7fffffdfff73fdffff7g146/7g17/7g31/dfffdfffffffffdf5g29/7g11/dfffffffffddffffff",
  "ffdfddg22/dffbffbffbg42/dg15/77g35/7ffbfbbffb973g15/9bg32/dffffffff5g11/dg26/ddg17/dfd",
  "ff7g136/"]

/-- Packed bitset 5 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask5 : Nat := sunMask% [
  "fffffff9ff9fffffdg10/b77g33/b5g17/bg28/1g11/57g10/b77fffff7g17/7g10/7g11/3ffff1bg22/5g",
  "122/7g11/bffbbg19/bffbbg11/7g13/77fbbg23/7f3g11/7ffffbg11/bg18/bg29/7bg34/bbffff7ff37b",
  "g30/bff7fbffffff73f7ffffffff7ff3g29/7ffdff9g14/dffdffdffffffdfddg13/bbbbg11/ddfffffff9",
  "ff9ffdffb9g244/7ffbbffbfffffbffffddffffdfffffdg18/bg10/ddg10/7fffff7g23/ddg13/7fff33ff",
  "ffff3fffb37g45/bg32/bg25/bg21/bg31/bg41/dg65/dg27/dg13/3g11/bf3fdf7f7g13/bbbg23/7fffff",
  "7g23/7g116/d9ff7fffffffffdfdffffb5g31/57f7dfffffff5fdg29/dg21/dfffdfffffff7fffdg25/57g",
  "14/df7g27/dg109/bffffbbfff1g17/dg19/bfffb7g10/5g17/dg23/5g11/5g49/dfffdfffffffffd71fdf",
  "fb9g23/7g11/9fffffbfdfddffffffffdfddg74/dffdffffffff7ff577ffffff7fff77g21/7f7fffffffff",
  "dg11/57ffffdg23/5fffffffffdffff7fff57g17/7g38/dfdfd7g136/"]

/-- Packed bitset 6 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask6 : Nat := sunMask% [
  "fffffffbffbfffffdg10/d57g52/bg28/1g65/bf3fffffffbffbbg159/bbg19/bffbbg14/7fbffbfff3f77",
  "g28/bg15/bbg11/3g21/77g16/bfbffffff7bffbg74/7f7fbffffff73f7fffbfbfb7ff3g35/9g27/dfddg1",
  "4/bbbg11/dg11/9bg253/bfffbfffffbffffddffffdfffffdg18/bg10/dg47/7g11/7fbg11/37g45/bg58/",
  "bg40/bg53/dg94/dg27/7fdf7f7g13/bbbg10/bg12/3g278/7fffdg25/57fffff7dfffffdfdg37/bffffff",
  "fdfffffdg10/ddg34/dfff73fdffff7g28/bffffbbfff1g17/dg19/bfffbg18/bg10/dg99/d71fdfff9g45",
  "/ddffffffffdfddg34/dg39/dg15/77g33/7g23/77g38/dffffffff5g11/dffffff7g38/dfdfd7g136/"]

/-- Packed bitset 7 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask7 : Nat := sunMask% [
  "f00f00ffffff804f008c9fd8919f118f1f08f4ff44808f60808f00931f19c44ff4f99ff1ffffff911f51a6",
  "2f2ac03f8f82cff4a44f40g12/89d9caffffffccddcffabfaaf8fd88bbbbfb8899889dd999ccddccf999f9",
  "ccddcc899b88aabbaaf8b988ffffff8cdbc9810220g12/cdccfc8f8020fffffff1f0209580608500229199",
  "31d544f4fb11f1cdccec81f1a0fffffff131af8148f0854060g12/af63facccdfc8081ff821ff4f0f9f880",
  "81ff8989f89519f1fffffffbf3f3f44dff9f11f1b333fbc021f1804ff28441f28f1010fffffff0f0008c98",
  "ccd09000cf9f88f4ff44efd4448010f1b9f999f45444f911f9e45444881100ffffff8038c0c454f4c45444",
  "g12/b17133aca8c8fffffff23f88f8f898ffffffe46444b13911e4e4f4ff77f5e46444aff988a2fa2aa020",
  "99f060f0a662efdf3113ffffff8060028ca8fa88a002c6ff46fff002c4e44688600299b99ffffffff931f3",
  "c466468f3102a6a22f81a0b28f60f28460f28cffa0ffffff9df9118ef8c88cf000fffffffcf444ffffffae",
  "f2629df911ccfc44fffbfbccf45c9cf104aef2aa8df0c08cf0f0g114/cfcccfffffff8040f28c88ca99911",
  "3933f13f0f002g12/951913f6444ef911fbcf6446931f17a2622ea222f28040f2844042804240ffffff804",
  "040fc88c8808840a21f40f1f151f6a2f2f00840911951ccccccf915f1c5f444880940a22f6a88aff89040f",
  "08460408f2010ffffff8f4010afaafaff88f88fff18fff0f0afe272cf40109f1d11ffffffff33f1cf65548",
  "f8150ffaabaff22bf9f51f18f5f508001f0ffffff84c0f0fdd9f98180f0a21ff0f0f0f18080f28400f09f1",
  "9f1ccccfffd11f5ccccfc8805f0a26afa8021ffa850f8ff40f0f88888fffffff8c8f8fc88c8fffffffedfc",
  "ff8f989f8f8ccf88888f99dbffccfccf999fbfeefeef88988faeaaaf9fd99f8c8f8fcc8c9fff5f5fffffff",
  "ff1919ff9d99ff13f9ffff1fff555fff1519ff15f9ff935dff5d5fff1f3dfff579ff511bff3fb9ff1919ff",
  "1f59ff151f55755ffffffdddfdddddfdddfdfddfffffff5f75fd5d755d55755ffffffd55755fd57f5fffff",
  "ff777fff7777fff77f7dddffdd55755921100ffffff9055f29dbdccf09100931f51f0ff0090b150f211009",
  "f9999d4f546f911f1d45544901120ba332affffffd55ff59c51c0f64ff4ffffffff4ff4fefffdf6dffff65",
  "ff4f6fff4f6cff4f66ff4ff5ff5f64fffff5ff7f6cff4fe6ff6f66ffef6fff4ff6ffff74ff4a62262fffff",
  "f8440608c89f884f060a61f60f4f0648480f08c2070951971c44ce4fd11f1c45464840160ff226aa620e08",
  "cc8f8f64468c4c444ffffffc0c008ec88d8c0a004c69f00f0f82aca8f40d08000ffffffd4cc44f991ffccc",
  "44fd99111e2b22ac0a880ffffffe4c848g12/9551138cc8c8c4c444825f00f2f1f0f0c04ff44444b15919c",
  "c444cf9f1f5c44444804160fffffff0e080d1f1f18450c0f8a8fffffffff8c9affd88cffaaf8ffa9ffff8f",
  "88ff888cff889fff9999ffecddff999fffcfdcff8898ffeeefff8aa9ff8cefffcf8cfcf2004g12/8f88c88",
  "fa0008fff00fff000ff8040cf44449f1913cfff44ff99f9cf54448ff100af222f8f22cf8f40f0cf4240801",
  "240ffffffc05044ac9cc8f19050823f50f2f2668c91f0889dcc999dd9c45464ff51f1d456f588d9d8a2326",
  "ad030e0ffffff8cf040"]

/-- Packed bitset 8 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask8 : Nat := sunMask% [
  "f00f00ffffff804f008c9fd8919f118f1f00f4ff44808f60800f00911f11c44ff4f91ff1ffffff911f11a2",
  "2f2a803f8f804ff0844f40g12/89d98affffffccddcffabfaaf8f988bbbbfb889988999999ccddccf999f9",
  "ccddcc899b88aabbaaf8b988ffffff8cdbc9810020g12/cdccfc8f8020fffffff1f0209180608100229119",
  "31d544f4f911f1cdccec81f120fffffff131af8140f0854060g12/af63f2cccdfc8081ff821ff0f0f1f080",
  "81ff8989f89119f1fffffffbf3f3f445ff9f11f1b333fb8021f1804ff28441f28f1010fffffff0f0008c98",
  "c89090008f1f00f4ff44cfd4448010f199f999f45444f911f1c45444801100ffffff803080c454f4c45444",
  "g12/b17133aca8c8fffffff23f00f8f898ffffffe46444b13911e464f4ff77f5e46444aff988a2f22aa020",
  "91f060f0a6626f9f3113ffffff8060028ca8fa80a002c6ff46fff002c4e44680200299b99bfffffff931f3",
  "c466468f3102a2222f8120b28f60f28460f28cff20ffffff9df1118cf8c88cf000fffffffcf444ffffffae",
  "f2229df911ccf444fff3f3ccf4549cf100aef22a8df0808cf0f0g114/cfcccfffffff8040f28c88ca91911",
  "3931f13f0f002g12/911913f44446f911f3cf4446911f13a2222aa222f28040f2844042800040ffffff804",
  "040fc88c8808040821f40f1f151f2a2f2f00040911951ccccccf911f1c5f444800140a22f6a88aff89040f",
  "08440408f0010ffffff8f4010afaafaff88f88fff10fff0f0afa2728f00109f1911ffffffff13f1cf45548",
  "f0110ffaabaff22bf9f51f18f5f508001f0ffffff8040f0fd99f98180f0821ff0f0f0f18080f28000f09f1",
  "9f1ccccfff911f1ccccfc8001f0a222fa8021ff8050f0ff40f0f88888fffffff8c8f8fc88c8fffffffedfc",
  "ff8f989f8f8c8f88888f999bffccfccf999fbfeefeef88988faaaaaf9f999f8c8f8fcc8c9fff5f5fffffff",
  "ff1119ff9d99ff13f9ffff1fff555fff1519ff11f9ff931dff555fff1f3dfff579ff111bff3fb9ff1919ff",
  "1f19ff151f55755ffffffdddfdddddfdddddfddfffffff5f75fd5d755d55755ffffffd55755fd57f5fffff",
  "ff777f7f7777fff77f7dddffdd55755901100ffffff9051f29d99c8f09100931f11f0ff00909150f011009",
  "f9999d4f546f911f1d45544901120b2332affffffd55ff5945140f64ff4ffffffff4ff4fefffdf6dffff65",
  "ff4f6fff4f6cff4f64ff4ff5ff5f64fffff5ff7f64ff4f66ff6f66ffef6fff4ff4ffff74ff4a62262fffff",
  "f8440608c89f884f060861f60f4f0608480f0840070951971c44464fd11f1c45464840160ff226a8420e08",
  "cc8f8f44060c4c444ffffffc0c000cc88d8c08000c29f00f0f022c08f40d08000ffffffd4c444f991ffc4c",
  "44fd19111e2b22ac0a080ffffffc4c040g12/9151138cc8c8c4c444825f00f0f1f0f0c04ff44444915911c",
  "44444f9f1f1c44444804120fffffff0608091f1f1845040f888fffffffff8c9affd88cff88f8ffa9ffff8f",
  "88ff888cff889fff9999ffccddff999fffcfdcff8898ffeeefff8aa9ff8cafffcf8cf8f0000g12/8f88c88",
  "f80008fff00fff000ff8040cf44449f1913cfff44ff99f9cf54448ff100af222f8f228f8f40f08f4240801",
  "240ffffff8050408c98c8f19050821f50f2f2628091f08899c89999d9c45464ff11f1d456f58899d8a2326",
  "a9030e0ffffff84f040"]

/-- Packed bitset 9 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask9 : Nat := sunMask% [
  "ff6fffffffffdfffdfdfdfffdfffffefffefffffffffcfefffefefff7fffcg25/7fefef7fffcfffffefffd",
  "g128/dfdffeffceg14/dffeffffcffffffffdffcffffffffdg21/efedfcg23/7fffffffff5f5fffefff6ff",
  "fffffff5fffdfdfff77ff7fffffffff7f7g13/7f7fffeffffff7ff6ffddffef76f6fffffffdfdffcddcefd",
  "4f4efcg18/4fcfffffffff774f6ff75ffef76feee77f6fffffff6feefc57cf6cf55eeg13/7f7ffffeg28/7",
  "eefffffffff7f7fffff7ffeffeffffffffeg17/efe7ffff7ff7ffffffdffddffeedfeceecefc6ffe6fffff",
  "fc7ecceff6eeg15/7dffff6efeff7ff6e6feeff7eef6df7ff6ffedfeeefff6g13/efffeeeg23/effeg26/e",
  "fff6eefffeefffe7effff6g114/eg11/d5f5ffcfdfcfddf5ffd7g29/6d4fffdffffcf74fff77fffe676eff",
  "fffffc57dffffffffe667f6g13/cedcef7fffffeffeefffffffefefeff4fcff77ff7cccdfeff7ff7ddf4fe",
  "eeg10/efeffed57effcf65ceff6ef6g12/efeefeffecg16/effefffcffff7g11/7ff7ef6dfefffffffffef",
  "eg12/ef5fdefffff7ffffffdffdffffffffdffdfff7fff7ffffffdfddg10/7ff7dfddfffffff7dfffffff7",
  "ff7f7fffff77fffff7dg10/effefffffffdfdfffdcceg11/eg10/eeffffeeffffffffdfffffffdffffeg12",
  "/efeg14/efeg121/ddffdfdddfffdg17/ddd7dg18/7fd77g10/7fffff77ffffffffddffffdfdfdffff7fff",
  "fffffdff7fffffddfffffffdg15/dfff55g11/5ffff7fffdf7fffff77ffff7g15/dfdffffeg17/eg11/eg1",
  "1/eeg16/ecg10/eeffffeg11/eg12/cfffeeeeg20/ecfcefefffefffffffeeeffffdfdfffffffffcecg14/",
  "eeefffffffffeeeeefffffffffcfefe6f7f7fffffff5ffdffdfddff4f4ffc6fff7fffffffeffdff4f4dfff",
  "ffffdcg10/dcg11/ef6g14/effddg13/ddffffcccecec6f6g21/c57cff7ffffcc47fefdf7f7f466fef777f",
  "ffffffff6efe6f5fff7ef7feefeeeg17/eeffeeg16/cfccffccg10/efdfffdfdfffdfdfffeeffffffeffff",
  "fffffdffffffffdffffef6g14/ccfffff4fffffff6ffffffffc4feff44g17/dffff74fefffffefffeffff6",
  "6fffffcfeff47fefeg11/5f5ffffdfcefdfdfffffffeffffffffd5fefcddcffffffff75ff7fffdfffffeff",
  "fefffefffffff676e6fffffffff7ce"]

/-- Packed bitset 10 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask10 : Nat := sunMask% [
  "ff7g31/eg15/efefff7fffdg25/7feg151/efffeg14/dg16/dg72/5fffffeg53/7g22/ef7g21/d6ffefdg4",
  "3/7ffffe7g77/eg51/eg17/dfffdfffffffcfffefcfffefffffffdfffdg277/eg12/7g10/dfffffd7g42/7",
  "ffff77fffe77g21/ef6g47/6fefffffffefeg39/ef6fffff6g23/eg29/7g17/6g27/ef5g15/dg43/7fffdf",
  "dfffffffffdg263/ddffdfffffffdg17/dddfdg39/7g17/dg327/e6g23/6fffff7g53/eg16/eg17/dg11/c",
  "g25/5g11/4g41/7ffffeeg22/eeg16/dffdfffcg22/dfffffeeg185/dfcfffffffff5g29/7g15/"]

/-- Packed bitset 11 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask11 : Nat := sunMask% [
  "ff7g13/dg17/efffffffffefefffefefff7g29/7fefff7g144/dffeffceg14/dffeffffcffffffffdffcg3",
  "0/eg28/7fffffffff5fdfffefffefffffffffdg39/7f7g20/ef76feg12/cffcefd4fcefdg18/dfcfffffff",
  "ff774ffffffffef7efefe77fefffffff7g29/7f7ffffeg40/7f7ffffffffeffeffffffffeg17/efe7g14/d",
  "fffdffffdffdffdffd7fff7ffffffdffddg38/7fffffffff7fffffffffdg97/7g120/eg17/cffffffdfdff",
  "d7g31/cffffffffef7efff7ffffe676g40/efeeg26/efefffffffefeffefffffffffefeg12/efeffefffff",
  "fef67feff6ffeg12/efeffeffeg17/effeffffffff7g15/ef6ffeg11/eg12/ef5g15/dffdg19/7g20/7ff7",
  "dfddffffffffdfffffff7g47/ecg23/efffffeg22/eg29/eg123/ddffffdfffffdg17/dddfdg40/7g23/7g",
  "11/7g47/7g10/7ffffff7ffff7g129/eeeg21/ecfcefefffefffffffeeeffffdfdfffffffffdfdg15/eg10",
  "/efeeefffffffffcfffe6f7g17/ddff4fcffcg12/effdffdf4fffffffffdg10/dcg11/ef6g14/effdg14/d",
  "fffffffeeeecffeg22/77efffffffff47feg14/77g12/e6ffffffff7ffffeeeg18/effeeg16/cfccffdeg1",
  "2/dfffffffffdfdfffefffffffeg129/eg11/dfdffffffcffdfdg16/ddfffdfdefffffffffdg16/eg11/67",
  "7eg10/7ff"]

/-- Packed bitset 12 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask12 : Nat := sunMask% [
  "ff7g17/dg13/eg15/efefff7g31/eg146/dffffefffeg31/dg35/eg42/eg39/7g19/effffff7ff7ffdffff",
  "f7ff7g12/cfdfefffffefdg43/7fffee7ff7g18/ef5g23/eg29/eg33/eg17/eg17/dfffdg13/dffff7g60/",
  "dffff7fffffffefff7g13/effffeeg26/eg31/eeffffefffffeffff7g127/dg16/dg30/edffffdffffff7f",
  "ffffffffeg11/cg31/efcg27/cfefffffffcfcfffffffffdfffffeg31/6ff7g12/efeg35/7g11/7ff7ff6g",
  "27/ef5ffffffff7ffffffdg22/7g20/7ff7dfdffffffff7ffffffff7g47/dg208/dffdfdfdg44/7fdg28/d",
  "g23/dfffffffffdg27/dg21/dg31/dg112/eeg22/effeg32/dg16/eeg24/cffffefff7g24/effff7g25/eg",
  "23/eg16/eg17/dfffffdfcfcfeg35/cf6g11/6fffff7g21/ef7fffffeg47/eg29/eg47/dg29/dg53/dg25/",
  "dg27/dg57/"]

/-- Packed bitset 13 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask13 : Nat := sunMask% [
  "ff6g27/efffeg15/efefff7fffeg27/efef7fffffffffeg132/dfffffffdg32/dffcg30/eg28/7ffffffff",
  "fdf5g17/7fffdfdg35/7g16/dfffff76f6g18/dcf4efcg18/dfcg11/6ffffffffef7efeeeg43/7g35/eg11",
  "/7fffff7ffeffeffffffffeg17/efffffff7ff7g15/dffdffdffdffff7g14/7g17/7fffff7g267/efffeff",
  "df5ffdg30/efcfffdffffeffeffffffffeef6g39/eefeefffffffeffeeg14/efefffffffeeeffeg11/eeg3",
  "1/6ef6g12/efeefefffcg19/efffcffff7g11/7ff7ef6dfeg11/eg12/ef5fdefffff7g18/dffdfffffff7g",
  "20/7ff7dfddfffffff7dg37/effeg14/eeeg11/eg10/eeffffeeg21/eg12/efeg14/efeg127/dfffffdg40",
  "/7fdg34/dfffdffff7g11/7fffffddg28/5g11/5ffffffffdg29/dg114/eeg21/ecfcefefffefffffffeff",
  "ffffdfdfffffffffcecg14/eeg12/eeefffffffffcfeffef7f7g13/dfddffcf4ffeffff7g13/df4fffffff",
  "fdcg10/dcg11/ef6g14/efffdg19/dceececeg23/d57fffffffffc47fefdf7f7fc6ffeg13/effeefffffff",
  "f7feeffeeg17/eg23/effffeg24/dg30/dg110/eg20/cefdfdfffffffefffffffff7fefdddeg26/efffeg1",
  "0/eeg10/ce"]

/-- Packed bitset 14 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask14 : Nat := sunMask% [
  "f3g10/b7ff13bfffdbf3ff13bfff9bf7fff7ffff73b3ff7fb3ff7bf7fff7g12/b3ff53b7ff3bf3ffbg11/5",
  "g13/99fbdg14/bffbfffffffbfffffb9bbbfffffffddg10/ddddff9f9b9ffffffffbbbffffffffdfffff9b",
  "9ffbg13/dfdff9ff933fffffffff577bff37395b13fb3fbf3d7f5f7ffffffdfddff91f5b3fffffffbb3bff",
  "fffffffdf7g16/7ffffffffb3fbffb3g10/bff3ffbbfbffb7fbfbg18/bfb3fbbfb7fbffbbfbg12/9fd3fbf",
  "ffffff1f9139df9dfd1f9f3dfff9bg12/91f1ffbbfbbbf5f5f7ffffffffd5ff99d113fffffff3fbg26/b1f",
  "17bbdffdbfffffffbffdbfffdfffffffff5fdfffffffff5f5fffffffff5f5ffffffffbbfb7bb3f3fbg12/d",
  "fb1fbffffff91ff979df9fb99fb9bd7ffd7g12/bffbbg20/5f7ffffb593b7b3bfb3f3b3ffffffdffdg218/",
  "dffdg14/9ff9dfb9f99fd7ffdg20/7fbbffffdffffffffdff5ffb7ffbff7f7g14/dffddfb3f7fbffffffb3",
  "ff73fffffbb3ff73fbfffbf7f777g13/3bf77g13/7ffffbffffbffffffbbbffbg10/7fffb9fbffffff9ff1",
  "13fffffffffbfb9fff9bfff7f7bfffffdff17fbfbf33g12/dff5ffffb373ffbfbbg12/dfdf5f9399fbffff",
  "ff9ff9f3fdf9ff9ff9fbbbfffbf5fdf79ffffb95bbffbfbff3ddfdffffffffdddfff999df3bbfbfbbbbbg1",
  "0/ddffff9ffbfffffffff9fbfffddg11/dffffdg11/bbfffbfbg21/dd9ffffbfbg21/dg11/dfffff9fffff",
  "fffbffff3fffdf7fffff3bfffffbffbf7fffdf7g12/bffdf3bffbfbbffff3fffffffffdffffdfffffffffd",
  "dffdfddffffdfffdffffffff7f77g20/7f7f7g19/7f77ffff7f7ffffffdfff7f9ff1fbffffff95f7f39ffd",
  "dff5ff1397ffd3ffff779ff35bf7ff7fbffbfbd5f5f7ffffffdfd5ff95d33bbff73bg12/dfddg110/b7fff",
  "bffffff95f973fdf9fb95f973b7fffffdff77bffff3ddfd7fb7bb7bf5fdf7g12/979973ffbbffbfbbf3fff",
  "fffffdg22/df9dff1f9b7fffffff5ffffdfffd3d1b1bfffffffdffdffffffffddd5ffd9999bfbb3bg15/dd",
  "dg13/9df3339dfbdg16/7f7fffffffdf77fbbfb3bfdf7fffffffffdd7ffbbf373fffffffbf3b3g27/dg23/",
  "dffffffdffffdg11/dg11/dfffffdg23/ddg110/3fffbfffffff3f377fffffffbfb7bfffff7f7ff77fff3f",
  "3fffffffbbffbg15/7fffbfbfbf3b37bf3b7f3g10/7f"]

/-- Packed bitset 15 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask15 : Nat := sunMask% [
  "g16/d7g47/7g17/7g22/dg130/dfffffdg20/dffdffffffffdffdffffffffdffdg28/dg18/7fffffffff7g",
  "29/7g31/7g20/dff7fffffffffdfdffdffdffd5fdffdg18/5f5fffffffff7f5g17/7fffffffff7g29/7f7g",
  "33/7g11/7f7g27/7f7g14/dffdffffffffd7ffd7fffdffdfffffd7fff7g47/7f7fffffffff7fffffffffdg",
  "218/dffdg14/dffffffdfdffd7g31/dffffffffdff5fff7fffff7f7g33/7fff7g55/7g93/7g44/dfdfdffd",
  "ffffffffdffdg43/7dffdffffffffdg10/7g45/dg196/dfffffffffddffffdfffffdg62/7fffff7f7fffff",
  "fdg233/d7fdf7fffffff7fdf7g18/dffdfff7fffff7fdf7g13/7fff7g11/7ffffffffdg24/ddff5fdg21/5",
  "f5ffffffffdg11/ddf5g11/7g17/ddg13/dfffffdfffdg28/7g11/7g17/7g13/7g75/dg11/dg30/dg124/7",
  "g59/7g15/7f7g14/"]

/-- Packed bitset 16 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask16 : Nat := sunMask% [
  "g12/bfffbfffffdfffffffbfffbg13/b7ff7ffffffff7fff7g13/7ff77b7ff3fffffbg11/dg13/bbg17/bf",
  "fbg13/b9bbbfffffffdg47/9b9ffbg15/dff9ffdg20/ddbdffffffffdffdffffffffdfffffbbfffbffffff",
  "ffbg11/dg27/bffbg20/bbfbg26/bffbfbbfbffbffbffbg12/9ff3fffffffffbfb7f9ff9dffffbffffffdg",
  "13/99f1fffffffff7f7g14/bbf37g37/bbf37fbfffdffffffffbffdg14/5fdfffffffff7f5fffffffff5f5",
  "ffffffffbbfb7fbg17/dfb1fffffffffbffbffff9ff9fff9fdfffdg13/bffbg21/5f7ffffffbfb7b3bfbff",
  "fbg229/dg17/9ff9dffff99fd7ffdg28/dffffffffdff7ffb7ffbg37/bffff3fffffbfffffffbg41/7ffff",
  "bg27/7fffb9fbg21/bff9fff9g13/dff1g20/dffffffffb73ffbfbbg18/dfddg20/dffdg20/d5g22/ddg36",
  "/9ffbg11/bffffdg11/dg54/bg150/dfffdg34/7f7g21/77ffffff7g12/dg11/bfffff9fffdfffff9bf7ff",
  "dg25/d7fff7g12/bfffbfbfffbbg126/bffffbg18/9ff97bbg32/df7g16/77ffbbffbffff3ffffffffdg24",
  "/bdg25/d1b3bfffffffdg11/ddf7fffbfbbbfff7g16/dfdg13/bff3b39ffbdg28/77g10/7g11/7ffbff37g",
  "11/b3g63/dg11/dg11/dg248/"]

/-- Packed bitset 17 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask17 : Nat := sunMask% [
  "g12/bfff3ffffffffbff5fbfffbg14/bfffffbg23/bffffbfff3ffbg143/dg29/dg10/dg11/dg50/7g29/3",
  "fffbfbfffffbfbg27/7fbfffbfbg15/3fffffffffbfbbffffffff9fdffdfffbg14/9f9fffbfbbffff7g11/",
  "7ffbbfbg11/bg26/bbf3fffdg19/dfffffffffdfdfffffffffdf7fffffffffdfdffffffffbbfbffbbg18/b",
  "bffffffffbfffbfdffdffffffdfdfffdg49/bfbbbg253/dfffdff9fddfdg26/bbffffdg11/7ffbfffbffff",
  "7g14/dfffdffffffbg11/bg11/bg26/bg53/bbfbg23/bbfff9bfff7f7bffffffff17fffbf33g15/5ffffbb",
  "fbffbfbbg14/df5ffffffbffffffbffff3fffffffffdfbfffffbfffdffbffffbffffffbffff3dffdffffff",
  "ffdfffffbbfffbbbfffbg20/bffbg46/bfffbfbg23/bffffffbg144/dfffffffffdg34/7f7g36/dfffffff",
  "f3fbffffffbff7fffffddfffff5bfffff3ffff77fff77fffff7fbffbfbfff5f7ffffffdfffffbffbbbbff7",
  "3g13/dg129/77fffdfffffdf3bg10/7bffff3fffd7fffff7ffffdg16/bbfbffbbffbfbbfbffffffffdg22/",
  "dfddff9fdg19/3f9f1bfffffffdg11/ddf5g11/7g18/dg16/37fddffdg18/7fffffffdf77fbffb3bfdf7ff",
  "fffffffdf7ffbffbfbg63/dg11/dg11/dg11/dg155/7f7g10/7bg10/77fff3f3ffffffffbg24/bfbffffff",
  "ffbffbg10/7f"]

/-- Packed bitset 18 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask18 : Nat := sunMask% [
  "g25/3ff13bfff9g26/7fff7g13/bffdbf7ff7fffffbg74/dg16/9ffb9g25/dfdg26/7g30/d7fff7ffffffd",
  "fffff99fffbffffffffbg101/bffbfffffbg12/dg24/1ffffdfff9g26/7f7g14/ddfddg56/bffdg26/7f5f",
  "ffffffff5f5ffffffffbbfb7bbffffbg12/dffdg14/dffdffffffdff7ffdg38/5g10/b7bbbfbfffbg229/d",
  "ffdg14/dfffdff9ff9fd7ffdg28/dg11/7ffbg58/bfbg46/bg32/dg26/9fff9g37/dff5fffffbfbffbffbg",
  "18/dfddg27/bg28/dffdffffffffdfffffbbfffbbbfffbg20/dg86/bg48/bffff7g29/7g17/bfffffbbg45",
  "/dg32/7f7f7g19/7ff7g19/dg17/dfffdff5ff9bffffdg26/5g10/dfffff9dffbbbfffbg148/dffffff77b",
  "g32/dg14/9ff9fbffbbffbg39/dg49/ddf7ffd9fb9bfbfbg38/dfffdg40/7g11/7ffbffbfbg10/b3g336/"]

/-- Packed bitset 19 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask19 : Nat := sunMask% [
  "ff2f2fffffffbg17/afffafffffffbfffffffafefff7f7fef6fffffdfffffffffbfffdfafbf2fef3fcfafe",
  "g21/dffbdg17/bbffffffbffbfbff99bfbffbbbffffdg13/9f9b9dffbfbfffbfdfffffffbffffbg18/effe",
  "fdg22/77g11/7dff7fcfff7fdeffffecfffecfffffffff7efeffef6g21/7fbfffdfcg21/7ffffddfffffff",
  "bg11/7g15/7fbffffffff5ff6ffdfffff3272g12/cffeecffffffcfffa9g14/98ffbffbbbffff66fffffde",
  "f7efe8f99edffffffaf3aefcf54f4df5ff7g12/bff7fbefedfeg11/ag14/ecg11/5f7ff77ffefeefffffff",
  "faffffbafffffff64f6af7fffff3bbfffffff9ffb1fdffdffffffffdfff7g16/bbfbffbbfffffffff7ffff",
  "f7fffffffffbfbb3fffffff9ffbg12/b2g17/cg34/33ffff5g12/effff9cfffffeffffdffffff5g117/eeg",
  "25/dffff7g18/bffbfffff54effffffeffefebfffffaffafeffffff8ffff6ffffc2fffbfbffffffdff9dff",
  "feccdg10/edfffffffffbfbffcaefffbbfbcfedcdffdffdffffffffa9cdg12/dfc8ffffffdbff6ef6g12/e",
  "feefeg10/7dffffffeffff6fffcffff7g11/7ff7ef6ffeffddddfffefeg12/ef5ff6fff7f3ffffffdff5f1",
  "g17/1ffffffbff7f3ffffffbf7ff3dffdffffd7f5ffffffdfffffbffffbdff5ffbfddf9ff5fffffbeeafff",
  "ffffff9ffffeeeg11/eg10/aeffffaafffbfbfffffefffdfffffefffffcdacfffaeafffdbfffccffffcfeg",
  "112/7f7g11/ddffffdg26/dg12/7ffffdg27/dfdffdfffffffff3fbffffff9ff7fffffdddg11/dffffffff",
  "f77ffff9bfbffbfbfff55g16/dfdbfffbfffffffdffffd9ffffbg111/66g10/77fcffdg20/effefffffdff",
  "ffff7fdffdg14/cffdeg10/4efdffcffffffeffff767g10/19fffdddffffffefff23ffffffefff63fffaaf",
  "ffffffdfffcdg12/dff99ffff22g13/efffcg13/9ff17fdfeccg22/27fffddffbffbbbff65fcfff7f5ff6f",
  "fe9fe9ecg18/8f5fe2ffeeg11/dfffffcdg22/effffedg12/dg15/eddg11/dffffeffffffdffffef6g12/d",
  "fecffffffff9ffff4fffffffff7f6ffccffbffbffdffff4fffffdff7efeffffffbfb2ff9f2fffffc8fcff4",
  "ff6ffff72g16/dcffffffbffff8ffffffeff3f2ffddffffbg11/57f5ffffffbfd9fcffffffffb8ffffffff",
  "efffd2"]

/-- Packed bitset 20 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask20 : Nat := sunMask% [
  "ff6g27/efffeg15/efffff7fffef6g25/efefffffeg140/eg38/dg35/effeg23/7fffffffdg47/7g15/7g1",
  "3/7ffffffff76f7g12/cffeedffffffdffffdg29/7fffffdff7effeg11/effeffffffffdffff7g15/7ffef",
  "eg29/eeg11/7fffff7fffffeg23/effeg17/dfffdfdg11/dg37/7fffff7g21/dg16/7g53/7g41/7g144/dg",
  "32/7g11/eg11/effffffffcfffffffffcg22/ecg11/eg15/deffffffffcg37/deffffffdfff6ff7g12/efe",
  "g14/dg20/7g11/7ff7ff6g27/effffffff7f7ffffffdff7g19/dg20/7ff7dffffffff7f5g21/7ffffdffdg",
  "26/eeeg11/eg16/eg22/eg12/eg18/eg112/7g13/ddffffdg26/dg12/7g32/dfdffdg18/dfffffffffddg1",
  "1/dg65/ddg116/eg74/eg17/dffeffffffeffff7f7g24/eg20/eg35/6g14/eg17/dff7ffdfeecg39/67fdf",
  "ff7f5ff6fffffeg21/efffe7ffeeg17/eg28/eg29/eg18/effffffdffffeg16/eeg28/ceg23/eg11/eg10/",
  "deg13/7g16/ddg11/dg14/dg17/77f7g21/eg12/d7"]

/-- Packed bitset 21 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask21 : Nat := sunMask% [
  "ff7g53/7fffff7g19/dg193/dg17/dg44/7fffffdfdg63/7g13/7ffdfffff77f7g24/dg34/7ffffffff7ff",
  "fdfddg14/dffdf7g21/7g47/7g46/7g15/dffdffffffffdg43/7g21/dg257/dg32/dg32/dfffffffffdg22",
  "/dddg11/dg24/dffdfdg15/dddg12/dffdffffffdfff7ff7g29/dg20/7g17/7g29/5ff7fff7f7fffffffff",
  "7f7g17/5g20/7ff7dffdg14/dg14/7fffffdfdg86/dffdg20/dg114/7g14/dffffdg39/7g65/ddg40/dg17",
  "/dg20/dg134/dg38/dffdg14/dffdg14/dffdg95/7g35/7ffdfffdg39/77fdffffffff7fffdffffdg20/7f",
  "f7g81/ddg23/dffffff7g12/dffdg13/7g24/dffff7g21/7g11/dffffdff7fffff7g29/dg44/ddfdg22/d7"]

/-- Packed bitset 22 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask22 : Nat := sunMask% [
  "ff6g31/eg21/7fffef6fffffdg21/efffdfeg140/eg38/dg38/eg23/7fffffffdg47/7g15/7g38/dfffeff",
  "fffffdg33/eg10/eg14/effeffffffffdg70/7g35/7g18/dfffffdg49/7fffff7g21/dg230/eg26/dg33/c",
  "g10/eg11/effffffffcfffffffffcg13/dfffdffffecg11/eg64/eg10/6ff7g12/efeg14/dg20/7g11/7ff",
  "7ff7g27/effffffff7f7ffffffdff7fdg17/dg20/7ff7dfffffffdff5g18/dff7fffffffdg26/efeg11/eg",
  "29/efffdfffffeg31/eg112/7g13/ddffffdg39/7g56/dg206/6g11/7ffdg41/dg35/dffeffffffeffff7f",
  "7g24/efffeg52/6g14/efffeg16/7ffffeeeg39/67fffffff7ff6g27/efffeg22/eg72/dffffeffffffdff",
  "ffeg61/dfffffdfffeg11/eg13/dg11/7g29/dg32/5ff5g34/df"]

/-- Packed bitset 23 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask23 : Nat := sunMask% [
  "g186/dfdfddg47/dg36/dff7fdg12/dffffdg39/7fffffdfdg257/7g35/7g24/dffdg52/7g21/dg257/dg3",
  "2/dg32/dfffffffffdg22/ddg58/ddg13/dffdg42/7dg20/7g17/7fffffddfdg39/7f7g17/dg20/7fffdff",
  "dg35/dfdg86/dg153/dffffdg39/7g59/7fffffdg41/5g17/dg14/dg135/7fdffdg36/7fdffdg14/dffdg1",
  "4/dffdg131/77fdffddg39/75fdffffffff7fffdffdfdg18/dg26/ddg58/ddg23/dg19/dffdg38/dffffdg",
  "35/dg41/dg70/df"]

/-- Packed bitset 24 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask24 : Nat := sunMask% [
  "ffff3g25/bfff9fffff5fbg11/bg27/dg11/bg40/dg11/dddbfffffffbbbfbffbbg19/9f9b9dffbg39/dff",
  "ffdfff775fffffffff7f5fff777ffffffdfff7ddff7f5g12/dffffdfffffffff7g56/bff7ffffbbffbffbg",
  "26/bfbffbfffffbfffff7fffff7ffff3g22/7ffffffbfffff7g13/bffbbffff7g14/bffbbfffffffbfffff",
  "fff7g29/dddg11/dfff9fdg21/5fdg15/9fdbffbfbbffffbfff5fdffffffffbb3g13/dffdfffffddfffff5",
  "ffffb3g10/bbf9ff99g25/bfbbffbfffbffffdg242/dffdfffffd53dfff5fffff3bg12/9ff9fbfffdg13/7",
  "bfffffbffbfffff7f3dffff7dfff57fffbfbg15/dddffffd9ffdfddfff9d9g14/99dddffdfdg14/99ddg12",
  "/dffdffffffdffff3f3g21/dfdbfff1dfff3f7bfff7ffffbffbf9d59g17/7ffbbffffbffbfffffffff7f7f",
  "fdf57fff7f3g21/5f9ffdff5fffdf9bffffbffffff9fdff9dffdg20/bffffbfff7fffffdfdffdff7ffbfbb",
  "g26/dfffffffbg11/bfff9fbffffffdg14/dfbdfffffbg14/dg33/9ffffdg11/bg11/dg18/9ffffdffffff",
  "bfffffdffffdfffffffff777g17/dffffddfffffffff7dg19/dff7f5g36/dfffdffffbfbg15/ddfffff5bf",
  "fff57ffff13fff7fbffffbf9ff9fbfff5f7g12/bffbbfbg11/dffff7dffff7g112/7g13/dffdfdfffdf7ff",
  "df75fffdf5fffff7ffffffdfdd7fdffdg14/dfddfdg12/dffdfdffdg24/ddffff5dg10/dbbfffff3ffffbg",
  "25/dff99ffffbfffffff7g10/dg19/dffddfffff55g11/dfff3ffffffffbff919fff5fdg11/79ff9fdg18/",
  "dfdfdg58/dfffffdg17/dg29/b3g13/dffdfffff777bfff37fff135fff377ffffff9ff93fdffff5g11/79f",
  "f9ffbffbffbff7ffdffff5dfdff7ffb373g21/551ffff55fffb77fff3f3ffffffff9fd9g17/7ffd9ddffbf",
  "fbfffffbg10/57"]

/-- Packed bitset 25 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask25 : Nat := sunMask% [
  "g30/bfffbg19/bg27/dg67/bg35/9f9b9dffbg39/dffffdffff75fffffffff7f5ffff77g12/dff7f5g12/d",
  "ffffdg69/7g11/bg31/bg11/7g33/7ffffffbg19/bffbbg19/bffbbg109/bfffffbg35/dffdfffffddg55/",
  "bfbbg11/dg251/ddfdg23/bffbfffffdg14/bg17/dg67/bbg23/bg53/dfdbfff3dfff7f7bg13/bg23/bbff",
  "ffbffbg16/77g27/5fbfffff5fffdfdbffffbffffffbffffbdffdg20/bffffbfffffffffdfdg62/bfbg21/",
  "dfbffffffbg149/dg15/7g23/7f7g63/ddfffff5ffffff7ffff77fff7ffffffffbffbfbfff5f7g18/bg11/",
  "dffff7fffff7g129/dfdfffdf7ffff7ffffff5fffff7g10/7fdffdg14/dfddfdg12/dffdfdg27/ddffff5d",
  "g18/3g30/dff99ffffbg38/dfffdffffff5g11/dfff3ffffffffbffb3bfff7fdg12/9ffbfdg87/dg17/dg4",
  "4/dg10/7bffff7g11/7ffffffbg10/7g18/bfffffbfffffdg10/7g27/77bg10/77fff3f3ffffffffbg24/b",
  "g24/77"]

/-- Packed bitset 26 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask26 : Nat := sunMask% [
  "g30/bfffbg59/bg55/bg35/9ffb9fffbg39/dfffffffff77g11/7g18/dffff7g12/dg74/7g40/bffbfffff",
  "bg46/bg28/7g26/bg80/7g17/9ffbffbfbbffffbg30/dffdg12/dg49/bfbbffbfffbg257/dfdfffdg28/dg",
  "73/bg108/bfffbffff7f7bg15/7g18/7fffbffffbg50/bffdffffffdg23/dg25/bg17/7g32/dg56/bg48/9",
  "g47/9g11/bg45/dg10/7g20/dff7f7g64/dfffffdbffffdffffff7g36/bfffffbg22/7g237/ddg16/dffff",
  "fff7g30/dff99ffffbg38/dfffdg22/3g12/7ffff7g170/dffdffffff77fffffffff577fff777g10/7ffff",
  "ff7g11/7dffdg25/7g108/"]

/-- Packed bitset 27 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask27 : Nat := sunMask% [
  "g30/bfffbfffffffbg104/dddbg35/df9b9dg42/dffffdg15/7f5g18/dff7f5g12/dg74/7g43/bg11/7g40",
  "/bg64/7g31/dg11/dfffffdg23/dg17/dbffffbg36/dffdg12/7g51/bbg11/dg254/dg32/dg20/bffbffff",
  "ffffdffff7g27/ddg58/9dg13/dffdg38/bfff3ffff7f7bg37/bbffffbg12/7g40/dffdg27/dg35/dfdg38",
  "/dg47/dffffffffbg149/dg15/7g23/7g65/ddg17/d7fff7g17/5f7g18/bg11/dffff7g132/dffdfdg15/d",
  "f5fffff7g10/7fdffdg14/dffdfdg12/dffdfdg27/ddg55/dff99ffffbg38/dffddg18/dfff3g17/5fdg15",
  "/9fdg87/dg17/dg44/dffdg17/5fffff3f7g17/5g18/bffbffffffffdffff5g41/dffff7ffffff7g60/"]

/-- Packed bitset 28 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask28 : Nat := sunMask% [
  "g30/bfffbg59/bg55/bg35/dffb9g43/dg20/7g14/dfff7fdff7g14/dg74/7g40/bg55/bg64/7g92/bffff",
  "bbg35/dffdg12/dffffb3g13/dffddg27/bbffbfffbffffdg278/dffdfffffdg20/bffbg158/bfffbffff3",
  "ffbg38/bffffbg12/7g97/bg50/dg23/dg32/bg165/7g23/7g66/dg18/bg42/bg260/ddg55/dff99ffffbg",
  "38/dffddg22/3g12/5ffff5g170/dffdg17/13ffff77fffffffdffd7g19/bffbffbffbffbg125/"]

/-- Packed bitset 29 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask29 : Nat := sunMask% [
  "11f11f99ff9f1ff11757fddf53f11799f99ff1f117ffffffbbfbffffffff11f357fffffff5f557f9f11773",
  "fb37bbf337g10/dffbb33fffffff99911fffffdf9ff157fff777f99f17ffffffbbb337ffffff99bf57g12/",
  "9ff1179f9917bbbb37fffffffddf5f999ffb5ddf7f999ffb57dfff1fff73f19f77f19f73ffffff73bf73ff",
  "ffff91bff7ffffff55df7711ff73ffdf7733bf7fffffff75df7ff3bf3bbbbf3f7ff7f777ffffbbfbbfffff",
  "fffbbbbbffffff33b333ffffff33b377ffffff77f77773f33337bb33bbbbbbffffff77ff7f11ff3bf9ffbf",
  "19f133dffdfff3f17399f9bff5f173ffffff3ff333ffffff11f177ffffff55f57711f137fffffff3f333g1",
  "2/1d915b199f5f3bb37b77ddff13ff5b11915fff915fffffff37b7fbffffff13b5dfffffff55d55ff5f15b",
  "11995b33b37bffffff75ffdf91911fd99f1f999fffd7ddff9bf9dfd1f11ff9913fffffffb3bb3fffffffd5",
  "f55fffffffd5d55fffffff91991fb3b33ffffffff5df5g110/999bbff9f9fd9d99bdfdddf9bf99bbfbbbff",
  "dffdfffffffbbbbbbffffff99b9dfffffffdddddf99f99b99999ffbbbbbffffffffdfdf55f5ff19ff9f39f",
  "99f57fddffbf19f11f1dff1f19g11/bffffffff1f1dfffffff55f7df13f39f1ff99f3ff3bffffffffdffdf",
  "11951b199f1f19d51357dddf33ff33f19517g24/d5f557ffffff55dd579ffdbf159f53g12/75df5f91991f",
  "ffffff99b11fdfddff93f11791f11ff59197ffffffb3b337g18/d5d55795f11f999d9ff3b33g13/11911b1",
  "9df1f1f911357dddf13f11b99999ff19113ffffff33b333ffffff91f157ffffffd5d577b9f99b3199933bb",
  "333ffffff75df5f199f1b19df1f199f135fffdf9bff1339df17f99f93ffffffbbbfbfffffff5dbf57fffff",
  "f7fff77fdff571b9f13ffff77ffffff7dff5f11ff1f199f1ffddf57f7dfdf13ff9f139f1ff19f13ffffff7",
  "3bf33ffffff11bf57ffffff55df5711ff13159f5333bf3fffffff75df5fffffffd99f5f599bd377dfdf53f",
  "353fffffff393d3g18/53b357ffffff55df57fffffff19b7377b373fffffffddfdf55dfff5ddfff5ddfd75",
  "7ffdf57ffd755dfdff5dfd7ffffff7ffff7ffffff55ffd7ffffffdfdfdf55ffff55ffdf77g10/7fdfdf139",
  "5fb1b9fff9bddfb57ddff13f5f31395f7f395f3ffffff3fb7f3ffffff93b5f7ffffff57d7f733f7f3139df",
  "333b7f3ffffff77dfffbfffbb1fdf1f1fdf135fdddfdff5571fd137ffd1f3ffffff3ff333ffffff9ff95ff",
  "fffff5fd5ff1ff1131fd9f33ff33fffffff7fdf5f33b3bf19df9f1991b3g19/19597ffffff33b3b3ffffff",
  "dffddfffffff5dd5df99f99b119bd333b3f7ffffff75dfdf3ffffb19df9f19d11357ddffffffff11d117f3",
  "f117ffffff33f773ffffff71f157ffffff55d75733f33b11d9d333f3b3ffffff75df5f55f5ffffffff5df5",
  "5777ffdf77f777fffffff5f55fffffff77f7f7fffffffdfddfffffff55f55757f557ddffdf77f777ffffff",
  "7dff5f11d19b1bdfff5df5575ffddf17f11311d317f1d113ffffff33ff33ffffff33f377ffffff55d55791",
  "f15311d91333f333ffffff75df5g109/"]

/-- Packed bitset 30 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask30 : Nat := sunMask% [
  "99f9bff9ff9fffffffdffddf5fff5799ff9g13/bbfbfffffffff3f3g15/9f13773fbbfffffbg11/dffbb7b",
  "g19/dfff77fffff7g12/bbb337ffffff9bbg15/dff117bfbb37g18/9d9ffbddg16/5ffff7f1dff7g12/7bb",
  "fffffffff93bfffffffff5fdff755fff7ffffff3fbg11/dg10/bff3g17/bg19/7bfb3bffffffffbbffffff",
  "fff7ffff73fbbb7fbb3bffbfbbg10/7f5fffbbf9g10/dffdfffffff3bbffbg13/3ff333fffffff7f7g14/5",
  "1f137g11/3g12/3df1db99g22/11ffdg13/77f7ffffffff13f5ffffffff55f5ffffffff3bfb7b3ffffbg12",
  "/dd919fd9ff9fffffffdffdffdfffdfd5ffdg13/bffbg20/d5d5ffffffffb3fbbfbfffbfffffffffdfdg21",
  "7/ddfdff3bffbfffffffdffddfffff9f57ffdg26/bf9ffffffff55f7ff73f39g11/bg11/df3bf7bbg18/7f",
  "ff33fbffb7g25/7g10/77fff7ffffbf37bf73g16/7f9fb99g16/dffdfff1f9fff9g13/bff3b7g18/dff5f7",
  "fffb3fbfbfbfffbg15/dddddf7dff5g17/5ffdffdg13/77ff7ffffffff7fdffffffffddfff7fdfdfffffff",
  "f7g18/99fdbffffdg11/dfffffdbfddfdg14/bg12/bg16/dffdffbbffbg19/9ffdf19ff9g11/df5fffff13",
  "ff9g13/73fff3ffffff17g11/5fff7f9ffb3b7fff33fffbg11/dffffffff9ff5g13/dfffdbg30/53b3ffff",
  "ffff55dg10/3bb7f7fbff3g12/dfdfff5g11/dfffdfffffd777dfdg25/57g12/dfff5fffff7g19/dg111/b",
  "fffbbg15/ddfdfff57bfffbg13/3ffbb7ffffff9ff9g14/dff99b3ffbff3fffbfffffffffdf5f3fbffffff",
  "fbg37/33b3bbffffffdg11/5dd7ffd9fb9b33bbf73fbff7ffffffffdfdfffffff1fff9fffffffdffdfffff",
  "fff1fdf9g13/7ff777fffffffff3ffffffff7fd7f77ff33bg10/b3ffffffffdf5f5ff5g20/7fff77g18/7f",
  "f7f7fffffffffdg11/5f75ff577ffffff7ffff7g12/5fffdg13/dfffdf7fff777ffff7g16/77g18/5fdff7",
  "dfff577fff77g14/df5g109/"]

/-- Packed bitset 31 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask31 : Nat := sunMask% [
  "g34/bg26/7f7g18/37g22/dg29/77fffff7g24/dg17/dff317g24/9d9ffbg18/dffff7f3fff7g24/d7g10/",
  "dfdffff7fff7g102/73fbfbg24/5g17/dg12/bg29/7g16/59ff7g26/dfffbg54/77f5ffffffff55f5g32/d",
  "db1g17/dffdfffdfffffdg38/5f5g30/dg235/dffddfffff9fd7ffdg28/dffffffffddf7fffbff9g23/dg3",
  "2/bffb7g36/77g36/bg27/9fff9g37/dffff7fffb3g25/ddddg30/dg37/ddfffffdfdg27/99ffbg73/dg16",
  "4/dbg30/77f7g62/dfffdfffffdf77ffdg25/57g16/5g137/bffffbg18/dfff7fbg73/df7g61/dg11/5dd7",
  "ffd9fb9bg20/dfdg19/dg11/1fff9g28/7g10/d7ff7ff37g21/dfdg64/dg11/dffdffdg242/"]

/-- Packed bitset 32 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask32 : Nat := sunMask% [
  "fffffff9ff9g17/77g33/3g15/df937g25/bf7g24/77fffff7g13/bbf37g27/137g24/dfffffddg16/5fff",
  "f7fffff7g24/dg11/5ffffff7fff7g73/bfbfbg24/77g28/7g47/bg29/77ff7g26/dfffb99g41/7f7fffff",
  "fff73f5ffffffff55f5g32/dff9ffd9ff9fffffffdfffffdffffffdffdg13/bffbg20/ddfdg30/dg217/dd",
  "ffffbbffbfffffffdffddfffffffdg32/dfffffffff5f7fffff7g24/dg130/dffffff9fffffdg16/bbg28/",
  "b3g106/dg27/9fffbg25/ddg16/bg29/dg35/9ff9g19/7fffdg14/3fff7ffffff77g11/dfffff9fff7g22/",
  "dffffffff9g20/dg31/53b3ffffffff55dg51/dfffdfffffd77g29/57g16/5g137/bffffbg16/dfffff5g1",
  "9/bfffb7g28/dg23/5g73/5fd7ffdffb9g21/dfdg11/9fffffffdffdffffffffdfdfdg73/dff5g20/7fff7",
  "7g21/7f7fffffffffdg11/5ff5ff577g48/7fff77fffff7g16/77g18/5fdfffdffff7g20/dfdg109/"]

/-- Packed bitset 33 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask33 : Nat := sunMask% [
  "g28/77bfffbg44/bffbf77ffffffffbg91/dffb9fffbbbg19/dddg26/7f3dff7g24/d7g10/dfffffddg10/",
  "bfbg101/bbfbffbffbg12/7g33/bg76/7g27/3ffdg25/77f5ffffffff75f5ffffffffbbfb7bbffffbg12/d",
  "ffdg14/dffdg12/dg37/ddfdffffffffbffbbfbfffbg229/ddfdg14/dffddfffff9f57ffdg28/dg18/dg16",
  "3/9fffbg37/dff5f7fffbbfffbfffffbg16/dddg24/dg34/dg15/dg29/ddg19/dfffffffffdfdg47/dffbb",
  "ffbg48/bg52/bbffffbbg45/dbg30/77f7g21/3bb7fffbff3g30/dfffdfffffd7g30/57g16/dfffff7g159",
  "/77bg47/dg11/bg89/5dffffd9fb9bfbbbfffffff7g30/dg44/7g11/7g18/b3g120/5g17/dfffdfffff777",
  "ffff7g36/5ffff7dfffdf7fff7g17/7g109/"]

/-- Packed bitset 34 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask34 : Nat := sunMask% [
  "g29/7g33/bg15/bfb377fffffffffbg94/bbfffff7g19/ddg27/7ffdff7g24/dg11/5fffff55fff7g102/7",
  "7ffff7fff7fffbfbbg12/7g77/7fff7g55/7g29/33f7ffffffff55f5g12/7ffffffbg12/dffdg14/dffdg1",
  "2/dg37/ddfdg14/bfffbg229/ddfdg14/dffddfffffffdg30/bfdg30/bg149/dfdg41/dff5fffffb3g53/7",
  "g50/dfdg27/dg27/bg108/dg29/9g22/bffffffbg77/53b3g28/bff3g12/dg17/dfffdfffffd7g30/57g22",
  "/7g153/dfffff5g53/dfffffffbfffbg85/dfffffdffb9ffffff7fffff7g30/dffdffffffffdfdfdg59/bb",
  "g12/dg77/dg57/77fffff7g36/dfffffdffff77fff7g127/"]

/-- Packed bitset 35 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask35 : Nat := sunMask% [
  "ffffffbbffbg52/bg15/bf337ffffffbfffbg14/bf3g29/7f7g13/bff37g27/137fffff7ffff7g122/bg47",
  "/bfbbffffffffbg11/7ff7f77ffffffff7fffffbg13/7g47/bff337g24/7ff77g11/37g18/bbg40/b7f7fb",
  "ffffff73f7ffffffff7ff77g18/bg15/9fff9bf9g20/dfddg14/bbbg11/dfffffffffdfddg10/dffffbfbg",
  "229/ddfdffbbffbfffffffdffddfffffffdffdg18/bffffffff3f9fffffffff5fffffffbg12/bg142/dg12",
  "/dg17/bg22/55ffff91ffffddg29/7g22/dg17/7g11/7g12/7ffffdg12/77g12/19fffb9ddg21/7dfff7g1",
  "2/bbbfffffffff5fbg26/7g132/df9fdfffffffffdfdg37/53b3ffffffffd5dg10/dfff7ffbf73g12/ddg1",
  "6/dfffdfffffff7g29/57g10/dfdfdg11/dg25/9g13/dfffffffffdfdg15/bfbff7ffffffd7g10/57dfff7",
  "7fff7ffffffbfbff7g12/bffffbbfff1g37/bfffbg29/5fffffffbfff3g21/dg44/7g20/dfdfdffb9fffff",
  "f7fffff7g12/bfffffffff9fffffffdfddffffffffdfdddg52/ddfffffbbg12/ddf7g45/7f7f7g19/5f77f",
  "5ff777fdffffffff77g18/dg24/ddff7g37/5dd5fd7fdf7fffd57g126/"]

/-- Packed bitset 36 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask36 : Nat := sunMask% [
  "ffffffbbffbg52/bg17/bbg28/7g29/7f7g13/bff37g27/137g133/bg47/bfbbg25/77g28/7g47/bff337g",
  "24/7ff77g31/bbg40/b7f7fbffffff73f7ffffffff7ff7g35/9g27/dfddg14/bbbg11/dfffffffffdfdg24",
  "8/ddffffbbffbfffffffdffddfffffffdffdg29/dfffffffff5g217/77ffffbg59/dg17/7g11/7g17/dg27",
  "/9fffbfdg23/dfff7g13/bg12/bg173/dfdg37/57f7ffffffffd5dg51/dfffdfffffff7g29/57g12/dg141",
  "/bffffbbfff1g37/bfffbg29/dg99/dfdfdffb9g35/9fffffffdfddffffffffdfddg74/dg50/7f7g21/77f",
  "dg35/dg28/7g37/5dfdfd7fff7g132/"]

/-- Packed bitset 37 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask37 : Nat := sunMask% [
  "ffffffbbg103/3g45/bff7g214/bg24/7f77g76/bff37g25/7fff7g31/bg41/b7f7fbffffff73f7fffffff",
  "f7ff7g35/9g27/dfddg14/bbbg11/dg11/dg249/dffffbbg10/dffddfffffffdffdg29/dg369/dg29/dg17",
  "/bbg11/bg279/dg11/7g29/57g12/dfdg37/bg13/dg11/dg39/7fdfff77g28/bfffffbfffdg37/bg33/5g3",
  "3/dg65/dfdfdfffdg43/dfddffffffffdfddg74/ddg47/7f7g23/7g63/ddff7g38/dfdff7fff7g132/"]

/-- Packed bitset 38 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask38 : Nat := sunMask% [
  "g63/bg15/bfb37ffffffbfffbg16/7g29/7g47/bbg211/77ffffffff7fffffbg91/7fff7g11/7g73/73f7f",
  "fffffff7ff77g18/bg15/9g27/dfddg28/dfffffffffdfdg11/dffffffbg229/ddfdg14/dffddfffffffdf",
  "fdg27/bfdg30/bg142/dg53/5dffffb3g101/7ffffdg27/9fffbg232/dg37/d3b3g21/dfff7ffbf73g12/d",
  "g17/dfffdfffffff7g29/57g26/dg127/bg81/dfffffffbfffbg87/dfdfdffb9ffffff7fffff7g12/bg17/",
  "dffdffffffffdfdddg59/bbg12/dg75/7fdfff77g10/77g47/7g38/ddffd7fdf7fffd57g126/"]

/-- Packed bitset 39 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask39 : Nat := sunMask% [
  "g63/bg15/bg10/bg66/bff7g212/bfbg21/7ff7f77ffffffff7g67/bffb7g25/7fff7g11/7g62/7g10/73g",
  "10/7g38/bg27/dffdg15/bbg21/dg18/bg231/ddfdg14/dffddfffffffdffdg29/dg228/7g64/dg42/7g31",
  "/99fffbg42/bbg10/5fbg261/ddg16/dg11/7g29/57g10/dfdg53/dfffffffffdfdg27/d7g10/57dfff77g",
  "10/bffff7g12/bg47/bg33/dfffffffbg91/dfffdg10/7g18/bg17/dfddffffffffdfddg61/bg12/dg77/d",
  "fff77g59/7g38/dffff7fff7ffff77g126/"]

/-- Packed bitset 40 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask40 : Nat := sunMask% [
  "g60/bbg17/bffbffffffffbffbg91/9ffb9fffbbbg37/57ffffffff7ff7dffffffffbg18/91bfffffffff7",
  "7ffffddg10/b3bf7g31/77g64/7fbffffbbffbg49/7ff7g31/77f7g18/7g31/77fdfffffffff7f5dg25/33",
  "f7ffffffff77f7fffdf9ffb3fbfbb3fffbg30/dffdg11/ddffff9bg19/ddfdg20/dfb99fbbffbg257/df57",
  "f5dff3ffbg20/bf9g17/bff1ffbffffffbg151/dff5fffff19g34/7ffdff99f9f9g42/ddff7ff5ffffffff",
  "3ff3bg19/9g13/7fff9ffbbf9dd9bffff7g35/dfffffdffffffff9df9bg19/dg20/dffb9ffbg48/dg29/9g",
  "17/9ffffb9ffffbbg42/7ff5ffffffffbd3dg19/53b3g21/1fbfbffbf7bg30/57ffdff7ffdffffffff5g22",
  "/55g22/5dffdg272/1f5g32/7fffffd9f99b71fbfff3g34/dffdg10/dddfffff9g22/dg30/bbg138/5ffdd",
  "fffff7f7ff7fffff11g37/9ff9df1ff99fbfff7g121/"]

/-- Packed bitset 41 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask41 : Nat := sunMask% [
  "g60/bbg17/bg14/bg91/dffb9fffbbbg37/dg12/7fffffffffbg18/91bg15/ddg10/bfbg99/7fbffffffff",
  "bg49/7ff7g31/77f7g63/7ffdg25/33f7ffffffff77f7ffffffffbbfbfbbffffbg30/dffdg12/dffff9bg4",
  "6/bbfbfffbg257/df57ffdff3ffbg20/bf9g182/dffffffff5g35/7fffffbffffbg49/5ffffffff3ff3bg1",
  "9/9g68/dg18/bg40/dfffbffbg48/dg29/9g29/bg45/dg10/7g20/d7f7g21/7g40/dfffdfffffdffffffff",
  "5g22/55g22/7g276/1g34/7fffffd9fb9f73fbg38/dffdg72/bbg138/dffdffffff7g10/57g37/dffdff7g",
  "131/"]

/-- Packed bitset 42 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask42 : Nat := sunMask% [
  "g79/bffbg11/bg91/dffbbg43/dg13/dffffffffbg18/9fbfffffffff77ffffddg10/bfbg99/7fffffffbf",
  "fbg49/7g130/33f7ffffffff77f7g19/bg46/dffffbbg46/dffffffbg259/dfffffffffbg20/bfdg17/bg1",
  "2/bg151/dffffffff7g35/7fffffbbfdfdg49/7ffffffff7g37/7fffdg50/dfffffdffffffffbfffbg40/d",
  "fffdg166/bf3g20/d3b3g21/dffffffbffbg30/dfffdfffffdffffffff7g22/55g22/5fffdg274/7g38/df",
  "fb9bg42/dg13/dfdfffffbg53/bbg148/7g49/dffdff5ffddg127/"]

/-- Packed bitset 43 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask43 : Nat := sunMask% [
  "g60/bg33/bg91/9ffb9g43/dg41/dg17/dg115/bg189/bff7g26/bg35/dg15/dffffbbg45/bbffbfffbg25",
  "7/dfffffdfffffbg43/bffbg167/3g41/bffffbg110/bg59/bg213/7g20/dff7g62/dfffdfffffdg31/dg3",
  "41/dffb9ffffbg114/bg139/dg59/9ffbffbffbffbg125/"]

/-- Packed bitset 44 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask44 : Nat := sunMask% [
  "g79/bffbg11/bg91/dffbbg43/d7g21/bg18/9g12/7ffffddg10/bg35/77g64/7g60/7g34/77g52/77g40/",
  "33g10/77g21/bg51/bbg20/dg32/bg269/bg20/bg22/dfffffffffbg160/b9g40/bbfffdg58/3ffbbg88/d",
  "fffffdffffffff9ff9bg40/dfffdg214/dg40/57ffdfffffdffffffff5g22/55g22/5g317/dffb9g43/dg2",
  "1/9g53/bbg198/dfffffdg131/"]

/-- Packed bitset 45 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask45 : Nat := sunMask% [
  "g18/77g20/bg22/bg15/bff377fff77ffffbg47/7g43/dfffbfffff7g145/7g18/bfbbbg18/7g17/77ff7f",
  "7fff7fffffbg50/7g40/7fff7g11/7g31/77g10/7dfd5g25/33g10/5ffdffffffffddfd5ffffffbg43/dfd",
  "dffbfbbg20/dfdg11/dg11/ddfffbfbg247/d7ffdfffffffddfdffffffbg20/9fdg30/bg151/dffd7g37/d",
  "fdd5fdfff9g62/3fbbg33/dd7ff9ffbbg61/bfffbg18/dg23/dg153/dg37/d3fbg21/dfff7ffff73g30/d7",
  "ffdg14/7g22/55g10/dfdfffffffff5fffdg145/dg53/5fffffdfff9bffffffbfffbg85/dfdfdfdfff9g12",
  "/7g30/dg13/dddfffffbg46/ddfffffbbg88/7fdfff77dfffffffff77g30/7g11/7ffff7f7g34/dfddfff7",
  "fff75ffd77g126/"]

/-- Packed bitset 46 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask46 : Nat := sunMask% [
  "g40/bg22/bg15/bffbg11/bg95/bg278/7g56/7g31/77g40/33g10/5ffdg19/bg49/bfbbg20/dfdg11/dg1",
  "1/dffffffbg269/bg20/bfdg30/bg195/ddffffff9g100/dg69/bfffbg18/dg215/d3fbg21/dffffffff7b",
  "g30/d7ffdg14/7g22/55g26/dg145/dg53/5fffffdg11/bfffbg87/dfffdfff9g43/dg21/bg53/bbg90/dg",
  "15/7g31/7g18/7g34/dfddg11/dg128/"]

/-- Packed bitset 47 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask47 : Nat := sunMask% [
  "g79/bff77fffff7g294/7g17/77ffffffff7g97/7fff7g11/7g31/77g40/33g33/bg100/dfffbg249/dfff",
  "dg38/bfdg234/dg193/dg215/d7g27/7ffff77g31/7g40/57g26/dg217/bg95/dg16/7g30/dg68/dffffff",
  "fbg90/dfff77g10/77g30/7g60/7fff7fffdf7g126/"]

/-- Packed bitset 48 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask48 : Nat := sunMask% [
  "g79/bffbg11/bg95/bg151/7g41/7g23/7g60/7g88/77g40/33g10/7g22/bg49/bfbg21/dg26/dfffffbg2",
  "69/bg20/bg32/bg266/7g107/bfffbg18/dg215/d7g23/dg40/d7ffdg14/7g22/55g22/5fffdg313/dfff9",
  "g43/dg68/ddffffffbg90/dfffffdg41/7g68/dg128/"]

/-- Packed bitset 49 in the quad geo2r05neg z certificate. -/
noncomputable def certificateQuadGeo2R05NegZMask49 : Nat := sunMask% [
  "g79/bg304/7g84/7g88/77g40/33g23/dfdfffffffbg49/bfbg23/dg23/ddfffbg292/bg430/dg215/d7g6",
  "4/d7g17/7g22/55g26/dg313/dg47/dg68/dfffffffbg90/dg47/7g68/dg128/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2592/"])
private noncomputable def m2 : Nat := certificateQuadGeo2R05NegZMask0
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := (sunMask% ["g2592/"])
private noncomputable def m5 : Nat := certificateQuadGeo2R05NegZMask1
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := (sunMask% ["g2592/"])
private noncomputable def m8 : Nat := (sunMask% ["g2592/"])
private noncomputable def m9 : Nat := certificateQuadGeo2R05NegZMask2
private noncomputable def m10 : Nat := certificateQuadGeo2R05NegZMask3
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := certificateQuadGeo2R05NegZMask4
private noncomputable def m13 : Nat := certificateQuadGeo2R05NegZMask5
private noncomputable def m14 : Nat := certificateQuadGeo2R05NegZMask6
private noncomputable def m15 : Nat := certificateQuadGeo2R05NegZMask7
private noncomputable def m15c0 : Nat := certificateQuadGeo2R05NegZMask8
private noncomputable def m16 : Nat := certificateQuadGeo2R05NegZMask9
private noncomputable def m17 : Nat := certificateQuadGeo2R05NegZMask10
private noncomputable def m18 : Nat := certificateQuadGeo2R05NegZMask11
private noncomputable def m19 : Nat := certificateQuadGeo2R05NegZMask12
private noncomputable def m20 : Nat := certificateQuadGeo2R05NegZMask13
private noncomputable def m21 : Nat := certificateQuadGeo2R05NegZMask14
private noncomputable def m22 : Nat := certificateQuadGeo2R05NegZMask15
private noncomputable def m23 : Nat := certificateQuadGeo2R05NegZMask16
private noncomputable def m24 : Nat := certificateQuadGeo2R05NegZMask17
private noncomputable def m25 : Nat := certificateQuadGeo2R05NegZMask18
private noncomputable def m26 : Nat := certificateQuadGeo2R05NegZMask19
private noncomputable def m27 : Nat := certificateQuadGeo2R05NegZMask20
private noncomputable def m28 : Nat := certificateQuadGeo2R05NegZMask21
private noncomputable def m29 : Nat := certificateQuadGeo2R05NegZMask22
private noncomputable def m30 : Nat := certificateQuadGeo2R05NegZMask23
private noncomputable def m31 : Nat := certificateQuadGeo2R05NegZMask24
private noncomputable def m32 : Nat := certificateQuadGeo2R05NegZMask25
private noncomputable def m33 : Nat := certificateQuadGeo2R05NegZMask26
private noncomputable def m34 : Nat := certificateQuadGeo2R05NegZMask27
private noncomputable def m35 : Nat := certificateQuadGeo2R05NegZMask28
private noncomputable def m36 : Nat := certificateQuadGeo2R05NegZMask29
private noncomputable def m37 : Nat := certificateQuadGeo2R05NegZMask30
private noncomputable def m38 : Nat := certificateQuadGeo2R05NegZMask31
private noncomputable def m39 : Nat := certificateQuadGeo2R05NegZMask32
private noncomputable def m40 : Nat := certificateQuadGeo2R05NegZMask33
private noncomputable def m41 : Nat := certificateQuadGeo2R05NegZMask34
private noncomputable def m42 : Nat := certificateQuadGeo2R05NegZMask35
private noncomputable def m43 : Nat := certificateQuadGeo2R05NegZMask36
private noncomputable def m44 : Nat := certificateQuadGeo2R05NegZMask37
private noncomputable def m45 : Nat := certificateQuadGeo2R05NegZMask38
private noncomputable def m46 : Nat := certificateQuadGeo2R05NegZMask39
private noncomputable def m47 : Nat := certificateQuadGeo2R05NegZMask40
private noncomputable def m48 : Nat := certificateQuadGeo2R05NegZMask41
private noncomputable def m49 : Nat := certificateQuadGeo2R05NegZMask42
private noncomputable def m50 : Nat := certificateQuadGeo2R05NegZMask43
private noncomputable def m51 : Nat := certificateQuadGeo2R05NegZMask44
private noncomputable def m52 : Nat := certificateQuadGeo2R05NegZMask45
private noncomputable def m53 : Nat := certificateQuadGeo2R05NegZMask46
private noncomputable def m54 : Nat := certificateQuadGeo2R05NegZMask47
private noncomputable def m55 : Nat := certificateQuadGeo2R05NegZMask48
private noncomputable def m56 : Nat := certificateQuadGeo2R05NegZMask49

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [6796]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 24 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2 : List Nat :=
  [31753, 22262, 63732, 25017, 22210, 23953, 6847, 97485, 95831, 163977, 22686, 31420, 7039,
    76887, 44253, 27948, 192209, 158470, 22511, 167684, 312, 25177, 29568, 97889, 17076, 22540,
    120503, 120516, 17241, 33996, 124841, 492, 97835, 43429, 78001, 163924, 50815, 17350, 91592,
    17796, 40258, 234077, 17363, 98931, 17427, 140278, 225268, 125079, 25701, 137815, 203148,
    50534, 45115, 100147, 69405, 60064, 18181, 96202, 174434, 137767, 140327, 45612, 91697,
    102199, 118296, 42377, 51001, 756, 194722, 207353, 80736, 24523, 59653, 98131, 129314, 60275,
    91617, 192265, 44908, 91654, 8019, 28688, 8365, 136749, 64173, 33687, 44717, 73031, 105828,
    137780, 22997, 170172, 31988, 96211, 174245, 29479, 120871, 60893, 121263, 214386, 2224,
    19161, 91947, 207385, 46424, 98229, 102222, 216050, 156790, 176716, 112853, 19134, 41249,
    100190, 66790, 115247, 105926, 197800, 41395, 169481, 26576, 213143, 96172, 147614, 162766,
    170402, 146839, 194051, 2019, 45692, 247728, 42588, 25777, 73508, 68474, 150936, 120948,
    201878, 9216, 129610, 155417, 137873, 172840, 44913, 61411, 69434, 222654, 92015, 45974,
    174456, 84495, 141383, 40054, 96184, 198334, 86540, 114393, 52193, 84913, 87825, 114502,
    87852, 134558, 52229, 77383, 35411, 52791, 24672, 101835, 200225, 88195, 138245, 102008,
    208834, 29894, 130153, 216858, 213015, 91973, 121342, 29649, 198804, 73366, 61536, 9872,
    81208, 170722, 201159, 20003, 247485, 81810, 119739, 78076, 170497, 137631, 101164, 198899,
    88081, 35782, 194250, 225045, 129671, 70903, 228172, 92739, 183806, 213054, 96748, 202047,
    145665, 32612, 26809, 74331, 234853, 69628, 105994, 98800, 43990, 42742, 196984, 140512,
    53161, 102584, 3541, 113503, 53442, 35228, 82120, 54569, 77474, 126938, 122247, 142075, 82638,
    174475, 140380, 233926, 46801, 73554, 154693, 164731, 136645, 101229, 173093, 207424, 66529,
    180134, 209873, 39143, 173126, 175888, 92928, 238985, 10391, 173195, 192450, 122339, 19467,
    109167, 147830, 32693, 134824, 213057, 155427, 122397, 79082, 90748, 100322, 229536, 216354,
    155735, 120204, 27353, 209392, 226513, 225876, 205746, 188390, 213616, 228919, 79288, 220493,
    131262, 256845, 230750, 259551, 193371, 103848, 98436, 67342, 114831, 216088, 233433, 194195,
    158766, 27417, 186157, 240535, 103936, 169444, 252432, 262074, 30354, 227754, 226538, 137586,
    225257, 5453, 116786, 239980, 169747, 254358, 223060, 68737, 107155, 106198, 215784, 165978,
    165999, 252080, 139367, 135428, 123356, 48464, 131778, 221737, 237934, 80276, 203286, 161365,
    197934, 56597, 14519, 123499, 196230, 257369, 123614, 230776, 235019, 144247, 75494, 209725,
    186432, 204907, 94365, 216668, 247534, 199491, 94403, 197948, 191343, 178877, 206314, 244504,
    98867, 197662, 205660, 72177, 199527, 222246, 215899, 155215, 222267, 49143, 228102, 119143,
    236276, 186539, 192983, 117384, 104853, 191498, 6429, 126414, 29076, 94848, 57339, 33133,
    189404, 128369, 63346, 124050, 247289, 227085, 186715, 256898, 49156, 57513, 193011, 223311,
    243083, 139962, 257246, 95058, 199770, 70546, 205892, 101526, 83682, 245016, 49561, 220943,
    233170, 148868, 258586, 150962, 189020, 215539, 90515, 174231, 256083, 15999, 155086, 253130,
    135729, 254131, 124203, 124257, 49873, 231152, 128500, 196678, 58137, 135780, 255642, 76508,
    127294, 133809, 228816, 208641, 127320, 244019, 140193, 50042, 180514, 146518, 239167, 222086,
    160295, 220289, 58994, 140234]
private theorem eq2 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -1, -2) (1, 1, 0) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat := [6796]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -1, -4) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [6796]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -3, -4) (1, 1, 0) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [63765, 70295, 95799, 67959, 63794, 22390, 6874, 22321, 22493, 31208, 163988, 70602, 31244, 283,
    163655, 7017, 301, 44409, 78656, 34010, 170018, 78550, 69026, 24497, 1072, 72669, 7243, 596,
    207056, 136256, 168935, 86491, 164111, 201864, 339, 189731, 69071, 154576, 65028, 167286,
    97508, 34580, 17791, 1357, 29904, 40945, 207238, 184173, 189794, 128770, 81323, 1097, 50560,
    91667, 86350, 65960, 73120, 105871, 114922, 68033, 102144, 73074, 17708, 80783, 179723, 51811,
    68012, 175033, 60896, 99017, 156764, 64126, 1368, 17756, 107188, 119849, 195458, 176702,
    190063, 221354, 99483, 170434, 125569, 91905, 105850, 45526, 96724, 92784, 3418, 85766,
    173987, 91800, 206419, 45349, 151867, 45437, 108621, 164472, 189974, 126947, 46732, 26054,
    145650, 159806, 176859, 3049, 26707, 226635, 19374, 74003, 68184, 130197, 164893, 82487,
    202062, 11754, 10743, 211320, 4114, 4135, 64273, 45124, 98144, 71404, 192311, 2157, 81533,
    147589, 51882, 101678, 19957, 52601, 138146, 10949, 101111, 211253, 47363, 81071, 10977,
    138445, 11023, 109250, 101136, 207409, 26641, 25871, 10065, 46973, 118521, 47030, 106065,
    231887, 118749, 54026, 194121, 2524, 26894, 127726, 39220, 157385, 66606, 128888, 61251,
    43865, 40806, 147843, 203371, 263624, 188097, 99819, 103958, 147133, 37086, 202466, 226728,
    204809, 108710, 111161, 123547, 72118, 252693, 94241, 150704, 232790, 198156, 147175, 155586,
    14959, 249656, 256672, 111467, 101898, 6234, 201270, 187589, 200533, 94961, 257022, 257063,
    208463, 27673, 213966, 133075, 248571, 255626, 97335, 166645, 263647, 95363, 21776, 16277,
    223455, 76712, 220998, 208659, 178271, 145425, 134018, 202992]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -1, -4) (1, 1, 0) c5 =
  m5 := by decide +kernel
private noncomputable def c6 : List Nat := [6796]
private theorem eq6 : m5 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -1, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [6796]
private theorem eq7 : m5 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -3, -8) (1, 1, 0) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat := [6796]
private theorem eq8 : m5 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -1, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [6811, 28430, 28554, 80687, 225597, 168384, 28392, 44266, 44287, 31909, 33601, 127343, 151109,
    442, 45002, 25463, 89694, 24172, 59170, 72726, 18277, 172789, 164011, 76905, 45059, 60110,
    108846, 189148, 248492, 189765, 43522, 134127, 35267, 169060, 176439, 3296, 69591, 43930,
    129261, 81443, 127407, 7891, 66740, 162958, 9202, 19831, 170383, 19865, 189600, 102793,
    164773, 115767, 74041, 127931, 92507, 17318, 7738, 183223, 164209, 86161, 192230, 175019,
    91415, 200168, 9123, 45342, 25661, 106672, 53552, 164587, 190064, 92332, 241012, 32224,
    220554, 207109, 87862, 154743, 11178, 52263, 89984, 73965, 168008, 208851, 113886, 127911,
    39938, 73658, 24751, 41570, 71695, 78381, 138514, 141113, 31598, 233404, 182604, 225922,
    217864, 48093, 215263, 155745, 48134, 99879, 103930, 37140, 104160, 30490, 191240, 120271,
    123588, 28306, 100354, 234837, 229248, 214716, 33901, 135623, 205692, 231267, 237554, 58974]
private theorem eq9 : m5 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -3, -8) (1, 1, 0) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [63765, 70295, 28430, 22390, 22321, 22493, 225597, 68978, 59188, 283, 163655, 163988, 31208,
    188254, 7017, 135880, 120328, 301, 50525, 80687, 28554, 43930, 31909, 78546, 69026, 72726,
    189758, 100378, 164103, 596, 339, 7106, 151109, 127407, 158461, 164011, 25231, 102103, 201864,
    154576, 59170, 89694, 97508, 33601, 179104, 168935, 60224, 108846, 127343, 1074, 184173,
    129353, 65129, 172789, 207238, 7183, 189731, 69071, 44557, 129261, 25463, 119838, 51428,
    248492, 26396, 210092, 175033, 8540, 167761, 183223, 81443, 183208, 189148, 18277, 189765,
    134127, 60896, 176439, 170434, 179723, 106680, 108621, 7738, 28072, 46394, 141813, 60054,
    136260, 173987, 86350, 65960, 18394, 69180, 7891, 206419, 169060, 66740, 99483, 31706, 182369,
    189588, 69471, 126947, 170383, 92332, 246323, 32224, 136545, 69309, 99620, 3296, 69587, 10500,
    76981, 43873, 167321, 45124, 91800, 100404, 60335, 86161, 195458, 190041, 92128, 221354,
    209320, 46537, 125569, 19831, 189974, 81533, 19227, 23420, 32135, 190064, 98956, 8977, 198229,
    9930, 189600, 134562, 10065, 92706, 82341, 118521, 26198, 174718, 196945, 193269, 68184, 3418,
    169529, 164893, 18741, 24779, 53233, 54183, 39220, 157385, 127931, 108179, 92507, 11754,
    107398, 62098, 92535, 141113, 31598, 98144, 164209, 8097, 71404, 61398, 200168, 192311, 1620,
    73162, 45349, 212466, 120961, 53552, 146709, 101678, 207109, 211253, 47363, 81057, 10977,
    26630, 81853, 207413, 87862, 102793, 138195, 25871, 211264, 11178, 185167, 47030, 29844,
    109344, 73965, 208851, 92464, 245087, 130197, 113886, 39938, 195182, 69342, 82035, 73658,
    30212, 86774, 60684, 128888, 10711, 2602, 78381, 53463, 108081, 182604, 75139, 190956, 216165,
    225922, 191007, 131438, 215263, 99819, 99879, 110885, 225565, 37086, 153247, 136182, 21414,
    104160, 191240, 123547, 94241, 178830, 150704, 137214, 155586, 14959, 249656, 48950, 144332,
    63221, 128336, 238487, 63331, 126463, 57402, 33901, 200533, 231592, 257022, 257063, 144764,
    208463, 211113, 133129, 135623, 87125, 239255, 83728, 231267, 166637, 188230, 174900, 141035,
    224242, 111919, 255792, 233849, 16277, 184060, 141068, 124489, 16595, 237554, 84144, 63721,
    112291, 112316, 38437]
private theorem eq10 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -3, -4) (1, 1, 0) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [6796]
private theorem eq11 : m10 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -5, -8) (1, 1, 0) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [167119, 44131, 44116, 137409, 44223, 68333, 409, 44409, 136253, 65786, 16969, 68377, 125106,
    170081, 24162, 25066, 44378, 18912, 91748, 229279, 72669, 59349, 23170, 1052, 77125, 179949,
    207056, 31870, 187338, 247470, 70851, 70667, 7000, 50443, 18043, 576, 60110, 114922, 8860,
    170450, 59407, 164016, 7854, 7412, 198285, 163696, 125470, 19100, 97999, 99017, 92560, 35436,
    141310, 81323, 65018, 86039, 44944, 65313, 73105, 45266, 34329, 95935, 8295, 60159, 24354,
    46506, 214375, 108045, 163108, 46609, 80878, 183539, 170357, 170397, 159804, 200104, 69518,
    77351, 11832, 81242, 157307, 154743, 172947, 184306, 179540, 35522, 183322, 160108, 168465,
    85113, 53108, 216282, 142261, 23604, 39295, 253425, 195953, 108359, 113539, 259625, 161302,
    111161, 148499, 132185, 148699, 124003, 218529, 147238, 253572, 178032, 129230, 259313, 67907]
private theorem eq12 : m10 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -7, -8) (1, 1, 0) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [67959, 6811, 63794, 95799, 168384, 44266, 31244, 24497, 167790, 65786, 44287, 44409, 72669,
    7243, 229764, 24172, 442, 59283, 1097, 70667, 17318, 45194, 45059, 114922, 70851, 170018,
    7846, 530, 60110, 65028, 73074, 17708, 80878, 44378, 71053, 17756, 34329, 24135, 95935, 43522,
    68033, 128774, 35267, 19090, 99017, 26707, 96724, 59407, 50966, 18043, 207056, 107188, 164162,
    192230, 119849, 175019, 9086, 45342, 125522, 151867, 46506, 225682, 91905, 163108, 164587,
    45526, 81242, 154743, 35522, 168008, 106065, 122031, 115767, 233404, 215206, 48093, 113539,
    161377, 14848, 100354, 234837, 229248, 23813, 257633, 205692, 95397, 163911, 214570, 76840]
private theorem eq13 : m10 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -5, -8) (1, 1, 0) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [44131, 6811, 63792, 22231, 16927, 137409, 168384, 44266, 28392, 31245, 409, 65786, 64027,
    68377, 125106, 77125, 147514, 44287, 442, 167790, 25201, 24162, 229279, 17318, 59283, 18912,
    170081, 31870, 18113, 70667, 44378, 76909, 173972, 60259, 45194, 45059, 60110, 24135, 73074,
    8220, 70851, 214375, 80878, 100484, 164016, 17978, 7854, 7412, 50930, 114922, 119849, 95935,
    128770, 35267, 97999, 108045, 92560, 170397, 141310, 157359, 59407, 71053, 65313, 18043,
    73105, 34329, 60159, 34624, 45796, 46506, 225682, 163108, 170357, 45526, 128948, 107297,
    74229, 77351, 154743, 172947, 67012, 35522, 9514, 160108, 122031, 179560, 102620, 130247,
    215206, 253425, 48093, 143817, 259625, 104331, 148699, 228996, 229248, 136493, 186723, 216023,
    218529, 246850, 147238, 220799, 95397, 214570, 259313, 187633, 67907]
private theorem eq14 : m10 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -7, -8) (1, 1, 0) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [16816, 22335, 197484, 93, 33966, 50319, 6907, 63785, 163977, 25101, 268, 91512, 70998, 108756,
    145448, 127105, 50365, 97629, 17065, 167185, 27944, 40989, 76905, 24077, 17148, 7126, 34010,
    40525, 184569, 167684, 50517, 28049, 120328, 212449, 17076, 22425, 40539, 22955, 45204, 24329,
    98139, 120809, 51001, 34328, 115134, 43915, 91561, 101961, 51480, 41224, 17960, 45229, 129368,
    42077, 43415, 40945, 129353, 25721, 179104, 100739, 159747, 64126, 98990, 107933, 17549,
    50583, 87609, 31839, 18898, 8267, 25875, 120851, 65049, 34293, 141690, 40492, 97539, 119802,
    108846, 113047, 43442, 71053, 100147, 91640, 184653, 180200, 184243, 34471, 8000, 24135,
    107586, 244921, 66056, 24562, 209183, 70720, 34374, 208774, 229783, 51178, 233199, 41166,
    68140, 68627, 963, 43819, 18267, 188753, 60123, 182987, 34580, 119849, 189731, 206281, 180546,
    1904, 227411, 140406, 169892, 156764, 8891, 9218, 9006, 103016, 129819, 66687, 38767, 23272,
    60391, 9057, 66735, 61411, 100982, 225203, 2157, 183254, 92040, 155825, 105926, 228183,
    174649, 46576, 19731, 195499, 169503, 102246, 213244, 26576, 128928, 235518, 220554, 197562,
    180780, 118775, 243701, 120943, 167372, 176702, 52435, 102356, 45284, 200735, 172890, 35267,
    142109, 214386, 18557, 8860, 19174, 61020, 100797, 40035, 92201, 201343, 169481, 61027, 78039,
    51577, 52523, 84494, 155807, 137583, 68494, 8634, 19865, 87791, 101652, 185010, 115515, 73584,
    30032, 10979, 96329, 102816, 134599, 2409, 117878, 92827, 71572, 105994, 9534, 125779, 82487,
    212422, 138247, 184475, 156742, 112859, 180940, 107729, 219158, 188816, 29653, 225637, 61550,
    81770, 77261, 170722, 130177, 60572, 114393, 31005, 185361, 78076, 109106, 46897, 11144,
    92680, 96311, 66449, 119566, 129671, 129686, 137432, 142316, 179524, 20255, 185379, 88102,
    47150, 81973, 149439, 245073, 61793, 66247, 115631, 40155, 53073, 108118, 82442, 126971,
    100874, 53141, 26899, 152087, 99701, 60683, 182350, 85744, 10623, 127935, 69232, 78114, 99751,
    118341, 226450, 29028, 10795, 176764, 65610, 35725, 147843, 185423, 93150, 19030, 200930,
    30027, 117822, 114408, 113221, 69518, 214406, 52701, 61137, 80047, 238676, 175215, 33833,
    187852, 11244, 109120, 23492, 109317, 66209, 107798, 196967, 107821, 24714, 11361, 190327,
    42742, 183354, 67039, 53108, 142239, 106448, 164878, 74050, 109167, 106020, 239726, 102012,
    47641, 68203, 211310, 20424, 77428, 79082, 127469, 125381, 195585, 112442, 102653, 169107,
    26340, 12082, 92535, 224419, 224440, 193251, 134591, 121958, 66116, 2524, 184335, 136361,
    210815, 216858, 87493, 205572, 241536, 82647, 229819, 234890, 91390, 228257, 227473, 130441,
    243202, 54757, 67124, 118849, 185563, 138622, 256794, 136990, 184186, 260164, 170972, 210930,
    256365, 145788, 120465, 250788, 12559, 12595, 142587, 198668, 85261, 263654, 4485, 160114,
    195750, 36118, 109944, 233085, 147061, 71869, 253041, 55245, 181225, 171077, 4665, 20567,
    214977, 258214, 185707, 252386, 207666, 62353, 13050, 13092, 171158, 244440, 122647, 157775,
    190749, 251192, 110194, 237237, 122679, 261125, 150162, 4871, 131026, 249495, 204347, 217730,
    55662, 222441, 246581, 110357, 13701, 216354, 155733, 245308, 75023, 171359, 119722, 219642,
    139171, 47887, 253740, 165705, 13853, 165712, 244308, 55839, 103820, 233404, 80173, 116661,
    262777, 181515, 203567, 229978, 224350, 188097, 186127, 257898, 28859, 48106, 108337, 158705,
    246251, 42883, 263664, 158766, 175785, 180373]
private theorem eq15c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 1, -2) (1, 1, 0)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [160995, 235356, 116745, 158086, 21234, 206596, 143806, 158800, 257161, 198002, 237256, 163559,
    237168, 143888, 56360, 123014, 5511, 168757, 257753, 227058, 110960, 223048, 37140, 248608,
    75269, 144028, 37190, 14323, 193538, 153333, 204777, 256401, 199443, 252082, 161251, 104150,
    30477, 80229, 238775, 48558, 230004, 191210, 5757, 111153, 153379, 67514, 162616, 48688,
    186378, 94226, 48749, 113117, 104330, 80386, 199466, 257170, 136195, 230716, 227245, 187564,
    258207, 209725, 48797, 248015, 226738, 104448, 217942, 5797, 67534, 257192, 194557, 255146,
    226018, 56972, 156985, 80590, 263684, 161531, 37453, 208184, 15082, 148706, 144353, 257211,
    148726, 248865, 200767, 144403, 226868, 132526, 68932, 94652, 94658, 37568, 169230, 172029,
    183652, 201270, 193983, 104853, 230196, 21602, 111574, 181863, 239805, 186677, 202669, 63346,
    231558, 240272, 253537, 124019, 161696, 21656, 15447, 49156, 118644, 128400, 263708, 219994,
    260876, 49306, 223307, 257227, 167649, 257246, 191724, 191730, 258493, 15648, 261556, 184158,
    15680, 202734, 147245, 100290, 85390, 147260, 49492, 77761, 227863, 135623, 154290, 57741,
    234757, 196524, 255250, 133287, 191801, 205692, 83721, 141644, 89038, 221305, 133392, 173528,
    133454, 77864, 253128, 166680, 174918, 144989, 196667, 148931, 124203, 235417, 124277, 49893,
    231152, 124312, 105439, 133528, 151483, 258186, 198480, 218480, 209527, 215705, 261007,
    112107, 112142, 169301, 262742, 175003, 16428, 172512, 187045, 231007, 247723, 231752, 187096,
    16540, 263723, 87571, 234053, 76504, 16558, 105626, 105677, 209135, 192103, 76563, 222043,
    90591]
private theorem eq15c450 : m15c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 1, -2) (1, 1,
  0) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 1, -2) (1, 1, 0)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [70283, 70295, 22210, 33949, 22288, 135845, 68780, 16978, 167125, 63794, 63885, 65004, 127364,
    158470, 33622, 77948, 28902, 135862, 59464, 70602, 170018, 22691, 16906, 50401, 167729, 28392,
    352, 87398, 63850, 59340, 7158, 70636, 188245, 78550, 41049, 102091, 17259, 22615, 200671,
    100757, 29454, 98930, 29584, 90678, 44541, 34174, 78015, 72429, 1126, 164070, 39994, 176606,
    89705, 17708, 31244, 18894, 157027, 156579, 73120, 78699, 17761, 95942, 149934, 158897, 50815,
    28684, 17823, 19577, 64268, 41126, 1317, 129322, 65064, 28010, 78758, 40459, 50534, 173987,
    25919, 84343, 120659, 25619, 169970, 44397, 184689, 101943, 1097, 68012, 189797, 175866,
    159774, 180765, 18199, 86072, 120783, 25949, 69085, 121742, 175583, 45349, 227433, 118296,
    108806, 7629, 17576, 51429, 183760, 147620, 81681, 121122, 87757, 78395, 9679, 117618, 9123,
    70876, 77048, 84845, 34815, 145650, 182426, 19384, 18685, 39143, 41317, 121064, 19473, 128877,
    107672, 45006, 38584, 42377, 29479, 175272, 137814, 72897, 51972, 201318, 147441, 71404,
    157294, 179483, 77037, 160269, 53553, 97554, 77076, 167329, 92260, 39924, 84854, 126951,
    206452, 34824, 102261, 170390, 107293, 81191, 226601, 147946, 20220, 73939, 109305, 3324,
    29844, 47131, 53863, 92815, 85856, 170604, 52882, 146852, 152072, 90037, 42759, 11468, 11965,
    130082, 200225, 65534, 61201, 256345, 11638, 125829, 128652, 10743, 53442, 112582, 118356,
    195445, 4124, 1072, 45048, 136256, 87683, 2766, 164303, 102222, 8912, 198219, 34845, 119222,
    19934, 86631, 93169, 179467, 19994, 90935, 134388, 54341, 129979, 129999, 192581, 26641,
    114418, 183165, 3103, 52723, 175880, 26727, 115538, 242778, 136651, 46989, 212521, 97648,
    226635, 106424, 92411, 217017, 35501, 81950, 96748, 221406, 53898, 32596, 96787, 3872, 10291,
    66550, 61782, 192623, 23533, 183573, 61846, 39118, 173126, 88173, 82048, 224374, 71317,
    142015, 127696, 136339, 30212, 18737, 160452, 100884, 70448, 74075, 65577, 236670, 99714,
    176296, 10606, 93031, 190150, 88257, 53389, 3613, 41570, 46321, 91033, 103006, 99769, 212801,
    47690, 88317, 222549, 115876, 74512, 185517, 103324, 206035, 243667, 12576, 130687, 253026,
    12738, 55160, 209663, 160547, 155165, 182559, 252481, 69755, 36221, 165372, 147074, 227589,
    217604, 249469, 247843, 152557, 251912, 129051, 219517, 194920, 204316, 36601, 209386, 86918,
    128656, 88806, 262133, 222821, 237712, 131296, 93592, 217864, 239335, 178727, 227300, 241646,
    262803, 158744, 143558, 101341, 42937, 21081, 14026, 116782, 158124, 221697, 146029, 175189,
    136166, 104111, 128164, 208983, 116942, 254565, 162550, 177530, 139420, 224805, 119290,
    242685, 211659, 243114, 67750, 155090, 37893, 154428, 37905, 83880, 136523, 159363, 238199,
    39647, 21835, 251599, 233881, 101574, 199954, 105554, 263737, 95595, 191980, 145130, 263114,
    149080, 251713, 150275, 162064, 58756, 237516, 205513, 76656]
private theorem eq16 : m15 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [59098, 22, 77899, 63765, 44127, 39827, 24061, 78203, 33543, 44293, 120505, 95795, 167, 100716,
    22359, 24100, 178297, 67959, 86149, 70706, 22672, 183, 65155, 64045, 127343, 141777, 78565,
    238966, 22605, 78334, 59639, 87408, 192253, 109050, 2740, 140357, 184759, 47505, 61251, 84409,
    50973, 24497, 164197, 1368, 174444, 77122, 64137, 150984, 105871, 179042, 220849, 71157,
    91873, 137851, 121212, 129884, 71180, 3445, 134789, 114604, 98802, 53403, 9589, 242668,
    126091, 229927, 4826, 253187, 252658, 141564, 98741]
private theorem eq17 : m16 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 7, -8) (1, 1, 0) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [63765, 100716, 59257, 67959, 178297, 120505, 22672, 95799, 44289, 79682, 24100, 102077, 72647,
    65159, 167849, 69026, 59639, 178342, 225268, 125077, 95814, 22359, 141777, 50740, 163924,
    184229, 238966, 44678, 22605, 84409, 127343, 25548, 87422, 174444, 651, 17367, 197538, 117704,
    218359, 184759, 78326, 164197, 45124, 18359, 7193, 76921, 29904, 71026, 207070, 194030, 90721,
    61359, 179042, 91873, 137851, 71180, 187711, 46660, 137873, 89830, 45598, 100452, 195055,
    61251, 64137, 105871, 137780, 207238, 220849, 71157, 129884, 121937, 66413, 73390, 34853,
    47614, 130197, 134789, 85011, 250926, 122076, 53403, 213320, 224073, 4826, 122845, 131424,
    251814, 252434, 204536, 247386, 123499, 241869, 258756, 220199]
private theorem eq18 : m16 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 5, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [59098, 64943, 63753, 25022, 59257, 141089, 44293, 78203, 95795, 120505, 167, 78309, 24100,
    38510, 183, 22541, 24037, 22359, 90864, 25140, 17128, 189719, 65340, 238966, 86149, 72435,
    64045, 64137, 84335, 44678, 39891, 31426, 78334, 227376, 442, 78801, 651, 66044, 90721,
    102451, 61328, 61345, 46660, 184759, 84409, 7748, 96196, 61270, 38601, 76921, 85664, 8365,
    179042, 220849, 218359, 71159, 137851, 121193, 121355, 86331, 101067, 46650, 60526, 125337,
    51892, 140454, 100452, 136910, 3445, 217117, 195582, 52315, 182454, 39209, 108672, 195055,
    73681, 54545, 137940, 39270, 35245, 9589, 229927, 236803, 122845, 173806, 135368, 253153,
    212873, 219736, 98741]
private theorem eq19 : m16 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 7, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [63765, 100716, 63753, 59257, 44153, 31771, 22390, 22672, 95799, 22569, 78309, 22540, 65159,
    60306, 107658, 167849, 65830, 24037, 119838, 50740, 102455, 22435, 29366, 17316, 97839, 38601,
    184586, 651, 84335, 197538, 44678, 207238, 117704, 209250, 218359, 442, 78326, 7193, 71026,
    227376, 85664, 194030, 3675, 137851, 2171, 73219, 52507, 60526, 100452, 9489, 197618, 61251,
    17594, 178342, 8365, 1460, 69423, 2018, 45691, 32032, 137873, 184759, 89830, 96554, 3081,
    112507, 41285, 41472, 200915, 46252, 214744, 130197, 179774, 134789, 250926, 122076, 164893,
    195055, 54545, 39270, 225706, 188058, 249474, 4826, 158637, 122845, 227703, 186255, 204536,
    212873, 123499, 98741]
private theorem eq20 : m16 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 5, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [31755, 70295, 23953, 63765, 67959, 100716, 22390, 135845, 24017, 70693, 22672, 6874, 127364,
    168384, 95799, 163988, 29366, 31244, 28902, 158470, 70602, 442, 167729, 326, 22435, 28392,
    78550, 43429, 78326, 25417, 78015, 69026, 174444, 125077, 184173, 17367, 197496, 170018, 651,
    129266, 179188, 167849, 50815, 154576, 136256, 73120, 91415, 170192, 24193, 102091, 178342,
    78771, 17927, 44678, 114922, 22540, 101943, 1317, 65028, 154598, 102144, 81054, 17708, 17318,
    40459, 1072, 98144, 7854, 73074, 65159, 19577, 50534, 173987, 17594, 69071, 188319, 19141,
    125569, 108802, 24523, 1126, 60765, 149926, 45151, 175841, 192230, 51053, 207238, 146839,
    247728, 112356, 7193, 43493, 113743, 117618, 71404, 206419, 115247, 1722, 121016, 51811,
    91905, 46660, 200185, 70903, 164810, 231887, 99714, 200694, 24501, 24529, 175019, 190039,
    9123, 45349, 170322, 164567, 197800, 196925, 29987, 227433, 189974, 92260, 126947, 137873,
    147589, 102261, 145650, 180278, 81191, 89923, 31015, 26232, 32612, 152072, 10291, 121042,
    115767, 35581, 121064, 70448, 35636, 30227, 176296, 41570, 24816, 88317, 97839, 1097, 8365,
    175583, 179483, 24223, 221354, 9735, 129438, 47311, 129449, 146692, 198219, 223596, 34835,
    254828, 113641, 86631, 192408, 137629, 80948, 102759, 84913, 26641, 216921, 183165, 89983,
    10065, 170516, 226635, 93266, 41472, 96748, 200915, 69591, 115743, 96787, 3367, 73972, 141950,
    106065, 130197, 69628, 195558, 194119, 85048, 11458, 173126, 88173, 224374, 250926, 122076,
    164893, 41317, 127696, 122103, 74075, 151267, 11638, 54210, 53389, 128652, 10743, 61251,
    53442, 40807, 211320, 118356, 91033, 195445, 100197, 47690, 5117, 190941, 203371, 263752,
    217864, 239335, 253885, 101341, 56109, 42937, 36966, 251458, 103958, 163527, 14026, 200816,
    32878, 204536, 202476, 56461, 208983, 113101, 80276, 212883, 224805, 123499, 227995, 150704,
    132025, 205876, 171809, 217920, 249601, 171836, 33044, 178877, 41675, 48987, 49012, 101469,
    233569, 256672, 42158, 123705, 235098, 183461, 171920, 39505, 57128, 104750, 6459, 238486,
    104953, 139765, 198700, 175463, 133083, 199791, 237195, 136693, 189573, 254645, 231618,
    136523, 233854, 16277, 205440, 233893, 251713, 149114, 176219, 237516, 182905]
private theorem eq21 : m15 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 1, -4) (1, 1, 0) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [70287, 33949, 22288, 22210, 25017, 33622, 68780, 188245, 124845, 63794, 87398, 59464, 72647,
    225268, 105808, 44541, 157027, 34172, 189797, 29584, 120505, 127403, 175814, 25619, 68033,
    102077, 18894, 120783, 78758, 118296, 41126, 45115, 1357, 137815, 72897, 51429, 78699, 175866,
    71180, 39924, 174666, 84411, 70636, 107658, 339, 7629, 59639, 1368, 129322, 175272, 158912,
    69085, 137780, 77037, 92058, 170390, 45598, 101678, 93169, 26156, 142300, 136651, 20221,
    53863, 53898, 52882, 3872, 71317, 65534, 160452, 65577, 125829, 126988, 4124, 131424, 156847,
    251814, 128164, 116942, 194406, 119290, 242685, 241869, 83880, 220199, 58756, 156680]
private theorem eq22 : m21 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 3, -8) (1, 1, 0) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [6811, 6847, 25017, 22288, 22210, 44153, 31208, 22511, 63794, 33622, 124845, 65792, 16940,
    17241, 17279, 225268, 31909, 137815, 157027, 301, 225597, 140278, 124967, 91617, 194722,
    17259, 25701, 17756, 65830, 28039, 44358, 1357, 1368, 175033, 98241, 120505, 45612, 38601,
    164209, 45059, 129314, 44649, 68458, 41034, 97508, 200168, 41263, 192496, 31332, 45115,
    127407, 51190, 73048, 175866, 194051, 73182, 92015, 106734, 170402, 101678, 159811, 92784,
    39270, 4124, 107658, 339, 118296, 18894, 38561, 45124, 175272, 89694, 2019, 102222, 117635,
    53552, 164472, 174456, 187789, 47363, 81071, 142300, 114502, 52723, 25871, 141305, 89984,
    109307, 145665, 114578, 73658, 152113, 71681, 108081, 77474, 194195, 30354, 123356, 197934,
    123547, 188479, 139453, 245670, 6234, 97258, 255626, 166637, 15999, 49861, 200051, 187186]
private theorem eq23 : m21 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 1, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [63753, 22288, 44153, 168352, 63794, 68780, 22569, 28430, 167127, 33622, 402, 59340, 78309,
    16906, 17279, 124957, 17241, 137814, 114302, 31771, 65830, 59983, 157027, 172770, 29710,
    24037, 44358, 22615, 80711, 41126, 45006, 197568, 175814, 78699, 73024, 120700, 17259, 44397,
    60306, 98241, 38810, 38601, 7629, 106616, 84335, 78758, 189797, 29584, 193666, 147736, 70636,
    87398, 183223, 173972, 69085, 18174, 28730, 8422, 137851, 2018, 45393, 26530, 32032, 26156,
    159811, 85007, 73939, 39270, 107658, 352, 118296, 160025, 175272, 113311, 60224, 51429,
    102222, 149345, 53552, 73219, 84845, 39924, 176659, 240302, 34824, 170390, 25828, 198229,
    61605, 52660, 189600, 226601, 164928, 114418, 194250, 112507, 210102, 46956, 154748, 136651,
    46989, 53863, 109375, 182454, 19528, 54545, 10606, 93031, 125829, 71681, 46321, 62068, 80077,
    103006, 79846, 262803, 79313, 257937, 139453, 70004, 248338, 80575, 112825, 208443, 129169,
    169273, 189472, 83787, 175494, 37905, 159367, 182864]
private theorem eq24 : m21 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 3, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [50278, 39792, 6811, 25017, 22210, 187313, 22569, 6847, 136253, 28430, 16994, 65792, 301, 16940,
    402, 124845, 225268, 44649, 78305, 157027, 31909, 17241, 28039, 25187, 395, 45059, 172740,
    174620, 91617, 17279, 22807, 44358, 120503, 38601, 173972, 7629, 17978, 164209, 60306, 69085,
    78699, 99468, 45115, 160025, 175033, 29584, 137851, 2018, 45393, 34984, 115503, 87795, 19528,
    39270, 70636, 339, 45612, 183223, 38561, 31332, 7798, 175272, 89694, 51190, 73024, 184677,
    179723, 176474, 53552, 84845, 51882, 121434, 25828, 198229, 47363, 81071, 184286, 52263,
    136651, 66480, 169529, 114578, 101235, 54246, 108179, 71681, 46321, 26335, 80077, 257937,
    263766, 30490, 161365, 123547, 139453, 245670, 246690, 94455, 28306, 132800, 253572, 189472,
    156278]
private theorem eq25 : m21 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 1, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [38, 23972, 22210, 63792, 135845, 114160, 28902, 167125, 16978, 65830, 31771, 28430, 22569,
    107142, 50380, 95799, 44179, 59257, 17419, 164012, 16910, 167813, 63885, 167729, 59340, 7158,
    168352, 78309, 17316, 41049, 70602, 170016, 44397, 352, 50475, 22615, 70636, 196, 168384,
    22644, 107658, 135862, 119838, 22435, 24037, 17241, 95862, 184586, 201680, 41126, 1317, 651,
    167849, 197538, 44541, 51120, 146640, 76921, 184173, 40608, 25619, 183223, 59983, 101943,
    137829, 34033, 73024, 8422, 96196, 80711, 173972, 149934, 65332, 137814, 178342, 50815, 25288,
    28684, 115042, 44678, 8390, 30942, 1072, 136260, 34347, 72897, 39994, 28010, 172770, 29584,
    90721, 180765, 19577, 66044, 31880, 69085, 51429, 187382, 120700, 18174, 17761, 38601, 107672,
    40459, 227376, 85664, 8365, 137745, 189797, 187680, 72993, 215979, 7748, 108802, 7629, 78801,
    102455, 1795, 147620, 87757, 1460, 69423, 218359, 46406, 23282, 138027, 125303, 193666, 77076,
    119218, 61598, 96290, 33819, 136910, 20196, 85007, 146852, 152072, 20287, 11468, 130082,
    88001, 86198, 17594, 175272, 183760, 218662, 61345, 197774, 201318, 9679, 118711, 190039,
    2018, 9708, 45691, 77048, 61488, 192367, 121016, 121347, 73217, 227433, 167942, 52507, 60526,
    126951, 127590, 184759, 34824, 107293, 114485, 90935, 232245, 129979, 137629, 129999, 26156,
    189600, 149409, 3081, 160419, 170585, 170604, 20317, 39118, 39143, 88173, 125829, 134842,
    39238, 61251, 1097, 17576, 60765, 42200, 78395, 216111, 157294, 162958, 129527, 100775,
    101644, 45393, 52094, 170322, 66806, 97554, 84845, 32032, 39924, 81540, 84854, 45526, 152129,
    114381, 19934, 134718, 25828, 140454, 179467, 19994, 61570, 29255, 61605, 134388, 54341,
    159811, 11023, 115378, 3103, 46193, 89983, 159587, 114524, 89921, 112507, 46956, 154748,
    242778, 136651, 11261, 41285, 35501, 92443, 66480, 182426, 200915, 109305, 46252, 214744,
    53863, 196954, 69591, 9489, 96787, 118539, 92879, 134789, 183573, 90037, 42759, 54018, 71317,
    155876, 3609, 128652, 46321, 130141, 26335, 39270, 80077, 91025, 103006, 211331, 147466,
    54596, 206522, 225706, 195605, 74512, 62235, 206035, 224183, 188058, 252424, 55145, 155165,
    182559, 27147, 247843, 231906, 103604, 158637, 83403, 30300, 128670, 88806, 244878, 195908,
    122845, 93472, 226356, 20883, 32774, 146879, 116597, 5096, 239335, 241829, 257316, 101341,
    158008, 42937, 227703, 191054, 14026, 252434, 200816, 100606, 110841, 247893, 211501, 211509,
    224607, 262685, 177528, 104161, 222236, 211659, 219736, 194147, 188697, 236111, 14644, 70004,
    249601, 240162, 202590, 248338, 178877, 80561, 80602, 6050, 49012, 233569, 211828, 212676,
    57128, 259397, 235167, 6536, 257352, 246181, 21723, 15578, 213889, 186819, 85948, 155090,
    95260, 221186, 30727, 166751, 79561, 259433, 39647, 21835, 233881, 250727, 243146, 98741]
private theorem eq26 : m15 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 3, -4) (1, 1, 0) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [70283, 33535, 64943, 22292, 25022, 33949, 168885, 28392, 189719, 167, 25140, 127364, 164070,
    29454, 33622, 31244, 90678, 64045, 72647, 90864, 29184, 115140, 180172, 66644, 68780, 65004,
    17128, 38510, 95942, 63850, 203019, 72710, 65064, 50401, 17259, 18199, 27975, 129322, 25919,
    91783, 169970, 220849, 142300, 43975, 102091, 64268, 72435, 29904, 84343, 61328, 117618,
    45349, 51892, 32296, 183165, 192623, 190150, 62032, 53442, 47690, 69755, 165372, 195231,
    256912, 123303, 57662]
private theorem eq27 : m26 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 7, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [31755, 70283, 67959, 33949, 39800, 44153, 25022, 127364, 167, 6980, 22390, 68780, 95942, 28392,
    65159, 108586, 60080, 146839, 188245, 17128, 38510, 78546, 180172, 73120, 91415, 33622, 17259,
    44358, 118296, 25432, 1263, 7854, 84343, 117618, 45349, 97839, 98144, 60306, 98229, 137873,
    29006, 190150, 24816, 236173, 250714]
private theorem eq28 : m26 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 5, -8) (1, 1, 0) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [70283, 25006, 64943, 33535, 25022, 39800, 33949, 168885, 6980, 6934, 167, 25140, 148, 68072,
    44965, 33622, 31244, 64045, 68780, 28882, 50401, 44358, 63850, 189719, 90864, 17865, 17128,
    25166, 31231, 189645, 95942, 72647, 97839, 72710, 66644, 60080, 184707, 59306, 38510, 29144,
    25432, 1263, 203019, 118242, 220849, 223826, 174062, 41110, 28572, 192264, 25376, 156589,
    69041, 115140, 91783, 61297, 120370, 98228, 45349, 97575, 137873, 51892, 32296, 173092,
    169529, 73710, 190150, 134407, 116109, 55216, 244557, 27287, 241779, 123303, 161365]
private theorem eq29 : m26 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [31755, 70283, 67959, 169390, 39800, 44153, 25022, 70667, 28882, 28392, 127364, 167, 6980,
    22390, 168885, 68072, 25140, 6934, 196877, 108584, 66644, 41110, 72710, 7374, 102144, 173727,
    44356, 25432, 44965, 1263, 198723, 172740, 98229, 50416, 29144, 68845, 91415, 97575, 127582,
    137873, 61082, 136870, 120016, 73710, 110393, 13887, 161365]
private theorem eq30 : m26 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [31755, 38, 50278, 23953, 67959, 22390, 22493, 114160, 167127, 31771, 28430, 6874, 127364,
    22569, 44179, 70667, 22644, 168352, 120495, 65830, 442, 44227, 59340, 163988, 78309, 402,
    25166, 168384, 28392, 95799, 17279, 17241, 43429, 95862, 25187, 201680, 107658, 102091,
    184173, 167849, 44649, 72816, 44358, 124957, 197538, 70594, 6980, 136260, 70636, 172740,
    28902, 326, 1317, 16906, 17316, 173972, 197568, 198723, 108586, 51423, 172770, 120700, 98144,
    60224, 44678, 73024, 8422, 29584, 22435, 96196, 68845, 69085, 189797, 65028, 51053, 102144,
    91415, 138006, 24037, 180765, 59983, 184586, 7798, 187382, 192228, 854, 146839, 108802, 7629,
    164260, 17594, 164209, 1263, 8365, 175019, 46406, 45572, 180278, 114524, 194250, 109375,
    182439, 97839, 183223, 25432, 200694, 38601, 38561, 17724, 40459, 1047, 24523, 7193, 149926,
    175272, 7854, 23282, 190039, 24223, 98229, 45342, 35303, 149333, 121016, 34984, 53552, 73219,
    84845, 227435, 240302, 198229, 192408, 77273, 52660, 89983, 52780, 11261, 74259, 215977,
    96787, 197618, 169529, 170662, 39270, 65159, 50534, 60765, 160025, 25615, 2111, 45393, 99468,
    170322, 175584, 164567, 9764, 121355, 127582, 137873, 46719, 45526, 254828, 66413, 115503,
    87793, 134718, 25828, 170737, 154717, 69532, 129979, 137629, 80948, 53650, 129999, 82254,
    164928, 87827, 26641, 138177, 73625, 112505, 210102, 11158, 2378, 35801, 69578, 136651,
    160419, 85007, 41472, 92443, 127646, 109005, 53905, 164810, 3825, 130295, 197996, 225295,
    195558, 101235, 234530, 39118, 54026, 194119, 11468, 125829, 3599, 39238, 122180, 71681,
    61251, 46321, 40807, 24805, 80077, 103006, 100197, 93472, 20861, 226356, 249021, 20883, 75042,
    171399, 171421, 217864, 238457, 253885, 153136, 186227, 143670, 204536, 110855, 123278,
    262685, 139397, 177530, 104161, 161365, 123547, 150704, 68752, 249183, 119640, 253361, 166116,
    94455, 204956, 33044, 178877, 48994, 49012, 101469, 244692, 135526, 171920, 227801, 57128,
    254448, 223259, 6536, 139765, 199791, 233997, 83655, 189472, 189573, 254645, 241814, 83787,
    175494, 239641, 95460, 162693, 220183, 49956, 39647]
private theorem eq31 : m15 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 1, -4) (1, 1, 0) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [169390, 135845, 22672, 136253, 24017, 39800, 97889, 63792, 70693, 68072, 78550, 17259, 7158,
    44541, 129266, 50815, 73074, 50380, 167729, 22615, 7374, 180172, 73120, 138027, 125569,
    115247, 80711, 41126, 30942, 24529, 65332, 84343, 81054, 9123, 112356, 34824, 70386, 115538,
    146640, 44397, 175841, 18174, 172863, 113845, 247728, 193666, 97554, 77076, 200185, 19934,
    86631, 90935, 61605, 134388, 87821, 174691, 119739, 159587, 89921, 170516, 46956, 196954,
    118539, 141950, 53389, 118356, 24816, 187491, 236561, 240162, 104750, 129169, 213889, 136693,
    27811]
private theorem eq32 : m31 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 3, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [70295, 6847, 121, 169390, 135845, 63765, 44116, 136253, 24017, 22672, 39792, 16994, 7017,
    78550, 301, 124845, 154576, 395, 50966, 129266, 119676, 59283, 69071, 7374, 73074, 174620,
    50416, 22807, 45612, 31332, 65332, 73120, 184677, 175033, 46701, 196877, 101943, 43493,
    175841, 24533, 61285, 45067, 248492, 173693, 51190, 114922, 172863, 179801, 8844, 97554,
    200185, 147589, 9402, 89921, 52263, 213056, 118356, 143442, 191007, 215282, 221900, 83669]
private theorem eq33 : m31 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 1, -8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [23972, 121, 169390, 135845, 136253, 24017, 39800, 63792, 28882, 68072, 44541, 50380, 59444,
    7158, 50813, 72710, 31203, 68786, 30942, 507, 7374, 40865, 78801, 119676, 173727, 138025,
    174620, 46701, 50416, 22615, 41126, 44965, 170077, 65340, 125512, 114485, 87821, 108169,
    43921, 167211, 196877, 146640, 44397, 59283, 80711, 193599, 45151, 43493, 175841, 61285,
    248492, 51192, 18174, 64098, 43627, 113845, 19150, 34824, 19934, 90935, 190169, 159587, 89921,
    46956, 154748, 196954, 195580, 213056, 80811, 130141, 110393, 262155, 240162, 15514, 221186,
    240939]
private theorem eq34 : m31 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [70295, 16840, 121, 23972, 169390, 22231, 39810, 6847, 44116, 39792, 68072, 63792, 124845,
    38481, 43921, 301, 59283, 50966, 7374, 50416, 50380, 22807, 45151, 44485, 119676, 174620,
    246364, 164016, 170077, 24533, 61285, 65340, 51192, 184677, 66718, 73526, 46701, 196877,
    146640, 134430, 120795, 175841, 90706, 248492, 172863, 113845, 45710, 19150, 184898, 159587,
    154748, 52263, 174069, 196954, 35509, 53379, 32348, 213056, 130141, 118356, 147133, 48606,
    144234, 15514, 221186]
private theorem eq35 : m31 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [31753, 63765, 67959, 6811, 25017, 70295, 23953, 6847, 22390, 6874, 6907, 28430, 127364, 22485,
    76887, 168384, 31420, 283, 167185, 163988, 65830, 44287, 301, 442, 120328, 31909, 25187,
    44358, 395, 78546, 17241, 124845, 184173, 64142, 63894, 225268, 72746, 124967, 203148, 158461,
    164111, 59542, 69026, 17318, 339, 43429, 112323, 44649, 172740, 25582, 98144, 189731, 89694,
    24497, 8267, 100147, 108769, 69071, 45059, 175033, 73074, 137799, 59759, 34374, 134127,
    128774, 44776, 38601, 173972, 173987, 24523, 51428, 102144, 91800, 164209, 113047, 192230,
    59892, 8370, 175019, 84461, 65960, 854, 119849, 141829, 17978, 8365, 248492, 65028, 194722,
    108846, 114922, 33687, 164162, 43522, 91905, 45612, 86350, 122267, 35267, 162958, 176806,
    61473, 45722, 100837, 164545, 34984, 73345, 29987, 227435, 174456, 92260, 164587, 176659,
    147589, 147614, 45526, 134348, 65159, 213202, 206419, 61421, 172863, 92040, 195381, 99483,
    209320, 46506, 179723, 9218, 232880, 189974, 126947, 223588, 221354, 70877, 170434, 164457,
    53552, 164472, 188816, 81533, 190064, 254828, 162766, 173782, 32224, 180278, 216921, 210102,
    141347, 82341, 69587, 10226, 90985, 175315, 231887, 169529, 39214, 122103, 122180, 71695,
    77428, 91025, 93117, 108081, 138514, 125422, 19030, 149899, 8977, 115503, 87795, 185010,
    78076, 82290, 142316, 28255, 233221, 73965, 44033, 113886, 108118, 2514, 167902, 137926,
    82449, 11596, 54174, 164893, 115767, 32181, 39220, 157385, 85744, 176296, 175987, 71654,
    151770, 53379, 40169, 93433, 192646, 85766, 157402, 100197, 92535, 119949, 82638, 31598,
    151751, 80936, 77261, 46127, 170722, 28969, 10949, 194743, 47384, 10977, 207409, 53687, 80047,
    96313, 10065, 11178, 52263, 142389, 160429, 213054, 41285, 185379, 96720, 197996, 66198,
    130197, 152155, 201912, 198761, 32669, 35581, 243714, 47616, 47641, 86794, 107398, 127987,
    69258, 224501, 233404, 103830, 190956, 171421, 215206, 131399, 48093, 93694, 5262, 36888,
    48134, 233452, 252621, 194195, 99879, 263238, 103914, 143670, 93856, 104017, 252018, 5497,
    123014, 37086, 56379, 153247, 236839, 203107, 165909, 37140, 56461, 191133, 263766, 153333,
    113101, 106196, 248314, 259839, 30490, 56542, 62760, 196230, 123547, 120271, 211665, 196249,
    204869, 139443, 104299, 249183, 139499, 253363, 196264, 225994, 246690, 106214, 14890, 166116,
    28293, 178877, 210880, 257387, 28306, 94471, 249656, 212298, 229248, 199577, 155215, 227801,
    94765, 37639, 191498, 128336, 199645, 263785, 252204, 183987, 263801, 233679, 205081, 233709,
    206936, 206738, 63331, 57402, 184397, 94889, 220470, 100099, 225000, 200533, 113713, 111647,
    27637, 37839, 233752, 97258, 124155, 198700, 257412, 139962, 49463, 243115, 147225, 250678,
    83669, 135623, 189573, 177986, 257633, 205692, 173508, 135650, 140966, 258586, 83787, 215561,
    199868, 206333, 174900, 141035, 155072, 83821, 246921, 223978, 231152, 231618, 182088, 163911,
    16277, 252328, 140157, 205440, 124436, 89367, 16558, 38267, 222043, 203629, 238286, 76712,
    145305, 112244, 237554, 89546, 85620, 63721, 89567, 22122, 135808, 145425, 38453, 196838,
    238304]
private theorem eq36 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -1, -2) (1, 1, 0) c36
  = m36 := by decide +kernel
private noncomputable def c37 : List Nat :=
  [50278, 22210, 95799, 22321, 50319, 31208, 7017, 22686, 163977, 70594, 28392, 16994, 268, 65792,
    158470, 16940, 97629, 22511, 312, 120503, 76905, 141690, 44266, 225597, 127407, 17076, 140278,
    97839, 40989, 91592, 154576, 77923, 28049, 97889, 1072, 59473, 45115, 167849, 28039, 86491,
    51190, 22540, 18898, 50534, 71053, 98131, 81443, 184677, 174421, 38561, 31332, 64126, 42077,
    207238, 81054, 17708, 97508, 164489, 118296, 51001, 91617, 146839, 98229, 60896, 134656,
    176716, 25661, 146692, 19865, 35228, 87493, 45124, 91667, 135912, 174245, 2019, 45342, 173738,
    105926, 156764, 121016, 46576, 42248, 137873, 96172, 26054, 220554, 121434, 113641, 220621,
    20045, 114502, 134558, 68184, 73658, 127696, 130126, 70448, 66606, 138247, 99751, 3599,
    108179, 11754, 2602, 26340, 46358, 126938, 85875, 40539, 25875, 42377, 91415, 71404, 176702,
    46424, 45349, 195476, 61020, 197800, 45572, 51882, 101660, 115515, 19957, 101111, 109597,
    81071, 26641, 87842, 78096, 25871, 70903, 46973, 118513, 96748, 69628, 195558, 145695, 11458,
    39143, 173126, 175888, 92928, 224390, 121042, 108156, 20424, 61251, 155427, 43865, 208834,
    24816, 47690, 203371, 255039, 201034, 75139, 229978, 204527, 217864, 242477, 215282, 204536,
    137586, 5511, 107155, 215784, 141160, 215854, 252082, 254221, 242089, 123356, 5757, 191244,
    111153, 197934, 257367, 123588, 252102, 14577, 227995, 144247, 245670, 67534, 226018, 244504,
    106964, 226805, 104591, 214716, 201270, 132765, 228693, 124068, 154004, 219994, 257246, 63416,
    95145, 133109, 218142, 178025, 166637, 162664, 49861, 236314, 187096, 149114, 184062, 89389,
    208641, 23917, 244019, 231043, 89568, 238709]
private theorem eq37 : m36 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -1, -4) (1, 1, 0) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [39792, 63732, 16816, 22262, 63794, 100716, 63785, 31244, 50365, 91654, 60064, 72669, 963, 1357,
    1368, 17756, 91561, 167729, 17279, 29568, 167790, 184243, 34010, 107658, 7854, 25721, 24135,
    64173, 42588, 33833, 99619, 3418, 59653, 60123, 68458, 127536, 102222, 9735, 213244, 88102,
    92784, 3403, 88317, 4135, 1097, 25586, 73120, 78771, 170172, 212342, 9123, 194051, 247728,
    2157, 41263, 78039, 51577, 26576, 187789, 101678, 198899, 182350, 113503, 62032, 128652,
    10743, 53442, 35725, 4124, 142075, 90748, 246251, 30354, 123249, 108710, 161365, 14519,
    232790, 257192, 57339, 49306, 179673, 87042, 255626, 133287, 220943, 255642, 76504, 76544,
    187186]
private theorem eq38 : m37 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -1, -8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [63732, 22262, 39810, 95839, 80687, 31245, 25177, 17791, 168935, 70667, 168359, 34010, 127343,
    59170, 17279, 167790, 33601, 60064, 151109, 29568, 72669, 28554, 91654, 234077, 17927, 44253,
    120516, 50966, 45194, 17796, 60110, 107188, 25604, 189148, 136749, 64173, 102222, 42588,
    45796, 3418, 59283, 7738, 60335, 7846, 69405, 24135, 115158, 68458, 207353, 127536, 19090,
    169060, 41249, 9202, 225682, 213141, 87862, 102793, 92706, 92784, 168008, 3403, 18712, 102584,
    141113, 4135, 164011, 183223, 1097, 7798, 18043, 60275, 25927, 120871, 91697, 100404, 86161,
    189765, 195329, 70851, 194051, 45710, 174620, 99017, 201878, 80886, 25799, 119739, 100470,
    96329, 154743, 9514, 127931, 42119, 62032, 78381, 62098, 88303, 130153, 142075, 182604,
    191007, 98436, 30354, 169815, 108710, 161365, 178830, 232790, 57339, 255626, 238562, 174231,
    95363, 76540, 76801, 202992]
private theorem eq39 : m37 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -3, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [39792, 16816, 187313, 22569, 39810, 63785, 136253, 50416, 402, 44227, 50365, 31244, 157027,
    70667, 17065, 34010, 1317, 39851, 44253, 326, 167790, 40525, 31506, 91561, 17279, 22807, 963,
    50966, 7629, 184243, 233199, 60123, 99468, 174620, 33833, 107658, 212449, 59283, 18043, 97539,
    101961, 17927, 68140, 64407, 213244, 164601, 68203, 102653, 1097, 7798, 164260, 90706, 7854,
    73120, 24135, 229278, 136741, 9123, 45710, 2157, 35303, 41263, 78039, 51577, 52701, 184286,
    66480, 88102, 182426, 3403, 24750, 12008, 60683, 182350, 127935, 3609, 211310, 128652, 53442,
    39270, 142075, 88309, 4135, 143442, 191007, 246251, 161365, 94455, 21612, 238486, 6536, 49306,
    221900, 133287, 254645, 251713, 156278, 98104, 141180]
private theorem eq40 : m37 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -1, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [39792, 16816, 126870, 187313, 22231, 95839, 39810, 50416, 50365, 44227, 402, 80687, 31245,
    157027, 70667, 39851, 168359, 44253, 25169, 17279, 167790, 31506, 91561, 59170, 326, 29568,
    22807, 120516, 40525, 963, 164260, 34329, 68024, 151109, 7826, 45796, 50966, 86161, 68052,
    174620, 164016, 18043, 60335, 237573, 60110, 207353, 64173, 179801, 45710, 61468, 169060,
    41249, 164601, 87862, 102793, 92706, 18712, 53442, 59283, 28554, 108806, 107670, 1099, 7798,
    1337, 160025, 25721, 189765, 68140, 2885, 2157, 99017, 24668, 80886, 200930, 241804, 154743,
    69578, 52780, 182426, 109344, 3403, 44007, 24750, 12008, 170558, 102584, 127931, 113503,
    39270, 88309, 182604, 143442, 191007, 246251, 99861, 161365, 178830, 243695, 263819, 6276,
    196386, 255620, 199855, 174231, 76508, 98104, 76801]
private theorem eq41 : m37 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -3, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [50278, 22210, 23972, 63792, 39810, 22231, 126870, 97485, 22321, 95839, 80687, 188254, 31208,
    65792, 31245, 225218, 163977, 50416, 7017, 28392, 16940, 70667, 44253, 25169, 29568, 167790,
    127343, 76909, 150450, 50525, 120516, 59170, 44266, 59283, 120503, 68377, 39851, 168935,
    33601, 127407, 234077, 44378, 91592, 17796, 237573, 140278, 189148, 1074, 18043, 100404,
    60335, 18394, 34329, 60064, 154576, 151109, 60110, 8220, 167761, 164011, 28554, 164016, 45109,
    7846, 60224, 18113, 169464, 44754, 97508, 64173, 45710, 59407, 108806, 50966, 71053, 45194,
    120871, 91617, 24135, 65129, 64333, 95935, 210092, 70851, 169060, 176716, 174620, 45796,
    164601, 23420, 213141, 77003, 26372, 31332, 42377, 91654, 91697, 86161, 100378, 174245,
    184677, 60896, 41249, 105926, 34754, 68494, 96172, 98956, 115703, 87862, 102793, 136545,
    100484, 96748, 168008, 208851, 3403, 122060, 18712, 53324, 127931, 92507, 11754, 53463,
    141113, 126938, 200694, 107670, 7798, 45124, 189765, 68048, 46424, 194059, 66740, 99408,
    225682, 51835, 25799, 92396, 86631, 81208, 243798, 97646, 241804, 100426, 69309, 25871,
    176872, 154743, 118513, 109344, 53905, 35522, 9514, 69342, 39143, 122031, 92928, 169029,
    92969, 54525, 244593, 190279, 102584, 169072, 3599, 113503, 213057, 78381, 20426, 69391,
    186023, 182604, 213680, 160922, 137586, 263839, 199392, 212446, 215784, 211631, 114933,
    178830, 144247, 253488, 6276, 227085, 100659, 225180, 196386, 63416, 95145, 199754, 251080,
    133133, 218142, 178025, 166637, 176165, 49861, 253631, 76508, 124489, 91474, 64909, 40396,
    112291, 202992, 238334]
private theorem eq42 : m36 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -3, -4) (1, 1, 0) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [22262, 63732, 95799, 17076, 43930, 312, 22540, 25463, 19831, 176439, 146709, 97889, 1097,
    44713, 207353, 136749, 98229, 185252, 51001, 195476, 164489, 129610, 32135, 246323, 81242,
    52229, 11458, 74041, 130126, 142075, 140767, 225922, 98444, 30354, 252080, 123356, 123588,
    214716, 37756, 148868]
private theorem eq43 : m42 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -5, -8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [22262, 44131, 63732, 72361, 16927, 65786, 17076, 43930, 50930, 25463, 102199, 172789, 19831,
    64027, 46394, 60259, 84352, 212464, 80878, 45508, 146709, 170357, 185252, 97889, 65313, 51001,
    31856, 207353, 229279, 91760, 136749, 66718, 129610, 24668, 246323, 193699, 52229, 67012,
    193269, 74041, 128888, 10711, 216165, 253425, 30354, 252080, 123356, 161377, 131813, 216879,
    188618, 216023, 67739, 187633]
private theorem eq44 : m42 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -7, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [39792, 16816, 95799, 17076, 22540, 963, 68024, 7826, 97629, 22807, 31506, 1099, 167849, 207353,
    84417, 203857, 146839, 98229, 73234, 24668, 17279, 107658, 38561, 1337, 90706, 42077, 31856,
    99017, 137873, 35360, 81242, 41472, 174075, 195558, 130126, 188977, 228936, 143442, 246251,
    153268, 252082, 123356, 188618, 67534, 214716, 37756, 199855, 239114, 198505, 192165]
private theorem eq45 : m42 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -5, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [16816, 44131, 72361, 167119, 16927, 43930, 22540, 50930, 775, 1337, 7826, 64027, 97889, 31506,
    60259, 25721, 31856, 51423, 170102, 84417, 98229, 156764, 73234, 146709, 24668, 185252, 17279,
    38561, 42077, 91760, 203857, 66718, 129610, 45508, 178421, 101026, 147744, 193699, 35360,
    81242, 52229, 11458, 130126, 70448, 253425, 153268, 188618, 111474, 234651, 202704, 67739,
    215499, 198505]
private theorem eq46 : m42 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -7, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [50278, 169390, 39792, 16816, 16840, 22231, 114160, 95799, 44116, 139, 95839, 22335, 22569,
    39810, 28392, 80687, 402, 196877, 44227, 50416, 50365, 44253, 40989, 70667, 16994, 72816,
    76905, 120587, 97629, 59283, 326, 18898, 70594, 40525, 167849, 91561, 7374, 91640, 39851,
    17065, 28049, 97839, 18043, 120503, 164260, 24533, 65340, 182961, 70636, 17076, 38561, 50966,
    42377, 154576, 60224, 187382, 8277, 73024, 229278, 167905, 28757, 113329, 45393, 174620,
    22807, 22540, 108802, 31506, 1099, 90706, 98131, 68140, 2111, 98229, 45710, 45796, 173738,
    149333, 162352, 30227, 17279, 212449, 164016, 963, 7798, 1337, 24135, 189765, 184677, 190041,
    179801, 2157, 99468, 219158, 24668, 51577, 137873, 52550, 183165, 184286, 3081, 107782, 33833,
    182439, 149439, 167396, 182454, 31065, 212422, 102653, 107658, 40539, 25879, 65049, 120700,
    8844, 45342, 99017, 180942, 146692, 8634, 134718, 113221, 243798, 97646, 138177, 246356, 2378,
    69578, 41472, 66959, 66480, 182426, 195558, 61782, 173158, 184335, 121042, 24750, 12008,
    134624, 121584, 99751, 3599, 213056, 39270, 201034, 143442, 191007, 217864, 250200, 246251,
    99861, 186217, 224092, 254337, 144028, 262465, 240651, 161365, 144234, 120286, 217942, 67534,
    94455, 238486, 219994, 21673, 6536, 139765, 239641, 198297, 187096, 173616, 156278, 98104]
private theorem eq47 : m36 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -1, -4) (1, 1, 0) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [50319, 127105, 163977, 268, 16940, 7017, 129266, 141690, 78326, 68845, 22511, 26372, 31332,
    1074, 64126, 146839, 91512, 1317, 175272, 201680, 91592, 51423, 91617, 32441, 138530, 213244,
    28039, 61285, 97539, 25615, 51190, 46424, 78039, 19865, 52701, 102816, 88102, 101235, 145695,
    211310, 108179, 215282, 194557, 255146, 133528, 149114, 192165]
private theorem eq48 : m47 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -1, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [126870, 102060, 163977, 268, 16940, 63792, 31208, 120516, 7017, 68317, 141690, 68377, 26372,
    1074, 45115, 156356, 151109, 141076, 146839, 93002, 31332, 64126, 237573, 60110, 68052,
    169060, 138530, 115777, 28039, 61285, 91592, 91617, 51190, 44754, 64173, 46424, 61468, 2885,
    19865, 87862, 154743, 92706, 234494, 170558, 102584, 35228, 186023, 182604, 199392, 111474,
    196386, 192165]
private theorem eq49 : m47 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -3, -8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 24 m49 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [38, 33535, 197484, 50319, 33946, 63792, 127105, 168352, 38481, 43921, 25166, 81456, 197538,
    69085, 50380, 217131, 91512, 146640, 68845, 170077, 1317, 51423, 60110, 112870, 19150, 102816,
    167211, 1074, 64126, 201680, 25615, 51192, 119566, 35801, 88102, 101235, 211310, 141145,
    48606, 256951, 194557, 255146, 111484]
private theorem eq50 : m47 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [126870, 33535, 6818, 33946, 167119, 16940, 63792, 127105, 120516, 7017, 25166, 68377, 68845,
    29223, 141076, 51423, 93002, 167211, 17311, 91512, 146640, 352, 26372, 1074, 237573, 60110,
    97883, 170558, 201680, 91592, 169060, 92706, 88102, 101235, 234494, 102584, 115777, 211310,
    19564, 35228, 217839, 182604, 199392, 177610, 111484, 196386, 133963, 222599]
private theorem eq51 : m47 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [50278, 169390, 23972, 39792, 16816, 22231, 167119, 126870, 63792, 102060, 95839, 95799, 97485,
    39810, 22335, 80687, 28392, 16927, 16940, 97629, 50416, 7017, 70667, 65792, 7330, 44253,
    59283, 91576, 120579, 59170, 44266, 76909, 68317, 237573, 39851, 22540, 120503, 963, 167849,
    91592, 156356, 167790, 120516, 68377, 29568, 38561, 1074, 31506, 18043, 164260, 51423, 17279,
    97839, 26372, 164016, 90706, 151109, 60224, 64173, 45710, 108806, 107670, 1099, 7826, 84417,
    162307, 10871, 28757, 70851, 98229, 45393, 45796, 8584, 24668, 70775, 170558, 22807, 164011,
    59407, 50966, 71053, 42377, 7798, 24533, 1337, 60110, 189765, 125018, 184677, 207238, 68052,
    218674, 66718, 190041, 179801, 174620, 138530, 42248, 73234, 34754, 164489, 164601, 96172,
    52550, 52229, 174069, 18712, 12008, 190279, 130126, 115777, 24477, 11754, 53442, 91617, 24135,
    46424, 169060, 2157, 66740, 99017, 73526, 188687, 24645, 129610, 45508, 137873, 87770, 243798,
    241804, 87862, 35360, 81242, 176872, 154743, 109344, 182439, 162352, 127878, 54525, 31065,
    24750, 65534, 234494, 102584, 121584, 147838, 99751, 169072, 127965, 35228, 81294, 39270,
    68675, 69391, 182604, 143452, 213680, 199392, 153276, 5757, 171754, 177610, 178830, 151397,
    67534, 94455, 111474, 200843, 6276, 139743, 196386, 219994, 76508, 98104, 198505, 192165,
    187279, 255913]
private theorem eq52 : m36 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -3, -4) (1, 1, 0) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [6818, 22569, 225218, 16840, 31208, 70594, 182961, 149333, 65340, 167905, 196877, 127343, 33601,
    203857, 41249, 107658, 28554, 68008, 120403, 53722, 195558, 43865, 186023, 186047, 137586,
    144028, 211631, 123356]
private theorem eq53 : m52 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -5, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [27925, 6818, 22210, 72361, 225218, 188254, 127105, 140278, 31208, 775, 189148, 17311, 7165,
    64027, 127343, 33601, 28554, 7106, 124895, 170102, 120403, 41249, 100426, 115703, 213180,
    121556, 103001, 47239, 253425, 218142, 178025, 146427]
private theorem eq54 : m52 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -7, -8) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [6818, 114160, 33946, 16840, 44116, 22569, 68845, 167905, 149333, 127105, 196877, 1007, 65340,
    102399, 773, 91748, 107211, 10680, 24077, 28554, 81456, 8277, 120403, 219158, 114559, 195558,
    67087]
private theorem eq55 : m52 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [27925, 6818, 72361, 33946, 16840, 225218, 44116, 22569, 127343, 127105, 65340, 149333, 196877,
    1007, 91838, 107211, 64027, 24077, 28554, 68845, 81456, 170102, 120403, 102399, 100426,
    121556, 47239, 253425, 116887]
private theorem eq56 : m52 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,1,-2) (1,1,0) R05.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done3 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-1,-4) (1,1,0) R05.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-3,-4) (1,1,0) R05.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done6 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-1,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-3,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-1,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-3,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done5 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-1,-4) (1,1,0) R05.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-5,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-7,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-5,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-7,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done10 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-3,-4) (1,1,0) R05.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-1,-2) (1,1,0) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,7,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,5,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,7,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,5,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,3,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,3,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,1,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,3,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,1,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,1,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,7,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,5,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,7,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,5,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,3,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,3,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,1,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,3,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,1,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,1,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,1,-2) (1,1,0) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-1,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-3,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-1,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-3,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-1,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-5,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-7,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-5,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-7,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-3,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-1,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-3,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-1,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-3,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-1,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-5,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-7,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-5,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-7,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-3,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-1,-2) (1,1,0) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 23 dirs17 dirs23 (2,5,5) (0,0,-1) (1,1,0) R05.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done36

theorem complete : Certified 17 23 dirs17 dirs23 (2,5,5) (0,0,-1) (1,1,0) R05.union 0 :=
  done0

end Sun273568.Quad.Geo2.R05.NegZ

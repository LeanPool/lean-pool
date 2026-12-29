/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R09Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R09.NegX
/-- Packed bitset 0 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask0 : Nat := sunMask% [
  "184f0f0f0f0f193ff5g13/a2f2f080f049d1f5588cf8ccdefcc4c2f07g18/3bff376e6fffd80f14fa2f260",
  "84ffe2fdf841fff466f4f4f502ffcffffff0b0fcfa8efcc000f4fa23f66aabfefa88fcf8acfcf0f0ffffff",
  "fff22afffbbffff222ffff0fff4f22f76080f663f1ff5362f26bf3fff322ff6ffffffa33f26222f26fffff",
  "faaafeeeeefeeffffff2a7f273faffeffffff262f663bff372f2fb6f66f762aaf26b33f37afbfae9f0f068",
  "f4f0f9f2f26ffffff8f1f068f2f068f0f269f1f578f8f8e9f8f8e8fcf8fff0ff6ffffff9f1fffffff3faf2",
  "ff69fff17af2f26af2fafaf3f86facfff3f4fff326ff7ffffff99cfff006ffdffffff814ffda8cffd88dff",
  "d1fdff70f6ff5ffffff104ff533fff7236ff7905ff5266fffffffff6f5ff5911f170f0f0f54fff7ffffff0",
  "11f0f002f46f04f06800f4f888f9eaa8f9e080ff71f1ff7fffffff00f0633ff3f3f3ff7900fff22af26f44",
  "f462f3f86754f662f0fff30ff35ffffff232f26646f64204fa4a00f64a88facabafac281f27g18/bbffbf3",
  "33fb7b0ff3caabfae200f6eff1fb5g120/766f672f3f3f732f27ffffffef2f272f2f37222ff7a22f67ffff",
  "ffeeefef6e6f673g11/222f2733ff37666ff7f66f77222f2f22af27ff3fa7540f064f8ffff4ffa6ffffff4",
  "54f5454af4c5c0f44c40f45cc8f8dcd8fac6e2f2f4f4ff4ffffff662f2f77ff37ffffffd50f15672f264f0",
  "f0eff9f9c1c0f068f0f0g13/010f0f002f04100f05800f44ffffff888f8c2a2f670f0ff6ffffff001f4f3b",
  "ff3fffffff98ff14f22f2fffffffff9fa4544fdf1f1fff14ffbfffffffa32fff803f9f080f9fc44fdf98cf",
  "9f8aaf9f880f9f3f0fffffffff000f9fb3ffbf23afbf920f9f222fbf004f9f2f3fbffddfdfdfdfdf99bfbd",
  "fffffff99f9d9fbf9dfddfddd99ffdd99f9d999f9ddddfdfbf9ffdffffff999f9fffffffbbffbfdfffddg1",
  "2/bf9f9d544fc64f4fcffd6fe4ffffff6f6fe6446fe4444fc4c44ff4cecfccffffff4c5fdf6f6ff6ffffff",
  "555fd577fff777efffd64fdc666fe7444fc66f5fc511ff074fff0f1aff24ffffff01fff400ff84ffffff80",
  "ff4c88fffc88ffff08ff0f0ffff4ffffff11ff15f3ff7762ffb6f0ff94ffffff00ff0f2fff84915f770f2f",
  "4f322f64ffffff811f44ffffff1f1ff5904f44999fdd888fcc8f0f4f0ffff4ffffff444f44bbffff666ff6",
  "900f54ffffff000f466f1fcf199f171f9f1f38af27ffffff098f8648af0f0f8f06888f46ca8f8e888f8e88",
  "ef070ffff6ffffff199f173bff372aafbe998f162aaf37098f062f9ff6141ff61f0g15/654ff44c2ff4040",
  "ff4840fff8c8ffc8c9ffc0dfff74f4ff4ffffff040ffff7fff7f63ffe941ff42e2ff6151ff72f1ff6f7ff5",
  "7cfff4f76fff5ffffff47ff4547fff54fff45ffffffceffcddfffdd4effd74ffff5ffffff47ff45ffffff6",
  "6fff7d7ff5566ff6746ffc7efffcd111f171f0f0f13ff35ffffff090f0c003f24888f8cc00f448a8ffc888",
  "fec080f070f0ff4ffffff444f4433fff7226fb6989f9c222f360f0f06g12/8f8f0f18af26ffffff098f260",
  "8ef04088f04ffffff888f8ccccfcc4ccf473feffeffffff088f063bff3f6affb6baaff6fffffff88f066fd",
  "ff4555f575fdf5f55ff7fffffff777f7755ff5d755fd5ffffffdfdfdfdddffd5d5f775f5fffffffff555f5",
  "5ffffff777fffd55fd5777f77575f577ffff7f08f8f6fcfcf7fafaeffffff218ff4a8af86208f84a0cfc4a",
  "88f8ceccfcc2aafaf3f8ff4ffffff20af943bffbf2fafb6f0cf9433bfb73f9f972fbf86f00f3eff1f3ff03",
  "f3cfffffff10ffef02ffcf00f3ef00f7dfaafbefffffff88f3fff2ffcfffffff00f3cf3ff3ff22fbef0ff3",
  "cf66ffff2ff3eff9fbc744f464f4f4f557f75ffffff454f44446f44f44f44c44f64cccfccfccfcf4c4f476",
  "f6ffeffffff6ccf4c77ff77666fffffffff666f66cccfceffffff110f068faf0f102f66ffffffa10f24a8a",
  "f8cffffff800f54ffffff88ff8c08ff170ffffcffffff040f8433ff77ffffff924f14eabfaef0ff062f1f8",
  "c112f060f0f0f332f26ffffff030f0ffffffff12f04852f44fffffff98f8c190fa73f2ff6ffffff01ff0f3",
  "fff372fafb6d38f1c232f27ffffff2f1f841f0f36af0f0f1f2f24ffffff0f0f040f2f040f2f04af2f668f9",
  "ffcffffff2f2f270f0ffcffffff8f9fac3fff373f2fb69f0f142f2f268f8f8e6f7fe632ffa62f2f2ffe6f6",
  "6ffffff676f66226f2ea22f3fe66f66aaafaeaabfaeaa2f372f2ff6ffffff227f36bbffbf337fbfb22f3f7",
  "77f7ffaffaf2f3fa632ff672f2f6f3a2f66ffffff332f662a2f666e6ff6af2ff6eeefeefaefee2f2f672f3",
  "ff6ffffff62aff633ff77ffffffb22ff62b2f66262f662f7fe6"]

/-- Packed bitset 1 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask1 : Nat := sunMask% [
  "180f0f0f0f0f193ff5g13/a2f2f080f04991f55888f8ccccfcc080f07g18/3bff376e6fff980f14fa2f260",
  "80ff62f1f841fff464f4f4f102ff4ffffff010f4f88afcc000f4fa22f66aaafef888fcf888fcf0f0ffffff",
  "fff222fffbbffff222ffff0fff4f22f76000f463f1ff5322f263f3fff322ff6ffffff232f26222f26fffff",
  "faaafeeeeefeeffffff2a2f272f2ff6ffffff222f2633ff372f2fb6f66f76222f26333f37afbfae9f0f068",
  "f0f0f9f2f26ffffff8f0f068f2f068f0f069f1f578f8f8e8f8f8e8f8f8fff0ff6ffffff9f1fffffff3faf2",
  "ff69fff17af2f26af2f2faf1f86f8cfff0f4fff326ff7ffffff89cfff006ff5ffffff804ff588cffd88cff",
  "d1f5ff70f4ff5ffffff004ff533fff7226ff7904ff5226fffffffff2f5ff5111f170f0f0f54fff7ffffff0",
  "10f0f002f06f00f06800f4f888f9e888f9e080ff71f1ff7fffffff00f0633ff373f3fb7900fff222f26f44",
  "f462f1f86744f662f0fff30ff25ffffff232f26646f64200f24a00f64a88faca88fac280f27g18/bbffbf3",
  "33fb7b0ff34aaafae200f26ff1fb5g120/766f672f2f2f322f27ffffff2f2f272f2f27222ff7a22f67ffff",
  "ffeeefef6e6f672ffff7ffffff222f2733ff37666ff7f66f77222f2f222f27ff3fa7540f064f0ffff4ff24",
  "ffffff450f04442f04440f04c40f45cc8f8dcc8f8c6e2f2f4f0ff4ffffff662f2f77ff37ffffffd40f1566",
  "2f264f0f06ef9f9c100f060f0f0g13/010f0f002f04000f05800f44ffffff888f8c2a2f270f0ff4ffffff0",
  "00f0f33ff37ffffff90ff14f22f2fffffffff1f84544fdf1f1fff10ffbfffffff232fbf002f9f000f9fc44",
  "fdf888f9f888f9f080f9f0f0fffffffff000f9f33ffbf222fbf900f9f222fbf000f9f2f3fbfdddfdfdfdfd",
  "f99bfbdfffffff99f9d9fbf9dfddfdd999fdd999f9d999f9ddddfdf9f9ffdffffff999f9fffffffbbbfbfd",
  "dffddg12/bf9f9d544fc64f4fcff46fe4ffffff676fe6446fc4444fc4c44ff4cccfccffffff4c4fd76f6ff",
  "6ffffff555fd577fff7666fffd44fd4666fe7444fc66f5fc510ff070fff0f10ff24ffffff01fff400ff04f",
  "fffff80ff4488fffc88ffff08ff0f0ffff4ffffff11ff15f3ff3722ffb6f0ff14ffffff00ff0f2fff84111",
  "f570f0f4f102f64ffffff010f44ffffff1f1ff5800f44999fdd888fcc0f0f4f0ffff4ffffff444f44bbfff",
  "f666ff6900f54ffffff000f462f1fcf199f171f9f1f18af27ffffff098f0608af0f0f8f06888f46888f8e8",
  "88f8e088f070ffff6ffffff199f173bff372aafb6988f162aaf37088f062f9ff6140ff60f0g15/454ff404",
  "2ff4040ff4840fff8c8ffc8c8ffc0cfff74f4ff4ffffff040fff77fff7f62ff6940ff4262ff6151ff72f1f",
  "f4f7ff574fff4f56fff5ffffff47ff4546fff54fff45ffffffceffcddfffdd4eff574ffff5ffffff46ff45",
  "ffffff66fff7d7ff5566ff6746ff47efffcd111f170f0f0f11ff35ffffff010f04002f04888f8c800f4488",
  "8ffc888f8c080f070f0ff4ffffff444f4433fff7222fb6988f9c222f360f0f06g12/0f8f0f18af24ffffff",
  "098f0408af04088f04ffffff888f8ccccfcc4ccf472faff6ffffff088f043bff372affb6baaff6fffffff8",
  "8f066fdff4555f575f5f5f557f7fffffff777f7755ff55555f55ffffffdfdfdddddfdd5d5f575f5fffffff",
  "ff555f55ffffff777ff7d55f55777f77555f577f7ff7f08f8f6fcfcf3fafa6ffffff218ff420af84208f84",
  "a08fc4a88f8ceccfcc2aafaf2f8ff4ffffff208f9433ffbf2fafb6b08f9433bfb73f9f972f9f84f00f3eff",
  "1f3ff02f3cfffffff10ffcf02ffcf00f3cf00f7dfaafbefffffff80f3fff0ffcfffffff00f3cf3ff3ff22f",
  "bef0ff3cf66f7ff2ff3eff9fbc544f464f4f4f557f75ffffff454f44446f44f44f44c44f44cccfccfccfcf",
  "4c4f476f6ff6ffffff444f4477ff77666fffffffff666f66cccfceffffff100f060f0f0f102f24ffffff01",
  "0f0488af8cffffff800f54ffffff88ff8c08ff170ffff4ffffff000f0433ff37ffffff900f14aaafaef0ff",
  "062f1f84110f060f0f0f332f26ffffff010f0ffffffff10f04810f44fffffff98f8c090f072f2ff6ffffff",
  "01ff0f3fff372f2fb6910f14232f27ffffff2f1f841f0f060f0f0f1f2f24ffffff0f0f040f2f040f0f04af",
  "2f668f8ffcffffff2f2f270f0ff4ffffff8f8f8c3fff372f2fb69f0f142f2f268f8f8e6f7fe632ff262f2f",
  "2ff66f66ffffff676f66222f26222f2fe66f66aaafaeaaafae2a2f372f2ff6ffffff222f36bbffbf333fbf",
  "b22f3f777f7ffaffaf2f3fa632ff672f2f6f322f66ffffff232f66222f66666ff6af2ff6eeefeefaafee2f",
  "2f672f2ff6ffffff222f7633ff77ffffffb22f76222f66222f662f3fe6"]

/-- Packed bitset 2 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask2 : Nat := sunMask% [
  "g14/7g23/7f37fffff7g40/bg30/7g43/bfffffbg47/bg27/7ffffffff7g46/bg27/7g16/7g18/7g10/7g2",
  "3/37g53/7ffffbfffffbg11/bffbg12/7g28/97ffdf9dg28/d5g17/dfffff7g11/dff7g37/dfff7f9ff7ff",
  "bg29/dff7fffff3ffffff7f9g20/b7g245/7g28/7ffffffffb7f77g32/7f77fbff3g17/3fffff7fff7fb7f",
  "7fff7fffffff7g17/7fffffddffdff7ffdfddffdg25/77ffff7fff7fffffffddfffff7g20/7g31/77f77g7",
  "7/7g88/bfffffbg23/bg152/7fffffffffdffffffffdg28/57ff5f7fffff7ffffffdfffff7ffff57fffff7",
  "ff7f3fff7g10/7g26/3g17/bg17/7ff7ff3ff77f3ffb7g13/bffbg12/7g10/7g30/dfffffdg28/77g194/5",
  "fffff5fffffdg38/7ff7fffffdg17/5ff7g83/dg193/9fffdg11/dg29/7fbfffffbffbg14/dg11/7fff7g2",
  "5/7ff7ff55ff5ffffffffdg28/7df7fffffffff7g26/7g37/7fff5f3dff5fbdg28/7fff7fbffbfffffffff",
  "dfffffffbg12/7g43/bg17/bg18/7ffdf3fffff37fbg14/bff3fffffbg38/dfffdfddffdg31/ddffdg25/d",
  "g167/b7ffff5g17/bg26/3ffffffffbffbfff7f3fffffffff5fbg122/bfff7g31/37ffff77ff7g31/7fff7",
  "fffffff37g11/7g11/7ff7fbg39/7g43/bff77g22/7ffffff7"]

/-- Packed bitset 3 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask3 : Nat := sunMask% [
  "g14/7g25/3g47/bg74/bg137/bg44/7g29/7g266/9fffffbg38/3ffffffff9g20/bg285/7g40/bff3g17/3",
  "fffffffff7fbg14/7g30/7g40/7g11/ddfffff7g52/77f7g167/bfffffbg23/bg242/bg14/7g26/3g17/bg",
  "23/3ff7ffbffbg41/7g261/7fffff5g53/dg17/5g328/bfffffbffbg14/dg167/7fffff3fffffbg233/ddg",
  "35/dg28/dg230/bfffff7fffffffff5fbg159/7g65/7g100/bg34/"]

/-- Packed bitset 4 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask4 : Nat := sunMask% [
  "g14/7g25/bg47/bg74/bg90/7g46/bg27/7g46/7g78/7g10/bg11/bg15/7g29/7fffffdg29/5g82/9fffff",
  "bg32/7fffff7ffffff7g22/b7g373/7g30/7ffffddffdg26/7ffff7fff7g238/bfffffbg23/bg171/dg34/",
  "7fffff7g17/77g145/7g36/dg28/77g200/5fffffdg38/7ff7g110/dg209/dg31/bfffffbg17/dg129/7g4",
  "9/bdg232/ddg35/dg28/dg248/bg122/bg35/bfffff7fff7g43/3g27/7g88/77g29/7"]

/-- Packed bitset 5 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask5 : Nat := sunMask% [
  "fbffbf7fff3f7b3g23/3fffffff7ffbg12/3f3g19/7bff3fffffffff3f3ffb3f7f7f7fff7fffbfdg11/513",
  "g11/9fffffffffdf1f7ff3ff7fffbfffffffffdbdfffff9g22/bbg10/33f7f5f1g13/bfffffff7b7g11/7f",
  "3g32/b7g15/7f7f7f7bff3fffffffff7f7f7bff7fff7fbfffffbfffffffdfdfffdfff7fffffffff7f7ffff",
  "fffdf5fffffff7fdfdfffdfffffdfdg25/7fffffffdfff7fff7f7fff7g58/9g29/9fffffbfffffbffffdg2",
  "9/5fff3fd5g10/7fff3g14/1ff7fd9ffffffffbfddg17/3ff3f73ff3g13/73g10/7fffbfffffff7fdg15/7",
  "f7f7fffffffff5fbffffffff9dfffffffbg44/bfffffddfffff7fbg127/7fbf3f73ff3fffffffff3f3ffff",
  "fffff3fffffff7g13/7f7g15/7f7f7f73ff3fffffffff7f7f733f7f77bfbfff3fbffdffbffffffff7ffbff",
  "fffffff5f7fffffffff9ffff5ff7fff9fffffffbfffff3fffdg10/73f7ff7ff3fffffffff7f7ff7ff7ffff",
  "fbfff9fbfddffffdfdfbg13/7f5f3fffffffdf7f3ff9g10/dfffbf7b7f7fffdfffffffff71ff7f7fff3fff",
  "ffffdg19/dfbg122/dffffdfffffdfffbfffffffffbg16/9fffffbbfffdfffbfdfffffffbg10/9ffbfffff",
  "fffbffbg21/bfbffdffff5fdffffd7fffffffff7f7g16/5ffffdg11/5d5g21/77g10/df7fff77ffffd55ff",
  "f7f7fffdbffff5fff7f5bff7g26/3ff7ffbffffdfffff5bff7g13/77ff7ff3ff7ffbg16/dg132/9ffbfff9",
  "fbff9bfbg11/bfffffffffdfbff9fffffb9fffffffbff9ffbg20/bffbffbbg10/bg12/bfffddffff5f9g15",
  "/7f5fffffffffdf1ffff5ffffdf9fffdfffffddffffffdfffffffff751ffff7g12/7fff7fffffdf9fff7f1",
  "g129/5fbfff5g11/7f3fffffffffdg11/dfbfffffffffdfbfffffbg15/7g11/dfffff7f7fff5f3g17/9f3f",
  "5fbf3fffffffff9f3fffffffdfff3fffffffdf9fffdfffff5fdg15/7f9f3f7fff3fffffffffbg11/9fbf7f",
  "dfffddffff5fff7f5fff7fffffff7f7f7fffffffff7fffffffffdfffffdfffff5f7f7g13/7d7f7g13/dfff",
  "ff7f7f7f5fffff7ffffff9ffff7fffff7fbg23/9ffff1fffff99g10/bbfffff9fffffffff73bg21/77ffff",
  "7f9fffffbg11/df7fff3f3g21/9f3fffff7g21/bg11/1fffffff3g11/3g15/dg11/dfff557f7g26/dff7fd",
  "ddg10/d5f7g14/ddfff77ff7g13/77ff7fdddg10/bffffffbf3f557f7fffffffff1f3g14/1ff7g11/bg20/",
  "dbfbf73ff7fffffffff7f3ffbbffff5ffbf7f5fffdfffff5fdf3f7f7f3fffffff7f5f3g11/3fffff7g11/b",
  "fff5g15/7fff3g11/bfdfffbf7fff7fffffffff5g127/bg19/7fff7fffffffff3f3fffff7fffbfffffffbf",
  "ff3f3fffbg11/7fbfffffbfffffffff3f3f7f7f7fffffbfff7g13/7ffbff7fffffff7fff7g49/73fffffbg",
  "16/7bff7f77g10/"]

/-- Packed bitset 6 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask6 : Nat := sunMask% [
  "g14/7g49/bg23/bg11/7g32/77g28/3ff7g57/7f7fffdg23/7g46/bg18/7f7fffffbfffffffff7f7fffff7",
  "fff7fbg23/7g29/7g122/dg98/bg14/9ff7ffbg32/3fffff3g29/bg287/7g33/7f7ff3ff3g15/7f7ff7fff",
  "fff7fbg14/7g12/5g58/7ff3fffffffff7f7fffff7fffffbg296/bg29/bffbffffffffbffbg146/bg14/7g",
  "26/3fffffbg11/bg23/3ff7ffbg294/5g11/7g41/7g17/7g17/5g269/dfbg11/3g39/df3fffff7g21/dfbg",
  "45/7g67/7g56/1fffff9g29/3g120/7fffffff3g11/3g62/dg35/ddg28/dg146/7fffffffffdfbg11/3g59",
  "/bfffff7fffffffff5g161/7g59/7fffff7g11/7g82/bg40/"]

/-- Packed bitset 7 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask7 : Nat := sunMask% [
  "g132/d5g26/7ff7ff7g13/dfdg40/7ffff7fdg21/7g89/7g29/dfff7g11/7g17/7fffffffdg45/7g151/d5",
  "g10/7fff7g19/ddg10/ddg17/7ffff77ff7g13/77g10/7g29/7fff7g20/ddg58/ddg135/7fff7f77ff7g43",
  "/7g21/7g20/7ffff77g11/dg11/7g12/dg16/5ffffffdg34/7g17/7g16/ddg24/dg16/dg10/dg186/dffff",
  "dfffffdg30/dg10/dfffffdg18/dg160/dfffff5fff7f5fff7g26/7g10/dg30/7ff7g152/dg11/dg29/dff",
  "ffffdg69/dfffff5fdg15/7fdg16/7ffffffdfffdfffffdg18/7dg21/7fffffffdfff7g131/dfffffdg35/",
  "dg11/dg71/dfff7fffffffffdf7g11/7fffffffdfdfffdfffff5g19/df7g27/dg10/dg10/5fff7fffffff7",
  "fff7g25/dg47/7g11/7g48/dfffffddg59/dg49/7g47/7g11/7g27/dfff57g29/dff7fdddg10/ddf7g14/d",
  "dg21/77fffffdg20/7g15/dg16/5g35/dffff77ff7g20/5g10/dfffff5fdf7f7fff7fffffff7fff7g11/7f",
  "ffff7g15/dg19/7g19/7g161/7fff7g35/7g35/7f7g137/"]

/-- Packed bitset 8 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask8 : Nat := sunMask% [
  "fbg12/7g31/7ffbg12/bfbg20/bffbfffffffff3f3g33/7g11/9g11/7f7ffbffffffbg11/dg29/bg10/b3f",
  "ffff9g23/7g46/bg18/7g17/7g11/7fbg23/7g29/7g122/dg29/dg68/bg20/9g11/dg20/3fffff3g14/bg1",
  "4/bg374/7g29/5g41/7ff3g11/7g11/bg123/dg166/bfffffbg32/bg51/7g46/ddg22/7g12/7ffff7fffff",
  "55fffff7ffffbg14/7g26/3ff7ffbg29/7ff7ff3ff7g297/dg11/7g11/dg29/3g17/7g11/bfffff1g259/7",
  "fffffffff9fbg11/3fffffffffdg11/dg17/9f3g15/bg11/9fbg23/7g104/bg41/dfffff99g28/bbg29/9f",
  "ffffbg17/7f7g23/3fffff7g33/3fffffff7g11/3g62/dfffffddg10/ddg16/ddg28/dg146/7fffffffffd",
  "fbg11/3fffff7g47/bfffffbg15/5g161/7f3fffff7fffbg11/bfbg23/bfffffffff3f3fff7g118/bg16/"]

/-- Packed bitset 9 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask9 : Nat := sunMask% [
  "g10/7g53/7g35/7g57/df7fffff7g21/dg37/7fffdg37/7g53/7g23/7g29/7g11/7fffffffdfdfffffff7g",
  "41/7g11/7g167/7g14/5ff7g35/7ff7ff7g14/7g266/7ff7ff7g11/7g17/7g35/7ff7ff7g14/7ff7ff7g23",
  "/7g12/dg11/dffff5g24/dg10/7fffff7g17/7g262/dg276/7g41/7g192/dg87/dg19/dfffffffffdfdfff",
  "f7g24/dg10/7dg165/dg29/dg93/7fffff7g11/7g11/7g39/df7fffff7g21/dg15/dfff7g17/7g50/dff7g",
  "23/7g51/dffff5fffffdg18/dg10/7g23/7g26/7g29/7g39/dfffffff7g11/7g32/5g29/dff7ffdg14/7g1",
  "4/dfffff7ff7g14/7ff7ffdg53/7ff7g32/dfffff7ff7g20/5g16/dfff7fffff7fffffffffdg79/7g373/"]

/-- Packed bitset 10 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask10 : Nat := sunMask% [
  "g14/7g23/bf3fff3f7g15/bg25/bfffffffff7f7g62/bbfffffbg11/dg17/bg11/bffffdfffffbbfffffbf",
  "ffff9g17/7g28/bbg16/bg18/3g11/bfffff7f7ffbbffff33fbfffbg19/7g29/7g71/bg14/77g29/7ffffd",
  "dg11/dg22/7g17/77g11/5ffffbg41/9ff7ffbg11/dg20/3fffff3ffffffffdfffffbg14/bg374/7g30/1f",
  "fffddg34/7g11/d1g118/dg18/dg85/bfffffbfffffbg17/bg51/bffffbbg29/bfbffffffffbffbg39/7g2",
  "2/77g11/dg10/ddg22/7g12/5ffff7fffff55fffff7g136/7ff7g26/5fffffddg31/7ffbg30/9g161/3fff",
  "ff5fffff9g29/3g11/bfffff1fffff3fffff9fffff1g106/7g174/bfbffffffffddg10/ddg17/9fbffffff",
  "ffbffbfffbg10/99fbg44/7g119/bbfffffdffff99g29/bg11/bffff9dffffbbfffff9fffffbg16/77f7g2",
  "6/3ff7ffbbg10/bbg17/3fbff3ff7ffffffffbff3ffffffffbffbfffbg46/ddffffddg10/ddg17/dg28/dg",
  "146/7g21/7f3fffff7g53/bfff7g11/5fbg159/3f3fffff7fffbg11/bg19/bfffffbfffffffff3f3fff7g1",
  "1/3fbffbg14/7g80/bfffffbfffff7g10/"]

/-- Packed bitset 11 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask11 : Nat := sunMask% [
  "g14/7g25/7fffbg43/bg74/bbg59/bfffffbg23/7g46/bg18/7g55/7g101/bg14/77g29/7g136/dg20/bg3",
  "5/bg374/7g30/3ffffddg34/7g11/ddg223/bfffffbfffffbg195/dg10/ddg22/7g12/dg10/5g146/7g65/",
  "7g195/7fffff5fffff9g41/bfffffdg311/dg11/dg17/9fbg11/bg62/7g131/b9g29/bg17/dfffffbg178/",
  "ddg16/dg18/dg28/dg146/7g21/7g79/bg171/bg11/bg166/7g10/"]

/-- Packed bitset 12 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask12 : Nat := sunMask% [
  "g14/7g29/3g17/bg25/bfffffffff7g64/bbfffffbg11/dg29/bg10/bbfffffbg23/7g46/bg18/7g28/37f",
  "bg23/7g29/7g158/7g83/bg11/dg20/bfffffbg14/bg14/bg374/7g71/7g11/dg119/dg110/bfffffbg182",
  "/77g11/dg10/ddg22/7g12/7ffff7fffff55g142/7ff7g26/7g38/7ffbg192/7fffff7fffffdg47/7g11/b",
  "g299/dg11/dg17/9fbg11/bfffbg11/dg46/7g131/99g29/bg16/bg185/dfffffddg10/dg18/dg28/dg146",
  "/7g23/7fffff7g71/bg257/7g92/7g10/"]

/-- Packed bitset 13 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask13 : Nat := sunMask% [
  "g14/7g29/3g43/bg74/bbg17/dg17/bg23/bfffffbg23/7g28/bbg16/bg18/3g23/bg31/7g117/7g70/7g9",
  "5/dg20/bg35/bg578/dg299/7g12/dg11/dg22/7g12/dg10/5dg142/7ff7g65/7g195/7fffff7fffffdg41",
  "/bfffffbfffffbg305/dg11/dg19/bg11/bfffbg11/dg46/7g119/bg11/99g29/bg11/bffff9dg11/9g172",
  "/dg17/dg18/dg28/dg146/7g23/7g77/bg350/7g10/"]

/-- Packed bitset 14 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask14 : Nat := sunMask% [
  "g14/7g23/bf3fffbg43/bg11/7g62/bbfffffbg53/bfffffbg23/7g46/bg18/7g55/7g152/dg113/9ff7ff",
  "bg11/dg20/3fffff3g29/bg374/7g30/7fffffdg34/7g11/d5g229/bfffffbg195/dg10/ddg22/7g12/5g1",
  "0/57g145/7g65/7g195/7fffff5fffff9g29/3g17/7g301/bffffffffddg11/dg17/9fbffffffffbffbg14",
  "/dg174/dffffb9g29/bg202/ddg16/dg18/dg28/dg146/7g23/3g59/bg17/bg159/3g23/bg35/7fffff7g1",
  "6/bg107/7g10/"]

/-- Packed bitset 15 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask15 : Nat := sunMask% [
  "f8ff8ff88fcffbafaffd9f9ffffffff9af8fffefaff8af8ff8cfaffc8f9fffaf8fffffffffaf8ff88f8ffa",
  "bfaffccffff9bf9ffa8fffff8ffffcffdg14/333fbf11f5ffffffff0b04cf2626bf2226bff1179fffffff0",
  "08fbfffffff22ffaf00148faaaefff88d8fffffff20ff8f500f8f00448fafeaaf222faf323aaf33fbbg13/",
  "262abf22aaaf666eef72baaf223abfffffff22faaf223baf222abfeeefeff77ffff22faf722fafa26aefff",
  "cd8ff4048ff626affdfd9fffffffff048ffffffff614fff4048fff159ff424bffffffff6f48g14/d9d9ff7",
  "f5dff42f8ff60f8ff666af8fe89f10249ff222bff7f3ffffffff8baa9ff6ffbf02a09f44f4df4f249f0020",
  "bfffffff13f1df8fb89f2326bf8ca99fb3f1ff682f9f502f9f10609f9ffbbfafffafbbfaffddfbbfffffff",
  "8bfaafaffabf8bfaaf89faafc9faafcdg10/8bfaafa9ffafabfabf89fbbfdfffffa9ffaff9ffaf89faef8f",
  "f8cf0ff4ff3ff3ff1ff99fffffff0ff08f3ff3bf0ff08f1ff08f5ff08f2ff2bfffffff1ff1ff0ff08fffff",
  "ff8ff98fffffffafffafdfff8f1ff18fffffff988e8fbaaaaf99f99ffffffffa8acfaeafbf8a888f99fd9f",
  "d8888fccccffffffff8affcf8898afaababf888b8f9b9ddff8ff8fd88f8ff8ff8f8fc88f4444cf3333bf1f",
  "f19fffffff4e45eff622bfffffff00008f40808f1008bfffffff02f88f00108g13/9351df202f8f504f8f0",
  "1408f8ff88f3226bf3f2aaf11f19fffffff0a14ff2622bf42ff8f0000ff4010cf3f3fbfffffff22f0afaeb",
  "aaf2362bff8c98f9311df322fef504f8f02f08f8fca9f888f9fbaaaff99f9bfffffff8a989faeaaff8a8fb",
  "f88fc9fd88c9f8888bg13/aababffaaeffffffff9b9ddffffffff88fdf88c89f8fca8f00849f762fff91fb",
  "9fffffff4ec5cfffffff06fc8f4c44cf7333bf0000g14/00108f2ff2ff98898fb731df212f8f7f2faf226f",
  "af8fcc8fd99d9ffbbbbfbffbbfffffff8b888fffffff8af88f888a8fc888ff8888ffffffff9ff99f88988f",
  "aaaaff88898fffffffa8af8fd89f8f88f8ffcfecdf5d75dff766ff55f5dfffffff5e64df6666ff5777df4c",
  "64df45e4df5464ffffffff5ff5dfffffff6666ffcceddff775df646fdf546fdf44e4df8fcc8f00068f3226",
  "ef31ff9g13/2e2fbf13159f00048fffffff0005bfffffff22f7af00149f22a6bf888dcfb315dff3ff9ffff",
  "fff00448f9fcf9f01859f3322ff31f19fffffff8b809fffffff47cfdf03009f43009g13/03f0df2332bfab",
  "aabfcdcddfb3f3ff2fff9f732fbf01409f9fc9ff8806af3333bf19f1ffffffff4e44ef3773bf0200ef0010",
  "ef4446ef8a8fbfffffff02ffag13/88fbaf9311ff313fbfffffffaf40af8fc8af0007af3622af55f5fffff",
  "ffffa40af2622ff0610afc000af4000ff9f88bfffffff02f4af0110af232fbf9d9fbfb737ff286faf520fa",
  "f8040ff8ff88f0c448f3eeaaf1df39fffffff0e428f2e62bfffffff8cf88f4c5fff4f45ffffffffcef48fa",
  "efaafffffffaeebaf9f51ff3d7fff5d4faf9dd99g123/d9bff91fbfff77fffdf1bg15/33bffb11bfffffff",
  "fd55fff911bffffffffbfffff931bffbbbfff99fbffb15fff9bfbff91fbffb53bfcfc8ff01049f7766g14/",
  "8b889f2732bf23009f01009f5f909f0110bfffffff03f09f0f129f2322bfa989dff31fff656fdfd98f9fff",
  "ffffbff9bf100c8ff2aeaf11f99fffffff0afa8f272abfc64dcf00088f42088f0208bfffffff46fccf0f18",
  "afffffff8a899f9319df712f9f511f9f326aafffffff11959f33f3bf11f1ffffffff1f959f3fffbf13939f",
  "33b3bf51919f9999bfffffff57f5df31999f33b3bfdddddf9791df31ff9f719f9f11d19fffffff51179f32",
  "f2af91f5ffffffff0a88ffffffff02009f40818f7115ff0000bfffffff22f48f8cd98fffffff88c98fd755",
  "df3f3f9f528f8f00408fbffbbf11159f7777ff1ff19fffffff1f519f3f33bf3f3bbf11119f51119f1119bf",
  "ffffff57f5df5f55df7777ffdfddffb313df313f9f5f1fbfdddfdfffc98ff0f58ffa23ag15/058ffe23bff",
  "2018ff1119ff1159ff001g11/18ff011fff2f3bff8898ff311dff02ffff00f8ff263af9fdfff041fff363f",
  "ff9dg10/4e5fff277fff061fff043fff561fff041fffffffff9effff041fffaebfff8c9fff971fff243fff",
  "dcbfff047ffffff88ff1159fff22fff1f19ffffffffa008ff62bbfff44cff02a8ff202fff1f1bg10/8aff1",
  "19fff322bff88d8ffffffff42ffff20f8ff662af8fc98fa3a6ef3322ag13/0b008f272fbfffffff15028f4",
  "9088f4544ffffffff83f0af03308g13/9711df212f8f511f8ffffff"]

/-- Packed bitset 16 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask16 : Nat := sunMask% [
  "f8ff8ff88fcffbafaff99f9ffffffff8af8ffaefaff8af8ff88f8ffc8f9fff8f8fffffffffaf8ff88f8ffa",
  "afaffccffff9bf9ffa8ffffd8ffffcffdg14/333fbf11f5ffffffff0a048f2626bf2226bff1159fffffff0",
  "00fbfffffff02ff8f00148faaaefff88d8fffffff20ff8f500f8f00448fafeaaf222faf322aaf33fbbg13/",
  "262abf222aaf666eef622aaf222abfffffff22faaf223baf222abfeeefeff77ffff22faf722faf226aafff",
  "cd8ff4048ff626affdfd9ffffffffe048ffffffff604fff4048fff159ff404bffffffff6f48g14/d9d9ff7",
  "f5dff42f8ff40f8ff666af8fe89f00249ff222bff3f3ffffffff8aa89ff6ffbf02209f44f4df4f209f0020",
  "bfffffff13f19f8fb89f2222bf88a99f93f1ff202f9f502f9f00609f9ffbbf8fffafbbfaff99fbbfffffff",
  "8bfaafaffabf8bfaaf89faafc9faafcdg10/8bfaaf89ffafabfabf89fbbfdfffffa9ffafd9ffaf89faaf8f",
  "f88f0ff4ff3ff3ff1ff19fffffff0ff08f3ff3bf0ff08f0ff08f4ff08f2ff2bfffffff1ff1ff0ff08fffff",
  "ff8ff98fffffff2fffafdfff8f0ff18fffffff888c8fbaaaaf99f99ffffffffa888faeafbf8a888f99f99f",
  "c8888fccccffffffff8aff8f88988faababf88898f9b99dff8ff8fd88f8ff8ff8f8fc88f4444cf3333bf1f",
  "f19fffffff4e45cff622bfffffff00008f40008f0000bfffffff02f08f00108g13/9311df202f8f500f8f0",
  "0408f8ff88f2226bf3f22af11f19fffffff0a00ff2622bf02ff8f0000ff40008f3f3fbfffffff02f08faab",
  "aaf2222bff8898f9311df222faf500f8f00f08f8fc89f888f9fbaaabf99f99fffffff8a889faeaabf8a8f9",
  "f88f89fc8889f8888bg13/aababffaaaffffffff9b99dffffffff88f9f88c89f8fc88f00049f322fff11f1",
  "9fffffff4e45cfffffff02f08f4444cf7333bf0000bg13/00108f2ff2bf88898f9311df202f8f7f2faf226",
  "faf8fc88f999d9ffbbbbfbffbbfffffff8a888fffffff8af88f88888fc888ff8888bfffffff9bf99f88988",
  "faaaaff88898fffffffa8af8fd89f8f88f8ffcfecdf5575df7666ff55f5dfffffff4e64df6666ff5775df4",
  "464df4464df4464ffffffff57f5dfffffff6666ffcceddfd775df646fdf546fdf4464df8fcc8f00048f322",
  "6af11ff9g13/262fbf13159f00048fffffff0005bfffffff22f7af00149f2226bf888d8f9315dff1ff9fff",
  "ffff00448f8fcf9f01059f3322ff11f19fffffff0b009fffffff474fdf01009f41009g13/03f09f2332bfa",
  "baabfcdcddfb3f3ff2fff9f732fbf01409f8fc9bf0004af3333bf11f1ffffffff4e44ef3733bf0200af000",
  "0af4444ef888fbfffffff02ffag13/88f9af9311ff313fbfffffff0f40af8fc8af0005af3222af55f5ffff",
  "fffffa00af2622ff0200af0000af4000ff8f88bfffffff02f0af0010af222fbf999fbfb333ff202faf500f",
  "af0040ff8ff88f0c448f3e62af1df19fffffff0e408f2e62bfffffff8cf88f4c4fff4f45ffffffff0ef08f",
  "aefaafffffffaeebaf9f51ff3d7fff5c4f8f9dd99g123/d9bff91fbfff77fff9f1bg15/33bffb11bffffff",
  "ffd55fff911bffffffffbfffff911bffbbbfff99fbffb11fff9bfbff91fbff951bf8fc8ff01049f7766g14",
  "/8b889f2722bf03009f01009f4f009f0110bfffffff03f09f0f109f2322bf89899ff31fff656fdfd98f9ff",
  "fffff9ff99f000c8ff22aaf11f99fffffff0af88f262abf464dcf00088f40088f0008bfffffff46fccf0f1",
  "88fffffff88899f9319df202f9f511f9f226aafffffff11959f33b3bf11f1ffffffff1f919f37bfbf13919",
  "f33b3bf51919f9999bfffffff57f5df11919f33b3bfdddddf9391df31ff9f519f9f11d19fffffff11159f3",
  "2f2af11f1ffffffff0a00ffffffff02009f00018f5111ff0000bfffffff02f08f88998fffffff88898fd75",
  "5df3f3f9f500f8f00408fbffbbf11159f7777ff1ff19fffffff1f119f3f33bf3f33bf11119f51119f1111b",
  "fffffff57f5df5555df7777ffdfddff9311df313f9f5f1f9fdddfdfffc98ff0f58ff223ag15/018ff623bf",
  "f2018ff1119ff1119ff001bg10/18ff011fff2f3bff8898ff311dff02ffff00f8ff263af8fdfff041fff36",
  "3fff9dg10/4e5fff263fff061fff041fff441fff041fffffffff8effff041fffaebfff8c9fff971fff243f",
  "ffdc9fff045ffffff88ff1159fff22fff1f19ffffffffa008ff623bfff44cff0008ff000fff1f1bg10/08f",
  "f111fff222bff8898ffffffff02ffff00f8ff262af8fc98f2326af3322ag13/0b008f272fbfffffff01008",
  "f41008f4544ffffffff03f08f01108g13/9311df212f8f511f8ffffff"]

/-- Packed bitset 17 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask17 : Nat := sunMask% [
  "ffffbg39/bfbg15/bg25/bfffffffffbg11/bg23/77g22/7g11/33g10/b9fbg14/31f9ffffffffbg10/b3f",
  "f9ff3ffffdb5f9ffffbbffffffff77g27/33bbbff7g10/bfbfbg14/3fbbffffbbg14/3ffff73ffbffbffff",
  "ffddbffffffff777g28/15fff7g12/bdg28/bg16/7ffffff7fbfffffdffffffff77g67/dfffffffdfffdg1",
  "9/5f7fdg49/9bg10/dg18/bg22/bbfffffbffffdffbg365/d9fffffffff7g23/bfbfffffbg15/bfbg21/77",
  "bfffffffff9g13/bfffffffffdbbg31/bfbfffbfffbfbg11/bg35/9f9fdg13/dfd9bg163/dbf9bf9g11/df",
  "fdg15/bf9ffffffffbbfbg12/dg16/dfffffffff77g21/777fff577fff5g35/7f7fffdfffffffffdf7fffd",
  "f57g132/df9fffffff7f77g26/5fdfff5bg30/77ffffffbfdffddfffffff7fffff7fffbf7bg128/bg32/7f",
  "ffff7ffbff7g14/bg38/bfffff3ffbffbffffffffdg250/7g22/77ffff55g15/b9dbg16/1g10/bffffbbg1",
  "0/bffbg19/7f77g20/7f7fffffffff13g10/9bbdbg15/bb9f3f73bffbf9dfffbfffffffdfdfffbg43/bfff",
  "bfffdfff9b9fffffffffdg19/dfffffffffdbffff9b9ffffbffbfdbffbffbffbg13/77f7g20/7fffff1f93",
  "bf33bfffffffffbbffbg14/3db9f3fffbfffffdfbf9fdf3fff9ff7ffffdbdb9g14/7f7g26/5755ff57dfff",
  "ffffffdffdg16/ddffffffffdffdffffffff7fffdf5g133/d99fffffffff77g22/37bfff93g16/9dg16/59",
  "g10/b9dfff9fdff7bg11/7bg246/bg10/7g20/7g11/3g31/b7bg19/3fbfbf7g10/"]

/-- Packed bitset 18 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask18 : Nat := sunMask% [
  "g170/bg12/dg16/bg22/bbfffffbffffffdg45/bg17/bg18/3g23/bffff73g329/bg22/bbg13/bg518/bff",
  "fffbg17/bg35/bg19/d9g165/bfbffbg30/bfbffffffffbffbg62/7g47/7g23/7g212/7g195/7fffff7g59",
  "/bfffffbg312/dg18/9g15/bg58/7g56/dg62/bg11/bbdg29/dg10/bg17/bg211/dg11/dg148/dg36/7g22",
  "/dg17/dg387/7g10/"]

/-- Packed bitset 19 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask19 : Nat := sunMask% [
  "g170/37g11/dg17/5g21/bbfffff3fffffb5g45/bg17/bg18/3g23/bffff73fffffbfffffffdg41/dg190/",
  "7g51/bbg29/bg22/bbfffffbfffffffbg365/dg83/7g74/bg17/bg56/9g167/9g35/dg41/dg44/7g35/7g2",
  "3/77g174/dffffbg30/7g208/7g59/7g288/7g58/bg60/7g54/dg70/dg35/dg16/bdg10/bfffffbg48/dff",
  "ff3g29/3dg17/dg16/bdg47/ddff77g30/ddg11/dg14/7g133/ddg35/7ffffdg17/dg17/5dg11/9ffffdg3",
  "09/7g32/7g26/7g10/"]

/-- Packed bitset 20 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask20 : Nat := sunMask% [
  "g170/bbg11/9g16/b9fdg19/bbfffffbffffffdfdg43/bfbg15/bfffbg14/3ffbg20/bffff73ffbg51/bg4",
  "7/bg23/7fbg117/7g82/bg22/bbfffffbg373/dg36/bfffffbg17/bg22/7bg23/bg49/bfffffbg11/bg35/",
  "bfffdg15/ddg167/dbfbg32/dffffffffbg67/7fffffffff7g35/7f7g13/dfffffff7g180/bg30/7g13/dg",
  "17/bg173/bff7g14/bg38/bfffffbg312/bg29/bffffbg60/7fffffffff7bg12/bg17/bfff7ffffffbfdg1",
  "06/dg16/bg11/bg175/dg34/ddg11/dg148/dddg35/bfffbg17/9g17/ddg10/bfffffdfdfffbg303/3g31/",
  "bg23/bfff7g10/"]

/-- Packed bitset 21 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask21 : Nat := sunMask% [
  "ffffbg41/bg15/bg25/bfffffffffbg71/bg12/dg16/bg11/bg10/bbfffffbffffffdffffffbfffffffff7",
  "g28/bffbg14/bg18/3g23/bffff73g25/7g29/7g17/dg146/dg77/9bg10/dg18/bg22/bbg13/bg524/bg17",
  "/bg56/9g167/bffbg14/dg17/9ffffffffbffbg29/dfffffffff7g23/7ffff5g41/7fffffdg11/7fffff57",
  "g132/dfffffffff7ff7g26/5fffffdg44/dg183/7g71/bg265/7g47/dg17/1g15/bg11/bg22/7ff7g77/dg",
  "74/9bdg29/dg17/dg10/bg23/7f7g29/7fffbg29/3dbg16/dg17/dg45/dfffffdfdfffffffffdffdg16/dd",
  "ffffffffdffdg14/dg133/d9g11/7g23/7fffff3g16/ddg16/dg12/dg281/7g86/7fffff7g10/"]

/-- Packed bitset 22 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask22 : Nat := sunMask% [
  "g142/7g11/6fff66efffffffffb7g11/efbg11/aff67ffffeeefffaefaffffffff2ffeff3fffff3f6affff",
  "eg33/6feffaffaffffffff73fbff2fffbfffffff2fffaff2g23/2ffefffffbfabffeg50/efffffff7g57/7",
  "f7g23/bffffffffabfafff6ffffffeeffffffff7fffff3f7g12/7fffffffff76efffffffffbfbff6a6fff7",
  "3ffff3g36/bfag15/bg29/bfffffffbg15/bfffffbfffffffaeg22/bbg10/6g24/efffffbg17/bg23/efff",
  "ffbffff3ag19/bffbbffffffffbfffffeg10/bbfffffafaafefefffffffffafffeffaffbffefabfffefaff",
  "ffffffaffeffbffbg25/3fffbfffffff6efffff66fffffffff22g22/2fffaff67g16/bffff227fef7bffff",
  "73ffbg19/7ff7ffffffff2af7fffeffffefffbf7fffff6af3ff3fffbfffffff2ff3bffeffbffff3bffeffb",
  "fffffff3afffffbffbg25/bfffbfffffffaefefffefeffafffbffffffffefeffafffbg14/affbffeg28/ab",
  "feg124/eg15/bffbbg19/affaafffffffefffffbg14/bbfffffbfffeeg14/efefefffffbfffffffffeeg17",
  "/7fffffffffef6fff66g16/7f6g27/6f6ffeeg11/7fffff7ffffe7f6g20/3fffbg14/eg10/2ag14/bfffff",
  "ff6fffaff6fffff6ffbg14/3g10/33ffbg22/7ffffffffbbf3g14/b37ffff3fbbg13/bffbfff37fbg14/bf",
  "bffbfffffffffbg25/7ff3ffffffff7ff7fff777fffffbff737ffff7f7ffffffbg26/bg25/7g20/7g14/6f",
  "ff6efffbffeaff6ffff77f7ffbfefbfffffff3fffbff7fffff7efbfffffbfffffff3effeff7fffff7f6g81",
  "/eg11/effeg183/7g23/7g24/bfffffffffbfffffbfffffbfffffbf3g40/76ffafeabfabfffffff2ffbf7f",
  "bfffffffbffabfff7fbffffffffbfbffffffffe77fffffffbg62/bfbbfbfffbg26/bfbbffbfffffbfffffb",
  "ffbfbbfbbg34/7g12/bff3fffff3f7bg16/7fff3ffbg16/bfffbffffffffbff3f7bg19/bff7g11/bg14/77",
  "g10/3f7fbfffffff3ff7bfffffbg11/bfffffff7f7fff77ffbfbffbbg19/3fffbfffffffbfffffff77ffff",
  "ffff337fff73f7ffbfffbg20/77g15/337fff7fffbfffffffffeg34/ef7fffffbbg15/6g12/3bffb7ffffe",
  "f3bfffebaffbffffff6ffffbfffffbf7g32/6eg10/afffff267ffffeffff3f7fffffffffbffffff67ffffe",
  "fffffeg10/777fffffffff2g155/3g17/3f7fff7fffbf7f7fffffffffbff7bg25/3fffff7fffbffffff"]

/-- Packed bitset 23 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask23 : Nat := sunMask% [
  "g158/eg11/b7g25/effe7g10/effeg20/bffbg38/efeffbffeffffffff7fffff3g11/7ffffff2g35/bg53/",
  "eg65/7g66/7g106/bg67/bg140/bfffbg35/ag13/bfffefffffbfffffbfffffeg43/bfffbg25/72g22/3ff",
  "fbff6g17/bg16/73ffbg47/bg35/bfffffbg53/bg14/effffbfffbffffffffeffffbg18/effbg31/bg143/",
  "bfffbg19/bffaag13/bg15/bfffffbg40/eg34/7g48/7g80/3ag22/7fffbff6ffffffffbg25/3bffbg22/7",
  "g36/bg20/b7fbg14/bg184/bfffafffffff7fffffbg11/3fffbg11/bg110/eg11/effeg207/7g34/bg60/7",
  "6ffbfffbfbbg10/bf7fffffffffbfffbfffffbffffffffbfbg84/bfbg30/bfbfffbg16/bffbbg50/3fffff",
  "fffbg20/3ffbg32/3ffbg143/bg15/77ffffffff3f7fff7fffffbg96/effffffffbg46/beg67/bfffff3g1",
  "1/bg11/bg41/3g173/3f7fff7fffbg13/bfffbg42/"]

/-- Packed bitset 24 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask24 : Nat := sunMask% [
  "g139/bff5g15/effbffffffffb3g11/9fffffffffbfffeff61fbffffffffedfefffffffbaffeff27fffbb5",
  "dbg38/efebfbebeffffffff7abfff3f3fffffffff7ffffff2bfbg20/abfff727fbfbb7fffffffeg17/bg20",
  "/efefffeffffffffbg58/eag63/7g47/7fffff7g52/bg29/bg23/bfffffbffeffffeeg139/bfff9g17/bff",
  "f9fag11/afffdfffffffffbfffcfffbfbfffffbfff9fcfffdg13/afffffag19/bfff9g17/bfffffffbabg2",
  "1/bfff9ffedfdg19/babfdffedffffbff9ffffcdg17/bg16/6bfffffbg41/bg11/dg11/9fffffffffdeg14",
  "/bffdbg19/beffbfbefffffeffffbfbg16/effbg13/bg12/edfdfbfdcg126/cg13/bfffbg22/cafbfbffff",
  "fbfffbg15/9fffdfffffffffbfbfeg11/cfffdf9g10/cg17/dg16/7fffffffff7g13/7fffffffff7g13/77",
  "fffffdg14/7ffffffffeg20/bfffdg14/eg10/bag22/bffffffaffdffffffffeffffbffffffbffdfffffff",
  "bbffcg22/7dg21/dffffbffffff3fbg20/b7fbfffffffffdfdg15/7fbg130/dg17/dg15/effffbfffaff7f",
  "fff7fffffbg11/3fffbg11/bfbfffffbfffffbeffff77ffffbffdg93/effeg17/eg165/7g23/3g29/bffff",
  "bbffffbbg53/77bfffffffbbffffffbfffbf3fffffffffbfff9fffbfbfffffbffbfddg11/dfffff9g25/bf",
  "ffbg20/edfeffffffffaffafbg15/efffdfffffffffbabffffb9g10/bffbfbfffag43/bf9fff33bffffbbf",
  "bfbf9fffffffff7fffdff3ff9fffffbfffdddfbf9fdfbfffdffbdfdf3bfd9g278/effbffe9g11/bfffff9g",
  "13/8fff9g12/dcfff9fdffebfffffffafffffffffdg39/bf9fff373ffffebfffbf3fffffffffbffffff71f",
  "ffffffffbe9fffbf9fffbfbfffffffff7f7g171/3f3fff7fffbg13/bfffbfff3g23/bfff7f7fbffffff"]

/-- Packed bitset 25 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask25 : Nat := sunMask% [
  "g139/bg30/bbg11/9g17/9g21/bbfffffbffffffdg43/bfbfbg15/bfbg16/3ffbg20/bffff73ffbg29/bg9",
  "5/bg117/7g82/bg23/bfffffbg373/dg18/bg17/bfffffbg41/bg23/bfffffffffdg15/bffdg20/bfffffb",
  "g11/bfbg33/bg17/bfddg126/dg13/bfffbg22/dbfbg41/bg15/dg34/dg16/7fffffffff7g37/7ffffffdg",
  "14/7g175/dg35/7g13/dg17/bg173/bff7g59/7g288/7g119/77bfffffffbbg10/bfbg17/bfbfffffbffbf",
  "ddg17/bg25/bg25/dg35/dg16/b9g10/bffbfffffbg43/bf9fff33bfffffffffbf9g16/3ff9fffffbfffff",
  "dfbf9fdfbfffdfffffffbfffbg281/bfff9g17/9g17/9g12/ddfffdfdfffbg303/3g31/bg27/7g10/"]

/-- Packed bitset 26 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask26 : Nat := sunMask% [
  "g158/eg11/b7g11/dg13/effe5g10/edfeffffffffaffeffffffffbg41/efeffbffeffffffff7bffff3g11",
  "/7ffffff2g23/ag11/bg53/eg132/7g160/bg13/eeg139/bfffbg23/ag11/ag13/bfffffffffbfffffbfff",
  "ffeg23/ag23/9g26/ag22/bfff9ffedfdg19/baffdffffffffbff9ffffdg42/bg41/bg11/dg37/bffdbg19",
  "/bfffbfbefffffeffffbg18/effbg31/bffeg140/bfffbg22/cag13/bg15/bg29/eg16/cg17/dg16/7g47/",
  "77fffffdg23/eg20/bfffdg25/bag22/bffffffeffdffffffffeg11/bffdfffffffbbffdg22/7dg21/dg11",
  "/7fbg20/b7fbfffffffffdfdg148/dg17/dg20/bfffafffffff7fffffbg11/3fffbg11/bg13/bg108/effe",
  "g207/7g34/bg60/77ffffffffbbg10/bf7fffffffffbfffbfffffbffffffffbfddg11/dg57/dg10/bffbfb",
  "g19/dg10/bfffffbdg15/bfffbg43/bfdfff33fffffbffbg13/7fffdff3ff9fffffffffdddfffffdfbfffd",
  "fffffff3fffbg278/effffffdg31/9fffdg12/dcfffdfdg61/bfffff3g23/bg41/7g173/3f7fff7fffbg13",
  "/bfffbg42/"]

/-- Packed bitset 27 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask27 : Nat := sunMask% [
  "g142/dg27/bg12/9g16/e9g10/effeffffffffaffeffag50/bfbebefffffffffbbg22/2ffbg20/abffffaf",
  "fbg11/eg177/7g136/bg23/bfffffbg373/ddg17/bg17/bfffffbg41/bg11/dg11/bfffffffffdeg17/dg2",
  "0/beffffbefffffeffffbfbg16/eg29/effffbffeg126/cg17/bg22/cafbg11/bg45/cfffffbg28/dg16/7",
  "g47/77fffffdg48/dg25/beg32/dffffffffeg14/dfffffffbfffdg45/dg34/b7fbg11/dg17/bg130/dg17",
  "/dg24/ag41/bg122/eg210/7g221/dfeffffffffaffag21/dg10/efffffb9g10/bffbfffffag43/bfffff3",
  "3fffffbffffbg18/3ff9g11/dfffffdfbfffdffbffff3fffbg278/effbffe9g11/bfffffbg17/9g12/dcff",
  "fdfdffebg63/bg65/7g173/3f7fff7fffbg60/"]

/-- Packed bitset 28 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask28 : Nat := sunMask% [
  "g139/bg18/eg12/7g11/9g16/61fbffffffffeg10/baffeff3fffffbg46/bfbeg14/3f3g16/2bg22/affff",
  "fbffbffbg26/bg95/bg63/7g106/bg29/bg23/bfffffbffeg265/bfff9g17/bfffffffbag29/edfdg19/ba",
  "bfdffffffffbff9ffffdg18/bg17/bfffffbg41/bg11/dg11/bg25/bffdbg19/bfffbfbeg10/bg18/effbg",
  "34/cg140/bfffbg22/cag13/bg45/cfffffbg10/cg17/dg16/7fffffffff7g13/7g23/77fffffdg44/bfff",
  "dg14/eg10/beg29/affdffffffffeg23/bffdg22/7dg21/dffffbg30/7g13/dg17/bg130/dg17/dg15/eff",
  "ffffffaff7g53/efffff7fffffffdg93/eg186/7g23/3g29/bffffbbg59/77bfffffffbbg10/bf3g19/bff",
  "ffffffbfddg11/dfffffbg25/bg25/dfeg13/bg19/dg10/efffffb9g10/bffbfffffag43/bf9fff33g29/3",
  "ff9fffffbffffddfffffdfbfffdfffffff7bfd9g278/effbfff9g17/9g17/dg12/dcfff9fdfffbg303/3g5",
  "5/bg14/"]

/-- Packed bitset 29 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask29 : Nat := sunMask% [
  "ffffefffbfffffbg28/cffeg15/bg13/eg14/cffffffbffffebg10/eg17/b37g22/7feffaf76fff77fffff",
  "ffff8adfffffffffbag17/adfffffffffa2fffff3g10/afeaff337fff367ag21/7feffafeaff66fffffaff",
  "ff2a7affffffff2affff227bffbf7bfffefffff7fffff2fffff3ffffeaebffffcffff646fff666g28/57ff",
  "fefffffff7fffe66g11/7g16/dffff7f7fff6eg10/66effcfefff326ffff2f2g21/7ffffffe6ff46g11/b7",
  "3g14/8ffaff3f7ffffeeffff7f7ff6a6fffdbffffdaeaffffffffbfffffbg35/8bg10/dg11/effeffabfff",
  "ffffbff8bfbffffffffabfffffbffffcbfaffffffff2ff6g29/bffffffff1ffffffff3ff2ff2ffffffff3f",
  "f7ff2ff2g20/afffffdfffff7ffbg128/7fd7ff3bf3g21/7f2ffffffff22fffffef6ff1aceffffffffaafa",
  "ffc6f6g15/3f3ff22efff5bffff43eaffcffaffffffff3f7ag26/4fffff035ffffafaff3f7fffffffff2ff",
  "2ffaeffffbf73fffedfffffd7ff3f7ffff3ffff42faff8g11/befag23/bff8g12/efeffaeg16/aefag32/c",
  "efaffcfdfff66cfff766g27/cfffffcedfffffffff4g18/67fff7fffffdecfffffffff676fff7ffffff66f",
  "ff9fdfffffdffffffbg26/9ffbffbg13/dbffffffffbffbff9fdbffbffbg20/dfffffdffbffcffeff7ff7f",
  "ff7f6g21/7f6ff5ff7ff6ffffffff6ff5ef6g11/7ffffffff7ff7ffdefffff7f7ff7fffff57ffff46feff9",
  "fffff6646ffb666g22/6fff1f57ff065fffffffff8e47ffffffff6ef7ff1656ff3ff7ffcecffff7f7g14/4",
  "64eff9fffff73ffff3377g26/5fffff137ffffbf7g14/3bf7fff77fffbfffffdffffff3f7ff3fffff77fff",
  "f577g125/dfff7acg28/7efff5fdeffd6dffffafeffdfceffffffff7bffff57dfff7fffffdfdffff7fffff",
  "eeffff3fffff2cfff9fffffee4ffffeeg23/6g21/cf4fffffffffeeffffbeg10/aeefffffdfffbf7fffdg1",
  "38/b7fffff77g22/73ffff73g11/7fffff3g15/bf3fffffbfffffffffbg11/bfffffbffffcfceffffffff7",
  "766g21/776g17/6ff7f57ffffffff7ff6ff4f57ffffffffefcfffffdfff776fffdg24/aeg27/cfcfff8aff",
  "fffaffff8acfffffffffefffff8fdfffffffffcecffffbdffffbffffdbfffffaeg10/3d7fff3f3g28/d7ff",
  "f3fffffbg19/7fff3dbfffff3ffffdfffffd3fffbg11/3dfffffffff7777ff37f3g26/5f73ff57g10/1f73",
  "ffffffff3ff7ffdffbg20/7f7fff5fffff577bffbffffff377ff77f7g26/3ffbff1f5ffffbfbg14/7ff7ff",
  "dfdffffff7fffffffff7f3ffbbffff5fffffdfffffffcbfff7f7fffe63g22/63ffff43g15/e43g11/3ffff",
  "53g10/cbffffdbffff6g10/66g243/bfffffabe6ffb7e6g22/efffffffff7ffffffbfeg14/abfeff2bf7g1",
  "5/7f7ff33efff73fffffffff"]

/-- Packed bitset 30 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask30 : Nat := sunMask% [
  "g62/bg35/bfffffbg29/7g23/7ffffbffffff7g41/bg10/b3fffff3g13/bfffffffff7g31/bfff7g10/bg1",
  "8/3fbg15/7fffffbfffff3fffffbg17/7f7g29/7g17/7g134/dg89/9bg10/dg18/bfffffffbg14/bbg13/b",
  "g362/dffbffffffff7g29/5fffff5g38/3g32/dg41/bg17/bg56/bg14/7g66/7ffff7g17/77ffff7ffffff",
  "7g49/bg35/bg38/dg12/7g23/7ffff5fffff7g35/7fffffdffffff7ffff7fffff57g10/bg41/1fffffdg11",
  "/9g17/9fffff3fffffdg29/dg11/7ff7g26/5fffff1bg34/bg23/7g168/7g11/7g29/7g17/7g11/bfffff3",
  "g259/7g65/3g15/bg11/bg10/dg14/7g47/7g98/dfffff9bg10/9bg16/9g30/bfffffbg17/7f7g29/7fff3",
  "g29/3g52/77f7g26/5ff7ff57g10/dff7g14/dg23/7fffffdg134/bg11/7g23/7fffff3g35/bg11/bg21/7",
  "g259/7g32/7g32/7g20/3fffff7g10/"]

/-- Packed bitset 31 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask31 : Nat := sunMask% [
  "g158/7g11/77fffffffffefdg28/bdfffffffffe2fffff3g12/eg39/bfeafffffffffaffff2f7g16/27g22",
  "/2g10/ebffffffdg41/dffffefffffff7g34/dg22/7g41/7g24/7g106/bg29/bfffffffbg15/bfffffbfff",
  "ffffbg279/7g41/6g17/bffffaaffff7fffff63fffffffeg53/ag29/3g74/ag12/efeffag53/effag164/b",
  "ffbg41/bg35/eg33/7g10/effffffff6g29/7g21/7fffff7g52/66g10/eg18/eg10/eg23/77g53/b7g29/7",
  "g196/7g11/6fffffbg47/efffff3fffff3g83/eg198/7g58/bg11/bg48/7eg17/6ffff7g40/7g60/cg10/a",
  "ffffafcg17/dfffffffffefeffffbdffffbfffffbfffffbg48/dffff3fffffbg23/3dg11/dfffffdg16/3d",
  "g51/77g12/7g39/7fffff7g133/cg35/67ffffcbg16/4g17/5g11/ebffffdfffffeg293/efffffffff7g32",
  "/7g20/7fefff7g10/"]

/-- Packed bitset 32 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask32 : Nat := sunMask% [
  "efff664fff64ff5f7fffcf644f4f74ffffff4f5ff4ffff7d4f6f6cefff646fff77cf4f64ffffffff6f7f4f",
  "4f64cf4f6cff4f64cfcf66ffdffd7f6fefffffff4f4f74cf4ffeff4f64ffffffff6f664f5f64efff644f6f",
  "65efff66cfffedcf4fe45f5f75ff4f6f4f4f644f4f6fffffffcf4f667f5ff5ffffff6c4f666c4ff4ffffff",
  "f44f646c4f64e66f66ffffffefff6c646f6fffffffe4ffe5e44f64fffffff44f6f6c5f64644f64f44f64e4",
  "cf66755ff7f6ffefcceffecccfef77ff7ff44f664c5f67666f66545f66e4ff66446f6664fff6f4ff67ffff",
  "ff557f77f44ff6f44f66644f66f44f66c44f6675fff7ffffffccffffddfffdccffeefcffeeccffecfeffef",
  "ffffffecffecceffececffeccffffdefffecfffffffeffeeccffecdcffecfcffeccdffeg11/eff44f76g13",
  "/ccfee4c4f66666f66445f6ff4ff66446f7664ff6f44ff67fddfff555f77f44f6f445f664f4f66ffffffc4",
  "4f667d5ff7766fef6f4f6f6c4f66644f6eff4f666c6f66666f77645f66f4fff6e46fe666ff6666ff67ff4f",
  "66757f77f44f66f44f66644f66ffffffe6dff6755fff766fef444f664c4f64cedfeffc4f76cc4f64ffffff",
  "5c5f64ffffff4f6fef75ff7544ff75e64f65555f75f44ff4f44f64ff6ff6f66f66c44f66755ff57fefef44",
  "cf664ccf6644ff6ef6ef6feeef666fef77c4df66efff66c4ef6664ff6644ff67c4cf66dddffffddf7744ff",
  "6664cf67fffffff4cf6675dfff76efeff44fe7fffffff6ffeef44fe4fc4fe6f66fe6fcdffcf4fff6f4ffe6",
  "f5ffe4f4ffefff5ff5f55ff5f66fe4f44fe6f44ff4f44fe4f44fe6f55ff5f66fef445ff6ffffff445f6ef6",
  "7f66ccdfef667ff6555f75f4ff74ffffffe5ff6444ff65c45f64555f75f45f64667f66445f64f4ffecc4df",
  "66fffffffeffeg121/76ffe75d5ff5545feff67fe67e7fe6fffffffc5fe4f4ffe4547fecf6ffefdfffedd4",
  "5fe4555ff5f45feg14/45fe4d45fffff5ff5767fefe66f66dc4f64c44f6efccfeccf4f64e66ff6ccdfece4",
  "ff64f46f64e4ff66d5fff5c4cf64fffffff44f6cc44f6cc4cf64f44ff4c44f67f55ff5ff6fefd6ffe6ceff",
  "efc6ffeefeffecfffff5e6ffe6c6ffe4e6fff4f7ffe4e6ffe4c6fff5c6ffe4d7fff7f6ffe4c6ffe4c7ffe4",
  "f7ffe4cfffe6f7fff5f6ffeg121/5d5f774c4f66ecdfeef44f664c4fee666ff6645f66f5ff77ccefee66ff",
  "66efff67e66f66555f77f44f66464f66644f66f54fffd55f7f75dff7766feff75f7ffd5f77f55f7ff44f66",
  "ff4f66f66f66fcdfeef4ff67f46f66f4ff6ff4ff67fccfeef55f77f44f76fc4f67f44f6eff4f66ffff66f5",
  "5ff7feeffffddffffccfffffdffffeefeffccfeffeefffffffeg17/effcg11/dfffffdcffffecfeffccfef",
  "fdcfeffccfeffddfffffffff446f664c6ff4577f7ffdef64ccefeceeefeec47fe4f5ff75447f6464ff64cc",
  "ffedc56f655f7f7dfcef6c667f6644ff64fcefece66f76757ff5f6ffff6f6f666f6f666f6f6fffff76ef6f",
  "666f6f666fff66efff6fef6fe66fff666fff67efef667f7f77ffef76ef6f66g10/77ff6f767f7ff77f6fff",
  "5d5f775d5f75dd5f7ffddf755d5f75ff7f777f5fffffffff7f7f7f7dff755dfff5df5ff55d5f75fd5f7f5d",
  "5f755d5f7ffddf75fd5f77ffdffd7f7fff454f664d4f664f4f6ef5cf6c4d4f6f676f66455f64f5ff64cdef",
  "ee67ff6447ff6fcdcfec557f75f76f76454f6cg13/55f777d5ff5f76fef454f764d4f66cdcffef54f664df",
  "f66f76fe745df66e5ff66456f666fff664fff6fc54f66555f77f54ff6c54f66454f66f54f6ee5cf66755ff",
  "f776feffffffffccfef544fefff4f7fffffff766f6ff45f6ffcffef546f6f76ff6f54ff6fd6cf6f555f7ff",
  "f4f6f544f6ffffffffcffffd4ff6f755fffffffef6e6f664ccf64ffffffff4f644c4f64eeefefff5f75e4f",
  "f66446f6464ff64ccfffde46f74555f75f44f6444ff65444f64ffffffdc4f66755ff5766fff444fff4c4f6",
  "c444f6ef6fffc4ccf6c666f6effffffe4ff6cdf7ffd64ff6c44fffdc44f6c555f7df44f6e444f6e4c4f6cf",
  "44f6cc54f6e755ffd767g123/6f6f66ffffff6f6f6effefec6f6f646f6f667f7fffffffff6f6fef6fff64f",
  "fffffefef647f7f7dff7f756f6f667fff75ff6f7dff7f777f7ff57fefef4fffe66e6fe6cccfeef44fef4cf",
  "fe5f6efe6547fe4efffe444eff4e4ffe444ffe5df5ffd555ff5f44fe444cfe4d5fff5ffffffe44fe67f5ff",
  "7776fef"]

/-- Packed bitset 33 in the quad geo6r09neg x certificate. -/
noncomputable def certificateQuadGeo6R09NegXMask33 : Nat := sunMask% [
  "4fff664fff64ff5f7fff4f644f4f74ffffff4f5ff4ffff754f6f646fff646fff77cf4f64ffffffff6f7f4f",
  "4f644f4f64ff4f64cf4f66ffdffd7f6fefffffff4f4f744f4ffeff4f64ffffffff6f664f5f64efff644f6f",
  "656fff66cfffedcf4f645f5f75ff4f6f4f4f644f4f6fffffffcf4f667f5ff5ffffff644f666c4ff4ffffff",
  "f44f646c4f64666f66ffffffefff64646f6fffffff64ff65e44f64fffffff44f6f645f64644f64f44f64e4",
  "4f66755ff576ffefcccffecccfef77ff7ff44f664c5f67666f66445f66e4ff66446f6664fff6f4ff67ffff",
  "ff555f77f44f76f44f66444f66f44f66c44f6675fff7ffffffccffffddfffdccffeefcffecccffeceeffef",
  "ffffffecffecccffececffeccffffdcfffecfffffffeffeeccffecccffecfcffecccffeffffffffeffeff4",
  "4f76g13/ccfee4c4f66666f66445f6ff4ff66446f7664ff6f44ff67fddfff555f77f44f6f445f664f4f66f",
  "fffffc44f66755ff7766fef6f4f6f6c4f66644f6eff4f666c4f66666f77645f66f4fff6646f6666ff6666f",
  "f67ff4f66755f77f44f66f44f66644f66ffffffe45f76755ff7766fef444f664c4f64ccdfeff44f744c4f6",
  "4ffffff445f64ffffff4f6f6f75ff7544ff75c44f65555f75f44ff4f44f64ff6ff6f66f66c44f66755ff57",
  "f6fef44cf664ccf6644ff6ef6ef6f6eef666fef7744df66efff6644ef6664ff6644ff67c4cf66dddffff5d",
  "f7744df6644cf67fffffff4cf6675dfff76efeff44fe7fffffff6ffeef44fe4fc4fe4f66fe6fcdffcf4fff",
  "4f4ffe4f4ffe4f4ffefff5ff5f55ff5f44fe4f44fe4f44ff4f44fe4f44fe6f55ff5f66fef445ff6ffffff4",
  "45f6ef67f66ccdfef667ff6555f75f4ff74ffffff64ff6444ff65c45f64555f75f45f64667f66445f64f4f",
  "f64c45f66fffffffeffeg121/76ffe75d5ff5545feff67fe67e7fe6fffffff45fe4f4ffe4547fe476ffefd",
  "fffedd45fe4555ff5f45feg14/45fe4d45fff7f5ff5767fefe66f66cc4f64c44f6efccfeccf4f64e66ff6c",
  "cdfece4ff64f46f64e4ff64d5ff75c44f64fffffff44f64c44f64c44f64f44ff4c44f67f55ff5ff6fefc6f",
  "fe6ceffefc6ffeefeffecfffff5e6ffe6c6ffe4e6fff4f6ffe4e6ffe4c6fff5c6ffe4d7fff5f6ffe4c6ffe",
  "4c6ffe4f6ffe4cfffe6f7fff5f6ffeg121/555f774c4f66ccdfeef44f664c4f66666ff6445f66f5ff77cce",
  "fee64ff666fff67e66f66555f77f44f66444f66444f66f44fffd55f77755ff7766feff55f7ffd5f77f55f7",
  "ff44f66ff4f66f66f66fcdfeef4ff67f46f66f4ff6ff4ff67fccfeef55f77f44f76f44f67f44f66ff4f66f",
  "fff66f55ff7f66ffffddffffccfffffdffffeefeffccfeffeefffffffeg17/effcg11/ddffffccffffccfe",
  "ffccfeffccfeffccfeffddfffffffff446f664c6ff4557f7ff46f64ccefeceeefee447f64f5ff75447f646",
  "4ff64ccffedc46f655f7f75f46f64667f6644ff64fcefece66f76757ff576ffff6f6f666f6f666f6f6ffff",
  "f766f6f666f6f666fff66efff6f6f6f666fff666fff67ef6f667f7f77ff6f766f6f66g10/77ef6f767f7ff",
  "77f6fff5d5f775d5f755d5f7ffd5f755d5f75ff7f775f5f7fffffff7f7f7f7dff755dfff5df5f755d5f75f",
  "d5f7f5d5f755d5f7ffd5f75dd5f77fd5ff57f7fff454f664d4f644f4f6ef54f644d4f6f676f66455f64f5f",
  "f64cdefec65ff6445ff6fcdcfec555f75f76f76454f64g13/55f77755ff5f76fef454f764d4f66cdcffef5",
  "4f664dff66f76f67455f66e5ff66456f666fff664fff6fc54f66555f77f54ff6454f66454f66f54f66c54f",
  "66755ff7776fefffffffdccfef544f6fff4f7fffffff766f6ff45f6ffcffef546f6f74ff6f54ff6fd44f6f",
  "555f7fff4f6f544f6ffffffffcffffd4ff6f755fffffffef666f664c4f64ffffffff4f644c4f64eeefefff",
  "5f75e4ff64446f6464ff64ccfffdc44f74555f75f44f6444ff65444f64ffffffc44f66755ff5766fff444f",
  "ff4c4f6c444f6ef4fffc4c4f6c666f6effffffe4ff6c5f7ffd64ff6c44fffdc44f6c555f7df44f6c444f6c",
  "444f6cf44f6cc44f6e755ffd767g123/6f6f66ffffff6f6f6effefec6f6f646f6f667f7f7fffffff6f6f6f",
  "6fff64ffffffef6f647f7f75ff7f756f6f647fff75ff6f75ff7f777f7ff57f6fef4fffe66e6fe6cccfeef4",
  "4fef4cffe5f66fe6445fe4efffe4446ff464ffe444ffe5df5ff5555ff5f44fe4444fe455fff5ffffffc44f",
  "e67f5ff5766fef"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R09NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R09NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R09NegXMask2
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R09NegXMask3
private noncomputable def m5 : Nat := certificateQuadGeo6R09NegXMask4
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := certificateQuadGeo6R09NegXMask5
private noncomputable def m8 : Nat := certificateQuadGeo6R09NegXMask6
private noncomputable def m9 : Nat := certificateQuadGeo6R09NegXMask7
private noncomputable def m10 : Nat := certificateQuadGeo6R09NegXMask8
private noncomputable def m11 : Nat := certificateQuadGeo6R09NegXMask9
private noncomputable def m12 : Nat := certificateQuadGeo6R09NegXMask10
private noncomputable def m13 : Nat := certificateQuadGeo6R09NegXMask11
private noncomputable def m14 : Nat := certificateQuadGeo6R09NegXMask12
private noncomputable def m15 : Nat := certificateQuadGeo6R09NegXMask13
private noncomputable def m16 : Nat := certificateQuadGeo6R09NegXMask14
private noncomputable def m17 : Nat := (sunMask% ["g3600/"])
private noncomputable def m18 : Nat := (sunMask% ["g3600/"])
private noncomputable def m19 : Nat := certificateQuadGeo6R09NegXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo6R09NegXMask16
private noncomputable def m20 : Nat := certificateQuadGeo6R09NegXMask17
private noncomputable def m21 : Nat := certificateQuadGeo6R09NegXMask18
private noncomputable def m22 : Nat := certificateQuadGeo6R09NegXMask19
private noncomputable def m23 : Nat := certificateQuadGeo6R09NegXMask20
private noncomputable def m24 : Nat := certificateQuadGeo6R09NegXMask21
private noncomputable def m25 : Nat := certificateQuadGeo6R09NegXMask22
private noncomputable def m26 : Nat := (sunMask% ["g3600/"])
private noncomputable def m27 : Nat := (sunMask% ["g3600/"])
private noncomputable def m28 : Nat := certificateQuadGeo6R09NegXMask23
private noncomputable def m29 : Nat := (sunMask% ["g3600/"])
private noncomputable def m30 : Nat := certificateQuadGeo6R09NegXMask24
private noncomputable def m31 : Nat := certificateQuadGeo6R09NegXMask25
private noncomputable def m32 : Nat := certificateQuadGeo6R09NegXMask26
private noncomputable def m33 : Nat := certificateQuadGeo6R09NegXMask27
private noncomputable def m34 : Nat := certificateQuadGeo6R09NegXMask28
private noncomputable def m35 : Nat := certificateQuadGeo6R09NegXMask29
private noncomputable def m36 : Nat := certificateQuadGeo6R09NegXMask30
private noncomputable def m37 : Nat := (sunMask% ["g3600/"])
private noncomputable def m38 : Nat := certificateQuadGeo6R09NegXMask31
private noncomputable def m39 : Nat := (sunMask% ["g3600/"])
private noncomputable def m40 : Nat := certificateQuadGeo6R09NegXMask32
private noncomputable def m40c0 : Nat := certificateQuadGeo6R09NegXMask33
private noncomputable def m41 : Nat := (sunMask% ["g3600/"])
private noncomputable def m42 : Nat := (sunMask% ["g3600/"])
private noncomputable def m43 : Nat := (sunMask% ["g3600/"])
private noncomputable def m44 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [75383, 50679, 27450, 22312, 29840, 27905, 248676, 54822, 54835, 131339, 100612, 31024, 48179,
    63198, 34219, 75559, 83528, 22708, 22579, 33548, 209076, 9367, 9389, 9263, 9269, 284, 63253,
    80334, 103407, 83166, 75754, 27937, 27960, 27523, 27600, 34884, 91647, 52768, 9815, 270200,
    158954, 226021, 99589, 63586, 27828, 226012, 158966, 160906, 270120, 134058, 222175, 214417,
    88667, 346205, 214995, 127256, 9749, 104964, 34264, 56000, 48363, 80311, 1248, 170304, 202453,
    258529, 100963, 52973, 222180, 76142, 231725, 226143, 83337, 28066, 11098, 345741, 41224,
    80591, 302540, 38613, 146778, 76678, 226147, 76235, 98606, 80431, 136900, 10893, 870, 226106,
    10409, 1546, 55828, 163423, 31457, 64673, 31511, 55415, 159316, 89911, 25074, 1553, 51296,
    88940, 188653, 30329, 223573, 10516, 2143, 170976, 49657, 51319, 183188, 184599, 34497, 38927,
    221783, 55807, 176351, 206324, 164763, 51063, 109696, 51012, 223590, 302228, 31804, 76353,
    30348, 165146, 226298, 64810, 35893, 77253, 114352, 226282, 65665, 188893, 144152, 14199,
    66541, 170656, 2440, 143284, 86087, 340984, 109829, 188704, 315123, 220148, 122000, 63887,
    130288, 11416, 219731, 251042, 137645, 82518, 155823, 93574, 81130, 78005, 87000, 65731,
    155718, 226316, 163455, 170627, 56761, 207229, 226361, 41471, 287110, 42161, 11633, 65874,
    137501, 48404, 171236, 65910, 226528, 215491, 48431, 230712, 226559, 165008, 51786, 203674,
    159412, 28542, 197965, 51812, 166183, 57017, 2114, 57029, 25308, 165445, 11234, 83839, 11260,
    65500, 165462, 121958, 170749, 49949, 112282, 147776, 12039, 252925, 93099, 226437, 68531,
    237976, 134292, 112816, 191983, 68782, 13631, 12709, 166905, 91130, 13678, 51580, 24102,
    266989, 93989, 211092, 226719, 90361, 270228, 67453, 81625, 211846, 265336, 88957, 93533,
    147211, 100281, 3331, 196264, 53279, 80864, 100300, 210068, 28198, 3386, 13017, 56732, 11600,
    34398, 165347, 166141, 2525, 56818, 42136, 102628, 316194, 188781, 2618, 202482, 137507,
    41695, 65949, 247416, 56516, 220103, 171272, 220114, 105911, 112419, 132354, 267463, 206447,
    231474, 98866, 215761, 66703, 295131, 159462, 102226, 226570, 143363, 250845, 195452, 201672,
    235801, 226921, 4538, 226604, 232894, 146025, 83955, 122464, 13738, 177067, 211384, 53245,
    87629, 170801, 100058, 226682, 29278, 226698, 181613, 93330, 243732, 36106, 91148, 211432,
    14995, 115541, 68376, 171712, 15065, 159304, 57564, 136778, 4809, 87153, 224326, 238208,
    48644, 188804, 188976, 336657, 147502, 12574, 226761, 77497, 226777, 58011, 226794, 66059,
    25496, 189012, 226810, 66663, 227002, 130498, 115071, 39402, 77504, 145004, 189077, 222408,
    226873, 181557, 115137, 88486, 197021, 115198, 226896, 13394, 40541, 15389, 235133, 243588,
    14584, 14592, 36046, 235550, 58347, 36065, 58380, 105445, 68091, 4705, 81463, 263422, 156386,
    66308, 67236, 317282, 172844, 336173, 215946, 105700, 272941, 137913, 323063, 191803, 39678,
    210142, 114963, 176738, 28698, 181898, 145612, 165972, 14179, 137608, 31840, 176765, 101525,
    78156, 226724, 66599, 98858, 215738, 118164, 37388, 147508, 185630, 201649, 25525, 14262,
    135165, 226842, 14293, 106009, 164053, 184933, 31981, 166385, 170474, 166523, 67433, 165953,
    131885, 242152, 227043, 156695, 94242, 197033, 291041, 162812, 227132, 223788, 94355, 352832,
    177790, 154527, 227164, 216311, 305062, 197060, 94437, 35067, 227203, 186381, 302509, 111740,
    107114, 5011, 223814, 206125, 274934, 202286, 223830]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [339182, 233146, 139373, 111386, 101924, 186467, 16319, 223875, 227409, 148854, 350990, 116415,
    192865, 148896, 212196, 322142, 349117, 161137, 119398, 192898, 107384, 223889, 167273,
    294753, 227450, 16468, 184777, 113188, 358172, 118563, 119423, 227468, 107473, 116678, 227504,
    346577, 216772, 315369, 118616, 227567, 227580, 267980, 331335, 227734, 332005, 221657,
    333883, 149218, 299633, 82801, 44574, 315411, 101979, 16939, 220563, 178566, 157189, 227877,
    139888, 227907, 351361, 212314, 36675, 17024, 157231, 5848, 17077, 53629, 81769, 212340,
    163820, 17089, 17108, 227958, 227983, 228022, 315499, 341185, 354817, 302640, 256596, 254187,
    340338, 17312, 212428, 149638, 333441, 315526, 208293, 6137, 360290, 208382, 146149, 44992,
    196396, 84709, 270570, 302711, 45052, 270972, 228140, 309044, 294252, 95448, 326692, 273595,
    217350, 157646, 287924, 30632, 228394, 197122, 160238, 195766, 140417, 316500, 298308, 133885,
    45632, 228422, 323697, 54717, 212688, 179023, 319490, 82931, 228483, 140579, 242453, 195822,
    124196, 212721, 228544, 356491, 232279, 288184, 193924, 228595, 217709, 298509, 337198,
    326760, 230258, 84865, 85776, 60155, 303718, 248097, 228661, 228678, 344621, 228694, 60206,
    343857, 217852, 212836, 60276, 300205, 301187, 294280, 270978, 283733, 60757, 217918, 46340,
    228860, 152961, 338875, 234137, 125120, 352385, 89183, 8021, 61103, 228975, 194252, 349707,
    134434, 332734, 306859, 275540, 163055, 229007, 330768, 229040, 172300, 315855, 315859, 8648,
    174795, 332868, 245730, 230382, 229071, 73200, 293468, 292329, 141391, 229081, 229097, 224717,
    8726, 260154, 213129, 168991, 218233, 305668, 229165, 325105, 49205, 336354, 333719, 145316,
    26912, 229231, 141722, 284053, 218463, 26967, 134559, 284087, 229253, 20147, 305885, 33223,
    310324, 187827, 169280, 332523, 97355, 180143, 306925, 229285, 294775, 213245, 199225, 241491,
    354956, 329633, 102048, 223977, 330072, 133207, 62082, 73818, 304643, 304668, 250609, 103298,
    355913, 107876, 327819, 62155, 358893, 315946, 318004, 241928, 180313, 326221, 229404, 296620,
    33326, 229411, 358907, 230955, 180394, 229475, 103331, 208758, 188180, 143849, 239829, 99451,
    282896, 36987, 264808, 196697, 229530, 229546, 20863, 21013, 271019, 246520, 319815, 301927,
    21363, 264891, 231031, 312589, 49335, 229701, 21448, 50573, 229737, 321885, 130916, 180824,
    234716, 225832, 229779, 266014, 332654, 342190, 229802, 205561, 181035, 229814, 97973, 255815,
    329001, 246666, 173024, 169669, 360025, 316137, 113606, 111823, 29719, 196175, 47904, 229859,
    316159, 331247, 47936, 319946, 98117, 27364, 281639, 176251, 205945, 22048, 221349, 98274,
    117723, 111055, 130244, 62953, 48107, 113721, 195227, 175355, 175372, 143002, 63013, 102508,
    22201, 22213, 219377, 191569]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [38256, 221772, 37199, 9116, 22273, 37565, 75466, 49464, 27488, 230808, 54853, 9096, 63119,
    82038, 164278, 65, 30013, 127049, 27772, 40901, 230861, 40804, 75550, 29881, 50217, 75816,
    85308, 257563, 113791, 146641, 75534, 53974, 158918, 98437, 63285, 75989, 22726, 111939, 9636,
    119812, 183141, 275279, 31167, 109539, 129887, 9655, 312648, 9359, 232511, 30982, 236546,
    285132, 215127, 229962, 76000, 117865, 258509, 37319, 1451, 196728, 252455, 203532, 51284,
    23736, 53925, 52980, 176324, 22978, 75882, 1678, 154145, 48398, 55981, 55687, 170374, 10273,
    23170, 166087, 224433, 35778, 48567, 43256, 104388, 1405, 57637, 10422, 3221, 120594, 87363,
    27741, 76416, 37939, 127462, 91732, 56095, 82368, 112100, 131100, 152723, 236590, 165372,
    38957, 286853, 24471, 215527, 56578, 112386, 220132, 241247, 132303, 15242, 190244, 78284,
    186211, 39434, 210758, 110106, 105385, 67321, 171702, 55593, 1000, 51656, 155248, 80395, 1365,
    1383, 63942, 1148, 98526, 23845, 134156, 219630, 175463, 86844, 30179, 1088, 23478, 10223,
    63826, 236841, 11591, 251528, 235985, 232771, 2010, 230911, 56836, 201563, 286890, 65858,
    302554, 85928, 78129, 200906, 120861, 166229, 102440, 129612, 11295, 119593, 135105, 105979,
    283024, 58767, 136256, 209277, 200357, 40509, 77009, 131404, 176547, 250321, 43355, 43428,
    201336, 105364, 189160, 68701, 226635, 129651, 144720, 86447, 111353, 122636, 175678, 198064,
    67253, 42882, 201591, 25826, 275363, 177161, 278857, 154759, 244745, 329497, 345163, 330650,
    275448, 304343, 172036, 167968, 140457, 124157, 168119, 335726, 100200, 84827, 230933, 326132,
    231850, 308097, 360227, 331819, 125655, 79811, 360809, 144678, 284962, 125807, 62020, 110808,
    103318, 231936, 230986, 142396, 135943, 213530, 316313, 362763, 133428, 142581, 286794,
    117585, 113652]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [9057]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27, 22415, 126978, 82077, 75569, 337, 206053, 9499, 52547, 75715, 54795, 63273, 35290, 63158,
    109607, 120507, 151904, 100702, 75918, 243085, 55918, 161229, 136211, 82350, 127391, 23319,
    230690, 191681, 135235, 156318, 105569, 171518, 122664, 190357, 79335, 179441, 153453, 187723,
    235448, 142509, 194859]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [100625, 127018, 82, 63134, 82077, 27467, 63158, 100702, 22428, 75843, 9499, 231174, 54795,
    31580, 75715, 215173, 129932, 75918, 22692, 55918, 231685, 127391, 41165, 151904, 389, 109607,
    224960, 241175, 112035, 65290, 121365, 56887, 43169, 48678, 82636, 84172, 122071, 188996,
    122084, 179441, 202204, 187723]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9057]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [38256, 27, 50207, 9116, 54795, 37298, 22364, 63119, 63158, 40848, 214831, 143019, 75569, 40915,
    83079, 75989, 40878, 219450, 50766, 63273, 257563, 75663, 206053, 169985, 31321, 258509,
    55026, 146641, 63417, 109593, 75715, 29935, 109607, 75918, 242926, 203547, 9913, 55232,
    104167, 52547, 144395, 31270, 222248, 54895, 82210, 10720, 53960, 237868, 171020, 145507,
    23305, 249266, 34749, 127391, 197377, 337, 222211, 111139, 76073, 81028, 215173, 1012, 1348,
    1395, 30148, 1051, 1072, 10986, 41257, 112100, 23319, 55918, 41316, 98535, 100864, 226032,
    22978, 50362, 166229, 173780, 191681, 48550, 68701, 137882, 104388, 89322, 127394, 136211,
    30128, 10031, 63826, 76828, 236277, 215689, 252418, 162518, 25218, 303286, 171231, 11668,
    12375, 92215, 24471, 147475, 42280, 260830, 240354, 241247, 51276, 25397, 43359, 105343,
    105385, 236907, 129651, 181803, 123022, 238128, 66253, 137894, 177400, 14978, 111620, 222064,
    202636, 24953, 112235, 136682, 3221, 41104, 1148, 23367, 219630, 91732, 171078, 81190, 11591,
    144483, 1964, 144350, 144241, 229994, 145831, 131181, 197709, 183607, 101207, 92269, 29118,
    222291, 189117, 135187, 230079, 186211, 4417, 106069, 101722, 135235, 67721, 2860, 145973,
    78377, 156318, 223718, 289215, 87580, 278732, 12766, 13744, 230000, 36430, 303636, 111353,
    170898, 13903, 143402, 122664, 25826, 238316, 190357, 24151, 290927, 136335, 132573, 15028,
    58612, 3181, 77825, 43750, 85712, 192226, 128673, 103008, 77923, 236124, 123846, 345163,
    337540, 196439, 228525, 79335, 189939, 287189, 187265, 163184, 60254, 81879, 223059, 239306,
    200551, 254936, 182587, 174739, 73101, 334306, 26769, 357099, 316634, 308285, 255035, 310314,
    134508, 338993, 223267, 349215, 235607, 229671, 230553, 305179, 151745, 180986, 74997, 172639,
    229875, 235468, 27348, 281656, 211290, 136086, 358971, 172698]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [221772, 37199, 27502, 230800, 49464, 126978, 164278, 75466, 158918, 85308, 50217, 109617,
    40804, 129887, 30013, 82077, 127049, 49485, 35290, 82040, 111939, 9096, 119812, 30971, 91502,
    22726, 215127, 37565, 75534, 40901, 37319, 185568, 1000, 75882, 77175, 48398, 32175, 117865,
    86836, 10226, 89570, 10273, 213680, 173178, 82636, 132303, 67321, 55593, 64013, 155248, 56208,
    87363, 23845, 55687, 82365, 127462, 88703, 89515, 161608, 166087, 230911, 236590, 85928,
    121039, 232172, 30452, 102440, 222282, 56578, 48567, 235702, 92381, 43428, 201336, 66868,
    279784, 226635, 165719, 144720, 143257, 156341, 198064, 30510, 170825, 87661, 12828, 146543,
    84827, 326132, 308097, 79646, 79811, 292751, 230986, 232066, 142530]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [88354, 29821, 126978, 82077, 129392, 50902, 31017, 49485, 91502, 54369, 31580, 127034, 214812,
    214944, 40484, 82040, 23707, 120340, 35593, 22726, 234845, 222025, 41370, 1213, 109636,
    104503, 117985, 32175, 37627, 64035, 37956, 23283, 196766, 77173, 87363, 55981, 63921, 1166,
    164710, 10226, 82365, 80815, 54012, 213680, 161608, 128009, 51862, 224433, 11818, 82636,
    185568, 48567, 266386, 98940, 201336, 93119, 92405, 42724, 211929, 170825, 13997, 122827,
    25063, 3203, 146543, 72192, 95708, 268548, 26661, 217772, 108215, 239868, 103353, 189914,
    99493, 219374, 136137]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [221772, 230800, 27502, 82, 49464, 85308, 164278, 75466, 9506, 82040, 129392, 109617, 129887,
    146692, 127049, 30013, 37565, 22726, 111939, 164349, 9096, 49485, 215127, 82077, 75534, 40901,
    30971, 91502, 31580, 219482, 75874, 109636, 35593, 342894, 89535, 55934, 23845, 1451, 213680,
    173178, 82636, 185568, 112664, 1108, 55593, 64013, 1000, 51656, 56208, 87363, 55981, 1213,
    52980, 89570, 89515, 137464, 230911, 222502, 221823, 120861, 56924, 30452, 222282, 56578,
    92381, 66868, 210093, 226635, 165719, 144720, 159602, 66226, 156341, 215588, 198064, 30510,
    170825, 87661, 146543, 132778, 326132, 231276, 353317, 305646, 79811, 275598, 169066, 284962,
    142530, 74847]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [88354, 261377, 29821, 40804, 126978, 127049, 82101, 119812, 127075, 35290, 99572, 40484, 9096,
    54369, 91502, 49485, 158918, 214944, 99933, 75466, 127034, 242687, 23707, 28027, 76241,
    117985, 206940, 120340, 173178, 9359, 155248, 75882, 64284, 77173, 48398, 32175, 82350, 82365,
    127462, 83543, 10717, 64562, 184886, 161608, 196220, 2463, 152752, 102440, 56578, 48567,
    235702, 266386, 106105, 43428, 279784, 265416, 87661, 84827, 72192, 310346, 292751, 230986,
    103353, 231000, 189914]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38256, 221772, 27, 9116, 22273, 54795, 230800, 9096, 37565, 75466, 49464, 63158, 100702, 27502,
    63119, 82, 82040, 127018, 82077, 127049, 85308, 164278, 75569, 129392, 75991, 63285, 22726,
    27772, 129887, 100938, 30013, 98437, 75816, 258509, 37319, 49485, 52547, 75715, 75918, 75534,
    111939, 76000, 222248, 40901, 145369, 109607, 196378, 30971, 117865, 215127, 219450, 257563,
    80395, 38709, 127391, 23305, 1451, 213680, 196728, 31580, 104139, 76598, 56208, 173178,
    171231, 68701, 64013, 1000, 1383, 75874, 57637, 55918, 55934, 87363, 215173, 23845, 170296,
    52980, 241175, 86844, 127462, 85928, 120861, 247406, 224433, 82636, 210758, 112664, 105385,
    181803, 200392, 238145, 111353, 14973, 67321, 111620, 55593, 51656, 1148, 55981, 41364, 76416,
    91732, 56093, 64936, 236841, 89515, 251528, 131100, 230911, 201563, 65858, 121358, 230690,
    121365, 200906, 153268, 166213, 166229, 183607, 222282, 56578, 185568, 241247, 232696, 290903,
    192293, 106069, 216161, 105364, 226635, 165719, 144720, 159602, 238128, 105569, 156341,
    177083, 198064, 30510, 122664, 345163, 146543, 307251, 299918, 172036, 316921, 295664, 84827,
    271950, 239306, 308097, 231276, 8531, 8682, 326168, 280926, 125655, 73397, 79811, 284962,
    357106, 187723, 125807, 276206, 223267, 97618, 218877, 188295, 305179, 316313, 142509, 142530,
    255675, 142581, 74847, 265220]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [63134, 75843, 54853, 50217, 65, 158918, 203547, 113791, 164341, 51284, 22428, 151904, 236546,
    136166, 53960, 137200, 76514, 40894, 203532, 75761, 27741, 80797, 109636, 23736, 166087,
    152723, 119941, 119812, 53974, 155248, 3221, 30148, 231685, 10782, 41165, 56836, 38957,
    162747, 232429, 56887, 286853, 43256, 119593, 110106, 279784, 129651, 249403, 118340, 67253,
    25826, 304343, 343261, 202204, 232473, 362763]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [63134, 9121, 75843, 65, 9506, 337, 203547, 53960, 164349, 119941, 75761, 144399, 232383,
    137200, 10782, 155248, 27741, 109636, 41280, 185188, 152723, 25218, 40894, 63273, 146643,
    53974, 28707, 136682, 56136, 3221, 30148, 80797, 39162, 25254, 286853, 38815, 156318, 121744,
    249403, 278728, 215588, 238316, 132778, 79335, 307301, 73101, 26769, 305646, 335405, 250212,
    133428]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [63134, 9121, 75843, 50217, 65, 54853, 9506, 203547, 51284, 37299, 151904, 38348, 164349, 22428,
    232383, 137200, 76514, 40894, 75761, 27741, 80797, 109636, 41280, 166087, 152723, 279784,
    211904, 119941, 53974, 103443, 136682, 56136, 154147, 237875, 170135, 185188, 81190, 25218,
    162747, 232429, 56887, 119593, 249403, 118340, 138273, 38143, 238316, 202204, 232473, 305646,
    341425, 219252]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [63134, 75843, 50217, 158918, 65, 337, 113791, 51284, 236546, 136166, 53960, 152723, 203532,
    38586, 98535, 23736, 166087, 286853, 129651, 119812, 63273, 53974, 155248, 136682, 3221,
    30148, 134156, 112100, 23319, 39162, 81190, 56836, 25218, 38957, 25254, 220132, 119593, 43428,
    279784, 156318, 78456, 249403, 49739, 278728, 66253, 122636, 67253, 284868, 25826, 238316,
    304343, 79335, 26769, 232473, 218179, 260114, 230986, 362763, 133428]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [9057]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [9057]
private theorem eq18 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-2, -1, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [221772, 82040, 22273, 22290, 37565, 22519, 9180, 54835, 82077, 75534, 75569, 63158, 131580,
    129392, 222124, 91461, 219450, 63253, 137147, 22635, 99559, 9379, 52547, 75715, 27964, 37260,
    22579, 49485, 83146, 75761, 31017, 34224, 55061, 23097, 129932, 203547, 38288, 88732, 144399,
    40962, 232383, 214995, 50842, 164349, 222175, 55253, 158966, 89250, 287229, 55156, 119714,
    9815, 63479, 33662, 237868, 134071, 111635, 86786, 100746, 9655, 100938, 120245, 50996, 81028,
    91045, 50956, 175463, 223590, 35828, 226032, 170296, 48383, 10481, 161046, 237888, 237875,
    290781, 223573, 170976, 51296, 120604, 98591, 41268, 112114, 91083, 267340, 222256, 184595,
    226143, 64673, 35593, 23450, 49913, 1348, 243085, 56208, 234845, 104953, 222025, 215173,
    104346, 345741, 64353, 240247, 10720, 10358, 136211, 30128, 41316, 134935, 23478, 137250,
    309389, 11064, 183190, 308622, 76418, 237109, 1509, 64749, 104409, 184610, 64388, 56136,
    130288, 120568, 54012, 1395, 265805, 215155, 112235, 87363, 241175, 112068, 1490, 1122, 91732,
    89320, 197802, 234970, 336155, 237942, 2287, 101465, 235032, 33919, 279805, 238208, 215969,
    23644, 251528, 23768, 144152, 185260, 34398, 1936, 65379, 243431, 171231, 316194, 200316,
    66575, 48530, 147126, 262162, 57837, 3531, 203674, 56924, 153268, 131521, 290798, 220065,
    12375, 131105, 181466, 155781, 64840, 89593, 51365, 35738, 137965, 41513, 41525, 65654,
    238181, 4357, 147068, 238201, 36154, 159168, 102843, 65243, 152744, 215424, 133696, 166046,
    137410, 220005, 56761, 196221, 170656, 203633, 77343, 215689, 132231, 65849, 80474, 137501,
    190197, 56866, 28520, 200906, 226559, 128113, 137517, 159412, 166163, 53364, 132275, 51862,
    65500, 121958, 147475, 185568, 65532, 101207, 315195, 31777, 43399, 66864, 112741, 215887,
    215565, 166381, 319963, 225783, 78501, 238227, 225172, 30348, 238160, 171035, 101143, 238281,
    219974, 104987, 197712, 163447, 81190, 41603, 230911, 77350, 171244, 128102, 336657, 165445,
    224433, 252836, 302071, 131979, 226392, 185375, 36209, 102697, 98858, 284198, 112419, 114431,
    101262, 102976, 67653, 13261, 302606, 111206, 238092, 290903, 78293, 93713, 51497, 58236,
    143229, 35809, 92354, 192345, 216161, 238105, 235129, 128378, 105439, 112708, 175730, 238124,
    3800, 253394, 58890, 284416, 88750, 90279, 220194, 267634, 249517, 237968, 106343, 223718,
    42656, 24672, 66157, 200392, 225158, 192010, 24102, 136303, 67115, 171532, 237987, 177065,
    243716, 215588, 67227, 198064, 170853, 34401, 122664, 123216, 191778, 176688, 221520, 109919,
    130406, 232967, 40434, 196766, 24513, 307438, 202527, 84172, 226743, 122071, 192140, 227002,
    134000, 58141, 13285, 242343, 153617, 163336, 236256, 15311, 112634, 159485, 185708, 98940,
    92381, 357035, 43469, 133757, 15392, 156204, 2835, 267595, 243873, 39504, 13476, 85650, 58876,
    58495, 159524, 135264, 112812, 4657, 284445, 54177, 119775, 238128, 222604, 105569, 166424,
    42778, 215570, 14864, 13800, 253092, 13840, 200975, 211092, 238316, 171099, 173782, 336786,
    238070, 92890, 135129, 112555, 184163, 92896, 122061, 102462, 58025, 78285, 77527, 25620,
    85642, 135187, 236316, 93099, 58347, 223436, 309534, 42690, 147674, 302628, 232188, 122483,
    48888, 222064, 347198, 159757, 238357, 154508, 69214, 177691, 241726, 177805, 303973, 279883,
    159880, 15803, 186418, 103029, 223814, 222725, 69484, 238533, 351598, 339182, 32686, 233146,
    111386, 349371, 359067, 139516, 116087, 118538, 358622, 315239, 244161, 331915, 69735, 171783]
private theorem eq19c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [5227, 362034, 233302, 259154, 355675, 359079, 183957, 116192, 238607, 319331, 116271, 178176,
    306420, 297912, 160805, 216620, 309799, 276644, 182043, 192852, 116470, 291247, 320312,
    319369, 253878, 291291, 334434, 273218, 337956, 224237, 238671, 178290, 198670, 30576, 216772,
    227570, 101948, 227732, 149120, 189316, 227745, 334631, 216836, 238677, 221657, 350119,
    238692, 238716, 94684, 336225, 287703, 238757, 238777, 209569, 116870, 238787, 82821, 70495,
    79160, 94917, 204384, 222867, 222883, 352875, 319998, 157350, 247908, 137025, 193264, 238821,
    290509, 362893, 362478, 303298, 140153, 6327, 294238, 270542, 146167, 143565, 208407, 271613,
    357768, 329464, 238908, 238918, 238931, 197107, 95421, 312301, 274818, 319459, 347266, 204520,
    6424, 239052, 300983, 45213, 145412, 266866, 26358, 45336, 143625, 123803, 157567, 350420,
    220748, 146512, 146543, 132778, 211245, 299854, 145077, 209727, 337540, 197373, 197122,
    160238, 146198, 140401, 316494, 320126, 71878, 360587, 150043, 298370, 82923, 319500, 295632,
    82931, 140577, 124157, 26520, 150055, 228525, 239164, 289666, 157885, 153680, 217657, 361332,
    245058, 99337, 268548, 163874, 292127, 124592, 96017, 296570, 33003, 18514, 286027, 319548,
    352424, 317736, 319564, 18633, 319580, 319584, 233942, 233990, 335307, 268897, 145291, 283687,
    72783, 141044, 297053, 230295, 231548, 81879, 239283, 239306, 359137, 304487, 206260, 324838,
    357191, 318346, 256744, 351767, 324724, 359160, 346349, 7986, 345707, 315038, 125134, 309352,
    245671, 18982, 200582, 19062, 289905, 306797, 61213, 221007, 223110, 53683, 303003, 241470,
    239360, 194195, 202351, 231891, 146288, 319042, 168818, 298829, 73101, 150745, 26769, 292287,
    125419, 8531, 179822, 362657, 230368, 326160, 130784, 340065, 179840, 308301, 144663, 214751,
    290369, 218233, 143779, 125757, 141574, 179989, 281570, 239584, 205198, 333719, 255105,
    239625, 335940, 223267, 97618, 359191, 250674, 260440, 235603, 344665, 142117, 108215, 231600,
    239868, 239878, 20899, 180580, 102318, 21013, 53841, 239893, 316006, 278350, 142332, 239937,
    74513, 239964, 229643, 108617, 74553, 151381, 205512, 327048, 205524, 151457, 199687, 296311,
    184116, 133330, 250212, 231144, 219097, 267224, 361105, 214588, 237621, 341425, 151745,
    360914, 332548, 197552, 345566, 223529, 74811, 88239, 319851, 240019, 225981, 143970, 181138,
    188395, 327117, 142811, 30867, 319946, 240101, 313719]
private theorem eq19c450 : m19c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [38256, 230808, 9096, 54795, 27450, 50679, 75438, 127018, 82, 37299, 27502, 85308, 49464, 9121,
    63119, 29840, 75458, 134115, 164278, 30971, 54895, 54853, 100702, 9263, 40894, 430, 119941,
    27523, 111939, 38348, 286, 31580, 33548, 83166, 9506, 134058, 9974, 262249, 51012, 75918,
    225987, 257563, 75754, 63548, 230831, 230832, 258509, 231174, 155093, 99589, 222248, 145369,
    137200, 151945, 30167, 164402, 10289, 249266, 146643, 164763, 136900, 55593, 83590, 30329,
    146844, 82186, 196378, 342894, 224960, 64013, 225844, 76235, 109636, 52973, 163423, 170135,
    31511, 10815, 2618, 144959, 130467, 104139, 109571, 1000, 31804, 89911, 226147, 25074, 55918,
    27741, 55981, 80797, 41392, 120267, 34511, 120494, 31546, 170627, 220054, 231447, 65949,
    42204, 78167, 67979, 58952, 166358, 48363, 103443, 38927, 34264, 231725, 41224, 188781,
    215491, 81297, 195358, 82636, 241247, 105911, 25525, 39434, 143239, 83879, 256349, 203427,
    223626, 215840, 106274, 177005, 238145, 111620, 54635, 75882, 38709, 55934, 1148, 55828,
    56093, 56704, 188893, 98832, 66541, 201563, 81237, 78156, 226724, 171272, 38815, 186146,
    177242, 231466, 112517, 81375, 66059, 188996, 90148, 122084, 189012, 13222, 258757, 247505,
    241301, 231494, 192293, 31981, 13394, 13421, 43478, 67787, 32403, 203165, 221795, 43507,
    53155, 115272, 25679, 42574, 241347, 39539, 78399, 289215, 4705, 166905, 211904, 148167,
    138273, 13715, 66226, 161817, 256363, 111353, 177083, 175678, 66308, 30510, 38143, 172844,
    270130, 14973, 70841, 317623, 29470, 244656, 275197, 320008, 186929, 327931, 345691, 72028,
    316921, 343261, 132818, 295664, 242453, 302118, 163859, 124584, 96083, 202204, 217998, 356818,
    228942, 288268, 204959, 283811, 308210, 8459, 353547, 305646, 46902, 325072, 79811, 284962,
    357106, 331713, 125807, 218833, 264808, 88196, 272194, 50532, 346450, 27182, 362612, 305179,
    316313, 142581, 316159, 117615, 265220]
private theorem eq20 : m19 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27, 63134, 102194, 34148, 219394, 27782, 100612, 9269, 40901, 22428, 214790, 30982, 152871,
    75843, 30013, 75816, 196728, 76514, 48179, 89211, 211773, 232429, 112282, 260769, 112664,
    43428, 98437, 22726, 184585, 80395, 1365, 28053, 100963, 1451, 82235, 240224, 86960, 236841,
    14199, 145912, 152723, 287110, 25216, 35748, 226528, 202482, 247406, 129590, 166229, 147588,
    232731, 14753, 175619, 123105, 42913, 270570, 270585, 123707, 6542, 283773, 306859, 229007,
    174795, 144077, 364079, 180555, 169668]
private theorem eq21 : m20 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 7, -1) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [27, 102194, 34148, 27782, 54877, 206053, 9269, 214790, 22428, 30982, 40915, 31432, 75674,
    169966, 31003, 31116, 119961, 219482, 113784, 88399, 23861, 164576, 214831, 85880, 38371,
    184585, 89533, 23319, 40828, 40848, 9500, 99945, 28053, 63763, 127989, 80431, 23254, 82235,
    240224, 152721, 25216, 90052, 35748, 202482, 201645, 295156, 43428, 128344, 267601, 265393,
    134292, 156299, 271950, 284490, 283773, 229031, 189678, 364078, 321885, 21590]
private theorem eq22 : m20 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 5, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [63134, 102194, 27782, 90916, 54877, 169966, 75816, 75635, 22428, 30982, 152871, 120090, 75843,
    40915, 214790, 248676, 80533, 172803, 31127, 38371, 23861, 258182, 31003, 75674, 30013,
    219482, 113784, 76671, 9441, 22726, 134835, 82235, 206313, 55303, 196720, 145912, 232429,
    40828, 9500, 188594, 88399, 10125, 28053, 50284, 23254, 82368, 103410, 240228, 112035, 152721,
    25216, 90052, 35748, 166229, 283076, 293874, 260769, 147588, 295156, 165585, 267601, 121690,
    68017, 14753, 175619, 346870, 270585, 123707, 327437, 245394, 144077, 189678, 364078]
private theorem eq23 : m20 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 7, -3) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [27, 34148, 219394, 206053, 100612, 9269, 40848, 152871, 75843, 48179, 30013, 40915, 75816,
    214831, 31116, 173178, 98437, 219482, 22726, 100963, 145912, 11260, 112664, 337, 184585,
    80395, 1546, 1051, 23845, 80431, 155497, 86960, 236841, 14199, 287110, 172877, 25218, 90058,
    226528, 202482, 247406, 166229, 112282, 147588, 295156, 232731, 78377, 134292, 156318, 170801,
    226682, 166523, 146149, 270570, 302711, 270585, 212688, 217553, 329170, 232279, 271950,
    308097, 353317, 284490, 307301, 306859, 174795, 189678, 328498, 231031]
private theorem eq24 : m20 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 5, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [37172, 34154, 230808, 257010, 37299, 9121, 214790, 54877, 100694, 54895, 169966, 54853, 40915,
    119995, 48241, 31003, 75489, 30982, 48227, 247, 222130, 37844, 40848, 230861, 48163, 9206,
    242772, 83110, 9300, 63400, 31580, 286, 242687, 164316, 188594, 75625, 144828, 130020, 219482,
    206053, 9523, 134115, 85335, 214831, 146643, 48267, 160907, 137200, 40894, 22674, 22796,
    38371, 258509, 9780, 172716, 1000, 104315, 10289, 191328, 63273, 235954, 119961, 99945,
    104940, 51161, 1175, 164576, 89379, 225020, 34284, 63355, 261441, 111505, 182994, 86356,
    164532, 31116, 114067, 89533, 28061, 35604, 38752, 240182, 51043, 23552, 23319, 64013, 54533,
    1679, 252667, 183524, 80417, 80797, 23254, 1072, 23456, 1629, 33669, 231725, 144736, 109571,
    134583, 225844, 127404, 154147, 114350, 63783, 100956, 131766, 109636, 30167, 10752, 219720,
    77956, 112340, 56388, 121053, 76969, 93642, 215513, 192273, 58301, 32539, 104437, 10125,
    63763, 23819, 54035, 40453, 76235, 23861, 127989, 1058, 34295, 145528, 214623, 177186, 213730,
    31835, 93493, 1754, 147211, 51737, 89974, 65178, 117917, 65255, 231443, 11694, 50362, 133988,
    42179, 201457, 50399, 215354, 201645, 348189, 220144, 247485, 293874, 192293, 191360, 93740,
    185721, 138534, 110115, 4564, 289264, 224365, 265393, 68072, 134292, 78399, 171452, 156318,
    173541, 159590, 215922, 147737, 57643, 127563, 1051, 55637, 249233, 64021, 100964, 88681,
    164648, 232577, 93574, 203856, 220052, 82613, 222502, 188780, 145873, 2088, 293842, 236682,
    171272, 48550, 11301, 206353, 127506, 129646, 243857, 200329, 14227, 177242, 183897, 105140,
    90148, 15275, 159425, 111185, 215744, 240845, 196234, 4417, 159489, 4440, 84205, 2776, 160651,
    128344, 267576, 105385, 240412, 202657, 267488, 240300, 93172, 78377, 58392, 295119, 240416,
    2902, 210704, 220223, 39539, 161764, 156303, 276413, 4705, 66230, 110261, 77645, 303636,
    100058, 39063, 175678, 13837, 93295, 84341, 78712, 99814, 115904, 317503, 312066, 171755,
    167039, 265510, 348224, 256973, 351646, 216677, 174195, 278493, 227635, 167462, 167482,
    330498, 149218, 258161, 327437, 271880, 304983, 72762, 7857, 271950, 248253, 326371, 141099,
    254726, 36823, 60951, 284490, 18922, 8459, 332734, 218106, 282247, 229031, 8673, 19557,
    269233, 319694, 47026, 179967, 47101, 234463, 246333, 292777, 240723, 199498, 117314, 20887,
    194667, 240752, 21088, 133356, 21363, 230553, 225590, 21590, 357793, 338557]
private theorem eq25 : m19 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-4, 1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [9057]
private theorem eq26 : m25 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 3, -5) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9057]
private theorem eq27 : m25 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 1, -7) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [35277, 54795, 90900, 27510, 22330, 235487, 37830, 49464, 27905, 98396, 100670, 164225, 76207,
    99589, 38348, 241977, 75466, 296, 9441, 155093, 27670, 9500, 172803, 9506, 63701, 88399,
    75940, 119941, 27523, 127284, 222248, 31059, 214906, 113784, 55593, 55918, 10031, 249266,
    41120, 196378, 197270, 28238, 103867, 119132, 226490, 75754, 76598, 55934, 11098, 34911,
    196359, 146844, 242229, 147444, 35748, 83680, 121512, 81280, 81297, 82636, 25388, 192250,
    57222, 248949, 200777, 43428, 43478, 14649, 92395, 67979, 241347, 39570, 89811, 252475, 42988,
    307568, 333792, 263813, 334513, 283773, 320224, 145304, 26909, 199524, 242627, 133375, 119052]
private theorem eq28 : m25 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 3, -7) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [9057]
private theorem eq29 : m25 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 1, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [230808, 54795, 90916, 102194, 257010, 27510, 75438, 22330, 37830, 37299, 9121, 27502, 49464,
    75466, 144237, 54877, 214790, 40828, 54853, 22428, 98396, 30982, 48241, 31003, 119995, 30971,
    27523, 169966, 100702, 222130, 40915, 235487, 430, 9506, 35496, 48227, 31580, 22796, 27670,
    170267, 172803, 38371, 219482, 137233, 9300, 38348, 188594, 309313, 119941, 286, 27905,
    100670, 80533, 113784, 109520, 119961, 9780, 160907, 33544, 75674, 146643, 231174, 155093,
    164402, 134835, 188610, 31059, 9441, 99589, 222248, 258509, 230832, 240182, 34911, 215196,
    10289, 99945, 51012, 257546, 249266, 75918, 34284, 130020, 9523, 9500, 88399, 30167, 11102,
    120267, 83590, 164576, 164316, 63701, 75940, 230655, 104139, 109571, 1000, 63763, 51161,
    23861, 23254, 196359, 120286, 23319, 342894, 214906, 55593, 64013, 80555, 100964, 109636,
    23899, 196378, 31550, 234985, 50362, 83528, 75754, 184585, 127346, 225844, 103443, 57637,
    38927, 28061, 27741, 10031, 183524, 34295, 41203, 1629, 82235, 1312, 88681, 240228, 88957,
    11416, 80880, 242268, 231188, 207376, 282993, 236590, 25216, 220052, 65874, 82613, 222502,
    35748, 28238, 48424, 133996, 215354, 201645, 12574, 177242, 147800, 25525, 258757, 138534,
    43478, 93172, 52012, 215834, 53155, 132459, 52026, 67979, 156299, 38709, 154147, 55918, 10125,
    34860, 114350, 55637, 249233, 1429, 64023, 38729, 80797, 145528, 104797, 31835, 34536, 93493,
    33901, 51737, 42019, 242229, 65255, 147444, 65279, 134209, 166054, 11581, 143176, 12235,
    56732, 170627, 56311, 170649, 56818, 231447, 197826, 286862, 76969, 81280, 81297, 82636,
    127506, 348189, 25388, 14227, 231466, 183897, 90148, 189012, 159425, 226980, 57222, 92975,
    215744, 240845, 248949, 293874, 93026, 247505, 241301, 58145, 192293, 242364, 39434, 43428,
    51507, 128344, 185721, 105377, 195456, 122337, 165585, 267601, 3874, 225132, 215840, 206462,
    241347, 132088, 111280, 39539, 78399, 177005, 253250, 173541, 4705, 166905, 118119, 201725,
    238153, 110261, 293906, 51615, 175619, 175678, 13837, 93295, 38143, 290172, 84341, 291120,
    207691, 333792, 167273, 174164, 70841, 241093, 317623, 298156, 320008, 217148, 217338, 258161,
    124584, 327437, 245394, 334513, 217998, 204959, 284796, 30724, 241440, 125180, 19255, 320224,
    8459, 229031, 144077, 269233, 189678, 218287, 284962, 357106, 183743, 47101, 364078, 20887,
    199524, 237568, 194735, 267304, 307137, 229685, 21590, 357793, 142581, 119052]
private theorem eq30 : m19 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-4, 3, -3) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38256, 63119, 50679, 9096, 82, 29840, 127018, 134115, 111939, 164278, 103763, 75816, 134058,
    75843, 83166, 225987, 63548, 55303, 258182, 90052, 91925, 103410, 120494, 10815, 1825, 2618,
    48363, 31804, 160493, 82368, 31511, 261725, 290404, 78156, 144959, 215491, 232429, 226730,
    171272, 241247, 186146, 221795, 203431, 25679, 89810, 266737, 252475, 297724, 338704, 72762,
    353547]
private theorem eq31 : m30 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 7, -5) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [34154, 90900, 127284, 144828, 247, 83099, 48163, 214831, 22674, 40848, 296, 242687, 172716,
    63273, 76207, 1051, 261441, 120494, 104315, 213730, 1825, 31116, 48267, 89533, 252667, 104940,
    40453, 127989, 197270, 214623, 98786, 112340, 93574, 56254, 89747, 93624, 165298, 56740,
    203856, 11694, 232429, 93642, 284181, 15275, 267576, 92395, 78377, 128390, 2902, 221832,
    156318, 4681, 39570, 89810, 77645, 252475, 78712, 240268, 99814, 263813, 95019, 304983, 72762,
    294421, 303565, 145304, 242627]
private theorem eq32 : m30 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 5, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [50679, 29840, 82, 27473, 127284, 55055, 111939, 134114, 103763, 75816, 91441, 48163, 75843,
    214831, 225987, 296, 76207, 134058, 129564, 50789, 63273, 172716, 104431, 55303, 258182,
    243119, 242687, 63548, 183158, 91925, 82368, 28066, 261441, 10903, 137593, 213730, 271160,
    1825, 90052, 200329, 2902, 229978, 224960, 89533, 252667, 40453, 1243, 86844, 214623, 82518,
    112340, 93574, 56254, 89747, 56740, 261725, 203856, 290404, 144959, 232429, 143155, 241247,
    186146, 176819, 92976, 184930, 203431, 89810, 127895, 266737, 252475, 115415, 263813, 338704,
    72762, 303565, 242627, 299139]
private theorem eq33 : m30 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 7, -7) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [63119, 50679, 9096, 29840, 134115, 111939, 151945, 48163, 40848, 134058, 183166, 22674, 63495,
    214831, 63548, 63752, 89533, 1051, 90052, 31116, 48363, 226147, 2143, 28066, 261441, 120494,
    137593, 213730, 271160, 2618, 128390, 2902, 225987, 224960, 104940, 127989, 10903, 214623,
    93574, 78156, 155767, 78167, 241247, 284181, 186146, 66059, 15275, 92395, 78377, 221795,
    25679, 134292, 156318, 72762, 228942, 218015, 223162, 347036, 299139]
private theorem eq34 : m30 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 5, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [27, 34148, 9116, 54795, 75438, 27450, 49464, 63119, 29840, 9121, 54895, 134115, 40878, 27905,
    40848, 40915, 83110, 31580, 22708, 206053, 27523, 242772, 9269, 29953, 214831, 75625, 104139,
    85880, 75918, 27816, 151945, 99589, 215087, 9185, 31116, 129432, 267252, 281755, 63495, 63701,
    30148, 222248, 219482, 114067, 1012, 31359, 243112, 80591, 33548, 76828, 137339, 182994,
    249266, 23552, 104503, 111505, 211773, 144736, 82186, 104292, 41120, 222211, 51012, 1072,
    88681, 155497, 41224, 10031, 63921, 83394, 231725, 55415, 342894, 127433, 109636, 88940,
    127704, 870, 10815, 50331, 89533, 127404, 34264, 64023, 80417, 111139, 86851, 52571, 147211,
    35915, 111620, 104940, 1051, 183524, 76235, 56000, 37956, 112100, 196264, 78020, 50362,
    188930, 48673, 109829, 48550, 241247, 138231, 181803, 165036, 320559, 172844, 24151, 54635,
    25074, 1553, 55918, 219720, 93493, 1754, 232591, 1811, 309684, 65255, 236277, 83789, 302558,
    90058, 2618, 165008, 131181, 171272, 11800, 183607, 38682, 93076, 191360, 51965, 160651,
    222454, 267576, 105385, 235550, 161756, 78377, 58839, 221795, 166358, 231813, 134292, 156318,
    276413, 166905, 138953, 226490, 186288, 303636, 100058, 78627, 13903, 122788, 226147, 2143,
    1148, 91674, 100956, 249233, 56093, 52973, 35881, 104586, 207039, 93574, 111111, 224326,
    171078, 207376, 30236, 288952, 170627, 66541, 1964, 56810, 175660, 172877, 220052, 241674,
    222502, 320089, 51786, 202482, 42179, 155767, 56497, 11217, 24503, 206372, 184192, 42308,
    172753, 112282, 127506, 129646, 189117, 88486, 197021, 159497, 40521, 295156, 93740, 185721,
    236907, 36065, 138571, 145973, 58392, 58411, 93199, 32403, 148030, 183342, 54129, 256349,
    209140, 25684, 42574, 68639, 230097, 156299, 112816, 289215, 313071, 173543, 148150, 42724,
    166400, 87580, 263422, 77645, 111353, 29278, 240854, 82736, 156915, 186381, 186386, 241801,
    333793, 85747, 116240, 44239, 351646, 346577, 227535, 227567, 331335, 356876, 227635, 198678,
    195687, 186612, 342135, 328313, 217168, 217194, 81824, 329170, 232279, 150114, 79363, 271950,
    223059, 254726, 201307, 282000, 60951, 284490, 265615, 307301, 332734, 282247, 362382, 305646,
    347036, 354545, 347592, 319694, 79811, 343469, 47026, 241894, 333151, 229191, 35210, 331108,
    234463, 210553, 62477, 199498, 218934, 218986, 272194, 267304, 239979, 27182, 21363, 230553,
    305179, 50573, 223363, 21590, 266674, 318562, 151773, 240789, 189889, 181035, 310450, 74938,
    246660, 316969, 74997, 209000, 316159, 47936]
private theorem eq35 : m19 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-4, 1, -1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [38256, 75383, 230808, 50679, 82, 85308, 27502, 75458, 48179, 9096, 169985, 119941, 30971,
    111939, 258509, 9506, 27828, 196378, 54560, 9263, 34284, 80334, 91814, 302540, 31511, 284,
    145369, 35540, 173178, 137200, 30329, 231443, 257563, 1546, 55981, 23319, 22978, 39434,
    164763, 55593, 224960, 64013, 1000, 89911, 225844, 38709, 3221, 55934, 80797, 136900, 53338,
    162518, 287110, 25218, 188781, 130467, 226724, 197709, 340984, 166229, 82636, 53148, 192293,
    43359, 210093, 177005, 13631, 211904, 148167, 66226, 161817, 13738, 170801, 66316, 30510,
    170825, 87661, 38143, 212688, 217553, 242453, 302118, 337196, 353317, 8459, 306859, 174795,
    275598, 229165, 284962, 296022, 335405, 73533, 276206, 145316, 26912, 218833, 282896, 349215,
    264808, 328498, 362612, 231031, 74847, 169656]
private theorem eq36 : m35 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 3, -1) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [9057]
private theorem eq37 : m35 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 1, -3) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [257010, 230808, 102194, 50679, 100694, 37299, 54877, 30982, 54853, 27502, 75458, 31003, 31059,
    22796, 40894, 430, 9506, 38348, 130020, 48227, 214790, 109571, 160907, 31432, 38371, 9523,
    258509, 113784, 154033, 76353, 50869, 83590, 104315, 30971, 34284, 63355, 215046, 230831,
    35604, 23861, 23254, 196378, 169966, 9263, 225987, 137200, 225844, 30167, 119941, 164763,
    1000, 28061, 63763, 55981, 50284, 80797, 136900, 145520, 196359, 37980, 23319, 64798, 231447,
    136696, 82636, 39434, 138534, 171452, 184585, 55593, 64013, 38709, 55934, 27741, 55637, 51161,
    127989, 206005, 214623, 137593, 213730, 51737, 11581, 236590, 130467, 38815, 81297, 86411,
    192293, 128344, 43478, 177005, 118119, 66226, 175678, 14973, 148545, 329839, 312066, 171755,
    167039, 309830, 6544, 8459, 189678, 218287, 296022, 97051, 218833, 240723, 264808, 242101]
private theorem eq38 : m35 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 3, -3) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [9057]
private theorem eq39 : m35 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-8, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [88354, 75383, 9116, 63119, 22364, 37298, 75489, 158862, 54369, 27538, 146641, 169985, 83528,
    31003, 50766, 40848, 127034, 50902, 232485, 75674, 98448, 52547, 242687, 37319, 98421, 80334,
    48304, 55026, 203547, 75696, 337, 34749, 99591, 109607, 9815, 281755, 33615, 214937, 214417,
    35290, 9636, 160464, 214944, 563, 242926, 232543, 127229, 52768, 111863, 50894, 296426, 76273,
    76073, 197392, 55402, 99933, 181397, 40484, 23319, 225710, 234887, 222264, 183188, 127368,
    34325, 184599, 34497, 32198, 83577, 28460, 10562, 226126, 145507, 49558, 76538, 3221, 136900,
    23375, 80417, 82350, 23707, 76241, 23930, 37956, 117985, 214016, 31461, 64284, 89535, 56148,
    82365, 103444, 320524, 89320, 136682, 120625, 109696, 1274, 64739, 54012, 232569, 77173, 1175,
    10984, 41257, 76828, 56136, 41104, 31305, 55606, 10223, 80311, 226166, 55828, 23456, 136199,
    164710, 48458, 64840, 196253, 196196, 93533, 197720, 78005, 232684, 155718, 136597, 205673,
    220148, 269947, 92877, 1012, 64021, 51012, 226298, 64810, 219731, 261822, 183029, 155832,
    171046, 232666, 211299, 272822, 165991, 81136, 87000, 34956, 215305, 65255, 303624, 41586,
    144170, 1950, 11234, 206372, 320540, 316378, 109855, 50391, 260830, 166255, 43258, 111177,
    42385, 25388, 13105, 266386, 35995, 243191, 222301, 54635, 127433, 223588, 89456, 171035,
    236827, 226282, 112261, 33919, 224324, 2342, 23992, 11591, 3397, 241250, 209177, 203633,
    166116, 145543, 215691, 54427, 24007, 43169, 121445, 39284, 42294, 11357, 49949, 241247,
    173825, 119593, 25393, 66051, 25527, 15275, 226810, 253003, 102976, 138474, 147843, 205707,
    152135, 98891, 122186, 223718, 129651, 253293, 232929, 137886, 118137, 177065, 36430, 53245,
    122587, 67198, 177112, 66316, 43649, 24829, 30277, 185407, 181613, 14978, 25826, 42988,
    105733, 106689, 190357, 24151, 113913, 67433, 49754, 82486, 89911, 221524, 24363, 161608,
    101508, 232771, 232981, 154284, 28565, 166272, 115033, 128218, 15195, 15242, 200357, 135165,
    106001, 134008, 106022, 147360, 77504, 247521, 112577, 66703, 156137, 112649, 15334, 115181,
    4440, 43359, 232838, 101722, 209307, 232874, 236907, 148281, 42496, 32357, 14625, 58347,
    222591, 105445, 2860, 78377, 43859, 226928, 3004, 156299, 14788, 191983, 122431, 129674,
    138964, 232944, 177400, 81492, 51608, 243716, 105633, 203706, 14864, 13837, 29292, 200953,
    270336, 165049, 191773, 13903, 172844, 290173, 170921, 211393, 122690, 36106, 110313, 12838,
    211092, 156502, 13997, 106790, 226970, 85712, 90425, 66442, 136778, 165953, 29417, 203832,
    48949, 276465, 171147, 128009, 232965, 137369, 211358, 78109, 83794, 14231, 37380, 92275,
    13197, 127870, 105201, 105234, 192150, 58145, 176547, 189117, 135187, 92331, 232828, 82653,
    57338, 106105, 155957, 261489, 201336, 66864, 267576, 226921, 15437, 58394, 359012, 192207,
    66253, 13744, 278594, 309397, 67342, 336173, 81549, 136335, 68842, 181631, 24168, 77071,
    43028, 165936, 14125, 198115, 162445, 210158, 94242, 88605, 327575, 69001, 227081, 300417,
    69117, 227132, 110386, 183375, 159838, 320507, 320623, 328734, 69276, 144595, 81660, 341063,
    233082, 334756, 177823, 82744, 69365, 94437, 4935, 233119, 250974, 111740, 186403, 100114,
    330913, 233128, 207764, 5011, 223814, 15813, 300685, 241805, 216385, 202286, 272368, 233146,
    233167, 296980, 5109, 233180, 341714, 233189, 99165, 52206, 233203, 190476, 315239, 294791,
    223875, 346555, 320741, 273120, 216638, 325969, 118563, 222851, 182086, 241021]
private theorem eq40c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [275381, 198656, 220494, 186510, 348997, 315371, 273240, 70347, 331335, 227678, 216836, 332007,
    227765, 191435, 272641, 328828, 116903, 320869, 331508, 356896, 157287, 99258, 70807, 233463,
    59207, 189371, 320883, 361896, 140032, 345474, 264110, 154759, 336267, 233514, 254174, 155411,
    233558, 233568, 348387, 132808, 140398, 320956, 318686, 128844, 224281, 71760, 344525, 233797,
    277007, 212688, 26493, 45799, 26549, 150075, 193821, 225480, 331622, 153680, 242080, 132910,
    72196, 18135, 228603, 132915, 79363, 357438, 204745, 168318, 348173, 140768, 254557, 72466,
    95864, 283549, 248097, 95935, 343857, 60254, 124544, 234380, 126101, 354946, 234396, 99414,
    299074, 107853, 62082, 229351, 351726, 296145, 117102, 200639, 201087, 135850, 73933, 343538,
    74010, 343563, 352648, 117211, 239761, 62390, 338993, 321247, 336004, 202418, 234474, 234496,
    142117, 213372, 270876, 180517, 239868, 264808, 142169, 294644, 229550, 231000, 235448,
    223514, 74656, 229671, 126445, 230553, 255545, 130221, 231029, 234660, 129167, 229701, 255575,
    234681, 21465, 111441, 80018, 342658, 126648, 223363, 151745, 321334, 117525, 334211, 313565,
    117548, 234751, 266014, 74811, 255719, 316328, 102138, 278652, 189914, 246666, 279111, 74999,
    113584, 191238, 321392, 109243, 172679, 98103, 357323, 343828, 322866, 277940, 304921, 133484,
    327156, 126792, 22048, 279697, 126861, 277981, 301643, 356169, 355307, 75254, 99525, 133594,
    33493, 129353, 310749, 205658, 355976, 195227, 234804, 75352, 136137, 353310]
private theorem eq40c450 : m40c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-2, -1, 1) (0, 1,
  1) c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-2, -1, 1) (0, 1, 1)
  (c40c0 ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [9057]
private theorem eq41 : m40 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-4, -1, 3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [9057]
private theorem eq42 : m40 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-4, -3, 1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [9057]
private theorem eq43 : m40 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-4, -1, 1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [9057]
private theorem eq44 : m40 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-4, -3, 3) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,7,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,5,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,7,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,5,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (4,1,2) (-4,3,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,3,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,1,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,3,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,1,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (4,1,2) (-4,1,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,7,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,5,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,7,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,5,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (4,1,2) (-4,3,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done17 : Certified 19 29 dirs19 dirs29 (4,1,2) (-4,1,3) (0,1,1) R09.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq17
    sp17
private theorem done1 : Certified 19 29 dirs19 dirs29 (4,1,2) (-2,1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done18 : Certified 19 29 dirs19 dirs29 (4,1,2) (-2,-1,-1) (0,1,1) R09.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done21 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,7,-1) (0,1,1) R09.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done22 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,5,-3) (0,1,1) R09.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,7,-3) (0,1,1) R09.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,5,-1) (0,1,1) R09.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done20 : Certified 19 29 dirs19 dirs29 (4,1,2) (-4,3,-1) (0,1,1) R09.union m19 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,3,-5) (0,1,1) R09.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,1,-7) (0,1,1) R09.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,3,-7) (0,1,1) R09.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,1,-5) (0,1,1) R09.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done25 : Certified 19 29 dirs19 dirs29 (4,1,2) (-4,1,-3) (0,1,1) R09.union m19 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,7,-5) (0,1,1) R09.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,5,-7) (0,1,1) R09.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,7,-7) (0,1,1) R09.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,5,-5) (0,1,1) R09.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done30 : Certified 19 29 dirs19 dirs29 (4,1,2) (-4,3,-3) (0,1,1) R09.union m19 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,3,-1) (0,1,1) R09.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,1,-3) (0,1,1) R09.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,3,-3) (0,1,1) R09.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (4,1,2) (-8,1,-1) (0,1,1) R09.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done35 : Certified 19 29 dirs19 dirs29 (4,1,2) (-4,1,-1) (0,1,1) R09.union m19 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 19 29 dirs19 dirs29 (4,1,2) (-2,1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 19 29 dirs19 dirs29 (4,1,2) (-4,-1,3) (0,1,1) R09.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (4,1,2) (-4,-3,1) (0,1,1) R09.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 29 dirs19 dirs29 (4,1,2) (-4,-1,1) (0,1,1) R09.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (4,1,2) (-4,-3,3) (0,1,1) R09.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq44
    sp44
private theorem done40 : Certified 19 29 dirs19 dirs29 (4,1,2) (-2,-1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,0,0) (0,1,1) R09.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done40

theorem complete : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,0,0) (0,1,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo6.R09.NegX

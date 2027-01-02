/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R08Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R08.NegZ
/-- Packed bitset 0 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask0 : Nat := sunMask% [
  "g114/22ffef012f4fa40f4f333f7f226f6f084fcfcfcfcf9f8fdfffffff1b1fff11ff5f040f4f000f6f0f4",
  "fff9affcfa22fff888fcf88afcf26ffef022fcffcffcf223f6f022f6f08ff4f006f4f902f4f402f4f132f6",
  "fffffff446f6f106f6f326fefffffff222f6facafcfa8ffcfeaffeffcffefacffcfaaffefbaffcfa8ffffe",
  "8ffcfffffffa8ffcfabffcfa8ffefecffcfa8ffefecffcfbbffdfffffffa8ffcg110/9bfdff2ffeff22fff",
  "f66f7ffffffff22ffffc6f4ff26f5ffffffff1ff5ff32f4fff2f4ffcefcff02f6ffcefeffbffdff2ff6ff8",
  "afcf888fdff2ffef012fff850f4f222f6f028f4fffffff106f4f113f5f400f4f030f6f000f4f041f4f000f",
  "6fff7fff9bffdf222feff89fef88ffcf22ffef002fffffffff666f7f464fff084f4f215f4f180f4f040f4f",
  "231f4f000f6f044fcf222fff044fffaaffef2a2f6f8c8fcf88ffcfa3ffefff3f4ff42f4fa22f6f8f1f4fab",
  "6fffffffffb80f4f8f0f4f931f5ff00f4f950f4f808f6fcacfcf8affcfa22f7fbbafefb88fcf22ffef002f",
  "cf04ffdff22ffffa1fdf084fcf135fdf544fcff44fcf030fcf000fcf444fdf000fefff4fcf8affcfffffff",
  "b88fcg109/88ffef22ffef002f4f050f6f22ff6f024f6f084f4f084f5f100f6f000f4f034fcf430f4f440f",
  "4f222f6f014fcf8affcfaaafef888fcf8c8fefffffff8cafef1f1f7f662fef464f6f0c4f6f266f6f160f6f",
  "8c8fef070f6f040f6f262f7ff55fff24cfef8effefaeafefffffffafafcf22ffef002f5f9ccfcfaeafeff2",
  "1fff494f4g13/000f4f474f4f0f0f4fff0f4f000f6f226fefcfffcf6a2f6fa98fcf88ffcfbbffff98ffcf8",
  "cffdfeaffefeeffcfffffff88ffcfffffff88ffdf8bffcf88ffcfccffffccffef98ffcfbaffffafffef88f",
  "fff8a8fcf22ffef222fef8cafcfafafff038fcf48ffdf014fcf100fcf40ffcf8fcfcfa22fff0c0fcf010fe",
  "f024fdfffffcf2f2fffaaafeffd8fff23fffff12f5f050f5f2b2f7f030f5f095f5f094f7ff32f7f011fff0",
  "f0f7f4f5f5f050f5f054f7f014fff8bffdf332f7fddcfdf999fff22ffff002fff151fff22ffff2fefff0f4",
  "fff115fff120fff000fff0f0fff200fff24ffff100fff0f4fff8affff222fff888ffff8ffcfbaffeffffff",
  "f04ff4fa2ff6f22ffff08ff4f20ff4f11ff5f11ff5fffffff44ff6f04ff4ff2ff6f00ffef9bffdfafff6f8",
  "8ffffa98fcf26fffff13fdf240f4f23af7f331f5f284f4ff66f6ff00fff240f6f232fcfa88fcf240ffffff",
  "fff204fcfaaffffaaafffa88fff88ffcf62ffefffffff44ff4f26ff7f46ff4f39ff5f00ffff90ff4f80ffc",
  "f43ff4f00ff4f04ff4f0fff6f00ffcf8affcf22ff6fafffcf898fff23ffef27af6f170f4fabafef030f4f1",
  "d7fdf014f4f110fff050f4ff30fff511f5f456f4fffffff014fcf8bffcff32f6f8b8fcf888fcf66ffef0f2",
  "f4fffffff22afff420f4f084f4f104f6f111f5ff00fff47ff4f481f4f151f5f000f7f444fcf8fffcf222f6",
  "f8c8fcf8e8fef26ffef466f6f373fff373f7f070f6f0e4f6f466f6f160f6f060f6ff70fff262f6f071f6f8",
  "e8fef064fef8effef2e2f6fffffff"]

/-- Packed bitset 1 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask1 : Nat := sunMask% [
  "g114/22ffef012f4f240f4f333f7f226f6f084f4fcfcfcf9f8fdfffffff131fff11ff5f040f4f000f6f0f4",
  "fff9affcf222fff888fcf88afcf26ffef022f4ffcffcf223f6f022f6f08ff4f006f4f102f4f002f4f132f6",
  "fffffff446f6f106f6f326fefffffff222f6facafcfa8ffcfaaffeffcffefacffcfaaffefbaffcfa8ffffa",
  "8ffcfffffffa8ffcfabffcfa8ffefecffcfa8ffefacffcfbbffdfffffffa8ffcg110/9bfdff2ffeff22fff",
  "f66f7ffffffff22ffffc6f4ff26f5ffffffff1ff5ff32f4fff2f4ffcefcff02f6ffcefeffbffdff2ff6ff8",
  "afcf888fdff2ffef012fff050f4f222f6f020f4fffffff106f4f113f5f000f4f030f6f000f4f041f4f000f",
  "6fff7fff9bffdf222f6ff89fef88ffcf22ffef002fffffffff666f7f464fff084f4f215f4f100f4f040f4f",
  "231f4f000f6f044f4f222fff044fffaaffef222f6f8c8fcf88ffcfa3ffefff3f4ff42f4fa22f6f8f1f4fab",
  "6fffffffffb00f4f8f0f4f931f5ff00f4f950f4f800f6fc24fcf8affcfa22f7fbbafefb88fcf22ffef002f",
  "cf04ffdff22ffff21fdf084fcf135fdf544fcff44fcf030fcf000fcf444fdf000fefff4fcf8affcfffffff",
  "b88fcg109/88ffef22ffef002f4f050f6f22ff6f024f6f084f4f004f5f100f6f000f4f034f4f030f4f040f",
  "4f222f6f014fcf8affcfaaafef888fcf8c8fefffffff8cafef1f1f7f262f6f464f6f0c4f6f266f6f160f6f",
  "8c8fef070f6f040f6f262f7ff55f7f244fef8effefaeafefffffffafafcf22ffef002f5f9ccfcfaeafeff2",
  "1fff094f4g13/000f4f474f4f0f0f4fff0f4f000f6f226fefcfffcf622f6fa98fcf88ffcfbbffff98ffcf8",
  "cffdfaaffefeeffcfffffff88ffcfffffff88ffdf8bffcf88ffcfccffffccffef98ffcfbaffffafffef88f",
  "fff8a8fcf22ffef222fef8cafcfafafff030fcf08ffdf014fcf100fcf00ffcf8fcfcf222fff040fcf010fe",
  "f024fdfffffcf2f2fffaaafeffd8fff23fffff12f5f050f5f232f7f030f5f095f5f014f7ff32f7f011fff0",
  "f0f7f4f5f5f050f5f054f7f014fff8bffdf332f7fddcfdf999fff22ffff002fff151fff22ffff2f6fff0f4",
  "fff115fff120fff000fff0f0fff200fff24ffff100fff0f4fff8affff222fff888ffff8ffcfbaffeffffff",
  "f04ff4f22ff6f22ffff08ff4f20ff4f11ff5f11ff5fffffff44ff6f04ff4ff2ff6f00ffef9bffdf2fff6f8",
  "8ffffa98fcf26fffff13f5f240f4f232f7f331f5f284f4ff66f6ff00fff240f6f232f4fa88fcf240ffffff",
  "fff204fcfaaffffaaafffa88fff88ffcf22ffefffffff04ff4f26ff7f46ff4f39ff5f00ffff10ff4f00ff4",
  "f03ff4f00ff4f04ff4f0fff6f00ffcf8affcf22ff6fafffcf898fff23ffef272f6f170f4fabafef030f4f1",
  "d7f5f014f4f110fff050f4ff30fff111f5f456f4fffffff014fcf8bffcff32f6f8b8fcf888fcf66ffef0f2",
  "f4fffffff222fff020f4f084f4f104f6f111f5ff00fff47ff4f001f4f151f5f000f7f444fcf8fffcf222f6",
  "f8c8fcf8e8fef26ffef466f6f373f7f373f7f070f6f0e4f6f066f6f160f6f060f6ff70fff262f6f071f6f8",
  "e8fef064fef8effef262f6fffffff"]

/-- Packed bitset 2 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask2 : Nat := sunMask% [
  "g128/5f5fff7f7fff7g11/dfdfffdfdg14/dg12/5f7g11/dfff7ffffddfdfffefdfffffefffefcfffffeff",
  "fffffffefefffffffffefdfffffdfffefcfffeg17/efeg17/efffefcg325/bfeffff7ffffff6fffadafffb",
  "b3fffab8fffffffffb96fffb3bffff13fffe7fffff1g11/bffffff7fff9bffffe32ffff99fffffffefefff",
  "eg13/7f7f7f676fffffffff67ff7fffffff6f6f6f67fffff7g11/77fffe76fffefffef6f6fefefefef9fff",
  "cfabffefffff4ff7ff6ffbffff9fff4g17/cfafff6ffffffff9g11/9ffefefffef8bffffffff7fffffefbf",
  "efefffffffff6fefbg13/bfffffffffbf7fff7fefeg27/6fefff6fffbfffefffffffbfag118/bffefffefe",
  "fff8feffbffffffdg11/cffffb9ffffbbfffffffeg14/befeffbefeffbffeffbaffffbafeg56/dg11/dg42",
  "/efffffffefffefdfbfffdffffffffbbg21/ebbfffefefeg14/defefffffffcfffcffbafefa9afcfbfffef",
  "bbg10/adffdffbg28/99ffdfefffeg14/dffffbbffefbfffffafffeg11/cfffffefffffefffffcg11/cg11",
  "/dfffffcfffffcfffffeg29/cg11/efffffff33ffffff7f5ff57fdfffffff5f7f5fffffff3f7f7ff3bf7f9",
  "13fff7fff7g14/57g10/bffdfffff7fdfffdfdg18/5ffff7g24/7efff4defff6feg16/5efffeg11/67efff",
  "efefffffffdg25/6g17/5fff7g14/dg14/7fefffefffffffefff7fcdffffbfefef2fffffff7fdfffffff7f",
  "ff7f3f1f5fffffffff6f7fffcfff6f6f6f6fffeg19/bf6fefag11/af8g111/9fefff33ffffffef6fbf0f4f",
  "bbffff9faf6g13/139fff17af4ff7effff3g16/bbffefdbffdff32f6f9b8g10/7ffeg14/bfffff7g11/5ff",
  "7f93ff7ff5g23/1g10/8fffefafff6f8fffcg109/"]

/-- Packed bitset 3 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask3 : Nat := sunMask% [
  "g128/5fdfff7fffff7g11/dfdfffffdg27/5g17/7fffffdfdfffffdfffffffffefeg17/efffffffffefdff",
  "fffdfffffffffeg17/efeg17/efffffcg339/6fffeg13/dg63/effffffdg10/eg17/7fffff7g11/7g17/7g",
  "23/efeg15/efffffffffdg11/dg17/dg87/6fefbg13/bfffffffffbf7fff7fefeg27/6fefffeg139/effff",
  "feg47/eg161/efffffffbfffdg79/efffcfffffffbg11/adffdg37/efffeg14/dg20/eg11/dfffffeg35/d",
  "fffffeg11/eg263/dg43/7g35/eg23/bg15/dfffffff7fffff3f1fdfffffffff6g15/6g25/efeg13/eg113",
  "/9fffff3fffffffefffbf3fffbfffffffbg15/3fdg11/eg21/bfffeg11/efdfdg82/dg16/afffefdfffdg1",
  "09/"]

/-- Packed bitset 4 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask4 : Nat := sunMask% [
  "g130/5fffff7g17/dfffffdg14/dg14/7g27/efdfffffefffefefffffefffffffffeg11/efdfffffffffef",
  "ffffeg17/efeg17/efffffeg325/bfeg11/7fffbdag11/8fffffffffbd6fffbffffff77ffff7fffff7g30/",
  "6g15/eg17/7f7f7f776fffffffffe7ff7fffffffff6fff67fffff7g11/77fffe76g15/efefffdfffcfag12",
  "/7ff6fffffff9fff5g23/6ffffffffdg16/efffefafffffffff7fffffffbfffefffffffffefefbg13/bfff",
  "ffffffbfffffffffeg27/efefffffffbg141/eg65/eg143/efffffdfffffdg37/efffeg25/efffffffffeg",
  "11/efbg11/adg40/efffeg14/dg20/eg11/cfffffefffffeg29/dfffffcfffffefffffeg41/efffffff3ff",
  "fffff7f5ff57fdfffffff7f7f7fffffffff7f7ff7ff7ff77g22/57g19/7g223/bfefeg19/7fff7f3f1f5ff",
  "fffffff6f7g11/6f6fffeg21/6fefag11/efeg111/dfefff7fffffffefffff4f4fffffffffef7g13/7ffff",
  "fffef6g29/eg11/6fffeg34/7g11/7fffff7g29/5g10/afffffafffefefffeg109/"]

/-- Packed bitset 5 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask5 : Nat := sunMask% [
  "g115/eg11/eff5fffff7ffeff7ffcffdfffffdfffffdg14/dffdffcff5ffcff7ffffffffefffffeg11/8ef",
  "ff2fffff22afdffcffdf77ff7f333f7ff8ffdfa26f5fbbffff70ff5f77efffffffffe46f7f326f7fffeg10",
  "/23f7faeg221/9fffffafffffaaffffeeg10/aaffffceffffaeg10/9ffffffefffffaffffceffff8effffe",
  "fffffbfffffafffffabfffbaeffff3ffff913fff950f5fb33fffb28f5fffffff906f5f93ff5fd44f5fd7cf",
  "7fb22fff943f5f9f6f7g13/bf2ffffaffff98ffffaaffff80afffffffff7fff7f56cfff88cfffb5dfdffff",
  "fff1fcf5f77ff5f008fffffffff23efffaeeffffaffff2faf7faebfffdcffffabffffffff5ff42f5fb33f7",
  "fcf1f5g13/baff5fbfef7fd7df5ff82fdf952f7ff0ff7feeefffaaffffa2af7fffffffbfffffbfffff9fff",
  "ff9fffffffbfffff9fffbfefff9fdfffdfffffffcfffdfcfffffffffdfcfffdfefffffffffbg11/bfbg111",
  "/98ffff22ffff08ffff45g10/13ffff88ffff99ffdf12ffffd8ffdf57ffdf47ffdfd5ffdf22ffffabffffa",
  "affffafffffaeffffbeeg15/3f3fff7fbfff667fffbeefffe66ffff6ffffbeefff77efff26ffffa62fffff",
  "ffffeeefffaeg18/efff22ffff0a2f5ffeefdffffffff31fffcbcfdg13/5f5fff57cfff1f0fdfff0f5f0f6",
  "f7fffffffefffff6a2f7fbbbfff99ffffbbffff99g11/bg28/99ffffdfffff99ffffcdffffddffffbbffff",
  "bbg10/ebffff9fffff2fffff2fffff8fffdfbfffff0fffdfcfffdfafffdf1fffdf5fffdfdfffdfafffffcf",
  "ffff0fffffag24/dfffff3fffff1af5f858f5f3bbffff39f7f89dffff9cf7ff3ff7f9fdfff5fcf7f6fdfdf",
  "df9fff05ef7fffffffafffff33bf7fffffffdfdfff66g10/ddffff77ffffefefffdfdg10/6ffff5d5fff5f",
  "cfff644fffe4ffff55ffffeffffffeffff777fffeeg113/9dfff2ffffff7ffff243f5f33bf7f331f5fa8df",
  "dff67f7ff2ffff34ff7f77ffdfa89fdfa49fffffffffbaffffaaffffeffffffbbffffbfffff3g11/7ffffb",
  "7fffff7g10/b3ffffb3ffffb7fffff7ffffb7ffffb7g10/bbffffbbffffb3ffffbg11/7fffffefefff7f6f",
  "7fffffff5f6f7fdfffdfcf4f5f5fffff5f4f5fffffff7f5fdfef6fffffffffefefffefffffff7f7feg12/6",
  "ffffbf3f7ffffffff3bffffecffff8cfdf955fff93ff7g13/c89fdf9f1f5fc06fffeeefffaffffff23f7fa",
  "ebfff9ecfffa6fffff66f7fb73fffb73f7fc74f7f8ecfffce6f7f96ffff9e4f7ff7cffff66fff871fff8ee",
  "fffaeeg10/eaf7fffffff"]

/-- Packed bitset 6 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask6 : Nat := sunMask% [
  "g130/5fffff7g23/dg14/dffffffff7fffff7g27/eg16/dffdfffffffffbg11/efdffffffffdffdfffeg10",
  "/deg471/eg17/7fff7f57cg10/5g16/77fffff7g11/7ffffefeg15/efffffdfffffag12/7g10/cfff5g17/",
  "dfffff7ffffffffdffffb5ff7ffdffffefffffaffffff7ff7fffffffbg17/bg13/9fffffffffbfdg17/eg1",
  "1/cg15/bg11/bfbg117/ag11/eg29/9g41/afffffafffffafffffbg17/bfffff7fffff6g11/eg17/7g11/a",
  "g11/efffffag19/efffefffffffefdfffffdfffffffffbg29/eg11/ag23/efffbfbfffbfffffbg48/dg17/",
  "dfffffdg62/dg11/dfffffdfffffdg63/ef5ffdff5fffffffffbf7g11/7ff7ff7fffffff7feg11/bffff5g",
  "10/afffff37ff7g229/2g11/efff5f7fff7f3f1f5fffffffff7f7g11/7f7g13/9g29/bg117/7fffffffeff",
  "fff6f7fffffffdfeg15/5fffffffef5g15/6g23/7f7g33/bfffffcg10/7ffffd7ff7g19/bf1f5ff5ffffef",
  "efffag11/afbfffffeg11/6f7ff73g10/76f7g11/7ff7g17/7fffff73g11/eg13/7fffffff"]

/-- Packed bitset 7 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask7 : Nat := sunMask% [
  "g127/effffffff7g17/dfffffdg14/dfffffcg17/efffffeg11/8ffffag12/cffdfffffffbbg10/eeffdff",
  "ffffff8ffdg14/dffffbg18/bffffaeg221/9g11/bfffffeg11/ag23/9g23/afffffefffffbfffffbfffff",
  "affffbeg10/9fffffbdffdfbfffffbfffdfffffff9cffdf9fffffdcffffdfffffbeffffdfffff9g17/bfff",
  "fffeffff9g11/c7g10/7fff7f56g10/b7g16/77ff5f02g10/33ffffaefffffag10/bfffffdeffffbbg11/4",
  "ffdfb3ffffcfff5g13/baffdfbfff7fffff7ff8ffff95fffff8ffffeeg10/a2ff7g13/bfffffbfffffbg23",
  "/bg17/dg11/dfffffdg11/bg11/bg114/effff2affffafffff67g28/3efffffag10/77fffff7ffff66g10/",
  "bg11/aefffffeg22/7fffffeeg10/effffffeffffbeffff77ffff37ffffa6g10/eeffffaeg22/bbffffaaf",
  "f5ffeffdg31/5fffff57g14/df2g18/aff7fbbffff99ffffbbffff99g11/bg28/d9ffffdg11/cdffffddff",
  "ffbbg28/afffffafffffafffdfbfffffafffdfffffffbfffdfdfffdfffffdfffffdfafffffcfffffcfffff",
  "ag39/7fbfff5f3fffffffff7g11/7fffff7fbfffff7fffff7g11/7g11/bfffff3g228/bffff2g11/2fff7f",
  "3bff7fbbff7ffffffffeff7fffffff3fff7f7ffffffaffffaeg10/bag10/effffffbg28/bg17/bg11/bg17",
  "/bg11/bg11/bfffffbg138/3fffffeg11/7ffffd3g16/c8ffff9fff5fc0ffffeeffffag11/beg10/beffff",
  "f6ff7fb7g11/7ff7ffffffffeff7fb6ffffbeff7ffffffff6ffffb7ffffbeffffbeg11/eff7fffffff"]

/-- Packed bitset 8 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask8 : Nat := sunMask% [
  "88ffff66fff684fff000fff0f0fff144fff588fffff8fffb00fff854fff418ffff04fff0f0fff008fff022",
  "fff2a2ffff88fff8f0fff1c8ffff7ffff2cfffd840fff460ff5560ffd1e8ffd8c0ff504fff5850ff5050ff",
  "5050ffd1f0ffd0f1ff5577ff73e2ff7fccffd840fff198ffff6aff320ffff018ff9028ff119fff99c8ffda",
  "ccff544fff7c18ff1018fff0ffffffc8ff382aff322afff2aaffffaafffa08ff31aeffbf2fff3f44ff5f44",
  "ff5f20ff1f08ff1f8aff9f88g10/10ff1f10ff1f8fff9fffffff11ff9f22ffffe6ff7ffaff9f00ffbfc8ff",
  "bf62fff244fff050ff1074ff7d40ff11eaffbac0ff10d8ff9ad4ff1051ff19ffffffcffff045ff54e2ff32",
  "e2ff3fcfff9840ff3189ffbf22ff3f06ff1f02ff3f6cff5f00ffff98ffdf91ff1fffffff11ff1f10ff1ff0",
  "ff9fc1ff1f00ff1ffaff3fa2ff3f88ff9f00ff3f98ffbfb2ffb294ff9090ff90b0ff9191ff99dcffdcd0ff",
  "9091ff99dcfffcd0ff94b2ffb2dffff098ff98ffffffb2ffbfb8ff9890ffb199ffbf22ff3244ff540ffff0",
  "20ff1104ff9188fffa81ff10f0ff18ffffff54ff5400ffd0d1ff1f21ff1432ff32f2ff3f88ff9811ff3188",
  "ffbffaff3affffff00ff1061ff11ffffffbaffba8ffff400ff5836ff33ffff1000ff90d1ff11f0ff106aff",
  "32f3ff3fa9ff9888ffb9ffffff32ffb294ff9032ffb230ff9198ff9999ffb891ff9132ffbaf4ffd498ffd8",
  "5ffff5d0ff9010ff90ffffffb2ffbfbaffba18ffb388ffbfa2ff3204ff3001ff3f21ff7f40ff31fafffac0",
  "ff3288ffb832ff3a30ff3040ffb0f2ff338afff8aaffbaffff3ff8fff880ff71eeffff22ff3fffffff22ff",
  "7fffffff22ff3fabffbfbbff3f26ff3f32ff7f33ffff33ffbfe2ff3f22ff3f22ffffaefffffaffbf26ff3f",
  "88ffbf2eff3215ff311fff3120ff31c4ff758ffff8afff7400ff3810ff7f11ff7100ffb0c0ff3000ff302e",
  "ff32a2ff3g11/31caffbf22ff3f2eff10f2ff10eafff9ffffff8aff98f2ff14ffff1c1fff1856ff1002ff9",
  "2c6ff540fff10eeffbaa2ff3f8affd8a3ff3388ffbf22ffbf04ff9000ff1020ff1120ff5188ff9f80ff910",
  "0ff1850ff9011ff1088ff98c0ff31c1ff1022ff32a2ff3faaffba40ff31g108/88ffbffffffff6ff72ffff",
  "ff20ff31f3ff33ccffdc88ff9940ff181aff1010ff1000ff90e4fff444ff5f22ff32a6ff3f8afff8f0fff1",
  "g108/abffbf2aff3fffffff2aff3f2affff2bff3faaffbfaeff3f3fffbf3aff3f3bff3f2affbfeaff3f2af",
  "fbf2aff3feeff7fffffff3bff3f98ffbf22ff3a06ff1801ff1820ff1f00ff1988ff9c80ff9880ff383fff3",
  "f11ff9904ff99c4ff98ffffff3aff3affffff88ff988cffb98fffbf6fff7effffff4fff5f3fff198fff59f",
  "fffff8ffff88ffff89fffd93fff3b0fff98cfff18ffff182fff3aefff7f8fff9f3fffbbg108/88ffbf22ff",
  "3f24ff1010ff1020ff1148ff1599ffd991fff100fff8ffffff10ff3188fff8c8ff1400ff9032ff32aaffbf",
  "a8ff9810fff18fffbf22ff7244ff5c01ff10ffffff04ff1988ff9880ff1240fff852ff1010ff1400ff90c0",
  "ff9000ff102fffb6e6ff7f88ffb8fffffd"]

/-- Packed bitset 9 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask9 : Nat := sunMask% [
  "88ffff26fff604fff000fff0f0fff144fff588fffff8fffb00fff854fff410ffff04fff0f0fff000fff022",
  "fff2a2ffff88fff8f0fff1c8ffff7fff72cfffd840fff460ff5560ff51e8ffd8c0ff504fff5850ff5050ff",
  "5050ffd1f0ff50f1ff5577ff73e2ff7fccffd840fff198ffff2aff320ffff018ff1028ff119fff99c8ffda",
  "ccff544fff7c18ff1018fff0ffffffc8ff302aff322afff2aaffffaafffa08ff31aeffbf2fff3f44ff5f44",
  "ff5f20ff1f00ff1f8aff9f88g10/10ff1f10ff1f8fff9fffffff11ff1f22ffffe6ff7ffaff9f00ff3fc8ff",
  "bf62fff244fff050ff1074ff7540ff11eaffbac0ff10d8ff9a54ff1051ff11ffffffcffff045ff5462ff32",
  "e2ff3fcfff9840ff3189ffbf22ff3f06ff1f02ff3f64ff5f00ffff98ffdf91ff1fffffff11ff1f10ff1ff0",
  "ff9fc1ff1f00ff1ff2ff3fa2ff3f88ff9f00ff3f98ffbfb2ffb294ff9090ff90b0ff9191ff91dcffdcd0ff",
  "9091ff99dcfffcd0ff94b2ffb2dffff098ff98ffffffb2ffbfb8ff9890ffb199ffbf22ff3244ff540ffff0",
  "20ff1104ff1188fffa81ff10f0ff18ffffff54ff5400ffd0d1ff1f21ff1432ff32f2ff3f88ff9811ff3188",
  "ffbff2ff32ffffff00ff1021ff11ffffffbaffba8ffff400ff5836ff33ffff1000ff90d1ff11f0ff1062ff",
  "32f3ff3fa9ff9888ffb9ffffff32ffb214ff9032ffb230ff9198ff9999ffb891ff9132ffbaf4ffd498ffd8",
  "5ffff5d0ff9010ff90ffffffb2ffbfbaffba10ffb388ffbf22ff3204ff3001ff3f21ff7f40ff31fafffac0",
  "ff3288ffb832ff3230ff3040ffb0f2ff338afff8aaffbaffff3ff8fff800ff71eeffff22ff3fffffff22ff",
  "7fffffff22ff3fabffbfb3ff3f26ff3f32ff7f33ffff33ffbfe2ff3f22ff3f22ffffaefffffaffbf26ff3f",
  "88ffbf26ff3215ff311fff3120ff3144ff758ffff8afff7400ff3810ff7f11ff7100ffb0c0ff3000ff3026",
  "ff32a2ff3g11/318affbf22ff3f26ff10f2ff10aafff9ffffff8aff98f2ff14ffff1c1fff1056ff1002ff9",
  "2c6ff540fff10eeffbaa2ff3f8affd823ff3388ffbf22ff3f04ff1000ff1020ff1120ff5188ff9f80ff110",
  "0ff1850ff1011ff1088ff98c0ff3141ff1022ff32a2ff3faaffba40ff31g108/88ffbffffffff6ff72ffff",
  "ff20ff31f3ff33ccffdc88ff9940ff1812ff1010ff1000ff90e4fff444ff5f22ff32a6ff3f8afff8f0fff1",
  "g108/abffbf2aff3fffffff2aff3f2affff2bff3faaffbfaeff3f3fff3f3aff3f3bff3f2affbfeaff3f2af",
  "f3f2aff3feeff7fffffff3bff3f98ffbf22ff3a06ff1801ff1820ff1f00ff1988ff9c80ff1800ff383fff3",
  "f11ff1904ff99c4ff18ffffff32ff3affffff88ff988cffb98fffbf6fff7effffff4fff5f3fff190fff59f",
  "fffff8ffff88ffff89fffd93fff3b0fff98cfff18ffff182fff3aefff7f8fff9f3fff3bg108/88ffbf22ff",
  "3f24ff1010ff1020ff1140ff1599ffd991fff100fff8ffffff10ff3188fff8c0ff1400ff1032ff32aaffbf",
  "a8ff9810fff18fffbf22ff7244ff5401ff10ffffff04ff1188ff9880ff1240fff852ff1010ff1400ff90c0",
  "ff1000ff102fff36e6ff7f88ffb8fffff5"]

/-- Packed bitset 10 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask10 : Nat := sunMask% [
  "99fffff7fff79fffff75fff5f7fff7ffffffddfffffbfffbffffff77ffff1bffff55fffff5fff319fff1bb",
  "ffffbfffffddfffdfbffffcfffff7fffffcfffdff6fff762fff76fffd3ecfffecfffd64fff5a52ff52f7ff",
  "f650ffdbf5ffd3f9ff77fffffffaffffccffdefffffff8ffff6ffff78fffff1cffdf2aff779fffddccffde",
  "ccff54dfffff18ff5c1afff6ffffffddff7f2aff76effffeaafffffbffffaeg113/dg11/5fffff5ff51f7f",
  "f7ff3ff51fffffff5ffd9fbfffbfdffd9fbfff9g13/dff75fbfffffbffffffffddfbfffbcfffffefffffce",
  "ffffdeg10/ceffffdeffffdg11/dfffffdeg10/dfffffdefffffeffffeeffffceffffeeffff9affffb6fff",
  "396ffffb6ffd1b2fff3b3ffd9deffdcd3ffd19fffd9defffcd2fff4b2fffbdffff39ffff9g12/bfffdabaf",
  "ffb9g11/c6ffdfffffff2fff7356fff5cffffebffff3feffdcfffffff6ff5403fff9ffffff23ff76bafffe",
  "faffff8fffdcbbfffb88fffffffffbfffffff5fff5e3ff73g12/cffff4a0ff58bfff7bffff50f0ffd9d5ff",
  "f3f4ff70eefffefbffffa9ffd8g12/befffb9fffffbefffbbefffb9bfff9fdfffe99fffdfffffffcfffc9a",
  "fff8ffffffddfffb98g10/bag10/bbfffbf8fffff6fffff4ff7ff5ff7ff3ff7ffaff7ffefffff0ff7ff8ff",
  "fff2ff7ff3fffff0fffff7ff7ffag23/affffeeffff66g10/66g16/eg11/66g10/73ffff77fffff7ffff66",
  "ffffebffffeeg10/eefffffefffffefffff7fffffffff3fefffbf6fff7fffffefffff6f6fffff6fffff7ff",
  "f3f7fffbf7fff3fffffffefffefeg16/eaffff37ffffaeff5ffeffdbg12/ceffdcf3ff54ffff5f1fff5856",
  "ffd80fffdfd7ff572fff78ffffffaaffff8affdabbfffb88ffff26ffff84ffff27ff7f22ffff66ff7fffff",
  "ffc4ffff20ffff51ffff57ff7f88ffffd5ff7fd1ff7fbaffffaafffffaffffeag112/bg15/7fffffff3fff",
  "7fffff7fffffdfbfffdfffffffbfff5f3fff5f3fffdfffffff7fff7fffffffbfffffbg228/8ffff2ffffbe",
  "effff0dff5f2fff7f8aff59ddffdfccffdc88ff7a3fff7f1bffd98cffd9ddfffbffffffbag10/8fffdcfff",
  "ffbafffff6g11/6fffff3ffffbaffffbffffffaffffaaffffabffffb3ffffb2ffffbfffffbfffffaaffffe",
  "efffffafffffbg113/aaffff26g11/4ff5322fff35eff77fdffdf95fff302fffag12/c8fffbddff5f00fff",
  "2bafffeaffffff8ffdabafffbcfffffaefffbc6ff5f17ff51ffffff06ff59cefffc8eff5246fffc56ff501",
  "6ff5cf6ffd9d7ffd38efff8ag12/efff8ffffff"]

/-- Packed bitset 11 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask11 : Nat := sunMask% [
  "g124/dffeg14/dffcffffffffdfffffdffeff5ffffffffdfffffdfffffdg11/efffffcg11/8ffffeg12/cf",
  "fdfffffffbfffdfecffdfeeffdffffffff8ffdfbag11/dffffafffffeg12/bffffaeg239/eg11/efffffeg",
  "23/eg23/eg11/efffffeffffbeg10/9effffbeffdfffffffbfffdfffffffdfffdf9fffdfdeffffdeffffbe",
  "g10/9g17/bfffdfbeg16/c7g16/dfffffcfffffbg18/6ff5f03g10/23ffffbefffffag10/bbffffeeg17/5",
  "g28/aaff5fbfff7fffff7ff8ffffd5g10/eeg10/afffdg13/bfffffbfffffbeg11/bfffffdffffbbg16/9a",
  "g10/ddffffdcg10/bag10/bbfffffag11/7ff7fffff7ffffffffeff7ffefffffaff7ffafffffaff7ff3fff",
  "ff3ffffffff7ffag23/affffeeffff66g10/67g16/eg11/66g10/73ffff77fffff7g28/eefffffeg29/eg1",
  "7/efffffefffff7fffff7fffff7g11/efffffeg16/eeffffb7ffffaeff7ffeffdg13/cefffff3ff5ffffff",
  "f1fff7f56ffff2fffffffffdf2g17/8affdfbbffffa8ffffbfffffbcffffag30/affffd9ffffdfffff99g1",
  "0/ddffffbafffffeg140/7g17/7fffffdg13/bfffff3g17/7g11/bfffffbg228/affff2g11/2fff7ffffff",
  "fbbff7fffffffeeg10/3fff7f7ffffffeg16/bag10/eg17/6g11/6g23/afffffefffffbg11/ag17/afffff",
  "efffffefffffbg120/6g22/defffffdffdf95ffffd3g16/ccffffddff5f80fffffeffffag11/bag10/beff",
  "fff6ffff37g10/36ff7ffefffffeff7ff6ffff7eff7ff7fffff6fffff7ffffbeffffbg12/eg10/"]

/-- Packed bitset 12 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask12 : Nat := sunMask% [
  "g120/dfffdg17/dg11/deffff5b7fff5ffffffe5ffffffdfffbg13/affffdcffdffffffff8g20/dg11/ddf",
  "dffdffcff54fffffffbff5ffffff6fffffffdg15/eg127/dg11/5ffffffff5bg19/7fffbfffffbffffd9ff",
  "fff9g34/ddg125/bdg21/dfffffffdfffd9ffffd9dffffcdffffcg12/dg21/dffffffbg12/d7ffdg13/dg1",
  "0/efffff3g13/eff545g18/afffefag11/bfffbfbfffffffffbg35/effff7bffff7ffffffag11/bfffffff",
  "efffeg11/bg13/eg23/bfffffdfffff9g11/efffffag11/dg17/ag11/bg20/7fffff7g11/7g11/7g62/eff",
  "fffeg10/7g41/7fffff7g48/eg23/efff7g11/6fffffffefffffffff3g11/bfffffffefffefeg17/afffff",
  "7ffffffff7fffffdg20/3ff5fffffffdfffff5effdf7g11/7g12/affffdfffdffbfffffag11/6g41/bg29/",
  "afffffafffffag134/7g23/dg17/5fffffdfffffdfffffff7g256/bffffff7fff7g11/7bg11/effffff7ff",
  "f7f7ffffbg11/bg247/bg28/5ffffffdffdfd5fff3g18/dfffffddffffdffffffbg17/bfffbg108/"]

/-- Packed bitset 13 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask13 : Nat := sunMask% [
  "fffffff7ffffdffffb71fffbg13/dg16/5g11/5ffffbf9fffbfffffffbfffbffffffd9fffbfbffffccg10/",
  "cfffde46fffcfffffffcffddfffffff5ff5dffff5d5fff7dffffff5ffffdfdffdffffffff7ff7fefff7fff",
  "ffdffffffff8fffffeffbbfffff3f9ff99g10/d9fdffdffcff54ffff7dg19/9ffbffffffffafff2fag11/e",
  "ffb9g10/7ff5ffdg26/9g26/dfffffff7fffff73g11/bffdffbffbfccfffff6fffbc4fff6d4ff1ag12/eef",
  "ffff6ff9affff9bfeff10g12/dffffbcfffffe6fff2e7ff7fcfff98eeffbg217/dfffbfffffffc6ffdf5g1",
  "1/5fffdfefffffdg23/4g18/2ff3ff2ffbffaff9g11/bffffffbffffffebfffeg18/effffeffff7bfeff7f",
  "ffffff7fffbbfbffbbffffff6aff3af3ff3fefffbag24/7g59/7g33/bfffff3fffff3fffff3g11/7g11/3f",
  "ffffbfffff3g17/bg11/bfffff3g13/eefffffeffbfffffff66ff7g13/eg17/7aff7fffffff7ffffffbffb",
  "g14/efffffaffbfeeffbffffffffeffbbfdffbbg13/efffdg11/effffb9feg14/b9g13/efffafeffbg12/9",
  "eaffbff6ff3fffff3ffaff9g13/effffff6ff1fffff1fdfff9fffffff6fffbfffffff6fffffffffbfe2fff",
  "fffffdffbffbfefffbfffffffeffff6effffeg11/3eg10/7ffffbbffffb2ffffffefffbbffffbfffffffef",
  "ffbaefffbfeffffaefffbbg124/77g16/77ffffddfffffdg10/55g10/d5ffffff7fffff7fff77ffff7ffff",
  "ffdg226/bfffff7bffff7fffff3bg10/7bg10/bbffff3bffffbg11/bbfffffbg10/3bg10/bg224/bffbfff",
  "ffbffffffff9ff99ffffffd9ffdffdffddd9fff9g18/dffffdd9ffffdffffffbffbbfbffbff9ffb9dbfff9",
  "dffffffefffbcefffe4ffffcffffff6efff9eefffceafff2fffff97afffaffffffefffffdbffff4fffff6f",
  "fff6e6ffffcbfff8fffffd"]

/-- Packed bitset 14 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask14 : Nat := sunMask% [
  "g109/cg10/dfffdfdffffdg10/ddfffffffdffddffff5d5fff7dffffff5ffffdg28/dg14/effbbg10/9g11",
  "/d9fdffdffcff54g25/9ffbffffffffbfffbfag14/b9g109/dfffff7fffbfdffffffff9bg22/dbfffffbff",
  "ff11g29/bg10/9fffffbg229/dg17/dg11/dg23/5g18/bffbffafffffaffbg11/bg47/7fffff7g14/bffbg",
  "14/bffffffffbg119/bfffff3fffff3fffffbg11/7g17/bg23/bg11/bg20/effffffffbg43/7ag10/7ffff",
  "ffbffbg23/bg14/effbfffffbg14/eg15/effffbbfeg14/bbg19/eg17/afffff7ff3g11/9g20/6ff5fffff",
  "ffdfff9g19/7g12/affffffffdffbffbg53/bg17/bg161/7g17/7fffffdg17/5g11/dfffffff7g249/bfff",
  "ff7bg11/bg10/7bg11/bffffbbffffbg11/bbfffffbg10/bg11/bg224/bg21/9ffffffdbffdffdffddddff",
  "f9g18/dffffdd9ffffdffffffbfffbg12/dbfff9fffffffefffbfeffffdffffdffffff7efff9g11/2fffff",
  "d7efffag12/dfffffdg22/9ffffff"]

/-- Packed bitset 15 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask15 : Nat := sunMask% [
  "g223/eg27/9fdfffffcff74ffff7g20/9g11/bg20/bbg10/7ffdg89/bfffffcfffff6fffffcfff7g19/eff",
  "fffffffefffffbfefffcg17/bfffffff7fff7g10/bffeffbg283/7g18/7ff7ffffffffaffbg11/bg50/eff",
  "7g26/bff3g131/bfffff7fffffbg17/7g41/bg32/eg52/7aff7fffffff7ffffffbffbg23/bg20/dffbbg13",
  "/efffdg11/effffb9feg14/b9g35/bg10/7g35/7fffff7g59/bg47/bg23/bg155/7g17/77fffffdfffffdg",
  "10/75g11/5g16/77g11/dg232/7fffff7g17/7bg10/bfffffbbg16/bbfffffbg10/3g11/bg224/bg29/dff",
  "fffdfffffdg29/dg11/bg17/bfffbg47/7fffff9fbg28/7g12/bg10/"]

/-- Packed bitset 16 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask16 : Nat := sunMask% [
  "88ffcb22ff8a28ff4f35ff1bfdff7f88ff8a45ff4ef0ff4a02ff0a32ff2a00ff0a00fffaf4ff0accffcf61",
  "fffbc3ffff00ff0a88ff8afffffff91d1bf91b17fffffff91933f93f13f91913fddfdffb1f93f91f1ff99d",
  "1ff9f9f3fd193bfd5d57f93917fbbbfbf9391fff991ff8888fff8c8ffaaaaffd999ff9f9bff8888ff8888f",
  "f98fcffb9f9ff88f8ff8cccff8f8fffccccffccdcfffaaaffa98fff8b88ff8f8ef8fa8032ffc036ffc677f",
  "fd57ffb9331fbb13ffacf3afa8430fbf031fafff4fec670ff8f30fa883cffdcf4fa8038ffcfb0fac032fbe",
  "03g109/1191ff20c4af8080ef5191ff5fd7ff00883f00802f04843f21f0af0ff02f4ec46f4fef6f62bf2f6",
  "4d47f43803f31dfbf139f3f09802a62ff2241cf22c08f6bd99fb351bf3ac88fa2508f2a428f22f3ff3340f",
  "f2248ef226fff2644cff664df7g12/2f28f2fc98fae4cc56ecccde6dccff7fddf77ddd7744cc56ccecdee4",
  "cf76ffffff54cfd644fc56fffcf646cc7f77fff744ecf6e6feffffffff4cdcd6821882201c82ffffff359f",
  "133119f308180g13/8a9f8a311f02109f2200f8f215191744ff47c8b88a8218ff103812ffffff8f88aaaff",
  "ceaafafaebf99bbffffffff89aaafaaaaaf88efafffaeffffff8f8faacff8fa8f88eacfcdefdffdffaf98f",
  "abfafba8f98ab88fc0aa01c02b91f17b55917b11933801802801802a018428a3f02981f42809cf2c4fcf69",
  "41802ccddcfdcf88a9a19fa81f80291991380f80f24fc0228f90675fd5731f93311f91300f8fae4fc460af",
  "f1310ff02ffffff44fff604f80244ff4740f9028ffafa00f84204fa22880882ffffff28f986351b93f999b",
  "b00f886000f82a008e28e9f8f988f8a008c8200f8f206088a444dc7622aa28658faf82f824fdde6c24cf22",
  "20c022a0c06373d53bf9fbb131f53420c02ab8eca031f0f1a0f0f46cc46ffffff1e0c824f4d4766fe22821",
  "cfaf22c0222be228f480221fc02f95886bdf99b315bf3ffffff014f02fffffff75f02114f0205cc0311f9f",
  "3054c02454d57456cf68758faf16a02ffffff8f98022f8c0f2faa2ebf9d1b3f99330f8a02afae32af88420",
  "f9f021fff428f8c020ffaf20fff025fff574fec66bf98fb2faaf22f9822a82c06280c06280c0f3d1d173f3",
  "ff7081f06080c4ffa2e660a3f26ffffff0f8f0628fdf60e1c164c4f47ffffff8a1cfe28ac0608bc06g108/",
  "9f0f02f00f82f88f8effffff351f330f0ff2511f13a00f46161f02100f1a888ffa00fff2044f02444f5f48",
  "2f0282fffa44ff46f09f068f0802af8c8a6f08067fdd5f3f1f331f0902ff180fff0842ffffff1f0f060fcc",
  "02fff8f21f1f33ffffff5f280f8f19ff4f6c464f9802f008f2300cf27828f63519f33119f3ffffff1038ff",
  "b488f25e5ff69cfffa109cf25ffcf69519f3555df7522ff29218fad46cf61099f68888ce206cc22808f635",
  "19533199ff0408f71159d3aa88cf135ff3102f4a008c4203faf2044842f54d4740284a82f8fa003842f098",
  "f2a00806g12/373b3f71193744cc4e000a06a2aa67421f26fffffff88cce48f8ff1408064c4d47446cc682",
  "18fe8fb88e029806a22a22322f62fa2a26b73b33333bb3f22a22222a2ba22a62333f33322f22ffffffa2fa",
  "f2362a22666f67623aafa2fafa222a22ffffff"]

/-- Packed bitset 17 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask17 : Nat := sunMask% [
  "80ff0b20ff0a28ff0f35ff1bf5ff7f88ff8a45ff4ef0ff4a02ff0a10ff2a00ff0a00fffaf4ff0accffcf41",
  "fffb83ffff00ff0a88ff8afffffff91d13f91917fffffff91933f91f13f91913fddfdffb1f13f91f1ff99d",
  "1ff9f9f3fd1933fd5d57f93913fb19fbf9391fff991ff8888fff8c8ffaaaaffd999ff9f9bff8888ff8888f",
  "f98fcffb9f9ff88f8ff88c8ff8f8fffccccffccdcfffaaaffa98fff8b88ff8f8af8fa8032ffc036ffc477f",
  "fd57ffb9331fb913ffa8f3afa8430fbf031fafff4fec670ff8f30fa803cffdcf4fa8038ff8fb0fa8030fb8",
  "03g109/1191ff00c02f80806f5191ff5fd77f00803f00802f00843f21f02f0ff02f4cc46f4fcf6f62bf2f4",
  "4d47f03803f319fbf139f3f09802a62ff2241cf22c08f6bd99fb3519f3ac88fa2508f2a408f22f3ff3340f",
  "f2248cf224fff2644cff644df7g12/2f28f2fc98fac4cc56ecccde6dcc5f7fddf775dd7744cc56ccccdee4",
  "cf76ffffff54cf5644fc56fffcf644cc7f77fff744ecf6e6feffffffff44dc56801802201c02ffffff351f",
  "133119f300180g13/8a9f8a111f02109f2200f8f215191344ff47c8b88a8218ff103812ffffff8f88aaaff",
  "caaafafaebf99bbffffffff89aaafaaaaaf88efafbfaaffffff8f8faa8ff8fa8f88aacfcdefdffdff8f98f",
  "abfafba8f98ab80f802a01c02b91f17b51913b11933801802801802a01842821f02901f02809cf2c4fcf69",
  "41802ccddcfd8b88a9219fa81f80291991380f80f20fc0228f90675fd5731f93311f91300f8f2e4fc4602f",
  "f1310ff02ffffff44fff604f80244fd4740f9028ff8fa00f80200f822800882ffffff28f986351993b999b",
  "b00f882000f82a008e28a9f8f988f8a008c8200f8f2040882444dc7622aa28218faf02f824fdde6820cf22",
  "20c022a0c06371d13bb9fbb131d13020c02ab8cca031f0f120f0f46cc46ffffff160c024f4d4762fe22821",
  "cfaf22c0222be228f480221fc02f95806bdf99b3159f3ffffff014f02fffffff35f02114f0201cc0311f9f",
  "3054802454d57456cf68358faf16802ffffff8f98022f8c0f2faa263f99133f99330f88022faa32af88420",
  "f9f021fff020f8c020ff8f20fff025ffd574fec669f98fb0fa8f20f9822880c06280c06280c0f3d1d173f3",
  "ff7081f06080c0ffa2e660a1f26ffffff0f8f0608fdf60c1c164c4f47ffffff8a1cfe082c06089c06g108/",
  "9f0f02f00f02f88f8effffff311f330f0ff2111f13a00f42121f02100f12888ffa00fff2040f02444f5f40",
  "2f0282fffa44ff46f09f028f0802af8c8a2f08067f5d5f3f1f331f0902ff180fff0842ffffff1f0f020f8c",
  "02fff8f21f1f33ffffff5f280f8f19fb4f6c460f9802f008f2300cf23808f63519f33119f3ffffff1018ff",
  "b008f2565ff698fffa109cf25ffcf61519f3555df7502ff29218fa546cf61099f28888ca200c422808f635",
  "195331197f0008f3111953a888cf131ff3100f42008c4201f8f2040842f54d4740284282f8fa003842f098",
  "f2800806g12/373b3f311937444c46000806a22a67021f26fffffff88c8e00f8ff140806444d47446c4682",
  "18fe8fb88e009806a22a22322f22fa2a26373b33333b33f22a22222a23a22a62333f33322f22ffffff22fa",
  "f2362a22666f67623a2fa2fafa222a22ffffff"]

/-- Packed bitset 18 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask18 : Nat := sunMask% [
  "g122/dfdfffffffff3973ff7f73g14/9fdg11/7ffffdffff1d7fff5d5g10/bfffffbffffdd5fffbfdfffff",
  "ffffebeffff9dffffdffff8fefffffffffafffff9fdfffcfcfffeg11/cdefffcfcfffebg11/befffffefbf",
  "fffbeffeeffffceffffddffffbffbfffdfffffffeffffbg12/efffeffffdffaffdcffffdcffffeefeffdff",
  "ffffefefffcg113/dffffeeaff7aefff7f7fffff7fff5fc3ffffffff7f7fff7ffaffff4ffffe67fffeffff",
  "7bffffdd57fffee7fffdfbffffffffdff6g112/dfeffffe6fefffffffff7fff775fcf76ffffffeffffefff",
  "fffffcff76ffff6ffffffcfcffffffff76feff6eg11/cfdffe9fffdfaffeg17/9ffffff4g13/bfffdfffff",
  "6fffff6fdffcff9ff95fffffffeffeef8ffffffffb7fffffff9fbffbffffffbfefefbfb9g10/bfeaffffff",
  "bfbfffffffeeffffffefefefdffcffafabefffedefffffffaff8fabfffffcffceg15/7f77ff7f7fff7f77e",
  "f7fe7g14/7fe7ffffffeffef7fffeffff7f6fffffeffffeefffffffefff67fffff7ffffff6ffeee6fff67f",
  "fffff7ff97f5fff77ffffffefff767fff77ffff7fffffffdg15/7fffffffcffaffeffbffefffeeg27/dfbg",
  "29/efffef6fffdfffffdg11/ef6fffcfbfffffefffdf6dffffbeffeeeafffcfbffddg35/efeffeefffffff",
  "9ffdcffffddfffffffeffcfeffffeeffffffdfffdfbg11/bfffdfbffbg30/5feffeefdfffffffff4fffff5",
  "feffefffffaffffffefffffffffbfdffffeefffefefffbfffffb9ffffbg17/bfeaffffdfffefeeg10/cfff",
  "ffffffeefefff8fffffbfffffceeffbfffaffffeefefffbfbfffffffffdffffeffffffffbffebfbffeg20/",
  "bfffffeg14/efffffecffffeg118/e6ffcfcfffffff7f5ff76f6ff6ffffffef6f767f5f57ff5f5fffffffd",
  "fffff4fffcfff4f5f6f6ff6ffffff6fff66ffdff6bfbfdffffffb6f5fc7ffff5f3f1f7b3f3f5bffffffff2",
  "f73g10/6f6ffff7ffffff7f3fffffffff7f6fefafffff6fff776ffff7g108/9fbfdf3ffff33fc8ffff995f",
  "3ffdff9ffff7ffffffbfafff3fdfffffef4effee76ffffffdfcd5fffcd477feeefdff8fafffbe6ffdcf6bf",
  "ffdg13/bg10/7fffffeg11/7g18/dffeg11/dc7effee6affffeaffbefcffcc6g108/"]

/-- Packed bitset 19 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask19 : Nat := sunMask% [
  "g134/3fffff7g19/dg27/5fdg21/dfdfffbg47/bg11/eg17/eg43/eg17/dg41/dg11/eg131/dfffffffff7",
  "fffff7g59/dfdfffffeg15/dg115/dg19/7fffff7g11/eg17/6g23/efeg15/cfdfff9fffffbg27/dg17/dg",
  "19/bfffdfffffffeg23/9fbg13/efbg23/bfffffffffefffffffefffeg17/eg13/bfffffcg129/eg215/df",
  "bg45/eg17/dg17/eg13/bg11/bg41/efffeg17/dg17/efffffffffbfdg15/bfffffbg23/bfefffffffffef",
  "eg11/dfffffffffeg23/bg15/bfbfffffffffdg19/bg51/dg137/7g23/7g33/dfeg23/bfbg11/5fdg15/7f",
  "dfffffffff7g15/eg25/efeg13/eg113/9fffff3g13/bfffbg23/3fdg11/eg13/dg11/eg11/efffdg85/df",
  "efffefffffffafffefdfffdg109/"]

/-- Packed bitset 20 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask20 : Nat := sunMask% [
  "g160/dg53/dfffbfdfffffffffefeg15/efeg17/dfffefffffeg11/efefffefeg23/efbfffffefffefffff",
  "efffffdfffffffbfffdfffffffeg17/efffefffffffefffcg11/efeg11/efffcg113/dfffffffff7fffff7",
  "g11/7g11/7g35/dg23/dg115/dfefffffffefffffffff7fffff7fefffffffffeg13/efff6g11/cfcffffff",
  "fffefefffeg11/cfdfff9fffdfag27/cg17/dfffffefffffffdfffff9fffdfffffffefffefag17/9g13/ef",
  "efbfbg21/bfffffffffefffffffefefefffffffefefffffefefffffffag11/cg119/eg23/dg11/eg23/dg2",
  "3/eg11/efffeg125/dfffffdg91/bg11/bfffdg37/efffefdg33/eg11/dfffffefffeg37/efffffffffefe",
  "g11/cfffffffffeg19/efffbg15/bfbg53/bg249/bfffdg17/df7fffff3f7fdfffffffff7g13/ef6g13/bg",
  "13/efag11/eg135/dg35/eg17/dg11/eg11/eg73/dg17/efffefafffffafffefcfffcg109/"]

/-- Packed bitset 21 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask21 : Nat := sunMask% [
  "g134/7g53/5fdg21/dfdg33/dg17/9g29/dg37/efffffeg17/dg37/bg15/eg137/eg77/eg15/dg183/dg13",
  "/eg15/dfdfffffffffbg27/dg13/bfffdg19/9g17/bg339/eg127/bg63/dg31/bg11/bg45/eg17/dg35/ef",
  "ffffffffbg29/bfefffffffffefeg21/eg51/dg195/efffdfefffffff7f7fffff7g17/dg29/7fdfff6ffff",
  "fffff7fffffffdg17/5fefffffffff7fffffffdg51/efeg253/bg63/dfffffefbfffffbg119/"]

/-- Packed bitset 22 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask22 : Nat := sunMask% [
  "g122/dg11/7b73fffffbg38/1f7g16/bfffffbffffdfdg16/bffffffdfffffffffdg19/dfffdfdg15/dg12",
  "/bg11/bg14/effeeffffeefffffdffffbffbfffdfffffffeffffbg24/ag14/eefeg11/efffcg118/efffff",
  "bg42/dg10/eg17/eg16/dg117/effffeg18/5fcf76ffffffeffffeffffffffcff7effffeffffffcfcfffff",
  "ffffefeff6eg11/cfdffeffffffeg27/4g17/dfffff7fffffefdfffffdfff7g13/efffffffff7g129/7fff",
  "ff7fffff7f77ff7feg17/eg16/eg17/eeg11/77g12/6ffeg14/7ffbff7fff77ffffffefff767fffffffff7",
  "g31/effaffffffffefffeeg29/bg29/efffffeg27/eg36/dg49/dg41/bg11/bfffdfbg33/dfefffefdg20/",
  "efffffag24/efffeg12/bg24/efffffdfffefeeg10/efffffffffeefefffafffffbg22/eg15/dffffeg17/",
  "eg41/efffffeeffffeg118/eeffffefffffff7ffff76ffff6ffffffefff76ffffdg13/dg22/effffff6fff",
  "76fffffeg16/efffff5fff5f7fff7f5fffffffff7f77g10/7feg29/efffffefff77eg128/eg71/efffffag",
  "43/7fffffeg11/7g18/dg17/effee6eg11/eg113/"]

/-- Packed bitset 23 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask23 : Nat := sunMask% [
  "g118/dff99f5ffffffff9db73ffffdbffffffffdffffffffbffdf5ff99f5ff9fffffd9f7ffffffffbfb7ff",
  "bfbfbf9fbfffffffffbbbffffffdffffffffdfbdff9fbfffb9g10/9dfdffbffdff99fdff9dfdffbfbfffdd",
  "g12/bfffffffff9fbdffdffffffaa73effec7fffe6f7fff5fffbb73bfbfdfffffffafbff3bfffdb7feffff",
  "fffff2ffaff2faaffffffff6ffa67effeffffffffafbecbg109/99bfffffeffffbbfff7g11/28g16/3ffff",
  "f8fffff4effff4fefff6ebfffffffff6fafffbfffff1fffff89g112/ecedfeffede6fceffffffff7fff775",
  "6cf56ffffffe7cff6ffffffdfcfde46fe56fffeffefceffffffff66eff6eefeffffffffcfdedefedfcfeff",
  "fcffffffff5dfdff5dfffcedf5g14/effcfffff7fd5df6fccffffd5ff5fffffffeeffeg11/7g10/eefaffe",
  "efbfbfffbfbbg10/9ffaffffffbf9fffffffeeffffff8fafeacffaff8f8aeag12/bffaffffffff9f9bfbfa",
  "fe6ffffffffbff7ff7fb7ff3bb77f6ff76fffffff2ff76faffeeffff67fbbefff6fefff6ba6ffffffffefa",
  "eefafbfefbfa6efbbbfffaff4f2ffeda28fb6f75ff5f39fbg14/e4ff561fff7358ff5fffffff47ffff1ffb",
  "53g12/affafa8ffacfaeffeafaaaeg13/3fbffffbbbfbaafff6ffffffaaaffffeffefbaafea22aee222fef",
  "faeaafaffffff66eee6aefafbg13/bdff3bffff33b9f7fffffdfffffff139fffffffffbbffdbffffff1f9f",
  "ff57df57ffffff5f9fd3g19/7ff5fbbbffbfffa4f3fffdffbfbffbdfbdfb1fbg21/7ffcf19ff5f05fe4f11",
  "fbff45feffffffff77fefffffafffffa5fffffffffdbdfefffcfefefefffdfffffdbffcfcfdfffffffffdf",
  "dfdfffcfdfffcecfceceeffaffefffceffffffefeeeefffaffeffafeffdaeff9ae5fffffff6dce5fbdbf5f",
  "3fbfff4b9f5ffffffffbef7f1bff7fffffff0fff5f6fffff5f9f5g13/abfeff29fedfabbeg220/de47effe",
  "fe6ffe6f7fdf5f7fdf775fdf57ffffffffdf56ffffff5fdf6f4ffe46fffeff5fdf77ffffff7ffe6fffffff",
  "6ffe7effdefefffff3fffef6fffaffbffbffbffbf3g12/bffff2dffff69ffffa9ffef3ffffff9ffffbg11/",
  "7fffefedffffebffbg12/dffffefffffb5ffffbg18/dffffffbffff4g10/bfffffae2fffffffffa6efffef",
  "efffaeefffafafaaa67g12/b7bb7ff19bf7d6cffeffffffb7bf77d2ff66g12/c8ffff9f9a5fffffffe6eee",
  "6abfaffffffff8a9acefeaff7ffffe2feef6ff7bffff7fff3f6af72fffffffeaf72f7fff3feaf62fffffff",
  "6fffff6bfe2fffffff6ffeffffffff7ff7fffffff"]

/-- Packed bitset 24 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask24 : Nat := sunMask% [
  "g136/7g35/7g11/7g33/bg19/dfffffffffdg19/dfffdfdfffdg11/dg251/bg29/cg29/eg11/eg143/efdf",
  "efffffefefffffffff7fff7f5fcg25/df4fff5fffffffefcfffffffffefeg15/efffffffffcfeg23/efff5",
  "g17/cfffff7fdfff7fcfffffdfff5fffffffefffeg11/7g11/efffffffbfffffbfbg11/dfffffffffbffff",
  "fffffefffffffcfefefffffffefcfeg13/bg131/2fffff2g11/3g17/efff7f3fff7fffff7fffffff4g23/a",
  "fffffafffffefffeg19/bg41/6fffff6fffffag11/efffffag29/bfffffffffdg37/dfffdg11/dg35/cfbg",
  "11/bfffdg35/dfcfffcfdg45/dfffffefffffeg35/cfffffcfffffcg41/efffafdfffffffffef5fbfbf5ff",
  "fffffefff7g11/7fffff7fffffffcfffffefffffffbf5g19/bg231/cfeg15/5f7fff7f7fdf5g11/7ffffff",
  "fffdf6f6fffcg23/efffffffeg141/7g35/4g17/eg11/eg11/efffffffffafeg21/bfffffcg33/cg17/efe",
  "fefag11/efffefffag11/efffffbg11/ef7g11/7g27/bg13/eg11/7fffffff"]

/-- Packed bitset 25 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask25 : Nat := sunMask% [
  "g121/9ffdffffffffbfb7bg23/bffff5ffffffff9fffffdff7g10/bfffbfbfffbfbfffffffffbbbg15/dff",
  "dffffffffb9g10/ddfdffbfffff9ffdffbdg10/ddg12/bfffffffffbfbg225/ddbg15/7g11/68g16/7ffff",
  "fdfffff6eg11/ebfffffffffefefffffffff7fffffebg117/effefeeg11/7fff77d6dff6fffffff7dg15/7",
  "6ff56fffeg14/e6fff6fffeg15/effffeg12/5ffdfffffffefff7g14/effdfffff7fdfdf7fecffffd5ff7f",
  "ffffffeeg14/7g13/afffffbfffffbfbg11/9fffffffffbfdffffffffeffffffafaffaffffffcf8afag12/",
  "bffaffffffffbfbbfbfaff7ffffffffbff7ff7ff7ffbbbfffeff7ffffffff2ff7ffag11/bbffff7fefff6b",
  "a7g10/afffbfbfffbfa7fffbbfffaffff6ffffaefffff75g28/5fffff7ag10/4fffffdffbf3g21/affffff",
  "fbfaag22/bbbfbeefff7ffffffeffffffeffffbeeffa23aef237ffffaeabfaffffff66eef6bffag15/bfff",
  "fbfffffbbff7fffffdg31/5f9fff57df57ffffffff9fd3g19/7ff7fbbbffbffff7fbffffffbffffbdfffff",
  "3fbg21/7ffff59ff7f4fff7f99g25/bfffffb7g13/efffffeg14/bffcfffdg11/dfdfffdfdfffdeeffedee",
  "ffeffeffffeffffffeffefffffeffeffafffffaffffff7fffffffefef7fbfff5f3fbfffffbg13/7fffff7f",
  "ffffff2fffff6g23/affeff2ffefffffeg224/effefeffffff7fff7f7fff777fff77g10/7fffffff7fff7f",
  "7ffff7g11/7ffffff7g11/effffefffeg11/ef7g12/bffbf3g12/bg10/ebffffbfffefbffffffbffffbg11",
  "/7g12/bffbg111/aab7g20/3bbffd6cffefffffff7ffffd3g16/ccffff9f9f5fffffffe6eef6affaffffff",
  "ffbabafffeaffffffff2feeffff7bffff7fff3f6af7efffffffeff7ff7fffbfeaf72fffffff6fffff6bff2",
  "g22/7fffffff"]

/-- Packed bitset 26 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask26 : Nat := sunMask% [
  "g166/7fffbg11/bf7g16/bg16/bg19/dfffffffffdg19/dfffdfdfffdg50/bfffeffffffefffffdg11/dg1",
  "2/bffffdbg21/eg12/eg17/cg111/bffffffeg22/cg29/eg11/eg29/dg122/effcg17/cffeg11/efffffff",
  "fcfdfffffdeffffffffeg11/eff6g14/dffeffffcg17/dg29/cfffff7fffffeg11/7g11/eg11/7g11/eg15",
  "/bg11/dffeffffffffbfffffffeeffffffffafebffffffffaeeg16/ag10/dg55/eeg34/eefffffeffff7eg",
  "15/efag46/7g34/afag10/eeg59/efffffafffffffffeg13/6fffeg36/dg41/dg47/cg17/dg35/dfffffcg",
  "28/ag18/dfffffffffefefffdg11/dg19/efffffdfffcfceg10/efffffffffefeeg14/dfffffag11/eg59/",
  "bg18/eg234/cffffeffffffefffff5g11/dg11/77g10/6fffffcg35/7g173/4g17/eg11/eefffefefffffe",
  "fffffeffffeg30/eg11/7g40/e6g20/effffffff2ffeg17/effeg10/72fffff3g34/eg11/7fffffff"]

/-- Packed bitset 27 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask27 : Nat := sunMask% [
  "g122/bg19/dg18/bffffdfffffdfffffffffbg18/bg16/bbg18/dfffffffffdg19/dfffffdfffdfdg35/dg",
  "225/bbg10/bg17/cg29/eg11/eg29/9g125/dg17/dfdg12/7g10/dfffffdg24/7g14/dfffffffcg17/dg29",
  "/cfffff7fffffeg11/7g11/eg11/7g21/bfffffbg11/dg19/eeffffffffafeaffffffffafeag52/7g24/7f",
  "fffefffff67ffbg25/eg11/7fffbfffffffcffffefag46/7g34/afeffffdg11/eg39/bfffffffefffefeef",
  "fafeaffffffffaefag46/7fffffdg41/dg35/dg10/bg18/dg35/dfffffcg28/affffff5g23/eg17/dg17/e",
  "fffffceg17/eg10/eeg32/eg78/eg10/bg223/effffefeffff6fffff7g24/6g10/6g18/7g22/7g16/ef7g3",
  "5/2fffff6g11/bg11/bg17/eg142/7fffffffffdg14/7g41/7g14/dfffffeffffffff7ffef6g15/effeg11",
  "/2fffff3ffef66g16/e2g10/eg11/7fffffff"]

/-- Packed bitset 28 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask28 : Nat := sunMask% [
  "g11/ag23/ag11/bg17/bg23/bg11/afffffeg11/bffdg19/dbg14/1g11/bg11/3f7fff5f57fffffffffbg2",
  "9/bg16/dg11/bfffff9g11/dg17/dfffffbbg11/bg17/eeffffe7fffff5g11/1g10/bf3ffffd3g21/eafff",
  "ffdffffecffffefbffff33ffffcg117/eeeaffdbffffdf5g51/eg12/ecffffffbffffffffdff6g119/eg20",
  "/cf56g11/eg26/effffffff7ffeff6g14/dff6fffffffffeg12/dg10/e6g17/dg23/7g11/dg11/7g129/5f",
  "bfff5g11/5f8g15/3fcaffffffff9ffbg14/dffffffeceff7bfafffb32ffdfd7fffffffffef2g22/77g10/",
  "66fffff3g39/afeg10/eeg20/7g29/dg11/dg11/3fffff5ff7ff3ffbff7ffffffffbffdff7g10/bfffffbf",
  "ffffdg11/dg17/dg11/dg11/bfffffdg17/bg17/bg11/9g27/dfdfffffffffdfdfffffffff7e2fff5f5fff",
  "6fffff7affffffbg15/eefffffeffff9g11/dffbg16/efffffffffdf9bg10/afffffffffeeeefffffffffb",
  "fbffdg17/deffffdg14/efffffffffefffffffeg39/efeg11/eg116/6fe6ffdfeg15/6ff6ffffffff7f76f",
  "f7fdg27/5f5fff6fcefffffeffff76ffdfd6ffffffffeeffff5e6g15/6f4g10/e77g26/7f7fffffffffeed",
  "fff7fffffff77fffff7g117/efffffeg29/ag41/efffffag47/ecefffffffffee7ffffeeg28/d7fffec6ff",
  "fffeg11/7ffffffff6fe3g10/7fffffffffef36g10/eafffff3g20/7f7fffffffff7faffffffaffff3bfff",
  "fff"]

/-- Packed bitset 29 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask29 : Nat := sunMask% [
  "g122/dg19/dbg14/1g29/5fd7fffffffffbg29/bg16/dg11/bfffff9g29/dffffffbg11/bg17/eeffffeg1",
  "8/dg12/3fffffbg22/eg10/eeg12/7ffffeg118/eeafffbg71/eeffffffbffffffffdff6g119/eg23/7g11",
  "/eg35/7fffff6g14/dffefffffffffeg42/dg177/7fffff7g11/7g17/7feg34/eeg12/7fffff7fffffffff",
  "efeg35/eg45/ag12/eeg107/7g82/dg101/efff5fdg10/ag23/efffffeffffbg31/eg23/eg10/efeffffff",
  "fffbg234/e6ffffeg15/7ff7g16/dg27/7fdffffffeg11/6ffffd6g16/eg17/dg196/eg29/ag47/ag48/dg",
  "12/7g34/d7fffee6fffffeg11/7g108/"]

/-- Packed bitset 30 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask30 : Nat := sunMask% [
  "g142/dg27/bg30/bg46/dg11/bg42/bg11/bg17/eefffff7g17/dg10/bf3ffffdg22/eg11/eeffffefffff",
  "f77ffffcg118/eeag10/7g64/eeffffffbffffffffdff6g140/dg56/7g14/dff7g52/dg23/7g23/7g149/e",
  "g17/eeg33/eeefffffefffffefffff7fffffffffefag35/6g45/afeg10/eeg291/eg17/ag34/bg31/eg23/",
  "efffffffffeeeefffffffffbg43/efffffffffefffffffeg39/efeg11/eg118/e6ffdfeg15/effeg11/6ff",
  "ffdg33/efeeg10/76ffdfd6fffffffffeffffffeg17/dg52/eg173/ag41/efffffag49/eg11/7g39/ee6g1",
  "7/7g108/"]

/-- Packed bitset 31 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask31 : Nat := sunMask% [
  "g101/efffffeg14/dg19/dg27/bg13/7g16/bg46/dg11/bg42/bg11/bg17/eefffff7fffff7g11/9g12/7g",
  "27/eeg10/ecffffeffffffb7ffffeg118/eefffdg72/eeg15/dffeg140/dg14/eg41/6g14/dff6ffffffff",
  "feg42/dg23/7g11/dg179/efffffffffbg24/eeg10/bbffffff7fffffffffef7g35/7g45/bg12/eg119/bf",
  "ffffbg35/dg47/bg17/bg11/bg53/6g16/ag23/eg10/bg11/dg19/eg11/bg11/eg10/efefffffffffbg61/",
  "eg39/eg13/eg118/e7g40/dg36/eg11/6ffffd6g16/eg17/dg53/dg172/bg109/7ffffeg35/c6g17/7g108",
  "/"]

/-- Packed bitset 32 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask32 : Nat := sunMask% [
  "g170/bg30/bg46/dg11/bg17/dg24/bg29/eefffff7g17/bg10/bf3fffff7g21/eg11/ecffffeffffff3ff",
  "fffcg117/eeeaffdg59/eg12/eeg15/dffeg140/dg71/dg25/dg29/dg23/7g11/dg11/7g149/eg17/eafff",
  "fffffbffbg21/eeg11/bffffff7fffffffffefbg81/ag12/eg119/bfffffbfffffdg41/dg35/bg17/bg11/",
  "9g39/dfdg28/ag22/eg11/bg11/dg19/eg23/eg10/eeeg14/dg17/dfffffdg14/efffffffffefffffffeg3",
  "9/eg13/eg116/efe6g20/effeg11/6g40/eg11/7ffffff7g16/eg17/eg53/dg172/bg47/bg47/eeeffffff",
  "fffef7ffffeeg34/c6g17/7g11/7g10/7fffffffffefbg12/afffff3g22/7g23/7fffffff"]

/-- Packed bitset 33 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask33 : Nat := sunMask% [
  "g116/bffbffbg19/dg18/3ffffdfffbfdfffffffffbg13/d7ffbbfbffffdfffffffffbbffffbfbffffffff",
  "f9f9fffffffffdbdfffffffffbfffffff9fffffdfffdfdg21/bfbg11/9fffffffffbbfbfffe77ffff7ffff",
  "ff7fffffffffb9g10/af3ffff93g21/eg12/47fffeffffff1fffff07g110/bbffffbe7aff9f3fffbf3ffff",
  "fffffcabg17/bbffff7fffeg11/aff2ffffffffbf37ffbffbffffffff9ff6g122/dg17/dfdg23/dfffffdg",
  "11/7g27/dfffffffcefffff7g10/dg29/cfffff7effffeg11/7g11/ceg10/7g120/afffefeffffbg27/bff",
  "2ffffaaffff66ffbg25/eeffbffaffffbfffbfb7fffbeffffefag10/77g28/bfffff6g34/afaffff7fffff",
  "26ffffeg11/afffffb3fffffffffebfffffffffbff3ffffefffefeeffefefffffffffaeag16/eg22/bfbff",
  "f9f3fffbf5g35/7fffdfdfffffffffbfbg23/1fffffffffebfffffe3g11/9g33/dfdfffdf8g28/affffff1",
  "fffffffffbbdfffbfffffafafff9g11/ca9eg16/efffffceg16/beg10/eeffbg11/9fbfffeffeffffffffc",
  "g20/efffffffffefefffffeg39/efeg11/eg110/efeffffff2ffcfeg15/cffeg11/6ffffd7ffdfffffcg25",
  "/47fffffaffff5fffdf56ffffcefffefeffff6fffff5g11/dg10/ef6g10/46ffffcg11/77g10/dg11/7fff",
  "fffeffaffafffef6ffag29/baf2fffff6ffffffffbffbffffffffbffbffffffffbfffffbafag11/6g11/3g",
  "11/3g21/bfffffff7ffff4g17/62g10/4efffbfag11/6ffffdg17/7g24/7g40/d7g17/7ffefffffff7fffe",
  "f6fffff73ffffffffefbg12/2fffff3ffef66g16/77g10/affffffaffff3fffffff"]

/-- Packed bitset 34 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask34 : Nat := sunMask% [
  "g142/dg27/bg11/bg17/bbg36/dfffffffffdg19/dfffffdfffdfdg52/ef7ffff7g17/dg10/af3ffffdg22",
  "/eg12/cffffeffffff7fffffcg118/eg22/cg29/eg11/eg29/dg125/dg17/dfdg23/dg45/dg25/dg29/cff",
  "fff7fffffeg11/7g11/dg11/7g167/eaffffffffbg25/eefffffag11/7fffffffffefag46/7g34/afag11/",
  "eg59/eg14/beg17/eg36/dg41/dg65/dg33/dfdfffdfcg28/ag28/efefff9g11/dfdg17/efffffdg29/eeg",
  "14/dg17/cg20/efffffffffefffffffeg39/efeg11/eg119/6ffcfeg15/effeg11/6ffffd7ffdfffffeg25",
  "/c7fffffeffff7fffdfd6fffffffffeffffff6fffff5g11/dg10/ef7g10/6fffffcg11/7g11/dg11/7g126",
  "/3g33/bg12/4g17/eg11/cefffbfag11/6g47/7g40/d7g17/7g22/7fffffffffeg14/2fffff3g34/eg11/7",
  "fffffff"]

/-- Packed bitset 35 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask35 : Nat := sunMask% [
  "g116/bfffffbg38/3g38/bbfbg14/bbffffbg11/9fdfffffffffdg19/dfffffdfffdfdg21/bg13/dffffff",
  "fffbffffffff7ffff7ffffff7g23/3fffff7g34/47g10/5fffffcg111/bbffffbefaff9fffffbg11/cg20/",
  "bffffffffeg11/effaffffffffbfffffbffbffffffff9ffeg122/dg17/dg25/dfffffdg11/7g27/dffffff",
  "feg17/dg29/cfffff7fffffeg11/7g11/cg11/7g120/eg41/3ffffeaffff6fffbg25/eefffffaffffffffb",
  "ffffffbeffffefbg46/6g34/afbffff7g30/7g20/bfffffffefffefeeffefeg11/eg53/dg41/dg35/dffff",
  "fffffebfffffeg12/dg33/dfdg34/affffff5g15/bfffffafefffbg11/cg19/effffffeg17/eg10/eeg14/",
  "9fffffeffeffffffffcg30/efffffffeg39/efeg11/eg110/efeffffff2ffcfeg30/7ffffd7ffdfffffeg2",
  "5/47fffffaffff5fffdf5fffffeefffefeffff6fffff7g22/ef7g10/66g16/77g22/7ffffffeffaffefffe",
  "f6ffag30/bf3fffff6ffffffffbffbg11/bffffffffbffffffffeg142/7g24/7g41/7g126/"]

/-- Packed bitset 36 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask36 : Nat := sunMask% [
  "g119/bg80/bbffffffdg39/dg11/bg17/dg23/bg30/eg24/bg10/bffffffdg35/cffffeffffffdfffff8g1",
  "18/efaffffffffbg41/eg11/effbg14/bffbffffffff9ffeg122/dg17/dg71/dg14/7g10/dg29/cffffffe",
  "ffffeg11/7g11/dg11/7g131/bg35/eaffffffffbg25/eeffbffeffffffffbfb7fffffffffefbg81/afbff",
  "ff7ffffff7g33/eg13/7ffffefffffffffefeg10/eeg41/bfffff3fffff5g41/dg35/5g17/bg11/dg33/df",
  "ffffffcg28/affffffdg21/efafffbg11/dfbg17/eg35/eeg14/9fbg15/cg30/efffffffeg39/efeg11/eg",
  "119/2g23/eg11/7fffff7ffffffffeg25/67fffffaffff7fffff77g16/efffffdg41/eg23/dg172/bg47/b",
  "g61/7g40/d7g17/7g22/7fffffffffefbg12/7fffff3g22/77g10/effffffeffff7fffffff"]

/-- Packed bitset 37 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask37 : Nat := sunMask% [
  "g116/bffbffbg77/bbg16/bfffffbfbfffffffff9fdfffffffffdbg18/9fffffdfffdfdg35/dfffffffffb",
  "ffbg27/bg11/ag42/dffffeffffffdfffff9g111/bfffffbffaff9fffffbg41/eg11/effaffffffffbffff",
  "fbffbg11/eg140/dg25/dg45/dfffffffeefffff7g10/dg29/cfffff7eg16/7g23/7g120/ag10/bg27/bff",
  "3ffffaaffff7effbg25/eefffffbffffffffbfb7ffffeffffffbg10/77g34/7g34/afbffff7ffffff7g116",
  "/bfbfffff3fffbfdg35/7fffffdg35/dfffffffffefffffffbg11/dg33/dfdfffff9g28/affffffdg15/bf",
  "ffffafafffbg11/cffeg16/eg24/eg10/eeg14/9fbfffeffeffffffffcg30/efffffffeg39/efeg122/efe",
  "ffffff2g35/7fffff7ffffffffeg25/67fffffaffff7fffff77fffffefffffeffff6fffff7g22/ef7g10/7",
  "6g16/77g22/7fffffffffeffefffff6g41/6ffffffffbffbg11/bffffffffbffffffffeg11/6g130/7g24/",
  "7g40/d7g17/7g108/"]

/-- Packed bitset 38 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask38 : Nat := sunMask% [
  "g108/2893002a9308a09f8cffffff20f310af9b98fcdffc209f0428f3007cd744b0934431df11f09f02289",
  "7ff20930ea2b3f428930afffffffaa322f28200fffffff49f00fff204ff8210fccfc4f48600f99200fdf75",
  "7f4cfc4fffffff08303ff82fff18206f2f6f4f19319f5f2080f8f20f68f00948f0404af4045cf440a9f105",
  "ccfc4f08ff02fbf22ffffff108f0111ff5122aff2008fff0f9f0682afff119f1f218f0808833922b232c4c",
  "ff504af1844c675aaf2324cf6f610d2f02892f05cc6541082115fd711008312c08aff0f82f682a2ff00821",
  "c01a2180c83f00f82f0b59ff536afff04f2fc1e82f24cc6f4ffffff2d92f85cc6f456c6f455d7f50483f6f",
  "593ff0496f686a2f41793f9858ff88c8f988a8a88cccfcc8c8f8888ea888a8a98ccceec8f8a88af9a88dec",
  "ecc9c8a8899df99ffffff8a8affffffff8aaaff888a8889faacffffff0a9200819f84ffffff009a008ada9",
  "a4dd6c411b313ffffffdcfecc14920031d7112fb33221f2ff80920682b2f4f2b22e1193398883008383f1c",
  "0ff04a4ff00818300eaab32feefe6c4cf54a89300dcc75cb48320f1d711919313ffffff888b8e82a3f48f8",
  "308998b8fffffff228220b2ff2626af22008f200a82b06fe6e600922f28962f5cce6490a22011d73100832",
  "20082fff197b792a2f52f8f28898aa8f8f302f28206f08f06f48f1ffa8bcafa8212fcc6c6f08a02f8ba8af",
  "ee746f08f0ff5df5ff28302f08afff88286fee2f6f88afaf1939b48830ff28201df8f05448f01408f01fff",
  "fff4ccef5ffffff6f92257ee66f50830151d75150c30344c6ffffffffd2a2f54f8a095193f9faa3bff2a2a",
  "2fabfaffffffffaaaaafaf2b2ffffffffa6a2fabfaafee6e6f2a2b2f3f7b3f2afa2f3a2fff2e2a6faa2f6f",
  "eafeaf7f7ff088324828224a2af264c8f04g12/4cc6f420f204ffffff5ccf4654d64411df1f048f860082f",
  "fffffff82f2f404824c23a22e18830f02f20fa0cf4f048f0f00a2ff1b931f4cc6cf44c64f28960f5dd75f1",
  "0820f11df1fffffff119fff108a8ff2aaff00821f01860f0a830422a30fa28f0c268f140282040a82144ec",
  "6c40282046edf445ed64516820433f7370283f61393ff46c646a6a6f442820f37a22f6fe744ffffffefcf6",
  "46fff446fc6447fff776fc6c46fcf4c6fde44ffffff7fe6c47fd7556ff7466fc6fffff646efeefe6ff64c6",
  "fd64c88af2f22ef3f80af0f8caf8f51bf1f0faf1f7fffdf22af2f28ff1f5cef4f1faf0f33ff3f00af0f00a",
  "fff22af2fc3ffff00af0f49effff8c30ff2c20af0cf0ef4fffaffc3fafac21affc6cef4ce4ef9d39ffdd75",
  "ff0c22af3f73ff1d39bf0c2fff8cb0ef2e3fff0c30af1c20afff3222ff222efff662fff222ff2226fff326",
  "ff6ef2ff222affaaa7ff6663ff3333ff7332ff3332ff2ff2ff2bfaff2f62ff22efffaaa8fa3104ff6448fa",
  "f040f8f0f0f82000fc2115ff7df0fc2202fb2005ff6449f8ef89fd7111f931b1f9bff0f8206cfe7f44fc6f",
  "c1fc20cg108/3bb3731b9353ffffff159f7333b37b1b9fd37dd7d711935379f3f3fdd7f791f3d3dddfff11",
  "935fff93ff3193779bfbffffffff1193fb1883f49a8ff8f8cffc1c8ff05882f01a82f85ccef43aa2f23892",
  "f07ee6f619f3f199d7f1188bf2988fff3fa2f6fffffff882f8ffffff"]

/-- Packed bitset 39 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask39 : Nat := sunMask% [
  "g108/289300229300a09f04ffffff20f310af9b98fcdffc209f0028f3007cd74430930031df11f09f02209",
  "3ff209306a2b3f420930afffffffaa322f28200fffffff49f00fff200ff8210fccfc4f08200f99200fdf75",
  "7f4cf44fffffff08303ff82fff18206f2b2f4f19319f1f2080f8f00f28f00908f04048f0045cf440a9f105",
  "ccfc4f08ff02fbf22ffffff108f0111ff1122aff2008fff0f9f0682afff119f1f018f0808831122b232c4c",
  "ff5048f1044c6552af2324cf6d61092f02892f05cc6541082111fd7110083120082ff0f82f682a2ff00821",
  "80182180c83f00f82f0959ff536afff04f2f01e82f24cc6f4ffffff2d92f05cc6f454c6f455d7f50483f2f",
  "593ff0492f686a2f41593f9058ff8888f988a8a88cccfcc8c8f88888a888a8a98cccecc8f8a88af9a88dcc",
  "ecc988a8899df99ffffff888affffffff8aaaff888a8889faa8ffffff029200819f04ffffff0092008a9a9",
  "a4dd6c4119313ffffffdcfecc10920011d7112fb33201f2ff00920682b2f4f2b22a1193398883008383f18",
  "0ff0484ff00818300aaa332feefe6c4c754a89300dcc754908320f1d711919313ffffff888b8e82a3f48f8",
  "308998b8fffffff028220b2ff2626af22008f200a82306fe6e600922f28922f5cc66410822011d73100832",
  "20082fff1933792a2f50f8f28898aa8f8f302f28202f08f06f48f1ff88b8afa8212fcc6c6f08202f89a8af",
  "cc746f08f0ff5d75ff08302f082fff08206f2a2f6f082faf1931b48830ff28201df8f05448f01408f01fff",
  "fff4cc6f5ffffff6f92017ee66f50830151d71150830344c6ffffffffd2a2f54f82095193f9faa3bff2a2a",
  "2fabfaffffffffaaaaafaf2b2ffffffffa2a2fabfaafee6e6f2a2b2f3f7b3f2afa2f3a2fff2a2a6f2a2f6f",
  "aafaaf7f7ff088304028204a2af26048f04g12/4cc6f400f204ffffff5ccf4654d64411df1f008f060082f",
  "fffffff82f2f400820c23a22e18830f02f20f808f0f048f0f0082ff1b931f4cc6cf44c64f28920f5dd75f1",
  "0820f11d71fffffff119fff10820ff2a2ff00821f01820f0a830402830f828f04068f140282040a82144ec",
  "6c40282046edf445ed64512820433f7370283f61393ff46c64682a2f402820f33a22f6fc744ffffffefcf4",
  "46fff446fc6447fff776fc6c46fcf446fd644ffffff7fc6447fd7556ff7466fc6fffff646efe6f66ff64c6",
  "fd64c08af0f02af1f80af0f04af0f11bf1f0faf1f5fffdf22af2f28bf1f5cef4f1faf0f33ff3f00af0f00a",
  "fff22af2f83ffff00af0f01affff8c30ff2c20af0cf0ef4fffaffc3fafac21affc6cef4c64ef9d31bfdd75",
  "ff0c22af3f73bf1d31bf0c2fff0c30ef2e3fff0c30af1c20afff3222ff222efff662fff222ff2222fff326",
  "ff6ef2ff222affaaa7ff6663ff3333ff7332ff3332ff2ff2ff23faff2f62ff22afffaaa0f83104ff6448f8",
  "f040f8f0f0f82000f82115fd7df0f82002f92005ff6449f8af81fd7111f93131f93ff0f8206cfe7f44fc6f",
  "c1f8208g108/3bb373139353ffffff159f5333b3731b9f535dd7d711935339f373fdd7f711f353dddfff11",
  "935fff93ff1193779bfbffffffff1193fb1883f09a8ff8f88ffc1c8ff01882f01a82f05cc6f43aa2f23892",
  "f07ee6f619f3f119d7f11883f2188fff3fa2f6fffffff882f8ffffff"]

/-- Packed bitset 40 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask40 : Nat := sunMask% [
  "g114/6ffb5ae4ffdg13/efffdbfcfffee1ff5679fb537eff5ef5ff56fffffff0ff5ff9ffffeafbfeeafbff",
  "68fb7ffffffffbbbffffdb17fffffff5ff97ffffffff9f57fddfd7f5df57f9fb9ffdff57f5dfd7fffffff1",
  "9b1ffffbffffbbf7fffffff9bbdffdfb9g113/7fffffffffefffffff1g11/7ffffeg11/bfffffe5fff8abg",
  "16/effffaaffffbbffffbabfffba9fff9bffffcffff79ffff6ag10/e8ffffeceg11/afffefefff6eg10/6c",
  "bfffffffffefeffffbbfff7bfffffdfffff8fbfbfdffadfcfffbf8f9affffffbf8fdadfcfff9f8fdabfff9",
  "bdffffe9f8fbeg12/9g17/dfffdf9fffbfffffffafda9a879f9g13/dedfde4fdef697bff3ffffffdefedef",
  "6fa56g12/23ffffa2ba36eafaffffffff9b9bbbfecfffefcff7fffffff4fff6ffffffeeef7fffffffc4fff",
  "6ecffd6ffff7ff5cf76ffffffd5df57ffffffeeeffeffffffdfff5g13/affababfffbfaeafbaffffffaaff",
  "faefeefeaa9g10/cfffebaaafaffffff888bba88fbffffffffbaeaffffffff999bbbfbff3ffffe77f7ff3f",
  "f7bf3g11/77fffef7f3ff73fbffbbfffff7fbbf3ffffffff3bb33fbfafffffab7fffafffbbafffbbbbbfcf",
  "f7ffffa1fdfff3f64ff5g13/4efeffffffffeffeff7efe7f51fbffffffff50fb1f44feg11/afffffa5fddf",
  "bfffafbbffffbbfffbfbg14/efff6ffffffffaff6fefffefefefef2aab2fffffff2afbaf3fafff6eef6fef",
  "ag15/bff3fbfff37bfff3fffffdg13/5ffff7b3ff57ffffff5fff7757ff5fffffff57ff9733g20/dfbbffb",
  "ff8ab7fafff1ff4cfdf25ff5fffffff1b9f5f6cfeffffffff28fe9f5dff5ff4ce5g13/d1ffffbaafbffaaa",
  "fff2fa3g13/affb9fafbfbfffdf9fffffff8f9fdfcfdede9f9fdfefffdfdffedf9ffa9effffffeffbfe9ff",
  "bffeffefeafbeffefba9fbfbabfffff7fffffffffefffffff57g11/76fced7ffef7f6fff56ffffff7fffd6",
  "ffffff6fff566g11/efeeff6ffeffeffedg110/bdb3fffcadafeef7ffdfffbfffffffacffeffcedefeff7e",
  "fffb9ffdff5ff8fafag13/8fafffaeb3efbfbfffffffff9da9fffff7feffefeefff7f6fff76ffffff6fff7",
  "76ffeffeffff6ffffff7ffe7f7ffff7ffffff6fff77effeff7g11/6ffe7ffffefffffbff6ffef6cfffff2g",
  "23/8ffff2fffefedfffff9ffefbffffff1ffffb1ffbff2ffff6efffff4fffff9ffag111/bbb7fbffb73fff",
  "ffff7bf73ffffffdb9ff3fddfdf959f53f9fbf3fffffffbfbf3ffffff919b5ffffbfff3bb77bbfbfffffff",
  "f999ffbg108/"]

/-- Packed bitset 41 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask41 : Nat := sunMask% [
  "g118/dfffffdg17/dffcfffefffffefbffdbfeff5g14/8fffff9fffffffbfffafbfff8fbfffffffffbbbg1",
  "5/dffdg11/dffddfdffddfdffffffffdffdfffdg10/ddg12/bfffffffffbbffffdg222/dbg10/bffffeeg1",
  "0/efffffeceg21/eeg11/ebfffffffffefeg16/dfffff8fffbffffadfefffbf8fdaffffffbfffdfdfcfff9",
  "fbfdabffffbdffffe9f8ffeg12/9g21/dg13/affedac7g16/dfffffcffefe97bff3g13/6ff56g12/33ffff",
  "aefafefafaffffffff9b9bfbfeffffeg12/5fff6g24/eeffdfffff7fffcf76ffffffd5df57ffffffeeeffe",
  "ffffffdfffdg13/affffabfffffbeaffbfffffffbffffefeefebbdg15/baaefaffffffc88bfadcg11/efaf",
  "fffffff999bfbfbg11/7ff7ff7bf7g11/7ffffefff3ff7ffbg11/bbg10/bbb7ffbfbfffffafffffbfffbfa",
  "fffbfbfffeffffffffdfdfffff65ffdg13/cffeffffffffefffff7eg17/1ffdf66g13/efffffedffffffff",
  "ag12/bg16/efff7g11/6fefffffefffef3aaf2fffffffaaffafffffffeeefefefag15/bffffbfffffbfff7",
  "fffffdg20/bffdfffffff5fff7f57ffdffffffff7ffd73bg20/dfbbfffff9afffaffffff5ffffadg29/bff",
  "ff5dfffff7ceg15/1ffffffeg12/ag14/afffdfag17/8fffdfeffefebfffdfefffdfdfffdf9ffadeffffff",
  "effffedffbfffffefeeffeffeffadffffag16/efffffff5g13/efeedfffffff6fff7fffffff7fffdg13/6g",
  "11/effeffeffefffffeg224/effefeefffff6fff7fffffff7fff77ffffffeffff6ffffff7fff7f7ffff7ff",
  "ffffeffff7g18/effefffffeffffffff7ffef7dfffff7g23/9ffff2ffffffdffffffffefbffffff9ffffbf",
  "fffffbffffeffffffdfffffbffbg111/bbbg26/dffff7fddfdf979ff7fbg22/9d9f5ffffbg11/bffffffff",
  "9b9g111/"]

/-- Packed bitset 42 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask42 : Nat := sunMask% [
  "g118/7affffdg17/dffffffffbffdfffff5bfeff5effff5efffffff3fffffbg17/eg11/bffffffff3g11/9",
  "7g10/dffdffdffdff57g10/5g14/9ff3g20/bffffffffbg131/1g35/dfffffbg35/bfffffbg120/ag22/dg",
  "11/dbfffffbfffffefffffeg34/dfffffbg11/bag29/efffff3g31/3fffffbffbffag11/bffbbg49/effff",
  "ffff7fffff7ffffffff7ff7g86/efffffag11/9fffff9g11/ag11/bffffffffbfffff7fffff3fffff3g29/",
  "bg23/3g11/bg20/effffffff3g11/7g32/eff7g14/3ff3ff7g38/bfffffbg14/eg15/7fefffffefffefbff",
  "b3fffffff3ffbbg13/eg17/bffffffff3fffff3fffffdg20/bff5g14/7ff5ffffffff7ffdff3g20/dffbff",
  "bff8g11/cffdfffffdffffffffbffdffcg11/8g29/1fffffbffbffafffffag158/dg23/dg11/dg258/efff",
  "f7fffff77g23/7g10/7ffffff7g11/7g41/eg35/3g17/bg11/bg139/bffffffff7bg10/7g14/dffdff5fff",
  "3fbfffbfffffffbfff3fffffff1ff5ffffffffbg17/bfffbg108/"]

/-- Packed bitset 43 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask43 : Nat := sunMask% [
  "g161/bg35/efffbg16/bbffffffbg11/9fffffffff9g19/9fffffdfffdg37/dg225/dbg10/9g17/8g29/eg",
  "11/eg17/bg17/dffffffffbffcfffff9f9bffffffff8g11/bffbffff9bffffffff8fbg35/dfffffbg33/dg",
  "14/7g10/dg30/7g14/dg55/dfffff7g17/7g23/7g17/bfffffbfffbfbbg11/eg26/abfaffffffffafbag46",
  "/bfffbf3g23/7fffffbfffffffffbg41/bfbg10/eg12/7g35/7g17/3g16/affffff5g21/bfbg30/7fffffe",
  "fffffeffafbaffffffffafbag40/3fffff3fffffdg35/7fffffdg11/bg23/dfffffbfffabffffff3g11/dg",
  "69/baffffff7g23/bfffdf9fffffffffdg25/dg18/eg11/eg10/dfffffbg15/efffffff7g23/7ffffffeg1",
  "1/eg10/7g16/eg239/efeffff7fffff7g24/7g10/7g17/77g22/7g16/efeg35/3fffffeg11/bg11/bg11/6",
  "g148/7fffffffffdg13/77fffff7g22/7g12/7g14/dg111/"]

/-- Packed bitset 44 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask44 : Nat := sunMask% [
  "g119/ag41/bg11/eg27/bg17/bffffff3g11/9fffffffffdfdg11/7fffffbfffff5g17/3g23/dg137/1g41",
  "/bg21/bfffffbbffffbfffffbfbg111/8ffffffffbffcg17/8fdfffffffffbffbfffffbg46/dfffffbg11/",
  "bg21/dg11/bg59/9fbg59/7g17/7g51/bg42/bg10/ag18/bg10/9g13/7fffffbfffff7g24/7ffffbbfffff",
  "7ffffbfffffffffbf33g11/7g14/bfbbg10/3g11/7g35/7g17/3g16/ag24/bfffbfbg18/effffffffbff7g",
  "11/efffbbaffffffffefbag11/7fffag24/3fffff3fffffdg35/7fffffdg11/bg23/dfffffbfffabg18/dg",
  "63/bfbfffaag28/bfbg75/bfffffbfdfffbfbg23/dg41/deg11/eg15/eg125/bffffefffffef7g15/eg13/",
  "7fffffbfffff7ffffbg24/3g17/bg12/effff7fffff77g23/7g10/7g18/7g33/bfffffffeg35/3g17/bg11",
  "/bg11/7g128/bg19/73ffffffffbg11/bff3fffff3g11/bffffffffbf7fffffffffbff7g14/9ffbg108/"]

/-- Packed bitset 45 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask45 : Nat := sunMask% [
  "g109/abffffffffefebffeg14/bffefffffff7bffffbfffbfefffefffffefffffbg13/3bfffffbfffffbg1",
  "1/effffeff7eg10/9fffffffffcfd8fcefd4fcef5cf9df35ffff5ffdfffcfffffff9dg10/9dffffafffff9",
  "dfdffdffb9ff9fbffffffffddf55ffff55fffffffb9fd9fddff5f99ff9ffff33fffffff1ff3fffff51ffff",
  "fff7ffffff9ff7fffffff99f9ff99ff9fccffff6ff7efcfff7ffbf1bfffffffefffafcf7fff6dffffcf2f3",
  "fff656f7f753ffd713ff9bdbffffffff93f7f7a2ffff9ebffdfbbbg223/eff7g21/dfffffdfffffbg10/eg",
  "12/d73ffffffff7fbfff3933ffabffffafebffb9bbffbbbbff7eg13/bg26/aff3ffef77ff6f73ffff77ffb",
  "fbbg14/bb3ffffbfbg27/bg17/e7g23/7g10/9bfffff7ffff97ffffe3ffffbfffff9bfffffbbfffff7effa",
  "fbeffff7g16/6fefffffeffffbbfffffeffff3fffffffffbfbbffffffffb3bffff2fffffeffffbbfbfefff",
  "ff7ff7g11/5g14/efeg15/eff7fffff1fffff5ffbfbbff7g13/affffffbffbfbfffffffff6effeffbfbg14",
  "/efffeffffffffafbefeffbbfef6fefafebafff7bbfbffbbf7f3fff3f3bffaa2fffeg11/afbfff6ff7ffef",
  "f7fffff9g16/6ffffff1g14/6f65g11/9ff7f3fffffffff2fffffffedffbfbbff9bbbffffffffddfdfffff",
  "dffffffffb9fdffdf6dff5dfdff9df9g17/dffffffff7fffffbbfbff3fafffbfeg22/dfbdg20/dfddfbdfb",
  "dffdfddffffddffff9dffffbffbdbfffffbffffdg10/bdf9ffffbbg17/76g20/c6dcffcfddffff77ffffff",
  "fff7d4fff755ffffdffff7fffff757fffefffffeg117/bfbbffeeg22/beffffffefffeff7ffff3bffff77f",
  "faf73ffff73ffbffbffff7fffbff3ffbf7ffffffbffffbbg11/7effff76ffff33g11/afff7ffffffb2fffe",
  "bbfff67ffff7b3ffff33fffffbg10/bg10/ebffffefbffabbfffff7fffaffdffff1g11/ddffffdfffcf35f",
  "ffabdffffddfffefdffd757ffdb9ffffbffff9ff7ffe7g10/dbbg110/bbfffffff7fffffffffdff3ffffff",
  "fbbffffddfdff59fd3f9fffbfffffff3fff3ffdffff99g10/3bff7fbg11/99ffbg108/"]

/-- Packed bitset 46 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask46 : Nat := sunMask% [
  "g119/eg43/efffefffffeg49/eff7g11/bg12/dfdfffffcff7dg10/7ffffffefffffff9g11/bfffffag14/",
  "bg131/bg35/7fffff7g35/bfffffbg296/7fffff3ff3ffafffffaffbffbffbg53/7fffff7g161/bfffff7f",
  "ffffbg36/bg10/3g11/bbg10/bg18/bfeg53/eff7g14/bffbff7g20/bg14/6ffffffffbg14/eg20/bbfeff",
  "fefbfffbffffbbfbffbbfffffff3fffffag17/afffff6ff7fffff7fffffbg23/3g14/6ff7g14/7g11/ag11",
  "/bffbffbg29/bg11/7g35/7fffffbffbffbg140/7g71/7g128/bffbffeg23/bg11/eff7fffffbfffff7ffb",
  "ff3ffffffffbffbffffffffbff3ffbg14/bg11/7effff7ffffffbg22/bbffffbbg10/bbffffbbfffffbg10",
  "/bg29/7g24/dg11/dfffffdfffffdg11/7g17/7g127/bffffffff7g12/bfffffffbfffffdfffffdfffbfff",
  "ffbfffffff3fff3fffffff9g11/3fff7fbg11/bfffbg108/"]

/-- Packed bitset 47 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask47 : Nat := sunMask% [
  "g119/efffffeg25/7g11/efffeg25/7g29/efffeg23/dg10/7dffff75g19/bg11/bg20/bbg13/dg23/dg32",
  "/7g32/bfffffcfffff6fffffcfff7g19/eg21/effff7g12/bg11/7g10/bfffffbg287/7g14/7ff7fffffff",
  "faffbffbffbg53/7ffeg14/7fffffbg23/bg125/7effffbeg23/eg17/effff7g11/bbg29/bfeg53/eg14/7",
  "ffbffbg23/bg14/6fffeffffbg14/eg20/bffeg14/bffbffbffffffff3g11/eg11/efffff6ffffffff7g29",
  "/7g14/eff7g38/bg56/bg179/7g24/cfffffdg22/75g16/77g172/7fffffbg11/7g41/bg12/efffffeg53/",
  "bfffffbg40/7g42/dfffffdg10/77g17/7g16/bg119/7g20/bfffffdfffffdg29/9g11/3fff7g13/bfffbg",
  "108/"]

/-- Packed bitset 48 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask48 : Nat := sunMask% [
  "g122/bg28/7bffffffffbg31/bbfffffbfffffbg31/dfffffffffdfddffffd5ffff5dffffbfffff5g14/bg",
  "11/bfffffbfffffbdfdfffffffffbfbg11/7g14/b9fdffddffff99fffffffbg26/7ffffffbg10/99fdfffb",
  "g54/bg41/ag11/bg250/dfffffdfffffbg34/7fffffbfffffbg11/b9bbg59/7ff7g66/bg17/eg35/bg18/b",
  "g18/bg11/bfffff7g16/eg13/bg10/bfffffffffbfbbg15/afffffeffffbbfbfeg20/7g14/eg17/eff7g14",
  "/bffbff7g13/ag11/bg111/bg14/7fffffdg23/1g14/7ffdg11/bff7g11/bffffffffdffffffff9fbfffff",
  "ffffdffffffffdffffffffb9fdffdfefffddfdg38/bbfbffbfag30/bg21/dfddffffbdfffffdfffffdg21/",
  "bg16/dfdffffbbg39/ceddffeffffffff7g10/d4g22/77fffefffffeg117/bfbbg26/beffffffefffeff7f",
  "fffbbfffff7ffag23/bff3ffbg13/bbg17/7fffff77g23/7fffeffffff7ffffff7g33/efffffefffffbg18",
  "/7g28/eg29/bfffffff7g15/bg111/bbg17/dff3fffffffbbg10/59fd3g13/3fff3fffffffbbg10/3bff7f",
  "bg11/b9ffbg108/"]

/-- Packed bitset 49 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask49 : Nat := sunMask% [
  "g151/7g105/dffff7fffffb5g52/bbffffbg12/7g19/dfffdfffffdffffb7g16/7dg17/7fffffffdffffff",
  "fff9g379/eg14/7g20/efffffeffffffffbg56/eg14/7g149/bg11/beg41/eg16/bbg29/bfeg53/eg14/7f",
  "ffffbg140/eg11/eff7g29/7g14/6g29/eg104/bg168/dg28/75g16/77g130/bg41/7fffffbffffffffeg4",
  "4/bg18/6g29/7g23/7g40/bg84/7g16/bg170/7g23/7fff7g17/bg108/"]

/-- Packed bitset 50 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask50 : Nat := sunMask% [
  "g116/bffbffbg17/bbg10/bffffffff3g32/bfffffbbg16/bbffffbf3fffffffff9f1fffffffff9bg12/7f",
  "ffff9fffff5fffdfdg11/3fffffffffbg13/dfffff7fff8fffffffbbffdf7ffffff7ffffffff9g11/bff3f",
  "fffb3g23/3ffffffff9f57ffafffffff5fffdf1fffcg11/dfffffff1g10/eg22/cfffff8f9g21/9fffffae",
  "g10/bf1fff9bffffaffaff9g17/8afeg17/affffffffeffeffffffffeffeffffffff9fffffaafeg11/efff",
  "fdffffffbffcfffff9f9bffffffff8g13/ebffff9bffcfdfffdfdg27/afffffffcfffffag11/7g21/dg25/",
  "dg27/dg17/df7fffffeeg16/dg29/c6ffff5effffeeg10/77g22/4g17/bfffffbfffbfbbffffffffcffeff",
  "fffffffbefffffafffcfeffffbaag10/bbg15/bg19/efffe7effffbfffbf3g21/ba63ffffaafffff6ffbfe",
  "g23/e6fffffeffffffffbfbffffbcffffefbg10/77g34/6g17/27g15/affffff4g117/dfffffbf3fffff3f",
  "ffbfdg35/7fffffdg11/bg23/dfffbf3fffabfffffebfffffefffff9g33/dfdg27/9f8fffaaffffffdffff",
  "fffffbbffffafffffafafff9f9fffffffff8ffeg16/eg24/effffffffdfeeffaffeffffefffbfbfffeffef",
  "fffffffcfffffff7g23/7ffffffeg11/eg10/7eg14/eefeffff7fffdf7g111/dbdfffeefeffcf6g15/cag1",
  "1/e6fffffdfffdffffffbg22/df0ffffbffffff4fffdf1fffffeefffefeffff6fffff7g12/efffffffffe7",
  "7g10/66g16/77g22/6fffffeeffabdefffefeffefefffffdg22/ae3ffffc6ffffceff8ffag11/bffffffff",
  "9ff6ffeffeffffffffdfceg130/7g23/77fffff7g10/dg11/7g12/7g126/"]

/-- Packed bitset 51 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask51 : Nat := sunMask% [
  "g116/bffbffbg18/bg19/3g32/bfffffbbg16/bbffffbfbfffffffff9f9fffffffffdbg18/9fffffdfffdf",
  "dg21/bg13/dfffffffff8fffffffbbffdf7ffffff7ffffffffdg19/b3g23/bg10/57ffafffffff5fffdf1g",
  "111/9bffffbffaff9g17/ceg19/affffffffeg11/effeg14/bg14/eg140/dg25/dg45/dg61/7g17/7g23/7",
  "g23/bfffbfbbg11/eg20/dfffffffbg11/bbg35/eg10/bfffbg26/3ffffbafffffeffbg26/6g14/bfbffff",
  "bfffffefbg10/77g34/7g34/affffff5g125/bfffff3fffffdg35/7fffffdg11/bg23/dfffff3fffebffff",
  "febg11/9g69/eaffffffdg15/bfffffafbfffff9fffffffffcg44/eg11/effag11/bfbffffffeffffffffc",
  "g38/eg38/eefeg122/dffffffffeffdg17/cg19/dfffdg31/3g11/5fffdf1ffffffefffefeffff7fffff7g",
  "24/7g10/76g16/77g22/7ffffffeffabfefffefeffeg32/3fffff6fffffeffaffbg11/bffffffffbff6ffe",
  "ffeg11/eg130/7g24/7fffff7g10/dg11/7g12/7g126/"]

/-- Packed bitset 52 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask52 : Nat := sunMask% [
  "g122/bg18/bg10/bffffffff3g32/bfffffbbg17/bg18/9fffffffffdbg12/7fffff9fffff5fffffdg11/3",
  "g23/dfffff7fff9g11/df7ffffff7ffffffff9g11/bffbffffb3g23/bffffffff9f77ffbfffffffdfffdf3",
  "fffcg19/1g10/eg30/bg21/9fffffaeg10/bf3g123/cg17/8g14/bg10/dg41/dfffffbg33/dg53/dg17/df",
  "7g59/7g17/7g51/bg42/bfeg27/bg30/bfffff7g23/77ffffbbfffff6g29/7g14/bfbg23/77g34/7g17/37",
  "g15/ag138/3fffffdg35/7fffffdg11/bg23/dfffff7fffabg18/dg63/bfffffaag28/afbg60/effffffff",
  "dfffffag11/bfbg47/7g18/eg11/eg15/efeg122/dbg12/7g15/cag12/7fffffdg10/bg24/3ffffbffffff",
  "dfffff3g17/7fffff7g24/7g10/7g17/77g33/bg43/3g17/bg11/bg11/7g148/7g23/77fffff7g35/7g126",
  "/"]

/-- Packed bitset 53 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask53 : Nat := sunMask% [
  "g116/bffbffbg18/bg19/3g38/bbg16/bfffffbg11/9fdfffffffffdbg18/9fffffdfffdfdg35/dfffffff",
  "ff8fffffffbbffdg17/dg44/bffffffffdfdfffafffffffdfffdf9g111/9fffffbffbff9g47/eg11/effef",
  "fffffff9fffffbg14/eg140/dg25/dg27/dg17/df7fffffeeg16/dg29/cfffff7eg16/7g23/7g120/eg10/",
  "bg27/bff3ffffaafffffeffbg25/e6g14/bfbfffffeffffffbg10/77g34/7g17/6g16/affffff7g117/dff",
  "fffbfbfffff3fffbfdg35/7fffffdg35/dfffffffffefffffffbg11/dg33/dfdg27/dfffffeaffffffdg15",
  "/afffffafafffbfdfffffffffcffeg16/eg24/effffffffdfeeffeg11/bfbfffeffeg47/eg39/efeg128/e",
  "ffeg21/ag11/eg42/6ffffbffffff7fffff7fffffeefffffeffff6fffff7g22/ef7g10/76g16/77g22/7ff",
  "fffffffaffefffffeg41/6fffffeffaffbg11/bffffffffbfffffeffeg11/eg130/7g24/7g41/7g126/"]

/-- Packed bitset 54 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask54 : Nat := sunMask% [
  "g122/bg18/bg19/3g32/bfffffbbg66/bfffff7g17/bg29/7fff8g11/dg17/dg11/bg32/bffffffffdfdff",
  "fafffffffdfffdf9g34/eg59/eg136/cg17/dg13/ebg10/dfffdfdg27/bfffffffdfffffbg33/dg53/dg17",
  "/df7fffffeg47/cfffff5g17/7g23/5g23/bg15/dg12/bg17/bbg11/bbg46/bg29/e7ffffabfffffeg28/e",
  "6g14/bfbfffffeg18/7g34/7g17/3g16/affffff7g117/dg13/3fffbg37/7fffffdg11/bg23/dfffff7fff",
  "ebg82/dfffffeaffffffdg21/afbg35/eg24/effffffffdfeeffbffeffffffffbfbfffeg90/efeffff7g11",
  "8/bg12/7g16/eg12/eg41/2ffffbffffff7fffff3g36/eg11/7g29/7g29/effabg55/effeffbg11/bfffff",
  "fffbff6ffeffeg167/7fffff7g35/7g126/"]

/-- Packed bitset 55 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask55 : Nat := sunMask% [
  "g122/bg18/bg10/bffffffbf7fffff7g26/bfffffbbg17/bfbg26/dbdg11/19fffb95g10/ddg20/dffffff",
  "ffdffdfdffffb7bff9fb9g10/7dg14/9fddffffffff9ff9ffffb7g16/55g14/9f77ffbfffff9fdfffbf39f",
  "ffbg29/ag17/bg41/ag11/bg112/cfb9ffffffffcg17/afbfffffffff9fcbg10/dfffffddg26/afffffefc",
  "fffffadg14/bfbg15/dbbfffffffffbb3g21/df7g15/dfffffbg11/9b3fffffeg11/7g29/7fffffefffff7",
  "fffffefffff7fffff7g23/eg24/7g41/dfffffcffdff5fffff7ffffffffdff7fffffdffefffffeffcfffbf",
  "bg10/bg27/eff7fffbfffffff6ffffafffffffffef67g11/7ffffffffeeffffbbbbffffeg11/77g40/6fff",
  "fb8dffff55ffff77g15/afdffffeffffff9g111/bg12/7g28/b9g11/7fffffdg35/dfffff7fff8bg10/cg1",
  "7/9f9fffffffffdfdg39/bfbfffbag28/af3cg28/25ffffe5fffff5g11/7ffeff6ffffffffdf77ffaefdff",
  "8ecfffbb3fffeg14/4g26/ef7ffffff7g10/dcffdf55fffffeg15/eg16/ag29/eg11/ag29/eg11/bg11/af",
  "ffffeffffffbbfffffffffcf7g15/ceg12/4ffffbdfffff5ffffbafffff7g17/3fffebffffcfcffffb3g18",
  "/6g17/eg11/7fffeg19/7fffff7g21/efffffefeffabbbg45/ef7ffff57fffffbg20/9ff7ffeg12/b3g111",
  "/bg29/bg11/9f53g17/bffdg17/9ff7g14/9ffbg108/"]

/-- Packed bitset 56 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask56 : Nat := sunMask% [
  "g122/bg18/bg10/bg41/bfffffbbg17/bg42/7fffffbg52/bffff9fbg11/7g15/9g11/bffbffffb7g32/9f",
  "77ffffffff9fdfffbfbbg33/ag59/ag11/bg250/dg11/bg41/dg17/9bbg233/bg42/effffbg34/effffbbb",
  "bg63/bg29/ag138/7g47/dg35/dfffffffffabg28/9g53/bfbfffbag28/bfbg29/bg39/dfffffbfffffbff",
  "fffbbbg47/7g30/eg15/eg125/bbg11/7g15/ceg12/7fffffdg10/bg24/3ffffbffffdfdffffbbg36/eg11",
  "/7g51/efffffeffffabbg53/dg27/9ff7ffeg12/bbg156/7g38/dff7g14/dg111/"]

/-- Packed bitset 57 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask57 : Nat := sunMask% [
  "g262/7fffffbg57/9fbg11/7g27/dffdffffbg17/7dg14/9f7fffffffff9fffffbg36/ag17/bg41/ag262/",
  "dg13/7g21/df7g15/dfffffbg11/9bbg71/7g123/dg24/bg12/bg34/bfffffffeffffbg34/effffbbg66/b",
  "fffff75g21/ag125/bg12/7g93/bbg28/bg53/bfbffffag30/bdg29/dfffffdfffffdg26/dg11/dffffffb",
  "bg18/4g26/ef7ffffff7g14/df75g21/eg125/bbfffffffffeg17/cg13/7ffffbg12/bg23/bfffffffffdf",
  "fffffbbg18/6g17/eg11/7fffeg19/7g27/efffffeffffabbg46/eg34/9ff7ffeg12/bbg111/bg29/bg11/",
  "dg23/dg17/bff7g14/9g111/"]

/-- Packed bitset 58 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask58 : Nat := sunMask% [
  "g122/bg18/bg10/bffffffff7fffff7g26/bffffffbg60/bfffffbg53/7fff9fbbg26/9g11/bffbg38/dg1",
  "3/dfffffbg34/eg59/eg124/dg11/cg17/ag13/ebg10/dfffffdg35/dg21/bfbg15/dbg10/bbbg39/dg17/",
  "9f3fffffeg47/efffff7g17/7g23/eg120/bg10/bg30/7g11/effffbg24/7g14/bbbfffffeg53/6g17/77g",
  "15/ag138/7g41/7fffffdg35/dfffff7fffebg84/bffffag28/afbg29/bg27/effeffffffffdg13/effffb",
  "bg78/eg15/eg125/bbfffffffffdg17/ceg12/efffffdg10/bg24/3ffffbffffffcffffb3g36/eg11/7g29",
  "/7g27/effffabbbg47/7g11/bg20/bff7g15/bbg156/7g41/7g126/"]

/-- Packed bitset 59 in the quad geo2r08neg z certificate. -/
noncomputable def certificateQuadGeo2R08NegZMask59 : Nat := sunMask% [
  "g122/bg71/bffffffbg60/7fffffbg53/7fffdfbg11/7g69/9f7fffffffff9fffffbg36/eg306/bg15/dg5",
  "3/dg17/9f3fffffeg11/7g35/eg47/eg118/bg12/bg30/7g11/effffbg11/eg22/effffbbffffffeg53/ef",
  "ffff9g28/ag125/bg12/7g47/dg41/7fffdbg28/dg55/bffffeg30/bg60/effffffffdg12/eeffffbbg47/",
  "7ffffff7g10/dg12/eg15/eg100/bg11/bg12/bbg27/dg13/6fffffdfffffdffffbbg23/bffffbffffdfef",
  "fffb3g36/eg11/7g51/efffffefffffbbg48/7g32/bff7g15/bbg141/bg14/7g38/9ff7g14/9g111/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R08NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R08NegZMask1
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R08NegZMask2
private noncomputable def m5 : Nat := (sunMask% ["g2592/"])
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := certificateQuadGeo2R08NegZMask3
private noncomputable def m8 : Nat := certificateQuadGeo2R08NegZMask4
private noncomputable def m9 : Nat := certificateQuadGeo2R08NegZMask5
private noncomputable def m10 : Nat := (sunMask% ["g2592/"])
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := certificateQuadGeo2R08NegZMask6
private noncomputable def m13 : Nat := certificateQuadGeo2R08NegZMask7
private noncomputable def m14 : Nat := certificateQuadGeo2R08NegZMask8
private noncomputable def m14c0 : Nat := certificateQuadGeo2R08NegZMask9
private noncomputable def m15 : Nat := (sunMask% ["g2592/"])
private noncomputable def m16 : Nat := (sunMask% ["g2592/"])
private noncomputable def m17 : Nat := certificateQuadGeo2R08NegZMask10
private noncomputable def m18 : Nat := (sunMask% ["g2592/"])
private noncomputable def m19 : Nat := (sunMask% ["g2592/"])
private noncomputable def m20 : Nat := certificateQuadGeo2R08NegZMask11
private noncomputable def m21 : Nat := certificateQuadGeo2R08NegZMask12
private noncomputable def m22 : Nat := certificateQuadGeo2R08NegZMask13
private noncomputable def m23 : Nat := (sunMask% ["g2592/"])
private noncomputable def m24 : Nat := (sunMask% ["g2592/"])
private noncomputable def m25 : Nat := certificateQuadGeo2R08NegZMask14
private noncomputable def m26 : Nat := certificateQuadGeo2R08NegZMask15
private noncomputable def m27 : Nat := certificateQuadGeo2R08NegZMask16
private noncomputable def m27c0 : Nat := certificateQuadGeo2R08NegZMask17
private noncomputable def m28 : Nat := certificateQuadGeo2R08NegZMask18
private noncomputable def m29 : Nat := certificateQuadGeo2R08NegZMask19
private noncomputable def m30 : Nat := certificateQuadGeo2R08NegZMask20
private noncomputable def m31 : Nat := certificateQuadGeo2R08NegZMask21
private noncomputable def m32 : Nat := certificateQuadGeo2R08NegZMask22
private noncomputable def m33 : Nat := certificateQuadGeo2R08NegZMask23
private noncomputable def m34 : Nat := certificateQuadGeo2R08NegZMask24
private noncomputable def m35 : Nat := certificateQuadGeo2R08NegZMask25
private noncomputable def m36 : Nat := certificateQuadGeo2R08NegZMask26
private noncomputable def m37 : Nat := certificateQuadGeo2R08NegZMask27
private noncomputable def m38 : Nat := certificateQuadGeo2R08NegZMask28
private noncomputable def m39 : Nat := certificateQuadGeo2R08NegZMask29
private noncomputable def m40 : Nat := certificateQuadGeo2R08NegZMask30
private noncomputable def m41 : Nat := certificateQuadGeo2R08NegZMask31
private noncomputable def m42 : Nat := certificateQuadGeo2R08NegZMask32
private noncomputable def m43 : Nat := certificateQuadGeo2R08NegZMask33
private noncomputable def m44 : Nat := certificateQuadGeo2R08NegZMask34
private noncomputable def m45 : Nat := certificateQuadGeo2R08NegZMask35
private noncomputable def m46 : Nat := certificateQuadGeo2R08NegZMask36
private noncomputable def m47 : Nat := certificateQuadGeo2R08NegZMask37
private noncomputable def m48 : Nat := certificateQuadGeo2R08NegZMask38
private noncomputable def m48c0 : Nat := certificateQuadGeo2R08NegZMask39
private noncomputable def m49 : Nat := certificateQuadGeo2R08NegZMask40
private noncomputable def m50 : Nat := certificateQuadGeo2R08NegZMask41
private noncomputable def m51 : Nat := certificateQuadGeo2R08NegZMask42
private noncomputable def m52 : Nat := certificateQuadGeo2R08NegZMask43
private noncomputable def m53 : Nat := certificateQuadGeo2R08NegZMask44
private noncomputable def m54 : Nat := certificateQuadGeo2R08NegZMask45
private noncomputable def m55 : Nat := certificateQuadGeo2R08NegZMask46
private noncomputable def m56 : Nat := certificateQuadGeo2R08NegZMask47
private noncomputable def m57 : Nat := certificateQuadGeo2R08NegZMask48
private noncomputable def m58 : Nat := certificateQuadGeo2R08NegZMask49
private noncomputable def m59 : Nat := certificateQuadGeo2R08NegZMask50
private noncomputable def m60 : Nat := certificateQuadGeo2R08NegZMask51
private noncomputable def m61 : Nat := certificateQuadGeo2R08NegZMask52
private noncomputable def m62 : Nat := certificateQuadGeo2R08NegZMask53
private noncomputable def m63 : Nat := certificateQuadGeo2R08NegZMask54
private noncomputable def m64 : Nat := certificateQuadGeo2R08NegZMask55
private noncomputable def m65 : Nat := certificateQuadGeo2R08NegZMask56
private noncomputable def m66 : Nat := certificateQuadGeo2R08NegZMask57
private noncomputable def m67 : Nat := certificateQuadGeo2R08NegZMask58
private noncomputable def m68 : Nat := certificateQuadGeo2R08NegZMask59

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 59096, 72362, 39813, 22381, 25041, 50289, 141095, 101935, 28893, 70622, 91495, 27953,
    164014, 28055, 59400, 42039, 38507, 306, 120330, 44236, 6957, 141781, 120619, 140280, 91567,
    201860, 100745, 107024, 140257, 120600, 182964, 84367, 722, 692, 97919, 59605, 120577, 29677,
    134098, 114288, 65144, 32072, 141747, 189784, 97858, 128601, 18326, 86465, 18376, 1271, 34356,
    60108, 22920, 44996, 96415, 43489, 51174, 25350, 73080, 25614, 162273, 128636, 25709, 25713,
    41330, 25544, 118298, 33759, 45074, 45248, 98141, 7963, 17985, 18361, 96227, 24291, 109042,
    81667, 162975, 64340, 204024, 2746, 2752, 115368, 151133, 60399, 121813, 127524, 158525, 1954,
    26014, 128908, 2850, 206500, 121345, 42632, 169495, 214814, 109226, 158546, 76962, 92562,
    96442, 125654, 70891, 89852, 71289, 115619, 130231, 187880, 142009, 39208, 54175, 109469,
    136351, 136367, 134805, 203926, 93016, 23597, 113489, 157492, 54296, 107394, 169100, 211326,
    96931, 115669, 125869, 61329, 38927, 119358, 141840, 136565, 117776, 52401, 178317, 119360,
    71391, 164392, 119539, 121778, 64374, 119988, 198337, 91958, 146845, 1983, 65393, 61452,
    172868, 35265, 77029, 35293, 45740, 134271, 99019, 195474, 45894, 142143, 39928, 86424, 19867,
    52548, 65517, 35399, 66880, 96317, 98321, 47530, 130044, 61757, 130287, 35794, 11877, 141349,
    32562, 164629, 178465, 120125, 61956, 159826, 19451, 115756, 2557, 155857, 155220, 54130,
    31058, 64549, 138235, 61231, 11607, 70472, 35188, 113063, 125825, 47185, 142037, 32350,
    142262, 53413, 112580, 108083, 39300, 47680, 237064, 115807, 71713, 142073, 129561, 78391,
    19675, 101702, 136601, 142086, 141861, 65410, 100843, 92066, 24390, 136848, 194215, 96260,
    141923, 60963, 46533, 105902, 106551, 51772, 149351, 91919, 102229, 8920, 136763, 101180,
    78850, 73436, 79814, 46864, 3089, 115711, 88087, 138465, 52244, 86085, 89979, 202030, 130020,
    64501, 142310, 54033, 102887, 237266, 100853, 114255, 184321, 78866, 118804, 108130, 142026,
    121590, 126980, 125377, 26352, 8755, 107936, 162946, 134253, 45810, 42465, 99247, 142282,
    96147, 32522, 117852, 147758, 61733, 120051, 92707, 119052, 60613, 20483, 237549, 136678,
    150091, 114657, 148040, 62301, 142490, 178543, 142496, 67136, 219320, 180050, 54950, 116144,
    116175, 243677, 69727, 109770, 181072, 181089, 135061, 82907, 116213, 129010, 130806, 160584,
    142764, 4692, 146590, 223666, 142778, 142805, 245883, 130828, 85899, 142880, 142938, 138822,
    224193, 130873, 122624, 231419, 142997, 204289, 165467, 62418, 231933, 199192, 229944, 36452,
    143017, 129068, 55557, 250955, 122677, 122710, 143081, 151697, 127019, 62452, 122745, 74878,
    88780, 80098, 122780, 62467, 143123, 86916, 143145, 204349, 265592, 244279, 150402, 237687,
    237709, 86977, 143194, 143209, 13574, 143344, 231458, 160823, 135237, 143381, 153035, 226651,
    143401, 131274, 55883, 241074, 160852, 215198, 143417, 143445, 143462, 131393, 93707, 198392,
    78240, 143786, 245922, 263954, 122913, 168190, 118799, 143840, 143909, 136451, 56402, 143962,
    100611, 250381, 135388, 116909, 212833, 127263, 144067, 249947, 37282, 161230, 135430, 97060,
    254380, 99971, 259835, 144096, 144115, 136464, 120240, 30532, 180659, 144169, 104201, 72104,
    144191, 216871, 23791, 113806, 100285, 243364, 67624, 94741, 258429, 6369, 94790, 6413, 43264,
    107890, 144566, 144588, 250856, 132716, 233697, 111594, 212363, 203607, 215447, 202683,
    174389, 132796, 144639, 144646, 144681, 144700, 144707, 63374]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [206173, 94963, 132887, 216712, 144751, 27645, 196430, 43325, 129187, 246182, 6642, 105066,
    111682, 49290, 49318, 132940, 221883, 118659, 72320, 196539, 133317, 144886, 226129, 49706,
    144924, 174893, 144944, 182027, 238151, 49813, 144972, 101580, 97799, 145114, 145136, 145152,
    182142, 21931, 16477, 251832, 76493, 242172, 250023, 58640, 145257, 166961, 234354, 129235,
    254243, 172602, 84045, 124531, 264788, 30814, 101606, 145401, 145413, 135836, 222106, 145439,
    67951, 16783]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [6794]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6794]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22242, 27930, 22218, 6832, 39778, 118218, 63826, 33610, 16972, 17097, 167688, 137408, 50313,
    33624, 22601, 145450, 33644, 27936, 163657, 22747, 7090, 59292, 488, 168354, 117523, 68974,
    126796, 173672, 7038, 65011, 120512, 198, 41106, 97631, 127408, 22646, 50403, 135864, 7004,
    63779, 7122, 50857, 17044, 33686, 28555, 106387, 146793, 69192, 70966, 239186, 7415, 8085,
    97877, 91868, 118992, 17547, 59556, 128778, 137797, 29481, 129312, 134208, 29600, 50845,
    68441, 64296, 167275, 107192, 105857, 59234, 95887, 96040, 40996, 17381, 141079, 117573,
    17952, 1157, 42381, 7636, 84637, 60320, 183005, 91615, 91820, 22992, 66003, 40304, 168807,
    115168, 129360, 25208, 65198, 69438, 142105, 192365, 176868, 68890, 42227, 28608, 70748, 7978,
    97541, 50572, 18060, 34351, 113589, 114313, 200887, 52428, 117737, 102471, 78363, 201316,
    150027, 112469, 134224, 175579, 45372, 61482, 43650, 70366, 108959, 155329, 45862, 26027,
    43957, 66181, 134496, 18637, 101072, 84566, 114510, 102772, 93212, 115715, 66574, 99680,
    210993, 23562, 164650, 145722, 127950, 145731, 53460, 142347, 68080, 68844, 120712, 41352,
    183768, 184939, 121145, 136812, 119861, 193469, 19065, 174587, 174312, 99482, 174624, 167764,
    129589, 46569, 180957, 219197, 137904, 92305, 121407, 3087, 3136, 193255, 80045, 35773,
    146944, 92926, 168734, 118741, 11425, 196978, 173147, 85110, 137927, 198755, 226619, 129002,
    115761, 194804, 108056, 114230, 12043, 102613, 190158, 54224, 4044, 10797, 194257, 35735,
    130252, 93129, 114643, 157611, 103333, 242845, 4204, 116053, 55011, 204226, 230434, 83069,
    110047, 13352, 62528, 224491, 265496, 224539, 36827, 162484, 167551, 257722, 168767, 250581,
    123124, 56515, 255750, 56579, 161367, 181825, 241362, 135582, 257399, 206391, 232123, 137276,
    129166, 132923, 113022, 77811, 188211, 89084, 49766, 251585, 239585, 253853, 39709, 261427,
    220981, 203687, 24988, 156327, 124679, 89595, 198536, 265610, 223548]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [6786]
private theorem eq5 : m4 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [6786]
private theorem eq6 : m4 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [6800, 41983, 33545, 63749, 33945, 59140, 95797, 22458, 115024, 28496, 7139, 6870, 59814, 59359,
    40237, 67955, 34127, 118234, 149831, 115126, 60754, 50913, 34454, 92873, 126929, 81435, 17787,
    7694, 115040, 124933, 8643, 45345, 141417, 26744, 115429, 69234, 4027, 54326, 93072, 7752,
    184699, 95990, 18344, 59693, 60301, 45175, 91675, 59802, 31375, 117727, 86286, 24376, 3699,
    32447, 92195, 189995, 115388, 35355, 107952, 134590, 164775, 92726, 147688, 127919, 3982,
    70443, 3601, 54834, 248156, 116075, 78155, 248167, 136436, 264398, 140610, 116389, 55897,
    21153, 227070, 72611, 205037, 98646]
private theorem eq7 : m4 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [41983, 95797, 136255, 22458, 168394, 44122, 135885, 7139, 59359, 135855, 59408, 6870, 22713,
    22530, 127366, 17310, 34127, 141247, 115040, 17668, 59693, 7998, 203140, 149972, 126929,
    95990, 18252, 18344, 50913, 34146, 22970, 218951, 125100, 26744, 164775, 92865, 66579, 4027,
    120534, 95964, 80713, 118263, 31330, 118276, 7461, 100155, 129335, 91675, 107929, 78673,
    124933, 120359, 86286, 219182, 2831, 24376, 174289, 3699, 92195, 102274, 189995, 141417,
    11227, 96862, 185204, 125787, 70462, 11705, 73463, 24803, 54326, 69377, 103306, 248156, 4263,
    109795, 254951, 140610, 252353, 219676, 191232, 98646, 124157, 251567]
private theorem eq8 : m4 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [187298, 44122, 63826, 22713, 65011, 28555, 50313, 136255, 22458, 145450, 127408, 31199, 117523,
    149831, 168394, 22747, 63779, 59408, 145, 120534, 59317, 127366, 17310, 22530, 120557, 70966,
    50688, 80732, 44597, 218951, 193056, 125002, 118234, 44551, 59556, 28022, 126796, 1033, 34144,
    29600, 189831, 106387, 44663, 89720, 89733, 128778, 51221, 97877, 137797, 64024, 7636, 120712,
    91526, 183005, 65196, 34450, 8114, 129343, 60334, 17668, 78673, 44396, 118992, 136747, 134426,
    96040, 18232, 168807, 91868, 33775, 124933, 1157, 42381, 45153, 96116, 2831, 82483, 39271,
    95964, 64077, 25208, 60029, 79621, 51493, 134224, 45359, 70366, 2204, 23334, 61842, 125787,
    24737, 109153, 127712, 194804, 195362, 3558, 54265, 24803, 194278, 100193, 82142, 80713,
    68844, 7461, 112377, 97541, 145628, 73292, 85844, 155457, 115326, 136591, 121166, 201316,
    190031, 129572, 2103, 174289, 164571, 129589, 23055, 102274, 141381, 127605, 9806, 84566,
    35361, 46223, 35773, 176868, 66577, 85050, 53118, 26865, 129711, 224372, 185204, 32675,
    185405, 11588, 26888, 108148, 119027, 122128, 138284, 122147, 134841, 4027, 73463, 74123,
    145731, 93446, 53460, 69377, 121702, 101969, 31330, 115168, 125100, 187904, 201124, 169048,
    102471, 214449, 136812, 115277, 9713, 136831, 174312, 32458, 127200, 125577, 98005, 46556,
    29655, 136549, 80045, 80977, 195527, 246355, 92703, 28218, 69317, 127919, 96862, 61807, 10309,
    61870, 117905, 134611, 93342, 11630, 145711, 145722, 108167, 130252, 27000, 67115, 47696,
    4611, 4630, 55255, 185684, 83069, 142797, 90360, 254951, 20664, 127229, 210252, 13352, 120172,
    227641, 79220, 140614, 131240, 265496, 252353, 192879, 36827, 219676, 93673, 77703, 137130,
    196116, 43062, 167551, 67434, 37076, 252057, 227215, 238477, 56515, 161338, 14482, 129109,
    161367, 263973, 169220, 262856, 139594, 225539, 40367, 135582, 128389, 259421, 49196, 167643,
    244466, 264873, 129166, 129177, 193198, 132923, 97279, 113022, 188211, 135666, 230951, 91216,
    37987, 146288, 146331, 133628, 239699, 133706, 230633, 90574, 265003, 220983, 133804, 203687,
    192111, 262219, 187212, 58775, 16644, 145288, 156327, 89595, 158402, 223548, 124768, 255915,
    238515]
private theorem eq9 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 1, -4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [6786]
private theorem eq10 : m9 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [6786]
private theorem eq11 : m9 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [22242, 41983, 29123, 22218, 95797, 17097, 33624, 167688, 22601, 16972, 39778, 137408, 102083,
    97631, 68974, 135885, 488, 118218, 120512, 173672, 7090, 7038, 17044, 27936, 293, 163657,
    50857, 7004, 50787, 8085, 107929, 107192, 70699, 34127, 45052, 17547, 64296, 22992, 34541,
    29481, 17381, 7415, 22970, 141079, 203140, 91615, 117573, 91820, 77074, 101939, 184590, 7978,
    40304, 1224, 129360, 7998, 120803, 41352, 127753, 24376, 45372, 26027, 43957, 134496, 193716,
    85092, 10425, 4044, 95879, 17952, 200690, 118263, 70748, 50572, 34351, 84637, 244158, 2735,
    150027, 19065, 61482, 43650, 45862, 134276, 66181, 219197, 170363, 121407, 3136, 93212,
    129673, 66574, 173147, 115761, 65550, 210993, 23562, 108056, 54224, 11705, 2593, 10797, 35735,
    230434, 146602, 48023, 131260, 265090, 212538, 217858, 131507, 214524, 100227, 57534, 98646,
    43793, 87160, 237003, 250341, 239585, 41873, 253853, 189539, 265610]
private theorem eq12 : m9 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [44096, 22218, 95797, 57, 33624, 43928, 44243, 87395, 120511, 172, 51202, 173711, 70699, 22464,
    43514, 27936, 45052, 120803, 155682, 135864, 41988, 18183, 34127, 101939, 100170, 70744, 1224,
    141206, 203140, 78641, 118263, 80750, 44853, 7415, 95887, 100155, 17787, 900, 24331, 1335,
    175268, 129360, 7998, 89690, 124900, 121114, 29920, 103026, 71098, 24376, 92092, 24625, 92114,
    45444, 125600, 46963, 127177, 10459, 115775, 65532, 129729, 121098, 100828, 82072, 54224,
    90175, 129763, 200690, 184590, 91675, 59803, 89874, 77144, 184939, 78830, 117744, 1910, 28926,
    19065, 125530, 121253, 79789, 138016, 113324, 173031, 105934, 19155, 45961, 134496, 175553,
    219197, 170363, 79662, 194231, 81232, 77377, 96634, 61184, 67044, 217195, 23573, 10596, 26941,
    88247, 11709, 4069, 148007, 10797, 213011, 65641, 36494, 183902, 138924, 4837, 146480, 131260,
    145963, 48063, 93594, 265090, 14257, 94108, 254191, 171692, 256062, 203280, 94219, 181825,
    124005, 246829, 111672, 98646, 223347, 250333, 87160, 250341, 126642, 127318, 220297, 50207,
    87368]
private theorem eq13 : m9 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [59100, 44096, 187298, 57, 95797, 44129, 127366, 50313, 101935, 77909, 31199, 91495, 167820,
    33599, 17253, 44374, 120511, 50371, 22586, 78658, 188281, 43928, 50688, 120557, 96017, 39843,
    80732, 218951, 175796, 44597, 118700, 137664, 44551, 28202, 225607, 182929, 78293, 50928,
    117609, 44730, 65196, 17668, 45004, 7227, 124941, 69194, 128764, 129343, 45052, 44917, 7998,
    73080, 81040, 45020, 32064, 1335, 44853, 60108, 203966, 170174, 137782, 137797, 25544, 18361,
    120869, 134426, 128636, 31330, 1095, 118282, 112377, 96116, 101939, 137813, 25709, 59803,
    184699, 96252, 107093, 45616, 127542, 2831, 138307, 134238, 19064, 2850, 127818, 45706, 2162,
    125530, 210906, 138016, 120971, 92167, 46535, 125577, 24625, 92114, 127836, 73796, 51772,
    101002, 137865, 97584, 92262, 96442, 9816, 47339, 52605, 138156, 138447, 126969, 65532,
    121066, 121573, 61184, 138233, 129729, 86603, 121590, 234120, 73703, 78124, 53373, 108167,
    54263, 10777, 96924, 216350, 69377, 115288, 18951, 121747, 115326, 108871, 125226, 134300,
    46428, 1632, 125507, 60935, 79926, 52037, 174612, 128916, 151937, 125310, 138060, 138362,
    140443, 18585, 100789, 149351, 45444, 145637, 125600, 52142, 29655, 19225, 137877, 121945,
    109073, 46677, 137904, 81640, 25809, 46117, 138426, 9952, 138169, 138457, 81843, 146680, 2367,
    80041, 80977, 77377, 47514, 195527, 47530, 101209, 11848, 35794, 242772, 26761, 138213,
    217414, 125797, 147809, 121029, 24737, 9566, 67044, 127712, 100892, 87467, 122112, 71669,
    26941, 88247, 138266, 47210, 10656, 11717, 4069, 82592, 118364, 39271, 130159, 125859, 119951,
    121114, 79875, 118779, 81691, 78830, 121760, 61375, 119956, 78391, 71391, 136591, 204024,
    137974, 60385, 137985, 117628, 138323, 79789, 91919, 42254, 138371, 101069, 127594, 155793,
    51598, 138586, 52671, 137621, 87829, 26647, 79662, 212404, 184280, 117866, 3112, 35361, 81232,
    147663, 96597, 92689, 146944, 93222, 46963, 54430, 228196, 107072, 90149, 90161, 122357,
    73463, 138602, 122202, 85760, 211326, 93058, 61354, 136297, 170267, 184471, 51493, 71122,
    203995, 52538, 170484, 164945, 134550, 54386, 78104, 198907, 81867, 107115, 86792, 2609,
    91049, 257025, 195641, 142454, 62167, 134944, 12252, 114628, 170841, 115966, 54709, 77641,
    138822, 135163, 24855, 127231, 126108, 65641, 258907, 151619, 62418, 244862, 255512, 190730,
    36494, 217666, 83306, 183129, 152619, 138886, 185828, 85915, 138924, 4824, 157781, 152766,
    13352, 126170, 252594, 233319, 103704, 152785, 222435, 139007, 27283, 139023, 177384, 156029,
    87006, 139055, 205736, 245298, 139132, 139142, 135220, 258644, 193507, 139193, 5123, 223922,
    135237, 253345, 158702, 48063, 262920, 252353, 139235, 160164, 145977, 80200, 252046, 139270,
    176333, 191143, 37175, 203255, 259201, 78258, 30456, 97060, 139391, 194616, 139401, 123317,
    123354, 171709, 234715, 139424, 104201, 104210, 263979, 94219, 225953, 113116, 80344, 224864,
    255134, 139466, 75492, 230712, 131987, 205857, 139491, 139514, 101778, 137190, 209730, 229651,
    220462, 224905, 242533, 191337, 181692, 156964, 48898, 204951, 63061, 177802, 243193, 148615,
    114990, 104500, 153588, 37428, 265628, 204962, 163223, 210451, 212657, 144555, 262856, 249782,
    139594, 63272, 233693, 264224, 139643, 157017, 241344, 37707, 63341, 240713, 139695, 124005,
    208378, 37727, 139708, 67678, 259245, 41794, 259421, 139749, 63374, 128421, 49220, 37825,
    139811, 257345, 111672, 139827, 27649, 139856, 139884, 191677, 49290, 139899]
private theorem eq14c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -1, -2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [139916, 191689, 57629, 139973, 113022, 132978, 197322, 101514, 144811, 149697, 133207, 172230,
    141620, 136709, 140042, 133295, 140058, 105220, 188211, 238371, 178017, 135666, 133331,
    250333, 226129, 158229, 166627, 141006, 261777, 140102, 89085, 49802, 133440, 261796, 140124,
    140147, 251723, 246936, 58640, 149118, 89371, 21988, 124500, 140172, 84045, 262219, 58752,
    38333, 16644, 140191, 156327, 126697, 27883, 126706, 240872, 127091, 124698, 95755, 50199,
    84293, 230649, 59030]
private theorem eq14c450 : m14c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -1, -2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -1, -2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [6794]
private theorem eq15 : m14 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, -1, -4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [6794]
private theorem eq16 : m14 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, -3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [72362, 63826, 44122, 89677, 87395, 59291, 28893, 149831, 17154, 40778, 68820, 141095, 136255,
    24027, 50338, 59443, 72379, 189636, 59317, 17310, 145, 70622, 120534, 63946, 100745, 137742,
    140280, 201860, 140257, 91567, 8322, 820, 129280, 201250, 84367, 248510, 135864, 42381, 7524,
    213124, 101692, 8063, 136747, 173711, 78673, 162273, 78641, 78753, 155682, 44396, 45196,
    129360, 81353, 134206, 180170, 51386, 65144, 1279, 141206, 114288, 89733, 64024, 124900,
    106387, 95964, 41330, 68844, 22951, 1224, 98175, 128593, 101969, 1033, 45248, 97541, 169495,
    61231, 74123, 80713, 96040, 45132, 91705, 77144, 202014, 118321, 42465, 137575, 125652, 86454,
    29818, 93342, 88186, 136349, 115653, 217195, 11630, 128886, 122147, 53413, 134848, 39300,
    127989, 64077, 45105, 18232, 45153, 98141, 102471, 214449, 29939, 71098, 100806, 9713, 174289,
    73518, 138344, 100176, 225688, 79943, 38992, 106551, 45894, 134310, 117637, 101712, 127605,
    101023, 85718, 10951, 101109, 80946, 73829, 115520, 134720, 194231, 86085, 35440, 73881,
    32675, 185405, 125787, 114255, 167352, 11588, 82483, 134805, 70462, 88208, 73694, 175995,
    122128, 134841, 4027, 32732, 67115, 47696, 118298, 1157, 900, 125100, 120359, 201124, 103026,
    167368, 151133, 193633, 1983, 214388, 174312, 92092, 127200, 129589, 23055, 45961, 121912,
    141381, 66407, 129911, 134710, 134358, 81217, 20043, 230405, 65513, 82305, 138497, 190082,
    130287, 64503, 69579, 141349, 165058, 136367, 108148, 100828, 119027, 82072, 3558, 194278,
    85879, 256752, 20664, 130873, 87507, 257309, 244138, 55527, 145862, 83267, 69853, 126134,
    122710, 80098, 122780, 145883, 254977, 140614, 217767, 93476, 190891, 236435, 55736, 101766,
    13778, 232173, 242315, 153035, 131274, 100223, 171428, 128179, 37188, 209003, 123176, 56515,
    141562, 254191, 48515, 123455, 5692, 120240, 180659, 123480, 161367, 173304, 128271, 144191,
    112896, 191279, 188699, 14622, 136207, 236924, 117113, 81033, 144588, 225384, 135582, 117424,
    228685, 49196, 132889, 260584, 146750, 63440, 235394, 149712, 247218, 265431, 215532, 135711,
    233021, 231139, 49736, 206327, 49813, 141020, 76498, 76522, 254241, 192111, 244017, 105773,
    16679, 89595, 220297]
private theorem eq17 : m14 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -1, -4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [6794]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, -1, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [6794]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, -3, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [20, 23970, 25041, 22381, 172, 44236, 70699, 28555, 42039, 33624, 43514, 44663, 44243, 22676,
    51202, 41988, 17787, 18376, 128778, 126796, 27936, 18183, 34127, 200690, 7963, 1004, 91868,
    60334, 544, 97877, 95887, 95990, 43489, 34255, 118271, 43475, 40304, 18326, 7636, 96415, 1315,
    115168, 120803, 81442, 118992, 169048, 119360, 2746, 121813, 119988, 92066, 32458, 209316,
    102274, 89788, 89979, 100855, 128996, 10459, 11709, 129763, 79479, 54296, 29890, 115669,
    130252, 27000, 100170, 86182, 96227, 18067, 129561, 43599, 64340, 121128, 204043, 1910,
    115277, 134468, 129859, 2905, 121253, 43546, 2204, 24390, 164915, 105934, 45876, 129478,
    175553, 158546, 89853, 79814, 52244, 46223, 11858, 11877, 127177, 64545, 65273, 77423, 82523,
    157492, 62081, 109504, 24803, 47680, 115807, 142073, 36393, 129068, 183902, 4837, 86977,
    131260, 143401, 145963, 262769, 127255, 238477, 94108, 256062, 123562, 181825, 250856, 212276,
    27645, 98646, 246182, 223347, 87160, 251514, 238151, 250178, 150280, 220983, 129235, 41924,
    127318, 124661, 87368]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -1, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [40410, 179079, 6843, 23970, 25041, 24109, 172, 40252, 25085, 30888, 118218, 78196, 70715,
    59495, 44166, 40281, 29468, 39778, 17044, 127132, 78554, 39894, 120512, 30913, 41988, 16909,
    91853, 25064, 78571, 18273, 28525, 7836, 44243, 18183, 18376, 25267, 32012, 97524, 24541,
    125161, 247330, 194695, 34095, 544, 34255, 151105, 79752, 174417, 9098, 7963, 31490, 86182,
    17787, 18326, 7636, 91868, 175268, 45276, 51953, 73315, 134468, 115245, 136312, 89788, 61629,
    82176, 140480, 100536, 95887, 23156, 100170, 118271, 1004, 64279, 170072, 86169, 200144,
    149998, 64385, 129859, 113863, 2905, 183046, 189863, 136083, 89853, 86538, 51618, 46102,
    192547, 65496, 10036, 66925, 128996, 127181, 175957, 112431, 65273, 73717, 79477, 46326,
    86812, 169106, 181334, 244181, 183902, 259753, 202357, 140741, 131260, 262769, 171411, 224706,
    261819, 140842, 94306, 214027, 87160, 140991, 150426, 251514, 178082, 150875, 237560]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -3, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [40410, 22274, 23970, 29124, 118218, 39778, 44122, 40514, 30888, 24109, 40252, 78196, 28893,
    172, 25085, 40770, 80696, 41988, 16909, 59443, 78554, 65016, 29468, 43402, 24027, 44166,
    135864, 127132, 39894, 59291, 17044, 31422, 140250, 59495, 68820, 28446, 25147, 126796, 25064,
    72379, 84410, 91853, 120512, 38894, 87395, 91741, 97868, 136747, 137742, 59546, 34255, 78641,
    18273, 1224, 25267, 129280, 124900, 162273, 155682, 38628, 24541, 213124, 72793, 7277, 65348,
    32012, 140309, 7836, 97923, 59370, 95964, 118271, 68000, 34095, 151105, 174417, 101969, 23156,
    1033, 129360, 141204, 86169, 81353, 194695, 79752, 97524, 51483, 45132, 7636, 900, 98175,
    175268, 65142, 51917, 243705, 96454, 167954, 35440, 170059, 1000, 86052, 31490, 64279, 188648,
    170072, 45153, 151809, 151895, 51953, 73315, 147445, 149998, 64385, 134468, 68356, 60889,
    73518, 66365, 136083, 38992, 125123, 129448, 45935, 23055, 29997, 121361, 136312, 125331,
    125652, 86454, 86538, 51618, 46102, 61712, 96582, 65496, 11227, 125366, 165058, 88208, 175995,
    87475, 82548, 73717, 126994, 169106, 78740, 18232, 45196, 45276, 125100, 19618, 119981,
    214449, 180468, 78416, 1513, 121205, 172868, 113863, 2905, 80844, 164915, 51821, 121912, 9777,
    125321, 89827, 89853, 140374, 179878, 69290, 70373, 53601, 46142, 192547, 183287, 65513,
    41439, 10036, 130020, 73881, 100536, 128996, 140518, 112431, 65273, 62021, 109181, 82072,
    54226, 82563, 67083, 125855, 79477, 39971, 62078, 86812, 134848, 93137, 210211, 241032,
    122607, 83267, 126134, 122710, 4837, 13370, 4991, 140614, 13605, 259753, 140741, 99803,
    153035, 257278, 143416, 140799, 224706, 123176, 140828, 56515, 202505, 254177, 251675, 263032,
    128271, 144191, 140842, 81033, 151063, 243529, 261697, 250099, 243739, 253233, 254584, 100362,
    202619, 144588, 75908, 175074, 265431, 222311, 49619, 241952, 231139, 141020, 141027, 205454,
    192111, 156315, 84129, 124640, 89595]
private theorem eq22 : m14 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -3, -4) (1, 1, 0) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat := [6794]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, -5, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [6794]
private theorem eq24 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, -7, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [179079, 25041, 149831, 17154, 50338, 63826, 40281, 7147, 63863, 163975, 189636, 28414, 89677,
    63946, 70622, 120534, 18183, 34295, 44692, 114288, 18326, 34569, 544, 231712, 42117, 17976,
    80750, 45180, 7530, 247330, 91567, 124965, 174312, 101093, 73835, 68876, 96335, 32675, 17310,
    45072, 95887, 118298, 64077, 96040, 43475, 45105, 1279, 18067, 28525, 89733, 128593, 71098,
    102699, 98195, 136831, 125270, 46518, 169495, 32139, 127605, 89788, 134710, 115520, 175213,
    115715, 114255, 127181, 134805, 99710, 217195, 122147, 121702, 255705, 183902, 215223, 136207,
    75576, 106210, 226047, 104587, 135578, 49736, 49813, 58724]
private theorem eq25 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -5, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [77892, 179079, 68781, 42305, 6861, 16928, 25041, 17154, 97492, 59300, 7147, 28414, 51198,
    63863, 78329, 25003, 18183, 201250, 136255, 119678, 44986, 124965, 180174, 101101, 42117,
    38611, 120803, 44630, 44692, 128593, 147883, 137573, 129617, 68876, 175213, 32675, 121050,
    99710, 128868, 24291, 40460, 80750, 1209, 18351, 34569, 45180, 96226, 18067, 106615, 120391,
    102699, 98195, 45759, 125270, 32139, 89788, 129911, 159814, 11091, 61144, 26676, 47494, 10062,
    96335, 81260, 11525, 121651, 239865, 183902, 75576, 166106, 48891, 261967, 171859, 252806,
    186608, 240273, 135578, 67701, 263645, 141174, 50139]
private theorem eq26 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -7, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [95797, 22381, 70301, 167117, 117523, 105, 29351, 7034, 198, 70699, 17310, 33624, 7139, 27936,
    16972, 120512, 127408, 25368, 42039, 22458, 43427, 192221, 44440, 64024, 41106, 28559, 65011,
    17044, 167778, 24075, 95948, 95887, 95964, 1157, 91868, 96415, 45153, 115170, 129360, 7998,
    91675, 96227, 17455, 84333, 129343, 120787, 43411, 136280, 17471, 34164, 100763, 124894,
    118276, 1315, 118696, 7415, 234023, 59556, 39841, 31857, 124933, 128778, 45074, 100155,
    120547, 7341, 34295, 118684, 201860, 100747, 97923, 118234, 120613, 118992, 17381, 533,
    127433, 22970, 218951, 90727, 34450, 201854, 8342, 184590, 17839, 106387, 23225, 136747,
    24359, 34127, 80713, 17787, 28022, 187384, 72893, 59719, 80750, 124965, 115040, 125002, 8178,
    51202, 129312, 25713, 63954, 115136, 72989, 41062, 44996, 65051, 799, 7636, 40304, 18107,
    50572, 119539, 203750, 129525, 102449, 89874, 176769, 2735, 121747, 109213, 201316, 204043,
    198337, 1983, 43546, 2204, 182242, 99019, 129589, 138366, 168958, 100789, 77074, 98026,
    219197, 96446, 23086, 213249, 129512, 29232, 3677, 71394, 113364, 28926, 24376, 129859, 8821,
    169064, 3699, 92066, 66341, 32447, 112358, 113316, 173031, 127200, 120944, 120981, 9212,
    105934, 134276, 99247, 219156, 134308, 51821, 91919, 97584, 92262, 134683, 86265, 127594,
    109218, 175553, 19237, 81553, 183564, 92305, 101023, 101072, 129542, 8973, 84566, 246328,
    32522, 98044, 82305, 129663, 119552, 130022, 130044, 115715, 54033, 92942, 93317, 65569,
    79501, 28262, 69234, 4027, 54224, 129744, 85760, 129763, 29890, 44070, 18866, 129561, 8468,
    184939, 169048, 101702, 1954, 91958, 2103, 130262, 35293, 70366, 96260, 8856, 92253, 164478,
    96419, 146705, 76962, 45524, 129909, 134708, 114402, 10951, 129967, 230407, 151181, 101148,
    93189, 114510, 118482, 61151, 52235, 115413, 129673, 164775, 97669, 215969, 99589, 96726,
    90962, 118541, 20264, 127856, 29276, 52963, 114580, 130071, 96359, 3946, 130229, 135937,
    218386, 224392, 126969, 99680, 125787, 127177, 18734, 10486, 108134, 119027, 107390, 10713,
    86107, 80807, 129785, 115669, 121702, 92543, 71348, 121740, 102471, 19065, 134690, 176845,
    129644, 115507, 47343, 196936, 32266, 29257, 129946, 73568, 101117, 88065, 176726, 140465,
    20103, 9986, 159821, 185301, 92624, 3097, 96309, 28218, 69556, 96634, 242772, 182424, 175300,
    2454, 180974, 96772, 10204, 121994, 92469, 3843, 10246, 106079, 214446, 96862, 42282, 179991,
    225291, 10309, 61870, 90071, 117905, 96886, 70443, 11588, 24736, 70462, 234120, 125825,
    112580, 24803, 118364, 141133, 11799, 27000, 107089, 174587, 121253, 73399, 86616, 129977,
    80946, 88087, 9469, 120094, 29866, 130319, 130326, 101237, 96869, 54076, 19510, 130159,
    205594, 130341, 217505, 206520, 130358, 198939, 78446, 130396, 130405, 260670, 157563, 62208,
    152194, 82763, 130480, 214863, 136676, 4204, 116053, 130548, 130572, 130586, 219320, 4347,
    125898, 181131, 265218, 130636, 252571, 136413, 130741, 231061, 247499, 135079, 4611, 257051,
    55255, 130796, 122533, 118001, 237089, 27185, 110068, 126022, 142797, 130832, 152513, 142896,
    110084, 129030, 243892, 171170, 202220, 62383, 130911, 114714, 145862, 74792, 128119, 130938,
    183902, 193499, 130959, 130965, 130979, 13352, 131002, 131034, 177307, 211069, 88804, 83489,
    106888, 255005, 157832, 210317, 5111, 217233, 158658, 116632, 224511, 110529, 137090, 131260,
    145963, 5203, 240503, 265488, 131306, 212187, 265090]
private theorem eq27c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [131443, 93711, 5283, 27371, 21033, 237779, 159931, 101306, 171472, 236199, 158731, 21069,
    175789, 201423, 72598, 153134, 234702, 93817, 203803, 251462, 163529, 48319, 200826, 227752,
    56247, 104054, 131507, 131535, 5486, 118799, 122944, 244334, 128149, 37076, 21334, 165857,
    43161, 250581, 131584, 123124, 14257, 227215, 140798, 75260, 37159, 21420, 37188, 169796,
    131706, 131717, 94108, 178770, 155553, 123285, 128204, 177549, 255750, 98052, 14482, 116993,
    123455, 48669, 131808, 100227, 213761, 131829, 196251, 14642, 131893, 62921, 146511, 131983,
    228990, 132042, 242520, 132086, 132099, 242980, 236131, 118948, 264184, 132160, 132176,
    213822, 235051, 148626, 132307, 210461, 33061, 6032, 240001, 230147, 151432, 101449, 132342,
    94587, 235110, 238440, 94623, 31616, 132544, 210045, 132570, 132591, 123798, 231985, 205037,
    208292, 228126, 104798, 232833, 106480, 132662, 262856, 181825, 132677, 233693, 205073,
    132716, 132755, 40367, 234526, 30612, 63354, 233972, 75947, 184135, 132796, 104961, 6476,
    219986, 132889, 139801, 98646, 6665, 111682, 132927, 132940, 132944, 6729, 113022, 133014,
    197298, 88924, 246868, 133077, 101530, 133142, 133171, 227879, 172244, 28339, 133222, 95256,
    133232, 133257, 87149, 140925, 105220, 238579, 223347, 240904, 251567, 154376, 174893, 133402,
    237003, 133423, 133440, 141012, 133471, 33391, 58052, 133484, 220542, 133500, 251585, 133606,
    41873, 112189, 133706, 178214, 248057, 40737, 192061, 231758, 124425, 133733, 238249, 223464,
    166961, 133823, 158317, 162078, 126642, 133850, 248945, 38312, 22039, 133893, 156350, 133914,
    147316, 133946, 124648, 192171, 208708, 226299, 223554]
private theorem eq27c450 : m27c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1,
  0) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1, 0)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [32, 22218, 72362, 6832, 39778, 29123, 25041, 115024, 68974, 22676, 17132, 17226, 17097, 97631,
    59292, 101931, 6957, 7090, 6870, 59177, 30913, 50289, 50313, 33644, 22646, 266, 59359, 221314,
    488, 25125, 17158, 22464, 22601, 28055, 63865, 135887, 31763, 306, 7122, 6986, 107136, 63779,
    91495, 38507, 29150, 22725, 41047, 59400, 124840, 134208, 64002, 46397, 128743, 64296, 68423,
    7491, 51124, 118263, 609, 43457, 107024, 7353, 50913, 81148, 17547, 8322, 33674, 128601,
    28674, 43949, 117573, 149972, 97877, 84637, 17840, 8022, 248487, 73028, 169469, 97535, 96040,
    68080, 141747, 81442, 107192, 98997, 105857, 189784, 97858, 59783, 164205, 18361, 17592,
    86465, 7189, 18060, 44631, 182964, 84367, 91615, 66579, 42227, 95990, 42381, 33759, 18252,
    17985, 18326, 97919, 22774, 231305, 136812, 119988, 65410, 162946, 19200, 42632, 9817, 52212,
    101180, 78850, 11081, 10064, 20200, 3772, 136835, 87956, 127950, 11705, 35666, 2593, 170710,
    51096, 7963, 68844, 29481, 97541, 60301, 33775, 34146, 52401, 86395, 119360, 78387, 204024,
    2746, 107936, 92032, 100843, 52037, 217121, 136848, 66181, 138552, 45982, 8605, 158546, 66831,
    134392, 136789, 33788, 101128, 96538, 107952, 176868, 47041, 3388, 172961, 146995, 158935,
    85110, 237266, 47185, 190144, 10797, 53460, 96931, 126929, 24509, 1271, 41352, 34622, 86286,
    141840, 103027, 31563, 121145, 8486, 193469, 164520, 69438, 134224, 32193, 2068, 35265, 45372,
    125536, 101632, 136831, 174312, 195474, 23334, 96147, 106683, 92195, 121345, 89761, 23411,
    96454, 19924, 99536, 77255, 92398, 26127, 93183, 90943, 138586, 10969, 106758, 69512, 96294,
    81067, 207422, 11061, 79814, 65517, 93212, 80045, 141417, 61757, 146944, 26744, 11227, 147688,
    189259, 117880, 96677, 93274, 33852, 90987, 11338, 19368, 61807, 118741, 173147, 170609,
    10425, 4044, 107394, 35735, 39308, 20483, 142073, 134870, 30254, 204084, 109622, 204139,
    257875, 237549, 103333, 54834, 150091, 242845, 116075, 130512, 64647, 136984, 245204, 135061,
    185585, 130694, 223623, 146606, 245883, 137027, 260100, 131015, 259817, 140614, 90816, 135237,
    241074, 110558, 241456, 143462, 171501, 194199, 27406, 143556, 191025, 21153, 93935, 233489,
    158146, 14161, 5556, 94121, 5625, 243688, 94351, 178855, 144310, 117151, 243556, 168779,
    101465, 148688, 97148, 137247, 23756, 6413, 137276, 57534, 6642, 227022, 137280, 6749, 57697,
    198619, 97309, 253105, 163901, 247566, 220933, 144853, 137321, 218153, 238130, 91216, 172342,
    49813, 189041, 58335, 112274, 265610]
private theorem eq28 : m27 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [20, 59096, 33945, 6800, 72380, 164014, 59140, 39813, 25107, 137408, 42004, 28044, 33610, 68051,
    70571, 22310, 22613, 180723, 67955, 50787, 59605, 22920, 135913, 184699, 91663, 7577, 68441,
    25614, 135864, 7623, 50530, 25709, 25208, 60320, 34205, 59814, 25939, 8643, 222635, 43650,
    26027, 11839, 3982, 141095, 7752, 17952, 24291, 50857, 31353, 18376, 50845, 87745, 121813,
    77029, 194215, 45862, 24655, 92562, 115388, 165011, 138465, 92726, 32562, 142310, 46999,
    66574, 187880, 157492, 108069, 125377, 93072, 88292, 114657, 138731, 181089, 230434, 122780,
    48023, 224539, 56012, 48589, 144191, 33887, 15590, 95612, 16477]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20, 59096, 33945, 44122, 187731, 212451, 39813, 59408, 185, 137408, 140257, 135855, 42082,
    22713, 135864, 173672, 59605, 135913, 25614, 125008, 127366, 17952, 60320, 7577, 68441,
    222635, 61459, 174289, 43650, 194215, 26027, 138465, 157492, 141095, 28893, 41330, 24291,
    22920, 18376, 25208, 120869, 80732, 189831, 197566, 77144, 118779, 136565, 121813, 134448,
    45810, 45862, 24655, 39928, 92726, 2398, 142310, 134611, 185204, 10764, 125377, 88292, 69377,
    114643, 114657, 62301, 4263, 180050, 109795, 230434, 122780, 48023, 162484, 191232, 144191,
    135555, 133628, 16477]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20, 59096, 179079, 33945, 169378, 24014, 6800, 42004, 212451, 17116, 187731, 39813, 68051,
    91537, 22310, 44216, 31422, 50610, 67955, 72636, 72380, 173672, 169982, 251629, 70571, 180723,
    163668, 185, 127366, 141095, 167826, 28044, 50530, 31353, 91663, 135913, 59814, 9073, 170215,
    222635, 11839, 3982, 43923, 137408, 7752, 91642, 25208, 7577, 59605, 34205, 50845, 8643,
    87745, 1908, 134448, 24655, 32150, 170363, 178461, 92726, 2398, 10148, 142210, 9549, 68193,
    29009, 93072, 88292, 224539, 190970, 264825, 75395, 217999, 6563]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 7, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [24014, 25003, 33529, 169378, 185, 164014, 212451, 17116, 187731, 33974, 44216, 184567, 17253,
    167826, 22713, 137408, 28893, 221, 31422, 91537, 42082, 50610, 34041, 169982, 68051, 7013,
    50530, 163668, 81162, 43923, 89677, 65826, 68820, 7781, 96214, 86240, 125008, 170363, 40425,
    91642, 91663, 120869, 33568, 68441, 189831, 135958, 10842, 60781, 9073, 96515, 138465, 150057,
    2398, 134611, 127366, 118298, 134426, 34351, 150477, 135913, 61301, 197566, 1908, 134448,
    60463, 45407, 24655, 151991, 106744, 82161, 154694, 101152, 87829, 200113, 26705, 35475,
    92726, 141309, 10148, 19351, 47163, 68193, 29009, 69377, 103077, 134885, 243323, 265156, 4248,
    90260, 122780, 161521, 41722, 166392, 217999, 6563, 67680, 95116, 102032, 221907, 144831,
    174235, 133628]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 5, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22222, 33529, 44122, 72362, 25003, 29123, 25041, 23961, 185, 221, 22530, 22676, 212451, 17116,
    120511, 28893, 120534, 30913, 44216, 22464, 24035, 44396, 187731, 17154, 180715, 27953, 50313,
    17253, 221314, 306, 102083, 68820, 127366, 266, 6986, 22713, 64002, 89677, 68787, 63865,
    43526, 113196, 28055, 118263, 70931, 134208, 25332, 114288, 24291, 42381, 1224, 134096, 38507,
    120869, 141247, 134147, 128601, 70622, 18183, 91642, 107024, 134133, 78641, 125008, 8114,
    7469, 18326, 33775, 84367, 127405, 189831, 25631, 97877, 24331, 91567, 81148, 97919, 34255,
    722, 86240, 96040, 97858, 85844, 101969, 134426, 97541, 81442, 60029, 201250, 32675, 118298,
    64077, 200690, 120803, 120359, 244158, 115326, 117744, 193633, 1910, 136812, 119988, 134448,
    99388, 134224, 73518, 122297, 79789, 28537, 8605, 68490, 125331, 125652, 134392, 52212,
    138465, 183358, 185204, 100853, 26888, 41330, 100170, 7963, 1296, 98141, 1279, 73292, 204024,
    8707, 193469, 42434, 65410, 174289, 162946, 38952, 52037, 136831, 134271, 68126, 115245,
    45876, 96147, 145637, 138552, 42632, 81628, 121945, 170363, 32160, 179364, 134358, 164708,
    9423, 86647, 138586, 69512, 81067, 179213, 32272, 134538, 101180, 79814, 200113, 11848, 61757,
    105918, 152052, 117880, 47041, 19351, 172961, 44047, 3406, 40153, 237266, 128996, 53157,
    35610, 10537, 122128, 11709, 20483, 101939, 141840, 121145, 42561, 129572, 26014, 134490,
    134668, 134243, 98005, 195474, 149351, 19782, 158546, 102704, 66407, 19924, 182310, 106758,
    96294, 134720, 224417, 80977, 26705, 64501, 93274, 3263, 217015, 100505, 44025, 227266, 39084,
    118741, 61874, 61934, 85092, 53183, 78866, 127712, 194804, 138235, 217195, 74097, 69377,
    117929, 134885, 204084, 115854, 12252, 88362, 157522, 182540, 237549, 134976, 64636, 148040,
    245204, 4248, 135045, 135061, 109795, 232073, 128025, 243453, 90260, 145825, 129014, 258220,
    128079, 245883, 135145, 135177, 204289, 257309, 248827, 243780, 62418, 122725, 74881, 122780,
    254977, 140614, 135237, 241074, 262769, 160852, 212538, 171428, 143462, 217858, 135299, 77703,
    72006, 98455, 137130, 122890, 158146, 123020, 247925, 135388, 128179, 135392, 79406, 260046,
    135430, 153374, 221739, 120240, 225972, 80484, 150205, 97148, 123667, 41722, 146137, 67624,
    135551, 166392, 6413, 217999, 43264, 128346, 144588, 231127, 135582, 244466, 6563, 129177,
    227022, 95132, 221902, 154258, 248573, 247566, 252312, 135666, 230951, 260602, 135711, 91216,
    251514, 174235, 238151, 250341, 203064, 89385, 220983, 128566, 192111, 63687, 127318, 192140,
    247264, 89548, 50199, 38435, 255915, 87368, 238314]
private theorem eq33 : m27 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [32, 20, 59096, 63826, 39813, 135887, 7090, 31763, 136255, 6870, 17097, 59359, 39778, 44236,
    22747, 101935, 59408, 80782, 97631, 50289, 68423, 63779, 7122, 488, 46397, 135913, 91495,
    34541, 18376, 84637, 7577, 7353, 50913, 59605, 182964, 68441, 91615, 117573, 107192, 189784,
    141095, 107136, 18232, 141747, 17985, 29481, 25208, 17547, 149972, 121813, 194215, 206500,
    136549, 130287, 46979, 2398, 54013, 127950, 2593, 96931, 86465, 41352, 692, 34146, 80732,
    42196, 136565, 119360, 9648, 214449, 73165, 35265, 45359, 45372, 46556, 51772, 66181, 51615,
    65517, 80045, 141417, 102438, 11227, 10425, 73463, 35666, 157492, 125377, 10797, 53460, 88292,
    26352, 125869, 103333, 150091, 127019, 74878, 204355, 143401, 219676, 93935, 5625, 191232,
    5770, 226129, 87160, 49813, 238515]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [63826, 187298, 57, 172, 44457, 136255, 50289, 141095, 87399, 22747, 17020, 59443, 59408, 39864,
    8322, 101931, 22586, 1335, 120348, 248510, 89733, 40425, 43475, 44551, 50371, 900, 140280,
    124900, 145, 18232, 45052, 18376, 225607, 59605, 50928, 80732, 51075, 78673, 155682, 1033,
    86465, 96116, 175268, 7577, 50635, 692, 44653, 115115, 17547, 117573, 103026, 121760, 122261,
    136367, 121098, 18067, 182964, 120391, 121114, 119360, 42454, 45706, 45740, 46556, 51772,
    23334, 206500, 125321, 19225, 206465, 146680, 35361, 86085, 130287, 41467, 3805, 187869,
    85050, 224372, 121029, 125377, 39271, 32072, 164205, 89690, 170267, 214449, 167368, 35265,
    125530, 164915, 100176, 225688, 8920, 39928, 129478, 9816, 25809, 134527, 220623, 78951,
    65517, 136549, 80045, 77377, 195527, 125681, 47090, 109342, 127625, 53938, 151191, 93290,
    115756, 114255, 167352, 61184, 129729, 35188, 10570, 90175, 73463, 157492, 10797, 26352,
    247697, 251108, 136397, 222697, 12680, 136422, 109977, 65641, 36393, 190674, 151619, 138924,
    127011, 242325, 4837, 136435, 131240, 143401, 252353, 136451, 56402, 116982, 171692, 108445,
    136464, 215354, 94531, 200509, 137249, 216193, 218000, 230918, 139643, 181871, 172056, 124025,
    139786, 27645, 111672, 129166, 49318, 221883, 133207, 221942, 249282, 226129, 87160, 178082,
    250178, 49813, 202756, 76493, 133754, 220263, 244017, 84129, 76824, 167702]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [167716, 32, 23974, 39778, 6870, 59177, 25125, 250, 29150, 67955, 114174, 31763, 7090, 91495,
    33974, 38491, 101931, 33636, 59359, 17020, 150477, 65826, 59400, 34541, 128751, 179847, 6957,
    40425, 34041, 7122, 70632, 189090, 135913, 28674, 50289, 29468, 488, 7781, 112928, 149972,
    41047, 164205, 906, 7189, 18067, 50610, 7577, 44653, 17547, 182964, 117573, 25735, 125, 17226,
    97631, 7353, 107192, 86395, 119360, 45407, 78951, 87829, 35414, 211197, 46979, 2398, 20200,
    11295, 68423, 43475, 46397, 60301, 84637, 41352, 163668, 33568, 135958, 34622, 42204, 231305,
    218355, 73165, 32193, 122261, 35265, 8535, 151991, 23411, 9817, 92398, 10969, 96538, 154694,
    11061, 65517, 80045, 141417, 35475, 103077, 109622, 257875, 243323, 185585, 198662, 257279,
    241456, 216193, 198619, 137321, 49813, 263642]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 3, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [167716, 32, 63826, 23974, 57, 178289, 39890, 29150, 114174, 31763, 33974, 67955, 38491, 91491,
    7013, 250, 59357, 172, 22747, 101931, 65826, 17020, 29468, 125, 128751, 34041, 39864, 179847,
    51124, 40425, 7781, 135913, 31295, 488, 26376, 46397, 189090, 112928, 247461, 76850, 18892,
    29217, 7577, 119020, 44653, 150477, 38640, 25735, 900, 89690, 18067, 225607, 50610, 33568,
    73028, 121760, 78951, 35414, 2398, 11246, 11295, 224372, 71316, 68423, 43475, 175268, 163668,
    7353, 50654, 50665, 135958, 120391, 170267, 167368, 164322, 42454, 45706, 122261, 2159,
    125530, 225688, 220600, 24655, 151991, 23411, 51615, 46766, 96538, 87837, 65517, 136549,
    185166, 213040, 20247, 151191, 187869, 54013, 85050, 121522, 192452, 251108, 243323, 136397,
    12601, 152971, 55890, 56792, 112781, 263642]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 1, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [167716, 32, 33529, 169378, 22218, 6800, 23974, 39778, 24014, 29123, 67955, 63911, 6870, 59177,
    29150, 78658, 59359, 187731, 221, 63883, 28044, 33644, 185, 101931, 33974, 44216, 114174,
    6986, 184567, 31763, 22646, 17158, 17132, 22464, 97631, 167826, 17116, 7122, 68787, 89677,
    72636, 64002, 91663, 50289, 128751, 28481, 127366, 31422, 65826, 7189, 81442, 169982, 7013,
    488, 59400, 118263, 50610, 163668, 33568, 112928, 63865, 68080, 7781, 17592, 24331, 180723,
    141769, 169469, 40425, 29468, 41047, 18060, 150477, 84367, 28203, 149972, 25539, 7577, 28674,
    43923, 1084, 50530, 46397, 137831, 137812, 34130, 135913, 17547, 182964, 73028, 231305,
    101969, 51096, 120869, 31920, 29982, 217121, 3718, 169495, 42222, 170363, 154694, 101176,
    11081, 35475, 32560, 95990, 68423, 135958, 60781, 42204, 78387, 119988, 32193, 60463, 26513,
    19155, 46569, 138552, 19200, 97552, 42632, 9817, 10969, 52212, 96294, 87837, 11848, 141417,
    64242, 26744, 92726, 248438, 10148, 11295, 237266, 22829, 24509, 42381, 33759, 18252, 60301,
    34351, 244158, 61301, 34622, 197566, 73282, 125171, 8486, 1908, 32090, 179793, 19109, 2233,
    45407, 80855, 2260, 98005, 60977, 96147, 121345, 24655, 8605, 23411, 160082, 96454, 92218,
    99536, 92398, 96506, 26127, 93183, 106744, 96515, 82161, 96538, 66442, 11061, 79814, 183155,
    26705, 11227, 20186, 20200, 3772, 47588, 96789, 157329, 39084, 118741, 175704, 10381, 170609,
    64535, 10425, 179266, 103077, 232272, 54709, 109637, 4144, 243323, 135045, 118371, 247768,
    210940, 27117, 135061, 198662, 249439, 190586, 23622, 103834, 257867, 231959, 110648, 21153,
    233473, 5442, 158808, 233489, 93942, 209970, 150653, 141696, 97114, 166206, 161521, 168779,
    41722, 209790, 94743, 99154, 104849, 233765, 67680, 95116, 221907, 198619, 97309, 254647,
    220933, 137321, 254226, 91216, 172342, 263642, 262246, 196720]
private theorem eq38 : m27 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [33945, 6832, 72362, 70571, 7090, 22677, 25041, 22310, 17226, 150449, 167207, 50313, 68974,
    135864, 42004, 306, 173672, 22725, 51124, 31353, 81148, 23215, 63779, 59214, 38507, 17985,
    609, 98997, 248487, 119360, 222635, 42227, 68805, 68844, 18326, 65963, 107192, 115322, 136812,
    91875, 91989, 162946, 52037, 136831, 45982, 68490, 77255, 106758, 178461, 31728, 134611,
    54834, 150091, 185585, 224554, 222013]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 7, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [23961, 6832, 25003, 72362, 25041, 22310, 68974, 38491, 178289, 17226, 50313, 167207, 17020,
    22676, 22713, 59214, 306, 42004, 70632, 81148, 266, 7090, 44653, 98997, 119360, 9239, 78951,
    138465, 118298, 42227, 26376, 29217, 17985, 18326, 97919, 59814, 86240, 107192, 25735, 247461,
    115322, 2746, 136812, 162946, 52037, 164541, 68490, 200113, 47549, 105969, 134885, 262608,
    55130, 90260, 171428, 224554, 241456, 178855, 247566]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 5, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [16864, 23961, 25003, 6832, 70571, 22310, 68974, 38491, 22677, 167207, 17020, 150449, 22713,
    50376, 213125, 59214, 42004, 306, 96064, 31780, 84829, 22727, 51124, 59316, 118298, 31353,
    25702, 17642, 70632, 7754, 17985, 919, 1244, 34517, 23215, 107192, 176654, 115322, 91875,
    23027, 98224, 2214, 38947, 9239, 78951, 192600, 130287, 141309, 20247, 31728, 115937, 54834,
    150091, 213412, 39374, 224554, 95198]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 7, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [23961, 25003, 76850, 38491, 50376, 22676, 25041, 178289, 17020, 22713, 167207, 150449, 44535,
    188286, 59214, 29217, 96064, 84829, 22727, 70632, 179847, 17642, 59316, 80696, 118298, 44653,
    86240, 34517, 164322, 78951, 113919, 138465, 47549, 26376, 172804, 18326, 906, 25702, 65963,
    25735, 247461, 248590, 65410, 225143, 2214, 164541, 45876, 9239, 200113, 35414, 240363, 20247,
    3916, 106085, 170768, 27046, 220664, 213412, 39374, 90260, 110586, 143906, 56792, 14976,
    247566]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 5, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [167716, 32, 33529, 22222, 23961, 23974, 25003, 24014, 29123, 67955, 25041, 76850, 29150, 185,
    221, 44216, 39890, 17116, 125, 187731, 101931, 114174, 38491, 178289, 91491, 33974, 22713,
    31763, 7013, 89677, 250, 17020, 17154, 6986, 22676, 70632, 22464, 65826, 120534, 29468, 68787,
    189090, 39864, 31422, 59576, 134208, 128751, 7353, 7706, 127366, 7781, 50610, 34041, 135913,
    33568, 31295, 34517, 25332, 28203, 43923, 46397, 7577, 201250, 179847, 40425, 50530, 141247,
    44653, 112928, 141831, 247461, 17132, 26376, 29217, 167805, 150477, 42082, 80696, 118263,
    43475, 39990, 163668, 50654, 84829, 60121, 488, 24331, 60029, 25735, 73028, 33644, 59783,
    118298, 7469, 906, 18060, 86240, 162263, 42204, 26513, 195403, 101176, 35414, 2398, 101969,
    68423, 18252, 91642, 18326, 1335, 1228, 120803, 120869, 135958, 73282, 52401, 121145, 78387,
    117744, 9648, 8707, 69438, 80855, 2260, 32123, 45876, 145637, 138552, 96454, 46720, 46766,
    46791, 130185, 134392, 136789, 78951, 137621, 226605, 164942, 134538, 87837, 11081, 183155,
    200113, 150057, 211197, 26744, 35475, 47549, 10150, 11246, 189259, 11295, 112518, 135929,
    71316, 18183, 134426, 200690, 42381, 38628, 1279, 18067, 31692, 1908, 136780, 164322, 136812,
    42434, 99388, 134224, 32193, 122261, 65410, 92032, 122301, 45407, 29982, 19136, 8535, 1720,
    19155, 98005, 65437, 19782, 9239, 24655, 151991, 23411, 121945, 11808, 46814, 182310, 198237,
    9423, 86647, 96515, 96538, 154694, 138433, 11061, 80977, 26705, 248438, 152052, 185166, 20247,
    44047, 85050, 40153, 119380, 170609, 19429, 113931, 204084, 170768, 136956, 74487, 220664,
    182540, 12350, 4144, 243323, 165166, 4248, 135045, 227559, 90260, 135987, 215089, 143374,
    171428, 228430, 123020, 56792, 181668, 132251, 166206, 5942, 144444, 119140, 15253, 128346,
    191716, 221902, 149720, 235184, 247566, 220933, 263642, 58040]
private theorem eq43 : m27 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 1, -4) (1, 1, 0) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [72362, 169378, 39778, 17253, 64002, 266, 169469, 50289, 59177, 59359, 7122, 44396, 34541,
    97631, 164205, 7189, 28674, 63865, 137831, 31920, 182964, 84367, 193565, 6870, 22646, 64077,
    68080, 81442, 17547, 86395, 231305, 19200, 97552, 10969, 52212, 237266, 60301, 97919, 149972,
    60781, 119988, 32090, 162946, 164541, 42632, 8605, 68490, 92398, 26127, 138586, 82161, 134720,
    115383, 245204, 231959, 241074, 257279, 143462, 116778, 93942, 6306, 245445, 99154, 166392,
    248573, 254647, 137321, 135666, 230951]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 3, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [72362, 6843, 57, 266, 78009, 172, 378, 59357, 44396, 454, 81373, 97631, 63865, 44535, 604,
    1049, 50665, 17642, 79789, 81442, 84367, 175023, 53540, 51615, 52212, 115383, 147771, 33775,
    614, 121760, 218607, 184471, 134655, 91998, 73518, 23316, 225690, 164541, 71259, 97552, 61508,
    66407, 70384, 106758, 134720, 10360, 61934, 259345, 88362, 136397, 12601, 136149, 4767,
    206073, 5260, 116778, 93942, 143906, 6306, 245445, 166392, 149706]
private theorem eq45 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 1, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [169378, 39778, 59220, 184567, 6950, 28036, 188286, 31209, 167207, 59316, 59359, 167826, 91649,
    81373, 44535, 40922, 64002, 28481, 31920, 34541, 7189, 137831, 141769, 17547, 28674, 17642,
    231305, 115383, 22727, 68080, 164205, 25702, 81442, 7398, 96064, 40947, 604, 84367, 60781,
    250058, 217121, 10969, 237266, 25539, 60301, 149972, 248590, 86395, 184471, 119988, 32090,
    162946, 60935, 225690, 164541, 142364, 8605, 92398, 92748, 32560, 40109, 90058, 12601, 249439,
    136149, 4767, 257867, 231959, 143906, 151637, 186423, 48852, 97114, 6306, 137321]
private theorem eq46 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 3, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [6843, 57, 70, 6950, 44396, 188286, 230, 277, 25121, 1125, 172, 40922, 68328, 91649, 81373,
    50683, 604, 59316, 1791, 18366, 27988, 17642, 79789, 115383, 44235, 128635, 25702, 96064,
    40947, 117549, 19769, 10969, 87918, 3446, 1033, 86079, 188648, 25539, 614, 248590, 73252,
    86395, 184471, 125232, 2905, 125547, 73518, 23316, 225690, 53540, 220600, 61508, 125652,
    92398, 70384, 3116, 147771, 90058, 115819, 237450, 265312, 136397, 4767, 5260, 197880, 143906,
    186423, 6306, 245445, 43251, 166392, 6431, 149706]
private theorem eq47 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 1, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [57, 25041, 33529, 23961, 95, 125, 24027, 39890, 31422, 172, 120534, 44243, 30888, 7147, 41988,
    120511, 212796, 68820, 17044, 72411, 17154, 40425, 17020, 140250, 44396, 87399, 120512, 59291,
    50515, 378, 70632, 101969, 96040, 118263, 18326, 7636, 906, 1335, 1224, 97541, 59803, 18067,
    43913, 125047, 1279, 65051, 614, 119020, 234023, 115115, 134147, 156352, 45072, 24331, 17471,
    129280, 120613, 120629, 34255, 120604, 155682, 128593, 118282, 43475, 141247, 39864, 50688,
    120547, 100747, 78009, 167275, 247330, 91567, 201250, 207057, 151105, 127405, 39841, 124900,
    180170, 187366, 66655, 22910, 86182, 106387, 24287, 141831, 29517, 136747, 18183, 64077,
    120803, 117567, 120348, 18265, 248510, 95990, 50913, 17642, 43514, 44692, 8322, 38628, 120869,
    141802, 86254, 43817, 25332, 32064, 120787, 134071, 129360, 175268, 200851, 170072, 176769,
    73342, 140443, 89874, 2698, 77144, 121747, 52401, 86406, 214449, 121782, 71394, 9098, 42454,
    2854, 2905, 129525, 43546, 66341, 99019, 189863, 19155, 38992, 121305, 145637, 29655, 71086,
    120391, 102449, 121114, 8468, 201124, 43599, 213249, 218664, 121120, 121145, 78391, 121152,
    184471, 200144, 84640, 1910, 127524, 121827, 207389, 26014, 68356, 91998, 121205, 2103,
    122261, 159777, 45336, 2170, 65410, 121253, 122284, 73518, 122297, 120981, 217337, 121324,
    19748, 121328, 98026, 129478, 81628, 32139, 89788, 170363, 206465, 20017, 176726, 137621,
    11048, 54386, 136549, 11848, 146958, 69556, 11199, 11227, 32675, 157364, 128996, 151582,
    121050, 10459, 118804, 164666, 85758, 121098, 122229, 122249, 121740, 121760, 1945, 19014,
    129851, 121173, 121216, 45706, 79789, 92092, 164915, 120944, 52142, 101002, 42254, 121945,
    179518, 101023, 86454, 239007, 81195, 11808, 9423, 138433, 9986, 101148, 134538, 93189,
    115383, 3066, 96582, 200113, 33811, 96335, 66925, 47041, 97669, 215969, 121450, 109342, 67016,
    109401, 92844, 183316, 127905, 96848, 40153, 90071, 117919, 41514, 129711, 135937, 224392,
    99491, 53183, 18749, 10535, 70462, 129729, 118829, 121632, 122147, 82548, 11709, 23597,
    190238, 122182, 122206, 96390, 67115, 8856, 23055, 89853, 134527, 26082, 219203, 134710,
    134358, 81217, 129967, 230405, 164942, 87837, 66880, 11858, 119552, 190082, 26753, 2432,
    121952, 96742, 3310, 121468, 114334, 26215, 85857, 29858, 74299, 35832, 130326, 43721, 107819,
    66120, 121514, 10322, 187869, 2492, 115623, 3946, 53041, 3977, 119935, 92942, 88149, 122037,
    72546, 192452, 26873, 226420, 121029, 121087, 185065, 70472, 122112, 217195, 100828, 122128,
    121651, 53412, 169100, 121702, 121349, 175553, 89827, 115489, 23457, 134392, 147663, 121974,
    44025, 168071, 121994, 214446, 87951, 42748, 54013, 85050, 11607, 155918, 117929, 74420,
    180021, 222190, 115922, 221463, 165109, 103222, 207478, 264736, 239865, 12350, 74580, 134976,
    243323, 263932, 256784, 210155, 4250, 190475, 4291, 170982, 149476, 219332, 179381, 263060,
    152353, 82905, 213404, 136397, 130622, 209899, 122451, 109895, 4556, 165262, 90260, 122522,
    171075, 122533, 145825, 36257, 90348, 230450, 197830, 142823, 118045, 235671, 12942, 248778,
    248792, 91165, 127229, 243780, 245293, 255512, 83271, 83306, 141229, 183902, 122710, 4824,
    122725, 122745, 4837, 74881, 122780, 36635, 122787, 103704, 122815, 138976, 217767, 88880,
    90818, 122854, 13557, 13605, 13646, 139109, 113997, 13778, 143294, 202357, 251225, 152971,
    143344, 206073, 193356, 145963, 265488]
private theorem eq48c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [160852, 255042, 171411, 143431, 145977, 215223, 131420, 106584, 72006, 256280, 186096, 93719,
    98455, 131470, 29320, 122890, 67419, 122908, 5486, 122943, 122944, 255099, 93982, 143920,
    191105, 21330, 123049, 224660, 43165, 123104, 123132, 123139, 263762, 123162, 219699, 123200,
    155553, 161270, 177549, 211609, 123317, 208077, 123420, 5701, 246652, 5727, 123545, 230023,
    219730, 123562, 123574, 244562, 123590, 206145, 213761, 144216, 191279, 188699, 56659, 206997,
    255109, 14693, 144245, 131940, 117113, 242960, 245678, 206368, 80484, 220448, 112983, 253233,
    254584, 107520, 265628, 258824, 205650, 258392, 215354, 41683, 179618, 94531, 123641, 177859,
    123727, 123731, 183457, 118177, 144444, 218974, 245445, 243025, 94642, 123779, 6339, 101482,
    97220, 123830, 211921, 123875, 126376, 123910, 106260, 195266, 144588, 231127, 106499, 263803,
    139601, 123941, 123952, 123977, 123987, 189394, 124025, 124060, 187609, 124076, 216698, 37774,
    124080, 15495, 238856, 98646, 132908, 193198, 124175, 248642, 49351, 257410, 233791, 95132,
    221902, 149712, 101534, 199777, 133207, 221942, 172244, 214027, 133222, 257639, 133261,
    214053, 220935, 49676, 238106, 162655, 189173, 218155, 223347, 205290, 87160, 135685, 197675,
    166631, 251514, 220963, 215631, 141012, 231602, 135739, 227917, 173538, 41827, 166707, 166731,
    95337, 124201, 124211, 37911, 124271, 21764, 236327, 197362, 259427, 124350, 126621, 162701,
    85486, 252942, 124374, 124404, 203064, 192065, 205454, 124425, 133733, 124474, 76522, 58775,
    124549, 150875, 124569, 242212, 22084, 84129, 50072, 234383, 124640, 124661, 133992, 124678,
    16679, 124752, 124768, 87368, 162706, 162897]
private theorem eq48c450 : m48c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1, 1,
  0) c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1, 1, 0)
  (c48c0 ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [23974, 167117, 63826, 187298, 67955, 6843, 95797, 70301, 221, 185, 63946, 22464, 25259, 44216,
    42039, 50313, 17310, 293, 17116, 22676, 180715, 17275, 64024, 22458, 24035, 17253, 28893,
    27953, 22586, 266, 70715, 127408, 70622, 76850, 89677, 221314, 86138, 22713, 17179, 59357,
    151006, 124984, 33599, 95887, 65348, 31931, 115136, 17668, 184699, 1033, 91868, 44724, 50371,
    25713, 100763, 34295, 124941, 127366, 34127, 50530, 175796, 51124, 51386, 95921, 97877, 45113,
    22951, 7998, 44551, 127433, 25735, 78641, 8063, 1315, 225607, 90680, 7415, 218951, 28202,
    41060, 95964, 69194, 100176, 41330, 1157, 45153, 91705, 89690, 118234, 4027, 100170, 80713,
    31330, 17787, 129561, 117805, 172857, 134224, 175579, 77042, 183046, 136831, 105934, 98005,
    45876, 45894, 125600, 121912, 220600, 61508, 125652, 8973, 84566, 182310, 115520, 96597,
    61936, 54076, 90161, 32732, 134426, 101939, 200690, 1076, 129343, 112377, 120359, 61329,
    117708, 18951, 170267, 117744, 120374, 127753, 237596, 198337, 96252, 129859, 169064, 35293,
    9172, 225688, 51772, 195403, 127578, 125321, 127594, 52538, 127605, 138586, 151181, 79662,
    3116, 115413, 52726, 101209, 130044, 93232, 99589, 47596, 99615, 92805, 211206, 151191,
    134784, 96359, 125728, 61870, 43836, 30147, 101263, 237266, 218386, 71316, 96905, 127181,
    11588, 107115, 54224, 173217, 146450, 92541, 7963, 136299, 71391, 125226, 193633, 9118,
    125476, 125530, 174612, 51821, 98261, 189970, 92262, 101712, 180280, 53601, 82176, 106758,
    205562, 92689, 134597, 141349, 3245, 3263, 217015, 47090, 9469, 127498, 164808, 109136, 61807,
    183358, 61918, 61934, 92965, 224372, 134805, 138602, 80807, 127461, 24803, 134848, 39300,
    125859, 12252, 114628, 157522, 170841, 176967, 182540, 183831, 224315, 171032, 128025, 162994,
    261245, 209984, 142896, 248827, 244138, 86902, 69853, 130959, 13352, 140614, 106140, 131274,
    100223, 262769, 48063, 265090, 242723, 171428, 145986, 77703, 227752, 116778, 104054, 29049,
    94022, 144024, 128179, 127263, 223947, 240610, 94108, 128204, 254191, 153374, 108445, 162564,
    256062, 94152, 48607, 161367, 131829, 56728, 139470, 131987, 132023, 242980, 224905, 181692,
    117192, 118160, 148636, 166209, 15021, 104587, 212657, 150205, 135513, 31616, 188166, 6320,
    205009, 210045, 67624, 166392, 117378, 128346, 262856, 132677, 205073, 135582, 128389, 238061,
    225021, 128421, 264873, 6563, 49290, 132944, 197298, 235394, 206769, 240312, 49514, 226129,
    150426, 135711, 174219, 141006, 91216, 178082, 250341, 49802, 133440, 33391, 220542, 149118,
    133763, 128566, 16644, 240872, 126726, 242708, 255915, 167702]
private theorem eq49 : m48 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [44122, 72362, 22381, 33624, 167741, 149831, 77909, 31199, 28559, 59443, 44440, 189636, 22747,
    118684, 125002, 91491, 306, 96415, 28022, 78673, 187384, 192221, 100155, 84367, 38507, 115168,
    118992, 80732, 59317, 68844, 45052, 18376, 182929, 692, 140280, 97919, 170155, 89733, 128778,
    42381, 40304, 45248, 44917, 25267, 43411, 7577, 44653, 499, 50928, 174417, 32458, 96260,
    81553, 108167, 29890, 91675, 137664, 115288, 204024, 202014, 167368, 193469, 45616, 146845,
    8821, 92066, 32447, 45444, 76962, 23086, 29257, 80946, 134720, 35361, 86085, 195527, 73923,
    127625, 115756, 61231, 90149, 125825, 45004, 125065, 81442, 184939, 73292, 85844, 117628,
    28926, 46428, 128908, 46556, 129589, 96147, 158546, 46677, 146680, 65517, 82305, 80045,
    130287, 11877, 93274, 242789, 3805, 96726, 53938, 44047, 93290, 66519, 179991, 164629, 106015,
    100855, 114255, 61184, 228196, 65273, 138284, 73463, 157492, 82592, 77458, 115669, 198949,
    205829, 251108, 4347, 265218, 109977, 65641, 190674, 151619, 244862, 129068, 126134, 127011,
    232094, 20823, 255005, 259516, 135237, 131260, 93594, 252353, 212538, 239920, 118799, 129082,
    244334, 250581, 238700, 260046, 139401, 75378, 177583, 129109, 101449, 249678, 42156, 111485,
    200509, 112805, 218000, 181825, 75841, 250856, 139643, 186619, 246829, 139786, 27645, 221883,
    144811, 140042, 250333, 215532, 49813, 253310, 21988, 89385, 150280]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [167716, 44096, 59100, 44122, 44129, 40279, 78554, 38491, 28414, 149831, 24109, 63863, 118218,
    43928, 59443, 91495, 189636, 8038, 59495, 77909, 86079, 72379, 29468, 84410, 1049, 81373,
    101935, 125161, 45052, 86169, 182929, 137664, 7277, 194695, 44653, 187725, 124965, 7836,
    174417, 128764, 72628, 31199, 68844, 45132, 24541, 7227, 137813, 25267, 231712, 61375, 45616,
    24625, 129977, 82305, 35414, 25867, 195527, 125366, 175957, 86603, 44917, 45276, 7530, 140280,
    50928, 204024, 167368, 64385, 155479, 151937, 46496, 129589, 121012, 45444, 81529, 136312,
    137575, 46677, 61629, 65517, 80041, 175213, 115715, 71278, 114255, 61184, 84762, 228196,
    138233, 88208, 73664, 65273, 90149, 135237, 131260, 252353, 209003, 229651, 261697, 249782,
    139643, 126475, 85943, 250333, 49736, 133789, 261842, 58724]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [32, 167716, 44122, 22222, 22381, 7013, 7034, 454, 33974, 114174, 38491, 25003, 31763, 101931,
    178289, 65826, 63865, 33624, 59443, 91491, 250, 44440, 488, 105, 128751, 179847, 150477,
    118684, 125008, 192221, 29217, 81373, 44535, 29468, 18892, 1049, 7706, 29620, 158913, 6986,
    26376, 7781, 34041, 136280, 7577, 44653, 73028, 25631, 115168, 91675, 81442, 163668, 40922,
    97919, 38640, 96260, 32272, 134720, 35414, 2398, 10150, 20247, 106015, 100155, 86079, 40304,
    39990, 167805, 187725, 33568, 73292, 212343, 99388, 155479, 2159, 125547, 32447, 29982, 46556,
    96147, 2330, 151991, 158546, 81553, 76962, 23086, 29257, 73568, 96538, 129977, 80946, 3097,
    82305, 80041, 248438, 147668, 11295, 44047, 3446, 121522, 12601, 12972, 55890, 132099, 112781,
    101449, 218000, 238579, 263642]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, -1, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [32, 167716, 22222, 118218, 28414, 273, 70317, 65826, 454, 25003, 33974, 38491, 78554, 101935,
    114174, 31763, 91491, 63863, 80688, 44440, 34041, 250, 167820, 125161, 128751, 179855, 188281,
    192221, 150477, 95948, 84410, 81373, 7706, 70986, 77909, 29468, 488, 29217, 29620, 231712,
    97903, 189729, 115170, 125065, 91675, 25267, 7577, 137664, 44653, 40922, 25631, 174417, 105,
    70994, 59495, 187725, 7836, 8663, 2307, 45444, 3089, 165033, 35414, 25867, 2398, 20247, 53788,
    106015, 1049, 100155, 86079, 1209, 45276, 86169, 163668, 33568, 164319, 128909, 2159, 125547,
    1702, 29982, 46504, 154685, 71451, 81529, 46677, 81553, 9317, 98785, 65513, 80041, 147771,
    175213, 125718, 2510, 121522, 20365, 198949, 204429, 55890, 252353, 208947, 132099, 132325,
    166286, 171985, 94734, 57275, 175476, 49767]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, -3, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [167716, 23970, 187298, 29124, 118218, 6843, 95797, 97492, 44166, 68328, 22464, 70994, 24109,
    59495, 65016, 91491, 188281, 78554, 28414, 293, 70317, 28893, 77909, 80696, 28446, 221314,
    63863, 266, 29468, 273, 22462, 22676, 25085, 33599, 59357, 40279, 38491, 22586, 84410, 76850,
    72628, 72379, 101935, 50371, 454, 385, 97903, 167820, 78732, 65348, 86138, 1049, 179855,
    32012, 86079, 193227, 125008, 95887, 25267, 90680, 124885, 124917, 175796, 187725, 124965,
    125002, 60082, 124941, 231712, 78641, 125033, 70986, 174417, 86169, 28953, 38640, 102143,
    22999, 187348, 17774, 78740, 95964, 7227, 89690, 140309, 33649, 7836, 69194, 128764, 1791,
    188648, 189729, 1244, 44917, 125065, 25709, 7695, 137664, 44551, 194695, 73835, 170059, 1033,
    1095, 17976, 80750, 137813, 7998, 225607, 100382, 96252, 45300, 128909, 154685, 125600,
    121912, 127594, 52538, 71467, 192528, 61133, 117866, 3116, 136660, 11912, 53788, 61936,
    127181, 125366, 175957, 84762, 34926, 96204, 101939, 18232, 1209, 22951, 45153, 24541, 7530,
    65381, 61329, 79875, 119956, 237596, 64385, 213270, 172857, 125530, 92114, 51772, 2307,
    100789, 45444, 91915, 170484, 151732, 138586, 46142, 26676, 35440, 99589, 31023, 92805, 52859,
    109384, 66535, 121522, 243628, 19425, 54076, 142232, 125797, 140516, 86603, 88208, 65273,
    42117, 25385, 129343, 45276, 125100, 120359, 117668, 170267, 1875, 202014, 125226, 102699,
    107093, 140341, 69438, 125547, 1702, 41251, 32459, 174612, 125270, 51821, 163758, 125321,
    125628, 136312, 23412, 46677, 125652, 96454, 241168, 9317, 66407, 53601, 61629, 29829, 192547,
    79662, 98785, 65496, 65513, 80041, 68876, 175213, 101209, 130020, 150947, 81260, 115715,
    47090, 106053, 47596, 168056, 40588, 136130, 109363, 26823, 109136, 125718, 42719, 19396,
    10343, 197783, 61918, 61934, 43836, 30147, 237266, 20365, 151238, 100536, 121066, 127720,
    107115, 112431, 26941, 170841, 265213, 203523, 125904, 55076, 171032, 177128, 169143, 195831,
    165388, 221582, 242951, 182575, 241032, 181334, 256740, 246169, 86902, 190730, 231255, 204429,
    131217, 224497, 5213, 241253, 252353, 55918, 171428, 131434, 224581, 221705, 252633, 254341,
    208947, 94022, 128170, 224706, 245771, 131987, 94310, 243529, 229651, 166106, 261697, 224905,
    67580, 161460, 48883, 111343, 118160, 212657, 132325, 149679, 257838, 100934, 222302, 6320,
    198451, 94734, 57275, 208319, 253520, 63348, 135582, 214637, 67701, 85943, 236965, 49514,
    88981, 226133, 175476, 141006, 215606, 49802, 126560, 238390, 124249, 126591, 40181, 63629,
    38224, 133789]
private theorem eq54 : m48 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [44096, 59100, 6861, 63826, 17275, 25259, 44129, 189636, 221, 78196, 44597, 163975, 91754,
    89677, 127132, 126796, 81373, 182929, 51124, 137782, 70622, 23156, 141204, 7277, 44653, 61375,
    73315, 127605, 84867, 99259, 86538, 96597, 61184, 50313, 31199, 184699, 134426, 45020, 45052,
    45132, 25713, 140280, 8063, 61354, 149998, 212343, 46428, 2204, 2214, 151937, 141923, 24625,
    61508, 20043, 115520, 35414, 10062, 54430, 18696, 134805, 73664, 90149, 188027, 55736, 139193,
    140842, 243739, 242533, 191337, 177802, 226047, 104587, 262856, 140991, 241952, 58724, 156327]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [44096, 59100, 6861, 77892, 63784, 44374, 16928, 44129, 187323, 78196, 44256, 472, 40514,
    236651, 126883, 59198, 31905, 187755, 25003, 182929, 78571, 45020, 81373, 24291, 1127, 7277,
    44653, 137782, 126796, 38591, 91642, 45132, 18361, 141204, 126857, 100971, 51198, 73315,
    147883, 84867, 86538, 159814, 216919, 31199, 184699, 23156, 40460, 45052, 91853, 164221,
    72793, 61375, 149998, 212343, 127818, 151861, 24625, 109073, 46102, 138156, 61144, 185131,
    96597, 47514, 10062, 211295, 54430, 211233, 61184, 128868, 73664, 90149, 197015, 200366,
    139193, 264632, 140842, 150739, 242533, 63061, 262856, 140991, 141027, 197352, 127305, 156327]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [70, 67955, 167117, 16826, 221, 44374, 25259, 44216, 17275, 114174, 17116, 351, 27953, 44410,
    89677, 78196, 50313, 185, 198, 7813, 91754, 40922, 150477, 17398, 236651, 178289, 91642,
    33568, 129394, 44235, 250, 22713, 127408, 29217, 81470, 51124, 41060, 129859, 192221, 50530,
    1127, 25713, 163668, 7277, 8063, 1689, 53522, 29982, 125141, 20043, 96597, 35414, 47549,
    243867, 70622, 41330, 31330, 64279, 81373, 34041, 136327, 8663, 212343, 2159, 2214, 45377,
    105920, 61508, 3089, 115413, 147771, 225049, 10062, 134597, 11232, 99615, 234659, 2510, 82037,
    180988, 167892, 159605, 134805, 10613, 176967, 182540, 4405, 162994, 248827, 55736, 242723,
    196072, 211428, 239963, 239972, 56423, 132099, 148636, 260832, 31616, 205009, 171985, 262856]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, -5, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [44096, 59100, 41983, 6861, 16826, 70, 77892, 44256, 25259, 44216, 17275, 44129, 236651, 7813,
    59198, 17116, 198, 40922, 25003, 107144, 63784, 127132, 17398, 201977, 126883, 187755, 33568,
    221, 70622, 31199, 472, 44410, 91642, 1127, 164221, 81373, 51198, 125141, 46655, 84867,
    159814, 216919, 44235, 78196, 40460, 50530, 45132, 182929, 126857, 72793, 44653, 212343,
    129859, 130174, 147883, 151861, 105920, 61508, 86682, 20093, 106713, 35414, 10062, 11232,
    159605, 128868, 73664, 10613, 176967, 248827, 261421, 172370, 141027, 105643]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, -7, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [32, 167716, 167117, 23974, 70301, 22222, 67955, 70, 6843, 25003, 95797, 6986, 454, 221, 185,
    17116, 7034, 44216, 105, 17275, 91491, 31763, 33974, 7013, 101931, 114174, 89677, 38491,
    178289, 22713, 65826, 44440, 22458, 76850, 22464, 95948, 22676, 250, 17310, 488, 17179, 7706,
    118684, 198, 189090, 65348, 179847, 604, 187725, 70622, 29217, 81373, 44535, 163668, 40922,
    150477, 723, 115136, 156561, 44235, 1049, 128751, 118234, 44653, 192221, 91642, 7577, 34295,
    29620, 17839, 158913, 68328, 18892, 7781, 34041, 50665, 91754, 33644, 95887, 100155, 39990,
    50654, 33568, 117549, 953, 29468, 1315, 91705, 38640, 25631, 80696, 31330, 1791, 45113,
    188648, 115170, 41060, 175023, 1845, 8707, 46504, 3116, 35414, 2398, 1157, 50530, 17976,
    86079, 17787, 91868, 96415, 7998, 25713, 18447, 1440, 117744, 179043, 237596, 198337, 69438,
    23316, 29982, 225690, 45876, 121012, 51821, 100789, 91915, 195403, 96454, 198237, 32272,
    79003, 61133, 3097, 115413, 150057, 147771, 68876, 165033, 47549, 150947, 10150, 11246, 20247,
    87918, 3446, 109037, 256255, 54033, 19425, 54076, 106015, 218386, 127689, 96886, 41330, 34127,
    100170, 1033, 129343, 129316, 91675, 73252, 135958, 8663, 127737, 204043, 193633, 164319,
    136780, 212343, 1583, 9118, 2159, 35293, 125547, 105920, 1720, 121896, 2330, 121912, 220600,
    127578, 127594, 81553, 125652, 9317, 8973, 151732, 232243, 136785, 29829, 70384, 151181,
    80946, 98785, 134597, 141349, 248446, 93232, 185166, 11295, 151191, 114580, 96359, 135929,
    183358, 42758, 130229, 2510, 121522, 101263, 243867, 259345, 170768, 206520, 157522, 4144,
    262006, 242670, 118371, 12972, 224497, 55890, 5260, 211472, 104054, 37084, 94022, 181572,
    80363, 186453, 132099, 181668, 5910, 148636, 166209, 97759, 31616, 119140, 6320, 6364, 166392,
    99176, 6431, 132670, 240312, 196470, 166582, 91216]
private theorem eq59 : m48 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, -1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [187298, 29123, 22381, 221314, 7341, 33624, 63865, 167778, 64024, 29150, 135913, 59495, 59357,
    59576, 31295, 46397, 167805, 8178, 129561, 89690, 44551, 162263, 125232, 155479, 61151, 35475,
    61936, 22951, 124894, 73282, 51939, 180857, 134448, 23028, 96260, 99247, 106039, 107751,
    129542, 46720, 84566, 106758, 109244, 61807, 61934, 119380, 224372, 217505, 237450, 182540,
    143906, 216625, 186423, 112781, 101449, 15253, 117378, 154258, 149706, 261758, 140925, 58040]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, -1, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [187298, 16826, 118218, 27953, 86138, 221314, 28953, 77909, 70317, 63863, 64024, 84410, 125161,
    59495, 189729, 125065, 70986, 59357, 24159, 70932, 137664, 44551, 59881, 28414, 28446, 78740,
    80713, 89690, 25267, 23028, 45300, 154685, 2307, 138586, 61936, 20365, 1209, 225607, 231712,
    180857, 96252, 172857, 77042, 1689, 125600, 24658, 52538, 61151, 26823, 125718, 82037, 237266,
    224372, 217505, 237450, 182540, 229146, 204429, 255567, 131274, 100223, 29049, 118160, 154258,
    261758, 230767, 141006, 49767, 49802]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, -3, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [29123, 24014, 22381, 188286, 64024, 6950, 59214, 25121, 277, 91649, 33624, 50610, 17132, 1125,
    59576, 40947, 135913, 144, 59783, 25702, 96064, 8178, 129561, 61151, 43923, 25539, 18366,
    27988, 50683, 60121, 8525, 46766, 112518, 20365, 68423, 42381, 128635, 18060, 124894, 73282,
    125232, 134448, 99388, 134224, 3718, 19136, 99247, 2307, 53540, 23411, 219197, 46720, 84566,
    84706, 101176, 35475, 125718, 119380, 115819, 217505, 237450, 74487, 182540, 4767, 143906,
    186423, 260948, 101449, 6306, 43251, 205212, 149706, 58040]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, -1, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [16826, 118218, 416, 351, 188286, 464, 6950, 40509, 144, 22415, 63863, 44410, 1125, 50610,
    135913, 31295, 86138, 70932, 149221, 24159, 189729, 125161, 25267, 65981, 8178, 70986, 154685,
    61151, 399, 78740, 18366, 125065, 89690, 59576, 27988, 50683, 44551, 42350, 65381, 1689, 8898,
    138586, 20365, 1209, 128635, 231712, 38927, 73282, 180792, 180857, 172857, 3718, 99247, 2307,
    125600, 24658, 52538, 84706, 47508, 35432, 115561, 125718, 237450, 4160, 261218, 236737, 4767,
    204429, 216625, 186423, 112781, 174167, 149706, 230767, 133347]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, -3, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [32, 167716, 167117, 16826, 23970, 77892, 22222, 118218, 70, 6843, 25003, 6911, 28414, 70317,
    454, 120330, 63863, 17275, 185, 63987, 80696, 472, 221, 91491, 114174, 17116, 33974, 76850,
    351, 38491, 28446, 22462, 22676, 59495, 68328, 44410, 44216, 84410, 17179, 22713, 107144,
    86138, 1127, 77909, 149221, 179855, 70622, 198, 250, 189729, 89690, 17398, 178289, 167820,
    29468, 95887, 163668, 40922, 33568, 29620, 59357, 78740, 29217, 1315, 1244, 65981, 187755,
    28953, 192221, 97903, 488, 188648, 34041, 44551, 723, 231712, 128635, 44653, 70986, 44235,
    1304, 1049, 91642, 17984, 24159, 90890, 25267, 81373, 137664, 38640, 154685, 96204, 1157,
    25713, 70932, 65381, 248590, 135958, 2831, 129859, 194486, 61133, 3116, 147771, 47508, 2510,
    80750, 86079, 136327, 1845, 119981, 204043, 237596, 96252, 23028, 45300, 128909, 1689, 29982,
    46504, 91915, 125600, 9317, 138586, 3097, 68876, 89930, 10062, 175213, 130044, 11232, 185166,
    20247, 61918, 61936, 20365, 43449, 1033, 1095, 17976, 25385, 1209, 64279, 34605, 18447, 8663,
    1440, 170267, 85685, 193633, 212343, 107093, 172857, 69438, 146826, 125547, 2186, 2214, 1702,
    45377, 183046, 225690, 105920, 163758, 134331, 24658, 92277, 91441, 53601, 155503, 61629,
    29829, 82217, 47436, 82250, 79003, 79662, 98785, 134597, 115715, 117872, 98338, 11912, 53788,
    164808, 136933, 54465, 127890, 26823, 125718, 19396, 197783, 121522, 82037, 243867, 180988,
    248994, 257039, 205605, 229146, 261218, 262006, 203523, 4405, 167414, 162994, 233257, 264532,
    221652, 249054, 204429, 224497, 255567, 264458, 55890, 55918, 171428, 196072, 211428, 147105,
    252633, 208947, 239963, 80430, 132099, 181668, 132201, 75640, 246732, 132251, 166209, 212657,
    166286, 117298, 174167, 171985, 6369, 191492, 230609, 67701, 76106, 133045, 85402, 261758,
    236965, 255260, 230767, 133347, 220162, 205340]
private theorem eq64 : m48 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, -3, -4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [70301, 29124, 67955, 187298, 95797, 59198, 31763, 44166, 70994, 7013, 28893, 22415, 44440,
    22464, 89677, 22586, 230, 44256, 95948, 90680, 221314, 78554, 7577, 33649, 1583, 45444, 96597,
    106015, 18892, 170059, 31330, 7781, 137813, 7998, 225607, 158913, 51198, 41060, 25631, 7836,
    61329, 180857, 77042, 92114, 45890, 121912, 52538, 73381, 115413, 150057, 182575, 94022,
    56996, 260562, 31616, 205009, 175476, 85970, 91216]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, -5, -8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 24 m65 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [6861, 29124, 187298, 126883, 78554, 22465, 95797, 59198, 70994, 158453, 22415, 28893, 44166,
    126796, 44256, 22586, 127132, 385, 125008, 164221, 90680, 207239, 72379, 50371, 230, 137813,
    124885, 102143, 33649, 45444, 84867, 65153, 170059, 18232, 7998, 22755, 7836, 120359, 61329,
    213270, 77042, 45890, 121912, 18603, 52538, 129537, 20043, 106713, 52868, 42719, 61934,
    131177, 229651, 166106, 132325, 85970]
private theorem eq66 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, -7, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [70301, 67955, 6986, 31763, 38508, 22464, 95797, 7013, 89677, 44440, 22415, 158453, 31295, 6950,
    230, 7781, 27988, 953, 95948, 399, 128751, 8178, 144, 33644, 31330, 7577, 41060, 156561, 2330,
    109111, 96597, 150057, 106015, 18892, 880, 18366, 115170, 7998, 22755, 158913, 25631, 197566,
    1823, 117744, 180857, 1583, 3718, 127594, 225297, 9400, 115413, 3219, 2398, 11295, 12468,
    12972, 94022, 230112, 6182, 31616, 166382, 119140, 6364, 149706, 215634]
private theorem eq67 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, -5, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [59108, 70301, 67955, 29124, 126883, 59198, 31763, 44166, 22415, 22465, 158453, 89677, 44440,
    38508, 29601, 44256, 22586, 230, 27988, 34224, 953, 399, 125008, 144, 31330, 18366, 164221,
    8178, 95948, 40450, 17592, 38735, 137813, 207239, 7836, 156561, 197566, 117707, 1583, 42598,
    45890, 97563, 18603, 35012, 225049, 195527, 11212, 11295, 52868, 106015, 196198, 229651,
    166106, 230112, 6182, 126389, 85970]
private theorem eq68 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, -7, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R08.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,3,-4) (1,1,0) R08.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,1,-4) (1,1,0) R08.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,7,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,5,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,7,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,5,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,3,-4) (1,1,0) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,3,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,1,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,3,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,1,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,1,-4) (1,1,0) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,-1,-4) (1,1,0) R08.union m14 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,-3,-4) (1,1,0) R08.union m14 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,-1,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,-3,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-1,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-3,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-1,-4) (1,1,0) R08.union m14 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,-5,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,-7,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-5,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-7,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-3,-4) (1,1,0) R08.union m14 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,7,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,5,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,7,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,5,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,3,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,3,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,1,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,3,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,1,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,1,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,7,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,5,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,7,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,5,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,3,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,3,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,1,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,3,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,1,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done43 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,1,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-1,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-3,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,-1,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,-3,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-1,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-5,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-7,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,-5,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,-7,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-3,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,-1,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,-3,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,-1,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,-3,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,-1,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,-5,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,-7,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,-5,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,-7,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done64 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,-3,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 17 23 dirs17 dirs23 (4,0,4) (0,0,-1) (1,1,0) R08.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 17 23 dirs17 dirs23 (4,0,4) (0,0,-1) (1,1,0) R08.union 0 :=
  done0

end Sun273568.Quad.Geo2.R08.NegZ

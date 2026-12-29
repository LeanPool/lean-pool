/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R08Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R08.NegZ
/-- Packed bitset 0 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask0 : Nat := sunMask% [
  "cccfcf66ffef8aefcf141f4fffafefa22fff4eff4fffffff900f4f000f4ffffffff26f6fffffff888fef40",
  "6fcf9bffdf233f6fa88fcf888fef33ffff0f3f6f060f6f222f6f020fffffffff424fff101f7f010f6f0f0f",
  "6f000f6fffffff848feffffffffeffef333f7fc88feff88fcf72ffff726f6f5c0f4f766f6ff2ff6f594fcf",
  "d8cfcf500f4fd40f5fff8fcf502f4f560f4f540f6f504ffffaffcf722f6ff8ffcfcdcfff3bffff282fffff",
  "ffff7e6fffffffff084fff184fff3affff084fff4b0fff080fff0f0fff1d1fffffffffcaffffbb3fff8f8f",
  "fff99fdffbfffff13ffff51f5ffbbffff31f5ff95f5ff15fdff13f5ff59f5ff39f5ff93f5ff53f5ff31f7f",
  "fffffffbfffff33f7ff99fdf888fcfffffff012f5f040f4fb33fffff2ffffcef5f004fdf100f4f400fcf0f",
  "0f4f400f4fffffff208f6f8fcfcf8affcf262f7fffffff8e9fcf33ffff022f4f262f6f66ef6f220fcf2aff",
  "6f46ff4f1a2f4f22ff4f030f4f060f4f0fff4f020fff02ffcfbbffdf333f7f8f8fcf988fcf22ffef557f5f",
  "040f4ffabfef8a8fcf0a4f4f226f6ff44f4f000f5f230f4fffffff440f4f010f6f2f6feffaffcf222f6f88",
  "8fcffbbfffffffff71bf5f7d1f5f733f7fffffff795f7f715f5ff11fdf711ffffbbfdf711f5f751f5fff1f",
  "ff715fffffffff733f7ff99fdfbabfefffffff32bfeffffffff3bfff32bf7f3eff6f3fff6f32bf6f32bf6f",
  "bfbfef3abf6f76ff6f33bfff32ffefbbfffff6bf6fbabfeffa8fff22ffff022fff068fff22afff1f0fff0a",
  "5ffff24fffd20fff020fff430fff0f0fff062fff021fff0a5fffcaffff222fff9a8fff88ffdf22ffef88bf",
  "cf040f4f222f6f222fff88dfcf004f4f988fcf222f7f632f6f151f5f040f4f0aff6f026fcf8affdf666f6f",
  "f88fcf8c8fcf2affefa8afcf0ccfcf6eefef1f1fff084fcf08cfdfffffff191fdf1b1fdffffffffc1fcf08",
  "0fef4c4fcfffffff2a2fef888ffff8g11/02ffff40ffff62ffff20ffff8fffff54ffff00ffff00ffff38ff",
  "ff88fffff0ffff22ffff84ffffafffff22ffff88fff9fcfcf2fffefffff4f4f4f4f3f6f6f2f6f6f1f5f5ff",
  "fff4f1f6f4f1f5f5f2f4f4f0f4f4f0f5f4fffffff0fffdf9fffdf2f6f6f8fcfcfffcfcfafffef4f6f4f0f4",
  "f4f2f6f6f8fcfcf1f4f4f0fff4f1f6f4f0f5f4f5f5f5f1f5f7f0f4f4f0f4f6f0f4fefffffcf2f6f6f8fffc",
  "ffd9fdff7fffff5bf5ff75f5ff73f7fff1fdffd5f5ff55f7ff51f5ff59f5ff71f5ff73f7ff51fdffd9ffff",
  "77g10/77f7ffd9fdfbfbfffffffff222f7f26af6f226f6f23af6f2a6f6fffffff322f7fffffff232f6f22f",
  "f6f666f6f22ff6f226fefeaffffa22f6faaafff8affcf33ffff032fff062f4f222f6f022f4ffa6fff02ff6",
  "f522f4ff22f4f0f2f4f022f4f163f5f822f6f226fef8fffcff32fff9bbfdfc89fcfa2ffeff8afcf8c8fef2",
  "32f6f028fcf197f5f004f4f544fff040f4f030fff000f4f040f6fffffff804fcfceffcf222f6fcccfcfeee",
  "fef33ffff222f6f66ff6f222f6f22af6f2a6f6faaefef322f6f222f6f233f6f222f6fa62f6fffffff33fff",
  "faaffff223fffaaaffff8cfcf22ffef00efcfffffff226fef025fcfffffff444fcfb05fcf004fcf13ffdf0",
  "f4fcf8ccfcf226fefa26fef8affef326fef88cfcfcc8fcff2ffff802f4f840fffaabfef860f4fcc4f4f884",
  "f4f911f5f991f5f8bcf4f911f5f840f4f900f6f804fff8affcfa22f6f9f9fdffa9fff32ffff103fff141ff",
  "f323fff169fff185fffbaffff121fff565fff333fffdfdfff545fff101fff125fff9affff767fff98ffff8",
  "88fefbbg10/8cafefaaafeffa9fefa8cfef8fcfef988fff8f8fefcfefef8f9fef8fafef8c8fefcdcfeffaf",
  "fefaeafff8f8fef98cfef7effef997fff5c4fef3a7f6f1aff6f3a6f6f18ffff187fef184f6g13/1c4f6fff",
  "ffff184fff9affef7e6f6f98cfff89cfcf23ffef012fcf55ff4ff32f6fffffff09ff4fffffffff0f4f01ff",
  "4fffffff332f6f052f5f898fef89cfcfcfffcf232f6f89cfcfffffffafffef6f2f4f2f0f4f2f2f6f2f0fff",
  "2f6f4fafcfffff2f4fff0fcf2f1f4f2f0f4f2f0fff6f4f6f6f4fcfafffcf2f2f6faf8fcg13/546f4f544f4",
  "f776f6f564f4fdc4f4fdccfcf544f4fdccfcf5f4f4f554f4f554f4f766ffff64fffdfffcff66f6fffffff9",
  "99fdfaaffef00af4f150f4f222f6fffffff884f4f226f6f1f0f4f401f4f23af6f020f4ffc8fffffffff104",
  "fcfffffffa22f6f8f8fcf"]

/-- Packed bitset 1 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask1 : Nat := sunMask% [
  "cccfcf22ffef88afcf041f4fffafef222fff4cff4fffffff100f4f000f4ffffffff22f6fffffff888fef00",
  "4fcf9bffdf233f6f888fcf888fef33ffff0f3f6f040f6f222f6f020fffffffff004fff101f7f010f6f0f0f",
  "6f000f6fffffff000f6ffffffffeffef333f7f888feff88fcf72ffff722f6f540f4f766f6ff2ff6f594f4f",
  "d8cfcf500f4f500f5fff8fcf500f4f540f4f500f6f504ffffaffcf722f6fd8ffcfcccfff3bffff082fffff",
  "ffff6e6fffffffff084fff084fff3affff080fff0b0fff080fff0f0fff191fffffffff8affff3b3fff8f8f",
  "fff99fdff3fffff13ffff51f5ffbbffff31f5ff95f5ff15f5ff11f5ff11f5ff31f5ff11f5ff51f5ff11f7f",
  "fffffffbffdff33f7ff99fdf888fcfffffff002f5f040f4f333f7fff2ffff84f5f004f5f100f4f000f4f0f",
  "0f4f000f4fffffff000f6f8fcfcf8affcf222f7fffffff8a9fcf33ffff022f4f262f6f666f6f020f4f2aff",
  "6f46ff4f120f4f02ff4f030f4f020f4f0fff4f020fff02ffcf9bffdf333f7f8f8fcf888fcf22ffef557f5f",
  "040f4ffabfef8a8fcf084f4f226f6ff44f4f000f5f030f4fffffff040f4f010f6f2f6feffaffcf222f6f88",
  "8fcffbbfffffffff713f5f751f5f733f7fffffff795f5f715f5f711f5f711ffffb9fdf711f5f751f5fff1f",
  "7f715fffffffff733f7ff99fdfbabfefffffff32bf6ffffffff3bf7f32bf7f3aff6f3fff6f32bf6f32bf6f",
  "3fbf6f32bf6f76ff6f33bf7f32ffefbbffff32bf6fbabfeffa8fff22ffff022fff060fff222fff0f0fff0a",
  "5ffff24fff120fff020fff030fff0f0fff060fff021fff025fff8affff222fff8a8fff88ffdf22ffef88bf",
  "cf040f4f222f6f222fff88dfcf004f4f988fcf222f7f232f6f111f5f040f4f00ff6f004fcf8affdf666f6f",
  "f88fcf888fcf2affef88afcf0c0fcf6e6fef1f1fff084fcf084fdfffffff191fdf1b1fdffffffffc1fcf08",
  "0fef4c4fcfffffff2a2fef888ffff8g11/02ffff40ffff22ffff20ffff8fffff54ffff00ffff00ffff30ff",
  "ff88fffff0ffff22ffff04ffffafffff22ffff88fff8fcfcf2fffefffff4f0f4f4f2f6f6f2f6f6f1f5f5ff",
  "fff4f1f4f4f1f5f5f0f4f4f0f4f4f0f5f4fffffff0fffdf9fffdf2f6f6f8fcfcfffcfcfafffef0f6f4f0f4",
  "f4f2f6f6f8fcfcf0f4f4f0fff4f1f4f4f0f5f4f1f5f5f1f5f5f0f4f4f0f4f6f0f4fcfffffcf2f6f6f8fffc",
  "ffd9fdff7fffff53f5ff51f5ff73f7fff1f5ffd5f5ff55f5ff51f5ff51f5ff71f5ff73f7ff51f5ffd9ffff",
  "77fffffffdff77f7ffd9fdfbbbfffffffff222f7f262f6f222f6f232f6f2a6f6fffffff322f7fffffff232",
  "f6f22ff6f666f6f22ff6f226fefaaffff222f6faaafff8affcf33ffff032fff062f4f222f6f022f4ffa6ff",
  "f02ff4f122f4ff22f4f0f2f4f022f4f063f5f022f6f226fef8fffcff32fff9bbfdf889fcf22ffeff8afcf8",
  "c8fcf232f6f020f4f195f5f004f4f544fff000f4f030fff000f4f040f4fffffff004fcfceffcf222f6fccc",
  "fcfeeefef33ffff222f6f66ff6f222f6f222f6f2a6f6faaefef322f6f222f6f233f6f222f6f262f6ffffff",
  "f337fffaaffff223fffaaaffff8cfcf22ffef006fcfffffff226fef025fcfffffff444fcf105fcf004fcf1",
  "3ffdf0f4fcf8ccfcf226fef226fef8affcf226fef88cfcf888fcff2ffff802f4f840fffaabfef820f4fcc4",
  "f4f804f4f911f5f911f5f830f4f911f5f840f4f800f6f804fff8affcfa22f6f9f9fdff89fff32ffff103ff",
  "f141fff323fff121fff185fffbaffff101fff545fff333fffdfdfff545fff101fff105fff9affff767fff9",
  "8ffff888fefbbg10/8c8fefaaafeffa9fef88cfef8fcfef988fff8f8fefcfcfef8f9fef8f8fef888fef89c",
  "feffaffefaaafff8f8fef98cfef7effef197fff1c4f6f3a7f6f1aff6f3a6f6f18ffff185f6f184f6g13/1c",
  "4f6fffffff184fff9affef7e6f6f98cfff898fcf23ffef012f4f45ff4ff32f6fffffff09ff4fffffffff0f",
  "4f01ff4fffffff232f6f050f5f898fef89cfcfcfffcf232f6f898fcfffffffafffef2f2f4f2f0f4f2f2f6f",
  "2f0fff2f4f4fafcfff3f0f4fff0f4f2f1f4f2f0f4f2f0fff6f4f6f2f4fcfafffcf2f2f6faf8fcg13/546f4",
  "f544f4f776f6f564f4f5c4f4fdccfcf544f4fdccfcf5f4f4f554f4f554f4f766f7ff44fffdfffcf766f6ff",
  "fffff999fdfaaffef002f4f050f4f222f6fffffff084f4f226f6f1f0f4f001f4f232f6f000f4ffc8ffffff",
  "fff004fcfffffff222f6f8f8fcf"]

/-- Packed bitset 2 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask2 : Nat := sunMask% [
  "ffffef67ffefffefefb7ff6ffffffff32g16/7ef6f6f6f6g21/efefefffefbfffffa3ff6fbbbfffdfcfffb",
  "fffffff7fffefcfff7fffffff8fffffffff7fffff1f9fff09afffefeffff9g11/ddg21/edcfffffffdffff",
  "fffff7f7ffddfdg20/ddfdffffffffd7f5g27/7g16/dffdfdfcg11/7g27/395fff3ffffff97g10/bg11/dg",
  "10/cbffffff7fffffafffffdfdffbffffff7ffffd9fdffffffff71f5ffffffff1dfdfffffdffdffdff7ff7",
  "ff9g12/7f7ffffffffbfffff3bf7ff99fdfdfffcg11/5g35/efd7ffdfefffeff7g22/efffef67g10/bg15/",
  "7fff2f7f7fff7fafbfffffffffeg11/6fffffffef7g15/eg21/afafffbfcfdg11/dfedcfdffbbffffb8fdf",
  "ffffffebefffffefffa9afdfffeg16/dcg13/dfffefffb99fdg17/dffdff5f7b3f7g21/9fdf7fbg10/bg12",
  "/7ffffb7fffffffff7b3ffff9bfdg27/bg15/bfff7fbfff7f7fff7g25/bfffffbfffffffff7g13/23fffff",
  "f7fffafbfff3bbfff3f3g10/37ffff3bfff333fff6g18/7ffffefffffeffffff33ffffbbfffbfffff67fff",
  "fffffcfad8fcf7b3fff633fffffffff256f5fffffff232f7f67ff7ff5g14/6ff36fefffffff676f6g13/6f",
  "ffefffefefffffff7g17/2fefffffffff3f3fff7g19/efeg13/2fffefbfbg111/dfdg13/efffcfeg23/7f9",
  "fef6fffffffefef6g19/bfffff9fffffafefefafefeg113/dff7ffffffff5fff5f5fffffffffdg11/5f7ff",
  "fdf5fffff5ff7ff7ff7g11/ddffff77g10/77f7ffddfdfbg13/efffafafefbbfffffbafeg14/bag16/bg11",
  "/bffefabffefebfffffbafefabafffdfffdg14/73ffffb7f7f5b7f5g11/7f73bf7ffbbfff7fff7ff3g11/3",
  "7f7ff37fffdfffdff7g17/3ffffffffdffd9ffffb3f7ff7g11/15f5ff7cg16/1g17/37feffffffff3ff6ff",
  "dcfcg19/e7ff6ffbbfffebafffffffffabffff33bf7f23ff6fe7fffff3g28/677fffabbfffffeg21/7f7ff",
  "f4g11/7d6fffffffff4dffff7g19/7fffef6fffdfffffff6g11/eg11/efffffafffffbfffef2fffffffffe",
  "g13/3g23/6fffffffffefffffeg13/dfff3g11/bf9fffff7fff3fbfffffffffbfffffff9fff5f7g29/7fff",
  "9fffff7f7fffffffff9fcfefbbg16/bbfffffbg22/9fbfffffffeg26/bffefafafff8g15/efff7fffffefe",
  "f3f7fff7fff6g19/3f6f6g25/bf6fffffffff7f6f6fffefffffffff7g15/7fffbf7g25/73ff7g20/bffffb",
  "bg10/bfbfffbg11/bfffffffff5fff8fffff3f7f3f6fffffffffbfcg13/df7fff7g15/6f7fff6fffbfffdf",
  "3f2f7fffcg17/6f6g13/d74f6fffffffffcfffdfcfeffdffff7fff7ff7g12/efffff6fffffffeff7ff6g21",
  "/ef4ffddfcf7f7g15/776f7f5fdf5f557fcff7ef6ff7g17/76g10/76f6fffffff"]

/-- Packed bitset 3 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask3 : Nat := sunMask% [
  "ffffff6fffefffefefbfffefffffffff7g17/efeg27/efeg13/bg11/dfffffbfffffff7fffefdg11/9ffff",
  "fffff7fffff7fdfffffffffefeg16/ddg21/eddfffffffdfffffffff7ffffddfdg20/ddfdg56/dffffdg13",
  "/7g33/3g49/7g23/7fffff9fdfffffffff9fdfffffffffdfdfffffdg27/7g23/dfdfffffdg11/dg47/eg63",
  "/3fff7fffffag49/eg21/efffffffffdg11/dfeddfdfffffffffdfdfffffffffefffffeg11/eg16/dcg17/",
  "effffddfdg20/dffdf7f3g53/7g15/7f7g51/bg41/bg29/3g11/afbfffffbfff3fbg17/bg33/eg29/6g11/",
  "ad9fffffbfff6f3fffffffff3d6g15/6g21/efffefefffffff6f6feg17/efffefefffffff7g17/3feg35/e",
  "feg13/2fffeg115/dg19/dg27/bfefffffffffefeg21/bg11/afeg121/dg11/dfffdfdfffffffffdg11/7f",
  "ffffdfdg45/7ffffddfdg83/eg17/efefffffdfffdg25/dfffdg92/dbfffff3g17/7g43/eg14/ddfcg61/e",
  "g41/eg29/7f7fff4g11/7d6g15/7g19/7fffefeg135/7g11/bfffffff7fff3fbfffffffffbfffffffdg45/",
  "7f7g105/efefffcg15/eg11/ef3fffff7g53/bg15/eg13/7g77/bg11/bg17/bfffffffffdfffdfffff3fff",
  "3f7g27/7g19/7g15/3f7fffffdg130/ddfcf7f7g15/7fffff7fdfdfffffffffefeg33/6fefffffff"]

/-- Packed bitset 4 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask4 : Nat := sunMask% [
  "ffffef6fffefffefefb7ff6fffffffff6g16/7ff6fff6f6g21/efefefffefffffffa7ff6g13/bfffffff7f",
  "ffefdfff7fffffff8g23/efffefeffffdg12/dg21/efefffffffdfffffffff7f7g26/dffdfffffffff7f7g",
  "27/7g21/dfeg11/7g33/3fffffff7g33/efffffff7g23/7ffffd9g10/79f5ffffffff5dfffffffdfffffff",
  "f7fffffdg12/7f7g14/7ff7fffffffdfffdg11/5g38/7ffffefffeff7g28/77g10/bg19/2fff7fffffag11",
  "/eg37/eg21/efefffffffdg11/dffddfdfffbfffff9fdg44/ddg43/dffdff5f7f7f7g51/7fffff7fffffff",
  "ff7f7g57/bfff7fffff7g31/bfffffffff7g13/3g11/afbfffbfbfff3fbg10/7g11/7g23/7ffffeg12/7g1",
  "6/eg11/ad8fefff3g15/a5g11/76fffefff7ffdg14/6ff76fffffffffe76f6g21/efeg27/eg35/efeg17/e",
  "g115/dg19/cfeg25/bfff6fffffffefefeg31/efefeg119/dg11/5fff5f5fffffffffdg11/5f7fffff5fff",
  "ff7ff7ff7ff7g12/dg17/7f7g25/efffeg59/efefffeg11/efefffffdfffdg15/7fffffff7fdf7f5g17/7g",
  "11/7g15/7fffff7g47/3f7g14/77f7ff7g17/7g18/7feg15/efeg43/eg17/eg49/eg21/7f7fff6g12/d6g1",
  "5/7g19/7fffef6g135/3g11/bfbfffff7fff3fbfffffffffbg13/7g29/7fffbfffff7f7g11/efeg19/bg39",
  "/eg31/afefffeg15/eg11/efbg33/eg41/eg13/7g15/7fffff7g26/7ff7g55/bfffffffff5fffdfffff3f7",
  "f3f6g27/7g19/ef7fff6fffbfffff3f6f7fffeg17/6f6g14/76g11/cg22/7g12/efffff6g10/7ff6g29/cf",
  "7f7g16/76f7f7fff5ff77ffff7ef6ff7g17/7g11/76f6fffffff"]

/-- Packed bitset 5 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask5 : Nat := sunMask% [
  "dfdfff6fffff8fefff5g11/af2fffcg17/1f6g11/6fffffffff8fefffefffffbfffff2f3fffbfbffffccff",
  "ffbffffff3ffffe4ffffb3fffff2g10/a4g10/befffffcffff80g11/eg10/efffffb3g10/dffff7fffff7f",
  "6f7fdd6fffff7fffffffffddefdfffffff7fff7fffef5fffeg11/6f7f5f7g27/ddcfffbfffffa8ag21/dcc",
  "fff98efffbafffff8ffffdfefffaaafff8f8fff9dg10/eeffffbbbfffag12/bfffff57ffff51ffffbfffff",
  "31f5ff9dfdff15ffff7ffdffdffdff7df5ff93fdffd3f5fff7f7ffffffffbfffff77f7g19/557f5fcdcfdf",
  "ffffffff6g10/67fff56ff5fd55fdf5fcfdf44cfdg25/76eg21/567f7ff66f7f77ff7f666fdffeffffc7ff",
  "5f5fff5f77ffff57cf5fc6ffdfcfff5fee6g15/777f7feffffffddfffffffff557f5f555f5fffffff9b9ff",
  "fffffffbf7ffff7ffff515f5fffdfdfffffffdfff7ff17f7g13/373fffbbg17/dffdffd9f5f777f7ffffff",
  "ffddg10/7ffdf7fffffffffdf773ffff55f5fff7g27/bbg10/3ag11/7bfff32bf7fbg11/32ff7f76ff7fff",
  "ffff3ebffff6ff7f33ffffbaffffbbfffff6ff7fbafffffbcfff33ffff132fff1f8fff33bfff1f0fff9bdf",
  "fff34fffdfffff134fff57cfff5fffffd7ffff57g11/bffff336fffbbbfff9cfffff6ffff98bfdf9c0f7fb",
  "b3f7fb3ffff99dfdf98ff5fffffffb26f7ff7ff7f951fdf94af5f9aff7ffaeg10/66f7ffabffffefffffaf",
  "ffffaag23/effffaeg10/b7g16/e7ffffag23/abg16/23ffff62ffff73ffff6affffafffff76ffff6fffff",
  "66ffff7effffbag10/27ffffag11/22ffffabfff9fcfff3g11/cfcfffffffff2f6fffdfdfffffffff1fff7",
  "fffffff7fcf7f1f4fffcf5fffffffffbg11/6f6f7fbg17/dfefffcfcfffffffffefcfffdfcfffdfffffdff",
  "fffffdfffffdfffdfdfffcfcfffcfefffefeg15/effffffdfffff7fffff7bf5ff75f5ff73f7fff5fdffdff",
  "fff55f7fffff5ff5df7ff7df5ff7fffff51fdffdg18/7f7fffbfffbg11/222f7faeafff777f7ff3af7faae",
  "fffffffff32ff7g14/2ffffeeefff66ff7faaefffeaffffa22fffaaffffdbg11/33ffff7bg10/3g10/dfff",
  "fff3fffffbg10/d3bfffd7ffffd37ffffbg11/3bffffbfffffbfffff3g17/bfffffbbg10/36ffff7g12/ef",
  "fff33g16/beg10/33g10/eefff33g10/66ff7fbbbfffaaafffaaefffaaffff32ff7f32g10/b33fffa63f7g",
  "13/baffff22g11/8cfffafffff20efffffffff777fff227g10/44fffbfffff30cfff77g17/37fffaaefffa",
  "affffb37g118/adfff3affff183fff1c1fffbb3fff3fbfffddffffbaffff1affff5e5fffffffffdfffffdc",
  "ffffff7fffbaffffbaffff7e7fffbafffffacfffbbg16/bffffffb9fffaacg15/9fdfffdfefffcfdfff8fa",
  "fffffffffefeffffaffffaeafffafffffdfcfffffffff9fffffdfcfffbfffff9fffffffefffbg11/bfeg15",
  "/dfcfffffffffbg13/efffbfffff99dfff77ffff557fdf55ff5ff37f7fffffff99g16/11ff5g13/9dbfdf9",
  "9ffffbbg10/37bfffbbg20/5fff0fffff3f7fff0fffffefdfffcg11/6fdg15/0g23/afffffbg15/557f5f7",
  "77f7f777f7fffdfffddffdfdfdfdf57ff5fdddfdf5fdf5fd55fdfffffff777g16/77f7fffffffddfffffef",
  "fff76ef7f557fdf7f7fffffffffdeefdfffffff5fff7f547f5f77ef7f777g16/eeg10/66f7fffffff"]

/-- Packed bitset 6 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask6 : Nat := sunMask% [
  "ffffff6fffffffeg15/af6g23/7g27/efffffbfffffefffffbfffffffdg11/7fffffdg11/ag23/efffffef",
  "fffdg54/7f7g31/7fff7fffef5g15/6g33/dfcg45/bg13/efffffffffafag15/efffffbg25/7ffff51g10/",
  "79f5ffffffff55ffff7ffdffdffdff7ff7ffdfffffd3f5fffff7g14/7ff7g50/7g11/5ffdf7ffffff5g28/",
  "77g26/7fff6f7f7fff7fefffdfffffffefff5g29/5g25/efffffffdg13/dffddfdfffffffffdfffffffffb",
  "g36/dg44/dffdff5g29/dg20/5ffdg31/bg25/bfffbfbg15/bfff7fffff7g31/bfffffffff7g13/3ffffff",
  "fefffbf8fff3fbfff3fag10/7cg10/7cfff7g18/7g17/7efffbfbg21/bd0fffff3g15/bdff5ffffffff76f",
  "fff7ff7ff5ffffb5ff5fffff7fffeg10/76f7g21/eg29/eg11/7g17/7g29/bg111/dfdg17/cg27/9fff7ff",
  "fffffffeg33/efefffbg129/5fff5f5fffffffffdg11/5f7fffff5ff7df7ff7ff7ff7fffff51fdffdg18/7",
  "f7g25/eg53/eg11/eg17/efffffdg150/77ffff7g36/eg131/eg21/7f7fff6f7g10/d6g10/dffff7g23/ef",
  "eg11/7g119/dfff3fffffff7fffbd9fffbf3fff3fbfffffffffbg13/5g16/dg16/bfffff7f7g15/bg17/bf",
  "ffffff9g39/afafffffffffefefffffffffafefffag29/bfffffbg25/eg17/cg23/eg15/7g12/7ff7fffff",
  "7g26/7ff7g65/5fffcfffff3f7fff4g25/dg15/8g23/eg23/7f7fffffffff7f7fffdg11/dg10/ddg10/7g2",
  "9/7ff7g29/df7f7g21/5fff7ff57ffff7ef7ff7g18/eg10/76f7fffffff"]

/-- Packed bitset 7 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask7 : Nat := sunMask% [
  "ffffff6fffffag17/ag23/3g23/ag11/bfffff6g12/dfffffbg11/efffffbg17/ag23/ag23/efffffbg16/",
  "7fffffffff7ffdg28/7fff7fffff5g17/7f5g42/8g29/cffffbag16/eeffffbfffffbdg10/eeffffbbg17/",
  "bfffff5fffff5fffffbfffff3ff5ffffffff1fffff7ffdffdffdff7ff5ffdfffffdff5g20/7ff7g20/7fff",
  "fedffdg20/6g10/ddffdfffffdf4g29/76g22/dfff7fffff7f7fff7feg11/cfff5f5fffff7g17/dfff5g19",
  "/7fff7g19/d5ff5f77ff7fffffff9bg22/59ff5g17/7ff1g16/37g23/dffdfffff5f77ff7g23/df7ffffff",
  "fffdf77fffff5ffdg31/bg11/bg17/3g17/3g17/7g11/3fffffbfffffbg23/3g11/3fffff3fffff3g17/dg",
  "11/5fffff7fffffdfffffdg17/7fffffbg114/efffffeg35/ag11/bg23/ag136/9fffff3g11/eg29/3fff7",
  "g13/1fffffcg11/bg11/6fff7g116/dg11/7g11/7g29/dfffff7fffff7fffff5fffffdg287/7fffff7g47/",
  "7g119/8ffffefffffa8g10/7fffffaag11/cg10/38ffff7g18/bg10/aaffffbbg119/bffff3fffffb8ffff",
  "3cg10/3g11/baffff7affff7eg17/cg11/efffffaffff7eg118/dg11/dg17/dg83/7ffffff5ffdf75ff5ff",
  "7ff7g25/7fff7g13/ddffdfddg16/77g26/5g11/7g29/dg61/ddff5f77ff7ff7ff7g25/ddffdfffffffddg",
  "10/77g17/7ff7fffffffddg17/dffdf7g23/5fff7f5dff5f77ff7f77g17/eg11/eff7fffffff"]

/-- Packed bitset 8 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask8 : Nat := sunMask% [
  "ccffff22ffb204ffd440ff90ffffff81fff188ff9880fff0f0ff9c90ff90ffffff12ffb2f0ff9000ff9023",
  "ffb2bfffbfccffdcffffff99ffbf33ff3306ff1000ff10b1ff1g11/ba8afff8a2ff3b14ff14ffffff22ffb",
  "2ffffff8fff992aff32e6ff7fc8ff9c01ff39ffffffeffffe4fff744dfff46dffd54dff55cdffdcffffff4",
  "dff5e7dff545dff54fffff4efff7e4dff546fff76ffffffcdffdc4dfff5ffffffaeffbe8cff9e8cff9ebcf",
  "f9ffcff9fcffffe8cffde8cffbeffffff9dff9fccfffefeffbeacff9eaeffbeeeffff9fff9e8cffbfccfff",
  "fb2ff36a4ff1888ff1fa8ff9f91ff1f99ff9b88ff3080ff1898ff98f0ff1f80fff0c0ff1090ff10f2ff32e",
  "eff7fccffdc80ff3f88ffbf26ff321fff1100ff50a0ff1188ff99afffbea2ff3255ff5d10ff1011ff1040f",
  "f90c8ff10ffffff22ff32afff3f88ff98f8ffb9efffff6fff764fff5c5fff566fff554fff75effffecfff5",
  "44ffffc5fff545fff5ccfffd4cfff566fff5c6fff76efffffcfffdcg12/22ff3204ff1001ff303fff5b00f",
  "f71cefffcfffff840ff5810ff10ffffff08ff92f0ff1001ff10ffffffa2ff3f98ffd8f2ff338dffff2fff3",
  "205ff1017ff5065ff3127ff339dff998fff9f8dff9935ff1095ff1015ff90ffff3205ff182fff3fafff3f8",
  "dff9805fff1ecffff73fff3acffff20fff120fff124fff1bdfff9ffffff28fff8fffffff0fff074fff4e1f",
  "ff020fff0f2fff2a3ffffeefffcffffffdfffff7fff765fff545fff567fff555fffd5dfffdcffff745fff5",
  "edfff555fff747ffff6dfff54dfffdc7fff76ffffffdfffdddffffdfffffffefffe8cffd8ffffffa8ff99f",
  "fffff88ff99c8ff9a88ffd898ff9a99ff9988ff9fc8ff9888ff9faafffaabffff8aff9888ffb9f8ffbff6f",
  "f33f4ff19f4ff55f4ff55ffff1ffcff99f8ff99ffff1ff1ff11f0ff15fffffff8ff11f0ff11f2ff33f6ff7",
  "ff8ff99f0ff7ffaffbfffff33f4ff19f0ff15f4ff11f0ff1ff8ff99f2ff33f1ff19f0ff11f0ff11f0ff91f",
  "5ff55f4ffd5f2ff3fffff3ff8ff99f0ffb1a8ffbf32ff32ffffff64ff7420ff3120ff73b9ffbbf4fff42af",
  "f3a30ff333fff3420ffb0e4ff74ffffff22fff2ffffffa8ffb831ff31ffffff2fffff0ffff00ffff02ffff",
  "f5ffff19ffff88ffff00ffff81ffff0fffff08ffff8cffff22ffff22ffff2afffff8ffff82ffff188ffffa",
  "ffff287fff080fff0a0fff58ffff188fffaf4fff080fff890fff290fff880fff4c1fff0f0fff0a6fff2a3f",
  "fff88fff8a0fff588ffbf22ff7f26ff3288ffd822ff3700ff1188ff9888fff822ff3e10ff1010ff10a0ff9",
  "fc9ff9854ff542fff32a2ff7f99ff9980ff39eeffff22ffb226fff2f2ffb22affb3f2ffb3aaffbaafffb6f",
  "fffff32ffbaf2ffba32ffb2f3ffbbf2ffb6f2ffb2afffbfbafffa73ffb3bdffbf26ffb324ffbd24ff91acf",
  "f9924ffffacff9da4ff9f66fffd35ffb134ff91g18/26fff3a6ffbfbdff9924fff18fffff33ff3246ff546",
  "6ff5433ff1122ff11aaffbe92ff1002ff1812fff012ff1006ff90e2ff1346ff54f6ff76a2ff3f8aff9802f",
  "ff18cffffaffff684fff495fff524fff5aeffff8cfffc94fff604fffc14fff415fff504fff4ccfffcf7fff",
  "726ffffa6ffff9dfffd84fff5ccffffbbffbb8cff9888ff98a8ff99aaffbb88ff9888ff9a88ff9899ff9f9",
  "aff98ffffffc8ff9c88ff98aafffaaaffff88fffcccffff88ffbf2fff330eff3500ff31ffffff11ff3188f",
  "fb980ff3500ff3bffffff32ff3388ffb9c4ff7ff0ff3122ff33a2ffbf8cffb98affb9ccffffa2ff3f85ff1",
  "88fff18affff980ff9f88ff9880ff18c0fff890ff1894ff5c82ff98f0ff1880ff18e6ff7ef2ff3fcffff88",
  "8ffb98affbf23ff3615fff110ff1064ff5d00ff11c8ff9880ff322fff3a32ffb210ff90ffffffc0fff000f",
  "f1033ff33b3ff3f88ff9802ff31aaffbf66ff76f4ff1001ff1422ff1188ff9988ff98ffffff00ff1a54ff1",
  "03ffff2ffffffc8ff9a80ff10f2ff32ffffff8aff9804ff31faffbg11/18ffff30f8ff19fafff3f8ff98f8",
  "fff0f9ff18f8ff10f8fff0f9ff91f8ff14f8ff10faff32faff3ff8ff98f9ff31g12/15ff1137ff3337ff11",
  "37ff33ddff9995ff1115ff1915ff1155ff119dfff9f5ff1155ff11fffffff7ff3f9fff999ffff1c8ffbf62",
  "ff33ffff1040ff1f60ff1fffffffcfff98ffffff40ff3855ff1f50ff5862ffb2ffffffccff9862ff33f3ff",
  "3fc8ff9862ff33"]

/-- Packed bitset 9 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask9 : Nat := sunMask% [
  "ccffff22ffb204ff9000ff90ffffff01fff188ff9880fff0f0ff9810ff90ffffff10ff92f0ff9000ff9023",
  "ffb2bfffbfccffdcffffff99ffbf33ff3304ff1000ff1031ff1g11/ba88fff822ff3b10ff10ffffff22ffb",
  "2ffffff8fff9922ff32e6ff7f88ff9801ff31ffffffeffffe4dff544dfff46dff554dff55cdffdcffffff4",
  "dff5c5dff545dff54ffffd4efff764dff546fff76ffffffcdffdc4dfff5ffffffaeffbe8cff9e8cff9ebcf",
  "f9ffcff9fcfffde8cff9e8cff9effffff9dff9fccffdefcff9e8cff9eaeffbeeeffff9dff9e8cffbfccfff",
  "fb2ff3284ff1080ff1fa8ff9f91ff1f99ff9980ff1080ff1898ff98f0ff1f80fff0c0ff1090ff10f2ff32e",
  "6ff7fccffdc80ff3f88ffbf22ff321fff1100ff1020ff1188ff99afffbaa2ff3255ff5d10ff1011ff1000f",
  "f90c0ff10ffffff22ff32afff3f88ff98f8ffb9cfffff6fff764fff545fff546fff554fff55effffecfff5",
  "44ffffc5fff545fff544fffd4cfff564fff546fff76efff7fcfffdcg12/22ff3204ff1001ff103fff1100f",
  "f11ccffdcfffff800ff1810ff10ffffff00ff92f0ff1001ff10ffffffa2ff3f98ff98f2ff338dffbf2fff3",
  "205ff1015ff1025ff1127ff339dff998fff9f8dff9915ff1015ff1015ff90ffff3205ff1027ff3fafff3f8",
  "dff9805fff1ecffff33fff3acffff20fff120fff120fff1b9fff9ffffff20fff8fffffff0fff074fff4e1f",
  "ff020fff0f2fff2a3ffffecfffcffffffdfffff7fff765fff545fff547fff555fff55dfffdcffff545fff5",
  "c5fff555fff547ffff6dfff54dfffdc7fff76ffff7fdfffdddffffdfffffffefffe8cff98ffffffa8ff99f",
  "fffff88ff9988ff9888ff9898ff9899ff9988ff9fc8ff9888ff9faafffaabffbf88ff9888ffb9f8ffbff2f",
  "f33f4ff11f4ff55f4ff55ffff1ff8ff99f8ff99ffff1ff1ff11f0ff11fffffff0ff11f0ff11f2ff33f6ff7",
  "ff8ff99f0ff3ffaffbfffff33f4ff11f0ff11f0ff11f0ff1ff8ff99f2ff33f1ff19f0ff11f0ff11f0ff91f",
  "5ff55f4ff55f2ff3fffff3ff8ff99f0ff31a8ffbf32ff32ffffff64ff7420ff3120ff31b9ffb9f4fff422f",
  "f3a30ff333fff3020ffb0e4ff74ffffff22fff2ffffffa8ffb831ff31ffffff2fffff0ffff00ffff02ffff",
  "f1ffff19ffff88ffff00ffff81ffff0fffff08ffff8cffff22ffff22ffff2afffff8ffff80ffff188ffffa",
  "ffff285fff080fff0a0fff18ffff188fff8f0fff080fff890fff290fff080fff0c1fff0f0fff0a2fff2a3f",
  "fff88fff880fff188ffbf22ff3f26ff3288ff9822ff3300ff1188ff9888fff822ff3a10ff1010ff1000ff9",
  "fc9ff9854ff542fff32a2ff3f99ff9900ff31eeffff22ffb226ffb2f2ffb222ffb3f2ffb3aaffbaafffb2f",
  "fffff32ffb2f2ffb232ffb2f3ffb3f2ffb2f2ffb2afffbfbaffba33ffb3bdffbf26ffb324ff9124ff91acf",
  "f9924ffffacff99a4ff9f24fff935ff9134ff91g18/26ffb3a6ffbfbdff9924fff18fffbf33ff3246ff544",
  "6ff5433ff1102ff11aaffba92ff1002ff1812fff012ff1002ff90c2ff1346ff54f6ff76a2ff3f8aff9802f",
  "ff18cffff2ffff604fff415fff524fff5aeffff8cfffc94fff404fffc14fff415fff504fff4ccfffcf7fff",
  "726ffffa6ffff9dfffd04fff5ccffffbbffbb8cff9888ff98a8ff99aaffbb88ff9888ff9888ff9899ff9f9",
  "8ff98ffffffc8ff9888ff98aafffaaaffbf88fff8ccffff88ffbf2fff3304ff3100ff31ffffff11ff3188f",
  "fb980ff3100ff39ffffff32ff3388ffb9c4ff7ff0ff3122ff33a2ff3f88ffb988ffb9ccffffa2ff3f85ff1",
  "88fff18affff980ff1f88ff9880ff1880fff890ff1890ff1880ff98f0ff1880ff18e6ff7ef2ff3f8ffff88",
  "8ffb988ffbf23ff3215fff110ff1064ff5500ff1188ff9880ff102fff3a32ff3210ff10ffffffc0fff000f",
  "f1033ff33b3ff3f88ff9800ff31aaffbf66ff76f4ff1001ff1020ff1188ff9988ff98ffffff00ff1810ff1",
  "03ffff2ffffffc8ff9a00ff10f2ff32ffffff88ff9800ff31faffbffffffffdff10ffff10f8ff11fafff3f",
  "8ff98f8fff0f9ff18f8ff10f8fff0f9ff91f8ff10f8ff10faff32faff3ff8ff98f9ff31g12/15ff1137ff3",
  "335ff1137ff339dff9995ff1115ff1915ff1115ff119dff99f5ff1115ff11ffffffb7ff3f9dff991ffff1c",
  "8ffbf62ff33ffff1040ff1f60ff1fffffffcfff98ffffff40ff1851ff1f50ff1062ffb2ffffffc8ff9862f",
  "f33f3ff3fc8ff9862ff33"]

/-- Packed bitset 10 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask10 : Nat := sunMask% [
  "efffff3ffff3ffffffeffffbffffffaffff1effffcfffff8fffffcbffff1g11/bfffff32ffff0ffffffbff",
  "fffeffffcfffffff9fffff7fff7fffffff4fff9f3g17/afff8f2fffbf5g11/2fffbg11/9fefffefefffff8",
  "fffcfbg16/dfff7ffdffff7ffff7ffffffddffddffffff7fff7f7fff565fff55fffffdffff7fddfffcg30/",
  "eeffff8cffdf9dffdffeg10/dffffe8cffdeacg10/9fffdfccg10/bcfffeaeffffeeffff9fffdfaeg17/5f",
  "f5fddffffbfffffd3ff5fddffdf99ff7995ffdd9fffd9f3ff5fbbfff9d5ff5393ff7ffbg10/ddffddg12/7",
  "ffff7dfffff45ff55fffffffefffdffffffe6fff655ff5d55ff55f7ffdf4fffddffff77ffffffeeg10/dcf",
  "ffcffffffeg11/dfff7f7fff7f6fff774ffff5efffffcfff545ffffd5ffff47fff5cffffdddfff576fff7c",
  "ffffffefffffdfffddg18/95ff5f57ff75ffffff9ffffdg11/955ff5d73ff73g13/5ff7311ff73g12/9dff",
  "fbfffffffdffff7ffffffdffdfffff5b77ff7bg11/dfffffffdffd977fff9ffffd9f5fffdfffffbg31/eff",
  "ff77fff3aeffff2fffff37fff326fffbg12/2afffafffffff2fff276fffff7fffbaafffafaffffbbffffee",
  "fffeffffffdfffff7fffffffff5f5fffd77fffff5fffd5dfffdcffff75dfff5edfff555fff747fffffdfff",
  "57dg10/eg10/ddg13/effff8cffdfffffffaafffbffffffddffddcfffda88ffd8bafffabbfffb99ffdffff",
  "fff8fffffaaffffabffff8afff8aafffbfcfffff6fff3f4ffdffffffff7fff7g13/8fff9fffffff3fff3f3",
  "fff5fffffffdffd3f4fff1feg11/9ffd9feg17/7fffffffff7f7fff3f7g11/bfff3f7fffbf3fff3f3fff3f",
  "3fffbfffff7f7fff7fbg17/bfffbafffffbg11/effffdfffffbaffffbg12/affffaffffffbffffdag17/af",
  "fffeg30/9fffff9ffff9afffffdffff9dffffc9ffffa8ffffc9ffff8ffffff8ffffddffffbeffffaaffffe",
  "ffffff8ffff8afffffccffffeffff3f7ffffc4fff1e6fff7cffff1ccfffef4fff0c4fff8f4fff2d7ffffd5",
  "ffffd5fff3f5ffffeefffeefffffccfff9ffffff9fffff36g10/8effd966ff7726ff5feeffdcceffff26ff",
  "7e36ffd016ff5aa6ffdfdfffdf56ff74affffeffffff9fffd9affffbeeffffaffff3fffffff6fff7aafff3",
  "fffffffeffffeffff6g13/2fffafffffff7fffbf3fff7faffffafffffbafffafbfffbfffffff7fff3fffff",
  "ffefffbfffffbfefffffefffff6fffff6fffff7fff3f7fff3g19/eg15/bfeg112/acffffaffff7a4ffffb5",
  "fff577ffffaeffffeefffcfcfffe24fffc34fff437fffffffffdfffffff7ffffaeffffaeffffbdfffdaeff",
  "ffccffffbffffb8cffdf8cffffaafffbaaffffeefffeaafffaffffff99ffdf9affdcg12/cefffcffffffae",
  "ffff88g11/affff2ffff3feffff0cfff3ffffff1ffff1ddfffd88fffd08fffbg12/cffffdddg16/aaffffc",
  "efffdaafffbffffffe7ffffcfffffeg12/7g10/cfffffcffffcdffffed7ffffc7fffdffffffc7fffeeg11/",
  "cffffeefffffcfffffefffffdg17/cffff9efffffeffffeg29/bcffffcg12/cffffceffffbbfffff77ffff",
  "f5ffdf15ff5db7ff7bfffffffdfffdffffff9dffdb55ff7dg12/ddffdbddfffdg12/9fffd9bffffbg22/79",
  "ffff7bfffff3ffffdcfffff0ffff5ffffff0fffff0g23/eg11/ag18/d5ff5f77ff7777ff7ff7ff77ddffdd",
  "fffff755ff5dddffddffffffddfffdf5ff5757ff75g12/dfffddffffffddffff66fff7ffffff44ff5f66g1",
  "0/cfffddffffff55ff7d55ff5f76ff7e66g16/eeg10/dcfffeeeffff"]

/-- Packed bitset 11 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask11 : Nat := sunMask% [
  "efffff7g23/afffffeg17/bg23/ag11/bfffffeg12/9g17/cg23/afffffag17/ag23/efffff9g26/7ffdg1",
  "6/ddffdfffffff7fff7fffff5f5fff7g11/7fddg35/efffffcg29/cfffffeg17/cg11/dg11/eg11/eg17/5",
  "fffffdg11/3ff5ffdffdffbfffff7ffdfffffdff7ff5g32/dffdg25/65ff5g19/e6ffff57ff5fddffdffff",
  "fdf4g29/dcg10/eg11/dfff7f7fff7fffffff4fffffefffffcfff5f5fffff5fffff7fff5fffffffdfff5f7",
  "g17/dfffdg25/77ff7fffffff9g17/dfffff7bff7g17/7ff1g16/9dg11/dg11/dffdfffff5g29/df7fffff",
  "ffffdff5g52/aeg16/3g17/2g12/effff7eg10/bbg10/bbffffeeg16/7g11/7g17/dg11/dg11/5fffff7ff",
  "fffdfffffdg138/cfffff6fffffcffdg38/bfffff3g17/4g17/9ffdffeg112/bfffffbg11/eg11/ag35/ag",
  "150/cg11/7g23/cfffffcg11/cfffff7fffff7fffff5fffffdfffffeg11/dg233/7g35/7fffff7g167/cff",
  "ffefffffadffffbdg10/aeg11/cffff2effff3cffff3g29/afffffbdffffbg114/bffff2g11/2cg10/3fff",
  "fffdffffaaffff2ag16/effffffdg16/aaffffeeg130/dg17/dg65/dg17/77fffff5ffdf75ff5g14/dg16/",
  "7fff7g13/ddffdfddg16/bfffdfbg27/7g17/dg11/5g73/77ff7g13/dfffdfffffff77ff5fddffdfffffff",
  "ddg10/77g16/dfffdffffffffdg17/dffdg13/dfffdfffffff5fff7f5dff5f77ff7f77g28/ddg10/"]

/-- Packed bitset 12 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask12 : Nat := sunMask% [
  "g11/7g11/bg23/afffffdfffff7g17/b7g30/9g21/dg19/afff9fffffbg31/efffffefffffbfffffbg20/7",
  "g35/7f7fff5f5fff7g50/efffffeffdfffffdg18/efefffeg43/effffffffdg38/bff5ffdffdffbff7ffff",
  "fdfffffd9ffff5g20/bg33/7g19/eg15/7ffff7f7fff77ffffff7g53/dfff7f7fff7fffffff5ffff5fffff",
  "fdfff56fffffd5ffff47fff5cffffdfdfffdf7g17/dfffdg25/5fff7fffffffdg42/dffff5g17/ddg23/df",
  "fdfffff5bg28/ddg11/9g49/7fff3feg47/afffag11/bg13/bfffffeg26/5fdfffd7g10/d5g11/7ffff5ff",
  "fff555fff747fffffdfffdfdg21/ddg61/bfffffbg23/bg17/bg11/7fff7f6ffdg42/3g17/bfffffffeg11",
  "/bfffbg137/dg11/bg17/bg11/dg23/eg127/cg16/dffff3ffffffdffff3fcfffefcfffafffffbfefff2ff",
  "ffffdffffffdg11/efffeffffffdffffbg24/dffff9ffffff7eff5ffffffcg12/7efff05eff5fffffdfdff",
  "fdf5g17/dfffd9fffffbfeg35/efffffffff6g13/afffag19/ag11/afffbfbfffbg23/bg13/efffffeg21/",
  "3g35/bg115/cfffffffff7g11/5fffffffefffffefffcfcfffefffffd7efff67g30/efffffdfffdg125/bf",
  "fffff7g11/7ffff9fdfffdf9fffdg25/dg27/dfbfffbfffffff7g112/dg17/dffffdg71/bg13/5ffdf5fff",
  "fdg13/dfffdg16/7g13/dfffdbdg17/dfffd9fffffbg22/7g17/dcfffff1ffff5ffffff3fffff2g35/bg24",
  "/7ffff7g11/7ffffddfffff7ffffddg24/dg17/dfffdffffffffdg16/dfffdg17/dg13/dfffdg49/"]

/-- Packed bitset 13 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask13 : Nat := sunMask% [
  "fefffff7fff3f4fff660fffafffffffdfffffdfffffffff2fffffdfbfff3ffffff7ffff7fbfffb6fffff7b",
  "fff3g18/d9ffbfffffbfdfff9bf9ff99g18/cffff8ffffbbdeff9g11/bbg12/eefffefeffffcaff9ffbffb",
  "g17/76fdfffeg12/edffdcg10/7f7fff5g12/dffffffefffff6fff7effffffedfffceffffdg13/effdffdf",
  "fdffffffffeffdffffffeg49/effffffffdffeg11/eg11/9g11/bfffffdffdffafffeffffdfffffd8g11/b",
  "ffffdbfffffffafffag25/eff73fffffb6aff7affffffebfffbeffffeefff72ffff7f7bff73ffffff7ffff",
  "3fffffbffffff6eff76ffff7ffffffbffffffefffffffff77ffff7f7fff7fffffff4fff77ffffffdfff54f",
  "ffffd7fff76g10/dddfffdf6fffff6fff76efffffcfffdeg13/7ff3fffffbfd7ff7g29/5g20/bffbfdg12/",
  "bffbfd9g20/7fffffff7fff5dffffff7fff77g16/dd7fff77g24/7fff7g18/dfffffff7fff3fcffff6ffff",
  "dffffff6cfff5g17/dg12/7g11/eg10/ae3fffffffffdffffffdfffffffff7fffff57ffff5g11/d5g11/7f",
  "fff5fffff55ffffff7ffff7dfffdfdfffff7fff77ffffffdfffdddffffdfffffffeffffeffffag18/eefff",
  "fefffbafffffbfaffbaffffffefffbfffffffefffffeafffaebffffefffbaeaffbffffffff7fff7f6ff9bg",
  "16/dg17/bfffffb3g13/bff9bfffffffaffbbf6fffffaffbbfeg113/9ffbg14/cfffcfffffff8fffbfdg14",
  "/bbg16/bbfdg11/efffefffffff8ffbg115/c8g10/cffffeccfffcffffffcffffdecfffefcfffcfffffdfa",
  "fffeffffffdffffff9g10/effffefbffffcffffcfbffffd9fffffeg10/c8ffd8ffffff58ff59edfffcc9ff",
  "fcffff3f7aff32g10/9fd9ffdf5g17/d9ff99cfffb9eefffff6ffb3fffffff6fffeg12/eeffffeg33/bfff",
  "fffff2ffffefffbffafffag10/bg14/cff99g13/cfffdfdff9ffffffdffffbbg29/bfffffffdff99fefff9",
  "g11/bg11/cfffffffbfffffffffefbfff8fffffbfffffag11/9g19/bfffffbg11/cfffffffff7fffff6f5f",
  "ffdfffffffefffffffffdfcfffefffffffefff6g31/6fffffdfffdfffffdg12/ccffdec8ff9fffffffeaff",
  "ffeffffeebfffaffffffdbff9g13/dbffffcfffffeafffeffffffd9fffdg17/bffffff71g10/7dfff9fdff",
  "fdf1g27/dfdg17/7fffffffff9fbfff9fffffff7ff7fcdffdeeffffeg10/dfefffdde5ff5dffffffdffffc",
  "ffffffcfffddfdffdfcg12/7ff7fdfffffcffffdcg11/dffff3g12/4fff55efffdcdfffffffff7f7ffff6g",
  "18/4fffff7fff33ffffffcfff9fcfffbdg13/5ff5755ff3dffffffddffd9fdfffdg10/1b7fff37g12/dfff",
  "9bdg17/dfff99dffff9feg20/7ffffffffefff3ffffdcfcfff9ffff5ffffff2g10/d9fdffdg12/3feff7ff",
  "cffd8fffff9g13/7ffb37g16/3ffffffd7ff91ffff99g17/bfdffdfdg15/bfdfff9ffffff9fdg16/cdffdg",
  "17/deg16/dfffffffeg18/eg11/efffeeeffff"]

/-- Packed bitset 14 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask14 : Nat := sunMask% [
  "feg21/bg13/dfffffffff2fffffdfbfff7g11/7fbfffb7ffffffbfffbg19/9ffbfffffbfdfff9fffff99g2",
  "3/9ffffbbdeff9g11/bbg24/daff9ffbffbg38/dffddg10/7f7fff5g12/dg25/dfffdfffffdg13/effdfff",
  "ffdg68/effffffffdg14/eg23/bfffffdfffffag15/8g11/bg13/bfffbg28/7g30/effff76ffff7f7fff77",
  "ffffff7ffff7g52/7g13/5ffff7ffffffdfff56fffffd7ffff6g10/dddfffff7g17/dfffdg14/7ff7fffff",
  "ffdg33/5g20/bffbfdg17/ddg20/7g11/ddffffff7fff7g17/ddg53/dfffffff7fffbfcfffffffffdg29/d",
  "g37/bfffffffffdg16/7fffff5fffffdg11/d5g11/7ffff5fffff55g11/7dfffdfdg21/ddg61/bffbg11/b",
  "g14/bg14/bffbffbffffffff7fffffeff9g41/b3g13/bffbbg19/bffbbg149/bg16/bbg16/bbg28/bg116/",
  "cg16/dg11/dffffffefffefcfffefffffffafffeffffffdg29/dffffffbfffffbg16/dffff9ffffff5afff",
  "ffffffcg12/7affb2g10/9ffbffdf7g17/dbff99dffff9g10/bbg25/eg38/bffffffffbg11/afffbg10/bg",
  "17/bg14/eg20/bg41/bg116/cg21/dfffffffefffffffffdfcfffefffffffefffeg31/efffffdfffdfffff",
  "dg31/bg41/bg45/bg18/7ffff9fdfffdf9g27/dfdg29/bfff9fffffff7ff7fffffdg23/dff7ff5dg11/dg1",
  "1/dffffdg30/dg12/dg17/dfffddffffdcg36/dfffffffffbbg16/bdg13/dff5fdffffdffffffdfffd9fdf",
  "ffdg16/3g13/dfff9bdg17/dfff99dffffffeg38/dcfcfff9ffff5ffffff7g10/dbfdg15/bfefffffcffd9",
  "fffff9g35/3ffffffdffff9ffff99g17/bffffffdg17/dfff9ffffff9fdg16/dfffdg17/dg17/dg49/"]

/-- Packed bitset 15 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask15 : Nat := sunMask% [
  "fefffff7fffffdfff7g13/dg15/6fffffdfbfff7ffffff7ffff7fbfffbffffff7bfff7g19/9ffbg11/bbg2",
  "9/dffffbbfeffbg11/bbg25/eg47/dfffcg12/7fff7g12/dg25/dfffdg37/eg71/eg41/dfffffag15/cg11",
  "/bg13/bg32/7ffffffbg17/bg10/77ffff7f7bff77ffffff7ffff3fffffbffffff7fff77g11/bg22/7g17/",
  "77g10/76fffffdffff76g11/dg16/77g28/7g41/7g23/bg41/7g19/7fff77g17/d7fff77g24/7g30/7ffff",
  "fcg39/dg47/dg16/7fffff77g17/dg11/7ffff7fffff77g24/7fff77g11/dg76/bg14/bg14/bg14/7fffff",
  "efffbg41/7g13/bfffbg19/afffbfeg116/bg26/cfffbfdg14/bbg16/bbg25/8ffbg116/cg15/eg23/efcf",
  "ffefffffffafffeg43/bfffff9g28/7cfff9fffffef9fffcffffff7afff6g10/bff9g23/9ffb9ffffbbg85",
  "/3g11/bfffbg10/bg32/cfffffdg14/bg41/bffeg113/dg15/7g13/efffffffffdfcfffefffffffeg41/df",
  "ffdg79/bg11/bg52/7dfff9fdfffdf1g27/dfdg29/bfffbfffffff7ff7g32/7ff7g96/dfffffcg12/7ffff",
  "eg24/7fff37g16/bg14/dff77g13/dfffffdfffdg12/7fff37g16/bbg22/b9fffffffeg39/cfcfffdffff7",
  "ffffff7g11/dfdg15/7fffffffcfffdg115/dg95/efffffeffff"]

/-- Packed bitset 16 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask16 : Nat := sunMask% [
  "c44c47644c476c6c4735df1bffffff006a03004847ffffffff5f43114f03g13/cc88b444f4f40f803cf58f",
  "b00682700f80bd55ff7311cf36818f7fdddff7119f7ff4cf70008f3a0f8f3131ff3332ff3208cf340fff30",
  "408f3465ff76028f382f8fbf9b9fb45dcffe45c466f6c46ee6e66fffffff55d77ffffff444c46ecccce667",
  "f77544f4644cc6644fcf6f66e664f5dff456cfec65cfeffffff44dcf7d64c4e666c4efa0c0e371d5bbf9db",
  "b222e3f020c0af6ee6e021f0af31f1b028c0aa2fefa8e8c8a464fcf733d1f821cfa822c0a02dc0a911b53b",
  "99dfb7d5d57351953315973179953111953f11953577fd79d9fdb119d5fffffff1519535f5f57ffffff931",
  "9fb113b53119f53cffc56ffffff7d5d57f55d57fdddff544cf6446c4fe67e66ffffffd57f5744cccf44fff",
  "65f5f5g13/c65cfe54ecf6ffffffaf0a12ff4ef6280a16373b53311f33889e9a001a12e54e56121f12100f",
  "f2119ff300faf2160a12444f57ffffff8afafa88aa9a009a5688ca8affffffeccecefddfdff9dbbbf8ca8a",
  "8ace8aa8cacaaafffa99df9b88ef8affffff8eca8acccfefeffaaaffffffdcefce88db8ac00807200e17ec",
  "cc5f755917711937002807020807ffffff8a9f8f3fff3701cc07ffffff0408474c4d4740280f821cff002c",
  "8700fc0faf2a22ffffff2ffaa63f3b333f3b33afaaaa2f2af2af2a622f3f223f6f262faea22ffaf62f2a62",
  "6fef676faa62af3afa2f2f226ffe66e6ee6f22ae2f2aaaaf37bb3f33bbff2faa2f22aa2fa2ab6f2fbf2ff6",
  "ef6f2aae3f22fbff66eeff66efef62fa3ff6baff62aa2f32ba6fffffff644cf7ffffff351933711933ffff",
  "ff021803a0085ff23ff3322f2300fc0305f8ff054803544d47f0280b8a98fb88a8fff09c03800882200cf2",
  "af88ceffffff333bb300288a010883a02cc60f3f8f101f82008cf622faf2840892c4cfc7446ccff319fb01",
  "f8820f9882g108/80882220fc22ffffffbd99fb311d33ffffff131933a0f862021f22f00ff2ffffff14f8f",
  "6040aa2644def4828228a18fa003a2220f822g108/848f0affffff6e0f0e351f13ffffff048f12450ff2af",
  "0f62861f02140f03159f1367fff2040f82cccfcf442f128e9ffa142f02059f02c4fe66ffffff6c5e66fddf",
  "ff755f77645e6f445e66ffde66465f66545ff6f4defef4fef6c4de6f545fe7467f66d77fffc47e6744fe6f",
  "df1b13ff1d13ff99g10/1933df5913df1933ff5973ff3f33df1f13dfdd13dff9f7df1f17df5dd7ff3b73df",
  "9ffbdff937ff9913f02a12f02e02ffaaaef53b53f33b37f02a02f02a02f13b53f2ff06g13/0faf2fffffff",
  "cefcff46e47g13/2bf62800802a88c8a6c4c57351913b999fb98ff8a000812b8f8ca02ff02100f02009f0f",
  "00f8f604180e444d475139139218faffffff00b802802812ffffffa8a88f353913313933023802f1391fb4",
  "2c42823f22547f4630acff8ffaf204ff02447d47ffffff92f8fa88a88ag114/a00822200c26a8182635193",
  "fb11933208822202822a888eaffffff784f62ffffff28f8f2646c66ffcdefe8afaaa258fa263a222098a28",
  "20902222d02ffffff3719133b1933131913221902ffffff061f129a8f8a46ff468af9ff078b02ffffffc22",
  "9028f39fa022d0302b913cf8daabf8faabf9fbfbffbbbbf9dbb8f8faa8fa9aaefbfea8f9faa9f8faa8f8fa",
  "f8ff9faffcdfeffffffdfb9fbffffffafafaeffbbbac54c46654c466d4cc675dd77775d77676f66554cf6e",
  "7fef6475f46554f46cdccce4ffff645fc56ddcdcf6d6c56ffffff456f4667fc46c28cf2230c522bfc16ffd",
  "d9b731f730f4c12020c12g12/12ff12028cf282fcf28e8c9a46cdd7422c12821cfa122c128f9c13f44803f",
  "fffff7c4d47355913b15933f04803025a03aac8cf465f4798cf9bffffff00f8f3ffffff444d476f6803c25",
  "9fb007c4300d80ff77e77g15/ddf757df7dfeeced56c4ff56c46577f57556fff55ec4f77fdf7df6c4655ed",
  "4ff7fc46f7fffe556c56dffcce"]

/-- Packed bitset 17 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask17 : Nat := sunMask% [
  "c44c47644c476c4c47355f13ffffff004803004803ffffffff5f03104f03g13/cc88b444d4740f8038f58f",
  "b00680300d803d55df7200cf32808f7fdddff3119f3ff4cf70008f3a0f8f3131ff3322ff3008cf300fff30",
  "408f3444df74028f382f8fbf9b9fb44dcffc44c466f4c466e6e66ffffff755d77ffffff444c46ecccce667",
  "f66544f4644cc4644fcf6f66e664f4df7446cf6c65cfeffffff44dcf6c64c4e664c4efa0c0e371d1bbb9db",
  "b222e2f020c0ae66e6e021f0af31f1b028c0a22fefa8e8c8a464d4f533d1b821cfa022c0a029c0a911953b",
  "99dfb7d5d57351953311973111953111953b11953575f57999fdb119d5fffffff1519535f5f57ffffff931",
  "9fb113953119f53cffc46ffffff7d5d57755d57fdddff444cf6444c4fe66e66ffffff555f5744cc4f44fff",
  "65f5f57g12/c65cfe446cf6ffffff8f0a12ff4ef6280a16351b13311f33888a9a000a12e44e56021f12100",
  "ff2119ff300faf2040a12444f57ffffff8afafa88aa9a009a1288ca8affffffeccecefddfdfb9dbbbf8ca8",
  "a88ca8aa8cacaaafffa99df9b88cf8affffff8cca8acccfcfefeaaaffffffccefce88da8a800807200c076",
  "c4c47351917311937000807000807ffffff8a9f8f3fff27008c07ffffff040807444d4740280f8218ff002",
  "80700f80faf2a22ffffff2ffa263f3b333f3b33afaaaa2f2af2af2a622f3f223f2f222fae222ffaf22f2a2",
  "26f6f676f2a22af3afa2f2f226ffe66e6ee6f22ae2f2aaa2f37bb3f33bbff2faa2f22aa2fa2aa6f2fbf2f7",
  "6ef6f22ae2f22faff66eeff66ef6f62fa2ff2baff22aa2f22ba2fffffff644cf7ffffff351913311933fff",
  "fff000803a0084ff23ff3322f2300fc0300f8ff040803444d47f028038a98fb88a8fbf09803800882200cf",
  "2af888effffff333bb3000882000882a008c20f1f8f100f82008cf222faf2040882444fc7446ccff319fb0",
  "0f8820f9882g108/80082220fc22ffffffbd99bb311933ffffff111933a0f862021f22f00ff2ffffff00f8",
  "f2040822444d6f4028228218fa00282200f822g108/840f02ffffff2c0f06351f13ffffff040f02040ff2a",
  "f0f42061f02140f02159f1326fff2040f02cccfcf442f028e9ffa042f02049f02c4fe66ffffff6c5e66fdd",
  "fff755f77445e6f445e66ef5e66465f66545ff6f4def6f4fef6445e6f445f67447e66d75fff447e6644de6",
  "fdf1913ff1d13ff19g10/1933df1913df1913ff1953ff3f33df1f13df9d13dff9f3df1f13df5d57ff3b33d",
  "f9ffbdff913df9913f02a02f02e02ffaa8ef53b13f33b33f02a02f02a02f13b53f2ff02g13/0faf2ffffff",
  "fcefcff46e46g13/2bf22800802a88c8a6c4c46351913b999fb88ff8a000802a8f8ca02ff02100f02008f0",
  "f00f8f2040802444d475139138218faffffff009802802802ffffffa8a88f353913313933002802f1391fa",
  "02842023f02546f4600acff0ff8f204ff02446d47ffffff82f8fa88a88ag114/a00822200c222808263519",
  "3f311933200822200822a888eaffffff300f22ffffff20f8f2644c66efcdefe8afaaa218fa222a22209822",
  "820902220d02ffffff371913331933131913020902ffffff021f029a8f8a46ff468af9ff060902ffffff42",
  "29028f19fa0229020299028f89aaaf8daabf99bfbff9bbbf99bb8f8faa8f89aaafabea8f9faa9f8faa8f8f",
  "af8ff9faffcdfeffffffdfb9fbffffffafafaaffbbaac54c46654c466d4c46755d57755d77676f66454cf6",
  "e7fef6475f46554f46cdccce4ffff645fc46cdcdcf456c46ffffff456f4645fc46820cf2220c122afc16bf",
  "9d9b331d330f0c12020c12g12/12ff12028cf202fcf28e8c9a464d57422c12821cfa022c120f9c12f04803",
  "ffffff6c4c47355913315933f04803004803a8c8cb465f4798cf8bffffff00f8f3ffffff444d474f680382",
  "58fb00680300d80ff76e66g13/dfddf757df7ddecce556c4ff56c46577f57556fff55ec4f55fdf75f6c465",
  "56d47f5fc46d77ffe556c46ddfcce"]

/-- Packed bitset 18 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask18 : Nat := sunMask% [
  "ffffff6ffeefefeeefbfff7fffffff3f6f6g15/7f6fff6f6g21/efef6ffeeffffeffafff6f7fff7fdfffff",
  "bffff3ff5cffffddff7f7df7g18/7fdff7ffeff76feeffdfffff8f8dffffdff7ffffffdffcffffffff6fdc",
  "ffffffdffffff7ff7f77g30/7f7f77ff5f57g20/5dff7f7fffdffdg11/df7dg13/5fffbfffffffdfff3f3g",
  "15/3fbffaff5fff7fefffffffff8fbfffff7fffffffff8ffffaafffeeffffeeffffdbfffffffffdf7fff9d",
  "ffffb73ffff53g10/7fffffdfffffdfffff7g10/d5fffff57g16/7fffff5fdfffdfffffff7fff57fffffff",
  "ffdg14/effff6g10/57efffefdg23/effffefffff6g17/63ffbd7ff3bff7f5ff7afffdaffffffeffff6fff",
  "fffff4ff6ffffffdffeff9f0fdfffcfdg13/affbfe4fdfd6bfffdbffffffffdfdfffdfdfffdbfbffdfdbg1",
  "1/bbffffbg20/dfdfffdg33/7ffff7ffdddfff5d5fffbbff5f3g17/9fdg11/77ffffff5ff9ffff5d57ff7f",
  "ffffffff7ffff7dffd5fbfbfffffffff2ffae7ffffffff7bffafffeaffffffaf2f72ff3ff2ffff6g13/afa",
  "bffffffe76feaefaffafa2fff666ffe6fffffffbfffffffefffbfbbffbfbbff2fag11/ag18/effffffffef",
  "efffffefff6ffefffffeg11/effffffff6ffff7ffffffbf1d7f7f1dg14/af2f7fffffffff6ff76fff67fff",
  "dff0fffdffffd47ff6febg14/ddcg10/effffeeefffffffff7g17/eg17/effffffeffff7fffffefeg17/eg",
  "115/9ffffbg12/bfd9ffffddfbg16/7abf5f62fffff7ffffffdffcff9fdbg13/bdffdffaffb66fffe76g10",
  "8/bfffdbffffff7fff5fbf1f5fffffff3f9fdfffffffff3f73bf1f5fff5f57ffff7fffffffff1fdfffdfff",
  "ffffffbffffb7fff77ffdf57g12/7f7f77g12/6f7f6g12/67f7f66g15/effefff6fffffe76fffe6ffffffe",
  "fff676ffeffdfffdbfffffffffbg12/73dfff53g11/3ffff7bg10/77dfffffdfffdfffffd7fffbf3dffffb",
  "fffff7g22/efff3fffff3f7ffffffaffffffff3f7bfffffeg26/efcfff7feg17/6eg12/7f7d57fffd5ffff",
  "dffdffffeg11/e7fff57ffff4f6fffffdffdff4f7dg14/dffcffffffff4ffc46ffffdfffffffafe9dfffff",
  "ff3f7dff0f7fc2ffffffff6ff6ff7fe2ffffc67feeffdfffff0fffcfff7fdfffffff9ffffbg126/2ffffea",
  "f59ffbfbbffbf1bf32f8ff2ffffffafaffaffffffff4ff6g12/7ffdffffffffefeffbbff9fa2ffff6g10/d",
  "fffffe2g12/3f5d733fff53g20/dfdfffffffdffdff0f8f4fffffffef6be28ff9fbafff6f4ffd77g10/eff",
  "fffffbffbffbffdfbg12/effffbfffffbffffeg16/dg11/bffffffffefffefffffffdfffdf7ffff7ffdddf",
  "fffd7fff5d777f7f77g11/7ffffffff5f57g12/5fff5fffdddfff7ff7g24/bfffff3fff5fffdfdf7f1f7f3",
  "f4g27/7g13/afdfffcfdfff6fffbfffff3fff7fffdf7g130/ddf7f7df7g16/767f7f57ff7fffffef6ffffd",
  "ffff6dg12/e6g10/7fffffff"]

/-- Packed bitset 19 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask19 : Nat := sunMask% [
  "ffffff7fffffffffefbg13/7g19/eg27/efeg13/afffefffffffdfffffbfffffff5g33/7fdfffffffffefe",
  "g39/efdfffffffdfffffffff7g107/5g33/3g23/bg39/dg29/dg17/dg23/dfffffdg25/dfffdg11/dg47/e",
  "g59/dfff3fff7fffffffffdfffffffeg33/dfffcg21/cfdfdfffffdfffffffffdfdg15/dfdg41/dfffdg53",
  "/bg45/7fffffff7fdfff7fffffffff7fffffffffdfbfbg39/bfffffffbg45/7g31/bfffbfbfff7g53/eg29",
  "/7g11/bfbg21/af7g15/6g11/3fffdfffffffff6feg35/efffffffff7g35/eg17/efeg17/eg115/dg47/bg",
  "47/ag135/dg15/dg11/7fffffdfdg51/dfdg15/7g15/7g21/eg29/eg17/efefffffdfffdg25/dfffdg47/d",
  "g41/efff3fffff3g17/7g37/efff7g19/eg49/7g11/eg41/eg29/3f7fff5g13/7g15/7g11/bfffffff7g14",
  "1/7fffffffdfffbfffffffbfff7g41/7g23/3g97/7fffffffffefffffcg29/bg75/eg79/7g41/bffffffff",
  "fdfffffffff3fff7f5g27/7g15/dfffcfdg13/3g145/7g21/7fffdfffffffffefeg43/"]

/-- Packed bitset 20 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask20 : Nat := sunMask% [
  "ffffff6fffefffefefbg11/bf6g19/efff6feg21/efeg13/afffeg21/7fffffdfff7g23/7fffffffefff6f",
  "eg17/dg21/efdfffffffdfffffffff7g33/7fffffff7g29/7g21/dg13/7g33/3fffffff7fff7feffffffff",
  "f8fbfffff7g15/bg45/dg17/dg23/dg29/dfdg59/efffefdg61/3fff7fffffafffdfffffffeg13/6ffffff",
  "fffdfffff9fffdfffcg21/cfdfdfbfffdg11/dfffdfdfffffffffdg41/dfdfffdg43/dfffffdfffbg53/7f",
  "ffff7fffffffff7fffffffffdfbfbg13/efffffffff7fffbfffeg23/eg29/efbfffff7fffefffffeffffff",
  "fbfffffffefffffbfffbfbfff3feg51/eg29/eg11/bf1fffff3g15/ag17/efffefffffff8fffdfffffefff",
  "6feg15/dfcg15/efeg45/eg11/7fffffefeg17/eg115/dg19/dg27/bg17/dg29/efffeg119/dg11/dfff5f",
  "dfffffffffdg11/7fffffffdfff7g17/1fdfffdg23/dfdg15/7g15/6fffeg37/efffefffffefefffeg13/e",
  "fffffdfffdg25/dfffdg31/dfffffdg51/efffffffff3g17/7g41/7feg17/eg15/7g33/7fffffffffefeg1",
  "1/ef7g27/eg19/efffffffff3f7fff0f7g11/7g15/7g11/8fffffff7fffffffffbg131/3fffffff7fffbfb",
  "fffbf3fff3fdfffffffffbg13/7g33/bfffff7g35/bg41/dfffff8f8fefffffffefefefffffffafffefcg1",
  "5/eg13/bg33/eg41/efffffffdfffdf7fffffffffdfffffffff7g45/dfffdg37/bfffffffffdfffdfdfff3",
  "fff3f4g41/afdfffcfffff6fffbfffff3fffffffdg133/df7f7g21/7fffdfff7fffffefefffffffffeg33/"]

/-- Packed bitset 21 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask21 : Nat := sunMask% [
  "ffffff7fffefffffefbg13/7g19/eg43/bfffff7g19/5g33/7fdfffffffff7fefffffffffdg29/7fdg125/",
  "7g15/7f7g15/3g23/9fffffff7fffffffffbg189/eg63/3fff7g47/9fffffffdg21/5fdg17/dg17/dg15/b",
  "g31/dg33/7g23/5g41/5fffffffffdg23/dg17/eg25/bfffffffbg33/7fefefbfffff7fffff7fffeg21/bf",
  "ffbfbg99/bfbg21/bf7g27/9g13/6feg15/dfcg17/efffffffff7g35/eg249/bg137/bg11/7fdfdfffffff",
  "ff7fffbf9fdg27/dg23/dfdg15/7g15/7f7g19/eg49/7g87/dg41/efff3fffff3g17/7g41/7g19/eg15/7g",
  "15/dg17/7fffdg19/5g29/5g29/3f7fff5g13/7g27/1g17/bg139/dfffbg11/7fdg57/bfffff3g97/6g15/",
  "dg23/bfffffbg215/7f3fff7f5g27/7g25/7fffbfffff3g145/7g21/7fffdg55/"]

/-- Packed bitset 22 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask22 : Nat := sunMask% [
  "ffffff6ffeefffefefbg11/bf6f6g17/efffefeg25/efffeffffeffafff7g21/5fffffdg27/7g17/dg37/d",
  "g125/7g33/3ffffaff5fffffefffffffff9fbg21/bfffffffffeg28/b7bffff73g10/7g53/7g54/7g10/57",
  "ffffefdg34/7g21/bffff3fff7f5ff7affffag11/7ffffffff4ff6ffffffdffeff9f1g21/affbfeg20/dff",
  "fffdfdfffdbfbffdg14/bbffffbg20/dg39/7g15/5ffffbffdg41/5g23/7fffffdfffdg31/bfffeaffffff",
  "bfbf73fffff2ffffeg13/bfbg11/efefbffffabfff76ffffefffffffbfffffffeg11/bbff2feg11/bg39/e",
  "ffefffffeg20/effff7ffffffbf1g21/af3g14/7g12/cg13/6feg15/dfcg10/effffeeeg45/eg173/dg25/",
  "7ag18/dffeff9fdg21/affb7ffffffeg124/7fffffdg11/dg11/77ffffdg47/77ffffdg15/7g15/7fffeg1",
  "7/eeg15/effffff7g11/eeg11/7g34/73fffff3g11/3g47/bfffff7g22/efffffffff3f7ffffffefffffff",
  "f3f7bfffffeg34/eg17/eeg22/dfffffffdffffeg11/effffdfffffcfeg11/eg20/effffffffefffeeg14/",
  "ebffffffff3f7fff0f7ff2ffffffff7ff6fffffafffff6g12/0g17/bffffbg126/ag11/bfffffbf9bfb2fc",
  "ff3ffffffeg13/cff7g24/eg11/6ffff7g17/eg12/3f7ff3bffff3g30/dfffff0f8fffffffffef6bf7ffff",
  "fbafffffcg29/bffffbg17/bfffffbffffeg28/bg48/7f7f7f7g21/5f5g13/5fff7fffffffff7g41/dfdf7",
  "f7f7f3f5g53/7fffbfffff3fff7fffdg133/dfff7g19/7e7fffffff7fffffefefffffffff6g13/e6g18/"]

/-- Packed bitset 23 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask23 : Nat := sunMask% [
  "ffdf4f6ffeef6fef4g13/a2ef5g17/4f3bdf5g25/62ff6ffffeff6ffe6faaffcffdfff7fffef3fffafffdf",
  "fff7bfbf7g12/eaffff1bfffb3ffff32ffef348g16/7affffbefafbf9fbffcdfefffdffcf7fffc6ffef6ff",
  "ffffff5dff7g13/dcfde77ff77ffcf47fdcf6777fffff7ef66ffffff77effffffffefffffffddg13/cefa8",
  "eg10/dg16/eeffe9efffaffffff8a8ecabbffff8e8ecag12/eefefe9bffdffadeceg12/7ddfff359bff31f",
  "b7f179f73fffffff19f7f57fff79dfffb119f7fffffff55df77g18/11ff7f99fffbg13/dfffff5ff5ffdff",
  "fff6fff7ffffffe6fff7ffffffddff5744fecf44ffff5fff5g19/54feg11/afbffffff389a7ff7bb7f75df",
  "778abfdaffffffe5ff5613ff539f8ff2ffffff01faff16fe52g18/88fadeffffffffdfdbfffffffddfdffd",
  "dfdffddffffbdfffffffffbfdffbffffffd9dfdb99ffdbffffff9ffbfbg18/ddg11/99b5f7ffffffddfdf7",
  "ddb5ffbfbffdfffdg13/dbffdf7fffffdfffdfffffff55dbdffffffffbfbg14/d9ffdfffaa6bffffffaffa",
  "efffffffbfbbf3affffag12/bffff2ffef6fafaee2affaffafaa6affffffefeb6fbffbfbafff6eeffeeffe",
  "ee6f3ffefffaaeef37bbff33bbff2fafffffffffa2afffbffffffeef6f6aae7f2afbff77g10/66fe7ffefb",
  "ff66fa6fbabfeg12/7ffffffb59bfff99b7g13/b9ff5ff3fff7bbbf77f3ff7795fbffd5fbd7fffffff3fb7",
  "fbbfbff99fffff99fdffc9acf2ffef3af8acffffffff7g16/a0afdfffffff1d9fc3008ef72g17/eeeeefff",
  "ffff01facf8f9fcg110/8caf3affee2fffffffddbfff9dffbg12/b0ff72f2ff72g12/96faff84dae2fffff",
  "ffaff76ffffffc0fa6ebafafag109/d9fdbffffffff9fdffd9fdfffffffff9fdbffffffff9ffbffffdbfd9",
  "ffffd9g10/d9fdbg17/bfdffdffd9fdffefef7ffffff6edeffffdfff77df7767ff7g13/57ff665efff6f6d",
  "efef6feffcedeefffffff66ff66ffffffc6ffffcefeffffbfdbffffffffbg13/73dfdf53ffffffffdf73ff",
  "ff7fffffffffdf53dfffffdfdf57g10/7ffffffbffff7ffffffffbbe73fffff3ffaeeff7fffff3bf77g13/",
  "3bf73f7ff67g32/eeeg17/eg110/8aaf3ffffffa8aafffdfbff39bfff2abff2ffffffbcaff2fafffa7cfff",
  "639aefffffaff2cfffag12/bafafab9fbg117/8caf32ffef6a8baff3d9bffbb9bf33e8ff2ffffffaaaffaf",
  "fffff78cff2ffffffe8ffff6cfef6ffffffeaeffeaafbff6efefefffffffeef676fffceg12/7fff7777df5",
  "7g12/deffdefffffff6ff46ceffff4fcf47ffffffefef66fffffe46ff4fceffdfff8febbfffeebf9ffffff",
  "bffbf9ffb8ffffeffffffefbffeffffeabfafefffffff8ffbg17/bffffffffefffeefffbfafddf5f7fffdf",
  "7ddfdf75fffff7ff7f77ff7ffffffff7g10/7fff7fffffff7fffff57ff5fffffff7fff7fffffff55ffdfff",
  "ffdffe8ff3afffda3fff5fffdfdf77ff773fdf53g18/3eff53e7fff6eeffffee8ffaffffff66ef76bffffb",
  "befffeafdfdbg112/77g16/df75ffffdfeg10/defde57ff775dffffd7ef4f77ffffffef66g10/66ffffffd",
  "5ff7edfffce"]

/-- Packed bitset 24 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask24 : Nat := sunMask% [
  "ffffef6fffefefefeg13/afeg19/6fffff7g25/efffefffffffefff6g31/7g17/efffff7g11/6fffff6g35",
  "/efffffffffdf7fffffffff7g31/7fff7fffff5fffffff7g89/bg11/dfefffffffff8f9g15/efffffbg39/",
  "7fffff7g11/7g17/7g11/7g23/7g49/eg15/df4fffcf4g53/7fff7fffff7f7fff7fefffdfffffffefff7ff",
  "fffffffcg15/dfff5g35/dg11/dfffdfdfffffffffdfffffffffbg17/dfffdfffffffdg51/dfffdf5g29/d",
  "fffffffdfffdfffffffdg37/bfefffffffbfffeg13/bg17/bfffffffff6fffffeg11/6g11/efbfffffffff",
  "6fffffefffefff3fffffffefffbfbfffbfbfff3feg93/bf9fffffbg15/bfff7g17/7fffffffdfffdg35/ef",
  "ffffffffefeg45/eg37/eg135/dg31/7g13/dfffff9fdg21/efff6g119/dg11/dfffffdg11/dg17/dg23/d",
  "g43/7g11/7fff7f6fff7g13/7fff7g19/efffefffffffefffefffffffefffffefffffffffdg23/7fdfdf5g",
  "17/7fffffffffdf5fdfffffdfdf5g47/efffffffffbf7g17/7g39/efeg17/eg111/efffffffffafeffffff",
  "fff3fffff2g29/7g29/bfffffbg125/3fffffbfffffbfbfffbfbfff3fdfffffffffbg13/dg33/bfffff7g4",
  "3/dfdg31/cfffffcfcfcfffffffefefefffffffefffefeg15/efbg11/bfffffbg27/eg41/eg11/df7fffff",
  "ffffdg11/7g29/7g13/dfff5g37/bfffffffff5fffdfdf7fff7f3fdg41/ag11/efffbfffffbg141/df7g23",
  "/7fff7fffffffffef4f7fffffffeg13/eg11/7fffffff"]

/-- Packed bitset 25 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask25 : Nat := sunMask% [
  "ffdfff7fffffefeg15/a3g22/3bg28/73fffffffeff6ffeffbbfffffdfffffffff7fffffffdfffffbfbg14",
  "/eaffffbbfffbbfffffeffff7e8g29/bfbffeffffffdffff7ffff6ffef7ffffffff7fff7g18/77ff7fffef",
  "57ffef77f7ffffffef77ffffff77g33/efbg29/effffbffffaffffffaaaedaffffffbe8efag15/effbbfff",
  "ffffeg15/dfffff59ffff3fb7ff79f7ffffffff1dffff7fffffdfffbf39f7ffffffff5fff7g19/3ff7g20/",
  "dfffff5ff5g19/eeg10/ddffdffefedf44g28/76g29/7ffff77fff7cfffdefffffff7ffdf57ffffdfcff6f",
  "ffffff7ffffdffed6g50/dfdffffffffbdg21/d9dfdfdfffdfffffff9ffbg34/df7f7ffffffdffdfffdf5g",
  "25/dfffdf7fffffdfffdfffffffd5dfdg33/bb7fffffffag11/bfbbf3bg17/bffffaffffffafaef2bffeff",
  "afaa7affffffefebffbffbffefff7eg12/7ffeffffefff7fffff7fffff7feg23/efff7feeff7g17/7ffeff",
  "ffffff7g22/7ffffffb59ffffbbbg14/b9ffdff3ffffbbbff7f3fff795ffffdffbd7fffffff3fbffffffff",
  "bbfffffbbffffe9bff2ffff3afefdffffffff7g16/a0g10/3ffff3029ff7g30/23faffafbg112/acbffbff",
  "ef6ffffffffdffffbfffbg19/2ff7ag12/96feff86daf6fffffffafff6ffffffe2fa7eg115/dg14/dffdff",
  "dg11/dg18/bfdg17/dffdbg42/eg11/77ff7767ff7g18/efefffef7fffff6feffeefeffffffff66fff6fff",
  "fffe6ffffeffeg31/3g35/3g11/7g32/bffffffff3g13/7bg16/7fffff7g36/eeg129/8fbg20/3bffffaaf",
  "ffefffffffcfffffafffe7cfff63bfffffffeg20/bbfeffbbfbg117/bdbff3ffef6b8ffff3d9fffbffbf73",
  "e9ff6ffffffbag10/78dff2g13/cfefeg12/bbfbff7efefeg17/eg20/dg41/cg11/eg23/cfffffffffbg11",
  "/bffffb9g22/bbfeg48/bfbffffff7ffffffdffdf75fffff7ff7g25/7fff7g13/d7ff5g19/77g12/afffff",
  "fffaffffffffdfdfffff7ffffff7g22/d3fffff6ffffffff9ffbg11/6g11/eg118/7g17/df77g22/57ff7f",
  "5dffffd7ff5f77g29/7ff7fffffff"]

/-- Packed bitset 26 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask26 : Nat := sunMask% [
  "ffffeffffeffffefeg15/eg19/efffff7g29/effffeffffff7g18/3g47/7g170/dg38/affffffff8feffff",
  "fffffbg31/eg47/7g53/7g29/7g24/7g10/d7ffffcg48/bg14/bg14/eg11/7ffffd3ffcff6g15/eg25/eg1",
  "0/dbg14/dfdfffffffffdg14/bg16/dg65/5g29/dg11/dg41/dfffefeg30/eg17/2ffef7g15/af7g11/eff",
  "ffffbffff7effffeg10/effffeg17/eg11/bg48/bg25/7ffffffff9g38/7g44/dfdfffffeffffef7ffefeg",
  "45/eg158/bfffff6ffffffffdg25/7ag27/eeg12/7g10/7ffffffeg113/bg14/bfdfffffffffdfdg21/dff",
  "fff9g11/bg20/bffffffffdfdg53/eeg21/eeg11/e6g22/dbg41/7g14/dfdbg29/bg28/eg27/bf7bffffeg",
  "33/efeg17/eg114/bg29/eg11/6fffffafffff6g33/bfbg122/eg29/cg23/cff7g50/effffffffeg20/dg4",
  "1/eg11/eff7g22/eg48/bffffeg107/7g17/7g36/bfffffaffffffffdfdfffffffffdfdg51/effefffffbf",
  "ffffeffdg133/dg85/"]

/-- Packed bitset 27 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask27 : Nat := sunMask% [
  "g14/eg78/eg25/7g47/7g33/ag18/cffffffeffff7g41/5fffffeg11/6g45/8g47/afcaffffffffafeag17",
  "/eg10/dg21/bg23/bg17/bg14/7g22/7g29/7g24/7g10/57ffffeg11/7g66/eg11/7fffff7ffcffeg15/ef",
  "6g22/dg11/dg15/dfdfffffffffdg31/dg47/dg17/5g29/dg11/dg96/2ffef7fffafeaffffffffaf7ag10/",
  "6g11/7fffffeg10/effffefeg15/eg23/ef6fffeg43/eg21/9g32/7fffff7g17/7g26/9fdfffffcffffef7",
  "ffcfeg42/7ffcg37/dfffdfdg112/bfffffff7ffffffffdg32/3g23/3g10/77g10/7g137/dg11/dg12/bg2",
  "9/bg28/dg15/dfffffdg38/6ffdg25/66g22/dfffffffffbg32/7g14/dfdbg22/7g11/7fffffffffbg11/a",
  "feg27/bfffffffeg35/eg130/bg31/eg11/2fffffefffff6g165/effffbg17/cg11/bg11/cg62/eg20/dg2",
  "0/eg20/eff7g11/7g22/effffffeg35/effffeaffffeg107/7g17/7g11/7g11/dfffffffffaffffffffaff",
  "ffffffdfdg66/eg14/dg133/dg41/dg41/df"]

/-- Packed bitset 28 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask28 : Nat := sunMask% [
  "ffffffffeeefff7e6fffffbfffffffff6e2g15/7feg34/bafff7afffffb3fffff6g231/7fffffff7ffffff",
  "fff6f3g15/9ffbg10/bfffffffffbfbfff5g11/7ffbfffffaffff6g35/73fffffffffb73g34/77g16/7g29",
  "/7g23/77g16/dg11/7g16/efefffff6g21/abfff3g13/bag11/7g26/2ebfffffdg16/bbafffff6g14/dfef",
  "ffdfdfffffffffceaefffffffffaeafffffag10/dg15/dg20/eg15/efffffe7fffff5g29/cg11/9g10/eff",
  "ffffdffffe8ffffeffffffbfffff4g117/efffffffafffff3g10/eafffffffffbbeg17/bg22/abg10/bfff",
  "fffefffffffff7ff7ffffffff1g23/bg41/2ffffffffbffffffffdg11/7efffffeeg27/7fe7ffffdffffff",
  "fffdg17/dfdfffffcg15/dfd7g118/a6ffffffff9g24/b7eg26/aeafffdfffff3ff7ff7bfffffb3fffff66",
  "g124/2fffff9g11/1g11/66ffffcg11/9g17/dffffff3fffffeg10/c6g14/7f7g16/eeg10/ef6ffffeeg22",
  "/7ffffff7ffffe6ff7g13/eg16/bg19/3fffffffffbf3g14/df9bg16/d7ffbbfffffffbfffbf7g14/7fbff",
  "fffefff3f5g11/0affffffff3f7bffffceg28/dfff7fcg17/6eg14/7f7fff7f5g11/eefffffffffeefffff",
  "d7g20/7eg12/d7ff7efeg10/46g15/ag17/ef2g11/6fffffag41/bg152/dff3g53/bfffffbfffbf3g14/6f",
  "faffffffff3g11/dff3g14/1g23/bg11/2bf2ff7bfefffffbfffff7g11/affffbfffffbg24/afffffag10/",
  "bg22/bg12/beg38/7f77g11/7g14/dfdg11/7fffdfdfff7fd7g38/dfbfffffffff5g43/bfffdfffff3g13/",
  "3fffff7g131/dg11/dg11/7fff7fdg21/7f7g31/"]

/-- Packed bitset 29 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask29 : Nat := sunMask% [
  "fffffffffeeffffeeg15/7g17/7feg34/bfffffafffffbg238/7g17/7g20/bg26/7g14/bfffffeffffeg36",
  "/3fffffffffbg37/7g71/7g47/efffff6g21/bffff3g14/bg11/7g34/dg24/6g14/dg17/dg12/bfbfffffb",
  "g26/dg36/efffffeg66/dffffeeg17/cg153/bbg41/eg31/7ffffffff3g23/bg50/bffffffffdg18/eeg21",
  "9/bg24/bfeg51/bg150/dg12/7ffffdg36/3g16/d7g14/7g30/ef6ffffeeg29/7g22/eg16/bg19/3ffffff",
  "fffbf3g34/d7fffbfffffffbfffbf7g22/efff3g14/bffffffff3ffbffffceg34/eg17/eeg14/7g37/d7g5",
  "2/c6g15/bg19/3g17/ag41/bg155/3g53/bg11/7g17/eg23/3g53/6fffffeg11/7g11/bg35/bfffffbg33/",
  "bg160/5g217/dg15/7fdg55/"]

/-- Packed bitset 30 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask30 : Nat := sunMask% [
  "fffffffffeefffff6g15/efeg17/eg34/beffffafffffb7fffff6g239/7g30/bg41/bfffffeffff6g46/bg",
  "54/7g29/7g24/7g28/7g16/efffffff7g26/bg14/eg11/7g27/eg23/bfeg38/dg12/bfbfffffbg76/7g83/",
  "5g153/bbg73/7ffffffffbg23/bg59/dg12/effffffeg209/e6ffffffffbg24/bfeg27/eeg22/b7fffff7g",
  "125/7g17/dg12/7g41/7g16/dg35/eg10/efeffffeeg34/eg17/eg48/3g17/bg29/bfffff7g22/eg27/bff",
  "bffffcg35/eg17/6g36/efffffffffeffffffdg22/eg17/efeg10/eeg35/eg17/ag41/bg152/dg68/7g17/",
  "eg20/dg53/eff6fffffeg11/7g11/bg35/bfffffbg33/bg96/7g63/dg67/7fffff7g143/dg73/"]

/-- Packed bitset 31 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask31 : Nat := sunMask% [
  "fffffffffeefffff6fffffbg11/bg52/baffffafffffbbfffff6g239/7g83/eg46/bg84/7g24/7g28/7g16",
  "/efffffffeg22/bfffbg54/eg46/dg17/dg12/bfefffffeg47/eg15/eg12/7g41/bg10/eg11/e9g11/bfff",
  "ff5g125/afffff3g11/bfffffffffbbg42/bg17/eg12/7ffffffffbg23/bg59/dg19/eg71/eg147/bg24/b",
  "feg27/eg17/bg138/2fffffbg11/9g12/6ffffcg36/7g16/e6g45/efeffffeg53/eg46/bf7g39/bg11/bf7",
  "g16/bfffffefffbg23/bfffffffcg53/6eg52/dg35/dg17/eeg53/eg290/bg68/6g17/7g16/bfffffbg41/",
  "bg22/bg12/bg137/bfffffffffdg67/bfffff7g143/dg17/dg23/7g31/"]

/-- Packed bitset 32 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask32 : Nat := sunMask% [
  "ffffffffeeefffff6fffffbfffffffffeeag52/baffffaffffff3g245/7fffffffffeg73/6g46/bf7g52/7",
  "g29/7g24/7g28/7g16/eg30/bfffbg13/bg39/aeg24/bg21/dfffffdfdfffffffffceeg10/afbfffffbg10",
  "/dg59/7g47/bg23/bg17/7g117/efffffffafffff3g10/eafffffffffbg74/7ffffffffdg23/bg59/dg12/",
  "effffffeg71/eg18/7g118/a6ffffffff9g24/bfeg26/aeeg12/7g10/3fffff66g124/2fffff9g11/bg12/",
  "effffeg36/3g16/c6g33/eeg10/efeffffeg35/eg17/eg48/7g14/dffbg62/bg23/bg98/eg71/eg35/eg17",
  "/ag278/effeg20/dg56/6g17/7g11/affffbfffffbg24/afffffag10/bg105/dfdg11/7g11/dg39/dfbfff",
  "ffffffdg67/3fffff7g131/dg53/7g31/"]

/-- Packed bitset 33 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask33 : Nat := sunMask% [
  "ffefeffffe7fffef6fffffbfffffffffeabg17/efffff7g17/ag11/2ffffaffffff7g237/afffff9fdbfff",
  "fffffefbg18/affffffff8fcbffffffffafaaffffffffbfbfffbffbffffbfffffcg12/bg33/bf7g29/7g22",
  "/7g29/77fffffffffeg11/ef7g10/57g16/7g33/abfag10/bfffbfd3fffffffffebeg11/7ffff92fffffff",
  "f9ffbffffffffaeb2g22/9ffffff6ffffdbg14/dfdfffffffffdbg11/bfbfffffbg10/dg46/bcfffff3fff",
  "ff7fffff5g29/9g11/8g35/dfffff0g117/beffffafafffffbg10/abfffffffffbbg10/ef6g29/bfffbaff",
  "ffffbfffbf7g12/7ffffffffdfb7g29/7fffff7g16/b7g10/9g15/df9fffefeefffef6ffcfeg15/efdg21/",
  "dff6ffdg25/cg11/dfffdfd7g110/bbfbffff37ffffffff9g24/bfbg26/bfbfffffffffbff7g10/3fffff3",
  "7g112/eag10/afffff9bg10/9eg11/effffefffffeg18/bg10/defffffag10/cfffffeeffffffffdfffffd",
  "g12/eg18/efffdff7ffdg25/67g16/efffbfdbffbfbbffbg32/7ffffbfffffffffdf9bg20/bf7fffbffbff",
  "ff3fffffffffafffffbfbfffafafffbg12/ebfffffffffbfffffffeg35/eg17/eg112/bfag17/3ffffffff",
  "fafefffffffffef2fffffafffff6g33/bfbg128/beffffbg17/cag10/bag10/cg53/effefffffeg20/dg20",
  "/eg20/eff7g11/6fffffeg11/7ffffeafffffaffffbg30/affffaaffffeeg46/bg21/dg24/eg12/6fffdfd",
  "g10/e7g11/5g11/dg15/bf7fffffffffdg65/bfdfffbfffffff5fff9f7g131/dg11/dg41/77g28/df"]

/-- Packed bitset 34 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask34 : Nat := sunMask% [
  "fffffffffeffffef6g15/eg19/eg35/effffaffffff7g245/dg39/cfcg41/dg46/bg54/7g29/7g24/7g10/",
  "57g16/7g51/bg14/eg11/7fffff3g20/beg52/dfdfffffffffdg12/bfbfffffbg10/dg65/5g29/dg11/dg4",
  "1/dg118/effffefeg27/bbg46/bbg25/7ffffffffdg38/7g28/dg15/dfdg10/effffcfeg45/dg25/cg15/d",
  "fdg120/7ffffffff9g24/bfbg26/bg14/7g10/7fffff77g130/dg11/dg53/dg17/dg53/eg35/e7g16/eg48",
  "/7g14/dfdbg26/bffbg26/efeg27/bfffffffeg35/eg17/eg144/efffffffffef2fffffafffff7g33/bfbg",
  "152/cg23/cg62/eg20/dg41/eg14/6fffffeg11/7g11/ag35/affffeaffffeg107/7g17/7g11/dg39/dg79",
  "/7fffdf7g131/dg53/7g31/"]

/-- Packed bitset 35 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask35 : Nat := sunMask% [
  "g477/bg31/7g22/7g29/77g21/ef7g10/77g16/7g93/dg37/dg11/dg15/dfdfffffffffdg12/bfbg16/dg4",
  "7/dg17/5g29/dg11/dg159/bfffffag29/bg11/ef6g33/bg11/bf7g21/dg32/7fffff7g17/7g10/dg15/df",
  "dfffefeffffef7g44/dff7g28/cg11/dfffdfdg112/bfffffff7ffffffffdg68/7g10/7fffff7g131/dbg6",
  "4/dffffffbg26/dfffffdg38/7ffdg25/67g16/efffbg11/bg32/7g14/dffbg26/bffbg14/afffffbfffff",
  "afeg27/bfffffffeg35/eg130/bfeg39/ef3fffffeg41/bg128/beffffbg17/cg23/cg53/effefffffeg20",
  "/dg20/eg20/eff7g11/7fffffeg16/eefffffag40/eaffffeg107/7g29/5g27/bg77/bfdfffbfffffff5ff",
  "fdf7g131/dg53/77g28/df"]

/-- Packed bitset 36 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask36 : Nat := sunMask% [
  "g477/bf7g29/7g22/7g29/7g24/7g11/7g16/7g47/bfffbfdg11/bg40/eg24/dg27/dfdfffffffffdg12/b",
  "fbfffffbg10/dg53/bfffff7g47/ag41/6g123/efag16/ebfffffffffbg47/bg13/7g12/7ffffffffdg67/",
  "9g15/df9g57/dff7g28/dg11/dfffdfd7g118/b7ffffffff9g26/bg41/7g10/7fffff37g124/afffffdg11",
  "/bg17/eg24/bg10/defffffeg10/eg34/eg18/eg35/67g16/eg48/7g14/dffbg20/bf7fffbffbg32/bg23/",
  "bg218/3fffffafffff7g35/bg152/dg23/dg62/eg20/dg44/7g17/eg11/7g11/affffbg30/bffffeafffff",
  "eg46/bg63/dfdg11/7g11/5g11/dg27/dg65/bg13/5g137/dg53/77g28/df"]

/-- Packed bitset 37 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask37 : Nat := sunMask% [
  "g443/bg33/bg54/7g40/eg11/ef7g10/77g16/7g33/ag13/bfffbg12/eg18/bfffffffffbg37/dg11/dg15",
  "/dfdfffffffffdbg11/bfbfffffbg10/dg53/3g41/bg11/bg159/bfffffafag27/bg11/ef7g29/bfffbg11",
  "/bf7g21/dff7g64/9g15/df9g12/7g44/dff7g28/dg11/dfffdff7g110/bffbffffbfffffffff9g26/bg41",
  "/7g10/7fffff37g113/ag16/dbg11/eg16/eg35/defffffeg10/efffffeg83/67g16/efffbffbffffffffb",
  "g32/7g14/dffbg26/bffbg14/afffffbfbfffafafffbg23/bfffffffeg35/eg132/eg41/3fffffeg41/bg1",
  "28/bfffffbg17/dbg22/dg53/effefffffeg20/dg41/eff7g17/eg16/eefffffaffffbg35/aafffffeg46/",
  "bg21/dg24/eg16/dfdg23/5g27/bg11/dg65/bg13/5fff9g133/dg53/77g28/df"]

/-- Packed bitset 38 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask38 : Nat := sunMask% [
  "4cc3f457dff5c4cff4cccff800c2f00ac2ff4dd6f4ffd3f129d2f47ff7f710c2f091dff508c3f201cfff51",
  "f3f782e2ff6fe6fe09c2f819d31113d311ffcf1544cf0100d211g12/00ca0939d3195cef473fe22311ff11",
  "g12/00e20ff3e2f500d28901c20f08db4003d200a2ff26fcdfcf80d200ffffff4dd6c400d2083bf3535dd6",
  "4510d21031d71140d303ffffff00f30f82f3f400d32801f208fffffffa8a88f88f8cfc9f89f88af8fa8a98",
  "fcceccfaaaaaf89aaffcceccf88a98f9df9bf88baaf89afff99b9ffaaafcf88f88f98a9aff9bf1fa8a4084",
  "8f44048ff0008a445b9b514ccfc422ab66289a40dcce5c948a4011df5144cff6008aff009a56a2aaff22aa",
  "6ag12/22aa23aaafff66ef67a2ab232aaa336feee72faa233bbb337fff77b2aa2333ffb322af2bffffff22",
  "ae27ffffff37bf3bfbaaaf6ee7f646ce54d5df7d76ef7644c6544fc6544cc6d5d4c6567dd7555cc65454c6",
  "54f5df5544f756ffffff44cf56c6e6f444ce5cg13/3935fffffff57df5d11f3199b9b9d7ff7f71593f17dd",
  "7555fd755f5ff55ffffff11f333119fffffffff93b3f51593fbfffffff993191b931599dfdd159f1111931",
  "13bb3335fd7d5ffffffbb9b99ffffff9f9b99f1f7f51193931193ff11d3f793b3f5ffffff51b3f999b3199",
  "7b31180af04cfef4480a3009fbb9bfee7e688fbc8afb300dce754b2a32291ff3180a3028aabff80a30782a",
  "3f482a308cdf74cffffff12af02928f0414cf00518ff0fa8f90ffffff108f42b9bf005ccf44108f2033ff3",
  "354cf46d98fff508f06b2aff6148f08118f48ffffff139b9f919f95159ff5119b95ff9b975ddfd519fb953",
  "99b957ffff713fb9715dfb51fbbf71f9bff11fb9fd7fffd13db9d919f9d08838f028282808f840f8ff0c4c",
  "6c40a829f4cc7c4g12/7ee6f6108aa019f7b1ffffff1492ff08828fa2a2f4008a8c218288g108/0883f002",
  "8220f0ff2c048f2440c2200a9338ccceec00a228fab232ffffff12826013df330093f2888afff08226cfe6",
  "f440822f11f339g108/88fb8a9bfb9bf8ff8e9fff9b88fa8a8afe9accfefef8fa8aa8faaadcfece99fbfb9",
  "9ffbba8fbca88feff8cfa9e9ffafe89fa8a89facf19d3f1ffffff8fcffc8ccf8880c2040af2504dc6c4g12",
  "/5cc6c450c20115d71100c30f50f2ff0fc306a2e2f622f2fa0fe208888708828600908f44a6af22888604f",
  "fffffecc6c4c4c644ffffffdcc644d08e02ffffff919f1fa2f6ff80c64ef2a6fc80c708838608feafa2f3a",
  "7a2f2afa6f6afa2f2a6aafbafbefee7e6f2afa2feffe6feeeefffb7f3fffffff2ffa2f2a6ffffaeeefffff",
  "ffabfaaf7e6feg108/0893800a8280ffffff2d8f910882882aa2b24ec6c40882822a92845cf6c4199399ff",
  "f7b3ffffff2882ff0882a68aa2f5988a8c2bafaa2aa322028200808f0f048f000082402ea23f6ee6f626af",
  "2f39d3515cc64410b20411d71100ff060092ff00820e86a2f4ffffff45c64cffffff028248828f8c159f1d",
  "4ff64c1e83184cc6cc80820c2af22a5cc64c108f0f11d71d0cf3faf28affffffff86a2ff22a22affffffff",
  "c744f7ce44ffcfccf7cf44f7c6c4ffc6d5ffc6c4f7c645fff6f6fffffff7df44f7d775f7c747f7d6ffffc6",
  "46f7eff6f7d6cfffcedc0f8b080f8a488f9f0fffffff0f8a084fce5ccfdecc0f8a08ffbaaa5fce5cffffff",
  "3fff3bffffff0f8aff8f8f9eg12/1fdb19ffffffdfdbddd5df5d55fff957f3195f93195dd7fdf7bb3bffff",
  "fffff77ff7931955f71b55f31bddd7fff7b33fdfbfff559359df931fc883508383f2ffffff848f4f808340",
  "ffffffcdcfd4f08341e8934fffe767b2a36291d7738083f28283fff2c34682a3f4848348818348ffffff1f",
  "c20191df1526ef6380ca05aaf2334ec6c50fc2013dd7115cc645ffffff11d711ffffff00c2ff00f20783e6",
  "f500c31df9c209599311539311d19f15559f115593f1db9bffddd7d5d99f997993315dd7d751935f77f733",
  "73b333f19fffd9931fffffff519f19799359"]

/-- Packed bitset 39 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask39 : Nat := sunMask% [
  "8c3f057d7f5c4cff48ccff800c2f00ac2ff4cc6f4ffd3f128d2f07ff7f710c2f011d7f100c3f200cfff11f",
  "3f782e2ff6fe6fe01c2f819d31113d311ffcf0504cf0100c201g12/00c20139d3115ccf453fe22311d711g",
  "12/00c20ff2e2f500c20901c20f08d30002d200a2ff26fcdf8f00d200ffffff4cd6c400d20039d3115cd64",
  "410d20011d71100d302ffffff00f20f82f2f400d20801f208fffffffa8a88f88f8cfc8f88f88af8fa8a98f",
  "cceccfaaaaaf89a8ffcceccf88a88f9df99f88b8af88afff99b9ffaaafcf88f88f98a88ff9bf1f28a40808",
  "f44048ff0008a401b9b514ccfc422aa62289a405cce44108a4011df5144cff6008aff008a46a2aaff22aa6",
  "ag12/22aa23aaafff66ef6722aa232aaa336eeee72faa233bbb337fff7732aa2333ff3322af23ffffff22a",
  "a27ffffff33bf3bfbaaab6ee7f646c654d5df5566ef7644c6544ec6544cc6d444c6547dd7555cc65454c65",
  "4f5df5544f756ffffff44cf56c6e6f444c65cg13/3931fffffff55df5511f3119b9b997ff7f71193f17dd7",
  "555dd755f5df55ffffff11f313119fffffffff93b3f51193f9fffffff99311139311999f9d159f11119311",
  "3bb3335dd7d5ffffffb99b99ffffff9f9b99f1d7f11193131193ff1193f793b3f5ffffff1193f999b31193",
  "b31180af04cfef4480a3009bbb99eee7e688fb88afb300dce744b2a32291f71180a30288abff80a30682a3",
  "f480a308c5e74cffffff128f00908f04148f00108ff0fa8f10ffffff108f00389f005ccf44108f0033ff33",
  "54cf46988fff108f06b2aff6108f08118f08ffffff139b9f919f95159ff5119b95fb9b955ddfd511fb9539",
  "9b957ffff711fb9511df951f9bf71f9bff11fb97d7fff5119b9d119b9d08838f028280808f840f8ff044c6",
  "c40a829f4cc6c4g12/7ee6e610828011f791ffffff0082ff00828f82a2f4008288018288g108/0883f0028",
  "220f0ff24048f200082200a8230ccceec008220fab222ffffff10822011df310083f2888afff08226cfe6f",
  "400822f11f339g108/88fb8a9bfb9bf8ff8e9dff9b88fa8a8afa9accfefef8fa8aa8fa8adcfece99fbfb99",
  "ff9b88fb8a88faff88fa8e8ffafe88fa8a89fa8f19d3f1ffffff8fcffc8ccf8800c2000af2104cc6c4g12/",
  "5cc64410c20011d71100c30f00f2ff0fc206a2e2f622e2fa0fc208888700828600808f04a6af22808600ff",
  "ffffccc6c4c4c644ffffffdcc644908600ffffff919f1fa2f6ff808606f2a6f4808608818608faa7a2f2a6",
  "a2f2afa6f6afa2f2a6a2faaebafee6e6f2afa2fef6e6fee6efffb7f3fffffff2ffa2f2a6ffffaeaeffffff",
  "faafaaf7e6feg108/0883800a8280ffffff0c8f800882802aa2b24cc6c40882802892805cf6c4199391fbf",
  "7b3ffffff0882ff0882868aa2f4888a882bafaa2aa322028200808f0f048f000082002aa23f6ee6f622af2",
  "f3993115cc64410820011d71100ff020082ff00820682a2f4ffffff45c64cffffff028208808f0c159f194",
  "ff64c0a82184cc6cc0082082ab22a5cc64c108f0f11d71900f3faf082ffffffff82a2ff22a22affffffffc",
  "744f7c644ffcfccf7cf44f7c644ffc654ffc6c4f7c644fff6f4fffffff7cf44f7d755f7c746f7c6fff7c64",
  "6f7eff6f7c64fffcecc0f8b080f8a088f8f0fffffff0f8a084fce5ccfcecc0f8a08ffba2a5fce4cffffff3",
  "fff3bffffff0f8aff8f8f8eg12/1f9b19ffffffdf9b99d5df5d55fff955f3195f93195dd7fd77b33bfffff",
  "f7ff77ff5931955d71955f31b55d7ff77b33fd7bffd5593195f931f8883408283f0ffffff848f4f808340f",
  "fffffccc7c4f08340a8934ffee766b2a36291d7518083f28083fff0834682a3f4808348818348ffffff0fc",
  "20191df1526ef2300c2012ae2334cc6c50fc20139d3115cc645ffffff11d711ffffff00c2ff00f20782e2f",
  "500c209f1c209599311539311d19f15559f115193f1db9bff5dd7d5d99f997993115dd75551931f73f7337",
  "3b333f19fff51931fffffff519f19519319"]

/-- Packed bitset 40 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask40 : Nat := sunMask% [
  "ffcbff7fdfffe4effffccfffffffffabffffeddeg11/aff7g18/8cbff21ffff73fbffbeeaff6ffeffadfff",
  "ff9fbbfffff17ffff1fecff57g18/8aff5bf9ff1bg30/aaff3ffffbfff9fb9f89ff9ffdffff6ffe56e7ff7",
  "ffdg16/effefff7ff7f7fff777dfe5755fe77fffffff7ff7fffffff67ff7g13/effeg10/ea9afe8fffffff",
  "9bg13/ecefefaaffffafabffffffffaaa9afffffffa8bbafafafffbfbbffeeefffabf9ffbfe9bffffffffe",
  "affc4cf5ff68ff2ffffff5b9f5f5ddfd7a2af7e2cfad6dffede948b5g13/40fag14/22ba7g15/ef77fffff",
  "f67ef77fffffffeeff77ffff7effff77fff777fff77f6eeffffffff66ef7g19/77g22/d5dfff76efffffff",
  "ff4fffd64cfedfd4cfd67dfff75cfef655dfd7ffffff44ffd6ffffff66efffffffff44ffdg25/77df5ffff",
  "fff9bdfff7fffff9fdfff7fffff5fff5ff5ff5fffffff11fb3f11g16/15fbfffffffffd9f3f7fff3fdddfd",
  "fffdf13ffffff7fbf735fdff7g10/9bffffffdf9f9bffffff7fdf93ddffff7ffff7ffbfffffffffddfffbf",
  "fbf3fffffffb6ag15/bfbffbfffff7ffffffaffbf2ffffffb2ab32ffffffa2ab32eeffffafbb37bbbbffe6",
  "ff7g13/7fef76ffef7f7ffff6ffffffffeff6ffffffffef76ffff767fff767fef76ffffff7ffff6ffffff7",
  "fff76ffefff7fff7g13/bfdbffd59f9fb59g15/dddfd7d9ffdfb9fbf7fffff7b3fbb7ffffff9fbbf79ffbf",
  "fb3fbffffffff93ffff999f9ffa8bbf2fcaf38f8fdg13/0e8fdf6feff7g12/7ffef7128ab7g12/96faffae",
  "aaffffffff03ba9faf9fdg110/8cbff3ffa36ffffff74cf36ffffff0aff7adg12/afa32g18/00dbf2f8fff",
  "ff2ff36ffffff40fa3fbbfbbbg109/cfbffbffb9bfeffffbfff9bffffff8afffaccfefef8fffaaffbbadcf",
  "efeddg10/a9fbdaa8feffaeffbebffeff99fa9f99fbdfffdfffffffffcfdfffeedfdeffffff6eff5f6ffed",
  "6g12/5efef657de7fffffffcfdfdf56feff6fff76eefeff66ffffcffedff9bf3fbfdf9bb7bf7g20/ddfdfd",
  "ddf57g13/1df13ffffff9f9f1fb3ffffb3ff7fffbfff91ff1ffb9f9bfebfbfffefb2ffafbffeffbaffffff",
  "fbbffefeeff6f2bffffefff6fffeg21/2feffffaefffffffffbbfbffffeg111/89bff2fcaf3ffffff2d8ff",
  "3ffffffaaaffaeecef6bc8ff22afafe7cfef6399bg14/2bg10/aafeffb9bbffabbffbg114/2fcafaafafff",
  "3d9fffffffff3e8ffa6cfffea88ffe2afafa7ffeff38afffffffff6cfbfafffaffffffffaeaaff6efeg16/",
  "ef7effffdg15/cfd7ffcfdff7cf57fffffefffffff7df57ffffffffcf57f7g12/efffffffdfffffdfffcff",
  "fefcbdedfdf9g13/cfcfdecfdfdefffffffffbbadg33/bg16/bbbffffffffdfdfd5dfdf75g10/7fbf7b5df",
  "ffff7fffbg10/7fff9f9bffffffd7ff1bddfffff7bf3fffffff57bfdfff9f9ffaaf7fbfcff2ffffffbccf5",
  "g13/dddfdffccf57fcff5fffff77bbaff2ffffffdb9fffbbfffffaef77feefffbebfff999fdbg109/dff7f",
  "7fff57fffffffdffdfffffffdfffffdfffdfddffdf7dff775dffffd5ff5g14/dffffffff7fffffff55ff7f",
  "fdffdf"]

/-- Packed bitset 41 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask41 : Nat := sunMask% [
  "ffdfff7fffffeeeffffeg10/abffffeffeg14/7g18/bdfff2bfffffbg10/effefffffffffdfffffffff7ff",
  "ffffecg22/cafffffbfffbg30/eefffffffbfff9fbffcdfffffdffffffffd7f7ff7ffdg28/7fff7fffff57",
  "57ff77fffffff7ff7g40/edefeag22/ecefefefffffag11/aaadafffffffa8bfafefbfffffffffefefffbb",
  "fdffbfefbg12/d5fffff79ff3ffffffdfff7fdddffff3bf7fffffffdffffff79b7g13/dg47/67ff77g18/e",
  "ffff7g10/77f6fefffffffff7ff7g43/dfffff7fefffffffff4ffff7cffedfdfffd67fffff5ffff65fdfff",
  "ffffffcfffd6g18/cfffdg25/77ff7fffffffbbg16/7fffff5fff5g13/bffb7f11g16/9dg11/d9fff7ffff",
  "fddffdfffdf5bg12/dfdg13/dbffffffffdfdbffffffffdfdbdg23/ddffffffbg10/eag15/bg17/eg11/be",
  "abf2ffffffaaab7afffffffffbfffffbffeeg16/7fffffffefff7g27/7fffff7f7fff7f7fef7g57/bfffbf",
  "bg15/dddfdfd9ffdffbg10/bbfbffffffffdfffff9ffbfffbfbffffffff9bffff999ffffe9bffaffef38fa",
  "fdg19/efeg20/7929af7g12/96fbg14/8bbadfaf9g112/8cfffbffef6fffffffccfffffffff0affffdg12/",
  "aff7bg18/80dff6fffffffafffeffffffc8fag117/dfbg19/bg13/dfffffdfffbfffffbfdg17/dfbfbfdg1",
  "7/dfffffdfbffffdfffffffffcfffffeedffeffffff6eff7feffefeg12/5efff6f7de7fffffffcfdfff56f",
  "fffeffffeffffffeeffffcffeffffbg44/7g17/3g41/bg11/3ffeffffefffbg13/eeffff6fffffeg36/eeg",
  "129/c9bffeffef7ffffff2d8ff7ffffffaefffffedeffbc9ff62effff7cfff63fbbg26/eefeffbdbbg122/",
  "2ffeffafbfff3d9fffffffff3fffffecffffaabg27/ecfffffffbffffffffeefbffeefeg46/cg23/dg11/c",
  "g35/cffffffffedg17/dfffffdffffeg63/bfbg10/dfd5ffdf75g16/ddg20/7g13/d7ff5fddg16/dfffdff",
  "fffffffaffffffffaffffffffcf7g17/dfffdg13/77ffeff6ffffffff9g23/bfffff9g112/dg17/dffdg13",
  "/dfffdfffffff7fff7f5dffffd7ff5g31/ddg10/"]

/-- Packed bitset 42 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask42 : Nat := sunMask% [
  "g13/dg17/bfffffdg35/9fffff9fffffbg23/9ffbfffffbfffff9fffffdg20/afffbfbffbbg43/bff9ffbf",
  "fbg17/7g35/7fffff57f7g11/7ff7g41/befeffffffff9g20/efffffeffbg11/9g11/bg11/bffeffffffff",
  "9fffffbg24/3fffffffbffdffdffdffbff7ffdffdfffffdff7ff5g53/7g20/eg15/7ffff7fffff77f7g11/",
  "7ff7g65/dfffffdfffffdg17/dg11/dg23/dg29/7ffffffffbg41/1ff3ff1g29/dffffffff7ffdffdfffff",
  "5g29/dg26/dg41/eg47/2fff6fffffff7fffbg13/bfffffeg20/7fffff7g29/7fffff7fffff7fffff7g56/",
  "dffdg20/dffdff9ffdffdg11/bffbg20/bg11/bfffffbffbg17/dg42/7f6fff7g13/7g17/bff9g125/bg41",
  "/bbg23/bg22/bg116/cfffffffffbg25/efffefcfffbfffffbfefffeg79/effdffffffeg13/efff6f7ff7g",
  "11/dg77/77g13/3ff33g13/3fffffbg11/bffbffbffbbffffbg17/bg14/efffffefffffeg50/bg116/cg21",
  "/7fffffffefffffefffefcfff7fefffffefffeg31/efffffdg129/bg25/cfffff8fffffafffbg19/dg17/e",
  "fffffeg20/7fffffdg23/dff7ff57g13/7ff57g10/57f7g62/dfffffdeg10/bg35/bg17/bbg13/dffdg20/",
  "dg20/7ffffffbg10/1bfdg20/dfffffbffeg35/dffdffcfff7ffff5fffff77fffffag25/efffffefffffff",
  "ffbg109/dffffffff7g11/dg17/dg11/7ffffffff7ff5g43/"]

/-- Packed bitset 43 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask43 : Nat := sunMask% [
  "ffdg17/dg72/ag67/bg39/bg24/7fffff7g41/5g17/7g45/8fffffffdbg38/afdaffffffffafbag10/bg11",
  "/dfffff9g15/dfffffbff3ffffffffdg11/bg17/9bg36/7g17/7g36/7g10/77g16/7g66/eg23/effdg14/e",
  "g22/dg27/df5fffffffffdg25/dfffffdg11/bg33/bfffffff3g11/5g29/dg11/9g11/bg84/2ffffffffaf",
  "baffffffffaf3ag10/7fffbg47/eg13/7g11/7fffeg25/7g39/9g32/7fffff7g17/7g26/9f9fffdffffffe",
  "ffffcg44/7ffcg37/dfffdfdg111/dbffffff3fffffffffdg31/b3g23/3g10/77g10/7g118/bg18/9bg23/",
  "bffffbbg23/bg10/bg33/dfffffdg38/6ffdg25/76g20/bg11/bg32/7g14/dffbg38/dfffffbfffffffbff",
  "fafbfffffbfffffffffbg186/bg19/3g11/eg11/3fffffeg171/effffbfffff9g11/8g11/bg73/7g21/dg2",
  "0/eg20/ef77g22/dfffffdg12/effffbg18/eg16/bag52/bg59/7g17/7g11/7g21/affffffffag46/77g29",
  "/7g14/bg133/dg41/dg35/7fffffdf"]

/-- Packed bitset 44 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask44 : Nat := sunMask% [
  "ffcg17/dg90/bffffffbfffffbfffffdg24/bffffbbg39/bffffffdfffffbg17/7g41/5g17/7g11/7g29/b",
  "bff8fffffffdbg20/bg19/dag22/bfffefffffbfdfffffbfffffffffefffffcf7fff9ff3ffffffffdg11/b",
  "g14/efffbg34/bg17/ef7g21/eg14/7g10/77g16/7g65/dg65/dg27/df7fffffffffdg25/dg17/3g153/ag",
  "38/7g11/eg10/b2g10/bg27/eg14/7g22/77g10/7efffffeg11/6g10/77ffeg29/bfbg46/bbg39/9fbfff9",
  "fffffeg23/afdg24/7fffbbg21/bg13/dfffdg113/dbffffffbg41/bbg23/bg141/bg31/eg11/bfffffbg3",
  "9/eg16/dg17/dg38/6g28/77g20/bffffffffbg35/7g17/bg38/dffbg10/bfffefffffffbg204/bfffffff",
  "fdff3g23/3g176/efffffafffff9g11/9g11/bg47/eeg22/ef7g21/dg41/ef77g14/eg31/bg15/efdeg16/",
  "bg35/bg17/bbg58/7g51/afffffeg37/77g10/77g29/7ffefffffbfffffbffbg130/dg41/dg43/"]

/-- Packed bitset 45 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask45 : Nat := sunMask% [
  "fecffff7fffffddff7ffdffbg13/dd7fdfffffffff3f5fff7f7f2f7f2ffdff7f9fbfbf7fffff9f3f7f7f3g",
  "15/9fbbg11/9dffff99g19/cff99fbfbbbfeffdg11/bbg13/dffdffffbfffaff9ff9fbbffddg13/76g21/e",
  "fef5fffcfff777fff755f5f6ffffd755ffdfdffffffff7f75ffffffffddffffffffdfffffffefffeff8ffc",
  "ffff9ffffffffa8fd8fffefdfaafbff8dabffffffffafefaffdfbg14/9fb9ffaaafff89f9ff9fabbff9g17",
  "/9ff1fffffffb9ffffddff5faaf7ffcde7ffffefcf6ff70ffff73fffffff7fbfff19f77fffffffabeg15/e",
  "ef7ffeeg17/efffffeef7ffef77ffff77ffff77ffff77fffff7g44/ef7fffff7fffff7g11/dfffcedfffcf",
  "5fffd7fffff67ffff75fffdf5fffffdg11/5g11/dg14/7ff7fffffffffdf5ffffffffb9ffffff7ffffffff",
  "fddf5g20/bffbff7g11/bbfffff9g11/dfffffff7ffddfddffdf55g26/dfddg15/7f5g14/d7fff7f7fffff",
  "ffffdfffdfffffff7fffffcaffefffff5g17/7fcfffcfffff5fefffff2fffefffffdfdfffbffffffffbfbf",
  "f2affffabfbg14/eef7ffeff54ffdf55ffffffffcfdcfffffffcff76fdff5ffeff54ffff74fffff7ffffdf",
  "ffffffffdf57feeffffddfdg20/d9f9dg14/9g10/9ff9dfddfddfffffffbff9fffdfbg10/bfff9fbffffff",
  "fffbdf9ff99fbffffffff6effffe8f95ffdg11/afdfffe7f7g13/ef6f7f6fef7g13/7f3ffff9bdff7f7fff",
  "a9e9fffeg114/bg31/bfffffdfffffffffbbbg11/dffffbbfffffbfffbg18/bg116/eg33/afefefef8fffa",
  "fffffbfefefefbfffbfffffbfffbg11/bfffffbfffffffff9fbfff9dg17/dff9fffffffaffd8fdf7f4g13/",
  "ef7d4f0ff7fffd71ff9df9ffff7fffff737g14/efb9ff8fbfffff7g11/77g13/cc7d5fccf5g14/0ff12g13",
  "/7f7fff1d7dff2e6fffaff9ffb8eb9ffffbfffffffffefffffffbffffffffbeffffee7g15/efefffff7g33",
  "/bffbffffeg111/8bg17/9ff1fffffffaaffafecef4f88ff2faf6f5fefefefdf7g27/ea6fff89ffffbeffb",
  "g13/ddf5fffff1fffffffffbffffff7fff7bffffdd75dfff75ff1f7fdfffffff9fffff7f7fff1931ff7f3g",
  "24/7fff8fbdff9f3fffffffff9ff9fcf7fdf08f3dfaf67bfffffff0ff3fffff7dfdfbfbf7g11/6eg22/7ef",
  "7fffefdg15/cfffffcfdff7cf5ffffefffffffff7ff7fffdf7fffdfdff7g11/7efffffdfffffceg16/bg17",
  "/efdcffffdcffafffffffbffffffcg10/3bg14/bf9g17/bdg13/ddf5dfffffdffffffff9fdffdd7fdg15/7",
  "7ffff7f9g10/9bfff7g18/dfff9fbffeg35/dffd4fcfff1fcff5fffff77ffff7affff73fdg14/d7fefffff",
  "cffdffffff9g109/ddffff7ff7fffffffffdf55ffffffffdfffffd7d5fddfddfff777fff7dff5ff5ffff77",
  "7g32/dffd"]

/-- Packed bitset 46 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask46 : Nat := sunMask% [
  "g13/dfffffffffbg13/dg15/dfffff7g11/7f9fffbfffffffbfff7g19/9ffbg11/bfffffb9g19/efff9fff",
  "fbbfeg14/bbg25/affbg48/eg10/7fffff7g12/dg16/7ffffffffdfffffffffdfffffffefffeg10/bg18/d",
  "feffbfffffbg35/bffefffffdffbfffffbg24/9fffffffbfffffdfffffaff7g12/cf6ff7ffffff3fffffff",
  "7fffff3ff77g25/eff7g36/7ffff7fffff77ffff77fffff7g52/7g29/7g17/7g23/7g26/7g65/bffbff7g3",
  "8/7ffdfffffffffdg29/dg53/dfffffff7fffffcfffffffffdg29/dfffffff2fffefffffdfdfffbg19/eg2",
  "0/7fffff7ffffffdg11/dg11/7ffff7fffff75ffff74fffff7g16/77g61/9ffbffffffdfffffffbffbffff",
  "fbg14/bg17/bffbffffffff7fffffeg45/7g19/7g17/bffbg167/bbg11/dffffbbfffffbg22/bg116/eg35",
  "/efffefcfffbfffffbfffffeg43/bfffffbg29/afffffffffcg13/efff4f2ff7fffffbffbffbg11/37g16/",
  "b9g37/eg23/2ffb2g13/7fffff3g11/affbffbffbbffffbg17/bg14/eg62/bg116/cg21/dfffffffefffff",
  "efffcfcfff7fffffdfefffeg31/efffffdg23/dffffffffbg30/dfffffffbfffdfffffffbg11/bg57/dfcf",
  "ffdf0fffdfffffbfffffff2fffffffffdfdg17/eg23/7ff7g32/7ff7g14/7g17/7g63/dfffffcg10/bg35/",
  "bg17/bdg13/dff7ffffffdg13/dfffdg16/7ffffffbg10/bbg31/eg39/cfcfff1ffff7fffff77ffff7afff",
  "ff3g17/7fefffffcfffffffff9g109/dfffff7ff7g30/dg10/7ffffffff7ff7g43/"]

/-- Packed bitset 47 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask47 : Nat := sunMask% [
  "fefffff7fffffdfff7g35/5g19/bfffbfffffffbfff7g19/dg14/bg30/dffffbffeg14/bbg25/affbg48/e",
  "g19/dffffffff7dg16/7ffffffffdfffffffffdfffffffefffefffffeg13/eg65/dg41/bfffffdffffffff",
  "7fffff7ffffffcffff7ffffff3g13/3ff77g28/7g35/77ffff77g10/7ffffff7g46/7fffff7g29/7g17/7f",
  "ffff7g44/7ff7g41/7g23/bg41/7g42/dg67/cg39/5fffffffeg62/77g17/dg11/7ffff7g35/77g34/bg26",
  "/dfffffffffdg16/bg14/bg14/bg14/7fffffeg83/ag159/dg10/bg17/bbfffffbg22/bg152/efffefdg15",
  "/eg43/bfffffdg29/afffdg19/efffefcff7ffffffff9g32/b9g85/3g11/bfffffffffdg37/eg62/bg116/",
  "dg39/efdfffffffff7fefffffdg35/cg23/dg59/bg11/bg57/dfcfffdf5g17/efffffffffdfdg41/7ff7g3",
  "2/7ff7g23/7g72/dfffffcg10/bffffffcg10/bg17/bg18/dg13/dff7g24/dg34/bbg31/eg39/cfdfff5ff",
  "ff7g11/7fffff73fdg23/cg179/dg46/"]

/-- Packed bitset 48 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask48 : Nat := sunMask% [
  "g13/dg39/5fffff7g19/7fffffffff7g19/9fbbg11/bfffffbbg19/eff99ffffbbfeg37/bfffaffdffbffb",
  "ffdg37/efff7g14/5ff5g23/7ff7ffffffffdg24/8fffffffbffffffffecfdefffffffeafbg14/efffeg22",
  "/bffeaffffe9fdfffffbbg20/9ff1ffffffffdffffddff5faaffffffefffffffcf6fff4g13/7fbg15/abeg",
  "21/eeg17/efffffeef7fffff7fffff7ffff77fffff7g76/dfffeedfffcfdg53/dg27/df5fffffffffdg43/",
  "bff7g18/dg130/caffffffff5g29/dfffffff6fffeg11/bg10/bffffffffeg26/7g15/dfdg11/7fffffdff",
  "fff7g29/7fffffffffdfdg21/bfbg26/dffbffffffdg10/dg16/bg16/dfffffbfbg33/afdg24/7f6fff7g1",
  "3/7fbffffbg10/afedg118/bg47/bbbg23/bg139/eg33/efffefef8fffbfffffbg39/bfffffffffbfbfffb",
  "dg17/dg10/afffcg19/efff4f3g26/37g16/b9ffbg34/ccffdfecg16/0fff2g13/7fffff3ffffffeffffaf",
  "ffffbdef9g14/efffffffbfffffffffeffffeeg66/eg111/ag18/dff3fffffffbfffffeeef6f8cff3fffff",
  "ffeg41/9dffffbg20/7fffff3fffffffffbg10/7bg13/7ffbg11/bg11/bbfbffffbg28/afffff9g11/9ffd",
  "fcfffdf08ffdfffefbfffffff0g29/eeg47/cfffffcfdfffcg47/efffffdg23/bg17/efdcffffdcffbffff",
  "fffbg33/bfbg17/bg14/dfffffffffdffffffffbfdffffffdg16/7ffffff9g10/bbg26/9fbg38/dffddfcf",
  "ff5g10/77g29/7fefffffcffdffffffdg130/55g16/dffdffddg13/5ffdg42/d"]

/-- Packed bitset 49 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask49 : Nat := sunMask% [
  "g13/dfff7g35/5fffffff7g11/dfffbfffffffdfff7g19/dffbg11/bg30/dffffbffeg29/dg11/eg11/dg4",
  "1/5g17/5ffffffff7g17/7g36/eg13/eg20/bg32/dffbffefffffdfffffdffbbg37/dg21/cf6fffffffff7",
  "g13/5fff7g31/eg33/7fffff7g17/7g220/bg152/cg29/dfffdfffffdfffffff6fffffffffdg19/eg29/ef",
  "f76g17/dfffffffdff77fffffffeg15/7g16/77g34/bg26/dfffdfffffdg31/dg119/eg159/dg10/bg24/b",
  "g175/efffeg17/eg79/efffdg19/efffef6g26/37g16/b9g85/7g21/9g37/eg17/eg203/dfff7fffff7feg",
  "35/efffffcg23/dff7g26/7fffffffffdfffffff5g23/5g57/dfcfffdf5g17/4g29/eg86/7g72/dfffffcg",
  "10/bffffffcg28/bg18/dg13/dff7g24/dg103/dfffcfdfff5g25/dg17/efffffcfffffffffdg216/"]

/-- Packed bitset 50 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask50 : Nat := sunMask% [
  "g111/bdfffffbbffffbfffffdg22/aebffff9bffffefffffag28/affffffdfffff8fffffcffffe3fffff6g",
  "35/dfffff5g17/2g11/0g11/7g123/aefaff8f6g15/dg11/bbefffffefffcf7eff8beaffffffffeff6ffff",
  "ffff9g13/6g15/ef7fffeg17/eeg11/ef7g10/77g16/7g33/eg29/deg28/dg37/dg27/df5fffffffffdbg1",
  "1/bg10/dfdfffffdg165/ag31/ebfffffaffef76ffafaaffffffffef32g10/3fffeffeffffefffffeeffff",
  "ffffafbfffffbfffffbfffffffffbg11/bf6fffffafffef6fffeg25/3fffag11/bf7fffffffffbfbfffffb",
  "fffdff7g21/bfffffff7fffff7g17/7g10/bg15/df9fffdfcfffeefeg20/eeg25/6ffffeeg20/dfcg11/cf",
  "ffdffeg110/9bffffbfbbffffffff9ff7g22/7bffffb3g23/7ffffffffdf77g10/7fffff3g112/bfeg16/9",
  "bfffffffffefefffffffffaefffffaaffffeg29/defffafeffffefffffefffdg11/dfffffdg35/dfe7ffdf",
  "eg23/67g16/6fffbfffffbffbffbg32/7g14/dffbg20/dfffffbg11/9fffffafffffafbfffafafffbfbfff",
  "ffffffag19/eg35/eg130/bfeg17/3fffffffffafefffffffffaf3fffffeg170/aeffffafffff9g11/8bg1",
  "0/bag10/cg35/eeg16/efeeffef7effffeg15/dg20/eg20/ef67g14/effeffffcfffffdeffffeefffffaff",
  "ffbg18/efffffffffbefffffaafffffeg28/bg17/bg47/7g11/7fffdfdg23/7g23/deg53/7g28/d6fffffe",
  "ffff5fffff7eg130/9g10/bg25/7fffbdg11/77g22/7fffff5f"]

/-- Packed bitset 51 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask51 : Nat := sunMask% [
  "g226/7fffff7g41/5g17/7g216/7g22/7g17/7g21/eeg13/7g10/77g16/7g64/eg28/dg37/dg27/dfdffff",
  "fffffdbg22/dfdfffffdg315/ef7g33/eg13/7g21/dg32/7fffff7g17/7g10/bg15/df9fffdffffffeg49/",
  "7g28/dg11/dfffdg113/dbffffffbbffffffffdff7g64/77g10/7fffff3g114/eg16/9bg11/eg17/ag34/d",
  "efffffeg26/dfffffdg38/7ffdg25/77g16/7fffbfffffbffbffbg32/7g14/dffbg26/bg11/dfffffaffff",
  "fbfbfffafbfffffbg196/bfeg17/3g23/3fffffeg170/beffffbg17/cbg58/eg26/eg20/dg20/eg20/eff7",
  "g14/effeg17/efffffaffffbg18/eg16/bag52/bg59/7fffdfdg23/7g24/eg82/d7fffffeffff5fffff7eg",
  "130/dg83/5f"]

/-- Packed bitset 52 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask52 : Nat := sunMask% [
  "g111/bg12/bg30/bffff9bg39/affffffdfffffbg17/7g41/5g17/7g11/7g141/cg17/dg11/bg14/efffbf",
  "eg56/eg17/eeg13/7g10/77g16/7g64/eg66/dg27/df5fffffffffdg25/dfffffdg209/7g17/33g10/7g65",
  "/7g11/7g29/7g17/7g17/bg71/bg15/dfbfffdg29/eeg25/6fffffeg20/dfdg11/dfffdg114/bg48/b3g23",
  "/7g10/77g16/3g112/bg29/efeg16/bbg39/efeg14/dg17/dg38/7g28/77g16/7fffbg44/7g17/bg20/dff",
  "fffbg11/9fffffag11/afbfffffbfffffffffag206/3g23/3g182/afffffdg11/8bg10/bg47/eeg46/dg41",
  "/ef77g14/effeg28/bg18/eg16/bbg34/bg17/bg59/7fffffdg102/7g28/d7g10/dg137/dg41/dg41/7f"]

/-- Packed bitset 53 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask53 : Nat := sunMask% [
  "g220/cg11/eg59/eg150/affffeg28/bffffffeffffffeg17/eg22/7g17/7fffeg17/eeg11/ef7g10/77g1",
  "6/7g33/eg30/eg66/dg27/dfdfffffffffdbg11/bg18/dg267/afffffffbg27/bg11/ef7g29/bfffbg11/b",
  "f7g11/bg77/bg15/df9fffffefffeffeg20/eg26/6g26/dfcg11/dfffdg113/dg17/dff7g62/dff7g10/7f",
  "ffff7g114/eg16/dbg11/eg16/aag34/defffffeg10/eg57/dff7g28/67g16/6fffbfffffbffbg35/7g14/",
  "dffbg26/bg17/afffffbfbfffafafffbg31/eg35/eg132/eg17/7g21/ef7fffffeg170/bfffffbg17/cg59",
  "/eg23/effeg20/dg20/eg20/eff7g14/effeg16/eefffffaffffbg18/eg16/aafffffeg46/bg59/7fffdfd",
  "g23/7g24/eg53/7g29/6g10/5ffffffeg141/bg25/7g16/77g28/5f"]

/-- Packed bitset 54 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask54 : Nat := sunMask% [
  "g220/eg47/dg23/ag11/9g173/efffffefffff7efffbg36/7g21/eg17/eeg13/7g10/77g16/7g63/deg28/",
  "dg37/dg27/dg11/dg25/dfffffdg275/bg29/efffffafffff7fffeg25/bfffbg11/bf7g17/bg28/bg42/bg",
  "15/df9fffdfeg27/eg26/6g26/dfcg11/dfffdg131/dff7g62/df77g10/7fffff7g144/efffffffffbefff",
  "ffabg34/dffffffeg14/dg56/7g28/67g16/6fffbg44/7g14/dg23/dfffffbg17/ag11/afbfffbg11/eg19",
  "/eg35/eg150/7g23/7g182/afffffdg11/cg59/eg47/dg41/eff7g14/effeg10/deg35/eg23/eg106/7fff",
  "dfdg23/7g78/7g40/5ffffffeg172/dg11/77g22/7fffff5f"]

/-- Packed bitset 55 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask55 : Nat := sunMask% [
  "g111/bbbg10/bdg27/b89fffb9dffffeg29/9ffffafdfffecffffeaffffbg12/3g34/bdfffff5ffffbffff",
  "ff7fffff6g11/1ffffbffffffeffffb2g141/dg11/afeffffaeffffffcfffbe8ffff7g15/9g11/aeeg21/a",
  "g17/aabfffffffffbba3ffffb7ffff77g11/7ffff7g21/bg41/cedfffffffffcfdg21/dfdg29/dg39/dfdg",
  "23/dfffffdg11/7g15/bbffff9g131/eff6g28/c9fffffdffffdfffffeefffff5ffffeg11/9fffeffdffag",
  "25/3g15/9f9g11/4fffff8fffff6g11/7fffff6fffffffff9f3fffbg11/cg17/bfbg15/9bg11/bbfffffdd",
  "g10/dfffdg19/bffffffdffffffff9fbfff9fag27/bedg24/6fffbaafffff7g14/9f9ffffefdfffecfffdf",
  "fcg111/bfdg10/7g15/dfbdg15/bbg17/77fffff7ffffffffdf77g16/3g114/bg27/ebefffffffffbaffff",
  "fafffffcg17/eg11/bg10/efffffaefffdffdg29/eg23/4g29/7ffeg14/8ffaff9g11/4g26/cff7g11/cff",
  "fffeg20/dfffffbefdffefffff8ef8ffag11/ag17/ag19/efffffeg17/eg21/bfeffffeg154/cff7g44/ef",
  "ffffceffffeg17/df7g16/bbfffffffffbfbfffffddffff5dfffbfdg20/9f1fffbbfdffffffffdf7g15/ag",
  "17/9g11/8bfffffag40/eg47/ceg10/cffffffeg16/df7fffef67g14/efffffdefffffefeffffedfffffff",
  "fbf3g15/efdcffffffffaf0fffffbfffff5cg10/7g15/bf9g17/3dg16/7dg16/dg11/7g11/7fffffddg89/",
  "5g10/e7ffffeffffff7g16/dg11/cffffffcg140/dg11/dfddg16/dfffff77ffff77g26/df7d"]

/-- Packed bitset 56 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask56 : Nat := sunMask% [
  "g111/bbg11/bg29/bbffff9g35/9ffffafffffedffffebg59/dg29/5g159/dg11/bg14/efffbg34/beg22/",
  "eg17/eeg13/7g93/eg66/dg39/dg25/dfffffdg28/bffffdg131/eg43/dg29/9fffefffffbg41/dg13/7ff",
  "fffdg35/7g15/dg17/bfbg15/bbg12/bg41/bg17/bfff9fbg27/beg25/efffbbg23/dg10/edg118/bg48/b",
  "g196/efeg74/dg32/eg23/eg29/7g20/bg44/7g38/dfffffbg11/9ffbffeg11/eg17/eg72/eg157/7g50/d",
  "g25/7g16/bg10/bg18/bg22/bfbfffbbg28/ag29/bg47/eg47/cg41/eg17/efffffdg25/3g15/effeg16/b",
  "g35/9g17/bg47/7g108/7g40/dg11/dg179/dg43/"]

/-- Packed bitset 57 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask57 : Nat := sunMask% [
  "g111/bbg11/bdg29/dfffbbg40/afffffefffffefffffbg47/bg18/7g17/3g16/bbg141/dg11/effffffef",
  "ffffffcg10/7g15/9g35/eg17/eeg13/7fffff7g17/7g69/eg10/cg23/dg71/dg59/bfffff9g131/eg32/d",
  "fffffdg17/dg16/bfffefffffbg25/7g15/dg13/7g39/df7g15/cg17/bfbg15/9bg19/dg14/dg19/bg51/b",
  "eg25/eg39/eg167/bbg196/efeg69/bffffdg32/eg23/cg29/7ffeg17/bg41/cg41/dfffffbg11/9fffffe",
  "g11/eg17/eg72/eg154/cg53/dfffffeg17/df7g36/dg32/9f3g33/ag29/cffffffeg40/eg47/ceg10/cff",
  "ffffeg16/df7g21/efffffdefffffeg16/bf3g15/effcffffffffefffffffbffffffcg26/bfbg17/bg17/7",
  "dg28/7g108/5g276/"]

/-- Packed bitset 58 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask58 : Nat := sunMask% [
  "g111/bbbg39/babffff9fffffeg34/affffffcffffeag53/dg23/eg11/dg17/eg155/efffffeffffffefff",
  "bfag34/eg21/eg17/eag11/bb3fffff7ffff77g16/7g63/deg66/dg39/dg25/dfffffdg28/bg169/bg10/d",
  "g29/9g35/bg15/bg13/efffff8fffff6g27/9f3g15/cg19/bg15/bbg11/bbg41/bg17/bfff9fag27/beg25",
  "/6fffbbag20/9f9g11/cfffdg114/bg48/bg33/dg19/bg114/bg29/efffffffffbafffffafffffcg51/dg3",
  "2/eg23/7g29/7g20/bffbg41/7g38/dg17/9fffffag11/ag17/ag19/efffffeg17/eg291/bg41/bg35/ag2",
  "9/bg95/dg41/eff7g65/eg23/eg106/7fffffdg90/7g10/e7g28/dg11/cg179/dg11/77g28/7f"]

/-- Packed bitset 59 in the quad geo3r08neg z certificate. -/
noncomputable def certificateQuadGeo3R08NegZMask59 : Nat := sunMask% [
  "g111/bbg41/efffff9fffffeg29/9ffffafffffeeffffeaffffbg54/dffffbg12/eg11/5g11/effffb6g16",
  "1/effffffefffbg58/bg17/beg13/7fffff7g44/bg42/eg106/dg25/dfffffdg28/bffffbg175/dg29/bg3",
  "5/3g15/9g13/6fffff8fffffeg27/9fbg15/dg19/bg15/bbg54/bg51/beg25/efffbg29/eg174/bg53/bg1",
  "42/efeg10/efffffafffffcg29/bg17/efffdg32/eg23/eg29/7g77/eg26/dg17/9g55/efffffeg17/eg23",
  "/effffeg234/7g69/bfbg17/7g15/bg125/deg64/defffffeffffffeg11/3g18/eg16/bffffffeg26/bf9g",
  "35/7g29/7g17/dg90/7g10/eg29/dg11/eg223/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R08NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R08NegZMask1
private noncomputable def m2 : Nat := (sunMask% ["g3240/"])
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R08NegZMask2
private noncomputable def m5 : Nat := (sunMask% ["g3240/"])
private noncomputable def m6 : Nat := (sunMask% ["g3240/"])
private noncomputable def m7 : Nat := certificateQuadGeo3R08NegZMask3
private noncomputable def m8 : Nat := certificateQuadGeo3R08NegZMask4
private noncomputable def m9 : Nat := certificateQuadGeo3R08NegZMask5
private noncomputable def m10 : Nat := (sunMask% ["g3240/"])
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := certificateQuadGeo3R08NegZMask6
private noncomputable def m13 : Nat := certificateQuadGeo3R08NegZMask7
private noncomputable def m14 : Nat := certificateQuadGeo3R08NegZMask8
private noncomputable def m14c0 : Nat := certificateQuadGeo3R08NegZMask9
private noncomputable def m15 : Nat := (sunMask% ["g3240/"])
private noncomputable def m16 : Nat := (sunMask% ["g3240/"])
private noncomputable def m17 : Nat := certificateQuadGeo3R08NegZMask10
private noncomputable def m18 : Nat := (sunMask% ["g3240/"])
private noncomputable def m19 : Nat := (sunMask% ["g3240/"])
private noncomputable def m20 : Nat := certificateQuadGeo3R08NegZMask11
private noncomputable def m21 : Nat := certificateQuadGeo3R08NegZMask12
private noncomputable def m22 : Nat := certificateQuadGeo3R08NegZMask13
private noncomputable def m23 : Nat := (sunMask% ["g3240/"])
private noncomputable def m24 : Nat := (sunMask% ["g3240/"])
private noncomputable def m25 : Nat := certificateQuadGeo3R08NegZMask14
private noncomputable def m26 : Nat := certificateQuadGeo3R08NegZMask15
private noncomputable def m27 : Nat := certificateQuadGeo3R08NegZMask16
private noncomputable def m27c0 : Nat := certificateQuadGeo3R08NegZMask17
private noncomputable def m28 : Nat := certificateQuadGeo3R08NegZMask18
private noncomputable def m29 : Nat := certificateQuadGeo3R08NegZMask19
private noncomputable def m30 : Nat := certificateQuadGeo3R08NegZMask20
private noncomputable def m31 : Nat := certificateQuadGeo3R08NegZMask21
private noncomputable def m32 : Nat := certificateQuadGeo3R08NegZMask22
private noncomputable def m33 : Nat := certificateQuadGeo3R08NegZMask23
private noncomputable def m34 : Nat := certificateQuadGeo3R08NegZMask24
private noncomputable def m35 : Nat := certificateQuadGeo3R08NegZMask25
private noncomputable def m36 : Nat := certificateQuadGeo3R08NegZMask26
private noncomputable def m37 : Nat := certificateQuadGeo3R08NegZMask27
private noncomputable def m38 : Nat := certificateQuadGeo3R08NegZMask28
private noncomputable def m39 : Nat := certificateQuadGeo3R08NegZMask29
private noncomputable def m40 : Nat := certificateQuadGeo3R08NegZMask30
private noncomputable def m41 : Nat := certificateQuadGeo3R08NegZMask31
private noncomputable def m42 : Nat := certificateQuadGeo3R08NegZMask32
private noncomputable def m43 : Nat := certificateQuadGeo3R08NegZMask33
private noncomputable def m44 : Nat := certificateQuadGeo3R08NegZMask34
private noncomputable def m45 : Nat := certificateQuadGeo3R08NegZMask35
private noncomputable def m46 : Nat := certificateQuadGeo3R08NegZMask36
private noncomputable def m47 : Nat := certificateQuadGeo3R08NegZMask37
private noncomputable def m48 : Nat := certificateQuadGeo3R08NegZMask38
private noncomputable def m48c0 : Nat := certificateQuadGeo3R08NegZMask39
private noncomputable def m49 : Nat := certificateQuadGeo3R08NegZMask40
private noncomputable def m50 : Nat := certificateQuadGeo3R08NegZMask41
private noncomputable def m51 : Nat := certificateQuadGeo3R08NegZMask42
private noncomputable def m52 : Nat := certificateQuadGeo3R08NegZMask43
private noncomputable def m53 : Nat := certificateQuadGeo3R08NegZMask44
private noncomputable def m54 : Nat := certificateQuadGeo3R08NegZMask45
private noncomputable def m55 : Nat := certificateQuadGeo3R08NegZMask46
private noncomputable def m56 : Nat := certificateQuadGeo3R08NegZMask47
private noncomputable def m57 : Nat := certificateQuadGeo3R08NegZMask48
private noncomputable def m58 : Nat := certificateQuadGeo3R08NegZMask49
private noncomputable def m59 : Nat := certificateQuadGeo3R08NegZMask50
private noncomputable def m60 : Nat := certificateQuadGeo3R08NegZMask51
private noncomputable def m61 : Nat := certificateQuadGeo3R08NegZMask52
private noncomputable def m62 : Nat := certificateQuadGeo3R08NegZMask53
private noncomputable def m63 : Nat := certificateQuadGeo3R08NegZMask54
private noncomputable def m64 : Nat := certificateQuadGeo3R08NegZMask55
private noncomputable def m65 : Nat := certificateQuadGeo3R08NegZMask56
private noncomputable def m66 : Nat := certificateQuadGeo3R08NegZMask57
private noncomputable def m67 : Nat := certificateQuadGeo3R08NegZMask58
private noncomputable def m68 : Nat := certificateQuadGeo3R08NegZMask59

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 69880, 84746, 58977, 173479, 123599, 32669, 82238, 109767, 45723, 226, 35912, 203208,
    28401, 25832, 104132, 207697, 368, 70207, 115913, 141187, 27444, 142197, 120428, 70329, 51921,
    92346, 70093, 32760, 118575, 70309, 145185, 724, 129584, 245796, 122009, 145208, 222324,
    100239, 175141, 145227, 171816, 109903, 171793, 166062, 145510, 157594, 100379, 70575, 204120,
    207124, 82974, 269124, 108596, 83023, 166090, 102407, 110165, 80293, 9279, 157562, 79335,
    93041, 9690, 244792, 70911, 27691, 116795, 52721, 128309, 52558, 79952, 92817, 47218, 155083,
    151183, 116338, 141237, 1474, 145454, 39788, 60402, 59910, 110042, 224201, 26394, 26409,
    27475, 84904, 39730, 29150, 154780, 79210, 74827, 110226, 122297, 104160, 163209, 60379,
    21146, 151320, 36654, 21234, 91310, 168350, 70956, 71193, 52365, 85328, 141226, 116361, 96068,
    84845, 38800, 29436, 154826, 156825, 137157, 206705, 108908, 96259, 157705, 138476, 71254,
    155111, 166150, 137187, 175205, 74910, 175253, 32942, 175411, 53206, 2043, 151945, 144634,
    158205, 22327, 204663, 95313, 119823, 26209, 123166, 38821, 219565, 156773, 75418, 100321,
    154745, 146252, 10764, 53116, 248695, 128274, 156970, 166562, 21969, 146403, 274237, 63454,
    175561, 124774, 144570, 136357, 96677, 147241, 174944, 145934, 94728, 175824, 37796, 2990,
    22114, 13696, 55645, 32587, 52876, 102706, 131368, 72430, 142869, 124199, 101700, 137127,
    218657, 280383, 60822, 154879, 194226, 192740, 3250, 204155, 138532, 151926, 53223, 60972,
    158175, 22317, 142886, 213108, 193458, 2139, 197005, 123949, 152010, 137304, 157905, 172227,
    191063, 48744, 71855, 76036, 47649, 94531, 145852, 163381, 130769, 29012, 301005, 204744,
    152100, 168468, 45848, 53615, 111249, 285914, 131471, 188434, 116176, 85945, 61587, 105079,
    232398, 123187, 234983, 169094, 216900, 143137, 13279, 39015, 204901, 152351, 117310, 13457,
    138752, 83779, 5028, 237684, 193506, 186077, 144544, 139001, 82033, 77315, 121776, 91693,
    128453, 175382, 128466, 213607, 82328, 248396, 175573, 172594, 175759, 292562, 152575, 112565,
    112597, 169475, 206674, 5070, 55513, 13624, 141695, 93812, 62904, 146598, 175766, 144714,
    217693, 11619, 4695, 63713, 124571, 11646, 52376, 46240, 124175, 84848, 173728, 96363, 119847,
    110562, 141365, 118322, 171981, 287096, 61357, 61964, 122392, 120060, 175424, 154924, 168303,
    152057, 116459, 36861, 110762, 157929, 223671, 206084, 96120, 180936, 75396, 36890, 60669,
    137322, 93134, 117084, 78039, 136119, 184600, 100874, 163641, 163670, 278046, 112319, 169082,
    87236, 55045, 249378, 172107, 37489, 143590, 237671, 22004, 205811, 229447, 129733, 175727,
    143077, 130014, 151693, 203646, 33003, 86071, 122187, 164006, 62772, 166135, 253401, 62887,
    64014, 72381, 112693, 55660, 102193, 131537, 130509, 232023, 169252, 175621, 47466, 168977,
    173978, 175321, 117055, 163622, 83643, 183726, 188491, 175740, 138786, 169462, 156480, 175590,
    197239, 163790, 175603, 83378, 5176, 41841, 303808, 193761, 174043, 41893, 164171, 300315,
    159115, 318794, 225336, 176028, 139387, 91832, 41971, 309309, 142395, 98050, 159203, 169772,
    159250, 98174, 176067, 125294, 293078, 65104, 176281, 147917, 176294, 47524, 109665, 108685,
    305237, 152888, 257588, 164303, 148039, 310194, 291714, 235224, 176333, 257210, 42324, 203709,
    176342, 102237, 14846, 176358, 148120, 280705, 166287, 164350, 176374, 186526, 65493, 225730,
    306827, 106279, 169898, 169934, 190737, 65706, 326014, 191826, 274057, 173619, 91918, 292641,
    246563]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [176467, 225819, 176501, 200703, 170044, 176517, 301999, 81420, 320306, 15251, 176576, 200768,
    176604, 176608, 311787, 173547, 323305, 191985, 305009, 176716, 141941, 186820, 286696, 42824,
    140048, 42883, 137606, 176720, 6766, 177075, 254749, 136681, 66838, 117573, 215293, 192270,
    177162, 177177, 177203, 167568, 220463, 148600, 177216, 160539, 28045, 148682, 15982, 148763,
    317619, 311835, 177263, 177269, 160585, 177280, 160612, 140457, 317943, 220663, 153292,
    113463, 67202, 177343, 88849, 242948, 295042, 315310, 122805, 302103, 316980, 76420, 321419,
    144154, 197326, 174385, 157193, 212011, 73964, 313739, 287991, 190923, 295757, 204013, 114649,
    264714, 291227, 17361, 136527, 265259, 285689, 277875, 264792, 114697, 327380, 89989, 149679,
    303259, 166389, 161793, 210236, 195864, 136635, 328119, 153608, 283355, 177829, 90118, 127154,
    174547, 264866, 177872, 142124, 57868, 177888, 215684, 329118, 57882, 319729, 114908, 144959,
    177948, 164979, 17707, 134733, 134745, 149909, 177958, 165002, 120161, 141084, 142499, 316707,
    17869, 257544, 127261, 119642, 177990, 127395, 103923, 178127, 101341, 178133, 162331, 241800,
    167848, 231137, 327476, 173359, 99323, 178147, 196029, 178163, 178181, 165288, 178201, 181422,
    58543, 259223, 79014, 324433, 101425, 211814, 310089, 214011, 167931, 227633, 45266, 293854,
    178416, 115469, 115490, 178438, 227745, 178467, 81811, 178495, 319027, 284205, 118022, 178496,
    127800, 178527, 234654, 178585, 178618, 19524, 178636, 178652, 270920, 174676, 156224, 162832,
    153871, 273387, 150532, 115573, 292542, 92242, 192532, 166450, 99992, 118504, 91035, 178752,
    50728, 178806, 58803, 298530, 326449, 19893, 228957, 154316, 178828, 178832, 156399, 171772,
    115733, 178901]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [8090]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 30 m2 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [8090]
private theorem eq3 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [25282, 31658, 25242, 20187, 20316, 115793, 168016, 204104, 25401, 198009, 141155, 74563, 31664,
    59001, 80366, 70540, 8268, 48492, 76700, 253, 27463, 141172, 39212, 184392, 82737, 236039,
    217032, 188994, 192631, 59533, 8378, 109880, 59276, 25917, 20827, 109855, 294978, 222365,
    198484, 70408, 36450, 224045, 59217, 33488, 79625, 70244, 173463, 109823, 115884, 8472,
    143472, 8823, 817, 138174, 82822, 20741, 157621, 76886, 239915, 8274, 107527, 118206, 21569,
    311442, 165495, 110377, 145462, 59604, 163219, 21489, 163184, 59987, 92494, 108561, 110284,
    70799, 21273, 3108, 82989, 110065, 47249, 20521, 9203, 1037, 59833, 36593, 116055, 59599,
    25884, 261498, 192721, 82927, 1398, 8931, 96033, 52618, 59734, 26088, 76761, 52831, 116122,
    82662, 146188, 182349, 146658, 21356, 38768, 121695, 109964, 33232, 21535, 52637, 1889,
    100616, 76970, 77131, 1621, 28611, 110265, 71234, 50161, 137173, 2144, 50967, 61947, 47748,
    265534, 237588, 245540, 219438, 155266, 191233, 243966, 120300, 116509, 116932, 230465, 10789,
    266708, 304487, 50248, 48164, 197118, 206670, 2879, 111134, 168422, 117439, 116707, 29973,
    110288, 120357, 154791, 118211, 101686, 48498, 110048, 52705, 52880, 85358, 52505, 204141,
    74739, 143775, 93544, 154837, 83150, 93028, 190615, 3217, 32003, 71809, 179229, 261582, 95226,
    120090, 147502, 137085, 144989, 261085, 3408, 61422, 157642, 116438, 11183, 122358, 110805,
    37258, 51202, 46068, 180428, 37311, 157868, 110975, 120099, 23244, 121488, 111305, 147524,
    180778, 93475, 72087, 30395, 63367, 62449, 51217, 141621, 107979, 13954, 138979, 117356,
    232525, 4373, 111164, 111185, 124805, 263812, 63508, 41783, 49064, 154169, 103501, 103042,
    55462, 77757, 30609, 5089, 147405, 62972, 54205, 232354, 29986, 112704, 122048, 60099, 9520,
    31715, 116078, 123106, 36484, 76858, 46008, 39918, 219325, 1949, 61207, 131268, 172146,
    138384, 157728, 180399, 165733, 156879, 291297, 85642, 131303, 60990, 129886, 36758, 158180,
    211223, 124594, 54410, 172280, 2296, 138352, 110739, 172011, 53579, 30135, 10609, 196360,
    214290, 123961, 212128, 102804, 146299, 141565, 175466, 222440, 3619, 3769, 54970, 158297,
    75518, 72757, 12190, 13249, 122112, 72790, 77559, 63256, 102990, 124486, 129399, 23583,
    117327, 97380, 72913, 63912, 138432, 61724, 165756, 117418, 22736, 156997, 252751, 155312,
    120582, 297724, 87040, 158719, 207469, 62836, 37072, 232295, 143511, 245051, 46479, 157023,
    145892, 61799, 11567, 121658, 4437, 26264, 29397, 22911, 96897, 152701, 120834, 116748, 73074,
    94749, 4684, 249304, 278232, 139368, 143248, 310039, 5461, 145102, 159558, 181189, 287627,
    237415, 301106, 125315, 182485, 159907, 289238, 153071, 5921, 287752, 256381, 117500, 274724,
    250538, 142491, 113305, 317199, 140277, 187096, 261113, 133805, 238484, 67280, 84471, 80121,
    142105, 149410, 273115, 130862, 114623, 245741, 195795, 17407, 264812, 34824, 114751, 114778,
    161847, 189645, 157334, 17732, 114940, 115022, 141107, 17827, 17885, 195908, 141149, 162246,
    212973, 259200, 271880, 106818, 181401, 207887, 180053, 118003, 307528, 275663, 221426, 69379,
    162704, 307670, 81792, 181498, 308460, 216830, 118917, 115550, 162751, 127914, 180187, 231865,
    121401, 69727, 91062, 315997, 203066, 115706, 239308, 211084, 58824, 150695, 167989]
private theorem eq4 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [8082]
private theorem eq5 : m4 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [8082]
private theorem eq6 : m4 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [8096, 49439, 39161, 74533, 8153, 8182, 69972, 35166, 184039, 138000, 109778, 142170, 8718,
    8921, 32330, 25814, 138134, 130473, 8499, 95473, 20418, 35615, 985, 79155, 197997, 519,
    110122, 118678, 70072, 59457, 82951, 27732, 80541, 137921, 21082, 141376, 100407, 9228, 70804,
    1318, 118246, 38880, 21414, 110105, 141302, 1918, 165843, 152209, 4303, 117384, 95406, 62988,
    37163, 93380, 224146, 142674, 59725, 145683, 107562, 28688, 9803, 79945, 198058, 256540,
    22469, 117063, 122598, 34247, 12405, 77659, 104846, 112422, 13669, 12870, 55738, 26290, 64500,
    194125, 30884, 193898, 160096, 66062, 324779, 267195, 24431, 302429, 153272, 160989, 243207,
    251249, 155909, 141124, 162735, 121369, 51393]
private theorem eq7 : m4 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [49439, 165421, 166047, 25529, 8182, 35166, 165455, 70072, 115859, 145177, 32741, 154534, 39442,
    59115, 109778, 8921, 59171, 130473, 95191, 20418, 248228, 985, 80541, 118678, 95473, 59457,
    25626, 204610, 27732, 184951, 8499, 173663, 269031, 224146, 1318, 1686, 21082, 79198, 100407,
    9542, 145523, 53132, 118246, 21414, 110873, 34247, 12405, 2852, 95406, 178988, 93380, 52397,
    142674, 165699, 70943, 82951, 59725, 154803, 145683, 107563, 154643, 154668, 9803, 216872,
    168387, 79945, 157683, 107627, 53409, 71303, 165843, 217508, 169547, 166549, 85922, 146944,
    54615, 239486, 158575, 158079, 54951, 55011, 182157, 124749, 62279, 147584, 97426, 104846,
    102159, 155302, 111852, 11509, 37699, 4453, 55739, 144351, 159311, 282807, 205312, 301703,
    193898, 304604, 160096, 66062, 324779, 153272, 287858, 67197, 160989, 251249, 230045, 155909,
    24735, 7880, 278775, 127422, 99269, 298459, 312066, 295508, 207791, 162735, 150179, 171656,
    171749]
private theorem eq8 : m4 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [228146, 35166, 25529, 166047, 35519, 141155, 184039, 74563, 59001, 48492, 20444, 32741, 145177,
    35224, 153980, 51717, 141172, 184392, 49940, 8472, 224045, 154534, 82737, 59115, 48321,
    115859, 39212, 115884, 228187, 52053, 95820, 142170, 109942, 39440, 70244, 118944, 222365,
    59878, 45985, 20907, 129608, 82674, 51991, 95164, 118206, 33488, 145495, 143472, 60294,
    151036, 50132, 21489, 311442, 95191, 231901, 35653, 145277, 163229, 21082, 109882, 59312,
    59217, 269031, 116319, 1419, 102603, 21273, 25884, 154668, 82822, 1398, 48498, 25692, 145548,
    145462, 154643, 216872, 178988, 245992, 116230, 52688, 110377, 203352, 96033, 144183, 1651,
    9203, 21356, 33232, 165495, 70799, 1448, 77131, 136072, 146809, 86869, 116509, 184167, 152382,
    59833, 151092, 93351, 100347, 107563, 166522, 1949, 179011, 129886, 36758, 95643, 39936,
    179081, 72670, 199226, 120300, 120099, 82011, 111305, 102804, 48164, 147142, 217719, 96625,
    50286, 2852, 40892, 4373, 111164, 112453, 120794, 154197, 207213, 112662, 63601, 30601, 62972,
    39527, 52397, 121695, 82927, 118211, 8931, 52880, 53132, 52618, 26088, 100616, 104211, 39618,
    154380, 83418, 163486, 83150, 137200, 165832, 154886, 146005, 54287, 156895, 157766, 155168,
    54344, 120082, 22356, 53442, 261085, 26552, 61422, 26206, 74780, 157642, 54492, 110900, 80599,
    199191, 72628, 122358, 27820, 169286, 37258, 166671, 154730, 155266, 157868, 169306, 116915,
    158297, 12114, 122112, 124749, 182078, 121763, 163957, 179141, 72909, 206670, 131953, 163973,
    253391, 102159, 155302, 165756, 72988, 263812, 163742, 12667, 49064, 37699, 232295, 154169,
    154761, 155337, 245051, 41042, 207736, 49105, 182349, 147405, 2948, 112704, 63039, 96244,
    100729, 109960, 31715, 116078, 71234, 155103, 60783, 137173, 185832, 144095, 173823, 157728,
    124003, 179229, 40052, 116839, 241776, 146830, 173923, 61337, 94522, 2231, 53493, 136316,
    116438, 174916, 26612, 110805, 51479, 190721, 228411, 146944, 212128, 141565, 158575, 54951,
    55011, 182157, 158310, 2648, 163913, 12190, 12219, 266708, 141605, 77304, 61633, 142920,
    242178, 119248, 26894, 141621, 36020, 117327, 72913, 138432, 184103, 152429, 103475, 72970,
    179162, 111749, 117418, 22736, 158719, 156515, 207469, 143507, 179174, 76058, 61799, 152617,
    37103, 97652, 4437, 77757, 87148, 62947, 132041, 3035, 169194, 94749, 138871, 13739, 83372,
    55739, 179471, 179489, 232898, 46553, 239598, 78418, 280667, 325591, 301106, 257905, 193384,
    276408, 290958, 182485, 148165, 155444, 269565, 303045, 159818, 159834, 207527, 174159,
    159903, 193898, 304604, 142419, 286299, 287218, 153057, 5917, 251965, 174223, 174234, 284600,
    203771, 164563, 303949, 164585, 113015, 194920, 164631, 324771, 160492, 287841, 113381,
    197291, 257235, 292945, 148725, 204260, 313297, 28120, 209806, 84471, 160899, 275208, 252982,
    265980, 287383, 179820, 157246, 187713, 243207, 114623, 230045, 201929, 195795, 24744, 264812,
    161751, 262627, 44594, 262645, 174521, 301415, 202084, 179893, 7880, 149866, 313117, 327129,
    328504, 141047, 8011, 17799, 121253, 297642, 58394, 285935, 180012, 34904, 322235, 271880,
    218054, 38505, 184312, 241179, 329256, 118003, 307528, 180079, 311307, 180086, 99665, 212942,
    221426, 313752, 180118, 180133, 150179, 180156, 244392, 92232, 19706, 74406, 234780, 123581,
    128096, 204094, 82722, 171717, 315997, 150691, 212374, 171776]
private theorem eq9 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 1, -4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [8082]
private theorem eq10 : m9 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [8082]
private theorem eq11 : m9 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [49439, 25282, 25242, 8166, 168016, 115795, 20316, 165421, 204104, 80366, 198009, 25401, 20187,
    76702, 27463, 192631, 213, 109778, 70540, 59443, 8823, 130473, 8268, 59276, 20827, 59171,
    36450, 21569, 79198, 8378, 109855, 80541, 31664, 20741, 173463, 248228, 70943, 59725, 92494,
    118678, 25626, 36593, 47249, 70661, 142674, 52855, 85358, 59604, 3108, 1686, 52831, 82989,
    116122, 9801, 26632, 110991, 2879, 29973, 236039, 224146, 145523, 1318, 204610, 27732, 52668,
    145683, 79945, 236562, 146188, 51202, 146963, 110975, 116932, 158079, 92618, 116662, 96607,
    197118, 158677, 168422, 103501, 117439, 116707, 54205, 110288, 59987, 77371, 30007, 92456,
    52713, 118227, 49977, 1889, 237037, 21414, 204141, 76970, 1621, 110065, 110105, 157683,
    167281, 172146, 138384, 180399, 165733, 32003, 107627, 2144, 180415, 124594, 216333, 144989,
    61947, 151267, 219438, 30135, 46068, 180428, 22439, 167195, 85922, 166187, 121488, 196360,
    214290, 13249, 95657, 63367, 51221, 23583, 111666, 138979, 111134, 191501, 111185, 145892,
    55462, 29397, 73069, 208631, 112063, 237415, 301703, 166960, 250146, 289238, 159994, 256381,
    274724, 113344, 261113, 156605, 67197, 245070, 273115, 155909, 267584, 17732, 17825, 165208,
    270696, 298459, 207887, 162704, 162735, 307670, 181498, 216830, 162751, 301536, 127914,
    121401, 203066]
private theorem eq12 : m9 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [51536, 35169, 94357, 8166, 25242, 115795, 36450, 59171, 102377, 31707, 94437, 59276, 20187,
    79198, 150916, 8823, 85399, 21569, 173701, 59725, 144384, 91170, 39375, 70943, 118261, 165465,
    31664, 8352, 9668, 145523, 142674, 60458, 248228, 110288, 39842, 92494, 27732, 145350, 146032,
    80030, 49444, 77371, 70685, 21690, 254049, 71273, 206049, 26596, 151267, 116932, 165861,
    92618, 158102, 103501, 248757, 117439, 4560, 81171, 56105, 188424, 224135, 151123, 116216,
    151050, 21652, 47337, 30007, 102661, 96198, 36484, 102736, 120642, 28744, 1913, 83435, 237570,
    46019, 107627, 173831, 212103, 265538, 236562, 95528, 26571, 145793, 174867, 189982, 129355,
    110819, 10599, 54559, 166187, 151584, 110975, 26718, 107817, 13613, 22066, 169136, 63994,
    91745, 208631, 5140, 248941, 159994, 30989, 56492, 179723, 149017, 261036, 94936, 201498,
    149715, 174531, 262669, 149923, 165209, 193169, 196242, 309260, 156250, 171738]
private theorem eq13 : m9 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [69884, 51536, 228146, 154534, 59001, 123599, 92357, 35519, 109767, 59027, 25802, 118524, 51717,
    115884, 104132, 153980, 368, 32741, 144384, 28839, 32877, 228187, 48321, 109880, 94437,
    231901, 91170, 102377, 59276, 277991, 222161, 93013, 59376, 59312, 145277, 142812, 213524,
    168672, 51991, 115985, 47267, 95164, 269031, 52053, 47742, 59878, 60275, 70620, 85399, 60294,
    154336, 26418, 145495, 168128, 168720, 21234, 116319, 121735, 9905, 21489, 79335, 48498,
    70911, 102661, 52604, 116338, 94593, 141237, 151187, 154803, 31940, 168757, 94374, 151050,
    93351, 9690, 30003, 203352, 52721, 21690, 123110, 283218, 166605, 240494, 166522, 230396,
    110090, 60246, 107474, 137053, 21099, 109960, 102722, 151075, 163309, 144420, 163229, 168810,
    151123, 96198, 53132, 204610, 116230, 166090, 1542, 1448, 47321, 96244, 247965, 39842, 156825,
    145556, 145693, 102736, 116216, 120642, 84845, 75281, 154886, 146005, 212103, 61269, 156895,
    146074, 53314, 122074, 136072, 54344, 54360, 110866, 147477, 110621, 146809, 196401, 2189,
    26552, 26571, 71125, 305201, 122408, 26206, 118273, 266609, 151510, 199179, 168991, 182270,
    169286, 37259, 157662, 37267, 198845, 41234, 154079, 152191, 82009, 163573, 22571, 163842,
    297710, 13145, 169590, 108941, 263484, 156803, 154761, 169462, 156480, 76058, 249860, 76340,
    142561, 207213, 49105, 2950, 5140, 28744, 154380, 258727, 155103, 169200, 146713, 154865,
    151248, 151157, 151413, 151883, 165832, 155164, 145760, 138532, 95292, 173831, 141365, 310452,
    135949, 2139, 129890, 116839, 168954, 94522, 169244, 169254, 110703, 175424, 53493, 110735,
    145793, 163383, 40199, 2462, 169546, 144192, 85898, 11203, 168464, 86254, 10599, 179081,
    72670, 54559, 180936, 157868, 166181, 77545, 169033, 34066, 151584, 169306, 61587, 146299,
    83553, 252263, 123183, 94581, 29686, 136789, 33821, 72020, 97083, 169312, 169568, 169338,
    118761, 53748, 11428, 36971, 63158, 158575, 54949, 30343, 278046, 163888, 93679, 172107,
    169414, 151693, 72988, 211943, 155312, 169114, 163742, 169452, 83855, 154169, 249899, 172126,
    91714, 248757, 169654, 169475, 76074, 147385, 246321, 252526, 111992, 97665, 152655, 87148,
    147409, 91745, 169194, 185207, 152730, 155383, 124571, 52412, 145964, 141324, 167161, 46012,
    1949, 94200, 101700, 1992, 151831, 145727, 124003, 60905, 124018, 80845, 168928, 154092,
    60972, 146768, 265538, 71273, 41220, 2231, 26596, 110900, 85907, 104591, 111249, 166682,
    169049, 54634, 214414, 169567, 85984, 142705, 208491, 71551, 30295, 169359, 117055, 117068,
    86040, 103206, 231298, 219378, 94253, 123187, 165861, 169392, 169082, 211377, 169094, 72087,
    249378, 182078, 154127, 112513, 112537, 222984, 93782, 154197, 253845, 55513, 239937, 123478,
    13643, 169136, 208622, 152639, 55574, 101055, 139059, 169181, 151343, 72416, 237570, 155109,
    80417, 173906, 77981, 86857, 169603, 122598, 136119, 239486, 55011, 124974, 156470, 152543,
    158139, 83322, 55528, 101018, 37796, 2990, 34424, 325155, 214591, 241037, 239529, 320066,
    141763, 175881, 320451, 284293, 152934, 309474, 148165, 314424, 329348, 169864, 169872,
    258836, 106279, 23963, 155475, 23992, 169913, 164376, 98667, 186555, 154217, 169964, 191848,
    237357, 222593, 159854, 194690, 316565, 301326, 193602, 170029, 268619, 139639, 159917,
    141907, 285399, 176531, 200732, 323757, 318176, 73425, 153071, 160044, 15251, 170131, 176604,
    302177, 186616, 153077, 5998, 203771, 170170, 203786, 266977, 320094, 198206, 317933, 170227,
    170243, 164533, 254613, 186670, 56233]
private theorem eq14c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -1, -2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [181243, 296180, 209356, 179591, 170294, 223758, 170314, 170329, 170341, 242715, 225979, 34631,
    56278, 231764, 56325, 170378, 170387, 192043, 264235, 174295, 170425, 277377, 262134, 113015,
    133311, 160425, 42907, 220321, 244957, 42940, 164631, 170451, 250491, 170476, 56492, 267189,
    170480, 153212, 246860, 155654, 311057, 148858, 170522, 170528, 297886, 170547, 189444,
    140444, 277793, 220663, 153288, 126228, 153304, 179723, 88842, 149029, 313297, 170601, 170616,
    319889, 165586, 329373, 28120, 293416, 170668, 325040, 88963, 84471, 113620, 160944, 113684,
    302448, 56953, 73748, 321373, 123281, 170796, 250960, 304750, 161136, 271369, 161157, 320590,
    170812, 166005, 170831, 329385, 170832, 170873, 195406, 170886, 164861, 113922, 294679,
    170943, 95018, 161258, 252028, 170966, 277038, 266163, 233829, 16708, 212213, 7185, 7203,
    278636, 299987, 16755, 89346, 95066, 161358, 89416, 228667, 323242, 295179, 89452, 57379,
    272040, 95100, 44027, 322553, 187502, 317835, 291766, 244264, 223879, 149601, 171000, 195841,
    301399, 134547, 256308, 149715, 211668, 189620, 195864, 149802, 283355, 262669, 130757,
    171091, 90166, 46769, 171114, 322934, 144959, 273186, 157334, 321659, 270485, 295083, 171162,
    280237, 8011, 271650, 117878, 121253, 171187, 171206, 234283, 171254, 171273, 297378, 103773,
    210393, 90429, 81710, 189649, 162067, 171369, 115154, 171382, 106747, 115204, 202423, 171404,
    171411, 221172, 171440, 251509, 127372, 183185, 171484, 171500, 318372, 310340, 175131,
    215982, 210817, 153786, 150294, 268448, 162800, 150383, 35053, 171619, 101557, 150438, 251795,
    321730, 193675, 75747, 285863, 58736, 293937, 171725, 156308, 171738, 295591, 171749, 156399,
    171768, 58863, 79133, 319711, 171776]
private theorem eq14c450 : m14c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -1, -2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -1, -2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [8090]
private theorem eq15 : m14 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, -1, -4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [8090]
private theorem eq16 : m14 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, -3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [84746, 8166, 107453, 184039, 173479, 166047, 27307, 84763, 32669, 8472, 35224, 207697, 224045,
    25832, 20444, 28401, 39212, 118944, 8352, 48492, 145177, 82238, 100213, 115859, 142197, 59115,
    203208, 141187, 184392, 171793, 31880, 245074, 8756, 157504, 163166, 49940, 95849, 166062,
    173690, 75132, 173701, 883, 171816, 100239, 145350, 261476, 83023, 150916, 82974, 216872,
    110000, 110255, 80293, 60458, 70329, 59217, 122009, 39618, 163209, 120418, 245796, 35653,
    109903, 102407, 145523, 31715, 46205, 256872, 60328, 168718, 157562, 71064, 151150, 116078,
    26088, 181675, 151036, 21356, 38776, 151092, 91310, 39788, 110389, 82255, 25757, 77131,
    245992, 163323, 1268, 70956, 1583, 21543, 1651, 76239, 254049, 155193, 219565, 146252, 112134,
    9517, 3091, 52688, 151183, 104211, 60402, 93028, 93586, 22317, 142886, 236125, 158195, 155168,
    33704, 135419, 131419, 152057, 230350, 100534, 253475, 219600, 111381, 141526, 71534, 116991,
    185153, 304472, 224568, 157956, 112453, 297725, 147241, 80030, 96712, 63601, 230962, 131537,
    60103, 224135, 77371, 104607, 100729, 145548, 21250, 151320, 27732, 48523, 52668, 107563,
    21082, 60678, 108908, 83418, 1913, 10072, 71254, 83150, 185832, 144095, 173823, 137200,
    100488, 173728, 147442, 4839, 32942, 175410, 37186, 193458, 55755, 50074, 137304, 53442,
    48744, 3446, 145852, 72628, 122358, 95313, 22439, 123166, 107642, 10764, 248695, 26718,
    102804, 116192, 163835, 172409, 163409, 22545, 62094, 91592, 23399, 111431, 172086, 232225,
    13781, 166756, 163670, 158297, 124749, 92618, 96677, 71572, 147305, 152617, 145920, 103511,
    13624, 4560, 146598, 81171, 4611, 54154, 217693, 55645, 94749, 63004, 218987, 97759, 83372,
    154780, 85328, 52397, 102603, 145462, 138381, 102706, 124175, 29160, 218657, 167281, 246208,
    85696, 124062, 156879, 276051, 110501, 85764, 40052, 191063, 27802, 207847, 116459, 54452,
    80599, 199191, 146865, 27820, 131430, 131471, 60644, 146944, 23277, 181899, 53690, 199780,
    122534, 95233, 118720, 84988, 78005, 29313, 122556, 83568, 172439, 165761, 251906, 12018,
    163444, 173999, 111017, 181003, 290725, 30306, 214228, 3609, 105079, 221629, 158310, 103251,
    188491, 107817, 12190, 117164, 143151, 172585, 147185, 82328, 156515, 143507, 292562, 155337,
    111935, 124557, 13579, 105427, 207736, 232535, 152671, 147405, 183790, 22114, 3035, 13739,
    56105, 123488, 37175, 139119, 261726, 272424, 141736, 32134, 256685, 199941, 290367, 327159,
    221817, 155452, 174108, 319634, 174121, 65629, 190737, 173619, 303071, 174159, 316587, 304604,
    159967, 297032, 5917, 174223, 289249, 81435, 174234, 157104, 249649, 218332, 174243, 117468,
    125603, 317918, 172940, 164523, 73527, 197582, 318465, 214044, 209381, 56342, 262058, 229778,
    310658, 229799, 164563, 194888, 236524, 82365, 278414, 160492, 177241, 155670, 174330, 160577,
    258212, 220622, 173067, 149017, 242948, 6971, 140536, 67276, 271598, 38120, 213202, 160892,
    73735, 164805, 161130, 140653, 270022, 113850, 173178, 174453, 174476, 67631, 164835, 135830,
    284476, 140661, 262579, 24744, 89947, 255410, 17466, 44594, 153548, 328117, 174521, 301415,
    121177, 174547, 7872, 319729, 174601, 141047, 136207, 277906, 294722, 58033, 301751, 227281,
    162053, 68721, 178037, 241507, 211691, 165209, 322235, 162347, 271880, 268988, 173359, 127565,
    58543, 253366, 178652, 150412, 46971, 153871, 19893, 45584]
private theorem eq17 : m14 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -1, -4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [8090]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, -1, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [8090]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, -3, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [20, 94357, 35169, 35166, 27250, 20187, 104154, 31707, 70093, 59171, 51921, 32760, 115795,
    145158, 143472, 39375, 70575, 118261, 45985, 145625, 27444, 92346, 8823, 48567, 21569, 9485,
    49444, 141172, 110288, 1419, 102362, 311442, 640, 9668, 52880, 145414, 141226, 118206, 116932,
    112662, 31664, 118211, 47337, 1474, 156453, 84848, 172171, 146032, 86869, 60669, 12114, 37489,
    263223, 263812, 12667, 207469, 147276, 4510, 146649, 63713, 9520, 82927, 29436, 60379, 47218,
    155087, 93041, 70685, 36654, 154826, 52876, 96068, 1488, 143612, 96259, 83435, 142869, 147430,
    46019, 166203, 53223, 158175, 157766, 213108, 23031, 157907, 261085, 174867, 47466, 129355,
    122371, 53615, 119823, 35322, 36890, 182157, 72249, 145866, 62772, 174944, 104895, 112597,
    152594, 155547, 65979, 173547, 323305, 303949, 67202, 142021, 94936, 195298, 201498, 157289,
    143442, 266057, 167848, 196242, 309260, 315997, 58803, 118104]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -1, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [217015, 47946, 27250, 35166, 92692, 20187, 35128, 47609, 47596, 51590, 28397, 20253, 115795,
    262, 51455, 85119, 35137, 27434, 51896, 93323, 39375, 32285, 28376, 32760, 28659, 31707,
    104154, 118261, 145158, 20370, 236919, 163257, 49444, 39295, 640, 185041, 145414, 48567,
    145625, 165806, 306322, 1605, 154613, 102362, 22945, 93360, 59694, 52848, 1190, 3119, 28871,
    36578, 85561, 36669, 22268, 260759, 116551, 41057, 70223, 47210, 1419, 52880, 21146, 107502,
    100616, 116363, 168365, 10952, 172186, 146032, 23031, 11067, 35322, 29710, 23383, 204769,
    138606, 172502, 12114, 41383, 111835, 263223, 245641, 146649, 9668, 9227, 118211, 155087,
    22156, 145613, 9963, 49977, 50926, 171941, 237037, 25865, 28610, 76849, 230701, 151061,
    141331, 96218, 151353, 49593, 1750, 172171, 157759, 116816, 277434, 2088, 54287, 180627,
    175268, 146060, 92570, 157907, 136091, 256535, 206625, 172010, 260660, 110805, 260779, 122371,
    151284, 217159, 112111, 172373, 100791, 55866, 172453, 97014, 100825, 142283, 103245, 41733,
    248750, 49025, 104895, 12697, 48711, 56048, 97782, 97841, 318451, 232996, 24053, 285376,
    56191, 310982, 194791, 283684, 66263, 139838, 136850, 172956, 303948, 248451, 160573, 93234,
    261410, 275108, 174447, 262404, 123327, 281050, 153486, 143442, 149689, 92196, 173328, 128077,
    51417, 25209]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -3, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [47946, 25266, 27250, 115795, 35128, 20181, 92692, 47596, 28397, 20253, 27307, 84763, 49444,
    32669, 51590, 51896, 28376, 8472, 264, 70073, 51455, 8352, 184392, 39212, 100213, 70223,
    150796, 52138, 85119, 85273, 20370, 120428, 32760, 50761, 28659, 236919, 95849, 70394, 150800,
    412, 104154, 145177, 35653, 261476, 9037, 157504, 39295, 203208, 75911, 48492, 39375, 150916,
    141285, 283446, 168718, 185041, 171843, 228270, 52145, 59082, 145350, 118261, 60458, 150975,
    93360, 116078, 1583, 25757, 80293, 163211, 75828, 9227, 145414, 51829, 138216, 46205, 52848,
    21543, 154613, 85561, 151061, 75901, 108889, 9517, 163323, 131127, 85583, 1605, 214146,
    256872, 224135, 1381, 151150, 145548, 21250, 990, 110389, 48523, 28871, 22189, 36578, 198798,
    10952, 249850, 147305, 60103, 178980, 154776, 245992, 1268, 1143, 100425, 171941, 76971,
    52668, 28610, 76849, 1651, 75981, 172143, 71728, 141331, 141302, 1750, 218736, 10864, 146032,
    191317, 61281, 33704, 155193, 50074, 93445, 171990, 63045, 27802, 146865, 151284, 22508,
    172367, 219600, 118720, 138606, 97014, 116551, 172502, 172086, 111835, 263223, 41057, 77371,
    110367, 123137, 9668, 157562, 145605, 92532, 54254, 1190, 27597, 27732, 198667, 25865, 60678,
    83396, 3129, 49593, 1913, 83150, 167281, 157719, 147442, 124062, 175410, 172186, 116816,
    156727, 2088, 175268, 236125, 52960, 23010, 23031, 135419, 131208, 137304, 208055, 138268,
    2341, 217249, 122358, 39936, 151567, 260779, 94645, 107634, 23273, 224402, 147542, 54646,
    95233, 112111, 119045, 172373, 54691, 55882, 185153, 304472, 172453, 104985, 172472, 142283,
    131659, 3747, 112319, 172585, 248750, 97525, 71572, 96712, 245641, 154186, 86090, 145909,
    152617, 179188, 61825, 246176, 4560, 217693, 146649, 172655, 63004, 261258, 21652, 121691,
    102603, 145462, 145450, 1618, 1488, 175218, 96218, 284620, 138508, 172147, 92507, 181940,
    171875, 157759, 124069, 146060, 92570, 10381, 85764, 155168, 172227, 85833, 61366, 61964,
    152057, 75343, 256535, 206625, 54452, 172010, 260660, 76256, 51479, 180274, 147509, 230350,
    152144, 100534, 172031, 172294, 172319, 31854, 172431, 100791, 172439, 91592, 199528, 163444,
    142544, 290725, 124668, 30306, 214228, 230844, 3609, 303762, 216363, 166756, 199630, 172529,
    158310, 41733, 78077, 186050, 124749, 102950, 2668, 138934, 55103, 81148, 12530, 147185,
    49025, 46439, 105349, 152552, 147674, 22824, 155337, 104906, 87353, 263244, 61822, 199751,
    93812, 21633, 30600, 232535, 72356, 56039, 152671, 56048, 4611, 55623, 3039, 56105, 269332,
    152736, 97759, 317847, 302989, 318451, 261750, 158989, 327159, 319466, 98633, 322870, 98715,
    24059, 285376, 242584, 91918, 172813, 98793, 225792, 316587, 306839, 297032, 238178, 148431,
    191959, 164492, 278305, 56183, 172940, 164523, 310982, 303089, 328440, 194791, 56246, 283684,
    139838, 267028, 136850, 160315, 186727, 262058, 6046, 298089, 269757, 174314, 172980, 160492,
    160573, 250711, 235630, 160636, 173071, 129202, 160684, 196712, 149017, 93234, 170625, 261410,
    272877, 211507, 173142, 289457, 16542, 173178, 184699, 161187, 123327, 170945, 140657, 140716,
    233852, 265940, 57295, 285691, 153486, 171052, 149689, 328119, 140997, 162002, 273981, 118851,
    306407, 328348, 252593, 300376, 173328, 150265, 282464, 150452, 153871, 203021, 128077]
private theorem eq22 : m14 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -3, -4) (1, 1, 0) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat := [8090]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, -5, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [8090]
private theorem eq24 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, -7, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [217015, 47609, 184039, 107453, 32270, 8166, 198471, 252, 59115, 224045, 207697, 82238, 8762,
    27434, 115859, 229181, 31707, 32285, 110255, 102570, 640, 59741, 165806, 163257, 277, 306322,
    150837, 52880, 21146, 60207, 8507, 109903, 39351, 47210, 59694, 107502, 39618, 145158, 33198,
    95263, 1419, 212094, 50926, 151320, 75421, 62033, 157952, 212543, 97510, 145664, 100729,
    38776, 102362, 27691, 32795, 48567, 145625, 96063, 116363, 104211, 168365, 181675, 60328,
    151036, 189851, 36659, 10831, 302955, 3251, 48608, 52945, 277434, 40052, 248255, 136091,
    122371, 151573, 214308, 62094, 23418, 97046, 111431, 163622, 105079, 158297, 188491, 107817,
    41383, 143151, 163935, 246289, 105427, 246312, 55537, 218987, 97841, 237879, 103589, 221817,
    155452, 253871, 256743, 66263, 165953, 306926, 298720, 133370, 248451, 88849, 6971, 265820,
    133935, 226676, 174447, 314999, 7415, 24744, 255410, 267556, 155974, 162347, 323625, 45532,
    25178, 51417]
private theorem eq25 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -5, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [92292, 217015, 8141, 49889, 8157, 32270, 20336, 8166, 166047, 118148, 27434, 245074, 52102,
    229181, 91166, 39218, 32285, 144174, 8507, 277, 102570, 129303, 59741, 28283, 183657, 59199,
    85474, 165806, 252, 150837, 52880, 96063, 39618, 163257, 27749, 124084, 59992, 95263, 212094,
    52836, 50926, 107502, 91488, 230701, 302955, 86197, 261078, 265534, 299148, 96423, 97510,
    124984, 199731, 47210, 145664, 102362, 145625, 116363, 104210, 168365, 9812, 36659, 180392,
    211329, 30210, 62033, 71507, 97046, 183726, 184607, 212543, 83825, 93806, 105426, 96826,
    63582, 97841, 290367, 103589, 49168, 272669, 66263, 179701, 57232, 325616, 57321, 255410,
    267556, 155974, 99033, 174615, 162347, 231139, 323625, 45532]
private theorem eq26 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -7, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [81901, 203133, 35166, 20187, 115795, 141155, 105, 33415, 8499, 31664, 20316, 184392, 79198,
    109778, 224045, 115884, 141172, 28405, 109823, 141187, 115859, 76702, 234893, 51784, 48492,
    59217, 59171, 20870, 8472, 36450, 31776, 142170, 166072, 20783, 121995, 8909, 74722, 70244,
    20607, 50787, 145267, 39252, 20741, 142808, 8823, 629, 154553, 100253, 47265, 269031, 36417,
    145221, 143472, 150837, 1419, 92494, 204610, 288311, 39351, 150862, 142828, 25626, 93380,
    145683, 9203, 9668, 154791, 145523, 31715, 70685, 116348, 156825, 204141, 122011, 1318, 96033,
    145460, 116789, 168350, 154803, 21414, 245796, 109981, 224146, 116230, 8931, 109999, 32924,
    52713, 116078, 33648, 157594, 60059, 870, 9801, 110105, 118206, 163211, 21356, 118211, 165495,
    96068, 168365, 25884, 60402, 110195, 122342, 154643, 9786, 85438, 118678, 21082, 154780,
    29436, 1398, 116319, 222683, 123106, 9391, 83021, 26088, 116363, 154826, 77131, 157621, 49825,
    144420, 52308, 116122, 39618, 52145, 51461, 80459, 79945, 92456, 59725, 36484, 185671, 20882,
    157612, 138166, 163229, 130385, 36678, 85358, 27732, 145487, 80541, 118261, 100729, 102407,
    25632, 237037, 123139, 120363, 1686, 47321, 155087, 157705, 49597, 3157, 157724, 154879,
    165832, 129342, 142251, 172146, 157728, 154886, 154905, 144989, 261085, 61947, 61389, 122392,
    76254, 175424, 76036, 61098, 36857, 3531, 2463, 146163, 37258, 29029, 110819, 22392, 152100,
    110835, 168468, 37291, 157833, 26632, 181739, 95313, 157852, 53615, 22439, 27834, 219565,
    131438, 157868, 166187, 146230, 120300, 110975, 116499, 116915, 116932, 121488, 82009, 111305,
    54667, 116192, 96259, 157683, 10831, 155103, 83133, 83150, 107571, 151881, 107627, 158195,
    52961, 279502, 136072, 110889, 157907, 2144, 116870, 189982, 2323, 116438, 151267, 122358,
    110805, 157817, 301005, 27820, 146883, 122371, 38982, 46068, 121486, 111279, 91579, 75418,
    131471, 100321, 154745, 146963, 23244, 196360, 147022, 13834, 29839, 2648, 197118, 5034, 2879,
    111164, 105313, 158102, 120582, 147241, 97652, 206674, 37139, 2948, 3035, 291297, 119847,
    2043, 253959, 157766, 179229, 261582, 155168, 11067, 29526, 108838, 128274, 36890, 22547,
    234945, 142705, 122598, 54882, 141565, 184600, 3619, 158575, 97218, 2611, 158079, 54970,
    158297, 158310, 158348, 216900, 13279, 62279, 77559, 158579, 117194, 158596, 87270, 117253,
    48164, 121539, 152325, 103444, 75549, 117327, 131953, 116678, 138432, 97426, 111751, 77328,
    112403, 72238, 155312, 158719, 49064, 156803, 37699, 72272, 11550, 103501, 96751, 112567,
    245051, 152619, 188375, 97636, 294134, 100695, 77757, 152639, 30601, 22927, 5089, 182349,
    41793, 54205, 146658, 188424, 203314, 163486, 93028, 189883, 21590, 120671, 54259, 158175,
    36758, 40052, 123629, 121461, 219597, 30269, 214308, 172439, 158234, 29682, 23374, 100657,
    116991, 22571, 163842, 36155, 100825, 235053, 96413, 157952, 158521, 142287, 62207, 158287,
    103245, 12114, 91635, 117164, 122448, 156794, 2697, 124385, 158383, 167335, 53921, 4937,
    158384, 138974, 205092, 211266, 81046, 147584, 77304, 62449, 156988, 12405, 78198, 141621,
    23583, 23590, 147167, 158677, 26929, 128474, 112453, 263812, 266296, 105358, 260785, 246312,
    49101, 122650, 4453, 21637, 22066, 63979, 122048, 27782, 29205, 184557, 122438, 122534, 95233,
    123183, 34086, 157983, 128997, 83643, 63154, 12190, 197944, 3880, 21965, 37558, 204311,
    118357, 105184, 232445, 2749, 80948, 208199, 158613, 158645]
private theorem eq27c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [22672, 91693, 158812, 111983, 158473, 207213, 56050, 119286, 112693, 138871, 4684, 158854,
    142325, 297742, 73100, 158885, 168203, 283188, 256685, 205193, 319467, 254173, 5176, 278232,
    87621, 257789, 159072, 141812, 159119, 286578, 142378, 159130, 159145, 91832, 263843, 78315,
    159187, 64516, 159228, 159241, 159276, 194530, 318856, 87811, 101163, 159311, 311628, 159340,
    147731, 166868, 155413, 219185, 296097, 299288, 323292, 268285, 325326, 46555, 159558, 239598,
    257594, 296140, 164318, 317118, 280667, 106158, 327591, 176333, 159574, 203709, 237415, 32148,
    166279, 159631, 159644, 159658, 159689, 148165, 155452, 185425, 73323, 292615, 319634, 24007,
    137530, 190737, 148240, 159818, 42524, 302329, 159852, 197753, 159878, 176507, 164423, 139651,
    159917, 304604, 289238, 142419, 159930, 285399, 159939, 159994, 287218, 302011, 157091,
    153071, 160044, 91966, 320306, 160063, 160096, 160124, 170156, 106546, 167538, 24130, 112954,
    133247, 120876, 303949, 295790, 140048, 42883, 271570, 172980, 324779, 267195, 215113, 6399,
    294168, 294091, 84409, 15757, 305429, 6447, 285527, 313816, 113232, 302885, 317585, 43415,
    140236, 193298, 311034, 137679, 261424, 130094, 233543, 312936, 160502, 197982, 117558,
    120940, 193081, 215326, 160537, 66876, 311524, 24433, 15982, 274100, 160549, 277724, 294631,
    155622, 220488, 155637, 218373, 153199, 222027, 197160, 287858, 250760, 286263, 160618,
    160636, 148975, 155740, 177314, 213767, 153292, 160668, 173073, 160684, 153306, 67197, 328382,
    313297, 310318, 133805, 160774, 160799, 117606, 160809, 293399, 266148, 16348, 233732, 197326,
    160892, 302450, 281015, 161001, 73735, 182673, 299428, 33108, 123264, 173166, 314924, 126605,
    161114, 161130, 270002, 161157, 314936, 170802, 323918, 113872, 280035, 167038, 304753,
    181334, 136701, 329124, 161280, 114014, 140708, 119404, 300322, 299451, 218427, 161365,
    140767, 16890, 315528, 313601, 161530, 161539, 322648, 117759, 57499, 258328, 161571, 89511,
    233951, 121087, 122892, 164904, 217394, 155861, 277166, 114479, 291834, 47878, 134369, 230596,
    121100, 153445, 155900, 317437, 321068, 323225, 308327, 273115, 130862, 24710, 155909, 140983,
    223879, 190258, 292343, 149679, 161807, 309208, 153556, 161847, 305117, 301439, 171112,
    278775, 161875, 141030, 266236, 17732, 156049, 202242, 17825, 117878, 260408, 84715, 31393,
    270574, 317789, 17941, 266068, 316020, 162028, 118851, 324066, 128798, 326638, 162037, 18040,
    162053, 304129, 328717, 106756, 167746, 74193, 251468, 162246, 18430, 127422, 162291, 127426,
    221213, 162319, 178133, 34904, 162329, 322235, 271880, 58543, 18700, 259223, 329256, 19028,
    285745, 290114, 207791, 118003, 79581, 207636, 289768, 162703, 101520, 115469, 162704, 162735,
    167943, 325693, 162751, 234654, 302556, 27221, 49773, 19427, 162778, 162799, 296478, 25068,
    127914, 301655, 162858, 268222, 92242, 166450, 118073, 135191, 35067, 256520, 253211, 25153,
    153905, 162968, 315997, 326449, 123706, 178828, 203095, 150691, 157484, 217947, 163110, 25227]
private theorem eq27c450 : m27c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1,
  0) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1, 0)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [32, 25242, 84746, 8153, 138000, 80366, 109767, 226, 8182, 25401, 165423, 70025, 39212, 8250,
    58977, 35137, 45723, 186, 59001, 272306, 74563, 217032, 32747, 145177, 95473, 35912, 203208,
    20531, 28357, 236039, 74610, 25814, 129776, 471, 32760, 123595, 33218, 82737, 51921, 20418,
    120428, 36323, 115932, 222324, 109839, 115913, 70540, 50769, 8921, 52103, 25926, 109855, 593,
    59457, 118602, 156679, 70799, 163184, 95708, 118575, 100239, 36593, 93425, 129584, 20827,
    47218, 79210, 21273, 76970, 166605, 107527, 110214, 38732, 104160, 79317, 39442, 110288,
    59833, 9528, 71666, 92722, 28641, 184951, 8771, 110284, 31916, 52880, 128311, 110165, 166062,
    47249, 52787, 100407, 157562, 21234, 52721, 76004, 1889, 141226, 203383, 93416, 197202, 26142,
    9852, 138201, 84904, 224193, 219325, 9542, 82927, 93041, 110377, 76030, 151185, 8959, 1621,
    165781, 21450, 192740, 110991, 192721, 121695, 101686, 118237, 74827, 26071, 52618, 3108,
    110191, 82662, 71234, 46240, 26447, 137173, 3217, 11653, 71303, 165843, 130769, 29012, 169547,
    54512, 146188, 167195, 120099, 214290, 166572, 84984, 163641, 228430, 123187, 72087, 103324,
    21977, 116662, 96607, 97380, 232525, 111134, 152472, 111185, 117439, 56109, 12970, 1110,
    52376, 109964, 60379, 244792, 91310, 33232, 142674, 165699, 59694, 52855, 27691, 985, 100616,
    74739, 45777, 110065, 143775, 142869, 102859, 190615, 60567, 165733, 156879, 154087, 71823,
    158180, 166168, 53409, 169252, 116895, 116459, 110739, 206084, 62009, 80317, 155251, 190604,
    10609, 119823, 10178, 111286, 155266, 75445, 265566, 214429, 54728, 111418, 111447, 111019,
    83594, 237102, 163622, 224625, 93475, 166767, 37017, 169094, 72757, 92603, 72790, 37489,
    55150, 107892, 206670, 63425, 4303, 237684, 132066, 104846, 116707, 111228, 95406, 12870,
    37797, 2986, 72381, 4708, 52365, 166496, 10800, 1949, 179011, 280383, 131268, 138532, 151937,
    118322, 137304, 22356, 287096, 232023, 54410, 61422, 116419, 219438, 110797, 51475, 86254,
    246241, 29054, 29602, 37311, 54615, 10789, 102804, 173978, 30245, 252263, 118719, 104719,
    83568, 71534, 104720, 141394, 172486, 167205, 184964, 72037, 117084, 3769, 75518, 169392,
    13249, 63256, 144118, 167322, 276750, 63293, 55972, 93716, 232423, 29879, 55240, 203585,
    163696, 124486, 117310, 72865, 163957, 22706, 111674, 138979, 144568, 165756, 26927, 117418,
    123248, 29930, 232178, 11578, 147385, 62904, 129621, 29397, 50320, 147405, 63994, 147409,
    11619, 94749, 112704, 112063, 63713, 26290, 165893, 124996, 167360, 144351, 169702, 167404,
    221869, 14333, 225336, 167420, 129493, 165904, 257844, 284830, 298525, 166921, 167493, 310795,
    152872, 145102, 108685, 42253, 164303, 193898, 319853, 258850, 132918, 308671, 5921, 172868,
    284600, 66062, 117500, 246697, 314066, 84365, 284413, 280877, 113305, 113318, 195053, 201190,
    113344, 24469, 16028, 295042, 238484, 226523, 174385, 160989, 180848, 123327, 243073, 307143,
    309166, 118416, 114293, 164879, 167043, 123340, 149312, 114623, 251249, 156009, 114940, 24801,
    306142, 115116, 304418, 313408, 68721, 103848, 298254, 252075, 103923, 31506, 298459, 312066,
    173359, 178163, 165290, 101425, 221426, 123033, 19253, 293854, 216830, 307410, 178523, 275700,
    118051, 294306, 328807, 121401, 285195, 19848, 156316, 167989]
private theorem eq28 : m27 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [20, 69880, 39161, 8096, 49460, 69972, 168016, 82187, 25334, 84764, 8274, 59443, 39421, 173479,
    79155, 59533, 32669, 192631, 20521, 28307, 109880, 70207, 8697, 70309, 79625, 219219, 165433,
    59987, 77813, 82951, 70956, 91346, 204120, 50161, 32330, 92340, 70093, 1037, 21676, 9228,
    52803, 21535, 39788, 151320, 70575, 52558, 110122, 47985, 79952, 1918, 198058, 152193, 22469,
    13954, 110367, 70661, 9690, 116055, 59599, 36654, 82849, 52876, 28688, 269124, 76886, 80293,
    102706, 180257, 10330, 131820, 120090, 47748, 168303, 182270, 3540, 30135, 45848, 111249,
    23193, 86295, 230465, 180778, 117055, 222440, 120549, 100874, 26885, 168186, 77659, 107979,
    22004, 175561, 61724, 117384, 168422, 292840, 81169, 64014, 217693, 232354, 112044, 29986,
    41147, 172654, 55738, 129187, 143248, 174172, 112992, 274724, 311801, 15903, 309574, 148600,
    142124, 121201, 142499, 141124, 227745, 81792, 178495, 50728, 69727, 91062]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20, 69880, 39161, 25529, 168016, 165455, 173479, 70207, 109880, 171793, 154534, 32669, 70093,
    95164, 207124, 8697, 724, 70309, 9690, 165433, 79625, 204120, 27444, 146411, 70661, 70956,
    151320, 269124, 52558, 95191, 92340, 1033, 79335, 53132, 39788, 108596, 70575, 80293, 168387,
    1918, 60500, 168303, 13954, 168409, 155302, 168422, 55513, 52397, 82951, 59599, 36654, 52876,
    107563, 102706, 248775, 84848, 194226, 77939, 48744, 2231, 145852, 182270, 30135, 45848,
    26209, 23193, 117055, 41288, 222440, 3635, 249378, 124749, 92618, 96492, 22004, 274237, 2852,
    205117, 83801, 63601, 217693, 29986, 172654, 3072, 41971, 164204, 176294, 174172, 176576,
    274724, 164633, 160492, 309574, 204013, 7880, 142124, 142499, 178495, 181498, 150591, 69727,
    156399]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20, 69880, 39161, 217015, 8096, 49460, 207106, 25334, 20169, 85100, 168016, 33546, 39421,
    109921, 79155, 69956, 82187, 173479, 59282, 198020, 154534, 59533, 8697, 70309, 75035, 31878,
    109880, 219219, 165433, 110122, 95191, 145158, 192715, 21693, 9228, 77813, 70661, 1292, 91346,
    79952, 128297, 152193, 22469, 117055, 84764, 20371, 92340, 1037, 52803, 1128, 224125, 82951,
    253533, 123792, 47985, 1918, 151824, 180257, 10330, 168106, 47748, 110677, 168303, 260722,
    182270, 3540, 120465, 30196, 23193, 86295, 230465, 120549, 34167, 100874, 2668, 62546, 61724,
    224882, 117384, 116695, 190780, 232354, 112044, 172654, 164019, 36816, 125730, 112992, 164633,
    170456, 15903, 34662, 7771, 204013, 142124, 210305, 141124, 39120, 74441, 121622, 69727,
    211088, 273940, 58907]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 7, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [38697, 28283, 207106, 32669, 69956, 168016, 448, 39190, 25529, 31878, 20581, 70073, 36631,
    109921, 198020, 154534, 33546, 59282, 207124, 47961, 109882, 70093, 8697, 240464, 230397,
    181675, 107453, 75035, 8428, 245074, 116216, 192715, 917, 76738, 79625, 9690, 151320, 91346,
    230701, 123792, 47985, 204164, 260722, 70150, 39465, 184445, 165433, 205883, 224125, 21146,
    104211, 70575, 9975, 52459, 79952, 95191, 102706, 248775, 141502, 230420, 128297, 2231,
    288789, 23193, 22469, 219600, 168409, 191501, 155302, 55513, 52397, 1128, 21368, 47337, 54254,
    151150, 1292, 49977, 82951, 91483, 36669, 151819, 77863, 168090, 157898, 158155, 158496,
    168106, 48744, 110677, 10476, 246344, 34032, 217508, 30167, 147509, 184337, 163359, 86295,
    26718, 147542, 151284, 11884, 118720, 138574, 116533, 163584, 169338, 219045, 41288, 208536,
    41383, 29855, 191474, 2668, 123205, 55264, 4143, 26874, 111109, 205117, 83801, 117384, 240582,
    81169, 112044, 172654, 164019, 36816, 3072, 261726, 82134, 168531, 164272, 30982, 164585,
    113015, 164633, 170456, 300873, 254861, 233588, 164650, 164822, 164835, 202165, 17848, 142499,
    316707, 80164, 321138, 234341, 18186, 270613, 306538, 305837, 227384, 271671, 202551, 58552,
    211088, 156399, 58907]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 5, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [25246, 8166, 27241, 38697, 28283, 84746, 8153, 32669, 8366, 39212, 145177, 203208, 35912,
    219211, 27283, 35137, 75911, 27434, 226, 59001, 154534, 228187, 186, 8250, 25529, 109882,
    74610, 272306, 107453, 120428, 59138, 70093, 154525, 47337, 118602, 82803, 39375, 52618,
    163139, 82238, 116216, 45723, 59115, 95708, 110288, 9690, 60207, 110255, 115932, 163184,
    129584, 245074, 118575, 100239, 142674, 59878, 36669, 145548, 84830, 150974, 166062, 181675,
    70540, 77371, 96244, 9528, 244792, 53132, 107563, 82974, 173663, 109903, 91310, 49977, 46205,
    110165, 163257, 9975, 60328, 21569, 47249, 95191, 245992, 151320, 120642, 166605, 45777,
    45985, 27417, 216872, 311442, 39842, 52880, 27691, 21273, 1237, 151036, 102706, 163381,
    192721, 52397, 21660, 151183, 21146, 141226, 36654, 163309, 60458, 21450, 224201, 154380,
    60500, 146032, 116419, 130769, 163510, 85328, 145605, 30007, 100616, 104211, 230701, 124576,
    124175, 93553, 198904, 142886, 191063, 2231, 2306, 145852, 72628, 29012, 154730, 147509,
    123166, 47485, 146944, 163359, 120099, 110991, 26718, 146411, 139001, 123248, 147657, 146469,
    166135, 49083, 145920, 117439, 22911, 56105, 167281, 185832, 156879, 158180, 156895, 213108,
    166168, 33344, 48744, 61422, 61479, 246344, 154966, 72670, 147542, 173978, 274120, 179232,
    163520, 111344, 84988, 62094, 54728, 163584, 111017, 222644, 41290, 75529, 37017, 12138,
    232407, 248317, 55103, 163935, 96492, 147034, 63293, 167245, 203585, 55264, 163945, 22706,
    72913, 2852, 237684, 111134, 132066, 102159, 63495, 146483, 154761, 163763, 63601, 163776,
    147405, 232351, 55645, 79747, 112704, 4708, 3072, 52365, 52376, 109960, 60379, 242104, 163801,
    269358, 37186, 151937, 137304, 29246, 138324, 22356, 287096, 168971, 26583, 157642, 94541,
    102804, 163550, 83553, 75445, 118720, 122556, 280468, 71534, 138574, 62129, 185175, 54793,
    169338, 37382, 184964, 163622, 3609, 183726, 105079, 163670, 163888, 263787, 12219, 41383,
    72790, 95657, 124749, 92618, 37489, 119897, 23465, 22598, 12254, 276750, 4143, 4189, 145017,
    204901, 163957, 116662, 217719, 122170, 194349, 205117, 191501, 179162, 144568, 23601, 155302,
    4373, 22736, 156515, 55513, 62904, 63994, 11619, 94749, 123488, 312424, 32134, 97841, 297615,
    144351, 164171, 164204, 164220, 164236, 5343, 159369, 168531, 108157, 109665, 164303, 193384,
    164350, 290958, 182485, 159769, 302221, 174763, 186555, 164387, 191826, 164412, 321575,
    193898, 258850, 132916, 286299, 308626, 268646, 274640, 284600, 66062, 268701, 229778, 6128,
    164563, 281933, 164585, 113015, 164633, 314837, 160492, 250517, 148725, 300873, 254861,
    164650, 327266, 155711, 164671, 256487, 220663, 164682, 173118, 295042, 117597, 209806, 84471,
    226523, 245034, 67631, 123327, 73824, 226705, 164822, 164835, 312622, 170966, 195579, 164879,
    123340, 34772, 89899, 245070, 157246, 230045, 221048, 89931, 155920, 149689, 149715, 164950,
    328117, 114778, 174547, 7880, 267584, 156009, 202165, 149875, 164979, 17707, 141047, 141084,
    142499, 316707, 121253, 297369, 227281, 321138, 328574, 68721, 103848, 38422, 270613, 306538,
    178049, 162223, 297642, 31506, 165209, 173329, 173357, 175131, 165290, 127565, 150214, 153786,
    253366, 150337, 74374, 251718, 92232, 19706, 153871, 115573, 285195, 252642, 178775, 150591,
    247901, 58803, 19893, 156399, 58840]
private theorem eq33 : m27 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [32, 20, 69880, 165423, 166047, 32747, 32760, 462, 58977, 217032, 27444, 74563, 51713, 51921,
    20418, 36323, 222324, 173479, 471, 8921, 204120, 207124, 8182, 92346, 724, 59457, 20827,
    79625, 95164, 129776, 109767, 236039, 8697, 107527, 145497, 82737, 70309, 108596, 123599,
    115913, 109855, 269124, 70575, 165433, 93041, 36593, 76970, 4560, 33218, 82927, 102603, 31916,
    52855, 52721, 39788, 70956, 3108, 38800, 52668, 110191, 154668, 110065, 84904, 71234, 26447,
    194226, 168303, 166572, 163641, 166767, 123187, 169094, 30644, 39442, 110284, 1110, 59833,
    48498, 165699, 70799, 52876, 52831, 168387, 143775, 108908, 131268, 11653, 165733, 32003,
    53409, 169252, 116895, 165843, 116451, 206084, 80317, 146188, 38823, 54615, 214290, 117084,
    224625, 75518, 55011, 249378, 13249, 96607, 22004, 111666, 165756, 175727, 116707, 129621,
    29397, 95406, 73069, 37796, 2986, 72381, 41971, 42253, 308671, 201190, 113381, 174385, 251249,
    142124, 270696, 298459, 167848, 312066, 328807, 121401, 45531]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [228146, 58977, 166047, 118524, 51717, 51801, 27444, 32760, 173479, 25802, 153980, 462, 102377,
    20460, 95820, 35653, 59027, 447, 25832, 31707, 47192, 724, 59376, 145158, 222324, 204120,
    47961, 144384, 171816, 52125, 95164, 224135, 115913, 51991, 20827, 102603, 21250, 145350,
    145497, 184951, 102637, 123595, 8697, 138155, 70309, 212519, 92722, 60294, 31880, 51921,
    59419, 150916, 163323, 82927, 49570, 70575, 122038, 166522, 52459, 108908, 236125, 51896,
    59833, 93041, 166090, 1449, 39788, 1502, 269124, 71054, 27475, 165465, 122301, 85399, 60794,
    23197, 96677, 4560, 81171, 151123, 47218, 93351, 70911, 96198, 203352, 70956, 48523, 145625,
    154668, 168387, 36535, 71234, 1913, 3146, 172171, 165733, 104635, 129890, 53442, 169252,
    26596, 122097, 166218, 224337, 151584, 185153, 175382, 224935, 33003, 112597, 277991, 48498,
    70799, 141237, 52721, 110389, 128309, 52668, 145657, 142531, 101700, 124062, 46019, 166203,
    146060, 204663, 173906, 94522, 116451, 206084, 45848, 248695, 53690, 53748, 165861, 221629,
    182157, 169094, 167322, 240446, 240258, 32961, 175786, 242178, 26894, 146425, 165756, 175727,
    139023, 172585, 37072, 112590, 145877, 245499, 48704, 152655, 91745, 13739, 261726, 101081,
    284830, 144378, 264148, 191848, 188644, 24095, 30989, 323757, 148431, 203771, 170397, 239608,
    117573, 113381, 179723, 149017, 242948, 160720, 283298, 180336, 329406, 135830, 140661,
    135688, 165661, 161699, 68622, 273850, 74186, 171369, 122944, 305837, 241800, 167848, 253172,
    222919, 234707]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [32, 204276, 27254, 69956, 70025, 31878, 136958, 109767, 20460, 28357, 45691, 79155, 125, 39190,
    145158, 82737, 8182, 20827, 222324, 47961, 471, 8921, 447, 39465, 52125, 170, 236039, 51921,
    156687, 240464, 36323, 218103, 92722, 230397, 76738, 20418, 59282, 198020, 184445, 71666,
    58977, 33218, 231186, 8697, 165433, 184951, 123595, 115913, 33546, 192715, 28641, 20581,
    36631, 109839, 82927, 74827, 165699, 52855, 110389, 165781, 110214, 230823, 52459, 10800,
    169252, 260722, 10476, 80317, 85912, 104720, 111109, 111674, 117384, 26927, 110284, 52795,
    45796, 21368, 93041, 31916, 33232, 70799, 110377, 985, 70957, 91483, 145625, 1621, 1502,
    145657, 9852, 143775, 71234, 248775, 219325, 131268, 141502, 165733, 32003, 175268, 52993,
    110630, 13027, 204164, 122097, 165843, 116451, 54452, 51475, 54512, 33716, 241630, 23197,
    166572, 11884, 219600, 11953, 141394, 116533, 111418, 117023, 117084, 163641, 75518, 29855,
    191474, 26874, 239512, 240582, 165756, 111185, 175727, 117418, 165893, 261726, 167404, 221869,
    232699, 14673, 42253, 117500, 226166, 239608, 170456, 286251, 113305, 238456, 135828, 304418,
    313408, 252075, 305837, 167848, 312066]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 3, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [32, 204276, 27254, 35653, 31878, 462, 298, 136958, 20460, 95127, 39190, 109763, 145158, 51713,
    45691, 79155, 33218, 82782, 118524, 447, 8921, 59561, 36323, 36631, 47961, 20418, 39465,
    47192, 240464, 170, 156687, 47302, 198020, 143468, 52125, 35583, 125, 76738, 102570, 123595,
    91138, 75035, 59282, 8697, 59550, 184445, 100305, 51896, 231186, 218103, 50926, 184951,
    109839, 277991, 165433, 1507, 93351, 102603, 21368, 27673, 52855, 21250, 107502, 110389,
    25865, 145657, 145317, 230823, 52459, 10800, 3146, 166203, 236125, 165775, 117384, 236039,
    52795, 45796, 52412, 82927, 1128, 31916, 985, 1449, 76004, 59741, 70957, 48523, 145625, 1621,
    1502, 52668, 9852, 122038, 143775, 50170, 3177, 141502, 208132, 138528, 104635, 199469,
    175268, 52993, 198084, 13025, 204164, 166218, 165843, 54452, 85912, 30196, 241630, 180439,
    55850, 214210, 11953, 116533, 111418, 228965, 169603, 117068, 167307, 63179, 165861, 191474,
    142920, 111109, 111185, 165893, 286401, 263832, 167404, 232699, 264148, 117500, 88376, 143304,
    239608, 170456, 113381, 180336, 135828, 140657, 135688, 290049, 161699, 304418, 167820,
    300376]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 1, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [204276, 32, 25242, 207106, 38697, 8096, 27254, 20218, 8153, 79155, 25462, 8182, 69956, 8250,
    74695, 70025, 136958, 85100, 20371, 448, 31878, 95473, 33546, 39212, 109882, 74610, 471,
    33218, 145158, 20541, 33269, 123595, 39190, 107453, 20418, 36323, 447, 222324, 120428, 70540,
    156687, 198020, 240464, 76738, 47961, 58977, 236039, 59282, 175161, 118602, 32385, 100239,
    154534, 219219, 184445, 39426, 192715, 36593, 47637, 115913, 75035, 115932, 79313, 109839,
    8697, 165433, 20827, 36512, 109964, 52618, 70957, 110214, 28641, 184951, 9296, 79210, 104211,
    203383, 26379, 236052, 47985, 192721, 77371, 9528, 1434, 244792, 52880, 110377, 76004, 76760,
    1621, 166605, 123792, 9852, 219325, 70150, 52795, 100407, 60379, 52803, 21368, 47337, 985,
    76030, 100616, 197202, 168090, 156879, 260722, 163362, 111418, 111447, 169096, 208536, 248307,
    152472, 110288, 110367, 45796, 33280, 21660, 1507, 205883, 142674, 26071, 91483, 10800, 46241,
    190615, 199026, 141502, 11653, 146188, 10609, 119823, 23193, 151284, 219600, 118719, 118720,
    163584, 117084, 117088, 117109, 184852, 112252, 266088, 228430, 2560, 224625, 169392, 29855,
    2668, 119897, 86978, 107892, 116662, 22706, 165549, 111134, 117384, 110284, 85328, 101686,
    224125, 1673, 145945, 143775, 248775, 249279, 3217, 128297, 50074, 52993, 29246, 168106,
    116459, 10476, 110797, 34032, 248605, 86254, 11811, 154966, 152144, 29054, 23205, 86295,
    26718, 147542, 173978, 11884, 138556, 26756, 61610, 71534, 11407, 104720, 116533, 182279,
    117023, 36976, 231301, 34167, 167307, 93475, 75518, 112319, 41383, 37489, 228996, 276750,
    103324, 63293, 30475, 232242, 26874, 124486, 117310, 111109, 111674, 285956, 4303, 237684,
    205117, 117365, 144568, 240582, 236984, 111185, 83991, 223534, 82134, 221869, 168226, 132312,
    313967, 168531, 235182, 219940, 165574, 327219, 14673, 310795, 145102, 132685, 42253, 108284,
    289201, 117500, 125730, 226166, 42965, 164633, 170456, 170471, 181295, 15903, 113305, 126074,
    164650, 89052, 305523, 180862, 164835, 277038, 327067, 46629, 114293, 243187, 262683, 306142,
    171234, 321138, 304418, 313408, 306538, 252075, 298273, 262805, 312066, 173329, 202551,
    175131, 79014, 299628, 123033, 115454, 135149]
private theorem eq38 : m27 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [39161, 84746, 82187, 184417, 25334, 20169, 49460, 80366, 226, 35912, 45723, 145177, 82737, 593,
    95708, 92722, 59001, 70014, 32330, 9228, 70799, 51921, 1033, 82951, 20983, 21273, 76970,
    104479, 38732, 71122, 112085, 74563, 52376, 82927, 71234, 1918, 77965, 11017, 118322, 224299,
    204164, 71303, 61422, 217508, 190604, 166572, 116517, 72087, 167322, 232525, 130589, 124996,
    165904, 166921, 167493, 249559, 112992, 314066, 34662, 123327, 309166, 7771, 68721, 293854,
    307410]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 7, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [27241, 84746, 28283, 45691, 70014, 25334, 8366, 80366, 145177, 20460, 203208, 35912, 70073,
    52125, 59001, 49460, 186, 51921, 118575, 92722, 25529, 226, 82737, 95708, 163305, 9975,
    245074, 116216, 20983, 230701, 181675, 38732, 112085, 72087, 155037, 27434, 96244, 82927,
    27673, 82951, 145625, 163257, 60567, 230420, 48744, 204164, 190604, 77545, 102804, 163550,
    163641, 72759, 72790, 167322, 155302, 319764, 144351, 113015, 239608, 123327, 80164, 68721,
    58552]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 5, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [27241, 20144, 82187, 28283, 45691, 70014, 25334, 80366, 20460, 32330, 184417, 49460, 70073,
    20169, 59032, 25529, 82751, 20959, 92722, 226, 59073, 36356, 9228, 9328, 104479, 261477,
    116016, 1033, 20983, 38732, 112085, 120551, 72087, 155037, 95127, 52376, 27673, 1523, 82951,
    131105, 76970, 224161, 296843, 33617, 102709, 230420, 2016, 48744, 224299, 71122, 110927,
    190604, 77545, 102804, 289035, 217700, 3717, 199860, 34224, 72790, 3859, 86958, 232525,
    130589, 249559, 27103, 18348, 58552]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 7, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [27241, 28283, 29087, 91138, 45691, 70014, 59032, 8366, 412, 20460, 184417, 59073, 52125,
    218103, 82751, 8323, 102570, 48590, 70073, 116016, 96003, 9328, 104479, 25529, 51975, 151050,
    1523, 20983, 9708, 9975, 138189, 181675, 241864, 3717, 95127, 96244, 27673, 228226, 9715,
    287096, 94610, 61422, 54452, 77545, 35322, 217700, 62129, 199860, 34224, 3859, 155037, 130589,
    319764, 249971, 113015, 239608, 123327, 323236, 222961, 264688, 80164, 213512, 58552]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 5, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [204276, 32, 25246, 27241, 38697, 27254, 8166, 20218, 28283, 8153, 79155, 69956, 25462, 8366,
    91138, 109763, 136958, 125, 145177, 448, 298, 33218, 109882, 145158, 31878, 20541, 120418,
    20418, 33546, 45691, 95127, 75035, 76738, 8250, 20460, 102570, 27434, 75911, 123595, 170,
    25529, 39190, 47192, 36323, 107453, 236039, 118602, 156687, 35583, 47961, 447, 204541, 8921,
    240464, 144993, 471, 59282, 39465, 198020, 218103, 154534, 173663, 59550, 8730, 181675,
    228187, 163184, 52125, 184445, 283454, 70540, 231186, 47302, 245074, 192721, 59115, 109839,
    8697, 165433, 82280, 163257, 52459, 70150, 115932, 70296, 9528, 21368, 47337, 46205, 217213,
    110389, 70957, 120642, 230701, 123792, 166522, 184951, 183726, 52795, 77371, 151050, 96244,
    1507, 27673, 1523, 49977, 192715, 21146, 1673, 104211, 48590, 1237, 13093, 12138, 111199,
    110288, 110367, 45796, 9296, 21660, 1128, 205883, 1434, 91310, 224125, 228226, 145548, 52855,
    39842, 52880, 27691, 26071, 107502, 76004, 1583, 21273, 91483, 1502, 145657, 107563, 9975,
    9852, 143775, 10800, 168456, 167281, 141502, 110449, 146032, 122097, 54512, 104676, 163584,
    217700, 111418, 62133, 231301, 224625, 63179, 232407, 248317, 119897, 22706, 111674, 117384,
    47210, 33280, 52397, 109964, 145613, 59694, 985, 145625, 1621, 145945, 248775, 156879, 175268,
    52993, 29246, 168106, 13027, 22346, 191063, 216890, 190587, 94610, 26571, 204164, 136091,
    116419, 94541, 54452, 10476, 110797, 155251, 146188, 30196, 29054, 241630, 163510, 47485,
    26718, 147542, 151284, 163550, 11884, 118720, 116533, 169314, 3609, 2560, 167307, 199860,
    41383, 29855, 37489, 2668, 32092, 96492, 119243, 26874, 147129, 111109, 2852, 111134, 205117,
    240582, 26927, 295608, 319764, 312424, 296964, 249971, 237973, 223948, 164236, 280591, 165574,
    282884, 296982, 220016, 144379, 281791, 117500, 143304, 246731, 226166, 164585, 113015,
    239608, 164633, 170456, 170471, 113305, 148725, 164650, 283299, 123327, 325384, 135828,
    126720, 220747, 226792, 283042, 323236, 89899, 177536, 264688, 321138, 304418, 313408, 306538,
    298287, 167820, 300376, 127565]
private theorem eq43 : m27 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 1, -4) (1, 1, 0) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [84746, 207106, 186, 59073, 70025, 35912, 74610, 58977, 36512, 115913, 20827, 222324, 100239,
    39212, 118575, 142674, 165699, 8986, 8182, 203208, 116216, 151183, 52618, 131270, 36976,
    110284, 244792, 74827, 110377, 100616, 165781, 185832, 199026, 168090, 60567, 165733, 2115,
    137304, 86254, 288789, 102804, 83553, 62094, 163362, 184964, 117084, 184852, 263787, 120764,
    144568, 155302, 152472, 139198, 263832, 221869, 5343, 164272, 42253, 305523, 68721, 165183,
    305852]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 3, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [84746, 51554, 198462, 186, 35912, 51713, 59561, 48371, 9708, 95822, 28468, 224201, 39212,
    203208, 51975, 92473, 100239, 8986, 39795, 166605, 95869, 151183, 21250, 128311, 100616,
    299148, 117068, 262, 598, 992, 245992, 22954, 50926, 207714, 52618, 122038, 50170, 2016,
    53398, 137304, 145852, 102804, 55858, 62094, 97014, 32041, 228965, 184964, 169603, 165861,
    55103, 146411, 194349, 144568, 155302, 123248, 109616, 219882, 180336, 135688, 245070, 68017,
    68721, 285726]
private theorem eq45 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 1, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [207106, 51554, 198462, 20951, 70132, 20470, 29087, 74610, 20371, 8323, 36512, 115913, 48346,
    32385, 175161, 20827, 95869, 51975, 116016, 48403, 100239, 245976, 39212, 700, 142674, 8986,
    207714, 100616, 138189, 22515, 3717, 79313, 22954, 74827, 110377, 76030, 39795, 9715, 217579,
    249279, 131270, 168090, 2016, 2115, 130553, 208055, 61422, 166738, 163362, 111447, 36976,
    117084, 184852, 86978, 232242, 112337, 120764, 146403, 144568, 139198, 305523, 277038, 136165,
    135686, 38256, 243475, 213512]
private theorem eq46 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 3, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [51554, 198462, 20951, 20470, 95822, 150, 8323, 28468, 20371, 28353, 115913, 59307, 203208,
    95869, 48346, 116016, 48403, 207714, 598, 700, 8986, 128311, 3119, 1599, 33619, 116470,
    205954, 22515, 299148, 117068, 262, 992, 22954, 48450, 74827, 50926, 110377, 39795, 9715,
    76984, 26379, 131799, 2016, 2115, 137304, 208055, 51479, 62011, 104591, 102804, 173978, 55858,
    166738, 163362, 97014, 228965, 37006, 169603, 137313, 184852, 72829, 120764, 109616, 240632,
    305523, 180336, 135688, 38256, 68017, 243475, 234353, 285726, 213512]
private theorem eq47 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 1, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [38697, 27241, 8166, 20187, 115795, 95, 125, 27307, 35128, 8507, 49444, 145158, 39212, 27434,
    203208, 145177, 8352, 51713, 59115, 262, 75911, 228187, 47961, 20460, 8472, 35653, 31707, 462,
    48492, 104154, 28468, 175178, 157504, 143468, 245074, 288311, 92473, 163139, 51433, 145221,
    109903, 145237, 138155, 150871, 122011, 190544, 39375, 253505, 145212, 185041, 154525, 59457,
    47265, 150916, 145523, 21146, 145414, 173663, 598, 47192, 20783, 306322, 145664, 116363,
    110288, 110367, 163323, 1419, 102603, 47337, 9688, 84845, 25865, 145267, 1542, 50926, 27691,
    107502, 110389, 116064, 151185, 59312, 145657, 47210, 91310, 48523, 212519, 277480, 145613,
    145462, 230701, 145350, 163219, 26418, 279988, 118307, 151022, 36669, 77371, 245992, 1583,
    102736, 9750, 165806, 39618, 79945, 256872, 181675, 166522, 52459, 52254, 108786, 116216,
    109960, 1251, 151150, 102407, 145450, 145497, 50839, 145548, 145683, 1651, 120642, 185667,
    168365, 157621, 80513, 52145, 1237, 36578, 104160, 79360, 21082, 22156, 145625, 1488, 39822,
    283454, 80463, 145434, 235544, 241333, 163209, 52880, 1190, 163257, 9975, 21569, 52397,
    203252, 116319, 49977, 123139, 120363, 59694, 52365, 30007, 2189, 144985, 122097, 145852,
    11176, 163383, 145945, 145964, 141331, 49593, 1913, 169200, 101700, 21702, 60823, 296491,
    1731, 60909, 190706, 145756, 145760, 138528, 104635, 175410, 166203, 100641, 118979, 54259,
    3293, 22268, 146005, 21880, 173831, 54287, 276482, 175268, 146032, 236125, 158205, 279502,
    33704, 23031, 155195, 55755, 146809, 146822, 137304, 157907, 11747, 22356, 116870, 116419,
    54452, 172010, 123166, 47485, 129342, 83150, 167281, 141469, 185832, 146713, 189883, 172171,
    147430, 218971, 124062, 107627, 116816, 198046, 21827, 146022, 60599, 146060, 146086, 11067,
    131208, 110866, 147477, 116839, 110621, 191063, 26571, 71303, 136091, 94541, 173947, 122358,
    53561, 122371, 166187, 268333, 146230, 146252, 82011, 147525, 151284, 304472, 169314, 116551,
    172502, 222645, 13810, 117164, 232407, 169114, 143507, 245499, 145920, 61822, 4510, 207213,
    123488, 2062, 146074, 265538, 104591, 37267, 147509, 110863, 184078, 146963, 26718, 23273,
    102804, 147542, 219600, 104715, 95537, 172439, 23360, 111401, 165775, 23418, 163444, 13781,
    112206, 193828, 117068, 41290, 3609, 183726, 105079, 3674, 167307, 216363, 30343, 163888,
    12190, 191352, 41383, 186050, 124749, 229403, 55103, 163935, 112322, 302798, 146340, 22609,
    163963, 72885, 129733, 172585, 297725, 224935, 166135, 147276, 245641, 249850, 145877, 145909,
    147305, 103034, 147366, 93812, 11579, 232535, 147395, 232351, 232551, 147423, 4611, 3062,
    146649, 63004, 218987, 32587, 4708, 116767, 135390, 4752, 51185, 147465, 3446, 39936, 146883,
    37291, 257623, 231006, 10599, 230350, 146944, 62033, 163550, 95233, 119045, 111352, 214308,
    122556, 100791, 204769, 185175, 86894, 228965, 34215, 229287, 2648, 263787, 95657, 92618,
    221636, 116645, 299015, 144543, 123205, 240258, 55165, 49620, 147062, 147072, 2749, 63326,
    48970, 147584, 2825, 147129, 108866, 117306, 103446, 146389, 217719, 146411, 117327, 138983,
    2852, 141645, 205107, 191501, 146425, 100969, 144570, 156993, 147657, 246289, 266754, 111852,
    145866, 146483, 179188, 76066, 147701, 63601, 4560, 146620, 96902, 110553, 11710, 10705,
    123982, 166721, 280468, 169603, 232394, 158310, 158332, 32092, 26793, 240446, 82313, 4937,
    105184, 79999, 32961, 80948, 23535, 214369, 39015, 26894, 141621, 104254, 111697]
private theorem eq48c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [211303, 175805, 63495, 147241, 152552, 111935, 112513, 112590, 145898, 147385, 158488, 311496,
    214544, 312424, 101081, 286401, 97841, 297615, 318451, 261750, 139294, 327311, 254152, 242317,
    278224, 263832, 174966, 64425, 159072, 185220, 14330, 214739, 5212, 200133, 232699, 132290,
    164204, 105842, 307879, 14387, 329409, 14431, 322827, 147727, 284311, 320935, 147731, 164252,
    317070, 147830, 292903, 236466, 298700, 240632, 300618, 98305, 147861, 145044, 179445, 179471,
    5504, 250096, 47837, 194610, 147929, 232898, 147978, 109665, 152904, 147990, 5670, 148101,
    315462, 236692, 108251, 322476, 148122, 204382, 301927, 225740, 253871, 14939, 283614, 209123,
    197733, 148262, 148298, 24053, 326014, 148316, 285376, 106373, 282936, 197753, 154433, 148352,
    200703, 164442, 285399, 84271, 148431, 274640, 153079, 91980, 200809, 170197, 117468, 322096,
    256743, 170266, 164523, 175001, 231744, 15484, 66191, 66217, 194791, 170294, 170329, 283684,
    66263, 254647, 281844, 15576, 308729, 250369, 6046, 267128, 164563, 170397, 306902, 306918,
    220297, 266106, 306939, 56439, 236524, 277377, 113015, 239608, 133311, 160492, 312936, 142491,
    148512, 287841, 148570, 233558, 51318, 129553, 120940, 6793, 148608, 148634, 148645, 148837,
    154269, 148858, 170522, 250662, 43653, 148869, 317404, 164671, 148899, 209715, 148924, 262296,
    148947, 78595, 260830, 148975, 173067, 153304, 149017, 149029, 324930, 320562, 155767, 275915,
    88904, 261410, 149094, 135586, 149167, 233785, 218389, 262348, 215336, 250962, 327846, 140643,
    16542, 270022, 180336, 170831, 329385, 123327, 164822, 164835, 173206, 318303, 164857, 312622,
    183928, 325382, 67672, 174482, 16663, 226729, 126720, 329124, 16689, 278636, 140716, 270146,
    16759, 129242, 38253, 260072, 317664, 217000, 161475, 16907, 95570, 294717, 95100, 228699,
    308316, 238835, 184731, 7415, 318314, 57499, 140824, 134280, 149200, 149285, 282161, 234019,
    325816, 121905, 304814, 68017, 149334, 149411, 237389, 149488, 201929, 177705, 285055, 89931,
    24744, 285689, 153486, 89947, 149603, 17466, 149635, 154274, 255451, 149679, 143442, 127080,
    267556, 296792, 328119, 153608, 149782, 149802, 228727, 264843, 114874, 149818, 149834,
    143717, 7880, 121965, 319729, 149855, 149866, 273170, 129267, 149903, 177960, 277906, 267677,
    17848, 68580, 121253, 317789, 267726, 18014, 289654, 161999, 119958, 162028, 18040, 171294,
    178031, 328574, 313408, 115121, 103848, 288088, 202405, 122944, 171382, 273677, 38454, 171421,
    102524, 178049, 282305, 251474, 90551, 165209, 18472, 259200, 162339, 231139, 310340, 175131,
    222106, 262950, 99389, 47927, 234423, 149996, 45069, 24883, 119689, 317345, 46853, 24911,
    150076, 320388, 104001, 150159, 127714, 275591, 168580, 265368, 34970, 322007, 156158, 193950,
    249757, 150214, 150265, 150304, 303624, 99856, 273359, 92232, 150438, 150527, 150538, 150563,
    129084, 295895, 58738, 25178, 102540, 150607, 51417, 150630, 19893, 45560, 150661, 211080,
    178818, 58824, 203095, 150730, 58840, 171768, 163103]
private theorem eq48c450 : m48c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1, 1,
  0) c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1, 1, 0)
  (c48c0 ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [27254, 35166, 81901, 203133, 79155, 228146, 8157, 59001, 141174, 184392, 224045, 115884,
    118524, 27283, 219211, 213, 109823, 109778, 25802, 32669, 82238, 141187, 91138, 272306,
    107453, 120418, 186, 102554, 25529, 118602, 109880, 102377, 154553, 70685, 59138, 8823, 36523,
    21250, 121995, 154534, 29436, 59027, 115859, 108584, 9668, 116338, 184951, 95191, 115928,
    277991, 142170, 51991, 75828, 213524, 102362, 9801, 166062, 26088, 59878, 107526, 154643,
    122038, 51896, 85328, 21660, 118211, 52604, 151320, 104211, 60294, 39351, 269031, 116230,
    21273, 237037, 145487, 80541, 154668, 110255, 154613, 118261, 9905, 21356, 53132, 154826,
    60458, 1221, 224201, 173701, 151036, 102637, 46205, 141226, 27732, 154803, 49825, 216872,
    154865, 94522, 100729, 9528, 1381, 93351, 96198, 39842, 204610, 166605, 49570, 122301, 311442,
    142251, 151157, 29246, 48744, 53520, 116932, 96244, 155087, 52705, 52668, 107563, 110105,
    124175, 155103, 3146, 151248, 137200, 165832, 291297, 37186, 154886, 157766, 40052, 83511,
    135419, 260759, 154905, 120404, 2231, 2277, 154700, 72670, 22563, 33821, 184964, 263223,
    46439, 207469, 49101, 71601, 152639, 2948, 14051, 60678, 154380, 154863, 41180, 269358,
    142886, 261582, 155212, 138324, 242132, 173906, 110805, 27820, 51479, 152144, 152172, 151584,
    248695, 104676, 172397, 55850, 97014, 219642, 111431, 157952, 169568, 290725, 54882, 29839,
    37017, 213597, 191474, 248317, 62279, 77559, 12232, 155017, 23465, 206130, 55973, 3940,
    142920, 156980, 152429, 155302, 152476, 229460, 105312, 112453, 156468, 97579, 71572, 72272,
    154761, 152617, 188375, 219524, 111983, 63979, 55645, 118395, 151123, 154780, 47321, 52412,
    141324, 96287, 142531, 147442, 151881, 155168, 145836, 219549, 154730, 154966, 198837, 157868,
    163510, 116192, 163520, 83553, 272397, 214210, 22545, 29710, 116991, 163852, 62094, 103173,
    185153, 36153, 100825, 12018, 32041, 214228, 122598, 141565, 239486, 158575, 158079, 199630,
    103245, 158297, 12114, 165861, 91635, 103251, 216900, 182078, 72829, 22598, 12254, 48134,
    167245, 40711, 107929, 266708, 77304, 22672, 204901, 78198, 123665, 147142, 147167, 295229,
    193506, 97422, 97445, 240582, 123248, 151693, 169452, 249899, 155337, 152594, 97652, 13739,
    97782, 32134, 221817, 139324, 147747, 256551, 64864, 98232, 314723, 78402, 317118, 144229,
    280667, 159574, 325591, 237415, 264148, 164350, 155452, 232996, 274571, 23963, 155475, 302221,
    254465, 98667, 186555, 190737, 191848, 174159, 139651, 132916, 238178, 153057, 256381, 173547,
    5982, 203771, 229778, 193002, 303949, 164585, 42883, 42930, 274725, 164633, 148589, 113381,
    209678, 15953, 148725, 277724, 164650, 155622, 277399, 155637, 327266, 153235, 311057, 155690,
    88711, 155711, 220663, 155740, 179723, 321865, 313297, 310318, 295042, 267269, 160830, 324558,
    209806, 84471, 213202, 160892, 161157, 174476, 294679, 170966, 135830, 140657, 266163, 314999,
    322648, 297261, 300923, 135688, 303639, 264536, 57785, 157246, 155900, 155909, 140983, 262579,
    247306, 155920, 221098, 255410, 153548, 153556, 266190, 155974, 153673, 28237, 156009, 251315,
    235528, 171162, 316707, 90299, 322207, 321138, 68721, 300109, 321161, 306538, 297642, 239001,
    210516, 322235, 162353, 271880, 173357, 127565, 58543, 162481, 156169, 153786, 253366, 153827,
    153871, 135191, 156303, 178775, 183506, 153942, 156399]
private theorem eq49 : m48 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [84746, 92357, 184039, 35912, 28405, 204301, 144384, 59276, 35519, 226, 25832, 20870, 70093,
    51784, 31880, 59217, 45723, 95127, 59171, 153980, 724, 142828, 59376, 79198, 168672, 70620,
    234893, 27444, 8697, 171816, 95164, 82927, 32877, 28659, 100239, 31715, 52618, 60207, 27417,
    83021, 118206, 109763, 222161, 50787, 52125, 109999, 82974, 39834, 95820, 94437, 143472, 659,
    9203, 224135, 84830, 60402, 110195, 21450, 85399, 26552, 111305, 70540, 9517, 21234, 102661,
    203352, 70957, 36486, 163309, 70575, 168128, 9485, 156438, 21099, 156937, 156738, 263812,
    12667, 49105, 151050, 60379, 79335, 151183, 8931, 59725, 1448, 39788, 36654, 156703, 60328,
    189851, 72416, 83418, 84848, 3157, 173506, 213108, 156917, 261085, 27802, 2306, 206625,
    151267, 110835, 285914, 4373, 252526, 22927, 139059, 91745, 118575, 157562, 94593, 141237,
    96033, 52721, 21543, 100616, 109981, 102706, 124011, 168928, 95292, 156895, 175424, 168971,
    116438, 129355, 110819, 152191, 196360, 173978, 53690, 122534, 91592, 235053, 30295, 224599,
    278046, 163913, 107817, 37489, 156794, 235058, 37558, 118357, 105234, 242178, 144544, 213607,
    156515, 112597, 77757, 37139, 119286, 41793, 269332, 112052, 268809, 284635, 164236, 144378,
    157062, 32148, 290958, 182485, 42857, 170476, 56492, 304678, 280978, 289986, 28045, 311524,
    56831, 326224, 275163, 283298, 73824, 275318, 252982, 317437, 227015, 114697, 157289, 161847,
    174547, 141084, 279440, 227281, 189649, 162329, 18700, 315997, 58803, 171776, 298356]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [204276, 51536, 69884, 47607, 184039, 207699, 59276, 20870, 92357, 144384, 150796, 84763, 28405,
    102570, 94437, 45691, 168672, 35519, 20959, 229181, 70620, 154336, 32270, 91170, 28659, 9037,
    171816, 59376, 150837, 85092, 123599, 70223, 52125, 150975, 83021, 100213, 222161, 168720,
    109767, 32877, 236919, 168128, 85399, 95869, 102661, 1605, 28610, 263812, 298, 224135, 21368,
    31715, 52848, 203352, 141237, 1448, 3119, 145556, 100616, 156839, 230396, 60328, 151061,
    151831, 122072, 27802, 145815, 85898, 94253, 278046, 122119, 172107, 111872, 8762, 33294,
    9517, 138216, 157562, 32795, 21543, 28871, 28744, 189851, 72416, 60807, 124011, 302955, 96345,
    168928, 10952, 75295, 92570, 248255, 26552, 208055, 231457, 206625, 76256, 260779, 151573,
    85984, 55866, 23383, 91592, 30295, 86040, 3733, 169082, 41733, 188491, 102950, 111835, 199681,
    49025, 97510, 112537, 169458, 156480, 12697, 103589, 314424, 172956, 133370, 248451, 56492,
    271359, 160573, 153267, 307689, 44027, 90023, 227281, 90414, 101557]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [32, 204276, 25246, 59217, 95822, 20870, 33218, 39190, 51784, 447, 136958, 123595, 28405, 79198,
    36323, 28283, 298, 70150, 35912, 95127, 204541, 229181, 45691, 109839, 234893, 102570, 198020,
    184445, 142828, 76738, 166072, 8697, 51975, 59550, 218103, 240464, 105, 170, 20418, 109763,
    8250, 48371, 39465, 47302, 52125, 48346, 145317, 70540, 156687, 8730, 21414, 60207, 36631,
    95869, 118575, 52795, 151183, 31916, 31715, 224125, 1318, 96033, 52618, 3119, 204141, 109981,
    110195, 241247, 100305, 204164, 2306, 110819, 111305, 299148, 111751, 70223, 224135, 992,
    52376, 1507, 21368, 1292, 8931, 59725, 1056, 985, 1449, 59741, 70957, 36486, 100616, 76849,
    76984, 84830, 10800, 173506, 157728, 302955, 96364, 2016, 53398, 152031, 63042, 208055,
    208144, 4854, 110797, 110835, 168468, 82297, 248293, 188320, 121488, 30245, 84988, 11953,
    172453, 83643, 184600, 2611, 12138, 199651, 37489, 111109, 22706, 122170, 152481, 225074,
    26929, 97957, 284635, 164236, 32148, 290944, 182485, 117500, 88376, 153178, 73824, 119404,
    226792, 161539, 316673, 153445, 227281, 167820, 313900, 300376, 99324, 18700]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, -1, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [32, 204276, 25246, 64, 81917, 95822, 39190, 123599, 51784, 193, 36323, 28283, 105, 136958,
    79198, 100213, 32270, 28659, 168672, 234893, 20959, 229181, 95127, 8697, 184445, 76738, 70223,
    94437, 198020, 218111, 45691, 156687, 84905, 39834, 170, 102570, 39465, 48346, 240464, 47290,
    92357, 298, 95869, 52125, 8730, 60207, 109763, 32877, 59250, 39795, 9413, 212481, 36631,
    109839, 224135, 96033, 32795, 151075, 3119, 110195, 241247, 222689, 38798, 72416, 4794,
    204968, 96345, 96364, 204164, 55858, 11953, 299148, 135879, 249812, 992, 1515, 138216, 21368,
    1268, 31916, 102661, 1155, 59725, 1449, 59741, 21543, 25757, 36486, 109981, 76849, 76984,
    10800, 3157, 157728, 124011, 302955, 217236, 156875, 141264, 122072, 53398, 156941, 85833,
    2207, 208055, 27802, 206625, 4854, 76256, 260779, 248293, 27854, 121488, 30251, 111330, 11884,
    138574, 91592, 172453, 30295, 30306, 86040, 94253, 111511, 12138, 102950, 48164, 239512,
    111109, 4234, 152481, 225074, 61751, 290944, 42857, 133370, 56492, 274100, 153178, 298227,
    307689, 7321, 226792, 161539, 307253, 252982, 316673, 273981, 103820, 300376, 285726, 99324,
    18700, 284531]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, -3, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [204276, 27250, 228146, 8157, 118148, 123599, 51590, 25802, 32270, 28397, 47607, 81917, 184392,
    91138, 92357, 213, 59027, 272306, 32669, 186, 84763, 150796, 207699, 277, 224045, 118524,
    115884, 427, 193, 70223, 102554, 91166, 85092, 20959, 59276, 109763, 298, 100213, 102570,
    94437, 109880, 45691, 115928, 168672, 36631, 32877, 51896, 8719, 121710, 236919, 150885,
    229181, 150853, 150837, 59138, 218111, 21543, 277991, 108584, 51991, 75828, 1605, 168789,
    28659, 213524, 151050, 102722, 46205, 28610, 144420, 191160, 224201, 150975, 38798, 95829,
    8762, 9517, 21660, 9668, 47290, 60207, 9413, 39834, 235691, 138216, 21368, 94607, 27732,
    59878, 154613, 9905, 95263, 1515, 48498, 166090, 39842, 141237, 1056, 171941, 230396, 166597,
    76984, 145581, 135327, 102618, 52172, 109350, 85833, 224135, 33198, 102661, 1174, 116789,
    20839, 25757, 76849, 49570, 222689, 260759, 144192, 60103, 1381, 9961, 54254, 52848, 21250,
    151075, 1599, 156839, 198798, 10831, 151248, 151157, 302955, 217236, 3251, 10952, 180627,
    92570, 122072, 135419, 41220, 27802, 145815, 2341, 231457, 146865, 163581, 29710, 23383,
    54732, 172453, 97014, 104985, 142544, 94253, 4870, 112319, 172107, 48152, 142924, 263223,
    207465, 103522, 151123, 154776, 33294, 52412, 116230, 1268, 102362, 52604, 59741, 32795, 3119,
    1686, 154803, 198667, 52668, 1221, 151061, 72416, 60807, 124011, 92507, 96345, 3245, 168928,
    10936, 135355, 124069, 212103, 213482, 53294, 50074, 208055, 145793, 229107, 206625, 86239,
    151567, 51479, 94647, 96127, 152144, 151573, 152172, 97046, 219642, 96423, 169568, 172086,
    182133, 239486, 131659, 3733, 199630, 165861, 278046, 172529, 37443, 122119, 248317, 122630,
    51360, 40806, 123665, 119935, 152419, 21602, 152438, 12473, 152476, 225074, 111835, 97510,
    224952, 72272, 112537, 169458, 156481, 93806, 47321, 27556, 60678, 141324, 151343, 175218,
    142251, 3177, 1750, 156875, 151926, 156727, 151957, 83498, 281590, 61281, 155168, 248255,
    173906, 13025, 204164, 131419, 152057, 76256, 40199, 168464, 198837, 157868, 54634, 116192,
    31854, 55850, 55866, 29686, 100805, 22545, 163852, 91592, 142283, 135879, 30306, 184964,
    86040, 41733, 87236, 78077, 102950, 2668, 155017, 235058, 48134, 206158, 55973, 103340,
    203584, 62304, 117231, 93759, 131892, 239495, 121543, 152351, 147142, 249812, 4234, 36020,
    83761, 213742, 237553, 123248, 91693, 112402, 40954, 152498, 199681, 49025, 30580, 169452,
    71572, 249899, 155337, 112565, 152602, 152617, 248757, 96826, 48711, 327159, 103589, 64673,
    286596, 152758, 256551, 186420, 98232, 259115, 324116, 237415, 14895, 98597, 302221, 42501,
    242584, 254613, 309914, 310982, 179587, 56278, 262058, 304637, 235329, 264235, 193002, 42907,
    42930, 133370, 164631, 248451, 318214, 254822, 274100, 148725, 277724, 286792, 153178, 298227,
    153235, 201258, 271359, 160573, 120955, 265328, 177288, 291340, 170625, 173142, 271369,
    307689, 294679, 314999, 300329, 270174, 7321, 226792, 262465, 89452, 231240, 126788, 50512,
    275318, 57577, 275357, 7569, 326259, 57804, 130724, 153424, 316673, 153497, 155934, 221098,
    255410, 90023, 153548, 153568, 140997, 155974, 273981, 299790, 101897, 90414, 92196, 328892,
    262737, 300376, 294253, 316314, 120201, 153737, 153753, 153786, 282464, 153827, 101557,
    323625]
private theorem eq54 : m48 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [51536, 69884, 8141, 107453, 92692, 198471, 35519, 28839, 120428, 52053, 59001, 82238, 102377,
    171816, 154336, 222161, 52125, 59376, 116338, 95869, 9037, 70620, 144384, 22563, 22945, 53132,
    1448, 110255, 168128, 94374, 91168, 108893, 70911, 203352, 151320, 168720, 85399, 21489,
    189851, 151831, 261078, 53520, 55882, 62094, 138606, 237789, 151693, 100729, 96198, 131127,
    96063, 104211, 28744, 154380, 124175, 166150, 165832, 157759, 95292, 61269, 156941, 94522,
    2207, 26596, 85898, 10651, 85984, 36153, 131629, 157952, 13145, 230844, 54892, 136119, 107803,
    158297, 12114, 169082, 12232, 112453, 41782, 154169, 86090, 219524, 239529, 155452, 314424,
    98667, 34631, 136850, 88711, 250711, 220663, 304750, 322648, 44027, 121128, 211668, 305790,
    271880, 173328, 173357]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [51536, 69884, 8141, 92292, 51616, 20336, 92692, 154035, 70046, 74568, 59082, 93323, 154009,
    35519, 28283, 85273, 59001, 75901, 85119, 228171, 120428, 28839, 222161, 9037, 52125, 95869,
    229195, 9227, 163265, 1448, 198810, 96063, 70620, 63045, 39218, 91168, 102377, 245976, 59992,
    108893, 1143, 198779, 203352, 53132, 85474, 243861, 31940, 85399, 94374, 151445, 211329,
    261078, 30210, 55882, 154791, 22945, 116338, 96198, 131127, 85583, 52773, 28744, 168128,
    228270, 9812, 21489, 71728, 151831, 166150, 157759, 33776, 95292, 141365, 191317, 1807, 23010,
    156941, 94522, 154101, 11842, 55768, 107634, 122529, 85984, 163554, 71507, 54691, 299148,
    138606, 199528, 108941, 230844, 93633, 136119, 219378, 12661, 71164, 41782, 154169, 154186,
    86090, 183768, 41011, 93782, 307579, 105426, 314424, 98667, 42549, 49168, 170341, 267028,
    34631, 250711, 235630, 140444, 265940, 121128, 18023, 305790, 171404, 259188, 173328, 252093]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [203133, 79155, 20106, 59001, 64, 92692, 20868, 136958, 107453, 95822, 253, 212481, 109839,
    8581, 240464, 82238, 59250, 48346, 154336, 234893, 120418, 102377, 198020, 52125, 154643,
    84905, 25529, 48371, 115896, 142170, 29436, 39795, 36705, 170, 9037, 116338, 53132, 198810,
    243861, 231972, 110105, 10800, 4794, 82782, 95869, 39465, 184445, 27673, 1523, 204610, 107563,
    145487, 31940, 110195, 110255, 85399, 124175, 211329, 168161, 156941, 94522, 2207, 4854,
    154944, 71965, 62094, 100825, 237789, 48164, 151693, 100729, 1398, 101686, 1128, 31916, 1292,
    70685, 1155, 237037, 96063, 9801, 154380, 124145, 216276, 41180, 204968, 48608, 291297, 50191,
    1807, 157766, 261582, 83511, 206725, 2144, 10451, 219362, 3519, 96131, 53634, 229314, 33556,
    111330, 11953, 299148, 138574, 36153, 131629, 54892, 158079, 111511, 12138, 105116, 63256,
    53921, 3940, 40711, 266708, 239512, 193506, 186097, 240582, 152481, 229460, 12661, 41782,
    62827, 183768, 86100, 219524, 317118, 280667, 254465, 98667, 186555, 42524, 42857, 236892,
    226223, 209484, 186863, 316608, 50498, 15953, 194033, 164650, 327266, 317636, 220663, 43795,
    283012, 319182, 300923, 252982, 157294, 321138, 300109, 321161, 18160, 173357, 99324, 127565,
    58543]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, -5, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [51536, 69884, 8141, 49439, 92292, 51616, 20106, 70046, 69933, 129784, 92692, 59250, 154009,
    8581, 28283, 64, 154035, 35519, 48346, 240464, 82238, 85273, 222161, 52125, 48371, 120428,
    95822, 95869, 229195, 85474, 110255, 79198, 1481, 39795, 59992, 1128, 163265, 22945, 198810,
    31940, 151445, 211329, 71965, 136119, 74568, 8379, 91168, 108893, 27673, 198779, 1292, 96063,
    20857, 243861, 231972, 71728, 124145, 151831, 166150, 4794, 33776, 2016, 228373, 191317, 1807,
    156941, 261078, 168292, 154101, 11842, 229314, 32026, 299148, 199528, 102090, 93633, 48927,
    219378, 63256, 169647, 147224, 41782, 62827, 154186, 183768, 86100, 239529, 236211, 314424,
    106325, 49168, 88670, 201293, 242932, 250711, 317636, 324448, 43795, 18023, 103790, 287402,
    259188, 173357, 99324]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, -7, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [32, 204276, 27254, 81901, 203133, 25246, 35166, 51554, 79155, 8157, 28283, 64, 198462, 141174,
    8250, 123595, 105, 39190, 224045, 20868, 298, 33218, 120418, 79198, 95822, 109882, 425,
    102570, 59250, 36323, 447, 48371, 91138, 170, 51784, 20418, 109823, 109778, 109763, 76738,
    107453, 136958, 142828, 45691, 25529, 70223, 59138, 51975, 218103, 234893, 95127, 198020,
    59561, 229181, 965, 20959, 156687, 48346, 184445, 240464, 82238, 231186, 47302, 39351, 154643,
    141187, 39465, 8697, 75828, 138166, 51896, 142170, 59550, 8730, 1381, 115859, 36631, 95869,
    52125, 80541, 110195, 9580, 115928, 82782, 700, 21660, 31916, 70685, 96033, 1449, 21273, 1673,
    154826, 60402, 60207, 231972, 110105, 122598, 52795, 85328, 1515, 118211, 47218, 205883,
    224125, 217213, 204610, 237037, 39795, 107563, 49825, 145590, 172455, 191474, 232481, 992,
    60004, 9528, 9668, 154791, 116230, 27673, 1434, 1292, 1523, 228226, 165495, 46205, 1155, 1318,
    1056, 26088, 141226, 3119, 27732, 1599, 154803, 36486, 109981, 104211, 145487, 76984, 3157,
    217236, 33344, 204164, 208055, 1836, 4854, 110805, 48821, 116932, 55850, 55858, 299148,
    137313, 3733, 29839, 37017, 199651, 72829, 97445, 229460, 111728, 225074, 154780, 224146,
    1108, 100729, 52713, 59725, 59741, 1686, 76849, 198874, 96259, 10800, 157683, 155103, 151363,
    173794, 142251, 3177, 157728, 204968, 151881, 2016, 10952, 135355, 281590, 157766, 261582,
    154905, 53398, 29246, 2144, 2207, 61389, 51479, 248293, 163510, 229314, 121488, 205954, 30251,
    111330, 30269, 11953, 138574, 97014, 36153, 157952, 135879, 245452, 141565, 2560, 199860,
    2611, 158079, 111511, 165861, 12232, 3880, 63256, 2803, 266708, 78198, 239512, 5034, 152481,
    319764, 296964, 249971, 141812, 167404, 98048, 219882, 314723, 144379, 164316, 237415, 290944,
    117500, 88380, 42775, 164585, 274100, 164650, 153178, 327266, 283299, 217764, 226695, 220747,
    226737, 288328, 135688, 243127, 38256, 286894, 36062, 177536, 155900, 264688, 273981, 321138,
    68721, 165155, 313900, 300376, 285726, 241807, 173357, 99324, 127565, 58543, 18700]
private theorem eq59 : m48 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, -1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [228146, 20218, 25462, 272306, 28405, 118524, 204541, 75035, 204600, 31878, 31776, 166605,
    184392, 115884, 51991, 8909, 35583, 192715, 207714, 224201, 165433, 93351, 94607, 52618,
    52668, 184600, 117384, 76702, 150862, 45796, 21356, 70658, 8986, 21250, 21414, 84830, 165832,
    155168, 63042, 30196, 241630, 157868, 22571, 163852, 62094, 32041, 184964, 83643, 37489,
    77559, 111674, 194349, 111134, 155302, 26929, 123248, 142325, 97782, 164236, 32148, 226166,
    148725, 283042, 198356]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, -1, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [228146, 20106, 272306, 8277, 81917, 118524, 102554, 92357, 82804, 32877, 28659, 168672, 51991,
    184392, 277991, 102362, 207714, 32795, 32270, 115884, 29436, 93351, 21250, 76270, 204948,
    138216, 52604, 151075, 25757, 52668, 222689, 151926, 155168, 168161, 206625, 86239, 219362,
    1866, 27820, 157868, 36923, 13048, 163852, 62094, 54732, 2464, 86040, 91635, 204901, 155302,
    12490, 123248, 311723, 267143, 43048, 148725, 307689, 283012, 119404, 7321, 303639, 7830]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, -3, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [20218, 25462, 479, 143022, 31878, 70014, 59051, 31776, 8379, 197, 32877, 48403, 115884, 59282,
    31764, 59307, 165433, 8986, 70296, 150862, 94607, 52855, 26071, 207714, 26379, 10894, 22346,
    184600, 224843, 117384, 76702, 45796, 70658, 192715, 1642, 151075, 25757, 21414, 203291, 9852,
    33619, 143775, 3235, 156879, 119847, 155168, 173906, 123903, 30196, 157868, 36923, 13048,
    2464, 83643, 231301, 119897, 111674, 111134, 5050, 12490, 237702, 26929, 142325, 164236,
    282884, 311723, 32148, 286229, 226166, 262156, 130539, 122892, 198356]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, -1, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [20106, 20218, 25462, 479, 320, 143022, 49543, 102554, 8379, 59051, 82804, 32877, 28659, 59282,
    183637, 76781, 31764, 59307, 51991, 165433, 35583, 21676, 184392, 70296, 102362, 8986, 207714,
    52668, 1081, 204801, 224843, 95829, 70658, 192715, 1174, 151075, 25757, 9427, 203291, 60678,
    143775, 156509, 131559, 219362, 76270, 30196, 36923, 13048, 22571, 163852, 2464, 86040, 3898,
    83738, 107685, 119935, 5050, 12490, 204948, 159089, 164238, 282884, 311723, 176374, 262156,
    130539, 7830]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, -3, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [32, 204276, 27250, 20106, 203133, 92292, 25246, 51554, 8157, 28283, 198462, 32270, 64, 91138,
    8223, 81917, 39190, 129784, 8379, 20868, 95822, 277, 59250, 184392, 120418, 102554, 20959,
    298, 79198, 425, 76721, 109763, 136958, 25529, 102570, 45691, 95127, 168672, 51896, 109880,
    198020, 218111, 240464, 170, 234893, 92357, 70223, 76781, 48346, 59138, 183637, 51991, 82238,
    39465, 229195, 108778, 39795, 1605, 85537, 32877, 48371, 115928, 95829, 36631, 28659, 95869,
    82804, 52125, 154780, 21250, 1449, 60207, 9413, 38798, 60004, 102722, 107563, 28752, 243861,
    135327, 33619, 21660, 1381, 118211, 228226, 52604, 1056, 27732, 25757, 22188, 76849, 76984,
    231972, 224201, 85833, 82782, 151123, 95263, 1515, 198779, 31916, 70685, 1174, 59741, 52668,
    102618, 4794, 219362, 51479, 54732, 37019, 278044, 105116, 119935, 12490, 225074, 52795, 992,
    1108, 9528, 9668, 154791, 102362, 1523, 1155, 1599, 10952, 124069, 212103, 156941, 2144,
    204164, 41221, 231457, 4854, 151567, 1866, 55850, 95353, 29710, 299148, 97014, 2464, 124328,
    86040, 2516, 13217, 3692, 4870, 199860, 3733, 111511, 87236, 63256, 72829, 3898, 51360,
    266708, 48164, 239495, 229460, 96244, 138216, 27673, 54254, 217213, 3177, 199145, 216276,
    124003, 204968, 269358, 204987, 151926, 158180, 281590, 1807, 157766, 261582, 203537, 173906,
    2207, 61389, 208055, 131559, 2341, 155266, 248293, 163510, 229314, 71965, 111330, 31854,
    55858, 29686, 11953, 163852, 138574, 296892, 172453, 241393, 36153, 96423, 169568, 266656,
    137313, 131659, 48927, 2611, 158079, 165861, 72087, 102950, 55104, 155017, 48134, 48152, 3971,
    83738, 4192, 51000, 239512, 147142, 249812, 269063, 236162, 109007, 152481, 61751, 204948,
    219787, 214707, 64673, 109105, 324118, 193864, 311723, 280667, 176374, 320094, 15448, 286662,
    304637, 242793, 42773, 6081, 42883, 226223, 133370, 274725, 318214, 325795, 153114, 274100,
    164650, 153178, 298227, 327266, 173142, 321449, 307689, 291157, 285624, 319182, 7321, 279180,
    57418, 317695, 300923, 167643, 262518, 286894, 44240, 326259, 307253, 222831, 119526, 18023,
    273981, 320034, 321138, 300376, 287402, 285726, 241807, 294823, 210625, 173357, 99324]
private theorem eq64 : m48 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, -3, -4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [81901, 228146, 79155, 36323, 150, 70046, 141174, 51590, 224045, 51784, 115884, 253, 118524,
    8697, 32669, 51616, 272306, 94437, 277991, 39834, 107453, 25802, 100213, 108584, 145487,
    122301, 142170, 29436, 45967, 154643, 191160, 110105, 112319, 216441, 225025, 109778, 224135,
    85328, 224125, 59725, 96063, 80541, 154380, 10800, 10936, 155168, 123949, 86239, 154944,
    62094, 94253, 199630, 172543, 235058, 78198, 237415, 236892, 316608, 148725, 314999, 177536,
    58543, 18700]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, -5, -8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 30 m65 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [8141, 228146, 154035, 192661, 70046, 69933, 51616, 51590, 25802, 118524, 59027, 224045, 100213,
    108584, 150853, 39834, 32669, 150, 39218, 59992, 21543, 94437, 108893, 46205, 45967, 96063,
    28610, 191160, 204631, 206714, 225025, 84763, 224135, 52412, 60678, 10800, 104611, 10831,
    48608, 10936, 122072, 261078, 27802, 35705, 241389, 54634, 199545, 104985, 112319, 235058,
    237745, 236211, 152758, 237415, 309914, 56278, 148725, 126788, 275357, 7569, 262543, 153424,
    103790, 259188, 316314]
private theorem eq66 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, -7, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [81901, 79155, 49543, 8250, 36323, 150, 45724, 141174, 70408, 51784, 192661, 8277, 156687, 8697,
    100215, 59051, 20418, 145590, 253, 31764, 33988, 204631, 36699, 107453, 35583, 47218, 205883,
    45967, 145487, 1081, 154643, 21036, 204600, 204801, 447, 85328, 1434, 224125, 203291, 60678,
    141324, 198874, 157728, 123949, 236562, 199545, 2560, 219403, 13284, 216441, 97445, 111728,
    296964, 98048, 325301, 237415, 262156, 236892, 316608, 220747, 177536, 58543, 18700]
private theorem eq67 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, -5, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [81901, 69892, 154035, 79155, 36323, 150, 70046, 51590, 51784, 39218, 192661, 51616, 253, 69933,
    107453, 45724, 100215, 471, 39834, 25802, 8277, 39232, 59992, 33988, 204631, 31764, 33489,
    108893, 45967, 191160, 93647, 112319, 216441, 225025, 447, 52412, 205883, 224125, 39685,
    96063, 28610, 77027, 26373, 151109, 206714, 154380, 104611, 10936, 146743, 155168, 123949,
    94513, 154944, 30196, 199545, 104985, 204801, 2560, 199630, 219403, 13284, 11462, 4387,
    111728, 261863, 6104, 236892, 262543]
private theorem eq68 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, -7, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R08.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,3,-4) (1,1,0) R08.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,1,-4) (1,1,0) R08.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,7,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,5,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,7,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,5,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,3,-4) (1,1,0) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,3,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,1,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,3,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,1,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,1,-4) (1,1,0) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,-1,-4) (1,1,0) R08.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,-3,-4) (1,1,0) R08.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,-1,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,-3,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-1,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-3,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-1,-4) (1,1,0) R08.union m14 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,-5,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,-7,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-5,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-7,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-3,-4) (1,1,0) R08.union m14 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,7,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,5,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,7,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,5,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,3,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,3,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,1,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,3,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,1,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,1,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,7,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,5,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,7,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,5,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,3,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,3,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,1,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,3,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,1,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done43 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,1,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-1,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-3,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,-1,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,-3,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-1,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-5,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-7,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,-5,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,-7,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-3,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,-1,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,-3,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,-1,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,-3,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,-1,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,-5,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,-7,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,-5,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,-7,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done64 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,-3,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 17 29 dirs17 dirs29 (4,0,4) (0,0,-1) (1,1,0) R08.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 17 29 dirs17 dirs29 (4,0,4) (0,0,-1) (1,1,0) R08.union 0 :=
  done0

end Sun273568.Quad.Geo3.R08.NegZ

/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R08Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R08.NegZ
/-- Packed bitset 0 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask0 : Nat := sunMask% [
  "f0f4f800fcf3a0f4f000f7f100fcf88cfcf0f1f6f120f6ffbff7faf8fcf046f5f311f5f15ffdfffcf4ffff",
  "fff001fcf06ff4f090fffffffff091f6f0f0f6fc44f6f380f6f204f6f120f6f89cfef131f7f121f6f33ff7",
  "fa8cfef04cfff200f6f151fff6fcf7f020f6f445feff04f6f4c4fffffffff081fef5f1f4ffffffff88fcf7",
  "f0f6f520f4ffaefeff23f6f524f6f73ff7ff8ffff776f7f720f4f555fdf7fcf4f520f6f509fcfd0ff4f580",
  "fffffffffd81fff8f2fff980fff3a2fff284fff180fff88efff0b1fff3a0fff3bffffa88fff2c4fff2f0ff",
  "f1d1fff6fcfff1bffff081fffffffff080fffffffff181fffff3f5ff55ffff91f5ff11ffff19f5ffddfdff",
  "b1f5ff33f7ffffffff99ffff55f5ff73ffff51fdfffdf5ff35f7ff99fdg20/91f7f0f0f5f800f4fffffff0",
  "80f6f100f4f88cfff021f4f9b8fefbbg11/44f5ff02f4f351fdf6fef4ff20f6f0f1fcfffffff4f0fffffff",
  "ff081f6f8f0f4f931f5f3e4f4f020fff120f4f8acfcg13/37ffffbaafcf164f5f220f4f971fdf6fff4f02f",
  "f6f021fcf220f4f9a0fffffffff0a1f6f0f0f6f800f4fffffff444f6f101f4f88cfcf1f1f4g19/054f5f22",
  "2f6f7f5fdfffef4f020f6f801fcff80f4f080g19/dff11f5f791f5g15/dfdfffffffff1f7f73ff7ff99fdf",
  "755f5g15/df5f731f7fffffff711f5fff9fffffffff791f7f3fbf6ff6ffef7eff6f32ff6fb2bf6fbaffff7",
  "6ff6f3abf6fbbfffffabfef36ff7ffffffff7bfff7fff6f32ffef32ffef32bf6f3bbfffffffff3aff6f4f2",
  "ffff60fff3f0fff02ffff1f0fff8acfff021ffff20ffff7ffffaafffffecfff22ffff171fff6fefff030ff",
  "f021ffff3ffff5b1fffffffff4a3fff0f0f6f800f6f380f4f888fef115fff88ffff321f6f12ff6f33ff7fa",
  "88fcf666f7f200f5f159fffefcf4f02ffef88bfcf000f5f480fffffffff081f6f1f1fdff81fcf3c0fcf0a0",
  "feffffffffccfcf0a1fcfbe0fefbbffffa88fcf0ccfffffffffdd5fff6fcfcf0a0fff199fdf080fefaf1ff",
  "fffffff081fefff0fffff0g11/0ffff10ffffccffffa1ffff28ffff3fffffafffff4cffff00ffff51fffff",
  "cffff20ffff11ffff0fffffa2g21/8f4f5f3f4f4fcfcfef1f4f4f8fefff5f5f5f1f4f6f3fff7fffffff0f4",
  "fdf2f4f4f5f5fdf6fcf4f8f4f6fff5fcf0f4f4f0f4fffffffff1f5f7f0fcf4fcf4f4f3f4f4fffffff3f4f4",
  "f8fcfcfffffff1f4f6fbfff7fafefef0f4f5fffcfcf1f5fdf6fcf4fffffff9fdfcf0f4f4f0f4fffffffff2",
  "f5f6fff1fdffd9fdg14/53f5ffddfdff7bf7ff7ff7fffff7ffddfdff55f7ff51f5ffd1fdfffdfdffffffff",
  "51fdff55f5fff3g10/d1f7f2f2fffaaafef3a2fffffffff326f6faaefef223f6fffffffbbfffffaafef366",
  "fffaaafefbfbfff6fef6f73ff7f223fef2f2f6g13/3affffff2f4fc66fcf3a6f4f023fff122f4f9bffdf02",
  "3f4f122fff33ff7faaafcfffffff676f4fffffff6fef6f0a2fefaabfef022f4g13/8abfff0f0f4f808f4ff",
  "fffff000f6f700f4f88cfdf061f4f5f0f6f33ff7ff88fcf045ffff48f4f373fffefcfcf834f6f1fffcf000",
  "f4f080fffffffff4cff6f3f3f7fe66f6fffffff2a2f6fffffffaaefef233f6fb22fff33ff7fbaffef266f7",
  "faaafff373fff6fef7fa22f6fffffffa6ff6f2f2fffffffffaebfff0f4fcf88ffdfffffff004fef144fdf8",
  "8cfcf025fcf326fef33ffffa8cfef05cfdf204fcf155fdfefcfcf824fef1f5fdf204fef6f4fffffffff085",
  "fefff0f4f888fcff91f5f820fffd51f5fdbdfdf921f4f933f7fbbffffa88fff844f5fa00f5f9f1fdfefcff",
  "f825f6ff11fdfffffff888fffffffff8a1f6f7f7fff989fff381fff185fff101fff98ffff169fff565ffff",
  "3ffffbabfff145fff301fff15ffff7fdfff9a9fff11ffff121fff1c1fffffffffbc1fff8f8fef9d9fffb88",
  "fefffffffd88fef88efff8a9fff9a8fffbbffffaf8feffccfffe88feg13/8a8fef889fef898fefaaafffff",
  "ffffa89fef1f4f6fde4f6f385f6ffd4f6f1a4fefffffff3a7f6f1a4f6f3bff7fb8efef1c4f7f785f6f5d5f",
  "ff7fcf6f1a6fff185fef184f6f98g16/0f0fffcfcf5g13/110f4f8bcfcf2f1f4f3f0f6f33ff7fa98fcf076",
  "f5f218f4f9dffdf6fef6f030f6fffffff130fcg13/2bff6f2f0f4faf4f4fbf0f4fef0f6f3fff4fafefefff",
  "9f4f3f0fff3fff7fbf8fcfaf4f5f2f8f4fffffffefcfcf2f0fff2f1fcf2f0f4f3f0fffffffff2fbfefffff",
  "fff45f4f7e6f6f54cf6f544f4fdccfdf567f4ff66f6f77ff7ffcefcfdccfdf75ff5f55dfdf7fdf4f56ff6f",
  "dcffcf544f4ffe6fffffffff7c5f6f0f8f4ff01f4f3a0f5f400fff100f6ff8cfcf021f5g13/aaafef045f5",
  "f200fff151fdf6fcf4f8effef001fcffffffff80fffffffff881f6f"]

/-- Packed bitset 1 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask1 : Nat := sunMask% [
  "f0f4f800f4f380f4f000f7f100f4f88cfcf0f1f4f120f6ff3ff7faf8fcf044f5f311f5f15ffdfffcf4ffff",
  "fff001fcf00ff4f090fffffffff091f6f0f0f6fc44f6f380f6f000f6f100f6f89cfef131f7f121f6f33ff7",
  "fa88fef044fff200f6f151fff6fcf7f020f6f445feff00f6f4c4fffffffff081f6f5f1f4ffffffff88fcf5",
  "f0f6f500f4ffaefeff23f6f520f6f73ff7ff8ffff776f7f700f4f555fdf7fcf4f520f6f501fcf50ff4f580",
  "fffffffff581fff0f0fff880fff3a2fff080fff180fff88cfff0b1fff1a0fff3bffffa88fff0c4fff2f0ff",
  "f1d1fff6fcfff1bffff081fffffffff080fffffffff181fffff1f5ff55ffff91f5ff11f7ff11f5ff9dfdff",
  "31f5ff31f7ffffffff99ffff55f5ff33ffff51fdfffdf5ff31f7ff99fdg20/91f7f0f0f5f800f4fffffff0",
  "00f6f100f4f88cfff021f4f9b8fefbbg11/44f5ff00f4f151fdf6fcf4ff20f6f0f1fcfffffff0f0fffffff",
  "ff081f6f0f0f4f931f5f3a0f4f020fff120f4f8acfcg13/33ff7faa8fcf064f5f220f4f171fdf6fff4f02f",
  "f6f021fcf020f4f1a0fffffffff0a1f6f0f0f4f800f4fffffff444f6f101f4f88cfcf0f1f4g19/054f5f22",
  "2f6f5f5fdfffcf4f020f6f001fcff00f4f080g17/9fdff11f5f791f5g15/dfdfffffffff1f7f73ff7ff99f",
  "df755f5g13/7fdf5f731f7fffffff711f5fff9fffffffff791f7f3fbf6ff6ff6f7eff6f32ff6f32bf6fbaf",
  "fff76ff6f32bf6fbbfffffabfef36ff7ffffffff7bfff7fff6f32bf6f32ffef32bf6f3bbfffffffff3aff6",
  "f0f0ffff20fff3f0fff02ffff1f0fff8acfff021ffff20ffff3ffffaafffffecfff22ffff171fff6fcfff0",
  "30fff021ffff3ffff1b1fffffffff0a1fff0f0f4f800f4f380f4f888fef111fff88ffff021f4f12ff6f33f",
  "f7fa88fcf266f7f200f5f151fdf6fcf4f02ff6f889fcf000f5f080fffffffff081f6f1f1fdff81fcf380fc",
  "f080feffffffffccfcf0a1fcf1a0fef3bffffa88fcf0c4fffffffff5d5fdf6fcfcf0a0fff191fdf080fcf0",
  "f1fffffffff081fefff0fffff0g11/0ffff10ffffccffff21ffff20ffff3fffff8fffff44ffff00ffff51f",
  "ffffcffff20ffff11ffff0fffffa2g21/8f4f5f3f4f4f8fcfef1f4f4f8fcfff1f5f5f1f4f6f3fff7ffffff",
  "f0f4f5f2f4f4f1f5fdf6fcf4f0f4f6fff5fcf0f4f4f0f4fffffffff1f5f7f0f4f4fcf4f4f3f4f4fffffff1",
  "f4f4f8fcfcfffffff1f4f6f3fff7fafefef0f4f5fffcfcf1f5fdf6fcf4fffffff8fdfcf0f4f4f0f4ffffff",
  "fff0f5f6fff1f5ffd9fdfffff7ffffffff51f5ffddfdff73f7ff7ff7fffff7ffd9fdff55f5ff51f5ff51fd",
  "fffdfdffffffff51fdff51f5fff3g10/d1f7f2f2fffaaafef3a2fffffffff322f6faaefef223f6fffffffb",
  "bfffffaafef266f7faaafefbfbfff6fef6f33ff7f223fef2f2f6g13/3affffff2f4fc66f4f3a2f4f023fff",
  "122f4f9bffdf023f4f122fff33ff7faaafcfffffff676f4fffffff6fef6f022f6faabfef022f4g13/8abff",
  "f0f0f4f800f4fffffff000f6f100f4f88cfdf021f4f1f0f6f33ff7ff88fcf045ffff00f4f373fffefcfcf0",
  "30f6f0fffcf000f4f080fffffffff4cff6f3f3f7fe66f6fffffff222f6fffffffaaefef233f6f322fff33f",
  "f7faaffef266f7f222fff373fff6fef7f222f6fffffff22ff6f2f2fffffffff2a3fff0f4fcf80ffdffffff",
  "f004fef104fdf88cfcf025fcf326fef33ffffa8cfcf054fdf204fcf155fdfefcfcf024fef1f5fdf004fcf0",
  "f4fffffffff085fefff0f4f888fcfb91f5f800fff911f5f99dfdf821f4f931f7fbbffffa88fff844f5fa00",
  "f5f9f1fdfefcfff821f6ff11fdfffffff888fffffffff881f6f7f7fff989fff381fff101fff101fff98dff",
  "f121fff565ffff3ffffbabfff145fff301fff15ffff7fdfff9a9fff11ffff101fff181fffffffff181fff8",
  "f8fef999fffb88fefffffff988fef88cfff8a9fff9a8fffbbffffaf8feffccfffa88feg13/8a8fef889fef",
  "898fefaaafffffffff889fef1f4f6fdc4f6f385f6ffd4f6f184f6fffdfff3a7f6f1a4f6f3bff7fb8cfef1c",
  "4f7f385f6f1d5fff7fcf6f1a4fff185fef184f6f18g16/0f0fffcf4f5g13/110f4f89cfcf0f1f4f1f0f6f3",
  "3ff7fa98fcf054f5f210f4f9dffdf6fef6f030f6fffffff110f4g13/2bff6f2f0f4faf0f4f3f0f4f2f0f6f",
  "3fff4fafefefff1f4f3f0fff3fff7faf8fcf2f4f5f2f0f4fffffffefcfcf2f0f7f2f1fcf2f0f4f3f0fffff",
  "ffff2f3f6fffffffd45f4f7e6f6f544f6f544f4fdccfdf565f4ff66f6f77ff7ffccfcfdccfdf75ff5f555f",
  "df7fdf4f56ff6fdcffcf544f4f7e6fffffffff5c5f6f0f0f4ff01f4f380f5f000fff100f4ff8cfcf021f5g",
  "13/aaafef045f5f200fff151fdf6fcf4f8affef001fcffffffff80fffffffff081f6f"]

/-- Packed bitset 2 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask2 : Nat := sunMask% [
  "ffffffa3ffefffffff733fff7f6fefefefefbf3g13/7fbfafffa76ffff77ffff7ffffffefefffffffaf7ff",
  "fb7ffefbbeg11/3f6fffffffeg17/1f4fffdfdfff3b1fffbb9fffffffffeddfff8dcfffff7fff5d1fffffe",
  "fffef8fffcddfffff4ffffddg11/dg21/7f5fff5f5f5fffffffff7f7fdfdfff7fff7fffffffff7f7fff7f7",
  "f5d5fff7fdf7ffffffffddfffddff7g26/bg10/7ddfff9bcfffffffff0b1ffffb8fff3bffffad8fffad4ff",
  "fff6fff3d9fff6fefff3fffff1g11/bddfffffffff1g18/bff7ff99fffffff7ffddfffff1f7ffbbg11/dff",
  "ff55f7ff7fffffd9fffffff7fffdffffdg24/5f7fffffffe7ff6g19/cfffff47ff4fffffeg17/7ff7ff7f7",
  "7ffffffff7fffffff4fffeg19/5fff7fffffffbfff7f3fff7f3f3fff3f6f7feg17/3fffffbfafffbf7f7fe",
  "fefffbfbfff6fff7fffffff2f3fffafefffbfefffffffff3f3g27/b9dfdffdffdfffbg21/bfeg11/dfffff",
  "efffaf8fffaddffff9cfffbdg23/bff7g33/dfff7fff7ffddffffddf7g15/dfff7f9g10/95f7fffdffffff",
  "fff7f1f7g13/7fff7fffffffbfff7fffffff7fff7g15/bg27/3g11/3fff7fbg11/3fff7ffffffff7ffff3f",
  "bg11/7fffefffffabbg15/eg12/7ffffffbfff6fffff6fbffff73g21/7g11/a7ff6fffffffd99fff195fff",
  "eg23/ed8fdfe76f7fe76f7fffffffefcfef2fffff9dbfff555f7fffeg27/3fbfffbfbg11/efeg13/bfffff",
  "afafffafeg11/7fffffefefafafffffbfff2fffeg13/7f7feg127/afff7fff7f7fdfdfff9f7f7fdfefffdf",
  "5f7f9fcfefbfff7fffffffff4fffffffffdfffffffdf7fafffffff5fff8fcfffbfdfffffffff9f5f7g146/",
  "dffdfffffdff7ff7g11/7ffdffffff7f7g27/5ffff55f7g15/7f7g13/bbag11/efffffffffabbg17/afffb",
  "g13/bfffefffefffffffafbg34/7g16/7f7f7fdfffdf533f5fdfbfffffff7fffffdfffffffff7g17/bffff",
  "fffff537g15/dfbg10/7ff6ffffffff11ffff94f4ffffffff71f5fff8feffbfffffd8fdffffffff7effff7",
  "g12/cfffffffeff56feff9cg13/6fffffffe7ff6fffffff3b3g15/233fffbbefffbbffffbfffffa76f7fef",
  "ffff373fff6fef7fafag27/bfbg21/ddffff5f6fffdg13/efff7fffffeffffffdefffefffffdf7g21/6def",
  "ffffefffffffff5g19/3fffff3fffff7g11/3g15/efafffff6fffef6fffff3fffefefffefffffff3g11/eg",
  "11/3fffffffffbfffffff3fff1f5fff1f5fffdfffff5fffffdfdg15/9f5fffff7g11/dfffffdfff1fffff1",
  "fdfffbfdg21/bfffffffefffffffffd9ffffcdefffbbbfffff9fffbfffffffdffffdcfffffeg15/efcffff",
  "fffff89cfefbbeg11/dfeg11/6f3f7f7fff5fff3f6fefffffff7f7f6fbfefef7fff7fbfefffffcfffff7f7",
  "f7f5fff7fffffbfefffff5fefffffffbg27/7g13/3b7f7fffffff3f3f7fbfbfff33ffffbfbfffb77f7ff7f",
  "f7g25/377g15/3fff7g11/7fbf2f7g11/5fffefffffbf5fbf8g11/efffbfefffffeg17/8fffbfffffbfeff",
  "fbfcfffffffff7g15/7g13/7f6f6fddcfff57ff7fffefeffffffffdeg15/7fdfffffdf6f7fffffddffffd5",
  "ffefffefffffffff7g12/7ff6f7f7f7f5f5fffff4f6fffffff575g17/efffd57f7fffffff755g15/55dfef",
  "fffffffdcg15/"]

/-- Packed bitset 3 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask3 : Nat := sunMask% [
  "ffffffa3ffefffffff733fff7f6fefefefefbf3g13/7fbfafffa76ffff77ffff7ffffffefefffffffaf7ff",
  "fb7ffefbbeg11/3f6fffffffefffff7g11/1f4fffdfdfff3b1fffbb9fffffffffeddfff8dcfffff7fff5d1",
  "fffffefffef8fffcddfffff4ffffddg11/dg21/7f5fff5f5f5fffffffff7f7fdfdfff7fff7fffffffff7f7",
  "fff7f7f5d5fff7fdf7ffffffffddfffddff7g26/bg10/7ddfff9bcfffffffff0b1ffffb8fff3bffffad8ff",
  "fad4fffff6fff3d9fff6fefff3fffff1g11/bddfffffffff1g18/bff7ff99fffffff7ffddfffff1f7ffbbg",
  "11/dffff55f7ff7fffffd9fffffff7fffdffffdg24/5f7fffffffe7ff6g19/cfffff47ff4fffffeg17/7ff",
  "7ff7f77ffffffff7fffffff4fffeg19/5fff7fffffffbfff7f3fff7f3f3fff3f6f7feg17/3fffffbfafffb",
  "f7f7fefefffbfbfff6fff7fffffff2f3fffafefffbfefffffffff3f3g27/b9dfdffdffdfffbg21/bfeg11/",
  "dfffffefffaf8fffaddffff9cfffbdg23/bff7g33/dfff7fff7ffddffffddf7g15/dfff7f9g10/95f7fffd",
  "fffffffff7f1f7g13/7fff7fffffffbfff7fffffff7fff7g15/bg27/3g11/3fff7fbg11/3fff7ffffffff7",
  "ffff3fbg11/7fffefffffabbg15/eg12/7ffffffbfff6fffff6fbffff73g21/7g11/a7ff6fffffffd99fff",
  "195fffeg23/ed8fdfe76f7fe76f7fffffffefcfef2fffff9dbfff555f7fffeg27/3fbfffbfbg11/efeg13/",
  "bfffffafafffafeg11/7fffffefefafafffffbfff2fffeg13/7f7feg127/afff7fff7f7fdfdfff9f7f7fdf",
  "efffdf5f7f9fcfefbfff7fffffffff4fffffffffdfffffffdf7fafffffff5fff8fcfffbfdfffffffff9f5f",
  "7g146/dffdfffffdff7ff7g11/7ffdffffff7f7g27/5ffff55f7g15/7f7g13/bbag11/efffffffffabbg17",
  "/afffbg13/bfffefffefffffffafbg34/7g16/7f7f7fdfffdf533f5fdfbfffffff7fffffdfffffffff7g17",
  "/bfffffffff537g15/dfbg10/7ff6ffffffff11ffff94f4ffffffff71f5fff8feffbfffffd8fdffffffff7",
  "effff7g12/cfffffffeff56feff9cg13/6fffffffe7ff6fffffff3b3g15/233fffbbefffbbffffbfffffa7",
  "6f7fefffff373fff6fef7fafag27/bfbg21/5dffff5f6fffdg13/efff7fffffeffffffdefffefffffdf7g2",
  "1/6defffffefffffffff5g19/3fffff3fffff7g11/3g15/efafffff6fffef6fffff3fffefefffefffffff3",
  "g11/eg11/3fffffffffbfffffff3fff1f5fff1f5fffdfffff5fffffdfdg15/9f5fffff7g11/dfffffdfff1",
  "fffff1fdfffbfdg21/bfffffffefffffffffd9ffffcdefffbbbfffff9fffbfffffffdffffdcfffffeg15/e",
  "fcfffffffff89cfefbbeg11/dfeg11/6f3f7f7fff5fff3f6fefffffff7f7f6fbfefef7fff7fbfefffffcff",
  "fff7f7f7f5fff7fffffbfefffff5fefffffffbg27/7g13/3b7f7fffffff3f3f7fbfbfff33ffffbfbfffb77",
  "f7ff7ff7g25/377g15/3fff7g11/7fbf2f7g11/5fffefffffbf5fbf8g11/efffbfefffffeg17/8fffbffff",
  "fbfefffbfcfffffffff7g15/7g13/7f6f6fddcfff57ff7fffefeffffffffdeg15/7fdfffffdf6f7fffffdd",
  "ffffd5ffefffefffffffff7g12/7ff6f7f7f7f5f5fffff4f6fffffff575g17/efffd57f7fffffff755g15/",
  "55dfeffffffffdcg15/"]

/-- Packed bitset 4 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask4 : Nat := sunMask% [
  "ffffffafffefffffff7f7g11/efefbf7g43/efffffffaf7fffffffffbg23/eg23/dfdfffff1fffbf9g15/e",
  "fffffff7ffffd1fffffefffef8fffefffffff6fffffdg33/7f7g17/7fffdfdfff7g24/d5fff7g59/7fdg15",
  "/0f1fffffcfff3g19/7fffff9fff6fffff3fffffbg11/bfdg35/bg17/1g35/9g11/dg43/eg115/bfffff3f",
  "ffff3f3fffffffffeg17/3g17/efefffffbfff6g19/efffffeg46/dffdg49/afcfffaffffffdefffbg65/7",
  "g31/dfff7f9g10/d7g33/7g71/3g17/bg31/bg15/efffffafbg35/bfff6fffffffbfffffbg45/ddg10/eg2",
  "9/efffffef6fffffffffefefef2fffffbfbffffd7fffffeg27/3fbfffbfbg11/efeg39/7fffffefffffaff",
  "fffbg153/afffffff7fffffdfffffffffdfefffdf5fffffcfffbg31/dfffafffffff7fffffefffbg171/dg",
  "57/7ffffd7g57/eg41/efffeg67/dfffdfdfffdg98/d1g17/1fdfff8feg39/dfffffffefffffffffdg21/e",
  "fffeg33/eg35/efffeg54/dg10/dg13/eg21/efffffff7g22/defffffeg141/bfffffffbfff1g11/dfffff",
  "5fffffffdg23/7g11/dfffffffff3g11/bfdg29/eg15/cfefffffbfffff9g23/eg15/eg13/eg31/eg37/7g",
  "29/7fffffbfffffffffefffffffbg53/3f3fffffbfff3g49/7g33/bfbg25/dfbf9g45/bg11/bg147/ef7f7",
  "fff5f5g15/5f5g51/7g29/"]

/-- Packed bitset 5 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask5 : Nat := sunMask% [
  "ffffffa7g10/777fff7f7fffffefefbg17/bfeg16/7ffffffefefffffffaf7fffffffffbg13/7f7fffffff",
  "eg17/3f5g11/1fffbf9g15/efffffff7fff7d1fffffffffef8fffeddfffff6fffffdg11/dg21/7f7fff5f7",
  "f5fffffffff7fffdfffff7fff7g11/7fff7f7f5d7g16/dfffffdff7g37/7fffffbg11/0f1fffffcfff3fff",
  "ffaf8g11/7fff3f9fff6fffff3fffffbg11/bfdfffffffff1g21/7g11/7ffddfffff1fffffbg11/dffff7f",
  "f7g21/dffffdg26/7fffffffefff6g19/efffff47g26/7fffff7f77g16/dg23/5fff7fffffffbfffff3fff",
  "ff3f3fffff7fffeg17/3fffffbfafffffffffefefffbfbfff6g25/efffffffffbf3g27/bddfdfffffdfffb",
  "g45/bf9ffffddffffdffffbg27/7g33/dfff7fffffffdfffffff7g15/dfff7f9g10/d7f7g13/7f1f7g17/7",
  "fffffffbfff7fffffff7g47/3g17/bg15/7g15/bg15/efffffafbg15/eg19/bfff6fffffffbfffffbg21/7",
  "g12/7ff6g13/9d5fffeg23/ed8fdfefff7fef7f7g13/bfffff9dbffff57f7g33/bfffffbg11/efeg21/ag1",
  "7/7fffffefefffffffffbfffffffeg15/7feg127/afff7g13/9f7fffdfeg11/cfefbfff7g19/dfffffffdf",
  "ffafffffff5fffffefffbfdfffffffff9f5f7g146/dffdfffffdg17/7ffdffffffff7g27/5ffff57f7g55/",
  "eg41/efffeg63/7f7fdfffdfdf3fdfffbfffffff7fffffdfffffffff7g17/bg11/7g15/dfbg10/7ff6ffff",
  "ffff73fffff7g10/73fffffbfefffffffffag11/effff7g12/eg11/7fffffeg13/7fffffffefffeg25/eg2",
  "3/efffffeg13/efffeg61/7g21/7g25/7g22/defffffefffffffff7g139/bfffffffff1fdfffffffff5fff",
  "ffffdg23/7g11/dfffffffff1g11/bfdg21/bg17/dfffffdfefffbfbfffff9g11/dg11/eg15/eg13/efefb",
  "g13/dfeg11/efbg11/bg15/eg13/bg29/bfffffffffefffffffbg27/7g13/7f7f7fffffff7f7fffffffff7",
  "7g47/77g15/7fff7g11/7fbfag13/7fffefffffffdfbfag11/eg11/eg17/8fffbfffffffefffbfcg25/7g1",
  "3/7f7f7fddcfff7fffffffeg10/deg17/dfffffdfef7fffffdffffff5ffefffefffffffff7g12/7ff6f7f7",
  "f7fff7fffffff7fffffff5f7g17/eg15/757g15/55ffeffffffffdg16/"]

/-- Packed bitset 6 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask6 : Nat := sunMask% [
  "ffffffaf6fffffafffbf3fff5f6fffafffff0g17/bf8g11/dfff5fffffffcfffffffff1f1fff0fffff9f5g",
  "11/1g10/e6ffffe6g11/6g10/b5ffffa9g10/ccfffffcffffc4ffffd1g10/a0ffffc5fffff6ffffe4g10/b",
  "1g17/efffff7f7f7f6f7fffffffff7f7fffffff7fff7fffffff7f6f7fff6f5f5d7fff7fffdfdfefff5dffd",
  "fddg18/7fffffffffbbg10/bbffffbaefffafffff8bdffffa8fffbfffffefcfffeeefffffdfff9d9fffefd",
  "fff9bffffaf9fffffffff9d9fffffffff99g17/bg11/5ff5ffdffdffb5f7ffbbg10/ddffff5df7g17/dfff",
  "fffffd9fdg20/93f7fffffffe66f7fffffffff7fff747f5feeffff46ffffdfcg16/76f7fff6f5f775g11/4",
  "fff4f5fdfffffff5f4fffffffff7f7f7ffffffff77f7f7eff7ff77fff566f5feeg16/77ffffffefdf575f5",
  "feecfffdfdfff6fffdg13/7f7ffffe6fffffffffdf5f7fffffffb37g10/77f7f117f5fbdffdf1f5f7g19/7",
  "7ff7fffffff7fdfffffffdf57dffff51fdfff7fff393g27/7f7g29/dfff77ff7fff9fdf75df5g15/dfff77",
  "1g10/57fffff9fffffffff7d1f7ffffffff6fffffeff7fb3ff7fb2ff7fffffff76ff7ffabfffbffffffebf",
  "ff76ff7ffffffff7ffff7fffff32ffff76ffff76ffff3bbg10/bff7fffffffffefff3f2fffb3ffff1f6fff",
  "bfffffbbg16/bfffffffdfffffffffbfbfff7fefff139fffff9fffffffff5b1fffffffff5bbg10/66f7fba",
  "3fffffffffb37fffbeg17/7ffffbc8fdffe6f7ffc5f5g13/92ffff9dbfdfd57g15/999g16/e2fffff3g10/",
  "efffffb7fffffag16/eeg11/7fffffeffffb3fffffbffffaffffff3g10/b3g11/7g16/36ffffefffffbg11",
  "/3g11/eeffffe6ffff73fffffeffff66fffff3ffff3fffffe6g21/af6f7f3f6f7fffffff1f7fffbg11/9fc",
  "fff3g11/5f5fffffffff5fffff7fdfff8f5fffff5fff4f6fff3f4fffffffff1f5f7fffffffffefffffeg41",
  "/efffcfcfffffcfffdfdg15/dfdfffcfefffdfdg11/dg28/dffdffdffdff7ff7g11/7ffddfffff7f7ffd5f",
  "5fff3g22/57fffff3g10/d1f7g13/beafffffffff326f7faeffff337fffffffffbbfffffeafff776ffffff",
  "fffbfbfff6fefff77g10/2feg28/77fffff7ffff37fffd37fffffffffd37fffdfbg11/bg11/7g16/bfffff",
  "fbfffd3g16/dbbg11/eg10/3bffff36g10/77fffffaffffbffffffag11/effff7ffffffefffffeg10/36ff",
  "fff6g21/e66f7fffffffbb3f7g13/237f7fbbffff3bffffbeffff66ff7feeffff373fffefefffaa2g15/7f",
  "7fffffffffbfbg21/b3ffffb4ffffafffffa3ffffbbffff37g10/65cffffddfff355fffffffffa24fff3f5",
  "fff206fff7f5fffffffff395g130/afffffa3fffff7fff58ffffbfffff5effffdedffffbfffffeffff5c5f",
  "fffe5fff1dffffffdfff9a9fff1dffffda7fff1c1g21/bffffffeg10/dbefffbfffff9bffff9b8g11/9fff",
  "fecffffecg15/8a9fffffffff8befffbaag23/efffbg11/9feg15/9fcfffffffffbfefffffcfffffdfffdf",
  "dfffffcfff9fefff9fdfffbfeg31/7g13/317f5fbfffdf3f5f5fbf9fff33ff7ffddfdfdf7f5ffddfdf9dg2",
  "2/937g15/3bff7g11/7fff2f7fff3f7fffff7fffffffffdf5fffafffffff7fffafffff4f5fffcf7fffffff",
  "ffcfdfff0fffffffdfff6fffff0g11/bg11/7f7f7f7f7fffffff777f7ffdffdfff7f5g14/dffdffffffffd",
  "ff5f5ddfff7fdfdf57ffffdfffff55ffffff7fffffffff7fff7ffffffff67f7f7e6f7fff7fff566f7ffcff",
  "df567f5g14/eefffdcffdfffffff557fffffefdfdeffff54ffdffffffffcg16/"]

/-- Packed bitset 7 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask7 : Nat := sunMask% [
  "ffffffag11/bf7fff7f7fffffffffag17/bfeg15/7fffffffefffffffff3f7fffffffffbg13/7g29/7g11/",
  "5fffff9g10/dcfffffcfffff7ffffd1g11/8ffffddfffff7fffffcg11/9g23/7fff7f7f7fffffffff7ffff",
  "fffff7fff7fffffffff6f7fff6f7f5d7g15/5dffffddg40/bfffffbg11/8fdfffff8fffbfffffefcfffffe",
  "fffffffffbf9fffefffff9fffffag11/bfdfffffffff9g33/7ffdffffff5fffffbg11/dffff5df7g53/7ff",
  "fffffefff7g14/dff5fefffff47g26/7fffff7f77g16/cfffdg19/7fff7g11/7f7fff7fff7fff5f7f5feg1",
  "7/7fffffffefdfdf7f5fefefffdfdfff6g17/7fffffffefffffffffdf5f7g25/9dffdfffffdf9fdg35/dff",
  "fffffffdfdffffddfdfffffffbdg28/7f7g29/dfff77ff7fffdffff5df5g15/dfff7f9g11/7g15/7f1f7g1",
  "7/7fbfffffbfff7fffffff7g27/7g25/7fffff7fffffbg15/7g13/3fafffffffff1g11/bg25/dg11/bfff7",
  "fefff1f9fffff9g11/dfffffffff5g12/7ff7g15/7g28/d8fdfff6f7fff7f7g13/d7ffff9dbfdfd57g15/9",
  "f9g17/3fffffbg41/eg11/7fffffeg11/bg23/7g129/ag17/9g19/cfffbg11/df5fffffffffdfffffffdff",
  "f8fdfffff5fffcfefffbfdfffffffff9f5f7g146/dffdffdffdff7g14/7ffdffffff7f7fffff7g26/57g17",
  "/bg33/eg115/7fffffffffdf7fffdfbg23/7g27/dg17/dfbg22/7bfffff7g10/77fffffbg11/ag11/effff",
  "7g12/eg11/7fffffeg183/7g12/deg10/d7fffffffffefefffffffff6d6g15/7g139/bfffffffff7dg10/7",
  "fffffffdg16/d5fffff7g11/dfffffdfff3dffffff7fffbddg21/bg29/bfffffff9g11/dfffffcfffffeg1",
  "5/8g13/efffbfeg27/bg11/bg29/bfefffffcg11/dfffffffffbfefffffdg37/7g13/7f7f7fffffff7f7ff",
  "fffffff77ff7fffffffff7f7g32/77g15/7fff7g11/7fffag13/7g11/dfffafffffff7fffefffffcfdfffe",
  "g17/8g11/6fffffcg11/bg13/7g13/7f7f7ffdg23/dg18/dfff7fdfff57ffffdfffffd5g16/7g12/7ff7f7",
  "f7f7fff7g10/dffdf5f7g17/efffddffdfffffff557fffffffffdfffff55ffdffffffffdg16/"]

/-- Packed bitset 8 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask8 : Nat := sunMask% [
  "ffffffeg11/bfffff7g11/bg17/bg17/7g17/bg36/eg29/bfffffag23/eg17/bg29/bg26/7f7fff7g19/7f",
  "ff7g17/7f5dffff7fffdg13/ddg28/bbg10/bffffffeg10/bbfffffaffffbg12/eg10/bdffffefffffbbff",
  "ffag11/bdg10/bbg17/bg14/5ffdffdffffffffbg17/dg20/dg32/9ff7g25/7cffdfffffffceg32/7f77g1",
  "6/4g11/5g11/7fff7g13/7fff7fffffff5fff5feg17/7fffffffffdg13/dfffff6fffdg31/dfff7fffffff",
  "b3g16/5dff5fffffff9g35/7fffffffffdffffffffdg11/9g28/7g35/77ff7ffffffffdffdg19/77g28/7d",
  "ff7g19/bg71/7g11/3g29/3fffffbfffff5g11/bg35/bfffff7fffff1g186/efffffbg23/eg35/ag17/bg1",
  "30/ag17/5g23/3g11/dg11/dfffff7fffff8g11/efffff7g11/1fff7g146/dfffffdg65/5g17/dg263/7g5",
  "3/7g184/bg11/efffffag11/3g11/eg11/3dg10/eg12/affff7g11/bbg131/afffffbg10/7cg17/efffffb",
  "g11/cg10/3dg10/bffffffdfffffafffffcg160/dg47/dg11/dg45/7g13/7dff7fffffdfffffdfffffff77",
  "ff7g44/7g16/7fff7g11/7g17/7g11/dg11/7g11/dg17/dg47/7f7fff7g14/dffdfffffdg17/dg13/ddfff",
  "f7fffdf57ffffdfffffd5g16/7fff7ffffffffeff7fffff7g14/effffffffdg19/dcffdfffffff55ffffff",
  "ffdfdfffff55g28/"]

/-- Packed bitset 9 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask9 : Nat := sunMask% [
  "84ff90c4ffd462ffb384ff94f0ff902cff9013ff9108ff9110fff308ff90ccffdf2affb3ffffff20ffb40f",
  "ff9131fff180ff9011ffb554fff4f9ffd304ff30f0ff9422ff3384ff90f0ff10acff1002ff3000ffd010ff",
  "594cff54efffdffaff32ffffff60ff9490ff1f60fff0ffffff00ff3454ff7fffff13g16/77ffffd4ffff7f",
  "6dff544fff54ffffff5dff55ffffffcdffdf6fff76ffffff6dffd44dff54fffff6cdffd4g16/578eff9e9d",
  "ff9faeffffacff9efcff9ebdff9f9fffbf8cff9f9cffdfffffffeeffffafffbeffffffacff9f8cff9eecff",
  "fe8cffbf8cffbfdffffefdff9f84ff10ffffffa2ff33fffffff2ff10bcff11c6ff5480fff094ff5188ff10",
  "dcffffaeff3affffffa0ff9488ff10a6fff080ff9f80ff34d6ff74f9ff1f04ff14f4ff1422ff33fffffff0",
  "ff90ffffff02ff1011ff9150ff5188ff98g24/2fff1020fff080ff9002ff34fdff75ffff1b4fff56efff54",
  "7fff77cfffdcffff5c6fff545ffff54ffff45fff55dffffcffffff6ffff6ffffff6fffd4g12/cfffd56fff",
  "765fff74ffff5704ff1080ff1422fff3e6ffb2f0ff50ffffff02ff1020ff901fff510fff18eeg16/20ff94",
  "fffffff1fff08fff90f0ff345cff74f9ff1b85ff108fff9cafffbb85ff91f5ff142fff32fffffffdff90dd",
  "ffd98dff10cdffdf2g11/27fff407ff1f25fff085ff9005ff3655ff75fdff1324fff0e0fff422fffbacfff",
  "0f2fff8acfff826fff028fff138fff1f8fff0ecffff2afff2ffffff24fff4ffffff20fff0e4ffff20fff47",
  "4fff4f9fff35fff5cdfffde7fff77dfffdfffff74ffffff7fff76ffffff5fffd55fff54ffffdf7fff77fff",
  "fff7fffd45fff55fffffcffffff5fff747fff74ffff778cff9988ff9caaffbbfffffff8fff8acfff8aaffb",
  "affffff9cfff9aaffbaeeffffafffbaffffffacfffff8ff98ffffffcdffdf88ffbcfefffef9ff9bf4ff11f",
  "5ff55f2fffbf4ff91fffffffcff11f2ff51f3ffb3f0ff71f8ff11fcffdg14/4ffd5f0ff11f0fff1f2ff91f",
  "fff35f5ff75f9ff13fcff11fffffff2ff33f4ff91f0ff13fcff11f3ff11fffffff0ff51ffff33feffdffaf",
  "fbbfffffff8ff95f0ff11f0fff1fffffff6ff37f4ff75f9ff13ffffffa0ff343fff33beffb0f4ff743cff3",
  "02fff34a0ffb030fff3ffffffeeffff2aff32ffffff20ffb420ffb0fafff4a0fff064ff7677fff5f9ff334",
  "ffff0affff43ffff38ffff2fffff0g11/0fffff01ffff30ffff0cfffffag17/0fffffaffff88ffff04ffff",
  "45ffff4fffff3f4fff080fff4a2fff38ffff0f1fff8fcfff09ffff080ffffbffff388ffffdfffffaag10/a",
  "1fffccfffffe5fff4c0fff080fff4d4fff4f9fffb44fff58cff9422ffff84ff9ff0ff902cff1002ff9022f",
  "fb299ffd908ff50ccffdf2aff32ffffff20ff9400ff5021fff080ffbf22ff3e54fff6fbff1327ffb2a2fff",
  "622fffba6fff2f2ffb22effb276fff6ffffff3ffff32bffb2eefffffaffb2ffffff2affb662ffb2aafffaa",
  "2ffb222ffb6g12/a4ffb1acff9dffffffa4ff91f4ff912cff95b7ff917fff9134ffd12dff95ecffdf2effb",
  "bg12/24ff9126ffffa4fff924ffb575fff5fdff9357ff5486ff14e7ff77c6ffdcffff106fff5422ff3282f",
  "ff012ff510aff50eeffff2afff2ffffffa2ff94ffffff22fff282ff954fff74f6ff74fbfff304fff494fff",
  "626ffff95fff5fdfffd2cfff426fff624fff514fff50cfff4cfffffaefffeffffff3efff484fff434fff4a",
  "6fff644ffff54fffffdfff7ffffffc8ff9caaffbb8efff8fcffdcffffff9bff99a8ff9898ffd9aafffaccf",
  "fdfaeffbfffffffbafffe9aff9ff8fff88aff98ffffffdcfffcf9ffdb14ff7180ff3522ff338cffb9f0ff3",
  "1ffffff22ff7f00ffb150ff7308ff31ccffff2affb3ffffff20ffb508ffb1f9fff182ffb1f4ff7554ff75f",
  "bff3384ff1880ff1ce6ff7f84fff8ffff18acff1993ff3980fffcffffffd9ff19ccffdfaaff3affffffa2f",
  "ffe80ff18ffffffa0ffb8aaffbefffffff9ff9b0dff1090ff1422ff73f5ff90f0ff10ffffff02ff1200ff9",
  "010fff51fff12ccffdf2fff32ffffff31ff9f00ff1020fff0c2ff91f4ff3fdcfffcfbff3304ff9080ff542",
  "fff33fffffff0ff12acff500fff1401fff010ff5508fff0ffffffaaffbaffffff22ff94ffffff2ffff0b2f",
  "fbf00ff3454ff74f9ff13fcff1fffff16faffbbfcfff0f8ff10feff10faff11fbff90faff51f8ff12fcffd",
  "ffeff32fffffff8ffbef8ff10fcfff0f8fff0f8ff34fffffffbff3315ff1195ff1d37ff739fff99ffffffb",
  "dff991fff1515ff9337ff735dff5fddffdf3fff3bffffff3dff9515ff11bffff995ff9f37ff3f55ff77fdf",
  "f1744ff10f8ff14e2ff33fcff90f0fff0fffffff3ff53ffffffd0ff5948ff12ccffdf6aff32ffffffe8ff9",
  "fc4ff30ffffffc0ff90ffffff76ff7ff9ff9b"]

/-- Packed bitset 10 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask10 : Nat := sunMask% [
  "4ff90c4ffd422ffb384ff90f0ff902cff9013ff9100ff9110fff108ff90ccffdf2affb3ffffff20ff940ff",
  "f9131fff180ff9011ffb554fff4f9ff9304ff10f0ff1422ff3384ff90f0ff102cff1002ff1000ff9010ff5",
  "14cff54cfffdffaff32ffffff20ff9410ff1f20fff0ffffff00ff3454ff7fffff13g16/77ffffd4ffff776",
  "dff544fff54ffffff5dff55ffffffcdffdf6fff76ffffff6dffd44dff54fffff6cdffd4g13/dff578cff9e",
  "9dff9faeffff8cff9efcff9ebdff9f9fff9f8cff9f9cffdfffffffeeffffafffbeffffffacff9f8cff9eec",
  "fffe8cff9f8cffbfdffffefdff9f84ff10ffffffa2ff33fffffff0ff10bcff11c6ff5480fff090ff5188ff",
  "10dcffdfaaff32ffffffa0ff9480ff10a0fff080ff9f80ff34d4ff74f9ff1f04ff10f0ff1422ff33ffffff",
  "f0ff10ffffff02ff1011ff9110ff5188ff98g24/0fff1020fff080ff9000ff34f5ff75ffff134fff54cfff",
  "546fff77cfffd4ffff546fff545ffff54fffd45fff55dffffcffffff6ffff6ffffff6fffd4g12/cfffd56f",
  "ff765fff74ffff5704ff1080ff1422fff3a6ffb2f0ff10ffffff02ff1000ff901fff510fff10eeg16/20ff",
  "94fffffff1fff08fff90f0ff3454ff74f9ff1305ff108fff9cafffbb85ff91f5ff102fff32fffffff5ff90",
  "9dffd90dff10cdffdf2g11/25fff405ff1f25fff085ff9005ff3455ff75fdff1324fff0a0fff422fff3a4f",
  "ff0f0fff0acfff822fff020fff130fff1f8fff0ecffff2afff2ffffff20fff4ffffff20fff0e4ffff20fff",
  "474fff4f9fff35fff54dfffdc7fff77dfffdfffff54ffffdf7fff76ffffff5fff555fff54ffffdf7fff77f",
  "fffff7fffd45fff55fffffcffffff5fff745fff74ffff778cff9988ff9caaffbbfffffff8fff8acfff8aaf",
  "fbaffffff98ffd9aaffbaeeffffafffbaffffffa8fffff8ff98ffffffcdffdf88ffbcfefffef9ff9bf4ff1",
  "1f5ff55f2fff3f4ff91fffffffcff11f2ff11f3ffb3f0ff51f8ff11fcffdg14/4ffd5f0ff11f0fff1f0ff9",
  "1ffff35f5ff75f9ff13f4ff11fffffff2ff33f4ff91f0ff11fcff11f3ff11fffffff0ff51ffff33fcffdff",
  "affbbfffffff0ff95f0ff11f0fff1fffffff2ff37f4ff75f9ff13ffffffa0ff343fff33b4ffb0f4ff743cf",
  "f302fff3020ffb030fff1ffffffecffff2aff32ffffff20ffb420ff30f0fff0a0ffb064ff7475ff75f9ff3",
  "30ffff08ffff43ffff38ffff0fffff0g11/0fffff01ffff10ffff0cfffff2g17/0fffffaffff88ffff04ff",
  "ff45ffff4fffff3f4fff080fff4a2fff38ffff0f1fff0fcfff09ffff080ffffbffff388ffffdfffffaag10",
  "/a1fff48fffffe5fff480fff080fff4d4fff4f9fff344fff580ff1422ffff84ff9ff0ff102cff1002ff102",
  "2ffb299ffd908ff10ccffdf2aff32ffffff20ff9400ff1021fff080ff9f22ff3654ff74f9ff1327ffb2a2f",
  "fb622fff3a6fff2f2ffb22effb276fff6ffffff3ffff32bffb2eefffffaffb2ffffff22ffb622ffb2aafff",
  "aa2ffb222ffb6g12/24ff91acff9dfffff7a4ff91f4ff912cff9137ff913fff9134ffd12dff91ecffdf2ef",
  "fb3g12/24ff9124ffffa4fff124ffb575fff5fdff9347ff5482ff1467ff77c6ffd4ffff106fff5422ff320",
  "2fff012ff510aff10eeffff2afff2ffffff22ff94ffffff22fff282ff914fff74f6ff74fbfff304fff484f",
  "ff426fff795fff5fdfffd2cfff426fff604fff514fff50cfff4cfffffaefffeffffff34fff404fff434fff",
  "4a6fff604ffff54fffffdfff7ffffff88ff9caaffbb8cfff8fcffdcffffff9bff9988ff9898ffd988fff8c",
  "cffdfaaffbfffffffb8fffc98ff9ff8fff888ff98ffffffdcfffcf9ff9b04ff3180ff3522ff338cffb9f0f",
  "f31ffffff02ff3f00ffb110ff7108ff31ccffff2aff33ffffff20ffb500ff31f1fff180ffb1f4ff7554ff7",
  "5fbff3384ff1880ff1ce6ff7f84fff8ffff18acff1993ff1980fff8ffffff99ff19ccffdfaaff3affffffa",
  "2ffbe80ff18ffffff80ff98aaffbefffffff9ff9b05ff1080ff1422ff33f5ff90f0ff10ffffff02ff1000f",
  "f9010fff11fff10ccffdf2fff32ffffff31ff9f00ff1020fff080ff91f0ff3fdcfffcfbff3304ff1080ff1",
  "42fff33fffffff0ff102cff100fff1001fff010ff5108fff0ffffffaaffbaffffff20ff94ffffff2ffff0b",
  "2ffbf00ff3454ff74f9ff13fcff1fffff14faffbbfcfff0f8ff10fcff10faff11f9ff90f8ff51f8ff10fcf",
  "fdffaff32fffffff8ff9cf8ff10f8fff0f8ff90f8ff34fffffffbff3315ff1195ff1537ff339fff99fffff",
  "fbdff9917ff1115ff9137ff735dff5fddffdf3fff33ffffff35ff9515ff11bdfff995ff9f37ff3f55ff75f",
  "dff1344ff10f0ff1462ff33f4ff90f0fff0fffffff3ff11ffffff50ff5148ff10ccffdf6aff32ffffffe8f",
  "f9f40ff10ffffffc0ff90ffffff76ff7ff9ff9b"]

/-- Packed bitset 11 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask11 : Nat := sunMask% [
  "fffff9effff5ffffffaffff6ffffffbffff9bffff9g11/33ffff1ffffff3ffff3ffffffeffff4fffff9bff",
  "ff1affff03ffff57ffff4fffffff5fff9f0fffffag21/afafff9fefffcg11/7fffffffefff2g11/4f0ffff",
  "f6fff5fffffff4fff4f5fffffffff3g23/7fffffffdfffdg12/5dff57ffffffddffdfffff76ffffff7dffd",
  "45ffffdfffff6ddfff4g17/78effdf9dffdfffffffaffffeffffffbfffdf9fffffceffdf9dffdffffffffe",
  "ffffbffffeffffffefffdf9dffffecfffe8cffff9dffffdffffffdffff95ff59ffffffbbg16/bdffdfdfff",
  "dddffffdd5ff55bbfff3ddffffffff7bfffffff7ffd5fdfffdbffff9g13/7fff7f9ff7f44ff5df4ffd57ef",
  "f7g19/cefffddfffddddffdg36/d6cfffcd5fff75fff74fdfff7ffff7f5fff5fefffd57fff7feffffeffff",
  "ffeg17/5fffd7g12/7ffff7ffffff6fffdcg18/7fff76g10/7f1dff5d91ffffbbfffff7fff3g12/9bffd9f",
  "ffffddfffd9ffff59g19/dffddfffffff5fff1fffff1f1ff75ddfff5fffffffdffd9ffffddg23/bg10/ddf",
  "dffd9ffff59fdffdg18/d77g11/7fffb75ff7f75fffdfdff7faefffbe2fff7faffffaffff2g12/eeffffee",
  "ffffbbfffbfffff7fefffffbfff3ffffff66g10/76fff6e6fffffafff676fff6fbfff77fff7fdfffdf7fff",
  "7g35/dd7fff55ffffdf7ffff7ffffff7fffd45ffffdfffffcg17/cffffff8cffd9ccfffdbag16/befffag1",
  "2/ddfff9ffffffeeffffbffffag13/8fffbffffffddg11/efffef9fffbf4fffdfffffffefffff6fff3ffff",
  "fffcffd9faffd9fffffff5fff5fffffffcg17/4ffd5f1fff9fcfff1f2fff5fffff5f5fffffdfff7g35/bff",
  "fffbfffffff3fff3fffff3g11/bg11/7f3fffbf7fff7fffffff7fff7f7fff7g12/effffdbg10/affffffbf",
  "fff8g11/cbffffbg24/effffcag10/ceffffcfffffefffffdfffffbcffff9efffffbg28/dffffffbffffbb",
  "ffff9cg23/cfffffbffff99ffff9fffffcdffffcfffffbf4fff9eefffffeg17/cfff8fffffbcefffffffff",
  "7g13/eg10/e5fffeffffffe5fff4c4fff6fffff6fefffefdfffbcefffdffffffbeg16/aefffc9fffd9ffff",
  "ffbfffd93fff55dfffff3eff72ffffff66fff657fffdffffff86ffff76ff7eg12/e7fffbe6fffffeffffe6",
  "fff2ffffffbffffffeg10/bffff3bffff3g11/6g12/e2fffbaefffaa2fff6g19/6fffbg13/6fff3fffffff",
  "efffffffffbg11/3fffff7fffffffefffbg13/efffbfffffff6fffbf6fff7f7fff7fffff3g120/25ffffb5",
  "fffffeffffb7fff7ffffffaffffcag10/d35fff5bffff5efffffbg17/a7fffd34fff4a6fff674ffff74fff",
  "ffffff7ffffffc8ffddffffffeeg16/9bffd9eeffdc99ffdfbbffffecffffbeg11/efffefffffffdfffdaa",
  "fff8ffffffdcfffcfbfffb1effffcafffffaffffeeg22/ceffff59fff37ffff7dcg16/6cfff508fff9fdff",
  "f58afff1fcfff55cfff5ffffffc7fffdc7fffdfffffff7fffeg11/ddffffdcffffdg11/dg11/effffffe7f",
  "ffec7g10/eg10/eg12/cffff9dffffdg11/ag17/bcffffeg11/beg10/ag12/cffff9fffff9fffffbffffff",
  "dg10/b95ffd995ff5d3fff7g13/bdffd99fffddfffffd37ff7g13/bffffbg18/3fffffb7ffff15ff7f55ff",
  "fdffff7bffffdfffff57g11/ag10/d8ffffdfffffdcffff51ffffd3ffffdffffffag11/efffff9fffff0ff",
  "fff0ffff7g11/73ddffddffff5d7fff7g14/dffddffffddg12/7fff5fffffff7fff7ffffffffdffdf55fff",
  "ffffffdd5fffff7ffff75fff7fdff774cff5dfcff55feff7ffefff6g16/dffffffff7ff5d7fff77ccffdf7",
  "fff77ffffffecffdfc6fffdg18/76g10/"]

/-- Packed bitset 12 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask12 : Nat := sunMask% [
  "ffffffeg11/ag17/bg17/bg23/eg17/eg24/dfffffeg29/bfffffeg23/eg35/efffffdg41/dg16/7fff7ff",
  "fffffddffdg13/7dffdg13/ddg65/eg47/cg11/dg17/5ff5ffffffffbg17/dffdg26/dffffffff7fffffff",
  "f7ffdg26/7fffff9ff7f75ff5ff6g28/ceg52/6g11/7ffffffdffffffff7fffff5fffffff7fff7feg11/eg",
  "17/7g29/6fffdg35/7f3dff7fb3g50/dg20/dffdffffffff5g11/1ffffddg11/dffdg41/dg11/dffdffdg1",
  "9/77g22/75fffffdff7fbfffffeeg10/ag17/eefffffeffffbg12/eg16/eeg10/7effffeefffffaffff7ef",
  "ffffbffff7g11/7g65/7fffff5g156/5g35/ag11/7g11/cg17/4ffdffbfffffdfffff2g11/7fffffdg130/",
  "efffffbg35/bg29/efffffag156/5fffffeg23/cg11/eg53/4g11/efffffdg245/7g95/7g11/7g130/3dg1",
  "6/bg11/efffffag11/3g11/eg23/afffff3ffffffeffff7fffff7cg137/afffffbg29/efffffbg11/cg16/",
  "eeffffaffffffdfffffbg10/7cg172/dg65/dg21/7fbg21/dfbfffdfffffff37ff7g44/7ffff55ffff55ff",
  "ffffff7fffffdfffff7g29/dg11/7g11/dg53/7g11/7f7fff7g14/dffdfffffdg29/7ffffffffdffdf57g1",
  "0/d5fffff7ffff77fffffdff7f7dffdfffff7fffff7g23/dg19/ddffdg14/dffdfdg35/"]

/-- Packed bitset 13 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask13 : Nat := sunMask% [
  "fffffdfffff5g11/6g29/3fffffdffffff7ffff3g11/6fffffdfffff3fffff27ffff77ffff4fffffffdfff",
  "dfag29/afffffefffdg19/efffbg11/dfffffffeg11/cfffdfdfffffffffbg23/7fffffffdfffdg12/5fff",
  "57ffffffddffdffffff7fffffffdffd4fffffdfffffffdfff6g17/7feffdffdg26/dffffffffeffffffffd",
  "g29/dffdfffffeg11/dg17/5ff5dfffffffbg17/dffdfffffdffffffdf7ff5dfbfffbfdffffffff7bfffff",
  "ff7ffd5fdfffffffffbg13/7fff7f9ffff76ff7ff6fff7ffff7g73/7efffff7fff77fff77fffff7g10/dff",
  "ffff57g10/eg24/5fffd7g17/7g10/dg37/7fff5fd1fffffbg23/bffdg11/dfffffdg20/dffdg20/3ff7fd",
  "dg11/dffddfffffdg35/dffffd9ffffd9fdffdg19/77g16/75ffff75fffdfffffffefffff2fff7g11/2g19",
  "/efffffffffbfffffffefffffbfff3fffffff6g11/efff7f6fffffafffffefff6fbffff7fff7fdfffff7ff",
  "f7g35/ddffffdfffffdf7g16/e5ffffdg43/bg107/6g21/3g13/ag11/7fff5fffffffeg17/6ffd5f3fffbf",
  "efff7f2fff7fffff5f7fffffffff7g155/cg11/efffffbg29/dg23/efffffdfffffbg121/4fffffeg23/cf",
  "ffag17/7g25/5g15/7f4fff6fffff6fffffefdfffbfffffdg30/dfffdg11/d9ffffddffffff7fff72fffff",
  "ff6fff657fffdffffffd7ffff76ff7eg19/eg15/6g13/eg15/3fffffbg11/7g17/bfefffbf2g23/eg29/eg",
  "21/3g13/efffbg25/efffbfffff7fffff7g126/7dfffffdg15/7g11/eg12/7ffff5fffffdg29/d7efff7ff",
  "fff77cg15/7g168/7ffffbfffffffdg17/dffff79fff9fffffffbfffbffffff7ffffdg11/df7fffdffffff",
  "f7fffeg35/dg19/7fffef7g39/ddffffdg11/eg18/dffffeg11/bg11/ag17/dfffffbfffffbffffffdg18/",
  "5fffd7fff7g14/dffdddfffdffffffd77ff7g18/bg18/7ffffff7ffff55ff7f55fffdg10/dfffff7g12/ag",
  "11/affffdg11/73fffffbffffdffffffbg11/efffff9fffff3fffff2g19/dffddffffff7g27/dg25/7g12/",
  "dffff57g10/d5fffff7fffffffff7fdfff7fdffddfdfffdg28/dg11/ddffffffddffdg14/dffdfdffffdg3",
  "0/"]

/-- Packed bitset 14 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask14 : Nat := sunMask% [
  "f4fff1ecfff4f7fff7eefff6g13/bg10/72fff3fffffdffffff7bfff7g11/7fffff17ffff7fbfff273fff7",
  "75fff4fffffbfdffb9fefffcfbffbbg18/caffbfcdfffcdafff9dffffdffffdffefffag10/9cdeffbfeeff",
  "fbfffffffafffddfffffffffbbg23/7g12/efffdfffffff7fffd7fffffffdffdf7ffff7fffffffdffd46ff",
  "fd5fffff7fdfff6g17/7feffdffdffdg20/dffdg36/efffffffcffdffcffdffefffffcg23/cffd9fffffff",
  "bg17/cffdffeffdffcfffcfeffddfbfffbfcfffffefffafffffffcfffcfafffbfefffbfffffff8fffcfeff",
  "fef9ffdf6eff77fffffe7fff7g32/efffbg30/6ffff37efffffafff27afff7fffff7fffffbffffdfffffd4",
  "7ffff7effffeffffffefffdfffffff6ffff65fffd5dg16/7g10/d5g17/77fffff7ffff6ffffdfffffffd1f",
  "f1ff3ffffffffbg13/dbff9g11/dfdfffdg20/5ffdg20/1ffbfddffffffffdff5ff55ffffddfffffff7fff",
  "7g19/dfff5ffffddffffddfdffdg19/77ffdg13/7ffff775fff5fdffd7e6fff3e0fff4ffffffeffff2g12/",
  "efffff7dfff77afff1fffff9ecffff7afff2fffffff4g10/7efff7fcfffff4ffff7cfff6f9fffb7fff7fdf",
  "ffdfffff7g35/ddg10/df7g15/dd5fffd5g17/5g17/beafffeg18/eefffag13/eg21/ag31/afffefffffef",
  "bffbff6ffddf7ffd5f7fffbf6ffb3g10/ddfaffdff7fff7fffff1fffffffeffdg14/6ffd5f2fff3fefff7f",
  "afffffffff5f7ffffffffd7g136/bbg13/cfffefffffffefffefafffbfffffffefffffafffafffffffdffb",
  "df8ffbffffffffafffafffffefffffdffffbbg125/deafffefbg17/cfffedg17/dg12/bg11/dg17/9fffed",
  "ffffcfffffef9ffff64fff5fffffffbg22/daff9f67fff6dbffd9dbffd9ffffff7bff72g12/55ffd5fffff",
  "bf8ffff76fffefffffffbffb367ffffeefffe73fffbfffff6g11/bfeg10/7ffff3fffffbfefffffffff7g1",
  "0/b762ffb3eefffbfbfff3g19/cffb9fdff9dfffffffeffbbfffffffcffddffff9ffffff5fffff3ffffddf",
  "dffdffefffbg19/efffffefffbffffb5fdfff5fdfffffffffdfffffcg23/cg11/cfffff9fbfff9fffffffb",
  "fffag11/cg11/bfbfffffffffcfffffcfbfffbf4fff5f5fffff7fffff7fff7g11/cfefffff4fff5f6fff5f",
  "ffffdg25/4fff7fefff7fffff7f4g15/7ffffffc8fffcffffffeefffbg12/dbff9fecfffcdaffd9fbffffe",
  "efffffeg11/efffeg13/afffaffffffdcfffcf9ffdbf5fff9fffffff7fffffffffbg18/77ffff7ffffbfbf",
  "ffffdfffffbg11/5ffff79fffbfffffbg13/7fffdfffffffdffddc5ff5cf7ff7ff7fffeg12/dg22/dffffd",
  "fffff7ffffffff7fffec5fffdg11/eg18/6fff11dfff54g10/b2g12/dfff9f4ffff4ffffffdffffbefffff",
  "7fff72g10/9f5fffb96ffff3fffff3ffffbfdg15/91d5fff5g19/dffdddfff9ff5fff557ffddg17/bg18/7",
  "ffff3ffffff55ffb75dfff5g10/5fffff5efffffbfefff2fffffffeffd8ffffdffffffffefffbfffffbg11",
  "/bfffffffdfffffefffbfefff3fffff2feg17/dff99d5ffdf77fff3ffffbbg16/dg25/7ffffbfffffffdff",
  "ff57ffbffffffbfdffff77fffffdfff7ffff97ecffddfcffdcfffffffefffeg16/dfffffffdeffdddfffdf",
  "ccfffffefffefffffffcffdfdcfffdg30/"]

/-- Packed bitset 15 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask15 : Nat := sunMask% [
  "f4fff1ecfff4f7fff7eefff6g13/bg10/72fff3fffffdffffff7bfff7g11/7fffff17ffff7fbfff273fff7",
  "75fff4fffffbfdffb9fefffcfbffbbg18/caffbfcdfffcdafff9dffffdffffdffefffag10/9cdeffbfeeff",
  "fbfffffffafffddfffffffffbbg23/7g12/efffdfffffff7fffd7fffffffdffdf7ffff7fffffffdffd46ff",
  "fd5fffff7fdfff6g17/7feffdffdffdg20/dffdg36/efffffffcffdffcffdffefffffcg23/cffd9fffffff",
  "bg17/cffdffeffdffcfffcfeffddfbfffbfcfffffefffafffffffcfffcfafffbfefffbfffffff8fffcfeff",
  "fef9ffdf6eff77fffffe7fff7g32/efffbg30/6ffff37efffffafff27afff7fffff7fffffbffffdfffffd4",
  "7ffff7effffeffffffefffdfffffff6ffff65fffd5dg16/7g10/d5g17/77fffff7ffff6ffffdfffffffd1f",
  "f1ff3ffffffffbg13/dbff9g11/dfdfffdg20/5ffdg20/1ffbfddffffffffdff5ff55ffffddfffffff7fff",
  "7g19/dfff5ffffddffffddfdffdg19/77ffdg13/7ffff775fff5fdffd766fff3e0fff4ffffffeffff2g12/",
  "efffff7dfff77afff1fffff9ecffff7afff2fffffff4g10/7efff7fcfffff4ffff7cfff6f9fffb7fff7fdf",
  "ffdfffff7g35/ddg10/df7g15/dd5fffd5g17/5g17/beafffeg18/eefffag13/eg21/ag31/afffefffffef",
  "bffbff6ffddf7ffd5f7fffbf6ffb3g10/ddfaffdff7fff7fffff1fffffffeffdg14/6ffd5f2fff3fefff7f",
  "afffffffff5f7ffffffffd7g136/bbg13/cfffefffffffefffefafffbfffffffefffffafffafffffffdffb",
  "df8ffbffffffffafffafffffefffffdffffbbg125/deafffefbg17/cfffedg17/dg12/bg11/dg17/9fffed",
  "ffffcfffffef9ffff64fff5fffffffbg22/daff9f67fff6dbffd9dbffd9ffffff7bff72g12/55ffd5fffff",
  "bf8ffff76fffefffffffbffb367ffffeefffe73fffbfffff6g11/bfeg10/7ffff3fffffbfefffffffff7g1",
  "0/b762ffb3eefffbfbfff3g19/cffb9fdff9dfffffffeffbbfffffffcffddffff9ffffff5fffff3ffffddf",
  "dffdffefffbg19/efffffefffbffffb5fdfff5fdfffffffffdfffffcg23/cg11/cfffff9fbfff9fffffffb",
  "fffag11/cg11/bfbfffffffffcfffffcfbfffbf4fff5f5fffff7fffff7fff7g11/cfefffff4fff5f6fff5f",
  "ffffdg25/4fff7fefff7fffff7f4g15/7ffffffc8fffcffffffeefffbg12/dbff9fecfffcdaffd9fbffffe",
  "efffffeg11/efffeg13/afffaffffffdcfffcf9ffdb75fff9fffffff7fffffffffbg18/77ffff7ffffbfbf",
  "ffffdfffffbg11/5ffff79fffbfffffbg13/7fffdfffffffdffddc5ff5cf7ff7ff7fffeg12/dg22/dffffd",
  "fffff7ffffffff7fffec5fffdg11/eg18/6fff11dfff54g10/b2g12/dfff9f4ffff4ffffffdffffbefffff",
  "7fff72g10/9f5fffb96ffff3fffff3ffffbfdg15/91d5fff5g19/dffdddfff9ff5fff557ffddg17/bg18/7",
  "ffff3ffffff55ffb75dfff5g10/5fffff5efffffbfefff2fffffffeffd8ffffdffffffffefffbfffffbg11",
  "/bfffffffdfffffefffbfefff3fffff2feg17/dff99d5ffdf77fff3ffffbbg16/dg25/7ffffbfffffffdff",
  "ff57ffbffffffbfdffff77fffffdfff7ffff97ecffddfcffdcfffffffefffeg16/dfffffffdeffdddfffdf",
  "ccfffffefffefffffffcffdfdcfffdg30/"]

/-- Packed bitset 16 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask16 : Nat := sunMask% [
  "fcfff5fffff4fffffffefff6g13/bg11/bfffffffffdg23/7fffff9fffff7fbfff27bfff77dfff4fffffff",
  "dfffdfeffffffffbbg18/daffffddfffdg19/efffbg10/ddfffffffeg11/afffddfffffffffbbg23/7g16/",
  "dg11/dffffffffdfffffffff7fffffffdffd47fffddfffffffdfff6g17/7feffdffdg26/dg47/dffffffff",
  "efffffcg27/dfffffffbg17/cfffffefffffcfffcfffffffbfffbfcfffffefffafffffffefffcg11/bg13/",
  "efffef9ffff7eff77fffffeffff7g67/7ffffffefffffefff67ffff7g16/dffffff47ffff7fffffeg10/dg",
  "13/dfffdg18/7g10/dg18/77g23/d1fffffbg23/bff9g11/dfffffdg20/5ffdg20/7ffffddg11/5ff5dfff",
  "ffdfffffff7g23/dfffdffffdfffffddfdffdg19/7fffdg13/7fffff75fffdfffffffefffff0fff4g11/3g",
  "19/dg15/dfcfffffafff2fffffff4g11/efff7fcfffffefffffcfff6f9ffff7fff7g11/7g35/dg11/df7g1",
  "7/5fffddg17/5g19/bg107/bffbff6fffdfffffff7fffbffffb3g13/affdg20/effdg14/6ffd5fffffbfef",
  "ff7fafffffffff5f7fffffffff7g136/bbg17/eg11/eg23/ag10/bdffffbg18/efffffdffffbbg127/afff",
  "efbg21/eg31/bg11/dg21/efffffefffffef9ffff76fff5fffffffbg22/dfff9ffffffffbffdffbffddfff",
  "fff7bff72g12/5fffddfffffffeffff76fffeg13/7fffffefffef7fffbfffff6g13/eg21/bg11/7g10/b7f",
  "fffbbfefffffbg23/effffffffbg20/effffffffbg26/eg23/efffffeffffffffbg134/4fff7f5g15/7g11",
  "/eg23/dg31/efff7fffffff4g15/7fffffffbg29/bffbffffffffbfffffbg41/bg21/bfffffdg55/dg17/d",
  "ffff7ffffbfffffbg17/dg10/ddf7ff7cf7ff7ffffffeg35/dffffdfffff7ffffffff7fffefffffdg11/eg",
  "23/ddffffcg10/beg12/dfff9fdffffcg11/bg11/ag10/dffffffdfffffbfffffbffffffdg15/dff5fffdg",
  "19/dffdddfff9ffffffdg23/bg18/7g11/55ffbf5dfffdg10/dfffff7ffffffbfefffafffffffefffaffff",
  "dg18/bg11/bg17/bfefff3fffff2feg17/dffddfdffff77fff3fffffbg16/dg25/7ffffbfffffffdffff5f",
  "ffbffffffbfdfffff7fffffffff7ffffb7fdffddfdfffdg28/dg19/ddg17/dffdfdffffdg30/"]

/-- Packed bitset 17 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask17 : Nat := sunMask% [
  "g11/4f7fff7fefff6g13/bg11/bfffffffffdg29/9fffff7fbfff2fbffff7ffff4fffffbfffffffefffdff",
  "ffbbg19/affbffdfffdg43/eg11/afffdg10/bg62/dg22/7ffffdfffffffdfff6g17/7g31/dg59/efffffc",
  "g35/bg17/cfffffefffffcfffcfffffffbfffbfcg27/bfffffbg17/ef9g16/7fff7g67/7ffffbfefffffaf",
  "ff3fag27/4g35/eg53/7g11/6g46/bg90/dfffffff7fff7g19/dfffdg13/dg46/7ffff5fdg11/0fff4g11/",
  "3g19/dfff7g11/dfcg29/efff7fcfffffefffffffff6f9g20/7g67/7ffffdg17/dg19/bg107/bffbffffff",
  "ff7fff5f7fffbfffff3g11/dfafffffffff7g13/eg27/bfefffffafffffffffdg11/7g136/bbg13/cfffef",
  "ffffffefffeg53/afffffefffffdfffffbg127/afffefbg21/eg65/efffffefffffef9g17/bg28/77fffff",
  "bfffffbfff9g24/7ffffdfffffbf8fffffefffefffffffbffbbg11/ef3fffbfffff6g11/bg23/bg29/bfff",
  "ffffbg62/bg20/dg29/efffffeffffffffbffffffffdg131/5fffff7fffffffff7g11/efefffff4g15/dg3",
  "1/efff7fffffffcg15/7g23/bg13/bffbg56/bg21/bg13/7fffffffffbg18/7g12/bg28/7ffffbfffffbg1",
  "7/dg13/7ff7ff7ff7g113/74g10/b2g18/7ffff4g47/7fffff7ffffbg20/5fff5g19/dfffdffffbff5fff5",
  "g55/dg26/7ffffffffefff6fffffffefffeg55/eg11/eg143/cfffcg11/eg37/cg27/dg30/"]

/-- Packed bitset 18 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask18 : Nat := sunMask% [
  "395913a2fa23004883004f13444c47d8cb8b0049cf00f803226a6b04495388cffb66eef7115f13544cc701",
  "c9f3084f03d8e89f005f03444cc7905a43644ff7aafaf3c4fcf7f008f7004cf3e22af3f119ff000ff3ffff",
  "ff000df3c009f3f66ef7111ff3464cf70188f3404bf34f68f3250ff3555dff98d8fbe44d46e6fe67ccfcce",
  "4c6c46444c46ffffffc44eef4c4c46666e67ffffffe66f66666f7e555d77644c46ffffff44cdf6446f57ff",
  "ffff555d57767f66220d0aa2fe2b173d1f228c1a8acc8acf2e0f028caf120c8a32be6a020d1ab33f3beefe",
  "fe371f1b4f7c4f179dfb020d0f422c1a034f0f4f4c4e13fd1bb99bdfffffff131d53513953155953715bd3",
  "1119ff11195f3f3b735319f395195bf7ff779999db777f775ddff7f11b5373bf7f1f1ff3777f7711f95364",
  "4f4eeffe6744cc46f4cc46f44c46666e67444cffffffff66ee66f46d56cf4f46e76e7655df57ffffff45cc",
  "f6cdcdceffffff444f4644cdc6545c4e654f56affa33080f32001a16004a1240fbf7000aff2f1a1ff6fab2",
  "000b16913b13676ef6111b5f4f6e5fffffff001b1f403a12900f12cccedf115a1aaacbaaaafaab88da8aff",
  "ffff88cb8afffb9b8fcaag13/89fb9a89cbcaeeeffe99df9bdddfdf89cafa88cb8ec8eada88cf8fccfecef",
  "cfecea8898fa2fa27444c47ff080fff6a27400a0710088ff00847666e6f0109f7844907g12/444c4701c8f",
  "f8ff98f512817ffffff444c471959172f2b22affaa32f2a222f2a222f6a22ffffff6fafafffaa22ff6a222",
  "f2b32ff2b226f6ef63f3b33ff6e662faaf26f6f676f2a763fff226f6f76bfff2266ef6fa2faff22aa2f22a",
  "f2f22ea2f6aaa2f2aaaafffffff22ab2feafbbffaabaff6eeff33bf3f6fee6fafaaff26af2fffffff22af2",
  "fffffff3ffe2f200903a6fe23f0188300ff8311591f622a27232aff13f9f3ffffff408913800b23666e7f3",
  "3fb33cccccf0188f3000903d13df3222f2344fc571058032409f2fffffff008920f0882f2faa24f0b83444",
  "fff22baf2222aa2000992f009ba666ff6377bb3444cc69989fa20098640f8962f2fa2444ccf105f86g126/",
  "a2fa73fffffff888aa00fa22400af30008af21082222fa22008972820f22ffffff913933f55f770188ff40",
  "0922446c76000ff2dcccef105a32g120/a41f02a6ff23040f830ffff28cef9ac4ff03fc0f8f040f02362f2",
  "2040ff2860f026f6f7637ff33666f66058ffb0f0f22f57f77040f02f4cf469cff8ae4ff66ffffff445ee64",
  "45e66447e664c5f67445eef667f6f6e7e6ef45ff6d5df77ffffff5f5f77465e6645dff6ccdfee4f7e76445",
  "f66445f66ffffffffd99bfffb73ff5913df5913df593fdf1b17df199fdf39f3ffbb33df5d57dfdddfff7f7",
  "7g12/df99f3df1b13df791fffffffff5df7df5913ff2f02f3fb33f02f02f02f0ff06a03f2fa33f02a8ff03",
  "a42f6fa32f02b92fffffff6eefef1fb13f46f4ef5aaf2ff2b02g10/02f46e4ff0fa12200902e6fe67008ff",
  "a200f02044802733b3300ffff0109062a2ef60f0952800942667e76331d13544c5609f8f2ffffff40f8f24",
  "45f46444f46927812212902ffffffc46e4600f802666e6f4f2b1f05288f222b2f232a2f00a91280292277f",
  "f7711b913ffffff45ecfeffffff402f122f2f0a4c6c4f30f812g120/aa89aaaafaab20882220f8f220c83f",
  "ff0a2364fceff008a2f22afa62abb6f009226f6e763ffd33f64c6fad8ffa282b26702832200f226ffc66f4",
  "5cf62a2902a2ff638a8dfa02091262fb32df0b03222baf0209f2ffffff2f0992820942f66f76ffffff464d",
  "4703fdff8f89ff722b33020ff246fd46f25f42af89aaefffef8f89af8f89aa8fcfbfffffffefefefffffff",
  "efefee8f8dbaff8baaefeffe9f99bbcfcdee8f89faffc9aedfb9bb8f8faacfcdee9fd9aaffffffe7fe77ff",
  "ffff454c46654c4f454e47454cdf474c46776e66c54d56cd4d46fffefe555d57454c4645ccf7ffffffc76f",
  "d64f4f46454c465dfc462f2df2e6fe778a8f9a020c1af26e3a622e33131d9f060e13622e33222ff2820d1a",
  "666ef6333f33f64c56f38cf29aff9a422cf2020f12464cd6165c12a04943ffffff004c43ffffff04680351",
  "db93ffffff444e4722fa2f106917804903666e779fdd9b444c4721c8f30849f340f813266f2344cc4732fa",
  "23756d46f7fe67577d465f6c4657ec4fffffff5d6ccf556c46776f66556d76ddedceffffff557f57756c56",
  "55ecf655ef46556c5ed5ff465d6c46557efe"]

/-- Packed bitset 19 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask19 : Nat := sunMask% [
  "315913a2fa23004803004f03444c47c8ca8b00488f00f803226a2300491388cffb666e77115f13444c4701",
  "c8f3004f03c8e89b004f03444c47105803644df7a2faf344fcf7f008f30048f3622af3f119ff000ff3ffff",
  "ff0009f38009f3666ef7111ff3444cf70188f30009f34f28f3000ff3555df798d8fb644d46e6fe67ccccce",
  "444c46444c46ffffff444ccf444c46666e66ffffffe66f66666e76555d57444c46ffffff444df6446f56ff",
  "ffff555d57767e66220d0aa2fe2b131d1b020c0a8acc8a4f0e0b020c8f020c0a222e2a020d1ab33f3beeee",
  "fe131d1b464c4e139dfb020d0f422c1a020f0f464c4e135d1bb999dbffffff111953111953115953511b53",
  "1119df11195f333b73111953911953777f779999db777f7755ddf7f11953733b7f1f1ff3777f7711f95364",
  "4d46e6fe67444c46f44c46f44c46666e67444cffffffff666e66f44d56cf4d46666e76555d57ffffff45cc",
  "f6cccdceffffff444f46444c46545c46644f56affa33000f12000a12004a1240faf3000aff0f0a1ff2fa32",
  "000b12911b13666e76111b1f4f4e5fffffff000b1f402a12000f12cccede105a12a8cb8aaafaab88ca8aff",
  "ffff88ca8ad9db9b8fca8g13/88cb9a88cb8aeeeefe99db9bdddfdf89cafa88cb8ac8ea9a88cf8fccceced",
  "cdecea8898fa2fa27444c47ff0807ff6a27400a0700088ff00807666e670009f7800907g12/444c470188f",
  "78ff98f402817ffffff444c471159172f2b22affa232f2a222f2a222f6a22ffffff2f2fafff2a22ff2a222",
  "f2b32af2b226f6e763f3b336f6e662faaf26f6f666f2a322fff226f6e663f7f2266ef6fa2faff22aa2f22a",
  "f2f22ea2f62aa2f22aaafffffff22aa2faaabbfaaabaf66ee7f33bb3f66ee6f23aaff22ab2fffffff22af2",
  "fffffff3ffa2f200903a2fa23f0080300ff0311591f622a23222aff11f9f3ffffff000913800903666e773",
  "33b33cccccf0188f30009035139f3222f2344fc471058032009f2fffffff008820f0882f26aa24f0a83444",
  "fff222af2222aa2000992f00982666ef6333bb3444cc68988fa00098240f8922f2fa2444ccf105f82g126/",
  "a2fa23fffffff888aa00f822400af30008af00082222fa22000932800f22ffffff111933555d770188ff00",
  "0922446c76000ff2ccccee105822g120/240f02a6ff23040f020ffff28ccf8a44ff03f40f8f040f02262f2",
  "2040ff2840f02666f76373f33666f66058ff20f0f02557f57040f02f44f469cdf8a645f66ffffff445e664",
  "45e66445e66445e67445eef667e6f667e66f45f76d55f77ffffff555f77445e6645def6ccdfee4f7e76445",
  "f66445e66ffffffff999bfffb33df1913df1913df591fdf1b13df199fdf19f3ff3b33df5d57dfdddfff7f7",
  "7g12/df99f3df1913df391fffffffdf5df7df5913ff2b02f3fb33f02f02f02f0ff06a02f2fa23f02a8ff02",
  "a02f2fa22f02b12fffffff66e76f13b13f46e46f1aaf2ff2b02g10/02f46e4ff07a02200902e6fe67000ff",
  "2000f02004802733b3300ffff000802222af20f0912800902666e76111913444c4601f8f2ffffff40f8f24",
  "44f46444f46105802202902ffffff446c4600f802666e6f4f2a0f00288f222a2f222a2f002912802902777",
  "f77113913ffffff45ecf6ffffff402f120f2f02446c4f107802g120/a889aaaafaab20082220f8f220482f",
  "6f0a2364fceff00822f22af2222b32a00922666e763ff933644c6fa98ffa200922602832200f226ffc6674",
  "5cf6220902a2fb238a89fa020902226b224f0b03222baf0209f2ffffff0f0912820902666f76ffffff464d",
  "4603f9ff8a89ff622b32020ff246fd46f25f02af89aaefffef8f89af8f89aa8fcfafffffffefefefffffff",
  "efefee8f89baff89aaefeffe9f99bbcfcdee8f89faff89aadfb9bb8f8faacfcdee9fd9aaffffffe7fe67ff",
  "ffff454c46454c4f454e47454ccf454c46676e66454d56c54d46efeefe555d57454c4645ccf6ffffff456f",
  "56454f46454c4655fc462f0df2e6fe778a8f9a020c12f26e32622e33131d9f020c12222e32222ff2820d12",
  "666e76333f33f64c56f38cf28afd9a422cf2020f12464c56125c12204903ffffff004803ffffff00480351",
  "5b13ffffff444c47226a2f004913804903666e7799d99b444c4701c8f30049f3406813226f23444c47327a",
  "23756d46f7fe67556c46556c46556c4fffffff556ccf556c46776e66556d56ddedceffffff557d57556c46",
  "55ecf6556d46556c56556f46556c46557cf6"]

/-- Packed bitset 20 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask20 : Nat := sunMask% [
  "315913a2fa23004883004f13444c47d8cb8b0049cf00f803226a6b04495388cffb66eef7115f13544cc701",
  "c9f3004f03d8e89f005f03444cc7105a43644ff7a2faf344fcf7f008f7004cf3622af3f119ff000ff3ffff",
  "ff000df3c009f3f66ef7111ff3464cf70188f3404bf34f68f3250ff3555dff98d8fb644d46e6fe67ccfcce",
  "446c46444c46ffffff444eef444c46666e67ffffffe66f66666f7e555d77644c46ffffff44cdf6446f57ff",
  "ffff555d57767f66220d0aa2fe2b173d1f228c1a8acc8a4f2e0f028caf120c8a32be6a020d1ab33f3beefe",
  "fe371f1b4f7c4f179dfb020d0f422c1a034f0f4f4c4e13fd1bb99bdfffffff131d53513953155953715bd3",
  "1119ff11195f3f3b735319f395195bf7ff779999db777f7755dff7f11b5373bf7f1f1ff3777f7711f95364",
  "4f4eeffe6744cc46f4cc46f44c46666e67444cffffffff66ee66f46d56cf4f46676e7655df57ffffff45cc",
  "f6cdcdceffffff444f4644cdc6545c4e654f56affa33000f32001a16004a1240fbf7000aff2f1a1ff6fab2",
  "000b16913b13676ef6111b5f4f6e5fffffff001b1f403a12100f12cccedf115a1aaacbaaaafaab88da8aff",
  "ffff88cb8afffb9b8fcaag13/89fb9a89cbcaeeeffe99df9bdddfdf89cafa88cb8ec8eada88cf8fccfecef",
  "cfecea8898fa2fa27444c47ff080fff6a27400a0710088ff00847666e6f0109f7844907g12/444c4701c8f",
  "f8ff98f512817ffffff444c471159172f2b22affaa32f2a222f2a222f6a22ffffff6fafafffaa22ff6a222",
  "f2b32ff2b226f6ef63f3b33ff6e662faaf26f6f676f2a763fff226f6f763fff2266ef6fa2faff22aa2f22a",
  "f2f22ea2f62aa2f22aaafffffff22ab2feafbbffaabaff6eeff33bf3f6fee6f2faaff26af2fffffff22af2",
  "fffffff3ffe2f200903a6fe23f0188300ff8311591f622a27232aff13f9f3ffffff408913800b23666e7f3",
  "3fb33cccccf0188f3000903513df3222f2344fc571058032409f2fffffff008920f0882f2faa24f0b83444",
  "fff22baf2222aa2000992f009ba666ff6377bb3444cc69989fa20098640f8962f2fa2444ccf105f86g126/",
  "a2fa73fffffff888aa00fa22400af30008af21082222fa22008972820f22ffffff113933f55f770188ff40",
  "0922446c76000ff2dcccef105a32g120/241f02a6ff23040f830ffff28cef9a44ff03f40f8f040f02362f2",
  "2040ff2860f026f6f7637ff33666f66058ffb0f0f22f57f77040f02f4cf469cff8a64ff66ffffff445ee64",
  "45e66447e66445f67445eef667f6f667e6ef45ff6d5df77ffffff5f5f77465e6645dff6ccdfee4f7e76445",
  "f66445f66ffffffffd99bfffb73ff5913df5913df593fdf1b17df199fdf39f3ffbb33df5d57dfdddfff7f7",
  "7g12/df99f3df1b13df791fffffffff5df7df5913ff2f02f3fb33f02f02f02f0ff06a03f2fa33f02a8ff03",
  "a42f6fa32f02b92fffffff6eefef1fb13f46f4ef5aaf2ff2b02g10/02f46e4ff0fa12200902e6fe67008ff",
  "a200f02044802733b3300ffff010906222ef60f0952800942667e76331d13544c5601f8f2ffffff40f8f24",
  "45f46444f46127812212902ffffff446e4600f802666e6f4f2b1f05288f222b2f232a2f00a91280292277f",
  "f7711b913ffffff45ecfeffffff402f122f2f0a446c4f30f812g120/aa89aaaafaab20882220f8f220c83f",
  "ff0a2364fceff008a2f22afa62abb6f009226f6e763ffd33f64c6fad8ffa202b26702832200f226ffc6674",
  "5cf6222902a2ff638a8dfa02091262fb325f0b03222baf0209f2ffffff2f0992820942f66f76ffffff464d",
  "4703fdff8f89ff722b33020ff246fd46f25f42af89aaefffef8f89af8f89aa8fcfbfffffffefefefffffff",
  "efefee8f8dbaff8baaefeffe9f99bbcfcdee8f89faffc9aedfb9bb8f8faacfcdee9fd9aaffffffe7fe77ff",
  "ffff454c46654c4f454e47454cdf474c46776e66454d56c54d46fffefe555d57454c4645ccf7ffffff476f",
  "d64f4f46454c465dfc462f2df2e6fe778a8f9a020c1af26e3a622e33131d9f060e13622e33222ff2820d1a",
  "666ef6333f33f64c56f38cf29aff9a422cf2020f12464cd6165c12204943ffffff004c43ffffff04680351",
  "db93ffffff444e4722fa2f106917804903666e779fdd9b444c4721c8f30049f340f813266f2344cc4732fa",
  "23756d46f7fe67577d465f6c4657ec4fffffff556ccf556c46776f66556d76ddedceffffff557f57756c56",
  "55ecf655ef46556c5e55ff46556c46557efe"]

/-- Packed bitset 21 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask21 : Nat := sunMask% [
  "ffffffaffeefbfeeef7f7f7fffffffffefef2f6feg13/bfefffefffffefeeffff7fffffeeefffffffaf7fe",
  "fffefffag13/7e6fffffffeffefffffeg22/1dffbf9ffbg12/efffffff7fff5f1ffbffecf7cf8dfbefffff",
  "ff6fffefcffbg22/77ffffff7f7f57g14/7fffdfddg18/7fff7f7f5f5d777fdf77g16/5g29/ebffffffbf9",
  "ffbg12/0f8fefffcffa3ffffa8f8ffag11/e3f9ffb6fffff1fdffbbg11/afcfffffffff5g21/7ffffddbg1",
  "5/9g12/7bg10/7fffff77fff9fbg17/bg21/d7fffffffeffe6f7ffe6g13/efffff4g11/effeefffffdffff",
  "f7fefff765fff77g24/eg11/5ffd6fffffffbffbff3fffff1f1ff7ffffffcfffff1f3g12/afa9f8fdeffff",
  "ffefeefe1f9bff6ffeg17/bffbfcffbg46/dg39/dffbffdfffbfdfffbfffffffffdfbg26/b77g24/df99df",
  "ffdfff7fffffdfdfffffff7g15/ddff5ffdg10/795g13/5f597g12/7bfff6fff3f7g15/afeffffefafffa6",
  "2g18/7f7f77fffe663fabf3ffffeffffbffbg11/bfff6g10/affffaaff3g11/efffffafaaffffffffeffff",
  "feg13/eeff7fbfff6feeffffaaffffbg21/7ffeg12/63ffffffdfffdbffffffefeg21/cf8fdbefff7fef7f",
  "ffffffffefcdef0ffdf3bfbffbff7dfbg32/efffff7g11/efeg21/eg17/7fffffeeefffeg29/7feg127/af",
  "fa73ffffffffdffbffffffdfefffdf59ffffcefffffa62ffcffaeg11/9ff9fbffdf778fc8ffff7ff2ffedf",
  "ebfdffbffffff9f5a7g127/bg11/3ffff3g10/dfffbfffbf9ffbffffffbffffbffff7fffff77ffff737fff",
  "77ffffff7f3ff3ff7f7g33/7eff7f7g15/6f7fffffffffeffeeefffffeffff7fffffff7fff7f6ffe66efff",
  "ffeffffeg33/b73g18/dfffdfdfffdffffffbfffb73g17/7g15/bfffffff3ffffdg13/dfff7g11/7bff2fe",
  "fff3g17/2fcfffbffffffffeffafdaffffffffeffeffff7bg11/bffffeg23/7fffffffeffe67ffefff7f7f",
  "57g12/4fffffdfedfe6ffef6dfefdeefff7ffffefe7f7d777fec76cg17/eg35/9ffdf3ffffffdfffdf1ffe",
  "efbfefff2ffaef8feffaeg10/71ff9f3ffffff5ffdg10/efdaffeffbffffff3ff8g128/affbfbffafff3ff",
  "dfbffffffffcfff7fffffffcffefffffaefeffeffffffef6g11/cfffefefff2ffffffffdfaafcg21/bfff7",
  "3ffeg15/dfcfff3f3bff9f8ffaffffffef8fdaefff7fff7ff6g12/4ffdg10/6b7bafdffbffffffff5f6fff",
  "ffffefffefbffffffffdg14/efffefffffffefffffaffffbg12/bff9ffeffdffaff9fbffffeffff9fbag14",
  "/9eg11/77ffffffdfdddfffffffdfdfdf5f5ddfffddff7fff7g11/7g19/5fddf7ffffffff7fdg13/5fff7g",
  "11/7fbfafffffff5fffffffffefffff3fdfbf8fffffff7fffeg11/6g11/cf7fffcfffbfffffff6fffbfcff",
  "fffffff7f7g133/67ffffff5f7df7g12/5f6fcfdfeffeffffffdfeffeg12/7f7f77ffedf6dfffff7fffeg1",
  "9/dfffff"]

/-- Packed bitset 22 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask22 : Nat := sunMask% [
  "ffffffaffeefbfeeef7f7f7fffffffffefef2f6feg13/bfefffefffffefeeff7f7fffffeeefffffffaf7fe",
  "fffefffag13/7e6fffffffeffefffffeg22/1dffbf9ffbg12/efffffff7fff5f1ffbffecf7cf8dfbefffff",
  "ff6fffefcffbg22/77ffffff7f7f57g14/7fffdfddg18/7fff7f7f5f5d777fdf77g16/5g29/ebffffffbf9",
  "ffbg12/0f8fefffcffa3ffffa8f8ffag11/e3f9ffb6fffff1fdffbbg11/afcfffffffff5g21/7ffffddbg1",
  "5/9g12/7bg10/7fffff77fff9fbg17/bg21/d7fffffffeffe6f7ffe6g13/efffff4g11/effeefffffdffff",
  "f7fefff765fff77g24/eg11/5ffd6fffffffbffbff3fffff1f1ff7ffffffcfffff1f3g12/afa9f8fdeffff",
  "ffefeefe1f9bff6ffeg17/bffbfcffbg46/dg39/dffbffdfffbfdfffbfffffffffdfbg26/b77g24/df99df",
  "ffdfff7fffffdfdfffffff7g15/ddff5ffdg10/795g13/5f597g12/73fff6fff3f7g15/afeffffefafffa6",
  "2g18/7f7f77fffe663fabf3ffffeffffbffbg11/bfff6g10/affffaaff3g11/efffffafaaffffffffeffff",
  "feg13/eeff7fbfff6feeffffaaffffbg21/7ffeg12/63ffffffdfffdbffffffefeg21/cf8fdbefff7fef7f",
  "ffffffffefcdef0ffdf3bfbffbff7dfbg32/efffff7g11/efeg21/eg17/7fffffeeefffeg29/7feg127/af",
  "fa73ffffffffdffbffffffdfefffdf59ffffcefffffa62ffcffaeg11/9ff9fbffdf778fc8ffff7ff2ffedf",
  "ebfdffbffffff9f5a7g127/bg11/3ffff3g10/dfffbfffbf9ffbffffffbffffbffff7fffff777fff737fff",
  "77ffffff7f3ff3ff7f7g33/7eff7f7g15/6f7fffffffffeffeeefffffeffff7fffffff7fff7f6ffe66efff",
  "ffeffffeg33/b73g18/dfffdfdfffdffffffbfffb73g17/7g15/bfffffff3ffffdg13/dfff7g11/7bff2fe",
  "fff3g17/2fcfffbffffffffeffafdaffffffffeffeffff7bg11/bffffeg23/7fffffffeffe67ffefff7f7f",
  "57g12/4fffffdfedfe6ffef6dfefdeefff7ffffefe7f7d777fec76cg17/eg35/1ffdf3ffffffdfffdf1ffe",
  "efbfefff2ffaef8feffaeg10/71ff9f3ffffff5ffdg10/efdaffeffbffffff3ff8g128/affbfbffafff3ff",
  "dfbffffffffcfff7fffffffcffefffffaefeffeffffffef6g11/cfffefefff2ffffffffdfaafcg21/bfff7",
  "3ffeg15/dfcfff3f3bff9f8ffaffffffef8fdaefff7fff7ff6g12/4ffdg10/6b7bafdffbffffffff5f6fff",
  "ffffefffefbffffffffdg14/efffefffffffefffffaffffbg12/bff9ffeffdffaff9fbffffeffff9fbag14",
  "/9eg11/77ffffffdfdddfffffffdfdfdf5f5ddfffddff7fff7g11/7g19/5fddf7ffffffff7fdg13/5fff7g",
  "11/7fbfafffffff5fffffffffefffff3fdfbf8fffffff7fffeg11/6g11/cf7fffcfffbfffffff6fffbfcff",
  "fffffff7f7g133/67ffffff5f7df7g12/5f6fcfdfeffeffffffdfeffeg12/7f7f77ffedf6dfffff7fffeg1",
  "9/dfffff"]

/-- Packed bitset 23 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask23 : Nat := sunMask% [
  "ffffffafffefffffff7f7g11/efffefeg15/bfefffeg13/7fffffefefffffffaf7fffffffffbg23/eg31/1",
  "fffffbg15/efffffff7fffff1fffffefffef8fffefffffff6g39/7f7g17/7fffdfdg23/7fffff5fff7fdg5",
  "9/dg15/0f8fffffdfff3fffff8f8g17/9fff7fffff3fffffbg11/bfcg141/efffef7g23/4g15/eg13/eg59",
  "/bfffff7fffff1f1fffffffffcg23/9f8fffffffffefefffff9fff7g25/cg49/dg45/dfffbfdfffbg11/bg",
  "55/9fdfffffff7fffffffdg23/dfff7g13/7g105/3g17/bg47/efffffafbg15/eg19/bfff7fffffffbffff",
  "fbg37/efffffffdg11/efeg21/cf8fffefffffef7g11/cfef2fffffbfbfffff7g35/eg17/eg23/eg17/7ff",
  "fffefffffeg159/ag13/dfffffffffdfefffdf5fffffdg15/eg19/dfffag13/efffbg171/dg63/7g35/7ff",
  "f7f7g15/6f7g13/eg25/7g11/eg59/dfffdfdfffdg93/6fefff3g17/2fcfffbg11/ag11/eg25/eg31/efff",
  "efffffff7f7g15/6g11/7g25/7fff7fefffeg53/bg11/dg23/cg43/efffffeg141/bg11/3g13/dfff7ffff",
  "fffdg35/dfffffffff3g11/bfdg29/eg15/dfefff7f3fffff9fffffffffefcg11/7g15/6g13/6fffffdg25",
  "/eg29/eg13/bg29/bfffffffffefffffffbg53/7f7fffffffff7g35/7g13/7g35/eg17/efffffffdfff9g1",
  "1/eg11/eg17/cfffbg11/bfeg145/efffffff5f7g15/5f6fffdg13/eg17/7g15/7g29/"]

/-- Packed bitset 24 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask24 : Nat := sunMask% [
  "ffffffafffefffffff7f7g11/efefaf6g15/bfefffeg19/efefffffffaf7fffffffffbg13/7fffffffffeg",
  "31/1fffbf9g15/efffffff7fff7f5fffffefffef8fffefffffff6g39/7g19/7fffdfdg23/7fff5f5fff7fd",
  "g59/dg15/0f8fffffcfff3fffffaf8g15/3fdfff6fffff3fffffbg11/bfdfffffffff5g131/efffeg19/ef",
  "ffff4g35/7g41/5g11/bfffff3fffff1f1fffffffffcg23/bfafdfffffffefefff1fdfff6g25/cg49/dg49",
  "/bfdfffbg11/bg55/9fdfffdfff7fffffffdg23/dfff7g13/7g17/5g19/eg23/eg43/3fbfffffffeffffff",
  "fbg15/eg15/ag15/efffffafag15/eg13/efffffffff6fefffffafffffbg37/eg19/efeg21/ef8fdfeffff",
  "fef7g15/afffffbfbfffff7g35/eg17/efeg39/7fffffefeg33/7feg127/ag13/dfffffffffdfeg11/cg15",
  "/eg11/dfffffffdfffafdfffff7fffffefffbfdg11/5g157/dfffbg59/7g35/7fff7f7g15/6f7g39/7fffe",
  "g67/dfffdfdfffdg73/dg25/3g17/2fefffbg11/ag11/eg25/eg31/efffefffffff7f7g15/6g11/7g11/eg",
  "11/7f7fffffefffeg53/bg11/dg17/3fffffefffffeg11/9g25/efffffefffffffff3g131/bg25/dfff7ff",
  "fffffdg23/7g11/dfffffffff3g11/bfdg21/bfffffffeg15/dfefffbfbfff9f8g11/dg27/eg13/efffbfd",
  "g11/dfeg11/efbg27/eg13/bg29/bfffffffffefffffffbg47/dfffdf7f5fdfffdfff7g35/7g13/7g15/7g",
  "17/bfag17/efffffffdfbfag11/eg11/eg17/cfffbfffffff6fffbfcfffffffff7g135/efffffffff7g15/",
  "5f6g17/eg15/7f7g15/7fffeg19/dfffff"]

/-- Packed bitset 25 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask25 : Nat := sunMask% [
  "g18/7f7g17/efeg13/bfeg11/efffff7g17/7fefffefffbg55/5g29/7fffff5fffffeg17/6g159/bf9g15/",
  "1f8fffffdfff3fffff9f8g17/dfff7fffff3fffffbg11/bfcg147/7g23/dg15/eg79/7fffff1f1ffffffff",
  "fdfffff1g17/9f8g11/efffffdg29/cg89/dfffffdfffffffffbg65/dfffdfffffff7fffffdg29/7g51/ef",
  "ffbg17/efeg11/eg31/3fefffffffefffffffbg31/eg21/bfag39/7fffffffafffffbg59/eg21/df8g11/7",
  "g11/cfefbfffffbfbfffff7g35/eg59/7g11/eg173/dfffffffffdfefffdf5fffffdg11/cg23/dfffbg13/",
  "efffbg171/dfffbfffff9g53/7g35/7fff7g17/7f7g13/eg25/7g71/dfffdfdfffdg93/6fefffbg17/2fcf",
  "ffbg11/ag11/eg65/efffff7fdg13/5fffffdfffff7fffffdfeg17/7fff7feg57/bg35/9feg27/7g13/eff",
  "fffeg153/3g13/dfff7fffffffdg35/dfffffffffbg11/bfdg29/eg15/dfcfff7f3fffdf9g11/cg11/7g15",
  "/7g13/6g61/eg13/bg29/bfffffffffefffffffbg159/dg17/dfff9g23/7g17/dfffbg11/bg155/5f7g15/",
  "5f7g15/dg19/7g15/7g29/"]

/-- Packed bitset 26 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask26 : Nat := sunMask% [
  "fffffffffeefbfeeef7f7f7g13/afefeg13/bfefffefffffefefffff7fffffeeefffffffef7fefffefffbg",
  "55/5g29/7fffff5g23/7g151/efffffffbf9ffbg12/1f8feffffffb3ffffb8f8ffag14/dffb6fffff1fdff",
  "bbg11/bfdg31/7g35/7bg17/7fffbfbg17/bg34/ef7fff7g19/cg11/effeeg13/efff77ffff7g55/3fffff",
  "1f1ff7ffffffeg20/efa9f8ffeffffffefeeffffdbff6ffeg17/bffbfcffbg86/dffbg12/bfffffffffdg5",
  "5/dfffdfffffff7fffffdg29/5g14/b5g39/bf7g15/efeg11/66g22/77ffff67bfaff3ffffefffffffbg26",
  "/affffaaff3g11/efffffafaaffffffffefffffeg13/eeffffffff6feeffffaaffffbg37/eg21/eg21/cf8",
  "fffefffffef7fffffffffefcfef8ffff7bfbfffff7g35/efffff7g53/7g11/eg162/bg10/dffbffffffffe",
  "g11/dffffffe62fffffaeg14/bfbffdf778fdaffff7ff6ffeffebffffbg155/3g35/bg10/77ffff73ffff7",
  "7g11/bffff7g33/7fff7g17/7f7g13/eefffffeg16/7f7fff77g70/dfdfffdffffffbffff7bg17/7g23/3f",
  "fffdg33/2fefffbg17/2fefffbg11/affaffffffffeffffffffbg16/eg34/eeg11/dg13/cfffffdfffffef",
  "fefedffffeeffffffffeg10/eeffdg53/9ffff3g15/effffffff2ffeff9feffaeg14/bf3ffffff5g13/eff",
  "ffffffbg141/bg22/cg11/dffffffffbefefffffffffefeg11/cfffefefff2g10/bbfcg29/eg17/cfff3f3",
  "bffdf9ffbffffffef8ffbffffffff7ff7g12/4g13/6bfbbffffbg22/efbg27/eg13/bffffbg15/bfffffff",
  "fbffbffffffeffffbfbg52/df5f5fdfffdfff7fff7g31/5fdg11/7fdg31/bfbfffffff5g17/dfffbg23/7g",
  "11/df7fffdfffbfffffff7fffbg147/efffffffff7g15/5f6fdg13/dfeffeg14/7f77ffeff7dfffff7fffe",
  "g25/"]

/-- Packed bitset 27 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask27 : Nat := sunMask% [
  "3bdf5faffeefbaeeef32cf7f6fcf6fffdfdf2fffcffffffff3ff7fbeefdfeecffff7ffff73ffff76cecfe7",
  "efff2ecfcffbefff33dg10/bff7f7dfff7fefefffefef7ffffff6ffff7eefefffbfbffb8fffbffffffecff",
  "ffccfffffefeff19fff3fffeff2bfafbccffff4ffff33dfff3ffffffd8fafbffdf57f7ff67ffffee5fef47",
  "7fef6efffffff7efefffffff77ff77fffffff7fffff7ef7e55dff775dfc7g12/d5fff7g12/7fff66bb9fdf",
  "bbfffbffffffba8fdaffcfceefeeef8aceeffa8fcabfbffbaf8ffafffffffefefebfdffbeffeff9f9ffb8e",
  "cfdfcafffa9bdfffffffffdbfffbfddfffffffff3bff77f1fb77ffff77fddfff1bdbff9bffff7fff77ffdf",
  "ffdfdffff7ff77bbfffb77fff75ddfffff9ff3ffffff9fdfffffffff19fb7375ff5fefff6f7efe67f4ff67",
  "ffff4feefeff46feg15/dffdfffffffe7fe7755g10/4ffeffcdffcfffffff5ffff7ffffff5cfe6fffff57b",
  "ffb7f3aef76109b766fef76ecg17/7fff3bf8bded5ffdfe7eef699dfff6feedffffffff4ffff79fbff9f8f",
  "f2ffffff99dafebbdbffbbfbfbg12/dfdfdfffffdf9fdg18/bdbg12/d9dffbfdffdfffffff9ddfdfd9fbfb",
  "99g17/bbbdffbfbff7g23/53dbdff9dfdf77fffff99bffd5dfdg14/ddfdf51dfffdfffdg19/59db7fbfbbf",
  "baffae3fffa66bfab6affff66ffffffefefefffaeeafffbfbffeffeffefffffeef6fffff7ffeee7afaafbe",
  "fffe7effbf6bffff3g11/e77ff7faffaff3feaff32ff6f6fef7feeefefaeebefffffffffbbffeafbfffeef",
  "fff6eeff33ffff6feeefbfbbfff6afefffffff73bg12/eefb19bd7f7ff77fbfff7ffffffdfdg28/99bdffd",
  "fffff7ff7g14/1ffff959fdfd5fff7g12/9ddb77bd9bfffffffffeebff1f8bc3ffffefffffff46cfffbfbe",
  "fbb3bbf3fffffff4cfffe6eff7f7fff7f4cec7999bfb3d9fd740fff7bfaff3ffffff5cdfe7g126/a2fbf3f",
  "ffffff8cbeadfff66fffefffffffff9ceefbffbf3ffcffac6cfffffffffd9fffbf7dff781dfffc4cff2e6e",
  "ff6b0cff2ffffff99db73g121/ddfdg18/bffffdffdffdfffdfdffdg12/9ffbg17/bg14/9ffbfdffffff9f",
  "fbfffffffdfffbf7fff7ffffff7efef656dfff4fff76eedfff57deefffffff7ffffffedffed7dfffffffff",
  "5fffff76dee777g10/4ffff656fff6g14/dfdg11/77dfdfd3dfff7fffffdfdfdfdfffbffbffbf73ffdfdfd",
  "fdfdfffff77g14/dfffdf9ff3dg17/dfdf77ffbf7bfbfffbfffffff3af6fffff67fffefff3efeffbbeebf7",
  "ff77ffaffbfffffff7effff3fff3f7efeff7eefbffeff7g11/3fffffffffe77g120/39bbf3ffffffffeefe",
  "bffbf2efefffefefff2ffaffffffff3fbbffb8abfaecefffffffff3dfff3ffffff6deeffffffff68eff27f",
  "fffaffffff38faf2g122/dfffaafafbfafaf6ffffff6fcfffffcefffffffff88efffbbbfbeeeffefccfffe",
  "feef63ffff3feceffad8ffb2cafff78ebf2388ffag12/7fff57e6ff67feeffefeeffe6fff77ffcfcf77fff",
  "fdfcffeffffffefcfdef6cfdff6ef76g12/4fffffcfcfff7eeff7decffefffffffedf66bfdbffefffefbff",
  "fff9f8bfedfefffffffffefefeg13/af8ffaffcffffffffedfdffbffdfff8fabfbffcfefdffbfbff9ffaff",
  "ffff9ffbeag10/7fffffff77ff7f7fff5ffdffdf57dfdfffdfdf77ff7fffffffdfdfdg19/55dfffffffffd",
  "7ffff5fdfffffffff5dff7fbfbffbe6ff7fbeeffe76ef5affef7eeeeffff7ffdfbeafdb77bf73aeaffaefc",
  "fdfe6eff6fffffff6dfdfff8ffbbeffda67eff2368fffffffff3eff76g120/75ffd7f7ff677fff6effef57",
  "g12/5fefdfffefcef7ff77ffeffeddefdfffffff55fff775efd757ffff55efc677fffff5g10/ddffff"]

/-- Packed bitset 28 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask28 : Nat := sunMask% [
  "3bdf5faffe6fbaeeef32cf7f6fcf6fffdfdf2fffcffffffff3ff7fbeefdfeecffff7ffff33ffff76cecf67",
  "efff2ecfcffbefff33dg10/bff7f7dfff7fefefffefef7ffffff6ffff7eefefffbfbffb8fffbffffffecff",
  "ffccfffffefef719fff3fffef72bfafbccffff4ffff33dfff3ffffffd8fafbffdf57f7ff67ffffee5fef47",
  "7fef66fffffff7efefffffff77ff77fffffff7fffff7ef7e55dff775dfc7g12/55fff7g12/7fff66bb9fdf",
  "bbfffbffffffba8fdaffcfceefeeef8aceeffa8fcabfbffbaf8ffafffffffefefebfdffbeffeff9f9ffb8e",
  "cfdfcafffa9bdfffffffffdbfffbfddfffffffff3bff77f1fb77ffff77fddfff13dbff9bffff7fff77ffdf",
  "ffdfdffff7ff77bbfffb77fff75ddfffff9ff3ffffff1fdfffffffff19fb7375ff5fefff677efe67f4ff67",
  "ffff47eefeff46feg15/dffdfffffffe7fe7755g10/4ffeffcdffcfffffff5ffff7ffffff5cfe6f7fff57b",
  "ffb7f3aef76109b766fef76ecg17/7fff3bf8bded5ffdfe7eef699dfff6feedffffffff4ffff71fbff9f8f",
  "f2ffffff99dafebbdbffbbfbfbg12/dfdfdfffffdf9fdg18/bdbg12/d9dffbfdffdfffffff9ddfdfd9fbfb",
  "99g17/bbbdffbfbff7g23/53dbdff9dfdf77ff7ff99bffd5dfdg14/ddfdf51dfffdfffdg19/59db7fbfbbf",
  "baffae3fffa66bfab62ffff66ffffffefefefffaeeafffbfbffeffeffefffffeef6fffff7ffeee7afaafbe",
  "fffe7effbf6bffff3g11/677ff7faffaff3feaff32ff6f6fef7feeefefaeebefffffffbfbbffeafbfffeef",
  "fff6eeff33ffff6feeefbfbbfff6afefffffff73bg12/eefb19b57b7ff77fbfff7ffffffdfdg28/99bdff5",
  "fffff7ff7g14/1ffff959fdfd5fff7g12/9ddb77bd9bfffffffffeebff1f8bc3ffffefffffff46cfffbfbe",
  "fb33bbf3fffffff4cfffe6eff7f7fff7f4cec7999bfb359fd740fff73faff3ffffff5cdfe7g126/a2fbf3f",
  "ffffff8cbeadfff66fffefffffffff9ceefbffb73ffcffac6cfffffffffd9fffbf7dff781dfffc4cff2e6e",
  "ff6b0cff2ffffff99db73g121/ddfdg18/bffffdffdffdfffdfdffdg12/9ffbg17/bg14/9ffbfdffffff9f",
  "fbfffffffdfffbf7fff7ffffff7efef656dfff4fff76eedfff57deefffffff7fff7ffedffed7dfffffffff",
  "5fffff76dee777g10/4ffff656fff6g14/dfdfffff77ffff77dfdf53dfff7fffffdfdfdfdfffbffbffbf73",
  "ffdfdfdfdfdfffff77g14/dfffdf9ff3dg17/dfdf77ffbf73fbfffbfffffff3af6fffff67fffefff3efeff",
  "bbeebf7ff77ffaffbfffffff7effff3fff3f7efeff7eefbffeff7g11/3fffffffffe77g120/39bbf3fffff",
  "fffeef63ffbf26fefffefefff2ffaffffffff3fbbffb8abfaeceffffffff73dfff3ffffff6deeffffffff6",
  "8eff27ffffaffffff38faf2g122/dfffaafafbfafaf6ffffff6fcfffffcefffffffff88efffbbbfbeeeffe",
  "fccfffefeef63ffff3feceffad8ffb2cafff78ebf2388ff2g12/7fff57e6ff67feeffefeeffe6fff77ffcf",
  "cf77ffffdfcffeffffffefcfdef6cfdff6ef76g12/47ffffcfcfff76eff7decffefffffffedf66bfdbffef",
  "ffefbfffff9f8bfedfefffffffffefefeg13/af8ffaffcffffffffedfdffbffdfff8fabfbffcfefdffbfbf",
  "f9ffaffffff9ffbeag10/7fffffff77ff7f7fff5ffdffdf57dfdfffdfdf77ff7fffffffdfdfdg19/55dfff",
  "ffffffd7ffff5fdfffffffff5dff7fbfbffbe6ff77beeffe36ef5affef7eeeeffff7ffdfbeafdb77bf73ae",
  "affae7cfdfe6eff6fffffff6dfd7f78ffbbeffda67eff2368fffffffff3eff76g120/75ff57f7ff677fff6",
  "6ffef57g12/5fefdfffefcef7ff77ffeffeddefdfffffff55fff775efd757ffff55efc677fffff5g10/ddf",
  "fff"]

/-- Packed bitset 29 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask29 : Nat := sunMask% [
  "ffffffafffefbfefef3fff7f6fefefffffff2g15/7fbfeg15/7fffffffefefffffff2fffefffefffbg15/7",
  "g25/6g17/bg17/eg11/7g11/efffffeg47/7fff7f7fff7g19/7fff7g17/7f5fffff7g59/bfffffffcfffff",
  "ffff8fcfffffcfffbfffffaf8g15/bfdfffefffff9f9fff9g11/9fdfffffffffdg21/7g11/7g89/7ffffff",
  "fefff6g17/4fefffff4g33/7f7g29/dg11/5fff7g11/7f7fff7f7fffff6fef7feg25/efdfffffffefefffd",
  "fdfff6g23/dfcg39/dfdfdfffffdf9fdg35/dg17/dfffffffffbg29/7g31/dfff7fffffffdg23/dfff5g29",
  "/5fdf7g17/6fbfff7fffff6g11/efffffeg35/efbfbfffffffefffffffbg31/efff3fffff7fefffffffffb",
  "feg29/efffbfffff7fefffbfbfffffbg37/7g13/dfdg29/9fdg11/7g19/9f9g41/eg65/efeg163/ag17/dg",
  "19/cfeg13/eg11/dfffffffdfff8fdfffffdfffffefffbfdfffffffff9fdf7g149/dfffffdg109/6fff7fe",
  "fffff7g41/7fffef7g51/7g11/7fffffdfdfdfdfffbfffffff7fffdfdg11/7g15/dg27/dfff7g21/bf7fff",
  "ff6fffffffffefefffbfefffffffffag11/eg11/efeg35/7g139/bfffffeg11/3g11/3g11/eg11/3g25/eg",
  "15/bg149/7fdg17/dg27/bfffffffdfffffffff3g11/bfdg39/eg17/dfcg11/dfdfffffffffeg15/cg13/e",
  "fffdfcg11/dg13/efbg27/eg13/bg29/bfffffffffeg35/7g13/7fff7fffffdf7fdfdfffdfff7fff7g61/5",
  "fff7g11/7fbfefff7fff7fffff7g11/dfbfafff7fff7g15/eg11/dfffff8fffbfffffffefffbfcffffffff",
  "f3g135/6g25/5fefdg15/eg15/5fffffffefffdfffff5fffeg25/"]

/-- Packed bitset 30 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask30 : Nat := sunMask% [
  "ffffffeffffffbffff36efff7fdfffffffffbg12/bffffbg17/77ffff7fefffffffff3fdffffbefffb3g23",
  "/eg16/effff7effffffbffffbafffbg12/effffffeffffbffff3ffffffebfffbecfffffffff3fdfff7g22/",
  "7fffffffffef777fef7effffffffefffffffff77ff77g14/effe55fff77fffd7g12/d5fff7g24/bbg10/bf",
  "affaffeffeefffffaacffffa8ffafffffbg15/efebfdffbffffffbf9ffbaeffdfffffffbfdg28/bg14/77f",
  "dfffffbg24/dfffffff7g21/9ffbg21/b7fffffffeg21/dfffffffceg31/e7f75g10/5fffffcdffdffffff",
  "f5g11/5fff7g13/7ffffff6fff66ffff6eeg17/7fff7ffffdfffffdfffffffdfdfff6ffedffffffff6ffff",
  "7fffffffeff7g18/bbg16/dfffdfffffdfffdg18/bdg15/dfffffffdffffffffddfdffdffffb9g28/7g31/",
  "dg11/bfffdddfdg15/dfff57dg27/5fdf7fffffffeffff7ffffffbfaf7affff76ffffffefffffffaffag14",
  "/eg14/7ffeef7g11/7effff6bffff3g24/7fffff7fffff7feg41/eeffffffff7feeg45/7fff7fbg12/dg34",
  "/dg23/3ffff9f9fdfd5g16/9fdbg17/bff7fbbf3g12/dfcfffbfbefbb3fff3fffffffccg10/7fff7ffced7",
  "9b9ffb3d9fd742fff7bfbff3ffffffdfdg129/a2fff3fffffffeebfafffff6g13/bceffbffff3ffffffcec",
  "fffffffffdffffbffdff78bdfffdedffee6eff6f6cff7ffffff9fdb7g149/dffdg27/bg17/bg17/bg11/bg",
  "36/6fff76eg47/7ffef777g10/6ffff7g41/3g20/bffffffff3g17/7g20/bff3g35/bg17/7g14/befff7ff",
  "f7ffbg11/effff7fff3ffefffffeeg19/3g150/bffbf2ffffffefffffag11/3ffffffbfbfbeg11/3dg10/e",
  "ffeffffffff7afff27ffffbffffffbffbg129/afffffbfbffffffff7fdg16/e9efffbfffbfffffffcdffff",
  "ffeffbffffbffdeffbf9ffbfcffff7bfbf3fd9g59/cg11/dfffffcfffffeffeg26/efffffcg27/bfffffff",
  "efffdfeg11/eg15/bffffbffcfffffffffdg19/dffffffbfbfffffbffffffdg15/7g13/7fff7fffffdfffd",
  "fdfffdfff77ff7fffffffdfffdg31/d7ffff5g11/5fff7g11/7fffffffffef7affef7eg10/dfffaffbffff",
  "73ffbffbffcfdfffeffeffffffffdfdfff8ffbffffdaffeff2ffag13/7g128/7ff777fff7ffffff7g12/df",
  "ffdg19/ddffdfffffff55fff77fffd7dfffff55ffdg25/"]

/-- Packed bitset 31 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask31 : Nat := sunMask% [
  "fffffffffeefffeeffffff7fffef6g11/eg11/7g27/eeeg11/efffeg19/7g18/7g11/7fffffffffbffffff",
  "fbg29/bfffffffffbfbg17/bfffffffffbg142/9ffbffcg11/cfeffffffbffffffff9ffbg14/dffbffffff",
  "ffbffbg14/dg31/77fffbf7ffff77fffffffffbg31/7fffffbg17/bg22/7g11/effffe67g10/4g10/eg18/",
  "dg11/77g46/7g15/eff6ff9bf7fffff6g23/bffdfdfffffffffeeffffdffffffeg17/bffffcffbg38/dfdf",
  "ffffdfffdg18/bdbg14/dffbg81/bdg16/bg59/b7g21/bf7fffff6effffffffefeg36/7ffefe7ffaffffff",
  "feg12/bg21/affffeag10/efffffefffffebg17/bg10/eeg10/eeffffbbffffbg53/dg29/9fdg33/bg41/e",
  "ffffffff7g53/7fffff7g20/eg144/bg10/dbfbffff67g14/dffffffff3fffffbg17/bffdff7g11/6ffeff",
  "effcffbffffffffdb7g144/bffffdg30/bg17/bg14/bffbg39/ef6g10/76g51/ee7g17/eg34/7ffffff3ff",
  "ff7fffffffffdfdfffbffbffff73g16/77g23/3g20/df7g29/6fffffffffefefffbg11/bffbffffffffeff",
  "ffffffbffefeg35/7g142/bf3g15/eg17/bfbg17/3g23/afffffbfffffffffbg131/bfffffff7ffffffffc",
  "fffffcg11/9ffffffffbg14/effffffff3ffcfffffeg14/bffdg29/effeg14/cg11/dg11/dg14/7g26/eg1",
  "7/dg13/eg29/eg18/bg17/bg16/effffbfbg15/bg12/7g17/7fffffdfffdfdfffdfffffff7g65/7g11/7ff",
  "feffeffff5bffef7effefffffffdfffbffbffff7g15/eg11/dfffffaffbfffffaffeffaffeg145/7g12/7g",
  "16/dg36/7fffff7g36/"]

/-- Packed bitset 32 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask32 : Nat := sunMask% [
  "fffffffffeffffeeffffeg59/eeffffefffffefffffeg26/7g23/7fffefffffbfffffffbg29/bfffefffff",
  "afbg11/bfffff3fffffffffbffffff5fffff6fffffeeffff6fffff6eg10/eg11/7g29/cg35/7fffdg17/af",
  "faffcfdfffffffffcfefffafdaffffffff9ffbg14/dffbffffffffbffbffffdffffffaffdg43/77g22/7g1",
  "7/77g20/bff3g21/b7fffff5fffffeffffe67fffff7ffffcg10/eg18/dg10/e7g47/7fffffd7ffffffffef",
  "f7g11/6g26/dfdfffffdfffeef7ffffffffeedg21/cff6g21/bg18/dfffffdfffdg18/bdg15/dfffffffdf",
  "ffffffffdfdg27/bfdg35/dfffffdg17/dg17/dg35/7ffffffbffffefffffffffaf6affff66ffffffffefe",
  "fffaffag20/eff7fffff7ffffe7ffafffffffeffffffefffff3g16/7ffffeffffeeffffffefffefffffefe",
  "fffefeg27/eeg10/eeefffffffffeg29/9fdg12/7ffffffffdg65/9fdg21/dfffffdg11/efffffffe7g14/",
  "cffffffeg22/effffffff7ffdfd7ffffffffdg11/eff7ffffffffdg144/bfbfffff7g14/dffffffff3ffff",
  "fbg17/bffdff7ffffffffdffbg11/7ffffffffdf7g149/dg30/bg47/bg17/7fffffffffefeg10/76ffdfff",
  "ffdfeg39/dee7g23/6g28/77fffff3ffff7fffffffffdfdfffbffbffbf73ffdfdg11/77g23/3g20/df7fff",
  "bg25/eg15/beg10/bg11/eg11/efeffffeffffeg152/3g15/bf2g15/ag17/bfbg17/bg23/afffffaffffff",
  "fffbg131/ag16/cg17/8effffbg18/eg10/ceffffafffffag11/dg32/effeffeffffffffcg11/cg11/dg14",
  "/7g26/efffffcffeg22/eg10/bfeg16/eg18/bg17/bg16/effffbfbfffffeg22/7g11/7fffff5fffffdfff",
  "dfdfffdfdfffff7g11/dg39/dg13/7fffbffbffff7fffeffeffef7affef7effefffffffdfffafdbffbf7bf",
  "fbffbffffdfffeg11/dfdfffaffbffffdaffeffaffeg13/7g125/dfffff7fffff7fffff77g16/dg11/77g1",
  "0/dg12/7ffffdg11/d7g24/"]

/-- Packed bitset 33 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask33 : Nat := sunMask% [
  "fffffffffeffffeaafff6f7g29/7fff6f7fffffffffefffff7g11/efffff6f2fffefffffffag273/8ffag1",
  "4/9fbfffffbbfffffbff4f7effffbbffffffffdffbff7f6fffbffbffff7fff3ffbffcfbg29/7ffffb7g12/",
  "7g16/73fffff7fffb7fffff77fffbfbg16/73g33/efffffe6g18/7g15/eeeffff77ffff6fffff7fffff77g",
  "56/2fbfff3ad6g11/7ff3bg11/ebaff2fb6fffbbfffeef7ff7bffff6edg16/bffffef9bg26/df8g23/bg18",
  "/affffefffefffffdffbffdfdfffffffffefbeffeffeg39/edg11/cffffb9ffffbfffffeg12/7g16/edg11",
  "/affffbg149/affffefffffff6fffffffffefefffbbg12/2fffffbffffbaffffeffffff7ffffe6fffaafff",
  "fag59/6ff7g20/8ffbfffff3ff7g11/cffffffffbff3fffff3ffbg32/cfdfff4ec7g27/eeg21/7ff7ff5fd",
  "7g20/efeg142/ag10/8aeeffffffff4ff7ff5fffffdbbffffe66fffff6fffff6fffffffffbffff5ff7ffaa",
  "ffffaf26ffeffeffeg151/cffffff2g16/dfffffbfffff2ffffff2ffff2g11/73ffff77g10/22g38/7ffff",
  "fff6eg14/7g12/eeeg10/77ffffffff7f77ff7f77g11/eg10/eg22/bffffdb1fffdf53ffffffffdfd7ff9f",
  "9fffbbfbffff33ffff77g10/77g22/33g38/2f8g23/9fffbfffffffbbff2ffaffffffffeffffffffbff6f6",
  "ffffffeffaf2g34/effffefffff6f4fffffffff7ff7g15/ef6ffef76ffff66fffeffff7f77ff6e77g22/cg",
  "34/af2g15/bg19/6fffbf2fffff7fffbf3g23/ag147/bg11/bf3ffffffffdff7ffffffff9bfbfffffbffbf",
  "f7g11/7fffff3ffdg11/bffffffffbffdg29/cfffffeffeffffffff4ff7ffffffff9ffbffffffff0ff3fff",
  "bf2ff7ff7g26/2bfbfffffbg28/bffffbeeg28/eeffffbafffbeg10/bfbffffeffffbffffffaffffbfbg52",
  "/d7ff7g13/77ff7f77ffff77g32/7fffffdfdg27/9f9fffff5fffffffff7fffff3f9fff9fbg17/bfff7g11",
  "/5f5g15/7fffffff9g153/7fdg15/7fdg15/7f77g14/7f77ff7ff7g10/7fff7fffffffdg13/"]

/-- Packed bitset 34 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask34 : Nat := sunMask% [
  "fffffffffeffffeeefff7g35/6g11/efffff7g11/efffff6fefffefffffffeg273/9ffbg14/9g14/bff4ff",
  "eg14/dfffff7ffffffffbg14/cg50/7g17/bfffff7g11/7fffbg19/3g33/efffffeeg18/7g16/eeg80/7ff",
  "fff3ff7g11/7ff3g14/aff2ff6ffffffffeffffffbffff6eg17/bffffefdg87/dfffffdg73/cfffffdffff",
  "bg35/eg17/bg149/affffeg23/bbg29/eg16/aaffffag59/6ff7g20/8ffbffffffff7g11/cffffffffbff3",
  "fffff7ffbg32/efffff7g53/7g29/efeg142/ag10/9g11/4ff7ff5fffffdbfffffff6fffff6fffff6fffff",
  "ffffbffff5fffffaaffffefffffefffffeg158/3g16/dg18/3g35/3g38/7g23/7g13/eeg11/7g14/7g14/e",
  "g33/bg24/d7ffffdffffbfbfffffbfffff7g35/3g38/6feg23/dfffbg11/2ffaffffffffeg65/efffff7fd",
  "g30/6ffeff6fffffeffffffff7fffff6g25/cg36/3g35/6fffff6fffff7g177/bg13/bffffffffdff7ffff",
  "ffff9bfbfffffbffbff7g20/dg20/bffdg29/eg17/4ff7ffffffff9ffbffffffff0ff3fffff6ff7ff7g26/",
  "6bfbfffffbg71/bg15/bg11/bg11/bfbg160/dfffffffff7fffff7fdfff9g23/7g11/7g25/dg153/7g17/7",
  "fdg15/7ff7g14/7g23/7fffffffdg13/"]

/-- Packed bitset 35 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask35 : Nat := sunMask% [
  "g14/eaffffef7g45/eg17/efffffef6fffeg281/8ffag14/9ffffffffbffffffffdg17/dffbg11/bffff7f",
  "ffffffffcg31/7fffff7g12/7g16/73g16/77fffbfbg17/3g39/e6g18/7g15/eg18/7fffff77g56/efffff",
  "bef6g11/7ffbg12/efaffbg11/eef7fffbffffeeg17/bffffefdbg71/bg14/dffbffdg73/dffffbdffffbg",
  "53/bg149/affffeg23/bbg29/eg11/effffaaffffag62/7g20/9g23/dg11/bg41/efffffeeeg81/efeg153",
  "/8feeffffffffcff7ffdfffffdbfffffe66g21/bffffdfffffbaffffaf76ffefffffeg158/3g35/bg16/73",
  "ffff7g88/eeeg11/7g10/7fffff7g12/eg10/eg35/7g11/d7ffffdffffffbffff73g40/73g38/efeg23/df",
  "ffbg11/bffbffffffffeffffffffbffef6g11/6g39/efffffefcg28/efeg11/efffeg10/eeg24/cg34/ef2",
  "g41/6fffff7fffbf3g23/ag147/bg22/dff7ffffffff9bfffffffbffbg20/3ffdg11/bffffffffbffdg29/",
  "efffffeffeffffffffcff7ffffffffdg11/dffffffff6fffff7g26/eg43/eg29/effffffbg15/bfbffffff",
  "fffbffffffeffffbfbg52/dg17/7g89/5g15/bfdfff9g35/df7g197/dg35/77g28/dg13/"]

/-- Packed bitset 36 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask36 : Nat := sunMask% [
  "g14/eeffffff7g35/7fffffffffeg17/efffffefafffefffffffeg311/7g77/7fffff7g29/7g10/bffffff",
  "7ffffbg79/7g17/effff7fffffefffff7fffff7g63/beg16/bbg12/bfffbfbfffffbfffeffffffbffffeeg",
  "17/bffffefdg29/eg47/efffffffffdfffffdg11/eg61/dfffff9ffffbg35/eg12/bffffbg149/affffeff",
  "fffff6g11/efffbbg12/afffffbffffbaffffeffffff7fffff7fffaaffffag62/7g20/9g23/dg11/bfffff",
  "bg35/efffffeeeg81/eg155/8g11/cff7ffdfffffdbfffffff6fffff7g15/bffffdfffffaaffffefffffef",
  "ffffeg151/effffff7g22/bfffffaffffff7ffffag11/7fffff7g59/7g29/eeg11/7g10/7fffff7g23/eg2",
  "2/bg24/d7ffff9ffffbffffff3fffff77g34/b7g40/eg23/9fffbg11/bg11/eg65/efffffefcg30/eg11/e",
  "g14/eg25/cg36/7g35/7fffbf6fffff7g177/bg34/9bg10/bg23/dg11/bg11/dg29/efffffeg11/cff7fff",
  "fffff9g11/9ff7fffbf6fffff7g26/bbg42/eg29/efffffbffffbeg10/bffffffeffffbg11/bg162/5g17/",
  "dfff9fbg35/7g197/dg17/77g16/7g29/dg13/"]

/-- Packed bitset 37 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask37 : Nat := sunMask% [
  "g14/eabfffef7g35/7fffffffffeg17/efffffef2fffeg281/cffeg14/dg17/df7g15/dg29/cg31/7ffffb",
  "7g12/7g16/73fffff7fffbffffff77fffbg18/73g33/eg25/7g15/effffff7fffffefffff7fffff7g57/ef",
  "bfffbadg15/bbg11/ebbffbfbfffffbfffeefffffbffffeedg16/bffffefdg29/ag23/bg18/bffffefffef",
  "ffffdfffffdfdg76/bbffffbg48/bffffbg149/effffefffffff6fffffffffefefffbg13/afffffbfffffa",
  "ffffeffffff7fffff7fffaeffffag62/7g20/9g35/bfffffbg35/efffffeee7g27/eeg51/eg155/8aeefff",
  "fffffcff7ffdfffffdbfffffee6fffff7g15/bffffdfffffaaffffaf36ffefffffeg151/effffff2g22/bf",
  "ffffaffffff3ffffag11/7fffff7g59/7eg27/eeeg11/7g10/7fffff7g12/eg40/3ffffffbffffffffdfd7",
  "ff9f9fffbfffffff33ffff77g11/7g22/bbg68/bg23/eg11/eg11/ag41/efffffeg32/eg26/eg62/2g15/b",
  "g19/7fffbf3fffff7fffbg25/ag147/bg34/9bg10/bg23/dg11/bg11/dg29/efffffeffeffffffffcff7ff",
  "ffffffdg11/dff7fffff7fffff7g26/eg37/bffffbfeg28/eeffffbbfffbeg10/bffffffeffffbg11/bfbg",
  "52/dg17/7g51/dg31/bfffff5g15/bf9fff9fbg33/df5g179/dg35/77g16/7g29/dg13/"]

/-- Packed bitset 38 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask38 : Nat := sunMask% [
  "ffff3ffffa2fffeabfffef3fffef6g17/bfffff7ffffbg10/eg11/eeefffefffffef2fffeaffffff3fffef",
  "effffb7g243/dfffffffbfffffffff8ffaffcfdfffffffffdfafffaf9affffffff9fbbffffbbffffffffdf",
  "fbffffffffbffbffcfcfffbffaffdf9fffcfcfffffdg17/7ffffb77ffff77fffbf7fffffffffb7fffff73f",
  "ffbfbfffbfbffff77fffbfbg16/73g22/77ffff5ffffeeg17/4ffffe67fffeg11/effffffdg11/7fffff5g",
  "29/cfffffc7ffff5fffdfd7ffffffffcfb2fffa96fffff6fffbf7fffaffff9a9ffffebaffdfdffffb93ffe",
  "ef7fffbffffeedg16/bffff8f92ffcedg11/bbfffbffffdb9bg10/dfffffffffdbbg16/b9bfffbfbffffff",
  "ffdf9bffffdfffffffffdf9g17/dfffffdg11/2fffffcg11/6fffff0ffffb8ffffb5g10/bffffffcg17/cg",
  "11/8ffffbg12/4ffffb1g125/7ffffaffffeaffffbf6fffefefffef2ffffbag11/ag10/bafffeeffffff7f",
  "ffee6fffaaffffaf3g27/9f9fffffbg15/dfdfffbfb7g11/7ffffffff9f9fffffb7g26/9f97g17/7ffdfd7",
  "ffdg11/cfd6ffcec7g26/eeeeg23/7ffdfd7ffffffffcffefffefeffefe6ffeeffffdfd7g140/9bbbffff7",
  "7ff9bf3ffffffffdb3ffffff3fffffbffffb3fffffffffbbbffdff7ffbbffff9fbbffffffffbff3fffffff",
  "fdf77g130/afffffcbfffffbffffdffffffbg10/9effffaafffffbffffag11/bbg28/8affffdfffff9bg14",
  "/dfeeffdeffffff76ffdfffffdfeg10/eeeg11/7g10/7fffdf77g15/efeffdf66ffff6fffffffffdfdffff",
  "fffffdf13ffdf13ffff7fffbf77ffdf9fffbffbffff73g16/77g20/dfb3g17/7ffdf57ffbfffffffbfffef",
  "eg11/effffebffffeafffbefffffebfffbg11/eeffffffbfffefeffffeffffafag15/eeeg132/3g15/af2f",
  "ffffffffbfffffag11/efffffbfffffbf3fffff7fffbf3g11/eg11/afffffafffefffffff7g122/9ffffff",
  "ag16/cg17/8affffeeffffbbg11/eg10/ceffffefffffag11/8ffffffeffffdffffffff7ffffffffcffeff",
  "effeffffffffcff7ffffffffcff7ffffffffdffffffff7fffff7ffffffffdff7g14/efffffcffffffff7ff",
  "dff7ffffbfffffeffffbaffffbaag16/eg11/eeffffbbfffbeg10/bbbffffeg11/effffbfbffffeeffffef",
  "fffbbbfffffffffe7g15/df4ffffe4ffffeffffde5ffffe6g11/cg11/7g27/df4fffde5fffff5fffbfffff",
  "ff7fffdfdfffdf5fffff7fffbf7fffffdfffbfdfffff7fffbfffffffdg15/df5g11/dfffffffffbf7fffff",
  "dfffdfdg125/57ffff7fffffdfffff57g16/dffffff7ffff77g22/57ffff57g11/7g10/dfffffdfffffff"]

/-- Packed bitset 39 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask39 : Nat := sunMask% [
  "g10/7fffeaffffef7g29/7g15/eg11/eeefffefffffef6fffebg17/b7g261/cffeg14/dfffffffdfffffff",
  "ffdg17/dg29/dfdg29/7ffffb77g11/7g16/7bg16/77fffbfbg16/73g22/7g36/7g15/effffffdg11/7g35",
  "/eg11/7g15/eff6fffad6g11/7g15/efaffffdffffff7ffeef7fffbffffeedg16/bffffefdag50/dg20/bg",
  "14/dffbffffdg76/bdffffbg36/dg16/bg17/b7g130/affffeaffffff6fffffffffefeffffbg12/eg11/ef",
  "fffeg11/e6fffaaffffag62/7g20/dfdffffff7g26/bg23/dg17/efffffcec7g53/7ffdfd7g20/efefffff",
  "ffffdg143/9bfbffffffffdff7ffffffffdbfffffff3fffffbg15/bfbffdff7ffbbffffbffbg11/bffffff",
  "ffdf7g144/bg35/bg17/bg59/eg33/eeeg11/7g16/77g17/effffeg29/77ffdf53g11/7ffdfdfffbffbfff",
  "f73g16/77g23/3g20/df7g15/efeg27/bg23/eg11/efefffffffffeg168/af2g15/bg11/eg13/7fffff7ff",
  "fbf3g23/afffffag141/bg34/9bg34/cfffffefffffag11/dg29/effeffeffeffffffffcff7ffffffffdg1",
  "1/dffffffff7fffff7g26/eg37/effffbfeg28/eefffffbffffeg10/bfbffffeg11/effffbfbffffeg10/b",
  "g12/7g23/dfffffffffdfdfffff7g51/dg13/7g11/7g11/5g17/dfffbfdfffff7g27/df5g167/7g11/dg17",
  "/dg36/7fffff7g22/dg13/"]

/-- Packed bitset 40 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask40 : Nat := sunMask% [
  "g501/b77ffff77g15/bffffff7g17/77fffbfbg16/73g22/7fffff7ffffeeg17/effffeeffffeg30/7g35/",
  "efffffe7ffff7fffffdg16/edg21/dfdfffffffffdfffffffdfffeeg10/eedg21/cfdfffdfdg16/bg18/dg",
  "28/bfbg14/dffbffffdg29/dg35/7g11/dg23/dg17/dg29/dfffff7g125/7fffffffffefffffff6fffefff",
  "ffefefffffeg27/eg11/ef6fffffffffaf7g27/9fdg87/9fdg21/dff7ffdg11/efffffcec7g53/7ffdfd7f",
  "fffffffdffffffeffffefe7ffefffffdff7g140/dbfbfffff7g14/dbfffffff3fffffbg15/bfbffdff7fff",
  "bffffdffbg11/3ffffffffdf77g148/dg17/dg12/bg46/dbffffdffffffbg16/eeffdfffffff76ffdfffff",
  "ffeg39/df77g17/effff66ffffeg24/3ffdff3g20/bffbfffff3g17/7g20/dff3g20/dff7ffbg25/effffe",
  "g10/bg23/eg11/efeffffeffffbg17/efeg132/3g15/af2g15/ag17/bg17/bfbg23/afffffbg11/7g122/b",
  "ffffffag16/cg17/9bg23/eg10/ceffffefffffeg44/effeffeffffffffcg11/dg11/dg14/7g26/efffffc",
  "g11/dff7g10/efffffeffffbfeg16/eg18/bffffeg10/bfbg16/effffbfbffffeeffffeffffffbg10/7g17",
  "/5fffffdfffffffffdfdfffff7g11/dg39/dfffffdf5fffff7fffbfffffff7g11/5fffff7g11/dfffbfdg3",
  "3/df7g11/dfffffffffbf7fffffffffdg127/d7g16/57g16/dg11/77g23/7ffff5g12/7g16/dfffffff"]

/-- Packed bitset 41 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask41 : Nat := sunMask% [
  "g496/7ffffb77g11/7g16/73g16/77fffbfbg16/73g28/5ffffeg25/7g15/eg18/7fffff7g47/dffffffff",
  "fefbffffadg16/bg11/ebg11/bfffeffffffbffffeedg16/bffffefdg17/bbg34/bg18/bg14/dfdfffffdg",
  "71/effffbbffffbg48/affffbg144/7ffffeffffefffffff6fffffffffefeg17/ag11/ag11/7ffffe6fffe",
  "effffag29/df9g30/7g20/dfbfffffbg27/bfbg27/dg11/dfdfffdfd7g53/7ffdfdg24/7g152/9bfbfffff",
  "fffdff7ffffffffdbfffffff3fffffbffffbg10/bbbffdfffffbbffffbfbbg11/7g148/cffffffbg22/9ff",
  "fffag11/ag11/bbg28/dg29/eeg33/eeeg11/7g16/7g18/effff7g27/df17ffdf53g11/7ffff9fffbffbff",
  "ff73g17/7g22/bbg68/bg47/bg152/3g17/2g15/bg23/bf7fffffffffbfbg23/ag147/bg34/9bg34/dg11/",
  "bg11/dg29/cffeffeffeffffffffcff7ffffffffdg11/dffffffff7fffff7g26/eg25/bg11/affffbfeg28",
  "/eefffffbfffbeg10/bfbffffeg11/effffbfbg70/7g51/dg29/dfdfffff5g17/dfffbfdg33/dg25/7g137",
  "/57g16/dg53/57g28/dg13/"]

/-- Packed bitset 42 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask42 : Nat := sunMask% [
  "g501/b7g22/b7fffff7ffffffbg15/bfbg16/7bg22/7fffff7ffffeg23/e67fffeg11/eg24/7g35/e7ffff",
  "7fffffdg16/adg10/bg12/dg17/9fffeffffffbffffffdg16/bffffefdfffeedg11/bbffffffffdb9bg21/",
  "bg19/bfffbfbffffffffdfbfffffdg29/dg41/3ffffbbffffbg66/7fffff3g125/7fffffffffefffffbf6f",
  "ffffffffef3fffffag11/ag11/ag11/7fffef6fffffffffaf7g27/9f9fffffbg21/bfb7g11/7g44/bg23/d",
  "fd7ffdg11/dff7ffdfd7g53/7ffdfd7g23/7ffffffffdff7g140/9bfbffffffff9ff3ffffffffdb7g17/bg",
  "10/bfbffdff7ffbbffffbffbg11/7ffffffffdf77g130/afffffcg18/bg10/9fffffag11/ag41/deffffdf",
  "fffffbg16/eeg22/eg41/77g17/effff76g26/dff3ffdff3ffffffffbff7ffffffffbffbg23/7g23/bg17/",
  "7ffdg17/efeg16/ebfffffffffbffffffebg15/efffffffbfffefeffffeffffag17/eeg133/3g15/bf2g15",
  "/bg23/bf7fffffffffbfbg23/ag17/7g122/bffffffbg34/9bg34/dg35/dg17/cffeffeffeffffffffcff7",
  "ffffffffdff7ffffffffdg14/7ffffffffdff7g32/dfffffffbg11/affffbfeg16/eg11/effffffbfffbeg",
  "10/bfbg16/effffbfbfffffeffffeffffbbbg39/effffdfdffffe6g11/cg11/7g27/dfffffde5fffff7fff",
  "bfffffff7fffdfdfffdf5g11/7fffffdfffbfdg33/dg25/7fffffdfffdfdg125/57g16/77g28/7g23/57ff",
  "ffdg29/dfffffff"]

/-- Packed bitset 43 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask43 : Nat := sunMask% [
  "c3f14ff6f48bcaf800cff019dff113d3ffaacaff0fd2f003c6f09fdbf9ffffff00c7f055f7f526e2f7f1c2",
  "f958cff040c2f201cef144cff491d3f111d31100f63127ee2300c20f6cc64500c2218aca8f00cf4122eff3",
  "99dbfb88ea9910c65111d33106ca1527f26b00cf0540c6f320cf0144cf4515d331ffda8904f22001da000f",
  "d2102af62211d3118ada8ffff20012d601ffffff99fb9940d6f011d31164d64545d248ffffff40f2f3f2f6",
  "2fffffff11d311f88a89f9ffaaffffffff8a8af88e88f88a88facaaff88a88ff8e88f99bf9ff8a89f88ec8",
  "f99fd9fe8f8ff99ad8fc8f8ff88afaf9df99fcceccff9b99008a4100faf001defff8fa44599f51208fc0fa",
  "cacf009a4446ce4cd99bf99f8aef009e4033fb7344aa45018a4c068f40ffffff00fe4444fe54f1fb5922ae",
  "23f2faa3ffee6fffffffaaaea322aa27aaeaafffffff62ae33bbbffbffffff62ae6f33bb3f3fbb3f23aa7b",
  "22ff2362aaf322be2366ef6777ff7754c65544f6f44dce7544f6546efe76c4c754ffffff45c65c56e654df",
  "dfdffccedcc5c6f4dddfdd44c65fcdffdef4cff475dff74fce5466e676dddfdd1f931111f3f199db99ffff",
  "ff19bf11119313fbdb9f1f9313f39f11db9bd9999b9b1f975911973315b315ffffff119f115193f373b733",
  "55df57ffffff11931113fbb1ffffff3193111b971133b33f9bdb9f3193199b9f9999bfd999db99ffffff55",
  "d7559d9f9d11df59g12/1197f355d7d5199311a2a32380f3a2f3fb0884a32088a700d4f74c8aeb8f88a342",
  "ceefccbbbbff8cab9e80a740f1b311c4e74f81a348c0ff01d4e7f680f700dcef44f1f31d32af6b3fff2013",
  "cf0f108f001a8f0410cf209acf8ff08fff928f00f99fd99c8f88108ff01f9f1336af2f5fdfdd108f0050ef",
  "f2f08f80dccfcf999f99119b9d11fbb531df9599ff9d1b9f9f119bb5ffffff119b9557dfd7ffffffb9bb9d",
  "1f9ff5119f95fffffff19bdd119f95519ff733bfb7f5dfd5919b95008a8f00f2a001caf0488280g12/8aca",
  "df2fa2a2828f80ffffff888a8f0086d237f3b3048ac51193d9008ff040f2f201868046c6cc5fdfd5g120/8",
  "f8aaf11fff1f1ce20888afe1886f00f8260fffffff082200fa6e0999ff9888aa800866011f331049f25019",
  "26ff88fa866a6f2089620dcceed119331g120/88fa8ba8faaaa9fa8affffff99ff9b88fa8a8afaff88ff8a",
  "affeaa9ffbfb88fe8aabfeeffffffffcfb8fffffff88ff8afafafa98ff8accffcef9fb9b44f645c8faf889",
  "da88c4c6ff08c6000fc2249acb8f00cf2f02ce8099fbd9ffffff01c64211d35f04c20547c7fc88cf8840c2",
  "f200c600cccecf33f333898ecf88fea8f7ce008086f0a88608a2a7f28acf9f8086408286109f9fd9ffffff",
  "f8866091971f8f8f158dcec8808ff0c0f7fff2f6f2ffffff91d711f2ffe3fbffbbg13/aa6a2f2f6a2fbffb",
  "ff2a6a2ffaea2fbbffbfbbfbbf2a7e2f3b7b3f6a6a7f7e6eef2afa2f2a6f2ffb6a3f6e6e6f3b7b3g120/08",
  "f2c319f3bfffca800f82a0aaa6a2088282aaeaaf0882ff0f8680f99bd98faaf8899eeaf9939f1f93f50d82",
  "c8088f807aaff2289e88fcc7cf9ff39110820100ffffcdcecc40960008860000aff29bdb9f088f00028610",
  "999bdda89bf8f08650119f1186824d0182ff119f156082ffffffffccc74415935199fb9950f228f1fe4888",
  "fe88488608139b19ffffff00820f028688dddfdfc8fa8800864a31f3190c824f018f48f8af0851b3fbffff",
  "ff44c64efffffff7f6c5f7f664f7de44f7c6fcffe667ffc645ffcedff7c645f7f777ffdfddffcecef7d755",
  "ffd7f5f7c645f7f64dfffffff7c6f6f7ce44g12/0fca090ffa288fcacf0f8a1cff8f080f8f08cfcecf0fff",
  "08ffffff9fbbfb9f8acf0f8e681ffb190f8a4fffffffff8f0f5f8afaff8e084fce4f1fbf19d5f31b75f339",
  "ffffff5593195d9719d5971ddfdb9ff5931977b73bffffffdd9f995597d975931955bbfd55b359579f1f55",
  "93fb559f1b55df5d5d93598fabc9c4f76489cbc890cb40f887f8a2af629bdbdf80a34082a740999bf989cb",
  "c8888ff89193719483458183f8808f40cf83f2a6af6fcccfcc9f935110c209ffffff45ce6711db110ac611",
  "00c311g12/02c60199dbd988fa8f04d64911d3138cca8f01c24f98cf8948c2f320c6f1f6e76711d31159f3",
  "1151f37151db11d19311g12/dbdbdf519311739711ffbbffdd9b9953975151931175931fd39f79f19f1151",
  "d3f3ffffff55d755519311"]

/-- Packed bitset 44 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask44 : Nat := sunMask% [
  "c2f14ff6f489caf800cff019d7f111d3ff8acaff0fc2f002c6f099dbf9ffffff00c6f055d7f526e2f7f1c2",
  "f800cff040c2f200c6f044cff411d3f111d31100f22123ea2300c20f4cc64500c2018aca8f00cf0122eff3",
  "99dbd988ca8900c64111d31104c20523e26b00cf0140c2f300cf0144cf4511d311ffda8900f22001da000f",
  "d2002af62211d3118ada8fffd20002d600ffffff99db9900d6f011d31144d64501d248ffffff40d2f2f2f6",
  "2fffffff11d311f88a89f8ffa8ffffffff8a88f88e88f88a88faca8ff88a88fa8e88f99bd9ff8a88f88ec8",
  "f99b99fc8f8df98ac8f88f8ff88afaf99f99fcceccf99b99008a4100faf001cafff0fa40199f51008f40fa",
  "cacf008a4046ce44999bd98f8acf008e4033bb73048a45018a48008f40ffffff00fe4044fe44f1fb5122aa",
  "23f2fa2367ee67ffffff2aae2322aa23aaeaafffffff22ae23bbbbfbffffff22ae6f33bb3f37bb3723aa6b",
  "22ff2362aaf322ae2366ee6777ff7744c65544f67445ce5444c6546ee67644c654ffffff44c65446c654dd",
  "dfddcccedc44c654dddfdd44c65fcdfedcf4cff455d7f74fc65466e676dddfdd1f931111f3f199db99ffff",
  "ff1997111193119bdb9f1f9311f39711999bd9999b991f9751119311159315ffffff119f115193f333b733",
  "55d755ffffff11931111f331ffffff11931119971133b33f9bdb9f1193119b9f99999bd9999b99ffffff55",
  "d7559d9b9d119f59g12/1197f155d755119311a2a32380f320f1eb0080a30088a700c4e7448aeb8f80a300",
  "ceefccbbbbfb88ab8880a74091b311c4e74f81a34880ff00c4e7f680f700c4e74491b31132af231fff2011",
  "cf0f108f00188f00108f009acf8ff08fff128f00999fd9988f88108ff01f9f1136af2755df5d108f00508f",
  "f2f08f00dccfcf999f99119b9511fbb511db95999b9d199f9f119b95ffffff119b9557dfd5ffffff999b9d",
  "1f9fd5119b95fffffff19bdd119f95519bf733bfb755dfd5119b9500828f00f2a001caf0008280g12/8aca",
  "8f2fa2a2028f80ffffff888a8f0086c033b3b30482851193d9008ff040f2f200868044c6c455d7d5g120/8",
  "f8aaf11fff1f1ca20888af80886f00f8220fffffff082200f8620999bf9888aa8008660119331048f25018",
  "26ff88fa862a2f2008620ccceec119331g120/88fa8b88faaa89fa8affffff99ff9b88fa8a8afaff88ff8a",
  "aafeaa99fbdb88fa8aaafeeffffffffcfa8fffffff88ff8ac8fafa88fe8accfece99fb9b44c64588faf889",
  "ca8844c6ff08c6000fc2008aca8f00cf0f02c60099dbd9ffffff00c64011d31f04c20545c6fc88cf8840c2",
  "f200c600cccecf33f333888e8f88fea8f1ce008086f0888600a2a6f28ace8f808600828600999fd9ffffff",
  "f0864091971f8f8f05898ec8808ff0c0f6ffa2f6f2ffffff919711f2afa3fbffbbg13/aa6a2f2a6a2fbffb",
  "ff2a6a2ffa6a2fbbffbfbbfbbf2a6e2f3b7b3f6a6a7f7e6eef2afa2f2a6f2ffa6a2f6e6e6f3b7b3g120/08",
  "f28119f3bff9ca800f82802aa6a2088280aaeaaf0882ff0a8680999bd98f8af8888ec8f9939f1d93f50982",
  "c8088f806aaff2088680fcc6cf19f39100820100ffffcdcecc008200088600008ff09bdb9f008f00028600",
  "999bd9888af8f08640119f110482050182ff119f114082ffffffff44c644119311999b9900f228f1ca0888",
  "fa88088608119319ffffff00820f028608dddfdd88fa8800864811931904820d018f48f08f085193fbffff",
  "ff44c64cfffffff7c645f7f664f7ce44f7c6f4ffe666f7c644ffcecff7c644f7f777ffdfddffceccf7d755",
  "f7d7f5f7c645f7f64cfffffff7c6f6f7c644g12/0f8a090ffa288fca8f0f8a08ff8e080f8f08cfcecf0fff",
  "08ffffff9f9bd98f8a8f0f8e481ffb190f8a0dffffffff8f0f4f8afaff8e084fce4c1f9b1955931955f339",
  "ffffff5593195d9719559319dfdb9f55931977b73bffffffdd9b995597595593195593fd559359559f1f55",
  "93fb55971955d75d5593198f8bc9c4f76489cbc8808340f887f0a2af629bdbdf808340828740999bd9888b",
  "c8888ff89193518483458183f8808f40cf83f2a2a76fcccfcc9f935100c201ffffff45ce4511d31108c601",
  "00c201g12/02c60199dbd988ca8f00c64111d3118cca8d01c24f88cf8940c2f300c6f166e66711d3115193",
  "1151f33151db11519311g12/dbdb9f519311539711fbbbfbd99b9951975151931155931f519f59519f1151",
  "93f3ffffff55d755519311"]

/-- Packed bitset 45 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask45 : Nat := sunMask% [
  "c3f14ff6f48bcaf800cff019d7f113d3ffaacaff0fd2f003c6f09fdbf9ffffff00c7f055f7f526e2f7f1c2",
  "f950cff040c2f201cef144cff411d3f111d31100f63127ee2300c20f6cc64500c2218aca8f00cf4122eff3",
  "99dbfb88ea9910c65111d33106c21527f26b00cf0540c6f320cf0144cf4515d331ffda8904f22001da000f",
  "d2102af62211d3118ada8ffff20012d601ffffff99fb9940d6f011d31164d64545d248ffffff40f2f3f2f6",
  "2fffffff11d311f88a89f9ffaaffffffff8a8af88e88f88a88facaaff88a88ff8e88f99bf9ff8a89f88ec8",
  "f99fd9fe8f8ff99ad8fc8f8ff88afaf9df99fcceccff9b99008a4100faf001defff0fa44599f51208fc0fa",
  "cacf009a4446ce4cd99bf99f8aef009e4033fb7344aa45018a4c068f40ffffff00fe4444fe54f1fb5922ae",
  "23f2faa3ffee6fffffff2aaea322aa27aaeaafffffff62ae33bbbffbffffff62ae6f33bb3f3fbb3f23aa7b",
  "22ff2362aaf322be2366ef6777ff7754c65544f6f445ce7544f6546ef67644c754ffffff45c65c56e654df",
  "dfdffccedc45c6f4dddfdd44c65fcdffdef4cff475dff74fce5466e676dddfdd1f931111f3f199db99ffff",
  "ff19bf11119313fbdb9f1f9313f39f11db9bd9999b9b1f975911973315b315ffffff119f115193f373b733",
  "55df57ffffff11931113f3b1ffffff3193111b971133b33f9bdb9f3193199b9f9999bfd999db99ffffff55",
  "d7559d9f9d11df59g12/1197f355d7d5119311a2a32380f3a2f3fb0884a32088a700d4f74c8aeb8f80a342",
  "ceefccbbbbff8cab9e80a740f1b311c4e74f81a348c0ff01d4e7f680f700d4ef44f1f31d32af6b3fff2013",
  "cf0f108f001a8f0410cf209acf8ff08fff128f00f99fd99c8f88108ff01f9f1336af2f5fdfdd108f0050ef",
  "f2f08f80dccfcf999f99119b9d11fbb531df9599ff9d1b9f9f119bb5ffffff119b9557dfd7ffffffb9bb9d",
  "1f9ff5119f95fffffff19bdd119f95519ff733bfb7f5dfd5119b9500828f00f2a001caf0408280g12/8aca",
  "df2fa2a2028f80ffffff888a8f0086d237f3b30482c51193d9008ff040f2f201868046c6cc5fdfd5g120/8",
  "f8aaf11fff1f1ce20888afe1886f00f8260fffffff082200fa6e0999ff9888aa800866011f331049f25019",
  "26ff88fa866a6f2009620dcceed119331g120/88fa8ba8faaaa9fa8affffff99ff9b88fa8a8afaff88ff8a",
  "affeaa9ffbfb88fe8aabfeeffffffffcfb8fffffff88ff8afafafa98ff8accffcef9fb9b44f645c8faf889",
  "da8844c6ff08c6000fc2249acb8f00cf2f02c68099fbd9ffffff01c64211d35f04c20547c7fc88cf8840c2",
  "f200c600cccecf33f333898ecf88fea8f7ce008086f0a88608a2a7f28acf9f8086408286109f9fd9ffffff",
  "f0866091971f8f8f158dcec8808ff0c0f7fff2f6f2ffffff91d711f2ffe3fbffbbg13/aa6a2f2f6a2fbffb",
  "ff2a6a2ffa6a2fbbffbfbbfbbf2a7e2f3b7b3f6a6a7f7e6eef2afa2f2a6f2ffb6a3f6e6e6f3b7b3g120/08",
  "f2c319f3bfffca800f82a02aa6a2088282aaeaaf0882ff0f8680f99bd98faaf8899eeaf9939f1f93f50d82",
  "c8088f807aaff2289e88fcc7cf1ff39110820100ffffcdcecc40960008860000aff29bdb9f008f00028610",
  "999bdda89bf8f08650119f1106824d0182ff119f156082ffffffff44c74415935199fb9950f228f1fe4888",
  "fe88488608139319ffffff00820f028688dddfdfc8fa8800864a31f31904824f018f48f0af0851b3fbffff",
  "ff44c64efffffff7f6c5f7f664f7de44f7c6fcffe667f7c645ffcedff7c645f7f777ffdfddffcecef7d755",
  "ffd7f5f7c645f7f64dfffffff7c6f6f7ce44g12/0fca090ffa288fcacf0f8a1cff8f080f8f08cfcecf0fff",
  "08ffffff9fbbfb9f8acf0f8e681ffb190f8a4fffffffff8f0f5f8afaff8e084fce4f1fbf1955f31b75f339",
  "ffffff5593195d971955971ddfdb9ff5931977b73bffffffdd9f995597d975931955b3fd55b359579f1f55",
  "93fb559f1b55df5d5593598fabc9c4f76489cbc890c340f887f8a2af629bdbdf80a34082a740999bf989cb",
  "c8888ff89193719483458183f8808f40cf83f2a6af6fcccfcc9f935110c209ffffff45ce6711d3110ac611",
  "00c311g12/02c60199dbd988fa8f04d64911d3138cca8f01c24f98cf8940c2f320c6f1f6e76711d31151f3",
  "1151f37151db11519311g12/dbdbdf519311739711ffbbffdd9b9953975151931175931f539f79f19f1151",
  "d3f3ffffff55d755519311"]

/-- Packed bitset 46 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask46 : Nat := sunMask% [
  "f9dfffeffeffbbfbff2eefff7ddfffbfdbffbffbffffffff33ffffbffbffffffff3bg10/27eafff1cfff7c",
  "cfffe8eaff33ffff64cffffffbfff9ff93f8ff3fffff77ffffffecff57aefbbbfafbbf8cffd3bbfff3dfff",
  "ffcfffdfbeff7bffffffefffdfeffffbccfff7dbfffbb8ff33cdffff9dfb33ffffffc5fe77ffffff6fff77",
  "effe7efdffffeffeffffffff57ff77ffffffddffff6ffef6ffffff65fed7g12/45fff7f7ff7fffffff7fff",
  "77ff9f9ffbffbbffffffffabbafeeefeff9a9ffacabffeae9afffffbff9bfbffeeffffbffbffffffffbfff",
  "fb9efffecffffaeafafbdfbfffdfffffdbbbf99fdbffffff3bg12/df5fac9fdbfefedf049ed657ff7fdb9b",
  "fbdfcffffebe72ffffff66baf76dfefff68ff2ffffff1fffff66fff7f9fb7bf7ff77f6fff7ffff7fffffff",
  "eefef7ffffffeeeeg28/ee7g13/67eeff66g10/76ff7767eff77fff7fffdfdfe4fef77ffff7e6ffff7ffff",
  "7ecdfdfffffff4fdedff7fff7dfdfdffddfdffffff7ffffff64cedffffffff6fff775fff7ffcff6eeefffd",
  "ddfffffff1f91fbffbbfbffffffff5dff5fbddb9ffbff9f1fdf9fffffffdbdbdfffffff7fff7fffffff35f",
  "b9ffffffff5dffff1fbff73ff3f55g11/dbf9bdfffbbg14/df57ffbfbfdfdf9ff5df1bdfffffdfbfdbdddf",
  "dg14/d9f9f57dg21/55dff75ddf37ffbf33a2fbb3fbfbbbafaf32eeff76ffffffeeefffaeaf72ffffffbfb",
  "bfffeeffefaaff2ffffffe7efffa3afffe6fff7f6eff6b2ff73feeff7fbfbffffff7fffff777fff7f7ffff",
  "f7fff77g14/eg23/eff6ffffff7fefff7fffffffeff6ffffffffeff6ffeg10/19fdfd5fbb7bbfff7ffffff",
  "dfdfffbd9bffffffff95fff7d7fff7fffffffdffffbfbff7g13/19fff959fffddg11/5ffff9ddbb7f79f9g",
  "10/bff6ffbb3g12/8aceff2faeb393fff3fffffffeceffffaff3ffffff66ced79b9ffb0e8ff342fff7138f",
  "f367efffdfdff7g124/bf91fff3fffffffeebfe7efef6bffefbfffffff4ce321ffff39bdffbcecefeg12/3",
  "5dfb701dffffecffa66eef67cdf76dfdfff1fdb33g121/9ffdbbafebbbbffbbffffffddffdffcfafbfafaf",
  "f8cff9fbffffb9ffbfbfffefeabfeg11/bbfffffffcdfffefefefe9fffbaccfffff9fbbbf7fff7g18/4ede",
  "76efdfffdfdfdfffffff7fffffdfffdfffffff6ffe76ffffff76ded757dfffffffff4fffff56ff76g13/9d",
  "fdfddffffffff33f7bff3fddf5fbfbffb9bdf9fbfbffb9fff739f9fdbfffffffbbf73ffffffbf9f97bddff",
  "bb7bff3f1fffff3fff3g13/7fffbfbffbbg13/efef7fefffffbffbff6bef2fffff3ffbg10/aaff2fffffff",
  "6aebff7eeffffaff6f2eefaffffb3f7eff7fffff7g121/9fff3fffffffffbf32ffbf2fffff7af9affaaeaf",
  "fffffff3ffff3fb9bfbefeefebbbffbg12/2d8efb2caff27aeff238fffafccfffbffbf3g121/bfffbf8faf",
  "ffbfffbffffff6ccefeffbbfbfffffffe8eff3bfffbfffffffcfefe2eaefaffffff2c8aff298ffbfdafff7",
  "9fbfbffffff7ccg10/7ffdff7ff77ffff7fffeffeffff77ffdfdffffffff7cf77f7ff77ffdfdfffcfdefff",
  "f77fffffff7dfd7f7g15/7f7cff6g14/df9fcfffbbfffbffefebbeffefdeffffffefefffcfff9affffffdf",
  "fffbdfdfdfffeffaffffffffdbdfffffffffcfffdfebfbffdffbcfcfffdfffbbfffffff5ff7bffffffffbf",
  "3b5ddf7ffdbf9fdfdf9fffdf5b77ff7bffffffdfdfdfffbffbffffff77ffffddffff5fffffd5ffff559f3b",
  "55dfff5ddf7bffbfdbdfff7fbbfffbbeef7afeeffebebffb9bffdf9daf5bfbff739b9ffbddcfdebaaffaff",
  "ffffbc9fdfd98ffb9cfff2ffeff2beaf7fffffff9fff77g121/dff5fd5ff777fff7fffff77g16/dfddffdf",
  "f7ff77ffffffddffdg13/75ffdfd7fffff5fff755fff7g18/"]

/-- Packed bitset 47 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask47 : Nat := sunMask% [
  "f1dfffeffeffbbfbff26efff7ddfffbfdbffbffbffffffff33ffffbffbffffffff3bg10/27eafff1cfff7c",
  "cfffe8eaff33ffff64cffffffbfff9ff13f8ff3fffff77ffffffecff57aefbbbfafbbf8cff53bbfff3dfff",
  "ffcfffdfbeff73ffffffefffd7effffbccfff7dbfffbb8ff33cdffff9dfb33ffffffc5fe77ffffff6fff77",
  "6ffe76fdffffeffeffffffff57ff77ffffffddffff6ffef6ffffff65fed7g12/45fff7f7ff7fffffff7fff",
  "77ff9f9ffbffbbffffffffabbafeeefeff9a9ffacabffeae9afffffbff9bfbffeeffffbffbffffffffbfff",
  "fb9efffecffffaeafafbdfbfffdfffffdbbbf99fdbffffff3bg12/df57ac9fdbfefedf049e5657ff7fdb9b",
  "fbdfcffffebe72ffffff66baf765fefff68ff2ffffff1fffff66fff7f9fb7bf7ff77f6fff7ffff7fffffff",
  "eefef7ffffffeeeeg28/ee7fffffff7fffff67eeff66fff7ffffff76ff7767eff77fff77ffdfdfe4fef77f",
  "fff766ffff7ffff7ecdfdfffffff4fdedff7fff7dfdfdffddfdffffff7ffffff64cedffffffff6fff775ff",
  "f7ffcff6eeefffdddfffffff1f91fbffbbfbffffffff5dff5fbddb9ffbff9f1fdf1fffffffdbdbdfffffff",
  "7fff7fffffff35fb9ffffffff5dffff1fbff73ff3f55g11/dbf9bdfffbbg14/df57ffbfbfdfdf9f75df1bd",
  "fffffdfbfdbdddfdg14/d9f9f57dg21/55dff75ddf37f7bf33a2fbb3fbfbbbafaf32eeff76ffffffeeefff",
  "aeaf72ffffffbfbbfffeeffefaaf72ffffffe7efffa3afffe6fff7f6eff6b2ff73feeff7fbfbffffff7fff",
  "ff777fff7f7fff7f7fff77g14/eg23/eff6ffffff7fefff7fffffffeff6ffffffffeff6ffeg10/19fdf95f",
  "bb7bbfff7ffffffdfdfffbd9bffffffff95fff7d7fff7fffffffdffffbfbff7g13/19fff959fffd5fff7ff",
  "fffff5fff79ddbb7f79f9g10/bf76ffbb3g12/8aceff2faeb393fff3fffffffeceffffaff3ffffff66ced7",
  "9b9ffb068ff342fff7138ff367efff5fdff7g124/bf91fff3fffffffeebfe7efef6bffefbfffffff4ce321",
  "ffff39bdffbcecefeg12/35dfb701dffffecffa66eef67cdf76dfdfff1fdb33g121/9ffdbbafebbbbffbbf",
  "fffffddffdffcfafbfafaff8cff9fbffffb9ffbfbfffefeabfeg11/bbfffffffcdfffefefefe9fffbaccff",
  "fff9fbbbf7fff7g18/4ede76efdfffdfdfdfffffff77fff7dfffdfffffff6ffe76ffffff76ded757dfffff",
  "ffff4fffff56ff76g13/9dfdfddffffffff33b7bff3fddf5fbfbffb9bdf9fbfbff39fff739f9fdbfffffff",
  "bbf73ffffffbf9f97bddffbb7bff3f1fffff3fff3g13/7fff3fbffbbg13/efef7fefffffbffbff6bef2fff",
  "ff3ffbg10/aaff2fffffff6aebff7eeffffaff6f2eef2ffffb3f7eff7fffff7g121/9fff3fffffffffbf32",
  "ffbf2fffff7af9affaaeaffffffff3ffff3fb9bfbefeefebbbffbg12/2d8efb2caff27aeff238fffafccff",
  "fbffbf3g121/bfffbf8fafffbfffbffffff6ccefeffbbfbfffffffe8eff3bfffbfffffffcfefe2eaefafff",
  "fff2c8aff298ffbfdafff79fbfbffffff7ccg10/7ffd7f7ff77ffff77ffeffeffff77ffdfdffffffff7cf7",
  "7f7ff77ffdfdfffcfdeffff77fffffff7dfd7f7g15/7f7cff6g14/df9fcfffbbfffbffefebbeffefdeffff",
  "ffefefffcfff9affffffdffffbdfdfdfffeffaffffffffdbdfffffffffcfffdfebfbffdffbcfcfffdfffbb",
  "fffffff5ff7bffffffffbf3b5ddf7ffdbf9fdfdf9fffdf5b77ff7bffffffdfdfdfffbffbffffff77ffffdd",
  "ffff5fffff55ffff559f3b55dfff5ddf7bffbfdbdfff77bbfffbbeef72feeffebebffb9bffdf9daf53bbff",
  "739b9ffbddcfdebaaffaffffffbc9fdfd98ffb9cfff2ffeff2beaf7fffffff9fff77g121/dff57d5ff777f",
  "ff77f7ff77g16/dfddffdff7ff77ffffffddffdg13/75ffdfd7fffff5fff755fff7g18/"]

/-- Packed bitset 48 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask48 : Nat := sunMask% [
  "fbdfffeffffffbffffaeeg15/bg12/bffffbg31/cfff7fdfffebefff3bfffffecg10/dfff7feg22/efffff",
  "fbffff9cfffbg12/effffffeg16/effffbceg11/cfff7ddfffffdfffbg23/7fffffffdg16/77ff77g17/ef",
  "ffffff5ffd7g12/d5fff7g17/7ff9fdffbg12/affag13/bdffffeafdafffffbg31/b9ffffecg11/dfffffd",
  "fffffdbfbf99fffffffffbbg17/dg10/9f9fffffff7fffffffdfdfffffff7g14/dffffffdffbffffff9fff",
  "fff7fff7f9fb7ff7ff7ffffff7ffff7g19/eeg31/e7g13/7fffff6eg10/7fff77fffff7ffff7fffdfdfeff",
  "fff7g17/eg22/7ffffdg22/edg21/eff6g16/7fb3g29/bg19/bdg20/5ffdffffffff5fffff5ffff73ff7f5",
  "dg11/dbfdbfffffbg28/dfffdfdbffffffffbffbdddfdg19/57dg21/55dffffddf7fffbffbaafff3fbffff",
  "afaff2g12/eefffffeaffaffffffffbbffffeg28/efff7feeff6baff7ffeeff7g10/7fffffff7g55/eg23/",
  "eg11/efffffeg10/99fdffffffffbg71/9dfffffffffddg17/ddbffff9g15/effbf3g12/8acfffbfaefbb3",
  "fff3fffffffecg16/6fed79b9ffb9fdff3e2fff7b7bff7f7efffffdff7g127/7fff3fffffffeebfeffffff",
  "fffefffffffffdcefe3ffff3ffffffcecg16/7fff781dffffecffee6eff67cdf76dfdfffffdb73g121/dff",
  "fbg25/dg11/dg13/bfbg55/dfbfbfffff7g24/efffffdfdfffffffff7g30/6fef757g10/cffffff6ff76g3",
  "5/3g29/3ffbffbg11/7g17/bfffff3g25/7fffbfffffbg19/eg15/bfffff3g13/eeg10/7ffffffeeffffeg",
  "14/7f7g131/dfff7g12/bffbf6ffffffeffeffag11/3ffff7fffbffefeg21/edceff7ffff6feeff63fffff",
  "feeffffffbf7g127/afffffbg29/e8efffbg11/cffffefeefffffffffefeffad8ffffdeffffbfbffffffff",
  "7cg33/eg20/cg11/dfffffcg41/cffeg14/dg18/bfeg14/eg20/bdfdffffffffeg20/cffffffbfbffffffd",
  "fcffffffffbfffffff7ff7g20/dffdfdfdfdfffdfff77ff7g44/7ffff55ff7f55dffffddf7fffbfdbffff7",
  "fffffffffeffag16/dfffafdbffff73ffbffbffcfdfffeffeg10/dfff8ffbfffffaffeff2ffaf7g11/77g1",
  "21/dffdfffff77ffff7ffffff7g16/dffffffff7ff7fffffffddffdg14/5ffdfd7fffff5g28/"]

/-- Packed bitset 49 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask49 : Nat := sunMask% [
  "f9g17/eg29/bg47/bfffffbfffffdg11/9ffbbf8g23/effbbfaffbffcffdg17/dffefffbg10/dffffffbfe",
  "g11/8ffbffdffffffffbbg23/7fffffffdg29/dfffffffff7fffffff5ffd7g13/5g21/7ffff9fffffbg11/",
  "bg11/9ffffffffeffdg44/efffffefffeffffbg11/bff9ffdbfffffffbg17/dffdfffffdffdg11/bfffbg1",
  "0/7bg19/7fff3g13/7fff7f9fffff7ff77f6fff7ffff7g74/eg15/7fffff7g10/dg29/dg47/dg41/1ff1ff",
  "fffbg23/bff9g17/dg20/5ffdffffffff7g17/dg11/dffdg38/dffdg11/dffdffdg44/5fffffdfffffffff",
  "3f2fff3g11/3g19/eg17/efffffafff2fffffff7g11/6fff7f6fff6f6fffffefff7fbffffffff7g11/7g10",
  "4/9ffdffdfffffbg83/dg17/dffbff7g20/b3g13/ag11/bg29/6ffd7fffffbfefff7f2fff7fffff7f7ffff",
  "fffff7g155/bg82/bbg121/dfffbfefffbg23/bfffffffcg15/bg37/efffefffffefefffffdfffbf7fff7g",
  "34/dg17/dg11/76g31/6fff6g13/bg17/7fff3g35/bg10/77g11/7fffffbf7fff3f3g32/bg20/effffffff",
  "bg26/eg29/effffffffbg134/dfff7g17/7g67/efff7fffffffcfffffefffffffff7g121/bfffffcg35/ef",
  "ffffbg11/cg17/efffffffffbg19/cg14/dff7ff77ffff7ffffffeg10/dg23/dfffffdfffff77fffffff7f",
  "fdg18/7g22/9fffffbbg10/beg22/deg11/bg11/ag10/dg35/bbfffffff5ff7bg28/9g30/bg25/7fffff5f",
  "fbff5fffffffffbffffdfffff7ffffffffefffafffffffefffbffffdffdffdg12/bfdffdg14/cfffffffff",
  "bfefff3fffff2feg15/7g121/dffdffdff77ffff7ffffff7g16/dg20/dffdg14/5ffdg37/"]

/-- Packed bitset 50 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask50 : Nat := sunMask% [
  "ffdffffffefffffbffffefffffdg54/effffefffffcfffffeag10/effffffbg35/bfbfffbfffffffbg41/b",
  "g11/bfffffbfffffffffbfbg10/7g11/7fffff7eg22/7g29/dg35/7fff9f9fffffbbffffffffaffaffeg13",
  "/bfffaf9affffffffdffbg26/bfffffcffffffffaffffbfffdfffffdfbfff9g23/df7fffdffbg16/7fffdb",
  "fbg10/77g20/9ff3g21/b7bffff7ffffff7ffff7g22/eg29/e7g35/77fffff7ffff7fffdfdg51/dfdfffff",
  "dg16/edg21/cffeg16/3ffffbg18/5fffdb9fffffbfffdg12/bdg11/7g11/dg39/bf9fffffbg17/5fffbfb",
  "fffff9fffff9g17/dg17/dg35/3fffff73ffffb3ffffffffaf7afffff7g14/affag20/eff6g14/afffffff",
  "f7ffeffeffff7fffeff7g10/7g63/eg23/eg29/9fdfffffb7fffff7ffffffffdfffffbbg58/9g23/dbb7ff",
  "dg20/7g20/eeg16/cfffffeg13/d7ffffffffdg11/eff7ffefffffdff7g131/3fffffffffbfffffff7ffff",
  "fbffffffffdfbg12/bg23/7ffffffffdffbg11/7ffdfffffdf77g125/bffffbbffffbbg10/dffffbfbfffb",
  "ffffffbg10/bfbg47/bfffffffffbbbfffff7g22/76ffdg50/7g22/76g29/3fffff3ffffffffbg11/bffbf",
  "fffffffdg14/7g17/bffbff3g34/bg29/bfffbeg22/eg17/eeffffbg13/bfffeg134/3g15/bf2g15/ag17/",
  "bfffffffeg29/7fffffafffffafffffffffbf3g129/ag16/cg17/8eg22/eeg11/effffafffffag17/eg13/",
  "dfffff77ffffffffeffeffffffffdfdfffffffffcg11/dfdfffcfdeffff77g10/d7g20/cg19/bg16/bfeff",
  "fffeg29/bg11/eg27/bfffffffbg10/bbg10/7g17/7fffffdfffffdfffdfdfffff7fffffffffdfdg39/df7",
  "fffdfffffff7fffbfdbffff7ffffffbffef7affeffeffbffbffffdfffafdbffff7ffffffbffefdeffeffeg",
  "10/dfffaffbfffffbffeffaffaf7g11/77g124/5fffff77ffff7fffff77g16/dfffffdfffff7g11/dg17/d",
  "g12/7g24/"]

/-- Packed bitset 51 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask51 : Nat := sunMask% [
  "ffdffffffeg10/eg11/dg48/eg10/efffffeeg10/eg13/9bffffbg22/bfbfffbbfffffdg17/dg17/dfffff",
  "fbg16/bg10/bbbfffffffffe7g58/eg11/edg39/bf9fffffbbg34/deg44/effffffffaffffbfffdfffffdf",
  "bbff9g29/9ffbffffffffdef6fffffffffbfbffefffffff77g15/effffeff3g17/7fffbffffff77fffff7f",
  "fff7g51/ee7g39/eff7ffffffffdfdffffeg22/dfdfffffffffdeg10/dg25/dg21/efffffeg13/1ffffbg2",
  "2/db9fffffbg15/dfdg11/7g11/dg162/3ffffb3ffffffffeg23/eff6g20/eff6g23/7ffeffeffffffffef",
  "f7g10/7g39/eg23/eg35/effeffeg11/9fdg27/9bg52/bg29/dbbfffdf9g18/7g15/effffeef7g14/cffff",
  "feg12/ed7ffbffbffeff3ffffffff9fffffefffffdff7g155/bffffffffdg50/bg14/dfffffdg128/bfffe",
  "fbfffffbg15/afbfffag17/bfbfffffffffeg29/efefffffefffffffffbfbfffff7g64/76g35/eg29/3fff",
  "ff7ffffffffbffbg20/dg14/7g11/7fffffbg40/bg29/bg27/eg12/effffeeg18/bfffeg134/3g11/3ffff",
  "f6ffffffffdffffffeg19/bffeg23/effffffff7fffffbffffffffcffffffff3g129/bg34/ceg22/eeg11/",
  "effffafffffeg17/cg13/dfffff77ffffffffeffeg10/dfffffffffcg11/dfdfffcfdg17/d7g20/cg19/9f",
  "ffffbbg11/eg35/bffffffffeffeg10/dg27/efffffffbbg10/7g29/dfffdg65/dfffffdfffffbfdbffff7",
  "ffffffbffeffeffffffffbffbffffdfffef5g12/bffffdg21/affbfffffbffeffaffag14/7g124/dfffff7",
  "7ffff7ffffff7g16/dg23/dg17/dg37/"]

/-- Packed bitset 52 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask52 : Nat := sunMask% [
  "fffffffff7f4fffffffeeff6fffffffffbfffbfbfffffffffbfffffffffdg29/9fbeff3f3e7f2fbfffff5e",
  "ff4ffd3fbfffffff8ffb9ffffbbg13/efbbbfafbbffdffddfbfffffbfbfbfffffffefffbfffffffffb9dff",
  "fffbfag11/affbdfffffdfffbbbfffffff7f676g11/7g14/dedg11/dffffffffdfffff7fff7fffffff5f6d",
  "5fff65dfffffff5f7g17/7f7g10/baffffffffabfffffffffeff9fffdfffffffdcg14/8a9g14/eff9ffffe",
  "fffefffffccefaffffbffddfddff9b9ffffffff4fffcf3g17/cfffffefefff4dff4fffffffbbbfbffaafff",
  "6bf72g15/efffeeff3g13/4fef6f9fbg18/7g71/7ffefffffefff7feffffffeff7fffff7fffffffff6g24/",
  "dfffffffffe77fffffdfffdfdfffefdg16/7dg21/efffffe6g15/1fffffbg17/dfb9ffbfb9g11/dffb9fdf",
  "fbfbbfffff7ffffffff5f79ffffffffbg17/5dfdg18/dfffffff7f7f7g14/dfdffddf5dffffdfffffddg28",
  "/5g20/5d7d5fddfd7fffffff0ffb2ffffffffaff3g14/efbffeeff6ffffffffbffffcaffff2aff2fffffff",
  "5g11/afff3f4eff7fefffffceff6f9g15/effff7ffeeff6g13/efffffccfffffffdfffdfdffffffffeeg19",
  "/ddg13/dcffcffcfdffddfdffffffff9fffdg21/bfdfffffffdfffdffffdffffffffbbbbfffbg28/bfffff",
  "bbffffdffdff99b9ffffffff7f6f5f7fffbfffbf3g13/acadfffeff7fbg12/8a9fffaff3fffffff6fad5ff",
  "b7fbfeeff7f2f2f3ff8ffdf6e6ffffdfd7g136/bbg17/bg11/dg23/bg10/bdg17/bg11/dfffbbbg127/afa",
  "fafbg19/afafffafffcg13/bfbfbfffffbg11/dfbg17/afafffffefdfffef9fbfbg13/bfffbg20/cf9ff7e",
  "f7ffbffdffbfffdfffffff3ef72g14/e7fdfffffff0c7fffeeffefffffffbf7b3fffffffcfefcf7fff3f6a",
  "ff2g11/bfecfdffffffffbffdfff9ffdfffffffbaf72g10/95ffeed9faeff7f1f7g27/bffbg20/efffffbf",
  "fbffff7g15/bfffffaeg12/6bfffe6fffafffffae6ffffffbffef6fffbf7g129/dfffffffff3ffbff3g11/",
  "afaeefffce7fffffffffbfff9ffaffffbbffbg14/a7fffafff3fbfffbf8g15/3fffffff1g11/7b7fbg11/b",
  "fbdb9ffddf5dfbffdfffbbfff99bfff7bf7bg19/bfffff3g11/dd7ddfd93dbfffffff4fbbff7ff7ffefffb",
  "g19/6c7fffbffffffdffff8fabff2affbfffffffcf2ffffaf7bffeffbf5f7fffffffff4c6g15/7ff7ff7ff",
  "7fffeg17/cedg15/dfffffcedg14/7ffdfffff7g10/effffcg25/38g11/eg10/b8ffefdffffffcffffffff",
  "bffbffbfffffaf7ag10/dg15/efffffffbfffefdg14/5ff39fffffff7bffbg14/df9ff5d7fdg19/7bffbff",
  "fffff7g17/7fffffdffbffddfddff97fbg10/7cfffffbfefff2fffffffefffaffffdfffff5g12/9ffffdff",
  "ffffbfffffffdfffdfffff9fefff3fffff3feg14/d3g127/5f775f7ff77fff7f7g14/dfdff7f777ffffdff",
  "ffffffdffdg14/5ffdfffff7dfffffff5d7f7g18/"]

/-- Packed bitset 53 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask53 : Nat := sunMask% [
  "fffffffff7f4fffffff6eff6fffffffffbfffbfbfffffffffbfffffffffdg19/7fffffffff9fbeff3f3e7f",
  "2fbfffff5eff4ffd3fbfffffff8ffb9ffffbbg13/efbbbfafbbffdffddfbfffffbfbfbfffffffefffbffff",
  "fffffb9dfffffbfag11/affbdfffffdfffbbbfffffff7f676g11/7g14/dedg11/dffffffffdfffff7fff7f",
  "ffffff5f6d5fff65dfffffff5f7g17/7f7g10/baffffffffabfffffffffeff9fffdfffffffdcg14/8a9g14",
  "/eff9ffffefffefffffccefaffffbffddfddff9b9ffffffff4fffcf3g17/cfffffefefff4dff4fffffffbb",
  "bfbffaafff6bf72g15/efffeeff3g13/4fef6f9fbg18/7g71/7ffefffffefff7feffffffeff7fffff7ffff",
  "fffff6g24/dfffffffffe77fffffdfffdfdfffefdg16/7dg21/efffffe6g15/1fffffbg17/dfb9ffbfb9g1",
  "1/dffb9fdffbfbbfffff7ffffffff5f79ffffffffbg17/5dfdg18/dfffffff7f7f7g14/dfdff5df5dffffd",
  "fffffddg28/5g20/5d7d5fddfd7fffffff0ffb2ffffffffaff3g14/efbffeeff6ffffffffbffffcaffff2a",
  "ff2fffffff5g11/afff3f4eff7fefffffceff6f9g15/effff7ffeeff6g13/efffffccfffffffdfffdfdfff",
  "fffffeeg19/ddg13/dcffcffcfdffddfdffffffff9fffdg21/bfdfffffffdfffdffffdffffffffbbbbfffb",
  "g28/bfffffbbffffdffdff99b9ffffffff7f6f5f7fffbfffbf3g13/acadfffeff7fbg12/8a9fffaff3ffff",
  "fff6fad5ffb7fbfeeff7f2f2f3ff8ffdf6e6ffffdfd7g136/bbg17/bg11/dg23/bg10/bdg17/bg11/dfffb",
  "bbg127/afafafbg19/afafffafffcg13/bfbfbfffffbg11/dfbg17/afafffffefdfffef9fbfbg13/bfffbg",
  "20/cf9ff7ef7ffbffdffbfffdfffffff3ef72g14/e7fdfffffff0c7fffeeffefffffffbf7b3fffffffcfef",
  "cf7fff3f6aff2g11/bfecfdffffffffbffdfff9ffdfffffffbaf72g10/95ffeed9faeff7f1f7g27/bffbg2",
  "0/efffffbffbffff7g15/bfffffaeg12/6bfffe6fffafffffae6ffffffbffef6fffbf7g129/dfffffffff3",
  "ffbff3g11/afaeefffce7fffffffffbfff9ffaffffbbffbg14/a7fffafff3fbfffbf8g15/3fffffff1g11/",
  "7b7fbg11/bfbdb9ffddf5dfbffdfffbbfff99bfff7bf7bfffffff7g11/bfffff3g11/dd7ddfd93dbffffff",
  "f4fbbff7ff7ffefffbg19/6c7fffbffffffdffff8fabff2affbfffffffcf2ffffaf7bffeffbf5f7fffffff",
  "ff4c6g15/7ff7ff7ff7fffeg17/cedg15/dfffffcedg14/7ffdfffff7g10/effffcg25/38g11/eg10/b8ff",
  "efdffffffcffffffffbffbffbfffffaf7ag10/dg15/efffffffbfffefdg14/5ff39fffffff7bffbg14/df9",
  "ff5d7fdg19/7bffbfffffff7g17/7fffffdffbffddfddff97fbg10/7cfffffbfefff2fffffffefffaffffd",
  "fffff5g12/9ffffdffffffbfffffffdfffdfffff9fefff3fffff3feg14/d3g127/5f775f7ff77fff7f7g14",
  "/dfdff7f777ffffdffffffffdffdg14/5ffdfffff7dfffffff5d7f7g18/"]

/-- Packed bitset 54 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask54 : Nat := sunMask% [
  "g11/4fffffffefff6g13/bg11/bfffffffffdg29/9fffffffbfff2fbfffffdfff5fffffbfffffffafff9ff",
  "ffbbg19/affbffdfffdfbg17/efffbg11/dfffffffeg11/afffdg10/bbg10/76g11/7g37/dfffffffff7g1",
  "1/5fffffdfffffffdg21/7g10/bg23/bg47/bffffffffefffffcfffeffffbg26/3g17/cfffffefffff4fff",
  "4fffffffbfffbfffffffeff7ag23/3g13/4fff7f9g20/7g74/efffffefff7feg143/1fffffbg23/bffbg38",
  "/5g29/dg21/dfffffff7fff7g19/dg15/dg49/5fff5fdfff7fffffff0fff2g11/3g23/7g13/cfffffafff2",
  "fffffff5g11/efff7fcfffffefffffcfff7f9g15/effff7g72/dg37/9fffdg23/dfffffffdfffdg67/dffb",
  "g14/7fffbfffff3g13/afffffffff7fbg33/5fffffbfefff7fafff7fffffdf7fffffffff7g136/bbg17/bg",
  "46/bdg29/dffffbbg127/afffafbg21/ag23/bfffffffbg33/afffffefffffff9fffbg13/bfffbg22/bfff",
  "fffffbfffffbfffdfffffffbff72g17/dfffffffafffffefffeg19/efffef7fffbf6fff2g11/bfeg33/7g1",
  "0/b7fffffbfefff7fbg32/bg20/effffffffbg26/eg23/efffffeffffffffbg140/dfffffffff7fffff7g1",
  "3/eg21/dg31/efff7fffffffcg15/7fffffff9g29/bffbffdfffdfbg11/dg35/bg11/dfffdfffffbg13/7g",
  "29/efffffbg11/cfffffbg11/cfffffffffbfffffbg13/6g17/7ff7ff7ff7g62/7g50/b8g11/eg23/cg11/",
  "bg11/ag34/bg20/5fff9g28/bffffffdg23/bfffffff7g23/dffbffdfffdg16/7ffffffbfefffafffffffe",
  "fffag23/bg11/bfffffffdfffffffff9fefff3fffff3feg143/dff75f7ff7ffffff7g37/dg17/dffffffff",
  "fdfffffffdg22/"]

/-- Packed bitset 55 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask55 : Nat := sunMask% [
  "g11/4g11/eg13/bg11/bfffffffffdg29/9fffffffbfff2fbfffffffff4fffffbfffffffbfffbfffffbg19",
  "/affbffdfffdfbg17/efffbg19/eg11/afffdfffffdffffbbg10/76g49/dfffffffff7g17/dfffffffdg21",
  "/7g91/efffffcg35/3g17/dfffffefffff4fff4fffffffbfffbfffffff6fff2g23/3g17/6fdg20/7g74/ef",
  "ffffefff7feg15/7g127/1g23/dfffffbffbg14/bffffffffbg66/dfffffff7fff7g19/dfffdg11/dg53/5",
  "fdfff7fffffff0fff2g11/7g23/7g13/cfffff2fff2g19/efff3fcfffffefffffffff6fdg20/7g72/dg37/",
  "9fffdg23/dfffffffdfffdg16/bg38/bg11/dg11/7fff5f7fffbfffff7g13/afffffffff7fbg39/bfeffff",
  "fag21/7g137/bg17/bg35/bg29/bg11/dfffffbg127/afffefbg53/bg33/efffffefffffefdg17/bfffbg2",
  "2/bff7fffffbfffffbfffdfffffff3fff2g17/dfffffff8fffffefffeg10/b3fffffffdfffcf7fffbfffff",
  "6g11/bg23/dfffffffbfff3g17/9fffff7f9g32/bg29/bg26/eg23/efffffeffffffffbg140/dfffffffff",
  "7fffff7g13/efffffcg47/efff7fffffffcg15/7fffffff9g29/bffbffdfffdg13/dg35/bg15/dfdfffbg1",
  "3/7g29/eg23/3g21/bfffffbg31/7ff7ff7ff7g113/38g11/eg10/b9g11/cg11/bg11/ag34/bg20/5fff9f",
  "ffffff7g20/bff5fffdg23/bg31/dfffffffffdg16/7ffffffbfffff6g11/bg23/bg11/bg19/efffbfffff",
  "3feg143/dfffdg49/dg27/dfffffffdg22/"]

/-- Packed bitset 56 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask56 : Nat := sunMask% [
  "g11/5g47/dg29/dg23/5g13/affbbg19/efbbbfffbbffdffddfbfffffbfffbfffffffefffbg17/bfeg11/b",
  "ffbdfffffdfffbbbfffffff7ff7g50/dfffff7g19/e5ffffffff5g32/bbg34/deg14/9f9g26/efffffecff",
  "affffbfffdfdfffdf9g14/bg17/cg11/4dff4fffffffbfbfbffabfff6bff2g15/efffeeff3g15/ef7f9fbg",
  "90/7g14/effffffeff7g40/dg21/dfffffefdg39/efffffeeg15/3g23/dffdfffffbg14/bdfdffbfbbg47/",
  "dg134/4ffb2ffffffffeg19/bffeeff6g13/ceffff2aff2g19/efff7f4eff7feffffffeff7f9g48/cg11/d",
  "fdfffffffffeg19/dg15/efffffcfdfffdfdffffffffdfffdg23/dfffffffdg18/bfbfffbg43/dffddfdg1",
  "8/bfffff7g15/effffeff7fbg12/8b9fffag17/bffbfeeffff2faf7ff9ffdffeeffffdfd7g155/bg11/dg5",
  "3/bg11/dg133/afafafbg19/afafffafffcg13/bfbfbfffffbg31/afafffffefffffff9fbfbg17/bg22/bf",
  "fffffffbfffffbfffdfffffff3fff2g17/dfffffff2dffffefffefffffffbffb3fffffffcfefcfffff3f7e",
  "ff6g11/bg20/dffdfffffffbeff2g14/eef9feeffff1g32/bg20/effffffffbg26/eeg17/eefffffffffef",
  "effffffbffffeg145/3fffff7g15/eg15/bfffbffeffffbfffbg14/effffefff3fbfffbf8g15/3fffffff3",
  "g11/7g19/bbfffff7ffbfffffffbfffbbbfff7bg28/7g19/bfbfffffffffbg33/6cffffbg11/8fbfff6aff",
  "bg17/bffeffff5g12/ceg15/7ff7fffff7fffeg35/dfffffefdg23/7g15/cg25/b8g11/eg10/b8g11/eg11",
  "/bffffffffaffag34/bfffeg16/5ff79g28/bffffffdg19/7bffbg25/7fffffdffbfffdfddffdffbg10/7g",
  "12/efffffffefffeg10/5g12/dg29/dfefffffffff7feg14/d7g127/5ff75ffff7ffffff7g37/dffdg23/7",
  "dfffffff5fff7g18/"]

/-- Packed bitset 57 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask57 : Nat := sunMask% [
  "g11/5g47/dg29/9g23/5fffffbg10/bbg31/dfffdg11/bfffffffefffbg17/bfeg14/bdfffffdg13/7ff7g",
  "50/dfffff7g29/dg32/bbg22/bg12/eg16/bg26/efffffcfffbffffbg20/4fffff7g17/dg11/4fff4g11/b",
  "fffffff6fff2g23/3g17/7g109/efffffffff7fffff7g127/7g23/dg32/bg182/4fff2g11/7g19/efff6g1",
  "3/cfffff6fff2g19/efff3fcfffffefffffffff7fdg15/effff7ffffff6g65/dg37/dfffdg23/dfffffffd",
  "g20/bg50/dg11/7fff5f7fffbfffff7g23/7g23/3g17/bfefffffeg21/7g155/bg65/bg11/dg133/efffag",
  "23/bg65/afffffefffffffdg21/bg41/dfffffff7fff2g17/dfffffffefffffefffeg10/b3fffffffdfffc",
  "f7fff3f7fff6g11/bg23/dg11/3g17/9fffffffdg32/bg56/eg23/efffffeffffffffbg140/dfffffffff7",
  "fffff7g19/cg47/efff7fffffffeg15/7fffffff5g11/7g15/bg10/7dg13/dfffff7fffbg41/dfdfffbg43",
  "/eg23/6fffbg17/bfffffbfdg29/7ff7ff7ff7g113/38g11/eg10/b9g11/eg11/bg11/ag55/5fffdg31/5f",
  "ffdg19/7g35/dfffffffffdg16/7g12/6g22/7g12/dg31/efffffffff7feg256/"]

/-- Packed bitset 58 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask58 : Nat := sunMask% [
  "g124/9bg16/efffffcffffaebfffa8fffffcbg11/bffffdffffeffffffbbfffedffffafbffffcffffffbff",
  "ff8bfffffffffbbbffff9ffffe2fffff0ffffe5g11/3fffff8g11/3g16/effffff1ffffe4ffffeg18/2g11",
  "/3g123/9ffffffaffffdefffffa66ffdf77ff8fe3ffffffff9a6fffce6fffdbfbffabefffff77fffb73fff",
  "ffffffeffff8f62g15/efffffb7bffff7ffffee7g14/efefffee67fffeg10/eeg16/ee6fffff7fffff7g23",
  "/67ffef67ffff7fffdfdfffffffffdefffffedg11/dfffffffffdedfffeeffffdfdfffcfdfffeeg10/dfdg",
  "21/cfdfffeeg12/1ffffbffffdb9g11/5g10/bbg17/dffffbffffff7fffdf3fffff5g11/3g17/5g131/73f",
  "fffa7ffffffffaf6afffff7g10/efffaff2ffefeg15/efe6ffff33ffff7fffaffeffff67ffeffeffff33ff",
  "eff7g10/7fffffffffefffffbf6fffffffffef3fffffafffefffffffafffffffffafafffefffffff7fffef",
  "6fffffffffaf2g15/efefffffffff9fdfffffb7fffff7g14/bfb7fffffffffbf7ffdg11/bbbg11/9ffffff",
  "fffbbffff9f97g16/dfffdfd7ffdfdfffffffffcef6fffec7g20/eee6ffcfefffffffffcfffffeg11/dfd7",
  "ffffffffcffefffefeffefe6ffeeefffdff7g149/7ff9f73ffffffffdb33g14/bbbbfffffffffbfbffdf77",
  "ffbbffff9fbbffffffffbff3ffdfffffdf77g124/bbfffeafffff8bg10/dffffafbfffaffffff9efffeaff",
  "ffbfbffffag34/afaffffcaffffdffffb9bffff77ffffffffdfeeffdfffffff66g10/efffffffffdfeg17/",
  "66ffdfffffdf77g20/df66g26/dff3ffdff3ffdfffffbff3ffffffffbffbffdfffffdg14/7ffdfffffdff7",
  "fffffbfffff3g20/dff7g10/bg17/effffeafffffbfffaeaffffebfffffffffbfbfffefefffffbfffeeeff",
  "feeffffbfbg11/bfffeeefffffbg126/3g15/af2fffff6fffffffffag17/bfffffbfbfffefefffbfffffff",
  "7g11/2fffffbfffffafffffffffbf3g129/afffffeg10/cg17/8affffceffffdffffffbfffffefffffbfff",
  "fdfffffafffffafffffbg11/ceg12/dfffff67ffdfdeffeffeffff77ffcf47ffffffffcf47ffffffffdfdf",
  "ffcfdfffffffffdfffffdf57g20/cfe7g16/bffffbaffffbeffffbfefffffeffffbbffffeg16/bfbfffbef",
  "fffffefffbbbg21/bffffffaaffffefffffbbg10/7fffffffffdfffffdf5fffff7fffffdfffdf5g15/dfdg",
  "11/7g17/7fffffffffdfffffdf5fffdf5fffffdfffff7fffffdeffff7efffffeffff77ffffdfffff57ffff",
  "7g11/dffffffeffff7fffff77g10/deg10/7g11/57g124/17fffbfffffb1ffffb57g15/bdg11/3g10/b9g1",
  "0/b57ffff5g11/17g16/dfffffff"]

/-- Packed bitset 59 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask59 : Nat := sunMask% [
  "g244/dfffff7g41/7g23/7fffffdg35/7g143/77ffff7g16/b7fffff7ffffbfbg11/7ffff77g16/73g21/b",
  "7bffff7g34/eg28/eeffffff7g33/eff7ffff7fffdfdg16/eg22/dedfffffffffdfdfffffdg17/dg21/cfd",
  "fffeeg12/bffffbfffffbbg11/dg10/bbg17/dg15/dfbfffffdg11/bg269/7g17/7g45/efffffff7fffeg1",
  "1/ef7g27/9fdfffffbffffff7g14/bfbg12/7g28/bfffffffffbfffff9f9g21/dfd7ffdg18/ef7g20/eef7",
  "g14/cfffffeg11/dfd7ffffffffcffffffeffffeff7ffeeffffdff7g149/7fffffbffffffffdb33g29/bff",
  "dff7fffbffffdfbbg11/7ffdfffffdf77g125/bffffbfffffbbg10/dffffffbg10/9g12/bg46/dag10/9bg",
  "28/76g50/dff7g22/76g29/3fffff7ffffffffbg11/bffbffffffffdg14/7ffffffffdff7fffffbfffff3g",
  "34/bg23/bfffffbfffbeffffffbg15/efffffffbfffefffffeeffffbfbg11/bfffeeg133/3g15/ef6fffff",
  "efffffffffag17/bg43/bfffffbfffffffffbf3g129/ag16/cg17/8ag23/eg10/dfffffafffffeg17/eeg2",
  "8/effeffffffffcg11/cff7ffffffffdfffffcg17/dff7g20/cff7g16/bg10/bfffffffefffffeg29/bg16",
  "/bbg21/bfffffffeg10/bbg10/7g15/df7g15/df5g15/dfdg11/7g27/dfffffdfffffff5fffffdfffff7g1",
  "1/7efffffeg10/dfffff5g36/7g10/deg10/7g11/d7g124/5g11/7fffff77g16/dg11/7g11/dg11/57ffff",
  "dg12/7g24/"]

/-- Packed bitset 60 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask60 : Nat := sunMask% [
  "g153/afbffffdfffffdbg11/bffffdg16/edffffefbg11/bffff9bfffffffffbbbfffffffffe7g10/eg59/",
  "edffffeg30/7g135/dg17/9ffbffffffff9a7fffdfffffdbfbffabffffff7g16/effffaf7bg15/efffffb7",
  "bg11/7g56/eg41/eff7ffff7g15/dg19/dfffffffffdedfffffffffdfdfffefdg17/dg21/cfdfffeeg22/d",
  "g43/dffffbffffff7g11/dg11/bg156/7g10/7g21/bff3g23/7g22/77g17/7g50/eg23/eg41/eg41/bg17/",
  "dg11/bbbg21/bfffffffbg21/dfdg15/dff7fffef7g20/eef6g14/cfffffeg13/d7ffffffffeffffffefef",
  "feffeffeeffffdff7g155/bffffffffdb33g35/7g10/bbg14/dfffffdf77g129/effffffbbg15/afbfffaf",
  "fffff9fffffbffffbffffffbg34/afafffffafffffffffb9g15/dg35/dg19/77g11/7g23/eg26/dff3ffff",
  "f7ffffffffbffbffffffffbffbffdfffffdg14/7g17/bg64/bfffffffffbeffffffbfffffffffbfbfffeg1",
  "2/effffeeffffffbg11/bfffeeffffffbg142/ef6g15/eg55/7fffffbfffffag11/3g129/eg34/8affffdf",
  "ffffdffffffbg22/afffffag17/ceg18/77ffdfffffeffeffffffffdfdfffffffffcf57ffffffffdfdfffc",
  "fdg17/d7g20/cg38/eg10/bbg23/bg47/bg10/bbg10/7g29/dfffff7g47/7g15/dfffffdg13/7g11/7eg16",
  "/dfffff5g17/dg53/57g136/7fffff77g16/dg23/dg17/dg12/7g24/"]

/-- Packed bitset 61 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask61 : Nat := sunMask% [
  "g249/eefffffcffffeg54/dfffffcg172/effffff7fffff7g16/a7fffff6ffffffbg15/b7bfffffffffeff",
  "ffff7bg15/effffff7g10/eg16/efefffee67g14/eeg16/efffffff7g35/e7ffff7g22/edg22/edg17/dff",
  "feg13/dg21/efdfffeeg17/bffffdb9g11/dg10/bg23/bg10/dfbfffffdg29/dg261/efffffff6g11/3fff",
  "ffag11/ag11/ag11/7fffeg11/bf7g35/bg21/bfbg51/bfffff9fdg21/dfdg15/cff6fffed7g20/eef6fff",
  "feg27/dfd7ffffffffdffffffefeffeffeffeeffffdff7g149/7ffdff7ffffffffdf77g32/dff7ffffffff",
  "dg17/dfffffdf77g130/afffffcbg10/dffffffbg10/9effffag11/ag41/daffffdfffff9bg14/dfeeffdf",
  "ffffff66g10/eg39/df77g23/eg26/dff3ffdff7ffffffffbff3ffffffffbffbffffffffdg14/7g11/7g32",
  "/dff7g10/bg17/efffffafffffffffbefffffebg11/bfffefffffffbfffeeefffeeffffbg13/bfffeeg149",
  "/ef6fffffefffffffffeg43/7g35/7g129/eg16/cg17/8effffdeg28/dfffffag23/eeg22/dffeffeffeff",
  "ffffffcff7ffffffffcff7ffffffffdg17/dffffffff7g20/eg30/beffffffeg10/bbg23/bfffbeg10/bfb",
  "g21/bfffffffaffffefffffbbg26/df5g15/dfdg17/dg11/7g33/df5fffff7g11/7fffffdfffff7efffffe",
  "ffff77ffffdfffff57g28/7fffff77g10/dg24/7g129/bg12/77g28/3g10/b9g10/b57ffffdg12/7g16/df",
  "ffffff"]

/-- Packed bitset 62 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask62 : Nat := sunMask% [
  "g249/eefffffbffffeg65/eg18/ag142/eg18/7fffffebfffffffffa7fffffeffffffbfffbeg22/effffff",
  "7bg15/efffffb7bg10/eg15/efeg39/eg43/77ffff7g15/dg19/dfffffffffdedfffffffffdfdfffcfdg39",
  "/cfdfffeeg22/dg13/5g10/bg18/dffffbg48/dg269/6g11/3fffffffffefffffffag11/ag29/7g15/efeg",
  "39/bfbg15/dg11/bbbg21/bfffffffdg23/dg15/dff7fffef7g20/eef6ffffefffffffffcfffffeg23/dff",
  "ffffefeffefeeffeeeffffff7g149/7ffff77ffffffffdf77g44/dg17/dfffffff77g136/bbg10/dffffff",
  "bfffbffffff9fffffag11/ag34/bfbfffffaffffdffffb9g15/dg13/67g22/eg17/e7g34/eeg26/dff3fff",
  "ff7ffffffffbff3ffffffffbffbffdfffffdg14/7g17/bg58/efffffafffffffffbefffffebfffffffffbf",
  "bfffeg17/eeg18/bfffeeffffffbg142/ef6g15/eg55/7g11/eg11/7g129/eg16/cg17/8fffffdeg34/ag2",
  "3/eeg18/6fffdfffffeffeffffffffdf47ffffffffcf57ffffffffdfffffcfdg39/efeg36/eg83/eg38/df",
  "5g17/7g47/7g15/df5g17/7g11/7eg10/77g10/5g47/dg24/7g184/dg30/7g24/"]

/-- Packed bitset 63 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask63 : Nat := sunMask% [
  "g153/aabfffbffffffd9g11/bffffdfffffd9g17/bffffaffffffbffff89fffffdg15/e6fffff3ffffeg23",
  "/b7fffffdg10/bg23/eg18/ag10/b7g130/efcffdg19/e8ffffffff9a7cfffeefffdbfbffabefff9fe8g15",
  "/effffef6bg15/efdfffb79g10/eg23/27g16/bffffffbffffffffag17/bffbg14/bfebffeff7ffff77g14",
  "/dg19/dg10/edffffedfffdfdfffcfdfffdg35/cfdfffeeg22/dg18/b9ffffbg12/9fffffdfffbbbfffdfd",
  "g39/dfdg137/e6ffffffffefeg21/aff2ffefefffffffffefffffbfd1g14/effcffffe3ffeffeffffdfffe",
  "ff7ffff9dg10/7g11/eg11/3fffffffff8fffffff8g11/8fff8g35/8f8fffcfdfffdfdg12/dg23/dffffff",
  "ffbf9fffdfdfffffffffbbbg29/bfffffffffbfffffdfddffdfddg11/5ffdff1fffee7g15/affffbab2ff9",
  "g11/9b9fff9g17/bffbfffffbfffafaff9f8afffeffffdff5g154/73ffffffffdb31g15/bbg29/bbg14/df",
  "fdffdf75g129/efeffffbbg17/bfffaffffff9ffffeaffffbffffff8fffffeg28/afafffffaffffdffffb9",
  "g15/dff9g32/cffffffffdffffffffeff2g14/effcffffffffeffffffffcg11/3g14/dff1ffeff6g11/3ff",
  "ffffffbffbff8effffdffdffffffffcff0g14/eef8ffeg61/efffffffffbebffffebfffffffffbfbfffafe",
  "g15/eeg11/effffffafffeeffffffbg135/dff7ffeef6g15/effffceg10/dfffffefffffdffeg14/efffff",
  "fff7g11/effcffffffff7g14/dffdg17/bfffbffffff19ff9f9ffffbffff9bffff9fdbg22/3g15/dfddffd",
  "bd9fffffffffeg34/8affff8effffdg11/9g17/ag23/ceg18/66ffdf77ffeefefffffffffe47fffeffffcf",
  "57ffffffffdfdfffcfcfffdfdg33/cfcg23/6g12/eg10/28g23/bffefefffaff8g26/bfffffff8affeffff",
  "fff99g10/7dg34/7dg20/dfddg17/dffff7g11/dfffdfddffdffdg10/6cfffffdffffe6g10/66g10/5ffff",
  "feffffffdg29/dffff6g23/55g131/dffdf7g33/dfdfffffffffdfdfffdfddg17/dffff77g24/"]

/-- Packed bitset 64 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask64 : Nat := sunMask% [
  "g153/afbg10/dbg11/bg29/bg11/bffff9bg21/e7fffff7ffffeg65/eg163/effdg20/bffffffff9bfefff",
  "fffffdbfbffabfffffffeg15/effffef7bg15/efffffbfbg68/eg41/eff7fffff7g14/dg19/dg11/dfffff",
  "ffffdfdfffcfdg39/cfffffeeg22/dg18/b9g23/dffffbg46/dfdg138/6ffffffffeg23/aff2g23/7g23/3",
  "ffefffffffdfffeff7g50/cg23/eg41/cfdfffffdg51/dg11/bbbg29/bfffffffffbfffffffdfffffdg12/",
  "7ffdff3fffef7g20/bfb2g14/9b9g24/bfffffbfffafeff9fdafffefffffff7g155/bfffffffffbbbg46/b",
  "bg153/efeg23/bfffag17/bg41/afafffffafffffffffbg16/dg56/6g35/eg11/7g14/dff3fffff7g11/bf",
  "fffffffbffbff9fffffdg14/7g17/bg76/bg17/bfffeg17/eeg11/effffffbfffeeg142/dff7fffef6g15/",
  "eg22/effffffffeg14/effffffff7g11/effcffffffff7g35/bg10/3bffbffffffbffffbbg30/3g22/bfbg",
  "44/8bffff9fffffdg29/ag23/ceg18/7fffdf7fffeg25/dg15/cfdg39/cfdg23/7g12/eg10/bbg23/bffff",
  "ffffeffeg34/9fffefffffff9bg10/7g83/7g15/dfdg17/7eg11/6g22/5g71/d7g136/7g47/dg55/"]

/-- Packed bitset 65 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask65 : Nat := sunMask% [
  "g153/bbbfffbfffffffdg11/bg11/9g17/bffffbffffffbffffb9fffffdg16/7fffff3ffffeg65/eg29/bg",
  "133/cffdg20/dffffffffdffcg11/bffafffff9ff8g15/effffff7bg15/efffffbf9g113/7fffff7g14/dg",
  "41/dfffffefffffdg35/cffffffeg22/dg18/bbffffbg22/bfbg186/6g32/eff6g14/efffffbff1g23/3ff",
  "eg14/7fffffdg10/7g33/cg23/cg35/cg26/dg23/dg14/dg11/bfbg39/bg14/dg11/5ffdff1fffef7g15/a",
  "fffffff6ff9g11/9fffff9g20/bfffffbfffafafffffbfffefffffff5g155/bg11/dg46/bbg17/dg135/ef",
  "eg23/bfffag17/bg41/afafffffag26/dff9g41/dffffffffeff2g14/effdffffffffeffffffffcg11/3g1",
  "4/dff1ffeff6g11/bg14/9fffffdffdffffffffcff0g14/eef9ffeg95/eg17/eeg11/eg11/eg142/dff7ff",
  "eef6g15/effffeg17/efffffdffeg14/effffffff7g23/7g35/bg10/7dffbg11/9fffff9ffbg22/3g18/df",
  "ffff9g44/cfffff9fffffdg11/9g61/7fffdf7fffeeg17/eg22/efffffdg35/cg25/7g12/eg10/b9g23/bf",
  "fffffffaff8g58/7dg35/dg20/dffdg17/dffff7g18/dg16/7dfffffdfffff6g22/7g12/dg34/7g24/dg24",
  "0/"]

/-- Packed bitset 66 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask66 : Nat := sunMask% [
  "g153/aebg10/dbg11/bg10/dg18/bg11/bffff8bg21/eeg10/eg65/eg18/eg142/efeg22/ebfffffffffa7",
  "effffeffffbfbffebefffffeeg15/effffff7bg15/efffffb7bg10/eg23/ag17/bffffffbffffffffeg44/",
  "7ffff77g14/dg19/dg10/edffffeffffdfdfffcfdfffdg35/cfdffffeg22/dg24/bg12/bfffffdffffbfff",
  "fffdg41/dg138/7g32/bff3g22/d7g23/3g17/7g28/eg11/bfffffffff8fffffffag11/afffcg43/dfffff",
  "dg45/bfdfffdg11/bbbg39/bfffffffdfffffdg12/7ffdff3fffef7g20/bab2g14/9bbfffdg20/bfffffbf",
  "ffafaff9fcafffefffffff7g155/bffffffffdbbbg15/bbg30/bg155/effffbbg17/bfffbffffff9fffffa",
  "ffffbffffffafffffeg28/bfafffffaffffdfffffdg15/dg56/6g17/eg17/eg26/dff3fffff7g11/bfffff",
  "fffbffbffdfffffdg11/dff7g17/bg64/efffffffffbefffffebfffffffffbfbfffefeg15/eeg11/eg11/e",
  "ffffffbg142/ef6g15/eg31/eg23/7g11/eg11/7g35/bg11/bg14/bg56/bfffffffffeg34/8fffffceffff",
  "dg11/dg17/ag24/eg18/66ffdf77fffffeg10/cfffffffffeg11/dfffffcfcfffdfdg33/efeg36/eg35/bg",
  "47/ag11/bg46/7g21/dfdg23/7g17/dg17/6eg10/e6g10/eg11/5g71/57g136/7g47/dg30/7g24/"]

/-- Packed bitset 67 in the quad geo6r08neg z certificate. -/
noncomputable def certificateQuadGeo6R08NegZMask67 : Nat := sunMask% [
  "g153/bfbg10/dg12/bg10/dg18/bffffbffffffbffffabg22/6fffff7ffffeg65/eg18/eg10/bg131/efeg",
  "33/bfeffffeffffffbffffefffffeeg15/effffff7bg15/efffffbfbg34/bg17/bg54/bfffff7fffff7g34",
  "/dg11/dffffeffffffdfffffdg46/eg22/dg37/bfffffdfffbfffffffdg41/dg197/dg71/eg11/bfffffff",
  "ffdfffffffag11/afffdg43/dfffffdg47/dfffdg11/bfbg29/bg17/dfffffdg12/7ffdff3fffef7g23/2g",
  "14/9fffffdg20/bfffffbfffafafffffbfffefffffff7g155/bfffffffffbbbg47/bg153/efeffffbg18/b",
  "fffaffffff9ffffeaffffbffffffafffffeg28/afafffffaffffdfffffdg15/dg56/6g17/eg17/eg11/7g1",
  "4/dff3fffff6g11/bg11/bff9effffdg11/dff6g15/efeg76/bffffebg11/bfffffeg16/eg11/eg11/efff",
  "fffbg142/ef6g15/eg31/eg23/7g11/eg11/7g35/bg10/3bffbg11/bg31/3g24/bg44/dfffff9effffdg11",
  "/dg61/6fffdf7ffffeg17/eg24/cfffdfdg33/dfeg23/6g12/eg10/bg24/bg11/eg58/7g57/dfdg23/7g17",
  "/dg17/7g11/e6g22/5g71/dg241/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R08NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R08NegZMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R08NegZMask2
private noncomputable def m4c0 : Nat := certificateQuadGeo6R08NegZMask3
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := certificateQuadGeo6R08NegZMask4
private noncomputable def m8 : Nat := certificateQuadGeo6R08NegZMask5
private noncomputable def m9 : Nat := certificateQuadGeo6R08NegZMask6
private noncomputable def m10 : Nat := (sunMask% ["g3600/"])
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R08NegZMask7
private noncomputable def m13 : Nat := certificateQuadGeo6R08NegZMask8
private noncomputable def m14 : Nat := certificateQuadGeo6R08NegZMask9
private noncomputable def m14c0 : Nat := certificateQuadGeo6R08NegZMask10
private noncomputable def m15 : Nat := (sunMask% ["g3600/"])
private noncomputable def m16 : Nat := (sunMask% ["g3600/"])
private noncomputable def m17 : Nat := certificateQuadGeo6R08NegZMask11
private noncomputable def m18 : Nat := (sunMask% ["g3600/"])
private noncomputable def m19 : Nat := (sunMask% ["g3600/"])
private noncomputable def m20 : Nat := certificateQuadGeo6R08NegZMask12
private noncomputable def m21 : Nat := certificateQuadGeo6R08NegZMask13
private noncomputable def m22 : Nat := certificateQuadGeo6R08NegZMask14
private noncomputable def m22c0 : Nat := certificateQuadGeo6R08NegZMask15
private noncomputable def m23 : Nat := (sunMask% ["g3600/"])
private noncomputable def m24 : Nat := (sunMask% ["g3600/"])
private noncomputable def m25 : Nat := certificateQuadGeo6R08NegZMask16
private noncomputable def m26 : Nat := certificateQuadGeo6R08NegZMask17
private noncomputable def m27 : Nat := certificateQuadGeo6R08NegZMask18
private noncomputable def m27c0 : Nat := certificateQuadGeo6R08NegZMask19
private noncomputable def m27c450 : Nat := certificateQuadGeo6R08NegZMask20
private noncomputable def m28 : Nat := certificateQuadGeo6R08NegZMask21
private noncomputable def m28c0 : Nat := certificateQuadGeo6R08NegZMask22
private noncomputable def m29 : Nat := certificateQuadGeo6R08NegZMask23
private noncomputable def m30 : Nat := certificateQuadGeo6R08NegZMask24
private noncomputable def m31 : Nat := certificateQuadGeo6R08NegZMask25
private noncomputable def m32 : Nat := certificateQuadGeo6R08NegZMask26
private noncomputable def m33 : Nat := certificateQuadGeo6R08NegZMask27
private noncomputable def m33c0 : Nat := certificateQuadGeo6R08NegZMask28
private noncomputable def m34 : Nat := certificateQuadGeo6R08NegZMask29
private noncomputable def m35 : Nat := certificateQuadGeo6R08NegZMask30
private noncomputable def m36 : Nat := certificateQuadGeo6R08NegZMask31
private noncomputable def m37 : Nat := certificateQuadGeo6R08NegZMask32
private noncomputable def m38 : Nat := certificateQuadGeo6R08NegZMask33
private noncomputable def m39 : Nat := certificateQuadGeo6R08NegZMask34
private noncomputable def m40 : Nat := certificateQuadGeo6R08NegZMask35
private noncomputable def m41 : Nat := certificateQuadGeo6R08NegZMask36
private noncomputable def m42 : Nat := certificateQuadGeo6R08NegZMask37
private noncomputable def m43 : Nat := certificateQuadGeo6R08NegZMask38
private noncomputable def m44 : Nat := certificateQuadGeo6R08NegZMask39
private noncomputable def m45 : Nat := certificateQuadGeo6R08NegZMask40
private noncomputable def m46 : Nat := certificateQuadGeo6R08NegZMask41
private noncomputable def m47 : Nat := certificateQuadGeo6R08NegZMask42
private noncomputable def m48 : Nat := certificateQuadGeo6R08NegZMask43
private noncomputable def m48c0 : Nat := certificateQuadGeo6R08NegZMask44
private noncomputable def m48c450 : Nat := certificateQuadGeo6R08NegZMask45
private noncomputable def m49 : Nat := certificateQuadGeo6R08NegZMask46
private noncomputable def m49c0 : Nat := certificateQuadGeo6R08NegZMask47
private noncomputable def m50 : Nat := certificateQuadGeo6R08NegZMask48
private noncomputable def m51 : Nat := certificateQuadGeo6R08NegZMask49
private noncomputable def m52 : Nat := certificateQuadGeo6R08NegZMask50
private noncomputable def m53 : Nat := certificateQuadGeo6R08NegZMask51
private noncomputable def m54 : Nat := certificateQuadGeo6R08NegZMask52
private noncomputable def m54c0 : Nat := certificateQuadGeo6R08NegZMask53
private noncomputable def m55 : Nat := certificateQuadGeo6R08NegZMask54
private noncomputable def m56 : Nat := certificateQuadGeo6R08NegZMask55
private noncomputable def m57 : Nat := certificateQuadGeo6R08NegZMask56
private noncomputable def m58 : Nat := certificateQuadGeo6R08NegZMask57
private noncomputable def m59 : Nat := certificateQuadGeo6R08NegZMask58
private noncomputable def m60 : Nat := certificateQuadGeo6R08NegZMask59
private noncomputable def m61 : Nat := certificateQuadGeo6R08NegZMask60
private noncomputable def m62 : Nat := certificateQuadGeo6R08NegZMask61
private noncomputable def m63 : Nat := certificateQuadGeo6R08NegZMask62
private noncomputable def m64 : Nat := certificateQuadGeo6R08NegZMask63
private noncomputable def m65 : Nat := certificateQuadGeo6R08NegZMask64
private noncomputable def m66 : Nat := certificateQuadGeo6R08NegZMask65
private noncomputable def m67 : Nat := certificateQuadGeo6R08NegZMask66
private noncomputable def m68 : Nat := certificateQuadGeo6R08NegZMask67

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 75384, 90922, 90902, 158853, 30956, 40818, 131330, 91395, 100700, 40890, 129402, 75661,
    352, 34792, 75679, 127113, 158867, 219464, 30004, 27944, 113780, 225681, 119900, 75543,
    160453, 131708, 75785, 55073, 99642, 37848, 31057, 35566, 313806, 133621, 160905, 154042,
    281748, 214989, 102382, 158945, 146378, 170046, 170185, 111831, 173135, 129896, 63598, 100764,
    27797, 120057, 164379, 29933, 85840, 560, 83253, 163059, 75930, 76304, 185083, 535, 64134,
    183518, 164518, 10399, 103455, 136687, 176346, 134905, 134104, 120378, 243113, 89391, 86352,
    320519, 23678, 163075, 294836, 118900, 109755, 76479, 221464, 224948, 89294, 120165, 86677,
    113824, 22887, 144861, 1501, 64082, 55454, 120482, 30330, 28169, 30083, 134585, 127975, 53990,
    175468, 1170, 1073, 10871, 134617, 76246, 89709, 181401, 41170, 170366, 170375, 100353,
    160586, 1639, 22840, 63961, 183530, 131120, 64173, 103948, 127461, 1314, 31406, 127536, 41105,
    10123, 55747, 76425, 10228, 91923, 88692, 10148, 76592, 120592, 76223, 55694, 63817, 1304,
    127695, 127411, 224962, 55743, 91046, 104466, 1650, 104957, 135068, 1222, 38732, 89394,
    161274, 2255, 176463, 200876, 235038, 109922, 131159, 159206, 128021, 42104, 191690, 316379,
    42301, 191642, 121236, 130373, 191971, 121750, 78461, 24684, 173582, 112849, 23806, 131207,
    42798, 191747, 156357, 175676, 173920, 66315, 257394, 165886, 225195, 59060, 68411, 207320,
    191792, 221505, 68434, 128613, 128635, 165971, 80799, 89449, 114199, 270155, 154106, 147036,
    156064, 161292, 77985, 66484, 28861, 100587, 146903, 215431, 160636, 101016, 57672, 31707,
    100372, 120666, 144324, 190108, 131924, 196798, 35746, 39232, 56898, 92799, 56950, 56974,
    56485, 191850, 56506, 272983, 188979, 336662, 42257, 183621, 127781, 128150, 100017, 137001,
    191606, 128172, 39342, 127825, 166287, 111602, 57948, 57180, 65593, 92857, 4454, 251787, 2863,
    171456, 359015, 136284, 129667, 290673, 207499, 301693, 131869, 68128, 128550, 115359, 173270,
    51588, 177077, 177093, 256935, 177119, 170876, 77667, 85976, 114846, 177449, 122720, 81021,
    154405, 159289, 77066, 24951, 165941, 283054, 29422, 133854, 170950, 128672, 159648, 77141,
    145615, 214609, 159367, 160949, 88983, 225735, 210100, 215979, 41451, 252990, 243310, 143127,
    127753, 127766, 297617, 188923, 145548, 1980, 290644, 314500, 65995, 170723, 11771, 136700,
    129609, 296733, 170750, 42273, 101602, 136606, 102658, 88487, 89008, 192294, 84203, 134240,
    192313, 130532, 222461, 191905, 184220, 3671, 333737, 93775, 189167, 58799, 36359, 240296,
    176952, 58332, 66135, 161754, 216183, 159263, 226931, 122408, 253302, 191990, 192004, 138271,
    66976, 14848, 32053, 161828, 188737, 171596, 183673, 13918, 14979, 84378, 331888, 36099,
    48904, 12855, 175856, 3124, 25939, 39716, 84415, 77828, 135350, 102568, 77845, 82714, 4768,
    181481, 137942, 53270, 23646, 28232, 191674, 188967, 56427, 191861, 76727, 82627, 206391,
    128311, 192330, 192341, 160645, 176604, 190297, 192358, 210884, 192204, 110253, 67120, 230744,
    4257, 185415, 303330, 59130, 4875, 186329, 273063, 250375, 186400, 192597, 282558, 237203,
    116002, 107165, 216414, 161986, 110473, 340503, 250385, 198446, 139490, 285533, 190479,
    192837, 159961, 192870, 175923, 192883, 343745, 227442, 192934, 70270, 5623, 346574, 357986,
    16542, 216727, 192985, 16708, 87895, 311145, 193004, 16768, 193033, 322183, 193084, 178378,
    345938, 216852, 79045, 335614, 175964, 91249, 172781, 70507, 291439, 157139, 160000, 306491]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [116881, 306509, 295443, 160063, 213883, 160078, 160083, 110712, 90730, 331517, 313304, 247928,
    257751, 193321, 178822, 6304, 45003, 268266, 140241, 6391, 6411, 239049, 130608, 193641,
    358091, 135520, 354930, 167906, 211260, 71800, 174454, 160239, 146194, 157774, 140418, 301770,
    172039, 273633, 280535, 172052, 161497, 174489, 135589, 45668, 193776, 157823, 131484, 277004,
    190770, 179018, 316926, 320056, 193840, 317158, 245000, 191441, 124277, 150206, 193910,
    193935, 309153, 278807, 190003, 172184, 315636, 124326, 133895, 341969, 328939, 168309,
    174601, 190829, 168380, 150271, 299441, 26656, 46186, 332696, 193984, 79418, 46222, 245293,
    187334, 18411, 304395, 299458, 72515, 320333, 135734, 161213, 135766, 125392, 46804, 316978,
    360445, 144067, 221108, 164160, 194261, 340107, 256775, 325060, 330338, 194294, 361501,
    194310, 286269, 96960, 125649, 194323, 172339, 133098, 133115, 241139, 179977, 357118, 331723,
    349044, 141630, 245922, 194378, 293480, 49246, 255108, 35485, 194406, 277533, 174934, 33153,
    331762, 184111, 160892, 336764, 361041, 61752, 191050, 187826, 126021, 221211, 73710, 169312,
    163360, 194474, 362136, 262125, 306924, 143823, 301439, 323532, 194531, 350707, 265686,
    214213, 327486, 37005, 200640, 180512, 103344, 20865, 194656, 180594, 205899, 182857, 255422,
    234624, 133346, 318149, 52685, 184557, 142426, 130234, 246583, 74723, 342663, 126629, 151645,
    151665, 237064, 196562, 151712, 126668, 151748, 136556, 223390, 142549, 194874, 194885,
    194943, 194947, 281375, 194991, 194998, 188355, 308567, 188410, 195056, 278977, 297159,
    195072, 75040, 182928, 321640, 98166, 99497, 322869, 98187, 62850, 278577, 360849, 195151,
    182959, 281466, 85222, 126795, 195183, 318208, 256084, 195196, 325495, 338612, 316163, 144121,
    337474, 133570, 188544, 195210, 176262, 195235, 318876, 209060, 188585]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9066]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9066]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4c0 : List Nat :=
  [27506, 27429, 22363, 127082, 126977, 54869, 91371, 9171, 33535, 127059, 51084, 48237, 257559,
    29880, 75996, 75535, 48177, 221, 83148, 89201, 22424, 172, 40940, 158884, 214868, 201528,
    209095, 29895, 206050, 9274, 63329, 235640, 119823, 127148, 9480, 38338, 63404, 134825,
    127217, 297367, 242813, 119976, 31421, 257339, 184820, 501, 160476, 9892, 136169, 111864,
    127386, 103822, 338648, 134073, 120111, 261259, 129502, 80300, 172710, 155486, 9314, 75912,
    9857, 63603, 134931, 342882, 158976, 285117, 261773, 76758, 64287, 28439, 81065, 117815,
    49553, 120624, 98583, 173188, 881, 176357, 83574, 27900, 23313, 22977, 55668, 76371, 103468,
    23905, 89094, 120249, 56109, 98518, 120618, 202557, 30180, 247053, 63828, 104568, 120177,
    22505, 118881, 41098, 101079, 120588, 101111, 51151, 10451, 10465, 1095, 63804, 31584, 23134,
    89357, 120361, 285130, 134917, 321726, 55909, 1124, 51106, 1036, 23233, 120323, 134159, 23875,
    112066, 1611, 23279, 82520, 54086, 86393, 308625, 134981, 54099, 247146, 121466, 29069,
    206609, 66025, 220228, 153370, 24643, 118315, 128576, 29367, 14087, 284641, 51684, 127561,
    104935, 28051, 48397, 130274, 34856, 101101, 89336, 27873, 28402, 109716, 52979, 266020,
    56058, 23683, 181379, 156042, 65617, 173339, 234973, 191659, 11523, 117915, 156095, 266046,
    28875, 56303, 92103, 128046, 133637, 12315, 183267, 154116, 42155, 77372, 162676, 121021,
    155083, 164997, 11719, 159117, 188802, 137378, 37921, 131962, 131193, 135004, 31765, 196975,
    121974, 50385, 236190, 173823, 252849, 66046, 132000, 104019, 235122, 128336, 171392, 2980,
    166387, 161322, 4046, 13650, 78490, 121770, 123040, 128514, 78560, 211378, 147439, 121846,
    207303, 176661, 156403, 166542, 189183, 133813, 15041, 58579, 122810, 186107, 15095, 90411,
    12887, 24961, 153973, 59103, 4301, 165118, 164089, 118465, 53531, 131715, 10546, 81034,
    155468, 109705, 80422, 127708, 104507, 120544, 137587, 89594, 165161, 156019, 238162, 155625,
    164862, 272466, 66467, 184911, 159164, 159176, 33909, 161609, 56728, 196211, 120825, 134975,
    220050, 229988, 197821, 132255, 41672, 231735, 177210, 177225, 32253, 185550, 137789, 83700,
    51480, 78217, 121960, 185326, 165482, 258608, 122204, 211026, 176566, 185700, 251690, 4479,
    14487, 198242, 226589, 143346, 138142, 195451, 185713, 236910, 13444, 92411, 134272, 253229,
    4687, 314582, 136298, 253323, 127893, 147414, 265421, 66236, 128571, 127676, 118375, 177055,
    123078, 13783, 14901, 242044, 24807, 177148, 242055, 84362, 93325, 24875, 191785, 156467,
    25871, 287211, 190174, 190342, 101828, 281492, 40553, 58599, 154430, 84030, 159302, 49961,
    132620, 121880, 39126, 202743, 54197, 77094, 25057, 251888, 356765, 325938, 339177, 189236,
    295258, 237367, 178015, 295028, 178213, 315331, 5490, 253870, 201810, 359911, 160024, 157263,
    182253, 339356, 346898, 135466, 123842, 160201, 228381, 178947, 210676, 326079, 236948,
    197120, 133879, 299921, 135573, 167985, 301124, 326337, 134748, 99325, 298484, 145184, 124341,
    124364, 124378, 124399, 268674, 184442, 124419, 317815, 254959, 19404, 133062, 73182, 350824,
    305855, 158677, 85048, 187635, 248431, 311693, 191011, 133177, 298951, 361917, 221176, 185037,
    125996, 61715, 277581, 314269, 187866, 126064, 237539, 142076, 282315, 197183, 142091, 345613,
    180506, 21417, 129162, 180755, 197230, 135994, 50141, 293202, 180938, 314432, 133450, 288910,
    191556, 142687, 98054, 195132, 183793, 197235, 133487, 361072, 293102, 131005, 301999, 324811,
    342711, 310507]
private theorem eq4c0 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 3, -4) (1, 1, 0) c4c0
  = m4c0 := by decide +kernel
private noncomputable def c4c450 : List Nat := [118861,136134]
private theorem eq4c450 : m4c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 3, -4) (1, 1, 0)
  c4c450 = m4 := by decide +kernel
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 3, -4) (1, 1, 0) (c4c0
  ++ c4c450) = m4 := (fastChain eq4c0 eq4c450)
private noncomputable def c5 : List Nat := [9058]
private theorem eq5 : m4 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9058]
private theorem eq6 : m4 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [22287, 40777, 9099, 9086, 80213, 30999, 52527, 127033, 54818, 37278, 9129, 214856, 155144,
    40807, 22658, 103761, 439, 144385, 214701, 119826, 75688, 27606, 33660, 127396, 129451,
    120314, 197350, 155169, 1068, 56007, 41346, 11035, 120393, 86313, 87158, 105379, 128505,
    24657, 253357, 166457, 112987, 224475, 224908, 99041, 84032, 34282, 36121, 159328, 23832,
    23346, 155292, 100922, 109638, 10851, 266923, 31600, 86941, 129974, 23578, 24313, 196254,
    137641, 65088, 112327, 155637, 155855, 160566, 25134, 120774, 48525, 11740, 120873, 133683,
    66814, 66826, 105319, 243666, 223742, 29225, 52995, 113003, 39114, 58630, 177478, 14105,
    113025, 25027, 77135, 357972, 171833, 346557, 174149, 171868, 347429, 332612, 299840, 132794,
    7055, 145634, 124086, 124097, 273725, 124480, 125376, 258324, 54766, 352452, 181020, 183819,
    52508]
private theorem eq7 : m4 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [52527, 30999, 127033, 37278, 170065, 127091, 112, 103761, 75688, 63227, 34773, 111903, 40807,
    85326, 119826, 144385, 155144, 230628, 111067, 164329, 22658, 127396, 173139, 173084, 55967,
    235496, 184883, 86313, 202247, 63347, 127424, 50946, 83330, 23903, 41346, 11035, 56159, 10017,
    230683, 1068, 221479, 86941, 129974, 23578, 103479, 92035, 137633, 144482, 42241, 133683,
    105379, 68078, 24657, 166627, 224475, 224908, 99041, 207361, 84032, 77135, 105076, 36121,
    159328, 64701, 23832, 76800, 120403, 99698, 109638, 188675, 112094, 80638, 1706, 164815,
    161073, 112327, 226263, 226349, 25181, 145390, 48525, 120873, 121481, 11850, 173802, 122871,
    81312, 29109, 196236, 66826, 101717, 210638, 226446, 57388, 128505, 243666, 130123, 171509,
    13802, 77680, 122677, 176698, 106725, 48919, 106799, 127950, 177478, 14105, 203838, 99078,
    336831, 308658, 115991, 357972, 174149, 204232, 212209, 171868, 308990, 116628, 295432,
    347429, 163807, 332612, 7055, 278198, 172135, 195779, 254558, 84943, 258324, 61909, 97753,
    352452, 302475, 181001, 181020, 355278, 50593, 109120, 169683, 88275, 361390, 183819, 169898,
    85283]
private theorem eq8 : m4 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [246882, 27429, 37278, 33535, 54869, 9171, 91371, 170065, 22556, 51084, 145403, 75535, 34773,
    37320, 54917, 119937, 164239, 127091, 201528, 242813, 9480, 172732, 158884, 63227, 246939,
    89201, 52948, 164329, 127148, 144438, 50737, 164348, 40940, 111067, 230628, 134073, 130256,
    37653, 144385, 175638, 257339, 164448, 172, 242857, 127217, 252573, 155144, 98388, 136169,
    172710, 129502, 64230, 89138, 104140, 105076, 342882, 48337, 144696, 103479, 103822, 127402,
    55909, 23947, 173139, 173084, 22977, 119978, 63329, 120628, 159328, 134931, 27900, 164551,
    235496, 183834, 170284, 23578, 252541, 98583, 120578, 76800, 83330, 41346, 64662, 41098,
    51684, 1124, 127424, 230683, 202557, 23905, 23134, 120249, 164764, 56109, 80781, 23233,
    101111, 1442, 10465, 52979, 112094, 104507, 181389, 92103, 109793, 131719, 130274, 83738,
    55967, 27873, 164682, 134159, 112067, 188675, 89423, 164815, 161073, 56261, 56331, 86393,
    2580, 134981, 11850, 29069, 66025, 236190, 258642, 24643, 173564, 207303, 133813, 127561,
    28402, 51151, 76348, 1464, 160508, 247053, 103468, 120544, 165161, 156042, 155610, 93551,
    164862, 234973, 226263, 272466, 161735, 171088, 2378, 56303, 219769, 173734, 128046, 195327,
    144893, 144482, 155549, 134975, 32227, 65867, 103844, 39221, 195311, 164997, 2100, 50383,
    54099, 195337, 195344, 121523, 196975, 166771, 56649, 29109, 105379, 171392, 220228, 128505,
    166387, 170789, 121770, 123044, 42734, 130123, 66236, 106506, 171509, 143254, 294864, 211378,
    147439, 144565, 185379, 176661, 14903, 85708, 153015, 30276, 12827, 173600, 166542, 177152,
    156467, 122765, 190160, 166627, 300241, 29367, 106799, 159646, 53531, 48397, 109705, 98599,
    23875, 170313, 266020, 64200, 1706, 99721, 154070, 165206, 170432, 114303, 295085, 12315,
    226349, 25181, 145390, 76955, 12349, 78151, 28978, 197821, 41672, 11742, 185550, 159109,
    137378, 121066, 83700, 78217, 57903, 81312, 65542, 33938, 29074, 29102, 290905, 176566,
    198231, 291009, 143346, 134267, 201671, 176917, 185727, 32378, 226446, 98960, 185787, 257899,
    153370, 112838, 249319, 195519, 265421, 177055, 173944, 84350, 77680, 166507, 24875, 146053,
    147743, 189183, 175840, 156511, 190342, 90351, 154430, 159302, 132620, 202743, 54197, 181897,
    346256, 300756, 304084, 182025, 167228, 263726, 174149, 266165, 204232, 178213, 212209,
    171868, 201810, 358167, 116628, 304165, 195654, 227582, 227741, 195683, 182191, 208183,
    119537, 193135, 330536, 81709, 79094, 149469, 182253, 81746, 163807, 339356, 227991, 362472,
    350181, 360932, 346898, 135466, 329505, 160201, 324978, 326079, 197120, 278198, 167969,
    331581, 273681, 72041, 172135, 195779, 187148, 348096, 99325, 18112, 158065, 176041, 254558,
    289768, 79443, 355368, 268715, 182580, 231294, 26794, 350824, 176079, 190963, 158677, 189681,
    327469, 319707, 179957, 290088, 311693, 47144, 191011, 61615, 61715, 47258, 79897, 169296,
    362856, 61909, 332791, 180620, 325197, 213503, 319809, 313684, 180755, 293197, 180783, 331161,
    50141, 352452, 293202, 234707, 337627, 181001, 117545, 275835, 277842, 196116, 248589, 196133,
    109120, 181125, 98054, 169683, 361390, 352091, 181260, 219303, 183797, 126823, 188511, 358393,
    297542, 169898]
private theorem eq9 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 1, -4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [9058]
private theorem eq10 : m9 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9058]
private theorem eq11 : m9 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27506, 52527, 9142, 127059, 83150, 75996, 126979, 22363, 22424, 127082, 209095, 29895, 112,
    29880, 257559, 111864, 9274, 134825, 119826, 129477, 85326, 38338, 111903, 49553, 338648,
    23313, 48177, 184820, 297367, 127386, 86941, 120177, 86313, 63347, 63404, 103510, 221479,
    9857, 131046, 63603, 1036, 1068, 63828, 28439, 89357, 321726, 101407, 28051, 10451, 63804,
    11033, 129974, 308625, 162676, 42241, 121974, 133683, 68078, 161322, 118315, 24657, 13650,
    78490, 225054, 128576, 121846, 68264, 59103, 224908, 134917, 36121, 10546, 56159, 98518,
    51106, 64701, 89328, 120616, 109638, 173188, 1095, 23903, 76371, 31584, 81065, 23279, 120393,
    89594, 165174, 92035, 159145, 102798, 11523, 184911, 1853, 133637, 173753, 2434, 183267,
    222039, 121017, 155083, 132255, 147296, 131962, 131193, 121481, 173802, 135004, 122871,
    252849, 132000, 31957, 40522, 106071, 251690, 138142, 235122, 13444, 181775, 253229, 2980,
    68770, 253323, 4165, 13854, 84332, 156403, 177148, 122677, 176698, 106725, 15041, 211445,
    58599, 24961, 39126, 284641, 67525, 25057, 253870, 308990, 359911, 322148, 5699, 103077,
    160024, 315432, 221665, 332612, 123842, 210676, 160208, 133879, 187125, 134748, 124378,
    124399, 317815, 133062, 218188, 277581, 314269, 175023, 255627, 180938, 181020, 355278,
    195132, 301999, 310507]
private theorem eq12 : m9 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [54768, 37297, 9142, 102357, 164287, 38338, 100626, 40833, 33851, 126979, 127059, 85326, 111865,
    129477, 63347, 63404, 22363, 29880, 111529, 75595, 91640, 64426, 190021, 163376, 9248, 102517,
    117774, 100744, 170085, 183017, 23313, 164246, 98434, 103510, 153257, 154157, 56231, 221479,
    164502, 131046, 1374, 321726, 101407, 155458, 49582, 171015, 51022, 1275, 152020, 55849,
    23683, 91879, 196281, 51431, 68264, 106725, 91151, 32573, 115540, 68362, 284609, 224908,
    56159, 28051, 89328, 243060, 63781, 109638, 117862, 55839, 23282, 196245, 190085, 155228,
    65633, 112143, 191659, 185459, 155694, 171059, 236834, 39182, 166048, 92717, 196211, 2434,
    197923, 30369, 80916, 121499, 122871, 52806, 133683, 138142, 118261, 181775, 170905, 15041,
    39126, 93439, 88589, 330484, 298070, 160024, 221665, 45102, 95578, 87998, 187125, 190787,
    196320, 169022, 158688, 314269, 311793, 180650, 355278, 240098, 169813, 133487, 299363, 98253,
    358962]
private theorem eq13 : m9 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [75388, 54768, 246882, 50686, 127059, 75531, 22440, 155144, 164287, 232088, 50770, 75595,
    113780, 111529, 63404, 31575, 34765, 246939, 163376, 127148, 172732, 352, 34773, 100664,
    164239, 50737, 119976, 102517, 252541, 98434, 129884, 54917, 28351, 104211, 229953, 188599,
    226088, 155205, 37207, 158934, 164377, 163231, 29933, 175638, 164448, 153257, 185103, 226077,
    185062, 170185, 230628, 88404, 278673, 91640, 252573, 129898, 76011, 91604, 111067, 185114,
    63603, 50430, 64230, 261710, 134199, 55911, 56231, 250444, 181373, 309378, 183869, 164551,
    34500, 28178, 55935, 91046, 1314, 163412, 136176, 185120, 64643, 76668, 91879, 64662, 172816,
    10625, 22977, 56143, 175468, 120544, 183834, 102406, 185194, 117842, 154013, 23195, 1374,
    101407, 80781, 55680, 160538, 1275, 152020, 1501, 164739, 112080, 181389, 120202, 10479,
    30186, 185141, 170991, 51106, 28402, 219709, 76348, 223597, 28744, 163075, 188673, 56092,
    64262, 104773, 185203, 120628, 109707, 1442, 2153, 248708, 1525, 51684, 112240, 1124, 86871,
    1464, 55849, 89699, 28119, 51291, 24263, 83738, 23678, 52979, 40408, 127561, 127402, 49582,
    10840, 54634, 236834, 185251, 185264, 185509, 146962, 65867, 231735, 77398, 170714, 134981,
    53362, 185286, 128174, 215361, 132300, 105105, 81372, 135123, 78267, 90129, 58766, 102457,
    185967, 66075, 185969, 77039, 12646, 177093, 185379, 156389, 123123, 85708, 39076, 230744,
    185398, 105691, 300241, 32573, 68362, 191818, 303334, 136787, 171015, 1706, 154070, 185845,
    234973, 207070, 65633, 272466, 164898, 112143, 191659, 185459, 102826, 161735, 12101, 137421,
    160636, 101016, 3352, 39182, 12203, 159208, 92101, 173734, 256270, 143150, 243416, 163128,
    144893, 166730, 155549, 134975, 197923, 90093, 2674, 151977, 162650, 223414, 56440, 243489,
    80916, 87413, 166192, 42257, 183621, 57903, 81312, 175706, 185337, 185344, 285144, 258642,
    25408, 177232, 13150, 111649, 77494, 156108, 67636, 185631, 144718, 112564, 132375, 247504,
    93070, 88487, 186243, 315207, 94024, 175451, 166538, 114846, 84372, 93329, 285204, 231223,
    25873, 112486, 251830, 171686, 284609, 221505, 106799, 276366, 297554, 49961, 4257, 185825,
    170950, 88589, 115012, 118489, 173680, 185424, 66467, 109915, 171059, 53270, 65749, 210100,
    171088, 54413, 184182, 166111, 133658, 102639, 103844, 173413, 56527, 65462, 127498, 129609,
    11850, 65542, 185590, 278024, 137560, 173830, 50648, 133683, 29102, 29109, 242315, 186153,
    181675, 105150, 190146, 135145, 203876, 114430, 198193, 24564, 186230, 4454, 66113, 198231,
    134240, 186057, 130532, 135220, 43439, 176604, 184220, 112472, 183298, 93775, 58799, 118261,
    186271, 240296, 66135, 105421, 88535, 216183, 77657, 297726, 32464, 161828, 165833, 256955,
    170905, 30276, 12827, 84350, 105764, 270225, 14996, 175856, 186101, 93439, 300268, 99078,
    170971, 77108, 247675, 128674, 35868, 171043, 114289, 54642, 266047, 1835, 89759, 185494,
    81246, 198157, 215507, 170750, 98849, 105952, 14261, 13252, 291009, 58303, 201671, 279832,
    176952, 36045, 36062, 170876, 112927, 165882, 181826, 128613, 279134, 154457, 327552, 291044,
    222649, 258942, 257939, 341020, 115752, 94358, 327610, 110414, 328688, 161898, 192576, 118498,
    335540, 317472, 172941, 342349, 273255, 193004, 44407, 174224, 149091, 70398, 266773, 198700,
    198722, 276693, 346863, 220544, 273336, 238734, 172783, 186595, 342904, 315412, 301716,
    167670, 306491, 175501, 186645, 208235, 174345, 331054, 193211, 157277, 281538, 160083, 94853,
    161436, 339356, 157286, 117014]
private theorem eq14c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -1, -2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [186735, 99241, 5974, 6002, 278506, 217031, 264023, 59225, 186777, 319018, 204385, 361650,
    59334, 232388, 178742, 254153, 186869, 326028, 305322, 298161, 190695, 359816, 190718, 59394,
    79293, 274584, 90736, 145624, 193283, 208350, 251339, 143512, 259395, 247963, 360295, 327416,
    360932, 143556, 186985, 59684, 283251, 45053, 186998, 187018, 268285, 291905, 187072, 295625,
    273681, 271802, 172089, 310002, 319495, 316926, 18035, 228484, 195779, 303482, 288021, 187125,
    134722, 124178, 174524, 204717, 168126, 72113, 174531, 18099, 242091, 187165, 245019, 45857,
    356221, 196320, 309153, 245067, 72382, 143710, 306158, 313502, 168410, 259803, 187300, 179183,
    237460, 248084, 18411, 72532, 301829, 315694, 195853, 33000, 189643, 72667, 82965, 72719,
    163891, 179359, 319615, 187514, 187535, 187546, 153710, 230932, 232113, 356399, 363903,
    323821, 72835, 179539, 274030, 60991, 329583, 342563, 179596, 345696, 8039, 46390, 61098,
    326847, 179616, 351133, 96956, 187600, 150907, 305652, 172339, 187654, 323938, 194355, 176086,
    133115, 319707, 252183, 187733, 180057, 255131, 187772, 277533, 134532, 324589, 187781,
    169231, 187821, 73613, 47258, 97320, 360762, 61842, 187824, 187881, 362856, 155441, 187894,
    73760, 62010, 107784, 199242, 79939, 276045, 205309, 187999, 188003, 62191, 126172, 229390,
    318407, 117204, 20440, 246216, 203063, 74050, 188095, 74088, 62262, 324069, 62280, 250644,
    188108, 113381, 40654, 350925, 313173, 311786, 224010, 361716, 318051, 326440, 311793, 296234,
    188309, 338506, 172997, 316327, 199953, 296349, 27292, 248589, 142615, 80048, 21798, 80074,
    221261, 188410, 172666, 21843, 169691, 113634, 296380, 269796, 240098, 188470, 172672, 342699,
    293074, 85222, 188492, 188511, 188540, 248884, 151879, 188544, 50630, 129344, 357362, 188569,
    358972, 219368, 113734, 63086, 353303]
private theorem eq14c450 : m14c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -1, -2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -1, -2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [9066]
private theorem eq15 : m14 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -1, -4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9066]
private theorem eq16 : m14 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [90922, 22276, 9142, 100626, 170065, 164246, 246907, 54869, 37320, 9480, 119843, 91399, 225681,
    22556, 31057, 172, 75543, 63227, 40940, 164329, 27944, 51084, 9248, 127091, 158867, 130256,
    109525, 242813, 219464, 206983, 160453, 35528, 201528, 75930, 560, 219512, 52948, 63329,
    127180, 173135, 274755, 158945, 119937, 63485, 170085, 120057, 30956, 131568, 119725, 103822,
    164502, 190042, 183518, 33832, 159328, 64426, 120351, 80588, 190021, 172710, 1650, 103441,
    86677, 771, 197403, 64600, 131698, 37653, 127536, 105076, 23134, 64082, 41346, 235496, 279048,
    89391, 170284, 75785, 1343, 243060, 164682, 89423, 89294, 23578, 28356, 76592, 120592, 130274,
    23875, 134931, 160508, 103468, 134585, 136217, 48397, 34856, 63781, 134159, 1087, 117862,
    170352, 104466, 91923, 181401, 166076, 127839, 41098, 131719, 224962, 55967, 120578, 101111,
    104485, 131122, 83330, 109742, 137625, 200872, 78041, 225735, 120666, 147268, 166742, 28978,
    164997, 101585, 88467, 92845, 198190, 226753, 111361, 165094, 104957, 22840, 183530, 98599,
    164716, 202557, 144861, 63817, 23905, 165192, 114199, 261467, 161274, 160949, 196199, 161073,
    183024, 226263, 155694, 215627, 295085, 207380, 236631, 297617, 12315, 25181, 76955, 12349,
    78151, 39232, 11742, 3535, 92799, 50383, 56506, 43175, 30424, 87230, 296733, 52806, 39342,
    25390, 65593, 175722, 92857, 13127, 12553, 58728, 283085, 132347, 122065, 189013, 161311,
    241284, 93041, 115127, 105242, 153187, 237784, 137858, 155937, 258782, 257899, 173231, 256935,
    173920, 14955, 156467, 190342, 115540, 156534, 207320, 68434, 155985, 24951, 181866, 77845,
    82714, 53531, 40564, 181897, 49012, 120249, 55757, 51151, 230683, 55892, 23929, 82377, 170409,
    165161, 156042, 164815, 155610, 155228, 93551, 211296, 266055, 165265, 160566, 87171, 215431,
    1853, 128010, 100372, 252990, 166719, 127766, 196798, 303287, 35746, 266708, 336449, 191863,
    195337, 166771, 243193, 56649, 165542, 159226, 25518, 153606, 248951, 190263, 276489, 192294,
    98919, 36312, 161690, 106086, 163608, 192330, 160645, 101284, 105379, 138547, 113858, 58375,
    93174, 36471, 170927, 256375, 247633, 122765, 186081, 114895, 84415, 3146, 89889, 181881,
    58631, 224900, 159646, 25959, 15571, 25025, 293223, 68946, 340757, 330271, 69202, 356601,
    174210, 330983, 322183, 227741, 119537, 193135, 175964, 263988, 332021, 273390, 175976,
    197321, 295443, 149436, 221665, 81746, 149484, 301737, 153492, 160123, 190633, 70903, 190645,
    152311, 317637, 189420, 182293, 305307, 189434, 233517, 271523, 59460, 45064, 6361, 190770,
    95578, 190787, 124161, 284282, 244968, 189990, 357565, 18158, 275506, 7345, 190810, 168357,
    168380, 187226, 351099, 197336, 217764, 72523, 179222, 306705, 250977, 202908, 336445, 233896,
    338285, 182521, 363977, 187457, 179317, 319576, 311575, 124861, 184072, 326826, 158303,
    150894, 19849, 179913, 191002, 333143, 293480, 191011, 174927, 79897, 290139, 169354, 348914,
    61909, 213244, 332791, 354188, 269466, 274231, 73837, 191109, 79956, 194510, 62316, 188140,
    213329, 180512, 230530, 180650, 74838, 97961, 175205, 278429, 270270, 338581, 325318, 256040,
    98187, 133487, 281648, 195196, 356132, 126868, 322921, 337492]
private theorem eq17 : m14 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -1, -4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [9066]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -1, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9066]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -3, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [20, 102357, 37278, 37297, 40818, 113818, 33535, 48192, 63347, 22363, 131330, 164310, 98468,
    23313, 33851, 34792, 126979, 102348, 75661, 129402, 27797, 48337, 342882, 158884, 30004,
    55073, 131046, 588, 127217, 129477, 10541, 91371, 99642, 262535, 214989, 36121, 136687, 23466,
    129502, 117774, 34458, 1382, 127975, 53990, 1222, 80799, 109634, 23903, 134617, 76246, 1304,
    76479, 164794, 236893, 177077, 175676, 176661, 66315, 248727, 175848, 122825, 77089, 10423,
    77179, 23233, 75892, 76800, 55839, 23687, 104507, 23282, 270155, 190085, 156064, 166031,
    65302, 128046, 188923, 82433, 30369, 41672, 56974, 54099, 56485, 272983, 188979, 11771,
    121452, 191690, 128150, 272356, 275346, 165562, 4502, 191905, 243799, 39621, 24855, 177449,
    12855, 102568, 167440, 298070, 244653, 346898, 130608, 87998, 217520, 172135, 150049, 191455,
    357503, 79418, 169022, 169052, 179957, 169205, 310403, 360849, 352091, 126823, 299363, 209060]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -1, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [50202, 235623, 37278, 131330, 230, 55000, 22363, 126979, 54825, 144818, 54575, 91503, 102348,
    169956, 75823, 98469, 22626, 296680, 30042, 23313, 164310, 113818, 76103, 173173, 99596,
    129477, 50908, 183136, 164367, 38610, 184877, 181321, 170213, 33851, 34792, 23466, 262535,
    117774, 185083, 30021, 234872, 111129, 1610, 11117, 91833, 1382, 77179, 127975, 219597, 30194,
    183198, 38429, 2185, 23772, 57707, 188923, 57189, 251775, 132311, 318883, 105942, 161655,
    92892, 240383, 145924, 189086, 138775, 175848, 122825, 184590, 160586, 76553, 31290, 10423,
    154157, 37889, 111564, 75892, 230882, 51022, 114162, 32189, 35572, 23687, 38938, 1289, 250797,
    65066, 34365, 89639, 92579, 243124, 166031, 81175, 293937, 28909, 183261, 171143, 183056,
    247362, 66574, 51227, 290836, 51782, 188951, 197982, 78217, 130049, 191355, 165562, 56669,
    136266, 203756, 115045, 58035, 185649, 247556, 128294, 243787, 115217, 4502, 118218, 243799,
    114544, 202618, 308888, 316415, 39621, 24855, 123212, 106629, 177653, 211409, 137918, 177462,
    138328, 57597, 77089, 219906, 58673, 154511, 291143, 275901, 294096, 167440, 94727, 144426,
    299704, 291682, 150034, 132833, 95779, 357503, 234010, 136409, 96214, 196678, 321116, 290075,
    230385, 169052, 179957, 47168, 269440, 117114, 129812, 182810, 286658, 299287, 360849, 278456]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -3, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [50202, 22276, 126979, 144818, 22357, 170065, 164246, 246907, 100626, 131330, 9480, 127033,
    75823, 102348, 55000, 91399, 50908, 232, 75689, 109525, 54825, 119937, 201528, 40940, 9248,
    169984, 54575, 91503, 55338, 22626, 37653, 169980, 82215, 219464, 51084, 34792, 113818,
    296680, 170085, 164367, 164329, 131708, 53945, 274755, 183136, 119725, 98469, 465, 63889,
    100933, 38610, 219512, 172710, 99596, 104183, 164502, 188659, 103822, 100833, 309622, 63274,
    396, 185083, 30021, 23134, 64426, 50829, 109609, 188617, 28135, 27742, 1610, 35572, 173173,
    170207, 1343, 127540, 1289, 129477, 86677, 247038, 158997, 55313, 279048, 230882, 202557,
    160508, 104405, 215134, 184590, 136217, 48397, 111554, 164716, 111129, 23477, 103468, 170377,
    170213, 82093, 55013, 103919, 130274, 164680, 134159, 98607, 219597, 134931, 32189, 170352,
    30194, 38938, 232562, 91833, 82269, 160586, 234872, 1382, 103441, 76592, 37889, 101111,
    230683, 63781, 111579, 114162, 109743, 28438, 200872, 155694, 78041, 12994, 172850, 11605,
    147268, 164921, 100334, 92845, 57189, 198190, 105942, 159218, 189013, 145924, 173231, 238250,
    177653, 120249, 164764, 41098, 136201, 91663, 77179, 120592, 104957, 75900, 104485, 183530,
    1152, 109634, 63979, 104466, 23929, 181403, 2185, 137601, 164837, 155322, 34365, 161073,
    92579, 104806, 188869, 165273, 188755, 87171, 131889, 293937, 28909, 171143, 236631, 57707,
    24396, 183056, 343855, 166742, 207127, 176410, 92149, 78151, 39232, 188966, 197982, 166182,
    226194, 188979, 87230, 129990, 52806, 127839, 166771, 130049, 191355, 251775, 132311, 13127,
    12557, 161655, 275843, 132347, 122065, 115045, 92979, 115127, 105242, 189086, 13348, 92322,
    115217, 202618, 147972, 265782, 171562, 39621, 14875, 188739, 32498, 165798, 111361, 105668,
    123212, 165861, 156467, 138775, 118422, 171705, 138813, 137918, 115540, 165094, 24947, 58631,
    224306, 34456, 31290, 55963, 55757, 111966, 117862, 81041, 144861, 170409, 114199, 77962,
    2197, 1736, 89639, 155228, 2255, 11499, 225064, 36140, 164889, 211296, 160566, 56246, 207090,
    152036, 25125, 1853, 171116, 102890, 247362, 12349, 171243, 243451, 57832, 3535, 171260,
    295137, 188959, 134632, 65995, 56506, 43188, 143164, 275346, 251675, 284327, 14241, 203756,
    258738, 58035, 248951, 289249, 156158, 14363, 86344, 241327, 237784, 276489, 98919, 188821,
    83871, 281805, 161690, 4502, 101734, 118210, 250519, 114543, 176906, 189136, 226915, 114544,
    58373, 14662, 77625, 166473, 316415, 221501, 24855, 170927, 165855, 256375, 85976, 67285,
    247633, 106629, 186081, 114895, 106734, 237681, 156532, 15070, 15535, 102550, 237335, 114970,
    57597, 159646, 15571, 118153, 53531, 84039, 276467, 247245, 49014, 160759, 330360, 154511,
    291143, 334735, 356601, 174210, 16637, 315372, 175945, 214137, 287613, 356879, 294096, 167440,
    52279, 253997, 330555, 175976, 357170, 327180, 86507, 81746, 282583, 301737, 81799, 363011,
    160123, 271483, 252440, 189420, 189434, 254164, 95142, 355090, 291682, 189466, 71212, 360211,
    284663, 290210, 189481, 270032, 150034, 172102, 172135, 357844, 295638, 132833, 244972,
    272702, 162198, 172169, 272747, 95779, 168336, 351099, 275719, 154857, 35146, 187457, 135691,
    234010, 196678, 326826, 362569, 273962, 286148, 363438, 61124, 323856, 18991, 351794, 169052,
    179913, 125767, 293480, 269440, 274231, 73837, 189760, 362430, 117114, 353616, 79956, 117252,
    182810, 260332, 189808, 108101, 230530, 180650, 286658, 199944, 299287, 75012, 109242, 354914,
    21883, 278456, 169872, 322921]
private theorem eq22c0 : m14 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -3, -4) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat := [275696,175396]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -3, -4) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m14 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -3, -4) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat := [9066]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -5, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9066]
private theorem eq24 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -7, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [235623, 222134, 48237, 9142, 54869, 63227, 169956, 245, 220, 127091, 225681, 76103, 100623,
    164310, 30042, 127180, 30956, 560, 75930, 242813, 111882, 1648, 197403, 64600, 131719, 184877,
    64111, 170284, 206331, 33851, 28356, 49658, 51022, 89423, 23578, 38419, 10423, 76229, 23875,
    23466, 11117, 183198, 41346, 120351, 181321, 23772, 188923, 170693, 66574, 175722, 92892,
    240383, 257899, 348538, 14955, 323399, 25860, 175848, 24901, 189957, 76553, 104396, 105076,
    159328, 154157, 243060, 23371, 100826, 131122, 1087, 23687, 226233, 206221, 166031, 225735,
    81175, 183261, 100372, 297617, 35746, 28978, 121414, 164997, 284854, 50383, 243193, 56649,
    165542, 181455, 283085, 153187, 155937, 232705, 58215, 105331, 237960, 43480, 93174, 256935,
    161727, 43679, 13918, 105741, 41982, 122774, 110338, 89889, 77089, 219906, 58673, 115845,
    119537, 182293, 299704, 268134, 59460, 208472, 354019, 189990, 45886, 275506, 357503, 95909,
    217764, 72523, 60267, 306705, 202908, 304441, 179317, 319576, 124857, 96214, 96330, 18855,
    240934, 286241, 332444, 333143, 47168, 218658, 194510, 74838, 102327, 98187, 133487]
private theorem eq25 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -5, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [27438, 9117, 82035, 40262, 52897, 222134, 235623, 48237, 22419, 9142, 9133, 50796, 30956,
    100623, 111882, 245, 63375, 127180, 30042, 200153, 220, 98462, 281736, 1648, 136963, 91714,
    48366, 29941, 11117, 31450, 250797, 184877, 23578, 38419, 181662, 92892, 283085, 176521,
    231485, 257899, 348538, 78618, 25860, 175848, 24901, 40946, 104396, 105076, 154157, 75834,
    51160, 23858, 23687, 117874, 111142, 183198, 41346, 181321, 10932, 226233, 93549, 206221,
    188923, 197905, 82438, 170701, 243437, 284854, 56884, 185550, 247415, 51475, 325559, 57971,
    284180, 181455, 99766, 42451, 58215, 191771, 166482, 201598, 146059, 323399, 189182, 105741,
    41982, 24885, 106916, 115845, 116822, 182293, 299704, 354019, 220913, 306705, 338809, 304441,
    354116, 319576, 286241, 47168, 300170, 20311, 218658, 195956, 113349, 341598, 286753, 62889]
private theorem eq26 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -7, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [88381, 219405, 37278, 22363, 126979, 158853, 22440, 75543, 91371, 127059, 40818, 33535, 158884,
    31061, 172, 201528, 85326, 119826, 242813, 127148, 127091, 83150, 119823, 158867, 51084,
    144818, 54911, 127082, 63329, 38338, 63347, 23206, 9480, 33584, 160905, 144385, 184820, 37224,
    35528, 226014, 158976, 501, 41041, 146708, 176297, 9684, 160476, 146727, 98468, 111903,
    297367, 129896, 117774, 41038, 257339, 247053, 221479, 131046, 588, 321726, 41105, 1314,
    36121, 33884, 41384, 35840, 176346, 27900, 181403, 129974, 23578, 51151, 76349, 120616, 1170,
    23683, 86941, 11018, 41346, 11033, 89389, 129451, 1124, 130274, 80781, 127411, 109638, 184877,
    176316, 64082, 163412, 120451, 173139, 129477, 55313, 38534, 54597, 135068, 170375, 203591,
    23714, 11103, 155478, 176357, 34523, 145505, 129502, 51684, 136687, 53990, 109705, 23474,
    52785, 181389, 134886, 127386, 91870, 86313, 23875, 52979, 262535, 164607, 55572, 678, 131715,
    38732, 1068, 160508, 41253, 104507, 86955, 127561, 28051, 127695, 30186, 89423, 120393,
    120588, 127536, 27873, 55757, 160538, 23233, 34856, 23134, 120544, 165145, 82520, 65088,
    232683, 131107, 25309, 159350, 161073, 112327, 261799, 315112, 206727, 117915, 66484, 152748,
    207090, 215627, 161609, 165306, 327377, 128021, 143150, 163132, 144173, 209182, 162525,
    176410, 134975, 76955, 12349, 51431, 28978, 177210, 177225, 137513, 159117, 159410, 152012,
    137378, 121066, 54099, 191848, 11784, 155911, 42241, 24475, 173776, 121481, 51480, 41722,
    129990, 56570, 173802, 185326, 122871, 31765, 81312, 176496, 236190, 166287, 133683, 136955,
    111612, 165562, 92857, 12045, 213740, 109893, 159046, 156042, 160949, 155625, 164862, 164889,
    156064, 76903, 160636, 242013, 28875, 231419, 2378, 225858, 56303, 173734, 128046, 127745,
    133637, 127642, 12315, 226349, 145390, 173753, 2434, 128108, 132255, 185550, 137789, 65995,
    131962, 11902, 109793, 129624, 173823, 234936, 176566, 176604, 4577, 78366, 66247, 127676,
    118375, 253357, 127907, 166457, 177077, 39621, 207303, 173920, 176675, 243831, 177152, 156467,
    215936, 175848, 240262, 114939, 15095, 303330, 43791, 261746, 93469, 25999, 14132, 177196,
    165174, 160566, 1853, 252990, 185505, 127766, 188923, 25181, 303287, 87230, 128150, 272356,
    101053, 121146, 102658, 56671, 163150, 25504, 132347, 127861, 176521, 176533, 164068, 307538,
    176870, 251083, 93698, 197023, 4402, 147930, 106071, 226589, 143346, 138142, 2814, 134267,
    3673, 176613, 128336, 333737, 32378, 4572, 92411, 2845, 122967, 93174, 267597, 152154, 93843,
    165638, 68030, 121712, 112768, 138942, 68647, 145028, 134289, 106341, 78413, 181793, 359015,
    166397, 24643, 177011, 24657, 243666, 301693, 219874, 177039, 90303, 131205, 3049, 265421,
    128571, 4165, 177055, 121846, 192213, 132506, 177093, 156616, 177119, 176661, 177135, 14942,
    315163, 177148, 77667, 177449, 147743, 122765, 105698, 25873, 285242, 118420, 81546, 32082,
    15041, 198097, 145739, 132620, 112995, 135350, 173666, 102570, 39126, 24185, 177478, 202743,
    99041, 165118, 176745, 103634, 67525, 25027, 118465, 54086, 101602, 25408, 162763, 12553,
    181538, 105952, 92888, 135123, 58002, 15221, 203756, 240383, 192132, 138469, 231485, 138068,
    25602, 252887, 215765, 13279, 163516, 177295, 176853, 14363, 177301, 3586, 36289, 118210,
    143381, 243799, 105372, 183298, 105379, 3754, 175728, 93823, 177354, 135257, 13505, 177525,
    128441, 119202, 147629, 211858, 148062, 58526, 53182, 243906, 57499, 176988, 13593, 159263,
    68078]
private theorem eq27c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [220228, 173884, 128505, 153362, 225054, 216193, 128550, 156578, 67041, 78560, 266113, 266135,
    42817, 32464, 338088, 78639, 13854, 305919, 14955, 156403, 177436, 13861, 143269, 134674,
    176698, 189183, 106725, 177462, 281492, 43004, 211445, 154422, 84030, 49961, 14072, 128613,
    305271, 203838, 147500, 90121, 177232, 110017, 156138, 112610, 251690, 4479, 161690, 291009,
    198242, 57431, 258676, 58866, 58417, 29144, 177510, 156217, 219825, 3858, 25664, 68004, 54172,
    166886, 3987, 171392, 226931, 225789, 210884, 177619, 133802, 25918, 3144, 135366, 68946,
    197052, 311711, 216222, 156771, 348558, 69067, 119603, 115739, 177674, 163703, 177786, 267677,
    177808, 336831, 69319, 177884, 177888, 186375, 186408, 311991, 285483, 119342, 157013, 161986,
    43982, 189236, 177952, 177978, 5115, 296760, 340503, 178015, 198446, 285533, 69596, 87773,
    167081, 213851, 359884, 148702, 224942, 178118, 178131, 192748, 154605, 178149, 107237,
    278758, 167146, 348612, 221917, 178165, 300756, 171833, 16356, 334420, 174149, 253841, 178213,
    171868, 345891, 308990, 276680, 174179, 192945, 5600, 304165, 241015, 107511, 178288, 16679,
    330484, 298008, 278098, 263924, 227698, 178378, 178389, 238679, 178400, 208183, 94648, 119537,
    110658, 263988, 16933, 227850, 174319, 160000, 5699, 178533, 178550, 160024, 178565, 178601,
    347429, 82841, 139892, 155394, 212333, 333421, 198769, 178623, 161450, 163807, 332612, 263028,
    362472, 123493, 146145, 178863, 157408, 99290, 178870, 346898, 135466, 45053, 178912, 71420,
    135472, 130608, 6434, 224591, 327747, 362254, 146495, 256627, 45249, 264240, 335686, 341260,
    309977, 59812, 204583, 157509, 157525, 334845, 17675, 157609, 336675, 217280, 225344, 329063,
    350430, 182386, 7078, 210676, 7102, 160208, 146204, 130668, 7210, 135573, 135589, 178991,
    300490, 45668, 124086, 124097, 352376, 362235, 7288, 347782, 179018, 150049, 36750, 228530,
    179071, 326337, 174531, 134748, 220881, 140694, 99325, 190013, 179109, 275506, 280676, 45933,
    168309, 168336, 179126, 160250, 150254, 158106, 7555, 124399, 263131, 348055, 314120, 124465,
    79443, 305140, 18409, 60193, 179222, 233896, 150370, 179242, 196470, 338285, 179270, 262488,
    179302, 233935, 182555, 82976, 179328, 124857, 136384, 152838, 18724, 104084, 124903, 359115,
    232127, 223058, 239293, 201309, 179510, 60855, 179529, 179539, 350897, 363668, 289874, 7952,
    7980, 361970, 274043, 46390, 237176, 179616, 81903, 308174, 150582, 324381, 298673, 160324,
    284740, 314789, 288276, 179689, 8330, 213035, 289979, 179738, 179750, 61506, 277346, 312830,
    324605, 135734, 179786, 232472, 19432, 265645, 179808, 168922, 8681, 125523, 176079, 325060,
    73345, 179877, 206273, 272000, 46971, 169022, 189681, 245794, 19815, 133085, 179930, 187667,
    264679, 179951, 179977, 187698, 158688, 218334, 189718, 311693, 169135, 191011, 354596,
    229251, 187781, 8901, 8918, 277581, 314269, 180105, 324280, 160441, 73710, 180150, 269420,
    269466, 199236, 129002, 223186, 136479, 246113, 136495, 117099, 188003, 194483, 315942,
    180236, 180240, 110772, 182754, 133238, 180291, 74012, 180323, 194510, 180362, 180374, 312564,
    325796, 230488, 194541, 142089, 188244, 304792, 180460, 252209, 180490, 234514, 180512,
    180542, 180557, 232342, 342989, 20903, 20977, 180592, 180620, 180627, 182859, 246526, 339591,
    126442, 40121, 129173, 180755, 184557, 180790, 180809, 199729, 307177, 126631, 50141, 352452,
    318445, 346765, 136003, 213544, 180847, 180869, 180892, 21588, 151738, 180927, 342034, 136044,
    119499, 302475, 181001, 200734, 314432, 181020, 74742, 133464, 169574]
private theorem eq27c450 : m27c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1,
  0) c27c450 = m27c450 := by decide +kernel
private noncomputable def c27c900 : List Nat :=
  [269778, 40185, 111481, 196094, 199953, 191556, 196116, 248589, 50597, 181125, 181142, 188418,
    169676, 88275, 181167, 29721, 181168, 142829, 169772, 175242, 176233, 175257, 98174, 99497,
    75153, 169834, 129244, 360849, 181260, 175296, 129264, 98253, 281682, 109389, 129370, 353906,
    40249, 136579, 188569, 75358, 136134, 63031, 337492, 22252, 293138]
private theorem eq27c900 : m27c450 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1,
  0) c27c900 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1, 0)
  ((c27c0 ++ c27c450) ++ c27c900) = m27 := (fastChain (fastChain eq27c0 eq27c450) eq27c900)
private noncomputable def c28c0 : List Nat :=
  [32, 22287, 27429, 90902, 90922, 9129, 9171, 30997, 22424, 131330, 54869, 75535, 91395, 54818,
    98420, 100664, 127033, 119843, 40807, 29880, 40940, 37848, 119900, 219464, 257559, 164329,
    235640, 35298, 83109, 155144, 129402, 89201, 103761, 23091, 22658, 34792, 343, 133621, 27606,
    75996, 34779, 129930, 127113, 131708, 55073, 127292, 85525, 119967, 75930, 120065, 197579,
    158945, 154042, 338648, 9857, 103948, 185083, 27717, 550, 63598, 119725, 9665, 285117, 29933,
    163280, 134825, 127217, 76758, 163059, 252596, 214989, 136169, 183173, 100337, 104925, 89404,
    134931, 113824, 155468, 50946, 99698, 183869, 117815, 243105, 202247, 103455, 104957, 101412,
    98583, 76223, 120403, 76371, 63817, 48321, 219671, 214242, 23530, 183518, 40476, 127973,
    127396, 48397, 55743, 1036, 1222, 1095, 103468, 99954, 100904, 120177, 28094, 155529, 31649,
    49553, 9204, 105076, 22887, 51106, 63961, 10465, 1073, 164738, 53035, 127461, 28439, 23905,
    120165, 134104, 88983, 197821, 341793, 41098, 54535, 101079, 120624, 38480, 23256, 266020,
    104568, 23279, 89094, 23756, 272466, 109915, 118033, 137436, 162676, 272983, 171279, 127781,
    135004, 165482, 11312, 197445, 205666, 127825, 24684, 128576, 177061, 211378, 29367, 314885,
    56109, 23679, 202557, 173188, 1611, 31584, 134617, 120470, 89594, 89449, 65617, 238162,
    102798, 176381, 11523, 156095, 235038, 109922, 137352, 297617, 120664, 82615, 121017, 336449,
    129589, 56898, 56427, 134981, 137743, 188979, 65462, 87055, 131193, 184224, 191690, 38658,
    121960, 65522, 196975, 128172, 165534, 121236, 66046, 56649, 65593, 58728, 15180, 330894,
    67636, 258736, 25593, 14313, 238086, 190297, 36359, 122294, 93197, 87086, 191944, 84273,
    114647, 112818, 136284, 129667, 118315, 253323, 147414, 66236, 68861, 122810, 224475, 12887,
    85716, 54197, 283054, 113025, 52145, 186120, 53531, 84032, 77135, 77141, 25057, 1639, 260711,
    10148, 1650, 76596, 109716, 10451, 10851, 10604, 270155, 104602, 159164, 53272, 120646,
    251725, 120677, 120825, 164997, 41672, 121466, 296733, 78221, 121974, 29074, 66025, 202513,
    13141, 215741, 105949, 81367, 147821, 184169, 136266, 100046, 250951, 153606, 77039, 200941,
    155937, 185700, 147584, 104019, 226566, 14487, 43390, 155962, 51982, 195451, 210638, 32024,
    185713, 93775, 189167, 13444, 312675, 37727, 58324, 66135, 224888, 128400, 87544, 83950,
    135269, 49638, 128488, 84257, 66957, 171386, 154365, 24627, 68624, 122383, 42654, 121750,
    290673, 111309, 262713, 191990, 191747, 32053, 137011, 133813, 221509, 186107, 293288, 262274,
    25939, 77803, 52995, 159302, 128635, 153972, 58630, 14105, 224908, 121904, 24222, 24230,
    356765, 357334, 84460, 244248, 300715, 184754, 357972, 192839, 148870, 346557, 139619, 212209,
    227442, 16486, 84602, 160064, 160083, 182253, 103101, 119026, 339356, 6216, 283265, 349486,
    193420, 193449, 45357, 309992, 345140, 222952, 302779, 354381, 123817, 160201, 7055, 326079,
    133879, 299921, 124026, 174489, 306049, 124341, 124364, 184442, 304395, 183439, 354116,
    124718, 254615, 150403, 352791, 228830, 336304, 332509, 339501, 264433, 125376, 135766,
    168862, 133062, 350824, 258324, 133177, 125888, 256999, 231912, 33153, 135832, 323186, 306907,
    185037, 182698, 30788, 176114, 125996, 61715, 47258, 126021, 158812, 187866, 126064, 141891,
    304701, 208715, 300309, 345535, 129818, 345355, 246236, 301439, 260375, 269634, 194586,
    350723, 255422, 129162, 52685, 184539, 126623, 197230, 135994, 255627, 136556, 133450, 183819,
    133487, 126795]
private theorem eq28c0 : m27 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 3, -4) (1, 1, 0)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat := [98228,324811,118861,85283]
private theorem eq28c450 : m28c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 3, -4) (1, 1,
  0) c28c450 = m28 := by decide +kernel
private theorem eq28 : m27 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 3, -4) (1, 1, 0)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat :=
  [20, 75384, 40777, 9086, 214856, 209095, 85298, 9892, 9157, 103822, 9314, 22505, 294836, 31233,
    158934, 120122, 80300, 535, 144861, 83574, 221464, 63663, 76479, 75679, 119976, 75661, 120314,
    284641, 99636, 131664, 91046, 63804, 56058, 81065, 86677, 2255, 37921, 121216, 235122, 52852,
    4046, 13650, 39114, 34282, 104935, 98516, 159018, 23832, 100922, 88692, 50305, 196254, 35883,
    159088, 184677, 100372, 281763, 120774, 170670, 48525, 155083, 120873, 92799, 236877, 49691,
    252849, 105319, 236910, 203255, 78461, 173566, 112849, 136298, 66976, 24951, 24961, 59103,
    325938, 160979, 86507, 280401, 299840, 172052, 124480, 125392, 184965, 246583, 126668]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20, 75384, 40777, 30956, 9892, 103822, 294836, 75661, 560, 30004, 80300, 535, 144861, 76479,
    221464, 256238, 55967, 10871, 75679, 83330, 81065, 284641, 119976, 99636, 91046, 175468,
    51022, 1501, 23903, 63804, 56058, 76246, 118900, 86677, 2255, 234973, 37921, 278839, 235122,
    52852, 173564, 13650, 173270, 132571, 99078, 160586, 159328, 98518, 101101, 23832, 164682,
    183530, 188675, 88692, 55454, 184883, 103479, 137587, 80638, 165161, 161274, 155610, 215431,
    267346, 48525, 155083, 120873, 92799, 56974, 43175, 137001, 29069, 252849, 181589, 236910,
    78461, 112849, 131869, 136298, 66976, 130123, 166938, 166627, 211426, 77066, 24951, 325938,
    167228, 315432, 54269, 167906, 140418, 278198, 208680, 172052, 299441, 79418, 124480, 160892,
    336764, 184965, 133346, 246583, 126668, 260640, 85222, 188511, 301999, 310507]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20, 75384, 235623, 40777, 9086, 214856, 22345, 75476, 85298, 9892, 33856, 22627, 33558, 9157,
    29917, 35514, 120122, 164310, 63663, 119976, 256238, 80300, 1142, 284641, 56231, 23466, 10217,
    104466, 188675, 63804, 81065, 256872, 120314, 86352, 137655, 155313, 121216, 52852, 173566,
    4046, 68150, 39114, 80539, 34282, 99636, 127356, 81034, 101101, 164682, 1264, 50305, 103479,
    35883, 185864, 184677, 170670, 48525, 155083, 120873, 92799, 236877, 38650, 49691, 127855,
    275346, 252849, 138118, 223716, 129531, 112849, 23807, 15534, 132207, 350759, 162447, 340029,
    128785, 280401, 299840, 225405, 124480, 125392, 169205, 126668, 349099, 37136]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 7, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [9086, 40281, 75476, 214856, 9157, 75553, 75689, 29917, 22821, 9557, 181292, 33856, 103822, 320,
    35514, 75661, 9804, 120122, 175634, 9420, 38375, 144861, 76479, 741, 181321, 119978, 9782,
    183152, 256238, 63663, 83330, 1500, 23903, 38938, 250445, 256872, 137655, 284641, 56231,
    23466, 10217, 188675, 10359, 86352, 35883, 184677, 183257, 121216, 238078, 131469, 166938,
    99078, 80539, 33830, 127356, 159328, 164680, 117862, 1264, 88692, 23285, 197403, 50305,
    103479, 38429, 165161, 184629, 155648, 159088, 25125, 170670, 267346, 284854, 120873, 92799,
    170717, 121943, 127855, 275346, 185607, 128311, 250835, 148285, 87325, 105529, 223716, 165718,
    52852, 66976, 42780, 300241, 24947, 350759, 348083, 26016, 116002, 16146, 178096, 16240,
    203168, 167228, 200466, 356900, 149484, 299840, 167906, 278198, 167958, 33000, 136367, 233950,
    96145, 346091, 125263, 169205, 201090, 342942, 180282, 234418, 338465, 126668, 349099]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 5, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33c0 : List Nat :=
  [29817, 90902, 9142, 90922, 9129, 40281, 30956, 48192, 155144, 131330, 54869, 143017, 75535,
    37848, 91395, 40940, 9262, 164329, 30042, 219464, 29880, 82215, 129402, 246939, 40833, 63298,
    98388, 100664, 129930, 119937, 75661, 75996, 119978, 63227, 143033, 164377, 560, 131708,
    75930, 170177, 41067, 103822, 297198, 158945, 164348, 111067, 173135, 29977, 64426, 119922,
    550, 620, 181292, 164682, 83330, 181321, 9665, 29933, 172710, 127180, 144861, 183869, 64230,
    38429, 214989, 175634, 250780, 136169, 63598, 23903, 342882, 103479, 222125, 119725, 256238,
    154157, 89404, 48337, 10359, 23530, 170206, 23313, 163059, 1464, 181373, 250797, 120351,
    120165, 197403, 127292, 127217, 56231, 188675, 89294, 64111, 183518, 49553, 9782, 41098,
    159328, 202557, 103510, 48321, 235496, 949, 243113, 64600, 170284, 105076, 48397, 55743,
    155458, 51022, 1073, 23466, 63817, 103468, 10871, 11771, 104957, 98583, 117862, 134931, 91070,
    270155, 2255, 272466, 161735, 92103, 267370, 147296, 41672, 3535, 188979, 131183, 127839,
    12481, 34021, 165932, 76592, 55967, 63781, 10465, 134617, 214609, 80638, 164815, 165206,
    185847, 155694, 191617, 166728, 165357, 155549, 164997, 231735, 127498, 29074, 29102, 211812,
    198190, 256935, 68264, 89056, 166507, 122720, 41982, 181813, 24901, 29367, 131122, 89449,
    102585, 159164, 109922, 12131, 166048, 183261, 128010, 56331, 120666, 131926, 164921, 290836,
    290644, 197821, 336449, 87191, 43175, 43188, 135004, 165482, 11312, 121523, 39342, 258642,
    165542, 175722, 25444, 37386, 58728, 330894, 248951, 14313, 77025, 238086, 84183, 226566,
    58799, 37713, 3737, 210655, 165718, 253271, 24684, 173270, 138281, 171511, 191747, 165024,
    85708, 172840, 175455, 173600, 201598, 146053, 278855, 48904, 24147, 166618, 300241, 14020,
    276366, 90411, 12887, 24947, 314885, 82714, 54197, 283054, 115611, 99078, 165135, 53531,
    10236, 23905, 165161, 1706, 161274, 155610, 225064, 104606, 53270, 82590, 100372, 121280,
    147252, 251725, 120677, 65867, 35746, 56506, 65462, 66025, 56649, 176815, 112553, 25458,
    57204, 296445, 181720, 102736, 155951, 13348, 185649, 189097, 138505, 308848, 36017, 189167,
    186269, 66135, 185787, 181775, 216183, 90254, 266951, 13544, 175781, 66957, 165660, 68624,
    225137, 105529, 135292, 129658, 121750, 110253, 290673, 131869, 66236, 291037, 12737, 195391,
    166938, 177061, 173231, 111361, 173944, 171642, 165855, 89858, 181606, 122774, 12855, 166627,
    133813, 59060, 293288, 102993, 77803, 155985, 159302, 128635, 4257, 181866, 181881, 350759,
    224908, 15571, 181897, 278867, 192572, 359457, 356601, 308658, 356765, 331400, 116002, 295258,
    285490, 189252, 296520, 259101, 263669, 346847, 184754, 203168, 16310, 148870, 340326, 167228,
    148901, 266165, 175923, 204279, 87858, 182153, 175945, 167468, 182191, 193135, 315432, 200466,
    160083, 182253, 81746, 339356, 309869, 224565, 321565, 163827, 160107, 182373, 143588, 291854,
    187039, 123616, 291872, 157660, 160201, 135520, 363989, 167906, 232098, 149918, 316504,
    278198, 133879, 208680, 274951, 174489, 317142, 167985, 146229, 157802, 259648, 157823,
    182432, 270032, 124161, 356282, 176022, 341849, 328914, 158065, 168380, 84854, 258091, 46186,
    184442, 7772, 302148, 331633, 306705, 344859, 245371, 124718, 150403, 233950, 96214, 346091,
    228830, 315722, 158303, 306786, 288250, 168662, 182563, 26761, 163040, 323179, 135766, 26794,
    350824, 239575, 350302, 321116, 174901, 327469, 290088, 286366, 293480, 256999, 231912,
    277533, 33153, 160892, 336764, 176114]
private theorem eq33c0 : m27 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, -4) (1, 1, 0)
  c33c0 = m33c0 := by decide +kernel
private noncomputable def c33c450 : List Nat :=
  [61723, 355386, 362136, 332791, 269440, 103287, 337844, 102488, 342942, 300309, 180336, 203063,
    246236, 119449, 74088, 182810, 62316, 260327, 189808, 344196, 358055, 206571, 321291, 205899,
    255422, 310403, 191541, 97961, 275835, 175205, 182911, 74903, 119048, 109120, 278977, 278577,
    21938, 182959, 21983, 133570, 169898, 118861, 209060]
private theorem eq33c450 : m33c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, -4) (1, 1,
  0) c33c450 = m33 := by decide +kernel
private theorem eq33 : m27 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, -4) (1, 1, 0)
  (c33c0 ++ c33c450) = m33 := (fastChain eq33c0 eq33c450)
private noncomputable def c34 : List Nat :=
  [32, 20, 75384, 27429, 40807, 127033, 170065, 9171, 34792, 22658, 34779, 145403, 30997, 54913,
    22424, 235640, 257559, 294836, 120111, 119900, 127113, 30004, 55073, 334, 154042, 338648,
    99642, 343, 118900, 221464, 164553, 89201, 35298, 117815, 164239, 185083, 76758, 55694, 76479,
    224948, 120177, 134825, 120624, 10546, 38480, 55909, 101412, 76800, 53035, 76246, 184883,
    104925, 1639, 22887, 91046, 175468, 1501, 173084, 23756, 234973, 235038, 162676, 121017,
    171279, 190297, 226446, 221509, 106799, 84032, 120249, 160586, 120592, 23678, 230683, 63961,
    183530, 50946, 1222, 80799, 173188, 1095, 170366, 164738, 112094, 127461, 23279, 89709, 89594,
    238162, 11523, 156095, 118033, 297617, 90988, 183267, 196798, 56898, 56427, 272983, 191690,
    121960, 28255, 137001, 29069, 128172, 166771, 128311, 195451, 185713, 236910, 36359, 58324,
    136284, 118315, 111309, 191990, 147414, 143254, 67120, 211378, 262274, 25939, 77070, 85716,
    77141, 25057, 116074, 192837, 346557, 183971, 198637, 116628, 119026, 45533, 7055, 140418,
    176041, 150271, 299441, 79418, 133062, 258324, 340107, 185037, 125996, 61909, 301439, 20865,
    169813, 85222]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [27429, 246882, 164246, 102348, 48177, 170065, 98420, 54917, 129884, 100626, 100700, 34792,
    163376, 172732, 30004, 27944, 145403, 111529, 27569, 127113, 119843, 37653, 154042, 136885,
    33851, 27797, 230628, 294836, 164310, 334, 197579, 136963, 101407, 164239, 164287, 9204,
    119900, 146378, 127975, 104485, 164502, 104140, 319, 185083, 120057, 183152, 153257, 221464,
    164553, 30083, 183017, 184883, 64662, 112029, 55000, 170085, 10148, 55909, 23678, 76223,
    230683, 86871, 11117, 112094, 202247, 155228, 33832, 22887, 1222, 55694, 1501, 170352, 52562,
    76078, 134909, 91879, 38471, 183834, 55419, 197923, 55073, 164405, 104925, 1374, 103441,
    120592, 91046, 80799, 152020, 103948, 76246, 99954, 76479, 173084, 134646, 164794, 154070,
    89663, 171088, 144482, 196798, 56427, 272983, 49680, 191690, 28255, 215361, 189040, 258736,
    170905, 12827, 77040, 32573, 284609, 106799, 77089, 120249, 164764, 1650, 120628, 127424,
    183530, 104466, 183200, 159145, 170432, 66467, 191659, 171059, 25125, 295085, 39182, 171143,
    92717, 236631, 297617, 131742, 99984, 103844, 51227, 284854, 56974, 80916, 127781, 296733,
    195337, 65522, 137001, 29069, 52806, 196975, 128172, 166771, 183632, 215741, 181675, 15181,
    67636, 100046, 25593, 237784, 192147, 181728, 192294, 198231, 4502, 148285, 226446, 36359,
    98960, 113858, 58412, 87086, 91098, 216027, 145988, 226470, 215559, 200369, 156313, 171456,
    136284, 118315, 170789, 191990, 156334, 278619, 183673, 170876, 225168, 114895, 192066, 90351,
    115540, 207320, 77070, 166671, 156008, 170971, 159719, 69202, 192837, 361519, 167343, 116593,
    330536, 175964, 298070, 327714, 175976, 322212, 297002, 70697, 45102, 157691, 337541, 174454,
    157774, 135547, 140418, 183719, 316926, 26500, 228484, 26536, 191441, 176041, 150271, 299441,
    79418, 355368, 33000, 189643, 187494, 96974, 158677, 168992, 97030, 325147, 125888, 185037,
    33241, 169365, 362856, 61909, 62191, 311793, 180650, 74916, 308567, 169813, 62758, 352091,
    85222, 173070]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [221764, 32, 27429, 75476, 9171, 164246, 30997, 98420, 9157, 54818, 35298, 22658, 164239, 75553,
    38375, 120065, 257559, 33830, 170028, 22424, 164310, 319, 197579, 9804, 154042, 40807, 9212,
    89201, 55073, 35514, 119900, 22821, 127113, 343, 338648, 185083, 134825, 183152, 38938,
    183173, 31649, 202247, 119967, 76758, 137655, 104925, 54535, 127973, 136963, 23679, 76223,
    1222, 80799, 1095, 11117, 164738, 127461, 250445, 120470, 250935, 55419, 137352, 297617,
    232976, 82615, 162676, 121017, 2080, 36359, 223716, 253323, 85525, 260711, 38480, 101412,
    22887, 1152, 173188, 163079, 1500, 53035, 28439, 23279, 23285, 10604, 183200, 164794, 23756,
    118033, 25125, 165315, 90988, 120825, 51227, 284854, 56427, 296733, 65522, 196975, 166264,
    13141, 215741, 81367, 15180, 147821, 258736, 147528, 25593, 147876, 128311, 195451, 185713,
    148285, 83950, 84257, 122383, 87325, 156313, 136284, 191990, 131469, 147414, 139187, 360372,
    341074, 346557, 139619, 167343, 167958, 183439, 33000, 293342, 96145, 352791, 336304, 264433,
    73128, 258324, 195956, 208715, 343543, 345535, 20447, 324071, 301439, 194656, 180650]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 3, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [221764, 32, 98420, 164246, 30997, 35298, 37653, 22658, 266, 103383, 170065, 38375, 164239,
    164310, 111882, 33830, 75553, 129884, 54913, 120065, 170028, 319, 334, 89246, 9804, 80539,
    257559, 119885, 164485, 109649, 183834, 202247, 119967, 104485, 38938, 134646, 55000, 252596,
    183152, 28744, 11117, 112094, 55419, 137655, 134825, 120628, 38480, 136963, 1152, 1095,
    127461, 252580, 250935, 66467, 1998, 152941, 98960, 122383, 118315, 164764, 104925, 28381,
    120592, 127424, 22841, 55832, 163075, 104466, 10604, 183200, 164794, 170422, 89639, 102798,
    89663, 1801, 25125, 215979, 165315, 2545, 82402, 2006, 197923, 82615, 263438, 284854, 130484,
    38991, 49680, 65522, 166264, 42389, 166771, 297684, 147821, 105150, 39017, 39370, 147876,
    241327, 33994, 4502, 40535, 214105, 148285, 226446, 113858, 58412, 84257, 138644, 165690,
    67006, 131469, 122493, 283128, 258576, 159719, 69202, 154526, 235199, 360372, 355658, 183078,
    346557, 155361, 227425, 167343, 116628, 87938, 299840, 128832, 167960, 183719, 124614, 293342,
    336304, 73128, 133062, 195956, 218719, 208715, 343543, 345535, 129812, 231943, 347140, 311793,
    142224, 180650]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 1, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [221764, 32, 22287, 27429, 9086, 40281, 90904, 22394, 9129, 27590, 75476, 30997, 29880, 22424,
    40784, 9157, 54875, 119843, 33558, 119900, 35298, 22627, 119937, 40940, 23101, 119978, 320,
    35514, 54818, 164310, 75553, 35349, 343, 22658, 103761, 257559, 75996, 129930, 33830, 319,
    131708, 83108, 120065, 40807, 119922, 197579, 272457, 85521, 9804, 9665, 185083, 170028, 485,
    285117, 120122, 120010, 127180, 33856, 127113, 183152, 183869, 257540, 49909, 9212, 134825,
    214242, 28779, 202247, 127292, 23466, 11117, 164738, 10604, 119967, 9782, 256238, 127356,
    56231, 1500, 23905, 219671, 31649, 50305, 75734, 260711, 54535, 89404, 34270, 155468, 164680,
    1095, 80539, 1401, 127396, 130302, 23679, 1043, 222232, 1073, 41324, 1611, 53035, 28439,
    120470, 137655, 2111, 295137, 153590, 41729, 11312, 197445, 135028, 122121, 155109, 155962,
    3737, 185787, 118315, 131469, 128576, 105076, 101079, 120624, 38480, 98583, 120323, 1222,
    202557, 173188, 134931, 10217, 188675, 23279, 23285, 1717, 270155, 23756, 184629, 170422,
    35883, 155648, 207031, 41450, 235991, 82615, 162676, 48416, 262168, 65522, 24527, 127825,
    12481, 58728, 67636, 25459, 185607, 25546, 189059, 289249, 25622, 186219, 147584, 250835,
    210638, 148285, 13544, 111688, 132495, 87325, 223716, 68770, 24684, 41879, 42780, 191747,
    166938, 160491, 1648, 56109, 54060, 51022, 10465, 10851, 1264, 127461, 65617, 238162, 161274,
    155610, 35892, 287336, 104606, 307444, 159088, 159164, 238199, 137436, 137352, 144279, 25237,
    198157, 41672, 170717, 152115, 134981, 137743, 131193, 38650, 165482, 121974, 121121, 128172,
    315131, 121216, 51902, 202513, 13141, 215741, 15180, 112553, 78267, 39370, 234920, 122886,
    66676, 31957, 185700, 14463, 181749, 36328, 181589, 143373, 303757, 32024, 66135, 128400,
    306006, 83950, 3893, 128492, 210849, 68624, 122383, 112818, 123018, 23807, 106488, 183354,
    348083, 26016, 267702, 186310, 249611, 139291, 354960, 16146, 350064, 16240, 184764, 346557,
    139619, 212209, 350604, 140163, 280401, 299840, 167958, 133879, 259648, 136367, 185013,
    362827, 233950, 96214, 96330, 311830, 245631, 282045, 234119, 336304, 61186, 184478, 199211,
    335866, 73128, 125376, 135766, 8701, 258324, 316632, 128975, 195956, 246162, 345535, 320154,
    234428, 126234, 338465, 142098, 344189, 251484, 350723, 21430, 266639, 52685, 135994, 342951,
    184847, 349099, 133450, 74753]
private theorem eq38 : m27 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [40777, 90922, 9171, 22854, 75535, 22345, 155144, 164329, 201, 232001, 37848, 163280, 85298,
    27606, 338648, 55073, 89201, 163059, 136169, 51106, 76371, 114095, 34282, 127973, 112066,
    99954, 238078, 129667, 119725, 10148, 1567, 120592, 98516, 27840, 24291, 23055, 63961, 63821,
    40476, 185864, 176381, 48525, 120873, 49691, 203330, 196975, 127792, 258736, 13251, 138118,
    104019, 226566, 36359, 58324, 121674, 171386, 129531, 136284, 253469, 242664, 357334, 16486,
    233380, 225405, 150403, 264433, 125263, 363571, 168862, 129059, 180282, 129818, 345355,
    126623, 197230]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 7, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [29817, 90922, 131330, 164246, 75535, 155144, 75689, 55073, 9262, 164329, 37848, 163280, 181292,
    219464, 27606, 338648, 9625, 89201, 163059, 620, 28381, 181321, 10359, 197403, 30042, 136169,
    1639, 23903, 1289, 99954, 40476, 176381, 203330, 14295, 257869, 226566, 37727, 129667, 119725,
    127973, 23055, 1152, 99698, 63817, 31584, 250797, 1706, 1821, 25125, 232976, 205666, 258736,
    77025, 192168, 40522, 104019, 214105, 36359, 58324, 171386, 154365, 105529, 253469, 356765,
    202276, 341074, 315290, 167228, 16486, 150403, 353503, 264433, 168862, 304691]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 5, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [29817, 22304, 164246, 85298, 75535, 75689, 22720, 22345, 307421, 63598, 22854, 201, 34282,
    163282, 232001, 23007, 27606, 338648, 181292, 35649, 129, 103383, 296675, 89215, 63265, 28381,
    51106, 76371, 76253, 114095, 30042, 1567, 63821, 1289, 10656, 326491, 297408, 185864, 120873,
    203330, 14295, 138118, 226566, 129667, 24291, 23055, 99698, 28744, 31584, 99954, 10995, 40476,
    176381, 247305, 1821, 25125, 49691, 205666, 29075, 238078, 232824, 92350, 147614, 195451,
    214105, 36359, 58324, 121674, 28310, 154365, 106563, 253469, 216228, 202276, 43992, 341074,
    171847, 164127, 16486, 222843, 233380, 225405, 264433, 125263, 363571, 129059, 180282]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 7, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [29817, 164246, 22854, 63265, 75531, 9262, 75689, 31327, 103383, 181292, 28381, 396, 9625, 129,
    89215, 9363, 9813, 114095, 181321, 155517, 197403, 263208, 111882, 242990, 620, 23648, 76253,
    50414, 10359, 30042, 1567, 1289, 11084, 10656, 297408, 185864, 232976, 12003, 226566, 113764,
    170990, 22899, 23055, 63781, 99698, 55816, 28744, 23903, 250797, 10995, 1821, 25125, 30234,
    112153, 205666, 29074, 14295, 210185, 14489, 214109, 28310, 253469, 356765, 202276, 296520,
    43992, 341074, 222843, 143738, 289987, 91326, 319743, 129059, 274290, 358055]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 5, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [221764, 32, 29817, 40281, 22394, 9142, 9129, 27590, 75476, 164310, 35298, 119978, 30997, 23101,
    266, 9262, 103383, 48192, 111882, 164329, 131698, 22658, 320, 35514, 257559, 82215, 129930,
    40833, 164237, 33830, 30042, 75996, 131330, 119937, 343, 164246, 319, 75553, 183834, 143033,
    63227, 246939, 33856, 181321, 10359, 197403, 202247, 50414, 119576, 309630, 10604, 55419,
    80539, 127292, 119967, 170028, 250797, 949, 75734, 164001, 164348, 119922, 119885, 252596,
    281747, 183152, 620, 120065, 181292, 9804, 127180, 158902, 9813, 256238, 27969, 104925, 1401,
    48397, 28744, 23466, 1095, 1500, 63821, 164738, 76253, 9782, 28381, 1264, 10217, 11117, 28439,
    105076, 127356, 159328, 136963, 10840, 1152, 10451, 83330, 163079, 188675, 127461, 23285,
    137655, 207031, 2006, 2080, 130484, 214105, 148285, 3737, 260711, 1648, 120624, 38480, 130302,
    56231, 98583, 23679, 63781, 164680, 111579, 103510, 23903, 1289, 10073, 88685, 165161, 164794,
    164815, 155610, 35883, 56692, 25125, 30234, 221966, 137352, 235991, 165315, 165357, 43162,
    251725, 120827, 53352, 82615, 198157, 48416, 87191, 40399, 240820, 38991, 49680, 65522, 11312,
    127825, 119597, 14313, 77025, 241327, 192168, 33994, 308848, 226566, 181749, 36328, 210638,
    40535, 36017, 37713, 4598, 36062, 52839, 165660, 122383, 253271, 131469, 114752, 166938,
    10021, 1043, 22841, 51022, 131122, 117862, 173188, 55832, 164779, 1706, 161274, 170422,
    173708, 35892, 321447, 89639, 189932, 290929, 161735, 128010, 92101, 131904, 2545, 82402,
    131926, 2026, 120677, 25239, 65867, 243429, 162676, 51227, 2051, 236877, 243489, 43175,
    127498, 165482, 24527, 128172, 29074, 166264, 42389, 12481, 211812, 297684, 144972, 112553,
    78267, 57204, 296445, 39370, 25546, 135028, 290813, 147876, 13348, 186011, 43304, 15321,
    58269, 181589, 236905, 15433, 257899, 201684, 13544, 306006, 83950, 84257, 87325, 173525,
    279785, 68770, 24684, 67006, 42780, 160748, 69202, 192572, 177724, 274543, 235199, 202276,
    295258, 360372, 341074, 201770, 355658, 16146, 346847, 16240, 184754, 340326, 346557, 227425,
    249711, 87858, 167343, 5583, 71158, 182373, 87938, 123864, 178937, 299840, 167906, 232098,
    128832, 278198, 167958, 133879, 146229, 183719, 259648, 124614, 259842, 185013, 233950,
    294350, 346091, 315722, 96330, 311830, 295875, 245631, 274057, 304564, 8055, 310198, 323856,
    336304, 168662, 96808, 298821, 73128, 125390, 8701, 19559, 239575, 126116, 195956, 343543,
    345535, 248484, 180336, 74101, 301439, 274290, 362768, 358055, 97693, 230980, 21038, 180650]
private theorem eq43 : m27 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 1, -4) (1, 1, 0) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [90922, 90902, 22287, 27429, 75535, 155144, 40784, 54818, 63265, 29880, 75930, 9157, 98420,
    22424, 98388, 54875, 40940, 37848, 83108, 219464, 272457, 127113, 183869, 40807, 85521,
    250780, 134825, 241981, 1073, 183173, 9665, 176381, 54535, 89404, 1222, 28779, 238162, 159088,
    1817, 147598, 223716, 119900, 119725, 41098, 10851, 144861, 134617, 23279, 183200, 1717,
    270155, 258606, 53270, 166728, 41672, 336449, 80916, 13141, 231470, 15180, 25459, 14295,
    102736, 210185, 155109, 303757, 66135, 68624, 105529, 43857, 123018, 23807, 128576, 191747,
    308658, 296520, 139510, 350064, 250866, 143588, 140217, 96214, 184478, 163040, 129812, 234428,
    251484, 102070]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 3, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [90922, 54802, 214798, 30956, 75531, 91395, 54913, 104142, 31108, 29880, 40940, 219464, 155144,
    98388, 75930, 54875, 50803, 9157, 134124, 37848, 230, 38411, 134646, 241981, 183869, 11084,
    243113, 232517, 120120, 1382, 89404, 235672, 10871, 134617, 83432, 66467, 303630, 41672,
    210185, 119725, 41098, 28119, 1374, 120592, 22899, 104485, 38507, 144861, 104466, 111255,
    51357, 270155, 165206, 185847, 170432, 166728, 1996, 171225, 57787, 263438, 164997, 336449,
    3535, 137743, 166222, 166224, 121436, 65542, 263354, 12497, 25458, 105150, 102736, 110045,
    93111, 226446, 113858, 58412, 68624, 129658, 191747, 308658, 285490, 296520, 259101, 279067,
    116628, 233379, 360295, 174489, 317142, 157802, 26471, 182432, 96214, 158303, 184478, 218646,
    299050, 218719, 129812, 347140, 102070, 310403]
private theorem eq45 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 1, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [54802, 9086, 214798, 90902, 22287, 22710, 22999, 29880, 33558, 22627, 40784, 54818, 129, 40940,
    54875, 31327, 127113, 9363, 272457, 1073, 83108, 85521, 9625, 134617, 155517, 242990, 120120,
    485, 241981, 120021, 236075, 28779, 40807, 9157, 185, 232517, 250780, 10204, 54060, 10995,
    159088, 340156, 231470, 14295, 122121, 210185, 155109, 147598, 52578, 223716, 9665, 160491,
    170990, 23648, 89404, 155458, 38507, 10851, 55816, 53035, 23279, 64836, 23756, 287336, 238199,
    127742, 12297, 57787, 41672, 65542, 13141, 25459, 14282, 226859, 234920, 102736, 186219,
    237195, 2780, 14489, 250519, 303757, 98747, 130081, 28310, 68624, 111688, 123018, 23807,
    128576, 191747, 139291, 296520, 350064, 26471, 45718, 354456, 140941, 96214, 7890, 143738,
    234119, 184478, 289987, 319743, 218719, 234428, 347140, 251484]
private theorem eq46 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 3, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [54802, 214798, 22287, 22710, 22999, 104142, 22627, 222132, 31108, 54818, 129, 219464, 9363,
    127113, 230, 463, 28779, 9157, 83108, 242990, 35651, 241981, 1262, 10995, 120120, 50829, 485,
    83432, 33723, 185, 232517, 104201, 1343, 23041, 10204, 247064, 144861, 1189, 1738, 66467,
    263438, 14295, 159460, 210185, 52578, 223716, 134585, 28119, 1374, 1382, 160491, 25078, 77179,
    22899, 111564, 91047, 104485, 38507, 23381, 175469, 55816, 104466, 53027, 23279, 23756,
    165206, 185847, 258606, 38162, 1996, 171225, 57787, 42214, 137743, 31565, 132281, 215507,
    65542, 11912, 258570, 12497, 258652, 122016, 15180, 25459, 105150, 14282, 3571, 237195, 2780,
    257875, 93111, 105421, 113858, 222589, 28310, 152167, 148077, 68624, 23807, 24712, 4197,
    308658, 5087, 296520, 139510, 233379, 210344, 362865, 182336, 26471, 354456, 140941, 96214,
    143738, 317767, 46426, 96794, 299050, 319743, 218719, 347140, 239833]
private theorem eq47 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 1, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [40281, 29817, 9142, 22363, 126979, 164239, 158853, 164246, 22440, 164287, 131330, 100626, 9248,
    54913, 119937, 164310, 40940, 30042, 219464, 164329, 63227, 230, 82215, 246939, 9480, 144818,
    119922, 127082, 37653, 113818, 33851, 334, 51084, 31108, 183136, 226088, 127180, 76103,
    164367, 164377, 38358, 465, 50829, 23333, 203309, 183152, 164416, 164348, 620, 63889, 9590,
    111865, 131046, 9782, 274755, 164716, 23466, 117774, 100744, 1382, 104773, 163075, 154157,
    303368, 41253, 183198, 181379, 41346, 279048, 28178, 305892, 22841, 111564, 98599, 109634,
    164739, 164553, 181321, 119058, 23578, 38429, 41098, 134585, 51291, 76592, 136963, 23687,
    176357, 41278, 86849, 256872, 86313, 197403, 113824, 183834, 55419, 23313, 40408, 30186,
    164502, 309630, 55313, 86959, 164586, 53959, 262661, 129507, 1374, 120592, 56231, 55757,
    104575, 184877, 10694, 949, 38610, 181401, 55566, 230683, 103510, 104466, 10359, 85392,
    170254, 55963, 10840, 41384, 117862, 11117, 23905, 203587, 28119, 77179, 104957, 83330,
    170375, 250797, 164680, 120628, 104485, 109705, 10871, 63781, 164764, 134931, 144861, 146894,
    165257, 164921, 197905, 134669, 155555, 165161, 164794, 164815, 114199, 155610, 164828,
    173339, 11499, 225064, 164908, 266055, 155694, 189932, 89663, 173357, 165273, 119098, 237293,
    87171, 56246, 166031, 131889, 25125, 12983, 28875, 81175, 127719, 183261, 23772, 165306,
    191617, 100372, 143150, 188923, 165315, 166728, 2434, 165353, 155549, 171188, 166742, 263438,
    164997, 284854, 166175, 51813, 3546, 166182, 166192, 43188, 166224, 24475, 65000, 165482,
    121523, 215361, 166287, 57176, 166297, 112294, 89639, 311880, 164889, 66467, 160566, 171143,
    266342, 166076, 66533, 207127, 103844, 78151, 57787, 238056, 320081, 57832, 3535, 165414,
    137789, 80916, 43175, 165443, 87230, 42257, 129990, 49680, 165459, 52806, 39342, 50640,
    181522, 166771, 243193, 130049, 165542, 165562, 56669, 176521, 231485, 203691, 86344, 241327,
    132399, 98919, 138505, 238101, 13430, 176952, 165798, 25834, 165065, 225168, 278855, 165882,
    181815, 300241, 15041, 284609, 165094, 89874, 224908, 25022, 67507, 165135, 53531, 40564,
    67556, 165206, 39182, 166048, 56303, 3403, 166080, 133658, 173751, 51227, 120968, 185550,
    78217, 65542, 121232, 133683, 56649, 29102, 25408, 198190, 112526, 181455, 92892, 112553,
    15221, 185631, 132345, 189040, 159429, 57204, 25546, 112439, 122887, 248951, 189086, 77025,
    242349, 14355, 276489, 185649, 103611, 128294, 33994, 256319, 250498, 51503, 112663, 161690,
    4502, 106086, 106099, 189136, 119128, 214105, 226915, 3695, 226446, 186269, 37713, 105421,
    113858, 147972, 152146, 93851, 165625, 58980, 68004, 165638, 166383, 138942, 165670, 165750,
    112836, 166387, 293860, 166426, 253357, 195377, 122512, 122598, 39621, 34021, 36450, 24783,
    256955, 132159, 170907, 172840, 24855, 247633, 201598, 146059, 165861, 41982, 114895, 24901,
    118422, 231245, 211409, 166618, 165894, 68838, 115540, 206414, 221509, 165932, 276366, 115592,
    161330, 297554, 57597, 165941, 136658, 165104, 293223, 181897, 88589, 166682, 166111, 100334,
    144972, 318883, 283085, 159226, 105150, 189013, 240383, 296445, 144718, 39370, 92277, 128287,
    176853, 13348, 300133, 308848, 154308, 272922, 251690, 15393, 113880, 181775, 257899, 161754,
    66904, 201684, 3804, 202683, 13544, 48754, 145988, 284606, 166346, 159545, 25686, 4618,
    119235, 138632, 148077, 165690, 165702, 166886, 253229, 68078, 68709, 165738, 181793, 110253,
    4735, 24661, 173582, 156334]
private theorem eq48c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [301693, 123044, 249380, 128563, 166457, 114752, 166938, 53233, 48879, 314759, 283128, 4199,
    42817, 166473, 152225, 308888, 13854, 170919, 165855, 85976, 166517, 230744, 166570, 122774,
    137015, 166627, 137918, 106753, 159630, 177462, 4252, 39716, 166671, 156008, 42008, 58631,
    77089, 219906, 122065, 190146, 267468, 200354, 14261, 118218, 250519, 143346, 160645, 176906,
    58412, 271320, 101751, 106188, 166803, 128422, 166821, 50468, 57484, 159530, 128488, 58526,
    118091, 112768, 115329, 24692, 131869, 29234, 106522, 177061, 87650, 166947, 166505, 284558,
    357913, 34596, 159698, 326572, 197052, 311711, 15625, 258942, 207597, 115739, 69202, 328688,
    192572, 154526, 115872, 317497, 159914, 4995, 192599, 282558, 191404, 339833, 263562, 307620,
    177914, 295243, 202276, 107165, 322037, 323442, 216414, 192614, 296520, 189274, 52202, 166981,
    287444, 301701, 263109, 166997, 167081, 257278, 259101, 16146, 167107, 113167, 227346, 204222,
    167146, 116387, 346256, 16331, 300779, 5333, 167228, 159978, 291218, 263726, 221934, 160839,
    167251, 116500, 167296, 167312, 167343, 70241, 116628, 5645, 237659, 320754, 16708, 202187,
    294096, 167440, 263924, 167468, 94609, 111419, 227812, 167670, 227850, 167696, 167715, 332021,
    298070, 190538, 190556, 184429, 36657, 70598, 262423, 157277, 270459, 357010, 81746, 163815,
    224565, 5898, 244653, 178662, 113342, 301737, 79156, 103131, 356044, 160123, 186777, 344932,
    289318, 352879, 304194, 189405, 295499, 345657, 359799, 336540, 40580, 345669, 182269, 232390,
    143480, 189420, 182293, 244761, 254164, 129782, 340350, 299704, 298204, 59415, 341522, 178755,
    309912, 271546, 268134, 59460, 189464, 247961, 6256, 182336, 267116, 351029, 193336, 238892,
    258002, 131258, 360932, 182373, 268255, 45043, 45064, 264213, 187012, 322939, 284267, 289456,
    132747, 135472, 167843, 299858, 39804, 220786, 182386, 54271, 157736, 167904, 324978, 167946,
    149918, 318699, 315592, 157774, 45630, 135547, 149944, 334884, 7184, 278198, 359627, 183719,
    362235, 217520, 26500, 168056, 187125, 124161, 39837, 204717, 168126, 350453, 228530, 168169,
    168186, 168195, 272747, 168239, 18112, 245032, 228586, 168259, 228616, 287186, 172184, 187170,
    248022, 168309, 168336, 168357, 168380, 150254, 158106, 329805, 60109, 197336, 258091, 95909,
    168441, 292034, 124465, 344148, 302148, 168483, 343860, 46269, 316520, 124503, 60267, 306705,
    335289, 182525, 354116, 135648, 363646, 190917, 187457, 319576, 196336, 335773, 184072,
    158250, 334543, 96214, 271916, 346091, 7871, 230940, 18855, 269097, 284468, 362943, 357193,
    364013, 311830, 245631, 335779, 357068, 60991, 329583, 179596, 363438, 61098, 239313, 8067,
    179636, 310198, 323856, 311602, 168563, 324381, 345272, 200605, 168604, 133015, 168662,
    357206, 163953, 277314, 8413, 231889, 201982, 330049, 61506, 168720, 52336, 168752, 168774,
    168787, 312830, 168822, 274107, 26794, 19432, 312498, 168922, 19559, 239575, 350298, 286241,
    125597, 162296, 73389, 305652, 351527, 302481, 290075, 360814, 169052, 19815, 169098, 125689,
    125721, 19893, 320341, 249159, 333143, 47168, 289019, 169171, 169190, 169205, 234300, 61700,
    169247, 292561, 353332, 169263, 180105, 61850, 169296, 262865, 169354, 169365, 61909, 61930,
    269440, 218654, 343510, 129002, 187974, 187985, 333169, 129812, 113349, 341598, 296617,
    180323, 307020, 260290, 250644, 117252, 236510, 229451, 113381, 235393, 188140, 189849, 74267,
    324471, 321269, 344196, 358055, 342989, 311793, 182857, 102068, 230530, 180650, 229569,
    175069, 169392, 169455, 97799, 169462, 169477, 21083, 361124, 266606, 357144]
private theorem eq48c450 : m48c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1, 1,
  0) c48c450 = m48c450 := by decide +kernel
private noncomputable def c48c900 : List Nat :=
  [21167, 37074, 117406, 88184, 272184, 272589, 250193, 169542, 169561, 118771, 21320, 151579,
    169574, 269778, 255723, 299287, 206174, 276251, 199953, 191556, 169628, 169635, 188389,
    188408, 109173, 21871, 169756, 169772, 270270, 169813, 109286, 169834, 355879, 293074, 151819,
    278456, 133570, 169872, 357372, 321780, 169898, 169904, 169925, 346654, 322921]
private theorem eq48c900 : m48c450 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1,
  1, 0) c48c900 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1, 1, 0)
  ((c48c0 ++ c48c450) ++ c48c900) = m48 := (fastChain (fastChain eq48c0 eq48c450) eq48c900)
private noncomputable def c49c0 : List Nat :=
  [88381, 50686, 37278, 246882, 9133, 219405, 155144, 40833, 30956, 127059, 170065, 258493, 91399,
    129884, 75531, 158886, 201528, 242813, 119826, 127148, 102348, 119823, 75595, 158867, 48192,
    129930, 131568, 119900, 63298, 172, 111529, 55000, 131698, 127091, 119885, 230628, 129896,
    119976, 29925, 111067, 35528, 75930, 175634, 550, 172710, 170118, 164448, 342882, 112029,
    54911, 37224, 41067, 203560, 120578, 89423, 86941, 103822, 144385, 164405, 170185, 120544,
    11033, 243113, 183518, 119725, 260696, 185062, 153257, 173135, 51022, 120351, 64426, 134124,
    158902, 136169, 54632, 36121, 164607, 52562, 117814, 129477, 190021, 76011, 63817, 173139,
    134909, 120393, 10625, 103479, 127288, 170085, 136687, 131122, 64230, 173173, 64662, 202247,
    41038, 105076, 130274, 103468, 262535, 183869, 52785, 173084, 235496, 933, 170284, 120249,
    34458, 24263, 159328, 1464, 202557, 160538, 23903, 112080, 221479, 171059, 1343, 127561,
    104507, 23134, 134646, 155228, 243124, 164862, 191659, 176391, 92103, 121280, 197923, 231735,
    92799, 56506, 127839, 202498, 156616, 198097, 131719, 1124, 23233, 152020, 170352, 161073,
    2255, 215979, 128010, 127766, 99984, 131926, 303287, 28978, 173413, 121414, 54099, 173776,
    111612, 92857, 12045, 24643, 173231, 106799, 122825, 14049, 3146, 177478, 43777, 99041,
    115012, 188675, 173680, 170409, 159145, 185847, 82520, 170432, 51759, 207090, 56692, 215627,
    293937, 2378, 161609, 173734, 120666, 145390, 144482, 90093, 3428, 170714, 134632, 121481,
    54459, 272356, 29074, 88467, 258642, 37386, 105105, 330894, 66075, 93070, 152941, 155951,
    84183, 226566, 176613, 148285, 216183, 90254, 165718, 173545, 253271, 170789, 131205, 297662,
    177055, 122493, 265782, 171562, 177119, 173920, 30496, 283144, 12827, 166542, 13918, 243831,
    156467, 186081, 171686, 24147, 15009, 207320, 155985, 77070, 112995, 24185, 300268, 103634,
    115611, 25025, 25999, 160508, 1533, 1706, 161274, 173708, 35892, 272466, 41451, 25181, 147268,
    76955, 65867, 12349, 35746, 3491, 177225, 173478, 170750, 81312, 12481, 183632, 177232,
    105952, 156108, 25458, 58766, 144525, 176535, 25602, 110017, 237784, 112645, 189097, 234936,
    36289, 3673, 243799, 93775, 138547, 58799, 105429, 88535, 135257, 210655, 306006, 66957,
    138644, 147637, 200369, 3944, 105529, 106341, 173884, 78413, 129658, 166898, 171511, 226644,
    78560, 4165, 291037, 173900, 173909, 171577, 156389, 14955, 111361, 153015, 170876, 173944,
    171642, 256375, 173600, 185398, 24875, 122765, 173983, 175848, 133813, 29367, 77803, 84030,
    195551, 181881, 93439, 203838, 289310, 243940, 278867, 279134, 68946, 306248, 177674, 163699,
    356601, 178034, 174058, 148702, 110507, 16310, 171846, 148901, 174131, 174149, 148955, 308990,
    174179, 361519, 87858, 358167, 5583, 172941, 342349, 297987, 174218, 193004, 174224, 171935,
    116748, 356882, 276693, 193135, 167688, 315432, 197321, 149436, 339356, 174371, 178863,
    157408, 334003, 270563, 283251, 186998, 45102, 71432, 171968, 157660, 174415, 210676, 146211,
    316504, 167960, 133879, 167969, 299930, 208680, 161497, 167985, 157823, 346948, 228503,
    288021, 18074, 124178, 174531, 172169, 196320, 275506, 158065, 217742, 230230, 289768, 187226,
    310076, 217764, 301829, 331633, 250977, 233896, 245371, 293342, 343342, 189643, 330031,
    315722, 96330, 362569, 236060, 252064, 7980, 326847, 280746, 351794, 179689, 317780, 96794,
    277336, 351186, 323179, 19520, 350824, 73345, 321116, 50058, 133115, 179913, 281574, 293480,
    191011, 264748, 354596, 331106, 288476, 221165, 185037]
private theorem eq49c0 : m48 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, -4) (1, 1, 0)
  c49c0 = m49c0 := by decide +kernel
private noncomputable def c49c450 : List Nat :=
  [324280, 348914, 332791, 199242, 299050, 276045, 364024, 73837, 102488, 300309, 133238, 141970,
    248484, 307028, 203063, 194510, 119449, 182774, 62280, 182810, 231943, 347140, 189808, 188244,
    40109, 249058, 231629, 142224, 329683, 169591, 175205, 248589, 181142, 113634, 354914, 98129,
    175257, 62754, 181260, 131005, 129336, 175354, 173070]
private theorem eq49c450 : m49c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, -4) (1, 1,
  0) c49c450 = m49 := by decide +kernel
private theorem eq49 : m48 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, -4) (1, 1, 0)
  (c49c0 ++ c49c450) = m49 := (fastChain eq49c0 eq49c450)
private noncomputable def c50 : List Nat :=
  [22276, 90922, 91371, 29880, 50908, 54869, 104121, 31061, 37848, 33535, 232088, 63404, 30004,
    27944, 163376, 172732, 119843, 75661, 136885, 34765, 145403, 63329, 188599, 27569, 63347, 560,
    91640, 136176, 85326, 23206, 170147, 129451, 127975, 40818, 75543, 100664, 52720, 37207,
    101407, 27873, 129502, 103383, 33832, 146708, 214989, 63603, 252573, 89294, 29977, 76668,
    89389, 10541, 206331, 23195, 75996, 127217, 103441, 112240, 76223, 91046, 86871, 23875, 1068,
    1087, 64111, 41672, 104140, 56143, 49582, 175468, 10465, 89699, 181373, 76479, 64082, 120451,
    175567, 23530, 175414, 270155, 102517, 9665, 51684, 53990, 55909, 27865, 23678, 171015,
    223597, 1275, 134617, 91070, 41306, 91879, 64600, 154070, 171043, 112143, 64919, 242013,
    236834, 128021, 196798, 51431, 155911, 296733, 175722, 134289, 136292, 177077, 256935, 175676,
    106725, 102568, 82714, 106836, 28356, 127536, 127402, 48397, 34856, 28402, 52979, 165174,
    160949, 112327, 156064, 185459, 171082, 78041, 137421, 3352, 171088, 295085, 159208, 128046,
    236631, 12315, 147252, 90068, 290836, 336449, 65995, 188979, 11771, 131962, 121452, 51480,
    128150, 195337, 196975, 29109, 197462, 211812, 242315, 162763, 111649, 105942, 58728, 15181,
    67636, 192147, 192294, 198231, 138142, 43439, 101284, 32378, 3737, 93174, 175728, 87086,
    91098, 216027, 29144, 226470, 175781, 175807, 171439, 156313, 171456, 171472, 253302, 66236,
    278619, 106468, 67117, 176661, 85708, 36471, 13861, 175455, 134674, 14979, 14996, 4257,
    202743, 82474, 14132, 192837, 175923, 171895, 175945, 244468, 216829, 94648, 119537, 175964,
    175491, 175976, 322212, 198798, 175987, 346898, 130608, 140418, 316926, 190787, 150049,
    356286, 176022, 176053, 168410, 33000, 338832, 228830, 124903, 158607, 176079, 274130, 175535,
    158677, 168992, 169022, 35208, 362856, 213244, 348113, 230451, 188003, 62191, 315942, 229390,
    180374, 310403, 172997, 316327, 278429, 240098, 338581, 335164, 85222, 318208, 129264, 358972]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [221764, 54768, 75388, 22276, 100623, 48237, 54869, 246907, 63404, 111882, 225683, 119843,
    222132, 31061, 54825, 169980, 75823, 136176, 104183, 100664, 163376, 34765, 23206, 102517,
    188599, 99596, 23007, 98434, 185120, 76668, 89389, 266, 109525, 170207, 75543, 63603, 27742,
    89699, 91879, 172816, 170213, 296680, 31290, 127540, 127348, 103441, 56192, 243060, 1254,
    1275, 206331, 56143, 170991, 27865, 23678, 175468, 1501, 64600, 2185, 34365, 209154, 165373,
    39232, 77398, 36045, 93174, 177089, 256935, 25860, 51684, 48397, 51106, 28402, 219709, 49658,
    49582, 171015, 91046, 23875, 10479, 1171, 1087, 55680, 114162, 28744, 38938, 1289, 154070,
    171043, 112143, 102826, 64919, 78041, 137421, 236834, 171116, 159208, 12315, 102890, 247362,
    166757, 197982, 226194, 29109, 121592, 191355, 242315, 111649, 105942, 105120, 13252, 105242,
    156158, 258782, 101734, 58303, 43439, 112464, 58373, 14662, 171551, 297726, 13893, 175455,
    93329, 106629, 291143, 94358, 115845, 16637, 175945, 119537, 360295, 187072, 316926, 150049,
    338809, 33000, 264331, 124857, 349625, 353362, 172435, 218658, 103305, 62191, 172997, 316327,
    278429, 240098]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [32, 221764, 104121, 91371, 222132, 266, 63329, 111882, 35298, 319, 54869, 119967, 75543, 85326,
    22658, 104142, 232517, 37848, 31061, 170028, 120065, 103383, 23206, 75734, 241981, 50803,
    75823, 143033, 64082, 64111, 164485, 109649, 38375, 27873, 1095, 91070, 75996, 146708, 485,
    1068, 1087, 127461, 120451, 2006, 296680, 127540, 127348, 129451, 109716, 28744, 10217, 38938,
    279023, 65995, 166262, 105942, 101284, 152167, 138281, 28356, 1401, 51684, 34856, 27865,
    76349, 52979, 23285, 1314, 83432, 159350, 270155, 170422, 137655, 112327, 117952, 171082,
    242013, 303630, 12315, 3408, 1996, 2545, 82615, 90068, 51431, 132255, 51782, 236877, 155911,
    127498, 51480, 42389, 263354, 136955, 39017, 232806, 14313, 163516, 147876, 251083, 138142,
    32378, 14639, 3737, 2845, 93174, 29144, 211858, 68624, 2949, 159263, 4697, 131469, 156578,
    118375, 258576, 160748, 291143, 355652, 340326, 279067, 143588, 346898, 130608, 123902,
    171994, 299840, 338783, 160208, 357415, 317142, 146229, 326789, 338809, 185013, 124857,
    124903, 269031, 8096, 336306, 125278, 158607, 125523, 176079, 126116, 195956, 246236, 180374,
    266723]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -1, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [32, 221764, 22276, 80, 246907, 91371, 222132, 104121, 126993, 22419, 266, 111882, 75543,
    232517, 119967, 170028, 75823, 104142, 120065, 54825, 85326, 103383, 188599, 170147, 241981,
    100623, 52728, 109525, 63378, 102517, 100664, 231393, 34765, 23007, 296680, 99596, 63603,
    146708, 1095, 64111, 10709, 241153, 38375, 27742, 2006, 129451, 51311, 101393, 27865, 49582,
    171015, 91047, 86871, 1068, 1171, 28744, 38938, 120451, 279023, 134105, 40494, 2185, 170422,
    34365, 37348, 24060, 28564, 29109, 138416, 58035, 43439, 104149, 127348, 56192, 56143, 1567,
    109716, 175469, 114162, 55832, 1254, 1610, 1289, 1318, 83432, 165174, 1736, 112327, 171043,
    171082, 171088, 236631, 1996, 165373, 90068, 51431, 166757, 51480, 136955, 121592, 242315,
    111649, 15181, 39017, 156158, 101734, 58303, 3737, 58373, 3875, 177593, 152167, 2949, 156312,
    4697, 171472, 129672, 112858, 105545, 136292, 67117, 258576, 160748, 115845, 355652, 113173,
    192837, 340326, 116471, 116559, 5584, 360295, 59684, 346898, 171994, 299840, 338783, 357415,
    172054, 276999, 338809, 314171, 124903, 18931, 8096, 26862, 246238]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -3, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54c0 : List Nat :=
  [221764, 27438, 22276, 50686, 246882, 9133, 246907, 222132, 54825, 127059, 170065, 91399, 75531,
    22419, 104121, 119900, 48237, 145403, 100623, 102348, 201528, 129884, 100664, 127148, 75823,
    266, 169980, 242813, 184, 30956, 75595, 109525, 245, 299, 111882, 63404, 23007, 229953, 98462,
    55000, 225683, 63298, 34765, 119976, 102517, 127288, 104149, 38375, 170028, 111067, 170147,
    164448, 188599, 99596, 30021, 223597, 50984, 41067, 185062, 63603, 296680, 104225, 170085,
    164405, 136169, 109609, 170185, 27742, 119725, 76011, 485, 153257, 185173, 241153, 54632,
    27865, 23134, 163412, 34456, 49658, 100826, 183861, 64111, 243113, 170207, 1343, 127561,
    56192, 55911, 23371, 86871, 230882, 1464, 52562, 64230, 207016, 933, 151967, 111930, 120249,
    24263, 234872, 1648, 101393, 49582, 202557, 38938, 164621, 10709, 173173, 41306, 55484,
    170213, 119526, 52720, 160586, 56143, 159328, 219709, 1171, 1254, 28744, 1610, 160508, 170352,
    112080, 250444, 10625, 170409, 28208, 56527, 127540, 127348, 51311, 103919, 130274, 35612,
    114162, 23477, 23929, 215134, 2185, 112143, 207090, 56692, 3352, 293937, 209154, 170634,
    92101, 131809, 165373, 166757, 56506, 170723, 202584, 105105, 145924, 105242, 110017, 173231,
    283144, 136217, 91047, 32189, 152020, 103468, 28438, 1289, 40494, 170422, 34365, 154228,
    170432, 171043, 191659, 200872, 170546, 102826, 171082, 236834, 39194, 171116, 28909, 28916,
    41451, 11586, 159208, 236631, 185509, 343855, 144893, 25181, 2531, 92149, 102890, 90093,
    247362, 230025, 51782, 77398, 170714, 197982, 226194, 24060, 29109, 258652, 13150, 111649,
    105942, 284218, 58035, 156158, 237784, 43439, 235118, 36045, 171337, 67849, 226470, 261519,
    105509, 156312, 171456, 165718, 170789, 136292, 297662, 67117, 122493, 171562, 32498, 348538,
    226668, 13893, 41941, 114860, 323399, 93329, 106629, 156467, 25860, 186081, 171686, 24885,
    170991, 1567, 112240, 127402, 1124, 1152, 30194, 117874, 83432, 173708, 35892, 1736, 161073,
    155228, 171088, 1853, 172850, 128010, 57707, 120752, 147268, 197923, 3495, 134632, 170748,
    81358, 242315, 135108, 156108, 105120, 58766, 253007, 66075, 198193, 189105, 92322, 84183,
    188821, 36342, 101734, 92373, 105331, 114543, 106118, 14567, 52603, 176615, 112464, 93775,
    66135, 88535, 114544, 58373, 324457, 54145, 2908, 28305, 3875, 220201, 112763, 152167, 138644,
    257918, 54172, 2949, 105529, 37458, 171439, 4697, 68749, 68770, 171472, 129672, 118304,
    112858, 42710, 249319, 131207, 106489, 171509, 171551, 297726, 177089, 188739, 171577, 305915,
    111361, 105669, 166482, 171642, 256375, 185398, 13924, 42950, 320270, 189182, 105741, 175848,
    106916, 279134, 197030, 291143, 115845, 356601, 116121, 355652, 171785, 113173, 171833,
    171846, 253807, 116471, 148955, 116559, 361519, 227509, 216747, 297987, 174210, 16637, 171907,
    348995, 175945, 174224, 278121, 287613, 244468, 171935, 116748, 322183, 52279, 253997, 342904,
    186609, 17186, 81799, 363011, 59225, 70883, 271483, 144426, 355090, 145624, 6131, 300943,
    360295, 273531, 186998, 361323, 228348, 171994, 321691, 160210, 357415, 316504, 300323,
    167960, 172073, 172102, 354019, 172135, 18035, 172169, 45886, 338809, 304441, 33002, 343342,
    314171, 179317, 187546, 337246, 362569, 60875, 277244, 61187, 158445, 96794, 252146, 176084,
    133115, 179913, 293480, 172435, 277500, 274231, 218658, 73837, 62280, 182810, 260332, 230471,
    234453, 270885, 246413, 108505, 21112, 255455, 118784, 172556, 264876, 357779, 223500, 151496,
    199944]
private theorem eq54c0 : m48 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -3, -4) (1, 1, 0)
  c54c0 = m54c0 := by decide +kernel
private noncomputable def c54c450 : List Nat := [172592,75012,172666,354914]
private theorem eq54c450 : m54c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -3, -4) (1, 1,
  0) c54c450 = m54 := by decide +kernel
private theorem eq54 : m48 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -3, -4) (1, 1, 0)
  (c54c0 ++ c54c450) = m54 := (fastChain eq54c0 eq54c450)
private noncomputable def c55 : List Nat :=
  [54768, 75388, 9117, 155144, 100933, 172710, 136176, 111529, 230628, 163376, 100833, 185114,
    120544, 76668, 91879, 158902, 131719, 160538, 31575, 35572, 89423, 177653, 131708, 98432,
    23678, 175469, 51022, 219597, 63979, 1275, 1501, 23903, 185120, 22977, 188869, 100303, 39232,
    231735, 251775, 226753, 25488, 93070, 202618, 51619, 13918, 184590, 136201, 104396, 105076,
    51106, 120578, 28402, 131122, 2153, 120351, 102406, 206331, 226233, 92579, 185459, 206221,
    161735, 78041, 137421, 2378, 183056, 76955, 65867, 12349, 243451, 121414, 57903, 121258,
    177232, 81372, 102457, 258738, 203876, 25602, 153187, 3633, 14662, 14955, 50010, 175451,
    166542, 172941, 342349, 193048, 319018, 59334, 184020, 274584, 190770, 150034, 316926, 95779,
    233896, 273962, 321116, 199242, 223184, 62191, 194510, 119449, 324069, 172997, 286753, 240098]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [54768, 75388, 9117, 40262, 50796, 91503, 50719, 100933, 126993, 172710, 82093, 63274, 136176,
    151941, 170046, 104203, 100833, 185114, 120544, 247038, 76668, 197618, 91879, 31575, 131708,
    111529, 91714, 177653, 98432, 50932, 23678, 219597, 63979, 35572, 22977, 188869, 103533,
    231735, 251775, 275843, 25488, 202618, 191771, 40946, 184576, 104396, 88866, 91663, 23858,
    2153, 265269, 226233, 92579, 206221, 161735, 1801, 242006, 183056, 2026, 82438, 137537,
    133741, 81312, 12018, 325559, 24079, 226755, 81372, 102457, 258738, 203876, 99766, 58351,
    14662, 123212, 166538, 138775, 291044, 193048, 59334, 274584, 273962, 358219, 187635, 117077,
    195956, 324069, 286753]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [40262, 219405, 80, 50796, 126993, 232517, 221, 40921, 231393, 134129, 203560, 252628, 172710,
    23204, 63378, 111529, 241981, 104203, 173135, 119967, 127192, 120544, 86941, 91879, 38545,
    131698, 158902, 146708, 197618, 41038, 89423, 175469, 51022, 1095, 176316, 134105, 2006,
    177653, 136687, 131122, 221479, 252580, 164607, 34500, 103533, 2026, 137537, 121485, 39017,
    25602, 106355, 13918, 50803, 104142, 105076, 38488, 120588, 55832, 2153, 76253, 104507,
    265269, 173139, 120351, 11033, 112327, 206221, 109929, 161735, 25146, 196211, 209250, 38948,
    12349, 39268, 133741, 51480, 24079, 121258, 330894, 138416, 25488, 203876, 37404, 92350,
    58303, 3737, 66957, 177593, 4031, 173920, 166542, 173983, 70023, 192837, 315303, 174179, 5583,
    5584, 330484, 336547, 274584, 6096, 220771, 172018, 146211, 298314, 233896, 326847, 299969,
    8330, 317780, 228948, 360795, 46865, 50058, 47144, 362101, 199242, 195956, 194510, 246238]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -5, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [54768, 75388, 9117, 52527, 40262, 50796, 75453, 80, 50719, 100933, 252628, 9275, 63182, 126993,
    40921, 63378, 104203, 85326, 197618, 131708, 158902, 100833, 10190, 177653, 136687, 131122,
    219597, 52979, 35572, 221479, 252580, 176316, 91714, 34500, 103533, 2006, 42144, 226755,
    275843, 25488, 156174, 191771, 50803, 40946, 98432, 224306, 136201, 38488, 120578, 76253,
    265269, 120351, 226233, 92579, 206221, 161735, 1801, 136647, 242006, 196211, 183056, 209250,
    314745, 2026, 137537, 24079, 81372, 138416, 289235, 185966, 66775, 13782, 152258, 14969,
    173983, 300151, 291044, 330484, 336547, 274584, 239117, 61993, 117077, 195956, 182837, 286753]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -7, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [32, 221764, 88381, 219405, 54802, 37278, 9133, 214798, 80, 85326, 266, 131698, 222132, 297,
    158886, 35298, 319, 40833, 22658, 242813, 119978, 111882, 23204, 63378, 119823, 75823, 63298,
    48192, 75545, 104142, 119826, 55000, 127059, 172, 23007, 91371, 103383, 232517, 64082, 119885,
    158867, 127091, 164607, 86941, 64111, 173139, 252628, 155478, 83432, 120451, 10332, 164566,
    50803, 127288, 38375, 120065, 52785, 120393, 89246, 757, 35528, 54911, 143033, 37224, 146708,
    203560, 170028, 155202, 485, 144385, 241981, 158902, 9813, 256238, 27969, 120249, 28381,
    27865, 175469, 1171, 1468, 1264, 127461, 221479, 38938, 41038, 1401, 1068, 1610, 76253,
    252580, 105076, 129451, 159328, 38488, 109716, 38732, 131122, 55832, 28744, 30194, 89423,
    1318, 137655, 37348, 117952, 2006, 25295, 148285, 3737, 2845, 1343, 127540, 127348, 25078,
    136687, 1567, 127396, 23233, 120323, 120588, 91047, 51022, 173188, 235672, 89580, 262535,
    181481, 170422, 173708, 92059, 275337, 1738, 119108, 51759, 171082, 56692, 242013, 243269,
    303630, 221966, 92101, 12297, 2026, 76955, 12349, 51431, 28978, 318231, 40399, 51480, 11312,
    24060, 136955, 12511, 12045, 37386, 39017, 138068, 25602, 84183, 210689, 14412, 210185,
    251083, 36289, 105331, 176613, 66878, 192358, 14639, 105429, 152167, 253071, 3944, 131205,
    118375, 122493, 76225, 76349, 63931, 23903, 188675, 104507, 1289, 23285, 164779, 24305,
    165174, 2185, 3270, 161274, 185847, 35883, 35892, 161292, 1801, 207090, 248935, 215979, 2378,
    128010, 159208, 121280, 3408, 99984, 1996, 2545, 251725, 120677, 65867, 82615, 35746, 2051,
    2671, 132255, 57845, 92799, 11784, 29074, 127825, 42389, 263354, 32260, 105105, 136266,
    253172, 252360, 232806, 37404, 15321, 2780, 257875, 58269, 3633, 147965, 105379, 14669,
    135257, 266951, 177525, 3875, 177593, 2949, 106341, 173884, 78413, 191971, 216193, 156578,
    219874, 3008, 78560, 13737, 258576, 160748, 106918, 160769, 177674, 177724, 177786, 308658,
    186443, 311991, 285483, 5061, 5087, 43982, 189236, 82760, 355652, 148702, 178188, 279067,
    192858, 227425, 174179, 87858, 5583, 233379, 362865, 6170, 360295, 178863, 346898, 157446,
    45120, 45161, 299840, 128832, 338783, 357415, 259620, 259648, 346948, 338809, 293342, 182530,
    185013, 233950, 315722, 124903, 269031, 254786, 179529, 18931, 351794, 8096, 277218, 336306,
    8330, 96794, 228948, 351186, 73128, 8701, 176079, 73345, 199242, 299050, 126116, 195956,
    341385, 300184, 248484, 194510, 246238, 182810, 347140, 180374, 288494, 188244, 266723]
private theorem eq59 : m48 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [246882, 22394, 27590, 155144, 91395, 75531, 31061, 33830, 33584, 102348, 201528, 127148, 30956,
    131568, 111067, 170067, 80539, 126993, 222125, 129884, 83150, 35283, 91070, 9804, 183869,
    243113, 222184, 75553, 104201, 321726, 54632, 160538, 152020, 10073, 10604, 155228, 65995,
    38991, 192168, 136169, 51684, 53990, 130274, 127695, 27873, 22899, 38507, 52979, 120544,
    159350, 51357, 159046, 161073, 170432, 164862, 170546, 120751, 327377, 170621, 252990, 235989,
    82402, 131926, 197923, 303287, 171225, 282991, 336449, 166264, 111612, 25458, 66075, 37641,
    32378, 287327, 93174, 29144, 138644, 159263, 129658, 226644, 355894, 308990, 358167, 178926,
    45102, 123902, 7086, 232098, 160208, 146229, 124614, 124857, 294350, 96330, 7980, 280746,
    179689, 141970, 316303, 307028, 62280, 231943, 301439]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -1, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [246882, 50686, 27438, 22276, 91399, 30956, 22452, 22419, 9317, 102348, 111067, 126993, 104121,
    54825, 131568, 170067, 201528, 129884, 185, 127148, 346196, 34765, 243113, 100623, 104149,
    296680, 9804, 260696, 112080, 241153, 164405, 230025, 54632, 51311, 49582, 35651, 102890,
    78173, 133741, 138416, 189119, 100664, 136169, 130274, 114162, 152020, 117874, 120544, 155228,
    170432, 156064, 197923, 90068, 163480, 42214, 170750, 111612, 243863, 263264, 185966, 145924,
    66075, 37684, 192168, 4489, 93775, 66957, 138644, 156312, 129659, 129672, 159267, 118367,
    226644, 243940, 355894, 308990, 327928, 178926, 160208, 298312, 96330, 7980, 317767, 361165,
    113402, 142224, 20941]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -3, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [22394, 27590, 27438, 161550, 33830, 351, 9275, 30997, 33584, 101, 22419, 127148, 63243, 34765,
    83150, 242990, 35651, 126993, 185, 463, 28779, 9804, 53027, 219563, 158976, 252596, 104201,
    10604, 3299, 75553, 83108, 120120, 98583, 10204, 23381, 247064, 55816, 120544, 159350, 120827,
    65995, 138416, 2739, 192168, 2757, 118367, 53990, 1571, 321726, 130302, 28051, 80781, 127695,
    27873, 23679, 22899, 23041, 38507, 120616, 52979, 114162, 1262, 1500, 1189, 51357, 159046,
    271165, 170546, 117920, 258606, 23646, 252990, 147461, 235989, 120664, 38162, 131926, 165373,
    303287, 42214, 258570, 166264, 185966, 13265, 36268, 3571, 186011, 43304, 237195, 105353,
    333737, 32378, 287327, 135278, 138644, 122383, 13593, 159263, 216075, 156312, 129659, 130557,
    340738, 139510, 210290, 184754, 162009, 5509, 308990, 210344, 123902, 161463, 232098, 146229,
    294350, 96330, 7980, 317767, 8055, 316303, 325796, 239833, 362768]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -1, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [22394, 40262, 27590, 50686, 27438, 161550, 351, 102348, 63182, 9275, 22452, 101, 22419, 201528,
    170067, 109559, 34765, 63243, 346196, 112080, 185, 104149, 146669, 152020, 809, 9804, 240168,
    252596, 463, 104201, 10339, 35651, 100623, 126993, 75553, 83108, 260696, 247064, 237117,
    219563, 56744, 133741, 138416, 2739, 189119, 37684, 192168, 159267, 147400, 118367, 164405,
    54632, 34458, 1638, 55700, 1571, 22899, 114162, 1262, 117874, 1189, 159046, 155228, 252990,
    165373, 28928, 203673, 287103, 29055, 119597, 243863, 185966, 145924, 66075, 3571, 43304,
    4442, 4479, 4489, 114541, 300643, 297733, 135278, 138644, 114620, 216075, 129659, 129672,
    4115, 67068, 226644, 4895, 340738, 44022, 198482, 355894, 162009, 5509, 308990, 327928,
    123902, 161463, 298312, 146229, 326131, 7980, 361165, 326238, 316303]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -3, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [32, 221764, 27438, 22276, 40262, 219405, 50684, 54802, 9133, 214798, 80, 222132, 102348, 54825,
    22452, 126993, 170067, 145403, 63182, 100664, 266, 9275, 172, 201528, 23204, 131698, 297,
    63378, 22419, 85326, 232517, 23007, 83153, 111882, 245, 75823, 55000, 103383, 104142, 63298,
    119976, 185, 170028, 100623, 54911, 346196, 170147, 104149, 252596, 164405, 241981, 120065,
    63603, 31191, 144385, 109609, 104203, 252628, 34765, 146708, 32192, 91793, 243113, 52728,
    296680, 64111, 111930, 35651, 127288, 1068, 1171, 221479, 83432, 38375, 158902, 41038, 136687,
    38488, 175469, 160508, 265269, 10709, 151967, 89246, 54632, 1014, 34456, 1567, 51311, 120588,
    38938, 50803, 1648, 25078, 28381, 1420, 91047, 63931, 1254, 1610, 112080, 28438, 76625, 40494,
    183031, 313006, 33909, 42085, 56692, 131809, 2006, 105942, 39017, 145924, 37684, 14567,
    148285, 138547, 147400, 3008, 1343, 127540, 127348, 159328, 103919, 49582, 111579, 131122,
    114162, 55832, 103468, 252580, 23134, 1289, 2185, 170422, 184156, 119108, 171082, 248935,
    92101, 121280, 2026, 197923, 165373, 38948, 82615, 163480, 39268, 25295, 65463, 12511, 105105,
    138416, 136266, 13167, 66075, 25602, 37404, 189105, 4442, 92350, 105331, 3737, 135257, 177593,
    114620, 196839, 171456, 129659, 4031, 170789, 219874, 166923, 127893, 249438, 1571, 127396,
    136217, 28744, 237117, 23903, 170352, 117874, 76253, 181481, 3268, 155228, 112363, 200872,
    170546, 109929, 207090, 136647, 28909, 164208, 159208, 57707, 120752, 196623, 1958, 103533,
    120677, 92149, 102890, 76955, 65867, 3491, 53104, 203673, 134632, 287103, 133741, 202584,
    24060, 293967, 243863, 284218, 185966, 200940, 58190, 210689, 14412, 247556, 188821, 3633,
    14505, 4489, 92373, 93775, 266951, 54145, 3883, 152167, 138644, 152209, 54168, 3973, 156312,
    78413, 191971, 171472, 129672, 293973, 156578, 90302, 67068, 160748, 106916, 279134, 139143,
    177724, 115845, 274524, 308658, 311991, 285483, 44022, 237644, 355652, 300714, 44154, 69895,
    355894, 315303, 227425, 308990, 233370, 5583, 81799, 79182, 59225, 95015, 359511, 264118,
    336547, 355090, 339397, 6096, 157401, 213914, 327928, 361323, 299840, 357415, 7178, 298312,
    330658, 212667, 338809, 314171, 179317, 326131, 335315, 356791, 308119, 283764, 8330, 361165,
    96792, 228948, 360795, 46865, 290034, 117077, 195956, 248484, 246238, 182810, 359755, 108136]
private theorem eq64 : m48 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -3, -4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [88381, 246882, 127059, 91371, 91399, 30956, 221, 102517, 158886, 242813, 129884, 104225,
    203560, 127148, 98462, 146669, 99596, 109525, 37224, 76011, 1401, 164607, 86941, 173139,
    119826, 119725, 170991, 51022, 173188, 207016, 41306, 307386, 230025, 13150, 84183, 176615,
    118367, 39609, 136169, 101393, 109716, 100826, 23383, 1464, 32189, 120393, 170634, 35746,
    78169, 51480, 28564, 92322, 210185, 243787, 43439, 112464, 2845, 220201, 66957, 37458, 136292,
    131205, 197030, 113173, 148955, 280158, 228338, 233896, 337246, 362569, 179529, 18931, 321090,
    351977]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -5, -8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 20 30 m65 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [9117, 246882, 246907, 235655, 91399, 75453, 30956, 242813, 219421, 75840, 129884, 104225,
    50719, 98462, 99596, 102517, 109525, 119725, 76011, 160586, 230882, 222199, 40946, 101393,
    109743, 41306, 13150, 106355, 136169, 184576, 83300, 10011, 260711, 51684, 112240, 219709,
    23383, 1468, 207016, 226233, 206221, 242006, 307386, 236631, 153309, 314745, 230025, 111649,
    289235, 92322, 84183, 66775, 43439, 112464, 260903, 37458, 136292, 67131, 343051, 197030,
    113173, 70023, 148955, 17186, 363011, 209739, 172018, 160210, 300323, 294345, 337246, 60875,
    26729, 351977, 61993]
private theorem eq66 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -7, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [88381, 91371, 235655, 9317, 91395, 158886, 221, 109559, 319, 203560, 1401, 75912, 146669, 101,
    109527, 63243, 27969, 809, 86941, 173139, 23164, 222199, 22658, 37224, 463, 55700, 1264,
    164607, 164566, 119826, 260711, 173188, 35700, 222184, 12274, 314745, 166157, 28564, 84183,
    9296, 1638, 23233, 100826, 38507, 23383, 51022, 127461, 1189, 219563, 120393, 130404, 128010,
    170634, 78173, 318231, 51480, 192168, 114541, 2845, 135278, 118367, 192479, 340738, 198482,
    6170, 178863, 161463, 209739, 320422, 362569, 179529, 7980, 7996, 18931, 351977]
private theorem eq67 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -5, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [88381, 75412, 91371, 50719, 91399, 221, 38324, 75453, 185062, 129916, 219421, 235655, 40946,
    104227, 75840, 98462, 343, 203560, 99596, 28773, 101, 319, 134818, 9317, 109527, 160586, 1401,
    230882, 1264, 222199, 119826, 260711, 1468, 173188, 83555, 35700, 206221, 307386, 314745,
    166157, 13150, 84183, 66775, 118367, 10011, 100826, 23383, 32189, 127461, 207016, 219563,
    41306, 242006, 128011, 170634, 230025, 302589, 78169, 51480, 210171, 15353, 101734, 250835,
    14515, 43439, 112464, 2845, 260903, 135278, 220201, 106355, 343051, 113173, 70023, 209739,
    172018, 124719, 135671, 320422, 294345, 337246, 179529, 7996, 18931, 332720, 351977, 61993]
private theorem eq68 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -7, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R08.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,3,-4) (1,1,0) R08.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,1,-4) (1,1,0) R08.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,7,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,5,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,7,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,5,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,3,-4) (1,1,0) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,3,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,1,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,3,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,1,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,1,-4) (1,1,0) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-1,-4) (1,1,0) R08.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-3,-4) (1,1,0) R08.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done18 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-1,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-3,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-1,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-3,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-1,-4) (1,1,0) R08.union m14 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-5,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-7,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-5,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-7,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-3,-4) (1,1,0) R08.union m14 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,7,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,5,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,7,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,5,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,3,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,3,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,1,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,3,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,1,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,1,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,7,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,5,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,7,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,5,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,3,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,3,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,1,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,3,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,1,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done43 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,1,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-1,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-3,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-1,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-3,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-1,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-5,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-7,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-5,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-7,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-3,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-1,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-3,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-1,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-3,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-1,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-5,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq65
    sp65
private theorem done66 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-7,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-5,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-7,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done64 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-3,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 19 29 dirs19 dirs29 (4,0,4) (0,0,-1) (1,1,0) R08.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 19 29 dirs19 dirs29 (4,0,4) (0,0,-1) (1,1,0) R08.union 0 :=
  done0

end Sun273568.Quad.Geo6.R08.NegZ

/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R00Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R00.PosZ
/-- Packed bitset 0 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask0 : Nat := sunMask% [
  "93f7ff46e7ff228fff2f9fff8283ff1393ff0ad3ffcaabff23b3fffa83ff3f83ff1393ffffffff8383g14/",
  "56f7ff47c7fff5f7ff57f7ff11ffff00ffff00f3ff9ffbff2ff2ff5ff2ff00f2ff98f2ff51ffff11f3ff10",
  "f3ff81fffff0f6ff33ffff54f6ff44feff13g10/10efff14fffff0efff13fbff3aeaff50eaff10faff9fea",
  "ff98faff55fffff4ffffb0feff1feeff9ffbff54feff5ffeff13ffff4fcfff028fff8a9fff9393ff9b9bff",
  "0af2ffcafaff0692ff7a92ff1a82ffffffff0283ffffffff82a6ff13b3ff76f6ff46d6ff1df7ffffffff08",
  "cfffffffff0887ff5fd7ff08c7ff4987ff0897ff18a7ff99ffff3bb7ff4cc7ff88c7ff08f7ffdbbfffdfff",
  "ff4ccfff55g10/8f8fff049fffffffff1793ff0fc2ff44c6ff0592ff3ea2ff1c82ff9d9bff0f83ff84c2ff",
  "0487ff17f3ff76f6ffcccefff3f7ff56e6ff42cfff4affff46c2ff73d3ff4ad2ffffffff4fd6ff5fc2ff5f",
  "c2ffffffff42e3ffe3c2ff42c6fff7f3ff5efeff46c6ff33f7ff66c6ffff8fff2abfff0892ff1393ffaaea",
  "ff5f82ff0892ff1883ff1082ff5193ff0083ffffffff888efff3b3fff5f7ff44c6ff57f7ffceceff46cfff",
  "4edfffc6c6ff57d7ffffffff46f6ff47d6ff5ec6ff76c7ff57d7ffffffffe6e6ff46c7ffffffff56f6ff46",
  "cfff11f7ff57ffff519ffff19fffffffff9b9bff5dd7ff73b3ff71d3ff1993ff99bbffffffff55f7ff9f93",
  "ff11f7ff13b3ff55f7ffffffff9fffffceceff889fffaabffff88affbbbbff89caffc88bffeefeff9c8aff",
  "ff8affbbbbff999bff999bffffffff9bbbffffffffcdceffdff7fff7c6ff848fff809ffff082ff9393ff88",
  "c2ffffffff8092ff9882ffd4cffff5d7ff8083ffc082ffffffff93b3ffd5fffff4c6g14/999fffb99fffdd",
  "dfff9b9bffb9dbffdf9bff9f9bff999bffbbbbff999bffdd9bff99bbff999fffdfffffddffffddffff31f7",
  "ff56c6ff008fff009fff0282ff1393ff08caff4093fff6f6fff982ff128fff33f3ff999bffc4c6ff0496ff",
  "17b3ff54f6ff44c6ff11f7ff46c6ff00ffffefffff00c6ff13d7ffc8cefff08fffa89eff1886ff5086fff5",
  "97ffffffffc086ff9197fff3b7ff54f6ffceceff53f7ff46c6ff008fff00dfffa2a2ff1393ff08c2ff62a2",
  "ff0092ff1882ff10f2ff1193ff008bffffffff0f87ff9ffbffffffff44c6ffdfffff57d7ff62afff489fff",
  "6082ffffffff48d2ff4082ffe89fffffffff508fff5197ffc88bffc082ff4086ff73b3ff55f7fffffffff1",
  "f7ff46c6ff008fff009fffffffff1797ff08c6ffc086ff3197ff3aa6ff3f86ff5397ff0087ffa2a6ff0086",
  "ff9bbfffdcffff45d6ff11ffffc6e6fff88fff069fff3197ffbb9fff08c2ff44c6fff092fff882ff119fff",
  "1993ff00c3ffc082ff0086ff13b3ff54f6ff45c6ff13f7ff77d7ffffffff1fdg11/bbff1bfbff73bbff139",
  "3ff3bb3ff1393ff33b3ffffffffd7d7fff7f7ff13f3ff57ffff77d7ff"]

/-- Packed bitset 1 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask1 : Nat := sunMask% [
  "ffffff7ff7ffffdfff7fdfffffffff77ffff7fdfffffffff77f7g27/7f7g20/77f7g27/8g13/afffffafff",
  "ffafffffafffffffff9fbfffffbfffdg11/bg11/cg23/5fffff3ffff7g11/73ffff71g29/5g34/efefffff",
  "bfffeefffff7bfffffbfff7g11/7fb2ff7ff2ff7fag21/eefefffffffffeffff67feg27/effff7g11/efff",
  "ff6ff7fffaf7fffffffffbffffefffffeef7ff6afffffbg10/7g17/ef8fffefdg11/9fffeffaffecfeffef",
  "9afffefaffff9ffffddbffffffffeffeffeebffffffbfffefeffecdffffbffff77f7fffbdfff7ffffff7df",
  "ffffffff7ff3ffffffff7fd7ff7ff3ff7fd7fffffffffbfbfff7ffff73d7fff7f7ffffffff7fd7g16/cfff",
  "6fbfffff9fffffffffefebff7f87fffffffffdf3ff7ff7ff7dd3ffff9bffffffffed9fffffb3fffdffff65",
  "c7g129/7g11/b9fffffd7ffffb3fff7d7fffbf3ffffbg18/3fffbg30/eefffddffffebffffffefffffffff",
  "ddbfffffffffefefffffbffff8efffffbffff9ffffdfbg11/bfffffffffdcefffffffff7f7ffefafffe6ff",
  "fff6afffffbffffff3ffffffffefbffffef3g14/eeeg16/7f7fffffffff6f7g15/ddffff99ffffddfffff9",
  "ffff9dbg10/9bg10/bffff9dbffffdffffdfbfff99g10/dg17/7f7fffffffff0fffff3fffffbfffff8fbff",
  "f8fbfff6fffffbf3fffffffff3f3fffbfbfffcfffff4f7fff7f3fffefffff5f7g14/ebg11/0ffff77ffffe",
  "afeffffffffe8bfff7cffff7ff7fff5f7ffffffffe4f6ffffb7fff3f7ffffffffeeeefffbffffffeefffff",
  "ffffbfffffbeefffbg23/bf2fffff6fffffffffbfbg28/eefffffffff7f7ffffeg24/efff7f7g16/efffff",
  "f7fffffffff7f6g38/eb8fffeg13/9ffffcceffe98efffffffffefeffffceffffdfffffffffeefefffd9g1",
  "0/effffeddefff9fffff6e6fffddffff6fffff19ffffb9g10/cc6fff4d6fffaf3ffffdffff9d3fffffffff",
  "4f2fff89efff7fffffefffff7c7ffffffff7ff7ffffffff7g13/bfff7bffff7bbffffb9bff7bf3fffff7ff",
  "7bf3g11/7fffffffffbf3g14/"]

/-- Packed bitset 2 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask2 : Nat := sunMask% [
  "ffffff7g11/7g11/77g16/77g29/7g22/77g29/8g41/9g59/5fffffbg17/7fffff1g29/dg34/eg11/eeg64",
  "/eeg47/effff7g11/efffff6g18/bffffefffffeeffff6eg16/7g72/dg35/dg10/77g10/7g29/7fffff7ff",
  "fff7g12/bg10/77g16/7g23/6g23/7g17/7fffff7dg16/eg17/65g131/7g11/bg17/7g71/dfffffeg17/dg",
  "11/eg29/dg23/dg359/7fffffbg16/7dffff7ffffff5g268/ebg23/eg40/eeg244/"]

/-- Packed bitset 3 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask3 : Nat := sunMask% [
  "ffffff7g11/7g11/77g16/7g30/7g22/77g29/8g41/9g23/bg41/3g16/73ffff7g30/dg34/eg11/eefffff",
  "7g22/7fffff7fffff7g23/eeg11/effff6g35/7g17/7g18/bg16/7bfffffbg10/7g17/efffffeg23/eefff",
  "feg18/dg10/efffffeg12/effffecfffffbg16/7ffffff7g22/7fffff7fffff7g12/bfffff7g11/7g10/7g",
  "23/eg23/7g12/dffff7fffff7dg16/eg12/dffff65g131/7g11/bg53/bg35/dg23/dg41/dg23/dg125/dff",
  "fffdfffffdg11/dg41/dg17/dg17/7g11/0fffff3g11/dfffff8g11/bg17/bfffffcfffffefffff7fffffe",
  "fffff5g16/eg17/77g16/efffff7dffff7g17/e4g11/7g10/eeg232/ebg23/eg40/eeg17/efffffdg11/6f",
  "ffffdfffff6fffff1fffffbg11/cg23/9g11/6fffffafffff7fffffefffff7g10/7g11/7g23/7bg10/7bg1",
  "1/bg23/bg16/"]

/-- Packed bitset 4 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask4 : Nat := sunMask% [
  "ffffff7ff7ff7fdfff7fdfffffffff57dfff5fdfffdfffff77f7fffff7g20/d7f7g14/57f7ff57d7fffdff",
  "ff77f7ffffffff01g10/9fffff2ffafffff2ff1ff2ff9df2ff55g10/33f7ffag11/33ffff5ff7ff45fffff",
  "bg10/1g17/5fffff3ffbfff9fbff5bfbffffffffddg16/bbffff7fffffbffbff5dg16/efeffff6afffeeg1",
  "0/bfbfff2efafffefaff26f2ff7ef2ff3eefffffffff26a3ffffffffeefefffffffff6f7ff6ff6g14/dg17",
  "/5fdg15/1ff7ffbg17/5ff7ffffffff7ff7ffffbfffdfffff7fdg15/8f8fff8f9fffffffff9f9fffcffaff",
  "cefeff8ffaffbefaffbeaaffffffff8f8fffaffaffeeffffbffbfffeffffccdefffbg10/57dfff5bg10/7f",
  "ffff5ffbffffffff5ff7ff5ff3ff5fd3ffffffffdbfffff3fbfffffffff7f7ffdfffff57f7g16/8fffafbg",
  "15/afeeg14/3df7ff1586ffffffff9d9fffffffffeffffff7b7fff5f7ff45d6g14/57ffff5g12/7g10/77f",
  "7ff57f7ff7ff7ff77f7g20/77f7ffffffff5ff7ff57fffffbffff77fffff39ffff7dfffffffff9b9fff5fd",
  "fff73b3ffffffff5bf3ff9bfbffffffff57f7ffdff3ff77f7ffffffff57g16/eecfffccdg17/bfffdddbff",
  "ffffffeefefffcfeg20/ddfbg20/cddeg14/eeefffaabfffffffffbbbffffeeaffffffffeefffffafag14/",
  "efeg15/bfbbfffffffffefeg14/9d9fffbf9fffffffff9f9ffffddfffffffff9fffffbbffffbbbffffffff",
  "fdddfff9g17/ddg11/9ffff76cffff08fff609fffffffff339fff3ddfffe89ffff6fffffbfffff28ffffff",
  "fffb99fffecffff6effff37ffff7cffff64g10/6fcfff46g16/13ffffdfdffff0ffffaafeff1dffff50f6g",
  "14/c2f6fff7f7fffbbfff55f7ffcedeffffffffeecg21/17g16/06f2ff5cf2ff54f2ffffffff048bffffff",
  "ff6ff7ffbffbg20/7ff7ffffffff4ag16/4efeff42e2g14/73g10/cacbffc2f2ffeeg10/57f7g14/6fdfff",
  "88bfff4fbfffffffff379fff1ddfffc1g10/beffff3f9g15/a2ffff77ffffbbbffffcffffdddffff9ffffe",
  "6effff88ffff6bg10/b9fff4ccfff4ccffff3fffff8ffff73bfffffffff40cfffc4ffff66ffff73bfff54f",
  "fff67g10/7fd7ffffffff1fdg11/bfff1fffff7bbbff1ff3ff3bfbff9bd3g14/dff7fffff7ffbbf3ffffff",
  "ff7fd7ff"]

/-- Packed bitset 5 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask5 : Nat := sunMask% [
  "ffffff7g11/7g11/77g16/7g30/7g22/77fffffdg16/e9g16/eg54/bg11/dg34/7g12/bffff7g30/bffff7",
  "g29/eg11/eeg16/eeg10/7fffff7fffff7g23/eeg11/effff6g35/7g17/7g35/7g17/7g17/efffffeg17/e",
  "fffffeeffffeffffffeg22/efffffeeg11/eg11/bg16/7g11/7g17/7fffff7fffff7g12/bfffff3g11/7g1",
  "0/7g23/eg17/eg18/dg17/dg10/eg12/dffffedg119/7g11/7g11/bg11/bg29/7g47/dg23/dg41/dg23/dg",
  "16/efffffeeg17/eg10/effffffeg16/eg30/eg17/dg23/dg35/dg23/dg17/6g11/0g11/3fffffdfffff8g",
  "11/bg17/9fffffcfffffefffff7fffffcfffff4g34/77g16/efffff7dffff7g17/eg12/bg10/eeg10/eeg2",
  "3/7g16/6ffffffeffff7g11/e6g77/7g35/7g40/ebffff7g11/7ffffffdffffe1g11/effff7g17/e2ffff7",
  "7g11/efffffdfffff9fffff6fffffdfffff6g11/bfffffcfffffcg11/8g17/0fffff4fffff6fffff3fffff",
  "efffff7g10/7g11/7g23/7bg10/7bg35/bg16/"]

/-- Packed bitset 6 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask6 : Nat := sunMask% [
  "ffffff7ff7ffffdfff7g11/57dfffdfdfffdfffff77f7fffff7g20/d7f7g14/dfffff57f7g47/efffffeff",
  "fffeg20/eg23/eg89/7g29/efefffffafffeeg10/bfbfffaefafffefeffeffefffffaffbeg10/beaffffff",
  "fffeefefffffffffeg22/dg17/5fdg15/1ff7g35/7ffffbfffffffff7fdg15/ef8fffef9g11/9fffeffaff",
  "eefeffeffafffefag14/efcfffeffbffeefffffffbfffeg11/bg11/7dg15/7g17/7fffff7fffff7fdg10/b",
  "g17/7g30/cfffag17/afeeg14/bdfffffdceffffffff9ddfffffffffeg17/dddg16/7ffff7g12/7g16/57f",
  "7ff7ff7ff7g23/77f7g27/7ffffffbffff7dfffffffffbb9fffffdffffbbbg11/7ffbbfbg23/7g28/dg27/",
  "dddbfffffffffefefffcfeg20/ddfbg21/ddeg14/efefffaebg16/eeaffffffffeefffffafag16/eg17/bg",
  "10/efeg14/dddfffff9fffffffff9f9ffffddfffffffff9g11/bbg10/dddfff9g17/dg12/9g11/5g17/bff",
  "fffdfffff8fffff6fffffbfffff2g11/9fffffcfffffefffff7g11/4g10/6fcg21/9bffffdfdffff8ffffa",
  "affff1dffff54g16/cg12/bbfffffffffcedg33/b7g16/26f2fffcf6ff74f2g29/bg20/7g11/4eg22/cefe",
  "g14/73g17/3fbg14/dg23/8fbfff4g11/3f9fff9ddfffcdg10/beffffffdg15/afffff77ffffffbffffdff",
  "ffdddffffbg11/deffff6g11/b9fffedcfffccdg10/affff73g10/c0cffff4g12/bfffdeffff67g12/dfff",
  "ffffff9fdg22/bfbff9ffbffbbfbff9ffbg14/dg12/bfbg10/dfff"]

/-- Packed bitset 7 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask7 : Nat := sunMask% [
  "44ce64fc47f42f0260b3733ff1f3330002320402242802a04212201f823060022f15f3f1ffffff0c03afff",
  "ffff1313f111f3330056326bfa2267f7776bf262f3f33b77f37febfaaf7ff3336ff2266ff222f7f222f7f3",
  "6f73f7f363f222effbab63f22263f2f2f3f22263f62f12aa00ffffffff2200f133111ff733d8aa8836f222",
  "32222256f64478f20890320010f2f0ffffff18378154f220f333f134f201ffffff1f9b156f4764bf0f009f",
  "13111ff3938f8a8f0f02222f12200f12007fa2221f030f0ffff0afaaaa1ff3114f02008f8af80ffa080f52",
  "0244cef6664766ec6666d55ff79dfbbb450262050232ffffff0612239c8aaa04022a04f2f20406228c0363",
  "dc02228e8afe0ffaa2047222ffffff755fffefcefcd113ff51f3f34002f84412f06446f4ffffff7082f2ff",
  "ffffc8fafa4002f26a63f342f2fff302f840f3f44052f3ffbb9f7557f57d57d7999b9911f39f73f3b31513",
  "b13153911393b11193915557f539f3f3111393g12/5757f511f39111739302ca02644f64284600955311f1",
  "f31388ca88244220ffffff02521011d3511042f026f2f288ca8a08430151ff158242f080fa08805f024faa",
  "40fcefec682248f133535ff353412f50fffffff02340427fcf72e2e2593b51e0f2f0ffffff4cf7f54f22ff",
  "4222ff4ff250407a4a008b12644f74288b10f55f5511fb13888b9a040b30202b30ffffff188b1000fb10f8",
  "fff8ffffff8f8b99c00b10020bf0ffffff00ff1251fb1175d77569020fff3bf3f3f31340120044422060f2",
  "0f42120050c200g12/4002025813f5400201ffffff62f232605282faaabfeeefffeeeeffbbfbbffbfbbfbb",
  "bbbfaebabfaffebfeefffffaaabfffffffaafeffffffffaaabffeaffbfefaaffffffffaafabfffffff77f7",
  "7dbd9f9999171bg12/35173971171913171999df991117f911f7f9dddfdf1f1f995117191757f91ff719g1",
  "16/cff4e44ff4ffffffd11ff111fff300fff0ffffff200ff0821ff1108ff1011ff410fff04ffff6480ff15",
  "11ff1fa8ff910fff088dffa108b90ffffff6e4644ffffff33f333040f0006022022f22f021200f092f040f",
  "20000f2f1ffffff0883034446c41202f020f200ffffff419af96c6ffcffffffd11ff95dfffb400ffffffff",
  "fe00af8ffffff508af851fbfd40ffff480afa680bfdcf0ff8428afc5ffbf9407afaffffff644f64bcff889",
  "51f19ffffff040f021d9f31a48f42061f00168f000f0f00ffffff8caffa2e2f23540f00068ff824ff40555",
  "f336faa2fffffff7f0203dff7ddfffb9fcf02817f9331ff0215ff1241ffe2235f13f1cffaf94f02034f230",
  "1ffffffcf46f74ff20f4f52039a9fcafedfecbb9b889b9b999bfbffff9ba89e9befba9b889adba8bbbbbb9",
  "f9b9f9bfbf9ffffff9a9bf9da9b889b9bff9afb88fedfde"]

/-- Packed bitset 8 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask8 : Nat := sunMask% [
  "44ce64f447f42f0220b3333ff1f3330002320402202002200212201f823000022f11f3f1ffffff08032fff",
  "ffff1313f111f33300523263fa2267f7776bf222f3f33373f33febfaaf77f3336ff2226ff222f3f222f3f3",
  "2f73f3f363f222effbab63f22263f2f2f3f22263f22f10aa00ffffffff2200f133111ff33398aa8836f222",
  "32222256f64410f20010320010f2f0ffffff18330150f220f333f110f201ffffff1f9b116f47643f0f009f",
  "13111ff3138f8a8f0f02222f12200f12003fa2221f030f0ffff0afaaaa1ff3114f02008f8af80ff2000f52",
  "0244cef66447666c6666d557779dfbbb050222050232ffffff0612239c8aaa04022204f2f20402220c0323",
  "5402228e8afa0ff222047222ffffff755fffefcefcd113ff51f3f34002f04412f06446f4ffffff5082f2ff",
  "ffffc8fafa4002f26a23f342f2fff302f040f3f04052f3ffbb9f7557f57d57d7999b9911f39f3333b31513",
  "b13113911313b11193915557f511f3f3111393g12/5757f511f39111739300ca02644764284200915311f1",
  "f31388ca88044220ffffff02521011d3111042f022f2f288ca8a08430151ff110242f000f200005f024faa",
  "40fcefec682240d133535ff353412f50fffffff02340423f4f72a26251335140f2f0ffffff4cf7f54f22ff",
  "4222ff4ff250407242008b12644f74280b10d55f5511fb13888b9a040b30202b30ffffff108b1000fb10f8",
  "fff8ffffff8f8b99400b10020bf0ffffff007f1251fb1175577569020fff33f3f3f31340120044022060f2",
  "0f421200508200g12/4002025813f1400201ffffff62f232405202baaabfeeefffeeeeffbbfbbffbfbbfbb",
  "bbbfaebabfaffabfeeffffbaaabfffffffaafaffffffffaaabffeaffbfafaaffffffffaafabfffffff77f7",
  "7db99f9991171bg12/151739311719131719999f991117f911f7f9dddfdf1f17195117191317f91ff719g1",
  "16/cff4644ff4ffffff911ff111fff300fff0ffffff200ff0021ff1108ff1011ff010fff04ffff6080ff15",
  "11ff1fa8ff910fff088dffa108b10ffffff6e4644ffffff33f333000f0006022022f22f021200f092f000f",
  "20000f2f1ffffff0803034446441202f000f200ffffff419af9646ffcffffffd11ff951fbfb400ffffffff",
  "f600af8ffffff508af851fbf940ffff400afa480bf94f0bf8420af85ffbf9407afaffffff644f64bcff889",
  "51f11ffffff040f02151f31240f02061f00168f000f0f00ffffff8caffa2e2f23540f00060ff004ff00155",
  "f336faa2fffffff7f0203dff755dffb9f4f02015f13317f0211ff1201ffa2235f13f1cffaf94f02034f230",
  "1ffffff4f46f74ff20f4f52039a9f8afedfecbb9b889b9b999bfbfbff9ba89e9bafba9b889a9ba8bbbbbb9",
  "f9b9f9bfbf9ffffff9a9bf9da9b889b9bff9afb88dedfde"]

/-- Packed bitset 9 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask9 : Nat := sunMask% [
  "fddffffffffdbf9bfbbffbfff9fffb9b9ffbffffffb99bf9dbfbfbff9bf9ffffffddfffdffffffbffbg14/",
  "ddffffdddffffffe77f7f7ff6fff6ff7ff7f77ff7g16/efefff666fff666f7f7ffffffff67f766efffeff7",
  "f66e67fff6fffeeff7ffefffeeg10/e767g10/77g13/efefefef666fffffffff7777ef6fffffffffeffe77",
  "ef7fefff7f77ef66g117/dff7ffdfffffffffdfdfff9ffffb5f9f73g12/1fff739fbffb1fff7fffffff5fd",
  "f77ffff73ffffffbfbfffffffff5g17/efceffdd9bffffffffdf9ffbffffffeefefefffffffeeafaffffff",
  "ddfbffcdcbfaeefbfbeefeffffbbfbeefffeg18/7fd7d7dfdfdf73fbdf7ffffbfffffffbdbd9ffffff5ff3",
  "d157d7f77bf3fbdbffdbg12/77f7ffffffdddff7f7fbefffeecfeda8cecfbddfdfffffff9bdfddg12/9afe",
  "dcbbfffff8cefefefefecccfceafffeffffffffbffffccfedddcdfcfffbf53fffffd79b35bf5bbdfdfff73",
  "f7bf53fffffffdffdd57ffdf7bf3f379bf55fbf3fbfffffffff7f77ff7ffffffff5ff75d55ff5ffbaf7366",
  "eff42abb77f5df5fffffffbb9fdbffffffaabbffffffff7ccf54acfbdcg18/e6ff7e66eff6ffffff76ffff",
  "fffff777fff56baafffffffff7ffd7539fdfffffffeefedff6faf25eced5g19/afbf766g16/77ded6ffaef",
  "fffffffeeeeffbffbfffbfbffbbbg16/efffffabag11/effffffffaafbffffffffefaeg25/dbd9fdf9f9fd",
  "g20/b9fdfdfffdb99dfd9bbbfffffffffdddfdfbffffbffffffbffffbdfffddg116/cfffefcffcg12/1bff",
  "ff9bfff9fffffff8ffffbafffffd9fff4ffffc10fff86ffffeeffffbf7fffffbbffb54fffcdcdfffffffdf",
  "ffffff7ec667ffffff37fb7717fff3ffffffaffaff16f2f2fcf2f244f25615f2fbffffffeefbef6ff6ffbf",
  "aafag13/bdffb6eeffcffffffd7dfff5ffffbdfdfffffffffeaeaf8g12/53fbfdf2ffffcacbfaeafbfffff",
  "fff66eaffdffffd76fffeffffffffdff4bcfffbf5bfffffffff1f9ff3ffffffadfffaffffffbebff22f9ff",
  "cffffff8dbffaaeffff77ffff26bffafdfffd55dff7g109/bfffbfedfecbb9bfb9fdbffbbfbfffffffdfff",
  "ffffafbfa9ffbe8bbbbfb9f9bffbbfbfbfffffffefbfbffffffbbfbffdeffeffedffe"]

/-- Packed bitset 10 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask10 : Nat := sunMask% [
  "g14/dg87/dfdg48/efffffefffffeg64/eg30/eg178/dg21/dfdg15/9fffffffbfffbg11/dfdg17/bg27/e",
  "fcfffff9g24/eg10/eag14/efcffffffbffeffffffffbffeg25/dfffdfdg36/bffffdfffffffffdg29/dg1",
  "9/cfffbg11/bfdg18/eg10/cfffffffffefcg29/dg51/dg47/dg131/eg29/effefffffafffffeg23/bg23/",
  "eg14/efeg42/ag62/bf9fffff9g23/bfffdg23/dfdfffbg17/dg149/9g17/bg11/eg35/dg41/9g14/affdf",
  "fafffffbffeffbg20/eg68/ag28/cffffffbg11/bg44/dg11/eg59/dg121/dfffbf9fff9fdg24/bff9ffbf",
  "fffbbffbfdg27/bffbg10/dfff"]

/-- Packed bitset 11 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask11 : Nat := sunMask% [
  "g120/efffeg30/efffffeffffeeg12/eg17/effffeg10/efffeg11/eg30/eg178/dfffffffffdfdg27/9ff",
  "ffbffbffbg12/dfdffffffffbg38/eg32/effffffffeffag12/cfcffffffffbeg11/effffeg20/dfdfdfdf",
  "dg22/bfbfffffffffbffffdfffffffffdfffdg25/dg17/bfffffbfdfdg39/dg11/dfdg19/dg15/dbg10/db",
  "g30/dfffdffffffbg36/dfffdddfffdfffbg41/bbg17/bg55/deg29/effefffffafbfffeg23/bffeg20/ef",
  "effafffffffffefefffbg38/ag32/efeeg26/bf9fdfdf9fdg21/bfffdg10/bg12/dfdfdffffffbg16/ddg1",
  "16/eg45/bg16/cg17/bg12/dg25/dg33/dffafafffffbfffbfeg15/bffeg31/effeg62/cffffffbg10/eeg",
  "22/dg33/effffeg11/effdffcg29/efffffddfdg116/bffdffdbf9ffbbg26/bff9ffbf9ffbbfbffdbg17/b",
  "fbg20/dfff"]

/-- Packed bitset 12 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask12 : Nat := sunMask% [
  "g127/7fffff7g19/efffff6fffff6fff7g11/7g16/e7fffffffefff7g55/7g11/7g20/7g11/7ff7g164/1f",
  "ffffbfbfff1g11/dg19/bfffffffff7g17/efcg28/eg11/eebfffffffffdfbffedcfffeffbffeefffffffb",
  "ffeeg22/7fdfffffdffff7g28/7fffff7fdfff7bfffffbg17/7g17/bg12/cfffbfdg27/bbffffbbfffffbc",
  "efffffeffcfcfffag12/bg28/7dfffff7ffffdg18/dffffd7ffff7ff7ff7dfffffff7g17/7ffffffff7ff7",
  "fffffffffbg11/bbffff7dg24/bffffffff7fffffbffbg21/7g34/efeg34/efafffefeg21/efbg23/effff",
  "feffffffffefefffbffffffbfbg21/efffffabag11/eg20/efbeg27/ddfff9f9g23/dfffdfffffbfffffbf",
  "bfffffffffdddfffbg17/dg127/cg15/1bg22/baffffffbfff4ffffffeg10/eg12/bbfff57fffffeg46/af",
  "faff36f2ffffffff64f2ff35f3g14/6ff6ffbffag32/d7dfff7g17/eefeg14/73fbfff2ffffcacffffbfbg",
  "14/dg19/dfffbffffff5g22/adg18/9g15/afffff77ffffaebffffdffff77g120/dfffbf9fffbfdg22/bfb",
  "ff9ffbffbbbbff9f9bffbbfbg20/bbfbg14/"]

/-- Packed bitset 13 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask13 : Nat := sunMask% [
  "g113/7g16/7fffff7g16/efffff676fff6e6fff7ffffffffefff6fffffefffffffefffffffffefffffefff",
  "eg11/e76g11/7g16/efffffeg11/7ff7ff6g12/effff7fffff7ff7g124/7g12/dfdffffffffbg18/1ffff3",
  "g18/dfdf7fffff73ffffffbg29/efeg42/bfbffffffdfffffcfcffffffbfbffffffffbbffeffffeg20/dfd",
  "g41/d5ffdfff7fffffffffdg13/7g19/efffefefefafeeefbfdfdg25/bffffeffffffffcefffffefecfcfc",
  "fffffeg13/cfffdg12/7ffffff7fff5fffffffdfff7g19/dfffdffffff7ffffdg31/7fff7dffff7fffafff",
  "efeffe6fff77ffdf5g35/54ffffdg19/efff7e6fefffffffff7g10/77ffff76ffbg13/7g12/effefffffaf",
  "2fffef5g21/bffeg17/7ffefeffafffffffffefefffbffbfffffbg28/bag23/bffffffffefeeg28/dfdf9f",
  "9fdg25/dfffdbffdfd9g12/dfdfdffffffbffffffbfffffffffddg138/5g31/9fffffffff7ffffeg11/bff",
  "ffffffbfff5g53/affeff7ff6f2fffffffff6ff7ff7g14/eff6ffbfbeg34/dg53/cffffffbg19/dfffffeg",
  "42/ag19/dfffffffff9g17/bg10/dg126/bf9ffbbfdbg26/9ffbf9ffbbfbffdg30/bffdg11/"]

/-- Packed bitset 14 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask14 : Nat := sunMask% [
  "g113/7fff7ffeffeeffff77fffff7g16/efefff666fff666fff7ffffffffefffefffffefffffffeff7f6ff",
  "feeeffffeg15/666fff77ffffff7g15/eefffffeeffff6ffff766g15/7fef7fffffff77ff7fffeg237/eef",
  "dffffffdffbfbg15/efefffffffffbfbg12/cfcfffffebfbfffaffffbbf9effffedg19/dfdg10/bdg13/bf",
  "fbfbffffffff9bd5ff5fffffffff1f1fdg13/5f7ff5ffffdddffff79ffffbffcfecafeeeb9fdfd9g24/bff",
  "ffafffffbffcefeffffffefcfcfffefebffffffffeef88ffecg12/7ffffff7fff5dffff7fdfff7g18/edff",
  "fcffffff7ffff55g17/7g12/4ffe545ffecebfbfff6f7ff62faf73ff5f555fff53g12/bfeg13/54ffff5cg",
  "18/ef6f764f6ff4ffffff5fffdfdffff7fffff56ffbfffffbfffffff7g12/effafffffaf1fffef5g21/bf7",
  "6ffff7ffffff6ffff67ffef6ffbfffffffffefefffbffbfffffbg14/bffeg10/bag22/abffefffffefeeg2",
  "6/bf9fd99f175bg23/bdf575dffdfd9g12/dfdfdfff3ffbff7f7b9f77fbfff77dg122/5ff7ffffffffdfff",
  "dg23/9f9ffbffbfffff7ff6ffffff6fffffffeff37f7ff3ffaffb1g23/6f5677g30/5f9672fffffffff6f7",
  "g14/b77f6f76f79ffefaaffeg16/6ffcffffffff5ff9g32/cef8fffffdffffffffcfffffeg11/eefdfffff",
  "dfffffeffffffff4ffcfffffdff5ff9g18/afeffa3f7ff3fffff0ff4ff4ffffff9fefffff6fffffffff0ff",
  "ff8fffff55f5ff7g122/9bf9bffbf9fffbg20/9fdbe8ffbbfbffdg17/bbfbffffffffbbff9fffecffdffe"]

/-- Packed bitset 15 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask15 : Nat := sunMask% [
  "g124/eg30/efffffeg18/eg17/effffefffffeffffeg15/eg30/eg292/effdg29/eg24/cfcffffffffbg12",
  "/effffedg19/dfdg10/bdg16/bfbg14/dfffffffffdf9fdg25/dg10/bg14/dfdg30/bffffffffdg11/dfdf",
  "fffffbg12/dg27/ddffffffdg23/dfffcg12/dg30/cffedcdfffdfffbfffeffffeg53/eg18/effffeefeff",
  "eg23/dg30/effafffffafbg27/bffeg20/efeffbg11/efffbffffffffbg52/bbffffffffefeeg28/dfdddf",
  "9fdg24/bdfffddg18/dfdfdffffffbg17/dg122/dg15/dg23/9g16/effffffeg10/bg12/9g25/deg32/dff",
  "efag26/bg35/effeg53/dffffffffcg17/eeg13/effffffffcffffffffdg24/effffeg14/cffeg29/effff",
  "fddfdg125/dffdbffffffffbg20/9ffbe8ffffffffdg17/bbfbg12/9fffedffdffe"]

/-- Packed bitset 16 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask16 : Nat := sunMask% [
  "g117/7g41/7f7fffffffff7g29/7f7g360/dffffbg42/dfdffffffffbg18/dg32/bdg16/bfbg14/dffffff",
  "fffdf9fdg30/7g53/bffffffffdg11/dfdffffffbg12/dg35/dg23/dfffdg12/dg17/7g12/7ffff75fffdf",
  "ffbfffff7g56/dg26/7g26/dg33/bfffffbf1g27/bf77ffff7ffffff7ffff7ffffffffbg15/bffffffffbg",
  "52/bbg46/bg27/df57g28/bg11/77fffff7g124/dff7g12/dg25/9ffbg11/7g17/b7ffff7ffffff1g61/dg",
  "65/7g11/7g44/dffffffffdg81/7f7ff7ffffffffdff5g14/7g20/55f5ff7g126/bffffffffbg20/9fdbf9",
  "ffffffffdg17/bbg14/9ffffdffdfff"]

/-- Packed bitset 17 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask17 : Nat := sunMask% [
  "g124/eg28/efffff7e6fff6e6fff7ffffffffefffefffffefffffffefffffffffeg21/66efff7g24/effff",
  "feeg10/7g18/efffffffff77ff7fffeg237/effdffffffdffbfbg27/bfbg12/cfcffffffbfbffffffffbbf",
  "feffffeg20/dfdg25/bg13/bff7ffdfffffffff9fdfdg13/7f7fffffffddfffff7bfffffffefeeffeeefbf",
  "dfdg25/bffffaffffffffcefeffffffefcfcfffffeg13/cfffdg12/7g10/ddffffffdg23/dfffdffffff7f",
  "fffd5g17/7g12/7ffff77fffdfbfbfffeg13/dfdf7fffdbg29/effffdcg18/ef7ffe6f6fffffffff7fffff",
  "dffff7fffff7g17/7g12/effafffffbf3fffef7g21/bffeffff7ffffff6ffff67ffef6ffbg11/efffbffbf",
  "ffffbg14/bffeg11/ag22/abffefffffefeeg28/dfdd9f1fdg25/dff7dffffffbg12/dfdfdffffffbff7ff",
  "fbff7fffffffdg122/7ff7ffffffffdfffdg28/bffbffffffff6g14/eff3ffffffffbfff5g25/57f7g33/e",
  "fafffffffff6f7g14/bfffff76f7fffeg34/5g44/dffffffffcfffffeg20/dfffffeffffffffeffefffffd",
  "g24/afffff3ffff3ffffffffcff7ffffffdfefffff6fffffffffbg10/dffdg125/dfffbffbfffffbg20/9f",
  "fbe8ffbbfbffdg17/bbfbffffffffbbffdfffefffdffe"]

/-- Packed bitset 18 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask18 : Nat := sunMask% [
  "g117/7g11/7g29/7e6fffffffff7g18/efffffffeff7f6fffffeg26/77g41/7g28/77ff7g251/dffffbg53",
  "/bffffffffbffbeffffeg48/bg19/dg27/5f7ff7ffffddfffff7g132/dg23/dfffcg12/5g17/7g12/7ffff",
  "75fffffffbg21/dg40/cg18/efeffe4f6fffffffff5fffffdg28/7g12/effbfffffbf3g27/bffeg11/6fff",
  "f77ffff6ffbg15/bffbfffffbg14/bg37/abffefffffefeg35/bffbg24/df57g31/bff7ffb9f77fffffffd",
  "g122/7ff7g12/dg25/9ffbg11/6g14/eff3fffffbffefff1g61/9ffag11/7g14/bfffff7ffffffffag20/7",
  "g11/7ffbg41/dg41/eg20/7ffbg18/bfffff7f7ff3ffffffffcff7g14/6fffffffff8ffffafffff55f5ff7",
  "g126/bffffbfffbg20/9fdbe8ffffffffdg17/bbfbffffffffbfff9fffeeffdffe"]

/-- Packed bitset 19 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask19 : Nat := sunMask% [
  "8cffff2ffff3e5ff4906ff4935ff5f05ff4f9dffd99cffc915fff904fff1ffffff04ffc1ffffff85ff4126",
  "ff6be6ff6f8cffcd14ff658cg10/9fff5780ff5fa0ff57c5ff578cffdff0fff782ffff80fff7d0ff7ff2ff",
  "ffaaffff91ff5fafff7fa2ff7f9fffdf8fff77faffefaeffef91ff4f00ff4fafff4f4fff4f9fffdf00ffcf",
  "00ffff88ffff18ffff80ffcf88ffcfa8ffff22ff7fa2ff6fccfffff0ff6f9cffef26ffe7f5ffc14cffcd35",
  "ffd505ffcb8cffc914ffc14ffff944fff11cffc1ffffff8cffc9cfffc12effe3a6ffeg13/ccffef66ff638",
  "1ffc101ff49afff4155ff578cffc901ff4945fffdfffff1ffffff00ffc1a8ffc980ff4122ff63faffeffcf",
  "fcd11ff71fcffefa6ff67afff432fff6bffffff25ff4becffcb26ff4325ffff24fff37cff4324ffc7fffff",
  "fafff4326ff63a7ff7ffeffcf24ff63aag10/c7ff450aff4922ff630fff438effc9ffffff02fff91ffff11",
  "2ff430fffc19bffd983ff4133ff73e6ff6f8effcf02ffe18bffefffffff81ffe501ffe929ffe101ffe3aff",
  "feb01ffe1ffffff01fff311ffe323ffe3cdffed99ffff23fff3bfffffbdfffd01ffefbfffeffeff6391ff4",
  "110ff49ffffff11ff439cffc9f0ff4110fff912fff130ff4110ffc1faffebb2fff3f2ff63baffff9cffcdf",
  "fffff9fffff37ff7393ff5177ff7f31ffd119ff53ddffddf1ff5155fffd11fff999ffd999ffd9ddffddfff",
  "f513bff73ffffff9dffddffffff88ffefaeffff89ffc9e8ffcbecffcdabffeb9dffd9fffffff8fff9a8fff",
  "99fffc9aaffefffffff99ffddffffffaaffef8cffcd88ffefaeffef37ff73a7ff632eff6b26ff6fffffffa",
  "effeb36ff6327fffb26fff376ff67ffffffaeffebe6ffe326fff3a6ff6fffffff26ffe38cffefeeffebcdf",
  "fcd8cffc9ecffdd8dffdfffffddffffff8ffffbffffffbeffebffffffccffcd8cffc9eeffebaeffff8cffc",
  "ffeffef88ffff36ff67f1ff41f0ff4922ff6301ff43ddfff9c8ffe906fff9f1fff130ff4100ffc389ffc98",
  "8fff92aff63a2ff6f8cffcd00ff61f8ffef26ff63c5ff65c8ffe930ff6101ff638effe9ffffff00fff900f",
  "ff154ff6500ffe1acffe9cfff612aff6bb3ffff9dfffd00ff61bfffffaeffebffffff71fff920ff4121ff4",
  "bffffff60ff4121fff964fff530ff4131ffd1a8ffe9a0fff1ffffffaaffefecffcd20ff61acffef26ff638",
  "1ff4100ff4964ff4501ff438cffc954ff4500fffb00fff1ffffff00ffd188ffc980ff4f22ff63ffffff9ff",
  "fdf0fffe188ffef26ff6381ff6151ff79f0fff131ff738cffeb00ff637fffff00ffff30ff61fffffffaffe",
  "9a0ff6137ff73a2ff6ffcffed98ffe9c8ffefa6ff63f9ff41f6ff6f20ffc901ff538cffc904ff4100fff90",
  "0fff132ff6399ffd9ccffcf84fff122ff63a2ff6f8effcd02ff69g12/99ffd99fffd9bfffd9d9ffdb9dffd",
  "9bbfffbd9fff999fff999ffddbbffd999ffd9ddffddbbffffbbffffbfffff99fff9"]

/-- Packed bitset 20 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask20 : Nat := sunMask% [
  "ffffff7ffff7efff4fefff4dffffffeg10/dfefffd77fffffffffdg18/effff56eff7ff7g10/77ff7g19/e",
  "8ffffecg10/effffffcfffffag11/ag62/5fffff5fffff5fffff5ffffffff1g17/bffffffffdff9ffdffff",
  "ffff3g11/dg16/efffefffffffeeffefffffffeffffbeeg10/effffbfffffbfeffeg19/eeffeg32/bffcff",
  "fffffefffe17fffd7g11/96ffffdfffff3g10/d9ebffcbefffef6affe3fbffffffffcd7bfff9fdffffeeff",
  "efefffcfefffebffffffefffcffffffffefffbeffffffdfffbfefffffdffdfffffffefffebefffebffffff",
  "feffefecffebg13/7ff5f7fff5973ff7f7fff5ffffff9ffffff7ffffb7ffff17fff7ffffffffbffdbfffff",
  "973fffbf7ff7fffffdf77fffdg13/5ffef6fffef7g11/effffff7g16/77ffef7ffffffdg10/eg12/dffff6",
  "5g11/effeff7ffcf7ffffdg10/cffffffdf6fff576ffff7ffff5ffffff77fff7g13/6ffeffffffffeffeg1",
  "7/77ffffdff7ff7ffffffffbffdbg10/7ff7fffdfbfffbfbffdffffff9ffffdfffff71fbff73g10/dg20/d",
  "ffcffeffebffffcdffffebfdfff9fffffffeg14/cg18/dg19/dg118/efffefedffcffdffd9edfffdedffff",
  "fffffdffffffeg15/efffffffedffcfffffeg14/dffcffffffff9fffff6ff67f5ffcff2ff6bf3ff63fffff",
  "ffdfff9f8fff9f6fffffbfffbf2ff4ffffffff9ffcbfffffbfeffe3f7fffffefffff1ff79g13/7ff7fffff",
  "ff79ff71f3ff73fffff9ffffff7fffff7dfff177ff7g12/bffff737bff7bf7g11/bfff9fffffffeffeg14/",
  "effefffff7g24/7feff6g11/effffff7g25/dffffffff77fdff4g20/dfffffdff77fdg17/dffdg11/6ffff",
  "f77g30/e3ffff71fffdffffff75ff7feefffff0g10/7dffff72ff6ffffffffaffefefffef77ff77fffffff",
  "cffefffffedfffffffeffeffdffcff6fffff1ffdff1ffdffdfffffcfffff0g11/3fffffdffdffcffcfffff",
  "fffaffeff7fffffeffcff2ffeg23/d9fffffff9ffdbfffff9fbfffbf9fff9fbfffbfbffdffffffbf9ffdbf",
  "ffffdfffffffbg11/9fff9"]

/-- Packed bitset 21 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask21 : Nat := sunMask% [
  "ffffff7g41/77g52/77g23/8fffffeg17/dfffffag11/bg89/1g29/9g40/eg11/eeg16/eeg10/eg12/eg22",
  "/eeg46/eg23/6g23/ebffffefffff6ag16/7g11/eeffffefffffeg29/eg18/dg10/efffffeg17/eeg77/bg",
  "11/bg40/6fffff7g11/effffff7g16/77ffff7ffffffdg10/eg17/67g131/7g11/bg17/7fffffbfffffbg2",
  "3/bg41/eg17/dg11/eg413/7g22/7dffff77g274/ebg17/dfffffeg35/affffeg245/"]

/-- Packed bitset 22 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask22 : Nat := sunMask% [
  "ffffff7fffffefffffeg24/effff77g28/efffff6ffffff7g10/77g22/efffffecg17/cg17/bg89/1g29/9",
  "g23/dg16/eg11/eg17/eeg10/eg12/eg22/eeg35/bg10/eg23/7g23/ebffffefffff6afffffbg10/7fffff",
  "fdg10/efffffeg24/effffeg12/efffffdg10/efffffeg12/eg28/7fffff77g22/7fffff7fffff7g12/bg1",
  "0/73fffff7g10/7g23/eg17/eg36/dg10/eg12/dffffedg143/bg23/bfffffbg23/bg59/dg11/eg53/dg11",
  "8/efffffedg10/edg22/eg24/dg23/dg17/6g17/3g11/dfffff8fffff6fffffbfffff6g11/9g11/efffff7",
  "fffffefffff5g35/7g22/7dffff77g23/bfffff7g244/ebffff7g17/eeg16/7fffff72g16/efffff77g11/",
  "eg17/efffffdg11/1fffffbg11/cfffff0g11/3fffffdg17/afffff7fffffefffff7g35/bg11/bfffffbff",
  "fffbfffffbg29/bg16/"]

/-- Packed bitset 23 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask23 : Nat := sunMask% [
  "ffffff7ffff7e7ff4f46ff4ff7ff5f47ff5fdffffdffffff77fffff6fff5ffffff46ffc5ffffffc7fff76f",
  "ff6ff6ffefffffff77ff7ffdg16/adffdff9ffdfcfffdfag17/8fffffddg16/bbg10/abffffdfffdfeffff",
  "ffbffffeeffef9bff4f8fff4fffff4f4fff5f9g11/08g10/5fffffccffefffffffaaffff2affffafffefcc",
  "g16/efffefffffefeeffefbfffffaffffbaefffbffffffeffffbeffffbbeffeg19/aeffebaeffeg25/cbff",
  "eg13/5fff77g12/5ffffdfffff1ffffff9bfff9ffffff8aff612aff6bfaffeffeffed7ffffffdg10/afffc",
  "fafffefffffffafffdfeg11/adffffaefffbfcffdfbdg10/afffcbaeffefbffffffeffeg19/d7ff5f1fff5",
  "f37ff7f3fff5f9ffff9ffffff1ffff91ffff15fff5f1ffff1ffffffd7ff5533ff7bf7ffffdfffdf77g16/d",
  "fffff8fffeg13/affffbg12/bg11/afffeg13/effffbbg10/defffeg14/5ff5f77g11/7ff57ddfffdfffff",
  "f55fffd77fff7ffffff7ffff7g13/7ff7fffffffdfffddg12/77fff3f3ff7f77ff7fffffffbbffdbfffffd",
  "g12/33fffbbbffdg19/3bff7bg19/dffffeeffffadffcfffffffecffcdaffffb9dfff9fffffffefffbfcff",
  "f9bfffcfaeffefffffff9dffdfffffffaeg10/eeffeg13/efffefaeffefeeffeffffffffeg10/afffffaeg",
  "22/eeffefaeffffafffefffffffeeffefffffffefffebcdffdf8fffcfedffdd8g10/dffffff8ffffbfffff",
  "fbfffeg13/9dffcbefffebffffffddffcfffffeff9ffff76fff7f1fffffcffff23fff323fff3fdfff9ffff",
  "fff6fffdf1fff132ffff20fff3ffffffecfffd6effffa2ffffecfffd66g10/6ffffbd7g10/38ffff8bfffb",
  "cefff9ffffff2ffffd11fffd54g16/cffff9bbfffbf3ffffddfffdeeg10/efffeg13/24ff4727ff7g13/25",
  "g10/34ff4f35ffd3ffffffecg10/aeffefffffff77g10/77fff3a3ff4f06ff4g13/8eg28/02ffd1ffffffa",
  "2ff4g13/dfffdf6fffefffffff6ffff38bffff55ff7ff0ffffbffffb8cg16/26ffff34ff6g13/a0ff6f37f",
  "f7baaffeffdfffdfeffeff9ffffe6fff3fdfffff6ffff71fff9cbfffbccfff9ffffff60fff9f0fff173fff",
  "fd9fff9fffffff4fff162ffffe3ffffceffff67g16/ddffff9g12/bfffb9ffff9ffffffdffff99bfff99ff",
  "fffbbfffbffffffddfffdffffffbbg16/"]

/-- Packed bitset 24 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask24 : Nat := sunMask% [
  "ffffff7fffffefffffeg11/77g16/77g28/efffff6ffffff7g10/77g22/effffffdg10/eg24/dg40/effff",
  "ffbg28/7g17/79g35/bg11/dg16/eg11/eg17/eeg10/eg12/eg22/eeg35/bg16/7g17/7g18/bg16/7bffff",
  "fbg10/7ffffffdg10/efffffeg17/eg11/eg12/cfffffdg10/efffffeg12/eg23/7ffff7fffff77ffff7g1",
  "7/7fffff7fffff7g30/7g10/77g22/eg17/eg47/eg17/eg18/7ffff7g12/7g16/77ffff7g11/7g18/7g53/",
  "bg23/bfffffbg23/bg29/eg17/dg11/dg11/eg17/eg154/efffffedg10/edg22/eg48/dg11/9fffff6ffff",
  "f1g11/3fffff3fffffdg11/6fffffbfffff2fffff0g17/efffff7fffffcfffff6g17/7g10/78fffffbffff",
  "eg11/efffff7dffff74g16/effffffbfffff7g10/eeg29/eg35/eg52/77fffff7ffff6g18/eg28/76g10/e",
  "g41/ebffff7g17/eeg22/7g17/efffff77g11/dg17/6fffffdg11/1fffffbfffffcg11/0g11/3fffff9g17",
  "/2fffff3fffffefffff7g35/bg23/bg11/bg23/bg16/"]

/-- Packed bitset 25 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask25 : Nat := sunMask% [
  "ffffff7ffff7ffff5f7fff7ff7ff7f57ff5fdffffdffffff77fffffffff5ffffffd7fff5ffffffd7g11/7g",
  "10/77ff7g103/eg21/7fffff7fffff7g31/7g23/7g29/efffefffffefeeffefbfffffbffffbaefffbfffff",
  "feg10/bbeffeg19/aeffefbg29/dbg16/5fff77g12/5g10/3ffffff9bfffbfffffffbff73bbfffbg12/7ff",
  "ffffdg10/efffffeg17/eg18/efffbfffffffdg10/effffbg13/eg23/7ff5f7fff5f77ff7f7fff5ffffff9",
  "ffffff7ffff97ffff17fffdf7ffff3g19/7ffffffffdf77g22/8fffeg13/affffbg12/bg29/effffbg11/d",
  "ffffeg14/5ff5f77g11/7ff57g12/57fffd7ffff7g11/7g13/7ff7g12/dg17/bf3ff7ff7ff7fffffffbbff",
  "dbg24/bbffdg20/bff7bg25/effffffffeffffffffdffddfffffbddfff9fffffffefffbfffffdg18/ddffd",
  "g23/eg13/efffefaeffeg14/eg10/effffffeg22/eg23/eeffeg12/bddffdf9fffdffdffdg19/9ffffbfff",
  "fffbg17/9fffdffffffbfffffffdffdffffffffdg11/5g10/33fffb7bfff3fdfff9fffffff6fffffbfff7f",
  "2ffff30fff3ffffffecffff6effffb7fffffffffdg18/d7g10/3bffff9bfffbcffff9ffffff2fffff1ffff",
  "d5g22/bbbfffbfbfffffffffdeeg10/eg17/37ff7g19/27g11/cffdg13/ecg10/bg30/3ff6f46ff4g13/de",
  "g40/e2ff4g17/dg13/6ffff38bffff55fffff1ffffbffffb9dg22/3g17/a2ffff37fffbfffffffdfffdfff",
  "ffff9g11/dfffff6fffff1fffffbfffffdg17/afffff3fffff9g11/4fffff2g11/efffff7g22/9g12/bfff",
  "b9ffff9g11/9bbfffb9fffffbbfffbffffffddg10/bg17/"]

/-- Packed bitset 26 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask26 : Nat := sunMask% [
  "8fa8d96f26e2ef44450f00484f04480f44401ff1518fc9cf9f88c8df00f08f88cf5f55550f0fff8ff0c00f",
  "404a0f105f1f1f512f0040840055ffffffe1104fa6226fc44444c6444fb111558fcceff888ccff00448181",
  "ecffffff800f4f90004cffffffc2804ffc8fcca2044f6d445f6eeeeffe444f6f444f6f644fefcccf7df55f",
  "eefecffcdccf6d464f7fd5df6c444feccfeffef6cf6cf46ffc444f6c4f4f6c444f222673f32fe28f0c4124",
  "0448410540022440004c40f8cccfdcfcce4f064003f5c0ffffff8a8fcf60f440004c6a88cccf8c8fc8ffff",
  "ff0440536226f2888acb04084affffff420442111153f8c8cf9a88ca4100620180c2115153464f4f800f42",
  "1040fa10105f140f42a8a8fffff9ddeaafea8889c98c8dc9c889ca8a8dc8eccdcf88f9cf9999d9ebebeaff",
  "ffff88c9c8c9cfcfaaafea88c9ce8889cfaeafeag12/eafffae04f41ffffff622f62220f48201f40a8cfcf",
  "b8ffc87f3f7365cfc6204f40315f5fffffff20cf4a202fcffc1f4024ff4f226f736666e293555106c448ff",
  "ffff0a4c402a46409bdddfbaeffa73666613c6c0024460024f4f02544002444e0f455f177f51b34440f5fd",
  "5577fff7f5fd5577ffff5ffd7f57fd5dddfdddfdfddfddfddf77ff7755ffd5ffffff55ff7fffffff55fd5f",
  "ffffff7fff5575fdffa888dfeaaeeba0004324004860f04f220442200048fcc8cfffcfdc69f040a1afc820",
  "4040g12/60414a644c4fffffff2080400048d1622ef28108d1ffffff400cd4020cd01159d188c8dffaaafa",
  "4108d11f99d1fffffff11fff0008df0048ffffffff040fd03008d02f0255f337f7e4474724f3fef002c4ff",
  "ffff280af4afcacff8cacc61124423afefffffff700f4fa98adc20525e2f0a4f24ff442fff449553f9f737",
  "fbdddddd9515dbd511d997f7d9ff15d99dffdf9d99d9dd11d9959fd9ffffff9d9fdf9ff9d9f77bfb9511df",
  "9dffd9b511d96ff455ffffffffc447ff8248ffa840ef8cc93f8140fff9dfbfbbefefc0402f80c42fc0403f",
  "9f5faf8fc82fc04a2ff04f3fef62g12/6226f28600f10600f85242f18b8cf90240f0ffffff9a98f8d311ff",
  "47c4f4135ff5ffffff0f00f0aaccfa4202ff061ff1a200f0289f59633ff6a01f51ffffff701f50ffffff20",
  "fff0abdfffb89ff8ffffff61bfd0215f5020ffffa8bfdf205f5eaf9fdf243f513f1ff08009d1fffffff00f",
  "4904004844f44f0604400200f0cccccfffffff67226201c0c1ffffff008f4f20004fffffff40004f840f40",
  "222362ff2ff3722ff2808ff1148ff8400ff0ffffff000fff88cfffb88ff8ffffff218ff02f6fff800fff08",
  "2ff8115ffb800ffff59ff1a88ff8g114/eebeef9999fb8c98e8e898e8ca9ce8g12/99d8e8db99f98f99f8b",
  "bfbfb889fef889fe8ffffff8f98ef8e9feaa898e8"]

/-- Packed bitset 27 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask27 : Nat := sunMask% [
  "8f88d96f26e2cf44450f00484f00400f04401ff1518fc9cf9f88c85f00f08f88cf5f55550f0fff0ff0400f",
  "404a0f105f1f1f512f0040800055ffffff81104fa6226fc44444c6444f9111558fc8eff888ccff00448181",
  "e4ffffff800f4f900044ffffff80004ffc8fcca0004f6d445f6e66effc444f6f444f6f444fefcccf7df55f",
  "ecfecffcdccf6d464f7fd5df6c444feccfeffcf64f6cf46ffc444f6c4f4f6c444f222673f32fe28f044104",
  "0448410540020440000440f8cccfdcfcce4f064001f5c0ffffff888fcf00f44000446a888ccf8c8fc8ffff",
  "ff0000536226f28888cb04004affffff020442111153f8c8cf9888ca4100620180c2115153444f4f000f42",
  "1040fa10105f140f42a888fffff9d9eaafea8889c98c89c9c889ca8a8dc8cccdcf88f9cf9999d9ebabeaff",
  "ffff88c9c8898fcfaaabea88c9ca8889cfaeafeag12/eafffaa00f41ffffff622f62220f40201f40a8cfcf",
  "b8ffc87f3f7365cfc6204f40311f5fffffff204f4a200f4ff41f4020ff4f226f736266e2935551064448ff",
  "ffff0244400246409bdddfbaeffa73666213c6c0024460024f4f02544002444a0f455f175f5133444055fd",
  "5577fff7d5fd5577ff7f5ffd7f57fd55ddfdddfdfddfddfddf77ff7755ffd5ffffff55ff7fffffff55fd5f",
  "ffffff5fff5575fdffa888dfeaaeeba0004324004860f04f220442200040f8c8cfffcfdc61f040218fc020",
  "4040g12/20414a64444fffffff2000400008d1622ef28108d1ffffff4008d0020cd01119d188c8dfbaaafa",
  "4108d11f99d1fffffff11fff0008df0048fbffffff040fd03008d02f0255f337f7e4474724f3fef00244ff",
  "ffff2002f4afcacfb88acc61124423afefffffff300f4fa98adc20525e2f024f24ff442fff449511f9f737",
  "fbd555dd9511dbd511d997f7d9ff11d99ddfdf9d99d9d511d9959fd9ffffff9d9fdf9ff1d9b773fb9511df",
  "95ffd9b511d96ff455ffffffffc447ff80487f8040af8cc93f8140bff9dfbfbbef6f80402f80c02fc0403f",
  "9f5faf8fc82fc04a2ff04f3faf62g12/6226f28200f10600f85200f18b8cf90200f0ffffff9a98f85311ff",
  "47c4f4135ff1ffffff0f00f08ac8fa0202ff061ff12200f0201f51633ff2a01f51ffffff701f50ffffff20",
  "fff0a9dfffb89ff8ffffff219fd0215f5020ffffa89fdf205f5aaf9fdf241f513f1f70000151fffffff00f",
  "4104004844f44f0204400000f0cccccfffffff6322620180c1ffffff000f4f00004fffffff00004f040f40",
  "222362ff2ff3722ff2800ff1140ff8400ff0ffffff000fff88cfff988ff8ffffff018ff02f6fff000fff00",
  "0ff0115ffb000ffff51ff1a88ff8g114/eabeef9999fb8c98e8c898e88a9ce8g12/9998e8d999f98f99f8b",
  "bfbfb889fef889fe8ffffff8f98ef8c9feaa898e8"]

/-- Packed bitset 28 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask28 : Nat := sunMask% [
  "g112/77g13/7666ff77f7g15/eeg10/e6e7f7e7ffffffffe7ff6fffeeefffffffe7f66fffefefe77fefffe",
  "e7ffeffefff666fff666fff7f7g13/eefefffefeff6ff6ff7ff7ff6e66effffffffeffeffef7fffff77f6e",
  "6ffffe766ffbfffbffbfffff9fd9bddfdfd99fd9ffffff9ddff9f9dfffdfffdfdfdfd9dfffdfffffffbbbf",
  "ffffffffbbfffbbbg17/dfff777b7f3ddffff953b7g13/9dbbfbffffffdbfbfb51f3735ff7ff3373f3f77f",
  "7ff17f73b3f3fb33bb7ffdg22/af8bcffffffffd9bdbffffffefdfffecfbdfbffbfbefebebffffffbddbff",
  "eddfcfaeefebbfefefffbbffeeffeg20/75f57ffffff777f7fffffffbfdff9ffffffbbffd97fff7377dfdf",
  "3b5fd3bbffdg13/777fffffdfdd77ff7fffeffbfffffb9fdffd8fceg14/afcef99fdfffbffffbffffffffc",
  "effafeefbffffff8ffeffag11/dffffdg10/75fffffff5ff5df7g16/ddfffdfdffdfdfffdf77ff7755ffdg",
  "11/7g19/7fff75ffffffffefffeeafffa7ab73f64f5f77fb7fffffffacfbf9feebffffffff6dff55f5efdg",
  "19/ee6b7bg12/66fffffdcef5662ff7e32af3ffffff55ffddffffffdddbf9fffffffafafb45eeddg18/533",
  "bdfe6g10/666ff7767effffcafdffbfffedcfcfaefbfffbbbfffffffffecafdbfcefffafbdde9dacdffefe",
  "ffffffffddfcfe9aafdaafaffafbaefffffffefffeffddffff737fbdddfdd9f17dff55fdfffffffffbfffd",
  "dffdf9fffdbdddfd9f7dfdfffffffdddfdf9fffd9f77ffbb7f7ffddffdg123/2ffbd74ffdffffff5b5ffff",
  "fffff8fcff9fffffffafffdd3dfff57ffff1b5ffdffffff4f3ff9aaeffbfbbfff465ffdeefffffddffb673",
  "ff7g12/751f57ffffffbffffbafdfffbefffbffffff75ffdf355fd3f4ffffacbfdfe67fffbfbfff66ff57f",
  "ffffffffbfffffffff34f4f864f4f5fff5fffffff8ecfffceeedfffffffe7e66377f7dfffffff8adf4f226",
  "a4g13/df5f556fff6ffffff37f3ff3fbfff9d5fffff1g10/9d9fff8dg16/7fdfff6f7fff801fff2f3fffb3",
  "fffba23ffffddffdfeg120/bfff999bfbbfdbfffdfbf9g18/9ffbf9dbfbf9dfdfffbbfbfbffffffddfffdf",
  "fffffbfbbffdfdfffffffff"]

/-- Packed bitset 29 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask29 : Nat := sunMask% [
  "g130/eg59/efffffffefffefffffffeg21/6fffff6fffff7g14/efffffeg17/eg11/efffffeffffffff7f7",
  "eg119/dg10/ddffffddg28/dffffbfffff35fffff3ffff3ffff7ffdff73g13/dg22/eg30/efffffffffbef",
  "fffbfffffffdffffedffffeffffbg13/eg23/7ffd7fffffff7g28/7ffff37fffdf7bfff3fbffdg13/77fff",
  "fffffdf77g16/dffffd8g47/bg11/8fffffeg16/dg10/7ffffffff5ff5df7g23/dffdfdfffff7ffff7g16/",
  "7g19/7fff7dg19/7ff7ff7ff5g31/7ffff7f7ffdg23/7g20/dg10/eg15/dg20/efffbfdfffdg18/dfffdg2",
  "0/eg16/efffefbefffffbg16/bffffffeffffebg20/efebg10/efffeg11/eg12/bddffdd9fffdffdffdg19",
  "/dffffbdffff9g12/ddffdf9fffd9g12/ddffdg126/bg12/5bg23/affffdfffff5g22/9eefffffbffff57f",
  "ffdeeg28/77ff7g13/efffffbefffbfffffffdffdf35fff3f4ffffecffdfffffffbg35/c6ff4f5fff5g43/",
  "caffcf62ff4g13/dfff5f6fff6g12/3fffffdd5g22/8dg16/7g12/7ffff2ffffff7ffffaefffffdfffdg12",
  "6/dfffffbg10/bg18/9ffff9fbfffbdfffffbbfffbffffffdffffdffffffbg17/"]

/-- Packed bitset 30 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask30 : Nat := sunMask% [
  "g113/7g16/7fffff7g16/eg11/6e7fff7ffffffffefff6fffffefffffffefffffffffefffffefffeg11/67",
  "6fff6e6fffff7g16/efffffeg11/7ff7ff6g12/effff7fffff7ff7g124/77ff7f7ffffffdf7g27/dffbfb5",
  "ff777fff7ff3ff3f3ff7f7fffff73ffffff3ffbg28/abg41/bfbfffffffffbffeg10/bg12/eg25/dfdg37/",
  "7ffff7ffdfdf3ffff3bg17/7f7fffffffddffffffffeg15/8fcg23/dfffbffffbffffffffceffbffefbg24",
  "/dg16/5g10/5dg28/dfdfffdf7ffff7ffffdg31/7fff77ffffffffefffefefffffaf7fff4f5f7fff7g15/e",
  "fffffffff6fffdfffffdg19/ef7f7g13/7g10/57f7ff7ff2ag35/afb6feeg23/bffeg11/6ffff77f7effff",
  "eg11/efffbffbg20/bffeffffffffeffag23/bfffffeffefbeg28/dfdd9f9fdg25/dfffdbdfdff9g23/bff",
  "ffffbfffffffffdg139/5g41/9g16/bffffffffbfffdg64/bg10/dffffff3g14/7fffffbg33/ef4f6f5fff",
  "7g43/efffefffff6g13/dfff7d7fff6g18/9g24/ag19/dfffffffffef7g15/ag10/dg128/9bfbbfdbg26/9",
  "ffbf9fffbfbffdfffbffbfbg20/bbffdg11/"]

/-- Packed bitset 31 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask31 : Nat := sunMask% [
  "g136/7g30/7g64/7fffff7fffff7g138/bg24/bffffbg40/7g13/dffffbffffffdg10/3ffffff7ffff3g11",
  "/3fffffbg34/dg31/bffffbfffffbffffffbg16/bbg39/57g10/7g24/97ffff3ffffdf7ffff3g18/7fffff",
  "ffffdf7g16/bfffffd9g17/bffffbg24/bffffbffffffdg22/dg22/5g37/7ffff7g64/7fffff5f7fff7g25",
  "/7fffffffffdg23/7g145/bg71/bg28/bffffdd9fffdfffffdg19/9ffffbdffff9g18/dffffbfffffbffff",
  "ffdfffdg139/7g11/bg47/bg51/5g35/dffffff3g28/dg23/dfbfff5fffff5fffffff9g41/7fffdg19/7g2",
  "3/dg17/9g41/7g11/bg143/bg10/dg23/9dffff9dfffffbffffbg18/bg17/"]

/-- Packed bitset 32 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask32 : Nat := sunMask% [
  "g113/7g22/7g30/7g62/77ffff7fffff7g27/7ff7ffffffff7g20/7ffffffff7f7g165/dffbfbdg14/bfbg",
  "11/bffffffbg33/dfffffffffdfdg19/bffbfbfffbfbffffffbffbg13/bbg37/5ff7ffffffff7g32/7ffdf",
  "ff3ffff3g18/7f7fffffffff7g16/bffdffd9fdg27/bffffbffffffffdfffbffffbg41/5g10/5g31/dffff",
  "f7ffff7g36/7fff77g14/bfffffff7fffdf5f7fff7g25/7fffffffffdg21/7f7g13/7g10/dg22/ddg52/dg",
  "27/dbg10/dfffbffbg34/dbg26/bffbffbfbbg16/dfffffbffbffdfdd9f9fdfffffdg19/dfffffdfdff9ff",
  "dfdg17/dbfffffbg137/bff7fffffffff7f7g53/3ffbbffffbffbfffff7g17/7ff7g52/dffffff3g28/77g",
  "20/dfffbf5f5g36/bffffdg15/7fdg19/7g10/7g12/dg43/dg17/3fffffffffbg139/dfffbg10/dg18/bff",
  "bf9dffbf9ffdfffbffbfbg20/bbg14/"]

/-- Packed bitset 33 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask33 : Nat := sunMask% [
  "g124/6ffff77fffff77g15/effffffeefff666fff7feg15/66effffffeff7ffffffeeefffffffefffffffe",
  "fff666fff666fff7f7g16/efffffeef7ff77ffff7ff7ff7g12/effff7ffff777f7f6feg115/9fdfffff37f",
  "3ffdfffdf5g27/9f9bfb5fd777ffd7f77ff3f3ffffffff7f73ffffff1ff37fff1f77g20/abd9ffffffdfdf",
  "dg16/bdg10/bfbffffff8ffbf8g11/abfefffffbbffafaffeg20/dfdfffffffff7f7g13/bfdfdfffffffff",
  "bf77ffdfd73ffff3g12/bfffff7f7fffff9fddffff5g114/dg10/5dffffffdfff7g17/dfdfffdf7ffff7ff",
  "ffd5g30/7fff777fffffbfefffffafffffaf7fff8f5f7fff5g15/efffffffdf6fffdfffefdg19/ef6f7f6f",
  "6fffffffff6fefffdffffd6f6ffeff2affffffffdffff7g12/afcaffffaafa4fcef5g20/3affaffbffffff",
  "ff2f2ff67f6ef6ffeg11/efffbff3ffff7g15/bffefffffeffefbaffffeg17/aaffaf737f2f2a7g27/dfdd",
  "9f17dbg22/dfdf9fdfff9fd9ffdfddg17/bff7ffb9f37ffffffddg122/3ff2ff0fffcfcffe5f5ff7g20/9f",
  "faffbffffffff69ffff7ffffffff2ff2afeffaffafff0f1g17/3ff6ff1f73g32/9ffag11/7fffff3ffffff",
  "ffbfffff7fffffbfffffbf77g24/af4e69g30/6fee6afffeedg14/ef6fffffff5fff7f9f5f7f6fef6effff",
  "ffffeffafffffd9fdff9g18/bg10/bffffffffcff76g13/6ffeffffff8fffffffdff5efcffeg122/9bfbbf",
  "baeaffdg21/9fdae8df9bf9ffdffcbffbfbg20/beef9fdfeeffdefe"]

/-- Packed bitset 34 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask34 : Nat := sunMask% [
  "g129/77fffff7g24/efff766fff7g18/efffffffeff7ffffffeeg20/676fff67efffff7g28/7fffff7ff7f",
  "f7g12/eg10/7ff7g119/dfffffff77f7ffffffdf5g27/dffbfbfff777fff7ff7ff3f3ffffffff7f73fffff",
  "f3ffbg28/effdffffffdg32/bfbffffff9ffbfbg11/bffefffffbbffeffffeg20/dfdg25/bfdfdffffffff",
  "fbff7ffdfdf3ffff3g18/7f7fffffffddg119/dg10/5fffffffdfff7g17/dfdfffdffffff7ffffd5g30/7f",
  "ff777fffffbfefffffefffffef7fffcfdf7fff5g15/eg19/dg19/ef6f7f6f6fffffffff7fefffdffffd7ff",
  "fffff7g27/efdbfffffbfbg26/3bffeg11/6ffff67f7ffeffeg11/efffbffbg20/bg13/bbffffeg17/abff",
  "effbffefeg29/dfdd9f17dg23/dfdfffdffffffbffdfddg17/bff7ffbbff7ffffffddg122/7ff7ffffffcf",
  "cfff5g31/bffffffff6bffff7ffffffffeff3fffffbffbfffdg64/ag11/7fffff3ffffffffbfffff7fffff",
  "bg35/5f7g33/efeafffffdg14/ef6g17/7fffef6effffffffeffefffffdffdg21/bg10/bffffffffcff7g1",
  "4/6fffffffffag10/dg128/dfffbffbeg25/9ffbf8ffbbfbffdfffbffbfbg20/bfffdfffeffffffe"]

/-- Packed bitset 35 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask35 : Nat := sunMask% [
  "g160/eeg28/efffffffefffffffffeeg16/efffffffff67eg29/eg10/7g18/efffffffff7fff7f6feg247/",
  "dg58/bffefffffbbffafeffeg48/bfdg17/dg27/7f7fffffdffdg119/dg18/dg21/dfdfffdg11/d5g30/7f",
  "fff77fffffbg19/cfdf7fffdg15/eg19/dg19/ef6fff6fefffffffff7g10/dg36/bg37/3fffag11/2ffff6",
  "7f7ff7g18/bff3g20/bg19/eg17/afffafffffefeg33/9f17dbg22/dfdfdg11/dfddg17/bff7ffb9f77fff",
  "ffffdg132/efcffedg25/dffeg11/6g14/eff3afeffaffafff1f5g20/eg38/dffeg26/bfffff7g41/5ff9g",
  "41/dg14/eg17/5ffffffffeffffffffeffeffffffffdff9g18/bg19/cff7g14/6fffffffff8g10/7ffdg12",
  "9/bfffeag26/dffdffffffffdg29/bfff9fffeeffdffe"]

/-- Packed bitset 36 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask36 : Nat := sunMask% [
  "g136/7g30/7g68/7fffff7g30/7ffffffff7g20/7ffff7fff7f7g119/dg17/dg30/bfbffffffffdffffffb",
  "fbg11/bffffffbg43/dfdg16/bdg10/bfbffffffbffbf9g11/bbg49/7g29/bff7ffdfff3ffff3g12/bffff",
  "f7f7g128/dg40/dfdg10/7ffffddg30/7fff77g14/bg11/df5f7fff5g35/dg21/7f7g13/7g10/d7f7g71/7",
  "g15/7f7ff77f7g21/bff3g20/bg13/bbg22/bfffbffbff3f3b7g31/9f17dg23/dfdfffffffbffbffdfddg1",
  "7/bff7ffb9fb7g133/3g12/7f7g29/bg23/7ff3bffffbffbfffff7g17/7ff7g59/3ffffffffbfffff7g13/",
  "77g24/bf5f7g35/7bfffffdg53/bffffff9g23/bg19/dfff7g13/7fffffffff9g143/bfbbffffdg21/bffb",
  "f9ffbbfbffdfffbffbfbg20/bg15/"]

/-- Packed bitset 37 in the quad geo1r00pos z certificate. -/
noncomputable def certificateQuadGeo1R00PosZMask37 : Nat := sunMask% [
  "g226/efffffffffefeg59/eg15/efeg135/dg41/dffffffbfbg11/bffffffbg43/dfdg16/bdg19/bffbf9g",
  "11/bffeg63/bfdg17/dfffbffffbg12/bg136/dg40/dfdg15/ddg50/bg11/8fdfffffdg33/efdg25/efeff",
  "fffffffefeffffffffdfffffeg68/bg20/eg24/bffbg20/bg19/eg17/bfffaffbffefeg33/9f9fdbg22/df",
  "dg15/ddg17/bfffffb9fbg141/efeffeg41/eg14/affbafeffaffag26/eg41/eg17/bffffffffbg50/bg92",
  "/effbffffffffdff9g18/bg19/dg17/efffffffff8g11/efeg129/bfffeag29/dg11/dg28/efffffeeffff",
  "ff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R00PosZMask0
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R00PosZMask1
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := (sunMask% ["g2160/"])
private noncomputable def m7 : Nat := certificateQuadGeo1R00PosZMask2
private noncomputable def m8 : Nat := certificateQuadGeo1R00PosZMask3
private noncomputable def m9 : Nat := certificateQuadGeo1R00PosZMask4
private noncomputable def m10 : Nat := (sunMask% ["g2160/"])
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := certificateQuadGeo1R00PosZMask5
private noncomputable def m13 : Nat := certificateQuadGeo1R00PosZMask6
private noncomputable def m14 : Nat := certificateQuadGeo1R00PosZMask7
private noncomputable def m14c0 : Nat := certificateQuadGeo1R00PosZMask8
private noncomputable def m15 : Nat := (sunMask% ["g2160/"])
private noncomputable def m16 : Nat := (sunMask% ["g2160/"])
private noncomputable def m17 : Nat := certificateQuadGeo1R00PosZMask9
private noncomputable def m18 : Nat := certificateQuadGeo1R00PosZMask10
private noncomputable def m19 : Nat := certificateQuadGeo1R00PosZMask11
private noncomputable def m20 : Nat := certificateQuadGeo1R00PosZMask12
private noncomputable def m21 : Nat := certificateQuadGeo1R00PosZMask13
private noncomputable def m22 : Nat := certificateQuadGeo1R00PosZMask14
private noncomputable def m23 : Nat := certificateQuadGeo1R00PosZMask15
private noncomputable def m24 : Nat := certificateQuadGeo1R00PosZMask16
private noncomputable def m25 : Nat := certificateQuadGeo1R00PosZMask17
private noncomputable def m26 : Nat := certificateQuadGeo1R00PosZMask18
private noncomputable def m27 : Nat := certificateQuadGeo1R00PosZMask19
private noncomputable def m28 : Nat := certificateQuadGeo1R00PosZMask20
private noncomputable def m29 : Nat := certificateQuadGeo1R00PosZMask21
private noncomputable def m30 : Nat := certificateQuadGeo1R00PosZMask22
private noncomputable def m31 : Nat := (sunMask% ["g2160/"])
private noncomputable def m32 : Nat := (sunMask% ["g2160/"])
private noncomputable def m33 : Nat := certificateQuadGeo1R00PosZMask23
private noncomputable def m34 : Nat := certificateQuadGeo1R00PosZMask24
private noncomputable def m35 : Nat := certificateQuadGeo1R00PosZMask25
private noncomputable def m36 : Nat := (sunMask% ["g2160/"])
private noncomputable def m37 : Nat := (sunMask% ["g2160/"])
private noncomputable def m38 : Nat := (sunMask% ["g2160/"])
private noncomputable def m39 : Nat := (sunMask% ["g2160/"])
private noncomputable def m40 : Nat := certificateQuadGeo1R00PosZMask26
private noncomputable def m40c0 : Nat := certificateQuadGeo1R00PosZMask27
private noncomputable def m41 : Nat := certificateQuadGeo1R00PosZMask28
private noncomputable def m42 : Nat := certificateQuadGeo1R00PosZMask29
private noncomputable def m43 : Nat := certificateQuadGeo1R00PosZMask30
private noncomputable def m44 : Nat := certificateQuadGeo1R00PosZMask31
private noncomputable def m45 : Nat := certificateQuadGeo1R00PosZMask32
private noncomputable def m46 : Nat := certificateQuadGeo1R00PosZMask33
private noncomputable def m47 : Nat := certificateQuadGeo1R00PosZMask34
private noncomputable def m48 : Nat := certificateQuadGeo1R00PosZMask35
private noncomputable def m49 : Nat := certificateQuadGeo1R00PosZMask36
private noncomputable def m50 : Nat := certificateQuadGeo1R00PosZMask37
private noncomputable def m51 : Nat := (sunMask% ["g2160/"])
private noncomputable def m52 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [28, 13520, 25156, 18676, 30729, 66, 54179, 92223, 5589, 97290, 77907, 78111, 31252, 13905,
    97298, 94632, 97323, 97331, 97346, 76503, 19606, 5711, 97368, 72034, 97384, 33572, 97404, 591,
    76576, 97416, 25810, 97425, 6300, 537, 479, 39261, 97454, 76682, 14306, 6780, 6731, 67796,
    76697, 90790, 97458, 97484, 97491, 86149, 97509, 34559, 78875, 97530, 97551, 995, 97559,
    70735, 97569, 785, 17380, 13946, 97599, 77169, 76878, 1097, 67594, 97606, 94694, 97629, 39694,
    97634, 62423, 66026, 6511, 14408, 97658, 942, 96942, 97674, 1301, 72211, 33277, 76861, 1109,
    79033, 1225, 50371, 1042, 39136, 97691, 50958, 14232, 81190, 76762, 2342, 95670, 2373, 97701,
    67743, 1796, 97723, 1817, 50491, 97729, 97752, 97775, 1512, 97779, 26501, 32535, 97796, 24732,
    97812, 97836, 30387, 97844, 8921, 21022, 68168, 97871, 97884, 97894, 49549, 97912, 97923,
    1438, 18971, 26179, 97946, 1714, 97967, 97970, 56406, 7299, 95689, 97998, 26563, 98005, 1754,
    98019, 98043, 98051, 98074, 40186, 98090, 35803, 98111, 53264, 24443, 35180, 47349, 80769,
    18981, 72796, 98114, 98140, 81271, 98153, 18115, 98168, 98180, 85053, 98196, 98210, 77063,
    98232, 98252, 98262, 73384, 66245, 42152, 51452, 80811, 98272, 98298, 98305, 50510, 98321,
    64212, 98340, 98353, 98377, 98389, 98412, 98430, 98437, 98457, 27306, 9421, 9601, 98474,
    98480, 51967, 2968, 98506, 98524, 8938, 98536, 73640, 3282, 24067, 42069, 61395, 57021, 81690,
    98553, 98561, 98589, 98594, 98610, 98628, 2426, 72390, 98650, 7398, 81941, 32066, 98661,
    98684, 68531, 32501, 98701, 98705, 98733, 32664, 66419, 57165, 2744, 98746, 35577, 98765,
    98783, 98795, 98805, 98828, 98840, 98853, 98868, 15421, 98890, 98900, 98925, 61545, 63764,
    98934, 68122, 98955, 96922, 36278, 22065, 22195, 98969, 77527, 7191, 98982, 27052, 17868,
    98994, 99013, 99025, 99041, 8669, 99059, 99074, 99093, 99115, 80330, 72982, 99133, 99150,
    99166, 99177, 99195, 99210, 99227, 99247, 99248, 99271, 9989, 99283, 99301, 27772, 3536,
    99318, 99341, 99351, 3672, 93372, 99370, 99387, 83001, 99392, 64802, 99423, 99429, 99448,
    99462, 99475, 99493, 99518, 10200, 99529, 99540, 99552, 99576, 99584, 99606, 99630, 99633,
    99649, 99679, 99682, 99702, 99724, 67508, 99733, 99749, 86736, 93861, 99774, 83457, 99782,
    99798, 33096, 99811, 80436, 99832, 99855, 86330, 99857, 99882, 86926, 99889, 99912, 99923,
    80616, 99936, 4666, 99956, 99977, 99988, 79702, 100010, 37075, 100020, 100042, 4847, 94079,
    4863, 100051, 100071, 100094, 94099, 100102, 100123, 80456, 100129, 94115, 100155, 100173,
    100179, 100205, 89017, 16479, 100212, 100225, 100241, 100268, 100279, 100296, 100312, 44661,
    16565, 96603, 100332, 100343, 100359, 100376, 100397, 5286, 16608, 100413, 100416, 100438,
    100463, 100469, 100490, 18532, 100508, 16653, 58894, 100522, 100528, 100549, 100567, 75646,
    100589, 96121, 100596, 100610, 5372, 100629, 100655, 100671, 100682, 100696, 89527, 100706,
    100725, 100741, 75886, 100757, 100780, 77727, 100795, 100805, 100816, 100840, 100852, 100872,
    31428, 100885, 100897, 100912, 100932, 100959, 100968, 100982, 101007, 101009, 101032, 101052,
    101056, 101087, 101102, 101109, 101132, 101144, 71373, 101163, 45928, 29670, 101181, 101189]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, 1, 2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [5494]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5494]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [32678, 31239, 13648, 67575, 71886, 60440, 25487, 13694, 19409, 32592, 264, 61010, 181, 101215,
    55710, 62772, 61857, 81173, 29757, 76494, 33707, 231, 31665, 68516, 76516, 33732, 61104,
    14095, 101228, 101243, 90900, 71953, 55875, 101256, 101272, 101288, 101305, 101322, 101342,
    34740, 101356, 67429, 31833, 101370, 101385, 353, 18935, 6081, 101406, 50537, 101416, 101427,
    101444, 19048, 61890, 67787, 67774, 30741, 101461, 67685, 101484, 72298, 1036, 101503, 63006,
    32627, 33261, 18738, 46535, 30107, 18871, 6050, 18826, 34567, 17459, 96552, 62924, 81618,
    1237, 1078, 23550, 30800, 62989, 49314, 101518, 101527, 31912, 6068, 34531, 101547, 56185,
    22673, 101559, 92642, 80305, 101576, 101599, 101603, 101631, 26525, 19023, 69058, 8147,
    101633, 101661, 61305, 34712, 39109, 31795, 60481, 23576, 60674, 61145, 5966, 81724, 95277,
    50468, 101668, 63242, 14579, 101690, 101703, 61979, 101720, 79287, 101728, 72535, 101754,
    26407, 62005, 101772, 26450, 31773, 101783, 67659, 101805, 72651, 18129, 35860, 68809, 101821,
    30230, 101834, 80346, 101852, 95357, 101860, 101872, 101900, 101917, 101925, 101940, 64289,
    47628, 101967, 69360, 101981, 19153, 87073, 95228, 81645, 6751, 46478, 54063, 50939, 80539,
    30846, 101988, 102011, 102027, 96128, 102045, 102050, 32740, 102072, 96321, 102094, 2445,
    34857, 102098, 2467, 81209, 94759, 35167, 34899, 102115, 102131, 102157, 32060, 102160,
    102181, 32778, 102201, 102213, 70814, 95818, 35483, 35496, 102229, 102248, 102256, 102277,
    15294, 102288, 2816, 94810, 64123, 68064, 102307, 77132, 92760, 64152, 77450, 102325, 102351,
    102365, 18293, 102371, 102399, 102415, 102420, 102436, 102454, 85232, 102469, 102485, 66528,
    102508, 68597, 26944, 48075, 41570, 67481, 102523, 23130, 102532, 102556, 102569, 102579,
    69814, 102600, 55161, 102616, 102629, 102653, 64782, 102670, 102674, 102695, 102713, 102733,
    102744, 102767, 66750, 3849, 102768, 102784, 102806, 102822, 102836, 102855, 102870, 102888,
    28622, 102897, 102922, 102929, 102958, 77675, 5126, 11981, 102967, 53962, 102984, 102998,
    103013, 28970, 24950, 103024, 103040, 103067, 103079, 103099, 70339, 103116, 103123, 103147,
    103166, 103177, 103186, 103206, 103230, 70561, 103240, 103262, 29649, 103264]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, 3, 4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [5494]
private theorem eq5 : m4 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [5494]
private theorem eq6 : m4 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [45985, 33661, 55386, 25147, 31554, 5536, 31489, 17327, 31539, 59548, 13805, 103291, 50800,
    103299, 23964, 50307, 70771, 67666, 61240, 38756, 23714, 103321, 61798, 103333, 103344,
    103374, 46299, 974, 46790, 49778, 103379, 27367, 19091, 103406, 46962, 103415, 56508, 103429,
    60082, 103450, 103457, 103482, 103496, 103509, 59403]
private theorem eq7 : m4 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [45985, 33661, 60693, 31539, 153, 103291, 38756, 50800, 23714, 67666, 103321, 90755, 34415,
    70771, 86999, 61240, 92363, 39123, 77874, 103526, 61798, 40866, 90704, 34463, 974, 50422,
    25231, 91660, 49778, 103379, 27367, 19091, 103406, 68824, 24465, 103544, 50608, 60082, 103567,
    103582, 57872, 103597, 103457, 103482, 103607, 103630, 103509, 38611]
private theorem eq8 : m4 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [18715, 52478, 67575, 38756, 18734, 103299, 25487, 76494, 55710, 19409, 101215, 264, 17332,
    80193, 71980, 61857, 153, 50800, 231, 29757, 33888, 101342, 90755, 103640, 103652, 103675,
    72298, 96552, 23576, 103685, 34693, 17459, 103704, 18952, 34740, 67787, 24375, 101322, 90900,
    101444, 13967, 6081, 101416, 15548, 103714, 46535, 62979, 67632, 95239, 30741, 103731, 67685,
    103747, 101370, 14422, 90805, 71953, 34712, 30107, 33286, 5966, 103291, 101243, 50441, 18871,
    827, 55470, 25845, 96752, 1147, 101385, 23550, 62914, 71539, 81236, 103526, 72535, 101633,
    34415, 103774, 38927, 54678, 101547, 25231, 77874, 91660, 101701, 7563, 35096, 80744, 103778,
    77217, 72750, 77025, 103802, 70814, 101821, 101852, 96376, 30088, 22370, 23130, 103809, 27529,
    95224, 913, 55804, 14143, 46478, 34514, 81724, 95277, 14981, 22673, 63242, 91606, 92534, 1389,
    7608, 7291, 103833, 26407, 102131, 19091, 103853, 35831, 80784, 31773, 26660, 35860, 72663,
    73759, 66488, 95357, 101860, 92924, 103544, 102351, 79525, 8147, 47628, 93004, 101981, 63730,
    103863, 103878, 103898, 103911, 24805, 93033, 96586, 77499, 71430, 1017, 54063, 80539, 72311,
    102009, 32740, 103932, 102094, 81209, 101728, 103946, 103965, 103398, 46950, 24465, 103977,
    81335, 26738, 103988, 85166, 96574, 68561, 30230, 102277, 92724, 94810, 73002, 92760, 104011,
    73529, 92952, 19023, 101872, 73549, 73855, 85232, 101967, 40866, 104026, 102508, 42012, 36591,
    66599, 104045, 3478, 102569, 104058, 104064, 104082, 104101, 104125, 102744, 103582, 23137,
    57863, 104140, 104149, 43776, 80901, 102768, 102786, 102806, 104171, 102822, 104182, 28517,
    104200, 74504, 93965, 103457, 102929, 4643, 104221, 104224, 104245, 44138, 97268, 104260,
    104272, 5062, 104297, 44709, 104304, 90447, 75580, 103040, 103067, 104331, 24982, 104346,
    104355, 104369, 104389, 104415, 5430, 104426, 75842, 104434, 75902, 104452, 103123, 65443,
    104475, 104492, 103630, 13197, 103230, 104507, 104527, 104535, 104544, 103264]
private theorem eq9 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, 1, 4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [5494]
private theorem eq10 : m9 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5494]
private theorem eq11 : m9 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [45985, 33661, 32678, 31239, 13648, 60440, 60693, 61104, 61010, 32592, 31665, 76516, 23714,
    55875, 50537, 33784, 101288, 61890, 181, 34567, 1036, 101503, 32627, 910, 101427, 103333,
    33732, 46162, 6751, 62385, 101925, 19153, 87073, 35673, 2312, 101527, 31912, 61305, 34531,
    30814, 17734, 56185, 67810, 104564, 49778, 27369, 62005, 32060, 72651, 26525, 101900, 102399,
    69058, 93150, 102485, 66528, 68597, 30866, 104585, 3849, 102855, 102870, 102922, 103099,
    103166, 103177, 104606, 104619]
private theorem eq12 : m9 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [60440, 32592, 62772, 31665, 13779, 80633, 59548, 76431, 21554, 52499, 76838, 33784, 81672,
    34144, 657, 46162, 104635, 23714, 71910, 39109, 55875, 653, 910, 22443, 101503, 78090, 18858,
    91326, 5974, 1591, 104652, 510, 32627, 96730, 6969, 61890, 52492, 49269, 6751, 34582, 17734,
    32703, 47199, 57304, 103333, 27289, 1236, 34330, 53098, 34531, 34763, 39031, 6756, 62385,
    77901, 104660, 63122, 7246, 32818, 27369, 56642, 62005, 101772, 104687, 34972, 18268, 49917,
    96088, 57208, 104692, 104710, 104723, 104747, 35673, 55454, 33246, 30846, 94721, 102053,
    96960, 104763, 79273, 104770, 104786, 57054, 102115, 104804, 68819, 77283, 9598, 36136, 80346,
    104826, 47550, 95846, 102399, 101940, 93150, 68597, 42208, 30866, 67481, 73934, 64871, 104832,
    104856, 27999, 95996, 104877, 104892, 74398, 104902, 102855, 104917, 28560, 102922, 104943,
    104945, 104962, 104987, 104997, 105020, 105033, 105052, 16501, 105056, 105075, 102998, 105100,
    105108, 103177, 105128, 70566, 105137, 79981, 104619]
private theorem eq13 : m9 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [25146, 25158, 94622, 84, 77907, 80633, 50800, 94632, 25487, 76494, 21554, 5806, 21549, 5711,
    13809, 31584, 55750, 72010, 289, 76553, 341, 33890, 71910, 76511, 77856, 34693, 913, 13946,
    76838, 55454, 76861, 1017, 77169, 827, 55470, 13967, 25845, 1109, 81724, 78113, 80672, 18858,
    22443, 54678, 13970, 91326, 67632, 72311, 90790, 81493, 34415, 53098, 24375, 1591, 50958,
    97454, 14185, 14422, 19913, 928, 35013, 17734, 14514, 105158, 39807, 72028, 103747, 85003,
    6969, 90805, 50441, 25215, 1274, 76760, 33246, 14344, 424, 103652, 17479, 34618, 72342, 77901,
    76607, 95224, 95239, 105177, 94681, 94653, 31808, 95249, 78860, 22172, 67602, 14306, 76563,
    97368, 24239, 101288, 22494, 46380, 78875, 15548, 657, 5974, 90755, 105188, 94694, 76697,
    78090, 105206, 25911, 105221, 103693, 103704, 600, 95444, 34559, 71539, 105245, 46478, 78160,
    78151, 105250, 1651, 29961, 40617, 76981, 26407, 22468, 103398, 77261, 77025, 76822, 68819,
    98234, 92500, 87301, 91606, 105272, 1389, 7246, 105291, 97923, 76804, 98005, 90482, 81209,
    30152, 101728, 72535, 77217, 105298, 103845, 105319, 105339, 32066, 105349, 105362, 77046,
    26660, 98198, 98210, 77063, 105387, 46790, 94740, 7531, 2340, 105402, 96887, 97894, 14595,
    63122, 105423, 105433, 21759, 7608, 98589, 102053, 103932, 34827, 7299, 1771, 79273, 96689,
    105444, 7398, 102115, 7435, 77244, 53264, 80784, 72615, 77277, 32900, 98140, 105460, 105483,
    77283, 72665, 105490, 99013, 9513, 105505, 15231, 82181, 78404, 78207, 81300, 72922, 95746,
    77375, 105531, 17899, 77429, 80815, 73002, 105549, 104011, 73531, 105566, 90217, 105580,
    57243, 105588, 15012, 105607, 105628, 1463, 98628, 26563, 80314, 105646, 20271, 72853, 81290,
    105659, 69121, 80007, 78395, 91666, 73664, 77318, 46714, 95765, 54905, 9141, 79374, 27132,
    20316, 105679, 105690, 9598, 105709, 93099, 87061, 105724, 27216, 51470, 105736, 2863, 105755,
    8136, 3216, 73496, 79510, 98818, 98321, 49924, 97802, 105761, 105781, 63730, 104026, 80585,
    61820, 9421, 80731, 73058, 30866, 8921, 105799, 77515, 54450, 77527, 105820, 105827, 105853,
    40729, 77356, 78221, 105858, 105877, 35388, 2657, 105889, 1996, 54770, 63982, 85166, 36536,
    42170, 2190, 85067, 105916, 105920, 80826, 92943, 73474, 105945, 92952, 79525, 95846, 8147,
    105952, 97812, 98890, 15929, 98457, 79575, 42233, 41595, 98524, 98536, 23130, 21690, 78488,
    82070, 2553, 2020, 105976, 73765, 105986, 106004, 106016, 77454, 30088, 98480, 52587, 8938,
    106040, 9669, 21795, 93179, 95366, 106050, 106073, 106092, 106108, 106120, 106130, 106146,
    3318, 97111, 27544, 27561, 94903, 91789, 3377, 82820, 106164, 93284, 106185, 106207, 106215,
    106229, 3478, 104064, 106250, 71462, 104082, 106267, 106284, 106293, 106304, 106322, 99351,
    106336, 106367, 3688, 106371, 71472, 3739, 106399, 106409, 106422, 106432, 106461, 106475,
    106486, 106500, 106527, 106533, 95414, 106544, 106570, 106591, 106592, 106617, 106628, 93515,
    106647, 106657, 3876, 106676, 106695, 85986, 106711, 106725, 106747, 106757, 106772, 106788,
    106812, 106819, 106840, 106848, 106874, 106882, 106897, 106918, 106933, 55627, 78523, 106944,
    58009, 74069, 106975, 74124, 106981, 107007, 107018, 107029, 80597, 78038, 77578, 104149,
    107041, 107062, 107083, 95434, 28517, 104200, 107096, 107118, 107121, 107151, 16404, 107167,
    107180]
private theorem eq14c0 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [107184, 107212, 80616, 99936, 104943, 107231, 83662, 77626, 104972, 4785, 107241, 100042,
    107261, 107270, 104997, 100094, 74772, 80456, 107288, 92086, 96185, 107304, 90379, 107312,
    89064, 80976, 107341, 75011, 107355, 107369, 107384, 107406, 107410, 107435, 107455, 107469,
    107472, 107497, 81003, 107510, 107520, 107550, 107554, 107568, 107596, 92020, 107604, 107624,
    100212, 107637, 107657, 5091, 81055, 58737, 100296, 23212, 81394, 16565, 107668, 107691,
    107696, 107717, 107741, 107750, 81059, 107761, 28947, 12154, 107790, 107797, 107822, 107832,
    18554, 107852, 75580, 104331, 107862, 107876, 107902, 12272, 24982, 107914, 107920, 5372,
    104365, 107947, 104397, 100706, 29191, 107953, 81595, 84287, 84293, 75842, 75886, 77727,
    50783, 107976, 107995, 81107, 79811, 68301, 65083, 108010, 108030, 108047, 108055, 108079,
    108091, 108111, 108112, 108137, 66823, 108155, 108175, 108188, 108199, 108222, 108239, 85494,
    108244, 108269, 16782, 108287, 108291, 108315, 81158, 108333, 33554, 89717, 108339, 81431,
    108362, 108373, 108388, 108412, 108430, 108436, 108458, 77803, 84725, 108468, 108484, 108509,
    108513, 105128, 108542, 108554, 108574, 108577, 108600, 108617, 84847, 104507, 108636, 108641,
    108670, 45798, 16974, 108683, 108701, 84864, 105137, 108709, 108729, 108740, 108753, 108777,
    101132, 108785, 108807, 108822, 84944, 108837]
private theorem eq14c450 : m14c0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, -1, 2) (1, 1, 0) (c14c0
  ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [5494]
private theorem eq15 : m14 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [5494]
private theorem eq16 : m14 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [17161, 17079, 55387, 55399, 18676, 153, 38815, 54179, 33784, 38756, 19409, 52499, 17231, 76431,
    97290, 29757, 5589, 55710, 103675, 103299, 46162, 13779, 97331, 77927, 18734, 49253, 264,
    84980, 33286, 17332, 84964, 1097, 1225, 76705, 66026, 97484, 90538, 1147, 23550, 49666, 72034,
    34185, 55996, 97384, 104652, 103291, 108849, 231, 6910, 21989, 101370, 103714, 14232, 38927,
    54574, 591, 81654, 25810, 6300, 96752, 46647, 97517, 81190, 34463, 62423, 77884, 108873,
    85981, 13996, 90026, 108894, 108907, 96542, 81236, 97530, 910, 33277, 103774, 54063, 33216,
    101228, 76629, 72261, 87284, 108918, 52622, 27369, 34330, 1065, 70735, 108941, 108953, 537,
    30741, 103640, 653, 97569, 62053, 97944, 55566, 80773, 103802, 81271, 81641, 34488, 76878,
    55972, 65938, 20491, 108960, 94721, 14551, 108987, 102009, 1714, 56406, 104763, 80758, 98061,
    108998, 104770, 103946, 81256, 46950, 40666, 72759, 109021, 109024, 72889, 93060, 96376,
    15366, 109054, 54654, 1236, 17380, 25231, 1613, 22673, 92536, 78948, 81688, 98561, 92566,
    97967, 98610, 57304, 98648, 56259, 1524, 57054, 35180, 109059, 34972, 103977, 66159, 52849,
    77296, 109085, 36369, 15263, 109093, 95318, 26714, 92878, 81335, 32664, 109110, 98272, 31132,
    66488, 95357, 92924, 109128, 26501, 103339, 109141, 102371, 80569, 73549, 47628, 103863,
    103878, 42208, 97844, 109164, 104747, 2968, 98506, 77499, 9452, 35671, 35708, 72211, 109173,
    59881, 95689, 109191, 72796, 90106, 62711, 35918, 109212, 71609, 109217, 109241, 109248,
    80022, 109269, 42127, 109284, 109297, 56891, 36136, 36185, 2797, 24499, 109325, 101852,
    109328, 97244, 90201, 98832, 98853, 93150, 93004, 27306, 77482, 9601, 103898, 20982, 36599,
    53627, 91712, 93033, 73640, 109357, 109374, 109381, 109404, 42263, 109411, 94890, 109433,
    87876, 109452, 71632, 97127, 27695, 68217, 109470, 109480, 3720, 99448, 109498, 109504,
    109532, 102744, 109544, 109558, 95715, 77546, 48388, 36711, 109583, 109595, 81758, 109612,
    109621, 109632, 99782, 102768, 99811, 104171, 109663, 99832, 86330, 109671, 103457, 109682,
    99923, 109710, 37085, 100020, 100051, 80938, 109720, 109737, 109745, 109773, 109785, 109796,
    58504, 105033, 104272, 109819, 109838, 100312, 105056, 109846, 5286, 109859, 109873, 109888,
    103067, 109911, 109932, 109950, 85413, 109965, 109981, 109985, 100682, 110014, 110029, 110034,
    38330, 110048, 59134, 110067, 23348, 103164, 110084, 110101, 110121, 76312, 85548, 110129,
    101087, 104544, 79981, 101163]
private theorem eq17 : m14 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, -1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [9, 45, 28, 13520, 5567, 52478, 101215, 166, 18715, 30729, 19606, 76516, 110156, 13905, 55665,
    78111, 19544, 90474, 110162, 716, 92223, 24174, 215, 31252, 81809, 67774, 6081, 110178,
    110196, 104635, 52492, 18871, 72298, 19736, 1301, 23576, 25700, 1703, 102072, 68122, 73934,
    68168, 49269, 92320, 55804, 97634, 97551, 1003, 97559, 67594, 79033, 34582, 5966, 6756, 32703,
    76576, 68707, 67743, 110215, 98594, 2426, 76900, 1730, 1754, 1796, 79286, 97721, 14735, 73384,
    2089, 2824, 99115, 9399, 2917, 104723, 2990, 99679, 110228, 10402, 4742, 74830, 5109, 110252,
    110260, 100596, 110285]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [9, 45, 5526, 17128, 5640, 52478, 5615, 18715, 110156, 97323, 166, 49301, 55665, 24174, 46180,
    13905, 97298, 5761, 76516, 110300, 85628, 53223, 67774, 110172, 19544, 71953, 17460, 31252,
    17428, 71942, 21609, 14490, 81809, 17987, 6228, 110317, 110211, 19464, 34416, 72298, 76883,
    32703, 68707, 1703, 76798, 14690, 110333, 1542, 15726, 20681, 215, 52492, 19497, 39694, 92320,
    55804, 18871, 97559, 6017, 72195, 110178, 25700, 76576, 94668, 91575, 72242, 110349, 1730,
    96960, 76961, 14735, 73189, 53384, 47446, 110360, 77077, 9561, 61941, 2089, 32180, 77971,
    22394, 82698, 9785, 110372, 16135, 10402, 110397, 74431, 4742, 110415, 94222, 37805, 110421,
    110252, 110260, 110285, 110436]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [28, 13520, 5526, 17128, 97323, 110450, 61857, 13905, 78111, 97354, 81672, 19606, 67685, 34712,
    97298, 18871, 72298, 66065, 17987, 72372, 22646, 23576, 35030, 18840, 34144, 78135, 52492,
    39694, 34416, 97551, 49479, 67787, 97666, 6081, 70739, 101416, 96730, 86999, 103833, 98474,
    104723, 31252, 97691, 49269, 46537, 97634, 97559, 1038, 67598, 1301, 19647, 110479, 55875,
    46504, 104635, 101385, 47199, 56642, 101772, 47349, 40319, 110494, 68122, 86838, 71430, 68168,
    55804, 25597, 14143, 5966, 39136, 80537, 6756, 62385, 14981, 92605, 22048, 92379, 110215,
    96960, 97721, 98661, 14759, 36086, 73370, 42152, 99115, 92251, 47550, 96088, 101872, 98353,
    110497, 30387, 61545, 66599, 110521, 27336, 2310, 110533, 110549, 99679, 10402, 43776, 102922,
    104945, 104224, 44138, 100129, 110415, 44661, 104304, 18532, 48853, 100528, 100596, 110570,
    110587, 89912, 110600, 103262, 76399]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [45, 5526, 17128, 49301, 110450, 81618, 33801, 110621, 33924, 110172, 76516, 38830, 46180,
    78111, 17428, 81672, 23576, 49230, 24174, 97298, 71950, 66065, 80668, 23737, 34416, 22646,
    52820, 38879, 19544, 49479, 17987, 5966, 6159, 70739, 17768, 52492, 19464, 34712, 53223,
    46323, 6228, 46569, 60452, 62385, 80692, 66119, 110215, 1542, 19497, 35030, 22458, 46504,
    72229, 96730, 78135, 87338, 76798, 14690, 97721, 46931, 72420, 101772, 52667, 81995, 40319,
    110360, 61913, 92251, 110521, 50840, 14490, 92320, 14143, 97559, 19647, 80537, 95277, 94668,
    91575, 72242, 34144, 92605, 110634, 7635, 40167, 96960, 79286, 110649, 40226, 35829, 15726,
    73189, 81739, 77339, 47446, 110668, 110680, 86772, 77971, 73042, 42061, 27336, 86838, 110694,
    110533, 110704, 110734, 16135, 93465, 10323, 10402, 110744, 74431, 104945, 110415, 94222,
    5121, 110285, 76032, 71336, 38560, 81607, 76399]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [45, 17161, 13538, 17128, 55387, 5526, 17079, 55399, 52470, 33784, 76431, 71950, 38756, 17428,
    92221, 49301, 55710, 78111, 77927, 19497, 19544, 13779, 110172, 17231, 52499, 76516, 24174,
    5589, 46180, 49230, 52492, 71953, 23737, 49666, 33572, 46162, 66065, 62677, 34185, 78135,
    50840, 46323, 6910, 21989, 85981, 72229, 1147, 80692, 81236, 80668, 110759, 34416, 22646,
    94668, 14116, 1038, 6228, 76629, 72147, 17768, 14490, 81641, 77884, 24202, 46647, 81504,
    81190, 1236, 19736, 53223, 17987, 39072, 80537, 108941, 46569, 91575, 72242, 110211, 18108,
    80773, 19464, 46437, 24351, 34330, 17460, 6017, 72195, 13996, 81218, 14551, 1668, 87338,
    110771, 66119, 108918, 72523, 104763, 14694, 52622, 76961, 40666, 52667, 81995, 72684, 92251,
    42012, 77482, 9601, 110789, 55972, 65938, 101228, 102009, 81688, 3031, 79286, 103946, 79354,
    72420, 18115, 17869, 77300, 15726, 73189, 35918, 82173, 36369, 53384, 109024, 71609, 110812,
    20298, 110360, 95318, 26714, 110823, 81335, 2046, 15805, 109297, 73361, 47944, 32180, 77971,
    73042, 36599, 27336, 9452, 35671, 17934, 54654, 49317, 72221, 79174, 94721, 92536, 49548,
    109173, 97959, 96960, 80758, 76943, 56259, 27369, 94775, 46950, 72796, 77339, 110834, 109241,
    47446, 110860, 80022, 95809, 56891, 20371, 47903, 9275, 109328, 15348, 95357, 91712, 93033,
    73640, 63828, 22394, 82117, 35708, 110868, 109411, 94890, 110894, 87876, 82698, 110896,
    110920, 110533, 110704, 110734, 109470, 110940, 93465, 10323, 110954, 3861, 10402, 73948,
    77546, 62280, 81758, 77595, 74361, 110970, 74431, 109710, 4742, 80938, 110415, 94113, 80958,
    81355, 80968, 94222, 81563, 110983, 110996, 111010, 5121, 28912, 105060, 109844, 89304,
    111024, 110285, 111043, 111060, 76032, 111087, 111102, 59134, 111113, 111121, 111142, 23348,
    38391, 78251, 81444, 111167, 111181, 111197, 76312, 76399, 111204, 101163, 13488]
private theorem eq22 : m14 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, -3, 4) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [9, 5507, 5640, 5615, 111219, 103675, 49253, 85628, 55665, 17332, 5761, 166, 111245, 18734,
    21609, 110300, 31252, 1225, 6756, 76576, 39378, 14964, 103299, 14232, 81809, 6740, 72298,
    70735, 6086, 25700, 76798, 20681, 76878, 66026, 22118, 54063, 30741, 76883, 76613, 1613,
    56406, 1730, 78187, 15263, 8369, 77077, 9561, 2089, 81702, 109381, 9785, 110372, 68217, 3720,
    16135, 3777, 10511, 57937, 109737, 110436]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [24147, 38716, 5517, 25396, 17211, 5615, 103675, 17941, 76528, 166, 14059, 31252, 49446, 25174,
    71995, 39378, 71884, 49259, 5761, 81173, 17529, 46771, 72327, 77943, 72604, 18734, 6038, 6740,
    6086, 76576, 111251, 76798, 103802, 73025, 42061, 103299, 72298, 22118, 76883, 39317, 76613,
    78187, 72484, 72635, 72775, 77010, 40259, 24450, 7477, 73182, 24590, 78008, 72835, 41674,
    78376, 20681, 77077, 61941, 9294, 74704, 74989, 110436, 81607]
private theorem eq24 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [25396, 38830, 111245, 110146, 49253, 111219, 19409, 17332, 81173, 81618, 33924, 49350, 49446,
    103675, 38879, 1097, 46771, 97290, 103299, 81672, 49479, 35030, 6756, 20491, 52820, 70739,
    77943, 35829, 97559, 38927, 49757, 87284, 62053, 14759, 103802, 7477, 40319, 81702, 42061,
    25231, 19647, 30741, 39317, 653, 1613, 94841, 56406, 40167, 98648, 40562, 35180, 72759, 78008,
    66182, 81739, 61461, 7986, 109248, 91744, 32664, 109110, 111269, 78028, 80330, 110521, 109377,
    42263, 111292, 111301, 71632, 53717, 111319, 3720, 16135, 95715, 57937, 111338, 104171,
    109737, 89080, 58420, 111349, 110260, 111360, 111389, 81607]
private theorem eq25 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [38716, 5517, 46003, 21535, 13605, 25396, 17211, 81173, 33924, 19534, 81618, 90517, 49446,
    21609, 71995, 5761, 46771, 71884, 6756, 81654, 52820, 72327, 77943, 81672, 17746, 55509,
    79318, 24590, 40319, 69151, 81702, 42061, 38879, 910, 25231, 76883, 19651, 94715, 49757,
    39923, 56406, 40167, 72484, 14759, 72635, 7477, 78008, 66182, 72835, 41674, 35335, 81739,
    61461, 91744, 61941, 32708, 73785, 78028, 80330, 111397, 82639, 111292, 9787, 95715, 57937,
    74704, 33113, 75728, 110436, 81607]
private theorem eq26 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [45985, 33661, 50277, 55397, 103675, 38756, 81618, 60440, 33699, 23714, 71886, 76494, 46256,
    60853, 80633, 97331, 97354, 97298, 97315, 71942, 17703, 38830, 111417, 90755, 111433, 111453,
    34110, 95633, 62677, 111456, 55875, 39261, 111481, 34120, 30846, 6300, 101503, 94715, 39709,
    46579, 39626, 67685, 97476, 92200, 86999, 101427, 97517, 90900, 111490, 1038, 96730, 104635,
    105206, 111518, 34514, 67598, 108960, 34224, 49269, 46299, 96928, 103774, 95487, 70731, 23576,
    111532, 111543, 78135, 97683, 6751, 33286, 67787, 111563, 46665, 39502, 77183, 34463, 34740,
    101547, 77874, 62412, 96860, 96552, 34580, 34712, 18818, 34531, 6081, 97642, 19647, 78151,
    46537, 80539, 35045, 98553, 111568, 18970, 35096, 97946, 98610, 102094, 34857, 35831, 81271,
    35860, 98180, 70814, 56516, 61798, 103333, 60082, 111597, 55037, 105781, 111605, 51967, 67481,
    41608, 50468, 94736, 14980, 1613, 22673, 54698, 95670, 111629, 111635, 92605, 91660, 101701,
    96262, 111651, 97701, 111673, 49778, 111688, 102009, 111709, 111722, 7291, 105618, 111739,
    97998, 2426, 111755, 97723, 34895, 50490, 56258, 104770, 104786, 101748, 35163, 56642, 98111,
    40226, 81256, 102115, 26407, 19091, 103406, 101783, 105646, 105853, 17868, 111769, 20253,
    94794, 111777, 111792, 111819, 66308, 92857, 9545, 111831, 19023, 98325, 101872, 111848,
    68101, 98336, 98840, 101940, 101967, 101981, 111860, 57243, 42012, 42208, 111883, 36595,
    110521, 41595, 93033, 104045, 111899, 21022, 103809, 27529, 54450, 9460, 61395, 101668, 87284,
    111917, 67810, 111932, 61780, 40167, 81211, 101728, 97752, 35803, 111941, 97779, 102131,
    101772, 92407, 105339, 32066, 27052, 111964, 111972, 111994, 112014, 61913, 112028, 112032,
    71618, 27132, 112059, 20809, 1992, 102365, 98853, 112075, 47628, 112085, 98900, 98457, 102508,
    32216, 68597, 77147, 112106, 68139, 112119, 52864, 2951, 22370, 106040, 97046, 112131, 112148,
    49549, 57021, 109191, 40246, 112170, 112180, 92695, 112204, 78395, 112223, 112224, 112240,
    41212, 112258, 112275, 102351, 112292, 112314, 112321, 112340, 60933, 112361, 112373, 112393,
    112400, 106401, 99518, 99529, 112421, 112432, 102713, 99585, 102733, 99630, 112455, 103582,
    112479, 68252, 110954, 57863, 10425, 112489, 112509, 112516, 99724, 112532, 10500, 112553,
    112566, 112589, 77546, 48388, 112604, 48401, 36711, 106812, 112617, 112630, 112640, 112661,
    112678, 112697, 112717, 112720, 102836, 102855, 112737, 112766, 50069, 112779, 93999, 112788,
    112806, 103457, 28623, 112827, 48588, 112845, 107212, 80616, 112853, 112873, 79702, 109710,
    104987, 112894, 37085, 112899, 100020, 112916, 94079, 104260, 112932, 100179, 112957, 80958,
    112964, 91169, 112980, 80976, 113007, 74996, 113010, 62297, 113031, 113047, 96197, 113065,
    113086, 91147, 103024, 90447, 113099, 113113, 113120, 113138, 96121, 113157, 113176, 37963,
    113185, 5362, 100629, 113211, 113227, 113237, 89527, 100706, 113258, 75730, 105100, 113264,
    75769, 113287, 104426, 113311, 75842, 104434, 38062, 75886, 113318, 38110, 113340, 84328,
    48942, 113356, 38177, 113367, 113382, 70243, 113393, 113419, 108010, 89624, 76013, 38313,
    113435, 113450, 113470, 113482, 113496, 113505, 59213, 113524, 45316, 113538, 113558, 113570,
    113588, 105108, 103630, 103177, 113607, 103509, 100959, 100968, 45721, 113616, 101007, 113641,
    101057, 113655, 113665, 113680, 103262, 113699, 113719, 101181, 67557]
private theorem eq27 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0) c27 =
  m27 := by decide +kernel
private noncomputable def c28 : List Nat :=
  [31239, 32678, 31313, 70710, 92223, 30729, 55710, 17327, 50800, 61857, 33801, 31539, 25487,
    33732, 101342, 65893, 32592, 76516, 78111, 59548, 74, 33846, 61104, 68501, 81173, 181, 31665,
    108941, 46430, 101322, 86149, 77856, 103321, 113737, 113753, 25810, 113768, 101243, 101215,
    1301, 105245, 101416, 103291, 65972, 61240, 33936, 50422, 39136, 113791, 50537, 113797, 32627,
    97458, 101385, 19048, 66026, 70831, 60452, 110317, 113812, 67796, 92363, 34557, 97454, 66047,
    61890, 21580, 50307, 14230, 59850, 39123, 50379, 1078, 21974, 79033, 62989, 49314, 77907,
    34692, 34567, 17459, 62924, 60481, 54063, 113839, 61305, 113846, 39109, 26088, 97674, 1042,
    96128, 113865, 53264, 113878, 72803, 113890, 109038, 113918, 56508, 50510, 103344, 113932,
    40866, 63731, 1225, 31912, 6068, 1097, 31043, 38927, 31720, 30800, 61202, 81724, 95277, 56339,
    61196, 105820, 63242, 97894, 2373, 63160, 92554, 49792, 77942, 98561, 92566, 98589, 32740,
    56406, 98011, 113945, 98661, 18981, 46962, 67659, 32778, 98198, 113963, 109085, 79419, 113973,
    77356, 113996, 114011, 60071, 101900, 101917, 98353, 50608, 98412, 64289, 15421, 98430, 69360,
    98437, 104692, 90704, 39694, 95228, 81645, 14143, 23550, 19626, 76762, 479, 114017, 101988,
    114036, 114056, 61979, 67743, 35714, 81688, 80742, 114076, 97970, 98594, 1442, 1758, 61437,
    80305, 114090, 114108, 35788, 97775, 76960, 1512, 114121, 62005, 104803, 114131, 102181,
    98234, 35889, 77963, 105505, 114146, 70945, 69130, 78203, 66297, 72905, 94861, 114164, 1881,
    1898, 79435, 114185, 114196, 47471, 114209, 98828, 99166, 114228, 49924, 114242, 102420,
    102436, 91761, 114263, 102469, 114286, 102485, 104030, 66545, 98925, 63764, 56945, 15946,
    53627, 103450, 68168, 8947, 114301, 64482, 114306, 114330, 99448, 103567, 114339, 102695,
    64864, 102767, 104585, 99679, 57872, 114353, 114374, 114393, 23163, 55271, 114404, 57979,
    114423, 97162, 106975, 36935, 43580, 99857, 103482, 114438, 102922, 102929, 114455, 114471,
    114481, 109745, 103607, 100438, 100469, 103040, 103067, 114496, 58895, 107897, 114516, 70239,
    114540, 114552, 114565, 114589, 114594, 114617, 25016, 65319, 114633, 114655, 114659, 103206,
    103230, 110121, 101032, 101052, 65791, 33512]
private theorem eq28 : m27 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, 3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [13520, 28, 55386, 25147, 61027, 5536, 31489, 13694, 61010, 29757, 23964, 101370, 19409, 110450,
    13805, 18738, 70771, 67666, 31833, 54179, 5589, 101288, 32535, 97796, 101633, 114687, 13946,
    34479, 14579, 114694, 1714, 97967, 57302, 103778, 14759, 18115, 26525, 30387, 114708, 102523,
    99540, 27930, 114729, 103099, 100528]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, 7, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [13520, 28, 31060, 61010, 33784, 101370, 5589, 19409, 54179, 70771, 72034, 101288, 910, 67666,
    31833, 90790, 6050, 72298, 72211, 114743, 32535, 8147, 87073, 942, 55470, 18935, 34479, 54704,
    63129, 1714, 97967, 57302, 103778, 18115, 85053, 114761, 19153, 30387, 99423, 99540, 3810,
    102870, 114780, 103099, 100528, 103166, 101087, 29649]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, 5, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat := [5495]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-3, 7, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [5495]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-3, 5, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [19386, 21535, 70710, 5589, 18735, 110450, 55710, 25487, 78111, 50800, 101342, 33801, 49253,
    72176, 79101, 32592, 19409, 33784, 33846, 59548, 289, 101215, 72034, 108873, 114789, 97290,
    92363, 1097, 79033, 104644, 1236, 49314, 108953, 50441, 54678, 66026, 1301, 113797, 86149,
    101243, 46318, 39136, 103747, 653, 101385, 14230, 66065, 62914, 114802, 60452, 81654, 46647,
    72372, 103291, 67796, 103714, 77856, 1225, 59850, 62423, 38927, 101370, 101322, 18952, 34330,
    21974, 55972, 25231, 34618, 101416, 76705, 62979, 54063, 65938, 76629, 92566, 114743, 103344,
    910, 97599, 55470, 97674, 24375, 5966, 72211, 92239, 108987, 96864, 67743, 103379, 96960,
    40554, 1817, 94761, 85053, 98196, 109085, 78425, 113996, 59833, 98480, 2968, 22195, 53627,
    25597, 81641, 34416, 14143, 995, 46478, 81724, 95277, 61196, 94721, 2342, 92534, 2373, 56581,
    1714, 103932, 56406, 98594, 40186, 40617, 114824, 53264, 47348, 72759, 67659, 34972, 72663,
    73245, 113973, 71609, 77356, 73694, 99166, 114761, 95844, 69059, 73549, 98412, 15421, 40866,
    103863, 103878, 104710, 104747, 66599, 96586, 77499, 73640, 55076, 34488, 23550, 76762, 79174,
    14551, 105272, 54704, 81688, 98561, 97959, 114844, 104763, 97775, 62005, 103853, 98232, 72853,
    77963, 81739, 114858, 72905, 90191, 114869, 56803, 95318, 68016, 77375, 114196, 60071, 50510,
    73529, 92952, 98353, 102395, 8147, 91761, 98430, 93150, 93004, 98925, 9421, 3278, 98524,
    71430, 114306, 69714, 114890, 99423, 114909, 43052, 102767, 114922, 114942, 114950, 114961,
    114353, 114984, 10548, 114993, 115009, 36887, 93965, 86926, 55351, 102922, 102929, 115034,
    104962, 115051, 104245, 94063, 100051, 94099, 100123, 37143, 115056, 115086, 105012, 115101,
    115108, 95108, 11617, 115127, 58420, 114455, 115146, 114471, 114483, 109745, 115161, 94473,
    75580, 103040, 100528, 30994, 109985, 115180, 100741, 78053, 12395, 104452, 115185, 38343,
    115211, 114552, 110067, 110084, 110121, 115228, 101087, 29670, 53984]
private theorem eq33 : m27 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, 1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [13520, 28, 31239, 32678, 31313, 30729, 31060, 31665, 31539, 61857, 61104, 81173, 54179, 25810,
    19048, 153, 103321, 32627, 33732, 1078, 34557, 97454, 61890, 34415, 97458, 97796, 181, 13779,
    39694, 33216, 50608, 104692, 90704, 35673, 2312, 31912, 61305, 113846, 49479, 26088, 60495,
    1042, 92554, 32740, 57304, 61437, 115237, 68531, 18115, 56508, 101917, 102420, 73855, 63731,
    104030, 66545, 63764, 60531, 99448, 103567, 115263, 115274, 103482, 103607, 100438, 103067,
    103240, 33512]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, 3, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [30729, 61857, 65893, 61104, 46162, 94632, 29757, 94622, 21554, 52499, 96839, 153, 76553, 34144,
    657, 13779, 97530, 54179, 77927, 6068, 25810, 15548, 34415, 53098, 97454, 85003, 20059, 76751,
    35030, 39031, 103693, 34063, 32627, 18840, 78875, 61890, 21549, 39694, 17380, 49479, 1111,
    61934, 27369, 15102, 97796, 57208, 34693, 827, 22443, 1274, 1042, 5974, 33216, 39717, 94668,
    115294, 1389, 98589, 32740, 26563, 57304, 62131, 115301, 68819, 40319, 18268, 49917, 80569,
    101925, 27289, 115314, 103898, 103911, 2312, 25215, 479, 6159, 96946, 63122, 97923, 102053,
    97970, 27007, 98019, 103946, 77217, 104804, 72552, 80784, 79419, 105659, 15263, 42127, 2553,
    79527, 73855, 98437, 104030, 63764, 9601, 80063, 60531, 68168, 99429, 99448, 115337, 64871,
    104832, 115274, 95996, 106753, 114423, 115346, 110744, 48484, 115373, 100173, 115388, 94207,
    115405, 115415, 115428, 100438, 58817, 103067, 107920, 115454, 100682, 104355, 104397, 115460,
    70566, 105137, 108729, 59438, 79981]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, 1, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat := [5495]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-3, 3, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [5495]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-3, 1, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [5495]
private theorem eq38 : m27 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-3, 3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [5495]
private theorem eq39 : m27 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-3, 1, 4) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [55387, 55399, 81618, 33717, 76431, 94632, 19409, 80633, 55710, 78111, 52499, 38830, 46176,
    38879, 52492, 61057, 25543, 33888, 71995, 81672, 33924, 77927, 291, 71950, 71953, 46299, 1236,
    34416, 34330, 96839, 96860, 25215, 96928, 34488, 34580, 55972, 46318, 25231, 95277, 20059,
    78113, 80672, 53098, 66065, 76751, 24375, 46323, 79174, 95444, 86999, 910, 22443, 54678,
    35030, 19647, 46504, 101503, 46647, 51160, 34449, 49479, 1572, 6910, 85981, 115479, 46771,
    18840, 72372, 18952, 78090, 103714, 55454, 34763, 80537, 49350, 34009, 46569, 114789, 6159,
    94668, 96542, 91575, 1147, 81641, 115496, 81654, 70739, 52925, 96717, 61217, 80668, 79992,
    81504, 54574, 103321, 81218, 111417, 46579, 14045, 96730, 653, 34144, 53135, 39031, 72034,
    85003, 92200, 108853, 78135, 97559, 56038, 108953, 115508, 104652, 81493, 34185, 1038, 101356,
    65938, 14143, 95649, 81190, 96864, 96791, 63122, 102011, 7608, 53109, 97959, 56406, 96340,
    96988, 115523, 35202, 59768, 61395, 105827, 115540, 96887, 115562, 101703, 96262, 111651,
    56581, 59881, 81688, 80243, 98561, 92566, 103924, 108918, 110211, 96960, 98650, 104770,
    101748, 96821, 72580, 72613, 72759, 34972, 103977, 40319, 115578, 94721, 92502, 22673, 111629,
    94828, 62053, 115587, 92536, 112148, 96946, 115610, 109173, 115621, 78832, 40138, 97970,
    40167, 78349, 52622, 40617, 1850, 40226, 104804, 101772, 103853, 1562, 72552, 35829, 40666,
    80773, 14759, 101783, 77046, 115643, 115662, 47010, 68819, 115672, 49594, 94798, 81739, 78404,
    114858, 115692, 96574, 79395, 115706, 102288, 47502, 42184, 77429, 87588, 92251, 95701, 77454,
    115727, 73800, 92954, 115741, 27306, 110789, 97871, 96139, 98061, 108998, 56642, 111941,
    20182, 30933, 20271, 35918, 115753, 36369, 40729, 115770, 42127, 115788, 57089, 90596, 115805,
    73738, 41796, 115819, 115838, 51421, 95567, 57165, 95339, 92724, 51470, 81702, 80330, 64112,
    104826, 79476, 97031, 14475, 93105, 85075, 24712, 95831, 90201, 102355, 103339, 18293, 98336,
    102395, 69059, 105952, 97812, 96104, 32557, 42012, 77482, 79571, 115846, 73914, 41608, 60531,
    24067, 97046, 97884, 105362, 101805, 35279, 90106, 115869, 73230, 77339, 109217, 91731,
    110360, 69151, 90191, 3081, 9579, 115872, 36144, 35581, 24499, 115891, 95357, 97244, 8136,
    115908, 2221, 73529, 79527, 95844, 98840, 48040, 112075, 105761, 105781, 40866, 73062, 9624,
    52587, 53627, 110521, 104045, 8938, 77161, 78207, 115921, 35429, 115945, 93060, 115955,
    115973, 36136, 73463, 59833, 41595, 103809, 21690, 98969, 110868, 115995, 95366, 116005,
    87876, 97082, 116027, 116037, 116063, 116077, 111301, 116082, 116110, 116122, 27615, 116140,
    94903, 62643, 82820, 116146, 110897, 116174, 116186, 116200, 106250, 71462, 91815, 110533,
    116222, 116239, 116246, 116269, 110718, 116284, 94946, 94962, 116297, 116314, 19198, 71212,
    109470, 116334, 116351, 116358, 99387, 64826, 116373, 115337, 109504, 109532, 88302, 109544,
    116384, 116409, 116431, 106527, 116443, 114922, 116461, 116464, 116492, 88337, 104832, 48319,
    116506, 10295, 106591, 110549, 104856, 106628, 116519, 88401, 116534, 116544, 112509, 116568,
    116576, 116596, 95715, 48388, 43323, 57986, 106848, 95026, 106892, 116615, 111338, 116629,
    116644, 116657, 116681, 116693, 74069, 116712, 36850, 116724, 112661, 53885, 28176, 112697,
    81758, 116746, 116764, 116782, 116785, 116803, 116831, 116833, 116855]
private theorem eq40c0 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, -1, 2) (1, 1, 0)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [95050, 116872, 116881, 116909, 107041, 116921, 86906, 80424, 93842, 116940, 77609, 83457,
    116959, 116969, 116986, 117000, 117011, 117039, 117044, 117071, 93965, 50091, 117085, 117097,
    55351, 44001, 117109, 102895, 117127, 115034, 104945, 117147, 104972, 117162, 37085, 94079,
    74772, 89006, 94099, 80938, 117168, 105020, 58358, 100179, 80958, 95079, 81355, 107312,
    115108, 117194, 117207, 58420, 81563, 115161, 117225, 92020, 28840, 102958, 75364, 117236,
    117262, 109819, 80093, 117268, 117284, 117302, 111349, 105060, 117322, 117335, 109844, 107731,
    117344, 117369, 107761, 117387, 117394, 100397, 117413, 25370, 96522, 117425, 117455, 117470,
    48853, 109950, 117472, 117501, 117505, 100589, 96121, 89439, 117534, 95211, 113185, 115454,
    113211, 37984, 117544, 104365, 75751, 117561, 75769, 113311, 115460, 84293, 117580, 117591,
    111043, 113382, 111060, 117601, 66769, 38281, 110034, 117630, 117633, 38330, 115185, 38343,
    66823, 108155, 117658, 110067, 117677, 59288, 59305, 38391, 77734, 81158, 117688, 117710,
    76101, 117717, 89717, 76124, 38496, 117734, 117748, 81431, 76186, 52770, 45524, 117763,
    111389, 117785, 117805, 117816, 117827, 117843, 117870, 100920, 117879, 117893, 108542,
    117914, 117927, 117948, 117953, 117972, 117995, 108670, 110129, 81607, 108709, 76362, 118008,
    118017, 38645, 118032, 118053, 118070, 118086, 91555]
private theorem eq40c450 : m40c0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, -1, 2) (1, 1,
  0) c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, -1, 2) (1, 1, 0)
  (c40c0 ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat :=
  [17128, 5526, 25146, 25158, 50277, 33784, 5662, 23714, 153, 5589, 21554, 50800, 94622, 49230,
    103675, 59548, 38756, 25487, 110450, 97290, 13779, 46162, 97298, 71910, 18735, 17332, 33801,
    90629, 62423, 49253, 90053, 23576, 34712, 96752, 67787, 34618, 85851, 97517, 54063, 17987,
    90755, 600, 103693, 25885, 111433, 105184, 101370, 33846, 39807, 52820, 103747, 103291, 46537,
    5966, 95239, 55875, 39261, 34110, 24239, 97484, 14422, 76705, 78151, 942, 33286, 72221,
    110479, 118106, 72123, 22605, 103640, 72028, 76629, 104635, 76607, 62412, 34415, 97599, 23550,
    108941, 62385, 81236, 80228, 21759, 57304, 105319, 81941, 17400, 827, 67598, 108873, 60452,
    34120, 101228, 103704, 108960, 15548, 94740, 95670, 108987, 25295, 97721, 32900, 95224, 1017,
    25845, 95487, 22458, 71539, 97569, 14551, 7531, 91606, 97923, 105607, 105628, 95689, 104763,
    103946, 26407, 19091, 94775, 46950, 80784, 103802, 98232, 78425, 47447, 73765, 92744, 118124,
    101617, 118143, 34693, 49269, 24351, 55470, 1613, 105272, 1389, 118146, 66174, 22048, 26178,
    27007, 34837, 81209, 96629, 101728, 72535, 27369, 97779, 103406, 105337, 53264, 35180, 72665,
    111777, 73245, 71609, 77356, 60733, 118169, 61913, 95318, 110823, 81335, 56891, 73407, 95569,
    101852, 118180, 47550, 3216, 56516, 96088, 114242, 97802, 118196, 15421, 93004, 103863,
    103878, 111605, 9601, 103898, 118221, 42061, 96586, 111899, 27529, 2310, 2333, 77874, 92605,
    30152, 81256, 98982, 105460, 109085, 109212, 118225, 78221, 109248, 109269, 2553, 26714, 2616,
    36060, 54770, 109284, 9598, 109297, 94871, 33606, 85067, 109325, 2863, 105920, 66488, 118248,
    73496, 73549, 73855, 98900, 98449, 57243, 42208, 80731, 2247, 104747, 93033, 85201, 73640,
    3286, 23130, 118257, 27695, 104082, 53717, 118284, 106371, 3739, 103565, 104101, 102744,
    118292, 103582, 106544, 93465, 91885, 110954, 95996, 114961, 112553, 106753, 36711, 106935,
    110744, 115009, 118319, 107018, 118332, 118344, 102768, 118357, 28537, 118370, 118385, 118400,
    107151, 90724, 118429, 118438, 102922, 118460, 104987, 104224, 118476, 110415, 115146, 113010,
    109745, 113047, 118481, 113065, 118510, 91147, 118525, 81055, 118532, 81394, 16565, 96603,
    118554, 5286, 118574, 118579, 118598, 100528, 113138, 5372, 100629, 100671, 118616, 81595,
    118633, 104434, 38249, 118649, 108079, 59134, 71336, 66865, 77750, 78251, 118658, 111364,
    118685, 12950, 118700, 118719, 118728, 84725, 118749, 103177, 108509, 110587, 108513, 108617,
    110121, 118759]
private theorem eq41 : m40 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, -1, 4) (1, 1, 0) c41
  = m41 := by decide +kernel
private noncomputable def c42 : List Nat :=
  [33661, 45985, 17079, 17161, 97354, 103299, 32592, 46256, 76494, 97323, 76553, 17703, 67796,
    1225, 97331, 92363, 21974, 49666, 67632, 90805, 1097, 53223, 1591, 94694, 6969, 657, 21549,
    913, 6751, 111518, 101539, 66026, 17734, 39136, 90790, 101385, 78875, 67602, 114824, 115314,
    111883, 60853, 97683, 14232, 17380, 97642, 105206, 34740, 34559, 70735, 50958, 14185, 108894,
    25810, 101416, 97530, 14980, 7246, 98589, 26563, 15102, 118783, 68139, 66599, 67481, 73607,
    55804, 25597, 46478, 38927, 6081, 76760, 33216, 39717, 46790, 101668, 97944, 77217, 105302,
    72426, 47348, 72796, 52849, 112170, 15263, 72922, 91755, 2519, 9545, 101872, 80569, 98353,
    118784, 60082, 32216, 57289, 98536, 71430, 35671, 118811, 109498, 118825, 83033, 99679, 93550,
    10500, 114993, 50069, 103457, 16404, 112853, 11617, 103067, 107920, 109985, 110014, 113264,
    12395, 108244, 103262, 108740, 45907]
private theorem eq42 : m41 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, -1, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [44, 17079, 17161, 17428, 103299, 77907, 264, 118844, 341, 111245, 81173, 5711, 13813, 76494,
    49301, 76553, 1097, 17231, 127, 97331, 76511, 67632, 94653, 19464, 913, 53223, 21989, 5806,
    50889, 38927, 49666, 17734, 33246, 49497, 67602, 21549, 23737, 1225, 13970, 22646, 30741,
    33216, 14344, 39317, 72229, 34807, 105302, 66182, 50840, 1591, 14185, 20491, 94694, 80692,
    78875, 87338, 21738, 7246, 97944, 98589, 92373, 14690, 96815, 46931, 81995, 72922, 32664,
    105945, 98536, 19497, 72081, 46731, 105206, 46478, 50958, 81724, 76760, 72147, 657, 72342,
    77901, 2340, 77943, 7299, 118856, 40562, 77217, 7398, 72796, 118875, 73189, 118889, 118909,
    47903, 86772, 73002, 80826, 15367, 77971, 73042, 73607, 57289, 9452, 68217, 93425, 95414,
    3777, 93550, 36928, 74431, 118924, 94222, 105033, 107920, 110014, 118943, 108161, 108244,
    118951, 76312, 49078, 45874, 45907]
private theorem eq43 : m41 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, -3, 8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [24152, 44, 33661, 45985, 38734, 21535, 101342, 33751, 19386, 60440, 17703, 81173, 111229,
    46256, 25456, 76494, 50889, 72059, 111235, 34301, 127, 71886, 33830, 60853, 80272, 70831,
    39136, 118965, 118979, 97530, 21549, 51017, 92363, 21974, 1097, 34740, 55925, 35126, 114121,
    68139, 67481, 80063, 97683, 25597, 17380, 72081, 105206, 111518, 34522, 38927, 96552, 1111,
    70731, 61934, 95633, 39717, 35045, 77943, 97944, 46862, 35139, 35163, 35803, 96901, 105302,
    102131, 63074, 70814, 35897, 112170, 92857, 35464, 36228, 42038, 115314, 36319, 119005,
    119013, 36836, 112853, 118924, 38023, 90879, 103262, 119029, 45907]
private theorem eq44 : m41 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-3, -1, 8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [24152, 44, 17079, 17161, 38793, 21535, 38750, 19386, 111229, 97354, 33751, 17428, 25456, 127,
    46256, 13813, 97331, 38848, 81173, 119053, 92141, 22646, 70831, 111245, 77856, 50889, 49317,
    60853, 49301, 17448, 76503, 80272, 46731, 49666, 39317, 101484, 105298, 23737, 913, 92363,
    61934, 95282, 34807, 96815, 35126, 46931, 119068, 63074, 47903, 51864, 33830, 21549, 50840,
    25597, 6751, 72081, 105206, 21974, 39072, 79122, 95633, 118979, 55925, 119084, 72147, 72342,
    77901, 96320, 46862, 35139, 77217, 61461, 35464, 96276, 42136, 32708, 86772, 22889, 15367,
    105945, 73042, 53067, 119005, 119013, 3980, 119092, 74431, 119109, 118924, 94222, 119132,
    38023, 110014, 45400, 119141, 89899, 49078, 45907]
private theorem eq45 : m41 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-3, -3, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [44, 17128, 46003, 17161, 25146, 17079, 5526, 25158, 21527, 153, 94622, 76511, 5589, 49301,
    71884, 17428, 25487, 76494, 71910, 50889, 50840, 46162, 111245, 49230, 21554, 81173, 127,
    38756, 13813, 17231, 21549, 77856, 19464, 17987, 62677, 13779, 67632, 33572, 600, 94694,
    19497, 13970, 39807, 52820, 72028, 94653, 119158, 76629, 72229, 34618, 80692, 913, 53223,
    77901, 46437, 34559, 39317, 49497, 72242, 81236, 95224, 46731, 72221, 54539, 95249, 14422,
    34693, 78151, 51017, 49666, 22646, 6017, 76760, 14344, 101228, 72147, 72342, 94740, 49757,
    105298, 23737, 54654, 14116, 827, 49317, 39072, 79122, 76563, 22605, 7531, 87338, 91693,
    21738, 21759, 96320, 103946, 46935, 79354, 105319, 46950, 119170, 35237, 81995, 66182, 72922,
    42208, 9421, 80731, 105588, 25845, 108941, 71539, 49548, 49778, 77943, 92373, 72523, 104763,
    81209, 36342, 98232, 61461, 15785, 109248, 91744, 35407, 47884, 95318, 81335, 56891, 109110,
    47903, 86772, 95573, 78028, 2863, 119197, 66488, 22889, 101617, 3216, 51483, 105945, 77971,
    73042, 42061, 57289, 3286, 2310, 49631, 24351, 17460, 77884, 72311, 14551, 92605, 87390,
    26178, 57304, 80758, 77217, 103398, 94775, 80784, 105460, 17869, 72665, 41674, 15726, 47429,
    118225, 77356, 79424, 26714, 51378, 94871, 119203, 80826, 118248, 119229, 15367, 69093, 53067,
    93033, 85201, 73640, 87492, 2333, 94890, 95381, 111292, 110894, 119244, 3318, 110920, 119263,
    119278, 27695, 119287, 119296, 53717, 106293, 106322, 93425, 93465, 119317, 110954, 93550,
    43281, 106757, 57937, 83193, 106933, 119329, 119350, 119363, 119381, 36928, 77578, 74361,
    95434, 74431, 118924, 95098, 80968, 94222, 119403, 33113, 81055, 80477, 96603, 100671, 38023,
    75728, 110014, 81595, 77727, 108079, 119421, 111113, 108113, 118943, 108161, 108244, 78251,
    118658, 108373, 111167, 89899, 84725, 76312, 45874, 38660, 101163, 45907]
private theorem eq46 : m40 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, -3, 4) (1, 1, 0) c46
  = m46 := by decide +kernel
private noncomputable def c47 : List Nat :=
  [13605, 5711, 110172, 111219, 17332, 110146, 50800, 49253, 76516, 77907, 341, 17479, 17639,
    97290, 5806, 23576, 14514, 110450, 103675, 76553, 17734, 1591, 22458, 21989, 39717, 67602,
    2340, 79286, 105206, 5966, 46790, 108987, 40068, 7246, 18108, 81941, 32900, 80007, 9452,
    55470, 50958, 6228, 60452, 15548, 1613, 91606, 94841, 66119, 7635, 7398, 26407, 105337, 35180,
    78008, 82173, 119428, 78395, 61913, 110823, 109297, 73361, 73002, 32180, 40851, 98536, 109377,
    106108, 95414, 106772, 119013, 83481, 28517, 115146, 81394, 28912, 107691, 118616, 38249,
    119446, 23348, 66865, 111360, 12950, 111181, 108468, 49078]
private theorem eq47 : m46 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, -5, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [5517, 38716, 13538, 52478, 25396, 13605, 31466, 76516, 341, 50879, 77907, 86692, 17639, 72010,
    38848, 17448, 14514, 92221, 95239, 21989, 39717, 80518, 79286, 76553, 25268, 24115, 54831,
    7246, 81479, 80007, 63982, 9452, 5806, 34415, 55470, 23810, 95282, 76682, 46790, 92474, 94841,
    40068, 66119, 92658, 87397, 7398, 26407, 18108, 7122, 78376, 82173, 78395, 61941, 73361,
    32708, 2102, 9275, 73002, 32180, 95414, 62280, 119109, 94113, 81394, 28912, 79777, 45402,
    89758, 119460, 111181]
private theorem eq48 : m46 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, -7, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [24152, 38706, 38793, 38750, 110146, 97290, 17332, 92141, 25456, 49253, 38848, 33751, 110172,
    18735, 17448, 119053, 60853, 34712, 95633, 39717, 6355, 14773, 110450, 39685, 80272, 46537,
    92363, 67598, 39143, 55925, 96815, 51864, 23550, 52887, 67787, 95487, 86580, 95282, 60452,
    35139, 26407, 97226, 35180, 80007, 35464, 96276, 42136, 41376, 47550, 119109, 44670, 28912,
    118616, 38249, 71336, 45400, 119141, 111364, 38560, 49078]
private theorem eq49 : m46 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-3, -5, 8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 20 m49 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [2, 5517, 38716, 13605, 31466, 38750, 97290, 49636, 90769, 33751, 46394, 60853, 17639, 55415,
    72010, 6355, 92221, 17338, 38848, 76516, 25608, 14514, 80518, 92493, 79286, 18735, 39685,
    39095, 39143, 95633, 119474, 108987, 96815, 73264, 9452, 110450, 92363, 52887, 6228, 86580,
    95282, 92474, 22691, 7170, 95491, 92614, 54831, 94841, 92799, 40068, 92658, 87397, 97226,
    41663, 96276, 32708, 9275, 73785, 51864, 95414, 93884, 119109, 79777]
private theorem eq50 : m46 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-3, -7, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [5495]
private theorem eq51 : m40 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-3, -1, 4) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [5495]
private theorem eq52 : m40 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-3, -3, 4) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (0,1,3) (3,3,4) (1,1,0) R00.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (0,1,3) (3,1,4) (1,1,0) R00.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 19 dirs17 dirs19 (0,1,3) (3,7,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (0,1,3) (3,5,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,7,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,5,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,3,4) (1,1,0) R00.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 19 dirs17 dirs19 (0,1,3) (3,3,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (0,1,3) (3,1,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,3,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,1,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,1,4) (1,1,0) R00.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 19 dirs17 dirs19 (0,1,3) (3,-1,4) (1,1,0) R00.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (0,1,3) (3,-3,4) (1,1,0) R00.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 19 dirs17 dirs19 (0,1,3) (3,-1,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (0,1,3) (3,-3,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,-1,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,-3,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,-1,4) (1,1,0) R00.union m14 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 19 dirs17 dirs19 (0,1,3) (3,-5,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (0,1,3) (3,-7,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,-5,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,-7,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,-3,4) (1,1,0) R00.union m14 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,-1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,7,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,5,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (0,1,3) (-3,7,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (0,1,3) (-3,5,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,3,4) (1,1,0) R00.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,3,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,1,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (0,1,3) (-3,3,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (0,1,3) (-3,1,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,1,4) (1,1,0) R00.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done38 : Certified 17 19 dirs17 dirs19 (0,1,3) (-3,3,4) (1,1,0) R00.union m27 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 19 dirs17 dirs19 (0,1,3) (-3,1,4) (1,1,0) R00.union m27 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done27 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done39
private theorem done42 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,-1,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,-3,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 19 dirs17 dirs19 (0,1,3) (-3,-1,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 19 dirs17 dirs19 (0,1,3) (-3,-3,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done41 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,-1,4) (1,1,0) R00.union m40 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq41 done42 done43
    done44 done45
private theorem done47 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,-5,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,-7,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 19 dirs17 dirs19 (0,1,3) (-3,-5,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 19 dirs17 dirs19 (0,1,3) (-3,-7,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done46 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,-3,4) (1,1,0) R00.union m40 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq46 done47 done48
    done49 done50
private theorem done51 : Certified 17 19 dirs17 dirs19 (0,1,3) (-3,-1,4) (1,1,0) R00.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (0,1,3) (-3,-3,4) (1,1,0) R00.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done40 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,-1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done46
    done51 done52
private theorem done0 : Certified 17 19 dirs17 dirs19 (0,1,3) (0,0,1) (1,1,0) R00.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done40

theorem complete : Certified 17 19 dirs17 dirs19 (0,1,3) (0,0,1) (1,1,0) R00.union 0 :=
  done0

end Sun273568.Quad.Geo1.R00.PosZ

/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R05Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R05.PosX
/-- Packed bitset 0 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask0 : Nat := sunMask% [
  "ffff24ffffff9ffff568ff35fdff7feaff360dff351dff35ccff65a8ff2f4cff6f3aff2619ff7548fff4fd",
  "ff251ffff408ffe4f9ff3dg10/24bffff7b0ff35f9ff3faaff3686ff358cfff4ceff65b1ff35a2fff691ff",
  "37c5ff6482ff2ff1ff2fbfff349fffb580ff2e2ffff6f6ff7fffffff22ff3ff3ff7fa2ff3626ff372ffff6",
  "feff7fb2ffbe22fff666ff7e2fff36f2ff36f3ff373fff3f66fff622ff3e1ffffeffff3f1ffff72fff37ff",
  "ff3fafff360fff3f2fffffcfffefbffff6ffffbe4fff661fff26g11/75fff7e2fffa68fffae6ffff7f4ff6",
  "f5ffff764ff75ffffffeffff744fff54dffed4cff65f4ff6f44ff6ff4ff6566ffe74fff65f5fff55fff754",
  "4ffe566ff6f6fff66f6ff665ffff764ff7ff5ff7fe6ff77ffffff4dff76fdff77efff6664ff66f4ff66c4f",
  "f6644ff66f5ff77dfff7644ffe655fffffffff5f1ffeffffff5f0fff5f1ff7ffafffef4ff75fdff6ffcff6",
  "5f4ffffffffedf1ff64f2ff66fffffff3ffe7ffff7ff8ffecf4ff6c4fff24f2fff45fffbd6aff35f7ff3df",
  "2ff36ffffff4efff44eff65e2ff6442ff2442ff2f42ff24fffffff3ffa55fff7452ffaf42ff2f6fff66f6f",
  "f663ffff7fffffff3ff7fbfff7726fff7feff666eff77b2ff6726ff662aff662fff6622ff66fbff673fff7",
  "733ffff22ff6e4fff2ff2ff247fffb5fffffff3ffbde2ff36c6ff354eff264fff65e2ff2f42ff2442ff244",
  "2fff4fffffff3ff275fff3c42fff443fffcfffffff9ffbd5fffb531ff35f9ff3db3fff7f5ff351dff35fff",
  "fffb1ffb511ff35f1ff3511ff3511ff35f1ff351fff3591ffb511ff3d0ffffff0ffaf1fffff20ffbff1fff",
  "fe2ffbf04ffff1dffbf4cffefb0ffaf00ffef00ffaf2fffaf80ffaff3ffaf1fffbf00ffef22ffaf9fffbdf",
  "fffff9fffb53fff35f3ff3dffffff15ff351dff3d5dff7fb1ff3511ff3511ff351fff3511ff35f1ff351ff",
  "f3511ffb519ff3dafffe6f0ffe4bffff7b2fff7f1fffda2fff684fff59cffe4ccffeda0ffe480fff480ffe",
  "4b1fff7c0ffe4f5ffe59ffffd80ffe484ffec0ffffcf0ffff1fffff20fffff1ffffa2fffe04fffd0dfffc4",
  "efffdb1fffd00fffef4fffc00fffc08fffcf1fffd5ffffc44fffc00fffe4fff6fffff7f1fffff26ff7ff1f",
  "f7fa2ff7f04ff7f9dff7fffffffa2ffff00ff6f00ff6f08ff6f9affeff1ffef1fff7f88ffef80ffff0fff2",
  "efcff6e1fffbf28ff3ffdff7faaffbe4dff7f0cff2e4cff6fa9ff2e08ff2f1dff7f08ff2e0aff2ef9ffbf3",
  "fff3e28ffae08ff2efffff7f2fff61ffff720fff7f1g10/64fff74cffff4cfff7b9fff700fff680fff600f",
  "ff6c9fffef1fff71ffffe08ffff88fffe8fff25f5ffe59fffb5a0ff3fffffffa2ff37c4ff779dff35ccff6",
  "5a2ff2580ff65c0ff2580ff2582ff27f1ff259fff3f8fffe588ff3f0fff2cfbffeeffffbd20ff3df1ff7da",
  "2ff3e04ff3d6cff6c4cff6df2ff2c00ffae44ff7c44ff2c80ff2cf3ff2f9fffbc10ffbc40ff2c3fff3ef8f",
  "f34ffffff2aff77f9ff3daaff360cfff54cff344cff75b9ff3508ff3608ff340aff3448ff74f9fff51fff3",
  "488fff5f8ff3e1fff35f3ff37ffffff3fff35ffff7fffffff1ffff51dff375dfff5f5ff7d11ff3533ff371",
  "9ff3555ff75f1ff359fff3555fff555ff7ddfffeef0ffa41fffb720ffb5ffffbda2ffb604ffb54fffa44cf",
  "fe5a6ffa600ffec22ffa422ffa708ffa4f9ffad5ffff402ffa401ffad4ffff4f0ff345ffff5fffffff1fff",
  "df2ff37f7ff354dffb44fff75e0ff3d40ff3440ff3440ff34c8ffbcf1ff355fff74ffffff40ff3d5fff75f",
  "1ff35fffff7f1ff3fffffffb3ff3ff5ff353fffb7ffffffb1ff7511ff3591ff3555ff7533ff37f9ff351ff",
  "f3533ffb733ff3f0fff25f2ff2f1fffbf7fff35f3ff3ff2ff37ffffff0effb54fff75b2ff2d02ff2502ff2",
  "502ff258affadf3ff271fff3502ffb5g10/2ff0ffacffffb7f0ff35f1ff3df2ff36f4ff35fffffffcff65f",
  "1ff26fffffff0ff24f8ff24f0ffa4f5ff65fffff6f4ffe4f1fffc0fffacfffff41fffb52fff35ffff7daff",
  "f360fff351fff644fff65g12/8fff240fff240fff2cffff6f3fff361fffaf2fff2e2fff26f2ff2fffffff6",
  "2fff7f3ff3fb3fff726ff37feff266eff67fffffff2ff2f2fff26e2ff26b2ff26f3ff273fff362affa722f",
  "fae4ffff4f4ff645ffff564ff75ffffffe6ff7646ff7fffffff5dff7fefff644ffff44eff64f4ff644dff6",
  "4f5ff655fff7444ffecc4ff7c"]

/-- Packed bitset 1 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask1 : Nat := sunMask% [
  "ffff24ffffff1ffff528ff35fdff7daaff360dff351dff354cff65a8ff2f4cff6f3aff2619ff3508fff4f9",
  "ff251ffff408ffa4f9ff3dg10/24bfffb7b0ff35f1ff3fa2ff3684ff358cfff4ccff65b1ff35a2fff691ff",
  "37c5ff6480ff2ff1ff2f9fff349fffb580ff2e2ffff6f6ff7fffffff22ff3ff3ff3fa2ff3626ff372ffff6",
  "feff77b2ff3622ff3666ff762fff36f2ff36f3ff373fff3f66fff622ff3e1ffff6ffff3f1fffb72fff37ff",
  "ff3fafff360fff372fffffcfffefbffff6ffffbe4fff661fff26g11/75fff762fffa68fffae6ffff7f4ff6",
  "f5ffff564ff75ffffffefff7744fff54dff654cff65f4ff6f44ff67f4ff6566ff674fff65f5fff55fff754",
  "4ffe566ff6f4fff66f6ff665ffff764ff77f5ff7fe6ff77ffffff4dff76fdff77efff6644ff66f4ff6644f",
  "f6644ff66f5ff775fff7644ffe655fffffffff5f1ff6ffffff5f0ff75f1ff7dfafffef4ff75fdff6ffcff6",
  "5f4ffffffffedf1ff64f2ff66fffffff3ff67ffff7ff8ffecf4ff6c4fff24f2fff45fffb562ff35f3ff3df",
  "2ff36ffffff4efff44eff65e2ff2442ff2442ff2f42ff24fffffff3ff255fff7452ffaf42ff2f6fff66f2f",
  "f663ffff7fffffff3ff7fbfff7726ff77feff666eff77b2ff6722ff6622ff662fff6622ff66f3ff673fff7",
  "733ffff22ff6e4fff2ff2ff245fffb5fffffff3ff3de2ff3646ff354eff244fff65e2ff2f42ff2442ff244",
  "2fff4fffffff3ff275fff3442fff443fffcfffffff9ffbd1fffb531ff35f1ff3db3ff37f5ff351dff35fff",
  "fffb1ff3511ff35f1ff3511ff3511ff35f1ff351fff3511ffb511ff3d0ffffff0ffaf1fffbf20ffbff1fff",
  "fa2ffbf04ffbf1dffbf4cffefb0ffaf00ffaf00ffaf2fffaf00ffaff3ffaf1fffbf00ffaf22ffaf9fffbdf",
  "fffff1fffb53fff35f1ff3dffffff15ff351dff355dff77b1ff3511ff3511ff351fff3511ff35f1ff351ff",
  "f3511ffb511ff3dafffe6f0ffe4bffff7b2fff7f1fffda2fff684fff59cffe4ccffe5a0ffe480fff480ffe",
  "491fff780ffe4f1ffe59ffff580ffe480ffec0ffffcf0ffff1fffff20fffdf1fffda2fffe04fffd0dfffc4",
  "cfffdb1fffd00fffef4fffc00fffc00fffcf1fffd5ffffc44fffc00fffe0fff6fffff7f1fffff22ff7ff1f",
  "f7fa2ff7f04ff7f1dff7fffffffa0ffff00ff6f00ff6f00ff6f98ffeff1ff6f1fff7f88ffef00ffff0fff2",
  "efcff6e1fffbf28ff3ffdff7faaff3e4dff7f0cff2e4cff6fa9ff2e08ff2f19ff3f08ff2e08ff2ef9ff3f1",
  "fff3e08ffae08ff2efffff7f0fff61ffff720fff7f1g10/44fff70cffff4cfff7b1fff700fff600fff600f",
  "ff689fffef1fff71ffff600ffff88fffe8fff25f5ff659fffb5a0ff3fffffffa2ff37c4ff759dff35ccff6",
  "5a0ff2580ff2580ff2580ff2580ff27f1ff259fff3f8fffa580ff3f0fff2cfbffaeffffbd20ff3df1ff3da",
  "2ff3e04ff3d4cff6c4cff6df0ff2c00ff2e44ff7c00ff2c00ff2cf3ff2f9fffbc10ffbc00ff2c3fff36f8f",
  "f34ffffff2aff37f9ff3daaff360cfff50cff344cff75b9ff3508ff3608ff3408ff3408ff34f9fff51fff3",
  "408fff5f8ff3e1fff35f3ff37ffffff3fff35ffff7dffffff1ffff51dff355dff75f5ff7511ff3533ff371",
  "1ff3555ff75f1ff351fff3555fff555ff7ddfffecf0ffa41fffb520ffb5ffffbda2ffb604ffb50fffa44cf",
  "fe5a2ffa600ffa400ffa422ffa700ffa4f9ffad5ffff400ffa401ffad4fff74f0ff345ffff5fffffff1fff",
  "df2ff37f5ff354dff344fff75e0ff3540ff3440ff3440ff34c8ffbcf1ff355fff74ffffff40ff3d5fff75f",
  "1ff35ffffb7f1ff3fffffffb3ff37f5ff353fff37ffffffb1ff3511ff3511ff3555ff7533ff37f1ff351ff",
  "f3533ffb733ff3f0fff25f2ff271fffbf3fff35f3ff3ff2ff37ffffff0eff354fff75b2ff2502ff2502ff2",
  "502ff258affadf3ff271fff3502ffb5g10/2ff0ff24ffffb7f0ff35f1ff3df2ff36f4ff35fffffffcff65f",
  "1ff26fffffff0ff24f0ff24f0ff24f5ff65fffff6f4ffe4f1fffc0fff24fffff41fffb52fff35ffff7daff",
  "f360fff351fff244fff65g12/0fff240fff240fff24ffff6f3fff361fffaf2fff2e2fff26f2ff2fffffff2",
  "2fff7f3ff3fb3fff726ff37feff266eff67fffffff2ff2f2fff2622ff2632ff26f3ff273fff3622ffa722f",
  "f2e4ffff4f4ff645ffff564ff75ffffffe6ff7644ff7fffffff5dff7fefff644ffff444ff64f4ff6445ff6",
  "4f5ff655fff7444ffe444ff7c"]

/-- Packed bitset 2 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask2 : Nat := sunMask% [
  "g12/bfffff6bg16/3fffff3fffffeeg16/3effffbbffff7bg16/2afffffbg23/5fffffdffffeeffffd6g17",
  "/5g10/ddffffe5ffffd7g16/dfffffc4ffffag17/bbfffffbg10/eeffffaffffffeg11/bfffffeffffafff",
  "fffbg16/eeg10/5g17/6g17/4g11/eg17/5fffffdg23/6fffffeg12/cffffdfffffeeg10/efffffddg17/c",
  "ffffdffffffcffffefffffdg23/eeffff6ffffffeffff5fffff64fffffdffffe6g10/7dg16/75fffff4fff",
  "fc5ffff55g16/44g17/3g11/2g11/efffff6g29/bfffff3g23/efffff6ffff4g11/5fffff6g23/4g11/eg1",
  "1/5fffff4g23/5fffff4fffffeffffff6ffffbg12/3g10/26g10/6effffb7ffff37ffff3affff2fffff33g",
  "22/22g11/2g17/3g11/6fffffeg11/2g11/2fffff3g23/2fffff3g11/9ffff5fffff75fffffdfffff7ffff",
  "f5ffff1dg10/b1ffff11fffff1g10/11g16/91ffff1g113/9g11/bfffff3ffffff3g10/37ffff1dffff7ff",
  "fffb1ffff11g10/1fffff11g17/1ffff19g11/8g10/bbfffff9ffffeeffffaeffff9cffffeeffffaaffff9",
  "9ffffbaffffbbffffdbg16/c8ffff8cg131/7fffff3fffff7fffff5g17/3g11/1fffffdfffffbg17/bffff",
  "f1ffff8g11/9fffffecg10/eeffffddffffccffffeeffffa9ffff99ffffddffffcdffffdbg16/a8ffff8ag",
  "16/5fffff3g17/7fffff5fffff7g17/bfffff1fffffdg17/1fffffdg12/dg11/8g11/efffffcg11/efffff",
  "afffffdfffffbfffff9g29/8ffff9g17/3g17/3fffff7g17/5fffff5fffffdfffff9g17/1fffffdfffffbg",
  "17/ag11/efffff8fffffcfffffeg11/bfffff9fffffdg23/8g18/bg10/7g23/5dffff7ffffffdg10/7bfff",
  "ffbffff5dg16/5dffff5g12/9g11/5g17/5g17/7fffff3fffffbfffff3fffff9g17/bfffff1ffff5ffffff",
  "7ffffdg12/dfffff7fffff7ffff7dffff7ffffff1ffffd1ffff73ffff51ffffd9g22/51ffffdg30/7fffff",
  "7ffffbg11/b3g10/dfffffd7ffffb3g17/3ffffb3ffff7ffffff3ffffbfffff7ffffffbfffff7g10/1ffff",
  "f7fffffb7ffff1bffff13ffff57ffff9bg16/13g17/1g11/0g11/efffff4g17/1g11/0fffff9fffff1g17/",
  "4fffff1ffff1g17/2g17/0fffff1fffffeg17/9fffff0fffff1g17/1fffff2fffff6ffffff6g17/7g10/e6",
  "g10/6eg16/7fffffe7fffff7g16/eeffffeeffff6ffffff6ffff7fffff6eg10/e6g34/7efffff7ffff7g17",
  "/eeffffeeffff"]

/-- Packed bitset 3 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask3 : Nat := sunMask% [
  "g78/7g17/eg90/7g23/effffeg95/eeg10/7g47/eg17/7g35/eg12/eg94/eeffff6g30/7g41/7g22/67g17",
  "/7g23/eg41/7g23/eg10/6g11/7g29/eg11/eg11/7g29/7fffff6g12/6g40/7g17/7g35/76g11/6g17/7g1",
  "7/eg11/eg17/7g23/6fffff7g1072/7g167/7g17/7g11/7g17/7fffff7g108/7g35/7g16/7g17/7g36/7g3",
  "5/7g41/7fffff7g17/7fffff7g35/7g16/7g24/7g22/7g18/7g23/eg47/7g23/7ffff7g47/eg29/7g17/7g",
  "11/effffffeg88/eeffffeeffffeffffffeg88/eeffffeeffff"]

/-- Packed bitset 4 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask4 : Nat := sunMask% [
  "g36/bfffffbg84/dg35/dg52/ag17/bbg16/eeg29/effffag24/eg10/dg65/dg35/eg12/cg10/eeg16/ddg",
  "29/cffffeg29/eg12/eg23/eg29/dfffffcffffcffffffdg17/cg17/bg65/bg23/eg10/cg17/eg23/cg59/",
  "dfffffeg47/eg11/bffffffaffffafffffbg23/ag12/ag29/eg17/ag41/bg17/bg53/bfffffbg29/bg118/",
  "dg59/dg11/dg29/dg258/dg17/bg11/9g29/bg136/bg23/dg29/9g29/dg66/dg214/bg54/bg34/dg59/dg2",
  "21/dg54/bg41/bg125/9g29/dg17/9g11/8fffffbfffffdg17/cg10/9g17/bg23/9g23/dfffff8fffffbg2",
  "3/ag53/eg23/eg66/eg35/eg40/"]

/-- Packed bitset 5 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask5 : Nat := sunMask% [
  "g127/dg17/7g17/dg10/dg12/7g22/efffffeg71/eg24/eg10/dg35/dg29/dg35/eg12/cg11/eg52/eg29/",
  "eg120/7g11/eg11/eg41/7g23/eg10/cg11/dg29/eg11/eg53/effffff6g29/7g10/eeg11/7g10/effffff",
  "7g22/eg12/6g29/7fffffeg11/eg41/7g226/dg54/dffffddg10/dg24/dg263/dg70/eg35/dg11/efffffe",
  "fffffdfffffdfffffeg29/eg17/dg132/dg142/dg467/dg30/7fffff7g34/d7fffff7g17/7g17/7g23/7g2",
  "8/dfffffdfffffd7g23/7g17/dg29/5g35/dfffff5g28/dg35/dg11/eg23/dg29/eg12/eg40/eeg22/eg42",
  "/eg11/eg88/"]

/-- Packed bitset 6 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask6 : Nat := sunMask% [
  "g18/7g17/bfffffbg30/bffff7g18/eg118/ag35/eg30/eg29/eg10/7g35/eg11/eg17/7g35/eg12/eg59/",
  "eg34/efffff6ffffffeg10/7g11/eeg28/7ffffffeg10/7g18/eg17/bg11/bg53/bg23/eg10/6g17/7g23/",
  "eg11/eg47/7g120/ag17/bg17/eg11/eg59/bg34/bg17/bbfffffbg34/bg228/eg11/bg11/eg11/eg17/bf",
  "ffffefffffbg23/eg143/bg208/bg323/bg96/bg10/7g29/7g17/7bg10/7g23/7g72/bg40/7g47/7g12/bf",
  "fff7bfffffbg28/7g228/bg11/bg11/eg35/bg29/eg10/bg17/3g47/bg11/3g29/eg35/eg71/eg29/eeg35",
  "/eg40/"]

/-- Packed bitset 7 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask7 : Nat := sunMask% [
  "ffffbg31/bfffffbg21/efffffbg29/eg18/dfffffffdg35/dfffffffffeg11/dg29/ebfffffffff7fffff",
  "fffbff3g11/7fffff3fbg15/bg13/bfff7g25/bfffff5ffffeg11/7g10/7g11/7g18/6fffffe5ffff77fff",
  "7g23/e6ffffeefffff7fdg15/5g12/dffff5fffffdfffff7fdg11/dfff7g25/dg14/76ffff77ffffff7fff",
  "7fffff7fffff77ffffffdfff7g13/7dff76fdfff6dfffff5dg17/dfff6g13/3ffeffffff7fffff7ffff7g1",
  "7/6g17/eff7fff7f3ff7g23/eeffff6e5fff76fffffdffffbdffffbdg10/77ffffff5ffffcg11/6g16/2dg",
  "22/af5fffffffff77ffff67fffff7g19/7fff7g10/77fbfff7b7ff67fbffffbfff6fb3g22/bfff6fffffbf",
  "f3ff67g16/bdg10/bdffff6fffff77f3ffag11/b4g25/3fffffffffcg108/1ffffffbffbfffffff39ffbg1",
  "3/9fffff1g15/af39ffef5fffff3fffbff9ffbg14/9ffeg223/dffffdf1g11/9g16/95fffdfffffcffffff",
  "f1ffff95fffef5fffdf3ffff9ffffdg18/9ffffe7fff7g14/7ff7g14/5ff7fbfff7ffffffff3g10/73ffff",
  "fbff7g20/bffffbg120/7fff7ffffff3ffff7g12/7ffff75g12/dfff7ffffffdffff757g23/dffffdfffff",
  "dfffffffffeffffffffdg16/ddg20/efddffeddg35/dg118/efbg10/bbg16/bg10/eg12/bbffbefffffffb",
  "g23/bg52/9g24/bg34/dffffdg113/df3ff3ffffffdg11/df7ff7ff7fffdfffffdffff7ff3ff3ff3ff3ff3",
  "fffff3ff3dfbffbdg23/dg55/9g16/dg24/bffbfffffff5ffff5ffffbfffffbf7fffbfffffbffffff7ffff",
  "ff5ffff57ffff7ffffbf5ffff55fffb55fffffdfffbdg16/bg14/9g20/3ffffffff5ff3dg10/67f9ff2fff",
  "fffff1fff4fbff2ffbg17/5ffe6fffffc9g16/53fffb5g10/76ffffff9ffff4g18/dffff41fff2fdg21/af",
  "3fff6efffffff7ff7g12/7ffff7ff7fffff7ff7ffffff7ffff77fffffff7ff7ffffff6ffff7g24/7ffffff",
  "7ffff7g11/77ffff7g10/77ffff7fffffff7fffffffff7f7ffff7fffff7ffff6g29/7f"]

/-- Packed bitset 8 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask8 : Nat := sunMask% [
  "g36/bfffffbg84/dg35/dg71/bg88/dg143/dg113/dg24/dffffdg24/dg17/bg100/dg41/dg59/dg60/bg1",
  "1/bffffbg29/bg12/bg47/bg41/bg118/9g17/bg17/9fffff9g29/bg258/9g11/9g17/dg17/9g11/dg77/d",
  "g29/bg29/bg136/bg53/dg29/dg371/9g24/bg34/dg276/9g16/dg24/bg125/dg29/dg17/9g11/9g11/bg1",
  "7/dg10/bg17/bg23/9g29/9fffffdg23/bg221/"]

/-- Packed bitset 9 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask9 : Nat := sunMask% [
  "ff5fc4ff4fff4f4ff6fffff4ff4fcc4f4fc45f5fd57f7ff7ff4fc46fffc4ffffff4f4fc45f5ff5efefffef",
  "6fe6ffffff4f5fc56f4fecfffffff45fcc64fffefd4ffc4f4fcc447fcc555fdd666fefffffff7dffdd777f",
  "ff4f4fccffffff676fefc44fcf5ddfff44dfcd6c4fcc4c5fd4f45fd44c4ff4fdfff45f7fdd444fd4555fd5",
  "666ff6444fd4ffffdfffffff4f4fd44f4ff5676ff6ffffff5d5ff5445fd5ffffff445fd6f44fcff44fc6fd",
  "4ff64f7fceffffff555fdf666fe6c44fc66cffcf555fdf4f4fc6444ff6ffefeecf4fc65d5ff7445fc7ecef",
  "cecfffccfeffcfccffccfdffffcfffeccfffcdg12/ccffccg10/ddffffeeffffffefffeeccffccffffffef",
  "ffcdecffec6d5ffef77fe6454fc6ffffff6f4fcef54ff6777ff767efe6454fc67fffe65f5ff74f4fc647ff",
  "f7776fe6c54fc67d5ff7455fd7654feef5ffd5f5ffd5f4ffc4fd5ffcff5fcef44fcff55fd5f66fe6ff4fc4",
  "ffffe7ffffffff4fd5f55ff5f76fe6fe6ff6ffdffdf4dfcfffffff465fc5ffffff464fc4ff4ff44fcfdc57",
  "5fd55fffd566efe657ffd56effc4777ff74fcfc4465ff4777ff7ce4fc45f5ff5465fc7666feeccdfcefccf",
  "cffddfdfffeffeffffffcdcfceddffdfefefeefffffffdffdfffffffcfcfcfcfcfffefefeeccffcedddfff",
  "ccffcfeeefeff65fc4f66feff64fc4ff5ff5ffffccfeeffcf75ff5f6ffeefffffffeffc4f77ff7ff4fc4f7",
  "5ff5f76fe6f64fd4ffdffff65fc5f64fcc645ff4fccfccf44fe4fd4ff64fcfcc444fccf55fd766eff6fccf",
  "cc6cffcc555fd5ff4fc454fff4676feec44fdf5d5ff5455fc5g114/dcdfdcfcffdfdecfdcffcffcdfcfdcf",
  "ffffffddfdfffeffefccfdefcfffcdddfdfdfcfdcdccffcffefffdccfdefddffddcdfddffffff445fccfff",
  "fff444fc4fd4ff44fcfcc4ccfe4ddfffd7f7ff7c64fc4ffffff55ffd76f6fe6555ff7f77fe6f46fc4dfdff",
  "d55ffdde45fcc44ffc4f4ffc444ffc4fffff64fffdcf4ffc4f5ffd567ffe67fffd57dffd555ffd55fffc46",
  "6fff67fffe6ceffcc5dfff544ffc564ffccf45fc6f44fd4464fd4fd4ffc4f4fcc454fc4777ff77f7fffcfc",
  "ffcfeffccffffff6f6fe6c44ff4ffeffed55ff55d7ff5445fc5664fec44dfd6ff5fd6464fd6fdcffe4f4ff",
  "f444ffe555fd7666ff6464fd66cffd657ffdf4f4fd6454ff6676ff6d4cfd65d5ff744ffd7644ffef45fd6f",
  "44fd6ff4fd6fdfff7ff4ffef46fd6f55ff7ff6ff6f44fdffcffd6f55fd7ff4fd7f4cff6f7effef44fd6fd5",
  "ff7fc5fd7fcffdefddfdffddfddfddfddffdffdffdfddfddfddfddfdffffffffddffffdffddffdfddffdfd",
  "dg13/ddfddfddffdfddfddffdfdfc45fceff4fccf44fccfd4ffcff4fcc666fee555ffd666fee444fcc6cff",
  "cc75ffdd4f4fdccccffc676feec44fcc5dfffd445ffde44fcc4f5fc4ff4fc44f6fc4ffcff44fffcc4f5fc4",
  "5fdff56f6fe65f4fe66fffdf7f5fd55fffc44ffff46fefe6cf4fc45f7ff56f5fc56f4fccffffffff7ff75d",
  "5fd5ff5ff55f5fdd5d5fd55d5fff7ffff75d5fd57dffd55f5fff5f5fd55d5ff5ffffffdd5fd5dfdffd5d5f",
  "f57d5fddg115/55fd7dddffffd5ff7fffffff55fd7555fd7777ff7fffffffdffd75f5fd77f5fd77f5ff777",
  "7ff7ffffffdd5ff7555fd7f55fdf4f5fd4f4ffd6444fd4fd6ffd4fcfdcffffffd55ff566fff6446fff6cff",
  "d4ffffff4f4fd5444ff4676ff6d46fd45d5ff5545fd5674fdfd57fd5f75ff5ffffffff5ff5ffffff555fd5",
  "555fd577fff755ffd57dffd5555fffff5fd5555ff5ffffffd55fd5fd5fff555fd57f5fdd555fddf45fc46f",
  "7fe6fd5ff44f5fcc445fc4755fd7ff7fe6ffffff6cffc477fff76f5fe4445ff4f77fe6d45fcf5d5ff566ff",
  "f7645fec765fcff66fc5ffffffff5ff56f5fed66ffdf777fd5676fe7f74fcd6fffc777dfdd6f4fe5764ff7",
  "676fe7ff4fc57f5ff7667fc5766fed6c7fc4fc7fc4fffffffd6ff46f6ffc74ffc4f57fd566ffe666ffe6fe",
  "ffe6ffffff6f6fc4e46ff567eff7e46fcc7dfff5667fc5646fccc55fd4f44fc4464fd4fd4ff4ffffff454f",
  "e47f5fd5666fe6ffffff6dffc4ffffff4fffcf46fff46f6ff6d44fc47d5ff544dffd64ffcc"]

/-- Packed bitset 10 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask10 : Nat := sunMask% [
  "ff5fc4ff4fff4f4ff4fffff4ff4fcc4f4fc45f5fd57f7ff7ff4fc46fffc4ffffff4f4fc45f5ff56f6fffef",
  "6fe6ffffff4f5fc56f4fccfffffff45fcc44fffefd4ffc4f4fcc445fcc555fdd666fefffffff7dffdd777f",
  "ff4f4fccffffff676fefc44fcf5d5fff445fcd644fcc445fd4f45fd4444ff4fdfff45f5fdd444fd4555fd5",
  "666ff6444fd4ffffdfffffff4f4fd44f4ff5676ff6ffffff5d5ff5445fd5ffffff445fd6f44fcff44fc6fd",
  "4ff64f5fceffffff555fdf666fe6444fc66cffcf555fd74f4fc6444ff6ffefeecf4fc65d5ff7445fc7eccf",
  "cecfffccfcffcfccffccfdffffcfffcccfffcdg12/ccffccffffffdfffddffffeeffffffefffeeccffccff",
  "ffffcfffcdecffcc455ff6f77fe6454fc6ffffff4f4fcef54ff6777ff7676fe6454fc67fffe65f5ff74f4f",
  "c645fff7776fe6c54fc65d5ff7455fd7654fcef5ffd5f5ffd5f4ffc4fd5ff4ff5fcef44fcff55fd5f66fe6",
  "ff4fc4ffffe7ffffffff4fd5f55ff5f76fe6f66ff6ffdffdf45fc7ffffff465fc5ffffff464fc4ff4ff44f",
  "4fdc575fd55fffd5666fe657ffd56effc4777ff74f4fc4465ff4777ff7c64fc45f5ff5465fc7666feeccdf",
  "cefccfcfdddfdfffeffeffffffcdcfcedddfdfefefeefffffffdffdfffffffcfcfcfcfcfffefefeeccffce",
  "dddfffccdfcfeeefeff65fc4f66feff64fc4ff5ff5ffffccfecffcf75fd5f6ffe6fffffffeffc4f77ff7ff",
  "4fc4f75ff5f76fe6f64fd4ff5ffff65fc5f64fcc445ff4fccfccf44fc4fd4ff64f4fcc444fc4f55fd7666f",
  "f6fccfcc6cffc4555fd5ff4fc454fff4676fe6c44fdf5d5ff5455fc5g114/dcdfdcfcffdfdccfdcffcffcd",
  "fcfdcffffffdddfdfffeffefccfdefcffdcdddfdfdfcfdcdccffcffefffdccfdedddffddcdfddffffff445",
  "fc4ffffff444fc4fd4ff44f4fcc444fc4dddfdd777ff7444fc4ffffff55ffd76f6fe6555ff7f77fe6f44fc",
  "4dfdffd55ffd5645fcc44ffc4f4ffc444ffc4fffff64fffdcf4ffc4f5ffd567ffe65fffd57dffd555ffd55",
  "fffc466fff677ffe6ccffcc5dfff544ffc564ffccf45fc4f44fd4444fd4fd4ff44f4fcc454fc4777ff77f7",
  "fffcfcffcfcffccffffff6f6fe6444ff4ffeffed55ff55d5ff5445fc5644fcc445fd6ff5fd6444fd6fdcff",
  "e4f4fdf444ff6555fd7666ff6444fd66cffd655ffdf4f4fd6454ff6676ff6d44fd65d5ff744ffd7644ffef",
  "45fd6f44fd6ff4fd6fdfff7ff4ffef44fd6f55ff7ff6ff6f44fdffcffd6f55fd7ff4fd7f44ff6f76ff6f44",
  "fd6fd5ff7f45fd7f4ffdefddfdffddfddfddfddfddffdffdfddfddfddfddfdffffffffddfdffdffddffdfd",
  "dffdfddg13/ddfddfddffdfddfddffdfdf445fccff4fccf44fccfd4ffcff4fcc666fee555ffd666fee444f",
  "cc6cffcc55ffdd4f4fdccccffc676feec44fcc5dfffd445ffd644fcc4f5fc4ff4fc44f4fc4ff4ff44fffcc",
  "4f5fc45f5ff56f6fe65f4fc66fffdf5f5fd55fffc44ffff46f6fe6cf4fc45f5ff54f5fc56f4fccffffffff",
  "7ff75d5fd5ff5ff55f5fdd5d5fd55d5fff7f7ff75d5fd57dffd55f5fff5f5fd55d5ff5ffffffdd5fd5dfdf",
  "fd5d5fd57d5fddg115/55fd7dddffffd5ff7fffffff55fd7555fd7777ff7fffffffdffd75f5fd75f5fd75f",
  "5ff7777ff7ffffff5d5ff7555fd7f55fdf4f5fd4f4ffd4444fd4fd4ff54f4fdcffffff555ff566fff6444f",
  "ff6cffd4ffffff4f4fd5444ff4676ff6d44fd45d5ff5545fd5654fdf555fd5f55fd5ffffffff5ff5ffffff",
  "555fd5555fd5777ff755ffd57dffd5555fdfff5fd5555ff5ffffffd55fd5fd5fff555fd57f5fdd555fd5f4",
  "5fc46f7fe6fd5ff44f5fcc445fc4555fd7ff7fe6ffffff6cffc477fff74f5fc4445ff4f77fe6d45fcf5d5f",
  "f5667ff7645fcc765fcff64fc5ffffffff5ff56f5fcd66ffdf775fd5676fe7f74fc56fffc7775fd56f4fc5",
  "764ff7676fe7ff4fc57f5ff7665fc5764fcd647fc4f47fc4fffffffd6ff46f6ffc74ffc4757fd5667fe666",
  "ffe6feffe6ffffff6f6fc4646ff5676ff7e46fc47dfff5647fc5646fcc455fd4f44fc4444fd4fd4ff4ffff",
  "ff454fc45f5fd5666fe6ffffff6dffc4ffffff4fffcf44fff4676ff6d44fc45d5ff5445ff564ffcc"]

/-- Packed bitset 11 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask11 : Nat := sunMask% [
  "2ff3aafffffff2f2aa33f3bb26ffefffffffbff2afb7ffbb22f7aa66f6fe77f7fffffffff2f2aa76f6feb3",
  "fbff2af2faa6f2aa22fbbafff2fffff32afff2aaf3f33bf2f26ffff22affff2ff6ff2af2f22af7f77fffff",
  "fff3f33ff2f22afefefffffffffef66ef6f2aef2f33aeffffafaffaafaffaeffffffaaffaaaaffaabg12/a",
  "ffbag10/bbg10/eefeffeeffffffaaffaaaeffaefeffba3fff3b3fff3bfff3ea3ff33b2fff2afff22abff3",
  "afffff7e2ff2fa6ff66effffff3ff33ffff23b7ff66efffbbfeff66fffffff2ffbfa2ff32ba2f32bf3f7bb",
  "33f33ba2f22f22f22bbfff2ffffffb22f22b66f66ffffffff2f23ff2f22b76f66fb3f33g13/22f33baffaf",
  "aaafbeaffffffbbfffbbffbfbfffffffffeefbffffbbafaeafefeeefffffffafafffafafafefeeebbfbffa",
  "affeaeefefeaafffa2ff2fa22f36bf2f7ea33f3fb2ff26a2af26abff26fa6fffaffffff66f66e33f3fb22f",
  "26ff2f26afffeeeb3f37ffaf26aaefeea22f37a6ff6fe6ff32affffaa7ff33f6ff22afffffffff33fefff2",
  "aeffeaf6fffee7ff77f7ff33ffff22a7ff66efffbff6ff22b6ff2aa6ff33a7ff76eb6f3eff6f2ea77f77f3",
  "2f26a32f26afffffff7ff6e3ff26f76fe6ef3f37f72ff7ff2f26a77f66eb7f37f3af26a36f2ee32f37bfff",
  "fff62f33af2faabf3ff3b62f22a73ff3bfff22fe6ff2a73f33b66fe6e77f77f62f32ff2fa2a77f77ff3f33",
  "feaf22a66f6ee62f37aaffffbabfbabfbfaabbffbfbebfaabaffaebfffaafafffag10/eefbbfbfbabfaaff",
  "bfaabfffeffbffbbfabfaebffffffabfbbb2fff2a22ff2af2ffab3fff3b22ff2af7ff3bffff6fb7ff3b2ff",
  "f2a76ff6e33ff3b66ff6ff3ff2af7ff6eb3ff3feaffaa26ffaa22ff3aaffaaa26f32ff2faaa3ff37b2ff22",
  "eaffaaabff26fa6ffaa22f2aa66fe6f33f33b23ff2ffff22a76f6eeb3f33f2af2fbffffff32f33afff36b2",
  "2fb6bf2f2ff33f37b62f26b62f26bbffaefa6ff6b22f2ef66f66f73fffb32f26ff2f26b76f66fb3f37f2bf",
  "a6b26f2ef22ff7bg108/2ff26b2ff36bfff2ef3ff37ffff26b2ff2fbbfff7fafff6b2ff66bfff66f3ff37b",
  "2ffa6ffff27b7ffeefbff37f2ff26bafffebaff37bffffff22f3aaf2faaabbffbf22f22a6af22abff22fff",
  "ffffa2fa2ef7f77f33ff7b33f37ff6f66e7ff76efbfbbf2ff62a2ef3aa33ffbb2ff22b2ff36af2f2aa77f7",
  "7f62f22bfafaafbff2afefffaa32f22af7f7ffffffff2af22ff6f66efffeefb3f73f3bf33f66f2ae22f33a",
  "fff22af2f32af2ffaaf3fb3ff2f62af3f26efffa2ff6fffbf2f32af6f66ef7f33bf2ff2ff3ff2af6fe6ef3",
  "f73ffaf22af6f2aaf6f33ag108/bffbbbbffbfbfffbbbbffbfbbffbbbbffbfffffbbfbfffbbbffbbbfffff",
  "ffffbbbfffffffffbbbffffffbffbbfbffbbbfffbfbbffbbb2fff6bf2f32bf2faab3bf33f22f22b22f6ffb",
  "ff6bfa6ff2bffffff66ff6fffffff22f22ff2f23b76f66fb3f33f2bf62b76f2fb23f33bfff2aa2af3eafff",
  "2aa33f3bf2ff2aa22f2aabff2afa6ffaa66f6ee66f6ee37ffbbaafaaff2f2ab76f6eeb3ffbf2af2aa2ef2a",
  "a22f3bf7ff33f3bf73bffffff33f33bffffff33ff3bfff33fb7ff3b33f33b77ff7f33f3ff33f33ffff33bf",
  "fffffbff3ff3bf33bf7f3bb33f33bfff77ffffffff3f3bbb3f3ffb3f33bb3f33bfff33fb7ff3bb3f33bf7f",
  "f7ff3f3ffb3f33ff3f33bfffffffbfbbfbbf33bb7f3bbb3f33f3ff37bg12/33f37bbbfbffffffffbff37fb",
  "fff7b3ff37b77f77ff3f37bf7f37ff7f37b77f77fbbf37fffffff3ff3fb33f37b6ff63a67f3faf6f3be77f",
  "73bffffff7ff2bafff33ff6ff7a66fffb76f67e77fbbb67f27ff6f23e76f67ef7f37ffff23a67f6be66f73",
  "a2ff32a33f3bbf2f3aa37f37bf6f76effffffbff32fa6ff2a22f32afff76e77ff7f22f32ff6f32e7ff76eb",
  "3f33f2bf3fa26f3ae66ff7f2ff22a3af32bfffffff7f33b62f22bffffffbff22fb6ff2a32f22e66f66efff",
  "fff62ff2ff2fffaf6f66fb7f33f2bf22a26ffaa22fbbfaff72aa6f72af6f6af3ff73bffffff66ff6ebff62",
  "fefff6e27ff2a66ff6effffff2ef63ff6f62a76fe7fb7ff3f2ef6aa26f6aa66f73a"]

/-- Packed bitset 12 in the quad geo3r05pos x certificate. -/
noncomputable def certificateQuadGeo3R05PosXMask12 : Nat := sunMask% [
  "2ff3aafffffff2f2aa33f3bb22ffafffffffbff2afb7ffbb22f3aa66f6fe77f7fffffffff2f2aa76f6feb3",
  "f3ff2af2fa26f2aa22f3bafff2fffff32afff2aaf3f33bf2f22ffff22affff2ff6ff2af2f22af7f77fffff",
  "fff3f33ff2f22af6f6fffffffffef66ef6f2aef2f33aaffffafaffaafaffaaffffffaaffaaaaffaabg12/a",
  "ffbafffffffbffbbg10/eefeffeeffffffaaffaaaeffaefaffba3fff3b3fff3bfff3aa3ff33b2fff2afff2",
  "2abff32fffff7e2ff2fa6ff66effffff3ff33ffff23b7ff66efffbbf6ff66fffffff2ff33a2ff32b22f32b",
  "f3f3bb33f33b22f22f22f22bbfff2ffffffb22f22b66f66ffffffff2f23ff2f22b76f66fb3f33g13/22f33",
  "baffafaaafbeaffffffbbfbfbbbfbfbfffffffffeefbffffbbafaeafefeeefffffffafafffafafafefeeeb",
  "bfbffaaffeaeefefeaafbfa2ff2fa22f36bf2f3ea33f3fb2ff26a22f26abff26fa6fffaffffff66f66e33f",
  "37b22f26ff2f26afffeeeb3f37ffaf26aaefaea22f37a6ff6fe6ff32affffaa7ff33b6ff22afffffffff33",
  "fefff2aeffaaf6fff6e7ff77f7ff33ffff22a7ff66efff3ff6ff22b6ff2aa6ff33a7ff76e32f36ff2f2ea7",
  "7f77f32f26a32f26afffffff7ff6e3ff26f76f66ef3f37f32ff7ff2f26a77f66eb3f37f3af26a36f2ee32f",
  "37bffffff62f33af2f2abf3ff3b62f22a73ff3bfff22fe6ff2a73f33b66f66e77f77f62f32ff2f22a77f77",
  "ff3f33f6af22a66f6ee62f33aaffffbabfbabfbfaabbbfbbbabfaabaffaabfffaafafffag10/eefbbfbfba",
  "bfaaffbfaabfffeffbbfbbfabfaabffffffabfbbb2fff2a22ff2af2ffab3fff3b22ff2af3ff3bffff6fb7f",
  "f3b2fff2a76ff6e33ff3b66ff6ff3ff2a77ff6eb3ff3faaffaa26ffaa22ff3aaffaaa22f32ff2f2aa3ff33",
  "b2ff22eaffaaabff22fa6ff2a22f22a66f66f33f33b23ff2ffff22a76f66eb3f33f2af2fbffffff32f33af",
  "ff36b22f36bf2f2fb33f37b22f26b22f26bbffaefa6ff6b22f26f66f66f33fffb32f26ff2f26b76f66fb3f",
  "37f2bf26b26f2ef22ff7bg108/2ff26b2ff36bfff2ef3ff37ffff26b2ff2fbbfff7fafff6b2ff26bfff66f",
  "3ff37b2ff26ffff27b7ff66fbff37f2ff26b2fffeb2ff37bffffff22f32af2f2aabbfbbf22f22a22f22abf",
  "f22fffffff22f22e77f77f33ff3b33f33ff6f66e7ff76efbfbbf2ff22a26f3aa33ff3b2ff22b2ff32af2f2",
  "aa77f77f22f22bfafaafbff22fafffaa32f22af7f7ffffffff22f22ff6f66efffeefb3f33f3bf33f26f2ae",
  "22f33afff22af2f32af2ffaaf3f33ff2f22af3f22efff22ff6fffbf2f32af6f66ef3f33bf2ff2ff3ff2af6",
  "f66ef3f33ffaf22af6f2aaf2f33ag108/bffbbbbffbfbfffbbbbffbfbbffbbbbffbbfbffbbfbfffbbbffbb",
  "bfffffffffbbbfffffffffbbbffffffbffbbfbffbbbfffbfbbffbbb2fff2bf2f32bf2f2ab33f33f22f22b2",
  "2f2ffbff23fa6ff2bffffff66ff6fffffff22f22ff2f23b76f66fb3f33f2bf22b36f2fb23f33bfff2aa22f",
  "3aafff2aa33f3bf2ff2aa22f2aabff2afa6ffaa66f6ee66f6ee33ffbbaafaaff2f2ab76f6eeb3ffbf2af2a",
  "a26f2aa22f3bf3ff33b33f33bffffff33f33bffffff33ff3bfff33fb7ff3b33f33b77f77f33f3ff33f33ff",
  "ff33bffffffbff3ff3bf33bf7f3bb33f33bfff77ffffffff3f3bbb3f3ffb3f33bb3f33bfff33fb7ff3bb3f",
  "33bf7f77ff3f3ffb3f33ff3f33bfffffffbfbbfbbf33bb7f3bbb3f33f3ff37bg12/33f37bbbfbffffffffb",
  "ff37fbfff7b3ff37b77f77ff3f37bf3f37ff3f37b77f77fb3f37fffffff3ff3fb33f37b6ff23a67f3faf6f",
  "3ba77f33bffffff7ff23afff33ff6ff3a66fffb76f67e77f33b67f23ff6f23e76f67ef7f33ffff23a67f2b",
  "e66f33a2ff32a33f33bf2f3aa33f33bf6f76effffffbff32fa6ff2a22f32afff76e77ff7f22f32ff2f32e7",
  "ff76eb3f33f2bf3fa26f3ae66f77f2ff22a32f32bfffffff3f33b22f22bffffffbff22fb6ff2a32f22e66f",
  "66effffff22ff2ff2fffa76f66fb3f33f2bf22a26ffaa22f33f2ff72a26f72af6f6af37f73bffffff66ff6",
  "ebff62fefff6e27ff2a66f76effffff26f63ff6f62a76f67fb7ff3f2ef62a26f6aa26f73a"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3240/"])
private noncomputable def m2 : Nat := certificateQuadGeo3R05PosXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo3R05PosXMask1
private noncomputable def m3 : Nat := certificateQuadGeo3R05PosXMask2
private noncomputable def m4 : Nat := certificateQuadGeo3R05PosXMask3
private noncomputable def m5 : Nat := certificateQuadGeo3R05PosXMask4
private noncomputable def m6 : Nat := certificateQuadGeo3R05PosXMask5
private noncomputable def m7 : Nat := certificateQuadGeo3R05PosXMask6
private noncomputable def m8 : Nat := certificateQuadGeo3R05PosXMask7
private noncomputable def m9 : Nat := certificateQuadGeo3R05PosXMask8
private noncomputable def m10 : Nat := (sunMask% ["g3240/"])
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := (sunMask% ["g3240/"])
private noncomputable def m13 : Nat := (sunMask% ["g3240/"])
private noncomputable def m14 : Nat := (sunMask% ["g3240/"])
private noncomputable def m15 : Nat := certificateQuadGeo3R05PosXMask9
private noncomputable def m15c0 : Nat := certificateQuadGeo3R05PosXMask10
private noncomputable def m16 : Nat := (sunMask% ["g3240/"])
private noncomputable def m17 : Nat := (sunMask% ["g3240/"])
private noncomputable def m18 : Nat := (sunMask% ["g3240/"])
private noncomputable def m19 : Nat := (sunMask% ["g3240/"])
private noncomputable def m20 : Nat := certificateQuadGeo3R05PosXMask11
private noncomputable def m20c0 : Nat := certificateQuadGeo3R05PosXMask12
private noncomputable def m21 : Nat := (sunMask% ["g3240/"])
private noncomputable def m22 : Nat := (sunMask% ["g3240/"])
private noncomputable def m23 : Nat := (sunMask% ["g3240/"])
private noncomputable def m24 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [8092]
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 30 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [69882, 51544, 8135, 20149, 141153, 20323, 20348, 8264, 277650, 28378, 75807, 48301, 198007,
    361, 224055, 76933, 20473, 75899, 25836, 25605, 75842, 51947, 228193, 32713, 76723, 32331,
    192649, 8330, 8336, 184395, 224040, 28418, 92479, 59402, 36365, 104440, 253518, 25736, 47706,
    271500, 288621, 8820, 25727, 136054, 25846, 28671, 20758, 8753, 108760, 39391, 173661, 224104,
    245955, 258817, 204651, 165801, 168122, 31948, 39877, 214167, 9620, 119778, 28654, 76904,
    194216, 60348, 29130, 52458, 141251, 206337, 70743, 10021, 203246, 241854, 237500, 119836,
    276361, 9929, 189849, 21083, 70651, 102635, 21211, 95257, 25999, 313920, 70833, 862, 92734,
    9392, 28731, 151173, 93372, 203346, 137808, 26354, 203253, 27559, 144185, 141227, 9010, 39504,
    93403, 141241, 123877, 75079, 74863, 52493, 116240, 145662, 70795, 26078, 207721, 52620,
    52427, 92708, 212521, 50134, 116135, 52507, 48565, 96057, 71727, 71232, 266637, 96258, 71759,
    173510, 22221, 138500, 181984, 1730, 71441, 157843, 22794, 224939, 41483, 204192, 11563,
    74980, 224981, 190773, 61842, 317845, 131263, 72497, 280381, 93032, 146709, 91421, 151235,
    168911, 76182, 80581, 10906, 257677, 11695, 21796, 22302, 26487, 21881, 144632, 276485, 50049,
    74941, 229512, 29567, 224726, 61051, 235738, 182028, 40485, 257575, 61091, 53083, 241353,
    196940, 110974, 30242, 85952, 230744, 86334, 217304, 213553, 11369, 29733, 54730, 108924,
    191466, 222749, 214351, 229361, 72041, 230842, 86028, 96458, 12111, 184523, 112295, 163887,
    163896, 12174, 169080, 229407, 12235, 37517, 265595, 263823, 260497, 156474, 41470, 63966,
    61767, 193696, 249949, 211953, 41025, 158831, 241990, 145908, 279525, 108065, 62896, 4559,
    287540, 146584, 104265, 77790, 97731, 54152, 12897, 12922, 208671, 4703, 96357, 242119,
    192785, 21754, 204980, 130348, 222733, 61908, 189287, 253679, 11714, 11102, 92577, 129104,
    240428, 3397, 77979, 163492, 266403, 30052, 61374, 2239, 50982, 26598, 165529, 271725, 129856,
    29004, 26611, 116471, 77525, 29590, 169538, 144206, 152121, 271277, 61547, 26639, 224323,
    154945, 11275, 96377, 185742, 261532, 119140, 11319, 121511, 104970, 136772, 280471, 92857,
    218114, 116538, 224562, 219637, 100826, 72715, 86447, 86885, 62158, 163456, 184960, 96439,
    137013, 13222, 144518, 41317, 197221, 83656, 100891, 82028, 158295, 37440, 41721, 86541,
    246100, 13879, 184020, 111532, 102978, 221637, 55106, 33012, 86731, 41012, 139040, 132127,
    232581, 118640, 224689, 71642, 146694, 95514, 263443, 156504, 77169, 222196, 95309, 13007,
    239395, 13009, 26176, 11063, 72599, 198095, 26535, 131233, 36768, 216886, 204173, 71297,
    71859, 135967, 23054, 138357, 213125, 246349, 80597, 54515, 137794, 230269, 142264, 230281,
    53756, 13780, 266668, 179093, 3594, 93135, 249878, 13262, 103275, 91678, 32087, 102162, 4588,
    30685, 271537, 273787, 296916, 242280, 158911, 310138, 105530, 97869, 305266, 218624, 109631,
    259093, 87562, 98003, 181103, 197686, 30833, 14324, 91808, 223950, 223636, 98051, 78321,
    169827, 169852, 225705, 254406, 132741, 299083, 159767, 225774, 148227, 254500, 266919,
    301258, 132825, 159817, 324954, 303556, 305325, 42525, 148307, 154440, 200654, 298923, 164429,
    293004, 159911, 170052, 305335, 30985, 73433, 182648, 290411, 139736, 176555, 292742, 225836,
    214945, 274646, 246629, 302191, 253775, 148449, 293258, 42684, 24137, 233289, 56139, 305373,
    221924, 66139, 181786, 279605, 229725, 282664, 324960, 242656, 211454]
private theorem eq2c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [170335, 233331, 229728, 66318, 56303, 66334, 308708, 265670, 186750, 15557, 135996, 172992,
    285560, 153265, 113425, 287863, 279744, 160608, 283785, 245272, 276942, 155723, 43738, 213748,
    204264, 209749, 295359, 24496, 226398, 279350, 6990, 92175, 24544, 302117, 128592, 324979,
    213214, 38131, 305511, 233831, 308277, 89299, 121050, 57192, 324997, 229955, 121067, 319174,
    305630, 82705, 233901, 238738, 279816, 211552, 312992, 231131, 57358, 228684, 44029, 251196,
    304790, 325010, 263348, 320364, 305709, 149659, 255470, 270386, 153521, 295969, 213788,
    316853, 76530, 90212, 149843, 321795, 321637, 305746, 288055, 266034, 17754, 260380, 136201,
    141112, 68502, 187930, 142503, 121261, 270546, 227276, 202328, 316047, 308405, 58159, 103744,
    195931, 305784, 316282, 273288, 99027, 183099, 68700, 255799, 215877, 219071, 18086, 34873,
    68720, 101919, 290632, 183991, 312348, 18297, 134837, 300139, 313158, 68794, 202456, 58443,
    179985, 297649, 18398, 181385, 305828, 101940, 258582, 305851, 304174, 300166, 298425, 90606,
    296433, 99317, 212885, 178167, 175133, 262932, 165294, 264925, 300393, 185300, 287320, 305899,
    162455, 90836, 298324, 305933, 189145, 221470, 153790, 19495, 156633, 319678, 317322, 76626,
    285005, 247768, 258659, 69535, 293876, 107276, 304228, 251782, 31615, 174807, 292790, 325030,
    216192, 107360, 128073, 211879, 100016, 80202, 115681, 25160, 45488, 293951, 154310, 115725,
    271012, 271054, 45638]
private theorem eq2c450 : m2c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [22, 20084, 115853, 35183, 184048, 69982, 59238, 744, 102642, 79852, 74688, 185614, 32680,
    25365, 115815, 59185, 51855, 150812, 59054, 236038, 184932, 123734, 20372, 31685, 142199,
    75919, 51773, 48391, 290293, 27508, 50774, 70078, 130972, 27479, 33333, 71116, 102590, 92306,
    70096, 39627, 231945, 21578, 107480, 205884, 166094, 154768, 192761, 245986, 108891, 31909,
    1287, 59698, 234896, 33239, 75045, 228308, 48522, 146442, 63556, 71665, 102659, 52928, 71691,
    76120, 1486, 59730, 116073, 39610, 21276, 76955, 71701, 151159, 204709, 221712, 10345, 2099,
    85795, 135420, 76255, 53009, 74770, 76257, 2446, 54528, 30160, 49086, 156525, 249901, 223618,
    138819, 169652, 119283, 13680, 55629, 138883, 188428, 22134, 85514, 145528, 52598, 116340,
    91324, 71095, 1152, 52895, 36600, 9006, 145461, 82450, 107501, 151322, 167171, 300545, 237582,
    151868, 21735, 29477, 10097, 26147, 224431, 72564, 203433, 85779, 263753, 230979, 40078,
    22381, 74954, 10471, 11179, 23073, 61105, 287180, 40565, 154071, 81142, 154405, 71158, 86736,
    104916, 241272, 95387, 163784, 169154, 56090, 156575, 235237, 65749, 148359, 303725, 190119,
    148439, 248421, 323866, 272010, 297111, 297132, 140434, 201333, 318243, 244477, 321868,
    265782, 113524, 325044, 285592, 250939, 170700, 312666, 212022, 311210, 259253, 48238, 253048,
    127176, 320645, 197410, 215744, 50631, 84673, 321902, 50671, 17940, 322014, 248071, 297957,
    272193, 309808, 288175, 307834, 222938, 306212, 178707, 189694, 69603, 325069, 268165, 292540,
    135223, 253247, 306242, 25149, 315928, 178844, 115734, 217944, 163105, 107425, 74511]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [35101, 81887, 25241, 92299, 28394, 203156, 47101, 115807, 39374, 269036, 20402, 47104, 85107,
    189153, 92330, 141176, 93317, 294343, 27457, 49939, 75922, 59888, 35226, 20440, 245969,
    116214, 995, 1044, 152155, 123641, 9686, 222676, 154356, 1446, 52338, 240176, 100596, 28591,
    52817, 25866, 296484, 60906, 163985, 23637, 169433, 151724, 73021, 245044, 216927, 22891,
    63623, 2954, 188386, 55635, 109241, 5899, 311332, 121400]
private theorem eq4 : m3 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [74542, 240044, 47101, 115807, 192678, 20232, 25347, 58961, 109817, 33227, 35154, 35552, 35226,
    20440, 25487, 168017, 70550, 150884, 92330, 141176, 20787, 8833, 154621, 47247, 70193, 307,
    49476, 27370, 75965, 110127, 35946, 171940, 52520, 3110, 33430, 165416, 154356, 1446, 87062,
    188512, 169144, 87182, 102601, 1137, 144459, 102403, 26344, 116057, 218203, 131114, 120075,
    151193, 36493, 84835, 40447, 168927, 248269, 182013, 212101, 33807, 204728, 116903, 189981,
    204746, 138789, 73021, 83324, 139067, 55635, 75022, 65449, 275768, 204210, 321563, 182554,
    200683, 5786, 307944, 204240, 173545, 16179, 226374, 88937, 136427, 255435, 303257, 127204,
    68541]
private theorem eq5 : m3 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [81887, 240044, 20205, 115807, 192678, 58961, 28394, 20232, 27340, 109817, 26022, 36332, 39374,
    70550, 35154, 69985, 74633, 25487, 47104, 231905, 141176, 189153, 20402, 8887, 70193, 85107,
    995, 9686, 75965, 49939, 35220, 27370, 154356, 110315, 52520, 169144, 48451, 151193, 84835,
    61862, 71730, 3151, 199035, 221603, 151407, 154860, 21811, 10324, 131808, 54352, 110625,
    13030, 151290, 169128, 122189, 112504, 142573, 55547, 208620, 12863, 63623, 139067, 2954,
    249724, 12984, 65449, 24032, 109241, 182554, 200683, 190104, 226374, 126303, 313834, 160861,
    284734, 268253]
private theorem eq6 : m3 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [35101, 74542, 79, 47101, 20232, 25347, 203156, 192678, 110, 33227, 376, 126, 269036, 150884,
    35552, 91135, 168695, 168017, 20402, 59427, 92330, 85107, 47104, 207925, 307, 189153, 245969,
    222676, 110127, 27457, 49476, 20440, 1446, 35946, 1689, 87062, 218203, 1313, 36493, 91204,
    93536, 74893, 216289, 235709, 198894, 109429, 2257, 71382, 235010, 53039, 232034, 54500,
    123992, 224915, 169433, 154129, 266453, 97538, 138789, 245044, 158722, 147322, 30598, 231347,
    164022, 65449, 220138, 200683, 5899, 307944, 200754, 177736, 90019, 174508, 127204, 187965,
    192575]
private theorem eq7 : m3 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [25293, 217023, 25302, 74516, 35154, 35552, 60, 49822, 47093, 115799, 192678, 20232, 25365,
    115815, 25487, 168017, 27440, 51746, 70078, 130972, 70213, 28343, 70193, 307, 31685, 236038,
    142199, 184932, 59261, 70287, 198490, 59080, 8743, 217065, 8478, 59189, 95136, 51851, 59375,
    52061, 20595, 261474, 198573, 163180, 33430, 165416, 20787, 8833, 36580, 205974, 219282,
    21503, 47248, 21101, 85260, 70419, 217042, 39345, 33247, 75053, 71669, 102663, 198794, 231802,
    48424, 231288, 35946, 52520, 231439, 70721, 77830, 75124, 35226, 20440, 198420, 85286, 31909,
    1287, 157577, 102699, 102601, 144459, 9389, 77039, 21311, 173709, 8936, 52928, 39782, 59730,
    157608, 235878, 59997, 32783, 1404, 116782, 1137, 102403, 71095, 36600, 145461, 1486, 27593,
    151322, 21276, 36651, 36493, 84835, 100394, 11300, 92306, 70096, 154768, 245986, 230676,
    118230, 91324, 59698, 110375, 59720, 9006, 234896, 92485, 70952, 52648, 91482, 145564, 1490,
    75965, 110127, 52959, 10324, 211318, 232013, 155210, 204728, 33349, 119865, 304941, 71382,
    124612, 72655, 217515, 129351, 62008, 204746, 124871, 111402, 191449, 97035, 199564, 124642,
    108939, 230485, 199608, 163678, 240169, 278043, 124672, 37465, 283539, 33939, 87062, 62804,
    26988, 188512, 94717, 94397, 169144, 37802, 103058, 87182, 157554, 76844, 217210, 1536, 26344,
    116057, 218203, 984, 203362, 131114, 120075, 151193, 1622, 52904, 75191, 131792, 1960, 181973,
    124214, 93554, 237582, 263714, 151868, 141472, 240128, 32002, 224431, 2050, 10337, 212101,
    54352, 29544, 22381, 122400, 76255, 116903, 232034, 30134, 230373, 95319, 131595, 53621,
    151290, 123992, 22500, 118704, 136325, 11356, 141522, 55854, 208458, 217701, 91600, 80687,
    212621, 13170, 11440, 53775, 144646, 122594, 34162, 12091, 3628, 48916, 3680, 186045, 104775,
    212639, 245136, 206114, 224642, 158781, 158707, 40977, 156525, 131760, 138819, 77730, 83324,
    97693, 87135, 119283, 55629, 182364, 63006, 75022, 305960, 143672, 30734, 296046, 64290,
    109612, 225214, 87622, 14246, 49136, 318796, 223728, 307890, 167424, 170216, 31069, 213183,
    318923, 254656, 231761, 170366, 160339, 209400, 286680, 285463, 15607, 56364, 262077, 272010,
    252881, 297132, 303144, 292121, 250800, 177323, 321868, 136427, 304003, 89329, 320597, 201572,
    260595, 136896, 140765, 209974, 275282, 231235, 308306, 184979, 297206, 291177, 128665,
    303257, 306481, 253048, 271855, 197410, 293686, 306503, 321902, 161922, 316713, 249092,
    253616, 306519, 221170, 68778, 271666, 268982, 215968, 189125, 95460, 309839, 183426, 256938,
    306587, 150467, 31641, 107389, 120256, 153921, 276344]
private theorem eq8 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22, 20084, 74542, 240044, 25565, 51827, 25347, 58961, 76682, 204100, 185614, 8486, 32672, 392,
    171814, 20964, 102642, 79852, 71068, 116318, 36223, 173910, 206781, 169284, 16179, 226374,
    127204, 68541]
private theorem eq9 : m8 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [8092]
private theorem eq10 : m8 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (8, -7, -7) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [8092]
private theorem eq11 : m8 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (8, -5, -7) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [8094]
private theorem eq12 : m8 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (8, -7, -5) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [8092]
private theorem eq13 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (4, -1, -3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [8094]
private theorem eq14 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (4, -3, -1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [81887, 69882, 39165, 35154, 35183, 47159, 74690, 27340, 25312, 36332, 102550, 28394, 25487,
    69985, 28372, 123732, 20372, 76933, 141176, 130972, 20402, 33454, 150812, 82202, 323, 74643,
    185606, 35226, 45763, 51855, 51947, 476, 8498, 74633, 288621, 32282, 92465, 59402, 108582,
    33509, 48391, 256042, 184920, 39374, 8887, 79627, 216250, 204645, 165801, 116149, 168122,
    31948, 28654, 80491, 207987, 1152, 52895, 59748, 48520, 203246, 241854, 145373, 76120, 151322,
    48565, 85458, 180353, 145086, 287531, 9263, 9779, 21578, 32680, 33191, 192761, 39506, 28689,
    9686, 28887, 862, 82283, 75922, 196899, 110161, 116214, 52913, 116135, 77130, 85512, 31909,
    75045, 118231, 173768, 82947, 91494, 109987, 52620, 25866, 71701, 94507, 163320, 145528,
    142678, 116340, 154356, 52338, 213351, 59620, 3110, 21684, 258738, 60834, 151235, 143134,
    288966, 242011, 50188, 61273, 276485, 230433, 130412, 198081, 110315, 203421, 71759, 280373,
    272215, 181984, 143109, 60866, 1730, 204145, 10314, 222733, 269288, 129945, 2099, 213485,
    219337, 54348, 129104, 71441, 241353, 263192, 40580, 27855, 224398, 123963, 21655, 218253,
    151808, 131792, 102037, 173510, 3168, 274032, 242119, 77918, 154086, 10324, 211316, 26487,
    124068, 60592, 191310, 61294, 79873, 77484, 36768, 271277, 152139, 110929, 100519, 10153,
    146961, 30242, 62072, 11949, 107775, 214420, 163373, 54775, 129985, 12374, 4197, 35277, 79453,
    147146, 269058, 232478, 40310, 46384, 224868, 151673, 5045, 49640, 4375, 111184, 186127,
    136344, 139035, 41462, 29914, 245500, 96799, 169652, 265295, 4557, 2954, 41590, 55635, 83890,
    55654, 4701, 56099, 188428, 124575, 317851, 77886, 203528, 286544, 223972, 122446, 190600,
    40558, 181928, 86288, 23314, 11916, 85980, 280467, 96960, 100661, 22554, 138587, 217701,
    235049, 194059, 169584, 36991, 83601, 184960, 179101, 86459, 116588, 116592, 248361, 222660,
    216902, 100925, 13283, 91678, 248721, 72125, 96493, 62468, 193840, 131950, 62517, 143650,
    50119, 81061, 152413, 40869, 147614, 62602, 141647, 147619, 81096, 83267, 199356, 123258,
    75565, 246140, 146455, 23637, 156474, 41002, 62782, 151728, 63527, 163750, 11543, 249901,
    132127, 185528, 179194, 4432, 12828, 77350, 73029, 22891, 49663, 112009, 73064, 138863, 5119,
    12922, 54181, 76197, 230269, 93627, 213553, 55876, 71530, 11993, 138592, 37364, 112166,
    112181, 11440, 189250, 173890, 266080, 86903, 212992, 13825, 119061, 30337, 13238, 259590,
    41713, 86533, 124702, 41732, 107652, 237649, 103275, 237729, 206440, 208215, 246287, 72251,
    72984, 306343, 166122, 122189, 71158, 49086, 156525, 156543, 158135, 111951, 158831, 241990,
    145904, 216927, 146584, 194384, 62955, 112674, 188540, 64119, 306763, 273899, 216458, 273502,
    101078, 14143, 105493, 216464, 97877, 167391, 280530, 237909, 82092, 230310, 273510, 281655,
    303810, 141811, 231365, 316805, 125185, 197694, 14315, 296077, 42036, 200199, 82540, 315429,
    296095, 78321, 318860, 14469, 278274, 179497, 108696, 148075, 5682, 280679, 191740, 256470,
    98550, 205318, 240649, 108266, 274546, 254369, 191777, 159616, 200482, 106266, 155483, 190079,
    157079, 154216, 233035, 132825, 159803, 109241, 325084, 209144, 98792, 94299, 306846, 170038,
    184371, 78459, 273965, 138059, 305335, 125396, 206852, 159961, 228485, 302697, 144779, 287230,
    65959, 190104, 314434, 101189, 117470, 56177, 88183, 306855, 198177, 66139, 229009, 137031,
    56253, 282676, 211454, 267058, 276815, 310741, 66334, 56335, 303922]
private theorem eq15c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [235342, 15595, 31089, 66431, 117488, 93981, 250396, 252131, 286498, 314807, 139923, 306903,
    144828, 306946, 269726, 194898, 262168, 320489, 306977, 164623, 43013, 238295, 6239, 113058,
    297949, 113079, 15902, 113301, 113340, 317605, 160514, 238403, 220381, 325088, 296234, 28041,
    214101, 288430, 192344, 279198, 192362, 233595, 317214, 148761, 265755, 300889, 250632,
    254940, 250649, 155658, 265314, 92049, 320096, 296681, 155723, 320190, 223041, 226374, 246940,
    313307, 153344, 283161, 246995, 277584, 6951, 279253, 92125, 275918, 278513, 250917, 280241,
    190870, 285592, 284734, 31182, 143361, 314889, 325115, 275838, 293454, 279137, 318971, 129659,
    305511, 202328, 253340, 278841, 188843, 167072, 307339, 90415, 171334, 103823, 290611, 183122,
    162134, 174620, 278919, 213965, 262798, 162181, 325125, 162211, 323572, 184308, 320409,
    307377, 202802, 313203, 115376, 218452, 79063, 119724, 252394, 289771, 19158, 19171, 227667,
    74274, 284565, 25011, 115437, 99727, 324160, 313750, 69402, 202874, 81819, 286489, 307422,
    27216, 316799, 311338, 189147, 310653, 19484, 19495, 319678, 46961, 307435, 307451, 188924,
    312256, 104099, 178751, 268165, 295878, 312368, 275726, 80202, 289853, 253814, 196298, 178844,
    92266, 20062, 325136, 107425]
private theorem eq15c450 : m15c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1)
  c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1) (c15c0
  ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat := [8092]
private theorem eq16 : m15 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (4, 3, -1) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [8092]
private theorem eq17 : m15 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (4, 1, -3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [8092]
private theorem eq18 : m15 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (4, 3, -3) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [8092]
private theorem eq19 : m15 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (4, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20c0 : List Nat :=
  [35101, 51544, 20127, 35552, 115853, 32261, 74688, 110, 33410, 126, 272308, 91135, 8262, 203156,
    168017, 123734, 224055, 20374, 92330, 70078, 47104, 70268, 59054, 35144, 213921, 49905,
    104141, 59185, 25605, 32680, 20440, 45742, 230848, 168695, 25727, 198548, 36355, 104440,
    244568, 108743, 290293, 275736, 79626, 269036, 207925, 184921, 48596, 39883, 214167, 9620,
    119778, 141291, 60348, 168809, 180753, 217974, 82450, 107501, 228308, 237500, 119836, 21663,
    36600, 39610, 116135, 95999, 283216, 9365, 60140, 20909, 279985, 107480, 185614, 198645,
    108891, 9008, 123791, 222676, 151785, 313920, 39817, 59888, 10001, 256879, 1044, 131123,
    48565, 76852, 145528, 1287, 33239, 230677, 45946, 76017, 21684, 26078, 76001, 100596, 76955,
    60005, 123146, 85514, 21524, 52598, 1446, 240176, 47221, 171940, 45974, 91494, 157680, 72497,
    156860, 169512, 172172, 74905, 137074, 2315, 257575, 2348, 246339, 189891, 1689, 84863, 22221,
    3168, 181984, 168903, 168085, 1730, 61243, 206616, 1763, 2239, 169258, 154923, 53009, 152071,
    214095, 110798, 169538, 157843, 53083, 10618, 72678, 269265, 46105, 86288, 145365, 60687,
    72450, 93554, 166615, 138500, 60866, 259310, 96357, 94516, 222396, 61430, 71382, 124612,
    40485, 122098, 271440, 151264, 231267, 137794, 166670, 26639, 199001, 46307, 71465, 11835,
    191203, 85952, 86058, 206099, 158061, 12133, 3782, 124111, 13299, 40244, 230507, 93696, 4936,
    97315, 13327, 55272, 179120, 230514, 185815, 214378, 4037, 232562, 235085, 224806, 56011,
    56026, 260499, 168872, 73021, 245044, 211955, 174749, 223618, 105404, 145928, 256301, 11557,
    104949, 146584, 185204, 83906, 96925, 13773, 22134, 143788, 34022, 2402, 218550, 121466,
    11244, 77548, 224362, 224398, 219598, 11858, 163428, 217526, 157959, 53756, 303745, 269311,
    36991, 214239, 62163, 86464, 41313, 117134, 53822, 213694, 107800, 230759, 62233, 265417,
    3826, 104775, 78075, 263801, 72125, 224483, 32095, 55106, 216434, 207146, 105159, 53980,
    86604, 41755, 2761, 236072, 83725, 40698, 175519, 40727, 55340, 263681, 204328, 4145, 4974,
    246290, 12574, 158696, 12635, 23637, 152545, 83851, 91697, 249911, 156486, 145908, 231505,
    257282, 184639, 208233, 22891, 287540, 130884, 41552, 175772, 62953, 224689, 62974, 3065,
    29990, 138893, 112056, 274203, 86304, 269052, 218233, 72014, 112126, 163411, 103143, 103188,
    54742, 97071, 230281, 71539, 72707, 172092, 276724, 86439, 291654, 240931, 93135, 72745,
    12111, 79974, 37416, 199867, 103238, 182146, 80708, 55063, 224642, 206538, 41417, 163985,
    41462, 86718, 11541, 112572, 63537, 277925, 207014, 141433, 22900, 231347, 163784, 5073,
    152677, 119283, 13680, 54152, 12905, 12926, 199425, 158857, 188540, 289901, 231851, 23755,
    325167, 242272, 242293, 271462, 303011, 91787, 73137, 200061, 236220, 144722, 200091, 109631,
    303810, 132281, 169685, 101825, 249995, 221870, 30805, 258880, 221876, 64488, 159153, 263840,
    219867, 246418, 190651, 78344, 159304, 261856, 241703, 274410, 5369, 167456, 191669, 205268,
    244875, 249342, 167492, 106004, 316392, 254288, 274467, 321315, 305292, 322288, 297753,
    225732, 300633, 184685, 259423, 320249, 132741, 303894, 14950, 244907, 312489, 292620, 108295,
    291019, 132800, 132837, 220138, 204231, 139608, 200688, 253881, 233177, 290411, 139721, 5899,
    73470, 209226, 103725, 302853, 160090, 200810, 236385, 269955, 182670, 161026, 271229, 308844,
    321369, 170798, 292213, 304448, 216701, 251047, 251100, 73850, 318624, 300911, 299963]
private theorem eq20c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1)
  c20c0 = m20c0 := by decide +kernel
private noncomputable def c20c450 : List Nat :=
  [177459, 182853, 305581, 126688, 267429, 301168, 231647, 323061, 296697, 57215, 324997, 229039,
    16805, 16817, 161466, 140787, 211552, 235488, 73920, 247244, 307979, 140801, 251196, 325183,
    187489, 263317, 289566, 137879, 184892, 182935, 135695, 303646, 317708, 195597, 244234,
    119484, 307992, 305675, 303224, 149321, 140875, 213503, 286908, 234009, 177532, 270330,
    319051, 262565, 263639, 49231, 256396, 46659, 265183, 308028, 270375, 174508, 311210, 288380,
    149779, 263123, 316937, 44635, 324857, 31324, 34844, 262665, 316853, 177848, 266030, 270427,
    281424, 266195, 130258, 295915, 136201, 127204, 119587, 130300, 267646, 268658, 322185, 17851,
    267697, 260994, 202456, 262814, 18347, 325193, 325202, 99209, 210513, 262856, 324016, 308068,
    284110, 267777, 106837, 34927, 101964, 293793, 300183, 190679, 103969, 106890, 296010, 284119,
    118879, 44930, 202652, 45005, 216010, 292825, 181642, 90696, 248504, 284949, 127661, 227501,
    288763, 178252, 318509, 262979, 255849, 78952, 18908, 46882, 162596, 202740, 306597, 115319,
    290258, 248071, 150180, 303470, 255936, 247768, 309055, 107220, 292520, 189694, 69576, 188924,
    185342, 69603, 174805, 314189, 121400, 299235, 123074, 128073, 100016, 271763, 123705, 323721,
    294322, 273473, 268061, 20062]
private theorem eq20c450 : m20c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1)
  c20c450 = m20 := by decide +kernel
private theorem eq20 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1) (c20c0
  ++ c20c450) = m20 := (fastChain eq20c0 eq20c450)
private noncomputable def c21 : List Nat := [8094]
private theorem eq21 : m20 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (4, -1, 3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [8094]
private theorem eq22 : m20 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (4, -3, 1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [8094]
private theorem eq23 : m20 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (4, -1, 1) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [8094]
private theorem eq24 : m20 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (4, -3, 3) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 29 dirs17 dirs29 (2,5,5) (2,1,1) (0,1,1) R05.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done4 : Certified 17 29 dirs17 dirs29 (2,5,5) (8,-1,-1) (0,1,1) R05.union m3 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (2,5,5) (8,-3,-3) (0,1,1) R05.union m3 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (2,5,5) (8,-1,-3) (0,1,1) R05.union m3 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (2,5,5) (8,-3,-1) (0,1,1) R05.union m3 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done3 : Certified 17 29 dirs17 dirs29 (2,5,5) (4,-1,-1) (0,1,1) R05.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 17 29 dirs17 dirs29 (2,5,5) (8,-5,-5) (0,1,1) R05.union m8 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (2,5,5) (8,-7,-7) (0,1,1) R05.union m8 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (2,5,5) (8,-5,-7) (0,1,1) R05.union m8 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (2,5,5) (8,-7,-5) (0,1,1) R05.union m8 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done8 : Certified 17 29 dirs17 dirs29 (2,5,5) (4,-3,-3) (0,1,1) R05.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done13 : Certified 17 29 dirs17 dirs29 (2,5,5) (4,-1,-3) (0,1,1) R05.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (2,5,5) (4,-3,-1) (0,1,1) R05.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done2 : Certified 17 29 dirs17 dirs29 (2,5,5) (2,-1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done14
private theorem done16 : Certified 17 29 dirs17 dirs29 (2,5,5) (4,3,-1) (0,1,1) R05.union m15 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 29 dirs17 dirs29 (2,5,5) (4,1,-3) (0,1,1) R05.union m15 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 29 dirs17 dirs29 (2,5,5) (4,3,-3) (0,1,1) R05.union m15 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (2,5,5) (4,1,-1) (0,1,1) R05.union m15 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done15 : Certified 17 29 dirs17 dirs29 (2,5,5) (2,1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done17
    done18 done19
private theorem done21 : Certified 17 29 dirs17 dirs29 (2,5,5) (4,-1,3) (0,1,1) R05.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 29 dirs17 dirs29 (2,5,5) (4,-3,1) (0,1,1) R05.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (2,5,5) (4,-1,1) (0,1,1) R05.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (2,5,5) (4,-3,3) (0,1,1) R05.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done20 : Certified 17 29 dirs17 dirs29 (2,5,5) (2,-1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done0 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,0,0) (0,1,1) R05.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done20

theorem complete : Certified 17 29 dirs17 dirs29 (2,5,5) (1,0,0) (0,1,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo3.R05.PosX

/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R11Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R11.PosX
/-- Packed bitset 0 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask0 : Nat := sunMask% [
  "g117/cd9effebff8fd99fbfd999bfc9f88fc99aefebbc9fed9eefefff8fc99bfffbbecfcdd98fcff8efc99",
  "a8fcbfeafffbcffedd0ff40ff024424f240201b502ffffff122c06103f02ce6c4e59b753ffffff08f40266",
  "ef66f66c4688acff8424f220f40263afa24efc462ff422f024504f2f0044e544f2f400122c00003c00476f",
  "4c71a401f0a49023662226a62275fd550024ff04244020250062af2246fc44ffaf9bffffffdfbf9988af99",
  "feeffd9aef9b8fbf99eeefffd9aff9ecefdd8faf99aeafbbfdffdd89afff8caffde8af99faefbbceffdg10",
  "9/0f2403f42f444f2f0000a500f2f400172c10223e220f2c0941a40072f6a254664437bf33646c440024ff",
  "04340020240262af2246fc440f2442f02ff0ffffff01f540f22440937d53103d40ffffff41a460eaa6e280",
  "2f406fa66266fe6688acff042f4028244fe2af6256fc4cff660fff66f0cfee8800ef00faee88ffffff00fe",
  "00466e4cffffff62e6a200660026f622646f4411fffff4e6802f6e08f2ef224ffe44g216/1f6403f126505",
  "faf8015af00f3fc08ffffff31fc0013fc08ffffff51af80992411b7af227dfc441124ff55644c3326a273a",
  "f2257fc446f2622faaeea6f2f2273bffff226227f2e2f72fe22eaaeafffffffffa7e26f26faeeaeaa6e6e6",
  "66a2fffffffff62262262af22f7ff77fffffff427404ff7008caf8cffffff162f00043f01062f0847f7004",
  "4a780ffaf8fffffff646f440427ff4467442427006ebf2246ff44cfeccef664444f644447ef44f6f444fff",
  "fff57fdffff7c4ef7e4f4ceecfcf664cfe6e666eeecccc6f4ff466444ffffff7fff7746fc44cf2c8af17df",
  "1ef2ce2c4edc4f32c80d22ca0ea3ef2ca2c89ffffffe0ac80d82e80e6aee2f5fdd7c02cffdf3d91f17d91e",
  "2afa2f6fee62f7402g12/20f510f27f00727f00a8fca8227c0861f40060f480fffcf826f622ffffff2074f",
  "f24740022762262ff22e6fd44fffffff2266a6f272266a722f66666732f2f633e22623e2e67ef2262a6a27",
  "6262666a6226eee666227ff66262f676e66faaf2277ff771fb71ffaa4c85fa408cee54ffea44effffff2ab",
  "e2a0eac084ba40ccaa4988be4083fbf7b6eec4e0aa4ff1fb719fbb5196fef6e4efc4c4f64c6ffffff6f666",
  "656e544f6744476fe44667c44466c4c57f4f446e5e4676464e6ee66666c444674ff76e6666664f477ff77c",
  "ffc44"]

/-- Packed bitset 1 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask1 : Nat := sunMask% [
  "g117/cd9effebff8fd99fbfd999bfc9f88fc99aefebbc9fed9eefefff8fc99bfffbbecfcdd98fcff8efc99",
  "a8fcbfeafffbcffedd0ff40ff024424f240201b502ffffff122c06103f02466c4e51b753ffffff00f40266",
  "ef66f66c4688acff0424f220f40263afa246fc462ff422f024504f2f0044e544f2f400122c00003c00476f",
  "4c71a401f0a49023662226a622757d550024ff04244020250062af2246fc44ffaf9bffffffdfbf9988af99",
  "feeffd9aef9b8fbf99eeefffd9aff9ecefdd8faf99aeafbbfdffdd89afff8caffde8af99faefbbceffdg10",
  "9/0f2403f42f444f2f0000a500f2f400172c10223e220f2c0941a40072f6a254664437bf33646c440024ff",
  "04340020240262af2246fc440f2442f02ff0ffffff01f540f22440137d53103d40ffffff41a46062a6e200",
  "2f406fa66266fe6688acff042f4020244f62af6256fc4cff660fff66f0cfee8800ef00faee88ffffff007e",
  "00466e4cffffff62e6a200660026f622646f44117ffff466802f6e08f2ef224ffe44g216/1f6403f126505",
  "f2f8015af00f3fc08ffffff31fc0013fc08ffffff51af8011241137af2275fc441124ff55644c3326a273a",
  "f2257fc446f2622faaeea6f2f2273bffff226227f2e2f72fe22eaaeafffffffffa7e26f26faeeaeaa666e6",
  "6622fffffffff62262262af2277ff77fffffff427404ff7008caf8cffffff162f00043f01062f0847f7004",
  "4a780ffaf8fffffff646f440427ff44674424270066bf2246ff44cfeccef664444f644447ef44f6f444fff",
  "fff57fdffff7c4ef7e4f4ceecfcf664cf66e666eeeccc46f4ff466444ffffff77ff7746fc44cf2c8af17df",
  "1ef2ce2c4edc4f32c80d22ca0e23ef2c22c89ffffffe0ac80d02e80e6aee2f57dd7c02cffdf3d91f17d91e",
  "2afa2f6fee62f7402g12/20f510f27f00727f00a8fca8227c0861f40060f480fffcf826f622ffffff2074f",
  "f24740022762262ff2266fd44fffffff2266a6f272266a722f66666732f2f633e22623e2e67ef2262a6a27",
  "6262666a622666e666227ff66262f676e66f2af2277ff771fb71ffaa4c85fa4084ee54ffea44effffff2ab",
  "e2a0eac084ba40c4aa4980be4083fbf7b6eec4e0aa4ff1fb719fbb5196fef6e4efc4c4f64c6ffffff6f666",
  "656e544f67444767e44667c44466c4c57f4f446e5e467646466ee66666c444674ff7666666664f477ff774",
  "ffc44"]

/-- Packed bitset 2 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask2 : Nat := sunMask% [
  "g117/dd9ffffbfffffbffffdd9ffffffbg15/d9g17/bfffffffffdffbffdf9g236/bf9bffffffffbf9bfdf",
  "ffffffffdffff9bfffffdg34/dfffbg10/dbf9g355/99g16/99g29/effffefffff99g244/9ffc9ff9aff9f",
  "fff99ddffffffff99ffffffbbffff9ffdfbfffffff9bfdfffffffffaffbfffcdf99eefffffdddffbfbbg12",
  "/ef67fffeeg10/bffffffeffbff7ffffag29/eeffbefefffff6g35/3ffffff7ffaebg15/bf3g12/7ffffbg",
  "15/ef7g12/7g20/effefffe76fffffedfcg17/dg14/7g15/efeffeffedffff6g26/cffffffbfdfffffeffc",
  "efdfffffdfdfffffdfafefffffdg21/eg10/dffffffffdfdg21/5g15/df5ffff7fffff7fffecfdfffffdg2",
  "1/ef7g22/7g29/37bfffafbfff67ffffffffef3eg12/bg15/b6g10/2ffffff7bg19/dfbffffaffffffbfbf",
  "cfefffffefffffffffeabg13/bfffbg15/effffffbg12/bfbg27/76fffee5ffff75fdfffffdfffcfdg32/6",
  "dfffff4g10/7ffdg12/"]

/-- Packed bitset 3 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask3 : Nat := sunMask% [
  "g119/bg10/bffffffbffffffbg16/bg17/bg12/bffffbg238/dg11/dffdg14/dffffffdg34/dg14/dffdg3",
  "55/9bg16/d9g29/effffefffff99g244/dffc9ffbaff9ffffddg10/bbg38/bffffffdff99fffffffddfffb",
  "ffbg12/ef6ffffeeg10/bffffffeffbfffffffag29/eefffefeg41/3ffffff7ffaebg15/bg14/7g20/ef7g",
  "33/effefffef6fffffedfcg17/dg30/efeffeffeg143/5g15/dffffff7fffff7fffecfdg27/ef7g52/77ff",
  "ffafbfff67ffffffffef7eg28/b6g160/76fffee7ffff77g11/cfdg32/6dg32/"]

/-- Packed bitset 4 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask4 : Nat := sunMask% [
  "g118/d9g10/bffffffbffffffbg15/dg18/bg12/bffff9g238/9bg10/dffdg15/bfffffdg34/dg14/dff9g",
  "355/b9g16/9dg40/bdg352/eff7fffeeg10/bffffffefffff7ffffeg29/eefffefefffff6g42/7ffaebg15",
  "/bg14/7ffffbg17/7g12/7g20/effefffe7ffffffeffeg17/dg14/7g15/efeffeffefffff6g153/dffffff",
  "7fffff7fffecfdfffffdg23/7g22/7g29/77ffffafbfff67ffffffffef3eg28/b7g10/2ffffff7bg141/76",
  "fffee5ffff77g11/cfdg32/7dfffff4g10/7ffdg12/"]

/-- Packed bitset 5 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask5 : Nat := sunMask% [
  "g118/d9g10/bfffffd9ffffffbg16/bg17/bg12/bffffbg238/dg11/dffdfffffffffdg11/dg34/dg14/df",
  "f9g355/b9g17/dg29/eg10/bg360/eeg10/bffffffeffbfffffffeg29/eefffefeg41/3ffffff7ffaebg15",
  "/bf3g33/ef7g12/7g128/dg14/effcefffffffdfdfffffdfeg29/eg10/dffffffffdg23/dg15/dffffff7f",
  "ffff7fffecfffffffdg23/7g52/77ffffafbfff67ffffffffef3g29/b6g160/76fffee7ffff75fdg11/dg3",
  "2/7dg32/"]

/-- Packed bitset 6 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask6 : Nat := sunMask% [
  "g119/bffffbfffffbffffffbffffffbg34/bg12/bffff9g238/9bg10/9bfdg14/dffffffdg34/dg14/dffd",
  "g355/bg17/9dg34/effffffdg468/bffffff7ffaeg16/bg14/7ffffbg17/7g33/effeg11/edfeg17/dg30/",
  "efeffeffeg143/5g15/df5ffff7fffffffffecfdg27/ef7g22/7g29/37bfffffbfff67ffffffffef7eg28/",
  "b7g45/bffffffbfbfefffffffefffffffffeag14/bg19/effffffbg12/bg29/76fffef5ffff77g11/cfdg3",
  "2/6dg32/"]

/-- Packed bitset 7 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask7 : Nat := sunMask% [
  "g119/dfffffff8ff9ffbff9dffffff8ffffdaeffffc9ffdfeffffff8ff9dbfffbfecffdfffffff8fff9dff",
  "ffffeg119/2fffaff8ffd84fff88fdfffffaff881bff9fffffffcfffccf9ff89f8ffbe2bffaafeffaa7dff",
  "ddg10/eaffffff6fffbafeffccffffbfffffffdfffb9f8ffbfffffff9afffb8ffff9feg10/ecffff8fffb9",
  "aefffbfdfffdg13/8ffb9fffffffeg112/8fff8bf4fffccfff88fffffff2ff889fff98bfffff8fffedd1ff",
  "f9faffaad4ffccb7ffbbefffccg16/ceefffaaf6ffcdg112/cffffffacfffcaf0ffeffaffcaffffff0ffff",
  "ecfffcefffffffaffea00ffcag22/caffffcaffffeffffffeg220/cbffffdaffffcaffffdfffffcag11/bf",
  "fffeag10/ceffffdbffffeaffffceg10/eeffffeeffffeaffffce6fffbffeffee6fffaff3fffffaffae7ff",
  "faf7ffffeeaffeg11/ee6ffffeeeffaf6effeeg25/7g16/6fffbbfeffbfffffffbefffa3ffffbffffff67f",
  "ffeeeffbbg12/76fffeffffff6ffffeffffff7ffffaf6ffffefffeef6fffdcfffecf7ffeff6fffcffffff5",
  "fffffffffeef7fffccefffef6ffefe6ffeeeefffcg18/7g11/cfff8afffffbfffffffcffcffbfffbfaffe8",
  "fffffacaffe9ffffffe8ffaad8ffc8efffeaffffdfffffffdfff99f9ff99efffaaffffeeg19/5ffdff6ffd",
  "d76ffefeffffdeeffddedffcg13/67ffeg20/6ffef6ffffff7ffcffffffffaffeaefffaaf6ffaff6ffeeff",
  "ffff6ffffaffffff67ffeefbfffb7effae77fffb6effeeffffff7fffbffffffeffffaaf7ffffffffdffaff",
  "c8dfffdfffffcg13/affffa8effcccfff8ecaff9e8bff8afffffbfeffceffffff9fff99fbff99ffffeefef",
  "fcccfffceffffff6fffeef6ffcffeffcc76ffee6ffffcdfffdg13/e7ffece6ffee77ffdg11/eff7fffd7ff",
  "fffffffcc"]

/-- Packed bitset 8 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask8 : Nat := sunMask% [
  "g119/dg10/9fffffddffffff9ffffdg10/dg13/bfffbg13/bfff9dg238/bg11/bbf9ffbg12/bfffff9g31/",
  "dfffdg13/dffb9g355/9g16/9fffffcg12/affffeeg266/cffffffaffffcbg10/dag17/bg10/dg11/eafff",
  "fceg11/effffeg13/effffffeffeefffffffbg21/eefffeg13/effffeeeffefeeffeg50/eg16/bg18/eg17",
  "/eg34/efffeefeg14/eg13/dg18/efffefeffefeefffeeefffeg157/dg16/efffffeg23/eg48/effefffff",
  "affeffag13/eg24/effeg23/bg127/effffeg13/efffffffffcffffffeffffcg18/effffeg29/dg12/"]

/-- Packed bitset 9 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask9 : Nat := sunMask% [
  "g118/d9g10/9fffff99ffffffbfffbbbffffbdfffdg11/ddbffffbg12/bfff99g236/bf9bg10/dff8ef9ff",
  "feffdfffffbffff99feefffffeffffcffddffeffdfebfbbfdffddffbg10/caf9bg230/bfeff8aff8ffffff",
  "f9ffffffbfc8ffffdffdbfd9fffffffdefeffabfeefcefccfffffaffffffffbffffcffd8fcefcg16/effff",
  "effcffffffb9ffffffeefaffffffbdfffdg13/afffafdffffaefffafdffffbffffffdfff8ffeff9g339/ee",
  "bfeefeeg14/eeebfffffffefeeffaefeg13/efeffeeefeefefeeeeefeg43/dd8cff9fffffff9fbf999fbff",
  "99fffd9cfffdefcff99g12/edefdfffffffecffdefdbfd9g15/eeffeeffeffeeffefefeg27/effefefffef",
  "eefefffffffefeeeefffefffefffeg18/dffcfbfffffffffcffcefffffffdf9dffdf9fefffag13/afff8ff",
  "fffeeefefffffdffeffefffffdf9g21/deg13/ecffffffffeeffffffecfdfefefdfefffffffefffefffdfe",
  "efffeg44/bffefffefefeeafafffeeefffffffefbeafffffffefefeffffffffeffeffebeafefffefefafff",
  "ffffbfffffeg124/ecfffffffffeeeffeedcfffffccffffdffffcecfeeccefffcfefeffeffffdecfffffff",
  "ffddffffcfffefffffeedfdg12/"]

/-- Packed bitset 10 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask10 : Nat := sunMask% [
  "g118/d9g10/bfffffd9ffffffbffffbbffffbg18/bffffbg17/bg238/dg11/dff9ffbffffffdfffffbffff",
  "f9g34/dg363/efffffffffb9ffffffefffffffffbdg28/beg10/bg360/eeffeg14/effbg36/eeg59/eg16/",
  "bfbg177/dffffbfffffffffcffcefffffffdf9dffff9fefffag24/eefffffffdffeffffffffdg56/eeg28/",
  "eg48/bg11/eafbfffeeffffffffefbg28/ebfbfffffffefffffffffbg131/dg10/efffeefffffffdcffffd",
  "ffffffcffffdg28/ddffffcg26/"]

/-- Packed bitset 11 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask11 : Nat := sunMask% [
  "g117/dd9fffebfffff99fffffbfffeff8ffef9afffbbffffdfeffefffffebfbfffbbeffdddfffdffaffcd9",
  "g18/8ffc8ffffdfefffd8abffd9bffffffbffefe9fffffcffdeefffffbffffffaffeaag10/cffffdffaffe",
  "faafff8bg124/9bg10/99fdffddfffffffbfffbfffff9g13/dffdfffffbbfffffffdffdg14/dff99g339/e",
  "afffefffffeecfbdffbg13/9dffffcfffcg13/bfffffbfffffecffcffdfffffffe9fbfff8g337/effeefff",
  "effeg14/eefffffeeffefefeefffeg13/effefefeeeeeffffffffefffffffffefffeg21/bffeffffeeaebf",
  "eg13/aeffffefffefffffffefbfefffbfeffffffffefffeg30/effeeeffefdeffeedeefeffeg30/cffefef",
  "efeeffeeeeeeeeffefefeg153/9fd9fffffbbfaffeba8fff9afff99f9fd99f9ff9bffffffbefefbg12/bff",
  "d9baeffebg20/effaffffaaffafaeffeefeffafefefbefaeffffefffffbefaeeaffbfaeffbffbffffffffa",
  "fffefbebfeg24/bafdfffbf9fefffcfffafffffffffeaffffcfff8ffbbf9g11/efffbfffeeeffffeeg11/b",
  "f9g13/dffffeffffffffeefefeedfcfffefefefefeeefcfcg18/effffefefffeefedfcfefcfffffffeffff",
  "fdg12/"]

/-- Packed bitset 12 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask12 : Nat := sunMask% [
  "g119/bffffbfffff9ffffffbffffff9ffffdg10/dg18/bg256/9bg10/9bfdffdg18/dg13/dffdg14/dffdg",
  "17/dg340/eg11/effbdg16/9dg34/edfffffdg478/eeg53/eg34/effeeg10/edg55/eeg161/dfdg14/eg82",
  "/bffffabffffafffefffffffffeffeg13/bfffffbffffffffbffbffffffffag34/bffdfffbf9fefffcfffa",
  "fffffffffeag11/bff9g15/bfffeefffffeg12/bg15/dg13/eefffefdg14/effcfdg30/effdfdfeg15/dg1",
  "2/"]

/-- Packed bitset 13 in the quad geo1r11pos x certificate. -/
noncomputable def certificateQuadGeo1R11PosXMask13 : Nat := sunMask% [
  "3fff3131ff1f73ff3bbfff1ff5ff55b9fffdf1fff133ff3fb9ffbf71fff531ffffb9ff99b9ffb9ffff1139",
  "ff11ffffff31ff15ffffff11ff3515ff15ffff371fffff55ff75bbffbff5fff5f3ff3f9fffbf55fff5g12/",
  "9bff9fffff1519ff179fff1513ff15ffffff99ffb999ff9dbbfffbbfff9fddffddg11/9bbffbf99ffbddff",
  "ffdddg11/9ffb9ffff99b9ff9dbbff9f99ffbd99ffbf3fff313dff153fff331fff1f5fff559dff9dfdfff5",
  "1fff3f9fffb9fdfff5fdffff9dffb9fdff99ffff111dff19ffffff1dff1d1dff3131ff3111ff3533ff373f",
  "ff3fffff75f9fffdf1ffff33ff3fddfffd5ffff5ffffffd9fff9g10/31f9ff3191ff71ffffff51ff3115ff",
  "f1f5ff153fff331fff1f57ffd59dfffdfdfff117ff3f9dffbf55fff515ffff9dff9d9dff99ffff11ffffff",
  "95ff11ffffff15ff31b5ff31f5ff15f3ff33bfff3ff5ff55f9ff9df1fff1bfff3fb9ffb9f1fff5bfffffbf",
  "ff99b9ff9dffff11ffffffb1ff91b1ff15b1ffb199ffb999ff9dbbffbbffff9fddffdf99ffbdfdfff9fbff",
  "bfffffffddfffdbbffff9fff9dg10/99ddfff99dffb999fffd99ffbdf9ffff9fffffb3ffff1fffff5dffff",
  "dffffff1ffff13fffffbffff51ffff11ffff99ffff99g10/59ffff93ffff19ffff91ffff1fff3513ff1533",
  "ff331fff1f57ff559bfffdf3fff157ff7f9bffb953fff5ffffff9bff999bffd9ffff111bff5193ff119bff",
  "9d9bffb951ff31f1ff3573ff335fff1f55ff55d9ff9df1fff153ff3fd9ffbf73fff7ffffffd9ff9bd9ff99",
  "ffff1159ff11d1ff13d9ff9dd9ffb9f1ffff1fffff33ffff1fffff55ffff99fffff1fffff3ffff99ffff5f",
  "ffff11ffff99ffff99g10/3bffffd5ffff11ffff11ffff55ff7555ff7577ff77ffffff57fff5ddfffdfdff",
  "f557ffffddffff55fff555g10/ddfffdffff755dff75dfffff55ff7fd5ff75ffffff99ffbdfbffbf9fffbf",
  "ddfffd99ffbdf9fff99bffbf99fff9d9fffd99ffff9ffff999ffb9ffffb999ffb99fffff9dffbdddfffd33",
  "ff3733ff3773ff3fbfff3f77ff77bbg10/33ff3fbbffbf73ffff33ffffbbffbg11/37fbffffb3ff373bff3",
  "733fff733ff3337fff7ffffff3fff3f77ff77bbfffff3fff33bffbfbfffbb73fff777ffffbbffbbg10/3f3",
  "bffb3b3ff7333ff77ffffff99ffbdffffffbbffbf9fff9fdffffd99ff9ff9fffd9bffbf99ffbdd9fffd99f",
  "fff99ff9df9ff9fffff9df9ffff99ff9dbbffbfb9ffbd11ff3111fff53bff3g13/ddffddf5fff113ff3f99",
  "fff955fff511ffff99ff9999ff9dffff91f9ff1191ff1113ff1d9bffb975ff7f55ff5577ff775fff5fffff",
  "fffdffddf5fff557ff7fddffffd5fffd77g10/ddffddfffff55dff57d5ff5dffffff55ff7711ff3f11ff15",
  "ffffff3fff1fd5fff599ff9fffffff33ff3fbbffbb51fff511ffff99ffb999ff99ffff1919ff119fff11d9",
  "ff9d51ffb1"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R11PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R11PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R11PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R11PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R11PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R11PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R11PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R11PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R11PosXMask8
private noncomputable def m9 : Nat := (sunMask% ["g2160/"])
private noncomputable def m10 : Nat := (sunMask% ["g2160/"])
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := certificateQuadGeo1R11PosXMask9
private noncomputable def m13 : Nat := certificateQuadGeo1R11PosXMask10
private noncomputable def m14 : Nat := (sunMask% ["g2160/"])
private noncomputable def m15 : Nat := (sunMask% ["g2160/"])
private noncomputable def m16 : Nat := (sunMask% ["g2160/"])
private noncomputable def m17 : Nat := certificateQuadGeo1R11PosXMask11
private noncomputable def m18 : Nat := certificateQuadGeo1R11PosXMask12
private noncomputable def m19 : Nat := (sunMask% ["g2160/"])
private noncomputable def m20 : Nat := (sunMask% ["g2160/"])
private noncomputable def m21 : Nat := (sunMask% ["g2160/"])
private noncomputable def m22 : Nat := certificateQuadGeo1R11PosXMask13
private noncomputable def m23 : Nat := (sunMask% ["g2160/"])
private noncomputable def m24 : Nat := (sunMask% ["g2160/"])
private noncomputable def m25 : Nat := (sunMask% ["g2160/"])
private noncomputable def m26 : Nat := (sunMask% ["g2160/"])
private noncomputable def m27 : Nat := (sunMask% ["g2160/"])
private noncomputable def m28 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [38723, 5553, 33674, 17133, 46023, 21957, 38790, 32596, 153569, 5664, 31514, 134775, 38739,
    38774, 5585, 5620, 65885, 32483, 130521, 5724, 359, 19438, 38870, 136068, 38917, 134798,
    39056, 164683, 13959, 38940, 34583, 38985, 26070, 38998, 67636, 19588, 35039, 18004, 150087,
    113845, 39108, 39124, 59865, 38953, 147793, 22740, 39834, 39622, 97604, 39215, 6524, 150290,
    19687, 39477, 155431, 39513, 55479, 25861, 39609, 175547, 39087, 81720, 6562, 22608, 91584,
    134315, 39849, 14220, 81239, 17650, 13986, 39264, 6125, 39187, 39772, 17583, 46417, 34002,
    19974, 103737, 65960, 32651, 67428, 39462, 39397, 155383, 49393, 191267, 141681, 34131,
    161559, 140701, 39785, 39795, 131090, 6956, 6325, 39858, 72040, 21626, 6914, 6981, 55863,
    39817, 90788, 18837, 39375, 23790, 39146, 148436, 71826, 40381, 40026, 39872, 39893, 59688,
    111639, 40426, 7812, 35222, 46788, 60581, 40342, 14983, 7211, 103534, 39957, 92556, 145006,
    7260, 46829, 108920, 40131, 54385, 90576, 87350, 40623, 40207, 72413, 40223, 102119, 102129,
    40266, 15080, 102193, 166456, 40006, 130563, 127785, 188283, 40412, 14459, 165214, 40467,
    34793, 22718, 103929, 40147, 56431, 59915, 126970, 40512, 62130, 40556, 20152, 40188, 46932,
    55554, 40633, 34909, 194333, 40243, 154264, 178477, 179370, 86805, 95314, 41977, 41562,
    112126, 3009, 40037, 15022, 51595, 35760, 135140, 41084, 150730, 131703, 59998, 36460, 20733,
    41731, 150744, 105694, 41157, 24629, 8571, 41190, 85154, 184893, 41248, 41884, 82401, 67282,
    27218, 186679, 206523, 40761, 40778, 80827, 41379, 41392, 40800, 22526, 40841, 40848, 41493,
    69334, 118205, 118790, 157556, 127440, 85246, 150689, 2269, 103915, 42227, 26970, 42048,
    98504, 87783, 41619, 18088, 57002, 63858, 109099, 155527, 40732, 8442, 9047, 42112, 41760,
    110670, 9576, 69189, 56821, 57145, 102251, 42133, 96301, 32792, 42160, 161160, 41289, 124761,
    32974, 41897, 145943, 41935, 8124, 164799, 121371, 64158, 40824, 47565, 60763, 26500, 56909,
    139418, 41520, 42010, 42021, 40906, 36282, 63812, 69102, 35376, 131730, 148498, 64091, 8635,
    41916, 41945, 150857, 61793, 42223, 42313, 171736, 137659, 165229, 93244, 123083, 220477,
    146210, 137756, 57610, 128195, 159826, 42524, 209898, 110908, 173992, 9947, 197278, 209102,
    42607, 178573, 222714, 3563, 42723, 42757, 206316, 42812, 187677, 93416, 42879, 42911, 42956,
    222064, 42998, 155092, 43054, 43056, 43097, 206331, 205709, 60259, 132372, 43109, 43135,
    43148, 91871, 116493, 104839, 3771, 110548, 3834, 88381, 183563, 128683, 43194, 43206, 3841,
    33373, 64932, 205678, 43273, 106663, 177540, 73975, 112561, 16231, 43337, 74014, 156262,
    43363, 153455, 200520, 43494, 4040, 186850, 166987, 43546, 43578, 109606, 58049, 43622, 90317,
    209795, 28321, 179330, 139511, 43674, 129888, 74276, 178906, 53915, 112798, 44099, 44118,
    44128, 156522, 74762, 158922, 215998, 74861, 37184, 44186, 176628, 205009, 44250, 44320,
    196132, 37401, 209352, 44371, 44394, 44412, 44457, 44479, 218976, 75168, 124529, 153473,
    161633, 180184, 44659, 53956, 44719, 147153, 44748, 139721, 44794, 134919, 94472, 44905,
    113124, 114498, 156817, 44927, 176936, 159256, 175314, 100600, 100672, 45100, 45180, 38167,
    89614, 12523, 133761, 76039, 38331, 111118, 45228, 45257, 45285, 133834, 45353, 45360, 152628,
    143387, 135650, 206020, 45413, 65422, 143393, 209416, 45459]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [45503, 129392, 12969, 45551, 31230, 45552, 162568, 45599, 221715, 127681, 45642, 197636,
    104482, 45653, 136814, 207038, 134708, 205500, 45696, 152922, 45715, 45747, 195357, 45775,
    65748, 192164, 193000, 85525, 38559, 45802, 103234, 38592, 38620, 45887, 59422, 195650,
    153069, 154913, 203837, 162854, 175432, 45894, 45951]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [56, 17155, 46012, 158139, 17105, 50275, 153149, 13595, 25401, 49205, 161527, 17090, 49184,
    46218, 189, 80196, 46275, 155, 49641, 134999, 33916, 157458, 17296, 65889, 46202, 31269,
    141147, 50821, 121751, 22101, 31579, 329, 71963, 49262, 33852, 137042, 92073, 150007, 54185,
    50853, 22569, 17374, 134747, 110167, 111232, 51073, 157455, 121240, 46070, 50804, 49500,
    136999, 17961, 59563, 51036, 51175, 51046, 119524, 103325, 23823, 110305, 19903, 21932,
    153735, 54213, 145767, 25584, 24331, 46495, 61204, 31711, 196797, 30904, 50986, 171085, 50447,
    46185, 21543, 47167, 1245, 46345, 55496, 80171, 86138, 25691, 25945, 72290, 25605, 47690,
    54680, 1581, 50426, 31603, 110465, 6487, 50997, 87420, 105310, 106014, 73036, 29860, 1071,
    49482, 50921, 56040, 5867, 67668, 14374, 39284, 85830, 91651, 114046, 40072, 49804, 51612,
    154366, 56335, 15181, 122280, 51722, 131754, 87577, 125049, 18211, 131800, 77442, 131537,
    109131, 131582, 51513, 81812, 18854, 34537, 38896, 1026, 134295, 49744, 154642, 178437,
    179458, 40090, 53118, 86060, 125963, 114104, 125013, 155051, 87008, 47353, 30923, 85229,
    91671, 87632, 20718, 47887, 51749, 73739, 73340, 72934, 20850, 87069, 57369, 8042, 90660,
    41305, 31109, 51829, 73434, 30349, 131531, 51478, 3250, 95837, 79521, 50620, 91764, 20426,
    115327, 32242, 9450, 203070, 69763, 66705, 199141, 88304, 91895, 191496, 83212, 171892,
    217524, 55317, 93787, 90728, 88960, 74792, 121071, 123683, 107538, 183450, 119131, 89317,
    170183, 173043, 78074, 12814, 23705]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [55378, 49168, 114686, 111216, 13750, 260, 5508, 19382, 91535, 105341, 17258, 76456, 49659,
    14121, 5910, 147780, 115485, 52812, 25779, 97410, 135022, 17237, 52890, 1272, 97380, 23990,
    139307, 52901, 46837, 124615, 150571, 22992, 73762, 120985, 128531, 136241, 156329, 28280,
    48554, 94167, 218867, 140929]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [50289, 55378, 49168, 114686, 111216, 242, 19600, 17445, 68519, 39034, 155028, 6848, 90754,
    46656, 81826, 36410, 63944, 73762, 120985, 46364, 101278, 47206, 70935, 7172, 53317, 46837,
    124615, 43035, 48320]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [50289, 55378, 19375, 111216, 260, 33876, 13750, 17445, 52812, 90754, 60477, 105341, 17258,
    31324, 49659, 14121, 1597, 54534, 115485, 63944, 69027, 5508, 33722, 135022, 17469, 52901,
    47206, 70935, 124615, 68835, 82206, 73762, 43035, 36723, 94167, 218867, 140929, 117753]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [50291, 49168, 31501, 114686, 13750, 17350, 260, 68519, 6848, 97410, 39743, 91535, 76456, 17426,
    49659, 14121, 49690, 171924, 25779, 36410, 131780, 19382, 29720, 17237, 52842, 139307, 7172,
    53317, 46837, 18113, 95788, 120985, 48320, 156329, 28280, 48554, 208829, 120743]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [45996, 33662, 13595, 25401, 46012, 158139, 46218, 189, 31324, 17426, 59581, 46051, 23962,
    187364, 49262, 33852, 121240, 46070, 38837, 62850, 46229, 76423, 6178, 46636, 30103, 34405,
    49432, 6317, 46656, 81826, 758, 46371, 34620, 92199, 46515, 34209, 46253, 46084, 76849, 46451,
    1131, 46320, 46345, 25691, 25584, 24331, 46447, 17981, 47167, 1245, 31072, 47690, 46495,
    70770, 1581, 61204, 150033, 46726, 34339, 23569, 39034, 155028, 47206, 7172, 47221, 26103,
    41461, 154635, 47232, 47722, 115602, 62093, 47571, 159421, 46307, 5953, 40362, 22680, 206251,
    47263, 46809, 70845, 162605, 86618, 53118, 46837, 154674, 46870, 81213, 124615, 97760, 125013,
    98157, 47023, 41050, 46704, 47059, 69144, 129611, 115960, 111506, 38885, 91651, 40072, 35056,
    79282, 47353, 30923, 56312, 56335, 72666, 15181, 66177, 47827, 59781, 90081, 179521, 130592,
    154198, 36410, 178129, 47866, 1879, 47075, 67076, 68558, 63944, 1971, 47977, 47990, 57205,
    47615, 47619, 49953, 48055, 60129, 23112, 27515, 203850, 196848, 145483, 163210, 131983,
    218277, 57523, 203012, 209758, 159796, 96481, 122053, 168580, 57742, 209918, 146408, 43035,
    146446, 88304, 94998, 48309, 48320, 142377, 91895, 62224, 142417, 79600, 48412, 165537, 10627,
    106926, 171892, 182138, 182146, 28177, 217520, 176719, 160077, 88590, 48505, 176296, 74910,
    48632, 48662, 121067, 187133, 107352, 44277, 215884, 209582, 37439, 160587, 146998, 162026,
    204478, 140875, 177072, 83921, 183450, 171916, 170271, 48931, 49040, 104530]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [56, 17155, 55378, 49168, 49205, 161527, 134999, 33916, 22101, 31579, 17090, 49184, 150007,
    54185, 17374, 111232, 53185, 49219, 119487, 196625, 155, 49641, 72225, 46650, 113761, 72282,
    49500, 136999, 22569, 110167, 72290, 25605, 6899, 148461, 110305, 19903, 34537, 1026, 54232,
    6975, 49744, 154642, 124720, 149959, 29860, 1071, 54680, 50426, 67668, 14374, 71521, 6399,
    80171, 39284, 25945, 85830, 114046, 49804, 20654, 22940, 87634, 20718, 51733, 32124, 73733,
    73340, 9771, 219845, 83212, 50133, 107538, 194951]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [5496]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [5498]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5496]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 56, 17155, 158139, 55378, 50289, 49184, 17090, 189, 33754, 33916, 49641, 46202, 61046,
    31579, 54185, 31324, 49223, 49262, 46275, 21932, 61158, 141147, 111216, 17374, 31467, 46636,
    121751, 17445, 22101, 25584, 6487, 157455, 111232, 1245, 49482, 17469, 39034, 46072, 54680,
    70770, 134295, 119524, 18890, 157458, 110167, 6899, 54563, 25704, 22727, 110305, 49500,
    171085, 72282, 115545, 242, 51175, 25605, 144957, 90754, 81812, 61204, 71521, 6399, 31603,
    54534, 85830, 60477, 47206, 1655, 115602, 114046, 46726, 34537, 1026, 67668, 1597, 54595,
    80171, 70935, 68731, 49804, 87420, 51036, 38885, 1581, 23823, 46364, 25691, 25945, 49744,
    141788, 22680, 63240, 91651, 47263, 125385, 110772, 7287, 54729, 154366, 20654, 150542,
    154198, 159457, 56749, 159038, 63944, 167968, 54793, 23100, 131842, 73036, 46501, 111915,
    51257, 53118, 164715, 140733, 179521, 35930, 20277, 131409, 47887, 32136, 18196, 36155, 73762,
    47900, 150824, 80348, 26834, 87813, 91772, 73867, 92997, 51494, 115327, 51513, 189583, 60773,
    196848, 220629, 9771, 146239, 209758, 183540, 219845, 168580, 209082, 55167, 192312, 199141,
    136229, 163328, 99396, 138066, 43035, 213716, 91895, 180491, 141617, 62224, 165537, 36723,
    48422, 83212, 61700, 88558, 162734, 83390, 28373, 4347, 44008, 58425, 215884, 94262, 21369,
    37480, 21386, 117338, 89317, 48841]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [46012, 153149, 46218, 5508, 19375, 17182, 17105, 134999, 55436, 150007, 155, 55418, 33852,
    33876, 260, 22569, 50426, 17258, 23751, 121240, 1071, 55500, 6178, 26103, 105341, 50853,
    135022, 329, 839, 145767, 154642, 137460, 51722, 18211, 41605, 46185, 17296, 52812, 136999,
    87016, 131754, 51436, 87069, 106014, 97842, 15948, 9450, 24821, 123222, 88326, 16157, 179572,
    107538, 122123]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [5498]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat := [5498]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [5498]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 56, 17155, 46012, 49168, 50291, 17090, 49184, 46218, 62536, 134999, 155, 65889, 5752,
    22101, 150007, 17426, 53189, 33852, 80196, 153735, 13700, 31269, 114686, 111232, 50361, 6178,
    50821, 68519, 31579, 24331, 50997, 51073, 17374, 47167, 52842, 56040, 155028, 121240, 31072,
    38896, 50424, 51046, 33224, 17296, 22569, 148461, 154957, 71541, 124986, 72225, 136999, 19903,
    50447, 68795, 19600, 51036, 72290, 6848, 50387, 18854, 46495, 71521, 6399, 110465, 171924,
    39284, 39743, 7172, 1653, 47232, 49804, 150033, 34537, 1026, 14374, 49690, 30737, 25945,
    53317, 114046, 50553, 105310, 51175, 111506, 47690, 103325, 46345, 80171, 101278, 40362,
    114030, 154642, 19999, 14619, 49775, 40072, 70845, 51612, 53253, 50587, 36410, 22962, 36425,
    49612, 67076, 51733, 57114, 51402, 77415, 73397, 106014, 3230, 125751, 7161, 67822, 125657,
    51306, 125013, 85229, 20659, 47075, 141857, 20738, 128474, 119918, 53402, 35516, 61531, 53572,
    2876, 120985, 120008, 79521, 131582, 31889, 87483, 137579, 9442, 24821, 196848, 50001, 9771,
    171247, 57523, 9810, 209758, 93303, 219845, 203070, 9959, 159858, 68221, 18397, 218125,
    122714, 88304, 53824, 48320, 53075, 184527, 215793, 191550, 88590, 85294, 197396, 179892,
    190562, 93787, 142883, 62597, 165945, 50735, 83877, 160587, 162026, 208829, 107538, 133188,
    52240, 209723, 187045, 45130]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [158139, 50275, 189, 19382, 31501, 49164, 17105, 33916, 78, 54185, 49641, 46152, 49262, 13750,
    17350, 110167, 54680, 76456, 32517, 46070, 29860, 86142, 46636, 47221, 91535, 134747, 17237,
    71963, 1093, 54213, 49744, 122280, 60742, 131537, 174894, 21543, 157458, 97410, 49500, 125963,
    131800, 47943, 73434, 73036, 90684, 103335, 91764, 73867, 48234, 116532, 192580, 209253,
    83212, 129050]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [5496]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [5496]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [5496]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [24149, 45986, 33648, 33690, 120, 33702, 25188, 33722, 29720, 33737, 33754, 13854, 62536, 33770,
    13720, 33781, 17943, 33792, 33929, 49262, 21938, 46267, 33852, 31324, 31065, 17426, 134199,
    77867, 134999, 19481, 33916, 39264, 34002, 111440, 456, 113780, 34099, 62686, 33974, 33994,
    19825, 199053, 30835, 34155, 59623, 97504, 90905, 101412, 15542, 150187, 34361, 46523, 34217,
    34627, 68772, 33275, 87164, 208706, 177202, 34272, 34288, 30103, 34405, 34620, 92199, 34697,
    14939, 17397, 31682, 34343, 34544, 1047, 23573, 51191, 34485, 34745, 54366, 35039, 18004,
    34527, 150052, 34758, 22116, 829, 34511, 76833, 34435, 35727, 85876, 87101, 35158, 35834,
    61447, 162910, 82033, 35196, 34912, 97563, 34460, 35023, 15508, 34810, 35104, 54868, 35808,
    147950, 63437, 35461, 150774, 95834, 114233, 98364, 27499, 60095, 8884, 41562, 67894, 20417,
    42039, 187458, 51532, 93032, 184641, 36323, 3009, 35056, 35093, 79282, 47335, 35295, 95543,
    35324, 35338, 35365, 35907, 174644, 112212, 135857, 18166, 87527, 35376, 127020, 77085, 63483,
    73288, 112247, 66317, 36022, 126019, 114006, 2669, 131730, 125861, 127433, 120006, 128171,
    56909, 68108, 8155, 157556, 56938, 128187, 55024, 111865, 68602, 93015, 51496, 36261, 174107,
    36282, 26970, 36316, 154709, 86846, 32260, 137246, 71080, 1455, 51595, 120932, 35760, 98235,
    35257, 36380, 150908, 36410, 68907, 36441, 24487, 92871, 63944, 153819, 36041, 101945, 98460,
    86286, 77511, 123297, 36612, 36634, 184520, 179571, 36660, 149481, 142402, 36714, 36723,
    43352, 36812, 220923, 36863, 36867, 171806, 178743, 43563, 36959, 217640, 91936, 163736,
    102878, 190144, 91478, 53889, 151784, 202175, 28597, 141350, 177715, 206392, 208760, 219127,
    83601, 151826, 37057, 154785, 37103, 169908, 142757, 100104, 110413, 37129, 156546, 94142,
    74910, 208792, 37184, 155310, 37273, 37317, 37333, 11624, 113000, 37353, 37391, 83821, 208811,
    37471, 95121, 37475, 129053, 37505, 37525, 94280, 145687, 208829, 37599, 208836, 152329,
    155203, 175261, 198381, 103043, 147362, 159242, 103082, 58869, 208923, 171916, 175314, 222851,
    103493, 37913, 196258, 37946, 48909, 31007, 38026, 115181, 58951, 140964, 218906, 187969,
    117573, 38109, 38115, 194986, 107992, 38143, 38188, 193864, 38198, 209005, 38297, 38310,
    199768, 113459, 160871, 38346, 108120, 114605, 38367, 152603, 12733, 197636, 201844, 45775,
    181573, 30695, 59385, 213280, 38559, 38563, 203837, 221575, 168807, 33509, 139899]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (2, -1, -1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [5496]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [5496]
private theorem eq24 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (4, -3, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [5496]
private theorem eq25 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (4, -1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [5496]
private theorem eq26 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (4, -3, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [5498]
private theorem eq27 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [5496]
private theorem eq28 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (2, -1, 1) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,7,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,5,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,7,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,5,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (5,3,3) (4,3,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,3,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,1,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,3,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,1,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (5,3,3) (4,1,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,7,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,5,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,7,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,5,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (5,3,3) (4,3,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,3,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,1,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,3,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (5,3,3) (8,1,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (5,3,3) (4,1,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (5,3,3) (2,1,1) (0,1,1) R11.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done23 : Certified 17 19 dirs17 dirs19 (5,3,3) (4,-1,-1) (0,1,1) R11.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (5,3,3) (4,-3,-3) (0,1,1) R11.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (5,3,3) (4,-1,-3) (0,1,1) R11.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (5,3,3) (4,-3,-1) (0,1,1) R11.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 19 dirs17 dirs19 (5,3,3) (2,-1,-1) (0,1,1) R11.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done27 : Certified 17 19 dirs17 dirs19 (5,3,3) (2,1,-1) (0,1,1) R11.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 19 dirs17 dirs19 (5,3,3) (2,-1,1) (0,1,1) R11.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done0 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,0,0) (0,1,1) R11.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done27 done28

theorem complete : Certified 17 19 dirs17 dirs19 (5,3,3) (1,0,0) (0,1,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo1.R11.PosX

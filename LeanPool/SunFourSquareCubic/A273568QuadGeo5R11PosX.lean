/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R11Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R11.PosX
/-- Packed bitset 0 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask0 : Nat := sunMask% [
  "ffffffaffc9b8cec8bccec888caf99ffffffacac888cafc88ceec8g12/9fac8feeaeaa9eaf8fceececccae",
  "8aacfc88eeeefe9eac89g12/a8ff9964e44ff0a600f8af99fffffff22c00a024c0206720g12/b13ff06226",
  "22f42700677f44f82c8023772a6226222aa608666446g12/74644632262398ff99ffffff1fa40010644f18",
  "6600g18/72263236272256f444d8ac88307f20722622fae4085664f4ffffff88fcb9f0348288ac8888af99",
  "ffffff0024ff002648006f00g12/11351362262a14af02fe6444c12c80ffffff62f623ffb4084e6444ffff",
  "ffd9fdfd9175f7b175f59dfffdffffff9575f5bbf7f7f5f7fdg12/91f5f5f377ff9577f5ffffffd57dffb3",
  "77f7f377f79bf7ffd775f5g126/eefefb24355324f510fcffddffffff243410ffffff247610g12/3534106",
  "7363224371076ff54ec3c906f74d4667676aebc1877ff55ffffffabffbb2fa6a223f622fbafbbffffff6f6",
  "6e6232662676666g12/3fa622632ff2272722676766e32ea367766f6767662ba72a676666ffffff99fcf91",
  "5f40613f440ddffddffffff3bf66399fcc811f688g12/55f444f3f62295f74f57f46fd1fca0b9fcfc73f66",
  "21bf40a77f444ffffffb8fcdd313557a03440a8aff9ffffff30644f302f40236662g12/3124406226622f2",
  "740666444f13dd1ffffff6626626aa648666464ffffff98fc99003703403401ccffdg13/013441g18/1134",
  "016236238d3701cefccdf23eb3657445eafeab3eb66bcefccdffffffddfddf00e41af22c208faff9ffffff",
  "0024008f2740206600g12/576f5462ae23042f80666454e6aea22474206236f2fba4f8466444fffffff8fc",
  "9ff87402002400bbbffbffffff4fa404002ec1046600g12/73f62366262324270446ec54df2c8f20f40862",
  "26226eec4c46654fffffff8cfc9f05f4020526f28dafbbffffff0c2502153573546646g12/152402662622",
  "ffffff466446c66c82f474026626261fb51b666446ffffffaafffb102512ffffff89af99ffffff02251000",
  "7550g18/112510eaafba362732466554e56dd6b87510eaafba4fe55dceefdcffffffbbffbb99af8ad56f56",
  "99af9fffffff512f02312f60116f88g12/332f22732ff69dafaf5f6f44d12fc0397ff2772f221baf0c576f",
  "46g126/88fc990064820024ff88af9dffffff88ac880f254800f600g12/113551ef2622ffffff4664c4ff2",
  "d8021fc40e226221aa408466f54ffffffdffcdd546446f6666edcffddffffff546f44f46c4c766666g13/5",
  "6c447676667667f656f44fd47cc47474447666665ee45c767666ffffff8ffc990c240a4fa4008cff99ffff",
  "ff0f6c00262ef2047604g12/1df50f76f7225477c4466444c46c802f74006626628fa408466444ffffffaf",
  "ffbbffffff242501eeefdfffffff243f01243553246701g12/35250167ff23f6272b766545ecad81247501",
  "77ff33aea509666767ffffffa8fc99a8fc8aacac88fcafd9ffffffaaae88a8aed8a8ee8ag13/9acf8eaaea",
  "eacaf88eeeccce9ac98e9fcf8ffffffaaecc8eeeeefffffffb9ffbfdd7f7f39373f9bbfbfffffff1d373f1",
  "9377f3f7fbg13/193f3fffffff5d777f5f77ffd97fff39773f7b373f3bb7ff5f777fffffff89ff990126f2",
  "f12c00g12/456454272662816600g18/632f2205f704476445cf2e8065744463262f8bac88476444"]

/-- Packed bitset 1 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask1 : Nat := sunMask% [
  "ffffff8ffc9b8cac8b8cac888caf99ffffff8cac888cafc88cee88g12/9dac8feeaeaa9caf8fceececccac",
  "8aacfc88eeeefe9eac89g12/a8ff9964644ff02400f8af99fffffff02400202440206720g12/313ff06226",
  "22f42700677f44f02c802377226226222aa608666446g12/54644632262398ff99ffffff1f240010244f10",
  "6600g18/72263236272256f444d8ac88307f20722622faa4085664f4ffffff88fcb9f0340288ac8888af99",
  "ffffff0024ff002440006f00g12/113513622622142702f66444c12c80ffffff62f623ffb408466444ffff",
  "ff99fdfd9175f79175f599fffdffffff9175f5b3f7f7f177f5g12/91f5f5f377f79577f5ffffffd17dffb3",
  "77f7f377f79bf7ffd775f5g126/aefebb24351324f510fcffddffffff243410ffffff247610g12/3534106",
  "7363224371076ff54e43c906f74546676762eb41877ff55ffffffabffbb2f262223f622fbafbbffffff676",
  "666232662676666g12/3f2622632ff2272722676766e32ea367766f6767662ba72a676666ffffff99fcf91",
  "1f40211f400ddffddffffff33f62399fcc811f600g12/55f444f3f62215f70f57f46fd1fca0b9fcf873f62",
  "21bf40a57f444ffffffb8fcd9313553203440a8aff9ffffff30244f302f40236662g12/3124406226622f2",
  "740666444f13dd1ffffff6226622aa648666464ffffff98fc99003503003401ccffdg13/013441g18/1134",
  "01623623053701cefccdf23eb3657445eabeab3ab62bcefccdffffffddfddf002412f024208faff9ffffff",
  "0024000f2540006600g12/556f54622623042f00466454e22ea22074206236f2fba4f8466444fffffff8fc",
  "9ff03402002400bbbfbbffffff0f2400002441006600g12/33f623622623042700466454df2c8f20f40062",
  "26224ee44c46654fffffff8cfc9f05f4020524f28dafbbffffff042502153573546646g12/152402662622",
  "ffffff466446c42c82f474026626221fb51b466446ffffffaaffbb102512ffffff89af99ffffff00251000",
  "3550g18/112510eaafba362732466554c56dd6307510eaafba4fe55dceefdcffffffbbffbb99af8a556f56",
  "99af9fffffff112f02112f60116f00g12/332f22732ff29dafaf5f6f44d12f80317ff2732f221baf08576f",
  "46g126/88fc990024020024ff88af99ffffff88ac880f254000f600g12/1135116f2622ffffff466444ff2",
  "d802174006226221aa408466f54ffffffdffcdd546446766666dcffddffffff546f44f46444766666g13/5",
  "64447676667667f656f44fd47cc47474447666665ee45c767666ffffff8ffc990424020f24008cff99ffff",
  "ff0f24002626f2047600g12/15f50f76f722547744466444c42c802f74006626220fa408466444ffffffaf",
  "ffbbffffff242501ecefdfffffff243f01243553246701g12/35250167ff23f62723766545e42d81247501",
  "77ff332ea509666767ffffffa8fc99a8fc8aa8ac88f8af99ffffffa8ac88a8acd8a8ee8ag12/b9acf8eaae",
  "aaacaf88eeeccce9ac98a9fcf8ffffffaaac88eeeeefffffff99ffbf5d7f7f19373f99bfbfffffff19373f",
  "19377f1f773g13/193f3fffffff5d777f5f777fd93fff39773f7b373f1bb7ff5f777fffffff89ff990124f",
  "2f12400g12/456454232662016600g18/632f2205f700476445cf2e8065744463262f8bac88476444"]

/-- Packed bitset 2 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask2 : Nat := sunMask% [
  "g10/bg15/bf9g39/aebfffffffbfbfffdffffffffefffffdffefeeffffeg19/bg14/9ff9g19/ecg17/dfff",
  "feef7g20/eff7ffefffffeaffbffef4g80/bff7g64/bfbbg18/dg17/9fbdbbfffffbbg14/dfdg14/bfffff",
  "f5ffffffffdffdg56/9ffdffffffffbff7g11/dffff77ffff77g11/5g190/bffbfffffbbf3g23/77ffffbf",
  "bg253/bg18/bg22/abg16/bbg10/af77ffee76fffbg17/bfffffe66g128/dffddg37/ag17/dfffddefffff",
  "ef3fffeff7ffeffffffff5fffff7ffffbffffffdfdg25/bbffbg19/cg17/bffbbfe7fffff3ffffefffffff",
  "dfffef5ffffbfbffeffffff7fffffffffdg18/dg22/dcg16/ddffffee67g14/dffffffc77ffef66ffdg380",
  "/dddg37/bg17/9bdddg16/dffffdfffdffffff3fffffbfbg133/9ffff9g17/dg18/aeg16/bg12/e7fffee7",
  "fffcefffdffffffef2g10/eg73/ddg17/dffffdfdfdf5g16/77g11/df9g17/dg38/ecfdfbffffffbg12/ef",
  "ffdfdg10/effffeeeg27/bbg40/9bg11/77g15/d7fffff3fffffbfffff77g99/d7g21/"]

/-- Packed bitset 3 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask3 : Nat := sunMask% [
  "g26/bfbg39/aebfffffffbfbfffdg14/dffefeeg81/dffffeg23/eg101/bff7g86/dg17/bffdfbfffffbg3",
  "9/5ffffffffdffdg56/dffdg47/dg190/bffbfffffbbg25/77g260/bg41/ag18/bg10/ef77ffeef6g27/ef",
  "6g128/dffddg37/bg17/dfffddefffffef7fffeff7g11/5g45/bbffbg19/dg17/bffbbfe7fffff3ffffeg1",
  "1/ef7g45/dg23/cg16/dfffffee6g22/e77ffef6g424/bg17/dbfdg17/dg15/3g201/bg12/efffffeg103/",
  "ddg17/dffffffffdg18/77g11/dfdg56/ecfdfbffffffbg16/dfdg15/eeeg27/bbg40/bbg35/bg112/d7g2",
  "1/"]

/-- Packed bitset 4 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask4 : Nat := sunMask% [
  "g10/bg17/9g49/bfbfffdg14/dffffeeg62/eeg23/eg22/eg18/ef5g80/bff7g86/dg77/dg71/bg19/7fff",
  "ff7g12/dg200/bg25/77g260/bg18/bg22/abg28/eff7ffeef6g27/eeeg128/dfffdg37/bg29/ef7fffeg1",
  "4/dg45/bfffbg19/dg23/effffffbg16/ef7g26/dg18/dg22/dcg22/ee6g22/e7fffefeeg423/bg238/eeg",
  "29/effffeg17/ef3g112/dg18/77g13/9g17/dg43/bffffffbg16/dfdg16/eeg27/bg55/7g15/dffffffbg",
  "12/7g99/d7g21/"]

/-- Packed bitset 5 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask5 : Nat := sunMask% [
  "g10/bg15/bfbg49/bfbg12/efffffdffefeeg110/eg101/bff7g131/dfdg21/5g95/dg23/dg199/bbf3g23",
  "/77g260/bg18/bg22/abg28/eff7fffffffffbg23/ef6g128/dfffdg37/bg31/7g18/dg17/dfdg25/bbffb",
  "g19/cg23/e7fffff3g12/dfffef5g16/7g28/dg23/cg22/ee6g15/dffffffc77ffffe6g384/dg38/bg238/",
  "eg31/7fffffffffceg10/ef2g10/eg97/dg37/dg17/dg43/bffffffbg12/efffdfdg16/eeg27/bbg54/7g2",
  "2/bg12/7g99/d7g21/"]

/-- Packed bitset 6 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask6 : Nat := sunMask% [
  "g10/bg17/bg49/bfbfffdg14/dffffeeffffeg58/eg49/7ffefffffeafffffef4g80/bff7g67/bg18/dg77",
  "/dffdg88/7fffff7g12/dg232/bg255/bg41/ag29/af77ffeef6g21/bffffff6eg128/dffddg37/ag29/ef",
  "3fffeff7g11/5fffff7ffffbg34/bfffbg19/dg30/bg18/7ffffbfbg19/dg18/dg22/dcg47/e7fffef6fff",
  "dg475/3fffffbfbg206/eg128/dffffffffdf5g16/77g11/dfdg17/dg50/bg16/dfdg10/effffeeeg106/b",
  "fffffbg106/d7g21/"]

/-- Packed bitset 7 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask7 : Nat := sunMask% [
  "ffffffafff9fffffffcfff8f8fffbfffffffafff8fffffffcfffcg17/cfffffbfbg11/cfff8g13/9fffcg1",
  "3/afff9g11/88ffffbg11/88ffffffafffeag17/effffaeffffbag11/cefffefeffffaafff8fffffdg19/b",
  "ffffbg12/9ffff9g10/dbg24/bffffbdffffddfffd9g11/bffffdddg11/dbffbdffffffcbffa9g24/53fff",
  "bg17/befffae77ffbaffffffcbffa8ffffff6fffabffffbg13/d9g10/b9ffff9dg10/97g11/5g23/3ffffb",
  "7g10/ddfffff7fffff3g10/d7g142/3dfff9g12/bdff99fffffffdffdbg16/dbffffbf37ffbb77fffdfdff",
  "9f7fffdd77ffffbfffdg13/abffbg11/befbffbbffffffefffefffffff67ffeeg16/ea6ffffe37ffbb77ff",
  "ffebffabffffff67ffeeabffaa67ffeeffffff99fffdffffff1bfff8fdfffdfffffffbffebffffff3bffea",
  "g16/cef3ffaef7g11/bffaafdfffd7fffef9fff8a77ffcdffffffbag10/aaffeaaafffbffffffb2ffeffff",
  "fff23ffeg17/efffffff6ffffa66ffeffbfffbffffff76ffeafaffeff6fffeffffffd9ffbfffffff58ff8f",
  "ccg46/6fffafffffffceffeg14/affaffeffefceffcfffffffddffdg25/80ffa9g10/cag16/de72ffaf6ff",
  "fbaffffffeeffaaf4ffed72fffaffffff47ffccg18/08ff9cbbfffbg22/cag16/ebffffff2fffbe47fffcf",
  "ffffff6ffcd72ffaaeeffcc47ffcfffffffccffdfffffff4dfffecdg10/ccffceffffff54fffeg17/e66ff",
  "feg12/cffffef6ffcf6fffefdfffdf67ffceffffffaag16/9bfffdffffff83fff8g30/eafffefffffff6ff",
  "fceffffeffffffeafffaffffffcffffcffffffbfffbfffffffdfffde99ffbfffffffd1ff8fffffffd5ffce",
  "g16/eaffffffbfffbf5fffecf9ffc87fffff77ffbadfffccf7fffeg144/dbffbdffffffdaff9cffffff53f",
  "fdg17/dg14/effecfffffd77ffcdffffffdaff8cf6ffdcffffffdfffddfffffffefffedcfffdg10/edffff",
  "ff76ffeeg16/ce77g11/6ffefdcffcc75ffdd76ffeedeffdc76ffeeg11/dg10/88fcfff9g10/88fffffffc",
  "ffceg16/effffffffefffeffffecfcfff8ffffcdfffffbffffaffeffcg19/bdff99g12/b5ff9fffffffbff",
  "fdbg16/db77ffbff7ffbbfffffdfdfffb75ffddffffffbffff977g11/8fffdfffffffcfff8fcfff9ffffff",
  "fafff8fffffffafffag17/ag17/df9fffafdg11/afff8g12/b9g10/79ffff9bg10/9dg10/3g29/7fffff5g",
  "11/7dffff7bffffbbffff5g24/9ff9g14/dffdg11/dbg19/bffbg17/bbfdffdffbfffffbff9bffffdf"]

/-- Packed bitset 8 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask8 : Nat := sunMask% [
  "g10/bg17/bg19/cg21/cfffffffbg47/bg41/eg47/efffffeg95/bg89/dg23/efffeeg48/dg71/bg239/bg",
  "47/bfffbg59/efffffffbg23/efffefffffffeg11/bg42/bg23/bg52/bg18/bg22/abg20/efffffffeffff",
  "eeeffeg17/effffffffefffeg126/dfffdg59/dffbg23/dg47/bfffbg41/bffffffbfffffdg41/dg18/dg2",
  "2/dcg21/eeefffeg19/effefefffeg12/eg145/dg22/dg35/dg204/bg35/effeeg55/dfffdg41/eg25/dff",
  "fffeg11/efffeg25/dg23/eg29/eg35/eg101/dg33/dg17/dg19/ag21/ag25/dg47/bg71/dg119/dg22/"]

/-- Packed bitset 9 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask9 : Nat := sunMask% [
  "g10/9bg14/af9g15/afceefeefeg23/b9faf9fefeeeefffefaeffdeeefeeg20/bg18/bff9g17/cfeeg23/a",
  "feffffff9fefffefffffffefffeffafefffffffffeffcg29/dg15/efcfffeff9g20/efffbfaffbffffeg27",
  "/eeg45/eefecfefffcg18/efefeedffffffeffeecffdfeg21/dfdffffffdg22/dg48/9ffffdfffffffffdg",
  "23/dfdg192/effefbafbfbbfefffeeefffaeg29/bfffbg15/eg17/bfeg25/ebeg11/efeg13/efefeg10/ef",
  "fffffff9ffff9g16/ddg13/9ffc9fdfffdg19/bfeeaddg11/bfefafdfffefffeeg10/ccdffffffbg18/ag1",
  "7/affefabg28/efffffeefeeffbg23/efeeg11/bg32/bg29/bffeg11/eg17/ag11/eg11/dg15/bff9g14/b",
  "fd9fffff9g19/bfffffdffddg11/bfdfdg17/dfdg25/bbffbg18/acfef9g18/eeffefafbf9eeffefedffcf",
  "ffefdeeg16/efffffffdg18/dbffbg13/dbffbfceefeg18/eeeefag12/dffffffeffeeefaeeg11/dg371/9",
  "9g32/afc8f9fff9g34/eefffff8ffffeg18/eg145/cg17/eeffffefeg27/dffffffeefffefcfffffdffffb",
  "g12/dg30/dg14/dffdg46/dfffdg33/9g32/aff8fffefag26/bg12/efafffdfeg14/eeg27/bbg52/dg17/d",
  "ffffffbg21/bfff9g33/bffbfffffbg24/9fffbg12/bg22/df"]

/-- Packed bitset 10 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask10 : Nat := sunMask% [
  "g10/9g15/bf9g49/bfbfbg10/effffffffefeeg39/bff9g19/eeg32/bg13/effffffag11/effdg79/bg131",
  "/dffdg23/dffffffffdg22/dg48/bg14/dg23/dfdg197/bbfbfbg43/bfffbg91/efeg26/9g16/ddg47/ag1",
  "5/efafffffffffeg11/cddffffffbg18/bg22/abg28/eg12/bg23/efeg132/dg106/dfdg25/bbffbg19/cg",
  "23/effffffbfbefffffffffcfffeg28/dg18/dg23/cg40/dffffffefffffffeg384/9dg37/9g45/dg193/e",
  "g41/eg12/bg43/dg64/dg37/bg68/bg12/efag20/eeg27/bbg77/bg135/"]

/-- Packed bitset 11 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask11 : Nat := sunMask% [
  "g15/c8g11/9g21/efcg27/bfeg16/dffffeeffffefcg13/afffffeffeg32/efeg23/eeffffbg15/bffffff",
  "fbfffefaffffffdg17/ddffffffffdfff9g22/dg44/9fffdfffffbffffdg22/c8ag10/99g18/9fff9g23/e",
  "efffffeg22/efffff8g13/dffdg68/bg17/bg20/dg133/bbffffbg60/bg31/bg255/bffddfbffddfffffff",
  "fbg22/afeeeg25/efffeeeeeecg18/bfbfffffeecfeg126/dffddg37/acef9g20/eefefefbfeeeefffefff",
  "ffffcfde9fffffefbag18/d9ffffd9bg11/bg22/9g25/bfbfffdg11/bfffbbffbfbfffffdg13/cfffffcff",
  "ffefffffffdg22/dcg22/eeeffeg19/effffefeffedg23/dg16/dg47/effffffdffffeg17/eg11/cg10/bb",
  "9fff9afffffff9ff9g19/bfffbg25/bfffefdfefceffffffbbffffffafbadfefcfffeffeg132/effeaeg30",
  "/efffag19/efffeefffffffefeeefffffffbffffffbfbffabfeg16/efffffdfefffffffdfffdg45/efefff",
  "fffdefeg16/eg10/efefeffffffdffff9fffffafffffffdg22/eeg23/efffefefffecfeg14/9effffaffff",
  "ffcfeg75/efffeffefffffeefdffffffffcfdddffffffeeffcg16/cf9fffceag10/d9g19/eeeeg20/eeeee",
  "febfeeffffdffffffff9fcf9ffffffffefcffeeeg12/bg14/bg71/9ffbfffbfbfffbg20/bfffefag33/e9g",
  "24/efffffffffefffffffffdfcdfffeeg14/"]

/-- Packed bitset 12 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask12 : Nat := sunMask% [
  "g28/dg70/dffffeeffffefcg55/eg59/effffffffdg150/b9g18/9g63/bg13/dffdg107/dg133/bg98/bg2",
  "55/bg18/bg22/ag29/eg30/bffffffeg129/dffddg37/ag29/efffffeg14/dedffffffffag38/bg74/bfbg",
  "19/dg18/dg22/dcg47/effffefefffdg141/bbg16/9g59/cg15/afbbffefcfffeg227/bffffbbg34/dfffd",
  "g85/efeffffffffdffff9g36/eeg29/eg21/deffffbffffffcg93/dffffffffdfdfdg27/df9g17/9g67/df",
  "dfdffffffffeffffeeeg12/bg14/bg71/dffffffbfbfffbg106/dg22/"]

/-- Packed bitset 13 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask13 : Nat := sunMask% [
  "b1ff11ffff5599fff99fff11b7ff3395ff19b9ff15f9ffb9d5ffff93ff11f9ff1f91ffffd7ff759bffb9f3",
  "ff3fb3ff33fdffddffffffd5fff5b1ff1571ff51f1ff55fbfffb5dff55g10/51f1ff5fd9ffd9d9ffff53ff",
  "51f9ff5151ffff75ff75d9fffb77ff7773fff3d9ffdd51ff5fddffdd51ff5131ff11ffffff99ff991dff11",
  "f1ff3515ff11f1ff9199ff9911fffff3ff1551ff1f1fffffd5ff7599ffbd33ff37bbffbb99ff9f73ff3355",
  "ff7511ff1571ff7ff1ff7fdbffff5dff7f59ff7f57ff7ff9ffffd9ffff55ffff53ff7fffffff5fffff55ff",
  "ffd9ffff73ff7ff3ff7fd9ffff51ff7f55ffff73ff7f31ff1151ff1599ff99bdff9d55ff751fff11ffffff",
  "bbff99f1ffff13ff1157ff19dg11/bbffbb33ff37b7ff339bff9d93ff1155ff5ff1ff1f35ffff15ffff9bf",
  "fffbdffff11ffff35ffffb9ffffbbffff51ffff13ffff71ffff33ffff75ffff99ffff33ffff33ffffddfff",
  "f11ffff55ffff55ffff7fff5575ff5599ff991dfff1g12/b9ff99ffffff13ffff13ff1157ff55ddffff55f",
  "ff599ffb933fff733ff3799ff9d17ff1155ff5519ff113ffff35ffff79ffffb1ffff71ffff73ffff3bg11/",
  "1fffff1ffffb5ffff31g11/9ffffb3fffff3ffff39fffff5ffff35ffff73ffff3ffffff19ff1fddffdffdf",
  "f1b1fff3715ff17b1ff1399ff9b33g10/51ff1311fffff5ff77b9ffbff3ff37ffffffb9ff9f15ff1355ffd",
  "7ffffff31ff1111ff15d9ff991dff1fb9ffbb15ff11b1ff1fbbffbb11fffff7ff5551ff3111ffffddfffd9",
  "fffb933ff773bff339fff9f95ff11g12/77ff7731ff3db9ff993dff11f1ff3135fff1b1ff91b9ff993ffff",
  "f77fff775fff7b9g16/3g17/31ff117fff5575ff5dbfff1f91ff1fffffffddff5f91ff3f95ff1ffffffff9",
  "ff9ff9ffff93ff5fd1ff1fd5ffffd5ff7f9fffbff3ff7fb3ff3f9fff9f91ff1fffffff91ff1f39fff119ff",
  "f59ffff9ffffff19fff1fdfff1bbfff3ffffff9fffff1bfff159fff33bffff5ffff7f9fff93bfff7ffffff",
  "f9fffd19fff15dfff519fff131ff119dffddddffdd1dfff111ff3115ff11b1fff19bff9911ffff13ff157f",
  "ff3311ffff55ff77f9fff9bbffbffffffff9ff9dffffffd5ff5539ff1135ff1f1fff159dff991dff1915ff",
  "b577ff77b5ff119dff99f5ffff37ff7f77ff7f9dfffff5g17/7ff33ffffff37ffb3ffffff15ff1131ff71f",
  "1ff7599ffd91dff5191fff1ffffffbfffd1bbfffb55ffff13ff51ffffff11ffff5fff759dfff93fff7733f",
  "f7b9dfffdg12/31ff5135ffff11ffffddffff9dffff31ffff35ffffbdffffd9ffff13ffff17ffff51ffff5",
  "5ffff55ffffbbffff37ffff33ffff99ffff33ffff55ffff11ffff73fff793fff79bffff9fffff1ffff717f",
  "ff7b3fff7dbffff33g10/53fff7f3ffff57fff79bffff33ffff33ffff9bffff57fff75ffff713fff7f5ff5",
  "ff1ff7ffffffffdfffff3ff7ff5ff5ff1ff7ff9ffdff1fffff3ff5ff1ffdff1fffff5fffff9g11/3ff7ff9",
  "ffdff5ff5ff5ff5ff3ff5fffff13ffffff9bff9b1ffff31fff3317ff13b3ff33dfffdf9bffff9fff1353ff",
  "1313ffff77ff779bffbb37ff37bbffbb9bffdf13ff1357ff5f13fff3g18/9dff9937ff33f7ff33b1ff1f99",
  "ff9951ffff73ff3351ff11bbffff55ff7f99ffb933ff3f33ff3399ff9d91ff1155ff7571ff1139ff917dff",
  "559fff9d9dff31ffff331dff11f9ff1199ff9f3bffff9ffff159ff1119ffff5ffff5bfffbb7bff373bff3f",
  "d9ff9d1dff315dff55fffffff1ff1133ff37ddff99ffffff13ff3115ff11bdffb999ff991fffff73ff9151",
  "ff11fbffff55ff75d9ffb9ffffff33fff3ddffdd1ffff17dff5559ff1131ff111fff3599ff991fff19ffff",
  "ff15ff11b1ff1199ff9911ffff13fff15fff31f1ffff55ff7599fff93bff3733ff3799ffbd11ff31ddffdd",
  "57ff55"]

/-- Packed bitset 14 in the quad geo5r11pos x certificate. -/
noncomputable def certificateQuadGeo5R11PosXMask14 : Nat := sunMask% [
  "b1ff11ffff5599fff99fff11b7ff3395ff11b1ff15f9ffb9d5ffff93ff11f1ff1f91ffffd7ff759bffb9f3",
  "ff3fb3ff33fdffddffffffd5fff5b1ff1571ff51f1ff55fbfffb5dff55g10/51f1ff5fd9ffd9d9ffff53ff",
  "51f1ff5151ffff75ff75d9fffb77ff7773fff3d9ffdd51ff5fddffdd51ff5131ff11ffffff99ff991dff11",
  "f1ff3515ff11f1ff1199ff9911fffff3ff1551ff1f1fffff55ff7599ffbd33ff37bbffbb99ff9f73ff3355",
  "ff7511ff1571ff7ff1ff7fdbffff5dff7f51ff7f57ff7ff9ffffd9ffff55ffff53ff7fffffff5fffff55ff",
  "7fd9ffff73ff7ff3ff7fd9ffff51ff7f55ffff73ff7f31ff1151ff1599ff99bdff9d55ff751fff11ffffff",
  "bbff99f1ffff13ff1157ff115g11/bbffbb33ff3737ff339bff9d13ff1155ff5ff1ff1f35ffff15ffff9bf",
  "fffbdffff11ffff35ffffb1ffffbbffff51ffff13ffff71ffff33ffff75ffff99ffff33ffff33ffffddfff",
  "f11ffff55ffff55ffff7fff5575ff5599ff991dfff1g12/b9ff99ffffff13ffff13ff1157ff55ddffff55f",
  "f7599ffb933fff733ff3799ff9d17ff1155ff5511ff113ffff35ffff79ffffb1ffff71ffff73ffff3bffff",
  "7ffffff1fffff1ffff35ffff31g11/9ffffb3ffff73ffff39fffff5ffff35ffff73ffff3ffffff11ff17dd",
  "ffdffdff131fff3715ff17b1ff1399ff9b33g10/51ff1311fffff5ff77b9ffbff3ff37ffffffb9ff9f15ff",
  "1355ff57ffffff31ff1111ff15d9ff991dff1fb9ffbb15ff11b1ff1fbbffbb11fffff7ff5551ff3111ffff",
  "ddfffd9fffb933ff7733ff339fff9f15ff11g12/77ff7731ff35b9ff993dff1171ff3135fff1b1ff11b9ff",
  "993fffff77fff775fff7b9g16/3g17/31ff117fff5575ff5dbfff1f91ff1fffffffddff5f91ff3f95ff1ff",
  "ffffff9ff9ff1ffff93ff5fd1ff1fd5ffffd5ff7f9fffbff3ff7fb3ff3f9fff9f91ff1fffffff91ff1f39f",
  "ff119fff59ffff9ffffff19fff1fdfff1bbfff3ffffff1fffff1bfff159fff33bffff5ffff7f9fff93bfff",
  "7fffffff9fffd19fff15dfff519fff131ff119dffddddffdd1dfff111ff3115ff11b1fff19bff9911ffff1",
  "3ff157fff3311ffff55ff77f9fff9bbffbffffffff9ff9dffffff55ff5531ff1135ff1f17ff159dff991df",
  "f1115ff3577ff77b5ff119dff99f5ffff37ff7f77ff7f9dfffff5g17/7ff33ffffff37ff33ffffff15ff11",
  "31ff71f1ff7599ffd91dff5111ff71ffffffbfff51bbfffb55ffff13ff51ffffff11ffff5fff759dfff93f",
  "ff7733ff739dfffdg12/31ff5135ffff11ffffddffff1dffff31ffff35ffffbdffffd9ffff13ffff17ffff",
  "51ffff55ffff55ffffbbffff37ffff33ffff99ffff33ffff55ffff11ffff73fff713fff79bffff9fffff1f",
  "fff717fff7b3fff7dbffff33g10/53fff7f3ffff57fff79bffff33fff733ffff9bffff57fff75ffff713ff",
  "f7f5ff5ff1ff7ffffffffdff7ff3ff7ff5ff5ff1ff7ff9ffdff1fffff3ff5ff1ff5ff1fffff5ff7ff9g11/",
  "3ff7ff9ffdff5ff5ff5ff5ff3ff5fffff13ffffff9bff9b1ffff31fff3317ff13b3ff33dfffdf9bffff1ff",
  "f1353ff1313ffff77ff779bffbb37ff37bbffbb9bffdf13ff1357ff5f13fff3g18/9dff9937ff33f7ff33b",
  "1ff1f99ff9951ffff73ff3351ff11bbffff55ff7f99ffb933ff3733ff3399ff9d11ff1155ff7571ff1139f",
  "f117dff559fff9d1dff31ffff331dff11f9ff1199ff9f3bffff1ffff159ff1119ffff5ffff5bfffbb7bff3",
  "73bff3fd9ff9d1dff315dff55fffffff1ff1133ff37ddff99ffffff13ff3115ff11bdffb999ff991fffff7",
  "3ff1151ff11f3ffff55ff75d9ffb9ffffff33fff3ddffdd1ffff175ff5551ff1131ff111fff3599ff991ff",
  "f11ffffff15ff11b1ff1199ff9911ffff13fff15fff31f1ffff55ff7599fff933ff3733ff3799ffbd11ff3",
  "1ddffdd57ff55"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R11PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R11PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R11PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R11PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R11PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R11PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R11PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R11PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R11PosXMask8
private noncomputable def m9 : Nat := (sunMask% ["g2880/"])
private noncomputable def m10 : Nat := (sunMask% ["g2880/"])
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := certificateQuadGeo5R11PosXMask9
private noncomputable def m13 : Nat := certificateQuadGeo5R11PosXMask10
private noncomputable def m14 : Nat := (sunMask% ["g2880/"])
private noncomputable def m15 : Nat := (sunMask% ["g2880/"])
private noncomputable def m16 : Nat := (sunMask% ["g2880/"])
private noncomputable def m17 : Nat := certificateQuadGeo5R11PosXMask11
private noncomputable def m18 : Nat := certificateQuadGeo5R11PosXMask12
private noncomputable def m19 : Nat := (sunMask% ["g2880/"])
private noncomputable def m20 : Nat := (sunMask% ["g2880/"])
private noncomputable def m21 : Nat := (sunMask% ["g2880/"])
private noncomputable def m22 : Nat := certificateQuadGeo5R11PosXMask13
private noncomputable def m22c0 : Nat := certificateQuadGeo5R11PosXMask14
private noncomputable def m23 : Nat := (sunMask% ["g2880/"])
private noncomputable def m24 : Nat := (sunMask% ["g2880/"])
private noncomputable def m25 : Nat := (sunMask% ["g2880/"])
private noncomputable def m26 : Nat := (sunMask% ["g2880/"])
private noncomputable def m27 : Nat := (sunMask% ["g2880/"])
private noncomputable def m28 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [53763, 7297, 47242, 23869, 35449, 132555, 63831, 30245, 53782, 45668, 204257, 7376, 43562,
    181047, 42407, 53813, 53916, 214254, 53843, 24353, 53967, 381, 53935, 47501, 21190, 71821,
    54703, 1204, 54352, 93810, 200286, 54028, 48351, 54294, 100801, 1396, 127012, 7730, 24181,
    54111, 8085, 33230, 197441, 31348, 54122, 54134, 7772, 200226, 54185, 230987, 134980, 54239,
    176418, 7861, 8268, 54050, 27495, 54245, 206343, 54265, 128016, 180507, 54425, 18988, 112823,
    24658, 94308, 54214, 54723, 26485, 54743, 85143, 54629, 54469, 711, 132561, 54668, 69150,
    30862, 54848, 121918, 54876, 54906, 19251, 24347, 54985, 8641, 43784, 33962, 166312, 54707,
    29821, 54435, 128689, 54537, 29969, 596, 204391, 30438, 55027, 48035, 7704, 71848, 54790, 905,
    78907, 54956, 24558, 55833, 55097, 55417, 76315, 176864, 184500, 79311, 101547, 55299, 36737,
    113784, 55811, 190694, 55507, 101303, 55247, 55260, 56588, 55276, 55290, 55606, 101208,
    195693, 35644, 56136, 133006, 1873, 101262, 163812, 9691, 264285, 56719, 216562, 56752,
    131592, 55354, 55872, 206498, 55165, 55180, 55501, 24737, 55946, 9463, 57706, 28109, 140551,
    151896, 55968, 128808, 55619, 56017, 55664, 79421, 56058, 215118, 56095, 66385, 56694, 9156,
    55683, 135835, 56172, 56186, 56288, 49381, 211076, 56320, 122509, 220504, 11042, 34546, 69858,
    56390, 169824, 57978, 49567, 3346, 57372, 20985, 58389, 57445, 173469, 56453, 57514, 127303,
    50571, 57619, 31595, 45727, 55446, 56532, 180555, 222872, 156615, 55525, 133133, 30906, 56041,
    142830, 56645, 56678, 49164, 89099, 109954, 49341, 56826, 57795, 126895, 127114, 57830, 56902,
    50677, 80353, 99828, 28577, 195528, 200804, 169699, 12298, 56969, 156977, 250187, 57008,
    210609, 74219, 190849, 136081, 31726, 133190, 30491, 57132, 57209, 57251, 58325, 58345, 57343,
    223531, 157015, 66033, 58405, 57456, 102552, 58469, 38076, 11666, 67134, 140910, 56527,
    203899, 58598, 56800, 173478, 114311, 56348, 66530, 12161, 57941, 134254, 71236, 74132,
    166041, 80140, 58682, 58057, 80500, 197672, 58090, 26838, 90155, 112350, 114840, 119416,
    93850, 57222, 107003, 58293, 206838, 58380, 94472, 156746, 83909, 98856, 42939, 132717, 65371,
    12758, 12808, 246139, 93220, 189246, 57782, 57849, 57865, 50705, 200635, 168595, 129246,
    168614, 120531, 119400, 58069, 218404, 58172, 3645, 30500, 58250, 3719, 28811, 42904, 58357,
    25613, 58486, 46981, 46185, 57587, 28942, 58848, 238703, 97086, 233810, 233869, 248122, 58920,
    157134, 99299, 215544, 58988, 214503, 162129, 59065, 273454, 97200, 233972, 59139, 80892,
    266715, 59212, 152539, 170339, 242141, 59221, 59232, 4578, 59280, 59321, 243271, 59354, 4635,
    157390, 59388, 192897, 46236, 59404, 227268, 250367, 164729, 218507, 133365, 133383, 210953,
    100345, 30091, 212056, 59468, 248187, 275531, 146301, 59503, 223911, 259163, 197798, 59612,
    270208, 84212, 137394, 14089, 59683, 59706, 222604, 244576, 292568, 80995, 185084, 59763,
    180750, 59830, 203918, 59852, 59856, 240331, 290865, 262888, 59930, 231339, 185246, 239905,
    32123, 59952, 171846, 269586, 231346, 178145, 5180, 245863, 60057, 195405, 133909, 220875,
    111037, 103012, 227374, 30698, 259218, 60227, 60245, 75677, 60275, 127827, 60303, 60314,
    256618, 271550, 289254, 172705, 160724, 118676, 244942, 279432, 110240, 5254, 60534, 172258,
    207943, 60563, 158068, 60579, 60618, 173284, 219938, 60646, 272867]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [5515, 14937, 60678, 275652, 60697, 218673, 60710, 103460, 60729, 116027, 61173, 156042, 258734,
    81887, 61206, 292423, 61263, 61279, 147089, 241456, 61290, 51663, 138058, 51680, 61344, 61395,
    226255, 61414, 61439, 229470, 191758, 289988, 290040, 267663, 291042, 126257, 178807, 227740,
    61478, 61508, 124431, 61567, 248514, 167258, 70340, 237647, 15873, 61605, 61616, 260500,
    61644, 73956, 112627, 61669, 52237, 39699, 61712, 205291, 61795, 162833, 275752, 52320, 82440,
    71421, 52365, 272248, 61893, 16413, 259313, 61964, 259976, 61978, 108000, 275838, 62042,
    208872, 138474, 131141, 62106, 243784, 275847, 73345, 138545, 255620, 247860, 228066, 68194,
    232612, 120380, 104909, 62240, 251732, 62319, 62325, 62355, 62390, 62412, 121495, 121704,
    32509, 29388, 211697, 225031, 167620, 7196, 215453, 62515, 68365, 273061, 159159, 205111,
    105213, 240012, 258591, 105240, 62661, 159186, 127897, 62693, 148340, 167650, 62751, 205125,
    62826, 222315, 62848, 17214, 62901, 243050, 160461, 189684, 62921, 263254, 205319, 62960,
    253579, 174599, 235384, 222088, 63094, 237026, 163221, 63132, 63155, 139153, 105362, 254333,
    125337, 53413, 63203, 63216, 250969, 161254, 110809, 161131, 239766, 198849, 163355, 179704,
    73486, 285549, 285211, 95799, 63331, 63356, 63375, 256231, 118011, 293284, 63401, 17827,
    275997, 63445, 63471, 23681, 267911, 63510, 274203, 141660, 63551, 63558, 276040, 76113,
    282351, 276075, 63621, 125684, 63635, 63648, 85468, 63683, 144848, 35315, 139585, 284237,
    68750, 63769, 105773]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [56, 23891, 63820, 210827, 70611, 203629, 18379, 35865, 68757, 214871, 68825, 42363, 47268,
    23910, 47249, 24019, 63914, 157, 111252, 64291, 30405, 43611, 92401, 63930, 30313, 30347,
    181399, 47420, 193268, 64038, 281, 100475, 64108, 113474, 139742, 47356, 24946, 64224, 64016,
    139714, 71492, 43077, 189707, 74705, 307, 68853, 407, 83730, 64138, 232900, 63980, 24505,
    83691, 183794, 128521, 123, 69545, 27337, 24039, 106306, 27536, 150385, 27631, 71617, 209791,
    30284, 204519, 27326, 68832, 42440, 71594, 70727, 24533, 69072, 27607, 68972, 183815, 71133,
    77103, 7959, 71605, 64175, 181437, 132955, 68933, 69593, 1975, 54004, 83942, 225917, 70703,
    71836, 175445, 211335, 45806, 64789, 26391, 47739, 28089, 43841, 27347, 24572, 34142, 64918,
    28317, 47866, 71000, 215967, 220001, 21236, 77174, 10749, 24762, 85601, 45443, 69184, 8866,
    68954, 48248, 182507, 30581, 71861, 171478, 183629, 114156, 192782, 66364, 69356, 79757,
    127509, 9595, 9607, 69750, 41681, 85882, 65017, 20027, 92749, 66767, 72511, 4043, 122348,
    12445, 235282, 126092, 65401, 92667, 24642, 30528, 77291, 55114, 65084, 9857, 69709, 66331,
    49824, 65200, 28143, 34185, 1890, 1906, 233602, 76324, 223334, 27984, 75132, 259873, 50049,
    205790, 122253, 209895, 77390, 77555, 168986, 11175, 50218, 66613, 209909, 122268, 102264,
    4059, 172115, 20792, 31929, 72537, 211453, 267950, 72549, 149659, 10395, 72234, 69909, 65946,
    58191, 12448, 159992, 3694, 140754, 66906, 206917, 66013, 209966, 200882, 70122, 206958,
    84137, 102561, 107012, 102601, 77781, 50580, 72896, 72930, 70239, 238893, 252637, 260423,
    78143, 173974, 190040, 5995, 82175, 116677, 236473, 232493, 280564, 73418, 221804, 125279,
    175281, 171832, 239570, 105409, 68497, 284858]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [78306, 68784, 27262, 7452, 42843, 64745, 1383, 48380, 36439, 64940, 181470, 23989, 183844,
    69622, 31465, 54459, 122686, 20917, 73551, 397, 77036, 47955, 19288, 35579, 211377, 27715,
    47768, 8998, 73651, 96209, 156677, 188722, 155600, 10151, 90056, 122691, 270257, 11489, 90232,
    126058, 77734, 120122, 65359, 209969, 176096, 84930, 115904, 249933, 224510, 85363, 246164,
    234443, 110550, 82879, 241836, 229137, 17353, 214768, 245954, 218830, 216359, 108940]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [70593, 78306, 68784, 53824, 30818, 1383, 48380, 106046, 64848, 24085, 95975, 33605, 19483,
    64693, 8683, 183844, 1058, 64384, 69622, 122686, 20917, 73551, 397, 64336, 113538, 8983,
    73749, 73651, 96209, 188722, 155600, 65984, 270257, 66916, 77734, 90359, 80602, 250258,
    235913, 228930, 246048, 249933, 82879, 63030, 245954, 98191, 203320, 70533, 108940]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [70593, 78306, 27167, 7452, 30818, 41288, 24085, 73551, 42843, 64848, 397, 18701, 181470, 68985,
    64384, 69622, 48380, 84653, 31465, 8983, 19483, 122686, 53986, 19288, 47768, 73749, 8862,
    133165, 156677, 155600, 65984, 11489, 95342, 77734, 120122, 80602, 176096, 84930, 14518,
    115904, 74773, 116550, 234443, 226876, 82879, 203324]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [70595, 68784, 43517, 27262, 53824, 69050, 95975, 397, 64745, 106046, 73551, 47471, 23989,
    183844, 1058, 77147, 1383, 54095, 54459, 73749, 64693, 20917, 64176, 47955, 8983, 8998, 74432,
    75290, 188722, 10151, 270257, 77705, 11489, 66916, 90359, 120122, 176096, 84930, 115904,
    249933, 242590, 234443, 124552, 257892, 138887, 63026]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [63804, 47230, 63820, 210827, 18379, 35865, 63914, 157, 53893, 88754, 30356, 64010, 193268,
    64038, 64053, 18743, 64175, 181437, 64016, 139714, 64108, 113474, 64138, 232900, 64336,
    113538, 64275, 47537, 64083, 321, 7757, 64259, 63997, 63940, 47580, 128679, 8034, 64316,
    69304, 566, 141856, 131490, 36439, 64940, 182507, 30581, 149208, 33930, 1058, 64384, 106306,
    27536, 85207, 1040, 64766, 135233, 48188, 87411, 64451, 88372, 188328, 64586, 64918, 28317,
    64789, 47866, 71000, 47739, 64723, 133201, 69601, 66192, 48147, 64896, 26450, 182418, 126854,
    77010, 64560, 200324, 114537, 136734, 48096, 65401, 48323, 92667, 8416, 183287, 865, 48005,
    65059, 19777, 184001, 55114, 9857, 79574, 65116, 165278, 106589, 3094, 65226, 111265, 50042,
    11953, 30012, 114773, 120906, 210669, 34715, 120866, 66048, 99216, 50889, 140398, 43985,
    64630, 54759, 8533, 84733, 77291, 71863, 65084, 66214, 114156, 65017, 76324, 20027, 223334,
    101585, 65699, 75132, 73795, 160049, 92867, 69467, 65786, 74125, 107868, 92749, 49500, 65811,
    11175, 92948, 66649, 102769, 154657, 56958, 50351, 66767, 37774, 177339, 145442, 162109,
    66015, 96596, 96619, 229756, 71281, 90321, 66115, 66140, 67077, 22186, 102561, 108379, 42688,
    66150, 50559, 211895, 65413, 66281, 57689, 76242, 200916, 66364, 21301, 65584, 44150, 9595,
    66400, 69412, 50015, 219041, 66511, 131938, 113253, 162062, 110031, 2488, 65850, 131954,
    80000, 169676, 120973, 65984, 89714, 10483, 66916, 235499, 66976, 66067, 142228, 90359, 3852,
    67088, 11684, 80600, 106493, 136302, 67162, 219315, 67212, 67231, 267348, 207179, 201183,
    134639, 242365, 4306, 4328, 13288, 270186, 225830, 115329, 201297, 67349, 231323, 67423,
    201525, 201550, 273230, 228930, 67487, 260381, 14245, 201772, 4983, 129881, 262909, 246048,
    137741, 253002, 74241, 212281, 261409, 14518, 73113, 210184, 213041, 275095, 155125, 51381,
    249933, 78143, 67798, 231982, 67875, 67898, 104014, 124487, 276695, 52165, 124552, 68015,
    269382, 211783, 232493, 82879, 228196, 247333, 68630, 240049]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [56, 23891, 78306, 68784, 68757, 214871, 68825, 42363, 181399, 47420, 30405, 43611, 69050,
    41288, 64204, 142126, 53824, 30818, 88023, 69173, 100577, 100650, 77050, 210520, 68853, 407,
    150385, 27631, 64330, 68972, 76520, 154545, 183815, 8143, 123, 69545, 27326, 68832, 139742,
    47356, 69184, 8866, 69072, 27607, 161279, 259745, 30416, 75086, 132798, 48649, 69500, 84862,
    183844, 69622, 36141, 8959, 76820, 69286, 1383, 48380, 69241, 171954, 49792, 69356, 79757,
    230999, 9607, 69750, 75196, 89390, 28820, 70069, 70122, 69530, 70946, 50580, 175713, 117222]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [7272]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [7274]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [7272]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 56, 23891, 78306, 210827, 70593, 68825, 47268, 47249, 47306, 41288, 63930, 47420, 85542,
    157, 64053, 30405, 43611, 30818, 193268, 24085, 64291, 68853, 73551, 24161, 64108, 189707,
    30284, 24131, 139742, 85782, 64016, 47356, 407, 64138, 18701, 88023, 64224, 64010, 100650,
    209791, 181437, 232900, 24039, 7959, 48211, 64316, 150385, 69622, 69072, 27326, 74682, 64384,
    27536, 84653, 190433, 69545, 106306, 30528, 68972, 225917, 165259, 64083, 53986, 88740, 27347,
    1975, 36439, 76211, 252819, 211335, 182507, 64488, 79339, 114156, 68832, 24535, 77103, 48005,
    77036, 8983, 114128, 77174, 155600, 69593, 77146, 8866, 77059, 69286, 24397, 9011, 100726,
    47866, 26391, 77018, 47739, 54921, 19777, 71861, 171954, 183629, 106589, 108539, 77507, 48649,
    119164, 74705, 43668, 66192, 64896, 83942, 24642, 28317, 27607, 206420, 30581, 66214, 101073,
    71962, 3041, 192782, 101016, 9607, 66400, 92749, 11175, 84862, 66015, 71285, 114537, 865,
    72092, 43985, 64433, 65084, 133165, 9857, 65116, 77203, 156677, 9960, 69356, 145069, 48613,
    28143, 3234, 164619, 1906, 84776, 122253, 77365, 28017, 110032, 233741, 50200, 92760, 30468,
    89390, 122157, 20770, 211453, 75219, 122348, 172129, 57101, 140754, 169230, 177339, 145442,
    77407, 66916, 235499, 195543, 11608, 77734, 22186, 96046, 97059, 80600, 71109, 50889, 66150,
    50580, 219315, 276424, 77844, 207132, 273597, 129557, 86585, 70188, 270186, 269351, 235762,
    250258, 285296, 77921, 162276, 115376, 38457, 281483, 22421, 166836, 290844, 228930, 288241,
    70239, 226992, 269874, 78025, 5141, 14518, 111155, 60184, 78079, 78101, 264978, 185575, 78112,
    249933, 78143, 78150, 5995, 253138, 272209, 116623, 147540, 232397, 82879, 249885]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [63820, 27167, 203629, 181399, 63914, 78346, 7312, 64038, 30347, 63980, 106114, 281, 64175, 307,
    123, 8034, 42363, 139714, 24946, 8959, 64918, 30313, 181470, 42805, 34140, 183815, 71000,
    69319, 45443, 85581, 83730, 132955, 26344, 71605, 78448, 144920, 77291, 3094, 34185, 259873,
    122268, 144486, 95342, 25657, 72966, 223957, 190040, 78249]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [7274]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat := [7274]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [7274]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 56, 23891, 68784, 63820, 70595, 42363, 23910, 24019, 88328, 69050, 92401, 181399, 7512,
    63914, 18743, 43611, 30405, 53824, 64038, 111252, 95975, 407, 397, 74835, 113474, 43077,
    204519, 7629, 47356, 18516, 139742, 139714, 68853, 232900, 47471, 69173, 24946, 30356, 100577,
    71617, 64175, 27337, 64138, 71605, 142152, 8034, 27631, 183844, 27607, 43044, 68832, 1058,
    106306, 54095, 71935, 123, 27536, 24642, 183815, 70703, 27513, 321, 29686, 64176, 43841,
    68933, 64940, 199549, 175445, 92513, 75034, 30581, 9049, 71863, 27326, 70725, 71133, 183287,
    35579, 73749, 21236, 2002, 188722, 68984, 69184, 132955, 71649, 76820, 71722, 168225, 194823,
    64789, 71000, 64840, 28089, 64568, 65059, 69241, 171478, 114156, 74185, 132648, 132798, 65226,
    152043, 27414, 307, 54004, 26450, 182418, 30528, 69072, 64918, 182507, 70870, 84733, 71962,
    21303, 69356, 127509, 71155, 101016, 141891, 75132, 69500, 66767, 102561, 136734, 66146,
    48323, 106142, 64630, 74899, 75290, 77291, 55114, 165278, 168561, 55919, 69709, 212375, 49824,
    71993, 48544, 69375, 10151, 9607, 101655, 225599, 10950, 49347, 57814, 75196, 50218, 171987,
    69891, 206887, 134006, 4043, 277142, 58126, 65946, 145737, 177169, 270257, 75376, 66918,
    96596, 20996, 71285, 120866, 229262, 70122, 66140, 67077, 58448, 232920, 84137, 67088, 80602,
    35737, 75062, 281970, 267348, 80800, 13288, 235326, 207218, 87798, 99342, 170326, 28974,
    229543, 259083, 267838, 162316, 173238, 235913, 250393, 149842, 239859, 72966, 220738, 201703,
    281726, 254099, 238893, 246048, 227355, 268153, 75690, 196483, 278804, 73183, 249933, 75846,
    279085, 252413, 124552, 237686, 284786, 186416, 259349, 236473, 174336, 105028, 232493, 82879,
    143746]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [210827, 43517, 70611, 47420, 157, 63864, 107634, 193268, 30313, 83740, 43952, 100475, 181437,
    74705, 69545, 64316, 68825, 64016, 64224, 36141, 28317, 30347, 23989, 142347, 24572, 68972,
    47866, 175493, 85601, 76495, 63980, 73738, 69593, 7959, 198978, 187526, 65084, 66331, 111265,
    77390, 168986, 89972, 77705, 169927, 77921, 22567, 51106, 73418]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [7272]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [7272]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [7272]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [33845, 63794, 47216, 47289, 47306, 18478, 88328, 47322, 18440, 47333, 24935, 107691, 181399,
    27273, 47420, 18770, 233212, 181484, 206318, 35471, 18821, 47446, 134772, 31191, 7613, 70686,
    47484, 140020, 47531, 83751, 135056, 127177, 19174, 64283, 47545, 275010, 233586, 47580,
    47680, 47696, 128679, 8936, 126854, 200324, 47674, 106020, 47763, 54651, 47788, 188690, 64674,
    176517, 9005, 29850, 135024, 220246, 8561, 47827, 64868, 47866, 71000, 220046, 1964, 47910,
    41602, 92800, 106196, 131429, 48035, 43989, 64626, 7704, 100990, 19376, 94338, 48294, 43213,
    223105, 19302, 1383, 48380, 131784, 48096, 857, 1371, 8418, 48170, 48351, 1396, 19058, 48064,
    109883, 47980, 48331, 64766, 1094, 48188, 873, 199828, 1105, 48019, 48211, 142152, 133201,
    48147, 189505, 49782, 48421, 206861, 233772, 48485, 238631, 169625, 48544, 56615, 200529,
    48570, 111143, 48639, 3234, 49120, 9650, 69771, 187579, 49141, 49164, 101522, 48697, 89099,
    46942, 48780, 89000, 49290, 36141, 8959, 48266, 43905, 232951, 48869, 48901, 71025, 49824,
    49854, 48992, 65246, 49024, 49075, 145095, 214418, 33692, 1906, 49971, 69412, 50015, 135940,
    49301, 25279, 49439, 49446, 74125, 122509, 49477, 50140, 50179, 174952, 98958, 71229, 80036,
    49550, 118561, 247399, 49567, 50351, 169226, 140357, 195786, 249893, 99189, 58380, 85286,
    75253, 11603, 90321, 98854, 198497, 58452, 122562, 11698, 87745, 67150, 122717, 65371, 80623,
    12808, 50559, 49737, 75069, 71879, 144422, 48410, 49792, 101303, 204647, 48453, 21301, 3092,
    210580, 48934, 176785, 49013, 176813, 49068, 35644, 230999, 212567, 111279, 66414, 49940,
    48659, 231416, 256053, 168631, 228890, 69790, 49244, 49990, 33697, 57778, 249145, 114244,
    50074, 76381, 50099, 44427, 50709, 187697, 50739, 50250, 12257, 225999, 156853, 34373, 58359,
    72732, 96596, 223535, 136848, 141973, 172164, 120866, 140374, 154847, 70123, 169920, 121582,
    41563, 155402, 222501, 99200, 58465, 22186, 12721, 41847, 231582, 136718, 24898, 46185, 50527,
    78542, 50889, 22244, 242837, 113342, 89787, 49744, 25662, 50581, 101928, 22257, 101444, 65654,
    49260, 87447, 50042, 50592, 50058, 50624, 129149, 49381, 28014, 77560, 69858, 210669, 37707,
    49519, 198738, 50284, 66906, 96590, 96619, 282457, 98842, 12685, 80216, 107012, 93166, 42688,
    50899, 72804, 50975, 255029, 249860, 110235, 51013, 249175, 207854, 115739, 51104, 51148,
    146759, 51158, 88616, 51258, 86759, 38989, 51296, 51321, 275095, 51328, 239106, 51370, 275108,
    248367, 51381, 158110, 61107, 221147, 71379, 178664, 85350, 156042, 116340, 224505, 158543,
    275176, 246155, 270816, 27042, 275185, 15339, 61279, 277018, 138020, 197888, 272944, 51641,
    158580, 51663, 138065, 238282, 51680, 51750, 241534, 51779, 39549, 51792, 153429, 138122,
    174071, 174110, 215357, 6132, 178790, 275268, 279465, 32247, 267649, 158600, 25979, 51957,
    202324, 285051, 78247, 52019, 52101, 120328, 52133, 226331, 116645, 124487, 234429, 258742,
    250616, 52165, 82274, 164059, 52191, 70379, 283861, 52266, 191921, 52304, 116830, 52380,
    52409, 230881, 158902, 255620, 138563, 133630, 224892, 68194, 245266, 202799, 27073, 16653,
    247285, 221581, 158942, 153676, 251734, 260556, 188089, 186618, 219263, 131234, 289663,
    179233, 293839, 52618, 6929, 239468, 156132, 121704, 272326, 82852, 241835, 52751, 175828,
    275394, 52777, 138951, 52787, 275410, 52819, 52848, 270520, 68365, 263980, 52889]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [257955, 234699, 52944, 195195, 179352, 53037, 250849, 35807, 203041, 91527, 83045, 53075,
    110759, 91569, 29451, 199228, 248764, 117659, 274975, 53162, 91655, 53173, 53187, 186944,
    148532, 159331, 275428, 275473, 267102, 225255, 92086, 139306, 68607, 179953, 244478, 203424,
    190156, 154346, 171373, 187313, 18036, 183586, 18072, 68645, 53532, 53539, 242020, 262052,
    53635, 203538, 53692, 63703, 183168, 18214, 203583, 18248, 53722]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat := [7272]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [7272]
private theorem eq24 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (4, -3, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [7272]
private theorem eq25 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (4, -1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [7272]
private theorem eq26 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (4, -3, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [7274]
private theorem eq27 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [7272]
private theorem eq28 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (2, -1, 1) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 20 24 m28 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,7,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,5,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,7,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,5,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (5,3,3) (4,3,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,3,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,1,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,3,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,1,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (5,3,3) (4,1,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,7,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,5,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,7,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,5,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (5,3,3) (4,3,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,3,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,1,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,3,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (5,3,3) (8,1,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (5,3,3) (4,1,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (5,3,3) (2,1,1) (0,1,1) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done23 : Certified 19 23 dirs19 dirs23 (5,3,3) (4,-1,-1) (0,1,1) R11.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (5,3,3) (4,-3,-3) (0,1,1) R11.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (5,3,3) (4,-1,-3) (0,1,1) R11.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (5,3,3) (4,-3,-1) (0,1,1) R11.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 23 dirs19 dirs23 (5,3,3) (2,-1,-1) (0,1,1) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done27 : Certified 19 23 dirs19 dirs23 (5,3,3) (2,1,-1) (0,1,1) R11.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 23 dirs19 dirs23 (5,3,3) (2,-1,1) (0,1,1) R11.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done0 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,0,0) (0,1,1) R11.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done27 done28

theorem complete : Certified 19 23 dirs19 dirs23 (5,3,3) (1,0,0) (0,1,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo5.R11.PosX

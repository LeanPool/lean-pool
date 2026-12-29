/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R10Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R10.PosY
/-- Packed bitset 0 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask0 : Nat := sunMask% [
  "13fdf1955ff1911df5bfbffb111df1555ff5b3ffff11bff59f1df1151ff33fbdf9151df555fdffdfddfd55",
  "1df1999dfff1ffff3f3ff333fff3g126/1f1ffd9f5df99f1bfd3fbffb3f19fb1f1bf9ff19ff1f9bffff99f",
  "91f1ff93f19f91f1df95ffdfd5ffdfd5ff9f99f99g10/5ffd7f3bfbffffffd939ffdd7dfff93ffffbbfff5",
  "b39ff59bbffd939ffffffffd9b9fffb7fff7939ffffffffddfdff5d7dffd939ffd9b9ffd9ffff5f39ff7b3",
  "bg128/55fdfbdff9f3f5f9f777fff355f9f355fbf3d5f9ff55fbf3f7fbf375fff375f9fb55f9f355fdff57",
  "fdf7ddf9fbddffffd5f9ff5ff9fbfffbfbffffff755dfdffffff911df5ffffff11f9f5511ff5911dff11bf",
  "f59119f5333ff7733bff1519f555fdf7755df5ffffff9999ffbffbf71f9df5333bf7fffffff11bf1ffffff",
  "b3fbf7ffffff555df5911bf1b37bfff59bf1ffffff111ff1f99df9f5f9f155fff7557df5f11ff19fd9fff1",
  "f9f11f19f133bbf3ffffff1b59f3f7f9ffffffff33fff3135ff3ffffffb3fbff57dff7d759f3175ff3777f",
  "ff1759f357fdff575df753d9f39bd9ff93f9f31f59f3g12/9919ff955ff39119f7bbbffb911ff3913fff95",
  "19ffffffffd55df7ffffffb119ffd55df7d5fdf7g12/b999ff91fdf39f19f3b33bf3ffffff1119f1ffffff",
  "f55ff5bfbff79999f9f99bf9b119ff999bf9df5df5111ff1311ff91519ff77fff775fdf5d999f9ffffff91",
  "fbf91f1ff1777ff7g26/bffbbfbbfb9f9bf9bfbbff9f9bf99f9bf99f9ff9ffffffdf9df9fffdfddfddffdf",
  "99f9ff99fffff9f9bffbfbbfbbfbg12/9d5ff5991df53bbff31f1df11f5ff399fdff199ff199fdf11f1ff1",
  "39fdf93d1df17dfdf75d5df5d9ddf9f9bdffb9fdffff5df17f7ff7ffffff333bfb9559f99919fd77ffff11",
  "19fd135bf9f119fff39bfb9199ff131ffb311df91519f9f5fdfd777fff5f19fbddfdff99f9f91f39f9b33b",
  "fbffffff1919f19559f59519f5ffbff31119ffff9bf9ff5dff119bf5911df1555ff53119f9f53ff9d5fdf5",
  "5f5dfd5119f19b9fff91fbf1ffffff3f3bf3ffffff9999ff9fd9f99d99fdbbbffbffffff99bbf9b999ff99",
  "9bf9bbbbfbdddffdfdddfdbd9bf9ddfdfdddddfdd99df9d99fffffffff9f99f9bbbbfbffffff5119f195d9",
  "f195f9f533bfff5319f1911ff19139ff999ffd911df1333fff7119f91d19f155fdf5ffffff5119f999b9ff",
  "91f9f51ff9f13b7bf3fffffffd5df5fdfdf5fd5df5fffff7ffffffff5ff5fd5dfffddff5ff7ff7fd5ff5fd",
  "5ffdfd5df5fdfdf5fd5df5fffdf5fdddfffffdf5ff5df5ff7ff7g12/b5fbf1b33g10/119f1311bf1g12/b1",
  "19f3b11ff13119f9bd99f975fff5755df7f33bf3b99bffb1fbf13f19f3333bf3g12/9559f1911df5ffffff",
  "9119f1911ff1f37fffd19bf1f91df1911ff5bf19f99519f1ffffffd57df5d55df5ffffff91f9f19f19f1g1",
  "2/199df19ffdf1d93df53bbff3191df3999ffd991dff999fff999ff9ff1ff539ddf99d1df15dfdf55d5df5",
  "591ff39d9ffffdfdf13f3ff33b3ff3ffffff1519f1f5f9f19f59f5f3bff31119f11f1bf1911bff3f9ff1f3",
  "fbf3d9fff13119ff9539f155fdff575df5d999f9ffffff91f9f11f19f3373bf3ffffff1119f5d5fdf59919",
  "f533bff7f19df5131bf59159ff119bf59139f5ffffff3119fd1519f7ffffff777ff751f9f599f9ff99f9fd",
  "1f19f5g12/91f9fb95f9f3d1f9f733fffb13f9f31ffbf3ffffff51fff391f9fb55fff731f9fb15f9f355fd",
  "f7fdfdff51f9f399f9ffd5fdf7ffffff3ffbffffffff"]

/-- Packed bitset 1 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask1 : Nat := sunMask% [
  "13fdf1955ff1911df5bfbffb111df1555ff5b3ffff11bff59f1df1151ff33f3df9151df555fdffdfddfd55",
  "1df1999dfff1ffff3f3ff333fff3g126/1f1ffd9f5df99f1bfd3fbffb3f19fb1f1bf9ff19ff1f9bffff19f",
  "91f1ff93f19f91f1df95ffdfd5ffdfd5ff9f99f99g10/5ffd3f3bfbffffff5939ffdd7dfff93fff7bbfff5",
  "b39ff593bffd939ffffffffd9b9fffb7fff7939ffffffff5dfdff5d7dff5939ffd9b9ffd9ffff5f39ff7b3",
  "bg128/55fdf3dff9f3f5f9f777fff355f9f355fbf3d5f9ff55fbf3f7fbf375fff375f9fb55f9f355fdf757",
  "fdf7ddf9fbddffffd5f9ff5ff9f3fffbfbffffff755df5ffffff911df5ffffff11f9f5111ff5911dff11bf",
  "f59119f5333ff7333bff1519f555fdf7755df5ffffff9999ffbffbf71f1df5333bf7fffffff11bf1ffffff",
  "b3fbf7ffffff555df5111bf1b37bfff59bf1ffffff111ff1f99df9f5f9f155fff7557df5f11ff19fd9fff1",
  "f9f11f19f1333bf3ffffff1359f3f7f9ffffffff33fff3135ff3ffffffb37bff57dff79759f3175ff3777f",
  "ff1759f357fdf7575df75359f39bd9ff93f9f31f59f3g12/9119ff955ff39119f7bbbffb911ff3913fff95",
  "19ffffffffd55df7ffffffb119ffd55df7d5fdf7g12/b999ff91fdf39f19f3b33bf3ffffff1119f1ffffff",
  "f55ff53fbff79999f9f99bf9b119ff999bf9df5df5111ff1311ff91519ff77fff775fdf5d999f9ffffff91",
  "fbf11f1ff1777ff7g26/bffbbfbbfb9f9bf9bfbbff9f9bf99f9bf99f9ff9ffffff9f9df9fffdfddfddffdf",
  "99f9ff99fffff9f9bffbfbbfbbfbg12/9d5ff5991df53bbff31f1df11f5ff399fdff199ff199fdf11f1ff1",
  "39fdf93d1df17dfdf75d5df5d9ddf9f9bdffb9fdffff5df17f7ff7ffffff333bfb9559f99119fd77ffff11",
  "19fd135bf9f119fff39bfb9119ff131ffb311df91519f9f5fdfd777fff5f19fbddfdff99f9f91f39f9333b",
  "fbffffff1119f19559f59519f5ffbff31119ffff9bf9ff5dff119bf5911df1555ff53119f9f53ff155fdf5",
  "5f5df55119f19b9fff91fbf1ffffff3f3bf3ffffff9999ff9fd9f99d99fdbbbffbffffff99bbf9b999ff99",
  "9bf9bbbbfbdddffdfdddfdbd9bf9ddfdfdddddfdd99df9999fffffffff9f99f9bbbbfbffffff1119f19559",
  "f195f9f533bfff1319f1111ff19139ff999ffd911df1333fff3119f91519f155fdf5ffffff5119f199b9ff",
  "91f9f51ff9f1337bf3fffffffd5df5fdfdf5fd5df5fffff7ffffffff5ff5fd5dfffddff5ff7ff7fd5ff5fd",
  "5ffdfd5df5fdfdf5fd5df5fffdf5fdddfffffdf5ff5df5ff7ff7g12/b5fbf1b33fffffffff3119f1311bf1",
  "g12/b119f3311ff13119f9bd99f975fff5755df7733bf3b99bffb1fbf13f19f3333bf3g12/9559f1911df5",
  "ffffff9119f1911ff1f37fff919bf1f11df1911ff5bf19f99519f1ffffffd57df5d55df5ffffff91f9f19f",
  "19f1g12/191df19ffdf1993df53bbff3191df3999ffd991dff999fff999ff9ff1ff5395df91d1df15dfdf5",
  "5d5df5591ff39d9ffffdfdf13f3ff33b3ff3ffffff1119f1f5f9f19f59f5f3bff31119f11f1bf1911bff3f",
  "9ff1f3fbf311fff13119ff1539f155fdff575df5d999f9ffffff91f9f11f19f3373bf3ffffff1119f5d5fd",
  "f59119f533bff7f11df5131bf59159ff119bf59139f5ffffff3119fd1519f7ffffff777ff751f9f599f9ff",
  "99f9fd1f19f5g12/11f9f395f9f391f9f733fff313f9f31ffbf3ffffff11fff391f9f355fff731f9fb15f9",
  "f355fdf7fdfdff51f9f399f9ffd5fdf7ffffff3ffbffffffff"]

/-- Packed bitset 2 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask2 : Nat := sunMask% [
  "fffffbbffffbbbffffbffffbg29/bbg34/bbbg15/bg147/bg14/dffbfffff9g14/dffffffff9ffdg14/dff",
  "fff9ffdg20/bg249/7fffffffff7fffdf77ffffffffdf755fff7ddfdg13/7fdfffffdfdg21/dfdg33/7fdf",
  "dfffffff5dff5g13/5fffdf9fdg15/bfffffffbg16/ddg10/dg14/7g36/dfffffd5fffffbg16/99fffff9g",
  "23/1fff9bg11/7fffffbg20/bffffffff3bfff3g29/b37ffff77g45/bg15/dffffffffdffdffffffffdfff",
  "ffddfffffdg10/dg12/dffffdg56/dg16/bfffdfddfdfffffff9fdg28/9g12/dfffd9dfdg14/bffbg60/9f",
  "9fff9fbfffffffffdf9g11/ddffff9dfdg43/bbffffbbff3fffff7ffdff3g17/3ffbffffbfffbff9ff9fff",
  "fffffdfffffdff9fbg15/3g17/bbfffff9fffff7fffff7fdffd1fdff9ffdg11/dfff5fffff3f9ffb9f9ff9",
  "g30/7g143/bffbfbbfffffbffffbffffffbffbfbfddfffffffffbffffbfdfffffdddffffdbfbffffffffdd",
  "fff9fdf9dbdg12/bfbbbg16/bffbff9ff9f73fffff5ffdf7fffff3g12/bffff33ffffffff9fb1ffbg17/9f",
  "bdg11/7ffff7g25/dfffdg19/dg17/dfffffdfffdfffffdg17/dg162/df9g16/9fff9g14/dff9d9bfffff9",
  "bfbg19/dfffdg14/bffbg15/dg10/bdffffffffdffdff999fffd9ddffffffff9f9fffffbfffb9ddff9fdg1",
  "1/dfffffbfff9f9g30/9fffffbf3dfddg14/9f9bf9dfdg14/7d9ffffbbf9ff9ffbg10/ddfffbbbfbg14/bf",
  "f37fbbg11/dfdfffffffddfff77ffffffddfddfffffdfddffffffffdffffdffffff75ddfd7g23/dg11/7g1",
  "37/"]

/-- Packed bitset 3 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask3 : Nat := sunMask% [
  "fffffbbffffbbbffffbffffbg29/bbg34/bbg16/bg147/bg23/9g14/dffffffffbg311/dff7ffffffffdg2",
  "5/7fdfffffdg59/7g11/7g41/bg36/dg156/bffffffff3bg33/bb7ffff77g45/bg15/dffffffffdffdg45/",
  "dg61/dg16/bfffdfddfdfffffffffdg28/9g17/9ffdg17/bg60/bfbfff9fbg11/9g71/bffbfffff7g23/3f",
  "fbg11/9ff9g17/9g42/9g11/7g13/dg23/bffbbfbffbg30/7g143/bffbfbbfffffbffffbg14/dfffffffff",
  "bffffffdfffffdfffffffbfbg13/9fff9g15/bfbbbg16/bffbff9ffff73fffff7ffff7g18/bffffbbg11/3",
  "ffbg19/bg17/7g29/dg37/dfffffdfffffffffdg180/df9g38/bd9bfffffbbg43/bg15/dg10/bfffffffff",
  "dffdg10/ddffffffffbfbfffffffffb9ffffbfdg17/bfffbf9g150/dfdffffffffdffff7fffffffffdffff",
  "ffdfddg21/5g178/"]

/-- Packed bitset 4 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask4 : Nat := sunMask% [
  "fffffbffffffbbffffbg35/bg35/bg16/bg147/bg14/dffffffffdg14/dffffffff9ffdg20/dg23/bg249/",
  "7fffffffff7fffdff7ffffffffdfff5fff7g19/dfffffffdg23/dg33/7g11/7g17/5g23/bfffffffbg185/",
  "bffffffff3bg34/3fffff77g45/bg15/dffffffffdffdffffffffdfffffddg34/dg227/bg32/dfdg53/bg1",
  "1/3g35/9g17/dg17/3g261/bfbbfffffbffffbffffffbffffbg19/dfffffffdfffffbfbg17/dg15/bfbbbg",
  "16/bffbff9ff9f73fffff7g10/3g18/3ffffffff9fbdffbg17/dg14/7ffff7g29/dg37/dg15/dg180/dg42",
  "/bfffffffbg25/dg33/dg23/dffb9fffffffdg26/bg23/bg154/dg13/7g10/dfffffdg24/7fffdg174/"]

/-- Packed bitset 5 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask5 : Nat := sunMask% [
  "fffffbffffffbbffffbffffbg30/bg34/bbg16/bg147/bg23/9g23/9g23/dffdg20/bg263/df77g10/777f",
  "ff7fdfdg15/dfffffdfdg57/7fdfdfffffff7g17/7fffffbg25/bg43/7g36/dffffff7fffffbg16/b9ffff",
  "f9g23/5fffdbg11/7fffffbg29/3bg34/37fffff7g61/dffffffffdffdffffffffdg12/dg23/dg232/bg88",
  "/3fffff7fffff7g29/bfffff9g17/9g17/3g17/bffffff9fffff7fffff7fffff3g23/7g10/bg36/7g263/b",
  "ffbff9ff9f73fffff7ffff7fffff7g18/3ffffffff9fb3ffbg17/dfbdg11/7ffff7g29/dg19/dg17/dffff",
  "fdfffdfffffdg180/dg42/9g67/dg11/dffffffffdffdfffbfffffdfdg21/9fdffbg23/9g168/7g41/5g17",
  "8/"]

/-- Packed bitset 6 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask6 : Nat := sunMask% [
  "fffffbbfffffbbfffffffffbg30/bg34/bbg16/bg147/bg23/9g23/bg17/dffffffffdg284/df7ffffffff",
  "fdfffffffffdfdg15/dfffffdg59/7fdfffffffff7g23/bg17/bfffffffbg17/dg62/dg12/bg16/b9fffff",
  "9g23/9ffffbg11/7fffffbg30/bfff3g30/bffffff7g61/dffffffffdffdg21/dg23/dg61/dg20/dffdfdf",
  "ffffffbfdg49/dg84/bg88/7fffff7g35/bfffff9g17/9g35/bffffff9g11/7g40/bbffffbg30/7g269/df",
  "fff7ffffff7ffff7g36/7g23/dg16/7g25/dfffdg19/dg17/dfffffdfffdg23/dg162/dg42/9g67/dg11/d",
  "ffffffffdffdfffffffffdfdg21/9g28/bg152/dfffffffffdfffff7fffffffffdffffffdffdg21/5g28/d",
  "g149/"]

/-- Packed bitset 7 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask7 : Nat := sunMask% [
  "fffffbffffffbfffffbg23/bg11/bg35/bg16/bg138/bffffbfffbffbffffbbfffffdffbfffffdff9g11/9",
  "fffffbff9fb9g14/dffdffdff9ffbg267/5fffffffff7f7fdf77ffffffffdf755fff7f5fdff5ffff7fffff",
  "ffdg10/5ffdffffffff5g11/dfffffdg24/5fdfdfffffff7fdfdg13/1fffdf1fdfff7g11/bfffff3fbg15/",
  "5fdg165/7g10/3bg17/3fffff7fff7ffffff3g11/7ffff7fffffff7g10/bg14/bf3g15/9ffbffffb9ff9ff",
  "bffffbdfffffdg29/bfffffdffdg20/bffbg11/bfbg156/bffbg14/9ffffdffffffbg11/dffdffffffffdf",
  "fdfffffdfdg11/dg24/bffffffbffff3bfffb9ffdfd1ffffffbfdff3ffff7ffffff1fffff3ffdf93ffff1f",
  "fffff5ffdffdffdfdg17/3g261/bfbbffbffbffffbffffff9dfffdfdffff9dfff9fffffffdfffffffdffff",
  "fbfbffffffddfdfffffdfddg14/bfbg17/7bffbf3fff9f73fffff5ff9f7fffff7fff9ff9g11/3fffff7ff9",
  "fbdff9g14/dffdff9ffbg13/7g13/dfff5fffff7fffffdg29/5fffffffdg15/5fffffffdg27/7g139/7fff",
  "fdg22/df3ffffdffff5fffffffbfffffffbfdfffbffffffffd5fffffffffdffffffdffff7g19/dfdf9ffff",
  "fffbfdfdfffffffffdffbbfffff9fdffbg23/bffdf9fffffffdfdffffffffbg10/9g19/df9fffffbfbdffd",
  "fdfbg22/bffff9ffffffd9fffffbf9ffbff9f9ffffffdffdg14/bffff9fffffbg13/dfffdf7ffffdfffff7",
  "7fffffffffddffffdf7ffff55fffdg12/77fffdg12/77ffffd7fffdffffffdg24/dfdffb7fbf7dbf9f7g24",
  "/55fff7g18/5ffff3fffffffdfdffdffdf79ffbffdffff7g18/"]

/-- Packed bitset 8 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask8 : Nat := sunMask% [
  "fffffbffffffbfffffbg35/bg35/bg16/bg143/bfffbfffffffbffffffdffbfffffdffdg11/dffffffff9f",
  "bdg17/dffdg273/5g13/dff7ffffffffdfff5g10/5g12/dg65/7g11/7g17/5fffffbg17/bfffffbfbg183/",
  "7g10/3bg17/bfffffffff7ffffff3g52/bg15/dffffffffdffdffffffffdfffffdg35/dffdg194/bffbg14",
  "/bffffdffffffbg14/dg17/dfdg11/dg31/bfffffbfffbg13/bg33/9g17/dg17/3g261/bfbbfffffbffffb",
  "ffffffbffffffdffff9ffff9fffffffdfffffffdfffffbfbg17/dg15/bfbg18/bffbfffff9f73fffff5ff9",
  "fffffff7ffffff9g11/3ffffffff9fbdff9g14/dffdffbg16/7g29/dg29/dg23/dg223/bfffffffbg25/dg",
  "33/dfbg21/dffbbfffff9fdffbg23/bffdf9g18/bg30/df9fffffbfbdffdg38/dffffffff9ffbffdg37/bg",
  "19/7g10/77g10/dg11/5g17/77fffdg18/dg36/dfdffffffffdbf9f7g24/5ffff7g36/dffdf7ffffffdfff",
  "f7g18/"]

/-- Packed bitset 9 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask9 : Nat := sunMask% [
  "fffffbffffffbg29/bg47/bg16/bg143/bg11/bffffffdg11/dg11/dffffffffbfbg18/dffffffffbg267/",
  "7g11/7ffff7g11/55fffffdg17/dg40/dg24/7g11/7g17/dfffffbg17/bfffffffbg15/7g167/7g10/3g18",
  "/bfffffffff7ffffff3g24/7g27/3g15/bffbg23/dg29/bg206/bg19/dg41/dg60/5g23/5fffff7ffffdff",
  "fff5g12/dffffdg17/7g264/bfffffbg11/bdfffffdffff9g82/7fffff3fffbf73fffff7ffbfffffff7fff",
  "fff9g11/3ffffffffbfbdffbg14/dfffffbffbg27/dfff5fffff7fffffdg29/5g23/5g35/7g169/bg17/bf",
  "ffffffbfdfffbg19/dg31/dfffbg24/bbfffffdffffbg23/bffff9g18/bg10/9g19/dfbfffffffbdffffdg",
  "29/dffffffdg46/dfffffbg24/dg17/dffffdffffff5g17/7g18/7ffffd7g10/dg24/dffffb7fff7dbfbf7",
  "g24/5ffff7g41/7g30/"]

/-- Packed bitset 10 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask10 : Nat := sunMask% [
  "fffffbffffffbg29/bg11/bg35/bg16/bg138/bg11/bffffbbfffffdffbffffffff9g11/bfffffbffbfbg1",
  "8/dfffff9ffbg267/5g16/7g11/55fffffdffff5g12/dg10/5g11/dg11/dg30/7g29/3fffff1g17/bfffff",
  "ffbg15/dg178/3g28/7ffffff3g50/bf3g15/bffbg16/bffffffdg29/bg44/bg158/bg17/bffffdffffffb",
  "g34/dg11/dg41/bbfffff1ffffffbffff3ffff7ffffff3fffffbffff9fffff1ffffff5fffffdffffdg17/b",
  "g377/7bffbfffffbf73fffff7ffbfffffff7ffffff9g11/3ffffffffbfbdffbg14/dfffff9ffbg73/5ffff",
  "fffdg15/5fffffffdg27/7g169/3ffffdffff5fffffffbfffffffbfdfffbffffffffddfffffffffdffffff",
  "dg24/dfffbg11/dg13/bfffffdffffbg23/bffff9fffffffdg10/bg10/9g19/dfbfffffbffdffffdg37/9f",
  "ffffffbfffffbf9ffffffdg22/dfffffbg24/dg17/dffffff7ffff5g22/dg12/7fffffd7fffdffffffdg24",
  "/dffffbffbffdffbg26/5g36/dffffdfffff9ffbg26/"]

/-- Packed bitset 11 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask11 : Nat := sunMask% [
  "fffffbffffffbfffffbg23/bg11/bg35/bg16/bg147/bfffffffbffffffdffbfffffdffdg20/9fbdg17/df",
  "fdffdg282/7fdf77g10/755fff7fdfdff5ffff7fffffffdg65/7fdfffffffff7g17/5fffff9fdfff7g11/b",
  "fffffbfbg194/3bg23/7fff7ffffff3g11/7ffff7g35/bg15/dffbg11/bfffffdfffffdg29/bfffffdffdg",
  "212/bg11/bg78/bfffffbfffbg41/bfffff1g17/dg17/3g378/bffbfffff9f73fffff5ffdf7fffff7fff9f",
  "f9g11/3ffffffff9fbdff9g14/dffdffdg76/dfffffffdg15/dg180/dg22/dg11/dfffffffbg33/dffffff",
  "dg28/9g11/dg13/bfffffdffffbg23/bffff9g18/bg32/9fffffbffdffdfdfbg35/9fffffbf9fffff9g37/",
  "bg17/dg12/77g10/dg11/55g16/77fffdg18/dffffdffffffdg26/dffbffbffdbf9g26/55g22/7g17/dffd",
  "g32/"]

/-- Packed bitset 12 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask12 : Nat := sunMask% [
  "bbfffb9fffff9bfffffffffbbbfffbdg11/9g11/bffffbffffff9dg22/99fffff9ffffbffffbbg131/9fff",
  "ff9ffffffffbffbffffbbff9fbdffffffff9ffbffbg13/bfff9fb9g11/dffdffdffdff9ff9g17/bg251/df",
  "bdffbfffdf9f777fff3f5fbf355fbf7fdf9ff55fbf3ffffff7dfff3ffffffd5fdffffffff5ffdf7ffffffd",
  "dg10/dffbfbfffbfffffffff7fdfdfffffff9g17/3fffdf1fdfff3fff7fffffffbfffffbfbfff5f9f5ffff",
  "fffffdf5fffffff9f9fffffbf7fffff5g36/55fdff9ffbf5f3fbfff5fff5ffffffb9fffbfbfdf9f7fbf7ff",
  "ffffdffdf5fffffd9ff9ffffffff5ffff53ffbffffffff3bfbf3g12/3bffff13fff3g13/7fff7ffffff3ff",
  "ffff7ffff97f9f3ffffffdffdf75ffdf3ffffff93f9f31ffbf7g12/9ffdff9g11/bfffffbffffbdg32/dff",
  "dffdg23/dff9ffdfbffffffbg154/bbg14/bffbffbfbffffffbg16/bg27/bfbbffbfbfffbg14/9fffff99f",
  "ff53bfff33ffffb1ffffff9fffff9fff5ffffff3ffff1fbfffbbdfff1ffffff5ffff7dffff9f9g15/97g13",
  "1/7ffff7g11/7fffff7f7g28/7ffff7f7g16/7fffff7ffff7g11/7ffffff7g131/53ffffbffbff9ff9f533",
  "ffff5ff9f195fff5f3f9ff9dfffdffffff3bfffff3f9f99dfbf1g12/5ffdf999f9ffffffff5ffffdbg14/d",
  "fdg29/dg19/dfffdfffffdfdfdfdg11/dfffdfffdfdfffffdfdg150/9bfff5ffffffb1fbf5fffff5f7ffff",
  "f7fbf7ffffffb9fff5ffffffb7fbffffffffdffff5dffff5ffffff91fbf79ffbg14/1bfff9dfffffdbfffd",
  "3bfffb1bffffdbfffdffffff9g18/bffff9ffff9g12/5fffff9g11/3ffffbg12/57f9f1ffffffdffdf5f3f",
  "ff3g15/bg15/9fffff3f9ffd7f9f1ffffff5ffdf5dffdfdffffffd9f9f1dffbfbg12/13fff5ffffffddfff",
  "533fff7f9ffff9bfbfff1fbff11g17/3fbfd95fbf7ffffff7ffff75ffff59dfbff99fbff1ffbf5g12/d3fd",
  "ffdffbffd9f9ffffffff53g16/51g22/dff9g11/dff5ffdffd9f9ffd5fdg20/"]

/-- Packed bitset 13 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask13 : Nat := sunMask% [
  "fffffbffffffbbfffffffffbg18/bg11/bg35/bg11/bffffbg147/bfffffffbg15/dffbg20/9fb9g14/dff",
  "dffdff9ffbg272/dg10/77ffff7f5fffff7fff7fdfdff5ffff7fffffffdg13/dffffffff5g23/dg18/7fdg",
  "27/7fffffbfffff7g17/bfbg17/dg62/55fffffffff7fbfffffffff7ffffffb9fffffbfff9g12/dg10/dbg",
  "11/5ffff5g30/3bffff5ffff7g13/7fff7ffffff3ffffff7g16/dffdg14/bffff31ffbg17/dff9g11/bg47",
  "/dffdg212/bg11/bg84/bfff3g23/7g13/bfffbfffff1g17/9g17/9g378/bffbffbffbf73fffff5ffff7ff",
  "fff7fffbff9g11/3ffffffffbfbdffbf7g12/5ffffbdffbffffffff5g22/dg49/dg196/bbfff7g17/7ffff",
  "fff7fff7ffffffb9g10/bffbffffffffdg17/bffff79g22/9dg17/dffffffbg10/9g18/bffff9ffff9g12/",
  "dfffff9g167/77fffffdg16/55g17/7ffffdg11/7fffff5ffffddg38/bfffbfbg26/77g40/7g35/"]

/-- Packed bitset 14 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask14 : Nat := sunMask% [
  "g12/bg11/bffffbg24/bg35/bg16/bg138/bg11/bffffbbg14/dg23/dfbg15/dffdffdff9ffbg281/dff7f",
  "fffff5ffff77fffffdfdff7g12/dg10/dffdffffffffdffdffffffffdg60/3fffff1fdfff3g11/bfffffff",
  "bg17/dg62/55fdfffffff7f3fbfff5g11/9fffffffdfbg12/dg11/bffbg13/7g12/bffbf7g12/3fffffdg1",
  "8/7fff7ffffff3g23/dffdg23/bf7g15/dffbg11/bfffffbg71/dffffbg192/bg71/bg11/3ffff33ffffb3",
  "ffffffbfffffffff7g17/bg12/5g28/9g372/dfffffbffbfffff9f73fffff5ff9f3bffff7fff9ff9g11/3f",
  "fffffff9fbdffbg14/dfffff9ffbg29/dfdg49/dg13/dfdg15/dg176/b1fbf7fffffff7fffffffbf7g18/b",
  "ffbffffffffdg17/9g28/bg11/dg13/bg10/bg23/bffff9g18/bg29/dffdffffffffdffdf5g37/9fffffff",
  "9fffffff1ffffff5ffdffdffdfdg11/9fffbg14/dg11/dg12/dg11/7ffff55g21/dg12/7fffffdffff5fff",
  "fffdg23/dffdfffffbffdff9g26/55g22/dffdg11/dffdffdffdffbg26/"]

/-- Packed bitset 15 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask15 : Nat := sunMask% [
  "g12/bg41/bffffbffffff9dg22/9bfffffbffffbffffbg150/bg20/bg19/bfffdfbg12/dfffffdffdff9ff",
  "9g269/dg14/7g18/dfffff5g10/7dg10/dffdffffffffdffdg75/bfffff3g19/bfff7fbg23/bfffffbg57/",
  "bfbfff5fff7fffffff9fffbfffdfbg15/df7ffffff9ff9g13/7g12/bffbg14/3g24/7fff7ffffff3g23/df",
  "fdf77ffff3ffffffb3fbf3bffbf7g12/bffdg59/dg37/bg192/bg82/73g18/bfffffbfff7g11/7fffffbg1",
  "2/5ffff7dffff9g17/bg372/dg11/bffff73g18/bffffdffffdffffff3bfffffffff99dfff9g12/5ffff99",
  "bg31/dfdg59/dfdfdfdg11/dfffdg164/bg32/bf7g18/b7fbffffffffdffff5g36/9ffffbg12/3g23/dg23",
  "/9ffff9g12/5fffff9g11/bg17/dffdg13/7g37/9fffffff9fff7fff1ffffff5ffdf5dffdfdfffffffffbf",
  "ffffbg14/9g16/7g19/9fbff5dg22/95fff7ffffff7fffffdg14/bg23/dg11/bg27/1g25/dg11/dfffffdf",
  "ffbfbg26/"]

/-- Packed bitset 16 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask16 : Nat := sunMask% [
  "g12/bbg40/bg35/bbg148/9g14/bg23/bg23/9ffdg17/dffdff9g286/77g18/dffff7dg10/7dfff7ffffff",
  "dffdffffffff7g28/bg15/dfffffffffbg17/7fffffbfffff3g19/bg93/bfffff7fff7fffffff9ffffffff",
  "f9g24/bg11/7ffff7g12/bffbfbg12/3g24/7fff7ffffff3g34/bg12/3ffbg14/bffdg14/bg44/dffdffdg",
  "224/bg47/bffbg61/5g11/7fffffbfffff5g17/9g17/bg384/bffff73g23/dffffdffffff3g10/99ffff5g",
  "12/7ffffb9g11/7g20/dfdg59/dfffdg17/dfffdg160/bbfff7g25/7fbf7ffffffb9fff5ffffffbffbg32/",
  "bg17/9ffffbg12/bbg11/bg10/dg23/9ffff9g12/dfffff9g11/bg20/dfdg13/bg35/9fffffff9fffff9f7",
  "g33/bg14/dg16/777g22/5dg22/dg11/7fffff5fffffddg148/"]

/-- Packed bitset 17 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask17 : Nat := sunMask% [
  "b7fff3bfffffb3fff7fffffbfffffff7g10/bffff7ffffffb7fff3fffffbfffff7g13/7fff3bbg10/bffff",
  "bbffff3g126/9fffffff7ffffffbffffbffbff5g11/d9ffbfbbg10/1ffbff19ffbf1fffdg11/dffdfb9f9g",
  "17/3bfbfffffffffbffdffdfffbfffffbg10/7ffffffbfbg21/9f9ffffffffdfffff7fffffd9fdfffbg13/",
  "9fffffbg134/dff9fffffbf7fffff3fdffff77fbf7ddf9ff55fbf3ffffff7dfff3f5f9fb7fffffdfffff7g",
  "23/5ff9fbfffbfbfffffff7fdfdfffffff33ff7g13/77ffffbfffff7fffdg14/3bffff3ff7g19/b9g11/9d",
  "f5ff3bf7g30/ddffffbbfff7bbfffffffff5ffffffb9fff9f9fffbffffff5fffff7ffffffdfff5bg11/5ff",
  "ff5bffffbffffffbffbf3g13/bfff377g16/77fff7g13/77fffffffff7g12/bddfbg12/3f59g14/bffdff9",
  "fffffb3fff7fbfffff7fffff7ffff9g24/1fdg27/9g16/bffffbffffff9ffdf9g14/bfffdfddffffffffbb",
  "fdffdb9ff9g18/bf9g15/df9ffdg12/9fbff9g32/bg21/bfbfffffffffbfbg11/bg17/bg15/bffbg28/bff",
  "fffbff7ff7fffff7ff7ffffffff9ff5ffffffff1ff3fffffbff1ff9g14/dff9g14/5ff1ff7fffffffffbff",
  "ffbff5fffbbbfffffffff7f7g16/bfffbffffff3bbffbff1ff97f3ffbfffffd7fffff5f1ffbfdg10/1f3ff",
  "9ff7g255/dfdffffffff7ffffff5fffffff7ff7ffffffdg11/7f7fffff5fff7f5ff75g11/7f5fffdg11/5f",
  "fff7fffff7g15/dg27/dfdg15/dfffdfdfffdg21/dfdfdg13/dg147/33ff7g12/b33ff7fffffff1fbf5fff",
  "fffb11ffdffffffbf1bfdg30/9f3ff5g12/9ffdf9dffdffffbffffbfffbdffdfffbbfffffddff9f9g11/9f",
  "fdfbddfbbfdff9dffffdffffffdbffff9f9fffffffffbfbffbg132/dffdg10/7ff7f7fffffdddfff7ffffd",
  "fddff5ddg16/75dff7g11/7fffff5dfff7ddg148/"]

/-- Packed bitset 18 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask18 : Nat := sunMask% [
  "f7fff3bfffffbbfffffffffbg30/bg16/7g18/bg188/dg26/bg23/9g32/bg33/bfbg21/9fbg21/9g19/bg1",
  "51/7fffffffdg11/dfdg15/dfffff5g16/7g23/dg18/7fdfffffffff3g23/bg25/bg80/ddg10/bbg16/b9f",
  "ffdf9fffbg19/dffffbg11/7fffffbg35/77g35/7g61/dg21/7g10/dg24/5g29/dg31/dfdg18/dffdfffff",
  "fffbbfdg26/bg22/dg12/dffffdg66/bg50/bg37/7g35/7fffffbfffff9g17/9g35/bffffffbg11/7g40/b",
  "fffffbffffff7g23/dg274/7ffffff7g41/7g23/dg11/dffff7g49/dg23/dfffdg23/dg163/bg40/b1g51/",
  "7g15/dg20/dffdg11/dg21/bffffbg18/bffffbg152/dg15/7fffffdfdffffffffdffdg21/7g28/ddg148/"]

/-- Packed bitset 19 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask19 : Nat := sunMask% [
  "fffffbbfffffbbfffffffffbg30/bg34/bbbg15/bg147/bg23/9g23/bg26/dg20/bg254/dg10/7fffff7fd",
  "fffff7fff7fdfdg15/dfffff7g16/7g23/dg18/7fdfdg25/7fffffbg25/bg43/5g36/ddfffffbfffffbg16",
  "/b9fffdf9fffbg19/dfffdbg11/5ffffdbg30/bffff77g35/7g61/dffdg287/bg50/bg37/7g11/7g23/7ff",
  "fffbfffff9g17/9g17/1g36/7g53/7g23/5ffffdg269/7ffffff5g10/7g30/7g23/dg11/5g54/dg17/dfff",
  "dfdfffdg23/dg163/bg21/7g18/b1g46/dg20/dffdffdg14/dffdfffbfffffffdg21/bffffbg18/bffff9g",
  "168/7fffffdg35/7g16/7ffffffdffffdg149/"]

/-- Packed bitset 20 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask20 : Nat := sunMask% [
  "g12/bg18/7g22/bg16/7g17/7bg17/bg131/9g62/dffbfffffdg11/dffdff9g284/bf7fffffffdfffffffb",
  "fffdfbff5ffff7g13/7fbfb7fffffdfffff7g23/dffbfbfffbg11/dfdg25/7g15/dg15/bfffffff7g35/dg",
  "36/ddg21/5ffffffbffffdfdfffbffffff7g16/5bg11/7ffff5bg11/bffbfbg18/77g16/7ffff7g24/7g16",
  "/bg12/3ffbg14/bffdg59/dg230/bg47/bffbg61/5g17/bfffffdg17/9g17/9g36/7g53/7fffff5g17/dff",
  "ffdg269/7ffffff5g17/dg23/7ffff75g11/7fffffdg11/7g54/dg23/dfffdg21/dfdfdg165/7g27/bf7ff",
  "ffffbffffdffffffbffbg32/9g41/dffdg14/dg20/dffbffff9dffffdffffffdfffff9g11/bg137/dg16/7",
  "f7fffffdg16/dg18/7ffff7g11/7fffff5ffff7ddg148/"]

/-- Packed bitset 21 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask21 : Nat := sunMask% [
  "g12/bffff7g24/bg11/bffff7g11/7g17/7bg22/7g146/bfffffdg11/dfffbfbg17/bfffffffffdg11/dff",
  "fff9f9g17/bg12/bg35/bg23/bffffffffdg11/dg20/9fffffbg143/bf7fffffffdg11/dfbff5ffff7g11/",
  "7f5fbff7g11/7g23/5ff9fffffbg22/3g47/3bg28/dg11/ddffff3g33/ddg10/bg10/5ffffffbffffdfdg1",
  "0/7g16/5bg11/7ffff5bg14/bg20/77g16/7ffff7g24/7g32/9g31/7g107/dg14/bfffdfddffffffffbfff",
  "ffdf9ffdg36/df9ffdg12/dffffdg32/bg21/bfbfffffffffbg31/bg18/bg40/7g17/dff7g11/7g26/dg17",
  "/5fffff7g33/7f7g35/7ffdg18/df5ffffdg10/dffffdff7g266/7ffffff7g47/5g13/5fffdg22/7g43/dg",
  "23/dfffdg23/dg15/dg148/3ff7g27/bf5ffffffbg11/bffbg34/3ff7g26/bfffffffffdffdg10/dfff9fd",
  "g21/bg17/dfffffbfbg11/bg149/7ffff7fffffdddg10/dg22/7g28/ddg148/"]

/-- Packed bitset 22 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask22 : Nat := sunMask% [
  "9ffdbb8fffaa8ffd8eeffc8a9ffe8a9ffc8fffffff8ffd8affffffaffeaacfffce8ffdfbffffff8ffc9bcf",
  "fefeg15/ccag133/9f9bb8cffaa8fffceaffbaaa8f98a88fd8efff9ba9bf9bbffffff88ff8a8ff9caf8f9f",
  "fffffff98f9bfcdfdeeffffffdff99bf8f99ag12/66f7ef62f3af6ff2effffffff2faef6af2aff3f2af62f",
  "2afffffff6ef6efeffaag13/73f7bf76f6efffffff62faaff2f6ag14/6fef6f2f2f2fff2f6fffffff2faf2",
  "f2f2f6f3f2f2fff2f2fffffffaf2f2fff2f2fafffbfffffff2f2f3fff7f6fffffffff3f3f2f2f6g12/04f1",
  "af2ff3affff19f2ffbaf00f18f00ff8ff1f1bf02f18fffffff08fb8fffffff08f5ffffffff88f99g13/02f",
  "18ff8f9g14/44f4ef00f2af0fff8f2ff0af20f0ff10f18ff1f4af22f2afffffff0af28f8ff08f0ff1fffff",
  "fff00f09ff4g10/0ff09ff4f4cg13/a8faaaa8faaaafff8fafff8aa8f89aaff88ff9faabeef88afffffff9",
  "fb9baffc8ba8f9fbffffffa8f8fbg12/a8f89afcf8aeg12/33fbb7ffffff3ffbb73ffbb3bbfffb33ffb7f3",
  "fbff33fbb3ffffff3ffbb7g18/33fbb377fff7ffffff77fff7fbfbb3g15/9a89ffaa8ffffffbff8989ff9c",
  "8dffcccfffaaa9ff888ffffff9ffada9ff99g31/dff888fff888g13/1ffbff3ffffffff97ffff97f1ff97f",
  "1ff97f3ffb3f3ff9bg11/7ffff93f9fff3fffffff5ffd7f5ffd7fffffff9ffdbf1ff93g12/01f0a288faag",
  "13/22f2a2fffffff3f2a202f080ffffff18f3a2ffffff0ff5ffffffff02f4b155f5f5fffffff0f281f4fcc",
  "4g13/6f8a102f2a10ff885fff08122f0810ff08dfbf8a923f2a7ffffff8af2838ff889faf1f1ffffff02f1",
  "9146f5c5ffffff02f08ff2f081g132/99fbbf93f3b31ff1973ff1b35ff5d731ff97ffffff9bfbdbffffff5",
  "df7d79ff19319f1fbffffff11f593fffddfffffff11f1b3g18/11ffff55ffff1fff9f3fff9f31ffdf31ff9",
  "ff5ffbf13ff9fffffff1dff9f9fff9f3bg10/19ffdffdffdffffffff1ff9ff1ff9g13/53f1b180f3a1ffff",
  "ff2ff08f40f08104f185f1f0a18aff89ffffff08f2838ff0b148f1f1g12/44f6c5ffffff0ff0f5fff4d5g1",
  "3/8ffa0fcf2a0fff08cfff080f9f080fff084g10/80fffffff8fa9fffff84f9f1f1fffffff8f2f3fcfccff",
  "ffffffef6fff8ff80g12/a8f9a8fafab8bfffbfaff88fadff98acf88ffff8e8aafaaaffffffa8fa8faff88",
  "8a8f9f9ffffffa8f89feefeeeg13/afafag12/4df5e401f3a4ffffffaff98c01f984fffffff1ffa40ff195",
  "ffffff2bf3a6fff1843bf3ffffffff11f195edfdccffffff11f184g18/68ffe06fffe02fff84ffffff64ff",
  "e432ffa6f1ffa226ff80g16/8fa8fff9ffffffa8ff9964ffc5ffffff20ff80f1ff90g12/40f1affff3a84f",
  "f5c46ff18140f180cff9fcfff1a042f1f0ffffffc8f39fcff188f8f9f1ffffff46f5f54cf5c4ffffff60f1",
  "c8fff180g12/00f4b044f6f40ff1f6ffffff10f19f00f094f1f1f046f5d4g12/8ff8d098fff1ffffff02f0",
  "9144f4d4ffffff40f0f0fff09g13/88f8a811f3b14ff084g19/df8a802f080ffffffaafaaa9ff5ff58f1f1",
  "ffffff88f89964f4c4g13/0f081g12/"]

/-- Packed bitset 23 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask23 : Nat := sunMask% [
  "9ffdbb8fffaa8ffd8eaffc8a9ffe8a9ffc8fffffff8ffd8affffffaffeaacfffce8ffdfbffffff8ffc9bcf",
  "fefeg15/ccag133/9f9bb88fbaa8fffceaffbaaa8f98a88f98efff9ba9bf9bbffffff88ff8a8ff9caf8f9f",
  "fffffff98f9bfcdfdeeffffff9ff99bf8f99ag12/66f7ef62f3af6ff2effffffff2f2ef62f2aff3f2af62f",
  "2afffffff6ef6efeffaag13/73f7bf76f6efffffff62f2aff2f6ag14/6f6f6f2f2f2fff2f6fffffff2f2f2",
  "f2f2f6f3f2f2fff2f2fffffffaf2f2fff2f2fafffbfffffff2f2f3fff7f6fffffffff3f3f2f2f6g12/00f1",
  "af2ff3affff19f2ff3af00f18f00ff8ff1f1bf02f18fffffff08f38fffffff08f1ffffffff88f99g13/02f",
  "18ff8f9g14/44f4ef00f2af0fff8f2ff0af20f0ff10f18ff1f0af22f2afffffff0af28f8ff08f0ff1fffff",
  "fff00f09ff4g10/0ff09ff4f4cg13/a8faaaa8faaaafff8fafff8aa8f89aaff88ff9faabaaf88afffffff9",
  "fb9baff88ba8f9fbffffffa8f8fbg12/a8f89af8f8aeg12/33fbb7ffffff3ffbb73ffbb3bbfffb33ffb7f3",
  "fbff33fbb3ffffff3ffbb7g18/33fbb377fff7ffffff77fff7f3fbb3g15/9a89ffaa8ffffffbff8989ff9c",
  "8dffcccfffaaa9ff888ffffff9ffada9ff99g31/9ff888fff888g13/1ffb7f3ffffffff97ffff97f1ff97f",
  "1ff97f3ffb3f3ff93g11/7ffff93f9fff3fffffff5ffd7f5ffd7fffffff9ffdbf1ff93g12/01f0a288faag",
  "13/22f2a2fffffff3f2a202f080ffffff18f3a2ffffff0ff1ffffffff02f4b155f5f5fffffff0f281f4f4c",
  "4g13/2f0a102f2a10ff085fff08122f0810ff085fbf8a923f2a7ffffff0af2838ff889faf1f1ffffff02f1",
  "9146f5c5ffffff02f08ff2f081g132/99fbbf13f3b31ff1973ff1b35ff5d731ff97ffffff9bfbdbffffff5",
  "df7d79ff19319f1f3ffffff11f593fffddfffffff11f1b3g18/11ffff55ffff1fff9f3fff9f31ffdf31ff9",
  "ff1ffbf13ff9fffffff19ff9f9fff9f3bg10/11ffdff5ffdffffffff1ff9ff1ff9g13/13f1b100f3a1ffff",
  "ff2ff08f00f08100f185f1f0a18aff89ffffff08f2838ff0b108f1f1g12/44f6c5ffffff0ff0f5fff4d5g1",
  "3/8ffa0f8f2a0fff084fff080f9f080fff084g10/80fffffff8fa9fffff84f9f1f1fffffff8f2f3fcf4cff",
  "ffffffef6fff8ff80g12/a8f9a8fafab8bfffbfaff88fa9ff98a8f88ffff8e8aafaaaffffffa8fa8faff88",
  "8a8f9f9ffffffa8f89feefeeeg13/afafag12/45f5e401f3a4ffffffaff98c01f184fffffff1ffa40ff195",
  "ffffff2bf3a6fff1843bf3f7ffffff11f195edfdccffffff11f184g18/20ffe02fffe02fff84ffffff64ff",
  "e432ffa6f1ffa222ff80g16/8fa8fff9ffffffa8ff9964ffc5ffffff20ff80f1ff90g12/40f1affff3a04f",
  "f5c46ff18140f180cff9fcfff1a042f1f0ffffff48f39fcff180f8f1f1ffffff46f5f544f5c4ffffff60f1",
  "c0fff180g12/00f0b044f6f40ff1f6ffffff10f19f00f094f1f1f046f5d4g12/8ff0d018fff1ffffff02f0",
  "9144f4d4ffffff00f0f0fff09g13/88f8a811f3b10ff084g19/9f8a802f080ffffffaafaaa9ff1ff18f1f1",
  "ffffff88f89964f4c4g13/0f081g12/"]

/-- Packed bitset 24 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask24 : Nat := sunMask% [
  "9fffbbffffff9fffffffffbfffffbfdg11/9fff9bg10/bfffffffdg40/bg136/bbbfffbbffffffbfffbbbf",
  "fbbfdfffffffffbb9fffbbffffff9fff9fbffbdbfffbg14/dg276/7ffff7g11/7ffffff7ffff55fffff5g1",
  "6/ddg10/5dg10/dfffdg13/dfffdffdg28/dg11/bbfbfffdfffff9ffbfbg11/bbfbbffffbbg14/dffdg13/",
  "bfffbg19/bbfbbbffffffbg11/bbffbffffffffbfbbbg13/bfbbffffffbg30/bfffbbg19/bfbb7g12/3fff",
  "bffffffff7fffff3ffffbfffb7ffffff3ffbbg20/7g23/bfbb3g15/bbfbfffbfffffffbg11/dffffffffbb",
  "g19/bffb9g40/bg174/bfffffddfffffffffbg31/dg10/bg25/7ffbf3bg10/dbffbff5ffffffbfbf93ffff",
  "7ffffff9ffbffbffbf9fffbf1ffffff5fffdfdffffdg13/bg136/99fbbfbfffbf9ffbffffffbg19/dfffdf",
  "ffffffddffdfbffb9fbg11/dfffdg13/9fffbg19/9bffff77ffff1fffff3fffbf33ffff75fffffdffff9ff",
  "fdfffffff3dff9fbfff9f7g11/5dffdg17/9ff1g17/bffb3f7ffb3ffffff3fffff73fbbff7fff7f1ffbb9f",
  "ff9bffffff19fbbfbffbfbddfbfbg12/dg36/dfff5fffff7fffffdg17/5g10/d5g10/dffffffffdfff5fff",
  "ffffdg23/dfff7g12/bffffdffffbfbg15/bg25/bfffdfffffffbffff9g10/dg24/bg12/ddfff577fbbg11",
  "/bd7g12/1ffbd5fffb5ffffff7ffffffffbfd7ffbffffffff55fffffffffdffffffdfffbg20/9fffb7ffff",
  "7g12/7g12/dffff3g23/bdfff9fffffffdfffffffff5g11/1f9fff3g12/d5fbbffffbbbg10/b9g17/97fff",
  "f5ffffffd9fb9ffffb9ffdfff1ffffff57ffffdffff5g11/9fffbb3g24/5g12/7ffffdffffdf7fffd5g23/",
  "ddfffdffffff57ffffd7fffdffffffdffffdg18/b9ffbb37fbb77ffbf7g24/7ffff3g31/dffdff7fff7g30",
  "/"]

/-- Packed bitset 25 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask25 : Nat := sunMask% [
  "bffffbffffffbg29/bg64/bg493/7ffff7g23/55fffffdg17/dg10/7g29/dg54/dfffffbg17/bg202/3g18",
  "/bfffffffff7ffffff3g48/bfff3g18/bg23/dg29/bg226/dg41/dg36/7ffff7g11/dffffff5g11/7ffff7",
  "ffffffdg10/dfffff5ffffff7fffffdffffdg276/77ffffbfffffbg11/75fffffdffff9g11/3g11/7g36/3",
  "g34/3g23/9g11/3fffffbfffffdg17/dg36/dfff5fffff7g23/5g11/5g23/5g35/7g169/9ffffdffff5g17",
  "/dg30/dg24/dfffb7ffff7g25/dg33/dg17/7g11/1fbfff7g12/ddfffffffffbg35/dfffffff9g28/dffff",
  "dg11/dfffffbg24/dg17/dffffdffffff5g35/77ffffd7g10/dffffdg18/bdffff37fff7g30/7ffff3g41/",
  "7g30/"]

/-- Packed bitset 26 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask26 : Nat := sunMask% [
  "ffffbbg16/bg23/9g60/bg493/7g28/77g23/dg10/7g108/bg23/dffdg37/bbffbbg49/bg40/bffffbg22/",
  "b7g12/3fffbg24/7ffffff3g48/bffb3g18/bfffbfffffffbg45/dg222/dg78/7ffff7g11/dffffff7g11/",
  "7ffff7ffffffdg10/dfffff5ffffff5fffdg157/9fffffbfffffdg29/dg35/dg17/9g24/bfffff7ffff3ff",
  "fffbfffbfffffff77g10/9fffdfffffff3g11/7g11/ddffdg20/bg23/7g10/3g23/9fff9fffffff1dg10/d",
  "g58/5fffff7g23/7g11/5g59/7g12/bffffdffffbfbg41/bfffdfffffffbffffdg10/dg24/bg12/ddfffd7",
  "7ffbg30/d7ffff5g17/dg30/dg24/bfffbg65/dg29/9fbfffbg12/dfffffffffbbg29/dfffffdfffffffdf",
  "fdfffffdffffffdffffffdg22/bffffbbg24/5g28/d5g35/57fffff7g10/dffffdg18/b9ffbf37ffb77g29",
  "/7ffff7g31/dfffff7g34/"]

/-- Packed bitset 27 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask27 : Nat := sunMask% [
  "g12/dfffffffffbg43/dg40/bg498/7g30/5g17/dg10/5g11/dfffdg20/dg53/dg41/dffdg37/bbffbbg49",
  "/bg40/bffffbg19/bffb7g12/3fffbg19/bffff7ffffff3g48/bffb7g18/bfffbfffffffbg45/dg301/7ff",
  "ff3bg10/dg13/bfff9fffff7g17/dfffffdffffff5fffdg20/bg377/bg16/3g18/1ffff9g11/19g10/dg58",
  "/5fffff7g35/7g10/dg12/5g35/7g17/dffffbfbg41/bfffdfffffffbffffdg10/dg37/ddfff5f7g29/5ff",
  "ffffffb5g17/dg12/d5g16/dg143/d5ffbg17/bbg17/97ffff5fffffff9ffdfffffdffffff5ffffff57fff",
  "ffffff7g11/9ffffbbg24/5g24/7fffd5g23/dffffdffffff57fffff7g10/dffffdg18/b9ffbf3fffb77g2",
  "9/7ffff7g31/dffdg37/"]

/-- Packed bitset 28 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask28 : Nat := sunMask% [
  "g12/bg94/bg138/bg11/bffffbbg16/b9ffffbffffff9fffffbffffbg18/dg281/7g11/7ffffff7ffff77f",
  "ffff5g16/ddg10/5g11/dg17/dffffffdg53/9g17/bfffffffbg15/dg163/bf7g12/3g18/3fffffffff7ff",
  "ffff3g24/7g23/bfbf3g15/bffbg11/bg41/bg44/bg223/dg36/7g16/dbfffff7ffffffbfffb3ffff7ffff",
  "ff9fffffbffff9fffff1ffffff5g24/bg381/7g12/3fffff7ffbfffffff7fffffb9ffffbffffff3fffffbf",
  "fbfbdffbg14/dg40/5g29/7g11/5g23/5fffffffdg23/dfff7g141/bg27/5ffffdffff5g15/bfdfffbffff",
  "ffffd5fffffffffdffffffdg24/dfffb7g17/7g12/dffffbg23/bffff9fffffffdg21/9f9fffbg12/ddfff",
  "ffffbg31/dfffffdffffffd9fffffffbfffffff9g12/dffffdg11/9fffbfbg24/5g12/7g11/7fffd5g35/7",
  "7ffffd7fffdffffffdffffdg18/bdffff3ffbff7ffbg26/7ffff7g31/dfffffffff7g30/"]

/-- Packed bitset 29 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask29 : Nat := sunMask% [
  "dfffbbeg11/efffaeg18/dfff9g11/efefffffcg15/bg24/bg492/e7ffffffffeg44/dffcfffffff5g11/c",
  "fffdg13/effffffdg136/bbffbaffffabffffffafffaag23/efffffffbg10/bbg10/ebg16/affffag19/bf",
  "fb7g12/3fffbg19/b3fff7ffffff3g23/bffffff7g17/bffb7g18/bfffafffffffbfffbcg17/eg22/dg31/",
  "dfffffffffddg137/bg37/bfffdfffffffdg23/3fffff7g15/bf7fffdg17/befffefbg33/eg11/efefffff",
  "fbg10/bbffffefffefffffffbffffffbg257/9fffff7ffff5g29/dbff9fffffff5g11/7bg35/9ffdg14/bf",
  "ffff7g10/2g23/8bg10/09ffffefffffdbg16/eg11/8g27/b4fffff7g34/c4g10/dg47/97g12/affff9fff",
  "fbfbg29/afffafffffffafffcfffffffag11/bfff9fefffeg31/ddfff5f7ffb7g10/bdg17/dffffb5fffff",
  "ffbffffffffdffbg28/dg143/dg17/7ffffbg17/573fff5g16/dffbg10/57fffffffff7g11/bffff9bg24/",
  "4g28/d4fffdeg12/efffff9bg10/13ffbff7fffeffffffcffff8g18/abffbe3fffb7g30/3bfff5ffffffab",
  "ffeg19/a9ffdfffffeg17/ddg12/"]

/-- Packed bitset 30 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask30 : Nat := sunMask% [
  "ffffbbg16/bg23/bg35/bg24/bg493/7g64/7g173/bbffbbg16/bbg31/bg40/bffffbg22/b7g12/3fffbg2",
  "4/7ffffff3g23/bg24/bffbg19/bfffbfffffffbg353/bg54/bg10/bg24/bg257/bg10/7g41/7g11/7bg35",
  "/bg17/bg16/3g23/bg11/3bg11/bg56/b7fffff7g35/7g58/b7g12/bfffffffffbfbg29/bfffbg31/bfffb",
  "g44/7ffbg11/bg23/b7g19/bg195/bg77/bffffbbg24/7g29/7g35/77fffff7g34/bbffbf3fffb7g30/3ff",
  "ff7g30/bg41/"]

/-- Packed bitset 31 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask31 : Nat := sunMask% [
  "g22/aeg22/bg11/eg23/bg24/bg492/eg239/bbffbaffffbbffffffbfffbeg23/eg19/bg28/affffag22/b",
  "g13/3fffbg31/3g48/bffbg23/efffffffbfffbeg301/7g46/bg65/bg17/bffffffbg257/bg44/bfffffff",
  "7g11/7bg35/bg17/bg16/3g23/ag11/2fffffeg23/eg11/eg27/bg101/bg13/eg41/efffeg41/eg289/7ff",
  "ffbg54/7g27/bbg72/effffffbg14/bffffffeffffffeffffag18/abffbe3g35/7g11/afffeg19/bffffff",
  "fffeg31/"]

/-- Packed bitset 32 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask32 : Nat := sunMask% [
  "g22/bg35/eg23/bg24/bg492/eg77/eg161/bbffbaffffbbffffffbfffbg24/eg30/eg17/affffag22/bg1",
  "3/3fffbg19/bbg10/3g30/7g17/bffbg23/ag234/bg37/bg35/3fffff7g15/bf7g21/bffffffbg65/bbg16",
  "/bg264/bfffff7g38/bfffffff7g48/bg17/bg16/3g23/ag11/2g29/eg11/ag27/beg100/bg13/eg41/eff",
  "fefffffffeg29/efffeg289/7ffffbg19/bg23/bg10/7g27/bbg24/6g47/efffffbbg10/33ffbff7g10/eg",
  "23/abffbe3fffbg43/afffeg29/eg31/"]

/-- Packed bitset 33 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask33 : Nat := sunMask% [
  "g22/bg59/bg24/bg732/bbffbbg73/bg16/bffffbg19/bffbg13/3fffbg19/bg11/3g23/bffffff7g17/bf",
  "fbg23/bg354/bffffffbg54/bg10/bbg23/bg377/bg16/3g23/bg11/3g12/bg56/bg101/bg140/7g14/bg2",
  "3/bg20/bg195/bg18/7g35/77g26/bbg24/7g29/7g23/bbg10/33ffbff7g15/bg18/bbffbf3fffbg31/7g3",
  "5/bbg40/"]

/-- Packed bitset 34 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask34 : Nat := sunMask% [
  "ffffffaffffeefffeffffffbg30/afffeaefffffag11/eg28/ag137/bafffeaffffffafffebefffeg18/bg",
  "16/eg19/efffeg32/7ffefffffefffffeg20/7fffff7ffeg11/efffffeg14/7fffff7g11/7ffffffffeg14",
  "/7fffffbfffag17/efffffff3fffbg17/efffffffbg11/7fffffffffeg13/3fffeg12/a7ffef2fffefffff",
  "ff2fffef6fffeffffffff3g20/efffffffeg11/ebg16/abg142/abfffafffffaafffffefffffeg12/bffff",
  "effffag11/beg18/bg16/abfffafffffeg12/b3g16/3ffffbg19/bg10/3g29/77g17/bg26/eeg94/eeg133",
  "/3fffbg31/3fffbg36/73ffff77g15/bf7g21/bffffffbg24/bfffffbg52/bbfffffbg377/3g16/3g18/3f",
  "fffeg11/2fffffeffffffbg16/67g10/2g27/eaffffeaffffeffffffbffffeeg77/bg12/efffeeg18/efff",
  "feg12/efffefffffffefffffffffefeg17/efffeg31/effffee7fffeffffffag47/bbg10/b3ffffeffffef",
  "fffffbbg143/3ffeg18/bffffeeg11/bfbfffag16/effbg11/7fffffffffefffffff7ffffffffeeg12/abg",
  "10/2g24/3fffff7g16/efffffbbg10/33fffff7g10/63g22/abffee3g39/eeffffffafffeeg18/abffff6f",
  "fffeg13/bg16/"]

/-- Packed bitset 35 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask35 : Nat := sunMask% [
  "ffffffefffffeg45/eaeg46/bg492/efffffffffefffffff6fffeg14/7g40/eg17/eg143/bbfffag12/eg2",
  "8/eg11/bg19/bg16/bffffbg19/3g16/3g24/bg10/3g30/7g17/bg26/eg270/bg36/7g22/bg23/bffffffb",
  "g24/bg65/bg377/bg16/3g18/3ffffeg11/2fffffeffffffbg16/e7g10/ag143/eg53/eg29/efffeg31/ef",
  "fffee7g10/ag48/bg16/effffeffffffbg166/bg17/bfbfffbg19/bg11/7g52/2g24/3fffff7g16/efffff",
  "bbg10/33fffff7g10/eg24/bg77/bfffffffffeg30/"]

/-- Packed bitset 36 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask36 : Nat := sunMask% [
  "g11/eg46/eag47/bg262/eg32/7ffeg11/eg426/efffffag35/eg11/bg36/bffffbg36/3ffffbg19/bg10/",
  "3g29/77g17/bg334/73ffff77g15/bf7g28/bg83/bg401/3g35/3g29/77g10/bg28/effffeeg113/eg40/e",
  "g41/eg294/bg19/bg23/bg64/3g30/7g22/bbg10/33fffff7g39/eg41/effffffbfffeeg24/7g35/"]

/-- Packed bitset 37 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask37 : Nat := sunMask% [
  "g11/effffeg41/eaffffffbg40/eg256/efffffefffffeg29/eg11/eg47/eg378/efffffag25/bffffffff",
  "fag11/bg36/bbfffbfffffeg30/3g24/bg10/3g29/77g375/bg30/bg24/bg460/3g18/3g16/3g29/77g10/",
  "3g28/effffeaffffeg12/eg94/eeg23/eg16/eg41/eg38/7g59/bg213/bfbfffbg19/bg29/7g200/eeg29/",
  "eg13/bg16/"]

/-- Packed bitset 38 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask38 : Nat := sunMask% [
  "g11/eg42/bfffeag191/affffffbg228/bfffag17/efffffff7g21/efffffffbg21/eg13/bg22/7g11/7ff",
  "fff7g12/7g207/efffffag35/eg11/bg36/bffffbg36/3g24/bg10/3g29/77g17/bg26/eeg265/bfffbg59",
  "/bg30/bg24/bg460/3g18/3g16/3g29/77g10/bg27/eeffffeag113/eg23/eg34/eg23/eg36/ef7fffefff",
  "fffbg47/bbg10/bg10/eg154/eg36/bfbfffag16/effbg21/efffffff7g188/eg11/eeg29/eg30/"]

/-- Packed bitset 39 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask39 : Nat := sunMask% [
  "ffffffdfffffdffdffffffff9fffdbg24/bffffbffffff9ffdfbffffffdffddbg21/ddbg135/9fb9g11/bf",
  "fffbfff9dbfffffffff9ff9ffbfbg12/bffddbfff9ffffffff9ff9ffdffdg19/bg133/7fff7fffbfffffff",
  "7fffffff3fff3fffffff3fff3fffbf3g11/7fffbfffbfffbfffffff3fbf3fffff7fffffffffbf3f3fbf7g1",
  "8/7ffbfffffbff7fffff55fbdffffffff5f9fff7fbdfffffff5dfbffffffffddfdffffffffdff9dg13/dff",
  "fdffdf9g15/7g10/9fffffbfffffb5fbfffffffff5ffffb7g10/9ffbdfbffbff9ffbfffffffff5fbdg13/b",
  "ffbffffffdg13/bbfbfbffffffbg12/dfddffffffffbfbfbffffdffffffff9fbfbbffddbg13/9f9fbg12/b",
  "9f9dbfdfdg14/33fbf7g12/3g23/b3fbf3ffffff3ffbf7g18/b3fff377fff7g13/bfbf3g15/9ff9g15/ddb",
  "fffdg31/bff9dg31/dff9dffff9d9g173/3g12/3g23/1ffdff5ffdf5g10/d3fffff7g17/11fffff9ffff7f",
  "ffff1fbffd9fffffffbfff93bfff7g10/d7bfffd9g12/5fffd5g19/bffd9g372/53fff1bg11/3fffdf5fff",
  "d1fffffff1fff19fffd9ffffff19ffffbffff9d9fff9g12/57fff5g16/d5g17/5fffffffffdfdffffddg23",
  "/7g10/dfffffddfffdf5g11/7fffdg18/d5g12/bffdf9fffbffbfffffbffffffdffd9g24/b9fbdfbff9ddb",
  "9f9f9ffffffb9f9dg20/bfffbg12/ddfff5dg11/bffffdb1fbfdfffffff5fff7fffbf7g17/dbbfbfffffff",
  "f91fbf5fffffdffffff91g23/9fffb7fffff3ffffdffffff7g12/dffffbg23/b9fff9ffffffb9fff97g11/",
  "b9fff9f9fffbg12/51fdfffffbff5ffdf57fffd171f9d1fffffffff9f177fff5ffffffd9fbdffff9dfffff",
  "f1ffffff57fdf5dffdddfffffff5f9fffff9g14/19fff37fffff1ffbf7fffffff1ffdffffffff1fbf157ff",
  "d5g12/bffbd999fff1ffffff13fff957g10/d9fbf9fffbg15/9f9fdfffbfffff9f5g19/df9fdf3fbd5g21/",
  "df5fffffff9f9ddf7fdd5g30/"]

/-- Packed bitset 40 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask40 : Nat := sunMask% [
  "g24/bffffbg24/bg52/bg138/bg11/bffffbfffbg14/9ffbfbg12/bfffdg19/dg281/7g11/7ffffff7g11/",
  "dfffff7g11/dg10/ddg10/dfffdg20/dg17/7g23/7g11/5fffff7g19/bg15/dffdg74/bfbfbg13/9ffffff",
  "ffdbg13/dg23/dg19/bf7g12/3g24/7fff7ffffff3g30/7g17/bfbf3g15/bffbg53/bffbdg31/dfffdffff",
  "bg212/dfffffdffffdg10/dg25/7fffffbg16/bfffffffbfff9fbfff7g12/bffff9g12/5fffdg20/bg376/",
  "dfffffbg11/3fffff7ffffbfffffff3fffb9g11/3bffffbffffbddfffbg12/dg40/5g41/7g23/5g35/5g21",
  "/bffbg16/bg24/bfffdfbffbddbffbf9g10/dg24/bg36/bbfbfffffffff7fffffffbf7g17/dbffbfffffff",
  "fddfffffffffdffffff9g24/dfffb7g10/dffffff7g12/dffffbg23/bdfff9fffffffdg21/9f9fffbg12/d",
  "5fffffffbff5ffff5fffffbg15/bf9g13/9fffffffbdffffff1ffffff5fffffdffffdg15/bg14/9dfffb7f",
  "ffff5g12/bg11/3fbf957g16/bffff99dfff9ffffff7fffffd7g10/dffff9fffbg15/dfffffffbfffffbg2",
  "7/3g35/dffdff7g34/"]

/-- Packed bitset 41 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask41 : Nat := sunMask% [
  "g12/dg53/dg40/bg137/bbg11/bffffbg23/bg16/dg301/7g11/7fffff77g11/5g28/dg11/dfffdg20/dg2",
  "8/dg24/dg28/dg12/dffdg37/bbfffbffffffbg33/dffffffffbffffffffdg14/9g16/bffffbfdg17/bfff",
  "7g12/3g24/bg10/3g23/bffffff7g17/bfff7g18/bg16/dg40/dg31/dg10/dg210/7g46/17fffffbg10/dg",
  "13/bfff9g36/5fffdg20/bg377/bg16/3g18/1ffffdg11/3bg10/dg58/5g65/5g35/7g12/bffff9ffffffb",
  "g53/bffff9ffffffbfffdg37/ddfff5g31/5g28/bg11/91g16/9g144/5g21/9g17/1fffffdfffffffbffff",
  "ffffdffffff1ffffff57g52/1g12/7g11/1fff957ffdg19/9ffff9ffffff13fffff7g10/dffff9g19/9g41",
  "/bg35/9ffdffffff7g30/"]

/-- Packed bitset 42 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask42 : Nat := sunMask% [
  "g54/bffffbg183/bffbg11/bg41/bffffffffbffffffffbg170/bg27/3fffbfffbfbg15/bfffbg35/bfbg2",
  "0/7g11/7fffff7g12/7fffff7g196/bffbfbg31/bfbfbg13/bfbfbbg20/bg14/bbfbfbg18/bg17/3g24/bf",
  "bffffffff3ffbg26/77g17/bfbg17/bg59/bg35/bfffffbg175/bg59/bg23/bffffffbg24/bfffffbg16/b",
  "g42/bg381/bbg11/3g18/3fffbg12/3bffffbffffffbfffbg12/77g292/bg26/bg20/bbfbffffffffbg200",
  "/bfbg13/bfbg13/bg25/7fbfffffbg137/bfffffbfffffbg65/bg38/"]

/-- Packed bitset 43 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask43 : Nat := sunMask% [
  "g12/dffdffffffff9fffdbg24/bffffbffffffdffdg11/ddg160/bffbg11/bffffffff9fbg30/bffdfbg21",
  "/dg278/7g11/7ffffff5ffdffffffffdfffff7g10/7g11/dffdffffffffdffddg100/bfffffbg12/dg16/b",
  "g45/dfdfffffffffbfbfbg13/bfffbfffddbg13/dfdg38/bg17/3g24/bfbfbffffff3g30/7g17/bfbg17/9",
  "ff9g17/bg35/bff9dg31/dff9dffffbg188/bg71/1fffffdg16/bfffffffbfffffbg16/bfffd9g12/5fffd",
  "g397/dfffffbg11/3g10/9fffffff1fff9dffffdffffff3bfffffffff9d9fff9g12/d7fffdg35/dg59/dff",
  "fdfdg15/dg44/bfffffbffffffdffd9g24/bbfffffff9ddb9f9fdfffffffdfddg43/dg17/b9fbfdg15/bg2",
  "0/bbfbffffffffddfffdg159/dffffffff5ffffdffffff71f9f9fffffffffbf9g13/bfffffffdfffffff9f",
  "fffff5ffdfddffdfdfffffffdf9fffffbg14/9ffffb7fffff1ffbfffffffff9ffdffffffff1fbf9g18/bff",
  "bd999fff9ffffff7fffffd7g10/ddfbf9fffbg17/9fffffbfffff9g21/dfbfff3g35/dfddff7fddg31/"]

/-- Packed bitset 44 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask44 : Nat := sunMask% [
  "g12/0f404801c04g13/41fa48ffffff61415823f2eaffffff9159f9ffffff2fc84a41f0480142481151588",
  "3e84c034ffd59537fff40f8ffffffff40f8fde8g15/d42fcf540f8f540f8f7e2fff540f8f551f9ffffffff",
  "59f9fffffff548f8f541f8fffffff7effafd51fff943ffffffffafcff9a3e3g14/e363ffa141fca149f8e3",
  "e3faa141f8bf51f9ffffffaf49f8a141fff141f8b9d9f9a369fce54ffca941g122/0958c8ffffff0f404a8",
  "9e8cg13/41ff68014848315078f3e26a01404899dff9ffffff4ffc4c0f405801504859415f8be8ce45cffc",
  "ffffff094149ffffff2f424801c06g13/41424af54c4c2168da23e26affffff9351f9ffffff8fc8c8014f4",
  "ff1404899cfd883694c014ff8117g123/ab62fag30/c342d98141d8f14fd8f3e2fa8164d8g15/8d8f144f9",
  "8342d89151d98368dc81fff88951df094849ffffffff4f490fc84g19/09486925585923ebfb014e499159f",
  "9g12/0148494f4c4d99ffd983684d014ff9c9c9cf894148ffffff1f7f59cdccg20/01f44821405fffffff2",
  "1c048b15ff9ffffff7f5d5df54f4801404c1141f8f368cd214ff901414g121/99ffd9ffffffffcfc889ffd",
  "g13/c9efc8g12/bbffff99dfd9g12/8fcfc889dfc88dcfc89fcfd8cfefcc89cff8efefef19ff48ffffff9f",
  "fff991g16/53ff48f1ffcffffffff3ff6a13ff58g12/5fffce7fff4cffffff75ff5c97ff4c15fff851ffff",
  "fdcccfffffff8fc8c8f9cacg13/c9caf889c8c8a9c9d8fbeafaabefea99g10/8fc8cacfcccca9c8c899c9d",
  "88be8cdabeffaabeg123/e9efc8ffffffcfcfc8f9cfcg13/c9cfc8c9cfcae9ffd8fbefefc9cfc8ddfffdff",
  "ffffcfcfcff9cfc8c9cfccd9cfdacbefccc9cff8ebefef0b4149g12/11c05g13/4142c88fc8c821425f2be",
  "27a0541499955f9ffffff0f48680142480140ca114fd8c3684cf16ffa03417f0f4f48ffffff2f40480fe0g",
  "14/4f42f8ffffffafc8d8afeaef0f404c9fd1f9g12/0f68498ff0481f69588f6c4e4f4ffc0f494f0ff048f",
  "fffff4f406f09cg23/4249f95159abef6a19486899d9f9ffffff1f595909404affffff1941588bfa4c0d4f",
  "f84d47cf09f459ffffff2f627a09cf5g19/2f627a2140f8ffffff0540f891f1f9ffffff1f5959014058014",
  "058g12/395ff901415g122/95048ffffff0f504845d44g13/415248a9d8c8215f58abfaea01544891fff9f",
  "fffff0f58f8015048ffffff35515fff786cffffff81514f0960c8ffffff0f61f811f1dg13/4162c80160c8",
  "ffffff23e2ef89f9c8917bf9ffffff2f6aea4564cf1171d91171f8ffffff016ff81371dff94448ffffffff",
  "4058f1e04g14/14248f14049f3627af3e26af140g16/c848f16158f95048f36f7ff36ffcf14ff8f9c9cf"]

/-- Packed bitset 45 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask45 : Nat := sunMask% [
  "g12/0f404801c04g13/41f248ffffff21415823f26affffff9151f9ffffff2f484a41f0480142481151588",
  "3684c034ffd51537fff40f8ffffffff40f8fde8g15/542fcf540f8f540f8f7e2fff540f8f551f9ffffffff",
  "59f9fffffff540f8f541f8fffffff76ffaf551fff943ffffffffafcff9a3e3g14/e363ffa141fca141f8a3",
  "e3faa141f8bf51f9ffffffaf49f8a141fff141f8b9d9f9a369fce54ffca141g122/095048ffffff0f404a8",
  "9e8cg13/41ff68014048315078f3e26a01404899dff9ffffff4ffc4c0f405801504851415f8be8ce454ffc",
  "ffffff094149ffffff2f424801c06g13/41424af5444c21605a23e26affffff9351f9ffffff8fc8c8014f4",
  "ff1404899cfd883694c014ff8117g123/ab62fag30/c342d98141d8f14fd8f3e2fa8164d8g15/8d8f144f9",
  "8342d89151d98368dc81fff88151df094849ffffffff4f490fc84g19/01486925585923ebfb014e499159f",
  "9g12/0148494f4c4d99ffd983684d014ff9c9c9cf094148ffffff1f7f59cdccg20/01f44821405fffffff2",
  "14048b15ff9ffffff7f5d5df54f4801404c1141f8f3684d214ff901414g121/99ffd9ffffffffcfc889ffd",
  "g13/c9efc8g12/bbffff99dfd9g12/8fcfc889dfc88dcfc89fcfd8cfefcc89cff8efefef19ff48ffffff9f",
  "fff911g16/53ff48f1ff4ffffffff3ff6a13ff58g12/5fff4e7fff4cffffff75ff5c97ff4c15fff851ffff",
  "fdcccfffffff8fc8c8f9cacg13/c9caf889c8c8a9c9d8fbeafaabefea99g10/8fc8cacfcccca9c8c899c9d",
  "88be8cdabeffaabeg123/e9efc8ffffffcfcfc8f9cfcg13/c9cfc8c9cfcae9ffd8fbefefc9cfc8ddfffdff",
  "ffffcfcfcff9cfc8c9cfccd9cfdacbefccc9cff8ebefef0b4149g12/11c05g13/4142488fc8c821425f23e",
  "27a0541499155f9ffffff0f486801424801404a114f58c3684cf16ffa03417f0f4f48ffffff2f40480fe0g",
  "14/4f42f8ffffffafc8d8afeaef0f404c9f51f9g12/0f60490ff0481f61588f6c4e4f4ffc0f414f0ff048f",
  "fffff0f406f09cg23/4249f951592bef6a19406899d9f9ffffff1f595909404affffff1941588bfa4c0d4f",
  "f84d474f09f459ffffff2f627a01cf5g19/2f627a2140f8ffffff0540f891f1f9ffffff1f5959014058014",
  "058g12/315ff901415g122/95048ffffff0f504845d44g13/415248a9d8c8215f58abfaea01544891fff9f",
  "fffff0f58f8015048ffffff35515fff786cffffff01514f0960c8ffffff0f61f811f1dg13/4162c80160c8",
  "ffffff23e2ef89f9c89173f9ffffff2f6aea4564cf1171d91171f8ffffff016ff81371dff94448ffffffff",
  "4058f1e04g14/14248f14049f3627af3e26af140g16/4848f16158f15048f36f7ff36ffcf14ff8f9c9cf"]

/-- Packed bitset 46 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask46 : Nat := sunMask% [
  "g12/cffce8effccg26/bfbfbabfaeaffffff99d9f9ffffffbfc8caddffdd89cfccffffffafeafe8fffffd9",
  "dbffffccg10/6cffffecg16/4effff5eg10/eeg10/5dg10/5dg10/4cffff6dg10/efffff5dfffffbffffff",
  "ffaffffbag19/7bg11/bfaffffffbf5fffff5bfbffffffbffffbbfdfffff5ffeffffffaf7ffeef5ffeef5g",
  "123/aff8fcffffff3fff7bg18/6bfff8fffaf8fbfffafffe6efffb7db9fff9fffffffffc6c3ffd792df86c",
  "f9f97fabfafe6ffffcffffffbfddg10/6e6f2fee6g13/717fdff7fefffbeeff2beeffffffffb35dfffffff",
  "fbfcccf3ddffff14c4fffffffabefff2fcfff337g123/afebfag30/c3cbd9c7dffcf3fffafbebfa9ffdddg",
  "15/9f8ffffff8fcbdcb1f9d9a3fffe8ffff8bfdfffafefebffffffffef6b2fee6g19/eb7af9fffa7b2febf",
  "f9fdfdd99d9f9g12/77ff7bffffff99ffd9g12/c9c9fffff9e8g15/cg21/7fffdf3fa7g10/95dg22/d9fff",
  "e6efbf9f8f3fafffffff9f7g140/efbg17/ebefdag12/bbffff9fdfdg13/9fcfff9fdffb9fcfcedfefdbef",
  "effeffcffaefeg15/dfffffbg17/d3ff5ffbg11/bff7f9fffdg13/5fffdf7fff7g13/b7ff7ffffffff3g36",
  "4/8ffff9g12/3g18/1fff9cfcff9f3efff3befff9fdffd995ff9g12/15dff901ffff9f6ff9e76ffffffffb",
  "636fffcfcfecffffffff7f6e6fedg14/4f4ffdg12/efefefdf5ffddfddfdg12/5ffdfdcffd6cdf6d7cff7f",
  "7f4f4ffd6f4dg14/4f696f2feg28/bfb7babef6fff7b7f99d9fdffffff1f595f9dddfbg12/ebfb7effffff",
  "cd4g15/af7a7aag23/ef7bfbf3fag14/91fbf9ffffff9f5f79f5df79815ag14/bf5ff9815bg124/dcf8fff",
  "fffff7f6cfffc4g26/7ff7afbfaefff5d5df1fff9ffffffffdcf8fdddd9fffffff5795ffffafefffffff55",
  "dff9ffbfbffffff5ffbf9g19/1fbf9g18/9ffbdd91fff9ffffff3ffffbd5ffdfffffff91fbf9ffffff3fff",
  "fb13fbg16/697ffffc4g14/14afff34afff3ea7ffbea6g21/c8cff5fd5ff9dbcff36fffff6g10/9c9ff"]

/-- Packed bitset 47 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask47 : Nat := sunMask% [
  "g12/dffdg38/bbfffbffffff99fdfbffffffbffddfffffff99g22/ddg127/bg13/bbg20/bg38/bfffffbg1",
  "72/bg19/bfffdfffbf9g15/bfdf9fff9fffffffffdfdfffdfbfdfdfff9f9fffbfbg17/dg14/7g18/5fffff",
  "7g10/7g12/7fdg11/dfffffffffdfdg20/77g161/bfbfbg13/bfbfbfffddg16/9fbfffffffffbg26/bg17/",
  "3g24/bfbfbffffff3ffbg26/7ffffbffffff9bfffdg12/dg68/9dg34/9f9fffbg152/bg22/bg12/bg23/bf",
  "ffffbg47/dfffffbg18/bfffffbg20/dg13/5fffdf7g18/7g11/7g364/dg17/3g18/1fff9dffff9ffffff3",
  "bfffffffffd99fff9g12/bffffb99g22/77fffffffffdg59/dfffdfdg15/dg44/7ffdffbg35/bbfffffffb",
  "ffb9fbffffffff3ff9dffffdfbg25/dg16/bffbg29/bg20/b3fbffffffff9ffffdfffffdbbg23/5g127/df",
  "9g11/dg37/bfbfffffdfdf7fff9fffffffffdfdfffdf9fffffff5f9fffffbfffffffff5fdg137/dg21/7ff",
  "fff7g37/ddffffddg28/dff"]

/-- Packed bitset 48 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask48 : Nat := sunMask% [
  "g17/bg36/bffffbffffffbffffbffffffbg164/bffffffffbffffbbg20/bg29/bg187/bg27/bfbg15/bfff",
  "bfffbg31/bfbg32/7g18/7fffff7g196/bffbfbg31/bfbfbg15/bfbg21/bg14/bbfbfbg18/bg16/b3g24/b",
  "fbfbffffff3ffbg26/77g37/bg59/bg35/bfffffbg171/bfffbg59/bg36/bg18/bfffffbg16/bg17/7g24/",
  "7g381/bg12/3g18/3fffbfffffbffffff3fffffbfffffbbfffbg12/77g10/bffffbg150/7fffff7g59/7g5",
  "9/bg26/bg20/bbfbffffffffbg218/bg13/bg25/7fbfffffbg149/bg41/bg23/bg38/"]

/-- Packed bitset 49 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask49 : Nat := sunMask% [
  "g21/ddg30/bbffffbffffff9ffdf9ffffffbg29/9fffffdffffffffcg11/eg23/eg29/dg11/dg35/dfffff",
  "bffffffffbffffbg21/bg11/bg17/bfbg12/bg22/eg135/cfcg39/bf9fffffffffefefffbfffbfff9fffff",
  "ffffcfcfffff9fffffffffdfffbfbg17/dg11/eff7ffeg15/7g19/efffffffff7fdg11/cff7g155/bffbfa",
  "g31/bfbd9fffffdfbfffbfffbfeg36/bbfbf9ffffffbffffbg11/bg11/b3g24/bfbfbfffbfb3ffbffffffd",
  "f9bf9f9g12/7ffffbg24/dbfdfffffffcg15/cg25/dfffbg11/bg24/ddfffffffff9fffffag150/efbg22/",
  "bg12/bfffff9fffdg13/9fffffbffffbffffffdg16/bg24/bg18/3ffdffbg16/9fffdg13/5fffff7g18/7g",
  "11/bg364/bg17/3g18/3fffbfffffbfbffff3fffffbfffffbbfffbg12/bffffbffffffbffffbg11/bfbfff",
  "fdffffcg10/ee7g39/efdfffffdffffdg12/5ffdfdg18/dfffff7ffdg60/eg22/dg32/dg23/bg26/bfffff",
  "bg14/93fbf9g17/9g23/b9ffbg125/cf8g10/eefffcdg34/aefffffdffbfff9fffffffffcfcfffdd9fffff",
  "ffff9fffffbfefffffffffdg242/"]

/-- Packed bitset 50 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask50 : Nat := sunMask% [
  "g54/bffffbffffff9ffdf9ffffffbffddfffffff9g11/bfffffbfffffdg20/eg23/eg17/eg65/bg13/bbg2",
  "0/bg38/bffffbbg22/eg135/8fcg39/bf9fffffffffefefffbfdf9fff9fffffffffcfc7ffff9fffffffdfd",
  "fffbfbff7ffffdfffffffffdg12/ef7fff6g20/7g10/7ffefffffffff7fdg11/deg10/ceg19/77g161/bfb",
  "fbf7fffdfffffffffbfefffdfdg15/9f8fffffffffbfff5ffddg11/9g24/3fff6g20/bfbfbffffff3ffbff",
  "ffffff99f9f9g12/7fff7bffffff99ffdbg12/d9f9g65/95g28/efffff9fdfffafffffffdg142/efbg22/b",
  "g12/bg23/bfffffbfffffffffeg18/bg24/bg18/bfffffbg20/dg13/5fffdf7fff7g13/b7g11/3g364/dg1",
  "7/3g18/bfffbfffff9ffffff3g10/dbbfffbg12/bffffb9bg21/b7fffffdffffcg10/6eg47/ddffffdg12/",
  "5ffdfddffdffdffd7dffffff7ffffd7ffdg14/7fff6g41/6fffff7fddg10/7ffd5fdffdg18/7effffffddg",
  "20/7g28/bg20/91fbfdffffff9fff7dfffffdbbfbg14/bffffd9ffbg125/cf8g11/eg39/afffffdfdf3fff",
  "9fffffffffcf8fffdf9fffffff7fffffffafefffffff5fdg242/"]

/-- Packed bitset 51 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask51 : Nat := sunMask% [
  "g17/bbg34/bbffffbffffffbg11/bg108/7g29/7fffbg30/bffffbg35/bg53/eg132/7g11/3ffffbbg17/7",
  "7fffffffffafffffff7fffebfffffbbg10/7fffff7g11/7ffffffbg16/7g17/7g17/77g17/7g11/7g16/7g",
  "160/eg31/bfffbfffffafbfffbfffffbg36/bbfffbg11/effffff7g16/b3g24/bfffbf7ffff3fffffbg23/",
  "77g38/eeg41/efbg14/eg36/efbffeg149/eeg22/ebg59/ag11/effffff7g11/bffffbg19/3fffff3g11/7",
  "ffffbg17/7g17/77fffff7g376/7g17/3g18/3fffbfffffbf7ffff3ffffbbfffffbbg16/77g10/3ffffbg2",
  "3/eg10/ea3g34/bbfffefffffffbg17/7g28/eg10/eeg10/eg42/effffeg67/bffffbbg30/3g16/b3g17/7",
  "g158/eeg10/eaffffeg18/bfbfffaf3fffbg10/eff3g29/7ffffffffeeg252/"]

/-- Packed bitset 52 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask52 : Nat := sunMask% [
  "g17/bg35/bbffffbffffffbg11/bg214/bg53/eg149/bg29/ag11/efffffffbg35/bg34/7g18/7g207/eg3",
  "1/bfffbfffffag11/bg36/bbfffbg35/b3g24/bfffbffffff3g29/77g38/eeg95/effffeg234/bg35/bg19",
  "/bfffff3g16/bg17/7g419/3g18/3g16/3fffffbfffffbbg16/77g10/bffffbg23/eg10/eag35/bg204/bg",
  "47/bbg188/eeg23/bfbfffafffffbg13/bg29/7ffffffffeeg252/"]

/-- Packed bitset 53 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask53 : Nat := sunMask% [
  "g17/bg35/bbffffbffffffbg11/bg214/bg53/eg144/7ffffbbg28/bg19/bg10/7g17/7ffffffbg34/7g17",
  "/77g207/eg31/bfffffffffeg11/bg36/bbfffbg35/b3g35/3g29/77g375/bg30/bffffbg19/bfffffbg34",
  "/7g17/77g400/3g18/3g16/3g29/77g10/3g28/eg11/bg35/bg70/eeg58/eg300/eg35/bfbfffag16/effb",
  "g38/eeg252/"]

/-- Packed bitset 54 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask54 : Nat := sunMask% [
  "g17/bg36/bffffbffffffbg11/bg268/eg149/bg29/bfffffff7g11/bg28/7ffffffbg34/7g17/77g17/7g",
  "189/eg31/bfffbfffffeg48/bbfffbg35/b3g24/bfffbffffff3g29/77g375/bg55/3fffffbg34/7g17/77",
  "g400/3g35/3g11/bbg28/3ffffbg23/eg11/bbg34/bbfffeg65/eeg53/effffeg300/eg11/bg23/bfbfffa",
  "fffffbg10/effbg38/eeg252/"]

/-- Packed bitset 55 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask55 : Nat := sunMask% [
  "g53/bbffffbffffffbg11/bg173/bg94/eg144/bg34/ag11/ebffffffbg10/7g24/bg34/7g17/77g29/7g1",
  "6/7g160/eg31/bfffbfffffefbfffbg42/bbfffbg35/b3g24/bfffbffffff3g29/77g39/eg41/eg53/eg15",
  "4/eg140/3fffffbg16/bg17/7g18/7fffff7g394/3g18/bfffbfffffbffffff3fffffbfffffbbg28/bffff",
  "bg23/eg10/ee3g35/bfffefffffffbg17/7g204/3g16/b3g17/7g159/eg10/eeg25/bfffag19/bg38/eeg2",
  "52/"]

/-- Packed bitset 56 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask56 : Nat := sunMask% [
  "g12/7fffff5fff5g13/7fff7g11/7f3ff7fbffffff9ffdffffffffbfffff5fff59dfffdfffffff9fff7d5f",
  "ffff5ff77g40/6fdg15/7fffffdfffffdg13/9g29/bfff5g14/bg34/cfffbfdfffffff7f7fffffbg13/db7",
  "f7g14/b7fbfcffffffbffbg122/dffcfcffffffbg32/8f8fffffff7f6fe9bf1fffbg10/dffcfcbfffd9fff",
  "fff5ff5ff9bfbdf5g11/dffdffffffff7fffff5ff4g14/57f6g11/cfff7f6ffffffffdffdffffffffdffcf",
  "f57fffffffcffdfffffdfffff5g136/eg31/bfafbfffffefffffffffafeg25/bfffbfbfaffbbfbfbg12/bf",
  "fbffdffffdg10/7b3ffbg21/bfbfbfff9dd37fbffffff5f9bfdg14/13ff59fffddg13/5ffffbfffbffffff",
  "feg10/7ffffeg21/bfffefbfb7ffffffff7f3g21/7ff7ffffafff7f3fffffag134/dg15/efdfffdg18/bg3",
  "6/dffffbfbfffbffffefdffffbg11/bg18/bfffff9g17/d7ff6g19/9fffdg13/dg18/7ffffd7g37/ag21/b",
  "f8fffbfbfffffafffbg16/dffcffdffdffbbfafffffbffdbfbg272/3g26/afbffffff3ffbfbbffbffbbg16",
  "/bffffbbbffff3bfffbg11/bbffbffdffffcg10/6ebff2g17/efdg12/bfffefffffff9g17/5ffdfd9ff9cf",
  "fff9ff9fffef5fffff1ff94ffffdeeg10/eg42/edffdeg16/dg17/dffffffdeffffffdfffdffffdfdfffff",
  "f7fff7f5g30/7fbf9g12/9ff9g14/97f5f9dff9dg13/7fffff9ff9dg124/cfcg10/7afffe6g20/bf8f8fbf",
  "f5dfffaffffff4ffbg13/cf8fbfdd9fffffffff9fffffa6cfffffffffd4g241/"]

/-- Packed bitset 57 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask57 : Nat := sunMask% [
  "g12/7fffff5fff5g31/3ffffbg42/bfffff5fffff5ff7g41/6g17/7g25/9g29/bg18/bg38/bfdg30/bff7g",
  "14/bffffeg132/dffcfdffffffbg32/af9fffffffff6ff9ff3g19/dbffff9ffffff5ffdffbffbff5g14/dg",
  "14/7ff6g15/7f6g11/cfffff6g26/7g23/7g136/eg41/eg11/eg60/dg15/7b3ffbg21/bfbfbfff9dd3ffbf",
  "fffffdg19/17ff59g18/dffffbfffbfffffffeg15/eg21/bfffefffbg11/bg41/ag134/dg15/efdfffdg18",
  "/bg41/bfffffbffffffdg16/bg24/9g18/7ff7g19/9fffdg32/7fffff7g394/3g28/bffffff3fffffbg23/",
  "bffffbffffff3ffffbg11/bffffffdffffcg10/6efff2g32/bfffeg25/5ffdfdfffffffffdffbfffff5fff",
  "ff1ff9cg17/eg42/eg54/dfffdffffdfdg10/7fdg32/bf9g31/7f5f9g24/9ff9g125/cfcg10/7afffeg21/",
  "bfef8ffffddfffaffffff5g18/8fffdd9g15/bfefffffffffdcg241/"]

/-- Packed bitset 58 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask58 : Nat := sunMask% [
  "g18/7fff5g13/7fff7g13/3ffffbffffff9g35/9ffffdg53/dg125/dfffffdg53/cg132/dffffdg41/9fff",
  "ffff7ffff9bfffffbg21/dffffff5fffff9bg16/dg17/7g17/57g17/7g28/57g10/dg148/eg31/bfffbfff",
  "ffeg48/bbfffbg18/dg17/3g24/bfffbffffdd3fffffffff5f9bg16/57ff5dg270/dg21/dg73/dffffbg55",
  "/7ff7g19/bfffdg32/7fffff7g394/3g28/bffffff3fffffbfffffbbg28/3ffffbg18/dffffcg52/eg25/5",
  "ffffdg12/dg21/eeg53/effffeg300/dg41/dfbffddg10/4ffbg20/ddg16/6dg252/"]

/-- Packed bitset 59 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask59 : Nat := sunMask% [
  "g18/5fff5g17/7g13/3ffffbg24/7fff7g13/9fff7fffffff5fff7g84/9g29/bg53/cg192/dg59/9g22/dg",
  "12/7fffff9fffff5g29/7g18/7g17/7g28/77g22/7g136/eg41/eg11/eg60/dg17/3g24/bfffbffffdf37f",
  "fffffff5g19/77ff7g19/dffffbg246/dg17/dfffdg60/bg17/bg11/bg24/dg18/7ff7g19/bg36/7fffff7",
  "g59/bfffffbg11/bg40/dbg274/3g28/bffffff3ffffbbg36/bfffbg11/bffffffdffffcg52/eg25/7g17/",
  "dfffff5fffff5fff4g60/effffeg49/dfffdg19/dg95/dg130/dg41/dfbg310/"]

/-- Packed bitset 60 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask60 : Nat := sunMask% [
  "g12/7fffff5fff5g17/7g13/3ffffbg24/5fff59dfffdfffffffbfff7fffffff5g44/6g17/7g25/9g29/bg",
  "18/bg70/dbff7g14/b7fbg134/dg11/bg32/bf9fffffffff7ff9ff3g19/dbffff9ffffff7fffffbffbff5g",
  "23/7fffff7ffeg17/eg11/efff7feg23/eff7ffffffffeg14/7g136/eg41/eg11/eg60/dg15/7b3ffbg21/",
  "bfbfbfffbdf37fbg26/1bff59ffffdg265/dg15/efdfffdg18/bg41/bfbffffffffeg18/bg18/bfffff9g1",
  "8/7ff7g19/bfffdg32/7fffff7g59/bfafffbfbfffffbg23/eg21/bfbg272/3g28/bffffff3ffffbbg23/b",
  "fffffbfffff7ffffbg11/bg11/eg10/6efff6g17/eg18/eg25/7fffffffffeg13/7fffff7fffeg17/eg42/",
  "eg54/dfffdg13/7fff7f5g32/bg35/7f9fffbg14/7fffffdg130/dg11/afffeg21/bfaf8g33/ef8g21/ag2",
  "54/"]

/-- Packed bitset 61 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask61 : Nat := sunMask% [
  "g12/3fffff5ffd5g28/dd93ffffbg18/bffddf5fff59dfffdfbfff7bbfff7f1fffff5ffffffffcf8g11/ag",
  "21/efffffbf9fffafafffbfffffffbg15/9f9g29/bfff9g14/bffffbbffbg17/bffffffffbdfbfcg24/bff",
  "ff9bdg11/dfbf9bffffefffffdfdg124/9ffcf8ffffffbg30/3fbf9fffffff7fefe99f9fdg12/7ffcfc3ff",
  "ff9ffffffddfdffbbfbff5ffffdfffffffffdffffffff7fffff7ffeg27/dffff77feg23/cff7dfffffffcf",
  "ffffffff7ffff7fffff7dg129/eg31/3fbfbf9fff9f9ffd8f7fbfefffdf9g27/bfff1fbd9g13/bfbffffff",
  "ebg10/6b3ffaeg20/bfbfbbffbd937fbg26/3bff7bffffffbffffbg13/bfbeg241/dffffdg10/ef9bffdg1",
  "8/bg12/bfffffdfffddg12/9ffff9bbffdfffffef9fffdg12/bg24/9g18/7ff7g19/9fffdg13/dfffdffff",
  "f7ffffffff7ff5fb7ffff9ffffff7fffffffceg14/bfaeg16/efff9fbffb9f9dffffbffbg17/9ffacg10/a",
  "eff9f9dfbbfbffffffffbbg128/eg11/eff9ffeg26/bg11/9ffdg25/dfffcfddffdffbffffdffffffbg22/",
  "3g18/bfffbfffffbbfffff3ffffbbffffbg12/7fffffbffffbbfffffbbfffbg11/b3fffffdffffcffffff3",
  "fff6efffag17/ag14/bffaef9ff9fdg18/1ffdfd9ff9dffff95dbfffff7ffffd1ff9cg13/7fff6g32/9f9d",
  "9bfff6ffbfb7bg12/3ff95999fddbffffffb9f9d9fbfb7effffffddffdf9ffdffffffff7fff7b19g25/bfb",
  "bff9f9g24/1ffd79f9fdf99ff9g14/3fffff99f9g125/cf8g11/afffcg35/bfffffdf9g15/cf8fbfdf9g15",
  "/afefffffffffdg242/"]

/-- Packed bitset 62 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask62 : Nat := sunMask% [
  "g22/7g28/dd9g27/ddfffff5dffffdg11/7g16/eg35/efffffffdg35/dg53/bfffbg17/bg11/bfeg189/cf",
  "cg41/9g15/dfdg15/cfcfffffbfffffffffdfffbfffffffffdfffffffffdg17/eg59/dg11/cg151/eg31/b",
  "fbfbfffffdfbffdafffffffffdfdg27/bfff7ffddg22/ebg15/eeg22/bfbfffbd9g34/7bg25/bfbg258/eg",
  "24/bg22/dg29/eg18/bg43/7ff7g23/dg17/dfffff7ffffffff7ff5g14/7g25/ag23/bfffbf9g29/ag15/b",
  "fbfffffbfffffffffbg281/bfffbfffffbg17/bg23/bg23/bg11/eg10/6efffeg17/eg60/7g35/6g34/dfd",
  "g10/7g16/d5g16/dddffff7eg28/7g28/bfffffbg30/7dfffffdfffbg149/cf8g11/efffeg41/df9g15/cf",
  "cfffdf9g15/afefffffffffdg242/"]

/-- Packed bitset 63 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask63 : Nat := sunMask% [
  "g12/7fffff5fff5g28/dd93ffffbg18/bg11/dfffdfffffffbfff7f1fffff5ffffffffcfbg33/efffffff9",
  "g33/df9g29/bfffdg14/bg26/bg11/bg32/bg17/bffffeg132/bffcf8ffffffbg32/bf9fffffff7fefebff",
  "bg17/cfc3ffff9fffffffffdffbbfbff7g14/dg14/7ffeg33/7feg23/cff7ffffffffcfffffffff7ffff7g",
  "136/eg53/eg65/bg10/7b3ffbg21/bfbfbfffbd937fbg26/3fff7bg286/efdfffdg18/bg12/bg23/9fffff",
  "bfffffffffefdg16/bg24/9g18/7ff7g19/9fffdg13/dg18/7fffff7g37/ag21/bfbfffbfbfffffbffbg17",
  "/9ffag17/bfffffbg272/3g28/bffffff3fffffbg23/bffffbbfffffbffffbg11/bg11/eg10/6efffag17/",
  "ag14/bfffefbffbg20/3fffffbffbffffffffbfffff7fffff7fffeg17/eg41/eg22/dg25/effffffdfffdf",
  "fffdg12/7fdg26/bfffff9f9g33/df9dff9g14/bfffffdffdg125/cf8g11/afffeg35/bg23/cf8fffdf9g1",
  "5/afefffffffffdg242/"]

/-- Packed bitset 64 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask64 : Nat := sunMask% [
  "g22/5g65/59ffffdg11/7g30/eg21/efffffff9g35/9g29/bfffdg41/bg43/9g15/bfbg141/cfcg41/9g15",
  "/dg17/cfcfffff9g33/dg17/eg59/cg11/cg151/eg41/dg53/dg394/eg24/bg41/bfbffffffffeg18/bg43",
  "/7ff7g23/dg32/7g25/ceg16/aeg22/bfffffbg29/ag17/bfffffbg301/bg49/bfffbg11/bg11/eg10/6ef",
  "ffag17/ag53/bfffffbg18/eg17/eg64/dg36/dg17/7g34/bg35/df9fff9g23/dg125/cfcg11/afffeg59/",
  "cf8g21/ag11/dg242/"]

/-- Packed bitset 65 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask65 : Nat := sunMask% [
  "g22/7g29/d9g28/dfffff5dffffdg11/7g16/efcg11/eg21/eg43/dg75/bg13/eg45/bg143/cf8g41/9g13",
  "/bfdfdg15/cfcfffffbg13/bg19/dg17/eg59/cg11/cg151/eg41/dg15/dfdg31/7ffdg420/bg46/dfffff",
  "eg65/7g23/dg17/dg14/7ff5g22/ceg16/aeg22/bfffffbg29/acg16/bfffffbg150/efffffeg38/bffdg2",
  "9/efffffdg66/bg17/bg47/bg11/eg10/6efffag17/ag53/bfffffb7g17/eg17/7g44/bfb7bg15/b7g16/b",
  "dffbfb7g11/dg17/7g28/bfffff9fbg35/bfff9g149/cf8g11/efffeg41/df9g15/cfcg21/afefffffffff",
  "dg242/"]

/-- Packed bitset 66 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask66 : Nat := sunMask% [
  "bbfeaaffffff3f2ff2333e2f5ffc4ff3ff2g13/d9fc8833fe22f11d39910c0133ff261f0c015fcc45118f2",
  "f91fc00372e363f0c01193dg122/9d88feffffffffaafabfaaffdd88fffffffffddaffffffff9ff8faffaa",
  "faff99ff9fcfffbfffff9f8ffa9f8cff9d8cff9f88ffbfaffeffa8fa9d88fa9dd9d9ffffff3ffb33377bbf",
  "f77b3ff7fb3ff55b5f55fdf19df999f77b3bf55ddd955f1177fff73f7b331f5d91155f3f955911ffffff3f",
  "59113559f1f9f888ffffffbffa22g13/3fe2ff3fa0ff3f8f1b9fa8833fa62f1f99931f80133ff2a7ffc443",
  "ffe2331f82fb1f90fbbfabe7ff84071f8fff99999ffffff3f2aa2332a2ff1080fff3a2ff93b9f5588f1bbf",
  "faa336a22f1991f11080f33ff221f08001f0e01f1f82f9bf888332a36bf888f1118f0f9cc88ffffffff2a2",
  "ffbaaaffffffff36a2ff11f9ff1a8f9fff888fffffff1b9fff10883f3ff22ff08f0ff4c4dff0f2ffb2af2f",
  "76ef6fff800f188f0g12/3ffb2f3fff2f51490ff36b2ff37b2fd5cdf5ffffffb36b22f15919ffffff33ff3",
  "21f4900ffffff91493f914b00776ff6bfc988377bf2bbaaeag12/332a6f11084g13/73bbf39ffbd9332a62",
  "ffffff9999d933ff6a5f4c557fae6315997f918840333b77ffffff1119f19fa8c8ffffff3f3b733f6a6f3f",
  "2aefff2a6fff1a4f5f88f39ff8cc3ffa72ffd95f5f0a413fff62ff0840ffffff5f4c6f9f08403f2a7f3f08",
  "c03f0ff49b9d9bffffff3f2a223f2aef11480ff72f2ff91f1fd988fbd9f88e332a72ff191bfb999b33ff2a",
  "1f0f0f1f0f0311f86f950a02332ab63f0806g24/33bbff11a8eff3eaeff5badf51a8fbddfecc3baaeff1b9",
  "d911bcf933ffea9fe8f81fbddff9a8ef91a8cc33aafeffe8c811e9f8998f8affffffffafaa336f2fbfafaf",
  "f32f2ff35f0ff18ff7f9ff8a33ff22ff1f9b554f4733fff25f4fc63f0f2b332faf910f02372f3e3f0ff2f1",
  "0ff299888affffffbfaaae3b2a6f1d0c1ffffa2fff1f1f59a8f1b9f8883b3bf3ff1d397b2a23ffff661f0a",
  "001f1c0159086f992800bbaabe3f08003989f0ffeeeeffffff7f6e66fffffff77g10/77e6f77eef7fffeee",
  "776e66f77f7f776e6f77ff667f7e6effeeef776eeff76e66776f777f6e6fff6ff699cc88ffffffbfeaaabb",
  "faeffddddffbebbff9da9fffefff99f8a8ffeeeef9d99999c889bbffaabffbae9fcc8999c8afdfccccbbea",
  "bebfd999d9c8f8fdcfcfffffff3fff22332f2f190f0ff72ffff1ff0f518ff199ff883b2f3af11f19110f21",
  "33fff25fff64bf2fa3110f2fffffff332f7e3f6f18336ff2998988ffffff3f3a2a332a3ff9fa8fff2a6ff5",
  "1b8g20/119f9555d5d3fff2a1fa8081f2c8911f93f912808332a3e3f08481108f9g12/3f2b22ffffff9119",
  "0fff2b2ff11b4ffff9f199f999332b2ff33b3b998b8d73ff261f090f9f8d89f10b3f998989333b36ff9f88",
  "dd09f09f99dfffffff3f3b37777f7f75191ff33b3fffffff51d9f599f99f333bf7ffffff11191d33ff371f",
  "1d153f3f37391d3fffffff333bf73f1d151119f59b8888ffffffffafafbbaaaf9b8a8ffbaaaffb9a8fdf88",
  "ff9bf8f8bbafaafb999b9bc889fbffaaffffff9fcc8f9f88afbbaaaabbaabefffccd9b8cf8998cb8ffffff",
  "7f6f66736a3f111a2ff3ea3ff11f2f7fccf1ffffffbb6a22f1fd391309a133ff331f08201f8d61f10fff91",
  "1933bbaabeff0f201108f0998cafffffff3f2a22332a2ff1880ff3aa2ff11a4fd9f8ff9bf8c8332a2fffff",
  "ff11080333fff21f08f81f0f0111482f9108f8ffffff3f88001399f1g120/"]

/-- Packed bitset 67 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask67 : Nat := sunMask% [
  "bbfeaaffffff3f2ff2333e2f5ffc4ff3ff2g13/99fc8833fe22f11d39110c0133ff221f0c015f4c45110f2",
  "f91fc00332e363f0c01113dg122/9d88faffffffffaafabfaaff9d88fffffffffd9affffffff9ff8fabfaa",
  "faff99ff9d8ffbbffffb9f8ffa9f8cfb9d88ff9f88ffbfaffebfa8fa9d88fa9dd999ffffff3ffb33377b3f",
  "f77b3ff77b3ff55b1f55f9f19df999f77b33f55d5d155f1177ff773f7b331f5d11155f3f955911ffffff3f",
  "59111559f1f9f888ffffff3ffa22g13/3fa2ff1fa0ff1f8f1b9fa8833fa22f1f91931f80133ff227ffc443",
  "ffe2331f82fb1f90fbbfabe3ff80031f8fff99999ffffff3f2a22332a2ff1080fff3a2ff11b1f5188f1bbf",
  "faa332a22f1191f11080f33ff221f08001f0e01f1f82f99f888332a36bf888f1118f0f98888ffffffff2a2",
  "ffbaaaffffffff32a2ff11f1ff1a8f1fff888fffffff139fff10803f3ff22ff08f0ff4c45ff0f2ff32af2f",
  "76ef6fff800f108f0g12/3ffb2f3fff2f11490ff36b2ff37b2f55cdf5ffffff336b22f15919ffffff33ff3",
  "21f4900ffffff11493f914b00776f76bfc988337bf2bbaaeag12/332a6f11084g13/73bbf39ffbd9332a62",
  "ffffff9999d933ff625f4c553f2e6311197f910840333b77ffffff1119f19f88c8ffffff3f3b733f2a6f3f",
  "2a6fff2a6fff1a4f5f88f39ff8c83ffa72ff195f1f0a413fff62ff0840ffffff5f4c6f9f08403f2a7f3f08",
  "401f0ff099999bffffff3f2a223f2a2f11080ff32f2ff11f1fd988fb99f88a332a32ff191bf9999b33ff22",
  "1f0f0f1f0f0311f82f910a02332a363f0802g24/33bbff11a8eff3aaeff1badf51a8fbddfecc33aaeff1b9",
  "d911b8f933ffea1fa8f81fbddff9a8ef91a8c833aafeffa8c811a9f8998f8affffffbfafaa332f2fbfafaf",
  "f32f2ff11f0ff18ff3f9ff8a33ff22ff1f1b554f4733fff25f4f461f0f23332f2f910f02332f363f0ff2f1",
  "0ff299888affffffbfaaaa3b2a2f19081ffffa2fff1b1f59a8f199f8883b3bf3ff19393b2a237fff661f0a",
  "001f1c0119082f992800bbaabe3f08001909f0ffeeeeffffff7f6e66fffffff77g10/77e6f77eef7fffeee",
  "776e66f77f7f776e6f77ff667f7e66ffeeef776e6ff76e66776f777f6e6f776ff699c888ffffffbfeaaabb",
  "faaffddddffbebbff9da9fffefff99f8a8ffeeeef9d99999c889bbffaabffbaa9fcc8999c8afdfccccbbea",
  "bebfd99999c8f8ddcfcfffffff3fff22332f2f110f0ff32ffff1ff0f518ff199ff88332f32f11f19110f21",
  "33fff25fff643f2f23110f2fffffff332f363f2f10332ff2998988ffffff3f3a2a332a3ff9fa8fff2a2ff1",
  "1b0g20/119f9555d5d3fff2a1f28081f2c0911f93f912808332a3e3f08081108f9g12/3f2b22ffffff1119",
  "0fff2b2ff11b0ffff9f199f999332b2ff33b3b998b8933ff221f090f9f8d89f10b3f998989333b36ff9f88",
  "1109f09f999fffffff3f3b37777f7f11191ff33b3fffffff5199f599f99f333b37ffffff11191533ff371f",
  "19153f3f3711193fffffff333b373f19151119f59b8888ffffffbfafafbbaaaf9b8a8ffbaaaffb9a8fdb88",
  "ff9bf8f8bbafaafb999b9b8889bbffaaffffff9f8c8f9b88afbbaaaabbaabefffccd9b88f89988b8ffffff",
  "7f6f66332a3f111a2ff32a3ff11f2f5f88f1ffffff332a22f1f93911092133ff331f08201f0d21f10fff91",
  "1933bbaabeff0f201108f09988afffffff3f2a22332a2ff1080ff32a2ff11a0fd9f8ff99f888332a2fffff",
  "ff11080333fff21f08f01f0f0111082f9108f0ffffff3f08001119f1g120/"]

/-- Packed bitset 68 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask68 : Nat := sunMask% [
  "fffeffffffffbf2fffffbg10/7g19/efdbffeffff9ffdf5fff57ffff7fffeff5fcef59dcg15/3ffef5g126",
  "/9g13/eeffffag16/ddg17/aeffff9dffbg17/9ffcff9f8g14/effbfffffffffbffbffffffffbffbg15/7f",
  "ffffffbfffffffffdf9g11/dg14/7fffff9ffdffbg17/3ff9g13/dg27/efffffefffffff7fdfefdfffffff",
  "5fffd75fff5fffffffffef7fffef7fdg13/eg26/bffbfef7g13/afffdfbff5ffef7fffffebffefff5f9ff7",
  "fffff7ffff67ffff77ffef7g12/7ffaf6bff8g10/ccfcffffffffabg15/77g11/eefdfff8fcffffffffbbf",
  "ff7fff7fffff6fffff6ff4cfdff8g12/efefff8f4g38/7g11/dff5ffffffbffffefdfffdffffff3ffff67f",
  "fff6ffffffbddfffffffff7ffff6bffffeffffffbfeafeg36/7ffbf7fffbfdg18/7g10/7ffeeg14/7ffbf7",
  "g12/9fbdffffffffbf3g17/3fffffdeg11/cfcfffefefffdffffffffbffff7fffeg28/3cf4ffffffbfbg11",
  "/6ffeffag23/aefffffeffbfaffeg12/3fffff7fffff3f2ff7g17/7g32/bg11/eefffffafffffefffffefe",
  "bfbfffffffffbfffffbffffefffeffbfbg18/afefffefeg20/bg17/3g11/9ff7ffffffbffffeff3fffffff",
  "f7fffff6fffffeff9fffbfbg14/eff7ff6ffffffbffafeffffffbfbaffff7g21/7ffaf7fdfdffbfbfffff1",
  "dfdfffff7fffff67ffef61f1cf7fdbg12/afeff7cf4ffffffffeefeffffffff7g24/eg11/efefffffff77g",
  "15/7ffefeg18/7ffff77f7g131/cg14/eg24/dffffdffffffffeg20/effffffffefffdg16/efffffcg25/7",
  "eg11/effffdg23/5fffdf5fffffffffefffffefffdfdfdg21/eg20/2ffeg31/dffffffaffff73ffffdffff",
  "fffff6ffffffff9ffdg17/6ffbffcg20/3g16/73fffffffff5fdff5fdg16/3fffffbffff77ffff7g18/7ff",
  "ff77f7ff5g20/afffffag11/afffffdfffdf8afffff8febfaffeffdfffbffbfffffffeffffff9fecff9f9g",
  "12/bg16/befeffffffff6ffeff6g12/ag23/efefffffffffbf7fffff7fffef6ffafffffag12/afeff3ff6f",
  "fffff9fddffffffffbffffff77g10/7fbfffffbffdffbfffff9fdg12/35fbf73ffff77fffff1f7ff79dg16",
  "/3ff9g128/"]

/-- Packed bitset 69 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask69 : Nat := sunMask% [
  "g12/bf7g16/7g22/bg10/df5fff5g12/dffff59dg16/3ffff7g126/9g19/bg17/dg23/bg21/9fffffdfdg1",
  "7/bfffffffffbffbffffffffbffbg23/bg38/7fffff9fffffbg17/3ffbg143/bg17/bfffdfbff5ffff7fff",
  "fffbffffff5fbg14/7g23/7ffbffbffbg22/bg16/7g30/bbfff7g24/9g18/bg55/5ffffffbffffffdg16/7",
  "g11/bg11/7ffff7bg11/bffbg38/7ffbf7g54/7ffbf7g26/7g23/dg81/bfbg41/bfffffffffbg29/bfbg53",
  "/bg33/bg50/bg28/bg29/9ff7g14/3g23/dg23/7fffffffffbffbffffffffbfbbg26/7ffbffffffffbffff",
  "fff3ffdg18/df1ffffdg13/bffff7g23/7g47/7g15/7g29/7g133/dg87/dg48/7g17/dg23/5fffdf5g21/d",
  "fdg42/7g47/7g23/dffdg17/7g43/7bg14/dg18/bg43/7ff7g20/bfffffbg11/bfffffdfffdg11/bg11/bg",
  "17/9fffff9f9g149/dg16/7g11/7g34/75g10/7fffffdfffffddg16/7g131/"]

/-- Packed bitset 70 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask70 : Nat := sunMask% [
  "fffeffffffffbf3fffffbg10/7g22/bg12/5fff5fffffffffeff5fdef59dcg15/3ffef7g126/9g14/effff",
  "bg16/ddg17/afffff9dffbg17/9ffcff9f8g17/bg266/eg15/efffdffff7ffef7g29/e7ffff7g18/7ffffe",
  "fffeg10/ddfcffffffffbg16/77g14/dg14/bbfff7fff7fffff6fffff7ffffffff9g12/efefffaf6g53/5f",
  "fffffbffffeg17/6fffff6ffffffbg11/7ffff6bffffeffffffbfeafeg39/bf7g35/7ffeeg14/7ffbf7g12",
  "/9fbdg28/3fffffdg24/dg13/7fffeg28/3ef6g146/bg11/eeg20/bfbg20/efffeffbfbg18/afefffefeg2",
  "0/bg17/7g11/bff7ffffffbffffeg17/6fffffeffdfffbfbg17/7ff6ffffffbffafeffffffbfbag26/7ffa",
  "ffffffffbfbfffff3dfdg11/effffff5f9cg17/afeff7efeffffffffeefeffffffff7g24/eg22/7g15/7ff",
  "efeg24/7f7g131/cg39/dffffdg29/effffffffefffdg16/efffffeg25/7eg11/effffdg27/dfdffffffff",
  "fefffffefffdfdfdg42/6g41/efffff7g23/dffdg44/3g17/3g33/bg16/7g26/7ff7g20/bfffffbg11/bff",
  "fffdfffdf9fffffffffbfbffeffdfffbg10/effffff9fffff9f9g147/dg18/7g22/dg24/5fffffffff77ff",
  "fff5fffffddg148/"]

/-- Packed bitset 71 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask71 : Nat := sunMask% [
  "g12/bf3fffffbg10/7g19/efdffffffff9ffdfdfffdfffff7fffeffdffef59dcg15/bffef5g126/9g14/ef",
  "fffbg41/9g21/9ffeffdfdg17/bg261/bffffeg15/efffdfffffffff7fffffefffffffffdg13/6fffff7g2",
  "3/6fffcg11/efeffffffffbbg15/7g19/afeffffffffbbfff7fff7fffff6fffff7ffffffffbg12/efefffa",
  "f6g71/dg17/7ffffffffdg14/6fffffeffffffbfeffeg41/7fffffdg29/7ffeg20/7g50/dg12/cfcffffff",
  "fffdg17/eg28/7cf6g146/bg11/eg20/eg23/effffffbfbg20/eg26/bg17/bg11/bg17/bg23/9g23/7g21/",
  "bfbag29/bf7fdfdg10/bg14/6ffffff9f9cf7ffbg12/afefffdfcffffffffeffeffffffff7g38/efffffff",
  "f7g47/7g131/cg14/eg24/dffffdg38/efffdg48/7g17/dg27/df5fffffffffefffffefffdfdfdg42/3g47",
  "/3ffffdfffffffff7ffffffffbffdg17/7g26/7g16/7g17/dg60/7ffdg20/afffffag11/afffffdfffdffb",
  "g16/dfffbffbfffffffeffffffbfecff9f9g29/befeffffffff6fffff6g12/ag35/bf7fffffffffefeffaf",
  "ffffag12/afeff7ff6ffffffbg18/7g13/bfffffbg11/9g14/b5fff7bffff7ffffff9fffffddg16/bffbg1",
  "28/"]

/-- Packed bitset 72 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask72 : Nat := sunMask% [
  "g12/bf7fffffbg10/7g21/dffffffffbffdfdfffdfffff7ffffffdffff59dg16/3ffff7g126/9g19/bg17/",
  "dg45/9fffffdfdg17/bfffffffffbffbffffffffbffbg15/7fffffffbfffffffffdf9g11/dg20/9fffffbg",
  "17/3ffbg55/7g13/dfffd75fff5g17/7fdg40/bffbg17/bfffdfbffdffff7g13/df9g14/7ffff7g18/7ffb",
  "f7fffbg22/bbg15/7g19/bg10/bbfff7fff7fffff7fffff7ffffffffbg18/bf7g126/bg46/7fffffdg29/7",
  "g18/7ffff7g26/7g23/dg12/dg11/dg56/bfbg41/bg27/bfffff7fffffbf3ff7g17/7g32/bg45/bfffffbg",
  "11/bg49/bg17/bg11/bg17/3g23/9g23/7fffffffffbffbffffffffbffbg29/bf7fdfdg11/dfdfffff7fff",
  "ff7ffffffdffff7fdg13/bg28/7g63/7g23/7ffff77f7g131/dg87/dg48/7g17/dg27/df5g21/dfdg42/7g",
  "47/7g14/7g11/dg17/7g43/7g34/7g41/7f7g23/bfffffbg11/bfffffdfffdffbg16/dfffbffbg14/bffff",
  "f9f9g12/bg153/7g46/75fff7fffff77g11/ddg16/7g131/"]

/-- Packed bitset 73 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask73 : Nat := sunMask% [
  "g12/3f3ffa7fbf7ffffffff7g17/9fcd833fe7affffff919d79ffffffffccdd5ffc5d19cf7f91ff5db7fe7",
  "e3ffe5f193g123/9fbeg13/bbfbg18/ag16/bafaff99ff9fdfffffffffdfffff9f9cff9d9cg10/bffeffb8",
  "fadddcg125/8fcg10/7ag19/bfafff3fbfbf9fad877fe7efffbddf9f979ffffff7ffc5c7ffe7b71f87ff9f",
  "95ffbfafeffffff71f8fffffdfbffffff3ffffa33ff7g10/efff9fffff5fefffbfffa33fefafffd5f9ffd7",
  "fffffff5ffdfffffffff1fc7fffffff3fff7ebffcg10/cdfcffffffffbf7ffbag10/77bfffbdffff3affff",
  "ff9ddffffffffbbfff3b9g10/5cfdffffffff8f7ffbfbffffeefffff85cfff8g34/6bfffbfbfff5cffdfff",
  "ffffbebfafff9d9g14/5d5cffffffffc97ffffffff76ffefffbd8ff7fffbfaafbg12/332f7g20/3bbfbfff",
  "bd9373b7bffffff9999f9ffffffdf4c5d7fae7bffffff91f959333bffffffff1119ff9fbg29/3effffdg12",
  "/8ddffffffffd95fdf9b79ffffffff5cfcffffff5fdd7f9ffd59bf3a7fbf18d97fdg154/beg20/ebbbffff",
  "fbffbg14/efffbfbfffffaffffbffffbbaffeffeffafbefffdfdg11/bfff377f7fffffffffbg10/dbfffff",
  "ffff37ff7fff9fdfd5df7fffffff5f5fdf3f9f7g13/373f7f7f7ffff51g15/bfaaffff2g12/bffffffff5b",
  "faf9f9f9fafb3bfbff3df9fbfbffffffff5f4efe1f9cfbfbaaff99f9f9bfaaff7f4cfc3babffffeefeffff",
  "ff7f7f7eg26/eefffffefeffeefeff7f7g13/7f7e7eg16/7f776f7f7f6f7fff6g125/cfffffffff3ffffb3",
  "37f7ffffffff76ffff9ffff5fcff9f9ffda3b6f7fff5f7999df79ffffff5fff7cbfeffb11ff7fffffff7f7",
  "f7ebffff8336fffffcdfcffffff7fff7e77ef7fffffffffeffffddg23/dffddddd7dffffffffef7c5fedfd",
  "d5fd7fd5fd7d77ff7f7fcdfc55cdg14/3f2f7ag14/2bg15/9f9d9b32b7fff3b7f999bfdffffff5f4d5fdf8",
  "dfbf18b7f99f9d9333b7effffffdd0bg14/bf3b7g15/3bg11/bfff9ffffb33bffffffff919b7dffffffdf5",
  "f7dffffffbbbfffffffffbffbffbf1f7db11bff9f8g11/afffbbag10/baaffffdfffdf8afffbf8f8ffffff",
  "ff99db9bd9f9g12/9fccdf9f9bffffffffbbbbfffffcdd9f9dffff8cf8ffffffff6f7ef76f7g10/ag21/be",
  "afffffd79f3f9f9ffffffffccfcff8df9f98ffff1f97bffbafeff5f7bf55dff9g11/7ffbff33g11/bfbfff",
  "9fbffd9fffffffbddg12/91g10/7fffff9fffdf11fbff91fbfdffffff3ffbff13fbg122/"]

/-- Packed bitset 74 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask74 : Nat := sunMask% [
  "g12/bf7ffeg13/7g22/bffefaffffff91g12/eefffffeff99cg15/3ffeg128/9g56/efaffddffbg17/9ffc",
  "ff9fdeg13/efffefbg263/ef7g13/efffdfffffffeg11/effffffffdffdffffffff7g28/efffeg10/ddfcg",
  "25/7g31/bfff7g24/dg12/efffffefeg50/dffdg11/bfffff9g17/effffffffdg14/efffffaffffffbfeaf",
  "bg39/bfbg32/7fffffeefbg12/3f7bg14/9g31/7fffffdg24/dffdg35/bf7effbf7efbg158/eg21/bg25/e",
  "fffbfffffffefffffffffbfeffeffeffeg92/dg15/bf7fffff7g23/eeffff6g21/5ffeg16/7dfdg12/7f6e",
  "fe5fdcffffeeg10/eeffff7efeffffffffeefeffffffff7g47/7g15/7f7efeg24/7f6g131/cfffffffffbg",
  "19/efffffffffdffffdg18/99fffdg12/bfeffb99g15/ebffffafffffffffdfdg11/effeg11/eg32/dfdfd",
  "g10/effefffdfdfdg18/eg23/6ffeg37/befffff7ffff9g10/7f7fffffcffbg12/7f7ffeg24/bf7g17/7g2",
  "1/bbg10/bbg12/7g21/bfffffff7g40/bffffffdfffdfdg17/dfff9bfff9g12/9fdfff9fdfffffffffbg19",
  "/dcfdffffffff6fffff6g34/bfefffffdfdf7fdg10/eeffffcdfdg15/ag14/9g14/bfff7g11/bfbfffbfbf",
  "fdg23/91g10/7fffff9fffff9dfbg146/"]

/-- Packed bitset 75 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask75 : Nat := sunMask% [
  "g12/bg41/bbfffbffffff99fdg11/dfffffdff99fffff9g17/dg142/bg20/bg19/bg18/dfffff9fffff9g2",
  "3/dg248/dg14/7g18/dfffff5g10/7g14/dg11/dfffffffffdg185/bfbfff5fffdfffffffbfffbfffdf9g1",
  "5/dfdfffffffffbfffffffff7g16/bffbfbg12/3g35/3g11/9bf9f9ffffffdffdfd7ffffbffffff93fff9b",
  "3fbffffffffdffdff9g62/dg32/9ffdf9g192/bg29/bg53/3g24/dg34/5fffff3g17/bg12/dg376/bfffff",
  "3g18/9ffffdffffdffffff3bfffffffff999fff9g12/bffffb99g22/7ffffffffdfdg59/dfffdfdg15/dg1",
  "1/dfdg30/bg41/bbfffffffbffb9fbfdffffff7ffdfffffdfbg13/bfbfffffffffdg16/bffbg29/bg20/b3",
  "fbffffffffdffffdffffffbbg23/dffff9g17/bg23/dg41/9fffff9g11/bbg19/df9g49/bfffffffdf9f7f",
  "ff9fffffffffdfdfffdf9fffffff5fffffffbfffffffffdfdff9g14/bg21/9fbg26/91g10/7fffffdg11/9",
  "9fbg14/5g125/"]

/-- Packed bitset 76 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask76 : Nat := sunMask% [
  "g12/bf7fffffff7g43/91fdf9ffffffffccdfdffc5d99cf7f93ff7dbffe7ebfff5fd97g126/eg13/bg21/a",
  "g26/bg17/bfdffffddeg13/efffffefddg126/8fcg39/bfbg15/bfdf9fff9fffffffffcfcfffffbf5fefff",
  "9f9fffbfefefffffff5fffffffdg18/7g14/dg31/dg11/dfffffffff5fe7g184/bffffdffdg15/df9g15/d",
  "dcffffffffcbg18/d8ffffffbfeafbg39/bfbg18/99f9f9ffffffdf4c5dffef7bffffff91ff5bbbfbfffff",
  "fff99d9ffbg62/9fffffff9g24/bffdf9fffaffbfffd9g191/bg14/efffbfffffffeg20/bffeg25/7g41/d",
  "g13/dfffdfbfff7g13/bg12/5g376/bffffbg19/9ffffffdff9g14/dff999fffdffffffdffffdbfeffb99g",
  "21/bbfefffffddfcg10/7effeg17/dg23/dffddffdfdg12/dfedfdd7ff7fd7fd7dg11/dfffdg16/6f7g45/",
  "7b7f99fbfdffffffff5d5fdfcdfbffffffb9f9d9ffff7effffffdd4g17/7f7g61/df5f7dg26/7ffdg128/c",
  "cf8ffffffff6ffeff6g42/df9fffff9ffffffffccfcffcdf9g15/afeffffffff5dff9g14/bg21/9fbg26/9",
  "1g16/dfffdfffffff93fbffffffffbfffff93fbg122/"]

/-- Packed bitset 77 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask77 : Nat := sunMask% [
  "g12/bf3fffffbg30/ef8g13/dfff9ffffffffeeffdffefd99cg15/bffefffb3g123/9fbg17/bg41/9fffbg",
  "17/9f9effff9g14/effbefbg258/bffffef7g17/9g11/bfffafffffffffdffbg40/ebffcg10/effeffffff",
  "ffbg36/bg10/bbg28/ag12/efffffbfffffbg41/bffffdffdg17/9g26/cg18/bf8ff7fffbfeafbg39/bfbf",
  "ffbf9g32/eefbg15/bffffffffbb7bffbfbg35/dg12/cg11/dg17/efeg26/3ef9g179/effffffffbffbg14",
  "/efffbfbfffffag71/bg17/bg23/9g23/7fffff3g15/bfaaffffag24/bfbf9fdg10/bffbfffbg10/effe9f",
  "9cfbfbbg12/afffffcfcbbbfffffeeg10/7g38/effffffff7g18/eg28/7fffff7g125/cfffffffffbg31/d",
  "ff9g18/bg17/bfeffb9g17/bffff9bffffffffdfcg11/ef7eg16/dg27/dfdfdg14/dfedfdddg42/3g34/9f",
  "ffbffffffff3ffffdfffdg14/bffbg44/7g34/dg16/dg43/7ffdg20/afffffag17/dfffffbbfffbf8f8fff",
  "fffff9ffbbffbfbg12/9fccffdfdg18/cfdbfbfffff8cf8ffffffff6fffff6g42/df9fff9fbffffffffeef",
  "eff8df9ffeg12/afeff7ffbff7fff9g18/7g17/bfbg11/bfdg12/95g16/dfffffddg16/bffbg128/"]

/-- Packed bitset 78 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask78 : Nat := sunMask% [
  "g14/3fffffbe2g26/9fe98fffffffddg17/8ecffffe5df98fag11/3effff1ff93g125/9ag10/bffbffbg18",
  "/bg11/afag26/9fffff9ffffd9effff9bg15/ddffeg123/cfcg11/bg29/9f9fef8fffffff9fdfdg15/cfcf",
  "ffffbfffffffffdfffbfefefffffff1fdffffddfdffffffff6fefffee6g14/d7fdfffdffdg13/dfd5g15/c",
  "dfdffcf4df7feeg16/ddff57ffdffefaaffffffffaf6fffafag14/bbfbg21/bg17/efffffefffffafaffbb",
  "g16/3affeg16/bg22/bbfffdffdg15/939g14/dd5dffffffff49bff77bg11/bd9ff7bfeffefeag38/bffbf",
  "fffd9g26/df5dffaf6bfffffff39f5ffbg11/11ffdg278/bfdg11/dcfffffffbbfd9g14/efffffbfdfffaf",
  "effbbg20/dg14/bfffffff3g14/7ff1fffbg17/9f9g15/dfdfff9f3ffffffff59f1fffffffff7ffff51fff",
  "ffcaafffffffffaaafffaaeg15/9f9ffffbf9f9f9f9ffffffffbfbbg14/8a8dff9c89fbbaeff9b9bffbfbb",
  "fffb999fbabffffeeeg32/77e6g12/effffffff7f7g16/e6g10/eefff7f7fffffffff7f7fff6ffeffffbff",
  "fffffffefefffffeg14/ddg22/9dfdg17/afffcfdffbffafffdfdg14/9dfffffcfeg11/abffffbg24/bg14",
  "/df99g16/edffeffbffcg20/9ffeffffffbfafffffffffa2afffabg14/7fbag20/bg25/efff3fbbff3fb3g",
  "14/bfbg16/3b3bg31/9f9b9fffffffb3b3bg14/bb7fffbd9bfffffff9b99ffbfb3ffffffffdbffdg14/7f7",
  "fff7g28/dfdg28/dd7dg26/7d7g21/afbfffeeeg14/b9f9fffbbfffff8f8fffffffb9fdbg20/dcdfffdfff",
  "fbbfbffbfebefffddffffdfcff8cf8ffffffff6fffff6eg41/df9g14/88fcff8df9ffefffffbffffffafef",
  "f7ff9ff5dfffffceg11/effffbbg14/3faeg10/8f9g27/afeffffeff5fcfff3f9g11/bbbf3f9fdg120/"]

/-- Packed bitset 79 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask79 : Nat := sunMask% [
  "g14/7fffffbf7g26/9fef8g26/eefffffe5df9cg19/5ffb3g125/beg16/bg65/9fffffdg152/cg41/bf9fe",
  "f8fffffff9fdfdg15/efeg21/efefffffff3g41/dg23/dfdg47/dfff7ffffffeffaffffffffaf7fffag41/",
  "bg17/eg11/affffbg17/3fffeg39/bg25/9g26/cg18/bddff7bfeffeffag38/bffbffffd9g28/7fffag10/",
  "3ff5g14/33g296/efffffffbbffbg14/efffffbfffffaffffbg44/7g17/dfffbg17/bg23/9f7g11/5fffff",
  "ffff7fffff3ffffffag10/aeffffag24/bfbf9f9g10/bffbg20/9cddfbbffff9f9fffffbfffffdddfbbbff",
  "ffeeg35/eg13/effffffff7f7g16/e7g17/7fffffffff7f7fff7g125/cg44/bg38/eg26/dg11/eg10/7eg7",
  "3/7fffff7ff7g33/3g34/9f9f9fffffffb3bfbg16/7fffbdfffffffff9f9dfffff7fffffffffbg17/7f7g3",
  "2/dg32/7g27/7f7g21/afffffeg17/dfdfffbbfffff8f8fffffffb9fdbg20/dcdfffdg18/ddfffffffff8e",
  "f8ffffffff6fffff6g42/df9g14/eefeff8dfdffeg12/afeff7fffff7g40/bfbg11/9g39/5fffff3f9g11/",
  "bfff7g124/"]

/-- Packed bitset 80 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask80 : Nat := sunMask% [
  "g14/7fffffff7g29/d9g26/dfdfffff5dffdg13/7fffff5fff7g126/eg13/bg33/efeg26/dfffffdffffdd",
  "eg21/ddg126/cfcg41/9g15/dfdg15/cfcfffffbfffffffffdfffbfefeg14/ddg10/7fffffff7g57/cdg11",
  "/eg22/7g162/bffffdffdg17/9g26/cbg18/d9ff7fffffeffbg41/bffffd9g26/df5dffff7bfffffff3ff5",
  "g14/9dg323/eg11/eg49/7g41/dg17/dfffff7g26/5g18/eaffffeg24/bfff9f9g28/cadfffdddffbfafff",
  "9f9fffffbffffffdffbeg260/bg29/bg17/bg23/bg23/bffeffffffffeg10/7eg79/7ff7g33/7b7g32/9f9",
  "f9ffffffff7b7g16/b7ffffdfbfffffff9f9dffbfb7ffffffffdg18/7f7fff7g59/df7dg26/7g131/ccf8f",
  "fffffff6fffff6g42/df9g14/c8fcffddf9g15/afeffffffff5dg242/"]

/-- Packed bitset 81 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask81 : Nat := sunMask% [
  "g22/7g30/9g28/dfffff5dg16/7fffffdg130/eg35/bg11/efeg39/efffffbg19/eg123/cfcg41/9g13/bf",
  "dfdg15/cfcg15/dfffbfefeg15/dfdg15/eg59/dfdfffffdfffeg30/eag10/6fffffeg14/bg56/effbg17/",
  "7g43/bg23/bf9g27/bfff7fbg19/effffeag41/bffffd9g28/5dffff7g11/5g311/dcg10/ddg22/dfffffe",
  "g47/7g17/7g23/dg17/dg14/5ff5g14/7fffffffeeg11/effffaeg22/bfff9f9g45/9f9fffbfbfffff9dg1",
  "43/efffffeg38/9ffdg17/eg11/efffffdg36/bg29/bg17/bg59/eg10/6efffag17/bg21/bg31/bfff3fb7",
  "g35/7g32/9f9f9fffffffbfb7bg15/b7g14/9f9dffbfb7g29/7g34/dg29/d7g28/dg131/cf8g15/eg41/df",
  "9g15/8fcfffdfdg15/afeg252/"]

/-- Packed bitset 82 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask82 : Nat := sunMask% [
  "g14/7fffffbf3g30/cg34/5dffcg19/9g129/9g17/bg65/9fffffdg194/dfffffdg11/dg68/6g46/dg27/d",
  "g32/effeffffffffaf7fffafbg39/bg29/bfbg20/7g44/bg23/bdg26/cfbg24/effeffeg38/bffffffffdg",
  "32/bg311/bg14/eg38/ag41/bfffffff3g17/bg21/bfbg21/bg13/1fffffffff7g23/afffffag17/bg10/d",
  "g12/bg23/bg10/dg12/bfddffffffffeg59/7f7g17/7g17/7fffffffff7g131/eg122/eg10/7eg82/7g33/",
  "7g37/bdffffffff7fbg17/7g14/dff9fffff7g27/7f7g65/7g27/7g131/bffeffffffff7fffff7g62/effb",
  "g20/eg103/dfffff7g17/7g124/"]

/-- Packed bitset 83 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask83 : Nat := sunMask% [
  "g14/7ffeffbe3g11/3g14/dfefcffffffff1f3dfdffbdg15/e75fdcg18/e15g128/beg16/bg30/eg10/9g2",
  "3/9effffdg17/bffffffefffffbg12/7ff77fbg11/7ffffbg11/bg10/7g19/7g11/bg16/bbg12/dfffffff",
  "ffeg15/7fefffffefffffff7fdfefdfffffffdfffdf5fff5g11/7fffff7fdg13/efffffffff7feg19/efff",
  "ag15/dfbfffffff5fffffefffffffdf9g19/7fffef7g15/bf6fff8fff7fff6ffeeeeffffffffaf6fffaaaf",
  "fffffff7ea2fffffffffbbfffffabfffffffffbbfff7ffa7g11/7ffeeffffafag10/efefffb37f7fef6g22",
  "/2fffffffffeb2ffffbag21/5fbdg16/77ffffffffcfbg16/b9cfffbf6ffeffeg38/bff7fffffdg29/7ffa",
  "ffff59g14/7fffffff7fff7ffffddg14/6f6g10/e7fffdefffffff7fffffcfffffffffdffffff65g11/6g2",
  "1/effffffdcfffff6ffbg17/aaeg15/bfffffbbfffffabg16/bbg11/6fff2ff7ffffeg10/ef6g31/7bg10/",
  "7efefffbg14/effffffffbffff7g15/effffffffafeg12/eg26/bfbfffff2fffffffffbfafffff8fffbfff",
  "ffffbfffffffff3fbg17/efff9fag21/3g12/acefffffffffeefffff7g22/bf7fdfeg12/7ffffbe7g15/quadGeo5R10PosY_c4",
  "5fdffeg10/afefff95cfffbf6ffefefffffffff7f7g23/eg21/7f7fffff6g11/6g11/eg11/77ff7f7g129/",
  "cfcg11/eeg64/efffeg32/eg19/7g14/6ffdffcg24/df5ff5g16/dfdf5g42/3g23/bbg11/bbdffffffff3b",
  "bffdfb9dg10/7fffbd9dg17/7g14/dg11/7f7g14/7g17/dg20/7g11/7g27/7f7g21/afbfffaeefffffffff",
  "afafffdfdffffbfffffafcffffffff9f9ffff98dg14/dc9fffcfag11/bffffcddffffffffaefeffffffff6",
  "fffff6eg11/ag13/7g21/bf7g11/6ffafffffag12/afeff3ff6fffafefffeg12/bff7fbg11/abffffbg11/",
  "efeg13/5fdb7g16/bff5g19/8bff7fff7g120/"]

/-- Packed bitset 84 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask84 : Nat := sunMask% [
  "g14/7g38/dffffffffbffffdfffdg17/5fdg21/5g146/bg71/dg17/bg12/bg35/bg11/bg73/dg25/7g15/7",
  "fffffdg13/7fff5g17/7g67/dfbfffffff7g15/bg19/7fffff7g15/bf7g26/bfffffbg10/7g19/bg10/bbf",
  "ffffff7g11/7ffffffffbg20/7g173/7fffffdg29/7g23/7g17/dg14/7g17/dg14/dg68/bg41/bbfffffbg",
  "17/bg16/3g53/bg41/bg71/bg17/bg11/bg17/3g23/9g23/3g12/bg41/bf7fdg21/7g15/df5fdg13/bffff",
  "fffdg20/7g92/7ff7g131/dg136/7g47/7g23/7g42/3g47/3ffffffffdg14/bffdg17/7g43/7g17/dg60/7",
  "g23/bfffffbg11/bfffffdffffffbg16/bffffffbg17/dffffdg29/bg11/7g18/bg35/bf7g11/7ffbfffff",
  "bg12/bffff3ff7g25/7g13/bfffffbg27/5fff7g19/5g148/"]

/-- Packed bitset 85 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask85 : Nat := sunMask% [
  "g14/7fffffbf3g28/efcg33/e7dfdcg18/e1g147/bg66/effffdg17/bg12/bg12/7ff7g19/bg11/bg30/7g",
  "11/bg16/bg13/dg43/dfefdfffffffdfffdg25/dg13/efffffffff7g41/dg23/dfdg47/cg22/af7fffafbg",
  "21/bbfffffbbfffffffffbbg22/efffffafbg16/b3ffffffeg39/bbg23/bdg16/7fffffffffcfbg16/bdcf",
  "ffbfeffeffeg38/bffffffffdg32/ag28/7g67/dg48/dg180/effffffffbg29/ag14/eg26/bfffffff3g17",
  "/bfffbg17/bfbg21/9fbg21/3g12/afefffffffffeg29/bfffdg37/cfdg15/afffffdfcfffbffffeg79/7g",
  "27/7f7g129/cg14/eg68/eg32/eg19/7g71/7g42/3g37/bfffffffff3fbg17/7fffbf9dg32/dg11/7f7g32",
  "/dg32/7g27/7f7g21/afbfffag17/dffffffbg16/9f9g21/dcdfffdg13/bffffcdfffffffffaefefffffff",
  "f6fffff6g62/effafffffag12/afeff3g25/bff7g19/bg51/5g19/bbg127/"]

/-- Packed bitset 86 in the quad geo5r10pos y certificate. -/
noncomputable def certificateQuadGeo5R10PosYMask86 : Nat := sunMask% [
  "g14/7fffffff3g26/dfffcffffffff7g25/7dfdcg19/1g129/bg17/bg65/9fffffdg43/7fff7fbg59/7g11",
  "/bg78/dg103/dfffffffffdg67/7ffffffeg11/af7fffafbg21/bg17/bg29/afbg20/7g44/bg23/bg17/7f",
  "ffffffffcfbg17/ddfffffeffeffeg38/bffffffffdg32/bg293/bg17/bg14/effffffffbg29/ag14/eg26",
  "/bfffffff3g17/9g11/bfffffffffbfbg21/bfbg21/3g58/dg38/ddg22/ddffffffffeg79/7g27/7f7g129",
  "/cg208/7g42/3g23/bg13/bdffffffff3fbg17/7fffbfbdg44/7f7g65/7g27/7g23/bfbg21/dfdg12/dfff",
  "fffffbfbg21/df9fffdg13/bfffffdg218/5g23/7g124/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R10PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R10PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R10PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R10PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R10PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R10PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R10PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R10PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R10PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R10PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R10PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R10PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R10PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R10PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R10PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R10PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R10PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R10PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R10PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R10PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R10PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R10PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R10PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R10PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R10PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R10PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R10PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R10PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R10PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R10PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R10PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R10PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R10PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R10PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R10PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R10PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R10PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R10PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R10PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R10PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R10PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R10PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R10PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R10PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R10PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R10PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R10PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R10PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R10PosYMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R10PosYMask49
private noncomputable def m48 : Nat := certificateQuadGeo5R10PosYMask50
private noncomputable def m49 : Nat := certificateQuadGeo5R10PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo5R10PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo5R10PosYMask53
private noncomputable def m52 : Nat := certificateQuadGeo5R10PosYMask54
private noncomputable def m53 : Nat := certificateQuadGeo5R10PosYMask55
private noncomputable def m54 : Nat := certificateQuadGeo5R10PosYMask56
private noncomputable def m55 : Nat := certificateQuadGeo5R10PosYMask57
private noncomputable def m56 : Nat := certificateQuadGeo5R10PosYMask58
private noncomputable def m57 : Nat := certificateQuadGeo5R10PosYMask59
private noncomputable def m58 : Nat := certificateQuadGeo5R10PosYMask60
private noncomputable def m59 : Nat := certificateQuadGeo5R10PosYMask61
private noncomputable def m60 : Nat := certificateQuadGeo5R10PosYMask62
private noncomputable def m61 : Nat := certificateQuadGeo5R10PosYMask63
private noncomputable def m62 : Nat := certificateQuadGeo5R10PosYMask64
private noncomputable def m63 : Nat := certificateQuadGeo5R10PosYMask65
private noncomputable def m64 : Nat := certificateQuadGeo5R10PosYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo5R10PosYMask67
private noncomputable def m65 : Nat := certificateQuadGeo5R10PosYMask68
private noncomputable def m66 : Nat := certificateQuadGeo5R10PosYMask69
private noncomputable def m67 : Nat := certificateQuadGeo5R10PosYMask70
private noncomputable def m68 : Nat := certificateQuadGeo5R10PosYMask71
private noncomputable def m69 : Nat := certificateQuadGeo5R10PosYMask72
private noncomputable def m70 : Nat := certificateQuadGeo5R10PosYMask73
private noncomputable def m71 : Nat := certificateQuadGeo5R10PosYMask74
private noncomputable def m72 : Nat := certificateQuadGeo5R10PosYMask75
private noncomputable def m73 : Nat := certificateQuadGeo5R10PosYMask76
private noncomputable def m74 : Nat := certificateQuadGeo5R10PosYMask77
private noncomputable def m75 : Nat := certificateQuadGeo5R10PosYMask78
private noncomputable def m76 : Nat := certificateQuadGeo5R10PosYMask79
private noncomputable def m77 : Nat := certificateQuadGeo5R10PosYMask80
private noncomputable def m78 : Nat := certificateQuadGeo5R10PosYMask81
private noncomputable def m79 : Nat := certificateQuadGeo5R10PosYMask82
private noncomputable def m80 : Nat := certificateQuadGeo5R10PosYMask83
private noncomputable def m81 : Nat := certificateQuadGeo5R10PosYMask84
private noncomputable def m82 : Nat := certificateQuadGeo5R10PosYMask85
private noncomputable def m83 : Nat := certificateQuadGeo5R10PosYMask86
private noncomputable def m84 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [33844, 18330, 180194, 7284, 23935, 74666, 18401, 139872, 63870, 88326, 63936, 159835, 24376,
    188218, 119877, 181414, 43075, 47447, 183668, 108076, 64104, 71523, 176229, 41313, 24037,
    83738, 180407, 121875, 78780, 35551, 8110, 205656, 200236, 140011, 176471, 29824, 78889,
    203804, 47543, 33656, 108129, 218278, 229661, 26312, 183685, 8567, 36346, 176509, 205985, 778,
    200328, 100669, 27759, 182505, 194831, 54641, 34014, 24477, 206432, 79020, 252514, 45789,
    48304, 203723, 71775, 274495, 69292, 94707, 69160, 204412, 76584, 73629, 100865, 43967, 71142,
    33943, 33576, 132805, 181065, 79139, 131643, 1255, 48387, 24222, 74695, 96156, 8597, 71135,
    142133, 1161, 48140, 106210, 8430, 83790, 69587, 88572, 24548, 28057, 94848, 36479, 43943,
    194385, 142155, 89019, 211899, 24278, 100703, 69074, 113726, 127184, 1673, 125799, 21299,
    132646, 113822, 71042, 109631, 9129, 49108, 204450, 48651, 111979, 36626, 101295, 20407,
    109903, 142177, 211237, 200502, 55226, 127470, 79379, 255738, 108292, 169754, 1754, 195681,
    250959, 55678, 246621, 112018, 119958, 168535, 223441, 184381, 161767, 212582, 255665, 10207,
    2463, 49148, 194986, 55309, 188984, 92641, 112233, 169639, 180575, 75309, 240748, 56576,
    195512, 21455, 214448, 75049, 169561, 258219, 118550, 189210, 29878, 80631, 89262, 145289,
    10976, 127771, 157053, 177445, 69919, 112344, 114637, 218341, 126909, 126504, 77679, 212355,
    34353, 41778, 44715, 28860, 114512, 184363, 86518, 98829, 21035, 41559, 58768, 187678, 11722,
    225377, 220461, 151840, 90402, 12872, 109407, 79785, 182437, 101593, 135935, 165284, 65742,
    113249, 152279, 198330, 86205, 12091, 56334, 114302, 95040, 89904, 11126, 155643, 77568,
    58636, 119380, 96471, 3434, 12340, 140281, 21766, 72604, 49692, 177164, 41737, 181757, 42647,
    72632, 30041, 11419, 66836, 65977, 127270, 66856, 25419, 257405, 114713, 192842, 69954, 58280,
    42898, 58347, 120106, 136165, 72753, 247936, 85280, 218435, 187737, 31777, 114550, 216662,
    203881, 238662, 129295, 70157, 102565, 118611, 80210, 28893, 150521, 97069, 144375, 171551,
    214925, 66148, 127942, 72813, 119781, 121074, 31978, 129316, 25644, 66171, 190742, 107749,
    222179, 12018, 11005, 28518, 89426, 10317, 30949, 215183, 136817, 175894, 93027, 164893,
    184414, 11508, 25485, 102515, 12684, 142234, 226773, 108394, 107062, 101899, 57629, 95419,
    60135, 133436, 291236, 191466, 14574, 110232, 123662, 275598, 25777, 109270, 280245, 107162,
    14602, 247689, 60291, 119685, 178337, 73921, 272850, 242911, 25829, 285399, 253049, 120760,
    121624, 134136, 14922, 218687, 116025, 158253, 236164, 126522, 249354, 51621, 256627, 198566,
    250024, 194531, 270839, 130509, 178533, 108741, 290760, 213254, 22930, 216015, 287020, 39284,
    231880, 158329, 61086, 263047, 130648, 15204, 133740, 67763, 249453, 27043, 271617, 282638,
    196636, 15362, 219589, 266360, 81960, 238092, 5981, 277987, 116480, 185979, 276260, 188884,
    191729, 259248, 224626, 27061, 175729, 224656, 147251, 121278, 23156, 270445, 124415, 164029,
    186128, 215891, 124474, 285105, 116609, 279657, 202449, 126791, 227791, 162702, 232174,
    257764, 284549, 232577, 160805, 104418, 208732, 254000, 16241, 284170, 179052, 280835, 186368,
    143519, 238377, 255200, 179071, 287052, 251610, 259311, 133595, 45217, 117037, 141437, 61925,
    291259, 186413, 62009, 275336, 62025, 75930, 62044, 68157, 124808, 119661, 226394, 202766,
    186539, 190082, 189062, 62222, 155252, 275363, 127438, 209026, 217846, 289892, 124966]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [68301, 258873, 233577, 202888, 40387, 255956, 120787, 117339, 285226, 193937, 82930, 71440,
    117413, 230637, 245909, 247913, 87277, 117462, 202994, 155308, 52974, 287081, 29396, 53054,
    203046, 148393, 174541, 186864, 91944, 218844, 259576, 125514, 42776, 203370, 291880, 258179,
    274584, 203386, 159578, 250927, 267888, 287970, 282042, 188162, 209648, 148947, 18055, 230835,
    95859, 18067, 274615, 142095, 109382, 112772, 209749, 159684, 203543, 98561, 171421, 41183,
    118237, 63749, 203595, 46994, 287152]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26150, 63812, 23947, 68829, 47251, 7314, 43513, 68776, 35924, 29625, 204271, 53869, 7396,
    68906, 71518, 96000, 214246, 212312, 85130, 33196, 63982, 74036, 64198, 84614, 317, 18572,
    53897, 189637, 7499, 47467, 180277, 118272, 68887, 43709, 180240, 92409, 100501, 120565, 279,
    85566, 106063, 18931, 18786, 18801, 54107, 43652, 119895, 139863, 132934, 92467, 46488,
    134972, 88102, 171438, 225913, 121543, 253804, 18699, 181100, 112151, 29752, 180352, 200366,
    33926, 85505, 150243, 77034, 151664, 73747, 88034, 53990, 64906, 8443, 92612, 135053, 100832,
    274465, 120583, 29724, 85155, 128535, 106603, 30411, 140414, 1295, 54026, 30530, 76773, 43993,
    1357, 19300, 2197, 66360, 10062, 145053, 34256, 120507, 101378, 210644, 88599, 109228, 48163,
    77161, 108246, 100794, 190258, 48368, 964, 8539, 181571, 120819, 151892, 10120, 127505, 25182,
    161537, 211593, 1841, 56684, 101240, 120601, 111291, 36968, 1942, 140206, 9751, 9326, 65664,
    55743, 248017, 33020, 200727, 195720, 205239, 154772, 90112, 42674, 30523, 57261, 80551,
    11550, 21010, 145220, 36815, 223539, 33346, 94505, 57606, 69611, 192633, 109872, 113495, 1054,
    221995, 194851, 227092, 142785, 101020, 56025, 9563, 19953, 136792, 198225, 195609, 27967,
    187577, 164245, 20053, 76344, 212339, 85916, 37096, 48825, 174939, 169761, 12049, 102764,
    107901, 101689, 20718, 77536, 163848, 125879, 214479, 274518, 57841, 56344, 270694, 180593,
    106885, 20784, 3466, 102317, 127795, 11314, 212676, 50835, 90086, 228593, 129052, 26851,
    129259, 3703, 2897, 72679, 235288, 83902, 70081, 173467, 66990, 102950, 77791, 86141, 57555,
    119774, 142437, 222912, 103119, 243459, 284711, 113417, 283581, 78062, 115777, 146697, 121107,
    123862, 120177, 210279, 111762, 245046, 231098, 249388, 291288, 197874, 78625, 133517, 246911,
    233419, 143397, 78220, 39603, 88647, 147292, 162586, 104055, 292066, 16113, 165187, 132482,
    6862, 40105, 143668, 138605, 229098, 35039, 159011, 138896, 217880, 244666, 148273, 267701,
    276252, 198426, 118120, 95847, 40963, 105587, 245775]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [47244, 76, 24027, 63912, 35918, 36000, 100446, 27463, 74099, 18910, 134365, 18884, 142310,
    108170, 200253, 87312, 24962, 192649, 111931, 141833, 47726, 65543, 242070, 149376, 24792,
    101651, 21830, 65936, 86146, 45676, 31400, 100909, 252656, 19246, 57696, 190709, 76869,
    188812, 112173, 187554, 145093, 79815, 32898, 77522, 21542, 181735, 121558, 84035, 79978,
    173162, 37825, 58691, 96553, 4218, 102901, 114736, 245880, 193020, 250598, 284256, 289703,
    62104, 88686, 143944]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R10.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo5R10PosY_c4` for the quad geo5r10pos y case. -/
noncomputable def quadGeo5R10PosY_c4 : List Nat :=
  [47231, 76, 23977, 26129, 24027, 42355, 36000, 181055, 100706, 134365, 63912, 78731, 142310,
    106541, 71854, 29971, 108170, 24628, 24183, 200253, 134503, 7485, 200066, 192649, 47726, 696,
    206416, 168506, 128786, 242070, 101975, 28918, 31400, 76282, 188812, 182469, 84765, 77522,
    121558, 84035, 79978, 246796, 241706, 138330, 179283, 287199, 239528]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 8, 5) (1, 0, 1) quadGeo5R10PosY_c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [47231, 76, 47278, 26129, 23957, 42355, 74099, 127069, 463, 142310, 30792, 71854, 63912, 205926,
    176480, 200253, 108170, 47015, 63959, 24962, 25012, 26545, 134994, 242070, 128840, 84035,
    92657, 100909, 141833, 85770, 168506, 149376, 112173, 56126, 206715, 10805, 101975, 77522,
    181735, 125859, 96313, 37825, 157039, 114736, 51533, 104002, 158804, 232512, 239528]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [47231, 47244, 76, 47278, 26129, 33505, 190395, 100446, 74099, 127069, 27463, 463, 18884,
    142310, 87312, 47015, 63959, 24962, 26545, 182971, 19246, 85770, 108170, 101651, 152256,
    25012, 140104, 100909, 141833, 168506, 228591, 27911, 65543, 242070, 149376, 76869, 135784,
    206715, 198252, 79815, 181735, 96313, 44533, 177134, 37825, 58691, 114736, 178229, 193020,
    107295, 104002, 276688, 107408, 143944]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47231, 26129, 23977, 68829, 24027, 42355, 47251, 43513, 78308, 68776, 29625, 53869, 7396,
    96000, 214246, 204271, 53906, 212312, 70711, 181055, 74036, 71518, 18572, 118272, 18481,
    88034, 176268, 53897, 205926, 189637, 200066, 64198, 24159, 212162, 92467, 35420, 54518,
    200253, 121543, 45693, 24183, 30793, 29971, 73747, 100706, 139821, 71854, 64524, 18786, 53990,
    48037, 206018, 100832, 168506, 24628, 113707, 77034, 64404, 151664, 76282, 274479, 85778,
    31172, 112147, 76773, 47726, 46809, 34410, 21188, 70799, 29724, 71579, 190258, 43993, 1357,
    964, 19300, 85155, 106603, 120583, 66397, 157039, 64130, 64906, 25012, 54800, 85922, 108246,
    66360, 128786, 226009, 231228, 238635, 25182, 101240, 120601, 111291, 27967, 101975, 1942,
    9728, 182469, 9326, 248017, 144333, 206651, 84778, 77522, 101691, 195720, 109228, 90035, 3466,
    127795, 11314, 25546, 94505, 57606, 136753, 31593, 222912, 69611, 193984, 92657, 26731, 54995,
    109872, 101020, 9563, 56656, 239817, 108570, 9164, 113751, 113771, 195609, 55743, 25238,
    48802, 176593, 37096, 199937, 169795, 263831, 69486, 12049, 163848, 84035, 214479, 274518,
    56886, 56344, 180593, 106885, 37253, 135997, 93946, 102313, 58714, 50835, 31955, 96958,
    161906, 70081, 66990, 36815, 13109, 111487, 119774, 243448, 238982, 103119, 123862, 185612,
    51558, 15014, 287451, 167168, 78625, 118922, 153382, 226249, 126757, 187853, 143397, 226276,
    232131, 221439, 241706, 147536, 124498, 273890, 198641, 138330, 217636, 158804, 232602,
    229098, 40382, 179283, 138896, 133114, 287199, 33471, 117572, 68605, 154308, 118122, 95847,
    274364, 63658, 141760]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [63912, 63982, 68906, 253804, 126834, 85505, 18825, 134365, 88102, 180240, 150243, 54354, 69217,
    78731, 100501, 85566, 7664, 1295, 182997, 1398, 696, 10062, 43709, 100923, 8442, 31400,
    180459, 192649, 46836, 206416, 20472, 187554, 88597, 205239, 100308, 207026, 28918, 77445,
    192633, 106541, 88862, 19392, 109164, 120507, 198225, 94825, 174939, 107901, 212676, 223539,
    85051, 214491, 86141, 256580, 284711, 126740, 185345, 115777, 207886, 188415, 246796, 227610,
    174008, 238296, 147292, 165187, 104385, 45248, 284178, 292920, 217880, 244666, 276252, 244429]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [35379, 33182, 63912, 53949, 253804, 126834, 180265, 85505, 18825, 134365, 180240, 24087, 78749,
    54354, 78753, 43709, 18883, 53965, 76801, 64482, 183270, 8660, 70899, 8442, 1295, 180459,
    8451, 1398, 46836, 206416, 44139, 140144, 94825, 88597, 207026, 78731, 24531, 106541, 223113,
    19392, 69648, 133668, 200661, 159930, 134368, 109164, 187554, 56624, 9117, 26518, 206715,
    198225, 100308, 49727, 90278, 214491, 46160, 56505, 86141, 226739, 12823, 31816, 189565,
    256580, 126740, 188415, 227610, 39554, 227683, 249509, 165187, 104385, 284178, 215448, 160304,
    187282]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [35379, 47278, 63959, 126834, 113464, 180265, 7516, 78749, 78753, 30411, 18825, 31364, 18883,
    182997, 76801, 463, 242801, 206416, 54354, 8442, 100794, 46836, 183270, 20472, 140144, 56505,
    10575, 12823, 78731, 70899, 48852, 48163, 7695, 106541, 223113, 19392, 183948, 36896, 187554,
    206715, 44193, 80306, 28473, 237262, 216154, 107901, 100308, 49727, 31816, 188415, 227647,
    249509, 232512, 215448, 143806, 160304, 204360, 174527]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [47278, 63982, 63912, 63959, 253804, 47015, 119895, 113464, 85505, 47504, 180240, 100501,
    150243, 76801, 88102, 35924, 85566, 30411, 18883, 7664, 1295, 182997, 43709, 100923, 77445,
    26545, 463, 227052, 88599, 70899, 48852, 48163, 192633, 100794, 183270, 194851, 151892, 36896,
    20472, 140144, 120507, 206715, 198225, 94825, 174939, 46946, 28473, 216154, 107901, 125859,
    42587, 173467, 145220, 86141, 11745, 51022, 51533, 253105, 147292, 246971, 165187, 159011,
    232512, 160306, 217880, 276252, 244429]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [47231, 26129, 23977, 42355, 47251, 43513, 47278, 68776, 142105, 74833, 214246, 63959, 70711,
    74036, 41244, 127069, 92409, 47015, 205926, 113468, 30411, 85566, 77034, 77001, 88102, 35420,
    74090, 8922, 183921, 150243, 34410, 206018, 100732, 71854, 43625, 47504, 66204, 100706,
    119895, 463, 30793, 134994, 76282, 85836, 168522, 183270, 43993, 142355, 100832, 227052,
    65426, 106095, 168506, 18786, 48852, 48163, 31172, 45693, 919, 182997, 8884, 193984, 25012,
    26708, 100792, 113707, 64404, 76801, 48368, 66360, 21293, 55251, 36896, 25182, 56025, 56164,
    34236, 248017, 79928, 242083, 70081, 157039, 189919, 95367, 68937, 70885, 100923, 26545,
    71579, 54995, 112147, 187693, 231228, 151892, 49841, 3156, 3252, 10805, 28393, 65664, 46954,
    199937, 263831, 251022, 219278, 216154, 125859, 77536, 84035, 129178, 86426, 50835, 235553,
    41801, 220347, 238012, 119770, 57606, 222912, 108246, 70974, 27391, 206685, 27926, 119942,
    181694, 200690, 140144, 128840, 65612, 206715, 111289, 27967, 109664, 164245, 256057, 76344,
    80306, 25254, 28473, 75156, 77522, 69486, 110012, 107901, 270694, 120062, 42587, 140787,
    97055, 57504, 42692, 222118, 118486, 243448, 238982, 60182, 51022, 190223, 183487, 202098,
    231831, 51533, 285880, 218725, 227643, 15344, 130734, 103714, 39530, 283642, 227707, 279462,
    126270, 104002, 234313, 112565, 165750, 208512, 221439, 202418, 251529, 246971, 16113, 273890,
    282866, 252715, 283786, 158804, 232602, 218965, 124909, 212131, 158949, 217813, 117260,
    148114, 186603, 138933, 232512, 228229, 215448, 160306, 204360, 195191, 33471, 117572, 148273,
    117605, 263325, 244421, 187307, 118122, 187387, 63658, 283397, 141762]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [76, 35924, 7396, 63888, 23957, 76760, 212312, 63982, 96000, 68829, 18572, 53897, 78340, 189637,
    71518, 200066, 43652, 78308, 18883, 176268, 8443, 121543, 92467, 64906, 54518, 274465, 85505,
    53869, 88034, 18481, 76773, 19300, 182971, 85778, 183185, 53990, 54388, 24962, 1357, 139821,
    151664, 69611, 21188, 29724, 48037, 85155, 101020, 195551, 99272, 77445, 77161, 26731, 109872,
    85770, 194851, 226009, 9563, 56656, 56126, 198225, 195609, 101975, 55743, 74477, 176593,
    37096, 181735, 169816, 96313, 90035, 3466, 37825, 11314, 90086, 173467, 155407, 178229,
    181953, 123862, 167168, 78625, 246911, 126757, 51811, 232131, 32319, 138330, 269313, 159011,
    179283, 209151, 217880, 154308, 92211, 95847]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [7396, 23957, 24159, 18572, 53897, 68829, 189637, 200066, 176268, 7516, 96000, 71518, 18481,
    78308, 78749, 35982, 29971, 78753, 18883, 54518, 121543, 29625, 8442, 18825, 64906, 246001,
    274479, 53869, 70791, 171446, 48037, 19392, 46809, 47784, 24962, 1357, 183948, 55689, 183373,
    109228, 181055, 54800, 7695, 77163, 29724, 88912, 223113, 215734, 85155, 101942, 119129,
    101378, 9164, 28460, 163848, 214479, 195720, 112979, 11314, 10575, 173339, 136753, 31593,
    66187, 108508, 88034, 64130, 69611, 70899, 92657, 26731, 183757, 48280, 106533, 64913, 156679,
    128786, 226009, 187554, 9563, 56656, 239817, 101240, 101975, 44193, 182469, 55743, 37096,
    237262, 75195, 92747, 86373, 3466, 49727, 25546, 102930, 77771, 184600, 187755, 130205,
    188415, 213143, 15014, 167168, 78625, 118922, 246911, 126757, 107986, 191817, 232131, 241706,
    147588, 32319, 165038, 107338, 138330, 243756, 237920, 179283, 159141, 188683, 192255, 154308]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [18337, 47243, 63888, 78340, 188520, 53802, 204260, 203648, 78749, 78308, 78753, 139764, 18883,
    18825, 225913, 68828, 113477, 8443, 7516, 35982, 54145, 85505, 34029, 171446, 69271, 190428,
    696, 78815, 47784, 274479, 79035, 54388, 92657, 24962, 77163, 64738, 7695, 1021, 48024,
    223117, 215734, 109484, 85770, 101435, 226009, 79848, 194259, 109228, 112979, 226537, 10575,
    173339, 3900, 108508, 70899, 48146, 200207, 88912, 48280, 71916, 74935, 36647, 101020, 164856,
    2445, 44193, 182469, 206651, 96313, 4089, 11281, 120529, 49727, 25546, 80198, 77747, 184481,
    77771, 184600, 188415, 272871, 226227, 39656, 191817, 241573, 104079, 147588, 165038, 107338,
    243756, 204121, 271925, 283205, 240158, 237920, 52839, 206228, 284222, 286410]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [18337, 23947, 7322, 63888, 7396, 63910, 96000, 183185, 188520, 53802, 53897, 204260, 203648,
    78308, 188557, 78749, 139764, 189637, 142306, 63982, 68829, 43652, 8443, 18883, 64253, 54145,
    79035, 85505, 53869, 232906, 54516, 88034, 35982, 24962, 109484, 69132, 274465, 54388, 106207,
    189864, 29724, 48024, 100909, 215734, 85770, 106603, 101435, 9295, 194259, 92720, 10518,
    107778, 77161, 1021, 200207, 183757, 88912, 109872, 112915, 198225, 74477, 122634, 49434,
    96313, 122151, 99087, 25446, 219078, 77791, 184600, 22700, 25806, 178229, 185305, 181953,
    188415, 208272, 78625, 246911, 153397, 107986, 174152, 39656, 241573, 232131, 32319, 16167,
    243756, 269313, 261717, 209151, 217880, 267701, 284222, 154308, 198426, 95847]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [26129, 76, 68829, 47251, 7322, 47278, 23947, 63888, 35924, 23957, 33505, 63910, 53869, 7396,
    84614, 88034, 180277, 74036, 63982, 18699, 63959, 53897, 18801, 100501, 64178, 96000, 78720,
    47467, 47015, 46480, 85505, 41274, 127069, 30411, 18931, 43625, 190395, 142306, 88102, 43652,
    181464, 74099, 33926, 64864, 119895, 24962, 92612, 94339, 30792, 151664, 160615, 149218,
    228591, 189637, 54388, 8443, 26545, 121543, 206018, 182971, 180352, 54780, 274465, 88714,
    181092, 76773, 48368, 134994, 135053, 8922, 227052, 85566, 150243, 100909, 113161, 128535,
    25012, 135270, 214308, 463, 246000, 19246, 85770, 140414, 48163, 77161, 70800, 100792, 8884,
    65426, 168506, 106229, 149376, 55640, 10120, 34256, 10795, 9295, 76344, 27353, 189864, 190247,
    109872, 113491, 29752, 43993, 69655, 140104, 221995, 140508, 77341, 65543, 55536, 27926,
    76869, 65210, 140577, 56025, 128840, 101033, 56126, 189032, 206715, 198225, 113376, 140206,
    65664, 74477, 37096, 28473, 216154, 250207, 195736, 145826, 90206, 150460, 102864, 141968,
    41801, 266274, 57606, 114736, 27542, 192633, 1342, 100832, 190709, 101340, 120819, 151892,
    3156, 3252, 27967, 34202, 206615, 84001, 85916, 140229, 206519, 174939, 25254, 75157, 122634,
    69457, 263831, 69486, 181735, 49434, 107901, 94368, 96313, 175549, 20755, 145707, 127795,
    37825, 11314, 2711, 228592, 90126, 93100, 129258, 72679, 162118, 195551, 126078, 223539,
    127311, 238012, 102950, 96648, 77791, 11745, 4281, 204442, 222912, 99272, 256591, 182669,
    178229, 232722, 51022, 283581, 185305, 51533, 238413, 60805, 111762, 249388, 130698, 78625,
    246911, 153397, 193020, 174152, 39654, 104002, 162586, 221439, 276688, 246971, 32319, 138293,
    68111, 6862, 247673, 16560, 138605, 258494, 212131, 228798, 269313, 167561, 138933, 279185,
    232512, 228229, 270812, 243841, 217880, 33471, 244666, 108878, 93530, 148273, 213801, 274508,
    148791, 276252, 244421, 83458, 284222, 187307, 18020, 118120, 95847, 187387, 63658]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [47231, 63812, 47244, 43513, 18572, 212312, 29623, 68906, 68887, 33196, 54107, 92409, 27463,
    18884, 77001, 64253, 100446, 79055, 85130, 41399, 19300, 141833, 87312, 101651, 106063, 64906,
    92467, 200366, 108170, 20391, 109163, 120507, 37042, 206651, 11951, 122095, 53990, 24115,
    41388, 106207, 1295, 108246, 1357, 45498, 27911, 19908, 2197, 66360, 242070, 127505, 161537,
    135784, 211593, 65612, 1841, 144437, 187577, 164245, 20053, 55743, 152256, 200727, 190273,
    125879, 4237, 22656, 133444, 113417, 107295, 16113, 165187, 221682, 17879, 143944, 99717,
    245775, 283397]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [47231, 63812, 68776, 42355, 139718, 18572, 214246, 43513, 68906, 33196, 68887, 212312, 70711,
    92409, 27463, 54107, 205926, 53990, 64253, 183185, 64906, 19300, 77001, 225913, 87312, 71854,
    200366, 106063, 142355, 253804, 92467, 120507, 199937, 84035, 157039, 18786, 100446, 29724,
    1295, 108246, 1357, 66360, 49816, 119942, 127505, 9563, 195609, 164245, 20053, 55743, 248017,
    206651, 200727, 190273, 129178, 210938, 113417, 16113, 165187, 160306, 245775, 283397, 53631]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [47231, 45424, 42355, 68776, 139718, 188520, 109099, 92409, 203648, 126841, 70711, 188557,
    205926, 100985, 109484, 64253, 79055, 53802, 35966, 77001, 54145, 41244, 7516, 183185, 71854,
    106207, 76803, 49816, 128129, 152213, 199937, 106063, 851, 85923, 108246, 48024, 133829,
    101435, 36657, 66360, 48909, 55251, 65612, 112915, 149425, 9231, 164245, 20083, 140064,
    248017, 122095, 251022, 129178, 157039, 10518, 249857, 113417, 143316, 216253, 241573, 16113,
    160306, 204360, 283397, 263329]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [18364, 45424, 47244, 204496, 188520, 43598, 212312, 139718, 126841, 18884, 35966, 27463,
    109484, 54107, 70711, 47613, 18910, 79055, 53802, 100446, 41244, 33196, 369, 151454, 108170,
    68906, 35420, 203648, 7516, 87312, 135193, 24225, 24393, 46808, 92467, 27911, 149425, 1207,
    108120, 27426, 85923, 48024, 19908, 2197, 36657, 205248, 242070, 127505, 135784, 30910, 9563,
    128129, 140064, 101651, 211087, 190273, 238602, 4237, 165579, 152353, 201004, 10568, 145579,
    126107, 22656, 249857, 116352, 143322, 216253, 107295, 16113, 210440, 160306, 143944, 245775,
    283397, 263329]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [47231, 7284, 78308, 68785, 43511, 26129, 35859, 23977, 74666, 181055, 78749, 78753, 7516,
    24159, 205926, 77040, 121798, 64153, 210527, 64206, 74412, 176199, 27276, 18883, 18825, 47504,
    70662, 18786, 43577, 35420, 214246, 24037, 53949, 47447, 53965, 88750, 74672, 68878, 70711,
    64130, 47493, 70899, 24222, 71142, 113707, 106533, 112147, 48037, 111238, 64550, 109003,
    205648, 139951, 100763, 78955, 188240, 64306, 226951, 74090, 76282, 64738, 1141, 94848, 8062,
    74935, 109490, 30793, 79132, 64404, 223113, 1054, 19392, 24581, 142155, 7923, 92486, 214285,
    47031, 193400, 72102, 47784, 206018, 100732, 252518, 70974, 54995, 242801, 113604, 70752,
    149199, 237229, 183270, 200328, 194698, 169108, 85155, 29971, 205985, 168506, 100865, 33992,
    25012, 1357, 76801, 88572, 919, 135301, 70751, 183685, 107778, 140104, 43967, 19721, 7695,
    8442, 28057, 113495, 85922, 152170, 181649, 172596, 169754, 212544, 184381, 164856, 9631,
    79785, 78384, 1593, 36869, 85239, 122023, 45829, 55459, 27903, 156679, 109903, 66360, 226009,
    25182, 101020, 136406, 44152, 9164, 120613, 49148, 9728, 36727, 169561, 118550, 34236, 33022,
    184125, 176593, 37665, 28460, 251022, 125859, 109228, 21642, 89453, 25368, 42587, 169736,
    169228, 58308, 11532, 58347, 198336, 25601, 238660, 102565, 56505, 95413, 57655, 113878,
    171956, 98881, 69338, 128786, 25147, 231228, 240748, 238635, 30910, 44065, 128857, 111147,
    72378, 108570, 119148, 184084, 41677, 71073, 44193, 114226, 155388, 194410, 183373, 10302,
    89262, 77522, 169795, 96256, 79928, 240095, 96285, 95054, 129152, 132664, 65865, 89933, 28619,
    30639, 86291, 56961, 120529, 215169, 175894, 2686, 161734, 72560, 144348, 214364, 114818,
    79536, 203791, 152342, 97037, 70081, 21035, 102515, 31777, 189919, 72778, 34739, 77771, 10575,
    223566, 12823, 25644, 57698, 206685, 48945, 231032, 111289, 164247, 9232, 231419, 165466,
    89113, 84770, 65768, 11005, 84825, 92933, 31885, 25312, 205975, 50702, 50742, 131955, 50227,
    216641, 45561, 66730, 35673, 184414, 49727, 201086, 80172, 170068, 25546, 58388, 66056, 56463,
    86100, 13109, 156887, 204446, 232977, 66187, 108508, 133955, 171460, 172873, 88415, 102714,
    69486, 20718, 94368, 28518, 71214, 66623, 37688, 50286, 261070, 193561, 86273, 177067, 101720,
    86402, 95257, 49688, 20855, 76887, 90290, 184600, 248084, 291864, 267360, 215977, 195912,
    134631, 97128, 166611, 38122, 191047, 80859, 80867, 279498, 80908, 93320, 171571, 287280,
    115261, 268239, 260206, 195060, 128236, 4555, 284487, 212835, 214790, 250306, 241161, 90874,
    290147, 136995, 243290, 165610, 260253, 162382, 128266, 254423, 13691, 177765, 90960, 76654,
    286004, 184938, 168063, 287333, 81029, 252320, 172544, 260379, 123463, 238890, 5054, 32113,
    271533, 262229, 270305, 156474, 81263, 155809, 155836, 38784, 279412, 78043, 287675, 231660,
    176138, 196382, 173034, 284969, 289070, 287381, 233261, 86744, 266897, 123799, 130322, 199678,
    283314, 123834, 217326, 255078, 213143, 202089, 183487, 218664, 216472, 170949, 266230,
    183490, 256625, 110353, 141274, 133494, 15204, 155152, 267045, 279509, 272956, 81939, 290788,
    118922, 191708, 153382, 132385, 227683, 246270, 116537, 275289, 84429, 147251, 250061, 269269,
    124415, 52083, 256759, 221439, 275305, 126791, 217549, 237655, 147588, 215022, 279918, 270077,
    126590, 230314, 45142, 264685, 281601, 290087, 16003, 124577, 291389, 68056, 187951, 230361,
    186315, 252450, 264195, 238136, 291741, 164126]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [160807, 282866, 241764, 254000, 143519, 168763, 45217, 218965, 142072, 251718, 212135, 127438,
    82727, 238390, 16729, 186603, 199441, 275880, 153696, 236547, 293830, 240158, 237920, 105039,
    40382, 179283, 253955, 117413, 215448, 230637, 16956, 159141, 247913, 188683, 33471, 29396,
    105219, 30177, 117572, 71475, 35108, 221708, 214776, 159372, 253971, 245494, 165118, 214853,
    139193, 174669, 53468, 32651, 83388, 246435, 281306, 221877, 287520, 278789, 239659, 261979,
    187336, 228535, 53631, 203543, 154452, 203601, 29610]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [33844, 35379, 180194, 63868, 42355, 26178, 23935, 180265, 68776, 18572, 29625, 159835, 176268,
    7396, 188218, 29697, 47390, 126834, 78731, 189637, 151605, 100627, 71518, 64104, 472, 53851,
    35551, 151726, 78780, 69564, 33864, 24183, 100532, 113637, 92467, 64350, 541, 140011, 121543,
    83738, 69587, 78891, 246001, 74955, 54354, 176471, 46809, 64482, 19629, 73747, 194831, 206416,
    128709, 8660, 8567, 8206, 36479, 77032, 26312, 211899, 71579, 181065, 79147, 8220, 1398,
    96156, 132805, 46836, 76584, 192598, 47726, 182505, 183899, 151653, 274479, 27353, 34410,
    193984, 21188, 77163, 29724, 26731, 33943, 8451, 194385, 48387, 54658, 119129, 71888, 101975,
    101652, 127771, 64906, 74695, 31172, 64913, 190266, 43943, 69648, 89019, 83790, 29824, 200661,
    20407, 113742, 10731, 55226, 187554, 56624, 56023, 56656, 3252, 206715, 113751, 182469,
    248017, 29878, 74477, 237262, 198330, 93893, 94509, 222912, 70799, 45693, 108246, 145032,
    134368, 211237, 26518, 142551, 120601, 88579, 195609, 27967, 214448, 55743, 9762, 69810,
    144333, 244085, 163919, 11044, 84035, 195720, 56886, 114323, 80365, 168649, 49532, 89954,
    3332, 238218, 98989, 31908, 50343, 156960, 190840, 140281, 100308, 150773, 89528, 177164,
    50835, 26915, 136165, 31955, 247936, 187737, 70157, 42692, 226773, 226739, 136750, 90402,
    57606, 135603, 129316, 189565, 3941, 60135, 287204, 34827, 292404, 126740, 247689, 188415,
    244945, 247344, 175261, 78625, 271617, 39408, 286032, 185979, 126757, 143397, 27061, 271666,
    241640, 241706, 147536, 217530, 61656, 268736, 126346, 130922, 248566, 268489, 257755, 32297,
    104385, 196823, 292673, 198641, 138330, 82687, 147832, 232602, 23190, 74345, 68301, 138896,
    255956, 285226, 71440, 228245, 143806, 273945, 160304, 202994, 118091, 83564, 262027, 95859,
    63658, 141762, 149075, 203577]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [18330, 63792, 18346, 68829, 107637, 63912, 24027, 33182, 206310, 96000, 47251, 53906, 53869,
    119877, 53897, 73629, 204271, 85505, 74036, 48304, 151664, 33658, 100425, 54800, 88862, 964,
    74764, 183857, 188326, 113726, 48364, 19300, 120583, 9129, 161767, 56705, 222179, 102674,
    94836, 88597, 12096, 140033, 90278, 121586, 37558, 31816, 256580, 291236, 282535, 227610,
    51809, 138140, 241579, 249509, 124498, 68605]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [63792, 107637, 18346, 36002, 128602, 47304, 23957, 53906, 100493, 206310, 33182, 331, 43751,
    88032, 53887, 53897, 204271, 74036, 135324, 47819, 43043, 88862, 74764, 231448, 100425, 18708,
    54800, 113726, 126681, 200264, 47850, 8925, 167948, 183857, 1688, 161767, 58563, 88729, 48364,
    74972, 126865, 2215, 120583, 181309, 36695, 1942, 28405, 56705, 206745, 102674, 94836, 9854,
    201037, 154799, 220308, 140033, 90278, 197685, 71089, 80567, 184577, 121586, 37558, 3930,
    75057, 212275, 194524, 78077, 283610, 238303, 51809, 110455, 150965, 119317, 16055, 239734,
    168148, 17096]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [63792, 47278, 107637, 68828, 42346, 47243, 18346, 47304, 128602, 206310, 53887, 43751, 100493,
    48280, 7787, 73629, 31188, 215734, 18708, 74764, 69029, 100425, 183757, 100792, 198867,
    113726, 27391, 126865, 55036, 149209, 187693, 173339, 95367, 1270, 48364, 74972, 231448,
    20434, 242440, 194215, 65649, 28393, 273436, 46954, 201037, 140033, 160091, 121586, 37558,
    3930, 231678, 238303, 150965, 29196, 104002, 116858]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [18330, 47278, 68828, 24027, 96000, 23957, 63959, 47251, 53906, 71523, 73629, 53897, 74036,
    79020, 53869, 48304, 151664, 183921, 100425, 30411, 54800, 48280, 215734, 126865, 101942,
    163848, 183757, 73597, 131643, 113726, 1673, 200502, 161767, 101240, 1942, 222179, 46954,
    3466, 11314, 89561, 67052, 110910, 31593, 291236, 231678, 194524, 232131, 232174, 104418,
    107338, 6672, 117262, 271417, 68605]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [63792, 18346, 47243, 23884, 42346, 31141, 107637, 68828, 42365, 68776, 23935, 47304, 29625,
    26217, 18572, 128602, 33973, 46507, 206310, 29697, 36002, 189637, 176268, 134948, 41282,
    107683, 100493, 31190, 53887, 85534, 71518, 46836, 42392, 100425, 33864, 43751, 18708, 53851,
    126681, 135324, 200264, 79147, 88370, 172841, 35551, 246001, 46542, 231448, 88729, 8451,
    31358, 541, 176471, 78891, 46809, 113637, 73747, 8660, 65026, 29936, 134221, 7787, 151653,
    206416, 64482, 92467, 54409, 43943, 78369, 149209, 73629, 48364, 69648, 74972, 126865, 70996,
    121950, 44052, 71089, 198509, 37558, 54394, 1189, 54354, 8206, 36479, 33296, 8220, 96156,
    113197, 27391, 47726, 113742, 2254, 140570, 56624, 108551, 127589, 101975, 9762, 266672,
    237262, 50606, 201037, 93893, 127776, 71259, 140033, 95367, 211640, 3930, 189565, 34801,
    225418, 1270, 70799, 54825, 26731, 135391, 238622, 156639, 135422, 140458, 184174, 73776,
    94869, 101295, 200661, 134368, 20434, 56023, 3252, 88579, 172067, 28393, 28405, 182469,
    101652, 57797, 190632, 84035, 114323, 176187, 92756, 2564, 154799, 156794, 89355, 156960,
    26915, 31955, 90278, 46164, 151835, 99886, 226773, 173339, 78529, 226739, 151840, 75057, 3941,
    58563, 4476, 13466, 143181, 284672, 157885, 60135, 34827, 212275, 126740, 271594, 283610,
    231728, 291473, 238303, 27061, 150965, 104002, 241706, 191874, 61656, 268736, 191927, 213542,
    116858, 232225, 271948, 62266, 105085, 52823, 273945, 71467, 284217, 83564, 262027, 95859,
    63658, 94302, 141762]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [32756, 33844, 53906, 126834, 7396, 83738, 54058, 77163, 71579, 132805, 274465, 34410, 193984,
    64906, 1222, 76584, 119129, 161767, 56886, 108632, 31908, 160091, 80567, 110213, 248566,
    158925, 138960, 217880, 17096, 228514]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [32756, 18370, 24366, 126834, 69043, 32775, 27261, 54058, 7630, 27406, 111223, 64119, 47474,
    190247, 215734, 242714, 132782, 274465, 120805, 55383, 55392, 142587, 119886, 64906, 109858,
    1222, 171446, 131461, 220244, 96165, 114045, 24763, 49060, 239822, 161767, 128770, 79848,
    273631, 96594, 160091, 80567, 13255, 129920, 52169, 178984, 254054, 228514, 278662, 180153]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32756, 18370, 24366, 69043, 32775, 53930, 7630, 65420, 251091, 111223, 45657, 64119, 31165,
    106327, 77163, 190247, 215734, 242714, 132782, 45532, 220244, 239822, 119886, 69618, 109858,
    1222, 171446, 48280, 96165, 122203, 55392, 161759, 108533, 49060, 2445, 161367, 79848, 80198,
    119712, 180683, 220074, 52169, 245321, 171359]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [32756, 33844, 18370, 24366, 47278, 126834, 83738, 111223, 204695, 64119, 77163, 132807, 215734,
    274479, 2445, 34410, 193984, 71579, 48280, 239822, 194215, 161367, 79848, 57632, 158925,
    203577]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [32756, 63792, 78324, 18380, 23884, 47243, 42346, 31141, 35935, 68828, 47278, 24366, 42365,
    69043, 41282, 232907, 33973, 85534, 24115, 53930, 111223, 54145, 70982, 189637, 107683,
    118283, 132782, 64482, 73629, 128602, 31188, 54375, 100425, 251091, 126865, 187496, 53887,
    206306, 64104, 47932, 8451, 246001, 8660, 100493, 18708, 109858, 183757, 48280, 106095,
    149213, 31161, 77163, 69271, 190247, 21218, 69648, 27391, 45657, 127589, 37558, 27353, 70799,
    1189, 79147, 100792, 76782, 1333, 43943, 215734, 2003, 161759, 128990, 28122, 101032, 204695,
    194215, 20586, 79848, 34501, 160091, 151835, 184485, 3909, 211640, 65379, 189565, 34815, 1270,
    211891, 34428, 54354, 171446, 26731, 181065, 64913, 8220, 8231, 238622, 156639, 55392, 140466,
    128950, 79632, 34299, 189951, 239822, 242440, 88579, 168968, 83997, 20624, 101652, 20682,
    237262, 50606, 56830, 173198, 110012, 112961, 102057, 75195, 92739, 232538, 65852, 57857,
    176187, 66633, 2564, 57963, 70026, 80198, 44778, 22099, 173339, 190970, 170217, 90657, 216957,
    220074, 13450, 97340, 13466, 143181, 178116, 284064, 185279, 88509, 191817, 104079, 241640,
    116624, 174168, 271925, 247863, 144772, 40313, 270495, 16915, 126651, 62497, 83421, 171359,
    63523, 183728, 291187, 94302, 183327]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [107637, 23935, 68776, 18346, 113477, 83738, 18572, 63959, 42392, 172841, 225942, 43533, 26217,
    135324, 46836, 46809, 70996, 231448, 29697, 71579, 33939, 78891, 215481, 121950, 71089, 3930,
    225418, 69587, 193984, 8206, 34059, 198867, 78369, 140458, 254219, 76534, 3252, 182437, 46954,
    84035, 215120, 127776, 184577, 226739, 151840, 13255, 157885, 241706, 62266, 273945, 263325,
    83564]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [193363, 139754, 23935, 32775, 107637, 36002, 26217, 169480, 18346, 42392, 18572, 172841, 29697,
    7630, 225942, 45532, 70996, 26166, 64119, 119886, 65420, 134221, 126681, 78891, 220244,
    136306, 69587, 69618, 215481, 108533, 49060, 182437, 200424, 201037, 93893, 140806, 140342,
    3930, 241706, 62266]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [193363, 111616, 132552, 23935, 139758, 107637, 26217, 85566, 188218, 113477, 36346, 26166,
    203648, 64004, 73546, 169480, 88093, 134221, 154546, 34277, 49927, 69618, 140060, 34029,
    215481, 49060, 226739, 3930, 50583, 58943, 166165, 134078, 266746, 62266]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [193363, 111616, 139754, 68776, 85566, 42392, 188218, 18573, 203648, 29730, 113477, 169480,
    45532, 225942, 29697, 69074, 88093, 154546, 210595, 211600, 69587, 69618, 34029, 193984,
    33939, 88912, 198867, 8884, 78891, 215481, 49060, 56656, 3252, 101975, 65250, 156960, 58943,
    62266, 192195]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [33844, 78324, 180194, 47243, 68828, 47278, 42355, 68776, 63959, 30411, 150243, 159835, 83738,
    113477, 78770, 139764, 64104, 29697, 180405, 151726, 69587, 71854, 778, 183757, 24183, 35551,
    78891, 696, 274495, 183921, 83790, 183899, 8567, 73629, 69564, 18704, 77163, 79147, 100832,
    126865, 26312, 211891, 181065, 64913, 29824, 55036, 34410, 193984, 171446, 54825, 69271,
    47932, 33943, 48280, 74695, 69074, 96156, 215734, 183948, 48651, 100792, 190266, 194385,
    48387, 36626, 101942, 56624, 28122, 189951, 26518, 12018, 220347, 90402, 70791, 71579, 73597,
    89019, 132807, 106095, 20407, 55251, 187693, 49825, 187554, 3252, 206715, 2445, 194215,
    182437, 194986, 214448, 46954, 79848, 237262, 50606, 194259, 198330, 86205, 110012, 127771,
    75195, 84035, 155643, 86363, 102287, 112979, 72604, 86475, 235553, 85193, 34398, 173339, 3900,
    89823, 222912, 204412, 1189, 45693, 108246, 211237, 174894, 255738, 223492, 119942, 9506,
    2322, 101975, 28393, 20578, 182469, 222179, 75156, 198890, 98951, 80365, 176187, 238218,
    89355, 44558, 220430, 136817, 161708, 212668, 28728, 177164, 31955, 184481, 60135, 287204,
    255018, 231678, 60346, 130205, 188415, 51167, 171621, 225454, 291469, 271594, 244945, 226847,
    239113, 51533, 213214, 285880, 27063, 282311, 227707, 279464, 126270, 191817, 82217, 124459,
    104079, 241706, 104355, 232281, 279136, 165038, 107338, 179071, 243756, 6755, 117037, 271925,
    158917, 270886, 217813, 117260, 126651, 193937, 71440, 125085, 62497, 204360, 206234, 272528,
    117605, 68461, 291187, 63658, 141762, 204245, 149105]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35379, 23935, 63868, 180265, 189637, 176268, 74036, 113468, 139872, 18572, 188218, 151664,
    121543, 53869, 33864, 77034, 125766, 71523, 151605, 100532, 31364, 92467, 29625, 71518,
    182997, 48304, 140011, 46809, 246001, 161767, 66204, 94707, 76584, 65426, 463, 192598, 48852,
    26731, 36479, 64350, 47726, 274479, 56656, 56164, 101652, 242083, 95367, 142437, 27353, 29724,
    113726, 43943, 8884, 121832, 194831, 54658, 47850, 64482, 8660, 1673, 200502, 55226, 79379,
    36896, 113751, 88579, 55743, 80306, 206781, 216154, 92747, 195720, 233633, 89954, 120062,
    41737, 26915, 70157, 226773, 57606, 31978, 252080, 247344, 78625, 218725, 126757, 271666,
    116587, 124474, 234602, 280835, 138330, 6672, 232602, 74345, 143806, 273945, 160306, 202994,
    110717, 187307, 83564, 95859]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [63792, 42346, 23935, 180265, 206306, 119117, 189637, 35935, 128602, 47304, 176268, 100425,
    46836, 197429, 33864, 151605, 69029, 29625, 47407, 85534, 71518, 100493, 541, 54145, 46809,
    182505, 65026, 77032, 7787, 140011, 246001, 34428, 8451, 198867, 113726, 8220, 47726, 274479,
    8660, 231448, 92467, 149213, 113742, 20624, 101652, 140033, 31188, 1270, 27353, 54354, 8206,
    26731, 36479, 76782, 43943, 88370, 69648, 47793, 64482, 172031, 134368, 56656, 197495, 88579,
    127589, 55743, 57797, 89954, 93893, 26915, 95367, 3909, 189565, 76631, 3941, 34827, 126740,
    238303, 271666, 104002, 241640, 62266, 68301, 273945, 71467, 171359, 83564, 95859, 94302,
    203577]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32756, 18380, 111616, 35935, 42346, 24366, 31141, 85566, 35982, 79035, 232907, 154546, 189637,
    85534, 118283, 54145, 33973, 188218, 203648, 34029, 53802, 31161, 88912, 8660, 149213, 34299,
    56656, 239822, 109858, 182997, 36479, 192633, 8884, 27391, 49043, 127589, 65250, 112961,
    233633, 11281, 252199, 37558, 3909, 15727, 124468, 241640, 6553, 45733, 138330, 171359]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [18380, 42346, 63868, 23935, 204260, 119117, 35982, 74036, 139872, 113468, 66204, 79035, 47015,
    154546, 125766, 71523, 34029, 31364, 53802, 24393, 88912, 94715, 109484, 46809, 47407, 203648,
    182997, 65426, 54145, 64813, 85770, 47793, 188218, 29730, 48852, 192633, 48304, 76584, 274479,
    1673, 151892, 36896, 56656, 112961, 242083, 120062, 3905, 57606, 31188, 1270, 24962, 54354,
    26545, 43993, 113726, 8884, 27391, 8231, 47850, 79752, 80306, 206781, 233633, 200632, 12236,
    11281, 44619, 114550, 226773, 95367, 31978, 76631, 60182, 60743, 178716, 39530, 168307,
    124474, 45733, 280835, 138330, 147844, 169069, 204121, 243820, 40387, 52839, 263325, 171359,
    187307]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [43511, 47243, 18337, 188520, 42346, 68828, 42365, 31141, 68776, 23884, 78324, 32784, 18380,
    119117, 43533, 24376, 107769, 188218, 111250, 113477, 30295, 150243, 83726, 203648, 109454,
    85566, 7516, 7576, 29730, 389, 53965, 78815, 18704, 27276, 54388, 64746, 34029, 48140, 8407,
    919, 108246, 106137, 48282, 192633, 74695, 73597, 100792, 215734, 69573, 54702, 109858,
    190247, 194385, 24581, 8884, 154546, 183764, 113519, 222136, 629, 29806, 84655, 46542, 33926,
    43689, 7957, 54275, 229661, 169480, 74987, 99744, 47793, 43859, 277919, 69271, 181065, 188569,
    71545, 26573, 70885, 48146, 34113, 77161, 183757, 109484, 134972, 106095, 47031, 164366,
    161331, 79122, 193420, 74912, 54354, 100944, 54575, 190420, 132782, 70982, 181283, 171446,
    54825, 206850, 55251, 9506, 223400, 156639, 1563, 76316, 150256, 142464, 2257, 71984, 20586,
    20624, 118550, 133159, 195474, 85996, 190522, 113941, 134517, 1656, 46605, 83839, 1673,
    176998, 49887, 211586, 128128, 20573, 175375, 37663, 264280, 46045, 37032, 46052, 135935,
    135941, 212636, 175010, 77626, 58664, 102323, 229743, 169736, 33349, 77747, 67104, 12757,
    65379, 76631, 46862, 219034, 26606, 31231, 197586, 127094, 55280, 200558, 223437, 48593,
    34277, 152386, 9087, 49043, 210645, 2445, 65250, 257118, 44193, 165464, 88401, 79848, 119287,
    102030, 173198, 126886, 96270, 205795, 65777, 56317, 28518, 233633, 112107, 37989, 65852,
    37688, 45561, 169660, 96390, 57977, 89355, 166475, 177425, 212013, 95165, 112979, 165168,
    261052, 161708, 200860, 89507, 49727, 118473, 121051, 41752, 227109, 58190, 214368, 96912,
    65977, 46660, 172849, 170068, 249898, 219078, 133026, 238013, 97069, 184485, 131758, 95367,
    3900, 102639, 21176, 215481, 78384, 111123, 48578, 101020, 28122, 57732, 92641, 98792, 184317,
    194259, 49395, 194901, 240095, 197542, 151985, 198890, 173165, 205410, 168649, 69876, 131971,
    49549, 31908, 66730, 272617, 182552, 102287, 72545, 101720, 101751, 131689, 90109, 26855,
    30481, 47062, 99158, 58308, 156861, 145458, 83902, 25546, 25561, 80198, 85197, 50493, 13109,
    84864, 173339, 184600, 34770, 34794, 11800, 102657, 108508, 94875, 74479, 206519, 110012,
    231508, 37152, 110111, 136102, 238602, 58237, 41772, 71305, 72289, 287275, 58860, 267794,
    268105, 257202, 182617, 204744, 58943, 190970, 134629, 184739, 233939, 172932, 272674, 80826,
    90657, 175069, 292974, 87839, 129666, 278241, 235744, 97340, 136870, 195096, 252271, 204772,
    170444, 220698, 162309, 210735, 254423, 177793, 286004, 171614, 115380, 291007, 173251,
    272414, 4768, 143055, 123111, 196133, 173109, 238818, 272105, 278977, 178116, 240141, 88509,
    243435, 34821, 203949, 227367, 248237, 287653, 115652, 60178, 173793, 73095, 275049, 87903,
    222663, 146721, 81551, 51153, 275617, 173046, 196443, 185459, 291153, 112456, 67683, 217326,
    282418, 255550, 130370, 289855, 5514, 213143, 283079, 123918, 158188, 293704, 60712, 213214,
    60743, 112466, 116048, 170992, 143214, 172335, 208096, 272178, 124079, 147015, 247768, 130614,
    116281, 103610, 281776, 228701, 124115, 197858, 149990, 173948, 178716, 264643, 226227,
    121744, 290796, 147148, 138095, 118922, 238082, 204010, 174048, 124200, 39530, 39554, 32238,
    27063, 23146, 213422, 178829, 202366, 252788, 224735, 52083, 269653, 225575, 261621, 229593,
    158738, 196790, 45733, 281450, 254000, 34929, 232596, 287690, 62167, 34983, 169069, 271925,
    228075, 208939, 25988, 232431, 275371, 292059, 211169, 263817, 213683, 263953, 195165]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [138933, 192119, 148189, 293672, 62805, 203108, 186899, 234829, 234876, 179501, 189681, 163106,
    254190, 105278, 222086, 264861, 253971, 105315, 63145, 93617, 203260, 275967, 179598, 279306,
    98211, 281306, 190141, 35247, 205616, 292989, 195436, 291437, 251973, 291230, 218179, 209527,
    255415, 117970, 228901, 179840, 287970, 179989, 171359, 287711, 270627, 172644, 291202, 98561,
    254759, 154482]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [23977, 47278, 180194, 24097, 35918, 134342, 204260, 214242, 78749, 43625, 232907, 31161, 53802,
    42409, 159835, 78753, 18825, 139764, 18700, 113468, 125766, 35982, 141817, 300, 204523, 64104,
    7540, 31188, 96069, 1141, 71916, 30357, 92657, 48163, 109003, 211521, 176539, 33992, 24393,
    113491, 163700, 151496, 71651, 140060, 24222, 94715, 106072, 78947, 33877, 54345, 79035,
    142135, 182997, 200112, 281357, 34086, 112838, 73629, 88912, 134994, 181515, 257363, 35474,
    26545, 33939, 54511, 48304, 180405, 119248, 127494, 100763, 128527, 76282, 149199, 172733,
    206018, 71854, 187516, 36308, 107778, 242801, 78458, 206452, 101435, 193984, 48852, 7695,
    88093, 27407, 134420, 54145, 54687, 100832, 69043, 88572, 45693, 71142, 47932, 78889, 183899,
    47850, 74897, 94144, 168431, 79370, 3158, 68939, 211891, 176404, 223117, 76801, 83790, 24684,
    2003, 65528, 36647, 189951, 3252, 164245, 89312, 44619, 206830, 89614, 136608, 11532, 136253,
    57504, 142761, 95413, 8731, 73553, 161349, 98907, 172089, 86160, 190887, 36896, 101197,
    135482, 195217, 140144, 2380, 28393, 142610, 194986, 9249, 135884, 89210, 44213, 183996,
    160040, 65768, 12018, 79928, 84825, 79507, 25309, 44444, 154645, 238210, 106866, 80086, 50408,
    75344, 28728, 252199, 2711, 181757, 11419, 170057, 69994, 71248, 120106, 97037, 83932, 140872,
    181341, 94980, 57655, 85155, 200382, 79654, 101942, 87585, 231032, 10067, 25182, 65612,
    111289, 176895, 169563, 188608, 194921, 89113, 167967, 10302, 222520, 86205, 88204, 114769,
    176191, 66623, 216641, 261070, 102216, 89969, 86363, 11281, 120529, 89453, 210617, 102356,
    12486, 246366, 96937, 90290, 180484, 120114, 10575, 72813, 122759, 291864, 95438, 195912,
    280947, 157156, 152557, 67382, 177683, 252275, 97428, 160180, 166838, 166862, 250475, 185004,
    268252, 268997, 230051, 146509, 130205, 103241, 272871, 202081, 236141, 278406, 236295, 61101,
    103637, 231975, 5941, 138072, 208360, 283642, 124286, 264189, 168307, 256759, 120350, 104355,
    16163, 232281, 265879, 6553, 107338, 147820, 243756, 272302, 68203, 274923, 158998, 230566,
    153722, 228158, 243820, 257941, 215448, 52816, 52839, 62497, 223068, 194648, 99637, 214105,
    139300, 199237, 143876, 92114, 240035, 180032, 286410, 141762, 163644, 278919]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [33844, 47231, 111616, 35859, 26129, 78308, 43566, 127069, 45765, 41244, 24037, 68878, 139872,
    66204, 47015, 8442, 74666, 778, 53978, 70711, 47784, 205985, 168506, 274495, 63936, 34410,
    100593, 100732, 252514, 43577, 24159, 43967, 111238, 64813, 174899, 66360, 176229, 205926,
    83738, 1270, 1189, 85923, 65426, 176509, 156679, 183389, 26746, 156389, 242083, 155643, 21885,
    48112, 70899, 25012, 79147, 54995, 113726, 96156, 203704, 101340, 128093, 44152, 184084,
    194410, 190753, 10929, 77522, 21542, 102714, 127117, 69486, 189253, 99824, 169707, 207022,
    181205, 4089, 120062, 79550, 150521, 222912, 237300, 169246, 286544, 277433, 285880, 84393,
    61506, 293819, 147588, 165985, 158917, 270886, 159027, 247913, 287147]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [32756, 33844, 47231, 35859, 111616, 26129, 7284, 68785, 181055, 78308, 24366, 18573, 68878,
    111221, 189637, 43577, 24159, 70711, 8442, 252518, 8660, 149213, 24037, 70799, 19392, 188240,
    168506, 64482, 34299, 239822, 211600, 205926, 64130, 70899, 25012, 85922, 34059, 189455,
    111669, 184084, 9728, 194410, 69486, 109228, 171522, 79536, 37558, 147588, 142072, 158917,
    82727, 247913, 143982]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [47231, 68785, 111616, 193363, 7322, 35859, 87170, 24366, 18573, 43190, 87379, 68878, 63902,
    70711, 7357, 85534, 100571, 70799, 111221, 252518, 210519, 43577, 205926, 135258, 111200,
    139779, 63877, 24159, 135326, 34059, 48291, 24297, 64482, 85492, 46501, 70662, 100493, 41244,
    47481, 64130, 1189, 1224, 156679, 10219, 18503, 48112, 72086, 26477, 71556, 237229, 220255,
    176623, 109903, 133744, 34299, 189455, 21885, 4268, 47341, 47493, 131449, 1270, 19673, 88867,
    125829, 55003, 106357, 54375, 28070, 161475, 85239, 212382, 101340, 240748, 101159, 44152,
    19953, 184084, 10929, 127117, 28499, 30450, 189253, 242083, 3382, 174981, 34658, 90061,
    122300, 37812, 270266, 79536, 177202, 79561, 37939, 57500, 37558, 272712, 291364, 175556,
    292254, 191517, 78178, 191843, 104130, 198801, 224943, 273938, 287147]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [47231, 193363, 111616, 7322, 26129, 43190, 18573, 24366, 70637, 127069, 181428, 176229, 78770,
    47492, 41244, 53978, 63888, 63937, 85505, 47015, 64130, 7357, 182986, 168506, 131484, 70711,
    111221, 252514, 63877, 34410, 27694, 64482, 46501, 35991, 48112, 1189, 48291, 96156, 65426,
    100593, 225913, 159912, 56059, 270266, 18503, 43967, 85923, 176327, 176623, 267259, 26746,
    34299, 10219, 1942, 155643, 21885, 172158, 139872, 19673, 77088, 25012, 48024, 79139, 113726,
    43945, 54375, 200218, 28070, 203704, 181078, 101340, 21455, 197508, 89173, 10929, 21542,
    127117, 69486, 30450, 189253, 242083, 56921, 174968, 177102, 174981, 90061, 120062, 79536,
    150521, 122588, 222912, 157346, 99946, 38440, 50953, 169246, 286544, 158050, 191517, 277433,
    285880, 61388, 78178, 191843, 147588, 224943, 156140, 273938, 151382, 287147, 273607]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32756, 63792, 47231, 193363, 35859, 68785, 111616, 23977, 7322, 47278, 7284, 139758, 181055,
    18466, 18573, 85534, 24366, 24097, 214242, 78749, 189637, 232907, 64104, 18786, 69043, 43190,
    96069, 107683, 78753, 85551, 47493, 70662, 43577, 18825, 47481, 111221, 24159, 24297, 73629,
    210519, 31188, 54375, 54184, 64130, 71556, 242801, 149199, 181509, 8668, 31161, 125766, 70799,
    8442, 72086, 64482, 46501, 1270, 140060, 48126, 211891, 33992, 24222, 26731, 47932, 73553,
    1430, 55003, 2003, 55083, 136406, 211600, 79928, 79536, 11532, 97037, 70081, 94980, 100571,
    1141, 135326, 34428, 7695, 26545, 34059, 8451, 88912, 113491, 106357, 85958, 176623, 181649,
    206528, 168431, 34299, 111669, 189951, 114193, 2380, 88579, 49955, 55750, 167967, 69831,
    84778, 79507, 28499, 112961, 70026, 90290, 136261, 10575, 37558, 142759, 95413, 238672,
    241008, 93320, 220074, 266746, 104079, 256757, 259831, 246991, 204133, 127438, 224943, 62497,
    287524, 143876, 143982, 278919, 139696]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [68878, 7491, 41282, 24037, 53802, 188240, 134342, 76282, 78308, 74666, 193984, 19392, 21218,
    2128, 205926, 70711, 69618, 25012, 85922, 79147, 78891, 128950, 85239, 56698, 49927, 111289,
    9728, 194410, 84825, 86205, 109228, 171571, 67382, 124468, 147449, 215448, 52839, 240035]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [32773, 26166, 87332, 7499, 24037, 246001, 128602, 206306, 78308, 74666, 76282, 41292, 53913,
    48291, 21218, 199801, 49060, 47341, 69618, 25012, 69294, 88857, 8220, 188240, 49927, 194410,
    84825, 254589, 102057, 220319, 12637, 28280, 171579, 241640, 104154, 215448, 138990, 53578]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [32773, 26166, 87332, 53802, 7491, 128602, 78308, 119926, 188240, 41292, 88867, 48291, 21218,
    199801, 42821, 48724, 47341, 7540, 69618, 25012, 134230, 64623, 69294, 88857, 54511, 220255,
    66409, 49927, 140222, 86205, 145323, 220319, 28280, 191843, 104130, 104154, 215448, 52839,
    138990, 53578, 273603]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [53802, 63877, 134342, 76282, 78891, 220255, 8702, 30357, 48291, 28070, 70995, 2128, 19953,
    10219, 10929, 47341, 7540, 88867, 71916, 88857, 54511, 85239, 49927, 111289, 48724, 212340,
    84825, 86205, 25309, 30450, 12922, 189253, 220319, 28280, 4268, 152557, 191843, 104130,
    104154, 255627, 282099, 167631, 215448, 52839, 53578, 273607]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [47231, 87170, 193363, 111616, 7322, 47278, 139758, 87379, 18573, 64025, 24366, 53851, 85534,
    176229, 24097, 63902, 63937, 53802, 47481, 232907, 45628, 47341, 31380, 43190, 70662, 107683,
    64130, 100571, 7540, 43625, 31161, 210527, 41221, 18825, 45453, 43577, 100495, 96069, 31188,
    71495, 78753, 71916, 180327, 252518, 26731, 72086, 187516, 125766, 140060, 48291, 111221,
    63877, 46501, 27694, 119926, 111200, 109007, 8794, 8668, 33992, 135326, 26545, 8731, 73553,
    54511, 134994, 54145, 8318, 18503, 24222, 76994, 70694, 203704, 34086, 27857, 48126, 70799,
    88867, 47932, 1430, 28070, 131809, 64482, 96106, 8702, 19673, 211891, 135258, 70800, 100995,
    161349, 70995, 54984, 257356, 220255, 36134, 176480, 94859, 34059, 64623, 8121, 69294, 106357,
    54375, 111239, 200218, 199254, 111919, 242805, 149199, 70879, 112878, 11889, 190886, 75111,
    56921, 136261, 30357, 77088, 1224, 76819, 8451, 26477, 113666, 76585, 24301, 43060, 176623,
    190697, 212382, 101340, 20434, 101159, 34299, 189455, 111669, 189951, 10219, 89117, 212340,
    113789, 79928, 107877, 25309, 30450, 50219, 247404, 89969, 136464, 46635, 174981, 36759,
    90061, 122300, 44266, 229527, 37293, 210029, 37939, 58468, 28280, 4268, 94980, 183851, 71651,
    8331, 1974, 43945, 45461, 181515, 79356, 184129, 28345, 32984, 2091, 161475, 200382, 45944,
    133829, 113742, 240748, 101197, 214334, 44379, 66409, 36940, 214437, 197508, 197523, 194986,
    48724, 112931, 167963, 50037, 25254, 84770, 127117, 28499, 12922, 189253, 193657, 12258,
    220319, 3382, 21642, 4112, 210621, 215196, 136042, 252199, 79536, 70026, 110128, 34242,
    229861, 229249, 97037, 56449, 69531, 83932, 136253, 131740, 129310, 37531, 10575, 86149,
    37558, 50913, 95438, 87775, 259059, 93320, 220074, 152557, 286784, 243273, 191226, 175556,
    220732, 262970, 146769, 233002, 241341, 185437, 267979, 115951, 187772, 256017, 214619,
    265755, 78178, 289995, 241566, 108789, 256757, 191843, 165788, 259831, 104130, 104154, 246991,
    249646, 104495, 250671, 255627, 204133, 202794, 219624, 208989, 127438, 224943, 112722, 40341,
    186685, 32464, 167631, 215448, 62497, 245408, 179444, 222316, 53202, 277620, 139433, 270645,
    180084, 53578, 159788, 273607]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [68785, 70600, 23977, 7410, 204260, 18786, 100521, 257363, 1189, 139764, 43706, 199801, 70637,
    27325, 64104, 94715, 100532, 33877, 84671, 73629, 134342, 205926, 88912, 200112, 180405,
    154562, 76282, 78458, 79370, 195217, 45864, 140872, 69043, 47493, 1270, 34428, 125829, 176404,
    55003, 113491, 107656, 183899, 74186, 231024, 19953, 206727, 28393, 44213, 49275, 10929,
    86205, 57857, 86363, 177102, 247416, 11532, 177202, 79561, 122588, 95413, 272712, 291364,
    280258, 236141, 186379, 282099, 52839, 143876]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [63792, 32773, 7284, 210818, 181055, 78308, 68785, 26166, 189637, 23977, 43706, 1189, 159824,
    78955, 64104, 30557, 199801, 88059, 47493, 1270, 88857, 154562, 26525, 69043, 134230, 1288,
    55003, 2003, 181649, 176695, 79370, 88579, 86205, 57857, 11532, 90290, 129284, 181786, 280258,
    260490]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [63792, 210818, 181055, 47305, 68785, 70600, 181428, 26166, 257363, 7410, 30277, 181394, 43706,
    43557, 199801, 70637, 159824, 27325, 64104, 30557, 205926, 94715, 7856, 73629, 26525, 119165,
    34501, 206951, 95344, 69043, 47492, 1270, 34428, 200112, 154562, 183899, 64816, 144981, 79370,
    10104, 88579, 206727, 232538, 66915, 177202, 129284, 280258, 82022, 260490]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [35379, 26166, 70600, 7410, 181428, 204260, 53835, 43557, 159824, 257363, 181394, 43706, 139764,
    1372, 206243, 199801, 206480, 30277, 205926, 27325, 142135, 48230, 78458, 19493, 26231, 85923,
    125829, 88912, 211367, 94715, 7856, 100532, 84671, 183899, 206951, 140872, 70637, 69043,
    200073, 47492, 200112, 154562, 107656, 79611, 65473, 55924, 79370, 10104, 19953, 181700,
    10929, 206876, 21542, 95081, 232538, 11532, 141982, 177202, 252884, 273690, 146244, 61387,
    82022, 217593, 156147, 63061, 154337]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [47231, 193363, 111616, 26166, 7322, 70600, 180194, 204260, 87379, 18573, 70637, 63888, 176229,
    24097, 7357, 134342, 43625, 47492, 200073, 181428, 47481, 232907, 43190, 53949, 85492, 35982,
    31380, 139764, 64130, 7540, 45628, 53802, 53978, 18825, 31190, 111221, 30357, 85923, 94715,
    252514, 63937, 26545, 72086, 8794, 63877, 125766, 8731, 180405, 35420, 140060, 135258, 54511,
    109007, 134994, 187516, 127521, 257363, 8318, 107778, 71916, 200112, 47620, 54145, 18503,
    46501, 205926, 71651, 142135, 48112, 48163, 27694, 125829, 43945, 54375, 206243, 24420, 78889,
    183899, 70995, 70879, 101435, 69043, 88867, 24562, 182997, 200218, 64276, 242805, 78458,
    85155, 112878, 151747, 200925, 79370, 77088, 29936, 33939, 88912, 48291, 26477, 84671, 149199,
    24680, 111686, 55924, 190886, 3158, 34468, 140872, 122588, 8331, 64623, 8451, 113491, 45461,
    76585, 220255, 2003, 176623, 181078, 184129, 45944, 133829, 190697, 10023, 132646, 222040,
    101340, 200519, 231024, 101197, 195217, 34299, 120861, 189951, 1942, 212718, 75111, 9249,
    188984, 50037, 10929, 21542, 79928, 84829, 233631, 25309, 30450, 227034, 176191, 96783,
    177102, 37812, 172158, 79536, 58364, 11599, 177202, 136261, 58468, 183851, 19673, 48852,
    161349, 79356, 65473, 69670, 94144, 2181, 101942, 233775, 101159, 189184, 135819, 120606,
    227129, 197508, 106428, 122444, 48724, 89117, 141959, 49257, 222520, 127117, 189253, 189264,
    56921, 174968, 212621, 154645, 154792, 93004, 247404, 12258, 3382, 86363, 174981, 36759,
    11281, 215196, 252199, 229863, 141968, 180484, 210042, 31806, 83932, 57504, 131740, 102951,
    150521, 164642, 181341, 95438, 87775, 152557, 273690, 175556, 158050, 220975, 191517, 229688,
    170901, 275188, 39481, 214619, 226248, 265747, 78178, 130790, 124459, 256757, 191843, 104130,
    16167, 265879, 6553, 150724, 261643, 247125, 227930, 253346, 202794, 148076, 224943, 192059,
    105039, 186685, 243820, 215448, 270813, 52839, 263981, 273938, 53202, 235044, 92114, 274980,
    154337, 180032, 141762, 273607]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [181194, 87170, 7304, 24366, 53835, 47278, 141817, 45453, 159835, 100832, 126841, 168506,
    139872, 41244, 206018, 204523, 78753, 96156, 183821, 181515, 34086, 182986, 837, 56059, 64599,
    34410, 211891, 33992, 1372, 36132, 113666, 94614, 78749, 70799, 73553, 70800, 136352, 65612,
    184276, 3252, 46612, 111289, 69399, 65768, 79507, 66623, 80086, 69994, 177331, 260721, 157346,
    249187, 218632, 160723, 111732, 267979, 120350]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [87170, 24366, 53835, 47278, 7410, 43557, 100495, 70662, 85534, 135326, 45453, 1189, 210527,
    53851, 96069, 41244, 73553, 206018, 176539, 43577, 100571, 78753, 36132, 76819, 180327, 73629,
    70799, 211891, 33992, 1372, 94859, 119926, 106357, 113666, 83790, 24297, 43060, 181515,
    203704, 189455, 12018, 44266, 97037, 136253, 94980, 78749, 70800, 111200, 139779, 74186,
    212382, 113742, 20434, 214334, 136406, 10219, 86205, 28499, 12922, 50219, 122296, 37293,
    177331, 11532, 110128, 37939, 37558, 95413, 218632, 267979, 236141, 256017, 241566, 246991,
    112722, 153722, 40341, 167631, 242997, 62497, 16963, 270645]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [181194, 87170, 23914, 7304, 24366, 7410, 53835, 47278, 181392, 100495, 85534, 100571, 8642,
    100995, 43557, 27325, 48230, 70662, 30277, 26231, 1372, 135326, 47589, 837, 180327, 139758,
    43577, 78753, 36132, 76819, 119926, 111200, 94614, 203704, 34086, 33992, 26731, 94859, 34059,
    69294, 73553, 70800, 106357, 7719, 139779, 54984, 11889, 10104, 181700, 10219, 206876, 28499,
    12922, 50219, 66623, 154658, 269841, 122296, 50968, 115951, 187772, 256017, 246991, 104495]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [181194, 87170, 23914, 7304, 7410, 53835, 141817, 18950, 76819, 8642, 183821, 139872, 43557,
    41244, 1372, 48230, 36132, 135326, 69294, 47589, 127180, 206018, 182986, 837, 24742, 7527,
    126841, 26231, 96000, 94859, 94614, 220266, 66321, 64599, 133208, 92805, 33990, 164809, 1430,
    119926, 142155, 83790, 111200, 139779, 131866, 77327, 136352, 10104, 65612, 181700, 111291,
    69399, 206876, 12018, 28499, 12922, 89300, 79996, 50219, 154658, 89392, 184440, 260721, 51045,
    256017, 208543, 109301, 227973, 154322]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [188520, 7314, 74666, 23886, 193362, 180194, 204260, 7377, 119109, 23957, 139872, 63888, 74833,
    85492, 53802, 134342, 176229, 119877, 78720, 204523, 125766, 88034, 24376, 35420, 142105,
    46501, 30345, 302, 43625, 41244, 85566, 127069, 205926, 188557, 203648, 100473, 41313, 139764,
    150243, 29730, 74036, 7516, 183185, 70711, 181464, 77161, 154546, 100226, 113554, 100593,
    176327, 54145, 8062, 200112, 230975, 109484, 134994, 29824, 34410, 218278, 71647, 142133,
    34029, 161349, 47748, 204396, 252514, 139863, 19648, 107778, 65426, 78889, 106164, 43967,
    48024, 94715, 83790, 187496, 8794, 98672, 194373, 26708, 190247, 43993, 78458, 109199, 54388,
    1021, 26545, 200207, 24562, 8731, 48282, 118422, 149218, 85923, 69292, 96156, 100792, 113491,
    43945, 188712, 168506, 65026, 88912, 192633, 151454, 8922, 131643, 54511, 142155, 72102,
    206018, 64813, 176539, 88102, 8867, 100811, 26367, 65543, 3156, 181694, 205362, 111682,
    140526, 20407, 66321, 101435, 216676, 227072, 79370, 75309, 233775, 101340, 65210, 200694,
    189184, 112915, 223441, 10184, 111291, 1942, 28393, 92655, 168632, 89210, 214308, 1501, 88940,
    65473, 76316, 151884, 65528, 172089, 26746, 151892, 76869, 56025, 30910, 65612, 120861, 28126,
    42878, 49043, 235269, 101231, 223468, 113760, 19989, 140206, 21455, 149425, 65250, 106428,
    20586, 9249, 36726, 9789, 144330, 140229, 74479, 49310, 239853, 119287, 65768, 66569, 50702,
    84840, 2535, 42626, 20889, 121051, 4195, 33079, 46848, 131837, 36860, 41657, 152170, 55878,
    150416, 166366, 69670, 98766, 79654, 190685, 136352, 255738, 140144, 9579, 165414, 49907,
    135819, 3252, 20083, 189202, 26665, 56782, 220394, 263831, 194901, 84829, 71214, 129178,
    96313, 57883, 128102, 161600, 33203, 212238, 96783, 100270, 56409, 164399, 12258, 89969,
    57994, 44566, 122151, 177134, 11281, 120062, 66827, 162093, 42674, 58222, 37366, 58227, 99134,
    151092, 136608, 149545, 108694, 194957, 184337, 34353, 25446, 96953, 11574, 86518, 25561,
    83932, 13085, 38052, 150521, 77747, 78518, 90402, 57606, 181078, 183625, 190522, 55438,
    131866, 200391, 77301, 94144, 75146, 28471, 76352, 75156, 21542, 11005, 79912, 145301, 110012,
    216154, 127771, 73680, 242083, 154645, 159981, 44485, 125999, 80453, 86363, 28698, 50408,
    175549, 20755, 12358, 175024, 37812, 99087, 215049, 80541, 58122, 57207, 127270, 41778,
    157022, 141968, 180484, 97008, 210042, 25582, 102519, 10518, 216596, 203881, 66066, 222502,
    77715, 57504, 201004, 171551, 136724, 12757, 95367, 193732, 204442, 118486, 36572, 189777,
    92876, 49434, 227034, 145670, 160079, 197579, 233351, 37825, 144348, 44619, 189900, 134455,
    28798, 10484, 80172, 111443, 229258, 197708, 114550, 133803, 181341, 89804, 222118, 222912,
    120693, 157080, 119427, 58852, 67187, 256429, 238736, 93255, 122903, 219737, 38143, 86617,
    220601, 87839, 289019, 287280, 223829, 152557, 115293, 90735, 38246, 272712, 257230, 67382,
    72850, 272026, 268009, 290213, 252248, 241146, 245848, 142993, 235876, 162342, 283503, 288354,
    13691, 191279, 115380, 291007, 253840, 91007, 59452, 141021, 238788, 32025, 123153, 177908,
    146329, 74560, 236011, 250475, 185006, 212280, 25777, 210166, 232730, 51045, 149951, 248292,
    108719, 284508, 173046, 283598, 253860, 81606, 256252, 153065, 5392, 242911, 191517, 285399,
    39059, 229688, 277433, 237104, 14920, 170901, 202128, 171719, 128560, 244198, 39220, 116048,
    103506, 170992, 243587, 172321, 116123, 127359, 116221, 216015]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [236295, 121646, 228701, 110361, 285880, 283719, 255097, 110399, 275188, 226225, 231975, 61327,
    51654, 51668, 287482, 61388, 174048, 78220, 27061, 227711, 174152, 208457, 73257, 112559,
    165750, 252782, 241622, 104043, 130854, 168307, 253163, 165314, 239204, 221439, 162683,
    232174, 252412, 291182, 112639, 257293, 288119, 291525, 104263, 61763, 107296, 198613, 202569,
    279135, 290087, 222769, 280040, 268907, 206165, 269968, 285464, 280051, 82483, 124611, 287798,
    16163, 6553, 160807, 45733, 208732, 186368, 208770, 247125, 126424, 287813, 218965, 243756,
    264427, 247166, 281850, 249691, 271897, 141437, 121345, 61959, 68111, 111543, 6862, 29292,
    126449, 213642, 68114, 247218, 16524, 113102, 247244, 112694, 291329, 46329, 250787, 169363,
    147965, 126478, 240602, 219601, 124854, 169071, 272302, 217769, 190080, 40190, 212131, 239442,
    255256, 224943, 186603, 273484, 275862, 62340, 211153, 288209, 247298, 228130, 258873, 160295,
    228158, 42128, 287510, 167561, 125049, 138933, 82887, 192119, 229153, 82964, 125085, 127475,
    245909, 52839, 174442, 160306, 204360, 293855, 284835, 248640, 206228, 155308, 271203, 52966,
    105210, 33471, 153934, 240642, 93530, 286761, 213847, 62794, 188929, 97953, 154095, 222316,
    253483, 261803, 234829, 117660, 279925, 17251, 163082, 213887, 171234, 148459, 271744, 266036,
    194648, 213922, 256951, 209317, 151382, 40658, 42763, 43481, 94263, 226444, 261871, 110824,
    275973, 259580, 68487, 279343, 251973, 219687, 194672, 148791, 187172, 274584, 203386, 256316,
    263296, 255415, 156330, 30226, 282034, 179989, 68609, 265493, 154337, 160369, 180032, 143923,
    163614, 287147, 105671, 18153, 244078, 41084, 203543, 125727, 35328, 118237, 273607]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [18330, 7284, 23947, 45424, 18364, 18337, 47278, 63910, 204496, 109099, 27286, 88714, 63936,
    100503, 190395, 18656, 159835, 108076, 42409, 69062, 96069, 85505, 78770, 63870, 126841,
    24173, 47015, 180218, 33505, 41274, 47449, 74099, 193608, 54107, 43075, 54207, 33656, 181449,
    64178, 232906, 100985, 180405, 119895, 8004, 227052, 188218, 24037, 139943, 18931, 194002,
    135053, 233209, 47079, 199806, 43652, 79139, 211337, 139798, 731, 79072, 172733, 128535,
    79055, 45789, 160615, 8318, 96000, 142306, 65397, 24962, 48304, 221995, 76584, 244705, 24129,
    106210, 8405, 48163, 8443, 94339, 94656, 29752, 27717, 134795, 85836, 69160, 106207, 26280,
    28057, 1240, 48240, 182997, 27839, 41399, 100909, 19107, 85770, 2124, 71042, 10122, 112344,
    119188, 19509, 27426, 94848, 181100, 8121, 100703, 135270, 113726, 127184, 34014, 100832,
    55021, 180352, 228591, 55353, 140117, 159890, 85996, 184223, 128990, 10678, 77341, 55580,
    194880, 74425, 140591, 9534, 195681, 101033, 119129, 189032, 2463, 9295, 188984, 109976,
    69451, 69457, 12091, 110061, 44533, 21746, 132677, 41737, 181757, 206830, 90126, 133290,
    93100, 21930, 226022, 226537, 189986, 114512, 64385, 24531, 189864, 24222, 48072, 71142,
    48083, 70800, 144384, 25086, 8884, 155489, 113903, 1583, 206991, 163750, 69683, 89052, 135463,
    200382, 94875, 140138, 249060, 159912, 227092, 25141, 106229, 150758, 3174, 49902, 28129,
    128129, 206715, 10795, 198225, 113376, 10207, 9231, 194986, 214448, 200425, 48736, 188292,
    101601, 135935, 55821, 11933, 12018, 212437, 211087, 86195, 87482, 233623, 69512, 155643,
    233633, 31923, 145707, 215152, 119407, 28720, 136525, 42647, 72632, 156992, 126909, 145826,
    77665, 212507, 57197, 89674, 28248, 184363, 12684, 152157, 22163, 99237, 257191, 187678,
    77791, 78529, 151840, 133862, 135627, 134016, 274643, 95438, 273591, 289178, 184739, 254856,
    157346, 220692, 250363, 164725, 99944, 228633, 248165, 137296, 157643, 256591, 191466, 204892,
    178229, 107156, 203963, 121624, 275647, 194531, 283814, 111762, 204010, 246911, 141347,
    287881, 233494, 138295, 143609, 275336, 16560, 148154, 233455, 153761, 42776, 125584, 236882,
    289187, 244421, 181390, 18067, 63658, 273309, 209741, 112772, 263329]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [33844, 26129, 76, 23935, 18401, 7396, 113161, 68906, 84614, 189637, 100446, 43598, 18884,
    27463, 8151, 113202, 73629, 88326, 24357, 18910, 46808, 100669, 47613, 206440, 738, 18801,
    33864, 63982, 100865, 204412, 229661, 142330, 205248, 131912, 34202, 49213, 24871, 111016,
    25012, 1207, 1295, 24393, 109872, 31492, 70917, 36346, 2190, 246621, 141957, 199941, 122634,
    228592, 65940, 195736, 155347, 10568, 95419, 283581, 255592, 150962, 15570, 39654, 251610,
    62009, 119661, 249754, 265948, 202888, 243841, 87277, 244666, 229168, 95847]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [26129, 76, 42365, 23935, 68776, 18401, 7396, 78749, 47504, 204412, 135166, 79035, 100669,
    113202, 156600, 73629, 88326, 71523, 78383, 54866, 35474, 18801, 25012, 1207, 108246, 76803,
    778, 55251, 100865, 109872, 106095, 31548, 218341, 8597, 27353, 24278, 183757, 151496, 229661,
    71854, 55063, 88471, 9917, 133829, 2190, 49816, 246621, 141957, 248017, 199941, 194259,
    152279, 122634, 136817, 127795, 89589, 114700, 157039, 184481, 122755, 77852, 259033, 136868,
    90983, 262729, 268252, 283581, 258705, 290463, 258514, 107986, 251610, 62009, 119661, 249754,
    202888, 87277, 287081, 244666, 230920, 95847, 141762]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [214873, 7304, 23935, 42365, 68776, 139740, 78815, 7540, 68906, 78749, 7357, 94124, 79035, 7527,
    8151, 151697, 47362, 24654, 113666, 54432, 54866, 226634, 35474, 53978, 1205, 48269, 211521,
    206850, 55251, 7552, 71651, 48146, 204412, 25012, 24393, 47613, 187516, 127094, 131912,
    216183, 151974, 203811, 41752, 24871, 106059, 133208, 78922, 54825, 76803, 194769, 24449,
    19256, 257363, 235521, 66221, 86160, 133829, 145066, 49213, 188608, 89113, 248017, 33042,
    57817, 154619, 49395, 120529, 50860, 120110, 187655, 80693, 10568, 122759, 77852, 269011,
    257426, 136868, 286975, 268252, 60126, 290463, 232023, 15570, 232817, 61897, 121514, 52816,
    76014, 172397, 95847]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [33844, 24027, 76, 7304, 18401, 7396, 139740, 64214, 68906, 100446, 24420, 46808, 113202,
    151697, 47362, 7540, 94124, 8151, 156600, 35475, 125829, 142330, 55251, 78815, 33864, 1205,
    24654, 47613, 3118, 205248, 184258, 131912, 34202, 216183, 24871, 27542, 108120, 1295, 168492,
    24393, 31492, 27853, 194769, 194831, 24449, 19256, 204558, 31478, 2197, 49213, 75049, 141957,
    248017, 163895, 189295, 65940, 111016, 177205, 155572, 10568, 130239, 290463, 119588, 255592,
    232023, 15570, 275854, 121514, 249754, 76014, 95847, 209687, 287727, 141762, 279787]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [78324, 203621, 18337, 42365, 68776, 47278, 18380, 43511, 159835, 181414, 108066, 63870, 83726,
    47015, 35474, 85505, 78749, 78815, 43533, 78770, 35982, 96069, 232906, 69043, 42409, 45453,
    53978, 188218, 79035, 160595, 223095, 8038, 180405, 73629, 48163, 113666, 7957, 111238, 54335,
    33599, 211521, 35991, 65397, 106095, 27717, 205376, 70877, 7540, 66204, 204412, 25012, 71854,
    160615, 48852, 108246, 181065, 79139, 76803, 135053, 172733, 100832, 131484, 164366, 71651,
    193984, 70974, 203723, 71775, 71142, 48240, 182997, 48304, 100923, 211891, 48146, 24962,
    54825, 183757, 74695, 215734, 47850, 85770, 133829, 55251, 10122, 106710, 181757, 33939,
    71916, 19152, 113726, 151496, 34014, 183899, 55353, 44362, 150256, 101197, 195217, 189951,
    188986, 65664, 135935, 145199, 155643, 250136, 21885, 218412, 136553, 173449, 120106, 226537,
    80198, 37944, 1097, 100944, 8884, 87504, 1470, 211210, 2003, 155489, 132632, 184223, 86160,
    183389, 1673, 127094, 135482, 195681, 25182, 206715, 128770, 9231, 88960, 188608, 256057,
    37032, 34236, 112044, 222520, 79928, 86205, 3293, 37727, 86258, 177425, 136817, 42587, 28728,
    49727, 2711, 118473, 31681, 206830, 41752, 26855, 133290, 145826, 203868, 57317, 70020, 25546,
    21035, 157039, 189919, 12684, 42948, 84864, 3900, 102639, 135301, 70800, 194385, 193420,
    55101, 85996, 163750, 69683, 200382, 77244, 211237, 231228, 255665, 210645, 2445, 42531,
    194986, 89113, 248017, 84762, 194259, 12018, 49395, 69512, 233633, 226758, 44414, 114769,
    238218, 198927, 80086, 89426, 96471, 120529, 184414, 11419, 136102, 77665, 212507, 129270,
    69994, 58308, 79550, 177331, 140787, 58371, 129295, 102565, 102951, 57629, 49768, 287275,
    267794, 77852, 274643, 95438, 225561, 97163, 184739, 254856, 136868, 157346, 220692, 286975,
    162358, 13674, 99944, 90983, 288130, 141002, 228633, 235934, 4811, 146342, 259175, 268252,
    217169, 287653, 191466, 115652, 155941, 128641, 203963, 103241, 86744, 282418, 255550, 189733,
    283983, 25829, 183487, 121624, 236141, 60743, 123987, 258705, 290463, 61101, 27043, 84393,
    39530, 213450, 82217, 124459, 216422, 120350, 284549, 16241, 252709, 39953, 255200, 23190,
    61897, 143609, 251657, 16560, 228075, 62222, 16768, 138727, 209041, 160832, 159027, 215448,
    52816, 225757, 278548, 216357, 125584, 236890, 228901, 17840, 230920, 287970, 219776, 92114,
    187387, 269783, 53531, 155411, 291202, 286410, 63658, 98561, 141762]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [18330, 7284, 32784, 23947, 26129, 23935, 63910, 18401, 139718, 109099, 190395, 47504, 18656,
    43075, 126841, 204496, 43652, 8443, 63936, 181449, 24037, 127180, 135166, 139798, 205656,
    33656, 134795, 54866, 69132, 778, 48140, 8405, 189864, 30554, 227052, 79055, 8810, 8318,
    142306, 8597, 100865, 106207, 19509, 88572, 27426, 1240, 94339, 41399, 100985, 180352, 36308,
    66360, 83738, 106210, 94656, 119926, 144384, 31172, 27839, 76584, 100909, 54516, 100732,
    85836, 205985, 274465, 43809, 274495, 204558, 113903, 119968, 87482, 145707, 42692, 64104,
    70885, 24222, 54995, 193608, 194831, 183685, 156639, 89052, 135463, 2124, 49816, 194880, 9534,
    119958, 198225, 164245, 9295, 48736, 251022, 31923, 41737, 72632, 112344, 218341, 156992,
    126909, 89589, 57197, 99237, 56503, 173339, 122755, 134016, 84903, 13255, 140981, 157550,
    157643, 191340, 25806, 204892, 178229, 14602, 171063, 6050, 232131, 164029, 124474, 16113,
    104384, 124909, 158917, 43364, 155252, 23687, 198420, 18067]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [47231, 33844, 18330, 23977, 23935, 78308, 26129, 31141, 43566, 78753, 47243, 214246, 24037,
    47504, 18704, 1141, 63936, 193608, 139784, 190428, 92657, 30803, 54516, 205656, 76282, 33656,
    778, 7695, 100732, 205985, 83738, 8407, 24222, 171446, 24393, 187516, 176509, 274495, 66360,
    161767, 68828, 18825, 64104, 64738, 48140, 88572, 69271, 223117, 257363, 227052, 177102,
    182552, 112979, 80210, 10575, 173339, 108508, 18786, 68987, 106207, 94848, 919, 76584, 74912,
    8567, 36647, 101020, 49887, 37663, 182437, 44193, 118550, 108582, 79848, 77522, 251022,
    219278, 169707, 215694, 238013, 42692, 287673, 164029, 124474, 254000, 107338, 271925, 158917,
    230566, 171359]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [23977, 7304, 42346, 32784, 26129, 214873, 31141, 68828, 47243, 47362, 18656, 111250, 126841,
    7576, 18573, 18700, 24129, 47492, 78753, 204496, 8405, 27276, 92657, 54516, 94614, 47793,
    27286, 190395, 181428, 126863, 64599, 54702, 88572, 69257, 19254, 7357, 70885, 19673, 171446,
    919, 125829, 48291, 41399, 149199, 133854, 48140, 43689, 54207, 194002, 200218, 64475, 187516,
    257363, 161331, 36308, 211258, 128093, 37663, 28518, 30450, 189253, 205410, 193657, 177102,
    182552, 112979, 101720, 172142, 170057, 64385, 48112, 19509, 43809, 135330, 156639, 200558,
    111123, 48593, 49887, 164245, 108582, 79848, 127117, 56921, 57977, 4112, 174981, 165168,
    227109, 172158, 156861, 33349, 238013, 50493, 57655, 108508, 122759, 136896, 191340, 243435,
    50953, 224169, 158050, 255522, 208251, 246862, 5941, 214619, 78178, 232131, 134188, 254000,
    263817, 148189, 174544, 62805, 166275]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [18330, 7304, 23947, 214873, 23935, 47243, 63910, 46799, 27286, 47362, 204496, 100503, 96000,
    126841, 43075, 139740, 7357, 54107, 110844, 8443, 7527, 190395, 181449, 140011, 139784, 8405,
    41399, 100985, 132752, 194002, 205656, 227052, 24129, 27426, 54207, 200218, 127180, 149199,
    45789, 63936, 107769, 142306, 981, 187516, 85836, 180352, 19256, 79055, 49801, 18656, 106207,
    189864, 54702, 127184, 76584, 100909, 43689, 205985, 8810, 135349, 113903, 10678, 159912,
    206850, 145066, 57718, 69457, 12091, 21746, 20833, 184363, 50493, 77791, 83738, 64599, 19673,
    24531, 48112, 19509, 8121, 48348, 144384, 24449, 257363, 43809, 135330, 66221, 89052, 2124,
    227092, 27787, 55580, 194880, 200558, 49887, 206262, 216183, 57817, 211087, 65777, 189253,
    31923, 145707, 21806, 119407, 41737, 156992, 57197, 28248, 215694, 152157, 99237, 56503,
    122759, 134016, 269011, 177577, 122994, 283470, 191340, 25806, 178229, 107156, 173287, 172275,
    103565, 263481, 226501, 6050, 271686, 232131, 261621, 232817, 233494, 132524, 62105, 23687,
    228481]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [181194, 70600, 18337, 7304, 42365, 26166, 47243, 43511, 68776, 18380, 18573, 18503, 63877,
    27286, 53835, 139740, 47492, 35474, 126841, 53965, 78815, 47362, 7552, 69043, 18656, 18950,
    35982, 181428, 53949, 7357, 24129, 18760, 107769, 94124, 78845, 7527, 100987, 96000, 94614,
    837, 127180, 110844, 8405, 74695, 113519, 180405, 194002, 183821, 24420, 54242, 64276, 187516,
    33990, 211521, 7540, 64599, 64385, 54702, 64533, 43689, 109007, 54622, 85836, 24680, 71651,
    48146, 27694, 8121, 41399, 215734, 64475, 205376, 164352, 204558, 106210, 48163, 100944,
    149199, 132782, 24449, 43809, 150256, 128857, 188218, 133208, 65397, 1097, 125829, 164809,
    30530, 182997, 33939, 71916, 48291, 76585, 151496, 183899, 70877, 155489, 86160, 34447,
    133829, 206850, 48593, 145066, 57718, 20550, 56175, 69399, 86258, 50299, 58108, 201077,
    131789, 92805, 19673, 48852, 48348, 194385, 87504, 85001, 66221, 69683, 113941, 200382,
    168431, 267259, 77327, 194859, 2197, 1673, 24742, 55251, 205248, 127094, 10104, 101197,
    195217, 48578, 49887, 108533, 88974, 222520, 12018, 189253, 3293, 28558, 56921, 262763,
    176191, 189962, 50742, 154658, 93004, 3382, 21746, 49727, 181757, 41752, 133290, 77665,
    194086, 120110, 48112, 24393, 44018, 79356, 113903, 88471, 27787, 111123, 210645, 206262,
    79308, 42531, 188984, 89113, 50037, 84762, 57817, 127117, 49441, 226758, 174968, 2564, 96795,
    247404, 166475, 177425, 80107, 177102, 122684, 207073, 175010, 174981, 21806, 80497, 119407,
    114818, 96553, 231496, 145826, 21930, 57189, 129270, 140787, 149309, 11599, 58371, 226044,
    260723, 77852, 95438, 268222, 271358, 269011, 184739, 177577, 13270, 220579, 207223, 38158,
    215060, 150924, 146138, 136868, 136896, 157346, 220692, 196082, 99946, 228633, 283470, 132908,
    268252, 67623, 289975, 287653, 276359, 160723, 158050, 111732, 51303, 282418, 189733, 274125,
    112466, 103565, 290463, 208251, 224441, 78630, 67878, 269802, 52083, 124459, 160577, 280014,
    120350, 278464, 52248, 283850, 289523, 121306, 211784, 82340, 126955, 247049, 71414, 287767,
    82496, 232817, 109301, 227973, 61897, 263607, 132524, 259354, 251657, 138485, 186523, 258494,
    238397, 225757, 154072, 205961, 268176, 62961, 188098, 125451, 42776, 63312, 125584, 166275,
    291230, 17840, 218247]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [78324, 203621, 63910, 46799, 181414, 47278, 159835, 108066, 63870, 100503, 78770, 85505, 47481,
    47015, 47701, 42409, 43075, 193617, 106059, 27426, 132752, 47613, 135053, 79055, 142306,
    205648, 34014, 106207, 66204, 1205, 108246, 48269, 70800, 19315, 172733, 100832, 161331,
    55353, 227092, 134438, 10122, 12091, 20833, 206830, 89674, 100923, 19690, 189864, 204412,
    144384, 113726, 54335, 194769, 203723, 1470, 55580, 133854, 131912, 206715, 9295, 145614,
    152067, 114414, 218408, 114696, 28248, 173637, 184914, 217169, 203963, 103241, 61101, 143609,
    62105, 275854, 274968]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [32784, 78324, 203621, 42350, 111616, 68828, 47278, 31141, 159835, 31380, 43190, 87379, 47015,
    7576, 64130, 24097, 72086, 70637, 83726, 111250, 78770, 78749, 135258, 85505, 69573, 193984,
    25012, 113666, 79055, 63937, 70885, 66204, 919, 34010, 119248, 100832, 37663, 140060, 48140,
    108246, 54575, 8451, 193420, 172733, 161331, 122021, 34468, 28518, 30450, 44414, 80086,
    206830, 177331, 156861, 177202, 277882, 284995, 103241, 289855, 277959, 61101, 103637, 82217,
    104130, 261621, 254000, 174544, 235044]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [47231, 78324, 111616, 42350, 68828, 46799, 47481, 43557, 31380, 43190, 200073, 72086, 70637,
    45628, 47701, 24097, 87379, 8331, 1205, 135258, 31190, 64130, 1372, 47620, 70885, 36132, 919,
    92439, 70995, 36330, 55924, 34468, 181700, 69573, 140060, 8451, 193617, 209802, 161331, 33544,
    2181, 119838, 154761, 28518, 30450, 12922, 212621, 50219, 152067, 169660, 156861, 177202,
    169897, 173467, 50978, 60635, 277959, 253346]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [63799, 18364, 203621, 45424, 42346, 63910, 64383, 47278, 181414, 46799, 88714, 54923, 85505,
    47481, 69062, 87379, 47015, 24097, 159835, 36021, 70637, 63937, 199806, 74987, 31190, 142306,
    64130, 106207, 36132, 92439, 54553, 55924, 106059, 8331, 48269, 144384, 175873, 209802,
    156595, 161331, 36330, 227092, 50219, 152067, 114414, 89674, 69573, 70885, 66204, 1372,
    200285, 48208, 8451, 8884, 54040, 194769, 33544, 101942, 55580, 133854, 131912, 34468, 145614,
    154761, 12091, 66529, 140328, 114700, 11508, 28248, 177202, 187655, 99898, 204821, 146258,
    277882, 213249, 213508, 202628, 143609, 6843, 275854, 274968]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [181194, 23947, 45424, 18364, 18337, 7304, 47278, 43511, 46799, 88714, 204496, 27286, 63910,
    64383, 85505, 47481, 100503, 176199, 47492, 18656, 139740, 159835, 64216, 24173, 35474,
    108076, 47362, 100526, 181428, 7357, 69062, 47015, 68906, 126841, 7527, 33505, 7552, 78815,
    43075, 7540, 54242, 94124, 100985, 27366, 8004, 24420, 54923, 113519, 54207, 19315, 36021,
    139943, 180405, 54335, 837, 142306, 47079, 27853, 166303, 18979, 47613, 194698, 106059, 29752,
    119895, 176552, 172733, 79055, 47449, 76584, 194002, 8151, 199806, 54432, 151697, 164352,
    63870, 24129, 96000, 106207, 8405, 181100, 211337, 211521, 71651, 65397, 1205, 1295, 27839,
    135270, 41399, 221995, 54040, 85836, 43116, 128990, 66355, 48146, 19509, 54702, 28057, 27426,
    33939, 48269, 113726, 25086, 8884, 194769, 187516, 228591, 2124, 10678, 74425, 206715, 187698,
    223511, 1063, 64385, 48112, 106210, 189864, 24962, 1097, 8443, 8121, 119926, 144384, 110852,
    76803, 100909, 183899, 55021, 204558, 94749, 1470, 135349, 55353, 140427, 66221, 69683,
    206850, 227092, 55251, 205248, 194880, 127094, 133854, 135784, 113376, 34202, 214448, 188984,
    216183, 145614, 109976, 151974, 12091, 176191, 50742, 37727, 193657, 193574, 114414, 177425,
    89985, 21746, 20833, 132677, 156815, 181757, 41752, 24871, 64599, 133208, 200285, 24393,
    94656, 70800, 24449, 85001, 235521, 89052, 142171, 113941, 88471, 94875, 2197, 249060, 159912,
    55580, 48490, 134438, 214334, 145066, 131912, 128129, 101235, 210645, 206262, 41694, 197523,
    9231, 96194, 49213, 194978, 9295, 200425, 248017, 101601, 50037, 21558, 57817, 69512, 11152,
    226758, 3293, 205975, 189962, 3971, 152067, 145691, 37751, 161666, 44533, 174981, 90060,
    145707, 89450, 49697, 122314, 119407, 50860, 206830, 65940, 156996, 21930, 77679, 212507,
    114661, 57197, 114700, 120110, 177466, 28248, 226022, 11599, 114512, 187655, 169914, 122759,
    99898, 77852, 274643, 289178, 262534, 271358, 269011, 177577, 207223, 155711, 278241, 201293,
    150924, 257426, 136870, 77920, 243293, 164725, 99944, 173668, 184914, 228633, 132898, 157600,
    268252, 178229, 203963, 173270, 110246, 108720, 38939, 213079, 158050, 210221, 189733, 290463,
    61101, 119588, 213508, 182693, 61777, 82427, 71414, 68051, 82496, 138190, 232817, 243743,
    229616, 233494, 275790, 240465, 143609, 275854, 186523, 190111, 76014, 285609, 289104, 154136,
    274968, 278548, 186922, 268176, 260057, 125584, 166275, 273533, 95847]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [33844, 18330, 7284, 35892, 111253, 24027, 53835, 181449, 78770, 369, 83738, 135053, 19107,
    209802, 100676, 64178, 48163, 18931, 35584, 189032, 112344, 33864, 168492, 125829, 24654,
    182997, 31492, 48304, 34014, 142330, 198225, 49275, 55821, 163895, 69457, 72550, 90126,
    140747, 111016, 119188, 184363, 60126, 107156, 111762, 42776, 228481]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [70600, 47243, 18380, 203621, 42365, 78770, 85611, 45453, 53835, 259819, 42409, 181449, 48163,
    24654, 64475, 79035, 43689, 35991, 64178, 168492, 125829, 73597, 194385, 64533, 70917, 111238,
    128857, 135935, 112344, 133290, 188218, 981, 24531, 25012, 100944, 74695, 109886, 48291,
    27717, 34014, 87504, 211210, 155489, 168431, 86160, 133829, 101197, 10122, 57718, 79308,
    89113, 87663, 222520, 84762, 12018, 49441, 189253, 2564, 166475, 41737, 119188, 203868,
    173449, 184363, 267794, 220692, 173637, 289975, 107156, 213249, 278464, 239235, 204076,
    283854, 124606, 251657, 42776]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [63799, 203621, 18380, 70600, 47243, 76, 26166, 42365, 35892, 193279, 53835, 107769, 48163,
    64276, 54622, 64475, 24097, 168492, 194385, 64533, 109007, 149199, 209802, 128857, 28558,
    63877, 41613, 125829, 30530, 175873, 199532, 133829, 101942, 10104, 48593, 57718, 49887,
    20550, 56175, 79308, 89113, 172877, 154761, 222520, 84762, 12018, 189253, 172883, 66529, 2564,
    166475, 133290, 140747, 177202, 268222, 289975, 278464, 239235, 104668, 174544, 221840]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [7265]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,8,-5) (1,0,1) R10.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,8,-7) (1,0,1) R10.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,8,-7) (1,0,1) R10.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,8,-5) (1,0,1) R10.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,8,-1) (1,0,1) R10.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,8,-3) (1,0,1) R10.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,8,-3) (1,0,1) R10.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,8,-1) (1,0,1) R10.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,8,7) (1,0,1) R10.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,8,5) (1,0,1) R10.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,8,5) (1,0,1) R10.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,8,7) (1,0,1) R10.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,4,3) (1,0,1) R10.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,8,3) (1,0,1) R10.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,8,1) (1,0,1) R10.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,8,1) (1,0,1) R10.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,8,3) (1,0,1) R10.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,4,1) (1,0,1) R10.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,8,3) (1,0,1) R10.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,8,1) (1,0,1) R10.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,8,1) (1,0,1) R10.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,8,3) (1,0,1) R10.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,4,1) (1,0,1) R10.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,8,7) (1,0,1) R10.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,8,5) (1,0,1) R10.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,8,5) (1,0,1) R10.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,8,7) (1,0,1) R10.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,4,3) (1,0,1) R10.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (5,2,5) (0,1,0) (1,0,1) R10.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (5,2,5) (0,1,0) (1,0,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo5.R10.PosY

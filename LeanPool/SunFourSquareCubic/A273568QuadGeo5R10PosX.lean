/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R10Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R10.PosX
/-- Packed bitset 0 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask0 : Nat := sunMask% [
  "fff999a8ff88aaf988a8fff8fffdffa8ff88ffffffeffdeffff988a9f9ffa8f9f8ecf988aff9fdfafbbaf8",
  "f9a8a8f989ffffffbff9faeefdcff9ffaffdf99ba89f8b8a99aa889f8a8f99ffdcdfce8a998fcfddeedfdd",
  "eef9f9af88d9fa89998a8f99feffffff9999bbf8f98a8c998b8fb99eceddcf8999aef5fd99ddff99f6f180",
  "40ff884ff3ff48ff84c8f9cf5ff5ef4fff82c9f9ff50f1f850f5f04ff1f4f2f3af4ff1a0e0f1a444f5cfff",
  "ffff62f3efcbf1a4ffff93199ff3ffffff888f8a3f9fff00ff8288fffbffdfe68f8f9a4fffef008ff22f8f",
  "828fcff6f2afbf00ffa2a19fc2058ffbg12/898faefcfdf6808fa08281a0c08fa8cfc1ffd4dfe4cccdedcf",
  "f5e4afa3a2e5f5efd291f080a1a1bf81f4ffa3b2888fa0a081a086f1a18f89b08289ef898fe4f4fff644ff",
  "e6f6f5e664ffee4ff5ff44ffe6ffffff4ff5e64ff5f6cdfdffccfdfe55f5f7cffdfef6f7e6cff5e6ecfdee",
  "55f5f7fffdfeffffffddf5eff4f990f0df9ff6d5d4ffffffffd1fff4ffd4faf999ffd5f4fff998f3f1bff0",
  "d1f0f4d194fffff4f2f3fafffffff0d192f4d191ffffb2f2d1dffff3b4g126/22efa2a2e3aa3aeffa7ff7f",
  "f22efa2aaebabefe7e6efefa233f7af22e3f632e7a22fe3f6f6f3a2ffffffa2e3a637f3b32fe7ba22e3efa",
  "be3a6fdf98888cfa88ac988facf99cfcdff98df88fcef99cfcdecffffff8df9af99dff98ac988g12/88c9a",
  "9a8c98g13/aaebff89c9acf4fbc8c08f88e2a3ee40af88cf83ff6aafaaeaababffffff6fa3aa41b3afffff",
  "ff60878f4f83fcf6f7eef08bafffa3af448ff97f939962a3efc9ffacf5f995319ff5a38784ffffff2f81ff",
  "f8ff8cffffffefc5ecff818421b1af208fff2f81872f81f4f2a3a63f91bda0f1852481956fe7f62381cfa9",
  "81b4f4fde40a8f88fb999f119f9b8f8fff00cf8088c98fcfedec0f81a001b1afffffff0081800ff3f4f2a3",
  "aa00a1b0e08182049fa10f81906283cf8f81a4f4ff89209f8f82f38b889fc90fb3ff009fcb8a9b89ffd7ed",
  "8f93894ff7ef22b3fb0093898f93fff3b3ab44f7fda093c90c93994fd7dd0293cf9993adg121/6fbe2808f",
  "f0b2a3ef849fc8ffffff80cfc08cc9c9dfd5fd8f81c081b1ef84c1ffa6a3e28f81f4f2abe28081e0a0f1c0",
  "f481c38ff1d09281cf8981e4f4f99022aff2828191208fd80f91fff28f90aabbbb4fcff40f859121b1bff0",
  "c1f000819f8fa1f5faa3b20281b1a2899066fff74fcfd40281dffffffffcffc4cccfc6cedfc4eccfccefef",
  "ff6eefefcccfcd4fcfe46fefe64dffef4ccfff4cdfc44fcff4ffefe65cffe4eccfc4cccfcdcfcfd64ecfcf",
  "efefe6fffdcc4fcfc4cff7e4cfcfcf4fc5ff4fcfe6cfcdcd4fcdeccfc5c44ff5ef4fc5f44fc5c44ff5f4ff",
  "efe64fc5e4ffc5f44fc5c54fc5d44fc5cfdfd5f5fcff88eebfafcf9b8feebfaacf9bffffffffd99b99ffff",
  "ffcffb88d9bbaff89bf8c8dba8cf9ffcfabbaacc9be8e8db88fc9b89cf9f98ca9fffc99bacfcf9cb42af82",
  "fffffff08f8a0fc1ff088f9688898bcfc5e60f818201f1af0081f29199932f83f6f2e3aa4f81e2a281c2g1",
  "8/99dfb7fdf99173ffb393f193ffffff1fffff11ff91dffddd5ff5f51ff1b39ff9bf93f1f191f9df1ff1ff",
  "f3f3b711f1b1b1f391f5f19f1fff9313f1df99f1b5f4f9a8808fa88281af01cfa82f91ff01afa89999f94f",
  "c5ec0f89a801b1af0281f8ffffffff9ffdffffff0081aafffffff4f1a90f81b8f6cdef8f83aefcf998ffff",
  "ff82c99200cf980fe1ff02cf9ff8cbf94fc5f40fc59001ffbf00c1f222e3b2fffffff2e3b208c1b0a1c190",
  "54c1950fc194ffffff89f1b6"]

/-- Packed bitset 1 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask1 : Nat := sunMask% [
  "fff999a8ff88aaf988a8fff8effdffa8ff88ffffffeffdeffff988a9f9ffa8f9f8a8f988aff9fdfafbbaf8",
  "f9a8a8f989ffffffbff9f8eefdcff9ffaffdf99b889f8b8a998a889f8a8f99ffccdfce88998fcfddeedfdd",
  "cef9f9af8899fa89998a8f99feffffff9999bbf8f98a8c998b8f999aceddcf8999aef5f991d9ff99f2f180",
  "40ff884ff1ff40ff80c8f98f5ff5ef4fff80c9f9ff50f1f050f1f04ff1f4f2f3af4ff1a0e0f18044f5cfff",
  "ffff62f3efc9f1a4ffff93119ff3ffffff888f8a0f9fff00ff8288fffbffdfe68f8f9a4fffef008ff20f8f",
  "820f8ff6f2afbf00ffa2a19f82058ff3g12/898faef4fdf4808fa08281a0808fa88f81ffd4dfe4cccdedcf",
  "f5e4afa3a2c5f5ef9091f08081a19f81f4ffa3b2808fa0a081a084f1a18f81b08281ef898fa4f4fdf644ff",
  "e6f6f5e644ffee4ff5ff44ffe6ffffff4ff5e64ff5f6cdfdffccfdfe55f5f7cffdfef6f7e64ff5e6ecfdee",
  "55f5f7fffdfeffffffddf5eff4f990f0df9ff6d5d4ffffffffd1fff4ffd4f8d999ffd5f4ffd998f1f1bff0",
  "d1f0f0d190ffdff4f2f3f2fffffff0d190f4d191ffffb2f2d1dffff1b4g126/22efa2a2e3a222effa7ff7f",
  "f22efa2aaebab6fe7e62fefa233f3af22e3f232e3a22fe3f6f2f3a2ffffffa2e3a237f3b32fe3b222e3efa",
  "be3a6fdf98888cf888ac988f8cf99cfcdff98df88f8cf99cfcdecffffff89f9af99dff988c988g12/88c9a",
  "9a8c98g13/aaebff89c9acf4fb88408f88e2a3aa408f884f83ff62afaaeaababffffff6fa3aa41b3afffff",
  "ff40838f4f83fcf6f7eef083afffa3af448ff95f939962a3efc9ffacf5f995319ff5a38184ffffff2f81ff",
  "f8ff8cffffff6fc5e4ff818421b1af208fff2f81852f81f4f2a3a63f91b5a0f1852481956fe7f62381cfa9",
  "81b4f4fdc4008f80fb999f119f990f8fff008f8088898fcfcdec0f818001b1afffffff0081800ff1f4f2a3",
  "a20081b0a08180049f810f81900281cf8981a4f4ff89009f8f82f389889f890f93ff009f89889b89ffd7ed",
  "0f93894ff7ef22b3fb0093890f93fdf3b3ab44d7fda093890493994fd7dd0293cf9993adg121/6fbe2808f",
  "f0a2a3ef809fc8ffffff808fc08889c9dfd5f58f81c081b1ef8081ffa2a3e28f81f4f2a3e28081e0a0f1c0",
  "f481c18ff1d09281cf8981e4f4f99022aff2828191008f980f91fff08f90aabbbb4fcff40f819101b1bff0",
  "81f000819f0f81f5f2a3b20081b1a0819066f7f74fcfd40281dffffffffcffc44ccfc4cedfc44ccfcc6fef",
  "ff6eefefcccfcd4fcfe46fefe64dffef4ccfff4cdfc44fcff4ffefe65cffe4eccfc44ccfc54fcfd44ecfcf",
  "efefe6fffdcc4fcfc4cff5c44fcfcf4fc5ff4fcfc4cfcdcd4fc5e44fc5c44ff5ef4fc5f44fc5c44fd5f4ff",
  "e7e64fc5e4ffc5f44fc5c54fc5d44fc5cfdfd5f5fcff88eabfafcf9b8feabfaacf9bffffffffd99b99ffff",
  "ffcffb88d9bbaff89bf8c89b88cf9bfcfabbaac89ba8e89b88fc9b89cf9f98ca9fffc99bacfcf98b008f82",
  "fffffff08f8a0f81ff008f9288898b4fc5e60f818201b1af0081f21191930f81f6f2a3a20f81a2a08182g1",
  "8/999fb7f5f99133ffb393f191ffffff1fffff11ff91dffddd5ff5f51ff1919ff9bf11f1f111f19f1ff1f5",
  "f3f3b311f1b1b1f191f5f19f1fff9113f1df99f1b5f4f9a8008fa88281af018fa80f91ff018fa89999f94f",
  "c5ec0f81a801b1af0081f8ffffffff9ffdffffff0081a8fffffff4f1a90f81b8f6c5ef8f81acfcf998ffff",
  "ff82c19000cf980fc1ff00cf9ff8c9f94fc5f40fc19001ffbf00c1f022e3b2fffffff2e3b200c1b0a1c190",
  "14c1910fc190ffffff89f1b4"]

/-- Packed bitset 2 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask2 : Nat := sunMask% [
  "fffbfbbbfffbbbfbffbffffbg29/bbg14/bg19/bbg14/bfbg15/9fbffdfff9ff9ffffbfffdfdfffdfffff9",
  "f99ffffffffdfdg15/9ff9fbg14/99fbg15/bg15/7ffffddfffffffbff77ffff5fffffdfffffdff9g14/d9",
  "ffff53f9ff5ffdg17/9g23/bg13/3fffff3g12/7fffff77fff7g17/b7fffff77g27/bg151/7ffffddfff7f",
  "ffdff7g12/5fff7g12/dffff7fdfffffdfdg23/df7g31/7fbfbfffffff7dg16/5fff7fffbg13/bfbffffff",
  "dg28/ddg154/3fff3ffffff3bfffbfffffffbg21/b33ffff33fffffffffbg35/bg15/9ff99fffb9bf9ffff",
  "ffffdfffffddg28/99ffffdffdg15/9ffffbdg47/bbfffdfdg11/bg29/9g16/d9g17/bffbg18/bbdfffff9",
  "g35/9fffbbbfffbb9fffff9dg16/99fdbffffdg38/9fffffbffbffdffffffff3g17/3ffbg11/9ff9g14/bf",
  "f9ffdg14/3g20/dfff9g11/7fffff5ffffbff9g11/dffd5fffffffbffb9f9ff9g20/dffdffffff7g143/b1",
  "dffbb7fbffbffffbffffffd5fff3ffdfffffffff9fdfffb1fffffdddfffffbf3g13/9fdfbbdg13/bfbb3g1",
  "6/bffffbdff9f73fffff7g10/3g12/bffff33ffffffff9fb1ff9g17/9fbg12/7ffff7g29/dg43/dfffffff",
  "ffdg19/dfffdg156/df9g38/9fbbfffffdbfbdfdffdg13/dfffdg14/bffbg15/dffdbg16/dfffffd9ffff9",
  "f9dffffffff9f9fff99g10/9f9dg16/bfffbf9g39/dffdg14/dffffddg17/dfffffdffdffdffdg53/dfdff",
  "ffffffdffff7g10/d5fffddfddffffffffdffffdd5ffffd7ddfdg19/dfdg152/"]

/-- Packed bitset 3 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask3 : Nat := sunMask% [
  "fffffbbffffbfbfbffbffffbg29/bbg14/bg20/bg16/bg147/bffffffffdfffffdffffffff9g14/dfffffd",
  "ffbg311/dff7g12/5fff7g17/7fdfffffdg59/7g11/7g17/5g23/bg35/ddg165/3bfffbg29/bb3ffff77g4",
  "5/bg15/dffffffffdffdg14/ddg28/ddg23/dfffffdg47/bbfffdfdg11/bg29/9g16/ddg20/bg18/bg43/b",
  "fffbfbg11/9g20/dbg49/bffbffdg26/3ffbg11/9ff9g60/9g17/dfffffff9g23/bffbbf9ff9g30/7g143/",
  "bffffbbfffffbffffbfffffff7fff7g12/bffffff3g13/bf3g18/bg14/bfbb3g16/bfffffdffff73g16/7g",
  "12/bffffbbg11/3ffbg37/7g29/dg43/dfffffffffdg180/df9g38/bfbbffffffbg21/dfffdg17/bg15/dg",
  "27/9ffffff9dffffffffbfbg15/bfdg21/bf9g150/dfdffffffffdffff7g10/d7fffddfddg14/d5ffffd7f",
  "ffdg174/"]

/-- Packed bitset 4 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask4 : Nat := sunMask% [
  "fffbfbbffffbfffbffbg34/bbg14/bg20/bg14/bfbg15/9fbffffffbffbffffbfffdfdfffffffff9f99g26",
  "/bff9fbg33/bg29/bffffffffdg11/dff9g14/dfffffdffbg61/3g29/7g17/bg201/dff7g16/7g17/7g105",
  "/bg22/dg29/dg165/3g35/3fffff3g46/bg15/dffffffffdffdffffffffdg35/dfffffdffdg74/dfdg11/b",
  "g68/bg18/bfffffff9g35/bfffbfbfffbf9fffff9dg20/bg43/dg11/dffffffff7g17/7g17/dg20/dg39/9",
  "g25/9g15/5fffffffbfffdf9ff9g174/bfffffbffbffbg29/bfffffbg14/bg20/bg14/bg20/bg10/73g16/",
  "3g12/bffff33g52/7g29/dg53/dg180/dfdg41/bfffffdbg43/bg48/bf9dffffffffbfbg15/bfbdg20/bf9",
  "g39/dffdg20/dg17/dg11/dffdg85/ddfddg14/dfffffdfdg177/"]

/-- Packed bitset 5 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask5 : Nat := sunMask% [
  "fffffbbffffbbbfbffbffffbg29/bbg14/bg20/bg14/bfbg147/bffffffffdfffffdffffffffdg14/dffff",
  "ffff9g23/dg23/bg249/7fffffffff7fffdff7g12/5fff7g17/7fdg31/dg33/7g11/7dg16/5g23/bg36/dg",
  "154/7g10/3bg11/bg21/b33ffff77g45/bg15/dffffffffdffdffffffffdfffffddg34/dffdg70/bfffdfd",
  "g11/bg29/9g17/dg20/bg62/bfffbfbg11/9dg16/ddfdbg43/dfffffbffbffdffffffff3g17/3ffbg14/9g",
  "17/dffdg14/3g24/9g11/7fffff5fffffff9g15/5fffffffbffb9f9ff9g174/b7fffbbfffffbffffbfffff",
  "ff7fff3g12/bg20/bf3g18/bg14/bfbf3g16/bffffffff9f73fffff7g10/3g12/bffff33ffffffff9fbdff",
  "9g17/dg19/7g29/dg53/dg180/df9g40/bbfffffdbfbg23/dg17/bg15/dg27/9ffffff9dffffffffbfbg15",
  "/bfbdg20/bf9g39/dffdg20/dg17/dffffffffdffdffdg64/dffff7g10/dfffffdfddg14/d5fffff7ddfdg",
  "174/"]

/-- Packed bitset 6 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask6 : Nat := sunMask% [
  "g128/dg15/dfdg21/dg72/7g17/7ffffdg11/dg17/dfffffd7g89/7fff7g24/77g184/dg11/7g12/5fff7g",
  "12/dffff7fdg65/7g29/5g59/ddg202/7ffff77g64/ddg16/dffffffdg28/ddg29/dg52/dfdg101/dfffff",
  "dg35/dg44/dg38/dg11/dg26/7g74/dfffdg25/dg11/dffdg48/7g144/dfffff7g17/5g23/dfffffdg29/d",
  "g17/7g22/dffff7g17/7g71/7g29/dg43/dg190/dg138/dffffffdg11/dg41/dg152/dg13/7g11/5fffddf",
  "dfffffffffdg11/d7g178/"]

/-- Packed bitset 7 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask7 : Nat := sunMask% [
  "fffb9fbfffcfffffffbg15/cg25/bffffffffb9g16/bag16/bg18/9bbf9fffbf9bfabf9f8fffffffffdfce",
  "g22/afbfdbfbff9bcaffdfffffffffbfbbbbffffffbfbbfffffbbeffdfcg11/99dffff9fff3f0ffffaafff",
  "fff5fffc5g18/dfffff7ffbfafffffa7ff7fcfff7ff7ff3a2fff3ag16/7efdff7ffffffbbfffffbffffffb",
  "fafeag11/ag22/efbfffffffaffaffefffffffffbfffbabfffebbfaffbg14/afffffffffbfffff9ffbffdg",
  "11/dg29/dffbg20/bfffffbffbfffffbfffffbffffffff9g10/6dffffefff7f7ffffeg11/e7g18/dfffffd",
  "ffffe5ff7f7dffffefff7f6ffffeeffffef7ff7fffffffeffffffdff7fffffbb2ffdf9fffd7fcg40/bfffd",
  "ff4ffffd4fffffdfffffeg10/93ffd399ffffb2ffdffffff3g130/efa2bff3fa3ffffaffffffbfefebg18/",
  "3fffaf3febf63fefaf7ff7fffff7f6ffffffbff3a73ff3bbfff7bbffe7efbfe3fffffb8a9fffba9ffbfeff",
  "ff9bffffff9fffeag18/9fffaf9ffffbdfff9bg12/bfffabbfffag19/9ffbffffffefdf8f98ffb3fe5fefc",
  "g46/78g10/7feffabaffff3af5fffffffbbbbfff7efdffffffffb9d3f9g45/3fbfbf3f8fffff838f7fc7fc",
  "ffe7f6bfbbbfbfff853fafbfffe7f6ffa7efff83g10/dfecffdfffffdfdg11/d4g22/efffffffffe7ecfff",
  "7fcffe7feffe7ffffffdfffffedffffffffd7dg11/8f7fdfdfdff7ff9fbff9ffffff5fdfcg19/5fffefffb",
  "bfbdf9b99g15/7ffbff3c99f9f99fff7ffffffcf9f93g247/43ffff2dff7f13ffffag10/d0g18/3fffbfff",
  "fff0ffffffdff7fdfff7f67ff7b3bfff91g11/7fff7dg11/e4dfcffedfdffcg12/7fffeg19/7fffef5fcff",
  "fdfffec5fcfffffeff67fffefffffe5ffdfefffeff6ffffeg11/dd5fcfcffff7ffdfcfcfffffff5fdfe7g2",
  "6/eff77fe7c55ff7fdffeff77fe7e7fffff55fc7cdffe7ffffcfcg11/88g14/bfaag32/bfafffdbfadfdfe",
  "edg10/effbfeafffb99ff9f8bffffbaff9fffff9ffffffbef7fafeg19/7fag35/bfbfffeffffff7ff7fa3e",
  "ffff3eg28/bf9ffffbb9ffbfbg12/bffffbg18/dg10/d9ffbdg13/bffbbfbffbddffffdfffffbbg18/dfdf",
  "ffdff7ffdffffdffffff5ffffdg18/dfffff5fdffdffffffffdffdffffff7ff7g11/7fdg21/bdg13/1fff9",
  "bffffff5fdfdg19/1fffbf1fdbf33ffff3fffffffff7f7fffffffff7d75fd39ffff3f7ffffff9ff3ff"]

/-- Packed bitset 8 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask8 : Nat := sunMask% [
  "fffbbfbg62/bbg34/bg19/bbfbfffbfbbffbfbg47/9bfbg24/bfbffffffbg18/dg10/bf5g16/d5g18/dg39",
  "/bg29/bg30/bg62/bffbg143/7g29/7g18/dfffffdg63/bg53/bfffdg35/df9g149/b3bffbff3g16/bg18/",
  "3fffff3fffffffffbg23/bg11/bbg15/b9fbfffbb9ffbg44/9fffffffff9g19/bg37/bfbbfffbff7g51/9g",
  "25/dffffffffbbbg18/bg47/bfbfffbf9fffff9b9g19/bfffbdbfbfbg33/dg20/5g35/dg52/9fffffffdff",
  "fffbfbg13/dg19/5fffffffbfffdf9f99g24/9f9f99g263/7bffff3fffff73g15/d3g18/3fffbg36/7g11/",
  "7g24/dffffdg36/7fffff5fffffdffffdg23/7g11/7g136/9g51/bfbfffdfffdfdg29/9f9bffffbbg80/bf",
  "bg52/bffffffbbdg41/dg11/9g23/bffffdg10/bbg47/dg24/5fdg61/dg13/3g15/dg61/dfffdffffbg14/"]

/-- Packed bitset 9 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask9 : Nat := sunMask% [
  "fffbffbg27/eg25/bg44/bg22/bfffffbbfbff9fcg35/effffffbffdfffffdg23/bffffffbbfffffcg12/d",
  "fffffffff7f5g12/7ffff5g18/dg10/effffff7ffffdg15/7g17/7fffff7ffffffbg13/bfafeg12/ag22/e",
  "fbfffffffaffbffeg21/bfbffbg14/ag18/bffdg41/dg44/bffffffff9g20/7g18/eg19/dg11/5ff7ffdff",
  "ffffff7g14/7g17/dff7fffffbffffffbg54/7g28/b7ffff9dffffb7fffffffff3g130/efa3fff3fa3g11/",
  "bfffeg19/3fffef3ffff63fefag10/7f6fffffffff3f7fffffffff7bbffe7efbff3ffffffdbg16/dffffff",
  "fbffffbg18/dfffff9ffffbffffdg43/dg13/bfbfffb3ff5fffcg47/8g10/7g11/3bg10/bbbfff7efdffff",
  "ffffbfd3fbg45/3fbfff3f9fffffd3df7ffffdfff7f7g11/5g14/b7ffff93g37/4g33/7fdfffffefff7g19",
  "/dfffffffff7g374/3g11/3g15/dg19/3g17/dffffffff7g29/7dg12/4ffefffffdffcg12/7g23/7fffff5",
  "fffffdffffdffdfffffeff6g23/7g16/dd7fefeffff7ffdfcfcfffffffffdfeg31/7fe7c7ffffffffeff7g",
  "11/5g28/99g14/bg35/bffffffffbdfdfffdg25/bf9bffffbfffffffff9ffffffbef7fbg21/7fbg35/bfbg",
  "10/7g11/3g29/bf9ffffbbfffffbg36/dg11/dfffdg29/dfffffbbg27/7g14/7g29/7g63/dg13/3g11/7fd",
  "g27/7fffff3ffff3fffffffff7f7fffffffff7f7fffffffffbffffffffbff3ff"]

/-- Packed bitset 10 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask10 : Nat := sunMask% [
  "fffbffbg11/bg50/bg35/bg20/bfbfffffffffbf9fag35/effffbfbffdg27/bfbffffffbbfffdfcg11/bg1",
  "0/3f6ffffaeffffff7fffe7g27/bfeg15/7fffff7e6fff3g17/7g263/7g18/eg31/5ff7g11/7ffffffefff",
  "ffff7g27/bbffffbffff7fdg47/dg32/df99ffffb3g142/a3fffbfe3g11/bfffeg19/3fffff3ffffe3fffe",
  "g10/7g11/3g11/7bbg16/dfbfffbbfffbfffffffbffffff9ffffbg22/ef9ffffbffffdg17/eg46/3fe5fef",
  "eg46/7cg10/7g23/bbbfff7eg13/bg47/bfbfffbfdfffffdbdg63/dfffffdg13/d4g22/eg11/edffffffff",
  "efffffe7g23/7dg372/63ffff3ffffff3ffffag10/d2g18/3g10/ag21/7g37/4ffefffffdffcg12/7g23/7",
  "g25/eg17/dffffffff7g137/9g16/bbg32/bffffffbfbdg31/9f9bffffbbg15/bff7fffeg21/bg35/bg12/",
  "7fffff7fffff3g29/bffffffbbg42/dg11/dfffdg29/dfffffbbg27/7ffdg11/5ffffdg18/dfffff5fdffd",
  "g21/7g13/dg22/dg13/9ffffbffffff5fdg60/7ff5fffdffff3f7g12/"]

/-- Packed bitset 11 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask11 : Nat := sunMask% [
  "fffbg56/bg44/bg18/9bffdfffffbffaff9feg11/ceg32/bbfbg26/bffffffbbfffffeg12/bdffff9fff7f",
  "0g16/e5g18/dg16/bg39/7effff7ffffffbbg14/efeg12/ag22/efffffffffaffbg26/bffbg14/ag21/dg7",
  "1/bg14/bffffffff9g10/6dffffffff7ffffffeg11/e7g18/dg26/7g14/7g17/dff7fffffbbfffff9g47/b",
  "g41/bg147/efaafffffa3g15/ebg18/3fffff3fefffffffag10/7ffffffffbfffbf3ffffbfff7bbfff7efb",
  "ff3fffffbcefffffefffffeg16/eag18/bfffef9g10/bg18/bg23/9ffbffffffffdfbf9dfff7ff5fffeg47",
  "/ag23/bfffffffffbbbbfff7eg13/bfdg45/3fbfff3f8fffffa3afffffffffe7ffffffffbfffb5bfafbfff",
  "f7f6fff7efffc3g37/4g45/7g29/7g16/dfdfffffffdg15/cg19/dfffeg36/dg18/dfdg248/7bffffbffff",
  "ff3g15/dbg18/3fffbg22/7g25/7fff7g252/8ag16/eg35/ag11/eg29/abffffbag15/bffffag59/bfbg10",
  "/7g43/bffffbbfffffbg17/bg18/dg51/bbg18/dfdg26/dg24/5fdg60/bdg13/1g15/dg25/5fffff3ffff3",
  "fffffffff7g14/7ffffffffbffffffff9ff3ff"]

/-- Packed bitset 12 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask12 : Nat := sunMask% [
  "fffbbbbfffbbbbfbffbg11/bg22/bg15/bfbg18/bffbg11/bfbg24/dffdg14/dddfffdfdddfdg12/dfffff",
  "ffdfffffddg13/dfddfffffdffdg27/99ffffbbfffbf5ffffbbffffff5ffff5ffffff5g10/3dfffffdff9f",
  "9fffffbg12/dffdf5fff9bg16/bg249/5fffffffff7f7fdf777g11/5fff7ffffff7ffff77ffff7ddffffdf",
  "ffff5ffdf7g12/dg11/5g24/7ffb3fffffff7dffdg13/5fff7fbfb9g14/bffbfffdffdg26/dfdfffffb3ff",
  "fff3g139/7ffb3bffbff3bg10/bbffffbbffbffffff7ffffff3bffff3fffff3g12/7g14/bg11/bbg13/df9",
  "9fbfffbb9bf9fffbfffbffffff9bfffffdff9fdg17/9fffff9ff9dg13/dffdffbffbg15/bfbfffffffff5g",
  "11/3fbff77g18/bbg26/7f9fdffffffff7fffff7dg19/bbf7bg15/bfffffbf9ffdg29/dffbfffbfbfffbf9",
  "fffff99dg15/ddfdbfff9fffffbg33/dfff7g11/5fdff5dffddfdffffd7ffff75g11/7ffff5g12/dffdfdf",
  "fdddg12/7g258/b7fffbb3fbffbffffbffffffb7fff3g12/bffff3bbffffbffbfffffbf3g18/bg14/bf3f3",
  "g11/5fff7b7fff3f7f9f737g11/7fff3bfffbfdfffff3ffff33dffbffff9fbdff9dg13/dffdffbff99g12/",
  "7f7g11/dfff5fffff7ffdffdg19/ddffffffff5fffff7ffffffffdffffffffdg20/dfffffdffffffff7g13",
  "3/dffb9ffffbg11/bbg31/bbfbfff9bfbg20/dffdffffffff9f9bffffbbg17/bg24/b99fffb99d9g25/bfb",
  "ddbg14/dfffbf9fdg26/df9bfffffbbdffdg20/dg10/dfffffbdfffbffffdff9ffdg20/bffbbg11/bbfffb",
  "g15/7ffffdfddff77g10/57fffddffdff5ffffdffffff5dffff5fddfdg18/d7fdg13/dg19/dfddfffffff9",
  "bd9f7g12/13dfffffffff5ffff73ffff3g33/df7ffdddf5fdfd7fffbf7g12/"]

/-- Packed bitset 13 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask13 : Nat := sunMask% [
  "fffffbffffffbfffffbg34/bg36/bg16/bg147/bf7g12/dffff7g17/7dffffffff9g23/df7g271/5g11/7f",
  "dff7g12/5g23/dg28/dg36/7g11/7g17/5fff7g19/bg45/bfffff3g139/7g10/3bg11/bg22/3bg51/bg13/",
  "df9ffbffffb9bf9g14/dg29/bfffffdffdg20/bg203/bg14/dg17/dfdbg64/7g17/7g17/dg17/dg276/bff",
  "ffbbfffffbffffbffffffbg17/bfffffbbg13/bfbg33/bfbg18/bffff3fffbf73g16/7g12/bffff33fffff",
  "fff9fbdff9g14/dffdffbg16/7g17/7fffff7fffffdg35/7g17/dg35/7g187/bfffffffbfbg23/dg11/bff",
  "fffbg42/b9fffffffdg26/bffdg20/bg32/bfffffffbdffdg20/dg17/dffffffffdff9ffdg37/bg19/7g10",
  "/77g10/57fffddg17/7fffff7ffffdg18/dg155/"]

/-- Packed bitset 14 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask14 : Nat := sunMask% [
  "ffffbg13/bg116/dg39/dfffffffdfffffdg26/dg27/bbffffbbfffbf7ffffbbffffff7ffff7g27/bfbfff",
  "ffbg17/7fffbg267/7g11/7fdg15/5g23/dg10/7ffdg26/7g27/bbg11/dg37/bfffffffffdg34/bbfffffb",
  "g139/7ffb3ffffff3g11/bbg15/7ffffff3bg23/7g26/bbg15/99fbfffbbfbfbfffffffbffffffdg29/bff",
  "ffffffdg23/bg27/dg11/bg92/bbg26/9ffdg29/dffffffbfbg11/d9g64/dg17/dff5g11/dg23/5g21/ddg",
  "386/dfff7f7fff3f7fbf73g16/7ffffffdg11/3dfffffff9fbdff9g23/9dg14/7g11/dfff5ffffffffdffd",
  "g29/5g44/dfffffdffffffff7g133/dfff9ffffbg11/bbg31/bbfffffdbfbg32/df9bffffbbg43/bbg35/b",
  "g23/bg28/df9ffffffbbfffdg31/dffffffdffffffffdff9ffdg23/bg12/bbg19/7fffffffdg14/57fffdf",
  "fffff5g17/7g40/dg19/dfddffffffffbdbg14/13dfffffffff5ffff7g44/dfdf5fdfdg19/"]

/-- Packed bitset 15 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask15 : Nat := sunMask% [
  "fffffbffffffbg94/bg143/bfffff7fffffbffffff7ffff7ffffff7g20/bfbg23/7fffbg267/7g11/7fdg1",
  "5/5g10/7g12/dg10/7ffdg14/dg11/dg40/dg13/dg23/bg45/bfffffbg139/7g10/3g11/bbg15/7ffffff3",
  "bg23/7g27/bg15/9ffbffffbg11/bffffffdg29/bffffffffdg23/bg193/dg21/9g19/dg48/7g11/5g23/5",
  "g16/5g12/dffffdfffdg13/7g264/b7ffffbg11/b7g22/bg16/bg35/bg17/7fffff3fffbf73g16/7ffffff",
  "dg11/3ffffffff9fbdff9g14/dffffffff9g27/dfff5fffff7fffffdg29/5g59/7g133/dfffdg49/bfffff",
  "ffbg25/dg35/bg25/bg39/bg49/df9fffffffbfffdg31/dffffffdffffffffdfffffdg37/bg24/dg17/57f",
  "ffdffffff5g11/7fffff7g23/d7g35/dfdffffffff9bf9g26/5ffff7g41/7fffdffdffff7g18/"]

/-- Packed bitset 16 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask16 : Nat := sunMask% [
  "fffbbbbfffbfbffbffbg11/bg38/bg35/bfbg24/dffdg14/dfdfffdfddg29/dg26/dg27/9g10/bf5ffffbf",
  "ffffffdffff5g18/dfffffdff9fdg28/bg280/dg19/7g24/dg63/b3ffffffffdg24/b9g17/bfffdg29/dfd",
  "fffffbbfffff3g142/bfbffbff3g17/bfffbg13/3fffff3g33/bg11/bbg15/99fbfffbb9ffbg14/9ffffff",
  "fffbg19/9ffffffffdg20/bg44/bg22/bbg66/bbg18/bfffffff9g39/bfbfffbf9fffff99g20/bfff9ffff",
  "fbg33/dg20/7ffffdg30/dg20/dfdg271/bffffbbffbffbffffbffffffbffff3g24/bffbfffffbf3g18/bg",
  "14/bfbg18/bffff3fff9f73g16/3g18/3fffbffff9fbdff9g20/bfff9g12/7g29/dg53/dg35/7g136/b9g1",
  "6/bbg32/bfbfffdbfbg32/9f9bffffbbg42/bfbfffbfbfbg25/bfbg21/bfbg39/dffdg20/dg17/dfffffff",
  "fdffdffdg80/5ffffddffdg14/dfffff5fddfdg174/"]

/-- Packed bitset 17 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask17 : Nat := sunMask% [
  "fffbfbbfffbbfffbfbg16/ebg16/ebbfffffbffffffffbbg19/bfffabfffffffffbg17/bbbffdfcfbfbbfa",
  "9f9fefdfdfffffffce9ffbffffffffdfffeeg12/bfbbaag22/aaffffffffbbbfffffefffffeeffffdfdfff",
  "fffff3ffffffffdfffffffffcfdffbffffffffdfff8fdfffff5fffff7ff7g11/7g12/ag16/7effff7fffff",
  "fb3g14/efeg12/2g14/efba7fffef7fafff7fafa6ffffffffeg13/eag20/efeeg12/9fffffffffefdg15/e",
  "g10/3bg13/bffbag10/7ffffffffbfffbg10/bbfffffffdfffefffffffdffffefff7ff7fffffdfffffffff",
  "e6g12/dff7f7dfffffdg20/7g12/eeg11/effffffdfffeffffbbfffff9g28/b9g10/b9fffffbfffdg49/dg",
  "137/abbffffa3g15/a2ffffeg11/ef3fffff3feffffff7aafffffffff7ffffffffbfffafffffffffe7baff",
  "ffffffe7fefffb8f9fcfb89fdffeffcfffdfcfffffffa8ffffbg19/9fdfffffffaag18/bg23/dfefecffff",
  "cfdfff89fff7ffffffefdfdg11/bbg10/b3ab7fffafffffffffbfag10/7g22/bbbbg18/bfdffdbf87f6fff",
  "fffffcg23/839f3fbfff3f8fffffa3b7ffffffffe7ffffffffbfffbdffffffffe7f6ffe7dfffd7fdffffe4",
  "ffdfafffdg11/cfffffff88ffcf8fffffffffcfa2ffffafffffffffefaafffffffff7g12/aag10/bfffe7g",
  "12/cfffdfcf9ffffbdfffffdfffffffffcf9f9f89ffffffdfdfdd5fffefffbfffffbfbbg40/cfdfdfeg127",
  "/bfffffbff3ffbg17/bg23/dffffffff3g20/bg23/dg10/7bffffbdffff33g15/93g12/bff7b33fffbg22/",
  "7g25/7fff7g20/dffffcffffffffefffffffefdfffcdffffffffefee5fffef5fefffffffeeffffffffeg13",
  "/eeffffffffeffeffefcg131/8affffffdffbffffffeg13/dffbf9fffffffffbcfdfffag11/eeg34/bafff",
  "fffdfffecffffffdfeg11/dfffdfffffffff9fbf8f9fffffff9fa7dfffffff9f9fffbfbfbg10/7ffffffff",
  "bg23/dfdg15/dg23/dg14/7f7dfffffdg34/dg11/7fff7ffdff7fdfffffdg12/3g15/bddfdbffffffff9fd",
  "fbfffffff5fdg42/7ffffffffdffffffffb9fffffff9fdbfb1g15/9fffdbfbfffffffff7b7ffffff5fdfff",
  "3fffb3fffffffff7g23/bffffffffdff7ff"]

/-- Packed bitset 18 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask18 : Nat := sunMask% [
  "g128/dg15/dfdfffffffffdg11/dg75/dg19/dg11/dg17/dfffff5fffff7g88/7g18/7g11/7ffff7g174/d",
  "g11/7fffffdg10/7g12/dffff7dfffffdg423/dfdffffdg12/dg35/dg63/dfdfffddg12/dfdg101/dfffff",
  "dg11/dg23/dfdf7g16/7g23/dg38/dg11/dg26/7g74/dfdfdg11/dg13/dg11/dfdd5g245/dg71/dffff7g1",
  "7/7g18/7g52/7g256/dfffffffdg39/dg73/dg17/dg13/dfffffffffdfffdg192/dg29/ddfdfffffffffdg",
  "11/dg179/"]

/-- Packed bitset 19 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask19 : Nat := sunMask% [
  "fffbg30/eg17/efbfffffbffffffffbbg34/bg18/bbffdfcfffbffaffbfeg11/cefffbg12/eeg40/bbffff",
  "fffffbbfffffeg13/dffffffff7g18/cfdg11/dfffcfdfffff7fffff7ff7g41/7effff7fffffffbg14/eg1",
  "4/2g18/7fffff7fffff7faff7ffffffffeg35/eg15/9g77/bg14/bffffffffdg11/dffffffff7g18/e7g12",
  "/dffff7dfffffdg20/7g32/dffffffffbbfffff9g28/bbg11/dfffffbfffdg187/abbffffa3g15/eaffffe",
  "g11/ef3fffff3fefffffffag10/7ffffffffbfffbg10/7bbg15/bcfbfcffaffdffeffeg13/eag24/9fdfff",
  "ffffebg18/bg23/dfefffffffdfdfff89g10/eg29/eg51/bbbbg18/bfdg41/dfdf3fbfff3f8fffffa3g10/",
  "e7ffffffffbfffbdffffffffe7f6fff7dfffd7g10/dfffffdg20/cg17/6g14/eg12/7g29/7g16/dfdfdg21",
  "/cf9fff8fffffffdfdfdd5fffefffbfffffbfbbg42/dfdg255/dfffff3g15/dbg17/73fffbg22/7g25/7ff",
  "f7g252/8fffffffdfffffffffeg16/bg12/cfffffag11/eg35/bag20/eg27/bfafbg27/bfbg10/7fffffff",
  "fbg41/dg23/dg17/dg83/bg16/ddffbffffffffdfdfffffffff5fdg60/bdfffffff9fdffb3g19/dg14/7ff",
  "ffff5fffff7fffb3fffffffff7g23/bffffffffdff7ff"]

/-- Packed bitset 20 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask20 : Nat := sunMask% [
  "fffbffbfffbffffbg38/bg14/bbg34/bg17/bfbffdfffbfbbffbfbg15/9ffbg26/bfbbfbg32/bbg18/dfdf",
  "fffffffbg18/dfdffbg12/bfdfffff7fffff7g27/bg29/b3g29/3g18/7fffff7fffff7ffff7g60/bg77/bg",
  "14/bg20/dg28/7g17/7dfffffdg63/bg34/b9g11/bfffffbfffdg187/bbffffff3g16/bg18/3fffff3ffff",
  "fffffbg23/bg11/bbg15/b9f9fffbb9g27/bg19/9g29/bg33/dfdfff99g38/bg53/bbbbg18/bfdg41/bfff",
  "3fbfffbf9fffffbbg20/bfffbdg38/dg19/ddffffdg12/7g74/dfdfdg21/dfff9f9g13/5fffffffbfffffb",
  "fbbg174/bfffffbffbffbg50/bg20/bg35/bffffbdffff73g15/d3g12/bfffb33fffbg48/7g24/dffffdg1",
  "8/dg17/7fffff5g183/9fffffffdffbg42/bg47/bbg46/dfbf9f9fffffffbfbg15/bfbfbg19/bg41/dg23/",
  "dg17/dg40/dg59/ddfdg21/5fdg177/"]

/-- Packed bitset 21 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask21 : Nat := sunMask% [
  "g128/dfdffffffeg16/deg17/eg17/eg52/dfdffffffff7g18/dfdg11/dfffdfdfffff7fffff7ff7g41/7g",
  "43/7g35/7g60/dg101/dg11/dg47/dfffffdg423/dfdffffefffffeg17/eg24/dg10/eg42/dfffffffffdf",
  "dfffddg116/dffdg14/eg23/c7df7fffffffefffffe7g10/eg14/dfffffffff7fffff7dfffd7fffffffcff",
  "ffffffdg11/eg11/cg11/effeg27/7g29/7g16/dfffdg21/dg13/dfdfdd5g317/dffff7g16/d7g15/7f77g",
  "26/7g25/7fff7g252/dg47/dg18/eg35/effffffdg11/dfeg25/dg13/dfefffffffffdg55/dg15/dg23/dg",
  "17/dg56/7fffff7fffffffdg29/ddg11/dfdfffffffffdg44/7ffffffffdg125/"]

/-- Packed bitset 22 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask22 : Nat := sunMask% [
  "g120/cff4678f988bffffffaf1023af36f7df5c47g12/8f10038ff043cf5447ffffffff1023ff50ff8f120",
  "3df55ff8f1f03df100bffffff9f1f03g120/4fff01af9ff31f0f014f0f013fbff3cf4fc5g12/0f0ff11fff",
  "414f4f451f2f412f2f23ff0ff10f0f015fff550f0ff14f5f091f1f33cf0f034ff54f1ff02f1f08ff4f104b",
  "2ff2fbcf4c4g13/4f444f4f5f4f6f666f1f054f1f913bff00fb0f120b5f5f5f0f8f0b4f100b2f2b2b9f1ff",
  "b3ff20f1f91195f4c4fffffff3f22fbdf4c4dg18/5f04497f7f6f3f00491f0069ff11f91f02095fd55d1f4",
  "f295f10091f05699f0f091ff15dbff1151ff9951f31f53f3bfffffff7g12/1f31151f33555f75551f31d51",
  "f3135ff33ff1f37155f7555ffff15ff3f1d3f3f37ff7f154ff0815f9111ffffff4f8001ff22f3cf4cf5g12",
  "/4f08014f4f417f454f5f9151ffffffff48ff6f2233ffffff4fff03cfb889cff9f9ffffff1ff1114f90811",
  "fd9530f90412fb2f3cffc4g19/0fdf414fd4451f90f1ffffffffb0f3ffffff5fd5f58f9f014ff0094ff565",
  "cfdff5ffff511fdf51bf9fd91f1f513f3ff3df5f55g14/1f51ff1f515f7f5f9fffd93f1f71ff1ff13f3f73",
  "5f5f55ffffff5f1f591f1f71df5ff5aff889af989dbff989bfaaabafbbfbefccddg14/cdcdafaaebefcccd",
  "bf88c9ffffffff88f9ffca8fffddddaf8ff9ef9889af89a9afaf892ff1f90f99f11f3bf10f01f12f63f3g1",
  "8/0f21f14f01f14f45f51f01ff0f21f1ffffff0f23f1df55f5af8ff14f55ff2f27ff8f0ff11ff5119ffd99",
  "1fff011ff591affefbcffc45g12/0ff4232ff4434ff4f51ff44f0ff4f1fff6ff0ff60f5ff555ffffff6ff6",
  "2b6ff7678fff89g10/55ff0c41ff888fff23f3ff4c45g14/0f01ff444fff454fff0145ff3a23ff20f1ff02",
  "0fffddddff4f45ff1009ffffabff8f891ff1911fb1311f28f52f3001afaffbdffdddg12/0f20851f31514f",
  "74551f20450f2021ff20f12f22015f7df54fff01ff310d8f21218f2f41aff2f3aff2f3bffef3aff2f7aff2",
  "f3effef7g12/effaf3aff2f3fff6f7bffafbfff3f3fff2f3aff2fffff7ffbffff3eff2fbaff3f3affff31f",
  "f60f1f940f9f8c8f1f0f4f7f6fffff4c4g13/1f040f3f266f5f44ffdfcccf1f042fff24ff1f164fdfdddff",
  "f6f6f5f1fff1f052f9f1f0ffff4f50f90f15f4cf52f0fff2faff3cffcf5g12/2f00f16f67f74ff4f51f08f",
  "1ff98fbff0ff10f02ffdfddfd0f0ff1cf10f94f01f18f0ff10ff2110f93013f0a411f02012f26f7effeeg1",
  "3/cf8ec92f0251ffffff1f4243ff2233ff02f90f8aff5f57554f4f474f1f0f0f03219f5f11ffff8b8ff889",
  "ffffffffaeabafaeffcffecdg12/8ff88f8f88c9cffdcd9f88c9cfccfdff88f98f8a89dfddddffaf8bdf99",
  "99ffffff8f8f896ff6676ff667ff6e676f66676f66f7ef6e67g12/6f66676f6767ffffff7f66676f6667ff",
  "66f76f66677f7777ffefefffffff6f6767ef6f678fff898fffa99fcf8b8fcf89afeffbcfcfcg13/8fcfaf8",
  "fcfcdffcfcd9fcfc9ffcfe9ffdffd8fff89ffdfdd8fcff9efdf898fcff9ffffbbcffff14ff90f5fa9014fa",
  "981efabf3cfef45g12/6fab234ff9f54fed455fa9414fa921ffefffffbb015ffd554faf01efbb2b4fa921c",
  "fafc15ff1d39fddd9ffffff1fd7117f77f7ff5d55g12/1f5111ffffff5f555d1f51f31f51f9ff51f1fffff",
  "f5ff5559fff99df51191f51719f5f13"]

/-- Packed bitset 23 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask23 : Nat := sunMask% [
  "g120/cff4678f988bffffffaf1023af32f3df5c47g12/8f10038ff043cf5447ffffffff1023ff10ff8f120",
  "3df55f78f1f03df100bffffff9f1f03g120/0fff010f9ff31f0f010f0f013f3ff3cf4f45g12/0f0ff11fff",
  "414f4f451f2f412f2f23ff0ff10f0f015fff550f0ff14f1f091f1f338f0f034ff54f1ff02f1f08ff0f100b",
  "2ff2fbcf4c4g13/4f444f4f5f4f6f666f1f014b1f113bff00fb0f120b5f5f5f0f0f0b4f100b2f232b9f1ff",
  "b1ff20f1f91195f4c4fffffff3f22fbdf4c4dg18/1f00497f7f6f3f00491f0029ff11f91f02095f555d1f0",
  "f295f10091f01299f0f091ff1151ff1151ff9151f31f53f33f7fffff7g12/1f31151f33555f75551f31551",
  "f3135ff33f71f33155f7555ffff15ff3f1d3f3f37ff3f154ff0015f9111ffffff4f0001ff22f3cf4cf5g12",
  "/4f00014f0f417f454f5f1151ffffffff00ff6f2233ffffff4fff03cfb889cff9f9ffffff1ff1110f90011",
  "f99130f90012fb2f3cffc4g19/0f9f414fd4451f90f1ffffffffb0f3ffffff5fd5f50f9f014ff0094ff565",
  "cfdff5ffff511f9f519f9fd91f1f513f3ff3df5f55g14/1f51ff1f515f7f5f9fffd93f1f71ff1ff13f3f73",
  "5f5f55ffffff5f1f591f1f71df5ff5aff889af9899bff989bfaaabafbbfbefccddg14/cdcdafaaebefcccd",
  "bf88c9ffffffff88f9ff8a8fffddddaf8ff9ef9889af89a9afaf890ff1f10f91f11f3bf10f01f12f23f3g1",
  "8/0f21f10f01f14f45f51f01ff0f21f1ffffff0f23f15f55f52f0ff14f55ff2f23ff8f0ff11ff5119ffd99",
  "1fff011ff511affefbcffc45g12/0ff4232ff4434ff4f51ff44f0ff4f1fff6ff0ff60f5ff555ffffff6ff6",
  "2b6ff7678fff89g10/55ff0801ff888fff23f3ff4c45g14/0f01ff444fff454fff0141ff3223ff20f1ff02",
  "0fffddddff4f45ff1009ffffabff8f891ff1111fb1311f28f12f3001afaffbdffdddg12/0f20011f31514f",
  "74551f20410f2021ff20f12f22015f75f50fff01ff31090f21218f2f01aff2f3aff2f3bffaf3aff2f3aff2",
  "f3effef7g12/aff2f3aff2f3fff6f7bffafbfff3f3fff2f3aff2fffff7ffbffff3eff2fbaff3f3affff31f",
  "f60f1f940f9f8c8f1f0f0f7f6fffff4c4g13/1f040f3f266f5f44ffdfcccf1f042fff24ff1f160fdfdddff",
  "f6f6f5f1fff1f052f9f1f0ffff4f50f90f15f4cf52f0fff2f2ff3cffcf5g12/2f00f16f67f74ff4f51f00f",
  "1ff98fbff0ff10f02ffdfddfd0f0ff14f10f90f01f18f0ff10ff2110f93013f0a011f02012f22f3effeeg1",
  "3/8f8a892f0251ffffff1f0243ff2233ff02f10f02ff5f57554f4f474f1f0f0f03219f1f11ffff8b8ff889",
  "ffffffffaaabafaafbcffecdg12/8ff88f8f88c9cffdcd9f88c9cfccfdff88f98f8a89dfddddffaf8bdf99",
  "99ffffff8f8f896ff6676ff667ff6e676f66676f66f7ef6e67g12/6f66676f6767ffffff7f66676f6667ff",
  "66f76f66677f7777ffefefffffff6f6767ef6f678fff898fffa99fcf8b8fcf89afeffbcfcfcg13/8fcfaf8",
  "fcfc9ffcfcd9fcfc9ffcfa9ffdffd8fff89ffdfdd8fcff9efdf898fcff9ffffbb4ffff14ff90f5fa9014fa",
  "9016fabf3cfef45g12/6fab234ff9f14fed455fa9414fa921ffefffffbb015ffd554faf016fbb2b4fa921c",
  "faf011ff1139fd999ffffff1f53117f77f7ff5d55g12/1f5111ffffff5f55551f51f31f51f1ff51f1fffff",
  "f5ff5559fff995f51191f51319f5f13"]

/-- Packed bitset 24 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask24 : Nat := sunMask% [
  "g128/9bfbffffffff5fe7g10/c7g22/e3ff5fcfffffffffdfefffffffff33abffffffff9ffffff39g133/c",
  "fff89afdffbff9f89df9fd9ffffffdfcfcdg23/9dfdfdddfeff9efefefffffffafbffbffffffaf8ff9ffff",
  "9bffffffcf8ffbg10/efff9bffdfffcfffffffdg23/dfffefffffefffffefdfdfffffffffbfbbffffffff9",
  "f9fffff9bdfbfbfef9f9fff7ff3ffdf9fffffcg15/dfcg21/5fefff7fffff7f93ffdfeffffff7ffffaffff",
  "fffff5fdfffff9bffffffffdfffff7ff7ddffffddffffd5g36/5ffff57ffff75ff7f55ff7f5fff7g19/dff",
  "fffdfffff7fffff74ff38d5f9b9dffffff4f8bcdffffffdf4ffdg18/4ffffdff4fcf5f93g10/6bffff2fbf",
  "ffffff4fffffffbb9dcffffdg12/cf9b83ffdbdf1f9bf3ffffffdfffcg19/0fffe3cfdfc73fbff3fffffff",
  "ff3f3g14/9ffbfff79bcff7e7cfdfffffffdbffdfdfff9fdbdf9fdfffffffdfffdg25/dfffdf9fffdbg11/",
  "bbfbffbg16/dfffffffdfdfffffffffaf9b9dffff89ffffefffffffffdfddg18/bfbffbefffefbffbf9fff",
  "fffffdbfdg20/9b99afdfa9afbffb2ff3f91fdbf1ffffffaf2bf1g30/4f2ff16f6ff7ff43ff4fe7fdfffff",
  "f2f2bfbffffffafcfffffffffaf27ffff8ff3fffff1fffff9fffff3fffff3g11/7g23/3fffffffff7fffff",
  "7f5fff7fffff7g23/7g133/5fffff1ff2ff5ff3ff1g11/dg20/3ff1ffffffff7ff5ffeff5ff6ff1ff2ffbg",
  "11/9ff7ffdff2ff1ffaff7g120/1ff7bg11/df3g15/dg19/3g11/dfffdf5ff7fffff7ff7g23/dff7g11/7f",
  "50f9bf9ffcffdg17/7g18/6ffff76ffff51f1bf5ffdfffff4ff92fa3ffffffff3f3ffbff1ff9cf07f1ffff",
  "ffcffb9f1f9f8fff3bf39f8bc9g10/eg19/6f6ff5ffffff5f6fc7fff7f7ff4ffd3fabg16/1f9g17/8b9ffb",
  "99ffffffffbfebg30/afafebdfffcdffcfcfcfdg11/ababffffffffaffbffdb9dffffffff8ffb6ff7e77ff",
  "ff7ffffff6f7fe7ffffffff7ff7g32/77f76ff7e7fff7ff6f77eg19/efffe7effff7affff9ffffa9ffef8b",
  "efffcdg30/efefedffefffffefcfffeffdfffffdafffag17/9bafeffdg12/efffafffffe7efabe3g10/e7g",
  "24/6feff77fabe3ffefe7fffffffffbabg30/7ff3d3bfffd9ffffff3fdfd1ffffffff5g27/7f7fdd3f73f3",
  "fffffffff3f1g12/bffff9ff5399ffffffbfdff3"]

/-- Packed bitset 25 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask25 : Nat := sunMask% [
  "g128/9g11/dfeg35/eg15/dg23/bffffffbbg137/bfbffffbffffffffbffbffffffffeg35/effbefeg21/a",
  "faffbg14/bg21/dg11/dg65/9ffffffffbffffffff9fffff7ffbffdf9fffffcg15/dfcg23/efffffffff7f",
  "d7g11/7g14/5fdg15/dfffff7fffffffffddg54/7ff7f5g29/dg18/5fffddg26/5g21/5g11/5fd7g10/7ff",
  "fff7fffffffff5g31/bfb3ffffff3fbg33/3g26/7f7g21/7bbfff7f7efffffffffdbg16/dfffffffdg35/b",
  "fffdbg42/dg22/9ffffefffffffffdfddg18/bfbg14/9g32/bbbbffffe9afbfffbffbfdffdfffffffffbff",
  "ffdg32/bg11/53ff7ffffdg32/b7ffff9ffffffff5fffffdg23/7g33/7fffffff5fff7fffff7g23/7g368/",
  "1fffbg13/3g15/dg19/3g17/5ffffffff7g29/7g13/d9f9ffbffcffdg36/eg11/bfbfffffdfffffeg17/bf",
  "fbffbffbfffff9ffffffcffb9fdfdf8ffffff39fcfcg11/eg21/7fffffffffdf6fc7fffff7ff6g25/bg17/",
  "8bg14/bfebg30/efbfefffffffffdfefcg25/bffbfffbbfffffffff9fff6fffef7g11/efffeg45/7fffeff",
  "ffffff7ffff77g24/eg12/9ffffbbfffffbg52/dffffffdg28/bbg18/efffafffffffefefebg10/eg34/be",
  "bg51/bdbg12/3fffdbffffffffdg33/3f73f3fffffffff7f7g21/bffffffffbfffff"]

/-- Packed bitset 26 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask26 : Nat := sunMask% [
  "g128/bbfbg11/7g10/cg23/ebg16/efffffffff77g152/dfff9fbfffffff9f8g13/dfcfcg24/bffffffdff",
  "ffbffefefffffffafbffbffffffaf8g17/9ffbg86/bbg10/bg17/bg128/dfffffdg42/5ffff5ffffffdfff",
  "fdg47/7ffffffdf9b9dg20/cffdg18/cffffdffffffdf9g12/bffff2fbfffffffcg31/9f9bffdfff1fdfff",
  "ffffffdg23/0ffffbg21/7fbg14/bfffffffffcff7g18/dfff9ffbffdfffffffffdfffdg31/bfffdbg11/b",
  "ffbffbg46/d9g14/dfddg30/bffffbffffffffdffdg28/e9ffbffbfffffdffdffbg11/1g30/dfbff9fffff",
  "fff7ffffffffdffffffbf3ffbffffffbg11/bff7ffff9ffffffff5g17/3g35/3g15/7f5fff7g29/7g133/d",
  "fffff9ffaffffffff9g11/dg23/dg11/dffeffdffeff9g17/dg14/eg123/1fffbg13/3g15/dg19/3g26/7g",
  "26/dff7g13/5cfdffdg47/7ffffffffbfffffdfffff4ff9efag11/3fffff7fffcffff1fffffffffb9fdf9f",
  "9ffffffbdfdffdg10/eg21/effdffffffdfefcfffffffffcffdbfabg152/7ff7f77g61/7fffffffe7fff7f",
  "fef77g24/e7g11/dffffbbg11/dg32/efedg10/cfffefffffffffafffag19/ag27/eg17/eg33/efeg16/ba",
  "bg33/bdfffffd9g20/dg38/bfffffffffbf9g32/dfff"]

/-- Packed bitset 27 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask27 : Nat := sunMask% [
  "g128/9ffbffffffffdg37/eg15/dfefffffffffbfabg154/bfbffffbffbffbg16/eg33/effbefefeffffff",
  "faffffbffffffafaffbg14/bg253/ddfffff7g36/7ffff77g11/5ffff5g60/6feg11/6g21/7fffffff6fff",
  "7fbg11/efffff2fbfffffff6g29/cf9f9bffdfff3fbfffffffffdg23/0ffff7efffdg18/3g14/dg14/7g36",
  "/dfffdg25/dfffffbfffdbg11/bbffffbg24/dg22/bg14/dfddg18/bfbfffffffffbffff9ffffffffdffdg",
  "29/bffbffffffffdffdffdg11/5g32/bffdffffffff7ffffffffdffffffbfbg23/3fffff9ffffffff5g11/",
  "7fffff7g35/7g17/5g167/5fffff9ffafffffbff9g11/dg20/7ff5ffffffff7ff5ffeff5ffeff9ff2ffbg1",
  "1/9ffffffffbff3ffeg123/3fffbg13/3g15/dg19/3g11/dfffdf5g52/5cf9ffdffcg20/7g23/7efffff3f",
  "3fffffdfffff4ff9bfag11/3ffbff7ffffffff1g10/9f1f9f8fffffff9f8ff9g10/eg21/7ff5g17/7ff4ff",
  "dbfag17/7g135/7ffff77g25/7ff7g32/7fffefffe7ffffffef7g26/7eg10/dffffb9fffffbg41/dg10/df",
  "fffffdfffffdffffbg65/eg25/efefffffafebg16/abg34/dfbfffd9g20/dg38/bg11/9g30/bfdfff"]

/-- Packed bitset 28 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask28 : Nat := sunMask% [
  "g128/bbg12/e7g34/eg17/efffffffff77g18/bg137/bbafffffffbffffffffbffffffffeg38/befefeg19",
  "/bfbfffffffbbffffffffaffbg10/eg11/eg35/eg11/eg13/bfbbg10/bfffffbg11/bffffffbffffbfffff",
  "eg17/eg35/bfffffeg48/7g50/7g11/7g14/7g37/77ff7g50/7g11/7fbg17/3fbfffffff7fffffffbfbg21",
  "/bbbfffffff3g35/3g11/3fbg12/7g16/bfffffffbffff7g13/bffffffffbg51/bffffbg17/bg36/afbbbf",
  "fffffbffffeg48/bg40/abffbffffffbfffffff7g11/7g30/6f2g11/6fffefefffffffffafabffffffffag",
  "14/7ffffaffffffff7g17/7g51/7fffff7fffff7g23/7g368/3fffbg13/3g35/3g17/7ff7fffff7ff7g26/",
  "7g76/bg17/bg11/bfffffbffbfffffbfffffffffbbfffffafffffffbffbeg11/eg35/effff7ffffffffbff",
  "bg18/bg17/abg16/ebg30/afafefffffffffefefeg25/afffffffbfffffffffaffb6ff7f7g16/eg45/7fff",
  "6fffeffff7ff6f77eg23/e7fffff7affffbffffabffffffefffeg31/efefefffffffffefefffefffffffff",
  "afffag17/bbg18/eg11/effbe3g10/eg35/efffefeg10/babg30/7ff3f7g12/3ffff3g42/3f7ff3fffffff",
  "ff7f7g12/bg10/bg11/3"]

/-- Packed bitset 29 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask29 : Nat := sunMask% [
  "g128/b8fbfffffffff4f7ff7efffffdg19/7fff9fbg14/38g10/76g13/7g14/bff3g126/bfffffffcfadff",
  "dfffbfffffffcfeg24/9ffdfffffffebffffefffffffafdfe9ffffffefdffdffffffffdfbfffdffb7g17/7",
  "ffffffffbfffffceg19/7f5fffffffff7f7feffffdffff1fffff9ag10/dfffffffff7f7fafffbg128/dfff",
  "dfdg36/7g11/7g10/dfffdg32/7ffff7fffff5ffffffff9g11/e6ffff22g22/5fafff5fffff4fefff9g11/",
  "dfffff22g32/3ffffdef9afbffdfff3fdbfbbfb3ffeffeg20/3fdff9g20/bffbg14/dffdffffff6ff7fdg1",
  "7/9ffdffdffffffbfbffffffffdg30/bffff9ffbfffffbffbffbffbg29/dffffffbfbag11/efbbfbbffffd",
  "dfdg16/edffffffefffedbfdff9ffffffff9ff9fffeefffffffeg11/afdde9ffbff9fffffdffdbf9ff7bf3",
  "ffc7f1ff6g21/2ffffdff39f16f6fff3f2ffffffdffffffff2f2bf9ffffffefdfffffffffafefffff9ff97",
  "ffffdbffdfffffff93ffdfbfffeg20/3fffff7ffffbffffffbffffffffdffffffff3g23/6g10/9g14/7ef7",
  "ffeaffffbbffffeeg16/7fe7ffffffff6fffff7ff7ffffffff3fffff23g10/eg17/efff7ffff5fff3f9fff",
  "afdeff8f9ffaffffffdfdg12/6ffff5ffffff6fffff7ffff5ff72ffffeff9g12/6ffff5ffffffef6fe7ffe",
  "g18/effafffffbff2ffeffeg41/bffffffffaff2g20/bff7g12/bfff94ffffccef3fffffffeffffffceg17",
  "/af3f7fffffcg11/dfefff2fff7f5fefffffffffeg11/65efffbfbffffff57fd7fdffffff7fdg27/7f7ff5",
  "ff77f77ffffdffbffbff9bffff9ffd7f1g14/7fffffffff7f1g246/7ffff7fff7ffff6ef7g14/eeg16/7ff",
  "77f77f7ffffff7f6fefff76efff6fffef66g22/77e7ffefffbfffbdg18/bfefffeg17/afdfafffdffdffcf",
  "efffdfeg13/afffe9ffffffefcffdffffffafcffdg20/eba36fedf5ffffffefefeg25/6fefeg10/defffff",
  "ffffbbebffffff7ffff7ffffff7ffdb1ffaff9fffffffffdf9g11/bfffffffffdfdg17/dg11/dg17/9g27/",
  "dfdffffbf"]

/-- Packed bitset 30 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask30 : Nat := sunMask% [
  "g128/bafbg11/7ff7g26/7fffffbg26/77g158/bfffffffdfbdffffffbfffffffcfeg41/efffffffaffffb",
  "ffffffefdffdg14/dffbg27/bfffffeg36/efffffffff9fffffbag28/bg128/dfffffdg59/dg47/7ffffff",
  "ff9g17/32g22/7fffff7g11/9g57/ef9efbffdfff3fdfffbfffffeffeg20/3ffffbg20/bffbg24/eff7g19",
  "/dffdffdg17/dg35/9ffffffffbffbffbffbg53/bffbbffffdffdg30/bffffbffffffff9ffdg24/affff9f",
  "fbffbfffffdffdffbg11/1ff7g21/7g10/9ffffffff7g17/3ffbg18/bfffffff9ffffffffdg11/9fffffbg",
  "35/bg185/dfffbf9fffbfdfffbf9ffbffffffffdg35/dfffeffffeff9g17/dg14/eg21/efffffbff2ffeff",
  "eg50/aff2g20/bff7g12/bg13/3g15/eg19/3g56/7g13/5ffdffdg38/7fffff7ff7ffffffffbffbffdffff",
  "f9ffdff3g26/1g246/7g13/7ff7g15/eg19/7g12/7f7feffff6efff7fffeff6g23/7f7ffffffbfffbg25/e",
  "g17/eg10/dg10/eg13/affffbg18/ag26/bbbg12/efffeg41/eg10/bfbg23/bffaffbg11/9g23/dg47/9g2",
  "9/dffffff"]

/-- Packed bitset 31 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask31 : Nat := sunMask% [
  "g173/7fffffbg14/3g11/77g28/bg129/bg25/dfeg27/dfffffffebg12/bfdff9ffffffefdffdg14/dffbg",
  "56/dg13/efffffffff9fffff9g29/bg128/dfffffdg36/7g11/7g10/dg36/7g10/7g21/7ffff62g22/7fff",
  "ff7fffff6feg22/2g32/7fffffefbeffffffff3fdfffffb7ffeffeg20/3fdg23/bg27/6g22/dg14/bfffff",
  "fffdg30/bffff9ffbfffffbffbffbffbg39/eg22/dffdg16/edg10/efffdg11/dffdg12/eg11/effffdg11",
  "/dfffffbffffffffdff1ff7g26/dfffff97f7fff3f3g17/3ff9g18/bfffffff9ffbffffffbg16/bg24/7ff",
  "fff7g11/bg17/bg23/6g10/bg26/bbfffffeg16/7fe7ffffffff6fffff7ff7ffffffff3fffffa3g10/eg26",
  "/7fff3f9fffffffffbf9ffaffffffffdg17/5g17/5fff2ffffeff9g17/5g11/7ffeg21/efffffbff2ffeff",
  "eg41/bffffffffbff2g20/bg19/9fffffffff3fffffffefffffffeg19/3fffffffcg17/afffffdg11/eg17",
  "/bffffffff5ffdffdffffffffdg29/7ff5ff7ff7g20/dffdff1g14/7g11/1g246/7g31/eg20/7g12/7fefe",
  "ffff6efffeffffffeg25/7ffeg27/bfffffeg17/efdfeffffffdffcfefffdfeg18/9ffffffefcffdffffff",
  "ag41/efefeg25/efeg23/bbfbg26/affbg11/9g11/bg11/dg17/dg29/9g29/dffffff"]

/-- Packed bitset 32 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask32 : Nat := sunMask% [
  "g153/dg23/9fbg14/3dg10/77g13/7g144/bg27/eg35/eg13/bffffbg29/bg27/bfffffcg22/7g11/7feff",
  "fffffff3fffffbeg22/7fffffbg128/dfffffdg48/7g47/7g10/5ffffffffbg12/7ffff32g22/7fbfff7ff",
  "fff7feg22/2g38/efbffbffffff3fffffbg29/3ffffbg20/bffbg24/6g22/dg14/bffffffffdg38/bfffff",
  "bffbffbffbg29/dg23/bffbffffffdfdg16/efffffffefffefbg16/dg24/bffdf9ffbff9fffffdfffffbg1",
  "1/1ff7g21/3ffffffff9f97f7fff3f3ffffffdg10/3bfbg18/bfffffffbffffffffdbg11/3ffffbg24/3ff",
  "fff7g11/bg17/bg23/6g10/dg125/7fffff9fffbfffff9f9ffbffffffdfdg12/6ffff7ffffff7fffff7fff",
  "fffffbffffeff9g12/6ffff5ffffffef6ff7ffeg21/efffffbff2fffffeg41/bffffffffbff2g20/bg19/b",
  "ffffffdff3g14/ceg17/ef3fffffffeg17/afffffffefffffffffeg11/edg13/57ffffdg36/7f7ff7ff77f",
  "77g13/bbffffbffdff3g14/7g11/1g251/7ffffffff7g18/eg16/7ff7g12/7f7fefff7eefff7fffff76g22",
  "/7ff7g11/dg42/afffafffffffffefefffffeg13/bfffebffffffefeffdffffffafeg24/bbg17/eg25/efe",
  "feg10/deg10/bebg21/dfdffaff9g11/9g21/dfdg47/9g27/dfdffffff"]

/-- Packed bitset 33 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask33 : Nat := sunMask% [
  "g143/7ff7g26/7fffbfbg14/3g11/77g28/bff3g126/bg17/bfffffffefeg24/bg10/efffffeg19/eg15/b",
  "ffffffbg34/eg35/efffffffffbfffffbg25/afffbg171/7g59/7g10/7ffffffffbg17/22g22/7fffff7g3",
  "0/2g38/efbaffffffff3fffffffb3ffeffeg20/3g25/bg27/6g85/bfffffbfffffbffbg39/eg121/bfffff",
  "7ffeff3ff7g21/6fffffff7ff3ffffffff6g17/2ffbg18/afffffffbffbg18/7g29/7fffff7g29/7g23/7g",
  "28/7ffebffffbbffffeeg16/7ff7g14/7ff7ffffffffbfffffa3g10/eg42/bfbffag48/ag62/afffffbff2",
  "ffeffeg41/bffffffffaff2g36/bfffb7ffffffff3fffffffefffffffeg19/3g25/afff7g13/eg13/eg12/",
  "7g44/7fffff7ff7g26/3g26/3g246/7ffffffff7fffffff7g15/eg19/7g12/7fefefffffefffefffeff6g2",
  "5/7ffefffbfffbg21/efffeg17/eg35/effffbg18/ag29/6feff7ffffffefffeg51/bbfbg22/b3ffaffbg2",
  "3/bg96/"]

/-- Packed bitset 34 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask34 : Nat := sunMask% [
  "g128/9ffbffffffff55f7ffbffffffdg20/dffffbff7g11/19f7ff73ffff73b3ffffffdf5ff7ff7g135/df",
  "ffffbffffbff8fafffffffbfbfffdfdfeg13/affffbffffffdfdfffdfffffffbfefffffffafbffbffffffa",
  "f8ffbffffffff9fffdf9ffbg27/bffffeeg24/efffffffffefefffffffffeefbffbaefffffffffaffbffff",
  "ffffabfbffbffbg123/dddfffffdfffddg37/5ffff57fffffdffff5fffdf5g30/7g10/5ffffff7f9ffbfff",
  "fff6fc7f7ff32ffffceg14/ef3bf36f4ff7ff4fcfffdffbffffffffcaffff22b3ffffff6g23/1ff5d7cf9f",
  "fbffdddf0f95ff2fffffdg23/0fdfe3g21/6f3g12/cffff7fff7ff4ff5f7g12/dffffdff9fdfff9fffbfbf",
  "ffdfdfddg20/bffbdfffff9ffff9ffbffdfffffbbfbffbg24/dfdffdg15/9dfffaffbffbbffffddddg18/a",
  "fbffbefcecfbffff9fffffffffdfdg24/af89f9ffaff9fffbfdffdff9ffffffff11f17f73g20/3f33f3ffb",
  "ff95f5dff3f7ffffffdfdffffffbf3bf3ffffffbfdff3ff7fff3f37ffdf9ffffffdf5fffffbffffaffff5f",
  "1g27/7f3ffffe3g15/df5fff7ffffffbg22/7f7fffffdg120/3ff9f5dffff9ffabffbfb9f9afbfffdffdfd",
  "g12/efbbff7f7ff57f7dff5f7ff5ff3bf7ffe9f9efabfbffffff4ffff1ffffffff7ff7ffeff7bffbg11/ef",
  "fffffffaff2fffffeg17/bf3fffffffffefffffffbfffbf7fffafbaff2ffffffffbffff3fff7ffaff3f3bf",
  "fffb3fffbg10/cff1fffff7ffffffffcdg19/3ffffffffdffdfffdg10/cg26/9ffdff9ffffffff7f54f9ff",
  "dg12/6ffffffffeg14/7f37f3ff7ff74fffff7f3ffbff9affffcff9ff2g11/6ff7ff77ff4f87f1ffffffff",
  "f3bf1f9ff9fffbff5f47f52f3ffffffeeg13/efbffbff0ff1g14/3ff7ff46fdafaag16/7g135/7ff7f77g1",
  "1/7f77f7fffffffffeeg16/7f77f7ff7ffffffff7fefff7eefff77ffef76f7g21/7f7efffffdfff9deffff",
  "bffffffafcff9ffffffdg17/afffffffcfedffcfcfffdfcffffffdfffffdafffabffffffcfcffbffffff8f",
  "eg24/99fffffffefbbffffffcdg23/defedcfffefcdg15/babffffffefaffbfffffffff9f9efaff9fff9df",
  "bffff9g20/ddfdg15/bfbfffffffffddfffdffbffddffffdbf9g24/bff9ffbfdfff"]

/-- Packed bitset 35 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask35 : Nat := sunMask% [
  "g174/dg41/dg143/dfffffbfffffffdfag13/dfdfeg25/dfdfffdfffffffffefffffffaffffbffffffafcf",
  "fbg12/dfdg35/eg25/efffffffffefeg27/ag11/afffffbg261/6g35/6fffffff7g23/7fbfffffff6g23/1",
  "fffd7efbffbffdfdf2fbfffffffffdg23/0fdfe3g23/3g29/7g22/dfff9fffffffffdfdfdg21/bffbdg22/",
  "bfffffbg24/dfdg23/affbffffffffdfddg18/bfbffbffffffbg16/dg26/affbffaffbfffffdg17/5g32/b",
  "ffdffffff7f7ffffffffdffffffff7ff7ffffffffdg11/3fffff9ffffffff5g10/effffff7g34/e7g17/5g",
  "162/3ffff7fffff9ffafffbfbff9ffffffdffffdg18/7f7ff57f7fff7f7ffffffff7ffeff9g12/4ffff9g1",
  "1/7ffeg123/3fffbg13/3g15/dg19/3g15/dg54/5ff9ffdg47/74fffff7f3fffffdfffffcff9ffeg11/6ff",
  "fff7ffffffff1g10/bf1f9fffffffffdfcffdg10/eg21/1ff1g20/4ffdbfeg17/7g135/7ffff77g61/7fff",
  "ffffefffffffef7g26/7ffffffdffffdfffffbg11/bg40/dfffffdffffffdg10/bg65/cdg23/defefdfffe",
  "fcg17/abffffffefaffbg11/befaffbffffdfbffff9g20/dffdg32/dg14/9g30/bfdfff"]

/-- Packed bitset 36 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask36 : Nat := sunMask% [
  "g194/7dg10/77g13/7g144/bg27/eg13/bg35/bffffbffffffbg50/bffffeg35/efeg16/ag10/ag11/afff",
  "ffbg251/bg12/7ffff32g28/7fffff7feg22/2bg34/7ffefbffbffffff2fffffbg29/3ffffbg23/bg24/6g",
  "22/dg14/bffffffffdg38/bffffffffbfffffbg29/dg23/bffbffffffdfdg18/bfbffbefffefbg16/dg24/",
  "bffff9ffbff9fffffdg14/7ff1ff7g21/3fffffffbff97f7fff3f7ffffffdffffffffbf7bfbg18/3f3ffff",
  "fbffffffffdg17/bg64/bg154/df7fffff9fffbfffff9f9fffffffffdfdg12/eg11/7fffff7ffffffffbff",
  "fffff9g12/6ffff5g11/7g30/bff2fffffeg41/bffffffffbff2g20/bg26/dff3g14/cg20/3g68/7f5ffff",
  "fdg36/7ffff7ff7ff77g13/bbfffffffdff7g14/7ffffff7ffff1g249/7f7g27/eg19/77f7ff7ffffffff7",
  "fefff7eefff7fffff76g25/7g11/dfffffbg36/ag13/efefffffeg13/bfffabffffffefefffffffffafeg2",
  "4/9bg17/eg24/defefeg23/abffffffffbg17/aff9fffdffbffff9g21/dfdg47/9g36/"]

/-- Packed bitset 37 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask37 : Nat := sunMask% [
  "g174/dg41/dg149/bffffbffcfeg15/dfeg27/dg21/effffbffffffbfdffbffffffffdfffdfdg35/eg35/e",
  "g14/bffffefffffffffeg11/affbffbffbg246/7fbffbffffff6ffff7g30/7fffffff7feg21/7fbbffffff",
  "eg23/dfffd7efbffbffdfdf0g11/dg23/1fdff3g23/3g12/cffff7g11/7g38/dfddg20/bffbg23/bfffffb",
  "g26/dffdg20/eg11/dfddg18/bfbffbffffffbg16/dg26/9ff9ffaff9fffffdg17/1g35/9ffffff3g22/3g",
  "11/3g34/effffffbg64/bg156/7fffff9ffffffbffff9ffffffdffffdg24/7fffff5g16/9g12/4ffff1g11",
  "/7g144/3g15/dg19/3g15/dg43/bg10/5ff9ffdg47/76fffff7fbfffffdffffffff9ffeg11/6ff7ff7ffff",
  "ffff1g12/5fdffdffffffdfcffdg10/eg21/5ffdg23/dffeg158/7g12/7f7ff7g10/eg19/7f7ff7fffffff",
  "f7fffffffefffffffef7g26/7ffffffdffffdfffffbg52/dfffffdg17/bfffffffdffffbg52/cg24/defef",
  "cfffffcg17/abffffffffbffbg11/befaff9ffffdffffff9g20/dffdg32/dfffffdffffffff9g36/"]

/-- Packed bitset 38 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask38 : Nat := sunMask% [
  "g128/bffbfffffffff7f7g38/7g23/73bbg156/bfffffffdfafffffffbfffffffdfeg27/dg13/efffffffa",
  "ffffbffffffafcg11/dfffffdg30/bfffffeg36/eg10/effffbag10/bg17/bg128/dfffffdg47/d7g10/5g",
  "47/7ffffffff9g11/e7ffff32g28/7fffff4fefffdg11/daffff2fbg37/ef9ffbffdfff3fdfffbg29/3fff",
  "fbg21/6fbg24/eg22/dffdfffffdg11/dffdg35/9g11/bffbffbg26/dg26/bffbbffffdffdg18/bfbffbef",
  "ffefbffff9g11/dg24/afdff9ffbffbfffbfdffdff9fffffffff7f1ff7g29/bff97f7fffff7g15/bf3bfbf",
  "fffffbfdfffffffffbf7fffff9ffffffffdg17/bg35/bg185/5fffff9g11/9ffbffffffffdg35/5fffffff",
  "feff9g17/dffffffff7ff7ffeg127/bg13/3g35/3g68/7f56fdffdg47/76fffffffbffbffdfffffcffdffa",
  "g11/6fffffffffefcff1g246/7ff7f77g26/eg34/7feffffeefff77ffef76g25/7g11/dfffffbffffffbff",
  "ff9g35/dffcfefffdfeg13/afffag19/afeg24/bbg17/eg25/efefeg22/babg26/affbfffbfffffff9g20/",
  "dffdg32/dg12/bf9g32/dfff"]

/-- Packed bitset 39 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask39 : Nat := sunMask% [
  "g128/babbfffffffffef7g26/76f7ffffeg16/7efffffffff77fffff7g12/efffffffffbffbg124/bbafff",
  "ffbfffefeffffbffffffefefeg19/bg15/efffefeg19/afffffffffefbfffbbffeffbg18/eg39/eg11/eff",
  "fffffffbfffafbg11/bfffefffffafffefffbg141/7ffff7g24/7f77ff7f7fffffffff7f7g11/77fffff7f",
  "f7ffff7ffffffff7ffffffff7ff7ff7ffffffffb33g19/efeeg14/ef6effef6f6g11/7g10/bffef2f7ffff",
  "fffefff6fefffefeg17/efbabf3ffbff3g11/effeg20/2fff7fffffff7g14/3ffffffff7ff7ffffbf7f7ff",
  "f7feff77g11/737fff77ffbffbg58/77ffbff37fff7b7fff7fffffff7f7f7fffff7g13/effeg11/eg103/b",
  "fffffb3ffff3fffff3g24/6fe7ffff2g11/6fffffefffffffff2f27fbfffff7afbfffffffffafffffff2ff",
  "b7ffff7ffffff7fffff7ffff7g24/7ffef77g11/7ffffffff7f7fff7ff7ff6ff7ffff7g15/7g24/77fffag",
  "10/eeg16/7ff7ff6f6fffffffff7f77fffe67ffafffff2f7fffffffff6f6fff7f6fffffffffefffffffbbf",
  "ffbbbfffafffffbfbg26/eeffffbg11/efefffeeefffaffbffeeg12/eg25/bffbffbffeffaffaffffffffe",
  "ffeg20/ag29/aff2g14/efffffeg11/3fff3f3ff7ffffffef3g15/eg13/7ff7ff3g20/7fffff7ff7fff7g1",
  "1/6f7ffffffff76g12/7fffff7ff7ff7g32/7fffff7g23/7ff7ff3g11/3fffff7ffffffff3ffbff3bfffbf",
  "bfffbfbffaefbffaffffffffeffeeg13/effeg18/effffeffffffffaffaffffffffefffefefffefafffag1",
  "1/bbfffbbbfffffffffefbg30/efafefffffffffefeffffeffffeg17/afeg15/affb7fff77effeffff6e67",
  "g12/efeeg14/6ff6f7g12/7f6f6fffef67ff67f76ff67f7ff7f7ffefefffffffeff7e7ff6fffbfffbfffff",
  "bbffffffbffffbffffffefffeg13/efefffafefefffffffffefefffefefffffffag17/efffefag16/36fff",
  "7f7fab636ffff7ffffffefffeg13/efeff7g14/efefffff67ffffffffbb7bffff77ffffffefff6fffff33f",
  "fffff7ffff7fffffbffffff7ffff3g24/7f77f7g14/7ff7fffffffff3f3ffffff7ff777ffffffff7f7ffff",
  "777ff7ff3"]

/-- Packed bitset 40 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask40 : Nat := sunMask% [
  "g128/babbfffffffffef7g26/76f7g22/efffffffff77g157/bg10/eg53/efffeg41/effbg58/eg11/eg45",
  "/bg177/7g11/7g14/7g46/bbbg37/efeeffff6feg27/2fffffffffefffeg25/effabfffffff3g35/3g11/7",
  "g14/7ffffffff7ff7g17/7g13/bg83/bg36/effeg11/eg103/bfffffbg11/3g26/e7ffff2g11/6fffffeff",
  "fffffff2f27fbfffff7eg19/6ffbfffff7g17/7g27/ef7g21/7fffff7fffff6g23/7g25/7fffag28/7ff7f",
  "f6fefffffffff7ff7fffeefffefffff2g11/6fefff7g11/eg243/3fffbg13/3g29/7ff7ff3g20/7fffff7f",
  "f7g26/7g94/bg26/bffbffbffffbfffffbfffffffbffbg26/effeg18/eg13/bffag24/ag11/bbfffbbbfff",
  "ffffffefbg32/afefffffffffefeffffeg22/efeg15/affb7g14/eg32/6ff6f7g12/7f7fefffffefff77ff",
  "6ff6ff7ff7f7ffffeg12/7ff7fffbfffffffffbbg44/efefffffffffefffffefefffffffag41/eg11/eg29",
  "/efeff7g16/efffffeg10/bfbfffff7g24/7g17/7ffff3g24/7f77f7g14/7ff7fffffffff7ffffffff7ff7",
  "f7g15/7f7ff7ff3"]

/-- Packed bitset 41 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask41 : Nat := sunMask% [
  "g141/ef7g29/7g32/77fffff7g22/bffbg136/eg13/efefeg35/eg37/bfffbbffeffbg18/eg51/efffffff",
  "ffbfffafbg29/bg171/7fffff7g26/7ffffffff7ffff7g32/bg23/eeg16/6fffff7f7g11/7g10/bffff2f7",
  "g37/efbaffffffff3g11/effeg20/3fff7fffffff7g14/bffffffff7ff7g14/eff77g13/7g69/77ffbfff7",
  "fff7b7fff7g17/7g16/eg11/eg103/bfffffbfffff7fffff3g24/6fefffff7g11/6g17/27fbffffffeg11/",
  "ag10/bg18/7g29/7fffff7g20/7fffff7ff7g26/7g25/7fffag10/eeg16/7ff7g14/7f77ffffffffbfffff",
  "af7fffffffff6g26/bfffffffffefffffbfbg26/eg17/efeffffeffffbg163/3g11/ef3g15/eg19/3g26/7",
  "ff7fff7g22/7eg12/7g44/7fffff7g29/3g11/7g14/3g246/7fff7g10/ef7g15/eg19/7g12/7fef6fffffe",
  "7ffe7ffeff67f7ff7f7g15/7f7ffffffbfffbg13/bffffbffffffeg17/efeg17/eg15/ag23/ag17/6g11/e",
  "g15/eg13/efeff7g23/7ffffffffbbfbg22/33g24/7ffff3g26/7ff7g27/3ffffffff7ff777g15/777ffff",
  "ff"]

/-- Packed bitset 42 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask42 : Nat := sunMask% [
  "g128/babbfffffffffef7g29/7g32/77g158/bfffffffffeg15/efeg35/efffefeg19/eg22/bg70/efffff",
  "ffffbfffbfbg21/bfffefffbg204/7g31/7fffff7ffffffffbfbg21/eeg16/6fffff7g24/bffff2g39/efb",
  "abfffffff3g14/eg20/3g26/3g26/eff7g25/bg62/bffbfffffbg39/eg11/eg109/bg11/3g24/6fefffff3",
  "g11/6fffffefffffffff2f2ffbffffffeg11/afffffffbffffffff7g17/7g29/7g21/7f7fff7g29/7g25/7",
  "fffag10/eeg16/7ff7g14/7ff7ffffffffafffff2g11/6g17/eg12/bfbfffafffffbfbg26/eg23/eefffff",
  "ffbg160/bg11/ef3g15/eg19/3g26/7ff7g26/7eg12/7g44/7g35/bg11/7g14/3g246/7g14/ef7g15/eg14",
  "/6ffff7g12/7f7fefffffe7ff77f7eff6g23/7e7ffffffbfffbfffffbbffffffbffffbg24/efeg17/efeff",
  "fefffffffffag23/ag26/be3g16/eg41/e7fffffffffbfbg41/bg11/bg57/bfbg36/"]

/-- Packed bitset 43 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask43 : Nat := sunMask% [
  "g141/ef7g29/7g21/7g10/77fffff7g12/efffffffffbffbg125/bg10/eg37/bg15/efffeg31/effffffff",
  "feffbg18/eg39/eg11/efffffffffbfffeg17/eg13/bg141/7ffff7g24/7f7fff7f7g11/7g11/77fffff7f",
  "f7g25/7g51/efefffff6f6g11/7g13/ef6f7fffffffefff6fffffeg19/effaff7fffff3g35/3fff7ffffff",
  "f7g14/3ffffffff7ff7ffffff7g10/77g13/7ffff7g68/bfff7fff7b7fff7g17/7g16/eg11/eg103/bffff",
  "fbfffff7fffff7g26/eg17/6fffffeg11/27fbfffff7g20/7ffbfffff7ffffff7fffff7ffff7g24/7ffff7",
  "7g11/7ffffffff7fffff7ff7fffff7g20/7g24/77fffag28/7ff7ff6f6g16/effffbfffff2f7fffffffff6",
  "f6g277/3g35/3g26/7g18/7g10/7g252/bbfffbfbfffffffffefbg32/efefffffffffefeffffeffffeg17/",
  "eg17/effb7fff7feffffffffeeg31/6ffff7g12/7fef6fffefefffe7ffeff67f7ff7f7ffefeg10/7f7g62/",
  "eg11/efffffefffffffffeg17/eg23/eg11/eg29/efeff7g32/bbfbffff77ffffffefffeg31/7ffff3g57/",
  "bffffffff7ff777g15/777ff7ff3"]

/-- Packed bitset 44 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask44 : Nat := sunMask% [
  "b4a918a09f4dffffffaf8f2cfffffff4c54cb483f8bf911ffffffff98968afc118e4f54cfffffff4d108a8",
  "8ba8ffffffff9f08f3a3faf4c5fca18ffc222b32209ff10001878f8fa8g12/72018f4f4d64ffffff09f960",
  "0f41100001c0454d44ffffff800320ffffff0f6544f72b22f00140fb8ff8g120/9fbdaebfffbbf999bg13/",
  "dccdeeb889aa8f9baafffffff989ee9ff9bb8f89facccfef9fd9bb888baaffffff8f8dfafffffffc89eac9",
  "8ffef2fb6af0ff09f0f9feffff28fffffff4fdfcf0f91bfff948fffffffdfd6cfff919f0f948fcfd4cfff9",
  "18f8fb28fffffffffd08f3fb2af2f949f1fff9222b3f081f1f02011g13/544d4f30210f2f236ffffffffdc",
  "56f0f419f64554fccfdff36732f8f032fffffff0f45fffbbbaff889ff118fff08f9088c9fa9281506g12/5",
  "c454638410f8f21f0fffffffb23660ff110ffffff5d5d559cf988999fbfffffff5f1511fb2b22f80160098",
  "ff022ab22ffffff2223262faf23ffffff76676fffffffff2332ffffff2bf3e3ff6b33622372f6ff66366bf",
  "2a22b22ffffff2f2722f7e766ffffff2ffff20ff903c01f035557572f3f2fffffff546dcf3041024f4546f",
  "fffff0945620ff112ffffff4cfd46946182g19/3f32bf44546018ff6882900aa7f2388f90f8f0f20ffffff",
  "df5d55be2b228f4900ffffff8909618f4910a81948cc4d44dc49f0aa2b22g13/b2b62fa2b62999ff188e98",
  "8889f9988b98eefafaaffffffdccdcdb8ad89ffcdccg18/8afdc8cfefcc9ccd8cg19/babaafaafea8d8ff8",
  "bfb9f9351ff93111f7fffff1fffffff5f5f57555f53f9ff1ffffff3931f1ffffff3151f1755df53751f1b1",
  "1bf1ffffffff77f3f33bf3f311f5319ff34c6df4dddfdd7d5f57ff4f64ffffff5c4f547c4dff4f4f44ffff",
  "ff4f55e44f47f44cf5644c4d445c4744cc4764ffffff6f4544ff6f6fff45c4g126/313ff5005ff1000ff60",
  "f0ff1ffffff545ff43f1fff4f4ff4ffffff6d5ff43f5ff9644ff4444ff4544ff0ea2ff2ffffff0f4ff0f32",
  "ff2f19ff10f8ff8f8ab894cdf450003071f1f35ffffff5547f5fccfcd9f8b89ffffff2f13f10f471160134",
  "9464f47dccfcd804f29g13/32323f0834301fff108f93ff2ff3f91f13f0fff3g10/d5f30f91f8fff1fffff",
  "ff09f17f2ff1ff00f15f44fd5f14f11f82f3ffffffff4ff5fff3ff3ff0f15ff1ffff002f04001f09c88bce",
  "g12/544744300b002f0b00ffffff0bf3600f631122336af45f44144f00928324ffffffff0740f32f22fff3",
  "60ffffff002905101f0f23f3668f8fa8ffffff54f5443501800f0900fffffff95971ffffff000140f44fc4",
  "144504900322ffffff3f2f22f32722ffffff1f9ff15139f9511f115159175f3f33g12/7111115f1151ffff",
  "ffd9b9fbdf5111f1135355fd5fffffffdd577dffffff5f1513f33333f151f1519ffbcab988465f45421126",
  "4f5f21ffffff565544fa9ba8ff11f2ffffff4b1160dfdb99423150e65d44575500cf13f0ffffffff1510f3",
  "fff2fa91404f9ff0d9f9f9ddff99f9f99fffffbbg13/dffdddff999fffffff9f9f9fffdddfdfddfddfdfdd",
  "df999d9fbbdffffffdffddbfbfbbbf9f9f9d9fff9g12/40014eg12/54f54c73f1194f010effffff4901684",
  "f4519400148ffffff544108c4f32affffff4f0708fffffff00f48418ffaa16d00215f0121418fafffa8fff",
  "fff7755f431f1802fc121ffffff2941606f411f2143f0656d44354100f14320ffffff2f4500fbebfafffff",
  "fa1cff0"]

/-- Packed bitset 45 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask45 : Nat := sunMask% [
  "b0a918a09f09ffffffaf8f28fffffff4c54cb081f8bf911ffffffff98168afc118e4f54cffffffb4d108a8",
  "8ba8ffffffff9f08f3a3faf4c5fca18ff8222b32001ff10001078f8fa8g12/30010f4f4544ffffff09f160",
  "0f4110000140454d44ffffff800320ffffff0f0500f32322f00140f98ff8g120/9fb9aabfffbbf999bg13/",
  "dccdeeb889aa8f99aafffffff989ea9ff9bb8f89facccdef9fd9bb888baaffffff8f8dfafffffff889ea89",
  "8ffaf0f90af0ff09f0f9feffff28fffffff4fdfcf0f91bfff908fffffffdfd6cfff919f0f948f4fd4cfff9",
  "18f0fb28fffffffffd08f3fb2af0f949f1fff9222b3f001f1f00011g13/54454f30010f2f232ffffffffd4",
  "56f0f411f44554fccddff36732f8f032fffffff0f05fffbbbaff889ff118fff08f900889f89081106g12/5",
  "c454638010f0f01f0fffffffb23620ff110ffffff5d5d559cf988991f3fffffff1f1511fb2322f80160098",
  "ff0222b22ffffff2223262f2f23ffffff76676fffffffff2332ffffff2bf363ff6333222372f6ff663663f",
  "2a22322ffffff2f2722f76766ffffff2ffff20ff903001f035555572f3f2fffffff54454f3001024f4546f",
  "fffff0901620ff112ffffff44fd46144102g19/3f323f44546018ff2882900aa3f2388f90f8f0f20ffffff",
  "dd5d55ba2b228f0900ffffff8909618f4910881940cc4d449c49f0aa2b22g13/b2b22fa2b62999ff188a98",
  "8889f9988998eafafaaffffffdccdcdb88989ffcdccg18/88f9c8cfcfcc9cc988g19/babaafaabea898ff8",
  "bfb9f9311ff13111f7fffff1fffffff5f5f57555f53f1ff1ffffff3911f1ffffff3111f1755df53551f1b1",
  "13f1ffffffff37f3f333f3f111f1319ff34c6df4dddfdd5d5f57ff4f64ffffff5c4f547c45ff4f4f44ffff",
  "ff4f55644f45f44cf5644c4d445c4544cc4764ffffff4f4544ff6f6fff4544g126/113ff1001ff1000ff60",
  "f0ff1ffffff545ff43f1fff4f4ff4ffffff4d5ff41f5ff1444ff4444ff4144ff0a22ff2ffffff0f0ff0f32",
  "ff2f11ff10f8ff0f8ab89445f450003071f1f31ffffff5547f5fccfcd9f8b89ffffff0f13f10f431100134",
  "1444f47dccfcd800f21g13/32323f0034301fff100f91ff2ff3f11f11f0fff3g10/55f30f11f0fff1fffff",
  "ff09f17f0ff1ff00f15f44fd5f14f11f80f3ffffffff4ff5fff3ff3ff0f15ff1ffff002b00001f01888b8e",
  "g12/5447443003000f0300ffffff09f3600f4311223362f45f44144f00900320ffffffff0700f32f22fff3",
  "60ffffff002901101f0f23f3268f8fa8ffffff54f5443101000f0100fffffff91171ffffff000140f44d44",
  "144100900322ffffff3f2f22f32322ffffff1f9ff15139f1511f115111175f1f33g12/7111115f1111ffff",
  "ffd999fb5f5111f1115355fd5fffffffd55775ffffff5f1513f33333f111f1519ff3cab988465f45421106",
  "4f1f21ffffff565544fa9988ff11f2ffffff4b1160dfd999421150465d44575100cf13f0ffffffff1510f3",
  "fff2f211404f9ff0d9f9f9d9ff99f9f99fffffbbg13/dfddddff999fffffff9f9f9dffdddf9f9dfddfdfdd",
  "df999d9fbb9ffffffdffd9bfbfbbbf9f9f9d9fff9g12/40010eg12/54f54c71f1194f010affffff4901684",
  "f4119400148ffffff544108c0f32affffff4f0508fffffff00f48418ffa216900215f0121410fafffa8fff",
  "fff7555f431f1002f4101ffffff2941602f411f2141f0654d44354100f14320ffffff2f4500fbebfafffff",
  "f21cff0"]

/-- Packed bitset 46 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask46 : Nat := sunMask% [
  "bfff99efffefffffffafffacffffffffdfefffffffbfff9ffffffffbg15/dg14/cg16/bfffbg12/bbffbbb",
  "ffffbdfffff9f9fb9g23/dffffff99fffffffffbbffff9g12/dfdffdffffff9ffffdffffbg373/e7ffffef",
  "ffff575g15/555fdfffffff6g12/ddfffefdfdf7f7fffffffff7fffffcfdfffffffff4f5g22/bffbbffffb",
  "bg43/bffffffff99g34/bbffffbbg136/b7f77fa3ffffff3f7g13/efffffffefffe6ffffff2b7g22/7eg22",
  "/3ffbbg16/dfbfffabg11/affffffdfffdg23/efbfff9fbg178/dg41/dffffffff3fffffffff7f5ff7g14/",
  "dffdffffffff7ff7ff7ff7g26/dfffff4fedffffff5f5fddffffff5fffc5ffffff5f5fef7f5ff5fffff5ff",
  "ffff7fffffdfefe5ffffff7fffcg139/b1fff7af7ff7070fffff0g21/dg11/7d5fff3f5g15/7fffffefeff",
  "effffff8fcffeg145/7g10/0g15/dfffffff8fff9fffffff0dffff2fffffcg11/77ffffcg36/5ffb5ff7ff",
  "fcf9g15/5fffe4ffffff6fffa4ffffffeg11/6f3fffffffff77efffd7cg11/0feff77fb7g12/8ffffdbfff",
  "afbg17/dfffcfffffff8fff89ffffffffdfffffffff8f8ff9ffffffffefffffefefffffffbfafabffffbbg",
  "12/d9fff97fffbfffffff5fbfbbg18/5fffd1fffffffbbfffffdf91fffff7g14/dffdffffffffdf93fffff",
  "7g12/ebffda6f7fe7g22/eeg11/6g20/bff9ffffff77ffffefdff5ffffffff1fd0f3fff7g12/ddffffffff",
  "bbg34/99g16/ddg18/dffffdg16/bbg24/475g15/57fffcffffff4ffffeffffff6d5fff6g23/c7fffeffff",
  "ffcfdffcg18/b9ffdf377fb7274g15/775ff7ffffff3ffff3g32/effff7fff6ffffff7f5fd7fffffbg12/"]

/-- Packed bitset 47 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask47 : Nat := sunMask% [
  "ffffbbg16/bg84/bg493/7g28/55g23/dg10/7g11/7g17/dg270/7ffb3ffffff3g28/7ffffff3bg23/7g23",
  "/bffbbg18/bfffbbg11/bffffffdg29/bfff9g222/dg41/dg53/dffffff5g11/7ffff7ffffffdg10/dffff",
  "f5ffffff7fffffdffffdg397/7g10/3g23/dg11/3dg10/dg11/7fffffdg36/dfff5g41/5g59/7g133/dfff",
  "d7fffbg11/bg32/bfffffffffdg34/b7g23/bg65/bg49/dffffffffbbg35/dg16/dg19/dffffdg16/bbg24",
  "/dg17/57fffdffffff5g17/7g23/d7g15/dg19/dg10/bg29/7ffff7g41/7g10/d7g18/"]

/-- Packed bitset 48 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask48 : Nat := sunMask% [
  "ffff9bg26/dfeg51/eg20/bg23/bffffffbfdfbbg30/9g11/bg29/9fffffffffbg373/efffffefffffff5g",
  "15/5f7g23/dfffffdfff7f7fffffffff7g17/5f7g279/3f7g33/3f7g49/bbg22/eg12/affffffdfffdg23/",
  "efbfff9fbg178/dg60/7f5g35/7g35/7g11/7g23/7fefff7ffffffff7g168/bffff7affff7g42/7fffff3g",
  "17/7fffffeffffeffffff8ffffeg156/2g15/dg19/2fffff2fffffdg11/7fffffeg40/5ff7fffffdg15/7f",
  "fff7g18/eg11/6f7fffffffff7fefffffeg11/6fffff7ff7g12/8fffffbfffbg23/eg21/dg23/efffffeg1",
  "9/bbg12/dffffd7fffbfffffff7fffbg41/9g36/7g18/effffag28/eeg48/eg35/dg63/dg41/bbg42/dfff",
  "fcg20/dfffeg28/effffffcffffcg24/3f7fb7g18/7f5ff7g71/bg12/"]

/-- Packed bitset 49 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask49 : Nat := sunMask% [
  "ffffbbg16/bg23/9g60/bg493/7g10/7g17/55g23/dg10/7g297/b7g12/3g28/7ffffff3bg47/bffbbg18/",
  "bfffbg19/dfffdg25/bfff9g222/dg95/dffffff5fffddffffff7ffff7g17/dfffff5ffffff7g161/bffff",
  "fbfffffdg47/bg35/9g150/7g10/3g15/dfffffff9fff9fffffff3dffffbfffffdg11/77g45/5g29/5g11/",
  "5g59/7g12/bfffffffffbfbg21/dfffffffbfffbg19/bffffdg35/bg12/ddfffd7fffbfffffff7fffbg19/",
  "7ffff5fffffffbffffffff95g35/7g23/bg65/dg29/9fbg16/dfffffffffbbg35/dg16/dg41/bbg24/5g17",
  "/57fffdffffff5g42/7g10/dffffdg18/bfffff37ffb73g17/7g11/3ffff7g37/7g34/"]

/-- Packed bitset 50 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask50 : Nat := sunMask% [
  "ffff9g133/dg77/dg413/5fffdg31/7g29/5g273/b3ffffff3g28/7ffffff3g51/bbg16/dfbfffbbg11/bf",
  "fffffdfffdg25/bfffffbg178/dg41/dg106/ddg11/dg23/5g426/1g15/dfffffffdg11/3g11/dg58/5g41",
  "/5g59/7g42/dg11/dffffdg18/dffffdg53/97fffbg11/bbg41/1fffff7g29/bfffff7g17/b7ffff7g35/7",
  "g23/bg17/7g40/bbg35/dg58/bbg42/5ffffdffffff5g11/7g46/dg22/dg25/7g11/7ffff7g48/7g10/bg1",
  "2/"]

/-- Packed bitset 51 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask51 : Nat := sunMask% [
  "ffffdfffdg23/cfcg21/afeeffffdfffffcg12/bg14/9ffbffbg11/cg11/dffdffffdfdfdffdg30/dg17/d",
  "fdfddg18/dffffdg138/9fffbfbffffbffdfbg13/dfdfeg21/dfffbfffbfffffffefefefffdffbeffffaff",
  "ffffafdffaffffffffdfffdfdg123/7fffffff5fffffcg15/dfcg27/6f7fff7f7fffeg11/efefffffffff5",
  "f5g11/cfffdg125/bfffbg13/6fbfag31/6ffff7ff7fbf7g19/7fa2ffffffefbffag12/efffff5fffd7eff",
  "fa3ffdfdf2fffafffffffdg23/0fcfe23g15/ceffeff3g22/bbfffff6g12/efffefffffffff9feaffffffd",
  "fdfdg19/afbfebefffdfafffdfffffceffdffaeffffag24/dfdg128/dg17/9g32/bff9ffffff7f7fffffff",
  "fdffffffff7ff3ffffffff7ff3ff3ff3ff3g31/eg35/eg181/3ffff5bffff1ffffff9ffff9ffffffdffffc",
  "g18/6ffff43fffff7fffffeg10/8effffaffffff0ffff0g11/1dffffdg120/3fffbfffffbfffffff1g15/d",
  "g19/1fffffbfffffdfffdfffffdg29/bg18/5ff1ff9ff8g44/3ffffff2f3fffff5ff7ffcff9ffeff7fffff",
  "fff6ff7ff3ff3fffff1g10/9f1f1fag23/eg21/5ff9g14/7fffffcffdffeg17/3fbbg132/dffffd5f5ff5f",
  "fffff5f5ffdffffffdfdfecg26/dfffdf7fffef5fefffffffef7ff7g11/cfffff7ffdff4ffffffdffffdff",
  "ffbbffff9ffffffbg35/dffffdfffffdfdffffdfffffdffffbfffffffdffffbffffbg12/dg34/ccg23/9ef",
  "efbfff8fcg17/aaffffffefaffaffffffff8ffaefefffffff9fbfdff9g20/dffdg32/dffffffffdfffff9g",
  "23/bffffffffdffd"]

/-- Packed bitset 52 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask52 : Nat := sunMask% [
  "ffffdg27/cfcg21/afeeg44/bg33/dfdg33/dg19/dfdg417/cg15/dg29/ef7fff7f7fffeg11/efefffffff",
  "ff7f5g159/efffeg73/effffeg23/7ffffbbffffff3fffbg31/3ffff77g45/bg23/eg11/eaffffffdfffdg",
  "19/bfffefffffdfbfffffffffceg11/eg155/dg50/bffdg17/dg26/3g73/eg181/bffff7bffff7ffffffbg",
  "11/dg23/7ffff77g23/effffeffffff0ffffeg142/bg13/1g15/dg19/1g11/dg58/5ff7fffff9g51/af3ff",
  "fff5ff7ffcfffffeg11/6fffff3ff7g16/bf3f7fag23/eg21/5ffdg14/7fffffcfffffeg17/3fbbg252/df",
  "fffdg17/bg40/dfffffffdffffdg18/dffffbffffbg48/cg23/defffffffbg19/eeffffffefbffag24/bg2",
  "5/dffdg41/dg29/bg12/"]

/-- Packed bitset 53 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask53 : Nat := sunMask% [
  "ffffdfffdg47/bg13/eg27/9fffffbg11/dg11/dg45/dg19/dg21/dg154/bffdg17/dfeg54/bffffffffdf",
  "fbffffffffdfffffdg381/eg40/7g26/7fabg24/efffffdfffd7effffbffdfdf2g11/dg23/0fdfe3g23/3g",
  "22/bbfffff7g38/dfdg21/bffbg23/bfffffbg26/dg128/dg17/9g35/9g29/3g11/bfffffbg70/eg181/bf",
  "fff7fffff9ffffff9ffff9ffffffdffffdg18/7ffff57fffff7g16/9effffbffffff0ffff1g11/7g130/bg",
  "13/3g15/dg19/3g70/5ff9ffdffcg53/bfffff5ffffffffbffeg11/6ff7ff3ffbfffff1g12/5fdg25/eg21",
  "/7ffdg14/7ffffffffdffeg17/7g135/dffffd5ffffdffffff5f5ffdffffffdfffedg38/5fefffffffef7f",
  "f7g11/dffffffffdff5ffffffdffffdfffffbg11/bg40/dg23/bfffffffdffffbffffbg47/cg24/9efefff",
  "ffffeg17/abffffffefaffbffffffffbffbg10/bfffdff9g20/dffdg32/dg14/9g23/bg12/"]

/-- Packed bitset 54 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask54 : Nat := sunMask% [
  "g32/cfcg21/afeg11/eg103/dg17/dfdfdg661/efffag65/efffffffffbffbg23/7fffffbffffff3fffbg3",
  "1/3ffff7g46/bg33/dfebffffffffdg23/bfebg16/eg12/bg155/dg53/dg17/dg64/eg35/eg181/bffff7b",
  "g11/bg11/dg23/6ffff77fffff7fffffeg11/eg11/0ffff7g142/bg13/1g15/dg19/1g11/dg58/5ff3ffff",
  "f8g51/bfbfffff5ff7ffffffffeff7ffffffffefffff7g49/eg24/dg26/eg273/dffffdg17/bg40/dg12/d",
  "g10/bfffffffdffffbffffbg72/9efefffffafeg17/ebffffffefaffbg22/bg27/dffdg41/dg29/bg12/"]

/-- Packed bitset 55 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask55 : Nat := sunMask% [
  "g128/dg45/dg19/dg21/dg149/bffffbg22/eg49/effffbffffffaffffbg396/6fbg33/7ffff7ff7fff7g1",
  "9/7fa3ffffffeffffbg18/7ffff7effffbffffff2g35/2fffe3g23/3g22/bbfffff7g36/dfffdg24/bffff",
  "ffbg16/bfffffbg24/dg130/dg17/dg32/bffdffffff7f7ffffffffdg26/3fffff3g67/eg181/3ffff5fff",
  "ff9ffffffbffff9ffffffdffffdg18/7ffff57g11/eg10/9effffbffffff0ffff9g11/3dg125/3fffbg13/",
  "1g15/dg19/3g11/dfffdg54/5ff9ffdff8g51/3fbfffffdfffffcff9ffeg11/6fffff3ffbfffff1g10/9f1",
  "f9g25/eg21/7ff9g20/cffdffeg17/3fbg139/7g11/7f7g13/eg33/7fffefffefffffffef7ff7g23/7ffff",
  "ffdffffdfffffbg11/bg40/dfffffdffffffdg10/bfffffffdfffffffffbg47/cdg23/9efefffffafcg17/",
  "abffffffefaffbffffffffbffbg10/dfffdff9g20/dffdg32/dg14/9g23/bffffffffdfff"]

/-- Packed bitset 56 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask56 : Nat := sunMask% [
  "ffff3bg14/ef2fffffffffcfcg11/1g11/6g23/3g24/bg12/b3ff3377fff3777fffbfdfb9g23/dffffff99",
  "ffffff5fff3b5ffff55f55fffffff7ff77ffffffdf7ff7f7ff37g372/e7ffffff7fffffcg15/ddffff7f7g",
  "16/dcfffefffff7f7fffedffff77g16/7f7g141/bbffbag12/afffabg10/eg11/befffffffbg11/bg28/af",
  "fffag22/37ffffbbffffff3f7f3g13/3f7fff7fff77ffffff3b7f7g13/7fff77bg24/bff3g23/efffffffb",
  "fff2affffffdfffdg19/bfff6fffff5g11/46g11/6g17/bg144/777g21/7g10/dfffffffdg11/bdffff55f",
  "fdfffffff7g17/77g15/eg19/efeg23/eg11/efeg11/efffeg19/eg143/bffff7affff7dg17/dffffeg18/",
  "6fffff7fffff6g11/5fffffeffffeffffff0ffff6g19/bffb9ffffff575g16/dfffdffdfffdfff9dg14/df",
  "ff7b7ffff7ffd7dddfdfffff7g14/bfffbg13/bff3ff7g10/2fff7g11/df7fffff8fff9fffffff09ffff6f",
  "ffffdbfffff5ffff15ff1feg11/cfffffffff7g17/34ff7fffdfdg15/dffffcg10/c4ffffff8g11/af7fff",
  "ff5f469fcfffffef66ffffffff6fffff7f37g12/8fffbfbfffbfbg21/eebfcfffafffafffffffffdg17/df",
  "cd9fdf9fffefeg17/bbg12/ddfffd777fb7ffffff7f7fbg13/7f5fff5fff55fffffffbffffff5f5ffbg28/",
  "5f7ff7g138/dg22/bg23/dg16/dfffffffddfffddg17/dffffbffffbbg24/dfdg15/dffffcffffffcfffde",
  "fffffff9dfffefffffdbdfffffffffdfdfbffffffeffffffcffff8g18/abffb23f7fb73g19/dffdffffff2",
  "ffff5g24/7d7fd5bfcfcfffefeg18/bg12/"]

/-- Packed bitset 57 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask57 : Nat := sunMask% [
  "ffffbbg16/ag11/eg11/9g60/bg492/e7g53/dg10/7g29/7g143/bbffbag12/afffag11/eg12/efffffffb",
  "g11/bg28/affffag22/b7g12/3fffbg24/7ffffff3bg47/bffbg23/efffffffbffffeg40/dg222/dg94/eg",
  "23/eg11/eg428/7g10/2g23/8fff9fffffff0dffffefffffdg11/55ffdfeg40/5g41/5g59/7g12/afffffb",
  "fffbfbg21/efffffffafffag35/dfffffeg18/bg12/ddfffd7fffbfffffff7fffbg19/7ffff5fffffffbff",
  "ffffffdffbg33/7g138/dg22/bg23/dg16/dg13/dg22/bffffbbg24/dg22/effffffcfffdefffffff9ffff",
  "efffffdbg21/effffffcffff8g18/bbffff3fffb73g29/3ffff7g34/dg37/"]

/-- Packed bitset 58 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask58 : Nat := sunMask% [
  "ffffbg27/efeg23/eg23/bg24/bg732/bfffbg13/afffag11/eg61/affffag22/bfffffbbffffff3fffbg1",
  "3/7g17/3g51/bg23/eg11/aeg52/eeg198/7g105/eg35/eg439/2g17/7g17/2fffffeg23/eg11/eg31/7g5",
  "7/afffffff7g29/7g49/efffeg47/eg296/bg77/bffffbg73/eg28/effffffeffffag22/bg115/"]

/-- Packed bitset 59 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask59 : Nat := sunMask% [
  "ffffbbg28/eg23/eg23/bg24/bg18/77ffff7g53/7ffffff7g11/7g17/7g448/eg167/bbffbbg12/bfffbg",
  "11/eg32/bg28/affffag22/bg13/3fffbg31/3g48/bffbg23/efffffffbfffaeg30/bg21/eeg247/7g56/e",
  "g35/eg17/eg284/bg64/7bfffff7g29/bg23/7g10/3g35/2fffffeg12/7g10/eg11/eg58/eg18/ag11/ag3",
  "9/bg47/eg53/eg294/bg82/bbg72/effffffbg14/bffffffeffffffeffffag19/bffbf3g65/7g15/eg31/"]

/-- Packed bitset 60 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask60 : Nat := sunMask% [
  "ffffbg27/dfcg23/eg23/bg24/bg32/dffdg30/dg19/dfddg18/dg397/dg15/dg35/7f7fffeg23/7f7g159",
  "/efffeg11/eg61/effffeg22/b7ffffbbffffff3f7fbg31/3f7g15/7ffff7g28/bg23/efffffffbfffeeff",
  "ffffdfffdg19/bfffefffffdg11/ceg236/7ffdg26/7g37/eg35/eg181/bffff7affff7g18/dg23/7fffff",
  "7g23/effffeffffff8ffffeg156/2g15/dg19/0fffff6fffffdg15/9feg11/cg28/5ff7fffffdg39/ag11/",
  "af7ffffffff7ffcfffffeff7ffffffff6fffff7ff7g12/9fffbfbfffbg23/eg21/dg23/df9fffeg19/bbg1",
  "7/d7fffb7ffffff7fffbg39/dfdg36/7g138/dg22/bg40/dfffffffdg28/bffffbbg47/cg20/dfffefffff",
  "ffdg20/effffffeffffag24/3f7ff7g20/dg43/dfffcfdg24/bg12/"]

/-- Packed bitset 61 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask61 : Nat := sunMask% [
  "bff9dfbfbfffffffffbg13/cdcg21/8fefbfd9dffffddg15/eg11/9fffffbbffffcdffaf8fffffffffafbf",
  "fbffb9ffaf9faag30/8fffee8fd9feffddffffddfeffffffefffeeffffff8ffffefffbbfffddcg127/bfff",
  "bfbffffbffbg17/efeeg20/efeebfffbfefaffbefefffffffffeffffeffffffafaffag14/bffffffbg11/9",
  "fffffffcfffffffffdfcg23/cfff9fdfffffffffdfcfffffefffffeg11/8fffbfbfff9f9ffffff6ffbffef",
  "bfffff01g14/5f4dg22/cfff4f4fff7f55ffeffdff7f77ffefefffffffff5f5fffffbbffffb9ffdfag18/7",
  "g43/7fffff7g11/5g29/7fff7ffffffff6fffe7fffffffff7f66fefefffffff7f6feg19/7ffff7ff6ff76f",
  "e7f7fffffe7f6fffff6fe6ffffff6ffffefffff7g18/ef7fa3ff77ff2f7g11/efeg19/2f6fe62ffbb6g14/",
  "67f6g21/7bbff67e6afeffffffdcaffffeffffbffffffeaffffffdfffdg19/9fffef9fffdfbffdcbdffdfe",
  "fffffeffffeeg24/dfffffefffeeffffffffbbfeffefeeffffffdfdfddg30/8fffc9ffffffffeffeg20/bb",
  "bbffefea8fafffbffbfd3f3g45/bfbffdffffff7f51ff7f5dfdff77f7g14/7fffff3bf7ff37ffff9g17/df",
  "ffff5ffdffffffff4fd4g20/7fe6fffffffff5e5ff6ff6ff67ffff67eeg11/cfffffffff7ccg126/3ffff7",
  "bf7ff7ffaffebf3fffffffffdg23/7f7ff73f7fffffffff6f6ff67f6ff6ef6ff6ffffff0ffffeff3ff7ffb",
  "ff78fag123/0ff9bg10/9ff0fffbg10/ddg19/0ffffffff9ffcffddfcffdff7ff7ffeg11/eg14/3dg12/5a",
  "f3ffbff8g15/7g23/6ffff78fffff2f3fffffdff57f6ff7ffeg11/2ffbff3ff3fffff1ffffff4ffb8f3f3f",
  "affff3f79f8fa9ffffff7fffe7g20/5ff5ffffff0f23c1ff7ff77f6ff7ffe7e7g14/37bg18/97fbfb3ffff",
  "ff7fbfbbg32/bfffdff995ffd7d75ffdg11/7g10/bffbfff3b7ffdffbff9fffeffbaa7f7ff7ffffff6f7fa",
  "bffffff7f7ff6g18/efffeeffffffff33f3ef7ff67ff7ffef77f6g17/3ffbfe2ffbfffdff9f9ffffbbg47/",
  "dfffdddfffddffffdg20/dffffffffbbbfffbfbg21/5feg12/5ffdccg18/5f4ffcefefbf6f23ebg15/7eef",
  "fffff4f9ff8ffffffff0fc8fffffffffdd3bfffbg12/bffffff7f5df7g18/3ffff77f79ff3f73f3g15/7g1",
  "7/bfbffffffbfdfff"]

/-- Packed bitset 62 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask62 : Nat := sunMask% [
  "ffffdg13/bg15/eg91/affffbffffffaf9fag31/dfffefffffffffdfffffdffeg18/8ffffeffffbfffdfcg",
  "397/5g35/7g29/5g269/efffa3ffffff3g15/eg19/3fffff2ffff7g40/bbffefeg11/dg18/affffffdfffd",
  "g23/efbfffffbg178/dg50/bg11/dfffffdffdg56/dfffffdg11/dfd5g22/eg12/5fffff7ffffffffeg14/",
  "dg10/cg385/0g15/dg19/2g29/eg27/dg12/5efffffffdg15/7g23/6g11/efffffffdff5ffefffffeg20/7",
  "g16/df7fffeg19/7fffe7g30/cfeffdfffff7ffefffffefe7g35/97fffbfffffff7fbfbbg32/bffffffff5",
  "fffff7g29/bffffb7g17/b7ffff7g18/7ffff6g18/efffefffffffffbffbeffff6ffffffeffff6g22/eg17",
  "/bbg53/dg40/bbg42/5ffffdg18/dg46/dg22/dg18/bffffff7fdg21/7g52/bg12/"]

/-- Packed bitset 63 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask63 : Nat := sunMask% [
  "g126/bfbffbffbfffbf9fbbg30/9fffffdfdg11/dg21/dfffffffffbg133/bfffbfbffffbffbg19/eg23/e",
  "fbfffbfffffffefefffffffffeffffeffffffafaffag14/bg123/7g13/cg15/dfcg23/efff7fffff7g19/e",
  "fffffffff5fdg15/dg143/6fefefffffffff6g21/7ffff7ff6fff7ffff7ffffffff6fffff6fe6ffffffeff",
  "ffeg24/efffa3ffffff2g35/3ffff73g22/7g22/bbfffff6g29/bffffffdfffdg19/bfffffdfffffbfffdb",
  "g42/dg19/bfffffefeeffffffffdfddg30/afffc9ffffffffeffeg20/bfbbffeffaafaffffffffdg50/bff",
  "dffffff7f5ffffffffdg32/3fffff9g37/dg23/e7g17/7g23/dg138/3ffff7fffff7ffafffbf3fffffffff",
  "dg23/7f7ff73f7fffffffff6feff6ffeffeef6ff6ffffff4ffffeg11/79fag123/3fffbg13/1g15/dg19/1",
  "g11/dfffdg54/5afbfffff8g39/6ffff7ffffff2f3fffffdfffff6fffffeg11/7fffff3ff7fffff5ffffff",
  "5fff9f3fbfag23/eg21/7ffdg20/6fffffeg17/3fbg19/7fffb3ffffffffbfbbg32/bfffffff9fffffff5g",
  "28/bffffb7ffffffff9fffffffff7ffff7ffffff7f7g11/7ff6g32/7ff7eg11/ef7ff7g23/6ffffffdffff",
  "dffffbbg47/dffffdfffffdg25/dfffffffffbbg46/ccg23/defefbfffafebg16/eeffffffefbffaffffff",
  "ffbffbg10/dfbg25/dg74/bffffffffdfff"]

/-- Packed bitset 64 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask64 : Nat := sunMask% [
  "ffffdg27/cfeg21/8g29/eg39/bffffbffffffbf9fbbg30/9g19/dg21/9fffffffffbg373/efffffefffff",
  "ff5g15/5f7g23/dfffefdfff7f7fffeg11/eg11/5f7g267/ef7fa3ffffff3f7g11/eg21/2f6fff3g19/eg2",
  "5/bbff6ff7g16/eg12/affffffdfffdg19/bfffefbfffdfbg10/eg11/eg155/dg50/bfffffffff7f5fff7f",
  "5ffdg26/7fffff7g67/eg18/7g162/bffff7bffff7ffffffbg11/dg23/7fffff3g23/effff6ffffff8ffff",
  "eg11/7g130/bg13/0g15/dg19/1g11/cg17/eg40/5ff7fffff9g15/7g23/eg11/2f3fffffdff7ffefffffe",
  "g11/6fffff7ff7g12/cfffbf3f7fag23/eg21/5g17/7fffffefffffeg17/7fbg18/97fffb3ffffff7fbfbb",
  "g32/bfffffff9g36/bg18/effffa7f7ff7g18/7f7ff6g32/bfffef7ff6ffffffeffff7g17/7g12/dffff9f",
  "fffbbg52/dg31/dfffffffffbbg47/cg24/efffbg23/eeffffffffbffaffffffffdg13/dbbg25/dg74/bg1",
  "2/"]

/-- Packed bitset 65 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask65 : Nat := sunMask% [
  "bffbffffbg25/eg21/bfffbg25/eg11/bfffffbbffffeg17/bfffffbbffff9fag35/efffdbg10/dg30/bbf",
  "ffdfcg131/bfbffffbg23/eg22/eebfffffefaffbefefffffffffeffffeffffffafaffag14/bffffffbg11",
  "/bg47/bg41/bg14/7ffbg62/7ff7g11/7g14/5ffffffffbffffffffdg70/7g11/5g29/7g138/efffa3ffff",
  "ff3g13/efeg19/3fffe62ffff7g15/7f7g21/7bbffe7e6efefffffffdbg48/9fffff9fffffbfffdg43/dg1",
  "9/bbfeffffeeffffffffdfddg34/c9g11/eg20/bbbbffffeaefffffbffbfd3f3g45/bfbffdffffffff53ff",
  "7fdffdff77f7g26/b7ffff9g37/d4g22/e6fffffffff7e5fffff6fff7fffff7g13/cfffffffff7eg367/1f",
  "ffbg13/3g15/dg19/3g17/dffffffff7g29/7dg12/5af3ffbff9g39/6ffff78fffffafbfffffdfffff6ff7",
  "ffeg11/3ffbff3ff3fffff1ffffff4ffb9f7f3faffffbff9f8fag11/eg21/7ff5ffffff6f67c7fffff7ff6",
  "fffffeff7g14/3fbg18/9g12/7fbfbbg32/bffffffbf5ffd7ff5g14/7g10/bffbfff3b7ffffffff9fffeff",
  "baf7f7fffffffff6f7fafffffffff7g35/3fffeffffffff7ffef77g22/bfeg12/9ffffbbg47/dfffffdfff",
  "fdg35/bbg136/dbg17/bffffffff5g27/7f7bg41/bfbffffffbfffff"]

/-- Packed bitset 66 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask66 : Nat := sunMask% [
  "afaa2f2fb22f6f26ffefaaffffffff6f666f3f622fffffffff6fffafafaf3f3f3fffffff6ff66f6ff6ff3f",
  "337fffffff2f222f3f733ffff62g11/00ff92c0ffaefaff0a4fffffffff0600ff2220ffffffff46f4fffff",
  "fff0f89ffffffffc64fff66e6ff1319fff311ffaa8cff0220fff660ff22236ffee64ff6c44ff6f5g12/4ff",
  "6c54ff6c4ffffff4ff6fccffedf7fffee7ff6e74ff7dceffeeffff7ff5ff7dd4ff6c4cffee4fff6c47ff7f",
  "7cf0a808f93b08f0ff0cf4ec4ffffff8f42f0g18/8f228f9f2f8f8f0381efe6eeef66e69f1399dff7f59f1",
  "391fff2a0fff680cf02812fba623fb2620f56f24f1f42ffffff1f13f3g12/5f57f70f324f2f3f622f36e34",
  "ff64f6ff6e61f13db1ff35bff1f420f13e2ffffff0f16431f8b001f931f1f87ff9f8b40ffffff1f83011f8",
  "318ffffffffc7f49fa74f9f9fa81f83915fef4c7ff7f71ff71b1ff3f11f8320g12/5ff74f0f0a5c0f9614f",
  "fffff4f0a54ffffff0f82142f2236ffffffcfcefc4f221f4f4f540f8395ffffff6f67f61f179d1ff3150f0",
  "2140f0f34ffffff2f02150f0f0c0f9f0c2f2ffeg12/2f4f0c0f2f0cffffff5f4ffc0f2f8f3f1f1d1f1f9df",
  "fffff6f6fef9f1f1f1fff1d4f0f0c0f0f2cffff0c0f0f8d3ffb512fd2002f16f02f1e48ffffffaffa882f4",
  "680ffffffefdeff3f3f1f2f0f003f0289ffd75d6ff6e67f575f3ff3912f0200bf0221fff6006f56452f0a4",
  "20f92420f06f60f0ec7ffffff8ffaeaff1242ffffffff46f60f324f1f0f4a0ffac36fcf4e6f66e61ff35b1",
  "ff753ff0f4a0f0f72fffe4f0f2343df9fd9cf9a89cf9ff9efbaebffffffcf9a99cf9aafffffffcfdefddff",
  "a8fcfdf89ffbb89cffecdeffeefdfbb99dffb9bffffffef9aa9fffe8fcf9aad2f0a002f9f20ffffffaf8ee",
  "8g12/2f0200ffffff6f46ff2f22ff2f0f08ff02816fe74c6f66e63f13193fff11afaaab2f0220fff6082f4",
  "221cf4ff45fdefcff46ff4f5ef5ffffff4f56f44f46f6ffffff7f66f66f66ff4f4ff44f46fd4fc6fcfff6f",
  "65f57fd5ffff54f46f44f46f4fff6f6g12/efdecf4ff7f78f8af9ffffff4f5e450ff201ffffff4f5ff50f2",
  "24f0f8f0f0f0a956ff66f6f6fef1f3f191ff3110f03014f4665ffffff1f0289g240/1fff313ff7f31fffff",
  "3ffff3ffffff1ff7135ff75fffffff5ff7f51fff1fbfff9d1ff7915ff7fdfff7f71ff7195ff75d3ff7371f",
  "f733fff7df1ff715g120/8fca894fd2035f46f58fcbcbffffffafeaab8fce89ffffffcf46ffff775f8f4f2",
  "10f43814fe6cf7f66e71f53191ff3114f42010f4321fff6090f42118f8a8a8ffa888f8ff88faac8g12/bf9",
  "b99ffffffcfceff8faa8f8f8f88cfcecfcfceccefeeee9f9b99ffffff8f8a889f8ba8ffffff8f8e892ffa2",
  "30fd2f4ffffff0f4a42ffffff0fc200ff4200ffffff4ff6f4ffffff0f4f100f4f814fcf4c6f67e65f53191",
  "ff3510f42011ffff0fffff0ff53112f0a08ffb22a0f17f80f1af8ffffff2f262a0f460affffff4f4ffd0f2",
  "20f0f4ff84f4ecd4fc64c7f77ff1f131dg12/0f0f28fff6fc2f222b4f4e444fd6464f4ef48f0a40ffffff0",
  "fff880f0200ffffff4f46f6ffffff0f1f908ffa8f6fc6ccffffff1f33191ff311ffffff0f02a0g12/1f1b1",
  "3ffffff9f9ffb1f1b53ffffff5f93131f1353ffffff5f57f71f3b1f1f1f133f33b3dfffff7f77f7ffffff5",
  "ff7571f1313ff9b33fff7131ff313"]

/-- Packed bitset 67 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask67 : Nat := sunMask% [
  "2f2a2f2fb22f2f26ffafaaffffffff6f666f3f222fffffffff6fffafafaf3f3f3fffffff6ff66f6ff6ff3f",
  "333fffffff2f222f3f333ffff62g11/00ff9200ffaefaff0a4fffffffff0200ff2220ffffffff46f4fffff",
  "fff0f01ffffffffc64fff66e6ff1319fff311ffaa88ff0220fff620ff22236ffee64ff6c44ff6f5g12/4ff",
  "6c54ff6c4ffffff4ff6f4cffedf7fffe67ff6e74ff7dceffeef7ff7ff5ff7d54ff6c44ff6e4fff6c47ff7f",
  "78f0a808f93b08f0ff0cf4ec4ffffff8f02f0g18/8f228f9f2f8f8f0381efe6eeef66e69f1399dff7f59f1",
  "391fff2a0fff6808f02812f3a623fb2620f16f20f1f42ffffff1f13f3g12/5f57f70f324f2f3f622f32e34",
  "ff64f6f76e61f135b1ff353ff1f420f1362ffffff0f12431f8b001f931f1f87ff1f8b40ffffff1f83011f8",
  "310ffffffffc7f41fa30f9f9fa81f83915fe74c7ff7f71ff31b1ff3f11f8320g12/5ff74f0f0a140f9214f",
  "fffff0f0a54ffffff0f02142f2236ffffffcfcefc0f221f4f4f540f0395ffffff6f67f61f131d1ff3150f0",
  "2140f0f34ffffff2f02150f0f0c0f9f0c2f2ffeg12/2f0f0c0f2f0cffffff5f4ffc0f2f0f3f1f1d1f1f9df",
  "fffff6f6fef1f1f1f1fff1d0f0f0c0f0f2cffff0c0f0f0d3ffb112f92002f16f02f1a40ffffffaffa882f0",
  "200ffffffefdeff3f3f1f2f0f003f0281ffd75d6ff6e67f575f3ff3112f02003f0221fff6006f56452f0a4",
  "20f92420f06f20f0a43ffffff8ffaeaff1242ffffffff46f60f324f1f0f420ff2c36fcf4e6f66e61ff35b1",
  "ff353ff0f420f0f72fff64f0f2343df9f99cf9a89cf9ff9efbaebffffffcf9a99cf9aafffffffcfdefddfb",
  "a8fcf9f89ffbb89cffecdeffeefdfbb99dffb9bffffffef9aa9fffe8fcf9aad2f0a002f9f20ffffffaf8ae",
  "8g12/2f0200ffffff6f46ff2f22ff2f0f00ff02816fe74c6f66e63f13193fff11afaaab2f0220fff6002f0",
  "2214f4ff45fd6f4ff46ff4f5ef5ffffff4f56f44f46f6ffffff7f66f66f66ff4f4ff44f46f54fc6fcfff6f",
  "65f57fd5ffff54f46f44f46f4fff6f6g12/efdecf4ff7f78f8af9ffffff4f56450ff201ffffff4f5ff50f2",
  "20f0f0f0f0f02916ff66f6f6fef1f3f191ff3110f03014f4665ffffff1f0201g240/1fff313ff7f31ff7ff",
  "3ffff3ffffff1ff7135ff75fffffff5ff7f51fff1fbfff991ff7915ff7fdfff7f71ff7195ff7553ff7371f",
  "f733fff75f1ff715g120/8fca890fd2035f46f58fcbcbffffffafeaab8fca89ffffff4f46f7ff775f0f4f2",
  "10f43814fe64f7f66e71f53191ff3110f42010f4321fff6010f42118f8a8a8ffa888f8ff88faac8g12/bf9",
  "b99ffffffcfceff8faa8f8f8f88cfcecfcfceccefeeee9f9b99ffffff8f8a889f8ba8ffffff8f8a892ffa2",
  "30fd2f0ffffff0f4a42ffffff0f4200ff4200ffffff4ff6f4ffffff0f4f100f4f814fcf4c6f67e61f53191",
  "ff3110f42011ffff0fffff0ff53112f0a08ffb22a0f17f80f1af8ffffff2f222a0f020affffff4f47fd0f2",
  "20f0f0ff84f46cd4fc64c7f77ff1f1319g12/0f0f28fff6fc2f222b4f4e444fd6464f46f40f0a40ffffff0",
  "fff000f0200ffffff4f46f6ffffff0f1f108ffa8f6fc64cffffff1f33191ff311ffffff0f0220g12/1f1b1",
  "3ffffff9f9ffb1f1b53ffffff1f13131f1313ffffff5f57f71f331f1f1f133f33b3dfffff7f77f7ffffff5",
  "ff7571f1313ff1333fff7131ff313"]

/-- Packed bitset 68 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask68 : Nat := sunMask% [
  "bffbg10/b7ffefag13/6f3fe32fffffffffefffbfbfff3fbg18/7g20/3ff33ffff7eg11/aaffffefffaffa",
  "ffbfeg11/eefffbfag11/effffffffag11/efeg17/bbffffffffabbbffffefffefefffffeg10/7g18/eg13",
  "/6ff7ffffffff7fffff7ff7ff6ff7g35/7eg12/ag12/efeg14/6g18/efffffffafffefafffefeffeffeg33",
  "/efafffbffbffbfffffafffffefbf6g28/7g14/eff7effff76ffff7g20/efbbffffffffafbf6g23/eg11/e",
  "g23/eg17/eeg40/ef3ffb7fffffbfffffff7g15/7f3ffb3g17/bf7g41/3fff3g136/bfbffffabaffffa2fb",
  "feg11/ee7ff7e7ffffffefffff3fbfbf2fafffffa7fbfff7fffff7g12/bfffffffbfa3bbfff7afffffff3f",
  "ff6fbffffaffb7f6ffeg13/eeffbf6eg12/2fff6f3fafff6fffe3ffffffffeg33/afaf6g11/abg36/effff",
  "fffffafefffffffbfffefffeg27/bbbbffffffefbfafbffbbebfffbg37/6fe7ff2fbfff2fafffffa3f76fe",
  "77effeg13/bfffffff3fb337fff73fefe33ffffffefffffeffe7g19/effeg11/effeg21/7fefff7g29/7g2",
  "0/effff7afbg13/efbfff23ffffffeffff76fff6fffbfffffbfbf7fff6g17/bbffffff6ffff7ffffffbfbf",
  "ag241/3fff3bg12/3g17/7fff7fffffff7ff7f73fff3g16/7fffff7g20/bff733fff7g132/ebffffabffff",
  "f7ffefeg11/efffefabffffffffefffffff7fffefffffefa3ffffefffeg14/bffffffffef7fffffag10/ba",
  "affffffeffffaefffeg16/bfbg18/efffffefffefeffffeg27/bbbffffffefffaf3ffbffbg11/3fff7g15/",
  "e33g19/3fffff6fffbf6fff7ffff7g35/33fbffffeffffbfaffffeg16/6ebfeffeg12/7fff6fafefffefef",
  "efffe76efff7g20/afefbffff7ffbff73f7fff6effffeeeffff6afef6g11/ef7fe3afffffff6ffff6fffff",
  "f7g11/7fefeeg16/bfffffff6fe7f7g24/bffffb3fff7g11/7f3ff3f3fffffffff7f77fff3f7fffff7ff3b",
  "3g33/bfffff73fbff73f"]

/-- Packed bitset 69 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask69 : Nat := sunMask% [
  "g15/7g18/7g46/7g23/7fffff7g18/efffeffeffffeg12/eg17/effffffffeg49/efffffeg16/7g53/7g41",
  "/7g43/7g154/eg47/6g119/eg35/7g329/effffffefffffeg17/eg22/eg11/eg47/eg11/eg47/eg111/e7g",
  "10/efffffe7f7g33/77ffff7fffff77ffffffefffffefff7g22/eg11/effeg27/7g29/7g25/7g22/eg12/7",
  "g53/7g10/eg245/7g46/7f7ffff7g22/7g24/77fff7g252/eg65/eg47/eg82/7g36/7g59/efffffffffefe",
  "g33/effffff7fffff77fffff7g48/7g51/7f7g46/7g16/7f7ffff7g59/7f"]

/-- Packed bitset 70 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask70 : Nat := sunMask% [
  "g18/eg19/efeg19/7g20/7g23/7g19/bffffefffeffeffbfeg18/eg20/ag11/eg30/bfbg27/7g44/7fffff",
  "7ff7ff6ff7g35/7eg12/bg12/eg43/bfffeg49/afffbfffffbfffffefffffeg47/efffeg31/efbg11/bg25",
  "/eg35/eg18/eg42/7g59/7g189/afffffffbfbg35/bfbfafafffffeg35/abffffffafffffff3fff6g10/7f",
  "7g42/3fbfffffffeg59/bg47/afeg11/eg31/bbfbg12/bffffebg47/6fbfffffafffffe7f76fe7feg38/e3",
  "fffffffefffffefff7g22/eg36/7fefff7g29/7g20/effff7afbg19/eg13/efffffffbfffffffff7g21/bb",
  "ffffff6ffff7g257/bg52/bg16/7fffff7g25/bfff7g138/bg47/7g53/bg11/aag16/eg37/efffffefffef",
  "fffffeg27/bfbg12/7g59/7fffffefffff6ffffffff7g35/3ffbfffffffffbfeg25/eg15/7fff7fafeffff",
  "fefffffeg27/efeg15/7fff6effffeeffffffefffeg15/efeg19/7g13/effeg16/bfffffff6feff7g30/bg",
  "47/7ff7f7g33/bfffff77ffff7ff"]

/-- Packed bitset 71 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask71 : Nat := sunMask% [
  "bffbg30/eg19/bfffffbg44/bg18/bbffffefffaffaffbfeg11/eeg26/eg11/eg19/bbfffffffffbbfffff",
  "eg22/7g18/eg25/7fffff7ff7ff7ff7g35/7eg12/bg29/7g26/bfffffbg47/bfffffffffbg15/eg47/eg34",
  "/bffffffffbfbg25/eg11/eg42/eg45/bffffffbg47/bg47/bg143/abfffffa3g16/effffeg13/3fffff3f",
  "efffffe7fbfff7fffff7g22/e7bbfff7efffffffbfffeffffffefffffeffeg13/eeg18/bfffefbffffffff",
  "febg58/ag47/afffffffffbg35/bbbbg18/bg47/3fbfff3fafffffa3ff7fe7feg16/bfffffffffb3b7ffff",
  "fffff3g13/efff7g19/effeg36/7fefff7g29/7g42/efffffeg13/7fffffffbfffffbfbg43/bfbg243/3ff",
  "fbbg12/3g35/3fffbg16/7fffff7g25/7fff7g251/baag64/effffffeg28/bbg12/7ffbg14/7g19/eg21/7",
  "fffffffffbg10/7g38/bfffffffffbg23/eg23/eg11/effff7fffff7g24/bffff7g26/bg41/7g33/bg43/3",
  "g41/7fffff7ff3b3g33/bffffffffbff7ff"]

/-- Packed bitset 72 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask72 : Nat := sunMask% [
  "g15/7g65/7g52/effeg23/eg11/eg20/eg96/7g17/7g41/7g325/eg417/7f7g53/7g173/eg44/e7g16/e7f",
  "7ffeffeg27/7g10/e7fffffffefffffeffe7g22/eg11/effeg23/efff7g29/7g25/7g35/7g53/7g303/7f7",
  "g27/7g29/7g253/eg71/eg123/7g35/7g70/efffffeffffff7g22/effffff7fffff7fffffffefffffeg26/",
  "eg14/6g50/e7f7g63/7f7g15/7f7g39/7fffff7ff"]

/-- Packed bitset 73 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask73 : Nat := sunMask% [
  "g125/7fff7e7g10/eg17/eg10/7f7g21/7eg16/7g11/bf3fff7f3ff33ffffffff7ff7f7g36/7ff7g23/7g1",
  "4/7ff7g17/7f7ffffffeffffbffffbfefffffefffeg31/bffbffffffffefffefefefffefefeg22/bfbffff",
  "abffefffafbfefbfbfefefffffefffeg33/bfefffffffefffefffffffefffeg19/efbg11/bfffbfaffbbfb",
  "fbfffefffbfffebg26/efffffffefffffffffefffffefefffffffbffffbffffffffeg21/7g17/7ffff7g30",
  "/7f7fffffffff7g23/7g10/7ff7g11/7fffffffff6fff6feg27/efffffff7fffff7fffeg19/efffeg13/6f",
  "ff6f6g23/2ffb3f7ff7ff3g19/efffffffffefffff3fbf7fffffff7fefffffffff6ff7g11/7ffffef7ffff",
  "3fffff77g11/636ff7776f77f76fffe7g16/eg25/efffefefffef6f67effffbfb7ff77fff6f6f6f3ff3fff",
  "f6g13/efbbbg10/bfbg24/eg21/efefffeg27/bbfbffffffffbbffaf2ff33fbff3g26/efffffffff6f67ff",
  "3f2bg10/6ff7efe7ffffffffbfbbfbfffff7efeg17/63ffef6ff7fffffffff7ff6ffff7g14/efffffffff7",
  "f67f77f7fffffffff7f7fffefe7fffff7ffffffff7g11/ef6ff7fff7g14/effffffff7f7affbfbg16/efff",
  "ffff6f7ff7ff2b6g13/eff76f6f6fefbfbffbfff77f6f6f6g15/7g243/3fff33g12/3ffff3g24/7ff7f73g",
  "11/7ffff7fff7fffff7ffffffff7ff77f7fff777ffff3fff7g128/afffbfefff2fffffffbffbeg17/effff",
  "fffeff7ffffff7fffffffefffefffffeffff7ffbffbfffff77fffff7feff3fffff72g11/abbffbbbg10/eb",
  "g30/bffbefffffffefffefffffffeg17/effffffffbfbg12/6fff3feg15/6g25/6ff7g14/6f6fefefef6fe",
  "ff7effffbff7ff7ffff6f6g15/73ffafffbfffbfbbefffffag19/eg15/bfafffffffffefefffffefffffff",
  "ffbg17/efaffbg18/efff67ffffffeffbeg15/efefffffffef6ff7g16/efefefefffffffffbbfbffff77ff",
  "ffffef6ff7g12/3f3g15/3fff73g24/7f77f7ff3bffffffff7f7ff7ffffff7g11/7ff7777fff77ffbbf3ff",
  "f777fff3ff"]

/-- Packed bitset 74 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask74 : Nat := sunMask% [
  "g130/eg11/eg53/eg28/bfbg18/7ffff7g36/7ff7g23/7g14/7ff7g17/7f7ffffffeffffbffffffefffffe",
  "g47/efffffeg40/bffffffbfbfffbfbfffefffffefffeg35/efffffffefffeg31/efbg11/bfffbfeffbbfb",
  "fbfffffffbg39/efffffffffefffffefeg43/7g17/7g97/7g15/eg27/efffffff7fffff7fffeg43/6g27/3",
  "fffffff3g29/efffff3fbf7fffffff7feg12/7g23/3fffff77g11/6b7fff77ef77f7ffffeg17/eg25/efff",
  "efffffffff6fffffffff7ff77fffffff7fbff3g20/bfbg37/eg21/efefffeg27/bbg16/afffffbff3g26/e",
  "g11/67ffff2g11/6ff7ffe7g19/7g20/63ffff7g12/7g22/eg11/67f7ff7g11/7ffffff7fffff7g29/7g23",
  "/7f7affbg18/efffffffef7ff7ff7g15/efff6fff7g12/77g265/3ffffbg12/3g29/7ff7f73g20/7fffff7",
  "ffffffff7ff77g12/bfff7g138/3g101/bg11/abg16/eg43/efffeg34/bfbg12/6fff7g17/7g43/6f6fffe",
  "fff7ffff7ffffffff7ff7g22/73ffafffffffffbfeg25/eg17/eg11/efffffeg27/efeg25/67ffffffeffb",
  "eg15/efefffffffefeff7g16/eg23/77ffffffefeff7g12/7g17/3fff7g33/3fffffffff7ffff7g18/7ff7",
  "g10/bbf3fff777fff7ff"]

/-- Packed bitset 75 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask75 : Nat := sunMask% [
  "g160/eg12/7g21/7g17/7g22/bg12/7f7g63/7g17/7g31/bg48/bg15/eg41/abffefffefffefbg11/eg39/",
  "eg11/efffffffefffeg19/eg13/bg141/7ffff7g30/7f7fffffffff7g23/7g10/7ff7g11/7fffffffff7g4",
  "1/7g29/efffeg17/6g25/effbff7fffff3g19/eg15/3fbf7fffffff7feg12/7g16/ef7g10/77g11/737fff",
  "f77ffff7g71/b7fff7fffffff7f7fffffff7g13/eg41/eg21/efffffeg45/bffffffffbg26/eg11/eg17/6",
  "ff7ffeg11/bffbfffff7g20/77fffffff7g12/7ffff7g24/7ffff77g11/7g14/7ffffffff7g20/7g14/eg1",
  "0/7affbfbg16/efffffff6f7ff7ff2f6g19/efefefffbg11/6f6g259/3g17/3g35/3g20/7fffff7g18/7g1",
  "0/7g252/abfffbfbg11/bg34/eg11/efffffffeg41/efff7feg41/eg19/efefffef6feff7eg10/7ffffefe",
  "g19/eg17/eg19/eg17/eg11/efffffeg27/eg23/eg11/effbg16/efffffffffefeff7g16/eg15/bbfbffff",
  "77ffffffefeg15/7g17/7ffff3g42/7ffff7g18/7ff777g15/777fff7ff"]

/-- Packed bitset 76 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask76 : Nat := sunMask% [
  "g125/7ffffeg11/eg28/7f7g21/7eg16/7g13/bfff7f3g17/7g39/7g23/7g17/7g17/7f7ffffffeffffbg1",
  "2/efffeg47/efffeg32/bffffffffefffffffefbfffefffffffefffeg35/eg11/eg31/efbg11/bfffbffff",
  "fffbfbfffeg43/efffffffffefffffefeg21/eg39/7ffff7g42/7g37/7g11/7fffffffff7fff7g37/7ffff",
  "f7fffeg37/6fff6f6g27/bf7fffff3g35/3fbf7fffffff7feg12/7g16/ef7g10/77g11/737fff77g68/7ff",
  "fffffff7fff7fffffff7f3ffbg18/eg41/eg21/eg60/3g38/67ffff2g11/6fffffeg20/7g20/67fffffff7",
  "g17/7g27/7f7g21/7fffff7g29/7g14/eg10/7affbfbg24/ef7ff7ff6f6g17/6fffeg15/6f6f6g259/3g17",
  "/3g29/7ff7ff3g20/7fffff7g18/7f7ffffffff7g128/afffffefff2fffffffbffbeg25/efffffffff7g11",
  "/eg10/7g11/77fffff7fefffffffffag11/abg16/ebg30/bfffeg11/eg25/eg10/bg12/6fff7g43/6ff7g1",
  "4/7f7fffffff7ffff7ffffffff7ff7g22/77ffafffffffffbbg44/eg11/efffffeg27/eg23/efff6ffffff",
  "feffbeg25/efeff7g16/eg23/77ffffffeg17/7g17/7fff73g42/7f7ff7g18/7ff7777g10/bfff777fff7f",
  "f"]

/-- Packed bitset 77 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask77 : Nat := sunMask% [
  "g142/eg53/eg36/bfffbffffffff7ffff7g36/7ff7g23/7g14/7ff7g26/effffbffffffefffffeg35/bg11",
  "/eg46/bffffffafbfefbfbfffffffffeg37/bfeg11/efffffffefffeg19/eg13/bfffbfeffbffbfffffeff",
  "fbfffebg26/efffffffefffffffffefffffefeg61/7g47/7g23/7g25/7fffffffff7fffffeg35/7g29/eff",
  "feg17/6f6g35/3g29/efffff3fbf7fffffff7feg12/7g16/ef7g10/77g11/6b7ffff76ffff7ffffe7g16/e",
  "g25/efffefffffffef6fffffffff7fff7fffffff7ffff7ffff7g55/eg21/efffffeg45/affffffff3g26/e",
  "g11/eg17/6ff7ffe7g19/7ffeg17/77ffef6g20/7g14/efffffffff7f67f77f7fffffffff7f7fffffeffff",
  "ff7ffffffff7g11/efeff7fff7g25/7affffbg16/efffffff6ffff7fffbg17/76fefffeg17/6g259/3ffff",
  "bg12/3ffff3g30/3g20/7fffff7g18/7g10/7g228/7g11/3g11/abg16/ebg42/efffefffffffeg41/efff7",
  "g61/efefffffff7feff7g11/7ffff6f7g15/77ffeg11/eg25/eg17/eg11/efffffeg27/eg28/7fffffffff",
  "bg16/eg11/eff7g40/77ffffffffeff7g12/7g17/7fff73g42/7ffff7g18/7ff7ffffff77fffff7fff7f7f",
  "ff7ff"]

/-- Packed bitset 78 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask78 : Nat := sunMask% [
  "bffbffafbfefffffffeg15/efffeg17/bfffbfbg33/afbbeffffbg19/3ffbfe7ffaffaff2fefffffffff6f",
  "e6ff67f6g20/6ffbffffffffe7eg21/ebaefff3b2fff7f7ffffffeffffefffffffff7f7g17/76ff7f6g12/",
  "efffff7ffffe7ff7f76ff7g14/7ff7g13/efff7f6fff7f7ffffbbafbfbbffffffefefefffffffffeffag24",
  "/bfffffefafebefefeeffeffeg12/bfbfbbfffffeffffffefaffbbffbffbfbfefffffffefffeg35/efbfbf",
  "ffefffefffffeg13/bffbffffbfefffbbffffffffafbfff3ffbf2bfbfbfffe7ffbfafefffffffffefebg22",
  "/efbfbffabfabfb7fefeefff7f7ffffffbff7f33ffbfbg15/7ff7ffbffffbfbfffffff7f3g15/7f77g16/b",
  "fbf7f7ff77fb3f7g21/3b77fbbbfff3fb7fffffffff3f77g31/7fff7f7g15/7f7fff7f7fff7g13/7ffffff",
  "fff7fffff7fffffff7g25/a2fff7fa3fbg13/eaeffff7g12/3fbfbf2faff23fa3ebfffffffff7f6ffffffb",
  "ffbf33fabebfff7bbfff7a3eff7fffffbebffffffffbfffffafeg11/ebg18/bfbfffbfbffbbfffebffffef",
  "ffefffffffffbfffffffafefffbffbffffffbfbbfbffffffefbfbfffbffbffffeg12/befffeg17/afeffff",
  "bffbfeg22/bbfffffffffbbbbffffafefbbff2ffbe63fbfe7g24/efeffeg12/2f2fff2f2ffeff23ef6fe7e",
  "eff67f6ffffffbffff7afafeg10/7efff63f7fffff7fffffefff7g19/6fffffeg27/7fffff7fefff7feg17",
  "/efffffffff7g14/effffffff7f7afbg11/7fefefffe7g12/6f6fefffbfffff3bff6fffefffefffffffff3",
  "ff3b32f3fabff67f7ffffffffe7g242/3fffb33ffff3ffffff3g16/b7ff7g14/3fffbg13/7ff7fffff7f7f",
  "fffff7ff7ff3fffbffffff3fff7g128/affbbbefffa3fffff7bfefeg11/ebefefeg15/7fffaf6fffef67e7",
  "ffffffff6ff7ffffffbff3b7ff7bbbffe3bfffffabaf6ffffffbaag11/bafffeg31/afffafaffffaefffef",
  "effffefffffeg12/afffaafffbbag11/b6ffbffeg11/6f6g11/efffffeg29/7fff6ffffffff7ffffffff7f",
  "f3g22/73ff2ffffbffffabff7ffbg14/6febffefeg13/6f6fefffeffb6f6fefffefefff7g23/6fbbg18/ef",
  "ffe6fffff6af2feg11/ea6fffeg19/6f7ff6bffbefffefeeg12/3ffbb3ffffffff2bb3g12/3ffbg14/3g17",
  "/7f77f7g18/3f7ff33f73f3fffffffff7f7ffffff7ff7f77f7bfbfffbf3ffffffbff3f3"]

/-- Packed bitset 79 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask79 : Nat := sunMask% [
  "g125/bffffffffbffaffbfeg11/eeg63/baffffbg29/7f7g17/7g36/7ff7g14/7ff7g13/efff7fffff7fff",
  "fffbbg14/efeg12/ag32/afebffeffeg20/bffbg14/ag93/bffbg11/bffffffffbfffff7ffffefffffffff",
  "7ffffffeg11/eg42/efff7g11/7f77g26/bffffffbg47/bg40/bbg16/bg132/abfffffa3g15/eag18/3fff",
  "bf3fefffffefeg10/7ffffffffbffbf73ffbfbfff7fbfff7eg11/eg15/eg13/ebg18/bfffffbfffffffffe",
  "bffffffffefffffffffbfffffffefeg13/bffbg10/bfbg11/eg35/eg11/eg33/bbfbg12/bffbffbfbg45/3",
  "fbfff3fafffffa3ff7fe7feffe7ffffffffbffff7bfag12/7ffffe3g13/efff7g19/eg39/7fefff7g29/7g",
  "23/7g18/eg23/eg34/7g11/7g11/7g242/3fffbbg12/3g16/bg18/3fffbg16/7fffff7ffffffff7ff7ff3g",
  "10/3fff7g132/bbffffaffffff7ffefeg11/ebg26/efffffefe7ffffffffeg14/7ffffbbffefffffffeg10",
  "/baag16/eg35/ag11/effffffeg22/abfffbfag12/7ffbg14/7g62/7ffffffff7ff3g26/bfffffffffbg11",
  "9/eeffffffbfefeg11/eeg24/7g13/effeg42/3ffbg14/3g41/7fffff7ff3f3fffffffff7ffffffff7ff7f",
  "f7ffbfffffbffffffffbff7ff"]

/-- Packed bitset 80 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask80 : Nat := sunMask% [
  "g125/7ffbg11/7feg52/7eg28/bfffff7f7g23/7g48/7fffff6ff7g14/7ff7g17/7f7fff7f7fffffbag11/",
  "efefeg47/efefefeg19/bfbg17/affbg10/efffffffefffeg35/eg11/eg27/bfffffbg11/bffffffbffffb",
  "fbfffeg43/eg15/efeg43/7g65/7g37/7g14/77g53/7f7fffffffff7g29/7g33/bfffffff3fbg33/3fbfff",
  "ffffff7fe7g11/7g16/affffff7fffff7g13/bffffffffbg83/bg27/efbfbg11/eg47/eg33/bbfbffffbff",
  "fbfffaffbff3ffff7g42/3f2g11/67ff6fe7g19/7ag19/67f7fffff7g63/7fffff7fffff7g29/7g14/eg10",
  "/7eg37/6feg13/efffefffeg15/ef7fefff77g10/eg243/3fffbg13/3g35/3g17/7ff7fffff7g29/7g132/",
  "bfffffag11/eg47/eg53/abg16/eg31/bfffeg11/eg25/afffeffffbg13/b6ffbg64/7fff6ffffffff7fff",
  "fffff7ff7g22/77ffaffffbffffabfffffbg38/efefffffffffefefffefeg30/bg18/efffefffffffefafe",
  "g47/efffefeg18/7g24/3ffbg14/3g47/7f77f7g18/7ff7f77ffffffffbfbfffffffff7f3"]

/-- Packed bitset 81 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask81 : Nat := sunMask% [
  "g128/bg13/eg11/eeg29/bg34/affffbbg28/7f7g17/7g18/eg10/effffff6ff7g14/7ff7g17/7f7fff7ff",
  "ffffbfeffffbffffffefefeg12/eg24/bfffffefaffbefeg21/bfbfbbg12/efag21/eg41/bfffffeg23/bg",
  "14/bffffffffbfffff7ffbg11/7g19/bg29/afffbfbfffffefff7g13/b7ffffbg15/7ff7ffbg56/7ffff77",
  "ffbg23/bf77g10/7fffffffffbg132/a3fff7ff3fbg13/eg19/3fbfffafeff63fag12/7f7ffffffbffbf7b",
  "ffffbfff7bbfff7e7eff7fffffffbg29/bg18/bg10/bbffffbg18/bg35/efbfbfffbfffffffeg12/bg34/e",
  "g22/bbfffffffffbbbbffffefefffffbffbff3fbg45/3fbfff3fbfffffb3ff7ff7fffff7f7ffffffbffff7",
  "g15/7fffff3g37/6g33/7fffff7fefff7g29/7g23/7g18/eg23/eg34/7g11/7g254/3fffbf3g11/3g35/3g",
  "20/7fffff7ffffffff7ff7g17/7g132/bfffffaffffff7ffefeg11/ebg32/efe7ffffffffeg13/b7g10/bg",
  "17/abg12/afffeg31/afffeffffffbefffefeg10/eg16/abfffbbg13/6ffbg14/eg53/effffffff7ffffff",
  "ff7ff3g26/bfffffffffbg95/bg19/efffeffffff6efefeg11/eag24/7ffff7ffffffffeffeg42/3ffbg14",
  "/3g41/7ffff33ff3f3fffffffff7f7ffffff7ff7f77ffffbfffbffffffffbff3ff"]

/-- Packed bitset 82 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask82 : Nat := sunMask% [
  "g125/bffffeffffffeffbfeg18/eg63/bfbg27/7f7g23/eg12/eg17/6ff7g14/7ff7g17/7f6g11/bffbfbf",
  "ffffffefffeg43/efffefefeffeffeg35/afffbfffffbfbfffffffffefffeg43/efffeg33/bg11/bfffbff",
  "bfbbfffbfffffffbfffeg35/eg18/eg42/7g17/7g231/bfffffff3fbg33/3fbg11/e7g11/7g23/7fffff7b",
  "g11/ebg14/eg49/efffffffffeg47/bfbg11/eg35/eg11/eg33/bbfbffffbfffffffaffbffbfbg45/2fbg1",
  "1/e7ff6fe7feffeg14/7g20/e3g17/7g59/7fefff7g29/7g23/7f7afbg19/eg13/6fffeg13/6g20/7g11/7",
  "f7g252/3fffbbg12/3g35/3g20/7fffff7ffffffff7ff7g13/3fff7g138/ag11/eg17/eg29/eg41/ag11/a",
  "bg16/eg43/efffeffffffeg27/bfbg12/6ffbg68/6ffffffff7ffffffff7ff7g23/3ffafffffffffbg43/7",
  "g11/eg63/eeffffffefefeg17/eg33/effeg17/7ffffffffeff7g12/3ffbg14/3g47/7ff7f7g18/7ff7g11",
  "/bf7fffffffff7ff"]

/-- Packed bitset 83 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask83 : Nat := sunMask% [
  "efeg12/7ffeg19/efefffffffffeg24/76ffff7g30/eg11/aaffffefffeffeffbbeg16/bfag11/eg20/eg1",
  "9/bbg16/eg11/eg43/eff7g18/efeff7ffeg14/7g17/7efffffffefbffaffbfffefffffeg47/eg11/eff7g",
  "29/7fbffbfffbfbffabfbffeeffffeeg37/bfefffffffefffefffffffeg23/eg13/bfffffffffbfbfbffff",
  "fffbfbfeg27/efffffffefffffffffefffffefeeg17/bg149/effffeeeffffeg22/eeg16/eg19/eg23/eff",
  "fffffff7g17/bfffffffbfbf7g18/effffffefffffffbf3fffffffffefffffff7ffff7g22/e7f7fff73fff",
  "ffffafbf6fffffefeff7f7ffffeg15/bfeg25/efffe7ffffffefeg12/7g13/7ffff7g15/bfbg47/ag13/ef",
  "ffeg25/eg13/bbffffaffaffbffbffffffffbg17/abfaffffffffe7ffffabg10/eff7ffe7feffeg14/3fff",
  "ffffff7fffffffbffe3ffefeffeffffffffe7g22/eg11/e7f6g18/efe7fefff7g13/7g15/7g20/eff7f7ag",
  "17/bffbabffffffeffff7fffbffffffffefffffffff6feg14/7bbg269/bg45/7f7g21/7fffff7g11/77g16",
  "/7g138/bg29/bg71/bg11/abffffffeffffffffbeg16/bbbg24/efffefffffefeg41/afff3fbg11/bfff7g",
  "17/bg25/efffffefff7feff7g11/7g23/3ffeg11/eg25/eg17/ef7fffffffffefffefef7g25/efeg17/ef6",
  "effffeeffffffefbbeg15/abafffffffefeff6g40/33ffffffefeff7g30/bfff7g13/bfbbg11/7f7ffbbg1",
  "3/7g21/7g17/7fbfff7ff"]

/-- Packed bitset 84 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask84 : Nat := sunMask% [
  "ffeg12/7ffeg19/eg11/eg30/7g43/effffffffeffeg35/eg114/eff7g59/7g140/efffffeg83/eg512/7f",
  "7g48/effff7g170/effeg44/e7g16/eff7g23/7fffffffff7g10/e7ffffeffeffffffffe7g22/eg11/effe",
  "g27/7g13/7g15/7g20/effff7eg29/eg392/7g29/7g314/eg119/eg14/7g35/7g14/eg25/eg29/eg33/efe",
  "g17/effeg32/eg14/6g50/eff7g63/7f7g17/7g39/7fffff7ff"]

/-- Packed bitset 85 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask85 : Nat := sunMask% [
  "g142/eg101/eg46/7g23/7g17/7g26/effffbffbfffefffffeg47/eg11/eg34/bffbfffbfbfffbfbffffff",
  "fffeg37/bfeg11/efffffffeg23/eg13/bg25/eg35/efffffffffefffffefeg175/eg27/eg37/eg23/eg65",
  "/efffffffbfbfffffffffeg51/efff6fffffffeff7f7ffffeg43/efffe7ffffffefeg12/7g13/7g20/bg63",
  "/efffeg45/afffffbffbg26/eg11/e7fffffbg10/eff7ffe7ffffeg14/7g17/bffe3ffefeg12/7g22/eg11",
  "/e7f7g20/effffff7g13/7g15/7g23/7f7eg21/efffffffeffffffffbg18/6feg286/bg69/7fffff7g11/7",
  "7g16/7g240/bg11/abg16/eg43/efffefffffefeg41/efff3g61/efffffefff7feff7g11/7g23/3ffeg11/",
  "eg25/eg17/ef7fffffffffefffefef7g25/efeg17/eg35/eg11/eff7g50/eff7g68/bbg35/7g17/7fffff7",
  "ff"]

/-- Packed bitset 86 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask86 : Nat := sunMask% [
  "g125/bg15/bg149/7g23/7g35/7ffffffffefbffbffffffefffffeg47/eg46/bffbfffbfbfffbfffffefff",
  "ffeg47/eg35/eg13/bg255/eg89/eg35/bg29/efffffffbg11/eg51/eg11/eff7f7g48/eg125/eg43/bbff",
  "ffaffffffffbg26/eg11/e7ffffbg11/eff7ffe7g19/7g20/e3ffffeg12/7g22/eg11/eg30/7g29/7g20/e",
  "ff7f7ag29/effff7g311/bg69/7fffff7g29/7g253/bg15/bg44/eg53/eg65/efffffeffffffff7g35/3ff",
  "eg11/eg25/eg29/efffefeg27/efeg17/eg15/effbg16/efffffffffefeff7g41/7ffffffefeff7g30/bg3",
  "2/7f7g17/7g39/7fffff7ff"]

/-- Packed bitset 87 in the quad geo5r10pos x certificate. -/
noncomputable def certificateQuadGeo5R10PosXMask87 : Nat := sunMask% [
  "ffeg12/7ffeg19/eg11/eg30/7g206/eff7g26/eg53/efffffeg47/eg11/eg32/7g26/eg83/eg269/eg65/",
  "eg23/eg65/eg19/eg35/eg27/eff7f7g48/effff7ffffffeg163/eg35/eg11/e7g16/eg36/7g10/e7ffffe",
  "g11/e7g22/eg11/eg30/7g13/7g15/7g20/effff7eg29/eg17/eg11/eg362/7g29/7g314/eg11/eg107/eg",
  "11/eff7g35/7g14/eg25/eg29/eg33/efeg53/eg11/eff7g50/eg126/7fffff7ff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R10PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R10PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R10PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R10PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R10PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R10PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R10PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R10PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R10PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R10PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R10PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R10PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R10PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R10PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R10PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R10PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R10PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R10PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R10PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R10PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R10PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R10PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R10PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R10PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R10PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R10PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R10PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R10PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R10PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R10PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R10PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R10PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R10PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R10PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R10PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R10PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R10PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R10PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R10PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R10PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R10PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R10PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R10PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R10PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R10PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R10PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R10PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R10PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R10PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R10PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo5R10PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo5R10PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo5R10PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo5R10PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo5R10PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo5R10PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo5R10PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo5R10PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo5R10PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo5R10PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo5R10PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo5R10PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo5R10PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo5R10PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo5R10PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo5R10PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo5R10PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo5R10PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo5R10PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo5R10PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo5R10PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo5R10PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo5R10PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo5R10PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo5R10PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo5R10PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo5R10PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo5R10PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo5R10PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo5R10PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo5R10PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo5R10PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo5R10PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo5R10PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo5R10PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo5R10PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo5R10PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo5R10PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [68829, 24027, 18393, 35863, 26150, 63912, 203639, 64206, 24357, 159835, 18572, 26217, 85505,
    92409, 71518, 78731, 43075, 41274, 7499, 118272, 212312, 74036, 180240, 18790, 18628, 214246,
    83683, 27245, 43888, 180277, 126834, 7485, 78770, 24087, 43709, 317, 46488, 351, 33864,
    108076, 204530, 53990, 41588, 100923, 92657, 54800, 1406, 54380, 200119, 64350, 100611,
    151624, 8038, 69095, 64332, 7740, 172741, 200253, 134365, 113544, 8255, 151664, 206452,
    244705, 54866, 19202, 31400, 181092, 1054, 69217, 78845, 225942, 28081, 45779, 132934, 45498,
    171438, 47726, 47819, 126703, 73747, 253804, 92533, 166314, 69611, 109886, 222368, 139784,
    54862, 34014, 112838, 100832, 26385, 8539, 140414, 54613, 71925, 810, 8624, 181273, 206416,
    176519, 100669, 21188, 64906, 73635, 36281, 230979, 35584, 68939, 204414, 25062, 106541,
    33656, 19107, 92467, 183685, 41388, 24531, 8868, 27353, 83946, 113495, 36240, 54687, 274465,
    33992, 151733, 88862, 127192, 54658, 27540, 947, 1255, 77434, 88572, 47988, 19300, 180459,
    192649, 86047, 122219, 57698, 120819, 211593, 211601, 152174, 25114, 242310, 94869, 56534,
    199398, 133955, 190187, 142198, 48522, 120583, 55590, 119940, 25182, 161537, 114045, 44065,
    1841, 189950, 9605, 101240, 127232, 195597, 1471, 65449, 211830, 55104, 66266, 98881, 156367,
    73776, 56555, 101083, 85865, 36626, 145032, 55517, 206851, 127470, 126713, 3118, 145053,
    261038, 47091, 151910, 34156, 101020, 72378, 195609, 9326, 200727, 12049, 145641, 206281,
    11550, 25469, 203783, 195782, 85051, 21115, 86143, 94505, 67173, 140117, 96165, 73664, 134525,
    135692, 45829, 71018, 55459, 55170, 181679, 127505, 189416, 198225, 128770, 184084, 164247,
    35533, 84015, 37036, 55743, 155461, 94825, 220180, 74477, 145146, 79855, 152255, 50634, 89866,
    102715, 88597, 10976, 121558, 102739, 56334, 214479, 274518, 120887, 233731, 57890, 80383,
    169828, 114603, 37226, 235112, 180593, 72522, 174990, 109735, 41697, 25347, 2664, 75223,
    49671, 122182, 110872, 160698, 3618, 229847, 96553, 90112, 57097, 132700, 200877, 93120,
    28779, 77393, 156864, 102901, 12605, 85039, 80687, 72778, 233366, 93857, 50893, 220461,
    201021, 89769, 126108, 31816, 219511, 260802, 171518, 113751, 55689, 113771, 65703, 107749,
    32898, 55821, 176593, 244085, 57773, 239852, 76356, 89834, 12096, 112970, 198881, 101689,
    96285, 195720, 56886, 57841, 65829, 57857, 200769, 100142, 65918, 89316, 56944, 145361, 96438,
    72483, 102237, 216578, 136475, 231044, 58003, 3464, 149512, 215169, 127795, 140312, 110078,
    72632, 187621, 58248, 219067, 57261, 145757, 203868, 207026, 141990, 162118, 36815, 58444,
    215692, 101884, 214491, 46983, 42692, 223567, 57555, 140920, 31593, 95419, 222912, 165386,
    101646, 49475, 2543, 238218, 102145, 261070, 28676, 118457, 102217, 222477, 106885, 4158,
    3578, 218412, 102392, 37377, 2897, 70081, 21089, 58484, 223619, 184667, 284044, 267354, 31987,
    122809, 225678, 223632, 273153, 191006, 97163, 233933, 277693, 85316, 277247, 261144, 207212,
    173204, 233974, 284063, 166652, 195025, 195959, 274682, 115309, 4547, 260286, 269449, 268941,
    31011, 212048, 182370, 244397, 205489, 91024, 97560, 259147, 119481, 97572, 201486, 265510,
    185004, 59610, 219559, 270001, 222594, 97656, 226138, 170669, 178047, 230024, 206138, 218572,
    134398, 278986, 169145, 154974, 59904, 195105, 157805, 5066, 278141, 87860, 201832, 284064,
    173311, 84312, 84942, 213026, 115613, 170727]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [164684, 142047, 78047, 67596, 183098, 149924, 266426, 60131, 34827, 189461, 227360, 103061,
    261438, 256580, 166994, 249862, 243459, 207803, 75669, 178267, 22733, 14639, 103152, 88430,
    115777, 146697, 277727, 130239, 60400, 60444, 246704, 279440, 115886, 60542, 217305, 217324,
    199682, 202029, 103296, 272839, 278392, 103364, 195131, 121213, 259926, 175203, 282145, 30112,
    5626, 15014, 149969, 231098, 245880, 146964, 116163, 227514, 34868, 237482, 290452, 61022,
    160798, 215853, 116224, 268631, 284990, 185764, 67726, 263035, 85346, 247542, 283473, 231964,
    126209, 130689, 197874, 275178, 267045, 61242, 227610, 61255, 280344, 39408, 226704, 266364,
    279627, 61352, 213291, 116500, 153422, 233419, 246168, 138140, 208407, 153481, 254743, 202304,
    246924, 32251, 244524, 51911, 165722, 194721, 247965, 281589, 61548, 241615, 70328, 258281,
    279659, 234407, 284112, 147613, 269376, 288119, 196715, 283854, 191904, 61743, 284154, 6320,
    32297, 206165, 178960, 186315, 270083, 165187, 243727, 165052, 249637, 104418, 196806, 280327,
    284170, 275794, 23190, 226354, 259978, 239316, 202642, 31085, 40051, 208842, 237822, 289703,
    247574, 113102, 215934, 119651, 280557, 255237, 205587, 104847, 245272, 224925, 226667, 43364,
    126979, 104870, 144222, 238390, 209036, 167456, 32461, 138738, 31304, 153696, 35045, 285256,
    245350, 131283, 52735, 257941, 117339, 279212, 276334, 73401, 16956, 217880, 291346, 117484,
    62598, 205107, 91437, 291593, 198073, 95635, 159196, 125188, 62674, 277794, 274957, 256905,
    45271, 174612, 245933, 246417, 139111, 222850, 17418, 243022, 245494, 161217, 63165, 105372,
    203293, 17790, 68605, 141600, 154299, 242681, 23728, 17996, 118120, 84569, 285969, 262010,
    143905, 63623, 171387, 264502, 276107, 18153, 112772, 209749, 159684, 267192, 68718, 193979,
    88700, 144021, 35323, 141760, 276137, 277659, 18220, 284227, 159787, 118256, 53718, 223072]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [33844, 18330, 180194, 23935, 7314, 23947, 7284, 43513, 47251, 63812, 7396, 139872, 63868,
    182413, 53897, 68887, 204271, 18401, 100501, 71523, 35924, 53906, 188218, 96000, 142310,
    63982, 53869, 106063, 85130, 88034, 279, 120565, 176199, 119877, 84614, 36000, 30357, 63936,
    24037, 150243, 119895, 128527, 141833, 120490, 24628, 200236, 7774, 200328, 88102, 18699,
    121543, 194831, 139863, 108170, 85566, 33196, 176404, 33576, 205656, 425, 134503, 180352,
    128535, 47467, 142133, 69655, 108129, 151689, 696, 24684, 187503, 189637, 1295, 28057, 92612,
    192633, 48387, 964, 54107, 29824, 206440, 34256, 128857, 24129, 851, 106210, 29724, 181065,
    83790, 203804, 112018, 119958, 145093, 56684, 10207, 102674, 71135, 47078, 112151, 29752,
    76773, 1357, 76584, 106603, 128786, 10776, 254445, 10120, 246621, 120507, 9129, 49108, 136792,
    120601, 36947, 10184, 2438, 144437, 2463, 131930, 1942, 9278, 200425, 84765, 227034, 173162,
    249854, 212636, 11435, 126504, 80551, 75390, 28860, 21010, 22047, 67009, 33346, 4253, 86146,
    127942, 28918, 57606, 8597, 48140, 8430, 77034, 190266, 43993, 221995, 194851, 109164, 21299,
    142785, 106634, 242070, 169754, 195681, 113376, 214448, 20053, 76344, 56749, 212339, 206519,
    161367, 37096, 174939, 77522, 198330, 11005, 102764, 114302, 163919, 95040, 194284, 25309,
    79978, 56344, 132664, 155643, 270694, 89418, 10317, 102317, 89507, 50835, 41737, 57070,
    128546, 69919, 129052, 131712, 77665, 4218, 72679, 28248, 25589, 66990, 12684, 135573, 223539,
    204472, 26538, 214925, 56523, 21176, 65379, 66171, 191466, 284711, 78062, 247689, 218687,
    120177, 236164, 111762, 245046, 22930, 273813, 130648, 190029, 275695, 153436, 143397, 224626,
    78220, 175729, 88647, 147292, 6196, 15618, 164029, 134839, 284256, 132454, 126791, 292066,
    232577, 164111, 160805, 281444, 287052, 61925, 224840, 290280, 190369, 62126, 138605, 189062,
    155252, 229098, 228798, 42083, 289892, 159011, 284178, 138896, 274548, 7246, 251782, 202994,
    244666, 280128, 239528, 262387, 174541, 186864, 276252, 228503, 95847, 209648, 209674, 18067,
    180079, 245775, 248912]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [74666, 181055, 76474, 76, 68906, 35918, 29625, 47447, 64104, 74099, 100446, 18931, 176471,
    45676, 24115, 94848, 27463, 30792, 29971, 33926, 176229, 18884, 18910, 87312, 142155, 111931,
    200091, 36346, 66360, 24792, 168535, 101651, 21830, 72753, 83738, 1373, 8443, 131643, 100909,
    252656, 134972, 19908, 2197, 190709, 76869, 112173, 49148, 75049, 37057, 56756, 113392,
    205239, 89904, 80107, 212676, 228592, 65936, 225377, 72289, 72813, 266868, 291288, 271617,
    250598, 143519, 279163, 6862, 62104, 62496, 88686, 143944]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [43, 27165, 35918, 33182, 29625, 144273, 68906, 53946, 27459, 24225, 85529, 24115, 29971, 33926,
    45676, 176229, 18884, 66360, 76474, 203655, 24159, 46836, 111931, 200091, 78998, 159930,
    48552, 20942, 85647, 1373, 31172, 252656, 112173, 55991, 55711, 37057, 101651, 65280, 79512,
    88174, 149588, 205239, 89904, 206292, 21830, 57124, 183408, 111473, 225377, 136753, 25898,
    224610, 281850, 147977, 167559, 62496]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [74666, 181055, 76474, 68776, 68906, 35918, 29625, 64104, 176471, 29971, 94848, 24183, 35551,
    33926, 176229, 200066, 100706, 66360, 24159, 31172, 142155, 46836, 111931, 71775, 159930,
    168535, 223441, 89904, 57124, 72753, 85647, 83738, 8443, 89019, 134972, 2197, 211237, 49148,
    75049, 182469, 56723, 248017, 56756, 107901, 149588, 84035, 205239, 93946, 212676, 203881,
    225377, 72813, 136753, 194531, 25898, 271617, 70350, 143519, 138330, 279163, 62104, 179283,
    148273]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [76154, 35378, 105840, 27165, 183190, 76, 45676, 18910, 29971, 87312, 200091, 24003, 71137,
    33926, 53946, 1373, 106157, 131804, 19908, 55642, 85529, 18884, 76481, 24225, 70975, 164814,
    100909, 169470, 190709, 48552, 56723, 33249, 101651, 79512, 113392, 228592, 45890, 183408,
    190330, 212259, 238662, 49728, 78553, 51034, 88686, 143944]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [43, 193362, 26129, 35378, 47269, 52, 63812, 18346, 33182, 18834, 7396, 204271, 47304, 63868,
    29697, 83726, 300, 120565, 204523, 64161, 88322, 85647, 42409, 53906, 71523, 64303, 33196,
    176207, 64063, 171, 63982, 47493, 7457, 24159, 18699, 100572, 242240, 109105, 252656, 47632,
    78369, 142154, 100818, 113161, 24351, 1079, 199830, 24225, 194831, 47850, 29752, 36410,
    183857, 106036, 211891, 77089, 21202, 92612, 88370, 78998, 42837, 69618, 24628, 112151,
    131427, 1357, 19392, 76584, 182505, 44139, 987, 47904, 36127, 189142, 70975, 48368, 200667,
    79373, 176740, 55280, 120505, 9117, 10163, 55711, 9656, 177012, 200606, 65280, 249854, 114078,
    84848, 136573, 20942, 113197, 83955, 134541, 41412, 45939, 87561, 159930, 31244, 19939, 1754,
    187554, 79775, 230995, 166130, 145093, 36695, 1942, 26777, 75049, 56211, 102674, 9854, 21531,
    77522, 150484, 12037, 238548, 194284, 114323, 132664, 173162, 44429, 31895, 49561, 182542,
    220308, 4064, 258498, 93018, 122151, 90035, 114432, 12416, 24812, 111002, 134604, 26538,
    86146, 110213, 28918, 69196, 8597, 54394, 34410, 46836, 135637, 171956, 114171, 9886, 55383,
    85996, 2128, 36512, 36647, 20419, 128786, 109164, 49871, 79411, 187577, 19988, 101549, 76195,
    87455, 20667, 48802, 246451, 92823, 84778, 56294, 112069, 197618, 169794, 101673, 65854,
    166102, 127784, 89418, 37779, 25336, 212637, 114618, 168620, 112285, 140297, 145707, 35671,
    3585, 66815, 57070, 58166, 3662, 133184, 90162, 131712, 93106, 246364, 90211, 183408, 74155,
    136673, 2941, 13132, 201003, 132046, 111473, 226739, 80265, 25699, 67210, 207126, 132835,
    22361, 274443, 226691, 166572, 90604, 182624, 241038, 146018, 242489, 241106, 262411, 290134,
    31275, 256474, 44891, 204785, 269405, 238843, 207482, 214955, 77969, 205508, 238990, 194496,
    239015, 284711, 285238, 103175, 51130, 231717, 81648, 271847, 5412, 67707, 34833, 172371,
    199132, 283138, 196533, 208348, 238296, 121771, 251027, 217500, 239948, 234313, 61607, 227797,
    124498, 30135, 130909, 124602, 230361, 52401, 249595, 6453, 138201, 192027, 43341, 180929,
    275774, 284796, 290280, 138778, 174373, 167559, 125049, 192105, 186738, 273026, 274548,
    273054, 7254, 244666, 62720, 239528, 32558, 74355, 98171, 141594, 240201, 18136, 267766,
    263329, 95900, 83619, 166076, 253763]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [33844, 180194, 27165, 47251, 7284, 29625, 43513, 85529, 183190, 139872, 18884, 23935, 203655,
    389, 100602, 188218, 100501, 180229, 189637, 70799, 205656, 120490, 54354, 45683, 71579,
    83790, 194010, 128523, 586, 121543, 200328, 53869, 18481, 1295, 181065, 78889, 108129, 180352,
    8380, 7609, 106210, 1373, 28057, 176404, 221995, 64813, 142512, 111291, 109228, 227034, 4253,
    47467, 71135, 1124, 106516, 193984, 8430, 29724, 108246, 71137, 31172, 131800, 48387, 111931,
    206432, 19908, 48552, 34256, 55678, 9563, 144437, 27967, 172066, 142611, 162021, 69457,
    114302, 79978, 206292, 155643, 3286, 145670, 12141, 3332, 140328, 136753, 130253, 264303,
    39562, 147292, 104203, 208595, 82463, 104385, 232602, 281850, 214708, 236455, 284178, 215443,
    18177]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [27165, 23977, 206310, 29625, 41292, 149141, 46507, 18480, 18825, 70650, 203655, 29731, 42376,
    7609, 43751, 112810, 134774, 1141, 64032, 180229, 100602, 257093, 151655, 106, 7568, 8063,
    8382, 204397, 42392, 24059, 30300, 71652, 70898, 70799, 106211, 150740, 31358, 144273, 71764,
    47747, 53869, 210833, 29724, 100994, 586, 135166, 9589, 71131, 19678, 64752, 48139, 8206,
    31168, 131800, 181494, 54717, 128703, 187528, 79054, 101126, 24763, 142587, 184104, 96270,
    56398, 216101, 102565, 41448, 44313, 206398, 84971, 48364, 76260, 194010, 111931, 89039,
    184033, 20380, 3053, 156679, 19914, 172098, 48552, 135473, 142516, 144969, 56656, 10248,
    220281, 166192, 156714, 69457, 163919, 206292, 254640, 93930, 4005, 44558, 12312, 56981,
    44618, 160719, 133265, 99847, 101850, 22207, 32004, 184740, 191016, 271823, 181877, 204887,
    156499, 178511, 193772, 256678, 39562, 153431, 112528, 104184, 104203, 130954, 232602, 270674,
    186444, 153780, 253922, 215443, 68361, 95584, 174543, 163181, 18177]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [23977, 47251, 181055, 43513, 7284, 68776, 29625, 189637, 176235, 23935, 46507, 41292, 188218,
    18481, 70650, 18825, 134774, 554, 43751, 24074, 45683, 100602, 98, 31358, 574, 8382, 64036,
    112810, 541, 46809, 70799, 54354, 26731, 150740, 33574, 83790, 8063, 205656, 121543, 42392,
    53869, 142133, 29724, 71579, 100994, 172841, 29824, 176552, 135166, 9589, 45994, 71135,
    193984, 64752, 8430, 69205, 31172, 135463, 2215, 24763, 9685, 166192, 84035, 109228, 56398,
    76561, 78529, 992, 106210, 108246, 48364, 214259, 111931, 31440, 181515, 47747, 187528, 85960,
    10662, 128990, 34256, 55678, 30612, 111291, 27967, 169563, 29886, 114050, 10852, 79839, 69457,
    198330, 163919, 204574, 3286, 133989, 93930, 4005, 31908, 120045, 211626, 118603, 30481,
    57124, 160719, 133265, 136114, 99847, 140328, 102423, 50526, 234009, 157503, 13948, 51074,
    264303, 273813, 39562, 153431, 224624, 281444, 232602, 281850, 270674, 186444, 214708, 236455,
    153722, 202994, 174541, 98136, 95723, 18177]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [27165, 47251, 105822, 43513, 139718, 105840, 85529, 78340, 203655, 183190, 18884, 100501,
    70650, 18481, 106, 193387, 7609, 7923, 100602, 19320, 45676, 180229, 120490, 76481, 204397,
    7568, 8063, 7986, 30300, 83790, 541, 586, 121543, 200328, 150235, 53869, 47459, 106211, 1295,
    142516, 44313, 1130, 48139, 106343, 131804, 113673, 54717, 8613, 176552, 128703, 36268,
    187528, 180379, 142587, 172066, 34530, 56344, 4253, 71643, 7662, 64752, 877, 176404, 71137,
    106366, 134467, 31629, 31485, 89039, 44363, 183983, 151879, 3053, 211246, 28364, 2249, 113805,
    48552, 254445, 173139, 9563, 144969, 24763, 56656, 176819, 144437, 131930, 101968, 83999,
    142611, 220281, 10852, 162017, 79978, 206292, 3286, 145670, 129195, 56384, 71221, 3332, 56981,
    21830, 102446, 13152, 271823, 157503, 249807, 118664, 256678, 15178, 153431, 193037, 104184,
    278456, 178864, 274852, 208595, 82463, 138182, 271896, 214708, 236455, 215443, 68359, 97911,
    32514, 95723, 281270, 18177]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [33844, 180194, 23935, 23977, 7284, 68776, 47251, 43513, 33182, 18346, 181055, 76474, 7396,
    141817, 35918, 139872, 63868, 29625, 204271, 200066, 78749, 53897, 18401, 176229, 53906,
    188218, 71523, 176268, 53869, 29697, 88034, 120565, 119877, 24037, 18481, 64104, 47418, 85778,
    85647, 24159, 100627, 574, 109105, 176471, 24183, 279, 35939, 45683, 192633, 76282, 139863,
    83738, 24628, 205656, 194831, 189637, 18699, 64752, 29724, 71579, 92612, 31172, 64404, 121543,
    29971, 167948, 8567, 193984, 70799, 54354, 83790, 46809, 64813, 47850, 696, 106210, 181065,
    36479, 29752, 1357, 19392, 33576, 46836, 964, 76584, 108129, 182505, 206440, 55711, 142133,
    211899, 8430, 108246, 54026, 200236, 29824, 85155, 200667, 20407, 106603, 66360, 159930,
    127094, 55991, 187554, 66370, 44139, 9117, 111291, 1942, 102674, 71135, 34410, 1161, 48387,
    111931, 36647, 128786, 34256, 9563, 120505, 145093, 120601, 27967, 187577, 9278, 200606,
    118550, 77522, 65280, 88174, 109228, 93018, 80551, 72753, 67009, 28918, 136753, 8597, 30530,
    112147, 109164, 231228, 210582, 55678, 214448, 75049, 169561, 56705, 76195, 56211, 182469,
    20667, 48802, 84778, 65742, 69457, 198330, 11005, 114302, 163919, 95040, 84035, 155643,
    127248, 65854, 145670, 80365, 114078, 210659, 3953, 65305, 3332, 31908, 270694, 77568, 119380,
    37253, 3434, 10317, 175010, 135997, 93946, 100308, 50835, 41737, 37337, 69905, 57124, 11435,
    99847, 188842, 129057, 77665, 140328, 235288, 26915, 31955, 66990, 12674, 238662, 46160,
    111473, 50526, 225377, 226739, 46199, 108394, 66148, 66171, 238990, 284711, 185345, 121107,
    231717, 291835, 5414, 67707, 25829, 218687, 51558, 236164, 34835, 25898, 199132, 273813,
    78625, 271617, 141307, 153382, 259248, 224610, 27061, 67967, 70350, 132454, 241706, 124498,
    242938, 208595, 202605, 249595, 292066, 6481, 16127, 104385, 281444, 198641, 138330, 232602,
    281850, 270674, 214708, 73349, 155252, 155265, 229098, 126635, 153722, 284178, 179283, 138896,
    202888, 120787, 275400, 202994, 93530, 239528, 262387, 274364, 209648, 18177]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [18330, 47231, 7314, 63812, 42355, 74666, 63982, 24376, 100501, 96000, 36000, 8380, 78308,
    18825, 206018, 35551, 71854, 252514, 1295, 48304, 134972, 33196, 150243, 43967, 85922, 142155,
    96156, 30793, 203804, 134503, 175525, 254445, 20472, 119958, 9129, 108570, 2438, 101975,
    89904, 4253, 85566, 69618, 48140, 94848, 89019, 100818, 78889, 205279, 56656, 19953, 255665,
    10184, 49148, 174939, 212676, 86558, 12790, 243448, 247689, 238296, 175715, 224626, 147292,
    284256, 160805, 143519, 289892, 233577, 244666, 174541, 276252, 95847, 248912]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [52, 47269, 47304, 26129, 24074, 70650, 63982, 171, 78753, 112810, 18466, 27276, 18825, 554,
    252514, 75097, 64161, 43751, 64524, 134368, 24063, 94848, 150740, 74955, 33196, 88729, 74686,
    69587, 8442, 85922, 35551, 183857, 175525, 108570, 101975, 20942, 88736, 69618, 77089, 1079,
    26731, 79139, 131427, 48364, 96156, 113197, 89019, 30793, 31440, 100818, 74897, 131884, 2215,
    205279, 56624, 255665, 79839, 177289, 220308, 76561, 228593, 183408, 197685, 3895, 11766,
    11789, 189565, 126740, 272873, 60723, 191612, 238296, 39562, 51809, 224624, 275774, 61948,
    186444, 125049, 32558, 276252, 83564, 83619, 166076]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [18330, 47231, 26129, 52, 24074, 42355, 74666, 96000, 112810, 78308, 71631, 18825, 113707,
    76801, 168506, 252518, 78753, 53965, 8660, 64524, 35551, 189106, 74955, 171, 69587, 8442,
    85922, 96156, 30793, 78889, 183857, 134368, 175525, 226009, 119958, 108570, 119148, 101975,
    89904, 77771, 64130, 48140, 43967, 79139, 223113, 48364, 142155, 69648, 74897, 2215, 211237,
    205279, 56624, 56656, 9129, 255665, 49148, 69486, 177289, 49727, 90278, 142234, 56505, 231594,
    189565, 243448, 126740, 247689, 120177, 39562, 51809, 224624, 147517, 232174, 289892, 215448,
    160304, 117572]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43, 7314, 27165, 26129, 63812, 182413, 171, 100501, 63982, 27276, 180352, 8380, 1295, 84614,
    33196, 221995, 252656, 134503, 119958, 136792, 89904, 20942, 4253, 389, 150243, 47078, 69618,
    21202, 176404, 74892, 131427, 100818, 78889, 48945, 254445, 2438, 87455, 9854, 174939, 57836,
    25309, 79978, 182542, 111002, 183408, 12790, 21176, 243448, 247689, 130253, 120177, 191612,
    238296, 39562, 224626, 147292, 174168, 178992, 290280, 251782, 244666, 32558, 83619, 248912,
    166076]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [43, 193362, 35378, 27165, 23947, 43513, 47251, 63812, 43566, 105840, 63868, 85529, 203655,
    29697, 204271, 183190, 53946, 35924, 18834, 300, 182413, 120567, 100501, 18884, 24003, 180229,
    71523, 85647, 42409, 106063, 64303, 63982, 64063, 176207, 33196, 160573, 45676, 120490, 76481,
    47467, 100602, 53869, 586, 183826, 200091, 100572, 541, 252656, 7923, 203804, 63936, 200236,
    190428, 128703, 189142, 194010, 54107, 7986, 8613, 135185, 200328, 69655, 64930, 54717, 79074,
    36296, 731, 88102, 150235, 24225, 83790, 121543, 203723, 79021, 31629, 77445, 1373, 71579,
    71137, 70975, 181065, 164814, 112151, 221995, 54316, 64813, 180352, 206432, 2266, 56684,
    136792, 36947, 69188, 71643, 47078, 142135, 1295, 176404, 29752, 106366, 142516, 120507,
    131930, 1942, 101651, 160040, 79512, 102764, 88174, 56344, 155643, 161654, 8430, 74892,
    106343, 88370, 48368, 100909, 182505, 85001, 175006, 142785, 48945, 113805, 48552, 133971,
    231003, 10207, 56164, 2463, 177012, 128755, 172066, 112244, 79978, 173162, 249854, 114769,
    12141, 113266, 145691, 169664, 169692, 168012, 72475, 182542, 3412, 90035, 21830, 28720,
    110123, 72679, 26538, 4253, 86146, 21163, 911, 851, 65397, 48083, 64459, 181109, 77032, 76773,
    43993, 131800, 964, 41637, 55063, 156662, 114171, 9886, 184189, 44363, 165235, 3016, 220365,
    77244, 19908, 28364, 48452, 21299, 108287, 176740, 214908, 206564, 242070, 101179, 21329,
    49871, 254445, 55991, 187554, 10122, 34256, 9563, 176819, 9129, 10163, 55711, 144437, 176856,
    79468, 151784, 56211, 20053, 20073, 33020, 140686, 10852, 48825, 87663, 20696, 162017, 99810,
    122494, 206292, 197632, 3286, 65854, 145670, 3328, 49561, 156376, 190295, 56981, 189295,
    144471, 102317, 41490, 243199, 3662, 72661, 3692, 45890, 235607, 246364, 183408, 113144,
    69952, 102446, 201003, 71117, 214925, 66170, 272651, 13209, 241038, 235678, 146036, 242222,
    252572, 256474, 44891, 13469, 157503, 173106, 261276, 218885, 207482, 4935, 205508, 51034,
    78062, 254415, 205716, 281897, 249807, 118664, 81656, 271847, 5412, 156004, 270347, 187820,
    196533, 15178, 73231, 193020, 175728, 267651, 147292, 6196, 221413, 164029, 71405, 273315,
    61607, 124498, 208595, 292308, 221499, 178945, 61793, 182070, 195350, 147737, 82463, 275774,
    6725, 284024, 175802, 190369, 247673, 138896, 167559, 125049, 255282, 242967, 259427, 215443,
    274548, 62496, 68359, 244666, 280128, 117571, 83203, 268830, 17395, 95723, 217980, 221811,
    281270]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [76154, 33844, 180194, 7284, 7314, 105822, 76, 100627, 139872, 18910, 23906, 111238, 18401,
    18699, 169470, 74412, 119877, 48240, 108170, 84614, 389, 24624, 192633, 48387, 76584, 10776,
    55642, 71042, 33249, 113392, 114302, 25309, 132664, 11205, 126504, 77665, 107046, 145551,
    127942, 78553, 22930, 78220, 62569, 88686, 42327]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [105822, 108083, 7609, 18346, 47269, 171, 106, 83727, 279, 204523, 30300, 142154, 47493, 8063,
    109105, 119877, 64161, 36037, 19320, 139872, 53906, 176305, 204397, 9591, 33182, 84614, 76584,
    42423, 182301, 193387, 41610, 1130, 21202, 24624, 92612, 54298, 79194, 113673, 169470, 194827,
    9660, 101968, 34530, 227034, 102772, 131712, 114474, 77665, 78553, 987, 47904, 992, 54394,
    7662, 48139, 180416, 46836, 106036, 183983, 151879, 31244, 128786, 11885, 216617, 173139,
    144969, 220281, 102674, 169794, 65280, 132664, 56384, 140297, 3585, 66815, 57070, 20942,
    44647, 136673, 111473, 67210, 274443, 290134, 246744, 236282, 233294, 193037, 162785, 249595,
    52433, 52491, 32514, 166076, 23825]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [33844, 180194, 7314, 35918, 7284, 18346, 33182, 64161, 389, 139872, 7396, 119877, 279, 18401,
    47493, 24628, 142154, 205648, 109105, 18699, 53906, 21202, 92612, 180416, 192633, 54298,
    48387, 76584, 128523, 194831, 119958, 166130, 3198, 127938, 76474, 74412, 46836, 47850, 29971,
    31244, 128786, 109164, 10776, 71042, 128857, 120601, 9656, 102674, 87455, 174939, 169794,
    65280, 114302, 132664, 227034, 159981, 166121, 20942, 131712, 77665, 111473, 65379, 165314,
    225469, 213528, 281850, 284178, 62569, 42327, 166076]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [76154, 203621, 105822, 7314, 23906, 180265, 30345, 18699, 83727, 64127, 142154, 47269, 139872,
    84616, 111238, 18910, 106, 169470, 36203, 83670, 88034, 119877, 193387, 30300, 111659, 194827,
    219448, 106042, 55084, 10627, 150257, 113392, 7609, 1130, 992, 7662, 48139, 192633, 19403,
    48387, 113673, 108170, 183983, 180547, 183407, 31244, 11885, 10776, 44186, 220283, 183020,
    65685, 169794, 227034, 11205, 89377, 49579, 114474, 109825, 37944, 233245, 145551, 127938,
    78553, 274443, 288018, 236282, 268331, 62569]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [41, 63812, 52, 70610, 107637, 27187, 180265, 35396, 128602, 26178, 53906, 180240, 84616, 106,
    171, 76474, 100572, 41257, 18480, 180285, 43709, 47347, 64055, 42376, 64032, 134774, 88729,
    7568, 18674, 351, 43888, 206310, 24003, 160573, 210833, 24523, 54106, 71799, 64910, 206398,
    8957, 25044, 8742, 100102, 48364, 8885, 1441, 43751, 27440, 36281, 27572, 134467, 54227,
    180510, 183803, 574, 259990, 92430, 64797, 73775, 100299, 131461, 233594, 71631, 26570,
    198436, 26413, 188700, 64850, 36410, 71764, 189349, 47894, 92533, 131447, 1087, 8206, 71578,
    36372, 175444, 8757, 112840, 180399, 19392, 7918, 19602, 78998, 79021, 120805, 64713, 71131,
    21188, 199830, 19092, 64578, 193985, 113673, 19848, 19202, 126689, 77068, 135229, 204397, 767,
    24624, 112151, 69611, 49823, 48522, 163785, 230850, 49107, 161565, 9674, 140197, 69800,
    165940, 268095, 134550, 180547, 45939, 2168, 144989, 140536, 9975, 28364, 109164, 200503,
    48463, 182452, 113350, 214908, 87608, 112188, 214412, 109172, 189950, 10841, 177018, 184090,
    173393, 192825, 164876, 140641, 151927, 10248, 28425, 197468, 88392, 182469, 266379, 9799,
    32908, 11951, 56255, 101623, 109713, 29898, 57894, 203845, 102170, 96402, 28661, 72482, 95145,
    21702, 193710, 49650, 132868, 99089, 136584, 2853, 22207, 49769, 87512, 65449, 154585, 19791,
    184172, 242306, 140487, 10662, 114009, 76228, 94756, 79679, 77246, 65001, 55917, 86047, 87561,
    189005, 135473, 195683, 101021, 114045, 108482, 56641, 1841, 182320, 74197, 184104, 112232,
    144333, 166192, 164317, 56830, 77522, 50615, 150484, 156714, 188827, 88548, 169794, 11044,
    11094, 197632, 80365, 233731, 212233, 161620, 49532, 89958, 96343, 133022, 50343, 44558,
    136475, 231044, 108658, 93967, 89492, 89546, 4158, 12416, 118472, 89577, 216101, 37379,
    187621, 93106, 229838, 180636, 28878, 214491, 11651, 151835, 13132, 41448, 80592, 78534,
    177361, 22271, 66191, 223120, 66236, 206551, 183983, 77256, 101126, 49060, 9181, 101511,
    223388, 29861, 109990, 92825, 190611, 50634, 120516, 84791, 92708, 11002, 12073, 106815,
    254585, 79512, 163919, 145353, 127262, 2484, 87716, 2517, 50726, 254648, 210659, 279792,
    166102, 12284, 89412, 12312, 93946, 100321, 157058, 150773, 12402, 66815, 72239, 277119,
    128556, 90137, 3682, 160719, 114450, 30523, 102423, 29917, 76411, 37922, 220432, 233374,
    41569, 111487, 246129, 13151, 132585, 65086, 65152, 44156, 11976, 79978, 30457, 28030, 80014,
    80400, 161718, 58132, 114100, 219837, 2901, 66851, 102441, 67071, 70159, 95352, 13082, 164643,
    20219, 94509, 142437, 248153, 182644, 86630, 220065, 4506, 290134, 31275, 242881, 229669,
    41933, 136948, 177708, 13623, 44901, 235832, 285752, 241195, 146199, 44967, 177729, 250362,
    166757, 184915, 259096, 97466, 99450, 288731, 181877, 170519, 255866, 100365, 151248, 268893,
    201478, 271954, 229991, 91224, 281721, 214521, 170703, 164684, 142047, 230875, 137737, 262945,
    149924, 161020, 226200, 289416, 292410, 238990, 107121, 155865, 126124, 182662, 254389,
    204887, 185310, 78062, 123723, 115777, 234173, 201965, 158007, 249807, 60424, 279441, 115886,
    255682, 172569, 115921, 265397, 156003, 263003, 29078, 175579, 81786, 231855, 5620, 243579,
    15014, 225709, 247391, 178511, 130488, 270728, 265524, 283356, 193772, 73121, 231857, 243626,
    264271, 278705, 124105, 5889, 147163, 284948, 132385, 191720, 51809, 214637, 208387, 174087,
    174096, 124313, 202304, 241544, 15530, 29181]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [281800, 25977, 153533, 247458, 186031, 222750, 286622, 15702, 15727, 186112, 259949, 15758,
    116678, 202432, 194749, 147517, 52195, 104184, 162704, 116759, 147618, 175755, 15938, 286635,
    269834, 167264, 32301, 82442, 281239, 61883, 234547, 254308, 178984, 249595, 130954, 141346,
    238363, 232268, 52433, 144654, 16269, 252499, 16300, 162897, 52514, 138363, 284777, 124715,
    6736, 174294, 217676, 232316, 228014, 16456, 292798, 30755, 32427, 70412, 128486, 138462,
    259798, 257325, 138776, 256845, 180994, 143765, 233174, 210469, 284822, 276320, 209128,
    273054, 249768, 258793, 282687, 117510, 291593, 264038, 82988, 174472, 186848, 174543, 84478,
    17252, 154154, 236633, 213947, 163142, 85117, 93566, 53244, 193344, 155323, 174618, 267158,
    262297, 234936, 98171, 53317, 246283, 17500, 223178, 143843, 105408, 245596, 125484, 112759,
    284848, 163345, 117946, 203403, 164169, 277774, 43500, 164604, 149007, 63623, 171397, 221930,
    187392, 183323, 214231, 223359, 53754]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [26129, 35863, 35378, 18346, 18393, 23977, 68785, 47269, 88322, 47304, 120565, 7457, 64070,
    63982, 204515, 7451, 100493, 149141, 24159, 30267, 18790, 70650, 47474, 27422, 7609, 30300,
    18823, 331, 71523, 71652, 194827, 183717, 447, 135166, 8897, 24059, 69188, 68937, 19300,
    100611, 125747, 810, 128703, 42392, 8597, 586, 100818, 47632, 163719, 54641, 155443, 76260,
    171438, 47652, 151655, 54898, 18834, 36127, 77434, 88370, 105993, 151468, 78977, 41388, 1141,
    64752, 142154, 187483, 176360, 71564, 778, 200366, 987, 42837, 851, 106516, 7664, 135324,
    70975, 54394, 20269, 47990, 83946, 106541, 127192, 252656, 188584, 74172, 120505, 55711,
    56164, 19678, 69205, 168484, 71137, 1406, 46838, 100994, 41412, 161959, 156679, 20419, 26615,
    1723, 211246, 1754, 20497, 197500, 209880, 190757, 114323, 108632, 84848, 220308, 42614,
    57070, 136673, 2941, 144541, 26538, 189565, 69618, 204414, 31400, 181058, 242267, 85239,
    184033, 129088, 109580, 128786, 190187, 19939, 156395, 200011, 140623, 79266, 24763, 166130,
    210644, 140625, 142591, 75049, 84001, 48802, 10938, 145641, 12898, 66633, 102771, 31895,
    256070, 30639, 177048, 28676, 21634, 12339, 140297, 136083, 20942, 182592, 2824, 33342, 79561,
    140867, 97071, 21115, 86143, 171543, 25643, 47904, 189142, 151735, 131427, 96165, 79570,
    25114, 42463, 66266, 161424, 1688, 122219, 127565, 49871, 181309, 36695, 74728, 48663, 164245,
    10227, 200612, 9854, 184300, 49322, 197618, 88597, 211086, 198333, 106838, 49505, 209919,
    50286, 93930, 56944, 102217, 110057, 20748, 187589, 50464, 243176, 176952, 210938, 4184,
    190859, 69919, 3662, 3703, 212499, 114660, 101869, 183408, 37442, 24890, 184577, 226773,
    164718, 44841, 115309, 269405, 4796, 180688, 182370, 289499, 228680, 197806, 84273, 129920,
    223039, 5089, 191420, 137744, 60131, 218601, 229008, 178251, 103152, 60347, 103226, 167052,
    5412, 29091, 178533, 180846, 130528, 5755, 172371, 256678, 214979, 158362, 51774, 6075,
    275707, 193037, 270445, 277067, 147306, 112528, 194735, 217500, 234313, 124446, 67951, 246960,
    217549, 165187, 164347, 6564, 126393, 162933, 16376, 284796, 213600, 270674, 186444, 16480,
    236448, 231125, 174373, 192105, 202935, 68361, 248607, 205107, 240113, 261729, 289095, 32558,
    281252, 17418, 98181, 278605, 246435, 105390, 70559, 159680, 41101, 166076, 107631, 118256,
    253763, 149129]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [53775, 68829, 181055, 204271, 176207, 71518, 84625, 24102, 85647, 26217, 64206, 7413, 41292,
    29697, 192580, 83726, 300, 63912, 33574, 63868, 33196, 48368, 222368, 27261, 18628, 47493,
    18699, 257093, 8442, 132805, 33182, 83683, 78770, 24087, 84971, 69217, 47726, 46809, 64649,
    206452, 156600, 136376, 70898, 19320, 206424, 274465, 24480, 2215, 114432, 7662, 24225,
    150740, 88862, 131800, 45498, 114140, 55383, 135692, 187554, 141899, 212544, 101032, 250175,
    50009, 96285, 132664, 250207, 99158, 37558, 20229, 53990, 8330, 992, 24548, 8255, 54257,
    182505, 183270, 73747, 57672, 199398, 36512, 200661, 55226, 261038, 1785, 26777, 76195, 76344,
    9833, 246451, 20718, 84035, 195720, 65854, 112285, 140312, 24812, 133184, 246366, 219067,
    109839, 136270, 102565, 201003, 31816, 66170, 231611, 262415, 273699, 84312, 277727, 246704,
    81648, 34833, 39541, 153422, 39562, 88631, 208407, 213403, 165722, 61607, 227797, 104203,
    165052, 205595, 213764, 148393, 163181, 258040, 243977, 280714, 228429, 267766]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [53775, 32773, 132552, 128, 204271, 47390, 41292, 160547, 105944, 70657, 266, 193387, 189698,
    176255, 65429, 194390, 33574, 78709, 68878, 169402, 8624, 41204, 120556, 87402, 27261, 53992,
    8220, 54133, 47684, 42818, 8442, 64404, 223113, 1350, 237242, 27673, 183943, 108264, 64561,
    277918, 156688, 43643, 47493, 8330, 1090, 84971, 92611, 19725, 25081, 46809, 64649, 168525,
    2215, 256389, 250175, 20229, 47433, 24548, 24224, 131800, 71715, 69648, 27647, 198293, 119732,
    184381, 1895, 56211, 246451, 195699, 195720, 56339, 35708, 66170, 41610, 70898, 34041, 27529,
    74972, 19320, 114140, 55112, 128950, 199398, 119369, 200667, 176712, 34459, 261038, 204661,
    45953, 101213, 112193, 94899, 76195, 112223, 55751, 89233, 109696, 162008, 243153, 84035,
    206293, 133995, 152081, 86311, 140266, 168620, 49604, 50833, 122698, 163945, 219067, 142740,
    121586, 110213, 57520, 57628, 31817, 75404, 2980, 10593, 90797, 235929, 184983, 240302,
    292856, 14677, 271542, 51348, 5380, 270347, 22856, 282618, 39562, 213403, 202473, 32354,
    192089, 213764, 121430, 250845, 257979, 175297, 197316, 42796]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [63792, 32773, 176207, 132552, 53851, 128, 204271, 26217, 41292, 160547, 105944, 29697, 85647,
    300, 68878, 27261, 83726, 41204, 18699, 1222, 33574, 64253, 18628, 85534, 120556, 109454,
    8442, 134221, 46809, 29724, 64404, 223113, 176426, 27647, 114432, 33182, 47493, 41610, 70898,
    69648, 132805, 64649, 206424, 274465, 2215, 250175, 50009, 24548, 94848, 150740, 19725,
    183270, 114140, 55383, 55170, 10022, 55226, 190887, 187554, 212544, 10271, 80322, 26789,
    84035, 28513, 99158, 219067, 136689, 136270, 57520, 20229, 2980, 34041, 181092, 199810, 74972,
    200447, 181649, 220362, 199398, 119369, 200661, 20434, 1785, 45953, 112193, 184381, 204694,
    227122, 26777, 94899, 112219, 94804, 169760, 162008, 243153, 204574, 133989, 45561, 193650,
    152081, 4170, 57097, 133265, 102565, 122572, 110213, 57629, 31817, 75404, 10593, 196176,
    157805, 196364, 34833, 265240, 39562, 156078, 174159, 104170, 139002, 250837, 168148, 229168,
    267766, 53718]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [32757, 68829, 53775, 84625, 7599, 258, 71518, 176209, 85647, 68917, 47433, 192580, 63868,
    78709, 29697, 193387, 189698, 24036, 64119, 24969, 181480, 274465, 33182, 183293, 48368,
    132805, 47684, 113161, 64649, 24480, 156688, 33293, 19320, 92521, 1895, 2980, 84971, 92611,
    194390, 8220, 69217, 89039, 135692, 227122, 26777, 112219, 20046, 50009, 222446, 93051,
    250207, 57628, 20229, 53992, 992, 65405, 150740, 19729, 131800, 71715, 55112, 55383, 44363,
    112193, 79790, 94899, 195699, 122634, 87457, 195720, 206293, 65854, 169692, 168620, 44634,
    50833, 164404, 212201, 122698, 2837, 134596, 201003, 67170, 66170, 75404, 10593, 262109,
    278184, 115399, 103954, 61607, 202473, 227797, 124499, 144665, 144683, 192089, 213764, 250845,
    235425, 258040]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [45759, 31133, 7331, 35863, 47250, 132552, 32773, 68785, 266, 100521, 7457, 156, 278, 100449,
    134864, 180235, 30267, 19053, 160547, 18790, 30310, 78731, 31333, 105944, 176255, 53946,
    189698, 70650, 41204, 29647, 53981, 78709, 1090, 30300, 169402, 7611, 24059, 176305, 120556,
    87402, 1235, 87311, 215712, 24656, 36416, 27673, 100493, 176373, 128703, 259755, 33889,
    252656, 486, 47784, 200366, 54811, 1350, 8068, 100644, 29831, 188584, 200091, 151458, 78977,
    19659, 212329, 8442, 88857, 27850, 87188, 27647, 155443, 64561, 154541, 18834, 69196, 106112,
    85922, 71137, 106129, 127192, 8220, 25081, 71715, 33646, 105993, 75079, 672, 168525, 19142,
    20269, 92611, 181058, 72087, 180416, 199810, 119845, 203773, 32918, 69648, 7986, 245805, 669,
    131479, 106036, 80322, 1124, 204414, 24224, 31400, 85817, 74892, 181109, 131800, 76261, 70853,
    145596, 41412, 175869, 109906, 156696, 1893, 122049, 56211, 76351, 49604, 3521, 214365, 58068,
    142891, 57628, 20229, 47912, 41610, 34041, 27529, 83946, 176148, 25058, 46836, 8349, 64649,
    198293, 55841, 72360, 42463, 114171, 220061, 242267, 161959, 184041, 119369, 85865, 156679,
    2215, 26615, 136376, 48530, 45953, 200005, 79262, 197604, 111329, 110937, 27802, 65632,
    209880, 69769, 33688, 113217, 112223, 194926, 55751, 26789, 20120, 10938, 88599, 56849,
    120635, 56339, 95191, 20748, 184543, 114432, 96899, 212499, 195657, 101869, 142748, 194794,
    114727, 189565, 3941, 2980, 8330, 70898, 151733, 47990, 74972, 65429, 100994, 85006, 114140,
    55372, 244556, 255753, 77201, 163762, 199398, 233701, 172056, 176712, 34457, 211246, 190187,
    48504, 194242, 261034, 204661, 1804, 101213, 145086, 181309, 166130, 56685, 223150, 204694,
    48663, 9660, 169446, 128773, 176860, 56201, 156935, 10271, 94899, 20000, 20030, 273428,
    112932, 200612, 89233, 11965, 188772, 49364, 89880, 198333, 101673, 92913, 89897, 206293,
    84067, 133995, 106838, 49505, 102771, 12996, 195625, 28603, 156949, 30639, 169436, 131992,
    13036, 80473, 194049, 149660, 72647, 256015, 122698, 131702, 26874, 163945, 24890, 30979,
    121056, 127300, 136270, 144541, 134604, 77771, 121586, 57520, 3871, 171543, 113336, 177247,
    25643, 58559, 10593, 173215, 152498, 287308, 71313, 72891, 274698, 59420, 256099, 115399,
    218944, 4786, 235929, 184983, 146349, 180717, 169150, 269628, 195407, 243455, 256580, 60202,
    60241, 193759, 155930, 178308, 103152, 14649, 239040, 178366, 227435, 5586, 236176, 270849,
    170971, 270347, 116059, 227465, 29091, 130528, 34864, 257645, 5816, 171763, 158334, 214979,
    147304, 120313, 202473, 162726, 224788, 144665, 16329, 226373, 144704, 131091, 251059, 109432,
    186459, 121668, 236448, 192081, 138896, 192105, 268799, 213754, 264460, 7186, 126492, 139010,
    162949, 105135, 226909, 250845, 257979, 148263, 281252, 98181, 83309, 234971, 83344, 91884,
    279316, 218110, 286347, 179694, 239607, 187151, 17673, 192467, 198146, 197316, 187388, 76129,
    42796, 225357]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [53775, 35378, 23977, 120567, 47390, 63982, 87332, 41292, 7451, 109450, 35918, 88322, 27261,
    47418, 47304, 193387, 187483, 210873, 135166, 71523, 24036, 64070, 7664, 142154, 33574, 36089,
    171438, 54641, 42837, 70975, 223113, 183702, 163719, 47652, 108264, 12339, 65953, 108093,
    204515, 19300, 100818, 176360, 71564, 46809, 270964, 183943, 210981, 250175, 102037, 26538,
    149141, 53992, 64752, 69205, 64404, 88370, 19725, 199275, 55112, 254228, 200667, 3198, 101263,
    142591, 195699, 162008, 243153, 84035, 109229, 31895, 177048, 122182, 49692, 93977, 69919,
    220135, 227118, 20942, 188842, 3703, 136130, 150460, 93164, 112390, 12800, 142967, 162182,
    285313, 292856, 271542, 22856, 15079, 108747, 158362, 51939, 124446, 186444, 76032, 222817]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [210818, 35378, 18614, 41282, 193387, 64070, 7451, 109450, 68917, 27261, 108093, 187483, 189845,
    24266, 218, 24036, 210873, 19036, 139754, 78828, 36089, 180290, 109192, 85534, 53992, 139763,
    70975, 223113, 106545, 46809, 183943, 108264, 98708, 134230, 211367, 26479, 180327, 25166,
    239826, 102037, 65953, 159991, 94452, 12816, 149141, 134948, 150244, 43842, 70732, 88872,
    69201, 25032, 19725, 64627, 85847, 194965, 254228, 200667, 176732, 3142, 44390, 101263,
    142591, 65010, 173418, 144458, 162008, 243153, 109410, 109229, 177046, 237984, 220135, 46133,
    149544, 89628, 93164, 35723, 67161, 129640, 162182, 164718, 137042, 196176, 292856, 130222,
    22856, 15079, 39248, 120281, 39682, 272330, 210506, 193962, 197029, 222817, 23537, 282254]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [63838, 23977, 24087, 87332, 41292, 100425, 107683, 109450, 27261, 35918, 68878, 19036, 135166,
    139754, 218, 70975, 223113, 183702, 180290, 447, 46809, 246001, 54641, 98708, 47304, 85534,
    150244, 42837, 26479, 36089, 134794, 69201, 142154, 33574, 106545, 257093, 108264, 210987,
    250175, 195699, 102037, 65953, 43842, 64752, 25032, 134230, 73553, 64404, 88370, 199275,
    54443, 33234, 89028, 198997, 194965, 200412, 108229, 48438, 25166, 101263, 142587, 65702,
    144458, 162008, 243153, 109410, 84035, 66633, 177048, 50360, 95257, 281668, 49692, 237984,
    173438, 69919, 46133, 3703, 150460, 93164, 12800, 142967, 162182, 196176, 150951, 130222,
    267324, 51939, 120281, 124446, 39682, 260514, 289744, 227900, 16464, 141466, 193962]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [32757, 53775, 18614, 47390, 87332, 78682, 7451, 73527, 47418, 24266, 33182, 193387, 210873,
    36089, 19036, 189636, 78828, 24036, 64070, 106545, 68917, 53992, 183293, 70975, 100818,
    163719, 183943, 98710, 65953, 93164, 108093, 204515, 47078, 7664, 32853, 19300, 270964,
    168620, 150244, 70732, 106516, 64752, 69205, 194390, 199275, 99745, 210981, 55112, 214390,
    242831, 195496, 44390, 21381, 142591, 243153, 214478, 65817, 122530, 33208, 93977, 57040,
    173436, 220135, 3703, 136130, 57261, 96936, 102564, 26538, 12814, 67161, 129640, 223786,
    182930, 26987, 147537, 227900, 16850, 272330, 76032, 222817, 23537, 73462, 195213, 282254]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [132552, 35863, 23977, 32773, 68785, 35918, 204271, 128, 120567, 68878, 24087, 7457, 266, 63982,
    30267, 160547, 105944, 18790, 218, 47304, 100425, 29647, 42392, 71523, 70650, 204515, 100493,
    41204, 176255, 78731, 41292, 7451, 27261, 74412, 85534, 47418, 109450, 71652, 113544, 120556,
    135166, 24059, 331, 78709, 69196, 1222, 447, 47646, 19346, 65429, 96092, 176305, 100611,
    27647, 257093, 8442, 85922, 36089, 125747, 46809, 151653, 47666, 36127, 1141, 64752, 24548,
    223113, 88370, 19725, 54641, 237229, 183917, 42837, 851, 73553, 127192, 183702, 810, 47784,
    8624, 669, 64561, 69205, 199810, 203773, 33296, 8220, 33574, 100644, 54443, 47868, 209808,
    108264, 27857, 24159, 41610, 74892, 106129, 64404, 25081, 71715, 100994, 8068, 10022, 101213,
    256389, 219067, 8330, 70898, 20269, 85817, 1406, 142154, 33646, 188584, 64818, 119369, 156679,
    2215, 211246, 49000, 45953, 3198, 184381, 204694, 140625, 209884, 187577, 250175, 106733,
    80322, 195699, 95191, 20942, 121586, 110213, 189565, 20229, 75404, 34041, 204414, 31400,
    25058, 74972, 114140, 145586, 200447, 72360, 77184, 36583, 220061, 85239, 233701, 169413,
    2254, 190187, 261034, 136406, 112193, 79266, 110937, 27802, 119732, 181309, 142587, 36727,
    156935, 56705, 10271, 112219, 92672, 144458, 246536, 246451, 165284, 162008, 88597, 50142,
    84035, 108632, 66633, 102771, 30639, 152081, 49604, 95257, 72560, 49692, 90105, 212499,
    183408, 136689, 142748, 127300, 136270, 77771, 57520, 171543, 194794, 12800, 142967, 31817,
    10593, 47912, 69618, 151735, 27704, 69648, 46836, 198293, 44019, 135422, 79570, 42463, 10627,
    199005, 98723, 161424, 255753, 163762, 220362, 200412, 184033, 113970, 199398, 77354, 1754,
    204667, 56060, 197604, 166130, 161973, 48663, 41677, 56193, 239793, 94899, 194926, 122608,
    230942, 26789, 20120, 89233, 243153, 11965, 212607, 166380, 114252, 102037, 56849, 133995,
    49505, 152414, 209919, 31895, 193650, 114377, 50286, 93930, 177048, 80421, 50383, 90004,
    20748, 140266, 89453, 122182, 37307, 4170, 69919, 188842, 37393, 3703, 33342, 150460, 97071,
    122572, 226773, 3871, 71117, 112390, 89781, 2980, 44841, 177629, 90797, 166747, 191172,
    204771, 4796, 184983, 182370, 13827, 134083, 160963, 261249, 196176, 59873, 157805, 172999,
    5121, 243455, 212275, 255018, 60202, 130116, 196364, 167052, 51348, 60604, 5412, 236097,
    178366, 273802, 5586, 39198, 5673, 189594, 118855, 171752, 29091, 197824, 130528, 265240,
    256678, 257645, 158423, 282618, 51774, 124225, 23096, 215343, 110455, 250580, 275707, 51913,
    174159, 255182, 51939, 61506, 124446, 104168, 162762, 224788, 260890, 32354, 126393, 158754,
    42065, 133565, 16329, 270674, 46739, 186444, 141466, 121668, 158895, 236448, 231125, 160834,
    121710, 287063, 109315, 138896, 284543, 195182, 264460, 242997, 7186, 73406, 283954, 121430,
    248628, 205107, 250837, 168148, 113117, 288096, 281252, 283948, 246435, 175297, 105390, 93690,
    187388, 159680, 42796, 118194, 107631, 29610]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [63792, 26129, 18346, 85647, 31141, 47269, 26217, 18628, 107683, 53851, 73609, 88322, 134794,
    33182, 141816, 204530, 181092, 274465, 18834, 94848, 187483, 100818, 27673, 19659, 1090,
    70975, 1350, 132805, 176360, 194827, 169208, 8660, 200366, 190757, 114432, 99158, 131761,
    7664, 89019, 134221, 183270, 210987, 55170, 190887, 3142, 114323, 66734, 220308, 69943,
    144541, 68987, 41388, 19678, 27529, 83946, 31168, 155443, 25114, 55383, 48438, 20434, 1785,
    176878, 49322, 206293, 106838, 45561, 200818, 2730, 136083, 3662, 182592, 2824, 79561, 2941,
    115309, 115454, 197806, 129920, 5089, 225617, 103152, 130222, 233392, 39562, 119640, 272205,
    234313, 234689, 273973, 70559]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [47250, 63838, 45759, 7331, 100521, 31141, 111250, 29695, 107683, 139754, 30310, 134864, 141816,
    278, 53946, 19053, 180235, 53981, 19659, 31133, 47684, 215712, 87332, 189698, 88857, 180290,
    73609, 134794, 154543, 87402, 150244, 1350, 26479, 87311, 169402, 105993, 200091, 246001,
    128703, 18834, 134230, 1235, 24656, 54345, 672, 210987, 200366, 237984, 1090, 54811, 181058,
    181109, 27850, 89019, 245805, 155443, 212329, 55841, 89028, 184543, 189142, 27529, 47990,
    83946, 25032, 119845, 64627, 486, 54467, 33234, 195560, 165265, 48438, 216782, 200005, 1893,
    176878, 112932, 10938, 109410, 56339, 206293, 106838, 169432, 166464, 50360, 161812, 281668,
    114432, 65953, 72779, 102564, 144541, 25643, 131761, 225617, 178308, 103152, 130222, 272205,
    120281, 120313, 270461, 16376, 258955, 193962, 148263, 279316]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [63792, 26129, 18346, 85647, 31141, 24204, 47269, 26217, 29695, 18628, 107683, 88705, 24366,
    134864, 53851, 19053, 31165, 141816, 19659, 139754, 204530, 181092, 33973, 73609, 246001,
    134794, 27673, 134948, 1235, 88857, 76801, 35551, 169402, 8110, 169208, 190753, 114432,
    131761, 88322, 43842, 1090, 89019, 176360, 55841, 89028, 3142, 34303, 66734, 68987, 27529,
    25032, 28049, 45693, 94848, 54409, 31168, 64627, 31548, 33234, 1785, 108551, 55711, 176878,
    188754, 92903, 200818, 220308, 250200, 182592, 2824, 193718, 102565, 177247, 58576, 155692,
    157209, 129920, 225617, 178308, 130222, 231914, 238037, 119640, 272205, 234313, 162703,
    221516, 68056, 230644, 234689, 195191, 243977, 70559, 291437]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [47250, 26129, 35378, 45759, 47269, 7331, 64070, 134864, 19053, 111250, 88322, 53981, 47684,
    19659, 31133, 149141, 27422, 169402, 100818, 151458, 189698, 1350, 19300, 187483, 176373,
    105993, 71564, 200091, 128703, 27673, 154543, 18834, 7611, 106516, 7664, 1090, 47990, 70975,
    1235, 119845, 181109, 171438, 176360, 270964, 155443, 210987, 87402, 12339, 54811, 181058,
    87311, 486, 168525, 200366, 19142, 128950, 56211, 76351, 184543, 26538, 3941, 180235, 8597,
    27529, 83946, 242267, 26615, 1723, 136376, 200005, 223150, 1895, 10227, 89880, 151985, 56339,
    206293, 106838, 169436, 220308, 267284, 50464, 136083, 182592, 136130, 163945, 144541, 25643,
    41912, 235929, 146349, 197806, 103152, 196520, 158362, 272205, 234313, 120313, 144665, 162949,
    279316, 70559, 286347, 163368, 197316]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [32757, 18346, 132552, 53775, 47390, 108093, 128, 88322, 70657, 78682, 7457, 7451, 18614, 7599,
    105946, 41204, 78709, 193387, 204515, 71523, 24036, 47418, 71518, 120565, 30267, 189698, 7611,
    258, 100449, 47433, 53946, 68917, 176255, 53992, 78828, 176209, 64070, 94304, 33182, 30300,
    210873, 47684, 43643, 54133, 33889, 163719, 71564, 106516, 92521, 128703, 277918, 181480,
    24969, 8356, 105993, 176360, 70975, 252656, 100818, 270964, 151468, 99745, 19659, 273420,
    64303, 18834, 194390, 8220, 64649, 210981, 987, 183293, 1350, 19300, 155443, 183943, 168525,
    200366, 222446, 1130, 19678, 7664, 88872, 47990, 181058, 106541, 32918, 30372, 128817, 156688,
    56087, 20046, 77598, 12339, 57261, 57628, 20229, 47078, 33293, 20269, 84965, 71137, 92611,
    164814, 25058, 180416, 150746, 131800, 71715, 74172, 73745, 145596, 114171, 222005, 220061,
    3016, 242267, 129088, 30885, 45953, 109906, 200005, 101213, 44390, 65632, 209880, 79790, 1895,
    48679, 101423, 112219, 56211, 20120, 200612, 73801, 49364, 33208, 50266, 28676, 114618,
    168620, 220135, 212201, 227118, 188842, 12511, 96936, 144541, 134604, 3871, 25643, 2980,
    47912, 100864, 64752, 215458, 69205, 151733, 83946, 24224, 72087, 199810, 65429, 100994,
    55112, 55383, 161424, 200412, 77468, 113970, 1804, 197604, 79266, 34172, 197500, 48663, 9660,
    142591, 151784, 122049, 20000, 184117, 109696, 49322, 152255, 197618, 102764, 56849, 195720,
    57841, 206293, 109229, 122530, 165525, 229806, 102771, 169436, 131992, 86311, 25336, 93022,
    122156, 20748, 57040, 176950, 57070, 136083, 102392, 182591, 122698, 3703, 24890, 266274,
    72779, 149735, 122572, 26538, 58563, 10593, 293241, 71313, 191172, 285313, 219795, 182930,
    115399, 218944, 180688, 72970, 257503, 197806, 287640, 5111, 157842, 147304, 234313, 202473,
    124499, 238136, 236448, 16850, 68361, 105135, 250845, 257979, 76032, 225110, 62996, 243018,
    221810, 198138, 63255, 63294, 73462, 245634, 239605, 168206, 259622, 203552]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35863, 47244, 68829, 47269, 84625, 42392, 73527, 85647, 18790, 63868, 63982, 146, 24059,
    135166, 19729, 246103, 113161, 150235, 8597, 79194, 189636, 24159, 70650, 42837, 41388,
    127192, 46838, 78977, 108170, 84731, 98747, 85239, 184033, 164843, 210644, 101992, 50893,
    49752, 992, 65405, 77089, 204414, 135324, 106343, 142154, 69217, 47652, 89039, 79570, 161959,
    36695, 144437, 20104, 56294, 149609, 65817, 237100, 13036, 220308, 192734, 110057, 69919,
    250207, 184469, 97071, 112390, 75404, 223780, 282362, 129920, 271896, 182955, 7144, 213764,
    206220, 148199, 222817, 98181, 283948, 258040, 245681]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [47250, 31133, 32773, 47269, 134872, 73527, 278, 100493, 29647, 189636, 156, 24059, 53981,
    19729, 8068, 154541, 106112, 106545, 24266, 70650, 69196, 65405, 74972, 93164, 92666, 1090,
    54811, 176148, 127192, 25081, 32853, 88090, 46836, 8349, 199275, 27647, 160634, 188584,
    184033, 20104, 161372, 89233, 140264, 58068, 194794, 49752, 3941, 70732, 204414, 75079, 70853,
    1471, 85006, 89039, 214390, 55372, 161961, 33688, 74751, 112894, 156935, 142642, 88536,
    273428, 89880, 120635, 65817, 49505, 237100, 30639, 13036, 149660, 142740, 121586, 171543,
    71116, 114727, 113336, 189565, 129640, 152498, 223780, 26987, 59532, 262368, 195407, 147537,
    271896, 206220, 160416, 222817, 154036, 62828, 257136, 234854, 98181, 23537, 281569, 187151,
    76129, 42796, 282254]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [35863, 47250, 32773, 160547, 47269, 31133, 68785, 134864, 278, 70650, 135166, 156, 18790,
    63982, 447, 100493, 24059, 120556, 53981, 69196, 8597, 41388, 106112, 106129, 223113, 78977,
    42837, 1090, 54811, 127192, 25081, 142154, 69648, 486, 47652, 188584, 70853, 42463, 184033,
    156935, 140266, 189565, 3941, 204414, 8442, 1235, 176148, 46836, 8349, 27647, 75079, 85006,
    114140, 214390, 161959, 199398, 36695, 69769, 76351, 122608, 89233, 195699, 120635, 49505,
    30639, 13036, 49604, 58068, 69919, 182592, 183408, 142740, 171543, 112390, 152498, 195407,
    226373, 222817, 281252, 98181, 70559, 187151, 74015, 76129, 42796]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [47250, 68829, 47244, 105822, 47269, 18427, 35429, 278, 73527, 182413, 29647, 85647, 156,
    189636, 19729, 113161, 7413, 8597, 106545, 246103, 93805, 24266, 150235, 68959, 79194, 74972,
    20053, 94458, 41388, 24989, 54811, 88090, 46838, 108170, 98747, 164843, 101992, 149629,
    155542, 140264, 49752, 3941, 992, 65405, 1965, 106343, 69217, 1471, 85006, 89039, 55372,
    219504, 242831, 161961, 119134, 144437, 88536, 48768, 20104, 56294, 89880, 65817, 3286,
    237100, 192734, 58068, 45890, 3814, 114727, 76902, 41938, 289940, 59532, 195407, 82259,
    269284, 271896, 182955, 206220, 148199, 222817, 62828, 257136, 234854, 117741, 281569, 245681,
    76129, 42796, 282254]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [68785, 26129, 18346, 23977, 107637, 18393, 204271, 88322, 26178, 53906, 84616, 7457, 53851,
    33182, 26217, 46507, 41292, 204515, 176268, 78749, 126834, 78753, 85647, 206310, 18825,
    120567, 300, 41257, 78780, 24087, 331, 68878, 24159, 88729, 27422, 204530, 64906, 47988, 8442,
    29724, 113197, 46836, 69648, 47523, 100532, 54058, 68937, 71652, 8206, 172741, 183614, 69095,
    100611, 541, 71631, 43751, 76282, 1161, 21188, 70799, 71668, 447, 176426, 64350, 205656,
    257093, 135324, 134221, 27406, 46770, 8255, 574, 31440, 222368, 188584, 46809, 135166, 73775,
    24548, 106105, 198867, 150740, 31358, 125747, 69205, 223113, 88370, 127184, 54227, 19409, 810,
    8624, 108209, 69196, 92612, 151655, 206416, 43881, 8330, 54394, 64752, 132805, 183270, 183857,
    69160, 181092, 106533, 54641, 47868, 659, 8925, 47819, 126689, 73747, 92467, 106036, 8567,
    161321, 64864, 48364, 121921, 8841, 74955, 94848, 19725, 120805, 189142, 54733, 8868, 120601,
    56705, 108179, 69810, 48802, 31168, 2045, 122009, 94869, 206551, 27880, 55170, 85865, 74186,
    1688, 2215, 55226, 48945, 1754, 1785, 66370, 56023, 112018, 56656, 33676, 161767, 164623,
    49927, 69769, 119148, 172067, 76195, 20071, 206745, 9762, 244085, 246536, 1545, 171958, 55383,
    44052, 73776, 135463, 76228, 169573, 140538, 210582, 56624, 163785, 127519, 34172, 181309,
    101032, 184381, 74728, 101240, 27967, 21454, 164245, 84001, 114050, 190753, 98792, 101623,
    200612, 246451, 96270, 149290, 76606, 49475, 190896, 37727, 50757, 98989, 37736, 28657, 84848,
    114432, 69905, 182592, 37379, 69943, 66904, 102901, 218435, 80567, 79561, 72278, 136270,
    189565, 65449, 64979, 200447, 199005, 41412, 1628, 10662, 199398, 200661, 87608, 204667, 9117,
    189950, 142551, 109693, 10968, 112970, 84035, 114323, 44429, 50671, 57857, 89933, 133989,
    216641, 166102, 49532, 96356, 93930, 11238, 177048, 76561, 50383, 3395, 215183, 44588, 183024,
    66815, 216717, 57124, 20942, 133265, 136114, 2824, 206897, 129057, 3701, 219837, 99158,
    219067, 246590, 215674, 89693, 66889, 11550, 12605, 195778, 197685, 58444, 70159, 22207,
    41448, 226773, 110213, 3885, 37558, 171543, 28900, 151840, 12823, 58563, 184191, 9917, 20434,
    190887, 119940, 101423, 101652, 12037, 88597, 12096, 163919, 20718, 177289, 204574, 65829,
    44412, 65854, 57890, 189954, 2547, 89954, 154799, 220308, 168605, 21642, 136475, 89426, 11274,
    56961, 21704, 136018, 95235, 150773, 136529, 26836, 20918, 133184, 244574, 102409, 93120,
    246366, 129277, 69994, 72714, 34713, 90278, 198511, 102565, 80210, 46164, 194318, 184577,
    226739, 12780, 94509, 57629, 45713, 223120, 28343, 114045, 112069, 49505, 31895, 190840,
    108643, 49628, 131712, 74155, 140342, 247936, 22099, 77771, 121586, 140920, 231594, 238672,
    67210, 115003, 95445, 215977, 259033, 84903, 58941, 129585, 274220, 119678, 223728, 145914,
    271007, 191016, 184763, 216940, 235327, 284063, 155692, 204765, 4476, 261177, 241106, 284485,
    31275, 44891, 290434, 242505, 4569, 177840, 4769, 97474, 223889, 181877, 273699, 182370,
    266787, 215822, 33383, 235960, 177873, 218512, 205489, 290674, 162413, 22444, 207482, 214955,
    259175, 157654, 123317, 223953, 97734, 137453, 278296, 278986, 134108, 129920, 157805, 283541,
    191420, 281092, 123605, 266426, 276552, 237280, 278323, 212275, 238982, 256580, 287661,
    181930, 239015, 273752, 126740, 60277, 201924, 185345, 67673, 130239, 172239, 237364, 51130,
    231717]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [266926, 51280, 232889, 214970, 51348, 202043, 5412, 130360, 258861, 29078, 126149, 158139,
    253071, 266930, 14880, 277445, 60701, 218687, 193005, 264997, 233076, 116036, 34835, 283356,
    258689, 185718, 5755, 25898, 208074, 269260, 257635, 216015, 249388, 236297, 264271, 61061,
    285072, 249429, 227543, 185807, 130648, 231964, 155152, 130669, 283718, 175261, 78625, 61253,
    280346, 141307, 138022, 85386, 238082, 116500, 191729, 233392, 39562, 51809, 147212, 23096,
    215343, 143397, 110455, 285088, 271666, 29196, 51913, 255182, 215390, 272205, 202320, 271688,
    217500, 234313, 269805, 211668, 124446, 238416, 61584, 151286, 147517, 241706, 174168, 217530,
    174189, 217549, 104203, 268736, 279918, 52229, 193863, 119317, 269911, 124567, 121323, 61883,
    253203, 52401, 179020, 6481, 164084, 235141, 165837, 32354, 104385, 165052, 234602, 250100,
    196804, 39938, 251610, 232602, 254024, 253255, 167350, 111850, 270674, 228014, 284814, 250761,
    186444, 40067, 70412, 16538, 239396, 75951, 247677, 147977, 158895, 257325, 237862, 232375,
    221550, 272279, 251682, 158925, 62273, 209036, 148114, 82780, 270487, 133658, 117271, 138778,
    238120, 109315, 186688, 82869, 126649, 138896, 254054, 153780, 117367, 7186, 121411, 273054,
    110675, 162949, 217880, 240506, 284582, 168148, 284602, 94228, 148208, 32558, 35131, 17096,
    174543, 245454, 225135, 209256, 199222, 276235, 236612, 192312, 62893, 172445, 264209, 264826,
    285160, 203245, 172821, 214776, 99621, 288096, 281252, 40570, 234936, 216349, 209368, 164149,
    228296, 105372, 40623, 159403, 110794, 203275, 98192, 163281, 139176, 267993, 46452, 105390,
    187094, 229168, 163309, 70559, 63294, 225785, 277048, 98346, 277774, 277731, 17726, 265327,
    244531, 175322, 23661, 141600, 179914, 274341, 228514, 209668, 83564, 240622, 63658, 267766,
    23822, 288926, 284294, 281339, 253763, 46994]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [63792, 52, 43513, 7284, 78308, 35863, 47269, 24027, 42365, 23884, 68776, 23935, 29625, 63912,
    181055, 71518, 35939, 53897, 218, 70662, 63868, 18628, 29697, 18699, 42392, 180285, 74036,
    189637, 18572, 27276, 24063, 64206, 100425, 83738, 7396, 26731, 43943, 200253, 68997, 54354,
    79139, 1357, 64306, 176471, 108246, 71579, 26367, 24183, 110845, 64036, 33992, 54800, 64772,
    70974, 113604, 70752, 74438, 18786, 45693, 85922, 64404, 1406, 35551, 111931, 200236, 246001,
    99745, 274465, 33864, 172841, 151496, 19194, 8660, 214246, 100865, 24628, 8062, 194698, 46575,
    182505, 193400, 194831, 70996, 64570, 64524, 19392, 142155, 76584, 214259, 47726, 78369,
    71925, 45532, 54658, 47850, 29971, 128709, 45994, 29878, 129316, 34410, 24581, 96156, 85742,
    229697, 167948, 188326, 72323, 238635, 187554, 140596, 55678, 34217, 231419, 102674, 84778,
    77522, 58166, 58237, 140736, 3941, 43967, 151735, 112147, 131427, 88862, 76801, 89019, 74897,
    76534, 20407, 109903, 134368, 128786, 140623, 120505, 9685, 182437, 169561, 9326, 74477, 9854,
    176593, 89262, 129151, 11005, 149478, 94368, 56886, 109228, 94400, 31908, 56944, 127776,
    156960, 37337, 11435, 93106, 207026, 102515, 214491, 56505, 78529, 31816, 131761, 49769, 1054,
    24318, 73635, 85155, 45789, 135422, 25114, 66266, 9886, 268095, 121950, 2110, 85239, 172596,
    128990, 79679, 55459, 66360, 109164, 231228, 25182, 101975, 1942, 36727, 26777, 182469, 79855,
    69457, 80365, 114078, 131955, 93893, 28676, 212473, 99847, 58308, 79536, 26915, 136165, 31955,
    57423, 25601, 204473, 110186, 50526, 3871, 11789, 66171, 66187, 267360, 13255, 222999, 171579,
    234009, 195049, 32025, 185004, 164955, 146558, 67596, 155853, 243459, 81445, 22733, 188415,
    5331, 245880, 109289, 273813, 271617, 290788, 118922, 153382, 224610, 174065, 27061, 241579,
    194721, 186194, 15799, 147536, 124498, 147588, 187899, 32297, 249595, 186315, 61948, 233106,
    133616, 68301, 179283, 273945, 62674, 117572, 192450, 105671, 85474, 105722, 35323, 141760,
    29610]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [47231, 33844, 74666, 47251, 68829, 30267, 203639, 88032, 24037, 171, 125766, 69217, 188218,
    212312, 180459, 100627, 168506, 183685, 7516, 113707, 109003, 151664, 78891, 33658, 100732,
    159835, 64130, 71142, 19300, 78955, 29824, 183899, 211237, 226009, 101689, 86143, 69587,
    69611, 64738, 100923, 193984, 25012, 919, 8451, 83790, 119958, 214448, 89113, 198330, 12588,
    85051, 13140, 95419, 282535, 247689, 138140, 274876, 215448, 33471, 221877, 68605, 154452]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [63812, 41, 47304, 70650, 29695, 134948, 31141, 32784, 88032, 100493, 1222, 85534, 119248,
    27261, 63982, 140104, 7630, 210527, 171, 134774, 70898, 1141, 100994, 78955, 112838, 100732,
    168506, 65026, 142587, 182309, 47474, 100923, 19300, 74764, 72360, 242306, 184033, 113350,
    190187, 33688, 201037, 114597, 64738, 25012, 74972, 19570, 96165, 98723, 20380, 140570, 83997,
    250175, 50148, 108632, 203845, 136083, 160719, 183408, 151835, 22230, 231611, 212835, 143181,
    103591, 138140, 73419, 284834, 33471]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [47231, 33844, 74666, 31141, 47304, 88032, 47390, 100493, 24037, 18708, 168506, 188218, 140104,
    109003, 151664, 205985, 159835, 7516, 7630, 126681, 78891, 242801, 100732, 226009, 47474,
    43043, 64130, 1141, 71142, 78955, 74764, 64482, 25147, 28619, 173339, 69587, 64738, 70899,
    7695, 8451, 140570, 44193, 89113, 201037, 198330, 108632, 205975, 140033, 98831, 71089,
    232977, 196382, 231728, 238303, 138140, 150965, 107256, 213418, 239734, 284834, 33471, 95657,
    221877]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [47231, 33844, 41, 68829, 24357, 141817, 47304, 31141, 203647, 63982, 70650, 27245, 151624,
    100493, 212312, 64161, 24037, 188218, 180459, 69217, 112840, 171, 43709, 100818, 159835,
    31400, 19300, 101689, 86143, 13140, 69611, 100923, 46045, 94825, 201037, 198330, 145641,
    108632, 114597, 85051, 93857, 3895, 103152, 217305, 138140, 215448, 284834]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [41, 63792, 63812, 35863, 52, 47269, 31141, 42365, 32775, 23935, 64055, 218, 29695, 134948,
    107683, 70650, 141816, 33973, 41204, 43709, 100572, 43566, 160547, 18628, 47304, 85534, 18790,
    134774, 47347, 42392, 78709, 18572, 100493, 27261, 100425, 109454, 7630, 43943, 180277, 1222,
    47474, 70974, 100732, 7576, 1141, 35551, 113604, 134794, 68987, 41610, 89019, 120556, 73609,
    8110, 110845, 19570, 27714, 8757, 194827, 31548, 63982, 28049, 20282, 64550, 188707, 204397,
    151735, 26731, 200102, 36281, 144932, 19346, 64713, 70898, 71578, 64404, 8885, 47726, 113205,
    78383, 19659, 98723, 57520, 131761, 36127, 851, 135203, 135229, 8957, 25046, 45693, 36402,
    1406, 74972, 187528, 8660, 171487, 161424, 101126, 113350, 190187, 188754, 250175, 56837,
    188827, 114252, 50078, 183408, 31817, 225418, 75404, 49769, 42837, 71799, 1087, 107697,
    142154, 76801, 45789, 114140, 154585, 96165, 79570, 220362, 184033, 245820, 156679, 189005,
    134368, 10022, 2254, 261034, 3142, 140623, 136406, 161973, 142587, 112219, 169760, 162008,
    33042, 203845, 66633, 12176, 152081, 66734, 42614, 58132, 149660, 3682, 99860, 114450, 95352,
    152380, 46191, 171446, 112151, 24581, 72360, 140458, 42463, 184174, 66266, 247988, 200412,
    85239, 140487, 20380, 45939, 113742, 106618, 49823, 109164, 206685, 44156, 49060, 36695,
    101975, 122232, 164876, 36727, 10271, 42893, 182469, 194926, 80322, 10889, 195699, 11965,
    96667, 20696, 56830, 129151, 151985, 89897, 108632, 34589, 212233, 133022, 156794, 3662,
    183655, 67071, 151835, 97071, 29933, 122572, 231611, 58869, 267360, 238743, 184709, 129655,
    44841, 218951, 4796, 100365, 91044, 129828, 196176, 59873, 270305, 59982, 225617, 182662,
    158007, 150561, 283763, 127337, 130528, 109289, 231857, 51774, 39541, 119640, 174159, 186174,
    52169, 32301, 178984, 6429, 224788, 141466, 179268, 159084, 138961, 273945, 62544, 276765,
    240113, 112759, 251946, 163345, 159680, 29610]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [42346, 68776, 78308, 189637, 7284, 29625, 210527, 7413, 64206, 43577, 27276, 181055, 64253,
    18699, 70752, 193400, 128602, 246001, 29697, 33992, 100818, 46575, 112840, 128709, 274465,
    107778, 27391, 200236, 70996, 65026, 268095, 25219, 225813, 54354, 108246, 54409, 151496,
    26570, 42821, 181649, 134550, 135679, 242306, 87585, 140570, 83997, 256057, 88401, 20120,
    9854, 77522, 33203, 80592, 3941, 185004, 97826, 60604, 103591, 238303, 116466, 241544, 104002,
    147536, 257293, 16055, 249595, 125706]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [70610, 132552, 24115, 42376, 24366, 24204, 88705, 128602, 19053, 105944, 29647, 160595, 176255,
    31165, 176280, 233594, 26479, 27440, 27647, 92430, 246001, 169208, 277919, 250200, 64165,
    43842, 25032, 30807, 8220, 169402, 112840, 46848, 259667, 233701, 56060, 227122, 20269,
    206398, 24624, 85922, 54409, 180510, 486, 19848, 26570, 64561, 42821, 219025, 145586, 215481,
    268095, 180547, 119369, 140570, 101213, 109172, 41677, 83997, 25219, 88401, 77522, 119165,
    50142, 193650, 2564, 56428, 133290, 2855, 184600, 3941, 287673, 178308, 130222, 60604, 111050,
    141248, 231914, 185764, 104168, 257293, 68056, 230644, 283954, 195191, 291437]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [42346, 68776, 132552, 70610, 78308, 7284, 189637, 29625, 210527, 64206, 24366, 31165, 43577,
    24204, 128602, 70662, 29647, 88705, 160595, 193400, 274465, 128709, 29697, 33992, 26479,
    109003, 246001, 119277, 70996, 65026, 111931, 169402, 27647, 112840, 128840, 227122, 225813,
    54354, 85922, 54409, 27391, 180510, 27440, 245795, 26570, 42821, 215481, 87585, 25219, 88401,
    84778, 107901, 33203, 2564, 184600, 3941, 111050, 116466, 188875, 241544, 104002, 256757,
    147536, 257293, 204076, 230644, 291437]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [70610, 132552, 27187, 171, 176207, 42376, 64206, 128602, 29647, 18699, 105944, 274465, 29697,
    112840, 83726, 25032, 233594, 27440, 100818, 27647, 176360, 92430, 987, 26479, 19848, 26570,
    227122, 41677, 26777, 131447, 20269, 83946, 206398, 85922, 54409, 180510, 145586, 268095,
    181649, 119369, 200503, 109172, 88392, 256057, 88401, 92825, 79855, 77522, 119165, 50142,
    29898, 152412, 193650, 136584, 13132, 80592, 78534, 111050, 241544, 104168, 249595, 230644,
    283954, 105408, 291437]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [63792, 42346, 31141, 7284, 78308, 23884, 32784, 23935, 42365, 68776, 29625, 70662, 43577,
    33973, 134948, 181055, 218, 71518, 189637, 47304, 78709, 53887, 29695, 107683, 29697, 128602,
    18699, 119886, 36002, 27261, 77040, 100493, 210527, 27276, 64206, 35939, 42392, 85534, 18708,
    43043, 47474, 64130, 74972, 180277, 33864, 18572, 100425, 79147, 70711, 7630, 70898, 71578,
    43943, 54354, 33296, 68997, 131461, 7787, 200253, 126681, 8477, 134794, 42821, 64738, 45693,
    64404, 100811, 35551, 113604, 70752, 8660, 24278, 151496, 188240, 246001, 46575, 65026,
    149209, 1222, 26731, 19392, 109003, 119248, 176471, 110845, 194698, 193400, 274465, 255808,
    1141, 108246, 74892, 54995, 172841, 78955, 100732, 168506, 45906, 28405, 84778, 50227, 107778,
    24581, 89019, 194831, 128709, 72360, 171487, 25147, 113350, 142587, 92689, 10852, 10889,
    20120, 231496, 182309, 29933, 49769, 3941, 33992, 25012, 8957, 85922, 54409, 8451, 36479,
    113495, 112147, 76801, 27391, 47726, 70996, 46542, 96165, 156639, 135422, 181649, 172598,
    113742, 134368, 128786, 140570, 197524, 25219, 250175, 55750, 201037, 50078, 149478, 109228,
    34589, 37688, 33203, 94400, 93893, 28618, 28223, 127776, 106938, 58227, 110124, 93106, 79536,
    71089, 41569, 80592, 240786, 93183, 11789, 101899, 131761, 225418, 100865, 1054, 24318,
    140458, 184174, 66266, 2110, 25135, 135679, 20380, 172031, 106618, 66360, 57698, 2254, 223500,
    194242, 101020, 164856, 136799, 9685, 120613, 122444, 83997, 9728, 36727, 169561, 182469,
    88401, 266672, 26789, 56830, 94368, 50148, 28532, 108632, 92756, 50266, 34615, 225813, 156794,
    57070, 58166, 132690, 77679, 106980, 71259, 58308, 26915, 96594, 140033, 151835, 99886, 78518,
    80693, 152380, 56505, 65348, 173339, 184600, 95367, 126108, 3930, 75057, 233841, 190970,
    272696, 171579, 212835, 212048, 251325, 185004, 97826, 270305, 143181, 146558, 157885, 269202,
    182662, 196382, 271594, 283610, 109289, 124079, 103591, 273813, 78144, 133494, 15204, 271617,
    290788, 286032, 238303, 39541, 224610, 27061, 107256, 227683, 213418, 15550, 104002, 194721,
    147536, 147588, 257293, 61656, 191927, 213542, 32297, 16055, 271948, 248581, 105085, 179283,
    239742, 73419, 273945, 117540, 193525, 17219, 166013, 194345, 273512, 26059, 68546, 221877,
    278789, 228535, 159675, 109382, 125706, 284281, 105722, 144060, 29610]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [47231, 43513, 74666, 68828, 35859, 47269, 23957, 63868, 52, 24037, 134774, 83738, 19570,
    167948, 34410, 43967, 140104, 71921, 205985, 126865, 64482, 76534, 44193, 31908, 214491,
    151735, 919, 142155, 76584, 242801, 78369, 182505, 188326, 135391, 121950, 3252, 1942, 176593,
    77522, 56886, 205975, 156960, 78529, 287280, 195049, 222072, 231728, 118922, 150965, 52169,
    249595, 141762]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [32756, 41, 35863, 18370, 63812, 68828, 132552, 32775, 24366, 141816, 18628, 47269, 41204,
    160547, 43709, 64055, 134774, 24204, 63982, 20282, 120556, 19570, 92520, 64713, 70650, 31190,
    31165, 64482, 57520, 68807, 7576, 43967, 151735, 245795, 242801, 78383, 126865, 79570, 42893,
    107901, 203845, 212233, 136306, 231611, 287280, 191817, 52169, 178984, 291437]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [32756, 47231, 35863, 18370, 63812, 68828, 141816, 24366, 32775, 41204, 64119, 43709, 205926,
    111223, 7516, 63982, 53949, 31190, 20282, 140104, 242714, 126865, 64482, 167948, 211640,
    43967, 54825, 919, 142155, 100995, 64306, 242801, 78369, 101509, 212389, 112219, 79848, 77522,
    238559, 107901, 176187, 30879, 273631, 46191, 231611, 182644, 287280, 67356, 52169, 178984,
    252450, 180153]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [41, 63812, 35863, 47269, 18628, 43709, 52, 141816, 7413, 41204, 70650, 134774, 74438, 63982,
    20282, 19570, 19346, 101126, 96233, 18790, 151735, 107697, 120556, 71921, 182505, 188707,
    64482, 190187, 34217, 214491, 7576, 43967, 919, 142155, 214259, 78369, 19194, 204397, 79570,
    42463, 268095, 134550, 245820, 109164, 1942, 256057, 9854, 176593, 203845, 212233, 37337,
    11435, 183408, 231611, 22271, 166994, 199362, 232765, 118922, 178984, 249595, 163319]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [41, 63812, 52, 35863, 47269, 63912, 181055, 63868, 29625, 70650, 171, 83726, 71523, 64063,
    18699, 18628, 29697, 42392, 47304, 100493, 180285, 30267, 83683, 64161, 176207, 7413, 64032,
    63982, 18480, 64206, 134774, 47493, 24059, 47474, 74036, 8063, 18790, 64253, 163700, 100818,
    47632, 198438, 259990, 36281, 19570, 19202, 193400, 74438, 19300, 70752, 100572, 53990, 1141,
    142154, 182505, 194831, 112840, 41388, 31400, 1406, 100994, 47726, 78383, 696, 274465, 987,
    70898, 151735, 199830, 36410, 33574, 128709, 778, 181571, 134368, 214246, 36127, 851, 100923,
    83946, 206398, 19392, 76584, 181273, 204397, 113350, 9589, 187577, 169563, 183408, 49769, 351,
    112151, 187528, 45789, 242310, 45939, 172098, 190187, 49000, 34156, 120505, 55711, 256057,
    94804, 65276, 250175, 112232, 56251, 222477, 118603, 58166, 140736, 86143, 42837, 24628,
    131427, 88862, 19602, 114130, 96165, 42463, 9886, 20362, 268095, 181649, 220061, 200412,
    184033, 20380, 135692, 36512, 156679, 101126, 20419, 211246, 109164, 55201, 187554, 140623,
    49060, 166130, 142587, 26777, 75049, 182469, 46045, 102674, 26789, 74477, 9854, 243153, 92823,
    56837, 156714, 188827, 169794, 108632, 232539, 56398, 45563, 94400, 56944, 110057, 3464,
    93946, 44618, 4158, 89577, 136584, 93106, 127271, 214491, 80592, 132046, 31816, 22271, 66187,
    47904, 131449, 69618, 34041, 87188, 1471, 79570, 25114, 66266, 98881, 134550, 140487, 86047,
    106618, 122219, 128786, 48522, 87585, 135473, 140625, 56164, 199064, 166192, 109990, 79855,
    201037, 77522, 113249, 121558, 101689, 12898, 30457, 66633, 96343, 4005, 114597, 28676, 20748,
    46080, 136507, 57070, 37337, 57097, 3662, 160719, 216101, 136673, 2941, 97071, 42692, 99886,
    13132, 231611, 290418, 115156, 215061, 115309, 235891, 272406, 14259, 38761, 230875, 137737,
    46273, 243410, 213103, 103364, 191612, 39198, 225709, 112473, 5681, 178511, 172371, 256678,
    158302, 273813, 39543, 241544, 15530, 112528, 194735, 67951, 147536, 257293, 6429, 249595,
    141346, 165187, 275774, 39980, 16376, 284796, 250772, 289703, 62025, 202892, 192105, 7134,
    167608, 248607, 243840, 284834, 261729, 251805, 239528, 193585, 23521, 112759, 163319, 163345,
    182271, 278647, 276107, 159680, 27146, 53718, 29610]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [63792, 26150, 68829, 42365, 24027, 68776, 7284, 23935, 42409, 108076, 92409, 71518, 24357,
    212312, 46488, 159835, 27276, 27245, 189637, 7396, 43709, 1357, 43943, 35551, 31141, 188218,
    54354, 113604, 19092, 172841, 200236, 55104, 18466, 69611, 24278, 27540, 24225, 69217, 214259,
    171438, 54658, 8660, 92641, 194284, 56886, 109228, 85051, 29933, 50526, 78529, 71135, 34410,
    54800, 45683, 26731, 108246, 73635, 111931, 135422, 259667, 128990, 195512, 9685, 101975,
    1942, 45994, 231419, 56211, 9326, 176593, 69457, 145641, 50220, 34589, 31908, 3618, 102392,
    132700, 30481, 99847, 80687, 267354, 129541, 132835, 277693, 234009, 256474, 269405, 185004,
    84312, 45087, 67596, 103152, 5331, 119796, 138140, 124498, 32297, 186315, 61948, 74626, 62720,
    83619]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [63792, 27187, 23935, 218, 41204, 7568, 1222, 160547, 47347, 42376, 109454, 43943, 27261, 85534,
    43709, 100425, 92430, 113604, 8757, 183717, 18572, 27572, 19848, 31548, 64713, 31141, 28049,
    199983, 120556, 176360, 19092, 70996, 19678, 171446, 26731, 89019, 171438, 19346, 188700,
    41610, 71135, 135229, 54354, 70975, 26570, 8660, 145586, 184172, 220362, 66360, 49823, 10271,
    169760, 114252, 113393, 4170, 71799, 69611, 8957, 25046, 71578, 64404, 74972, 72360, 247988,
    77246, 2254, 136406, 112193, 164876, 83999, 88392, 112219, 162008, 33042, 211086, 89897,
    203845, 193650, 12176, 152081, 133022, 42614, 2730, 114450, 2853, 29917, 29933, 152380,
    223567, 13151, 267360, 238743, 234009, 269405, 100365, 196176, 59873, 270309, 84312, 225617,
    243455, 182662, 103152, 249807, 193772, 109289, 174159, 32301, 178984, 61948, 143708, 180994,
    159084, 40427, 283954, 240113, 35302]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [63792, 24027, 42365, 68776, 7284, 71518, 29695, 23935, 218, 7576, 107683, 27276, 18466, 160547,
    43943, 189637, 109454, 27261, 1222, 200236, 85534, 43709, 1357, 134948, 35551, 111931, 110845,
    113604, 19194, 7630, 74972, 246001, 46575, 31548, 31141, 89019, 131395, 119248, 19346, 70996,
    3941, 100425, 135203, 64738, 24278, 54800, 26731, 108246, 70974, 172841, 8660, 9326, 50078,
    225813, 29933, 131761, 18572, 71135, 71799, 34410, 33992, 54354, 25046, 71578, 64404, 151496,
    65026, 72360, 247988, 245820, 66360, 2254, 136406, 9685, 109664, 34217, 83997, 231419, 88401,
    10852, 33042, 203845, 34589, 12176, 152081, 31908, 114450, 85051, 152380, 50526, 267360,
    234009, 195049, 185004, 97826, 146508, 67596, 225617, 191440, 182662, 5331, 60604, 109289,
    232765, 103591, 241579, 32297, 178984, 186315, 61948, 117432, 117572, 109382, 149067]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [68829, 35378, 24027, 108076, 33196, 42409, 18834, 30300, 7568, 149141, 42376, 53869, 27261,
    7396, 54354, 8757, 27245, 181509, 64713, 43709, 48368, 27572, 19092, 911, 19678, 252656, 7918,
    128703, 20501, 71578, 76260, 144273, 176360, 78998, 201003, 24523, 71131, 24225, 70975, 69217,
    259667, 77246, 56211, 96285, 112285, 210833, 1087, 25046, 20282, 45498, 171438, 54257, 188700,
    108264, 8539, 55104, 49823, 19939, 112188, 9674, 83999, 88392, 9326, 76344, 184104, 49322,
    150484, 211086, 69457, 145641, 194284, 203845, 50220, 89412, 44558, 35671, 140312, 110872,
    102392, 2853, 28779, 80687, 26538, 223567, 50583, 238743, 129541, 262411, 242881, 269405,
    38504, 248193, 185004, 84312, 67596, 182662, 204887, 103152, 246704, 81648, 191720, 251027,
    138140, 121662, 147306, 246960, 227797, 32301, 226354, 213764, 258793, 117510, 62720, 148393,
    262297]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [43, 63812, 18346, 35378, 105822, 47269, 68829, 106, 24102, 63868, 88322, 108083, 180240, 84616,
    63912, 71518, 29699, 193387, 85647, 64063, 150235, 33182, 182301, 53869, 30300, 47418, 64303,
    180229, 64161, 43652, 317, 7609, 120565, 987, 7662, 106516, 7664, 48292, 64459, 112151,
    113673, 586, 8063, 54227, 151605, 171438, 252656, 19320, 105993, 113161, 93875, 88828, 163719,
    200102, 222368, 176360, 92430, 182505, 194827, 54780, 36203, 194390, 64797, 206424, 64752,
    71137, 70975, 106541, 1398, 131800, 54862, 214278, 19092, 219448, 200366, 192623, 25044,
    142154, 78369, 128703, 151468, 155443, 71764, 204397, 156600, 8539, 183959, 183717, 911, 1087,
    69217, 54613, 54717, 74172, 78998, 84971, 24622, 134484, 189142, 8597, 48139, 8953, 106343,
    180416, 1130, 77434, 151733, 106366, 992, 65405, 71131, 106211, 21202, 89039, 65086, 83955,
    73664, 79675, 112188, 176797, 161537, 79432, 24763, 120505, 10163, 79790, 177012, 128755,
    83999, 69378, 184104, 176634, 102674, 1471, 135368, 44338, 55383, 44363, 3016, 180547, 87561,
    189005, 216617, 176740, 113350, 87608, 261038, 55991, 44139, 144969, 255664, 144437, 10227,
    20046, 37042, 212339, 65703, 190757, 32908, 37083, 140686, 49292, 101646, 101673, 194284,
    79978, 122523, 87716, 65817, 256070, 3332, 168012, 190859, 3692, 114474, 3703, 57261, 94941,
    12716, 134604, 120132, 126108, 41637, 66236, 184172, 20362, 165235, 151879, 3053, 175006,
    200667, 101952, 122219, 20419, 159924, 28364, 31244, 11885, 19939, 113817, 119942, 49871,
    156395, 173139, 142516, 145093, 197500, 136792, 56164, 220281, 96233, 194926, 9326, 80631,
    219482, 151975, 73801, 92708, 102764, 34530, 195720, 50671, 12146, 169692, 156785, 180607,
    168605, 210007, 231046, 216192, 118577, 112285, 161718, 44634, 140312, 26836, 212201, 250207,
    188842, 114660, 101850, 246590, 109839, 94185, 266274, 26538, 177369, 31593, 25643, 48552,
    260704, 9660, 155461, 57773, 266481, 197618, 122634, 79512, 88174, 200749, 122494, 33208,
    177048, 49561, 28676, 110061, 93018, 77598, 114618, 168620, 80124, 193696, 247411, 132870,
    144471, 214365, 28740, 3585, 42614, 93051, 72669, 102392, 25392, 29917, 66874, 136704, 201003,
    110213, 24925, 57555, 183983, 77246, 55201, 200011, 57797, 49364, 102715, 114257, 211086,
    57841, 279800, 88484, 25336, 87235, 50464, 41490, 145741, 256015, 3679, 86573, 46191, 67210,
    272624, 291865, 195900, 80779, 132835, 67252, 274443, 226691, 201213, 191006, 184740, 277693,
    87764, 231064, 195033, 80882, 243068, 282055, 164718, 280992, 115243, 268238, 4506, 276433,
    150530, 38317, 222209, 229545, 286864, 90817, 166747, 211107, 254266, 285311, 175088, 171587,
    291067, 149814, 271016, 282362, 123066, 149826, 219795, 90960, 212919, 271823, 170519, 13855,
    100365, 259115, 72970, 173106, 218885, 275536, 149865, 289499, 252585, 207476, 240318, 77969,
    134398, 201750, 32104, 287640, 265685, 278131, 87860, 25772, 172999, 284066, 5089, 269628,
    81279, 81295, 172213, 201881, 262945, 281118, 256560, 242198, 277944, 67648, 51034, 107162,
    254415, 194524, 282387, 284735, 32177, 146701, 103171, 229032, 249807, 152940, 220927, 118664,
    155044, 60424, 293061, 196444, 252364, 263470, 290629, 81648, 158076, 266321, 60591, 5414,
    270347, 34833, 283816, 231098, 60828, 146964, 193772, 185718, 5755, 243611, 171049, 112508,
    275150, 61061, 73201, 213291, 256713, 111187, 191720, 23100, 214637, 233294, 213395, 244524,
    121662, 39654, 275715, 103954, 147306, 124411]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [217500, 234313, 15702, 147388, 246960, 61607, 205010, 245199, 269390, 45106, 253879, 202559,
    235232, 187968, 270081, 224788, 130954, 6453, 287777, 43341, 232268, 164347, 52433, 144654,
    196823, 208790, 198640, 259705, 258331, 144665, 23173, 144683, 199327, 271896, 281496, 40039,
    290305, 175802, 68133, 239404, 239419, 40136, 179154, 179175, 182955, 138776, 289910, 179268,
    131293, 52752, 186738, 228245, 276320, 215443, 62496, 213764, 258793, 202970, 265978, 62544,
    264017, 97911, 198387, 271739, 244666, 280142, 83000, 288803, 95635, 289095, 209191, 76707,
    125208, 285503, 83053, 274957, 174543, 163028, 225094, 154037, 289291, 167673, 161062, 225135,
    291420, 257136, 199222, 245461, 281467, 62893, 197095, 234880, 17316, 165879, 213976, 163181,
    187035, 164693, 245494, 141594, 91765, 40600, 253654, 93655, 281270, 83363, 73444, 258040,
    125488, 261888, 260778, 280714, 228429, 289150, 246601, 258071, 245775, 87126, 141754, 154407,
    95900, 262322, 68718, 166076, 23825, 282254, 253778]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [32757, 23947, 18393, 26150, 27165, 24027, 26179, 63936, 45676, 27245, 18572, 64036, 85529,
    203655, 64127, 233209, 18628, 33196, 183190, 43709, 83727, 180277, 71523, 92409, 189636,
    76481, 18834, 36039, 63982, 181449, 109872, 106063, 351, 100572, 200119, 76839, 78770, 183787,
    42423, 36285, 7485, 24087, 47467, 24531, 200236, 33656, 73745, 108076, 8091, 169470, 166314,
    100501, 45498, 161264, 36296, 244709, 126703, 167932, 120490, 64735, 27540, 88090, 71668,
    8613, 106105, 24225, 48083, 73635, 69132, 274465, 180398, 132934, 133981, 18884, 41588, 54800,
    25062, 54298, 1054, 48368, 41610, 69264, 24654, 88862, 31492, 27850, 731, 200328, 31629,
    87512, 135497, 36947, 106240, 99814, 220308, 156376, 86146, 31816, 47078, 851, 69611, 8868,
    8430, 79194, 100909, 180379, 55084, 184189, 259667, 98747, 220365, 21277, 19903, 133854,
    231003, 36695, 1855, 101968, 172066, 28392, 20053, 76344, 65685, 151937, 37057, 10852, 246450,
    194439, 112970, 206292, 155635, 111368, 102772, 161621, 219287, 161654, 102217, 89968, 127795,
    110123, 13132, 78553, 11845, 132957, 47988, 27426, 31400, 192649, 214303, 203723, 55063,
    140117, 114171, 10627, 46869, 55128, 9406, 56534, 56555, 127519, 9563, 72378, 2438, 48663,
    131930, 19988, 44186, 183020, 112039, 112244, 48825, 88146, 92823, 101651, 152255, 162017,
    145641, 249854, 65854, 200769, 80014, 65918, 89316, 113266, 169664, 50339, 89377, 72475,
    102237, 190838, 21729, 109735, 135997, 56981, 189295, 100308, 57038, 28720, 112289, 3662,
    132700, 30498, 128173, 37361, 45890, 235607, 183408, 219067, 113144, 129295, 29933, 244774,
    4253, 71117, 214925, 66170, 240809, 272651, 99307, 166536, 13209, 233933, 177593, 4547,
    256474, 13469, 133405, 212048, 28984, 175462, 166889, 4935, 152728, 155766, 201832, 99546,
    165722, 249808, 273315, 162785, 186315, 116919, 249609, 275774, 249637, 39981, 160834, 237914,
    153781, 255282, 257941, 68316, 259427, 217880, 70504, 32514, 221757, 279696, 192331, 32587,
    156298, 276515, 245933, 117741, 143944, 209749, 42791, 267192, 193983, 139606]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [76154, 193362, 214865, 43513, 47251, 23906, 85505, 42409, 30345, 160876, 18790, 83670, 200052,
    46488, 106042, 68939, 54380, 71613, 71018, 44491, 71643, 111659, 113495, 113726, 19403, 83790,
    70919, 161289, 85001, 156662, 98881, 45829, 37036, 33020, 113392, 214479, 227034, 44429,
    145670, 238218, 33318, 197657, 37226, 90035, 75223, 129424, 247531, 42674, 201239, 274682,
    266804, 259155, 62569, 288981, 230681, 17121, 171288, 98148, 17395]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [26129, 68807, 47244, 85504, 204515, 78682, 107669, 83683, 73527, 189698, 83670, 7433, 83704,
    100449, 176209, 118309, 19678, 88842, 181480, 88729, 181058, 30267, 200052, 24527, 78828,
    161289, 183861, 19729, 71613, 76217, 210999, 154592, 233245, 220038, 77089, 54106, 78417,
    93805, 242267, 220474, 206551, 142591, 89082, 266379, 71221, 44491, 155542, 50389, 57070,
    43643, 113197, 70752, 47894, 98881, 41412, 161424, 69688, 135692, 45829, 109906, 1804, 140625,
    122049, 75341, 44429, 254648, 197657, 195643, 110872, 247531, 122698, 220432, 90363, 21115,
    112380, 77760, 145529, 44313, 218469, 274682, 122953, 31275, 259155, 157859, 104184, 247335,
    87974, 159680, 76740]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [193362, 35863, 47251, 68807, 26129, 85505, 42409, 204523, 30345, 18790, 214246, 83683, 46488,
    54107, 204530, 30554, 45779, 70650, 83790, 190428, 183857, 7451, 220038, 8255, 151726, 47904,
    54394, 1373, 19300, 54380, 71613, 28081, 100669, 71018, 25182, 10207, 142591, 184084, 274518,
    37226, 57070, 71643, 42837, 68937, 113495, 113726, 46838, 76584, 69025, 85001, 98881, 45829,
    140625, 37036, 169794, 214479, 44429, 254648, 71221, 44491, 238218, 56944, 96438, 92774,
    106885, 58149, 21115, 152353, 111473, 44313, 274682, 97324, 259155, 194721, 70353, 104184,
    215022, 208595, 165187, 237822, 98148, 18153, 159684]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [76154, 18330, 193362, 214865, 23906, 47251, 30345, 85504, 257092, 47244, 53775, 200052, 78828,
    46488, 76217, 19729, 71613, 161289, 219504, 89082, 220038, 111659, 19403, 156662, 71018,
    122049, 206615, 206524, 195643, 247531, 266804, 62569]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32757, 18393, 53775, 47244, 70610, 27187, 85504, 78682, 146, 68807, 41310, 7451, 35396, 107669,
    204515, 7599, 189698, 64127, 73527, 53906, 7457, 18801, 83727, 64032, 88729, 176209, 30267,
    33196, 76481, 181480, 68917, 33889, 100449, 54106, 246103, 71668, 18480, 19678, 113205, 7413,
    181058, 121845, 19202, 132571, 189636, 29731, 46838, 43751, 64649, 24480, 43643, 1961, 93805,
    64713, 18834, 24527, 220038, 193985, 135229, 19729, 79194, 105925, 19659, 273420, 47894,
    78828, 25062, 210981, 31629, 108170, 69205, 183293, 47990, 19300, 183861, 133981, 112019,
    156688, 142591, 131930, 20053, 206524, 57310, 47904, 47078, 211899, 77068, 24989, 92611,
    111659, 76260, 120805, 84731, 165940, 114171, 10627, 161424, 98747, 129088, 109906, 1804,
    164843, 74732, 173393, 42893, 266379, 200604, 20104, 222446, 200612, 88146, 149609, 2517,
    96457, 80051, 118457, 192734, 2649, 176952, 66815, 57070, 3662, 72692, 89653, 70159, 144541,
    44313, 67170, 13151, 57628, 49752, 22271, 66191, 12879, 41610, 132957, 69611, 88872, 54298,
    192649, 27850, 95987, 242267, 195579, 206551, 56534, 163785, 209880, 122049, 135860, 94899,
    46024, 48768, 166192, 101623, 49322, 109990, 84765, 56294, 152255, 87457, 163848, 206293,
    109229, 75341, 190896, 229806, 120927, 96743, 80014, 237100, 71221, 50266, 56944, 50389,
    258995, 219298, 136475, 190838, 33269, 238239, 184405, 210938, 41717, 114100, 72239, 90137,
    136083, 46155, 122698, 2837, 45890, 215674, 102482, 22162, 220432, 11649, 102950, 150526,
    136286, 13132, 112380, 22207, 76902, 293241, 59163, 166704, 290134, 31275, 256478, 278184,
    242881, 289948, 238753, 4935, 197806, 270309, 146522, 230875, 137737, 227358, 215398, 82259,
    104184, 286658, 52514, 138363, 244224, 193925, 175852, 226905, 268534, 148199, 282687, 288096,
    117741, 17548, 264482, 168206, 95879, 221948, 221952, 244017, 76740, 204235, 180162, 23848]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [23947, 27165, 18628, 43709, 203655, 63982, 35429, 76839, 181449, 100572, 233209, 88842, 71523,
    24087, 36039, 68959, 169470, 93791, 24654, 48368, 132807, 8613, 29959, 180398, 219504, 200052,
    851, 8868, 27542, 24225, 69264, 33656, 244709, 48566, 135497, 37632, 89082, 76344, 44491,
    155542, 31978, 31816, 66170, 31492, 127047, 64850, 55063, 9051, 46587, 94756, 34156, 36695,
    1841, 72378, 19988, 43224, 44230, 10852, 246450, 56266, 89939, 200769, 161654, 72475, 220308,
    132700, 183043, 109561, 24848, 235607, 184469, 77760, 281018, 133405, 285000, 178203, 247365,
    186315, 116919, 249609, 251077, 204355, 228283, 98171, 42762, 270595, 42791, 193983]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [47250, 132552, 128, 42376, 29647, 35429, 7568, 182413, 105946, 206310, 278, 105900, 18614,
    176255, 71523, 210841, 180510, 27440, 131461, 235514, 43059, 144909, 8289, 18584, 71799,
    20269, 7904, 99745, 28425, 94458, 47347, 28040, 21194, 109120, 68959, 32918, 126689, 168525,
    73745, 64850, 219504, 184090, 56201, 101423, 151927, 197468, 164317, 246450, 149629, 155542,
    3814, 47433, 24224, 8120, 8742, 100994, 614, 74864, 183943, 85006, 242831, 161961, 114009,
    135691, 189950, 74197, 89082, 43224, 112223, 173416, 184117, 20120, 184316, 50615, 11094,
    211444, 76411, 10593, 99923, 97286, 288131, 115399, 262843, 129949, 247365, 236448, 249754,
    273054, 248729, 98171, 73462, 245634, 68512]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [27165, 42376, 43709, 52, 18614, 180285, 35429, 206310, 63982, 47433, 7568, 180510, 100572,
    71523, 24087, 176255, 27440, 42837, 68959, 131461, 7904, 8613, 18584, 41388, 48364, 48368,
    235514, 135166, 180399, 28425, 11951, 66170, 210841, 21194, 71578, 32918, 134467, 100818,
    168525, 64850, 219504, 114009, 19988, 151927, 197468, 76344, 155542, 31978, 47347, 851, 20269,
    199830, 24225, 8742, 100102, 1350, 126689, 79570, 184033, 111991, 36695, 1841, 189950, 72378,
    184090, 74197, 112219, 69800, 20120, 164317, 169794, 11094, 72482, 220308, 76411, 95352,
    184469, 225410, 10593, 115399, 178203, 247365, 213489, 116919, 236448, 186848, 248729, 187042,
    98171, 73462, 193983]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [128, 27165, 29647, 18628, 35429, 64214, 76839, 182413, 105900, 176255, 18614, 181449, 233209,
    36039, 8613, 88842, 24087, 21194, 68959, 169470, 7904, 93791, 43059, 194689, 8289, 68839,
    71578, 69264, 8120, 29959, 28425, 94458, 47347, 18884, 210841, 28042, 1373, 24225, 109120,
    24654, 48368, 183943, 168525, 89082, 76344, 173416, 44491, 155542, 12823, 31816, 66170, 47433,
    20269, 27542, 1350, 74864, 8507, 64850, 85006, 9051, 219504, 37632, 43224, 44230, 10852,
    246450, 56266, 89939, 200769, 37720, 161654, 197657, 211444, 156813, 247531, 66821, 183043,
    235607, 77760, 31978, 2971, 225410, 277247, 97286, 288131, 133405, 129949, 160977, 247365,
    116919, 249609, 236448, 251077, 156241, 100048, 68512, 270595, 105806]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32757, 18393, 35863, 27165, 26129, 68807, 7451, 18790, 183190, 192580, 24159, 7457, 33196,
    70650, 64032, 180285, 27245, 203655, 7413, 204515, 24087, 43709, 7485, 214246, 71523, 18834,
    76481, 7568, 63982, 100572, 78770, 200119, 574, 109105, 36281, 107663, 76217, 19678, 100818,
    30554, 64713, 24527, 100923, 274465, 126703, 29731, 42837, 70752, 180398, 48368, 8613, 187528,
    183861, 69025, 351, 47904, 77089, 47988, 24225, 1054, 46838, 19300, 256373, 47747, 24480,
    68937, 41388, 24624, 192649, 88862, 45498, 47894, 109906, 84737, 41588, 69618, 211899, 84731,
    96165, 79570, 161424, 259667, 135692, 20497, 101348, 72378, 142591, 76195, 87645, 57070,
    111473, 86146, 66170, 199830, 31400, 113197, 114150, 25114, 114171, 242267, 56555, 55459,
    141899, 36695, 1841, 74728, 76344, 106240, 194410, 200612, 145146, 88146, 161781, 49322,
    92825, 109053, 99814, 145641, 149609, 220308, 118457, 50389, 2649, 218412, 66815, 3662,
    129057, 140736, 183408, 219059, 136673, 2941, 21115, 13132, 44313, 131753, 22271, 131447, 851,
    206398, 131427, 36410, 132805, 76260, 64979, 9051, 98881, 41412, 133224, 220474, 94756, 34156,
    195597, 55711, 140625, 19988, 135860, 46024, 222446, 9854, 184300, 109990, 50606, 56294,
    89834, 152255, 169794, 149588, 75341, 44429, 65854, 190910, 254648, 80014, 71221, 98995,
    161654, 37736, 102217, 136475, 4064, 258498, 46080, 56981, 72210, 95228, 184405, 136584,
    66821, 136083, 46153, 30498, 2837, 109561, 235607, 219837, 127271, 184469, 86143, 226747,
    50909, 31816, 66187, 277164, 290418, 25677, 128193, 32004, 99307, 191025, 132105, 233933,
    218469, 274682, 122953, 290134, 31275, 256474, 242881, 160172, 4769, 133405, 137256, 248193,
    283453, 4935, 207668, 5066, 270309, 201832, 230875, 137737, 137744, 178203, 208468, 249808,
    104184, 227797, 257292, 178864, 274852, 249595, 186315, 165187, 192027, 128414, 275774,
    284812, 239339, 237822, 259798, 291403, 285256, 167559, 241837, 192105, 217880, 91437, 62616,
    285149, 32514, 167641, 277794, 187042, 98171, 108037, 42762, 243977, 17567, 73462, 163345,
    245660, 182271, 226473, 164169, 187392, 95879, 29582, 159680, 263331, 139606, 193221, 118256]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [193362, 26150, 52, 18572, 85529, 27187, 139718, 26217, 189636, 45676, 83727, 83683, 27473,
    18628, 181449, 28081, 24027, 92657, 19202, 132934, 92409, 47493, 108076, 300, 233209, 74036,
    54394, 36296, 69132, 45779, 42423, 169470, 244709, 73745, 31485, 18884, 8038, 8255, 200328,
    100669, 31629, 200606, 120490, 8430, 54800, 27850, 79194, 211838, 184084, 214479, 37226,
    140297, 41610, 24531, 8868, 29752, 73635, 203723, 731, 33241, 171956, 220365, 134525, 45829,
    230995, 111147, 131930, 79468, 172066, 84001, 37036, 112039, 10852, 48825, 246450, 56266,
    65280, 274518, 114323, 206292, 89933, 57894, 200769, 197559, 238218, 72483, 84848, 102237,
    122151, 135997, 112289, 110872, 20942, 74155, 152353, 29933, 4253, 13152, 13209, 261144, 4547,
    165722, 194735, 247965, 281589, 278456, 249609, 39981, 153781, 257941, 68361, 209749, 18179]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [53775, 52, 47244, 70610, 35396, 78682, 27187, 30267, 64127, 176209, 189698, 181480, 68917,
    42376, 53906, 206310, 54394, 139718, 88729, 181449, 27473, 233209, 246103, 8358, 235514,
    18480, 135229, 48364, 180510, 47686, 43751, 27440, 7918, 64649, 19202, 31485, 778, 31629,
    71652, 181058, 127192, 1441, 79194, 134467, 135473, 140623, 184090, 28425, 197468, 50009,
    95352, 144541, 13151, 189636, 41610, 77068, 20269, 92611, 19729, 19392, 135166, 120805, 64850,
    33241, 75294, 165940, 66266, 184033, 163785, 2438, 209880, 173393, 74197, 164876, 20053,
    164317, 87457, 69486, 11094, 206293, 72482, 84848, 192734, 92774, 21673, 120053, 4158, 21878,
    114100, 227118, 122698, 180636, 76411, 11649, 112380, 67170, 293241, 115399, 67611, 112528,
    194735, 284112, 213489, 270674, 236448, 231125, 68361, 148199, 186848, 288096, 117741, 42291,
    23848]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [26150, 52, 41292, 27187, 26217, 139718, 18699, 233209, 108076, 18674, 18628, 83726, 206310,
    42392, 83683, 181449, 778, 24027, 24059, 92657, 19202, 69132, 42376, 18480, 43643, 47493, 300,
    54394, 47474, 43751, 53906, 71652, 54800, 1441, 8038, 31358, 225551, 244705, 100669, 189349,
    31625, 200606, 1141, 181092, 8255, 135166, 211838, 171956, 46869, 19876, 135473, 114045,
    184090, 246451, 163919, 12898, 114323, 37226, 140297, 214491, 36127, 24531, 8206, 127192,
    19392, 76584, 100994, 731, 120805, 223120, 85960, 184033, 45829, 163785, 113377, 209880,
    74197, 35533, 84001, 50009, 156714, 12037, 112069, 65280, 87457, 11094, 132664, 161620, 31895,
    50286, 72483, 84848, 102237, 12312, 150773, 4158, 21878, 110872, 20942, 28779, 74155, 102565,
    223567, 238743, 261144, 165722, 112528, 194735, 281589, 258281, 284112, 217530, 213489,
    104203, 270674, 268916, 285680, 153780, 159086, 68361, 7254, 95584, 117510, 278647, 221930,
    267766, 276107, 41101, 18179]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [23947, 53775, 26150, 47244, 35396, 78682, 85504, 189636, 27187, 30267, 83683, 189698, 68917,
    64127, 83727, 73527, 45676, 71668, 27473, 18628, 181480, 176209, 108076, 76839, 181449,
    204530, 24027, 88729, 233209, 69264, 161264, 225551, 93805, 244709, 19202, 18884, 43751,
    169470, 64649, 69132, 31629, 133981, 200604, 78828, 220038, 24531, 181058, 109886, 19729,
    79194, 67170, 41610, 132957, 54800, 54298, 73635, 731, 120805, 73745, 33241, 69688, 10662,
    45829, 2438, 131930, 122049, 44184, 10852, 48825, 246450, 56266, 112970, 206292, 72475,
    192734, 219298, 102237, 135997, 4158, 21878, 110872, 122698, 228924, 238498, 149740, 102950,
    112380, 29933, 4253, 49752, 212829, 4547, 99546, 157859, 165722, 116919, 249609, 268534,
    117741, 209749, 42791]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [32757, 214865, 18393, 26150, 23947, 47244, 53775, 27165, 128, 78682, 85504, 45676, 204515,
    203655, 73527, 64036, 107669, 182413, 83727, 189636, 30267, 7451, 189698, 7433, 18628, 88729,
    7413, 33196, 64127, 181449, 76481, 35429, 100572, 106063, 233209, 76839, 36039, 176209,
    161264, 246103, 24087, 100449, 181480, 64214, 78417, 266, 18801, 161289, 71668, 24254, 169470,
    192649, 100909, 131395, 8091, 105925, 88842, 29959, 76217, 93805, 200052, 24527, 48368, 88090,
    8613, 64649, 210999, 43643, 220038, 27540, 181058, 54298, 31492, 19729, 27490, 47894, 219504,
    18884, 118309, 1961, 69264, 25062, 30417, 73745, 31629, 142591, 47078, 8868, 8430, 54800,
    87351, 24654, 76260, 19300, 8507, 55063, 9051, 165940, 154592, 10627, 259667, 98747, 206551,
    21277, 135497, 36947, 2438, 131930, 89082, 43224, 101558, 10852, 152255, 99814, 33061, 200769,
    71221, 44491, 161654, 155542, 80051, 156376, 219298, 2837, 110123, 78828, 47904, 41610,
    132957, 877, 47988, 24225, 27850, 79194, 211230, 55084, 95987, 69688, 242310, 9406, 56534,
    199400, 56555, 34156, 140625, 87620, 19988, 122049, 172066, 206615, 34319, 44184, 20053,
    44230, 20104, 206524, 48825, 101651, 56266, 56812, 194439, 125921, 199596, 112970, 56339,
    155635, 89939, 229806, 254648, 102772, 169664, 197657, 89377, 72475, 73816, 195643, 190838,
    102298, 101708, 215163, 80496, 127795, 142659, 33269, 156813, 238239, 247531, 57070, 3662,
    2855, 45890, 235607, 89653, 50498, 112380, 110200, 77760, 20220, 31978, 31816, 66170, 49752,
    22271, 12879, 272651, 13209, 233933, 277247, 191115, 31275, 13469, 281018, 133405, 28984,
    4935, 285000, 288009, 257508, 129949, 155766, 146522, 281086, 157859, 67597, 146612, 178203,
    67611, 273315, 104184, 169031, 126311, 147618, 116919, 249609, 127682, 259427, 247335, 62569,
    268536, 100048, 221757, 253464, 254174, 117741, 228283, 98171]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [76154, 18330, 131358, 23906, 27406, 24027, 100503, 212312, 257092, 30345, 18834, 43165, 108076,
    109872, 71613, 73635, 65685, 69544, 47467, 24531, 106157, 118398, 140117, 114171, 31951,
    133862, 78553, 175462, 160977, 277862, 148245, 255333, 165123]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [70610, 68807, 105835, 27187, 35396, 83704, 29647, 7643, 68839, 100994, 132571, 7457, 28042,
    92611, 68959, 8120, 19202, 183861, 48566, 28153, 94458, 18834, 154496, 19678, 1373, 109120,
    210981, 70768, 114171, 161496, 195579, 1804, 163785, 200753, 2517, 75341, 80383, 211444,
    66815, 24848, 72692, 57310, 102482, 22162, 21124, 2971, 160977, 227358, 247365, 277862,
    148245, 276939]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [18330, 70610, 68807, 27187, 27406, 100503, 35396, 7599, 200236, 83704, 71523, 108076, 183861,
    18572, 7457, 63982, 71613, 73635, 19202, 132571, 65685, 18834, 19678, 126703, 210981, 118398,
    140117, 114171, 1804, 266379, 109990, 28473, 56294, 211444, 66815, 132700, 109561, 57310,
    259155, 227358, 247365, 165123]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [76154, 18330, 70610, 131358, 100503, 212312, 257092, 83704, 68839, 43594, 108076, 68959, 71613,
    65029, 65685, 74657, 47467, 28042, 27311, 70768, 118398, 140117, 28473, 31951, 133862, 2971,
    22463, 160977, 35083, 277862, 148245, 165123]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,7,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,5,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,7,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,5,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,3,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,3,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,1,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,3,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,1,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,1,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,7,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,5,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,7,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,5,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,3,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,3,7) (0,1,1) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,1,5) (0,1,1) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,3,5) (0,1,1) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,1,7) (0,1,1) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,1,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (5,2,5) (2,1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-1,-1) (0,1,1) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-3,-3) (0,1,1) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-1,-3) (0,1,1) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-3,-1) (0,1,1) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,-1,-1) (0,1,1) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-5,-5) (0,1,1) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-7,-7) (0,1,1) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-5,-7) (0,1,1) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-7,-5) (0,1,1) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,-3,-3) (0,1,1) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-1,-5) (0,1,1) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-3,-7) (0,1,1) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-1,-7) (0,1,1) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-3,-5) (0,1,1) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,-1,-3) (0,1,1) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-5,-1) (0,1,1) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-7,-3) (0,1,1) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-5,-3) (0,1,1) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-7,-1) (0,1,1) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,-3,-1) (0,1,1) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (5,2,5) (2,-1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,7,-1) (0,1,1) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,5,-3) (0,1,1) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,7,-3) (0,1,1) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,5,-1) (0,1,1) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,3,-1) (0,1,1) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,3,-5) (0,1,1) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,1,-7) (0,1,1) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,3,-7) (0,1,1) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,1,-5) (0,1,1) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,1,-3) (0,1,1) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,7,-5) (0,1,1) R10.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,5,-7) (0,1,1) R10.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,7,-7) (0,1,1) R10.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,5,-5) (0,1,1) R10.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,3,-3) (0,1,1) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,3,-1) (0,1,1) R10.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,1,-3) (0,1,1) R10.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,3,-3) (0,1,1) R10.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,1,-1) (0,1,1) R10.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,1,-1) (0,1,1) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (5,2,5) (2,1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-1,7) (0,1,1) R10.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-3,5) (0,1,1) R10.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-1,5) (0,1,1) R10.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-3,7) (0,1,1) R10.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,-1,3) (0,1,1) R10.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-5,3) (0,1,1) R10.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-7,1) (0,1,1) R10.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-5,1) (0,1,1) R10.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-7,3) (0,1,1) R10.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,-3,1) (0,1,1) R10.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-1,3) (0,1,1) R10.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-3,1) (0,1,1) R10.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-1,1) (0,1,1) R10.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-3,3) (0,1,1) R10.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,-1,1) (0,1,1) R10.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-5,7) (0,1,1) R10.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-7,5) (0,1,1) R10.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-5,5) (0,1,1) R10.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (5,2,5) (8,-7,7) (0,1,1) R10.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (5,2,5) (4,-3,3) (0,1,1) R10.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (5,2,5) (2,-1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,0,0) (0,1,1) R10.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (5,2,5) (1,0,0) (0,1,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo5.R10.PosX

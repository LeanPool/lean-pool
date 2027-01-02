/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R03Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R03.NegX
/-- Packed bitset 0 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask0 : Nat := sunMask% [
  "99ff99ddffdd99ff9fdbffffddffddf9ff99ffffdd99ffb999ffb9fdfffdffffff99ff9df9ffbbfbffbb9f",
  "ff99fbffbb99ffbf9fff9b91df51999f9f913f1391ffffdd5f5dbbbfbbf9bf99911f31911fb1f3fff3ffff",
  "ff999f9fd11f33ffffffd91f1591ff35f15f1ddd5fd7ffffff9b9fbdffffff911fffd5ff55fddfddffffff",
  "999f31ffffffd9fff9ffffff999f9f911f33fd5f5f993f11939f31915f15991f91d19f53d11f55df3fd3d1",
  "5fffd55f55d99fd9f33f77f11f71d1fff1f1fff1ffffffdf9fddd11f73f99fd9d91f51d5df7fd15f55d91f",
  "d1919f91959f15d57f57ffffffd55f55d99f99f13f51d55f75ffffffd3fff1ffffffb9df9d911f33ffbf33",
  "991f11919f3191df1d9f1f91d5df55911f15913f1b999fffd55f55999f99f13f39b11f31911fb1d9fff9ff",
  "ffff99df9d911f33f11f13dd5f5fb1bfb9b37f37999f99d5df55d55f55d57f57dddfffd55f55ffffffff7f",
  "d5d55f75d5fff5d5g16/d55ff7f55f55ddff55d5df75dddfdddd7fd59fdff1df5ff59f7ff39f5fffdf5ff5",
  "9fdff9ff7ff3df5ff3bf7ff3dffff1ffffff9ffffd9f5ffbff5ff1bf7ff39fdff19f5ff59f5ff1d5dfdfdf",
  "7f5ff1ff9fffffffd55f5f9ddf9ff17f1f95df3f955fbg13/99df9f91df3ff57f5fdf5f5f93dfff9f5f1f9",
  "97fbf9ffff19fff159fff139g11/bfff9bffff119fff31bfffb1g12/9fff9d9fff3bffffffbfff319fff31",
  "9ffff59fff91fffffff11f15b77f13fffffff75f55b9bf99f33f33b11f31b33fb3f1fff1ffffffb99f9db1",
  "1f33f33f33bb3f37b1ff31b1df15b91f9195bf1191bf159f3ff3913fffd57f5599bfb9f13f1393ffb9993f",
  "b3f3fff3ffffff9bbffdfffffff93f11993f1191bfb1917f55993fd1bbbff3f91ff599bff3f91fffff7ff7",
  "fffffff93ff1991fff9f9ffdd9fff1ffffff999fff991ff3ffffff991ff3999ff1bf7ff7991fff93ff9391",
  "ff1791ff1791fffff7ff7799fffbf9fffbb7ff3391ffb3g12/99ff9fd1ff33f1ff93fdff77f9ffbbf1ff17",
  "99ff93999f9bb99f9d99bf9b9f9fffdddfddfbbfbbfdffdd99ffb9bbbfbfd9fff9ffffff99ff9d9ffffbff",
  "ffff999f999f9fb9ffffffb99f99d19f91951f15d57f57bf3fffdddfddbbbfbbfd7f55f3ff3bffffffd1ff",
  "f1fffffff9fffd999fbff11f15bd1f91919f73915f15f91f9fb3bfff911fff913fff931ffff7ffff999fff",
  "f13ffff77fff991fffd1g10/b99fff951ffff33fff991fffb3bfff91ffff991ffff19ff5d1ffff913ff791",
  "1fffd55ff5ffffffffbfff995ff7df5ff7f1fff5ffffffbbbfff91fff7f3fff7d9fff5df9ff5915ff5991f",
  "ffd1ff51d11f5dd93f53f3bffff77f77d99fdff93f51fffffff73ff3g12/d99fddfffffff11f51d91f59f1",
  "9f71f9dfdfdb1fd19b9f53df5f579b3f539b1fffffffffdf9fdbfb7f53df5f779b1ff7g13/b9fdfdf5f77f",
  "b1f539b9fdf9b9f73df5fd79b1fd3b19ff991ff75d9ff33911fffd57f77999ff9f13f3591ff35911ff5d1f",
  "ff1ffffffbf9fbd913ffff1ff31bb3f33919fb191fff599ffb1d5df57f5df57d57f57d55fffd55f5fdddff",
  "ff5ff77d55f77ffffffd5g10/ddffdfdddffff55fd7dddfdfd5df77f55f57dddfd7d59f59911f55917f5bf",
  "99fffd55f55d9bfd9ff3f55ffffff911ff5d5fffdg19/11f53ff3f73d19f71915ff5993fd199bf75913f35",
  "993f33d57fffd77f75ffffffff7f39b1bf71913fb1dg11/9dbfbd913f33f1ff3199bfb9b9bfb9f17f35dd7",
  "ff5"]

/-- Packed bitset 1 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask1 : Nat := sunMask% [
  "99ff99ddffdd99ff9fdbffffddffddf9ff99ffffdd99ffb999ffb9fdfffdffffff99ff9df9ffbbfbffbb9f",
  "ff99fbffbb99ffbf9fff9b91df51999f9f913f1391ffffd55f5dbbbfbbf9bf99911f31911fb1f3fff3ffff",
  "ff999f9fd11f33ffffffd91f1591ff35f15f1ddd5fd7ffffff9b9fbdffffff911fffd5ff55fddfddffffff",
  "911f31ffffffd9fff9ffffff999f9f911f33f55f5f993f11939f31915f15991f91d19f53d11f55df3f53d1",
  "5fffd55f55d99fd9f33f77f11f71d1fff1f1fff1ffffffdf9fddd11f73f99fd9d91f51d5df7fd15f55d91f",
  "d1919f11951f15d57f57ffffffd55f55d99f99f13f51d55f75ffffffd3fff1ffffffb9df9d911f33ff3f33",
  "991f11919f31915f1d9f1f91d5df55911f15913f13999fffd55f55999f99f13f39b11f31911fb1d9fff9ff",
  "ffff99df9d911f33f11f13dd5f5fb1bf39b37f37999f99d5df55d55f55d57f57dddfffd55f55ffffffff7f",
  "55d55f75d5fff5d5g16/d55ff7f55f55ddff55d5df75dddfdddd7fd59fdff1df5ff59f7ff39f5fffdf5ff5",
  "9fdff9ff7ff3df5ff3bf7ff3dffff1ffffff9ffffd9f5ffbff5ff1bf7ff39fdff19f5ff59f5ff1d5df5fdf",
  "7f5ff1ff1fffffffd55f5f9ddf9ff17f1f955f3f955fbg13/99df9f915f3ff57f5fdf5f5f93dfff9f5f1f9",
  "97fbf9ffff19fff159fff139g11/bfff9bffff119fff31bfffb1g12/9fff9d9fff3bffffffbfff319fff31",
  "9ffff59fff91fffffff11f15b77f13fffffff75f55b9bf99f33f33b11f31b33fb3f1fff1ffffffb99f9db1",
  "1f33f33f33bb3f37b1ff31b15f15b91f9195bf11913f159f3ff3913fffd57f5599bfb9f13f1393ff39913f",
  "b3f3fff3ffffff9bbffdfffffff13f11993f1191bf31917f55993fd1bbbff3f91ff5993ff3f91fffff7ff7",
  "fffffff93ff1991fff9f9ffdd9fff1ffffff999fff991ff3ffffff991ff3999ff1bf7ff7991fff93ff1391",
  "ff1791ff1791fffff7ff7799fffbf9fffbb7ff3391ffb3g12/99ff9fd1ff33f1ff13fdff77f9ffbbf1ff17",
  "99ff93999f9bb99f9d99bf9b9f9fffdddfddfbbfbbfdffdd99ffb9bbbfbfd9fff9ffffff99ff9d9ffffbff",
  "ffff999f999f9fb9ffffffb99f99d19f11951f15d57f57bf3fffdddfddbbbfbbf57f55f3ff3bffffffd1ff",
  "f1fffffff9fffd999fbff11f15bd1f11919f73915f15f91f9fb3bfff911fff913fff931ffff77fff999fff",
  "f13ffff77fff911fffd1g10/b99fff951ffff33fff991fffb3bfff91ffff991ffff19ff5d1ffff913ff791",
  "1fffd55ff5ffffffffbfff915ff7df5ff7f1fff5ffffffbbbfff91fff7f3fff7d9fff5df9ff5915ff5991f",
  "ffd1ff51d11f55d13f53f33ffff77f77d99fdff13f51fffffff73ff3g12/d99fddfffffff11f51d91f59f1",
  "9f71f9dfdfdb1fd19b9f53df5f579b3f539b1fffffffffdf9fdbfb7f53df5f779b1ff7g13/b9fdfdf5f77f",
  "b1f539b9fdf9b9f73df5f579b1fd3b19ff191ff75d1ff33911fffd57f77999ff9f13f3591ff35911ff5d1f",
  "ff1ffffffbf9fbd913ffff1ff31bb3f33919f31917ff599ffb1d5df57f55f57d57f57d55fffd55f5fdddff",
  "ff57f77d55f77ffffffd5g10/ddffdfdddffff55f57dddfdfd5df77f55f57dd5fd7d59f51911f55917f53f",
  "99fffd55f55d9bfd9ff3f55ffffff911ff5d5fffdg19/11f53ff3f73d19f71915ff5993fd191bf75913f35",
  "913f33d57fffd77f75ffffffff7f39b13f71913fb1dg11/9dbfbd913f33f1ff3199bfb9b9bfb9f17f35dd7",
  "ff5"]

/-- Packed bitset 2 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask2 : Nat := sunMask% [
  "fffffffdaf88afafaacdaff8ffaf88bfffc88faf88fdffcaafafaaffffffafaffecfefcccdefcfffbfaf9d",
  "afc8adaf8f8dafa8g13/87108ffffff23b3affe3148babd89203508g12/603128647f4f66754ee47d4fa8b",
  "98feffdcc203f68fcb9a8g13/2222a3bf22a90a30cfa2018fffffff0f00899aa8a33a22a5f202810a00ff4",
  "644c567c5f98af8fffffff302f5854e46cg13/2232f22222a22a32afa23aaffffffa2222af3fb2aa2232af",
  "aaaaa32222e66f66e667e6faaeaaf222a2a22222a22f22ag13/430ffa632fffffffffab9ff9fbffc8132fd",
  "993afefb3fffc8f0ff80b0fccc7ffcc47fffc8b8ffa070fcf030fc80b0g128/22226a28e308fa2008baa9f",
  "8a8f888f5fe5e23222a60202821200c74644c6f6c4fffffff202008203018a8a8a8g13/9aaf9f766fef3e3",
  "affb262afffffff52a28f13b3bf3f33bf17b3bff32fdf5777df56efffffffff1222cf92229f1a2a8g13/1f",
  "f4e77f6fe11f30afbf00a9ff98f99f98a31fa0af3f22a51fffa19f00effffff55fc4fb9fa8f55ff4eb1f04",
  "a19f02eg13/865c9aaebea57f7ddfae9c8baefea0265c8056bcaffffff6663fa0865dc577dfdffffff88e9",
  "cf0061c86a63ea00e1e8g121/0600926322a00e7f8faa2099af988f4a008ffffff666f6f4020f8a8f88c4c",
  "644cf46c4faaaaaf0020f9ffffff88a8a8g13/02f28622f2a4fe76cfaf02fffffff22222a112a2f22222e4",
  "022284464fc44646c446effffffff00f0a8246068f2a22ag13/cae88aeeaaafcaf8cffaa8f9fbb99ffffff",
  "8dea8fbeaaaeffffff8faa8cccfeccfeeeefceefcf8caa88acaa8faeaaaag13/a2818222a3afffffffa281",
  "8ffa99a422818f32a1a222f3a4238f8f2281e466d5d4e6c5fceedff02f81f22289f02a838g13/4644c7666",
  "6e75e74cffe66edffdcf54644c556e5e77777f5c646c54644cffffff546c4ffeefef54f44c74644cg19/8a",
  "cc822a66a00f74cfa24c8baadc80026ff032e4a2a266acf24680024fc6cf44cdceccfaaaeef00244ff0244",
  "980a468g18/33333b3aa32efa24089aa98844644cc16a2a22222bc8aca840f00c4464ccc4fc4ff8a89f517",
  "11f2ff00860a128g126/aaafaf88ab88faa988faabaaffffffcdefcebbbfbbcca9a89aa98ccfffcccffdcf",
  "99b99faaaffaecedcc98ada9g14/a98f2f232b3faf09ff315fbfa9893f233f2f2b0bff232f6fe56d2f210d",
  "6ff54d6f6d4fafed8f3f230dffab892fa129g13/56ff8262f2f04af08ff2f089eaf88042f08f5ff0a262f2",
  "a542f6a042f2c646f4c557f5f8faf8f262f2a24ff080faf3cg13/5775d33333b11bb1ffb333bdbbb99f133",
  "19133b1b33373f513f39ffffff55775d55ff7fddffdf1f331931331991b339g13/22f08666f6f00af0afab",
  "faa9aaf98002f09113f1b22ff2a413f38f02f4c4ffffcccefff99ff9f8aafa821af081fff39ffffff"]

/-- Packed bitset 3 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask3 : Nat := sunMask% [
  "fffffffdaf88afafaa8daff8ffaf889fff888faf88fdff8aafafaaffffffafaffecfefcccdefcfffbfaf9d",
  "af88adaf8f8dafa8g13/03108ffffff23b32ffa3108bab989203108g12/603128647f4f66754e647d4fa8b",
  "98feffdcc203f28f8b9a8g13/2222a33f22a10a308fa2018fffffff0f00899aa8a33222a5f202810200ff4",
  "644c567c5f98af8fffffff302f1854e46cg13/2232f22222a22a32afa232affffff22222af3fb2a22232af",
  "aaaaa32222e66f66e667e6faaaaaf22222a22222a22f22ag13/030ffa232fffffffffab9ff9fbffc8132fd",
  "913afef33fffc0f0ff8030fcc47ffcc47fff88b8ff8030fcf030fc80b0g128/22222a20a308fa2008baa9f",
  "8a8f888f5fe5e23222a60202821200c74644c6f6c4fffffff202008203018a8a8a8g13/9aaf9f766fef3a3",
  "2ffb222afffffff12228f13b3bf3f33bf1333bff32fdf5777df56efffffffff12228f12229f1a228g13/1f",
  "f0a77f6fe11f30afbf00a9ff98b99f98a11fa0af3f22a51fffa11f00effffff55fc4f99fa8f55ff4e31f00",
  "a11f02ag13/061c9aaebea55f7ddfae9c8baefea0061c8016bcaffffff6263fa0061dc5775fdffffff88e9",
  "cf0061c82263ea00e1e8g121/0200922322a00a3f8fa22099af988f02008ffffff666f6f4020f888f88c44",
  "644cf46c4faaaaaf0020f9ffffff88a8a8g13/02f28222f2a4fe76cfaf02fffffff22222a112a2f22222a4",
  "022284464fc44646c446effffffff00f028202028f2a22ag13/caa88aeaaaafcaf88ffaa8f9fbb99ffffff",
  "8daa8fbeaaaaffffff8faa8cccfeccfeeeefceefcf8caa88acaa8faeaaaag13/22818222a3afffffffa281",
  "8ffa99a022818f32a1a222f3a4238f8f2281e466d5d466c5fceedff02f81f22281f02a838g13/4644c7666",
  "6e55e74cff666edffdcf54644c556e5e77777f54646c54644cffffff546c4ffeefef54f44c74644cg19/8a",
  "cc822266a00f748fa24489aadc80026ff012e4a22266a4f24680024fc44f44cdceccfaaaeef00244ff0244",
  "900a468g18/33333b32a32afa20089aa98844644c012a2a22222bc8a8a800f00c44644c44fc4ff8a89f113",
  "11f2ff00800a128g126/aaabaf88ab88faa988baabaaffffffcdefcebbbfbbc8a9a89aa98ccfffcccffdcf",
  "99b99faaabfaecedcc98a9a9g14/a98f2f232b3fa309ff311fbfa9893f233b2f2b0bff232f6f656d2f210d",
  "6ff54d6f6d4fafa98f3f2309ffab892fa129g13/52ff8262f2f04af08ff2f089eaf88042f08f5ff0a262f2",
  "a542f2a042f2c446f4c557f5f8faf8f262f2a24ff080faf38g13/5775d33333b11b31ffb333b9bbb99f133",
  "19113b1b33333b513f39ffffff55775d55ff7fddffdf1f331931331911b339g13/02f08666f6f00af0afab",
  "faa9aaf98002f09113f1b22ff2a413f38f02f0c4ffffcccefff99ff9f8aafa8212f081fbf39ffffff"]

/-- Packed bitset 4 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask4 : Nat := sunMask% [
  "g16/bg35/aeg16/cg18/efdffcg22/b2efffffffff3g17/588g15/76cffff4ffff55efffd4ffff99ffffdf",
  "cffff6cfffbeag15/b3bfbff3bf1f3g17/7fbfbfbdbf3f33bfffb3ffff99ff5f5fff7fd5fffffbffffffff",
  "1ff5bf7f77g16/bbff3ff2af3g19/7aafbfbeaf3fb2afbfbbafff7eef7f77ff7ff6ffffbaffffffff7ff6e",
  "f3f36ag19/7g33/efffffffffbfff3fbfefffffef7fffffffbfffffffff3fffff3fbg129/7ff6eg21/dccf",
  "ffffff7f7eef7f7ecf7f55dfffffffffdcg14/7fd7dffffeeg15/bf9f7fffef3f3g19/8fbfbfbf3fb3bf1f",
  "b3bfff3fdf5ff7df5g13/3fcfffffff3f3fag16/4ffffffff9fbg18/8ffffbeff3f32ff3fffff9f3ffffff",
  "fff5ffffffffcg16/36g17/c9fbffeafff7g18/c8fffbdbfffffffffbfafbf5fcf7fdg11/beffff1f8fffb",
  "eag129/bfbg28/bbg10/6ffffffefffbbfffff6effff6ffffbeffffbfbfffffffffbfag16/b8ffffaafff7",
  "g23/beff7f3aef5f3a8fffffcf5fdeff5g13/9faf5fbf8fffbeag52/cfffffeeg10/ccfdffccffffefffff",
  "cffffffcfdffcfffffeg16/bf8f3fffag23/cfbfffaf3fffafffffff3f9fff7fdfdfffdg11/9fff3f9fff3",
  "fbg25/eg21/5cfffffdef7f77ffdf76cg15/d6fffffeffff5fdfdfddg23/caffff6af5f7g24/cefff76fff",
  "f77af7f5fefff77efdfdcfffffeffff5fff5ffcbf7f7fag19/bffbg23/cg11/eff9ffaff9ff8effffccfdf",
  "fcg17/8cfbffeeg127/bffeff9g26/cefbfffbffffe9fbffcfffffccffffcfffffdffffffefdffcdffffeg",
  "16/b9g29/bfffffdbfffb3g10/99dfff5ddfffffffffd9ffff3fdfffb99fff37bg17/ag29/afffffefffff",
  "afdfffafffffcfdfffcfdg15/afdfff8fffffeg17/df3fffbf9fbg23/bfbf7f7fff5fff9fffffff5fffdfd",
  "g13/bf9f9fbf9f7f7g18/afffffeffdg20/9bfffffbfbffaaffffbef9ffcffffffefdfffffdff9ffffffef",
  "9ff8afffffbffffff"]

/-- Packed bitset 5 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask5 : Nat := sunMask% [
  "g16/bg101/7g28/5f9g28/7ffffd5ffff9fffffdfdfffffffffbfbg19/bff3bf7f3g21/bfbdbf7f77fffff",
  "bffffffff5f7fff7ff7fffffbffffffff3ff7bf7ff7g23/7g35/7g10/7fff7f77g20/7ff7ff7ff7g106/bg",
  "243/3f3g21/bfffff7ff7ff9ffbffff3fff5ff7ff5g13/bfffffffffbfbg18/5ffffffffbfbg23/bfff7f7",
  "7ffbfffffff3g35/bg19/bfbfffbfff7g19/bfffffbg13/bfffff7g21/bg189/bffffff7fffff7ffffbfff",
  "ffbfbfffffffffbfbg16/b9fffffbfff7g23/bfff7f7fffdffb9fffffff5fdg84/dg20/dfffdg17/dg29/9",
  "g29/dfbfffbg13/3fffff7fffdg19/3fbfffffbg47/5ffffffdff7f77ffdfffdg15/d7g47/7bg34/7g23/d",
  "g18/bfffffbg77/dg157/bg47/bg93/bg21/5fdfffffffffdfffffbfffffbfbfffbfbg79/dg45/dfbfffbf",
  "bg25/bfbf7f7g15/5fffffdg15/dfbfbfbf7g20/bg36/bg13/bg11/dg27/bffffff"]

/-- Packed bitset 6 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask6 : Nat := sunMask% [
  "g16/bg35/eeg16/eg18/efdffcg23/ag29/89g28/7fffff6g12/dffff6dfffffbg22/bbf5g23/bffdbf7ff",
  "ffffffbffffffff5fffff7g17/1fffbg167/eg184/eeg22/effffffff7fffef7ffeeffff7g26/7ff7fffff",
  "eg26/7g23/bfffff7fffff9g11/5ff7ff5g23/bg20/4ffffffff9g20/affffffff7ffeffffffff9g38/eg1",
  "7/cbfbffeag22/d9ffffdbg41/8g137/bg28/bbg34/7g12/bg11/bg17/9fffffag28/effffffff5fff9fff",
  "ffcf5ffeg24/dg58/cfffffeeg10/cefdffcfffffefffffeffffffefdffcfffffeg155/cfffffdefffffff",
  "dff6cg16/6fffffeffffffffdffdg29/eag47/effff7eg10/eg11/cffffffag58/effbffaffbffdffffffc",
  "g22/bdfbffeeg127/bg32/eeg13/bffeg11/eg12/efdffedg77/dg29/9fffffbg61/dg17/dg45/dfbfffbf",
  "9g27/bg11/bfffffffdfffffdg17/9fff9g22/afffffeffdg27/bffffeeffffbff9g11/dfffffdffbfffff",
  "feg11/bffffff"]

/-- Packed bitset 7 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask7 : Nat := sunMask% [
  "g14/bfbg23/bg11/bg27/bfbg17/bg44/9bdb9g34/7fbdb99ffffdddfffffffffbbbg124/7ffbbb3bf7ff7",
  "g13/bbbbbbffffffbbbbbbg19/7ff7g13/b3bb3bf3ff7bg90/bg14/bg129/bfbfbg19/bfbbfffffffbbbbb",
  "bg36/bbbbbbfbfbbbg27/7g15/5bbfff3fffff3f3bg20/5g13/bfffffffffbf3g18/5fffffffdg18/dffff",
  "b7fbfbg28/7ffdffdfffffdfbffffbg22/dffbfbffdff7g21/7fbg32/bffbffbffffffffbg138/7ffff7g1",
  "6/bfbg35/5fbfbfbg18/bg14/bff9ffbffbdff7g14/b3bbbbb3bbffb3b3bg65/ddg66/dfffdffffffdg26/",
  "bf5bffff7g22/dfdf3fffbffbfbbg18/dfff5g13/b3fbfffffb3bg130/7bdg23/bfbffbg30/bfbg11/bffb",
  "fffffbg27/77g14/7fdfdf7fffff7g23/7fdfffffdfffffdffffff7ff7f7g129/bbg57/dfffff9bbfffbff",
  "ffbg40/7g52/d5fbffddfbffbfffffbfbfff37g26/7g17/5g11/7g23/5g17/7g27/dfbfbfbdg18/3fbf9ff",
  "ffffb3f7g20/d5g15/dfbfbfbf3f3fbg16/dbffff7fffff7g26/bffbbg19/dg14/bbffbf3bffff3fffffff"]

/-- Packed bitset 8 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask8 : Nat := sunMask% [
  "g16/bg35/bg27/bfbg17/bg45/bdf9g39/9fffffdfdfffffffffbg126/7fffff7fffff7g74/7ff7g106/bg",
  "165/bfbbbg43/bfbbbg27/7g15/5bffff3fffff3f3bg20/5g13/bfffffffffbfbg18/5g26/dfffff7fbg30",
  "/7ffdffdg35/dffbfffffff7g21/7g210/bg37/7fffffbg18/bg14/bff9ffbffbfff7g21/7bbfff7b3bg13",
  "7/dffffffdg29/bg27/dfdf3fffbffbffbg37/3fbfffffbfbg130/7bg26/bffbg32/bg11/bffbfffffbg28",
  "/7g20/7fffff7g23/7g20/7g134/bbg65/bg102/dfffffdfffffbfffffbfbfffbg27/7g17/5g11/7g23/5g",
  "17/7g27/dfbfffbg19/7fff9fffffff3f7g21/5g17/bfbfbf7g21/bffff7fffff7g26/bffbbg19/dg15/bf",
  "fbf3bg12/"]

/-- Packed bitset 9 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask9 : Nat := sunMask% [
  "g100/bg44/9g41/dg19/bg126/7g11/7g14/bg10/bbbbbbg36/bbbbbbf3ff7g91/bg14/bg153/bg10/bbbb",
  "bbg36/bbbbbbg49/5fffff7fffff7fbbg20/5g13/bg11/bg18/5g26/dffffbffbfbg28/7ffdffdfffffdfb",
  "ffffbg22/dffbffffdg24/7fbg35/bffbffffffffbg138/7g59/5fffffbg18/bg14/bffbffbfffdg17/b3f",
  "fffb3bbffbbbfbg65/dg67/dfffdg35/5bffff7g26/3fffbffbffbg18/dg17/bbfbg138/7bdg23/bg58/bg",
  "43/7fffff7fffff7g23/7g156/bg57/dg11/bffffbg93/dfffffdfffffbfffffffbfffbg45/5g11/7g23/5",
  "g71/bg10/bbg23/dg17/bfbfbfbfbg19/bffff7fffff7g26/bffbbg19/dg14/bbffbf3bg12/"]

/-- Packed bitset 10 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask10 : Nat := sunMask% [
  "g14/bfbg83/bg44/bg43/bfffffdg11/bg126/7g11/7g13/bffbffffffffbbbbbbg36/bbbbbbf3ff7bg105",
  "/bg133/bg19/bfbffffffffbbbbbbg36/bbbbbbg49/5fbfff7fffffff7g21/5g25/bg18/5fffffffdg18/d",
  "ffffbffbfbg28/7ffdffdfffffffbffffbg22/dffbffffdg65/bg147/7g59/5g24/bg14/bffbffbfffdg23",
  "/b3bbffbbb3bg137/dg33/bffbg35/bffbffbg36/bffbfffffbfbg130/7bdg23/bfbffbg44/bffffffffbg",
  "236/bg69/bffffbg40/7g52/dffffffdffffbfffffffbg49/5g11/7g23/5g52/dg18/bfbffffffffbg24/d",
  "g17/bfbfbg22/dbg10/7g26/bffbbg19/dg18/bf3bg12/"]

/-- Packed bitset 11 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask11 : Nat := sunMask% [
  "g40/bg11/bg47/bg48/9g59/bg124/7fffff7fffff7g50/7ff7g14/7fffff7ff7g91/bg14/bg156/bfffff",
  "ffbbfbbbg43/bfbbbg27/7g15/5fffff3fffff3f3bg20/5g13/bfffffffffbf3g18/5g26/dffffb7fbg30/",
  "7g13/bg27/dffbffffdff7g21/7fbg32/bffbffbffffffffbg162/bg35/dfbfffbg18/bg17/9fffffbg24/",
  "bffbffb3f3bg66/dg66/dg39/5bffff7g24/df3fffbffffbbg18/dfff7g13/b3fbg138/7bdg23/bg52/bff",
  "fffbg28/7g14/7fffff7fffff7g23/7g20/7ff7g131/bg58/dfffff9fffffbg98/dffbffdffbffbfffffff",
  "bfff3g27/7g17/5g35/5g17/7g53/7fffbffffffb3f7g21/5g17/bfbfbfff3fbg17/bffff7fffff7g26/bf",
  "fbbg19/dg15/bffff3bffff3fffffff"]

/-- Packed bitset 12 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask12 : Nat := sunMask% [
  "ffffffffbf9dffbfbg18/dfffffdg38/bfbg36/dg21/dfdffbdf9g17/dg20/b9fffffdfdfffffffff9fdg1",
  "4/bfbbfbffbbdfffddg13/dfbf9bbbbbbfbbbffdfbbbdffbbg16/bfbfffffffbbbffffdg18/bfbffbbfbbg",
  "18/bfbbfbfbfbbbbbbbbbfbfbbbg30/bbbbbbg42/bg68/bg131/bfbg13/bfbfbbbfbfbffffffbbbbbbfbfb",
  "bbbbbbg26/bbbbbbfbfbfbg14/bg28/dbbfffbbbfffbfbbff9fbbfffbbfffffffffdg12/bbfffffffffbfb",
  "g18/dfffffffdg11/9fffdffdffffbffbbbfbfbbbf9fffffffbg15/dg10/bbfbfbf9g20/dbfbfffbdfffdf",
  "ffffffbbfffbfbfffbfffffbg11/bfbg22/bffffbfffffbd9fffbg144/bbfbbbffbg16/bbbffbbfbg20/bf",
  "fbfbfffffffbfbfbg14/bfb9ffbfbg25/bbbbbfbbbbbfd9fbb9g82/ddg46/dffffffdg26/bff9g20/b9fbf",
  "ffffdfffbfbffbffbdffffdfffbg17/dffbff9ffbffbffdff9f9g16/ddg10/ddffffffdfffdffffffdg13/",
  "dfffdg62/bffbdfffdfffffffbbfffbffffffbfbffbg25/dffffffbg10/bbffbdffffbg235/bbfffdffffd",
  "g11/bg12/bbbffbffbffffbg17/dbfffbfbfffffffffdffffdg16/bg11/dfffffffbff99dbffbfffffbbbf",
  "ffbbg22/dffffff9ffffbfffffbbbg35/dg13/dg35/dffffffffdg18/dg17/dfbbbbbdfffdffffffffbbf9",
  "9fbbbf9bfbbbbffffffddbfbg23/dfbfbff9bbbbbbddfffdg16/9bg10/dffffffffbff9ffffffffbbffbfb",
  "ffbbf9bfbbg13/dg12/bffbfbbfbbg12/"]

/-- Packed bitset 13 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask13 : Nat := sunMask% [
  "g14/bfbg63/bfbg105/bbfffffdg138/bg28/bfffbfbfbbbbbbbg36/bbbbbbg111/bg133/bg19/bfbfffff",
  "fffbbbbbbg36/bbbbbbg49/dfbg33/dg25/bg18/dg26/dffffbffbfbg31/dg13/bfbg22/dffbffffffffdg",
  "61/bg11/dbg219/bg14/bffbffbfbg25/bbbbffbfbbbg137/dg33/bffbg35/bffbffbg30/bff9ffbffbfff",
  "ff9fbg16/dg139/bffffbg32/bg11/bfffdffffbg236/bg65/bfffbg11/dg33/dg22/bfbg27/dffffffdff",
  "ffbfffffbfbg85/dg73/bg50/bfbbfbdg21/dbg10/dg50/dg15/bffbffbg12/"]

/-- Packed bitset 14 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask14 : Nat := sunMask% [
  "g16/bfffeg17/efaefffffeffffeeg11/effefeeffefeg12/effffbg24/afffffff3ffag14/7ff08g13/37",
  "f2afffffff7ff6ef77fcg12/cf77f69fffffag21/bbbf5f39g20/bfbfbf7f7g15/575fff7fdfffdffbffff",
  "ffff1ffdbf7f7g16/7f7ff76e6ff7ef6g14/7666efffffff767eefffffeff676ef7f77ff77f7fffeefffff",
  "ffff76e6ff7ff6eg20/7bg22/77fffffefeg23/cfffffffffefffff2ffff7afffffag135/bfbag16/eaaff",
  "fefefffffff37f6aff67fff7666effff6ffffffff7f3fbf37a3bfffaeag14/effff76efff3e3bg14/76eff",
  "fbfbfff7f7fff97f3fff77fff5f77ff56g10/5fafffffffff3f2g18/5ff7fffff1f38g14/dffaffffbefff",
  "ffeg10/74g20/dffffffff4ffbfbeg17/ddfbfbfffff7dg16/5dcfffbeefffffff7fffefff7fff7fdg11/9",
  "fffffffcfffbg130/7f7g29/19g14/7ffdfffffdff7f7dff7f5ffffbbg16/bfbg14/7f79ff7ffbfff76g22",
  "/aeff776eff57f29fffffff5746g14/5f0fff5fcedg23/8ffeafbfdefcg21/eaeffffefeffffffffeffcfd",
  "feefffefefffeffffffbf8fdea8ffffeebg14/6f5af3fa3ag20/7c18fbeffaff6ffefffffff7ef5ef7ff7d",
  "ff6f7g14/378dffffa7ag130/6affff6g27/6g11/6ffeffff6effefffffeg11/efebfffffag25/bef2g20/",
  "bfffbf76feffbffa8ffffddff6ffcf7ffffffffbff7ffffffff39f3ff6bg127/bg30/effefffffffdfffff",
  "ffdfcfffffffffdg13/efdedfdg27/bg47/5fffff5g11/dfffff3fffffbf9fff3fbg14/6ffef7g23/56ffc",
  "ffffffffeffef57g16/57g14/ef7fffffffffeg17/df37ffbf1fbg21/bfbfbf777g15/5fffff5g17/9fbf9",
  "fff3fbg17/aff6f6ffdff1g15/6f1ffbfffbffffeefdff3ffd6f4efffffffdeffffdffbffffffeg10/7fff",
  "ffff"]

/-- Packed bitset 15 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask15 : Nat := sunMask% [
  "g16/bg35/eeg16/eg18/eg29/bg10/eg17/89g16/2bg10/7fffffcg12/dffff6bfffffbg22/bbf5f3g21/b",
  "fbfbf7f7g15/5fffff7g17/1fffbf7f7g163/eg45/bfffffbg243/7f3bg14/7fffffbfffff7f7fff9fffff",
  "ff7fff7ff7ff5g11/5fbfffffffff3f3g18/5ffffffff9fbag14/dffaffffbefffffeg10/7g30/cffbfbeg",
  "17/dffbfffffff7dg17/dcfffbfffffffff7fffffff7fff7g13/bfffffffcfffbg132/7g29/bbg28/7g10/",
  "bbg18/bg16/79fffffffff76g22/beff7f7fff5ff6dfffffff5ff6g14/5f3ffffffeg66/eg11/efdg21/ef",
  "fffdg23/daffffbag22/dcfbfffafffffeg13/7ff7dffff7g14/3fbdg137/ebffff6g47/7g23/effffffbg",
  "28/6g29/effbffafffffdffffffef7g11/7ffffffff3ff3ff6g128/bg33/efffffffdg33/efdg109/bfbff",
  "f3fbg47/eg11/efdg17/dg27/eg17/dfbfffbf9fbg23/bfbf7f7g15/5fffffdg17/9fbfbfff3fbg22/efff",
  "ffbg17/bffffffbffffeeg11/eg16/bffffffeg18/"]

/-- Packed bitset 16 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask16 : Nat := sunMask% [
  "g40/bg107/b9g28/7g18/dg11/bg321/bg135/bfbg18/bg46/bfbfffffffffbfbg19/7fffffbf3g15/7fff",
  "ffbfffff7f7g15/7fffff5g13/bfffffffffbf3g18/5ff7fffffffb9g14/dfffffffbg72/dffbfffffff7d",
  "g22/bg21/7g13/9g174/bbg28/7fffffdffffbbg16/bfbg17/9g33/bfff7f7g15/dg51/dg77/dg28/5bf7f",
  "f3bg23/dfbfffbg19/7ff7dffff7g155/7bg83/bg25/bff3g20/bg29/7ffffffffbg14/7g131/bg175/dg1",
  "7/3fbg19/7g23/5g35/5g45/dfbfffbfbg27/bf7g17/7fffff5g27/bg17/bffff7fffff1g17/bffbfffbg2",
  "5/dg26/7fffffff"]

/-- Packed bitset 17 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask17 : Nat := sunMask% [
  "g16/bg131/b9g28/7fffffdg12/dg11/bg124/7fffff7ff7ff7g44/7f77ff7ff7g14/7ff7ff7ff7g106/bg",
  "135/bfbg18/bg14/bfffbg39/bfbg19/7fffff7f3g15/7fffffbfffff7fffff9ffbffffffff5fffff5g13/",
  "bfffffffffbf3g18/5ffffffffbfb9g14/dfffffffbg51/bfbg18/dffbfffffff7dg22/bg21/7fdg11/bg1",
  "1/bg162/bbg28/7g10/bbg16/bfbg17/9fffffbfff7g23/bfff7f7fffdffb9fffffffdf5g127/dg28/5bf7",
  "ff7g22/dfdfbfffbg19/7ff7dffff7g14/3fbfffffb7bg130/7bg77/bfffffbg28/7g26/7fffffffffdg11",
  "/df7g20/7ff7g131/bg41/dg121/5g11/dfffffbfffffbfbfff3fbg19/7g23/5g35/5g17/7g27/df3fffbf",
  "bg25/bfbf7f7g15/5fffffdg17/bfbfbfff3fbg17/bffff7fffff1g17/bffbfffbfffffffdg17/dg26/7ff",
  "fffff"]

/-- Packed bitset 18 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask18 : Nat := sunMask% [
  "g16/bg23/aefffffeffffeeg17/effffeg12/eg29/eg10/ag17/89g25/7ff6ef7g15/cg11/ag269/eg39/3",
  "g11/bg245/3bg20/bfffff7f7g33/5fbfffffffffbf7g18/5ffffffff5f3g18/affffbefffffeg32/dg13/",
  "beg17/dffbfffffff7dg22/beg34/bg144/7g29/bbg28/7g10/bbg18/bg16/79fffffffff76g22/beff7g1",
  "7/dg19/3g31/cfffffbfdffdg30/eg35/8g11/bg16/deffffbag22/dcfbfffbfffffeg17/dg161/bffffeg",
  "47/7g30/bg25/bff2g20/bfffbffffeg18/eg25/bfffbg127/bg33/eg159/3fbg47/eg11/eg47/eg17/dfb",
  "fffbf5g23/bfffbg25/7g27/bg17/affffefffffbg17/bffbfffbffffeeg35/eg18/"]

/-- Packed bitset 19 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask19 : Nat := sunMask% [
  "fffff2fffffff77fa2f75fa2f45fc2ffdffeff7f8afedfcaf45fc6f45f86fc5f82f65fc6f4ff82f6dffbf4",
  "7ff2f47f82fd5ff2f45f83fffff5f3ff23fffffff3ff23f85f4fffdf89ffff09fafff9f4dfcff05f01f85f",
  "0ff4ff45f0ff01fcdfe9f07ff1f45f01fc5f41f0df01fffff1f15f19f37f33f75ff3ffffffffdf99ffffff",
  "fbdf99f5ffd7f35f11fffffff55ffff1ff15fffffff9fff9f15ff1f95f51f75f75g113/5f1df04f37f37f3",
  "5f27f07f4fffdfacff7f0cfedfccfc5fc6f05f04f05f84fcdfdff4ff04ffdf2cf27ff7f05f04f8dfcff0ff",
  "04fffff5f15f1ff37ff3fb5f3ff15ff1ffdf99ff7f99fbdf99f55ff7f15f1ff15f51fd5f5ff1ff11f3ff7b",
  "ff7ff5fddf99f95f51f1ff31fffff0f15f11f27f22fbdfaaf05f42ffdf88ffff89fffffffddffef35fc0ff",
  "5f00f45f44f2ff00f2ff2afffffff47f20ffdf41f45f54fffff0f1dff0f2ff32f3df32f0df50ffffdcffff",
  "3afbdf98fffff6f0dff0ffdf12f4df55f0ff10f8ff38f1fff0f9df11f8df50f0ff10fffffff15f0ff37f2f",
  "f35f2ff25f4fffdf8fff7f2ffedf8ff47fcff35f2ff05f8ff4fffff0ffffffdf2ff07fffffdf8ff85f4ff0",
  "5f2ffffff1fb5f42f27fe2f35f72ffffffffdfeaff7f48fedfc8f65ffff27f40f25f60f65f46ffff48f2df",
  "fff27ff0f3dff5fffffff65f40g113/3f37f33fffffff3fff3f37ff3ffffbfffff3bfbffbbf77ff7f77f77",
  "fb7f33f77f77ffff37fbff3bf37ff3f77f77fb7f73fbffbbfffff0f5ff11feffaaf7ff66g10/88ffff08fe",
  "ff8ff4ffc6f4ff00f4ff44f4ff4cf4ff01ffff2ff4fff2fcffccfcff42fcff1ffffff3f55ff6f7fff3f7df",
  "62ffffffffdfdbfffffffedffef4ffcff4ff43f47f46f45fc7fcffcaf4dfeaf47ff2f4dfc2ff5f42f45f6f",
  "fffff9ffdfdcfeffbafbdfbafbdfd9ffdf98ffff98fbdf99fedfdefadf98ffffffffdfdcfafff8g14/df98",
  "fadffffadf98fffff0f15ffff27f22f35f22f8df40ffdf88ff7f0ffadf88f45fc6f45f00f05f00g10/00f3",
  "ff2af07ff0f15f02ffdf40f15f11fffff1f9dfa9f37f23f3df23f9dfe9ffdfa9ffff29fbdfa9f55feff15f",
  "fff35ff1f77f77f1ff31f1ff29f17ff1f55f2ff95f71f15f21fffffefdff4ffffffffb7f2af85f48ffdfef",
  "fffffffadf88fc5fcef85f08f85f08fe7f6ef9ff19fffffffdfffdf85f18f85f48f85f88fffff2f1ff80f2",
  "ffa6f3ffa2f0ffc0ffff89ffff8ffaff88f4ffd6f8ff80f2ffaaf4ffc4f4ffc4ffffa9fffff0f0ffa1f8ff",
  "d0f3ffb7fffff4ff5ff0fa7f26fb7f22f85f40ffdf88ffff19fadf88fc5fc6f95f11fc5f00fcdf44ffffff",
  "fadf28f87ff0fc5f00fd5fc4f9ff80fffff9f15f31f3ff3ff37f33f97f7ffffff9ff7f3ffbdfb9f55ff7f1",
  "df31f55f31f55ff7fffffff1df39f37ff3ffdfb9fdff71f15f31fffff4fd5ff4feffffff7ff6fcfff4ffdf",
  "fcff7ffcfffffffcdffefc5ffffc5ff4fc5ff4fcfffcfefffefffffffefff6ff5ff4fc5ff4fffffff15f40",
  "fb7f6af35ff3f17f40ffdfc9fffffffbdfd8f75fd6f55f40f1ff40fddfccf5ff4ff1df6af17ff0f9dfc8ff",
  "5ff1f3df41fffff2f37fa6f27faff7ffbff6ffe2ffffffff7ffbfffffbf6ffe6f3ffb7f27ff2fffffff2ff",
  "f2f2ffaafa7ffafaffaafa7fe2f67faf"]

/-- Packed bitset 20 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask20 : Nat := sunMask% [
  "fffff2fffffff77fa2f75fa2f45fc2ffdffeff7f8afedfcaf45fc6f45f86f45f82f65fc6f4ff82f6dffbf4",
  "7ff2f47f82fd5ff2f45f83fffff5f3ff23fffffff3ff23f05f4fffdf89ff7f09fafff9f45fcff05f01f05f",
  "0ff4ff45f0ff01fcdfe9f07ff1f45f01fc5f41f05f01fffff1f15f19f37f33f75ff3ffffffffdf99ffffff",
  "fbdf99f5ffd7f35f11fffffff55ffff1ff15fffffff9fff9f15ff1f95f51f75f75g113/5f15f04f37f37f3",
  "5f27f07f4fffdfacff7f0cfedfccf45fc6f05f04f05f84fcdfdff4ff04ffdf2cf27ff7f05f04f8dfcff0ff",
  "04fffff5f15f1ff37ff3f35f3ff15ff1ffdf99ff7f19fbdf99f55ff7f15f1ff15f51f55f5ff1ff11f3ff7b",
  "ff7ff5fddf99f95f51f1ff31fffff0f15f11f27f22fbdfaaf05f42ffdf88ffff89fffffffddffef35f40ff",
  "5f00f45f44f2ff00f2ff2afffffff47f20ff5f41f45f54fffff0f1dff0f2ff32f3df32f0df50ffffdcffff",
  "3afbdf98fffff6f0dff0ffdf12f4df55f0ff10f0ff38f1fff0f1df11f8df50f0ff10fffffff15f0ff37f2f",
  "f35f2ff25f4fffdf8fff7f2ffedf8ff47fcff35f2ff05f8ff4fffff0ffffffdf2ff07fffffdf8ff85f4ff0",
  "5f2ffffff1f35f42f27f62f35f72ffffffffdfeaff7f48fedfc8f65ffff27f40f25f60f65f46ffff48f2df",
  "fff27ff0f35ff5fffffff65f40g113/3f37f33fffffff37ff3f37ff3ffffbfff7f3bfbffbbf77ff7f77f77",
  "f37f33f77f77ffff37f3ff3bf37ff3f77f77fb7f73fbffbbfffff0f5ff11feffaaf7ff66g10/88ffff08fe",
  "ff8ff4ffc6f4ff00f4ff44f4ff4cf4ff01ffff2ff4fff2fcffccfcff42f4ff1ffffff3f55ff6f77f73f75f",
  "62ffffffffdfdbfffffffedffef4ffcff4ff43f47f46f45fc7fcffcaf4dfeaf47ff2f45fc2ff5f42f45f6f",
  "fffff9ffdfdcfeffbafbdfbafbdfd9ffdf98ffff98fbdf99fedfdefadf98ffffffffdfdcfafff8g14/df98",
  "fadffffadf98fffff0f15ffff27f22f35f22f05f40ffdf88ff7f0ffadf88f45fc6f45f00f05f00g10/00f3",
  "ff2af07ff0f15f02ff5f40f15f11fffff1f9dfa9f37f23f35f23f9dfe9ffdfa9ff7f29fbdfa9f55feff15f",
  "fff35ff1f77f77f1ff31f1ff29f17ff1f55f2ff95f71f15f21fffffefdff4ffffffffb7f2af85f48ffdfef",
  "fffffffadf88fc5fcef85f08f85f08fe7f6ef9ff19fffffffdfffdf85f18f85f48f85f88fffff2f1ff80f2",
  "ffa6f3ffa2f0ffc0ffff89ffff8ffaff88f4ffd6f0ff80f2ffaaf4ffc4f4ffc4ffffa9fffff0f0ffa1f8ff",
  "d0f3ffb7fffff4ff5ff0fa7f26fb7f22f85f40ffdf88ffff19fadf88fc5fc6f95f11fc5f00fc5f44ffffff",
  "fadf28f87ff0fc5f00fd5fc4f9ff80fffff9f15f31f37f3ff37f33f17f7ffffff9ff7f3ffbdfb9f55ff7f1",
  "5f31f55f31f55ff7fffffff1df39f37ff3ffdfb9fdff71f15f31fffff4fd5ff4feffffff7ff6fcfff4ffdf",
  "fcff7ffcfffffffcdffefc5ffffc5ff4fc5ff4fcfffcfefffefffffffe7ff6ff5ff4fc5ff4fffffff15f40",
  "f37f6af35ff3f17f40ffdfc9fffffffbdfd8f75fd6f55f40f1ff40fddfccf5ff4ff1df6af17ff0f9dfc8ff",
  "5ff1f35f41fffff2f37fa6f27faff7ffbff67fe2ffffffff7ffbfffffbf6ffe6f3ffb7f27ff2fffffff2ff",
  "f2f2ffaaf27ffafaffaafa7fe2f67faf"]

/-- Packed bitset 21 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask21 : Nat := sunMask% [
  "g16/bbffffbg24/affffeeffffbefcff9efeffeefeffeffefffffdfffag11/bfeff8g11/ebg10/eg17/89g",
  "13/2ff23faff0ffeff65f6fffffeffeffffffdfffffffefffbf2ff8g17/bbg25/bffdbf5fff7g13/5fffff",
  "7g11/bfff9g13/7g125/bg33/cg13/0fff4fcfffffeg11/3g11/afffff8g242/bg17/bffbffdffffffff9g",
  "11/7ff7fffff7fffffbffdg11/bff7g17/4ffbffaff3ff2g17/afffffcffdffeffffffff9ff8ffffffff7g",
  "11/5g11/bffeff1ff2g11/46feffeeg23/cffffeef6fffffefff6ffff7ff7ff7ffffffffefffffafffcg13",
  "/6ff6g119/7g29/bg17/7g11/7g11/bg17/7g17/79g10/6g23/eff5fff7f4ff65fffffff4ff6g14/5g14/7",
  "bfdff3g12/6fffffff7ff7g26/4fffff5ff73f4ff5ef4fffffefffffdfffff4fffeg10/7af5ff7g11/defe",
  "ffbag22/98fbffd9fffffeg17/dfeg29/aff9g47/ccfdffeefcffeefcffceg10/efffffeffcfffcg13/dff",
  "dg11/e9fffffbffffag42/5ffff77g10/affffff9g10/7bg16/4ffffffffbff2g20/bffffffffeffaffaff",
  "fff1g32/aff6ffaffeg122/affag30/dffffeefdffbdffffacg13/effaff8fffcg13/9ffag12/1fbfffff3",
  "g41/5fff5fffff7fffffffdfffff7g15/bg17/6feg27/cfffffffcfffefefffffffff6fcfffcg31/cg15/0",
  "fbfffaf7g23/bfff8fffffeg17/ef7g27/bf3g15/efaffafffffbg24/bfeffeefbffbffafff6fffffffeff",
  "fffeffaffffffeg11/bfeffff"]

/-- Packed bitset 22 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask22 : Nat := sunMask% [
  "g47/bg13/efffffefffffefffffefffffffffbg11/bg16/eg29/99g17/3ffffbfffff6g11/effffffdg11/",
  "bg55/5g23/7g11/bfffbg13/7g159/dg13/afffefcg17/3g11/bg269/bg11/9g11/7g29/bg20/4ffbffaff",
  "3g20/bfffffcg14/bg11/7g29/dffag11/6eg29/dfffffff6g17/7ff7ffffffffefffffffffeg13/7ff6g1",
  "19/7g29/bg17/7g11/7g29/7g17/7dg34/effdfffffcff75fffffffcff6g29/7bfdff7g119/defefffeg22",
  "/ddfbffd9fffffeg19/eg32/9g48/dg11/eg16/efffffeffcfffcg28/edg59/7g17/9g10/7bg25/bg32/ef",
  "faffffffffbg32/bffffffffeg122/affeg30/dffffeeg11/eg13/effeff8fffcg13/dffeg14/bfffff3g6",
  "5/7g33/efeg27/dfffffffcfffefefffffffffefcfffcg31/dg15/dfbfffbg25/bfff9g73/affag30/bg10",
  "/bffag17/effeffffffeg11/bffffff"]

/-- Packed bitset 23 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask23 : Nat := sunMask% [
  "g47/efffffeg11/efffffeg17/eg29/bg10/eg17/89g28/6g18/dg11/bg22/bbg25/bfffbfdfff7g13/dg1",
  "95/eg17/6g280/bg20/bg41/dg11/bg20/5g11/7g17/afffffeg17/eg20/dg14/eg17/5eg34/eeg16/7g16",
  "1/7g29/bg29/7g11/bg17/7g17/79g10/6g23/effdfff7g13/dff6g48/eg37/dg15/efdg21/eg11/bg16/d",
  "effffbag22/dcfbfffbfffffeg17/dg166/ag42/7ffff77g17/bg11/bg16/5ffffffffbff3g20/bfffffff",
  "feg44/bff6g128/bg39/eg11/eg55/bfffffbg81/bg55/dg17/dg51/dfbfffbg25/bfffbg53/bg17/effff",
  "afffffbg29/eeg11/6g16/bffffffeg18/"]

/-- Packed bitset 24 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask24 : Nat := sunMask% [
  "g16/bg30/effffeeffffbg11/eg14/dfffeg29/bg28/99g17/bffff5fffff7g18/dg11/bg22/bbg25/bffd",
  "bf5g17/5fffff7g189/eg13/7fffefdg17/3g281/bg11/9g11/7g17/dg11/bg20/5ffbfffff3g20/bfffff",
  "fffdffeg20/7g44/deg29/dg25/7g188/bg29/7g11/bg17/7g17/79g34/effdfffffdfffdfffffff5ff6g1",
  "4/5g14/7bg17/eg37/dfffffdfffffffffefdg21/eg28/deffffbag22/ddfbfffbfffffeg17/dg82/defff",
  "ffffdfffeg16/efffffeffdfffcg29/dfffffbg47/dffff7g18/9g11/bg25/bg32/effbffbfffffdg32/bf",
  "f7g128/bffeg38/dfffffffffcg19/bfffeg29/dfbfffffbg45/dg35/bg17/eg37/dfffeg13/dfffeg47/d",
  "fbfffbg25/bfffbg53/bg19/bffag30/bg10/bg23/bffffffeg11/bffffff"]

/-- Packed bitset 25 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask25 : Nat := sunMask% [
  "g118/eg11/eg17/99g17/bffff2fffffeg11/effffffdg11/bg55/dg39/bg173/cg17/6g280/bg17/bg14/",
  "dg20/7ffffffffdg32/5fffffafffff7g17/afffffcg38/dg14/efffffag11/6g53/7g41/6g119/7g29/bg",
  "59/7g17/7g11/6g23/effdfffffdffeg11/eg29/7bffff3g50/dfffffdfffbfffffeg23/eg10/7affff7g1",
  "1/dffffffeg22/dcffffd9fffffeg52/bg119/eg11/ag42/7fffff7g17/9g11/bg16/4g11/7g29/eg11/7g",
  "35/6fffffeg156/dfffffeg11/eg19/dg101/dg77/dg75/bg29/9fffffeg17/eg29/bg22/afffffbg35/bf",
  "fffff6g16/effffffeg18/"]

/-- Packed bitset 26 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask26 : Nat := sunMask% [
  "fffffeg10/bg26/efffaffffcefcffbefcff9ffeffcffefffefefffffcfffafdffcafffffafcff8bg10/2b",
  "g28/89fffffbffffeffffffbffff9fffff6fffff6fffffeffffffdffff29ffff6bffff4g11/9dffffbbg25",
  "/bfffbf5ffdfffffb9g13/5g11/9fffbf1fffbg11/dg151/efffeg13/afffefcfffff5g11/2fffff0fffff",
  "afffffffffdg10/5g38/7ffffffff7ffdffdffdff5ffffffff7ff7ffffffdfdffddffff7ffdfffdg10/5df",
  "fffeeg22/cdg11/ef7fffcfffffdf6ff4cf7fffeg13/6ff6dffffefffff5dfffffefffff9fbffbag22/bbf",
  "bfffafffffff1fffafffffef5ff7df5ff7efdfffff7fffbf9ffb9fbff7affff78g10/0ffbffaff3g20/aff",
  "ffffff5ffcffffffff9fffff5fffff5ffffffff6ffbffffffff8ffffffff9ff2g11/4afaffeag22/c9ffff",
  "fbf6fffffbfffffefffff7ffdfffff6ef6fffffffff8f3g11/eff4g119/3bg28/bbfffffbg10/7fffffbg1",
  "1/7g12/bffff7fffff7bg11/effff79ffffeag25/effeffcfffff5ff79fefffef4ff6ff4ffeffffffff4ff",
  "faffffecfeff6afcff7g12/efffffff7g23/efffff4ffcg11/def4ffcffcffeef4ffeff4fffefcffcfffff",
  "6efdff6g11/dcfefffag22/ddfbfffbfeffdeg16/dcfffffeg16/98fbfffffaff98fffffeg34/cffafffaf",
  "ffffffdfff8g16/eef7ffeff5fff9f9ffdbffffeag16/a9fbffabf3g21/dfffffff5ffeffffffffbfffdf7",
  "ff7ff5ff7ff7ff6ff1fff9f7ffaffbff7bfbff3bfffffeg13/bg27/effffcef8ffbff9ff9ffffffffdg11/",
  "dfffdffff98faffeaf8ff88g19/7g20/dffffffff7g17/5fffdfdg21/dg17/efffffcfaffeefbg23/affea",
  "fcffcefffffffcffdcfcffccfffffffeff6ff8fffcfcff48ffffeef9ffc8g10/39fbfffff3g20/bfffffff",
  "f7fffff3ff39ffffbdg13/7ff7ff3ffffffffb9fffffbfbffbffffffefffffefeg35/cfffefefffffffffe",
  "fcfffefdfffffeg15/efffffefcfffeg11/dfbfffbfbg23/bfffbfffffffdg11/dfffffdg15/bf9fff9fff",
  "ffffbfff9g10/affaffaff7g21/bfffffbf7ffffffffbffag11/6fffef6ffeffafffefbffaafbfffbfefff",
  "f"]

/-- Packed bitset 27 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask27 : Nat := sunMask% [
  "g47/bg41/bfffffbg52/9bg17/bg10/7g23/bg98/bfffbg244/dg38/7g29/7ff7g35/dg29/dg84/bg23/bf",
  "ffffbg11/bg29/bfffffbg11/bg10/dffbg26/bg62/bffbg11/7ffffffbg22/dbfffffbg41/bfbg134/7g2",
  "9/bg84/bg41/bg29/bg277/bfffbg11/bg29/bfbfffbg25/bfffffbg65/bg11/bfffffbg23/bg35/bg71/7",
  "g29/7g71/bg29/bfffbg34/7ffbfffffffffbfffffffbfffbg10/7ffbfffff3g20/bg14/7g23/7ff7ffbff",
  "ffffffbffffffffbffbg122/bfffbfbg69/bfbfffbfffffffbfffbg13/bfffff7g21/bfffffbf7g29/7fff",
  "ffbfffffbffbbfbg10/"]

/-- Packed bitset 28 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask28 : Nat := sunMask% [
  "g16/bg30/affffcefdg14/cg14/dfffafdffcg23/abg28/89g17/bffffdfffff6fffff6fffffeffffffdff",
  "ff6dfffffbg22/bbg25/bfffbf5ffdg20/7g17/1fffbg167/eg13/bfffefdg17/bfffff1fffffbg266/bff",
  "bg11/9g11/dff7ff7g11/7g11/bg20/4ffbg26/affffffff5ffcffffffff9g11/7g20/cg23/cffbffeeg23",
  "/dg47/cg166/bg35/7g41/79g34/effdfffff5ff79fffffffdff6g14/5fffbfffffdffff7bg17/eg37/dff",
  "cg11/defdffcfffffeffffffffdfffeffffcg161/cffffffefffffffdfffcg16/efffffeffdfffdfdffdg2",
  "3/efffffabg34/eg12/dffff7g11/effffff9ffffaffffffbg25/bg32/cffbffbffbff9g29/9cfbg131/bf",
  "feffbg26/eefdffdg11/dg20/bfffefdffcdg23/9g53/dg29/9fffffbg17/eg37/dfffeg13/dfffeg23/eg",
  "23/dfbfffbfbg23/bfffbg19/dg23/9fff9g22/bffbffag24/bfffffbg10/bffbg20/effbfffeg11/bffff",
  "ff"]

/-- Packed bitset 29 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask29 : Nat := sunMask% [
  "g47/bg22/dg18/bg28/3g29/9bg17/bg10/7fffff7g17/7fffff7g17/bffffffbg29/bg25/5g11/dfffbf7",
  "fffbg187/dfffff5g17/5g26/dg38/7g17/dff5g20/dffdg53/dg14/7g35/7ff7g24/bg28/bbfbfffbg11/",
  "bfffffffdff7ff5g17/9ffbbfbff7g17/dg29/bffffffffdg11/9fffffdfffff5g45/bfffffbg22/dbffff",
  "fbg41/bg137/bg28/bbfffffbg28/7g12/bg29/bfffffbg37/dfffbfffffffdfffffdg11/dfffbg67/dg17",
  "/dffdg14/dfffffdffdg176/dg29/dfffffdg29/bfffff3g29/dg11/bg11/dg11/9fffff7fffffbg29/bg3",
  "5/9fffff9g11/dg11/dffffffff9ffbg131/bfffffbg50/dg14/bffffffffdg23/7ffffffff3g20/bg44/b",
  "ffffffffbg80/dfffffdg47/bfffbfbg35/dg35/9fffbg22/bffbg27/bfffffbg13/bg23/bfffffbffbbg1",
  "2/"]

/-- Packed bitset 30 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask30 : Nat := sunMask% [
  "g47/bffffeg17/effefffffefffffffffbfffffbg22/eg29/99g17/bg10/6g11/effffffdffffag62/7g23",
  "/7g11/bfffbg211/7fffffeg26/7g47/7g168/dfffffeg23/bfbfffefffffff3fffag11/dg13/7fffbffff",
  "fffbg20/4ffbffeff3g20/bg32/7g20/effffffffbff2g11/6efeffeeg23/dfffffff6g39/efbg11/eff6g",
  "119/7g29/bg17/7g41/7g17/7dg34/eg11/7dg10/6g14/efffbg10/7fffff7g119/dcfefffeg22/ddfbfff",
  "bfffffeg17/dg23/afffffffaff9g48/eg11/eg16/efffffeffffffdg28/edfffffbg76/afffff7g26/bg3",
  "5/ag33/dfffffbfbfffffag125/affeg35/eeg25/efffffafffcfeffeffffffffbffcg14/bfffff3g65/7g",
  "33/efeg41/eg15/eg23/efffffffeg15/dfbfffbfbg71/bfffbfffffffbg17/affeg30/bg10/bg14/effff",
  "feffeffbg17/effff"]

/-- Packed bitset 31 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask31 : Nat := sunMask% [
  "g17/bfffffbg23/bfffffffefffffefffffefffffefffffefffffffffbg11/bfeg27/7ffffdfffdfffffff",
  "99g14/5ff1ff7f3fffff7fffffffffdffffffffdg11/bg16/dg12/3g25/dffdg23/b7g11/bg11/bg134/df",
  "f7fe7fffffdg11/dffdg13/e7ff6fedffffffffeffdfffff7g38/bffffffff7ff3g16/bfffffffff7f3fff",
  "7f73g10/33g28/bg122/efffefffffffcdffeg17/efffffffcdffefffffeffdffffeg11/dfffdg13/cg12/",
  "5f4fffffafffdfffffffefffdfffff7f3fffdf8g14/eg23/d7g16/cdfag11/6g12/6g17/dffffeffeg11/e",
  "ff6fffff7ffffffeg11/eg13/eff7g119/7g15/7g13/3fffffbg23/7g15/7g13/7g17/5ffeffag29/8ffdf",
  "fdffcff45fffffffeff6fffff7bfffffffefffbg10/7bfdff1fffffffffdg11/dffaffffffffdg11/dffef",
  "dfffffcfffbfe7ff6fe5ff7fefffafdfffffc7ffeg11/bff5g11/dfdffefffefffffaffdfdbg10/9dffdf9",
  "9ffffdeffdf9g14/efffeg25/edf9g24/bfcdffeffdg13/b9g10/aafeffaag10/abffffeffcfff8g26/dfe",
  "fffffffffdg41/7ff3ff7ff7fffffbg11/9g10/7bff5f2g11/cg14/c7fcg17/dfffffcffcffffff7g22/dg",
  "17/effeg11/effeffaffffff2feffc3g10/bfffffaafeffd6ffff8ffeffeafeffe4fefff7ffffeffffffbg",
  "16/bg14/efffffffffeg23/dfffffefffffdfffffefffffcfffffffefffffcfffcg13/dg125/eg11/cffff",
  "ffdg16/cfffffe7fffff7ffffedg34/cg14/cfffffefffdg11/dg13/ddffffdeg10/efffffeeffffefffdf",
  "fffffffeg31/effaffffffffeffefffffffff7ffffffffbg10/b7fe7ff2fffffffefff2feffeffffffeg11",
  "/bfeffaf"]

/-- Packed bitset 32 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask32 : Nat := sunMask% [
  "g17/bg29/bg19/efffffefffffefffffffffbg11/bg46/99g17/bg20/dffffffffdg11/bg55/dffdg36/bg",
  "146/dg23/dg80/bg211/eg41/eg12/dffffeg11/dg17/dg12/5f5fffffbg23/bfffdfdg38/dg18/dfbg11/",
  "6g35/effeg39/eg16/7g119/7g29/bg59/7g17/5g35/dffdfffffeffeffffffffeffeg29/7bfdff1ffffff",
  "fffdg35/dffffdfffffffffbfffffffe5g10/dfffffcfffeg11/bffdg13/dffefffeg22/ddffffd9ffffde",
  "g19/eg32/9g117/dfefffffffffdg47/7ff7g17/9g10/7bff5f2g11/eg41/effeg50/eg122/eg33/dfffff",
  "eg17/dfffffffeg23/dg125/eg35/cfffffeg11/edg34/dg51/dfffffeg70/ag41/bg20/efffffffffeg18",
  "/"]

/-- Packed bitset 33 in the quad geo2r03neg x certificate. -/
noncomputable def certificateQuadGeo2R03NegXMask33 : Nat := sunMask% [
  "g17/bfffffbg23/bg19/efffffefffffefffffffffbg11/bg46/99g17/3g10/7g18/dg11/bg29/3g65/bg1",
  "73/dg19/eg57/bg211/efffeg29/efffffffefffeg13/eg44/5g29/bfffffdg59/bg11/7g12/6g17/dffff",
  "fffeg20/7g18/eg16/7g119/7g29/bg29/7g29/7g17/5g35/dfffffdffeff75fffffffeff7fffff7ffffff",
  "ffefffbg10/7bffff1g119/dffefffefffffag16/ddffffd9ffffdeg19/eg32/9g48/bg10/bag25/efff8g",
  "89/7g28/7fffff3g56/eg65/efffffffff3g16/bffffffafeffdeffffbffffffffefffcfeg15/bg16/bg14",
  "/eg33/dfffffefffffdg11/cfffffffefffffefffcg139/eg41/eg11/eg195/bg10/bg42/bffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R03NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R03NegXMask1
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := (sunMask% ["g2592/"])
private noncomputable def m5 : Nat := (sunMask% ["g2592/"])
private noncomputable def m6 : Nat := certificateQuadGeo2R03NegXMask2
private noncomputable def m6c0 : Nat := certificateQuadGeo2R03NegXMask3
private noncomputable def m7 : Nat := certificateQuadGeo2R03NegXMask4
private noncomputable def m8 : Nat := (sunMask% ["g2592/"])
private noncomputable def m9 : Nat := certificateQuadGeo2R03NegXMask5
private noncomputable def m10 : Nat := (sunMask% ["g2592/"])
private noncomputable def m11 : Nat := certificateQuadGeo2R03NegXMask6
private noncomputable def m12 : Nat := certificateQuadGeo2R03NegXMask7
private noncomputable def m13 : Nat := certificateQuadGeo2R03NegXMask8
private noncomputable def m14 : Nat := certificateQuadGeo2R03NegXMask9
private noncomputable def m15 : Nat := certificateQuadGeo2R03NegXMask10
private noncomputable def m16 : Nat := certificateQuadGeo2R03NegXMask11
private noncomputable def m17 : Nat := certificateQuadGeo2R03NegXMask12
private noncomputable def m18 : Nat := (sunMask% ["g2592/"])
private noncomputable def m19 : Nat := certificateQuadGeo2R03NegXMask13
private noncomputable def m20 : Nat := (sunMask% ["g2592/"])
private noncomputable def m21 : Nat := (sunMask% ["g2592/"])
private noncomputable def m22 : Nat := certificateQuadGeo2R03NegXMask14
private noncomputable def m23 : Nat := certificateQuadGeo2R03NegXMask15
private noncomputable def m24 : Nat := certificateQuadGeo2R03NegXMask16
private noncomputable def m25 : Nat := certificateQuadGeo2R03NegXMask17
private noncomputable def m26 : Nat := certificateQuadGeo2R03NegXMask18
private noncomputable def m27 : Nat := (sunMask% ["g2592/"])
private noncomputable def m28 : Nat := certificateQuadGeo2R03NegXMask19
private noncomputable def m28c0 : Nat := certificateQuadGeo2R03NegXMask20
private noncomputable def m29 : Nat := (sunMask% ["g2592/"])
private noncomputable def m30 : Nat := certificateQuadGeo2R03NegXMask21
private noncomputable def m31 : Nat := certificateQuadGeo2R03NegXMask22
private noncomputable def m32 : Nat := certificateQuadGeo2R03NegXMask23
private noncomputable def m33 : Nat := certificateQuadGeo2R03NegXMask24
private noncomputable def m34 : Nat := certificateQuadGeo2R03NegXMask25
private noncomputable def m35 : Nat := certificateQuadGeo2R03NegXMask26
private noncomputable def m36 : Nat := certificateQuadGeo2R03NegXMask27
private noncomputable def m37 : Nat := certificateQuadGeo2R03NegXMask28
private noncomputable def m38 : Nat := certificateQuadGeo2R03NegXMask29
private noncomputable def m39 : Nat := certificateQuadGeo2R03NegXMask30
private noncomputable def m40 : Nat := certificateQuadGeo2R03NegXMask31
private noncomputable def m41 : Nat := (sunMask% ["g2592/"])
private noncomputable def m42 : Nat := certificateQuadGeo2R03NegXMask32
private noncomputable def m43 : Nat := certificateQuadGeo2R03NegXMask33
private noncomputable def m44 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [31754, 59103, 197483, 22279, 133, 33561, 38485, 168386, 28500, 64003, 59222, 420, 86129, 44231,
    196877, 65009, 17343, 22607, 167194, 189635, 63858, 59358, 17312, 120329, 29146, 7120, 64979,
    43428, 129291, 72798, 44511, 687, 699, 198059, 91543, 645, 140297, 81139, 163281, 25228,
    68337, 31800, 203412, 237568, 107935, 25288, 33572, 8165, 174287, 129387, 96089, 51294, 34305,
    174242, 44702, 34555, 60127, 8272, 42354, 98913, 72897, 8415, 184681, 173709, 8092, 22931,
    173994, 27975, 25557, 50725, 120810, 17759, 65125, 68419, 46389, 31347, 113181, 34353, 129403,
    50541, 183038, 86032, 68845, 167318, 44991, 90706, 60306, 40997, 87666, 25455, 168820, 1013,
    60058, 136728, 45067, 59988, 38897, 50563, 43619, 213277, 92233, 179728, 35272, 51541, 210911,
    180881, 217131, 174645, 51790, 189962, 19754, 138575, 120855, 120760, 77184, 203859, 10862,
    184489, 52010, 121180, 73177, 178415, 170296, 71175, 10904, 112874, 173741, 66760, 42472,
    8579, 180942, 201331, 218381, 96428, 38838, 109582, 179516, 19858, 51617, 92214, 227339, 1597,
    184889, 19034, 100444, 42463, 138014, 51726, 100976, 129868, 125504, 141365, 130258, 77216,
    2139, 120415, 2176, 52034, 174307, 170228, 193666, 219152, 129441, 168998, 151213, 185092,
    102273, 73225, 127483, 34776, 232882, 24643, 8949, 182394, 102734, 187434, 61601, 232247,
    52223, 61707, 2390, 213045, 127896, 168725, 234528, 71280, 173121, 10356, 3523, 226419,
    122052, 129007, 107830, 150581, 112403, 31072, 121091, 10619, 187811, 179482, 2192, 34745,
    174629, 125303, 158985, 40650, 46056, 175566, 9299, 101087, 109099, 19903, 11823, 96498,
    74192, 176410, 155493, 70386, 188861, 61657, 3062, 102782, 69546, 120054, 200947, 11869,
    61748, 28254, 43724, 19395, 42729, 145694, 52292, 53027, 43997, 3483, 197789, 231786, 2508,
    248979, 19419, 117908, 122346, 248995, 126916, 32662, 102564, 220804, 142244, 130097, 18722,
    121578, 32179, 12027, 11600, 212423, 54547, 119067, 71651, 138281, 122146, 54225, 82575,
    47623, 85767, 129765, 64599, 134407, 134859, 12083, 237065, 52391, 108218, 34643, 121242,
    9867, 192387, 119903, 192517, 77972, 86651, 9945, 20098, 11025, 134727, 81233, 47505, 35467,
    68669, 129700, 201781, 11574, 24477, 195049, 3573, 10680, 185074, 122224, 39280, 32376, 13589,
    190877, 119081, 185954, 249017, 249037, 13767, 20958, 205842, 13787, 226440, 249050, 75063,
    143330, 107983, 216752, 237755, 239908, 249068, 193387, 242277, 36830, 143442, 239925, 197133,
    227251, 56206, 177511, 14070, 211474, 43010, 135328, 225332, 208954, 135344, 21289, 165877,
    227061, 227184, 249073, 135387, 139336, 208036, 236851, 123207, 239655, 171647, 249097,
    214544, 111090, 123274, 194390, 137161, 217875, 5581, 14423, 249109, 48433, 14450, 14494,
    21475, 249121, 67479, 94134, 230675, 186340, 48606, 128241, 240661, 104242, 137181, 227984,
    177620, 14644, 249142, 209866, 249162, 27501, 137495, 75480, 131930, 14720, 94287, 249177,
    14795, 104412, 80495, 75574, 242983, 148552, 132133, 166157, 210895, 6014, 223965, 226053,
    249184, 183497, 218457, 186561, 249204, 123900, 200519, 128345, 216208, 233960, 199693,
    144602, 225531, 234524, 156111, 75917, 249217, 220479, 206948, 209488, 209059, 200785, 117444,
    219972, 124089, 219995, 40825, 6536, 6567, 226983, 240775, 100694, 49291, 132900, 49310,
    37850, 132951, 154191, 205155, 249234, 167649, 15601, 156527, 249255, 15659, 67692, 245102,
    184158, 155090, 249276, 15745, 133141, 77785, 249290]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [249307, 95262, 144830, 133279, 15825, 135633, 173514, 249314, 172281, 140954, 15862, 249330,
    221186, 155066, 196628, 141024, 33397, 202774, 220539, 220588, 191938, 145091, 38024, 249354,
    218233, 168301, 63567, 249374, 58410, 183522, 239782, 249389, 187043, 239609, 58450, 149041,
    249397, 207194, 200802, 126640, 76586, 172618, 176211, 173618, 223499, 156680, 205505, 173638,
    76663]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [6789]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6789]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [6789]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [6789]
private theorem eq5 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [22231, 169390, 44116, 39810, 118214, 59130, 16840, 6905, 107138, 22493, 44145, 22571, 38481,
    39898, 127105, 410, 25059, 163988, 167211, 97629, 196867, 30880, 44400, 68786, 22807, 120503,
    50475, 24077, 480, 59170, 108800, 25879, 896, 17617, 60273, 112322, 189706, 34230, 189758,
    91557, 63900, 44511, 60306, 91687, 25459, 17473, 7312, 22955, 125106, 45243, 91838, 25201,
    162747, 126859, 84373, 141076, 192264, 197546, 42383, 60058, 72394, 179188, 68317, 42182,
    28096, 209179, 51146, 78346, 207085, 25432, 68835, 173974, 90706, 98988, 25927, 175248, 28957,
    108829, 173693, 72985, 194708, 41029, 31506, 2673, 18267, 187690, 26386, 156605, 38654, 842,
    118252, 231718, 188299, 8300, 73074, 43819, 51036, 65989, 51364, 28188, 64333, 170200, 151813,
    72918, 164209, 51300, 60110, 24162, 793, 22902, 184649, 84496, 31541, 85695, 188327, 35311,
    19150, 1733, 42472, 228183, 114466, 71251, 244153, 163694, 8700, 34957, 121796, 218674,
    174307, 45782, 24399, 26517, 225682, 149347, 79803, 45450, 102236, 61516, 175771, 170469,
    184759, 8608, 41103, 129817, 87692, 203472, 189901, 78404, 1893, 167886, 214457, 203752,
    77184, 45284, 33731, 187811, 66725, 146838, 113212, 34641, 113329, 45691, 151916, 151831,
    2966, 99483, 193478, 8902, 42636, 218381, 77238, 19801, 34776, 78799, 81533, 46693, 183782,
    241012, 184814, 84562, 184286, 10105, 10118, 99574, 46258, 234848, 52952, 107830, 109165,
    35629, 54292, 173220, 73733, 195585, 176910, 79910, 100444, 61413, 175919, 2883, 66740,
    179237, 87801, 99563, 115515, 25828, 155348, 140467, 233067, 46162, 221364, 35385, 138204,
    93207, 159589, 151035, 246356, 52745, 136651, 170583, 92426, 53840, 182330, 157351, 52969,
    107821, 105981, 109418, 69342, 175709, 11964, 119384, 102894, 52327, 146941, 107360, 229112,
    54517, 65534, 74048, 35594, 121594, 129756, 127942, 43567, 10728, 127469, 122225, 118362,
    194274, 93447, 69381, 174592, 173764, 73369, 125642, 101089, 151160, 65461, 29255, 198895,
    54350, 52223, 106754, 52641, 98312, 129971, 241508, 130006, 47416, 109250, 120012, 66447,
    97646, 46897, 72508, 41411, 87877, 92680, 136889, 79011, 11878, 96658, 66966, 69591, 39049,
    31015, 35522, 3829, 130063, 43977, 167396, 71280, 190311, 190335, 29875, 42746, 11435, 67027,
    71596, 24727, 71610, 85079, 108114, 39171, 192450, 54174, 244593, 60576, 221422, 234494,
    93380, 60683, 82575, 99751, 53391, 71681, 203195, 125394, 109527, 39280, 125260, 19117, 33807,
    78949, 174538, 100467, 183275, 114518, 3283, 53905, 69614, 74012, 52298, 29006, 195182, 31025,
    35103, 24477, 35199, 18819, 198843, 165079, 3660, 206336, 74388, 222550, 207449, 12208,
    103207, 222430, 157566, 249415, 54722, 183827, 243258, 239859, 188913, 234924, 189552, 185543,
    118849, 157626, 12437, 82814, 138708, 135022, 236639, 35992, 243403, 210930, 54959, 85784,
    192732, 235910, 213445, 219398, 214925, 249431, 169576, 249446, 235934, 177179, 235553, 90280,
    225793, 136997, 90298, 4698, 152489, 232377, 181292, 249469, 148196, 249474, 36408, 88704,
    160719, 245283, 13227, 36451, 20768, 148258, 207132, 184209, 88728, 217701, 122756, 209388,
    126181, 211071, 209158, 249495, 230465, 192823, 222156, 195860, 122797, 222858, 122845,
    149498, 183919, 13758, 152904, 236540, 249505, 222497, 55771, 47964, 231936, 228936, 241778,
    36786, 222925, 249535, 249545, 56050, 13924, 175379, 48269, 157124, 232047, 103955, 165888,
    143992, 144007, 249563, 161162, 176569, 56461]
private theorem eq6c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1)
  c6c0 = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [238690, 244346, 30419, 240604, 244355, 223098, 249577, 171670, 161332, 14494, 247394, 249599,
    191242, 191256, 123547, 216604, 62789, 62813, 236097, 249166, 75488, 131934, 249177, 220390,
    228564, 48797, 147175, 243941, 56802, 62979, 225094, 177783, 249601, 94420, 249626, 249647,
    48936, 248470, 191374, 249656, 15005, 196322, 222255, 94524, 249669, 111474, 117267, 210031,
    248888, 200763, 191417, 213882, 199598, 249695, 208246, 229066, 15224, 249701, 57010, 132558,
    111527, 249726, 249741, 249749, 221829, 218457, 94768, 100950, 246088, 37655, 6429, 106481,
    249773, 144538, 249789, 132679, 203604, 239805, 126473, 184399, 166432, 225000, 249793, 15456,
    209059, 6504, 139729, 40823, 15493, 154127, 15536, 21704, 49291, 132900, 37850, 21723, 77810,
    205264, 140962, 57953, 178110, 188234, 33375, 249823, 208498, 235212, 249826, 233825, 172457,
    16225, 89215, 98751, 180088, 191981, 227938, 16448, 249841, 201922, 240103, 58548, 141739,
    38230, 76528, 238268, 133752, 205464, 58691, 105639, 172564, 228818, 200810, 200054, 127299,
    58773, 249865, 159740, 222057, 187665, 242220, 58851, 160213, 89517, 187262, 207312, 89599,
    67930, 231700, 163103, 222599]
private theorem eq6c450 : m6c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [167720, 44099, 22253, 23972, 16848, 6818, 420, 25166, 50296, 76864, 149845, 64003, 180711,
    167824, 28500, 50527, 95818, 43921, 332, 7165, 17016, 17112, 70667, 124863, 63858, 31465,
    77950, 51013, 179033, 40920, 76909, 571, 7374, 22735, 59994, 29223, 124915, 156357, 60036,
    34294, 169342, 201955, 41331, 1211, 168422, 194732, 154597, 231871, 136745, 79466, 7299,
    65125, 134069, 170077, 164131, 137808, 127167, 108584, 34555, 65143, 17766, 96099, 118284,
    1385, 756, 78766, 52034, 201775, 24314, 79721, 59632, 193593, 81462, 125068, 128629, 190039,
    18536, 114459, 150496, 9202, 115235, 102768, 194232, 248442, 10158, 71623, 93006, 60765,
    115042, 91743, 108902, 137957, 136288, 1454, 164388, 204019, 197766, 162320, 84666, 127541,
    192307, 34745, 172914, 170230, 174645, 121355, 84845, 129472, 203447, 96452, 235518, 25684,
    119899, 247482, 68395, 61625, 23483, 9945, 113222, 115002, 101139, 79654, 136635, 10025,
    174075, 182439, 117895, 90774, 150581, 86032, 84602, 27983, 60010, 91699, 69174, 9032, 151592,
    66718, 134231, 52460, 42581, 108602, 155825, 1754, 193666, 180942, 129441, 45909, 42246,
    24656, 9299, 101073, 89847, 81191, 25849, 192517, 107297, 81782, 173060, 47442, 152024,
    134562, 66451, 112507, 92735, 137432, 3279, 19348, 29720, 115734, 109361, 81974, 20266,
    128993, 82449, 194792, 214754, 67053, 53233, 61200, 230851, 11642, 158595, 93014, 147460,
    130337, 12175, 170787, 188012, 170829, 213357, 170939, 74667, 30281, 54919, 242014, 249878,
    239872, 249903, 119081, 249904, 185952, 20920, 249929, 216395, 55829, 139206, 55865, 55977,
    216447, 143505, 116700, 234552, 165923, 79388, 14292, 249938, 191275, 137171, 225962, 227984,
    146623, 229089, 178851, 240162, 194557, 223211, 104509, 208166, 173385, 215427, 72248, 249231,
    173856, 57927, 249966, 191830, 135683, 155049, 162683, 178963, 37894, 196667, 186994, 124287,
    145030, 249983, 135756, 249994, 95427, 133787, 124495]
private theorem eq7 : m6 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [6789]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [31755, 127364, 40758, 68972, 31311, 59188, 44313, 64027, 44253, 80698, 145448, 124845, 25251,
    287, 87407, 84339, 124867, 168386, 192223, 140258, 158483, 225268, 172740, 124967, 207347,
    28392, 64065, 26372, 84467, 180202, 474, 134430, 17723, 60220, 1099, 7173, 113181, 120871,
    172770, 113047, 141872, 45319, 45397, 29993, 138588, 66192, 100860, 12008, 211247, 38561,
    17576, 1107, 18043, 45032, 120795, 188650, 914, 34565, 33689, 84461, 203859, 107049, 176711,
    160341, 195354, 79599, 137873, 223588, 179371, 167973, 232247, 84886, 3152, 3202, 179755,
    92741, 53797, 146976, 23492, 10185, 90009, 54535, 157092, 47820, 135241, 211421, 153314,
    148451, 183949, 49040, 117291, 250007, 123971, 212047, 89115, 250019, 205446, 208641, 250041]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [6789]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -1, -3) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [59103, 63825, 63802, 40758, 80698, 64027, 28667, 25251, 38533, 124867, 87407, 64065, 167866,
    178387, 170096, 22796, 168386, 33572, 25140, 120871, 140258, 91543, 134430, 17576, 164260,
    120855, 120795, 914, 90892, 164103, 129387, 51294, 113047, 102166, 66006, 172810, 120760,
    19599, 33689, 120719, 84467, 17517, 7383, 250048, 45319, 96486, 232247, 47457, 52255, 35785,
    234086, 138506, 11550, 211247, 95991, 65930, 41146, 7173, 18043, 45032, 173992, 113181,
    147538, 61315, 8667, 114310, 192285, 227405, 102686, 66169, 200094, 203859, 141872, 107049,
    107211, 138014, 45397, 201881, 195346, 175562, 92214, 80931, 179371, 81221, 146531, 73593,
    190173, 79809, 212411, 102794, 3152, 81233, 200947, 25864, 73903, 92741, 93359, 107077,
    142400, 54676, 228233, 54812, 130549, 210129, 28772, 183845, 177037, 157092, 231261, 250068,
    108328, 182626, 114798, 183949, 72283, 212047, 89418]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -3, -1) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [31755, 22284, 6811, 23972, 67959, 6818, 197482, 23953, 97485, 28430, 44137, 50296, 127364,
    149845, 31771, 145448, 180711, 124863, 168386, 7165, 283, 44253, 87407, 50418, 25251, 167824,
    29411, 124867, 6980, 78556, 102095, 229764, 150458, 76909, 33578, 127354, 80698, 34565,
    100390, 31281, 7374, 172740, 7431, 124967, 91748, 156356, 70667, 64003, 474, 134430, 50597,
    182965, 194732, 51049, 38561, 26372, 18337, 129274, 72453, 225268, 34081, 34294, 119851,
    124845, 95973, 60036, 17723, 118261, 862, 180942, 164545, 29993, 7106, 118284, 24314, 60220,
    69010, 50871, 120871, 84461, 65960, 170147, 136745, 190039, 34749, 45796, 167761, 184898,
    22735, 212457, 172810, 1123, 113047, 134069, 128770, 200168, 45397, 129436, 134325, 96452,
    1167, 86032, 72444, 1065, 168422, 756, 203859, 66718, 125468, 24211, 2196, 52053, 174645,
    121900, 217324, 68494, 3152, 179524, 146976, 100860, 71623, 211247, 54535, 115777, 22426,
    18220, 50854, 33689, 127167, 2157, 108602, 178334, 45471, 42246, 241190, 73234, 223588, 9299,
    241182, 162766, 86452, 129621, 25823, 194743, 84886, 82184, 61692, 47442, 102768, 183165,
    3077, 3101, 92697, 92741, 215979, 53797, 23492, 28987, 109361, 182439, 66192, 42705, 217405,
    20363, 35130, 107353, 224407, 82449, 18712, 230851, 109501, 11642, 234122, 176296, 38852,
    10680, 185266, 188885, 2665, 155910, 250085, 181464, 220493, 131239, 234131, 234544, 191172,
    131778, 148451, 188261, 250101, 214587, 208166, 173385, 49040, 174869, 117291, 200843, 150834,
    250125, 250130, 210520, 243044, 161648, 189672, 94864, 249217, 233756, 155628, 161718, 49765,
    250148, 68561, 250019]
private theorem eq12 : m6 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-4, -3, -3) (0, 1, 1) c12
  = m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [167720, 31311, 332, 448, 50527, 170073, 64027, 45769, 207347, 44313, 129253, 571, 113167,
    84339, 150496, 25166, 63858, 41224, 1099, 19599, 1385, 8042, 65143, 227435, 43921, 66006,
    137808, 124915, 17766, 150043, 26789, 180898, 231786, 240253, 55977, 14608, 227984, 250165,
    57293, 250041]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [70295, 25139, 44313, 50525, 91592, 301, 64027, 448, 571, 120591, 91905, 183039, 28936, 107171,
    25582, 129261, 150982, 168901, 41166, 73345, 120328, 120516, 41224, 1103, 84339, 188307,
    163108, 138469, 67012, 86048, 170085, 65028, 184726, 192499, 150043, 227435, 107216, 26088,
    80936, 82168, 142288, 20221, 20266, 114236, 147824, 127965, 18867, 39301, 55977, 67462,
    242631, 131803, 226028, 178877, 57293, 141035, 158345, 16610]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [95799, 70295, 22607, 332, 170073, 25139, 448, 301, 91905, 44313, 40521, 28936, 120591, 25582,
    207347, 96196, 50796, 107171, 41166, 150496, 73345, 25166, 120516, 41224, 1103, 150982, 8042,
    79951, 69546, 41123, 995, 86048, 1385, 170085, 84339, 65028, 147539, 227435, 80936, 142288,
    20221, 98357, 20266, 10230, 24458, 128851, 114236, 147824, 127965, 151548, 246251, 178877,
    37477, 127084, 141576, 250182, 141035, 158345, 16610]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [30865, 31311, 44345, 448, 64027, 50527, 170073, 45769, 78734, 183039, 17016, 141792, 113167,
    25166, 63858, 95991, 129261, 180160, 8046, 73345, 99692, 129743, 86048, 137808, 140258,
    124915, 44789, 80760, 155781, 17766, 192499, 163108, 97940, 82168, 211281, 20221, 227264,
    147838, 134859, 39301, 223927, 55977, 242631, 238069, 49640, 239119]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [31755, 0, 95799, 139, 28430, 68972, 67959, 127364, 31771, 124863, 168386, 141091, 43921, 44313,
    180711, 149845, 124867, 70667, 25166, 22607, 283, 102095, 7104, 40920, 6980, 80698, 29411,
    229764, 70594, 31465, 225268, 332, 50796, 124915, 119851, 51049, 474, 22735, 40521, 100390,
    194732, 448, 25251, 207347, 28392, 79466, 34081, 168422, 26380, 170077, 108584, 180202,
    124845, 212457, 96196, 60036, 118284, 24314, 91640, 34565, 1065, 108838, 756, 155833, 129436,
    164545, 134325, 134430, 38561, 60220, 995, 120795, 128629, 120871, 172770, 190039, 150496,
    101640, 45397, 183675, 46516, 115239, 180942, 34984, 29993, 72762, 1167, 1107, 18043, 60010,
    175272, 1385, 84461, 127541, 168847, 2196, 34745, 45796, 167925, 167973, 138588, 226623,
    41224, 18220, 68419, 71053, 84602, 45097, 9096, 141872, 213212, 200172, 45710, 42581, 178334,
    174614, 219152, 19754, 160341, 192387, 185010, 46756, 134718, 134374, 134388, 20045, 84886,
    74217, 137629, 142288, 66451, 102851, 73884, 215979, 40095, 53797, 98357, 23492, 20266,
    234661, 182439, 35834, 96805, 184073, 150567, 42705, 242810, 118739, 54018, 194117, 217405,
    170623, 2514, 35130, 107353, 93334, 88205, 82449, 90774, 12008, 211247, 61196, 93006, 67053,
    230851, 113679, 195049, 158595, 176296, 4042, 127965, 151548, 77428, 4070, 42540, 148011,
    176760, 185266, 2665, 155910, 226358, 249929, 242702, 48014, 69918, 159650, 250204, 56433,
    153314, 191172, 177528, 116995, 222371, 62760, 14608, 232768, 250220, 250225, 213797, 178877,
    56998, 250252, 173385, 117302, 200843, 114902, 98889, 137251, 250125, 128310, 209016, 72248,
    238497, 249231, 127084, 202700, 141576, 6620, 106317, 233752, 97256, 21683, 161718, 124153]
private theorem eq17 : m6 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-4, -1, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [6789]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [6811, 6818, 97485, 70295, 22284, 78556, 7165, 7413, 120591, 91748, 150458, 40989, 18337,
    107171, 167761, 184898, 91905, 167185, 28936, 118261, 69010, 127167, 34294, 188753, 41166,
    73345, 120516, 87407, 95973, 73104, 170322, 79951, 96344, 167824, 76909, 86032, 72444, 41247,
    170085, 69174, 170147, 80936, 151228, 109361, 10230, 224407, 71623, 12027, 115777, 4021,
    217864, 246251, 148451, 163235, 37477, 174869, 117291, 135539, 250130, 243044, 161648, 250268,
    225023]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [6789]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [6789]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [167720, 23972, 22253, 30865, 44137, 6818, 40758, 25166, 17112, 50296, 31311, 64027, 192209,
    167824, 38533, 95818, 50527, 180711, 64003, 63786, 124867, 124845, 287, 7165, 25251, 150458,
    87407, 474, 31771, 76909, 80698, 17316, 63858, 50418, 179033, 170073, 78734, 134430, 64065,
    113181, 129253, 33578, 60036, 40920, 193562, 6980, 19599, 90892, 189096, 178387, 65313, 81462,
    34294, 50597, 22870, 7431, 86242, 59877, 120795, 24151, 164077, 140258, 158483, 571, 124915,
    7366, 168386, 41331, 7173, 7468, 164260, 129332, 1211, 120719, 610, 34037, 113167, 87435,
    168422, 113047, 194722, 134069, 118261, 45032, 137808, 120871, 147497, 8046, 23022, 66006,
    17723, 18043, 38886, 914, 33689, 118434, 756, 107211, 24314, 95991, 172810, 120760, 115042,
    108584, 158915, 28696, 155781, 65143, 17766, 31562, 164388, 84666, 3152, 194232, 92741,
    146976, 71623, 86032, 17576, 1123, 50871, 84467, 127167, 69174, 108902, 109053, 151132,
    193647, 200094, 159119, 198865, 45397, 195346, 42246, 241190, 189269, 97948, 219186, 101073,
    86452, 92214, 96486, 81221, 138588, 79654, 46208, 47475, 92697, 137432, 179524, 72513, 115734,
    39938, 197789, 163439, 106014, 99692, 100860, 211247, 59632, 41146, 193593, 72444, 27983,
    50854, 91699, 89757, 18474, 114310, 192285, 125204, 151592, 203859, 198799, 66718, 127817,
    45348, 108602, 2196, 172914, 174645, 196925, 46606, 232882, 98027, 70775, 60526, 40661, 81191,
    119899, 25849, 192517, 69497, 86651, 23483, 190173, 26154, 79809, 52698, 136635, 35370, 47457,
    96608, 112507, 211281, 23492, 19349, 10185, 90009, 109361, 117895, 26789, 134786, 99660,
    114599, 53027, 20332, 178468, 118739, 149441, 11462, 217405, 93300, 43757, 20363, 107353,
    169035, 125788, 82463, 32324, 93357, 54535, 112403, 109501, 115777, 11642, 107076, 218692,
    147460, 170787, 54676, 12269, 213357, 165149, 54812, 214478, 210129, 249878, 28772, 239872,
    177037, 250285, 135098, 233259, 250292, 142773, 20621, 137036, 148211, 249904, 157092, 231261,
    47820, 250085, 108328, 223927, 135241, 233409, 114798, 55977, 203117, 234552, 207045, 186258,
    216586, 225962, 146623, 214587, 183949, 183186, 15044, 208166, 49040, 250309, 68535, 249217,
    57449, 212047, 196548, 250325, 250343, 250148, 111860, 16377, 224277, 250356, 208611, 224292,
    87267, 58624, 124495, 89418, 176228]
private theorem eq22 : m6 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-4, -3, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [44099, 29130, 63825, 16848, 33530, 124863, 22796, 70690, 31465, 43921, 112959, 167866, 184224,
    17016, 231871, 31226, 1047, 134138, 65125, 201955, 164131, 164081, 156357, 201775, 65930,
    60010, 1385, 44795, 96099, 204019, 73781, 180942, 45909, 96452, 25684, 146531, 115002, 35785,
    134587, 99588, 11550, 68806, 79721, 84602, 129381, 51294, 197766, 1754, 193689, 179154, 24656,
    129472, 9299, 32063, 80931, 107297, 247482, 232247, 54372, 212411, 134562, 52255, 3202, 98346,
    182438, 119055, 32179, 61200, 230851, 24797, 181053, 82773, 74667, 54919, 183845, 250068,
    145990, 250373, 214515, 246657, 240162, 243563, 173385, 117291, 72283, 106516, 239119]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [31755, 22259, 23953, 6809, 97485, 22284, 63825, 124863, 31226, 149845, 97889, 129274, 44253,
    44345, 17016, 225268, 156356, 128770, 78556, 183039, 26372, 136745, 95973, 60220, 172740,
    65125, 180942, 193689, 96452, 70667, 22735, 80742, 60010, 84461, 129381, 44795, 64154, 162338,
    159011, 24211, 32428, 164545, 163108, 160341, 9299, 141892, 82184, 142299, 61684, 84974,
    102423, 242774, 99588, 227264, 32179, 230851, 214515, 75664, 173385, 117291, 106516, 239119,
    166610, 250019, 162045, 250399, 22060]
private theorem eq24 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [31755, 44099, 97485, 22284, 127364, 145448, 59188, 124863, 44253, 31465, 149845, 43921, 156356,
    17016, 129274, 225268, 45769, 78556, 26372, 127354, 136745, 29993, 38561, 118284, 60220,
    172740, 115239, 180942, 68494, 96452, 70667, 22735, 18220, 80742, 164131, 60010, 1385, 84461,
    190039, 52053, 164545, 193689, 160341, 73234, 24656, 79599, 223588, 9299, 194743, 61684,
    102768, 102423, 3202, 242774, 182439, 230851, 93014, 153314, 132014, 75664, 173385, 117291,
    250007, 72283, 239119, 49765, 124287, 249994, 250019, 162045, 250415]
private theorem eq25 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [44099, 22259, 6809, 22284, 29130, 63825, 97485, 16848, 33530, 31191, 22796, 114164, 78556,
    44231, 17016, 97889, 184224, 70690, 31988, 151684, 43921, 183039, 134138, 73879, 31226, 76864,
    44356, 64154, 231871, 146531, 61684, 120064, 99588, 109447, 31090, 68806, 60220, 79721, 80742,
    45148, 129381, 44795, 201955, 9640, 162338, 216895, 160341, 29654, 23416, 141892, 134709,
    142299, 84974, 134598, 98346, 67020, 115958, 198962, 82773, 74667, 250426, 250444, 199487,
    117225, 199536, 117291, 94897, 72283, 106516, 239119, 250019, 87293, 162045, 127295, 250399]
private theorem eq26 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [6789]
private theorem eq27 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [59103, 167720, 59116, 30865, 39810, 63825, 44145, 95818, 38481, 25166, 31245, 76864, 7007,
    63858, 38516, 107138, 40758, 70690, 43921, 44231, 167838, 179033, 38533, 28164, 17112, 42013,
    25169, 168386, 164011, 7091, 40920, 197578, 7383, 51013, 225279, 163923, 91574, 33572, 179088,
    173964, 140258, 72462, 17556, 208765, 207336, 7338, 687, 134138, 167866, 28110, 115042, 64323,
    51294, 91743, 80824, 50563, 159436, 134107, 129403, 158915, 8300, 65143, 41029, 231871, 84417,
    33719, 34453, 201955, 173709, 151684, 41331, 51364, 44702, 51192, 187690, 24116, 192268,
    45032, 97540, 79721, 59652, 65175, 127167, 69174, 118285, 60765, 25201, 65930, 59632, 1047,
    19599, 120715, 86032, 81462, 137808, 68806, 41146, 91838, 113181, 17723, 50854, 44991, 121180,
    198865, 19201, 42246, 19801, 39012, 29654, 60522, 187788, 101087, 184814, 187434, 134365,
    101139, 82254, 194232, 100484, 248442, 71623, 164874, 213190, 194792, 142244, 90770, 35594,
    93359, 248576, 135954, 8667, 69163, 192285, 237463, 167886, 149995, 164305, 60429, 200094,
    51984, 66733, 226474, 170219, 18536, 1604, 100976, 68479, 187827, 101998, 184996, 172914,
    52120, 216887, 98265, 73217, 73234, 45477, 182260, 154648, 89847, 138142, 114381, 25684,
    80931, 140462, 29811, 29255, 86651, 242755, 136799, 52209, 81800, 113222, 192568, 52641,
    98312, 65475, 66872, 174538, 147921, 61657, 212411, 102555, 138204, 89976, 35785, 134738,
    102852, 211281, 96658, 54142, 125788, 54158, 18690, 26902, 114341, 31541, 119970, 202004,
    203754, 87699, 223826, 66169, 115278, 203859, 198799, 121242, 2196, 45397, 52077, 26517,
    174645, 45897, 71261, 179154, 45508, 97940, 8608, 101089, 61580, 146531, 192517, 10958, 20016,
    129966, 9998, 130014, 26154, 188861, 52698, 102794, 136635, 46897, 10025, 52255, 35430, 25864,
    3223, 138506, 96641, 10105, 134587, 32561, 3426, 3442, 66537, 196966, 85038, 178468, 115620,
    91004, 11462, 53070, 85119, 3523, 122052, 99692, 229114, 112530, 102564, 53158, 128852,
    108152, 61297, 151132, 160392, 1541, 149320, 45348, 187708, 114354, 92038, 217131, 34994,
    138561, 180485, 23483, 174025, 54372, 200196, 35459, 33834, 68643, 168725, 10326, 149441,
    175709, 218402, 103044, 64533, 163439, 52342, 61200, 103081, 71739, 142400, 221428, 170787,
    142423, 71755, 230416, 88348, 20522, 229844, 157566, 12316, 219265, 200976, 195671, 243425,
    214837, 4174, 157614, 12410, 193804, 54812, 130549, 74667, 250452, 236716, 184189, 250465,
    109771, 20657, 13031, 250485, 74744, 250502, 41617, 122625, 219460, 130900, 250519, 160719,
    62427, 194943, 83333, 47758, 119081, 185954, 249021, 231261, 236378, 250534, 249050, 81085,
    250068, 217820, 194189, 216752, 79257, 116638, 237755, 152989, 55829, 223927, 55865, 236013,
    62618, 114798, 237769, 55946, 250548, 209454, 56226, 168871, 233472, 197886, 250572, 171561,
    122979, 153230, 237180, 21289, 165851, 242740, 250588, 129090, 199389, 234552, 128691, 72053,
    176569, 79388, 232211, 219708, 231479, 209002, 250603, 131826, 149544, 80360, 148485, 62889,
    146623, 139482, 230711, 245394, 94383, 144295, 56796, 199487, 226776, 199496, 248515, 183949,
    132133, 191349, 183186, 166153, 48936, 161506, 181816, 189370, 205044, 249779, 250617, 139595,
    153843, 243607, 250309, 94864, 186615, 63306, 250630, 250652, 72248, 57379, 126473, 249217,
    250658, 57449, 212047, 106516, 140002, 168245, 245102, 240072, 250682, 250691, 249307, 155017,
    230935, 215478, 135637, 178001, 249330, 77826, 140984, 205302]
private theorem eq28c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1, 1)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [155049, 215574, 214108, 105322, 250704, 95498, 208552, 250727, 246288, 166801, 221982, 197423,
    191981, 248219, 224292, 16448, 87267, 174322, 249841, 223435, 39686, 38155, 192041, 235500,
    149041, 231735, 38226, 150254, 249399, 172556, 250750, 85565, 234357, 124497, 203911, 200054,
    189523, 209540, 223503, 250753, 22060, 187679]
private theorem eq28c450 : m28c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1,
  1) c28c450 = m28 := by decide +kernel
private theorem eq28 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1, 1)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat := [6789]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-4, -1, 3) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [44099, 22259, 23972, 44116, 29130, 118214, 6818, 80698, 169390, 158461, 44400, 59170, 64003,
    180711, 50296, 22796, 87407, 127105, 7165, 30880, 114164, 22473, 64027, 6905, 196867, 72408,
    167211, 33588, 76909, 22571, 126859, 189758, 651, 65313, 34294, 134156, 184224, 158483,
    101960, 31191, 51480, 42383, 45097, 38886, 50605, 87435, 51146, 8046, 59877, 66006, 129332,
    193593, 1211, 124915, 78346, 155781, 134069, 17576, 120760, 170073, 164131, 113047, 172810,
    27983, 1065, 84467, 112322, 170096, 7728, 78748, 28619, 72444, 125106, 914, 17617, 33689,
    91699, 60110, 178387, 244153, 163692, 114310, 102686, 93207, 54174, 25432, 68835, 95991, 2673,
    100156, 45243, 60306, 25927, 61315, 86509, 9640, 66688, 84666, 162338, 78838, 8796, 188335,
    73781, 45934, 193687, 45450, 23416, 92214, 64464, 73593, 164947, 79809, 69309, 84966, 114518,
    112507, 174038, 147789, 134598, 92741, 100860, 121035, 18722, 102933, 118807, 54183, 106797,
    234101, 11642, 234113, 71080, 108902, 89757, 86285, 87682, 79897, 1881, 164388, 125204,
    112478, 1554, 66718, 157264, 127817, 108602, 53500, 112874, 174305, 19150, 201881, 42472,
    45434, 195346, 109069, 125145, 81533, 70775, 52517, 170469, 219186, 141892, 92376, 96482,
    81221, 119899, 25849, 54350, 190173, 47420, 142299, 3152, 99039, 107360, 108675, 214758,
    32179, 54535, 35173, 121594, 250780, 31090, 107076, 12208, 210129, 237603, 180296, 149472,
    250788, 82859, 138823, 228321, 128081, 171173, 250807, 190794, 107626, 175631, 141495, 47820,
    116559, 250085, 36786, 250820, 37122, 214515, 225962, 62813, 104412, 75563, 250837, 250857,
    203606, 239805, 94897, 166543, 235406, 228704, 235198, 111784, 205711, 239119, 33375, 249823,
    58527, 87293, 63673, 58691, 105639, 158330, 89418]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-4, -3, 1) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22346, 68971, 420, 31465, 33976, 78667, 247328, 64983, 50583, 73022, 23991, 97495, 39898,
    34555, 31250, 25140, 31268, 27996, 50681, 8092, 173994, 112337, 178337, 91687, 31808, 129510,
    134553, 7748, 32079, 29221, 18337, 187727, 117745, 204019, 180942, 29986, 163740, 101003,
    232247, 234086, 39215, 195078, 148, 18182, 73105, 76920, 34440, 102166, 73059, 42207, 184889,
    160367, 107048, 1754, 98027, 175562, 20042, 11025, 115002, 3141, 201775, 66908, 126916,
    129007, 109447, 220804, 121059, 150581, 67055, 160451, 190357, 217528, 250874, 168159, 209398,
    222937, 250373, 133052, 166613]
private theorem eq31 : m30 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -5, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [22253, 22239, 6809, 63758, 44141, 63786, 184566, 31771, 474, 78667, 39898, 189096, 97629,
    164081, 96129, 22870, 194722, 7248, 164077, 64154, 50418, 134430, 31332, 25879, 1112, 164260,
    18337, 45148, 178337, 187727, 108584, 192252, 113028, 218674, 79011, 189724, 84496, 31988,
    73105, 7826, 213152, 107049, 102236, 3033, 189269, 134709, 79654, 3141, 41411, 183275, 92697,
    109447, 24750, 234494, 102598, 147460, 54997, 203117, 250894, 207045, 250444, 117225, 148664,
    15456, 227843, 77810]
private theorem eq32 : m30 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -7, 1) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22253, 22239, 16840, 420, 63786, 97629, 23991, 59190, 39898, 189096, 17473, 29223, 50681,
    194722, 31250, 31332, 25879, 173992, 27996, 34555, 73074, 24193, 124863, 25140, 31465, 91687,
    129381, 8158, 129510, 8700, 204019, 193647, 218674, 2028, 113212, 180942, 3141, 79011, 84496,
    7468, 22955, 231718, 41103, 129817, 169417, 227405, 52452, 1754, 102236, 145638, 3033, 98027,
    189269, 175562, 77974, 107297, 52604, 138588, 232247, 115002, 79654, 41411, 134562, 102419,
    46208, 201775, 234086, 142380, 92697, 10158, 128993, 24750, 234494, 150581, 190357, 170939,
    54919, 236639, 203109, 250373, 207045, 250899, 15456, 77810]
private theorem eq33 : m30 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -5, 1) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22253, 41978, 63758, 44141, 44272, 68971, 474, 78667, 136253, 59190, 184566, 44605, 73022,
    184440, 31808, 194722, 31268, 25516, 101976, 31332, 18337, 112337, 45148, 178337, 59591,
    113028, 129510, 204019, 29986, 163740, 134709, 201767, 234086, 60013, 73105, 7826, 115357,
    213152, 160367, 107048, 127800, 101003, 175562, 232247, 20042, 79650, 3141, 46208, 66908,
    109447, 220804, 24750, 67055, 130410, 243269, 54997, 151326, 168159, 222937, 203109, 250444,
    117225, 148664, 77810]
private theorem eq34 : m30 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -7, 3) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [44099, 16840, 23972, 6818, 180711, 44400, 50296, 420, 31465, 6905, 6923, 30880, 64003, 33976,
    22652, 7165, 22796, 17289, 28500, 203412, 129291, 17473, 17503, 76909, 189758, 187313, 91543,
    140297, 112322, 34294, 27996, 156357, 39898, 50681, 31808, 196867, 124915, 51146, 7748, 29221,
    17517, 78346, 60110, 25140, 77950, 120855, 1211, 173992, 8158, 124863, 129387, 34555, 102166,
    25347, 178387, 173974, 60058, 120760, 164131, 231718, 78766, 164162, 53233, 28619, 42383,
    27983, 914, 45243, 170073, 244153, 163692, 129510, 204019, 102686, 68395, 232247, 126916,
    107830, 39215, 109165, 68835, 32079, 40997, 119690, 125068, 60306, 91687, 91699, 19608,
    137957, 9036, 87682, 168444, 250048, 84666, 134462, 213277, 184889, 194059, 2028, 73177, 2932,
    53500, 180881, 188335, 1754, 180942, 189962, 39923, 203447, 66413, 81191, 119899, 64464,
    167979, 198895, 164957, 81233, 201775, 234086, 246356, 217482, 250926, 11550, 214758, 234494,
    150581, 35629, 32179, 234101, 11642, 234113, 18182, 107664, 73260, 121720, 184834, 1454,
    78404, 227405, 227423, 227339, 66718, 187811, 192307, 157264, 138014, 2077, 2093, 127817,
    53532, 19150, 201881, 45934, 19754, 102236, 69267, 158985, 195346, 218381, 84845, 127483,
    102296, 98027, 129462, 214809, 175566, 99563, 179371, 80020, 77974, 107297, 81782, 52604,
    73593, 54350, 11025, 115002, 226598, 3062, 120024, 200947, 93207, 112507, 105906, 129007,
    130097, 190279, 18722, 35173, 121594, 250780, 107077, 205589, 181013, 12175, 228233, 189552,
    138679, 183845, 31392, 236639, 138823, 207225, 249484, 110108, 243893, 20733, 20744, 194910,
    248841, 250928, 190794, 250956, 205729, 13589, 249904, 168159, 157092, 20920, 93488, 236540,
    47964, 143376, 222898, 131265, 250373, 78465, 225962, 62805, 227984, 250960, 250988, 101387,
    113148, 240162, 80561, 233952, 199693, 250857, 173856, 196568, 80629, 162724, 172564, 201717]
private theorem eq35 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-4, -1, 1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [31754, 79445, 70297, 22279, 63802, 97495, 17128, 22346, 81139, 59222, 17343, 70617, 64983,
    44252, 137679, 198063, 172721, 158481, 645, 40434, 7120, 237568, 31827, 189635, 33588, 25532,
    25288, 32013, 31268, 29146, 183228, 7956, 50725, 112337, 168820, 147538, 22473, 64063, 120329,
    51103, 95991, 46389, 38886, 25557, 120810, 34440, 65125, 8092, 176719, 174307, 99232, 92367,
    92214, 47442, 79809, 102782, 69309, 84966, 106454, 160451, 209580, 23578, 239925, 137181,
    40366, 139712, 156213, 246120, 162071]
private theorem eq36 : m35 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -1, 3) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [22231, 22253, 29130, 63802, 80698, 118214, 87407, 31250, 114164, 22571, 120503, 44116, 127105,
    64027, 169390, 97629, 59170, 33588, 64065, 17576, 59877, 31827, 87435, 60036, 25879, 84602,
    38886, 84467, 113047, 134069, 172810, 193593, 168820, 25927, 155781, 65125, 73074, 147538,
    8700, 218674, 45450, 3033, 115515, 247482, 147789, 79011, 10158, 167211, 22473, 108800, 66006,
    95991, 84496, 2673, 7468, 100156, 129332, 125106, 17617, 129817, 169417, 164388, 46453,
    174305, 225682, 42472, 151213, 77238, 60480, 81533, 70775, 92214, 192387, 151160, 140467,
    47420, 79650, 152024, 69309, 41411, 183275, 92741, 107360, 119055, 82449, 130337, 222430,
    234924, 235861, 82859, 143992, 56461, 137171, 246657, 225094, 249601, 171837, 239805, 148852,
    77810, 241747, 89418]
private theorem eq37 : m35 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -3, 1) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [31754, 70297, 22231, 22571, 63802, 28399, 81139, 59222, 31827, 237568, 127105, 29146, 645,
    44116, 65009, 42018, 8165, 32013, 97629, 31268, 189645, 7120, 8312, 134069, 194807, 146646,
    59988, 193593, 25557, 50725, 168820, 73074, 8092, 1597, 42472, 45450, 102768, 10158, 93244,
    167211, 51103, 108800, 84496, 68419, 84602, 136728, 17617, 128629, 65125, 61413, 162345,
    179807, 176719, 2966, 35311, 174307, 151213, 81535, 219193, 92367, 115515, 61625, 134727,
    47442, 41411, 183275, 107360, 220804, 65534, 54185, 12027, 93014, 249073, 143992, 137181,
    148451, 236097, 249601, 6014, 246120, 162071, 200810]
private theorem eq38 : m35 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -1, 1) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [79445, 22279, 29130, 22346, 158461, 31250, 97495, 87407, 22571, 112959, 81139, 120329, 169390,
    64983, 70617, 127105, 59170, 64027, 198063, 44116, 64065, 17576, 126859, 645, 42018, 73022,
    23991, 31268, 183228, 29403, 158481, 31827, 59877, 33588, 172810, 38886, 87435, 32013, 134069,
    134553, 188250, 78748, 60036, 7956, 193593, 136728, 18337, 50725, 112337, 25927, 84467,
    155781, 8092, 150303, 66688, 45450, 25829, 69309, 84966, 22473, 7728, 183038, 51103, 65936,
    66006, 164018, 95991, 46389, 72444, 125106, 17617, 1065, 34440, 71080, 38750, 87738, 89757,
    66682, 1881, 9640, 164388, 1554, 176719, 174307, 73777, 42472, 29986, 45434, 163740, 81535,
    70775, 92214, 190173, 47420, 142299, 79809, 117849, 147789, 134598, 92741, 107360, 220804,
    160451, 54185, 106797, 54533, 234680, 23578, 130337, 12208, 222430, 217528, 214881, 82859,
    128081, 250874, 175623, 137181, 211699, 225092, 171839, 250837, 166613, 156213, 87293]
private theorem eq39 : m35 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -3, 3) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [22259, 63758, 41978, 29130, 50296, 169390, 68971, 158461, 44272, 44400, 114164, 98118, 474,
    420, 228, 22796, 30880, 31250, 22718, 22473, 78667, 188250, 197, 25140, 64983, 196867, 72408,
    33588, 64027, 148, 167211, 184566, 17312, 29573, 50418, 31268, 23991, 180711, 184440, 6980,
    126859, 73022, 141265, 97495, 134156, 101960, 38886, 187383, 59877, 23022, 70627, 45097,
    17525, 31808, 87435, 155781, 184713, 73059, 87407, 129332, 158481, 42182, 34440, 25605, 8046,
    22571, 120760, 914, 170073, 167268, 25516, 101976, 65313, 173994, 18337, 27983, 112337, 1065,
    188665, 178387, 154719, 7748, 28619, 100156, 119690, 29484, 73105, 178337, 163692, 129510,
    102686, 175149, 232247, 65261, 114519, 234086, 51103, 95991, 46389, 120795, 51110, 17617,
    1375, 81488, 9619, 168444, 9640, 117745, 112478, 213277, 162338, 160367, 157264, 175568, 8796,
    127800, 145496, 73781, 189962, 29986, 163740, 101003, 81535, 121398, 182319, 64464, 194596,
    69309, 84974, 201767, 66908, 147789, 107795, 122044, 222672, 126916, 108675, 175982, 195078,
    106797, 32179, 73681, 184688, 174495, 164018, 68835, 1013, 2673, 45243, 164131, 96053, 71080,
    184834, 89757, 86285, 87682, 121744, 203476, 1881, 64194, 78404, 66688, 1554, 107048, 2089,
    24597, 45696, 92010, 9712, 19117, 108602, 2933, 164700, 122276, 53500, 147859, 19150, 134248,
    192378, 193687, 19193, 158985, 195346, 70775, 219092, 51849, 152166, 170469, 136315, 175562,
    47313, 179516, 96472, 92214, 47338, 119899, 25849, 9893, 52606, 251006, 20042, 101133, 190173,
    46128, 52668, 47420, 78083, 142299, 79809, 82298, 35370, 174038, 155894, 121517, 192612, 3490,
    11421, 130238, 2508, 101729, 107353, 169035, 151244, 121035, 39215, 220804, 99496, 121059,
    214758, 102933, 67055, 203732, 160451, 54533, 234100, 170772, 74438, 236680, 12208, 130410,
    207470, 217528, 74543, 192670, 54770, 243269, 103295, 114644, 114660, 31392, 116172, 82859,
    251021, 128081, 184092, 83299, 103755, 250874, 168159, 200368, 175623, 236540, 98417, 222937,
    251034, 56323, 176544, 37122, 236248, 186291, 225962, 62828, 224886, 250444, 104412, 63025,
    75620, 197309, 133052, 228704, 214006, 196494, 166613, 156213, 199918, 166792, 206788, 112076,
    174968, 183525, 239609, 58450]
private theorem eq40 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-4, -3, 3) (0, 1, 1) c40
  = m40 := by decide +kernel
private noncomputable def c41 : List Nat := [6789]
private theorem eq41 : m40 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -5, 7) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [22279, 44116, 23972, 44141, 59170, 135840, 64003, 59190, 247328, 7165, 6818, 34294, 31191,
    150458, 80698, 50959, 44605, 59811, 183210, 192228, 113028, 164947, 92741, 6907, 41989, 17268,
    66006, 172810, 1211, 45148, 60013, 168819, 84467, 72946, 113047, 81153, 42207, 115311, 79897,
    169060, 108895, 188327, 180943, 96482, 81221, 54350, 105993, 32633, 109447, 54183, 103164,
    251044, 160698, 122665, 190794, 239325, 116681, 36786, 224600, 206608, 235220]
private theorem eq42 : m40 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -7, 5) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [44099, 187297, 22279, 79445, 23972, 59170, 22346, 247328, 34294, 172721, 6905, 39898, 7165,
    120329, 189758, 51348, 31191, 1166, 34377, 192228, 81153, 1211, 136728, 50725, 33689, 125068,
    60306, 150303, 184889, 138014, 170300, 188327, 52517, 225623, 241508, 164947, 54183, 251059,
    190794, 117225, 199769, 251080]
private theorem eq43 : m40 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -5, 5) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [6789]
private theorem eq44 : m40 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-8, -7, 7) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R03.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (1,2,4) (-4,3,3) (0,1,1) R03.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (1,2,4) (-4,1,1) (0,1,1) R03.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (1,2,4) (-4,3,1) (0,1,1) R03.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (1,2,4) (-4,1,3) (0,1,1) R03.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done1 : Certified 17 23 dirs17 dirs23 (1,2,4) (-2,1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-1,-1) (0,1,1) R03.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-3,-3) (0,1,1) R03.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-1,-3) (0,1,1) R03.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-3,-1) (0,1,1) R03.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (1,2,4) (-4,-1,-1) (0,1,1) R03.union m6 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-5,-5) (0,1,1) R03.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-7,-7) (0,1,1) R03.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-5,-7) (0,1,1) R03.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-7,-5) (0,1,1) R03.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (1,2,4) (-4,-3,-3) (0,1,1) R03.union m6 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-1,-5) (0,1,1) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-3,-7) (0,1,1) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-1,-7) (0,1,1) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-3,-5) (0,1,1) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (1,2,4) (-4,-1,-3) (0,1,1) R03.union m6 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-5,-1) (0,1,1) R03.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-7,-3) (0,1,1) R03.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-5,-3) (0,1,1) R03.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-7,-1) (0,1,1) R03.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 23 dirs17 dirs23 (1,2,4) (-4,-3,-1) (0,1,1) R03.union m6 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 17 23 dirs17 dirs23 (1,2,4) (-2,-1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done27 : Certified 17 23 dirs17 dirs23 (1,2,4) (-2,1,-1) (0,1,1) R03.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done29 : Certified 17 23 dirs17 dirs23 (1,2,4) (-4,-1,3) (0,1,1) R03.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done31 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-5,3) (0,1,1) R03.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-7,1) (0,1,1) R03.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-5,1) (0,1,1) R03.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-7,3) (0,1,1) R03.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 23 dirs17 dirs23 (1,2,4) (-4,-3,1) (0,1,1) R03.union m28 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-1,3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-3,1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-1,1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-3,3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 23 dirs17 dirs23 (1,2,4) (-4,-1,1) (0,1,1) R03.union m28 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-5,7) (0,1,1) R03.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-7,5) (0,1,1) R03.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-5,5) (0,1,1) R03.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (1,2,4) (-8,-7,7) (0,1,1) R03.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 23 dirs17 dirs23 (1,2,4) (-4,-3,3) (0,1,1) R03.union m28 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done28 : Certified 17 23 dirs17 dirs23 (1,2,4) (-2,-1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done35 done40
private theorem done0 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,0,0) (0,1,1) R03.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done28

theorem complete : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,0,0) (0,1,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo2.R03.NegX

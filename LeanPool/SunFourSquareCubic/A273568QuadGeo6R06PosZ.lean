/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R06Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R06.PosZ
/-- Packed bitset 0 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask0 : Nat := sunMask% [
  "g120/a4ffa585ffd4c4ffe486ff9f84ffa4ffffff9dffb595ff95d5fff5c4fff495fff584ffcfc4ffa4e7f",
  "fe6f6ffaf94ffc585ff8495ff958cff84ffffff04ff048cf9fc0f1207ffffff851084ffffff0c70240ff00",
  "49d9ff54410f604f0f40f1f4fffffff453405f6ba2f041f0504900fc414840c1004ffffffeeefaf37fa376",
  "62fa6e6e67f362226g12/26f23eb73ff7662af62622f626226f373337afa626ffaebf26222737b377af26e",
  "6fe2226ffffff155f35f5f934ffffff85813f263b26ffffffcccfec95f1359511fd440ff50461f404036f2",
  "40324fffffff667ef0411f5ffffffb627f60c0124ffffff166ff614f9f60cfff486b1ff9fb9fdffffff0e2",
  "5f424f5f49531fdffffff24b1f444e7fff425f4fff5f4ff23ff4f21f515b9f5f4a5f40c21f4ffffff555fd",
  "d15f9f55557559f995f151155g12/ddfddd9513f55511f51571f5g12/bf9fddf7337ff5d5f51591559515d",
  "53d5355ffffff04ff8d04f81c04f20cf4f01f04f01cffffff0cff2c0ff00c9df9fd45f0fc04f0fc04f24f0",
  "cf00c37f72ef6f22f04f90f45f00c94f58c0cf00cffffff845fffa6fa3f84f69ff6afbf84021fffffff8c0",
  "2ffc4f65fb553ffc482ff8402ff8c8adf84021f8f061ff6223ff4021f84a21f8406ff9ff31fffffff0d4f0",
  "40cfff40c0ffccc801f8d888cffffff4c6c661df115dd11f54d00f4ffffffac024f0c10840ff404fe622f1",
  "c000dffb3378c04845c4c44ffffff0c4f0f0cf81f0c0a0f8c805f0c800fffffff0cf0af1ff1ff9f11ffcd4",
  "0ffffffff0c024f0c014f2f2e2ffe222f0c40ff0c80ff8c849f4c000fffffff8cff8d9cfcff8c8e8dfffff",
  "f8c8e8dffffff9f9dbf8ffc8fbd9dfdccccfd8c8cfd8c8ecf8c8c8f8d9ccdffbfbf8c8c8d8c8c8dffffff9",
  "d9f9dffffff476f3415f935040234a4803fff0034g12/4ff0359511f5448ff4ffffff4412ff0400360584f",
  "4f6223f0400378c98bc8424b40c2034fffffffdff9c9df9fd8cfa8c8cf89f8cf88cffffffaefaae8cffac9",
  "df9fdccfcfc9df9fdccffcf8cf88c8ffc8cfefbaf8cf8cd9df9fd9dfdfd8cf88fffffff0d4f0c0df85c4c0",
  "6fc8c801f4e444fffffff0c002c0cf0fcbd31fd6c04fcffffff0f0f4f4c000c0d070efffffffc000d0d80f",
  "f9d159f0c00fcffffff04ff0f04f89f042a8f84f81f444ccfffffff0c082f04f80fddddffffffff0408ff5",
  "44e5f04280f0d0d0ff62aff04081f048c0f940cff8f888fffffff36ff7f04fefe048a16ffffff448237fff",
  "fff0c823615f3179793f74483f6f4f2f615b35f0c8216f5c616ffa27f048257048236848f974cc656fffff",
  "f266f2604f91f040b068c899f040104ffffff0c81f4ffffff9511f54421f40501ff0f034f040104150544f",
  "fffff8c89fdffffffcc8dad0f0104ffffff044f0684f8f6440af684881f140826ffffff0c2f2615f917951",
  "9ff6408f61519f7040a4ff48c06151d17f62a2f44cc47048c06ffffff2f080efffffff44f14f5f915f4f20",
  "4f4821ffc8004fffffffc0024fcf00cf511f5f511f7f515f5f4024ff5200ff50504ffffffff2005fc8104f",
  "cff8cfc0024fffffffccffcfcf9fcfccefcfc88fffc88fcfffffffc88fcfefffffdfdfffda8fcfc88fcfc9",
  "afffc88fcfd8cfdfeeafffdddfdfc98fefc8cfcfc88fcg12/67fff626a3f6a6a3ff2623f6fffffffeabfe7",
  "6f7f6f733f7feabff2623f63733ff26a3f667f7f6f623ff2627f726bff6fe2ff62f23ffffffff266ff6fff",
  "fffaf8e8ca4a01f2e0015ffffff2c002435f115b511f56400f4ffffff260fff240004654644f622af24000",
  "5358004a505842c0104ffffff165f9454f8141cf21fd48f1f140014ffffff5c2f3494f85495f1ff7623ff1",
  "c00fc140f5f150014150614f6223f3f80f514801cf404947e667fffffff26ffa62ffb3626a226e6e67faea",
  "aaeffffff2eb23626f32eb7b3f766a2f626a2f626a26f2eb22627b726f6a72fffffff26b226b7b7b72fa32",
  "6ffffff0f4f0f04f81c95531f84c81f04c0fcffffff0c442cf6f22e9551fdf640fdffffff44425f04c00e0",
  "5440cf6662fffffff04c00c955d9d0c400cffffffa66f26c4ff54842f04f6af7fd51f1fffffff8c8f24cff",
  "f4cd55ff5c40ff4840ff4951f5f951f1d850f14f73f3fa40f05848f04840f84ac1f0g247/04ffa404f8b61",
  "442a684e0bfa66aa6ffffff0c41b44ff4e4f553f54640f40c40f40442ef44f4e405f4a4f662ff0464a58ec",
  "8ac8c4fa40c40a4ffffff"]

/-- Packed bitset 1 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask1 : Nat := sunMask% [
  "g120/84ff8584ff94c4ffc484ff9f84ff84ffffff9dffb595ff9595fff5c4fff495fff584ffcf84ff84e7f",
  "fe6f6ffaf84ff8584ff8495ff958cff84ffffff04ff048cf8fc0f1205ffffff041004ffffff0c10240ff00",
  "4951ff54410f404f0f40f1f4fffffff051405f6322f041f0504900f8414840c1004ffffffaeefaf26fa372",
  "62f26e6e67f262226g12/26f236b73ff76622f62622f626226f3733372f2626ffaabf26222737b337a626a",
  "6fe2226ffffff155f35f4f934ffffff84813f262326ffffffcccdec15f1359511f5440ff50401f404036f0",
  "40124fffffff6676f0401f5ffffffa627f60c0124ffffff046ff404f9f404f3f484a1ff9fb9fdffffff0c2",
  "1f404f1f49531f5ffffff0421f44467fff421f4fff5f4ff23ff0f21f515b1f5f425f40c21f4ffffff555f5",
  "515f9f55557559f915f151155g12/ddfddd9511f55511f51511f5g12/9d9dddf7337ff555f51591559515d",
  "51d1155ffffff04ff0d04f81c04f20cf4f01f04f01cffffff0cff2c0ff00c9df9fd44f0fc04f0fc04f24f0",
  "4f00c27f72ef6f22f04f10f04f00c84f58c0cf00cffffff844fffa6fa3f84f21ff6af3f84021fffffff8c0",
  "2ffc4f65f9513ffc402ff8402ff8c8adf84021f8f061ff6223ff4021f84821f8406ff9ff31fffffff0c4f0",
  "40cfff40c0ff48c801f8c888cffffff4c44641df1159d11f54c00f4ffffff0c024f0c00040df404fe222f0",
  "c0005ffb3378c04844c4444ffffff0c4f0f0cf81f0c020f8c801f0c000fffffff0cf02f1ff1ff9f11ff4c0",
  "0ffffffff0c024f0c010f2f262ffe222f0c00ff0c80ff8c049f0c000fffffff8cff8d8cfcff8c8e8dfffff",
  "f8c8c8dffffff9f9dbf8ffc8d9d9dfdcc8cfd8c8cfd8c8ecf8c8c8d8d8c8dffbfbf8c8c8d8c8c8dffffff9",
  "d9d9dffffff044f3415f93504023484803fff0034g12/0ff0359511f5440ff4ffffff04027f0400340504f",
  "4f6223f0400358c88bc8404b40c0034fffffffcff9c9df9fd8cfa8c8cf89f8cf88cffffffaefaae8cff8c9",
  "df9fdccfcfc9df9fd8cffcf8cf88c8ffc8cfefbaf8cf88d9df9fd9dfdfd8cf88dffffff0c4f0c0cf81c0c0",
  "2fc8c801f4c444fffffff0c002c0cf0fc9d11fd4c00fcffffff0f0f4f0c000c0d050cfffffffc000d0c80f",
  "f9d159f0c00fcffffff04ff0f04f81f040a0f84f81f444c4fffffff0c082f04f80fddddffffffff0408ff4",
  "44e5f04080f050d0ff62aff04081f04880f840cff8f888fffffff26ff3f04faf6048216ffffff048217fff",
  "fff0c823615f3179593f74482f6f4f2f615935f048216f58616ffa23f048217048216848f974cc656fffff",
  "f266f2604f91f0403048c899f040104ffffff0c01f4ffffff9511f54401f40401ff0f034f040104050504f",
  "fffff8c89fdffffff8c8d8d0f0104ffffff044f0604f8f6040af684881f040806ffffff0c0f2615f917951",
  "9ff4408f61519f7040a4ff40806151d17f62a2f444c47048806ffffff0f0806fffffff44f14f5f915f4f20",
  "4f4801ff40004fffffffc0024f4f004f511f5f511f5f511f5f4024ff4000ff50504ffffffff0005f48104f",
  "cff8cfc0004fffffffccffcfcf8fcfccefcfc88fffc88fcfffffffc88fcfcfffffdfdfffc88fcfc88fcfc8",
  "afffc88fcfd8cfdfeaafffdddfdfc88fcfc8cfcfc88fcg12/66fff62623f6a6a3ff2623f6fffffffeabfe6",
  "6f7f6f733f7eeabff2623f63733ff2623f667f7f6f623ff2623f726aff6f627f62e23ffffffff266ff6fff",
  "fffaf8a8ca4801f240015ffffff2c002435f115b511f56400f4ffffff240fff240004654444f6222f24000",
  "5248004a405842c0104ffffff144f1414f81414f21f948f1f140014ffffff1c0f3414f01495f1ff7623ff1",
  "400f4140f5f140014150414f6223f1f00f5148014f404947e667fffffff26ff262ffa3626a226e6e67faea",
  "aaeffffff2ea23626f226b7b3f766a2f626a2f626a26f26a22627a726f6a32fffffff26a226b7b7b72fa32",
  "6ffffff0f4f0f04f81c15531d84c01f0440fcffffff0c402cf6f22e9551fdf440fdffffff04425f04400c0",
  "5440cf6622fffffff04c00c95559d0c400cffffffa66f26c4ff54840f04f6af3f951f1fffffff8c0f24cff",
  "f44d55ff5c40ff4840ff4951f5f951f15850f14f73f3f840f05848f04840f848c0f0g247/04ffa404f8b40",
  "442a484c0bf2662a6ffffff0c40b44ff4e4f551f54440f40440f40442ef44f4e405f4a4f662ff0440a58cc",
  "8ac844fa40c40a4ffffff"]

/-- Packed bitset 2 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask2 : Nat := sunMask% [
  "g480/7ffff5fffffdffffffffbfffffbff7g17/5df9ffdffffffdfffffffbg51/5fffff9g11/dfbfffffbf",
  "ffffffff3ff7ff3ff5fddffdfdg15/7fffff7g14/5ffffdffffffffbff5g258/bfffbg15/bf3fffffffbg1",
  "1/bfdfffffffff9f9fffffbfdfffdfff9f9fdg11/1fffffffbfbg135/5fff5f9ffddfffdf5fdfddg14/3g1",
  "1/9fddg17/7ffffdddg13/dg35/bffdg16/bg23/ddfdg20/ddffbfbfffffffffbg33/77dffdbdfff73ffff",
  "dfffff777g12/5ff5g23/7ffffffff9g23/bffffdg16/dddffffdg16/bg11/bffffffdg30/dfff9dffffff",
  "dfffdg12/dg16/ddfffdg30/bffffffdffbg17/bfdfffddfdffffbg11/9dg10/9g13/5fff5f9ffd9g10/dg",
  "14/3fffff1ffd9g15/9fffffff5ffffd1f9ffdffffffff1fff1fffffffbf9g57/9fff9f9g21/dfffff9fff",
  "ff9fffffffdfffdg145/7fff7fbg21/3fffffff7fffffbffd1fbffdg18/5ffffd1fbffd9g42/5fffdddfff",
  "71fffffffffb73g10/73ffffd9dfffdf5fffffffffdfffff75ffff51fffbf9g11/dg11/9dg252/7ffff7ff",
  "ffffffdfdffffdg23/dddfffff7g20/dd5dffdfddffffff7fff55ffffffffdffdg12/5ffff5dffdg10/bff",
  "fffb7f7ffffff7fffff9ffdfdg12/9f9dg10/d5ff9f9ffdffffff3ffff7ffffffffdffdg12/7ffff7bfffb",
  "fffff3g11/bfffffffbfff3f3fff3g29/7g25/bfffb7g18/9ffd9fffd79f9ffdfffff7ffffffffbfffbfff",
  "f7bfffddg17/7dfffd5dfbfffbg19/bfdf9g17/7fdg21/3g11/3g19/9fffffffff7fffff3fdg15/7g385/"]

/-- Packed bitset 3 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask3 : Nat := sunMask% [
  "g618/dfbg21/3ff7g23/7fffff7g14/5ffffdg11/5g288/bg13/dfffffffff9f9g15/9f9g13/5fffffffbf",
  "bg149/dfffdfddg14/3g13/ddg17/7ffffdfdg13/dg103/dfffbfbfffffffffbg44/7fffffdg20/7ff7g23",
  "/7ffffffff9g23/bg95/dfff9fffffffdfffdg12/dg62/bg17/bfdfffdffdg16/ddg10/9g34/dg14/bffff",
  "fbfffbg15/9fffffff7fffff3f9ffdffffffffdg13/9g57/bfffffbg21/dfffff9fffff9g193/7ffffffff",
  "fbffffdg18/5fffff1g58/7g24/3g10/dg17/75ffff71fffbf9g11/dg11/9g393/bg15/7fffffbg17/9f9g",
  "15/9f9fffffffff3ffff7ffffffffdffdg48/bfff3fbfff3g29/7g25/bfffb7g27/7g35/dg17/7fffff7ff",
  "bg23/bg57/3g19/dfffffffff7fffff7fdg15/7g385/"]

/-- Packed bitset 4 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask4 : Nat := sunMask% [
  "g606/9g11/dfbg21/3ff7g23/7fffff7g14/5ffffdg11/7g258/bfffbg25/bg13/dfffffffff9f9fffffbf",
  "dfffffff9f9g13/5g151/bg29/7g11/bg77/bffdg40/dg24/dffbfbfffffffffbg35/dffdfdfffffffffdg",
  "20/7ff7g32/9g23/bg23/dffffdg28/bg42/dffffffdfffdg34/dg30/bg27/bfdffffdfdg16/9dg10/9g19",
  "/bffd9g10/dg14/bfffffbfffbg23/5fffff1fbg15/5fffffffffbg57/bfffbfbg21/dfffff9g169/bg35/",
  "bfffbg23/dffffd9fbg50/ddg29/7g28/75ffff51g17/dg391/dffdg10/bg15/7fffffbg17/9f9g12/dff9",
  "f9fffffffff3ffff7ffffffffdg25/bg25/bfff3fbfff3g29/7g25/bfffb7g18/9ffdffffffff9ffdg23/7",
  "g23/7fffff5ffbg521/"]

/-- Packed bitset 5 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask5 : Nat := sunMask% [
  "g600/5g17/dg17/3fffff3fffffdg41/7g16/7g280/bfffffffbg11/bfdfffffffff9f9g15/9f9fdg19/bf",
  "bg135/5fff5g11/7g19/3g11/9fdg25/dg93/ddg26/bfbfffffffffbg34/7g15/dfffffff7g12/7g35/9g4",
  "5/dg73/dfffdg41/ddg44/bg19/dffffffdg28/9g34/dg14/bfffffbg19/9g15/9ffdffffffffbg11/bf9g",
  "57/bfffff9g21/dfffff9fffff9g282/5g10/3g11/3g11/7g10/dg18/5fffff5fffbf9g23/9g258/7g15/d",
  "g54/7fffdfdg12/7ffffffffdg20/5g14/bg15/7fffffbg17/9f9g15/9f9fffffffff3ffff7ffffffffdg2",
  "0/7g10/3g11/bfffffffbfff3fbfff3g29/7g25/bfffb7g48/bfffbfffffbfffddg18/dfffffdg25/bfdf9",
  "g17/7g23/7g11/3g19/9fffffffff7fffff3fdg15/7g385/"]

/-- Packed bitset 6 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask6 : Nat := sunMask% [
  "g618/dfbfffffbg15/3fffffdffffdg36/5ffffdffffffffbff7g278/bf3g21/dfffffffff9f9g15/9f9g1",
  "3/1fffffffbfbg183/bg97/bg23/ddfdg24/bfbfffffffffbg50/dffffff7g13/7g35/9g23/bg95/dfffbd",
  "ffffffdfffdg75/bg17/bfdffffffdg16/ddg10/9g34/dg20/3fffbg15/bfffffff5fffff3fbg11/7g13/b",
  "g57/bfffbf9g21/dfffff9fffffbg11/dg173/bg17/bffffdg18/dfffff9fffffbg65/3g11/7g10/dg11/d",
  "ffffff5fffff1fffffbg11/dg11/9g393/bg21/bg17/9f9dg14/9f9ffdffffff3ffff7ffffffffdg43/bg1",
  "1/3fbfff3g29/7g25/bfffb7g26/dfff9ffdg28/ddg18/dfffffdg27/df9g41/7g11/3g19/9fffffffff7f",
  "ffff3fdg15/7g385/"]

/-- Packed bitset 7 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask7 : Nat := sunMask% [
  "g246/9g33/efffffff9ffff5fffff61ffff51fff6fffffff5g27/86g26/bfffffeg25/bfffbg12/7ffffe7",
  "6ffff73fffbg13/7fffffffffafeffff72g133/9ffffeffffffffbdg16/efffafffff9ffdfdg11/ecfefff",
  "fffdfdg12/dfbffdffffffffaffefffdg170/eff7feg15/7ff7ff7ff6ff7ff7g28/eg18/afffbg27/a7g10",
  "/dfffffffff9f8fffff8fdf8fffff8f9g11/9f1g151/bg13/eg27/bg17/3fefefffffffffefffffffff7g1",
  "1/bfeffffff7eg13/9ffdffffag36/dfdfffdfdffffff9f9fdffffd8fafbfffffffffbfffbg17/bg13/dff",
  "dbdff8fffbf8dg20/6ff73f9ffdfdfffff4ffffffff97ff7fff3f1f9g21/affff6ffe5g14/9ffffdffffff",
  "bfffbg17/efag16/dg12/bfffffag11/9ffffdffffffbfffffffff8g13/dffdg28/afffbffffefffdfffff",
  "dfcffffff9f8fdfdffdfdg14/9f9dffffffbfff9fffedg14/affd9fffffffbffdg16/afff2fffag15/adff",
  "7fff5fbffd0f2g11/7g13/afffffedg46/efffbfffbf9f9ffffffffeffffff9fbfdf8fff9g17/dfffffffb",
  "f9f9g23/bfffcfffffcf9g15/efffffffff9g10/cffcfff9fffff9fff8d9g25/cfafffcf8g13/8ffffeg28",
  "/efbfffbffffdfffffdfeffffff9fffdffffd8f9g11/dfffdg16/d8g16/ddg11/9g16/76ffff72ffffdfff",
  "ffdfffff5fffff74ffff50g17/1g16/53g133/effffeffffffbfeg17/effffffffeg14/efffbfffffag17/",
  "bg13/effeffeg135/dffdfcffffffdf9g17/bfffbffffe9ffdffffffff1f95fc3fffff5ff5f51f8fffffff",
  "ff3f9ff7ffffffff8ffeffe7g18/beffafffffeg17/bf7f3ff72eg11/6fff7f6bfaffffff7277g23/bfffb",
  "7fff76g13/9ffd9fffffff9ffd9g16/77ffff76fdffdfffffdffffffff4ff75f0ff50fag27/9ffff50g13/",
  "cfffffffafffffag17/af6fefffefdfdfffffffffdfdfff9f9f7f9fff3fcf8g11/df7fffffffafafafffdf",
  "7g367/"]

/-- Packed bitset 8 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask8 : Nat := sunMask% [
  "g246/bg41/bffffdffffff1ffff5ffff7g35/dg259/bg13/bg21/bg10/dg21/dg19/dg270/bfffbg39/dff",
  "fffffff9f9fffffdfdfffffff9f9g13/5g151/bg119/bg71/bfbfffffffffbg38/dbdffffffbg23/7ff7g3",
  "2/9g52/dg78/dffffdg33/dg28/bg29/dfdffffdfdg16/9dg10/dg19/bffd9g10/dg16/bfff3g27/5fffff",
  "1fbg11/7g77/df9g19/dfffff9g53/bg51/dg13/dg27/dg21/bg35/bg27/dffffd9fbg50/ddg11/9g16/77",
  "g28/75ffff51g17/dg235/bg158/dfdffffffffbg17/bfffbg17/1f9g12/dff9f9fffffffff3ffff7fffff",
  "fffdg25/bg27/bf7f7fff7g28/77g30/7g18/bffd9fffffff9ffd9g16/7fffff7ffdg20/7dffff5dfbg27/",
  "dg493/"]

/-- Packed bitset 9 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask9 : Nat := sunMask% [
  "g305/7g40/c7g81/7fffff73fffbg25/eg144/eg53/efffffffffdg35/dg173/7feg27/7g31/eg22/bg39/",
  "dg11/9fffffdg11/9g11/df3g257/eg83/afffbg13/bg17/bg16/dg10/dg47/dfffffff7fff9g26/6fffdg",
  "30/bg17/eg71/8g75/dffffffdg16/9fbg11/dffffdg18/9g27/bfffffffeg29/0g93/9g25/bg119/eg29/",
  "efffffag18/eg28/eg34/d9g34/d8g16/ddg11/9g16/76fffffeg22/7fffff50g34/dbg138/eg35/eg59/e",
  "g152/dg17/bg23/9g12/dffff9g11/bg11/dg25/bg27/bfffffff6g28/72g35/eg16/d9g10/d9g16/77fff",
  "f76g22/7fffff50g29/dffffdag487/"]

/-- Packed bitset 10 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask10 : Nat := sunMask% [
  "g374/bg31/bg23/7fffff3fffbg13/7g555/dfffffffff9f9fffffbfdfffffff9f9g13/1g193/bg41/7g80",
  "/dfdfffdfdg15/dffbfbfffffffffbg50/dg20/7fff3g12/5g18/1g23/bffff7g71/dg30/dg86/dfdfffff",
  "fffbfdffffdfdg16/ddffffffbfff9g34/dg20/3fffbg15/bfffffff5ffffd1f3g11/7g71/bfffbg21/bfd",
  "fffff9g17/dg45/df9g39/dg13/dg27/dfbg55/bfffbffffdg18/dffffd9fbg15/dg47/dg17/7fffffbg16",
  "/dffffff5ffffd1g17/dg235/bg167/dfdg21/bg17/9f9dfdfffffffffdff9f9fffffffffbg13/dg55/7f7",
  "fff7g12/7ffffffffbfffffff7f7g23/bfffb7g30/9ffd9g28/dg18/dffffddg29/9g53/7fffffffdg11/d",
  "fffffffff7fffff3fdg15/7fffffffbfffbg373/"]

/-- Packed bitset 11 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask11 : Nat := sunMask% [
  "g293/5fffff7fffff5g40/d7g75/7fffff77ffff73fffbg13/7g16/73g537/dg11/dfffffdfdfffffffffd",
  "g11/df3g274/dg41/dfdfffdfdffffffffdfdffffd9fffbg13/bg17/bg52/77g12/5fffffffff7ffffff3g",
  "30/7fff5g19/dg47/dg52/9g64/dg10/dfdffffdg30/dffffdg17/d9g10/dg16/bg31/5fffff1g34/dg78/",
  "dfffffbg29/dg125/bg58/dg18/dffffd9g34/d9g16/dg12/9g16/77ffff77g10/dfffff5fffff75ffff51",
  "g17/7g16/53g387/dg17/bg23/ddfdfffffffffdfdff9g23/dg25/bg27/bfffffff7g28/73g34/77g16/d9",
  "g10/d9g16/7fffff77ffffdfffffdg11/7dffff59g29/dffff51g487/"]

/-- Packed bitset 12 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask12 : Nat := sunMask% [
  "g138/dg17/bfffbg25/9g23/9fffdfffffff9fff9g13/1fff1g21/ddg14/9ff99f9f9ff7ff9ff79ff9ff1f",
  "ff5fffffff5fbd37g18/dfff9g27/3fbfffffffff7b3g16/bbfff7g12/bfffffb7fff7f7fffbg11/7f7fff",
  "bb7g19/7f7f35g15/bffff7bb7ffffffffdfffdff9bdff5dg17/b7fff7b3g43/5f7g15/dg10/dffffff3f7",
  "fffbffffddf7g11/bfff7g23/5f7g14/7g12/df5ffdffffffff7f7fdff9ffff5b5dg18/bf5fffff1fffbff",
  "bg14/bfbg15/bffb7fff5fdg133/dg25/5fdfffffffff7fffdfffdfff5fffffdfffffdg11/5fdfdf5fdfff",
  "ffffff7fdfffffffff7g137/df1g16/bfffffb1fffffff3fffffbffbff9f5g15/5ffbffff5f5f7fff3ffff",
  "fff5g13/df9g13/9g25/dffdg15/dffbf9dfffffffdffffff9fffffffdfffbf9dffffffff9ffdfdbf9ffdg",
  "22/37ffffffbffb3ffff9fffff9f7g12/dff9bg12/7ffffff5fffffffffbf1ffff7g12/bfffbg23/9dg22/",
  "ddffffffbfffbf9fffbdg18/dg11/9fff9dffffff9fffdfbffffd9g17/bfffbfffffffffbg21/bffbfffff",
  "fffbfbg55/bg13/3fff3fffffffbffbfffff9g14/3ffb3f9ff99g15/9fffdfff5fff7b3f1ffdffffffff1f",
  "f9ffffffff9g17/bfff7g23/3g13/9fff9f9ffff7g12/9ffb5ffffb1fffff17fffffffffb57fffb379fff9",
  "7g256/55fffffffffb3g10/91g10/d7ffff9ddfffffffffbf7fffdfffffb5ffffb1ffffd1g10/b57ffff77",
  "ffff9g154/bfffffbg32/bffbfffffbfffffbg14/bg29/7ffff7g15/dg31/7ff5ff5ffffff7g13/5fd5fff",
  "fff7f7f557fdf75ff5g20/5fffffffffbffdfdfffff79f5ffffff7fffff9ffffdffffffff7bffffffff1ff",
  "fffff5bff1f5ff5ffffff3ff9f73fffffff5g15/3ffff7ffffffbfff3g11/bfffffff3fffffbfffbfbg10/",
  "7ffffffbfffffffff7f3fff37g18/bfffb7g33/bffffd9fdffffffbfddfffffbbfff5dffff5fffffffff7f",
  "fbdffffbdf5f5dddg12/3fdbfd9f5f9g17/77ffffffbg15/5g11/3fffffdfdffff7fffff79fffff9fff5ff",
  "fffffdfff57g10/5fbfff379fff9g373/"]

/-- Packed bitset 13 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask13 : Nat := sunMask% [
  "g160/bg49/bg11/bfff9g373/dg28/dg17/ddg41/7g16/7g12/dfdg24/bg22/dg27/bfbg23/dg185/dg11/",
  "dg15/dfdfdg161/dg43/9fdg18/bffffff5g13/7g55/dffdg20/ddg26/bf9dffffffffbfffffbf9ffdg33/",
  "bfffffdfffff9f7g12/dffdg32/9g17/bg52/dg17/dg30/dg22/dg22/bg45/bg55/bg28/bfffffdg20/9ff",
  "9g16/9g15/9ffdffffffff3g11/bg17/bg41/9fffff9g20/bdfffff9fffff9g16/bbg264/dfffffffffb3g",
  "10/91g11/7ffff9ddg15/dfffffb5fffff5fffff9g17/77ffff9g160/bg35/bfffffbg71/dg31/7g26/dfd",
  "g11/77ffff77ffdg20/dg36/9ffffdg30/dg11/3ffff73g23/bg15/3g11/bg13/bfffbg29/7g25/bfffbg3",
  "9/d9g17/bbfffddg17/bffffffdg19/bfdbffbfdf9g41/7g11/3g19/9fffffffff7fffffffdg401/"]

/-- Packed bitset 14 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask14 : Nat := sunMask% [
  "g138/dg21/bg49/9g11/bfff9g147/bg13/3g17/bg23/7fffffffffbg13/7fffbf7g19/7ffff7g23/7g20/",
  "dg189/dfdffdg12/dfffffffff7g21/dg27/bfbg15/bfff7fffdg229/dg149/7g43/bg27/7fffff7ffffff",
  "f7g55/dffdg21/dfffffffdg18/bfbfffffffffbfffffbf9ffdg22/77g15/dfffffdf7g29/7g18/3ffff7g",
  "12/bg27/dg77/bfffffffdfffdffffffdg68/bg55/bg17/7g16/dg18/bfbfffbg15/bfffffff5fffff3f3g",
  "11/1g57/bg13/bfffbf9g21/dfffff9g17/dfffffbg264/5g21/d1g11/7g18/7fffdffffff5fffff1fffff",
  "3g11/dfffff77ffff9g378/5g36/bg35/3ffff7ffffff3ffff73fffffffdg15/7ffff7g22/bg13/bfffbg1",
  "2/7g16/7f7ffff7g18/bfffb7g38/ddg22/ddg18/dfffffdf7g17/bfffffffdf9g17/7g23/7g11/3g19/9f",
  "ffffffff7g11/7g11/7g385/"]

/-- Packed bitset 15 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask15 : Nat := sunMask% [
  "g210/bg15/dg282/7g15/dfdff5dg24/7g43/dg28/dffffff7f7ffffffffddg41/7g16/7g12/dg20/dffff",
  "fb7g19/bfffffffbg21/bfbg205/dg29/dfdfffdg159/dfdg22/bffffffff7g11/9f5g23/5f5fffff7ffff",
  "fff7g13/dfdg42/dg15/dffbf9dg26/bf9dffffffffbfffffbfbg33/bffbg11/9f7g15/dg13/7g18/1ffff",
  "7g16/bg24/dg23/dg17/dg30/bg11/bfffffbffffd9g21/bfffffffffbg120/bfffffdg23/dg28/7fff1ff",
  "dffffffff3g11/9g17/bg45/df9ffff7g16/5fffff9fffff17g10/77g268/ddfffffffffbbg10/99g16/df",
  "dg15/dfffffbffffffdffffd9g23/dg160/bg32/bffbfffffbg71/dg31/7ffdff7g20/dfd5ffffff7fff77",
  "7fdf7dffdg20/dfffffffffbg11/bf7ffffff7g10/dfffffffffbg20/5ffff5ffffff7ffff73g23/bg11/b",
  "fff3g11/bg47/7f7g23/bg44/9g22/5dffff7g12/bg26/7fdffd9f5fdg41/5g11/7fffffdffffff7fffff7",
  "g10/dg11/77g396/"]

/-- Packed bitset 16 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask16 : Nat := sunMask% [
  "g210/9fffdg11/9g13/9fff9g41/bfbfdfffffdfffdffdff3fff5fffffff7fff3g51/3fbg11/3g17/bfff7",
  "g19/7fffffffffbg17/bf7g23/bg23/b7ffffffffdfffffffbfff5dg24/3g163/dffffdffffffff7f7ffff",
  "dffffff5dg20/7fffffffffbg17/bfbg23/7g135/dg27/dg65/dg193/bf7g25/7fffff7fffffff7g29/dg2",
  "8/dg21/dg14/dg23/dffdfdffdffdg22/bfffffffbfff3g10/df7g16/bg12/7g18/3ffff7g12/bfffbg23/",
  "bdg34/bfffffbg19/dg11/bfffbfffffff9fffffbffffdbg17/bfffbg45/bg55/bg34/dg40/9fffdg11/3g",
  "11/1ffdffffffffbg45/bg17/bf9g17/9fffdfffff9g17/dfffffffbfff9g258/dg10/3g10/d1g10/d7g18",
  "/7fffdffffff5fffff5fffff3g11/dfffff77g198/bg29/bg50/dg31/7fffff7g23/7ffffff7fff55ffff7",
  "5g23/dg21/df5g36/1g11/7ffff7ffffff7ffdf73g23/bg11/bfff3g11/bg17/bg12/7ffffffbfffffffff",
  "7fffff77g18/bfffb7g39/dg11/dffffffbfff5dffff5g39/7fdfffff5f9g25/bg15/7g11/3fffffffdfff",
  "f7fffff79fffff9fff7g11/77g12/bfff77bfffbg373/"]

/-- Packed bitset 17 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask17 : Nat := sunMask% [
  "g138/dfff9f9dffbffffffffdffbfffffbfdfffffddffffdffffffdffdfddg14/bf9dffffdfffdfbfff9fb",
  "fffbfffffff5fff5fffffffbfff3g29/bf9ffffff7fdff57fdff1fff5fffffff77ff3ff7ff3f1fff1g10/d",
  "9f3g25/3fbfffffff773f37g16/bfb73ff7ffbfff77fff7f7ff7fb7ff3fbfbf37g10/773fff77bfffffff3",
  "f3fffffff555f77g12/bfffbf373fb7ffffffffdfffffffbf951dfdffffff577fff159f7fb5ff3dfffffff",
  "7ffff1d9df5g144/d55fddfffffff77f7fdffddf951d55g18/d55ff5d5fdf5d77df5g12/bfbfffffbfffff",
  "ffff9fff5fbf5dd7bf7f7g140/7ffffffffbff5ff1ffffffffdg10/b5fffff5ffffdfffff9dffdf9dffffb",
  "fff3ff7ff7fffff1f9fff1g139/7fff7fffffffbfff7g31/bf7fffff7fffffffff3fffffbfff7fff7f7fff",
  "ffff3g11/bfffff7g11/ddffddffffffbfbfbfffffff9d9f9dg10/bfffffbffdfdfdddddfdffffff9ddfdf",
  "bdfd9fbfbfffffffbfbfbfbf9fff9dffffffbfbfbfffffff57ff75ffffffb7ff3ffdfdfffffdb5g16/bfff",
  "ffff55fff5fffffffdffffb7ff3f37fff7f7ff7fddfdff9fffbdbffdf73g12/dffddg13/dffdg17/bfffff",
  "bfdffffdddfffddffffddfffdfbfffffbfffbfffffff9fffdf9ffffdbfffffbfffbffffffffd5fdg13/bff",
  "fbfdf5ddg20/d3dff7ffdffffffff1f9fdffdfdbfffbg10/dfddfffffffbfdd9f7f3g10/7ff7fffffffb73",
  "ffffdfdbg14/d7f7fffffbfddfdfffffffff77dff55ff5f95fd3f3fbf3ff77fff1dfdg11/dffbfbfbg19/b",
  "fffbffffffffdffbffffffffdffffffffbfbffffffdg10/bfffdffdff9g13/bdffdfffffbfbfff9g25/bff",
  "fbfffdf9f9fdfbfffffffffdfffffffff9fdfffdfffffdfdfff9fdfdf9fff9fbg25/dfbfbfffbg31/dg12/",
  "dffbfffffbf9ffdfffdfdffdffdff9dffdffdfd9fbfffbfffffbfddfddf9fffbfffffffbfffbffffffff5f",
  "ff7fffffff7ff3fffff9ffdfd15fffffffdff7fffffbffffffff5fdf7fffdf5ffff5ff5fd1ff7ff37g10/5",
  "5ffff17g19/ddg16/ddffffdddfffffffffddg10/dfdfffdbfffffddfffd9ffffdfdffffbg29/bg33/773g",
  "22/73ff7ffbfff777ff7f7bfffbg12/77fff3fbff77ffff7ff7fffff3fffffffff77fff7ffffffbfffffbd",
  "fdg15/dg10/b7fff575fdf5ffffff37ffffb5fdfd77fff7ffffff3ffdf5fffff5ffffff3g11/dfffddffff",
  "ffbfffbfdddf9g14/dffbg15/bfffdfddffbfbfffddfdbfbfbfffffbfbfbf9dfdbfffbfffdd9g14/7fff7f",
  "fffffb7bf3fffffffbfbfbg17/bff7fff7f7bff7ffffffbfbfffbfff7f7fff77ffff7fffffff3fff37bfff",
  "b77fff7fffffff7f5f5fffffffb77f3f9dfd9f1fddfffffffffd5g10/55dfff75dffffffff55df5f95fd5f",
  "fffffff77f3fffffff1fff1fff5d9f7fff3g19/b77f3fffffffd51f7ffffffffddf3fffffffd55fffd59ff",
  "fdf5fff959f7ffffffff73f3ff73f3fbd9f7fbfff7fbf7fbfbf3f3g247/57fffdfffffff7ffffffffbffff",
  "fbg11/bg12/557fff55ffff5d7ffffd7fffdb7ffb7f7ffff9fffbd9fffbfbffff73fffbfffffff"]

/-- Packed bitset 18 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask18 : Nat := sunMask% [
  "g240/5fff5g43/9g11/dfffff5fff5fffffff7fff3g23/9g27/bg11/bf3g17/bg23/7fffff3fffbf7g11/7",
  "fffff7g259/dfdffdg12/dffdffffdf5dg20/dffdfffdg20/bfbg19/5fffdfdg161/1g19/bg29/bg15/1ff",
  "fff1g139/7fff7g43/bg17/3fffffffff7fffff7fffffff7g55/9ffdg21/dfdfffdfdffffff9ffffffffdf",
  "fbfbfffffffffbg33/77g15/dfffffdb5g16/bg12/5g16/3f3ffff7g17/dbffff7g17/dg34/bg12/dfffff",
  "dffffffdfffdg11/bfffffffdg10/dg22/dg21/dddg21/bffffffdffffffff9fffdffffdg18/dfffffffbf",
  "ffdg17/7g16/dg24/bg19/7fff5fffff3f3g11/3g75/bg19/bfffdfffff9g17/dfffffbfbfff9g179/bfff",
  "fdfffffdffffffffbfffdffffd9fbfffbg11/dfffffbg41/dffffd1g11/7fffffbg10/dfffffdffffff5ff",
  "ffd1fffff3g11/5fffff5g229/bg149/dffffdg12/dfdg39/dfddffbffffffffdffbfbfffffffffbfdg11/",
  "dg20/7ffffffffbg11/bfbg17/bg12/7ffffffbfffffffff7f7g23/bfffb7g30/9ffd9fffddg22/ddg14/7",
  "fffdffffddg23/9fffdf9g53/3fffffffdg11/dfffff9fff7g11/7g11/7fffff7fbfffbg373/"]

/-- Packed bitset 19 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask19 : Nat := sunMask% [
  "g240/5fff5g55/5fffff5g39/dg41/7g41/7g23/7g17/7g515/5g31/dg33/5fffffdg139/7g65/7g57/ddg",
  "20/dfddg21/dfdfffdfdffffffdfdffffffddg47/77g23/5g29/5g119/dg41/dg20/dfdg21/dfdg37/5fdf",
  "fffffdg30/dg17/7g16/dg41/dff7fff7ffffdg138/dg11/dg33/dfdfffdg33/dfdfffdfdfffffffdg27/d",
  "g72/dffffffffdffffffffddg17/dg30/7g16/dfffff57g10/7g16/df7fffdf5ffff7ffffddg17/55ffffd",
  "g379/dg17/dfdg39/dfddg11/dg16/dg11/dg127/7fffffff7fdf5g16/ddfffdg11/dg11/ddfffffdfffff",
  "fff5fdf7ffffdg24/dfffdfdfffff7g55/dfdg11/dfffdfdg23/dg267/7ffffdg47/5ffffff7ffff5g11/d",
  "g17/dg11/7g12/"]

/-- Packed bitset 20 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask20 : Nat := sunMask% [
  "g157/dg17/dg11/dfffffdg16/ddg14/dg13/dfff5g11/7g31/dffffff7ffffdffdff7fff7fffffff77ff7",
  "g25/7g36/7ff7g41/7g29/7g11/7fffffffddg23/7g12/dg10/7ddfdffffffdffffff5g23/dfdg146/ddff",
  "fdfffffff7ff7ffffdfff5fd5dg19/5fffdf7g44/5g11/7g152/7ffdg20/7g44/dg161/7g65/7fffffff7g",
  "17/7g11/dfffdg21/dfddg19/dfdfdfddffdffffffddfffffdffdg23/ddg22/75g10/7ffdfdfffffdf5g25",
  "/5fff7fffffffdg10/77fff7g17/dffffff7g30/dg33/dffffffdfffffdg23/dfffdffffffdg151/7fffff",
  "dfdg41/dffd5ff7fffffff7g11/5dfdg51/dg47/dffdg14/dffdg11/dg280/d57g10/7g18/7fffdffffff7",
  "fffffdfffff77g10/57ffff77g43/dfdg27/dfffffffdfffffffffdg290/ddg13/ddg16/dg22/dfddfffff",
  "ffffdg18/dg11/dfdg18/7fffffff7ff7g32/7fffff7fff7g22/77g23/7g33/dff7ffdg10/dg10/7ddfff7",
  "dg39/7fffdfffdfdg38/ddf7g11/7fffffffdfdffffddfffdfdfffdfff7g11/7ffffffffddf7g17/7g247/",
  "dffffdg47/5g12/d7fffffffffdf7fff7ffffffdffffdg11/7g12/"]

/-- Packed bitset 21 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask21 : Nat := sunMask% [
  "g138/dffffffdg22/dffffffdffffdffffffdfffffdg17/dg28/dfff5g43/dffffff7ffff5ffdff7g27/7g",
  "10/ddf7g131/d5dg21/777g22/55dfdffffff577fff55fffffdfffdfffffff7ffff5dfdfdg144/ddfffdg1",
  "2/dffdffd5ff5dg18/d57ffdf5fdffd7fffdg30/dfff7fff7dffff7f7g152/5ff5g20/5g10/dg12/dg20/5",
  "fffff7g229/7g17/7g11/dfffddg19/ddfddg19/dfdfdfdfdfdffffffddfffffdfddg19/dfffddg19/7ff7",
  "5g23/5g24/75fff5fffffffdg23/dfdfffffffdfffdff7g59/dffffdddfffddffffdg24/dfffffdffffdg1",
  "9/ddg21/df5fdg25/7g11/5ffffffdfdg15/dfdg11/ddg74/77fff77ff7g14/7ffff7g102/dffdg14/dffd",
  "g11/dg33/dfffdfdg27/dfffffdfdfffdfffffffffdg27/dg39/dg30/dfdffdffdffddfffffdfddg13/ddf",
  "ddg26/dg26/77g25/dfdf7fffffdfffffffdfddg17/55ffff77g38/dffffddg28/dffffffddfffdfffffdg",
  "171/7g47/57ffdf5ffffff7ffffffffdfdg23/5ffffff7g11/dg19/dg39/dfddfffffffffdfdg16/dffdff",
  "ffffffddg15/7g47/7fffff7g32/7fffffff7fff7g37/dffdff5g25/5dg15/dfffffdfdg20/dfffdfff5dd",
  "f7g35/d57g23/7fffd7ffffff5fffd5g17/7fffffddg11/7fffff7g249/d7fffdg47/5g12/d7fffffffffd",
  "g12/dffffddg10/7g12/"]

/-- Packed bitset 22 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask22 : Nat := sunMask% [
  "121faf765fefffffff565f6f1a5faf131fbf521f7f92ff6f565fff12ff3f575fff131fff321f2fffffff52",
  "1f2f565f6f9fffaf165f3f131fafdb9fbg121/12f84032f8f0ffffff13f95f12fff512f96f9afacf9fffea",
  "12f8f032fa725efcf513f8f2f6fc4fffffff12f84a12f9f09ff8c81ff84012f840f2f940723222319399ff",
  "ffff74544f701f01303ff0301fff33f042ffffff3af8107754f47110f0351311ffffffffdcce321120bff8",
  "89347000301024f0110f545454g12/77777f557f75555d555456fff6f6565454fdffffff565cf45554f47c",
  "5c55ffffff545456565574dffcdc5f55f7fffffffe7f7610304f303f8ffffffff0300f107f2f10380f1032",
  "4f1ff04f1030ff10f81f7676ff5130ff30300fffffff51300f16352f9ff88f10f60f30300fdcbd8f989e8c",
  "333fb3ffffff5654cf545fc5ffffff5f16cf52f4c21014f910fc905674f4115ff0301480g12/9e9df89ffd",
  "b91054f4181c80fffffff676feb015f8ffffff1815ff949ff9301fff1496ff92f4fe1814fe11fdfb5674fc",
  "ffffff3014f8ffffff5456fe1f15fafffcf8f154f81f15f8ff15ff52102430108dfffffff0100f101f0ff0",
  "d8043236ffffffff1010fff0ff14765ff61190f4301004ffffff10f0061311249ffa8e105f04ffffff5151",
  "0c9c9888g12/98b8cfbbffab999fa8dcdacf9bf9db9898f898f898dedffc999af8bf9888ffffffdcdcdefa",
  "99b8fffbea98d888dcdcccfa998a11d8c23098c2ffffff54dc4f9cffdf109a4210bbffffffff1f98ff54fc",
  "5ed6dcf6119cf2319953ffffff1098c212df62fff8da10d8523098425f99431014003014f2g12/989f8910",
  "9e0010f64f32f66250f4f0f0fc105654f41114f8f01400g12/3377a2ffffff3276f2101400541510b1f111",
  "303080ffffff3030ff703f013139f070325f32f042fffffff0ff107e74fc3931f03030f0ffffff70f0f276",
  "f564ffffff3f700031300070bd0011f33130f280ffffff10f20f10ff0f10fa2810f26f12f24f10f2f015fb",
  "5177f7f7fffffff2f222ffffff10f30216f3f09ffaf810f24010f20870f700ff10c0g13/150cfd11fc9101",
  "8c05456cf1af0c2ffffff11f8f45654f4111ff23010c8ffffff3232e61211e89ff8c810d0c01090c05011f",
  "232322fbabaafffffff323faf7f3f6f323a2f7676ff32f26f7676ff33ff3f7676ff3333ff32f22fffffff7",
  "676ff7677ffbffeaf32723f32322ff2332f30f00230f0affffffff4f4ff30ff0130fa0030f24f32f052fff",
  "fff30f810f6f4f473f0f131f000ffffff30f0f232f162bff88830f0f130f410f8fb88327b22f6f7e6fffff",
  "ff2f32f327f2f327b2236f3ffffffff3273f232fb327e77f63373f3767f66ffffff327322g10/ee3273223",
  "2f322727336babaaab898ceffffff98bc8f989faf98988af89ecf9bf9db9898fa98f89adedcfe9998faf89",
  "c8affffff98988ededdee9ffd8affffffb8988ed89d8e1030f3303181ffffff9fb88ff0ff0156fc4510324",
  "f12f243ffffff11f8515674f59f70f1303001ffffff1030035677659ff989ffffff10b003503101b850403",
  "81080ffffff5c544f989ff9fa3b22ffffff1af04affffff98fff05e54f41910f0381400ffffff5c10025a1",
  "5209ff8a8185000181000591911141040351fc8ffffff16125f941f6534f84f15124f17ff423430f014ff5",
  "056f4ff9dfcf8bdf9d9ffffff1430421f11609ff8c8fc50f25410405419403f32f23f32f2ffffffbfffff3",
  "f3ff33f3bf33f36ff3ff2f23f32f23ffaf67ff7ff7f32fa3f32f2ffffff3fb2f63f33f2bffafb7f77f73f3",
  "2f27f73f2989cf8bfbefaffffff9d9dffffffff989cfad99fff9afcfa989cf8dcfcfcdfdcfcbffefaf8fcf",
  "8ffffff989ffebf9ff89ffcf898ddf8989cfad99dff149280309f88ffffff54d64f109f01119af01292ff1",
  "2f24254d6f410fa1056f6f41992f0f8b200ffffff109302ffffff9ffa8811d3131f930254d7443f10023f1",
  "080ffffff3f300f1f1f411f180f5f564f1ff8425f55f41ff8105f54f45fd4f43f1080ffffff3f14023f3f2",
  "fffffffff50085ff0085f15009a9aa93014e1fffffff111bf101faf1498a11092ef12f0eb3010f110f8b15",
  "f5cf59110f13010a1ffffffb232a3321fa19ff8f91051a91111bf5011ag241/57ff44321f82fffffff33f1",
  "f9a9f89121f08131f5f9fffda121ff056ff54575ff5131ff03aff04ffffff121f02121f20dfffcc1a5f005",
  "67f44521f40"]

/-- Packed bitset 23 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask23 : Nat := sunMask% [
  "121f2f765fefffffff565f6f121f2f131f3f121f7f12ff6f565fff12ff3f565fff131fff321f2fffffff12",
  "1f2f565f6f9fffaf125f3f121f2fdb9fbg121/12f84032f8f0ffffff13f95f12fff112f94f9afacf9fffca",
  "12f8f032fa7256fcf513f8f0f6fc4fffffff12f84212f9f09ff8c81ff84012f840f2f940323222311191ff",
  "ffff74544f301f01301ff0301fff32f042ffffff30f8107654f43110f0311111ffffffffdcce321120bff8",
  "8930500030100070110f545454g12/77777f555f55555d555456fff6f4565454f5ffffff5654f45554f474",
  "5455ffffff545456565574dffcdc5f55f5ffffff76777610300f303f8ffffffff0300f103f0f10380f1032",
  "4f1ff04f1030ff10f81f7676ff1130ff30300fffffff10300f12312f9ff88f10f00f10300fd8b98f989c88",
  "3337b3ffffff5454cf545fc5ffffff1f16cf12f4c21014f110fc905654f4111ff0301480g12/9a9df89ffd",
  "991054f0101480fffffff676fe3014f8ffffff1014ff101ff9101dff1016ff12f4fa1014f811fdf95654fc",
  "ffffff3014f8ffffff5454fe1f15f8fffcf8f054f81f15f8ff15ff101004301085fffffff0100f101f0ff0",
  "18043232ffffffff1010fff0ff14565ff41110f4301004ffffff10f0061211249ff88c105f04ffffff5011",
  "04989888g12/98988fbaffab989f88989acf9bf9db9898f898f898dedffc9998f8bf9888ffffffdcdcde9a",
  "99b8fffbaa98d888dcdcccf899881098423098c2ffffff54dc4f98ffdf109842109bffffffff1f98ff54fc",
  "5656dcf61198f2319953ffffff109842129f62fff8da10d8521098425f99431014003014f0g12/989f8910",
  "1c0010f64f32f66210f4f0f0fc105654f41114f0f01400g12/323722ffffff3276f210140050151031f111",
  "303080ffffff3030ff303f013039f030325f32f042fffffff0ff107674f43131f03030f0ffffff30f0f276",
  "f564ffffff3f700030300070310011f31130f280ffffff10f20f10ff0f10fa0010f24f12f24f10f2f011fb",
  "1177f7f7fffffff2f222ffffff10f30212f3f09ffaf810f20010f20050f300ff10c0g13/010cf101fc1101",
  "8c05456cf12f0c2ffffff10f8d05654f4111ff03010c0ffffff3232e21211e09ff8c81050c01010c05011f",
  "032322fbabaafffffff323f2f3f3f2f323a2f7676ff32f26f7676ff32ff3f7676ff3333ff32322fffffff7",
  "676ff7677ffbffaaf32723f32322ff2332f30f00030f08ffffffff4f4ff30ff0130f80030f24f32f052fff",
  "fff30f810f6f4f431f0f130f000ffffff30f0f232f120bff88830f0f130f010f8f988327322f6f7e6fffff",
  "ff2732f327f2f327b2232f3ffffffff3273f232fb327677f63373f3767766ffffff327322g10/ee3273223",
  "27322727332babaaab8988affffff98988f989f8f98988af89acf9bf9db9898fa98f89adedcfe9998faf89",
  "88affffff98988adeddee9ff98affffff98988ad8998a1030f1303081ffffff9fb88ff0ff01547c4510324",
  "f12f043ffffff10f8115674f51f30f1303001ffffff1030035675659ff989ffffff1030015031011810003",
  "81080ffffff5c544f989ff9fa3b22ffffff1af042ffffff18fff05e54f41910f0381000ffffff1810021a1",
  "1209ff888185000181000591111141040341fc0ffffff14105f141f4114f84f14124f16ff421410f014ff5",
  "056f4ff9df8f8bdf9d9ffffff1410421f11609ff8c8f450f01410405411403f32f23f32f2ffffff3fffff3",
  "f3ff33f3bf33f32ff3ff2f23f32f23ffaf27ff7ff3f32f23f32f2ffffff3f32f23f33f2bffafb7f77f73f3",
  "2f27f33f2989cf8bfbefaffffff999dffffffff989cf8999fff9afcfa989cf8dcfcfcdfdcfcbbfefab8fcf",
  "8ffffff989ffa9f9df89ffcf898ddf8989cf8d99dff109200309f80ffffff54d64f109f01109af01092ff1",
  "2f24254d6f410fa1056f6f41192f0f09200ffffff109302ffffff9ffa8811d3111f930054d7441f10003f1",
  "080ffffff1f100f1f1f011f180f5f564f1ff0425f55f41ff8105f54f45f54f43f1000ffffff1f10023f3f2",
  "fffffffff50001ff0005f11009898a93010a1fffffff111bf101faf1018a11012ef12f0e31010f110f8b15",
  "f54f51110f13010a1ffffff3232a3121fa19ff8f91051a11111bf5011ag241/56ff44321f80fffffff31f1",
  "f9a9f89121f00131f5f9fffda121ff056ff54575ff5131ff032ff00ffffff121f02121f20dfffcc125f005",
  "65f44521f00"]

/-- Packed bitset 24 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask24 : Nat := sunMask% [
  "g249/dfag25/affeffffffff6fff2ffff72fffff7g40/46f2fffff2fff6g259/bbdg29/dfffdfdg34/bg16",
  "/9fdfffdg135/bfffffffag17/6bffffff7feffbffff3fffbf677g11/7g16/bffafffffff77ffeff77g18/",
  "bg26/6g11/45ffff4ff9ff65fffff9g23/9f2g20/5g26/eg12/eg11/bfffdfffffd9bfffffefffffffffd8",
  "g17/bag10/dffffdcffffffeg11/bfffffffeffeg32/6ff7ef6fff6ffbg22/eff66g10/7ff2ff6g18/bg23",
  "/3ffffefffff63fffff3f6fffff6ffffff3fffffff23g16/a3g13/67f2ff6g15/afffffffebg16/7f7g15/",
  "6ff72fff7ffff37fffff7fbg13/eff6fffffffff7f66f777g19/afffffff8ffag14/af76ffef7fffff7faf",
  "dff5g16/7fbg17/afffffffdfffffef70ff8g23/9fdcg12/2f777effef7f2fffffffffdf6f677ffff1ffff",
  "ff5fbg13/a9g16/dffcff4fff6g10/bffffffffag17/67ffffeffeg21/7fffffff2g14/eg11/67ffffefff",
  "ffag41/efffffffffbfffffffcffbbfeg13/dbg14/efffbfffffffdg15/bg35/af6f7g15/6ff76ff77ffff",
  "77ffffffeg26/effeffff72ffafffeg10/defffffffcbd8g12/affbfeffffffbff9dfffefffaffffffff9f",
  "fffffd9g14/edfeg15/dd8ffdg13/ddg10/d9g14/6f76ff6f76ffffffff1fd5ff7f7fffff7fffff50g17/6",
  "g14/0f50ffag135/efffffffebg16/737fff7fff6f435f6fcfffff6f7g11/dfbg14/bff2fffffffcdff6f5",
  "55fff4fff2g131/bffffffffbg16/bbffffefffbfffffbfeg21/bg14/bffbfffffffefffffag20/bffffff",
  "ffeffeg14/2bg16/6ff7ffff7ffffb7fffff72g26/7ff7ffff72ff6g13/d9g10/d8g16/77fffff6ffff5ff",
  "fffd1ffff7fffff7fffff5cg29/4ffff50g377/9afffffffbffbg12/af3fffffffffaf7fff7f6ffd6f7fff",
  "7g10/d7g13/affaag10/d7f6ffcff3fff2"]

/-- Packed bitset 25 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask25 : Nat := sunMask% [
  "g280/eg12/6fffff7fffff7g40/c7g11/6g260/bdg70/bg18/dg166/bg11/bg24/7g35/7g58/dg41/df3g8",
  "2/dg36/bg16/dcffffffeg65/6g46/eg83/ag17/bg17/bg66/7g15/7g18/7g11/e6fff7g19/eg10/bg17/6",
  "g71/0g46/7fffffff7g11/7g15/7g16/9g19/dffffff6g10/bg35/eg29/2g119/bg119/eg29/efffffafff",
  "fffeg11/eg10/9g17/eg35/bg34/d8g16/ddg10/d9g16/76ffff76g10/dg17/7ag17/7g16/50g138/eg35/",
  "7fffff6g41/7g11/efff7fffffff6g140/bg17/bg53/bg37/bg27/bg36/72g34/76g16/d9g11/bg16/77ff",
  "fff6g10/dg17/7eg34/50g487/"]

/-- Packed bitset 26 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask26 : Nat := sunMask% [
  "g277/effeffffffff6fff6ffff77fffff7g40/5ffffffff6fff6g499/eg17/efffffffffeg14/7g41/7fff",
  "fff7g45/eg11/45fffffffdffe7g31/7g203/7ff7fff6g46/6g47/eg12/7g41/7g16/7g18/eg27/7g18/77",
  "g34/7fffffffff7f6fff77g19/efffffffcg17/ef76ffff7g12/5g44/dffffffff4ffeg23/dfdg16/77eff",
  "eg71/6g42/7g64/77g52/eg119/eg65/eg11/efffeg10/defffffffdffdg17/eg51/dg18/ddg16/dg11/dg",
  "15/ef76ff6f76g10/d7ff7g32/7g16/57ffeg135/efffffffeg18/77fffffffef4fff6g41/7fffffffcdff",
  "ffff7fff6fff6g223/eg35/eg17/eg20/7g52/76ffeg13/ddg28/77fffff6g10/d5g47/7ffff54g487/"]

/-- Packed bitset 27 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask27 : Nat := sunMask% [
  "g293/7ffff77fffff7g40/c7g11/7g650/5g11/5fffffdg23/df7g76/dfffffddg16/dcg29/dffffdcffff",
  "ffeg58/7g35/7g17/eg83/eg101/77fffffffff7fffff7g18/7g16/7g19/eg27/76ffff7g12/5g16/7g36/",
  "4g28/ddg34/dg10/5ffffff5g16/dg19/cg45/7g29/7fffffff6g202/7g18/77ff77ffff77ffffffeg29/e",
  "ffff76ffffffeg11/eg10/dg17/eg34/ddg34/dcg16/dg11/ddg16/76ffff76g10/d7ffff7fffff7fffff5",
  "4g17/7g16/56g138/eg35/7ff77f7g41/7g14/77fffffff6g298/7ffff7g11/76g34/76g16/ddg10/ddg16",
  "/7ffffff6ffff5fffffd5g10/7fffff5cg29/dffff54g487/"]

/-- Packed bitset 28 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask28 : Nat := sunMask% [
  "g289/6fff6ffff7efffff7g40/4ffffffff6fff6g742/eg12/eg22/dg47/dfffffcffffffeg19/effeg35/",
  "7eg46/7fffff6g53/67fffff7g40/e7g16/7g65/7effffffff77g21/eff6fffffffff7f7fff77g27/cffeg",
  "22/7fffffffeffff5g44/dfffffff74ffcg23/dffcg22/7g22/5g22/edg22/4g72/7g34/7g77/eg41/dg78",
  "/77ffff77g33/efffffff7fffefffeg10/dffffffffdffdg36/effffffffdg22/edfeg17/dffdg47/6f76g",
  "11/7ffff7g30/6g16/77g146/eg23/7fff7f677f6g41/7fffffffefffffff7fff6fff6g223/eg35/effeg3",
  "5/7ffff7g42/7ffff76ffeg14/dg11/eg23/7ffff7ffffff5g47/7ffff74g377/dg38/7ffffffffdff7g29",
  "/effeg11/dfffffcff7ffff"]

/-- Packed bitset 29 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask29 : Nat := sunMask% [
  "g244/cefeg29/effeffffffff6fff6ffff7efefff7g25/efffeg10/4ffffff7f6ff76g362/dffeg14/5fff",
  "fd5g11/7ffffffffef7fffffffffef77ff6g59/efcfdfffffffffc75fff5g11/6fffff7fffefffffffffdf",
  "ff777g28/5ffefffffff57ffffffdg267/6ff6g35/7ff6g41/7ff7fffff6fffff6g131/efffffffff7ffff",
  "f7f7g10/7g18/7efffffeg28/6fffffffff7f6fff77f7ffffeffffffffcg11/4f76ff5ff5ffffffff6f76f",
  "fff7fffffff6ffff5g32/efff6fffffff4ff4ffff74ff6f7ffffdddg14/5f5ffffdfdffffdcff777effff7",
  "g11/dg33/e7g22/6ffffffffefffffefffffffff7fffff7f7ffffffff77g53/7g10/7ff7ffffffff77f6ff",
  "ffffffcg17/5ff5fffff57f6f77ff7f7f7fffffffffdfff6f7f7g37/7fffffff777g11/eg31/ef7g22/77f",
  "7g37/efffffff7f7fefffeffffeffeffcffffffffcffcffddfffffffcffeffeg50/edfeg17/dg10/dfffef",
  "feg10/deg10/d67f6f76ff6f7g11/d7ffff7f7g25/eff67g15/577feffeg21/777ffddfffffff77fffffff",
  "ff7g16/dg29/7ff7fffffffd5f5fff7757ff7f77ffddfefdg11/677fff55g10/7f7fffffffef6f7f6g38/7",
  "ff7fffffffcdffffff5f7f67ff6g244/cffdg11/ef74ffdffdffffffffeg20/5ffef7g47/74ffef76ffffd",
  "cefffdcfffffffff776fff5ffffffd4fff777g10/7fffffd5fff57g28/7f6g11/7ffff54fffff6eg364/cf",
  "ffffcg17/dffffffff7g11/6ffffffffdg47/dfffffcff7ffff"]

/-- Packed bitset 30 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask30 : Nat := sunMask% [
  "g247/eg29/effeffffffff6fff6ffff7efffff7g40/5ffffffff6fff6g499/cfdg15/6fffff7fffeffffff",
  "fffdg34/dg10/57ffffffdg267/effeg35/7ffeg50/6g137/eg28/7g18/7eg34/6fffffffff7f6fff77g15",
  "/eg11/effeg14/ef76ffff7g12/5g36/eg10/5fffff4ffeg23/dfdg15/777fffff7g45/eg23/6g14/eg26/",
  "77g64/7ff7fffffffff7g10/dg29/eg23/eg95/ef7g25/7g37/efffffff7fffefffefffffffeffcfffffff",
  "feffcg17/eg50/edfeg17/dg28/dg15/6f7fff6f7g11/dg53/5fffeg131/dg11/eg17/7f7fffffffef6fff",
  "6g41/7fffffffcdffffff7fff6fff6g259/effeg14/eg20/7g52/76ffeg14/dg28/77g16/d5g47/7ffff54",
  "g487/"]

/-- Packed bitset 31 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask31 : Nat := sunMask% [
  "g247/eg41/6fff6g11/7g25/efffeg10/5ffffffff6fff6g499/cfdg21/7fffefffffffffdg34/5g10/57f",
  "fffffdg267/eg38/7ffeg50/6fffff6g179/7efffffeg28/6fffffffff7f7fff7ff7g13/eg11/effeg22/7",
  "fffffff6ffffdg36/6fffffff7ffffffffcff6f7g21/dfdg11/dg11/7g11/dg33/eg23/6g96/7g10/7ff7f",
  "fffffff7ff6ffffffffcg27/7fffffff7f7f7fffffffffdfffff7f7g37/7ffffffff77g109/efffffffff7",
  "fefffefffffffeffcffffffffeffcg68/edfeg17/dg40/dg23/dfffff7g27/eg19/dfffeg131/dg11/eg27",
  "/ef6fff6g38/7ff7fffffffcdg10/6fff6g247/dg14/eg35/5ffff7g48/4g17/cg22/dg23/d5ffff7g30/6",
  "g11/7ffffd4fffff6eg370/cg38/7ffffffffdg47/dfffffdff7ffff"]

/-- Packed bitset 32 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask32 : Nat := sunMask% [
  "g244/ceg43/6fff6g11/7g25/efffeg10/4ffffffff6fff6g485/eg13/cg23/7fffeg13/77g29/dffeffff",
  "fff57g274/effeg35/7ff6g44/7fffff6fffffeg179/7efffffeg28/6fffffffff7f7fff7g28/cffeg22/7",
  "fffffffeffff5g36/efffffffdffffffffcffeffffffffdg14/dg25/7g45/eg23/6g107/7ff7ffffffff77",
  "feg62/eg63/eg56/77f7g37/eg11/efffeffffefffffcffffffffeffcg68/edfeg17/dg42/7fffffff6f7g",
  "12/7ffff7f7g28/67g16/7g146/eg27/ef6f7f6g41/7fffffffcdg10/67ff6g244/eg17/eg35/7ffff7g48",
  "/6fffffefffffcfffffdg40/7ffffff5ffff7g30/6g11/7fffff4fffffeg365/dfffffcg38/6ffffffffdg",
  "47/dfffffcff7ffff"]

/-- Packed bitset 33 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask33 : Nat := sunMask% [
  "g244/effeg41/6fff6fffffffefff7g25/efffeg19/6ff76g487/cg11/cfffff5g17/7g17/7g30/dg10/dg",
  "275/eg38/7ff6g50/6fffff6g147/7f7g29/7ffffffeg28/6g15/7g16/eg11/eg25/7fffffff6g37/efff6",
  "fffffffeg11/6f7ffffdg16/dffffffdg18/7g69/6g32/7g86/7ff7ffffffffcg17/5ff5fffffdg26/6fff",
  "7g46/7g70/7f7g37/eg11/efffeffffeffeffcffffffffeffcfffdfffffffcg56/edfeg17/dg14/effeg11",
  "/eg35/7ffff7f7g25/eff67g16/7g33/dg18/7g49/7ffffffffdfffffffdfffff77fffffffdg11/effffff",
  "5g20/ef6fff6g41/7fffffffcdg10/6fff6g364/cfffffdg15/5fffffffcg23/5ffff7g30/6g17/5fffff6",
  "eg364/dfffffcg17/dg20/6ffffffffdg47/dfffffcff7ffff"]

/-- Packed bitset 34 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask34 : Nat := sunMask% [
  "76ffef7fffeg11/eg20/7ff6ff7ffff7fff7ff7ffff77fffffeffeffffffff7ff7ffeff6fffffef76ffff7",
  "7g130/5fff4f7g23/dg15/eff7ffff76ff7f5effff5g18/6ff4fffffffdfffdfffff4f76fffffeffcg121/",
  "565754g18/577f75dfffddfffffff7f77fd757fdffffff575ff55757fffeffddfffffff6ff5ffed775ffff",
  "feg13/efffeg120/dcdfecfffff7g10/ef55dfd5g13/effefd5fffd54ffd65677f4g30/dfffff7457f65e7",
  "fcg149/eff5ff5ffeffcg13/d5f7fff4ff5ff6ffffdff7fffcg19/76fdfffcff4ff4fffffffddffcfdddfc",
  "cg16/eg11/ecg12/dddfffdfffdfdedffcfffffeffffccfffffffcdfdffeg12/dfdfdeffcffedfce7fffef",
  "7g15/effffffffeffeg20/eff7ffeffff7g21/effeff6fffffff7eff7f7fff6ffffffff6ffe7fffff7g19/",
  "effeg11/67f7fff7f6ff77f6fff7f7fffffeffeg17/e7g13/6ff6ffefffff7f775g18/7fff75g13/effeff",
  "ffffff4ff767ff7fcfdf7fffdfffcg13/ef767ffffff7ff77f7ff7effffffeffffff7fffddg10/efdfffdf",
  "defffcffffff7ff7efdff7fd55ff5f77f7fffffffffeffeeg15/7ffdffffd74f7ff56f7cffcffceff57eg1",
  "7/efd55fdfdeffcfffffff7ff7ffffffff7g11/555ffffcg11/67feffed7ffdfffdf77f7ffdeffcfdcdg13",
  "/eg11/ef7f7f7g13/7fff7ff77ffff7ff7ff77fff777ffffeffeffffffff67ffffeg11/6ff7ffefffffeff",
  "eg26/dffdffeffdg20/cfffffefffdfffffdfdg17/eg11/cfffffeffdfffffdd767f66ffffeg11/ef777f7",
  "ffeffeeg18/76ff777f77ff7777f7feffeefffffff67f6g11/effeffee7ef76ffefffefeffeeg16/efdfdf",
  "ffdeffceg19/efffedfdfffdfdffefdffdffffffffcdfcffedfefffffdffffffffeffdffddfdff4f7f77ff",
  "ff5g13/dff55deffcdffffff76f76fffffff55ff575ff7f5dff7f5fdffcffffffff4ff4ffff765dfffcdff",
  "ffff56f75g13/7g17/dddffffeg10/7ef7ffffffffdcffffde5fff5d57fffcg12/5g16/c57ff5e77ffdddf",
  "ffffffff7fffeg14/77f7ffeffefffffff77ff67f7f7f7fefffeg11/eg13/effeffff767ffffeefe77f677",
  "f7effefffe7ff7f77ffff7g12/7ffff7g12/7ffff7fff7f77ffff67ff7ff7ffffefffffeg30/7ff7ffffff",
  "feddfffcg42/dddffddffffedfdffcfffffefffffcfffffffddffffffffddffffdfcdffefeg11/7ffff7ff",
  "feg11/eg26/7f7ff76ff7ff6f7ff7ff7fffeffeffffffff6ffeg11/ef77f77f7ff76ffeffef7f574f7fffd",
  "g11/ef5fdfffdfffcg11/6fff57ffffff5fffffff5fd7g16/df4g15/5f5f5ff74fdfdfcfffffefffffeg13",
  "/d57fffdg15/eff55fffd7ffffff5fffd55ffffcffeffffffff6ffeffedfffdffffff67fefd77fffdedfeg",
  "241/57ffd47fffc7g18/deffcdg13/7fff556ffd657fff557fff6feffccfffffffeffdffeffeddfffcc7ef",
  "fd6ffffffdfffcc"]

/-- Packed bitset 35 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask35 : Nat := sunMask% [
  "g244/5g44/7g38/7g17/5g638/5ff5g20/5fffff5g38/7g29/dg53/dg17/dg29/dg107/7g11/7g18/7g40/",
  "77f7fff7f7fff7g35/7g16/7g11/77g22/77g25/5fff7g34/7g16/7g36/dg16/7fffff7fffdffdg52/7g10",
  "/5g23/dfdg39/5g119/7g17/7g58/dg29/dg66/7f77g20/7f7g26/7fff7ff77ffff77g41/77g83/dg48/7f",
  "ffff7g13/dff57g15/77ffffffff5ffd7fff7f7fff7ffffffdg11/7fffff77g15/7g153/7g17/7fff7f7f7",
  "f7g41/7g11/7fff7g303/7g13/7g36/7ffff77fffffffffdf5fffffdg15/dg19/7fff57ffffffdffffffff",
  "fd7g18/7g15/5f5ffff77g32/d7g22/d5g11/5g29/dg11/7fffff7g302/7f7fff7f7fff7g41/7g12/"]

/-- Packed bitset 36 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask36 : Nat := sunMask% [
  "g244/4g56/eg26/4g17/4ffffffffeg126/7f57g19/77ff7g13/7f7g16/7ff7fff7g18/5fffff77g19/eff",
  "feg385/5ff5g20/7fffff5ff5ff6g32/6g20/dffcfffffceg16/eg12/eg22/dg29/dg17/dfffffcfffffde",
  "g22/eg32/eff7g29/effeff6g11/7fffff6g130/777g22/7g26/6ff7ffffffefff7g21/eff7g11/7ffff7g",
  "30/efffffdg16/7fffffffffdff5g44/cffffffffcffcffffff57eg17/efffdfdg16/7g22/5g17/7ffffed",
  "g19/cffcdg13/eg15/7g28/7ff7fff7fffff7g17/7g16/7g14/eg26/dffdg26/cfffffeg41/dffffffffdf",
  "ffffdfff7ff6g49/6ffffff77ffff77g33/efffffff7fffefffeffffeeg16/efffdffffffffeg19/eg12/d",
  "g22/edfeg17/dffdfffffff7f7g37/6f76ffffffffdff7ffff7f7g22/6fffff67g15/77g152/77g16/7fff",
  "7f7f7f7feg39/7fffffffefff7fff7fffefffeg223/eg38/eg32/eff7ffff7fffff7g18/eg17/7ffff76ff",
  "effeffff74fffffdg11/eg23/7ffff7ffffff5g10/7g18/5g17/5ffff74fffffcg371/cg38/7fffff6ffdf",
  "f7g26/dffeffeg11/dg11/df"]

/-- Packed bitset 37 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask37 : Nat := sunMask% [
  "7g42/7fffff7ffff7ffffff7ffff7g35/7fffff7g131/5fff5g44/7g10/5g27/dg17/5f7g131/577f5g19/",
  "777g16/7f7ffd77fffffffff577ffd5ff7ffffffddfffffff7ffdffff7fdg144/ddfffdg18/57fff7g18/d",
  "5fffd55ffff5f77f5g30/dfffff7577ff7f7g154/7ff5g20/5f7fffdfffff7ffffdffffffdg19/77g11/dg",
  "227/7fffffff7fff7f7fff7ffffffff7fff7g41/7f7fff7f7g11/7g27/7g16/7ffffffff7ff75g18/7ffff",
  "7g25/5g11/dg25/77fffffff7ff7ff7ff7g56/dffffdddffdg37/dffffffdg18/5g21/df5fdg25/7g11/5d",
  "5ffffdg12/7ffffff7ffffffff7ff7g63/77g10/77fff777g16/77g16/7g89/dg29/dg16/7f7f77g19/77f",
  "7g25/77ffff7f77ff7f77g15/77f7g19/7ff77g31/dg35/dfffffdg18/dffdg11/dg20/5g41/7f7fffffff",
  "f7ffffffff7f5fffffffdg11/7ff7ffff775g12/7ff7g34/dg28/dffffff5ffffd57fffdg12/5g23/77g33",
  "/7g21/7f7f7f7g39/7f7ffffffff7ff77ff7ffffffff7ffff7g41/7fff7f77g11/7g41/7g132/7g47/7f7f",
  "f77g10/7ff7g32/77f77f7ff77fffffffffdfdg19/7g25/7g15/7fd7g16/dfdg15/5f5f7ff77g31/d77g27",
  "/d7ffffff5g22/7ffffffdg10/77fffff7g249/57fffdg47/557fffffffffdd7fffffffffdg17/ddfffff7",
  "ffff7g12/"]

/-- Packed bitset 38 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask38 : Nat := sunMask% [
  "ffffff7g47/7g11/7g27/7fffffff77ffff7g131/dfff7g55/dg45/7g133/5f775g19/777fffdfffdg10/7",
  "g14/5f7fffdfffffffffdg11/5g151/dg10/7g12/77g23/7ffff5fffffdf77f7g36/7ff7g159/7ff5fffff",
  "dg14/7f7fffdffdff7ffffdffffffdg40/ddffdfdfffdg53/dg17/dg11/dg31/7g93/7fffffff7fff7f7ff",
  "f7g277/dg11/7ff7fffff7ff57ffdg43/75f7fffffffffdffffff57g22/5fdfffffdfffffff7ff7fffffff",
  "f7g11/5fdffffdg12/7g27/dddg45/7ffffff7fffff7ffffff7g23/7g16/7ff7g47/dg38/dg29/dg14/dff",
  "f7f77g19/7ff7g25/77ffff7f77ff7f7ff7g14/7f7g19/7fff7g33/dfffdfffdg25/dfffffdfdg23/dg23/",
  "dfdffdf7fffffff7g33/7g14/dff7f7dffff7g13/dff7fffff77g150/7g19/7f7g13/7ffff7f7f7f7g40/7",
  "7g11/77g11/7ff7g47/7g14/7g41/7g253/d75fffffdg40/7ffffffdfffffffffdg17/dfdg15/df5fffff7",
  "fffdfdg26/77g27/d7ffffff5g29/dg10/77fffff7fffdfdg243/7fffd7ffffdg38/7fff7f7ffdff7fff77",
  "ffff7ffffdg25/7fffd7g10/df"]

/-- Packed bitset 39 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask39 : Nat := sunMask% [
  "fffffffeffeg32/7g11/6g35/6ff6ffffffff6ff7g137/75fffffdfffffff7ff7ff7g27/7g11/5fffff7g2",
  "3/dg10/7dffff75f7ff75g122/7e55g19/77ff5ffffddfffffff7f6fffefefffffffffefff5fffff4g13/e",
  "fedfffff75g19/efffeg122/deedfffff7fffffff776effd5fcdg15/eg11/edffff7f5g45/ecdffffffff7",
  "ffffcfffdfffffffe7ffff5fffdg13/7fffffffffefdfffff7fffdg26/dg10/5fffdg15/7f7g13/6f66ff4",
  "ff4g20/6f6fff4ff5ff6dff6ffdff6g19/7ff6g20/5d7cefffecdg15/eeg11/ecg15/efffffedffffffdg2",
  "1/edeg16/ddffffddfffffeffffcg14/6ff6ffeffdg26/6fe5ff6dg23/decff6df6fffffffffde5ffffe4f",
  "ffdf4g128/efeg15/effeffffffeg25/efffeg28/eg32/cfecffffffff6f66ffcffcffefeg11/6fffffff6",
  "f7ff5g32/6g11/4f6fffffecdf4f7ffffd6g15/7f6efffdfcffefecg10/6fffffffff5g12/dg16/effeg23",
  "/eff4dfffff7f7ffeffeffffffff67fefff7f6g26/7g29/e7ffff6g11/6ff7ffffffff67f6ffffe4ffcg11",
  "/efeffffff47g15/efffffffff5fefff6fff5g28/67fffffff5ffffffff55fdffcfff7ff7g15/7fff6g29/",
  "6fffffef7f6ff7g16/e7ff6g13/677fffffff7fef7f6ffffeffcg11/effeffcdffffeffcg20/efffffefff",
  "fffdg22/edfeg17/dffcdfcfff76f7fef7f7fffffffffeeg22/efffffffffdfe7ffff7f5fffff5g13/c7ef",
  "7f6ff65g15/e7ff57775g25/ddg18/7fffffffffdffffffdfffff5ff5g13/d5fd7fffff5fffffffd5f5dff",
  "ffffff5f75ff56fdfdg11/67fffff5ffffffefffffffff7fff7fffffff4g13/efdg13/cfffffffff5fffff",
  "ffcd6fffffef5f45ff5g123/eg41/efffefefffffeg45/efffffffeg131/64ffff7dfffffffff767fff5f5",
  "ffffecg16/7fffffe5fffffffffdeg16/dfdfffff6fffffffffde5ffffe4ffff74g365/5fffffcg11/7fff",
  "dfdffeg17/6fffff6ff5ff7dfffffdg16/edfcff6ff6g11/5ffffffff7df5f"]

/-- Packed bitset 40 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask40 : Nat := sunMask% [
  "g10/eg32/7g47/eff6ffffffff6g242/7g137/dg20/77ff7g13/7g21/7g19/effdffffff7g19/efffeg122",
  "/dg22/ddg38/7g298/cg17/eg12/eg22/dg29/deg16/dg12/effffeg14/effeg35/7ff6g26/eg17/7fffff",
  "6g192/eg28/eg35/effffffffeffefffffdg16/7fffffffeffff5g44/4ffffffffcffcffffffd7g22/dfdg",
  "16/7g22/dg16/eg29/cdg31/7g57/7g16/7ff7g11/eg29/dg32/eg41/dffffffffdfffffdfff7ff7g57/7f",
  "fff7g16/e7ff6g13/eg11/efffeffffeg14/effeffddg41/dg22/edfeg17/dffddffffff7f7g52/7ffff7f",
  "7g19/effffffff67g16/7ffdg143/effffff5g58/cfffffffff7fffffffcdg10/cdg366/74fffffdg15/5g",
  "24/7ffffff5fffffffffdg17/dfdfffff6g11/7fffff4fffffcg365/dfffffcg17/dg20/6ffffffffdg47/",
  "dg11/df"]

/-- Packed bitset 41 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask41 : Nat := sunMask% [
  "g10/eg80/eff6ffffffffeg189/7g11/7g49/7ff77g123/eg21/7fff7g35/7g29/7g19/efffeg242/7g17/",
  "7ffff7g35/7g30/dg10/dg275/6fffffeg31/e7ff6g25/eeg23/6fffff6g149/eg36/eg28/eg44/6f6g11/",
  "eg11/7fffffff6g37/eg11/cg11/6f7ffffd6g15/7f7g11/eg11/7g39/eg29/6ffffff7g17/7g65/7g28/7",
  "g32/7g28/efff6fff7g37/dffffffff5fffffffff7ff7g57/7f7g19/e7ff6g13/eg11/ef7f6ffffeg14/ef",
  "feffeffffffffcg56/effeg17/dg10/6f7g15/eeg34/efffff7f7g19/efef7feff67g16/7g52/7g16/dg23",
  "/dfdffffff7ffffffffdfdg11/77g19/67fffff7g58/cg17/cdg10/7g127/eg47/efffffeg185/64fffffd",
  "fffffffff767fff7ffffffecg16/7fffffe5g27/dfdfffff6g17/5fffff6g365/dfffffcg38/6ffffffffd",
  "g56/7ffff"]

/-- Packed bitset 42 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask42 : Nat := sunMask% [
  "g94/6ffffffff6ff7g137/7g20/7g80/7g135/7f5g20/77fffffffddfffffffff7fffeg15/dg29/dg19/ef",
  "ffeg122/dfeffffff7g10/efffffeg34/7f5g46/cg149/eff6ff6g20/7f7fffcff5ffefff7fffff7g43/df",
  "fcfffffcg17/eg11/ecg22/dffffffdg22/deg29/effffeg17/eg32/6ff7ff6g29/eff6g11/7fffff6g152",
  "/effeg36/eg28/eg70/7fffffff6f7g35/eg11/4f7fffffffffcffffffd7g18/efffffeffeffcg33/dg16/",
  "effeg26/cdg13/eg11/efff7feg26/7g29/e7ffffeg11/6g11/effeg62/efffdg37/dffffffffdfffffdff",
  "f7g22/7g29/7fffffff7g22/7ff7g13/777g18/eg17/effefffffeffcg20/eg12/dg22/edfeg17/dfffdfd",
  "ffff7fffff7g12/eg40/7f5fffff5g13/dfff7ffff65g69/7g16/dfffffdg17/5fdg14/d5f5fffffffffdf",
  "ffff57g22/7g28/4g29/cg17/dd7fffffffffddg172/eg53/eg139/74ffff7dg15/7fffffffcg16/7fffff",
  "f5fffffffffdg17/dfdg17/7fffff5fffffcg365/dfffffcg20/eg17/6fffff6ffdff7dfffffdg16/edfdf",
  "feffeg21/dfdf"]

/-- Packed bitset 43 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask43 : Nat := sunMask% [
  "g94/7ffffffffeg158/7g89/7ff7ff7g124/edg20/7g19/7g15/efffffffffeg43/efffeg122/dg17/77g4",
  "1/7f5g46/dfffffffff7ffffdfffdffffffff7ffff7g35/7g30/dg10/dg278/7ffeg32/5ff6dg41/dfdfff",
  "ff6fffdf4g149/effffffeg105/7g11/eg11/7g45/6g11/cfffffffffdf4f7ffffd6g17/7fffffffffefeg",
  "34/dg19/eg26/4dfffff7g17/7fffff7g58/e7ffff6g11/eg11/efffffffefffdg20/77g31/6fff5g28/77",
  "fffffffdffffffff55ffffdfff7g18/7g39/ef7f6g19/efffeg13/eg11/ef7f6ffffeg20/efffffeffcg56",
  "/eg20/dffdfffffff6g53/efffff7f5fffffdg13/d7ff7f6ff75g69/7g16/dfffffdff7g13/d7fd7fffff7",
  "fffffffddfdfffffffff5f77ffdefffdg12/7fffff7ffffffeg35/eg15/cg17/ddg10/55g126/eg45/efef",
  "ffffeg185/66g15/77ffff7f7ffffeeg16/7fffffeg36/7g17/7ffff76g365/5fffffdg11/7g35/7fffdff",
  "fffdg47/dfdf"]

/-- Packed bitset 44 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask44 : Nat := sunMask% [
  "ffffff75f7f574ffc476ff6674f46ffefccc76f66ffcffccf6f6f775f55f74f44f7ff44ffcffcf74f74cfd",
  "ffdffcf44475f5f57cf4f67efe7ffffffff6f666f55555545544565f66fffffffcdcdc76f666feffeed4d4",
  "5d5455645f5c7d75f44ffcdfcc54744455f55f545c45545444f454467e767fffffffd7d75f57555f57555f",
  "57557f77f7ffdfdddfffffffffdddfd7f75f5755ff57555f7ff55fffdfdf57757f57f55f57dd5fffffffff",
  "5d5f7f777g13/565cf45f5d44565c6e56fc45dfdccc767e66feffeef67f7fdeff44dedeccd7fc4ffedfccd",
  "efccc57fd5fffffff565c44565c467e7e7fffffffd4d5cfd455fdd55f4ef6556ef6f76fdcddceffffeefdd",
  "dccd4555df6f76ef55d4cd5f5fffcffccff7f6fd5f55fd4f55cd4554cd4f5fefe777fffffffd6f55c54f47",
  "45475745454765ff455dddddd7777f7ffddddde5455g12/55f45fffffdc5f745455f57f54565c547554d45",
  "4567e777fffffffd5f57d57755d55755555f57f55f555ddfddd7777f7ffffffd5755555755f55ff5dddffd",
  "ffdffdd777777ddffdffdfddd55755f55755f7f777ffffffff6f666f7f777f6ff6ef6f666f6f6effefeeef",
  "efeeeg13/7f7f7fef66ef7f66ffffffffef666fff7fffffe6ff6fee6f6f666fff67g13/d5f7d5d4f7d4d4f",
  "ef6d4fed5dcfedff6f6fefcffdcf4f6f5fff6d4d4f6dcf7f6fffcffdcd5f7d5d5f7dfd4f6d4fff6f6fcf6d",
  "6fff7ffffffffdfdff4d45ff4545ff4545ff655fff5fcdffd767ff6fcdffcf67fffd65ff5dcfffc57fffff",
  "cdffc547ff455ffff545ff4767ff6545ff67e7g10/7f6f6fefefe76fff67676f676f6f7fefefe7f76f6fff",
  "ffef676ff7676f67676fefffffffefffe767ef677ffff7676f6767ff67676fe7f7fffffffffd6f4c454564",
  "455555554ff6654f445fefeeefffffffdddccdcdcddf4544cf67f7e55f44ffddfdf54744457f75f5454445",
  "45444ffffff7e777fffffffd5f55577f77755f557ffffffddfdddddfddffffffffdfdddd5f5f555f55555f",
  "55df5ff7ffdffdd55f75555f55f75f55555f55555f55f7ff77fffffffdcfcdcddfddfdcffccfcfceedcfcc",
  "dfffcecfefeeefcffccddfddddcfcccddfccddffccffcffccdcfcccddfdffdffccedcfeccdcfccefefefff",
  "fffffd4d54455554c545d4454f56654f54fdeddcf7777f7fffffefe777754f56454555c5df54ffcffcc557",
  "d4655f55ff45544ffffff54554f7e77g14/5674f5545567f6f6675ffc65dcdcfd76f667fcddedd4f47dfff",
  "ffff4546dd5f46ffeffef54747555fd7f545575ffffff54fe677f767fffffffdfd6f4d45ff4d557f4d456f",
  "7dff6f5dcdefcf676f6fcdffdd557f5ffffffd456fcd5f6fffddfffd47ff4d5f7ffd456f4f47ff4d476f6f",
  "f77g10/d5f7555557f5f557555f77d5f55fdddddffffffffddddff5f5df555f5755555f55f55ffddfdf557",
  "55755f55f555f57ffffff555557ff777fffffffd4f4e454f444ffffffdcfceeffffffdcfccdfffffffdfdc",
  "cd4f45f54fc4c55f55d55f44ffcffdc54f4447dfd5f74f44476f666f4ff467ff67ffffffffcdddcfedcccf",
  "cddccfcdceefefeeffcdcccfefeeefcddccfffffffcdcccffdcdcfffecffcdfcffcfdcefdfddffcdeccfef",
  "eeefffffffefeffffffffd5f55f55756f54754f5674ef54f45fdcfccff6766fffffffd4745f54744ff4744",
  "f77f66ffcffcf557f5f5ff55f76776f54744fffffff7f77g14/7676fffefffffefeef76f6fffffeeff6f6f",
  "fffffeff7777fffffff767f6f77f77ffeffff76766f77f77f76766f7f766f7676ff7f77ffffffffd4f454f",
  "45454dcdfdc545476ffffffdcfcdc767676ffffffd65655555555ffffff55f45fffffff5476d4dffdff5f5",
  "f55555555dcdddf7e7efffffffff6f44d56544fdcddfdd45467ffffffdcdccf777667fcddfdffffff54554",
  "555544f55f54ffddfef54764575f55f745445777f775f5c477e7e7g14/cdddc76777ed454f65ff455dcdcd",
  "c7676fefefffed4565ff67676d4df5c5df45ffcdfdc547475g12/5c54545d75f7fffeffffffffd4dcc4545",
  "4ccffffff56f4e75df4c5ffffff7676f6ffddfef654ddf45fe455ffdff5f4dffcdfcf5474c45ff5dfd454c",
  "45c5cc65454df7e76ffffffffd7df46545f46545fc6545f6654ff47ddffcf767f66fcdfced45f5754df465",
  "f5f4f55ff5fffffff547ff655ff5f545f46777ff7545f467e7f7ffffffff4df4f56df4f54df4f55df7f54f",
  "f4fdddfdf76ff6ffcdfdfd6df7ff4ff4f76ff6f55ff4ffcdfcf54ff4fddffdff4ff4fdcdfcff5df5f7eff7",
  "fffffffd6fcf5ddfdff76f7f6dcfcfedff4f7defcfc76f7f6fcfdfcf4f4f554f4f45cf4fd5dfcfffefffc5",
  "4f4f4d5f5fffffffff6f6f655f5f77ef6ffffffffd4f46c56f664dcfdec54ff66dcfeedfcfcec76ff76fcf",
  "fecd6f4f5g12/d5ff6ffcffec54f46457fdff5ff464dcfcee54f5667ff67fffffff"]

/-- Packed bitset 45 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask45 : Nat := sunMask% [
  "ffffff75f5f574ff4474ff6674f44ffcfccc76f66ffcfdccf6f67775f55f74f44d7ff44ffcffcf74f444fd",
  "fddf74f44475f5f574f4f67ef67ffffffff6f666555555545544545f66fffffffcdccc76f666feffeed454",
  "555454445f544d55f44ffcdfcc54744455f55f545445545444f454467e767fffffffd7d55f57555f57555f",
  "57557f77f7ffdfdddfffffffffdddfd7f55f5755ff57555f5ff55fffdfdf57755f57f55f57555ffffffff7",
  "555f7f777g13/565cf45f5d44565c6656fc45dedccc767e66feffeef67e7f56ff44dedccc57fc4ffedfccd",
  "efccc57fd5fffffff565c44565c467e7e7fffffffd4d54fd455fcd45f4cf4556ef6f76fdcddccffffeefcd",
  "dccd4555df6776ed4554cd5f5fffcffccff7f6fd5f55fd4f54cd4554cd4f5fefe777fffffffd4f45454f45",
  "45455545454765ff455dddddd777777ffdddcd45455g12/55f45fffdfdc5f745455f55f545454545454545",
  "4567e767fffffffd5f55555755555755555f57755f555ddfddd7777f7ffffffd5755555755f55ff5dddffd",
  "ffdffdd777777ddfddffdfddd55755f5575577f777ffffffff6f666f7f777f6ff66f6f666f6f66ffefeeef",
  "efeeeg13/7f777f6f66ef7f66ffffffff6f666f7f7fffff66ff6f666f6f666fef67g13/d5f7d5d4f7d4d4f",
  "6f6d4f6d5dcfedcf6f6f6fcffdcd4f6d5dff6d4d4f6dcf7f6fffcffdcd5f7d5d5f7dfd4f6d4fff6f6f4f6d",
  "6fff7ffffffffdfdff4545ff4545ff4545ff654fff5fcdffc767ff6fcdffcf67fff545ff5dcfffc55fffff",
  "cdffc547ff455ffff545ff4767ff6545ff67e7g10/6f6f6fefefe76fff67676f676f6f7fefefe7f76f6fef",
  "ffef676ff7676f67676fefffffffefffe7676f677ffff7676f6767ff67676f67e7fffffffffd4f44454544",
  "455555554ff6654f445fefeeefffffffcddccdcdcddf45444767f6e55f44ffddfdf54744455f55f5454445",
  "45444ffffff7e767fffffffd5f55577f77755f555ffffffddfdddddfddffffffffdfdddd5f5f555f55555f",
  "55df5ff5ffdffdd55f55555f55f55f55555f55555f55f7ff77fffffffdcfcccddfddfdcffccdcfceedcfcc",
  "dfffcccfefeeefcffccddfddddcfcccdcfccdddfccffcffccdcfcccddfdffdffcccdcfcccdcfccefefefff",
  "fffffd4d54454554454554454f56654f54fdcddcf7777f7ffffeef6777754f54454554c55f54ffcffcc547",
  "54455f55ff45544ffffff54554f7e77g14/5454f5545565f6f6675ff465dcdced76f667fcddedd45475fff",
  "ffff4546d55f46ffeffef54746555f57f545465ffffff54f4677f767fffffffdfd6f4d45ff4d457f4d456f",
  "6dff6f5dcdefcf676f6fcdffdd557f5ffffffd456fcd5f6fffcdfffd47ff4d5f7ffd456f4f45ff4d456f6f",
  "f77ffffffffdfd5f7555557555557555f7755f55fdddddffffffffddddfd5f557555f5755555f55f55ffdd",
  "fdf55755755f55f555f57ffffff5555577f777fffffffd4f44454f444ffffffdcfceeffffffdcfcccfffff",
  "ffcfdccd4f45f54f44455f55d55f44ffcffcc54f44455f55f54f44476f666f4ff467ff67ffffffffcdcccf",
  "cdcccfcddccfcdceefefeeffcdcccfefeeefcddccfffffffcdcccffdcccfffccffcdfcffcfcccfdfddffcd",
  "cccfefeeefffffffefeffffffffd5f55f54744f54754f54746f54f44fdcfccff6766fffffffd4745f54744",
  "ff4744f77f66ffcffcf557f5f5ff55f76766f54744fffffff7f77g14/7676fffeffeffefeef76f6fffefee",
  "f76f6ffffffeff7777fffffef767f6f77f77ffeffef76766f77f77f76766f7f766f7676ff7f777fffffffd",
  "4f454f45454dcdddc545476ffffffdcdcdc767676ffffffd45455555555ffffff55f45fffffff547454ddf",
  "dff5f5f55555555dcdcdf7e767ffffffff4f44554544fdcddfd545467ffffffdcdccd767667fcddfdfffff",
  "f54544554544f55f44ffcdfcf54744555f55f545445777f775f54477e767g13/dcdcdc7677765454765ff4",
  "55dcdcdc7676f6fefffed4545ff67676545f5c55f45ffcdfdc547455g12/5454545555f7fffeffffffffd4",
  "d4c45454c4ffffff54f4e654f4c5ffffff7676f6ffddfcd454d5f45fc455ffdff5f4cffcdfcf5474c45ff5",
  "df5454c45454c45454cf7e76ffffffffd4df46545f46545f46545f6654ff47dcffcf767f66fcdfced45f57",
  "545f465f5f4f55ff5fffffff547ff655ff5f545f46777ff7545f467e7f7ffffffff4df4f54df4f54df4f55",
  "df7f54ff4fdddfdf76ff6ffcdfcfd4df5ff4ff4f76ff6f55ff4ffcdfcf54ff4fddffdff4ff4fdcdfcff5df",
  "5f7eff7fffffffd4f4f4ddfdff76f7f6dcfcfe5ff4f5dcfcfc76f6f6fcfdfcd4f4f554f4f454f4fd55f4ff",
  "fcfffc54f4f455f5ffffffff76f6f655f5f77ef6ffffffffd4f46454f464dcfdec54ff66dcfceddcfcec76",
  "f666fcfdecd4f4f5g12/55ff6ffcffec54f46455f5ff5ff464dcfcec54f4667ff67fffffff"]

/-- Packed bitset 46 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask46 : Nat := sunMask% [
  "g12/7g10/7g12/7ffffffdffdffffffffdffffffffdffffffffdffdf7dfffdg10/7ffdfffdfffff77g31/d",
  "g27/dddddffdffffffdffffdfdffffdg29/dfdg13/dfffdfffffff7fff7fffddg22/dddfffffff7f5fffdf",
  "fddf7ffd5fffdfdf5ffdg12/7g13/7fff7g19/7f7f77fffffffffd7dg19/77f7ffffff5ffdffffffd7fffd",
  "ffddffffdg18/dfdfffffff7g32/7g19/dfdf75d7g14/5g23/7ffffd5dd7dg10/7g127/ddfffdg13/dfdff",
  "f5fd5dg18/d57ffff5g17/dfffdf7g22/df7fffffff7g140/7g32/dff7g26/dfdg197/7g13/7fffff7g21/",
  "7g11/7f7g11/7fff7g11/dfffdg14/dfffffffdddg13/ddddddddddg13/ddfddffdffdfddfdfdg36/ddg25",
  "/ddg16/ddfffffff75fff7fffffff5g10/55fff7g12/ddfddfffffff7fff7fffffffddfffdg13/dg23/dff",
  "fdddg10/ddffffdffffffdfffdg18/ddfffddg150/77g28/dfdg15/dffffd5fdffffffff5dfdffffffff77",
  "7fffffffffdfffff7g28/7fdg23/dffffd7fff7g12/ddfffffdfffff5fff7fffffff7fff7f7ffffdffff7g",
  "253/ddfddg13/dg25/dfdg15/dfffffffffddfdffdfdg208/7g53/7g34/dfdg14/7fff77fffffff7ff777d",
  "dff7ffffffd5g10/5ffff5ffffff7fff7755dd5ddfdfff7g15/ddg13/dfff7g12/7fff77fdfffdffffff77",
  "fffffdfddf55ff5ffdffff55fff5ffffff77ff7777ffffffffdf7fff7g19/77ff7ffdffffffff5fffffff7",
  "g11/d5ff5ff7ffffddffdf5dff7ffdffdf55g22/dg38/df7fdfdg21/75ddff75ff5fffffff5fdfffdffffd",
  "dfdfdffffffff7fff5dddffdf5fdg26/7fff7fffff7f7ff57g10/7ffdffdff7ff57f5fff7ffffdff5ffdff",
  "ffffff5fff7g22/dfffff7g247/ddfffdg13/dfff7g12/7fff77fffffdfffff7g12/d5fffffdfffdd7fff5",
  "g10/77dffdffdffff77fff7fffffff"]

/-- Packed bitset 47 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask47 : Nat := sunMask% [
  "g226/dg13/dfffdg15/dg23/dddfffffffffdfffdffdffffff5g23/7g190/dfdff5dg188/dffffdg15/dff",
  "fffdddg47/dg208/dg29/dg199/7g13/7g39/7f7g11/7g15/dg26/dfdg15/dfdffddg68/dg26/ddg16/dg1",
  "3/7g39/dg25/dg41/dg12/dg40/ddg182/dg44/7g11/dg34/7g30/dffff7g41/7g266/dfddg39/dfdg15/d",
  "g10/dfdg336/7ffdff7g30/7fff777fdd7dffdg19/ddg30/7fff77g28/5g19/7ffff7g10/dg25/7fff7g11",
  "/5g19/dg11/dg15/dg25/dg44/dg22/5dffff7g39/7fddffdf5fdg30/7g10/57g10/7fffffdffffff7ffff",
  "f7g10/dg294/dg34/77fffffdfffff7g23/dg16/77fffdfffffff7g12/"]

/-- Packed bitset 48 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask48 : Nat := sunMask% [
  "g43/dg29/dffdffdfffdg13/dfffdg67/dfffffdg11/dg38/dg13/dfffdg15/dg23/dddfffffffffdfffdf",
  "fdffffff7fffffffdffdg12/7g170/7g19/dfdf75dg15/5g172/ddfffdg15/dfff5fd5dg18/d57ffff5g17",
  "/dfffdg26/7g181/dff7g26/dfdg211/7g39/7f7g11/7g15/dfffdg22/dddg14/dddffdfdg14/ddfffffdf",
  "fdffdfdg38/dg26/dg17/dfffffffff5fff7fffffff5g10/ddg17/dfdg39/dg23/dfffdfdg10/ddffffdff",
  "ffffdfffdg19/dfffddg150/7g29/dfdg15/dffffd5g10/ddfdffffffff7g11/dg34/7g25/dfffff7fff7g",
  "13/dfffffdg21/7f7fffffffff7g256/ddg39/dg30/dffffdg297/dg29/7fff7fdfff7ffffffd5g10/dfff",
  "fdg13/5ff7dg22/dg14/dg23/dfffdfffffff7g10/55ff7ffdffffddfffdffffff7ffff777ffffffffdg25",
  "/77ff7ffdffffffff5g19/d5fffff7ffffddffffddfffffdffdfddg22/dg42/dfdg21/75dfff75g10/5fff",
  "ffdffffddfdfdg12/7dddffdf5fdg30/7g10/57g10/7fffffdffffff7fdfff7fffffffdg11/dg26/dg253/",
  "dffffdg41/dfffff7g12/d7fffffffffddffffdg11/7fffdffdffff7g12/"]

/-- Packed bitset 49 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask49 : Nat := sunMask% [
  "g12/7g23/7ffffffdg29/dffdg24/dg68/dddffdg11/dfdg34/dfdg13/dfffdg39/dddfffffff7fdfffdff",
  "ddffffd7g118/dg32/dfdg65/7f7g44/5dd7dg139/dfffdg49/dg17/dfffdg208/dg29/dg213/7g41/7g11",
  "/7g15/dfffdg22/dddg15/dddffdg15/ddfdfffdffdg43/dg26/dg17/dffffffff75fff7fffffff5g29/df",
  "dg63/dfffdg12/ddffffdg10/dg18/ddfffdg151/7g29/dfdg15/dffffd5fdg20/77g10/dg60/dffffffff",
  "f7g13/dg23/7fff7f7fffffffff7g254/dfddg39/dg27/ddfdg213/7g121/777ddff7fffffff5g56/dg36/",
  "7g13/7g11/5ff7g20/7fffff7ffffffffdg158/dfdg22/5ddff75ff7fffffff5fdg26/5dddffdf5fdg30/7",
  "g10/57g13/dffdfffff57fdfff7fffffffdg292/ddfffdg30/7fff77g11/7g12/d5fffffdfffdg17/7dffd",
  "ffdffff7g12/"]

/-- Packed bitset 50 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask50 : Nat := sunMask% [
  "g12/7g30/dffdg26/dffdffffffdg10/7ffffffdffffff7g61/dddffdffffffdffffdfdffffdg29/dfdg13",
  "/dfffdfffffff7fff7g27/dfdfffffff7f5fffdffddffffd7fffffdfdffdg12/7g13/7fff7g19/7fff7g52",
  "/d7fffdffddffffdg18/dfdfffffff7g57/7f7g14/5g28/d5dd7dg10/7g128/dg53/dg17/dfffdg24/dg15",
  "0/7g32/dg29/dfdg211/7fffff7g35/7g11/7fff7g11/dfffdg22/dddg13/dffddg18/ddfdfffdffdfddg4",
  "0/dg26/dg17/dffffffff75g11/5g29/dfdffffffff7fff7g50/dfffdg12/dfffffdg10/dg18/ddfffdg15",
  "1/7g29/dfdg21/5fdffffffffddfdffffffff777fffffffffdfffff7g54/dg23/dfffffdg288/dfdg40/dg",
  "27/ddfdffdfdg331/77dg11/5g15/dg12/75ff5dffffff7g15/dg68/dffffdffffdg22/dg25/77ff7g11/5",
  "g23/5ff7ffffdfffdf7fff7ffdffdfddg22/dg42/dfdg22/5ddff75g10/5fdfffdffffddfdfdg12/5dfdff",
  "df5fdg26/7fff7g10/57g16/dffffffff5g11/5g38/dfffff7g247/dg46/dfffff7g12/d7fffffffffddff",
  "ffdg10/77dffdffdffff7g12/"]

/-- Packed bitset 51 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask51 : Nat := sunMask% [
  "g17/7ffff77fdfdg15/dffddffffff7ffdfff7fd5f7ffdfffdffdffffffffdffdffffd5575fffdfdfdf77f",
  "ff7g21/7f7f5fdf7g25/dddd5f5d5dff5f5f7ffdfd7ffdg10/7fffff7d5f5ffffffffd5ddf7f7f7fffffff",
  "d7ff5fffffff7f7f7f5fdd7g21/dfdfd7ffff575fff57fd5ffffd7fffffdg10/ddf5fdf5g10/ddf7f7f7g1",
  "9/7f7f77fffffffffdf5g19/77f7fdffff5fffffffffd7ffffffdffffff5ffd7g13/dfddff7f7f7fffffff",
  "d5dg22/7g17/dfdddf55d5dfffffff75f5fd5g16/d5fd5ff5fdfdf7g12/7f7g127/d5ff7dffffff777f7f5",
  "ffd7f55fdfdg18/dd7f5d55fddf57ff5dfffffffdffddffffffddg10/55fd5fd57dff7f7g142/7fff7fdff",
  "f7f5ffd7g13/dffddf5fff5fffff5d7fffdfffffffdffddffffffd7ffdfdfffdffffffffdffd7g144/7fff",
  "ff7g31/7fffff7g27/7fffff7f7g11/7fff7g11/dfffddg12/dfffffddfdddg13/ddddfddfdddfdddddfff",
  "fffddfdfffdffdfffffffdfffdfddddddddfdddg18/dfff77g10/77ffffffdffdfdg15/dffffffff55fdf5",
  "fffffff5g17/5fd7f75fd75ddfdfdd5fdff7fff7g26/dg23/dffddddffddffffffdfffdfdffffffdfffdff",
  "fffffdffffdfffdfddffddddffdg25/7fffff7fffff7g25/7fff7g11/7g17/7g19/7fff7f7g21/7f7ff7ff",
  "ff77dffdfdg13/dddfffdfd7dfffffff7fd7dd5fd7g13/55fd7f555df5ffffffd5fff77f7f7g26/dg23/df",
  "ffdfffffdg13/dfffffdg17/dfffdfffffffdg18/dff7fffffff7ff775fdf77d7ff7g20/7ffdf575fd7575",
  "f5f5ffd7fffffdffffffff7fd5f575fffffffffd75dd7ffff7g128/dg17/dfdg21/dfdg27/dg17/dfffdg4",
  "9/5fdg27/5fdfff7fdfff7fffffdg13/dfffffffff7g12/7g34/7g23/77g16/7g22/777fff7ffffff77fff",
  "7f7fffffffffd7ff55g42/dfffd55dfdd5ffffff55fd7g13/dffdfffffffff5fd5dffffff7g15/dg14/ddg",
  "22/dfffdffffffdddddddfdddffffffffdg17/dddfdffffffffdddg25/777f7fddddf75ffd55g18/d55f5f",
  "f77ff7dfdfdd5dff7ffdffdg19/5ddd5dddfdf7g30/5ffdf75dfdf5g15/dffff5dddff5ff55fffdffdfdff",
  "fdg10/dffddfffffff5dfddfdd5ddf7g23/777ff7fddf77f5ff57g14/dfdfd77ff757dff75f5f7f55g16/5",
  "5ff5f755f5f77ffffdf5fd77fff7g247/d7ff7dg16/77g23/dfffff5g12/d7fffffffffdffffffdffdffdf",
  "fd75dffdffd7fff77fff7fffffff"]

/-- Packed bitset 52 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask52 : Nat := sunMask% [
  "g43/dffdg26/dffdg24/dg66/ddffffddg11/dg23/dffdg11/dg13/dfffdg15/ddg24/dfffffff7f5fffdf",
  "fdffffff7g21/df5g13/7fff7g36/7g20/7g19/7g41/7ffffffffddg22/7g19/dfdf75dg15/5g23/dfdg18",
  "/7g127/ddfffdg15/dffd5fdfdg18/dd7ffff5ffffdg41/df7g160/7g20/dff7g44/dg195/7fffff7g33/7",
  "g13/7fff7g11/dfffdg19/ddffddg15/ddfddfdfffddffdffffffddfffffdffdg13/ddddddg24/dg26/dg1",
  "7/dffffffff55fff7fffffff5g23/dfdffdffdffffffff7fff7g26/dg23/dfffdddg10/dfffffdffffffdf",
  "ffdg12/dfffffdffffddg67/7g53/7g58/dfdg17/dffd5g22/5dfdffffffffdfffff7g54/dg29/dg17/dg2",
  "69/dg17/dg25/dg27/dg71/dfdg27/dfffffffdfffffffffdg71/7g23/7g17/7g22/7fffff7g76/75ffff5",
  "ffffffd7g33/dffffff7g15/dg14/dg23/dfffdg15/dfffffffffdg17/dfdfdg10/dg37/7fff77g19/7fff",
  "ff7fff7g47/7g33/dff5ffdg22/5dffff5g10/dfffffdg22/5ffddfff5fdg38/7ff57g16/dff77ff7f7dff",
  "7ffdffff5g23/ddf5fffffffff7fdfffff7g247/dffffdg41/dfffff7g12/d7fffffffffdg12/dffdfddff",
  "dffdffff7g12/"]

/-- Packed bitset 53 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask53 : Nat := sunMask% [
  "g27/dg18/ddfffffffffdfffffdg12/dg11/dffffdddfffffffffdg62/dffffffdg11/dfffffdg17/dg11/",
  "dffdg13/dfff5g13/7fff7g23/dfd7g10/5ffdg24/dfffdf5g10/dff7f7g129/dddg22/7g17/dfdddf57ff",
  "dfffffff75fffd5g17/5ffdff5fdfdg14/7f7g127/ddfffdg12/7fff7f57g22/dd7ffdf5fdff57fffdg19/",
  "dg10/5ffd5fdf7dff7f7g154/7ffdg14/dffdff5g10/d7g11/dg20/dffffffffdffdg151/7g37/7g33/7g1",
  "3/7fff7g11/dfffddg40/dfddfdfdfdfddfffffffddffffffffdg13/dddddddffddg23/77g21/dg17/dfff",
  "fffff75g11/5g22/75fd75fffdfffffdff7g58/ddg11/dg12/dfffdg12/dfffdfdfffffddg34/7g31/7fff",
  "7g11/7g37/7g37/7g38/7fffff7ff7g14/7ffff77g11/7ffff7f7f7g50/dg29/dg17/dg11/dg257/dg41/d",
  "fdg27/dg71/7fdg27/5fffff7fdfff7fffffdg36/7g58/7g17/7g22/77g12/7fff7f7fffffffffdffff7g4",
  "2/dffff5dg11/5g41/7g54/dg19/dfffffffffdg17/dfffdfffffffffddg37/7fff7g20/7fffff7g10/7ff",
  "f7g25/7fff7g37/7fffff7g25/7fffff7g39/7fffffff7fff7g36/7ffdg17/dfff7fffd7ffffdf5fffd5g1",
  "7/7fffff5dfdfffffffdf7fdg253/dffffdg41/dfffff5g12/d7g22/dffffddfffffdffff7g12/"]

/-- Packed bitset 54 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask54 : Nat := sunMask% [
  "g46/dg17/df7g27/5dg12/7fff7g57/dddffddfffffdffffdfdg21/ddg11/dfdg13/dfffdfffffff7fff7g",
  "27/dfdfffffffff5g12/d7g21/df5g13/7fff7g19/7f7f7g10/dg22/7f7g16/d7ffffffdg24/dfdfffffff",
  "7ffffffffddg59/dffff5g23/5fdfdf7g14/7g127/ddg53/dg17/dfffdg24/dg150/7g32/dg47/dg157/7g",
  "37/7fffff7g33/7f7g11/7fff7g11/dfffdg19/dffddg14/ddfdffffffffddfdfffffffddfffffdg16/ddd",
  "dddg24/dg23/dffdg17/dffffffff75g11/5g23/dfdffddfdffffffff7fff7g50/dfffdg18/dffffffdfff",
  "dg12/dfffffddg126/7g29/7g28/ddg18/dfff5fdg20/555dffffffffd7ffff7g54/dg23/dfffffdg17/dg",
  "269/dg43/dg45/dg55/dg35/dfffffffffdg23/7g146/dg48/7fdffdfffffffd5g29/5ff5fffffff7g15/d",
  "g58/ddffffffffdg17/dfffdg10/dg25/77ff7fffffff5ffd57g20/df5ff7ffffffdfdf7fff7ffdg22/5df",
  "d5fdffff7g36/7g31/7g39/7fffffff7g28/77g13/5g15/dfdffffffff7dfffffdffff5g23/55f5ff7ffff",
  "ff5fdfffff7g247/dg46/dfffff7g12/d7g22/dffd75dfffffd7fff7g12/"]

/-- Packed bitset 55 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask55 : Nat := sunMask% [
  "g46/dfffffff7fffffffff5f7g21/dfffff5d7g11/7g25/7f7g34/d5ffd5g10/dff7ffdg17/ddg11/5ddg1",
  "3/dfffdfffffff7fff7g27/dfdfffffffdf5g13/7g16/ddf7fdf5g10/ddf7g23/7f7g14/7g20/7g33/7g17",
  "/dfdfff7g12/ddg22/7g24/7f7dffffffff5f7ff5g17/5fd7ff5fdfdg144/dg23/57g24/7fddf7g21/dg24",
  "/d77dff7g144/7fff7fffffff7fff7g13/dffddg25/dfffdg12/dfffdg11/d7g144/7g43/7g27/7fffff7g",
  "13/7fff7g11/dfffdg38/ddfdffffffdfddfdfffffffddg22/ddddddg24/dg23/dffdg17/dg47/dfddffdg",
  "86/dffffffdfffdg12/dfffffddffffdg67/7g53/7g29/7g69/77ffff77g11/7ffff7g54/dfffdfffffdg1",
  "3/dfffffdg17/dfffdg49/7ff7g25/777fffff7g22/7ff7g14/77ff7g133/dg43/dg45/dg53/7fdg27/5ff",
  "fffffdfffffffffdg13/dg152/dg52/7dg11/5g41/7g65/ddffdffffddffffffffdg17/dfffdfffffffffd",
  "dg157/7g31/7g39/7fffffff7g29/7g10/7ffdg15/dfdffffffff7dfffff5g22/7fffff5dfdfffffffff5f",
  "dg253/dfff7g42/dfffff5g12/dg23/dfff75dfffffdffff7g12/"]

/-- Packed bitset 56 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask56 : Nat := sunMask% [
  "g12/7ffffefffffffcffeg14/dffceg10/5f76ff6ffffffffdfffffefffcg10/eefffffdffffff7eff7fff",
  "fffffeffeffffffffeg37/ddffcfffffffdfffdfdg21/effeg14/eg10/dfffdfffffff7fff7g27/dfdffff",
  "fff7f5g12/d7fffffffdffdffffffff7g17/7fff7g19/7fff7g26/effefffff7g16/c6ffedffddffffdg22",
  "/efffff7g57/7f7g43/d45d7cfffffffeff7fffffffdfffdg23/dg15/dffdg18/dfff7ffffffcg12/7g13/",
  "7f777fff7ffffffffdg49/dfffdg10/ddfffffdfffdg175/6fff6g11/7g13/effdcfffff7fffefff6ffdff",
  "ffffffefffcdffffdfffffffffef7g11/6g24/7g16/7g20/7fffff5g33/7f7fff7f7g30/eg40/7ffff67ef",
  "f76fffeg15/efefffffff67ffeffffffff7ffe7g11/deffcffffeg17/ccdg13/dffcdffdffffdfecffefff",
  "fddfceffdffffdcfffcfffffffefeeeg24/dg24/dg19/dfffffff775g11/5ff7fffffffdg11/77fffff5fd",
  "7fffffff7fff7g50/dfffffffdffffffffddffffdffceffffffffefeg12/efddg26/effffffff7ff77g10/",
  "6g23/77f7fffff7fffeffff6g33/7g28/7fff7fffffffffcedg13/dddfdg13/5fdeffdfcg11/effffffff7",
  "77g13/eg30/eg25/cfffdg19/dfffffdfffffefffefffffffefefefefffefffffeg253/edfdffffffffeg1",
  "4/eg14/efdfeg16/dfffffffffdffffcfdfffffffffefffefeg11/eg176/eg26/efffffeg41/eg11/efffe",
  "g34/777f7f7ffffffff7fe7g10/efeg12/777f7fffffff7g12/effcffffffffeg40/74ffcff5fdcff5fdef",
  "ffffffdefefdffffff76fffff7g10/7g23/76ff7efffffffffc5dg13/efffeffff5ff6fe7fd5df5ffffe7f",
  "fcdfffdcfffdg12/5ddd5dg43/dfddg21/dddff55g10/5fdfffddfffddfdfffffffff77fff5dfdffff7g19",
  "/effffffff6fff6fffffffeff47g13/edfcfffff57f5df5fffdfeff5g15/eg13/7ffffffff77feff7g127/",
  "dg11/77fff6fffffffffcf7g17/efffdfff5feff5dffffdg10/edffdfdg13/7fffefffff77g38/eg19/cff",
  "fff7g12/d7g10/dffffcg11/6dffcfffffff6g12/"]

/-- Packed bitset 57 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask57 : Nat := sunMask% [
  "g12/7g30/dffdg26/dg27/dffffff7g78/dfdg50/dfffdg39/dfdfffffff7g14/d7g41/7g19/7fff7g52/d",
  "7g41/7g57/7f7g43/d55dfdg10/7g128/dg71/dfffdg175/7g32/dg243/7g41/7g11/7g15/dfffdg22/ddg",
  "14/dffdfffdg15/ddfdfffdg46/dg24/dg19/dffffffff77g11/5g22/77fffffdfdffffffff7fff7g50/dg",
  "16/ddffffdg29/ddg155/7g29/dfdg15/dfffffdfdg20/777g70/dfffdg19/dg356/dfffffffffdg337/77",
  "7f7g10/7g40/7g15/dg49/77g11/5g22/77fffff7g167/dfdg22/dddff77g39/5dfdffff7g28/7fff7g10/",
  "57g16/dfffff57f7g11/5g44/7g300/7g12/d7g27/7dffdfffffff7g12/"]

/-- Packed bitset 58 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask58 : Nat := sunMask% [
  "g46/dg13/7fff7g18/dg17/dffffff7fff7g58/ddffdg11/dfdg50/dfffdfffffff7fff7g27/dfdfffffff",
  "ff5g12/d7fffffffdffdg30/7g19/7fff7g35/7g16/d7fffdffddffffdg28/7g103/d55d7dg10/7g128/dg",
  "53/dg17/dfffdg175/7fff7g11/7g16/ddfffff7fffffff7g15/dg17/7g11/7g182/7ffff77ffff7g29/7g",
  "12/7g15/dfffdg22/dddg13/dffddfffffffdg10/ddfffffdffffddfffdg36/dg44/dfffffff775g11/5g2",
  "2/77fffffdfdg63/dg16/dfffffdg29/ddg35/7g41/7g48/7g28/7g29/ddg16/7fdfffdfdg20/77g71/dff",
  "fdg19/dg294/dg42/dg28/dffffdfdg330/77g13/7ff7g25/77ff7fffffff7g15/dg50/dfffffffddg13/d",
  "ffffdg48/77ff7g10/d5dg22/5ff7ffffdfdfdfffff7ffdffffdffffdg12/5fdd5dg73/77g10/7g23/7fff",
  "f7fffffff7g28/7g14/5g15/dfdfffffdff7dfffffdffff5g44/7g127/dg12/7fff7g11/7g21/dfff5ffff",
  "5fffffdg11/dffdfdg13/7fffffffff77g64/7g12/dg11/dffffdg11/7dg10/7g12/"]

/-- Packed bitset 59 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask59 : Nat := sunMask% [
  "g24/7ff57fffffddg18/7ff55ffff55f7ff5g12/ddfffffffff55f7ff5ffffffff7g25/7f77g14/ddg17/5",
  "5ffdd5fffffffffdf57fffdffffffdfffdf5fffddff7fd5f5ffff777g12/dfdfdfffffff7fff7g13/dg21/",
  "dfff5g12/d7fffffffdffdfffffdff77dd5fffffffff7fff7g23/7f7g15/dfdffdg31/7fdffffdfffdffdf",
  "d57fdg20/7g12/dddg10/7f7ffffffff7f7ffddddg21/7f77fff5d7df5g16/ddfdffffffffd75d7ff7f7g1",
  "4/dffddg19/5ff55fdg19/755g13/dffdffffffffdffddf5ff7ff5ff75fff755ffff77f7g14/dg29/dddg1",
  "6/dddg11/dg17/dffffffffdffdffdg33/7ff7ffffffff7g29/7ffffffff7g32/7g35/7f7f7fffffff7fff",
  "7ddg19/7f5fff7dfffffdffffffffdg13/7ffdff7d5fff7fffff7f7g24/7f7ff7ffffff7ffff7g24/df5ff",
  "ffffffdg12/dffffddfffff5fdff57f7fffffffff7g23/7g11/7ff7g22/77ffff77ffff77g20/7fffff7ff",
  "7ff7f7fffff77ff7g11/dffddg22/dg25/dfddddfffffffddfffffdffffddffddffffffddddddg24/dffdg",
  "20/dffdfffffdg17/7f755f5fffff57ff5ff7ffdg16/75f57777f77g54/dg15/dfffffdffffffffdffdfff",
  "dffffddfdfdffffffdfffffddg35/77g10/7f7g22/77g17/7g34/77g28/7g12/dffddg19/7g11/5fff5f5f",
  "fffffffddfdff55fdfff7g10/77ffff7g42/dg21/dg13/dfffffddffffffffdfffffffdfffdg49/7f77g25",
  "/777f7g25/77f77g13/777777g133/ddg28/dg42/dffffdfdfffffffffdg41/77f7fffffff57fd5g25/5f7",
  "d5fffffdf7fff7ffdffffdfffff5ffd7fffffff557f7g191/77g12/77f77g26/7777fffffff7g41/ddffdg",
  "19/ddfddffffddffffffffdffffddffddfffffffdfffdg36/77f77fffffff5ff5d7ddddddg15/75ff7f77f",
  "ffdfdd7ff77ffdffffddfffdg12/5dd55f7ff7f7g36/7ff7g68/7fffff7ff7g27/77g37/dff7dfdfff5fff",
  "f5g11/dfffff5ff7ff5df5ff77ffff77f7g133/dffdfffffffff7f7ffffffffdff7f7dffdfdg15/dfd55ff",
  "fffff5fd5dg10/ddfdfdfffdfffffffff7f7ff77fff77g35/dg10/dg17/5g12/dfff7fffffffdffffddfff",
  "ffdfff75dfffff7fff77g12/"]

/-- Packed bitset 60 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask60 : Nat := sunMask% [
  "g34/ddg22/dfffff7f7g27/df7g11/7g43/ddg17/ddffddg10/dfdffffdg16/ddg27/dfffdfffffff7fff7",
  "g39/5g12/d7g21/dfdg13/7g23/7g17/dfdffdg33/dffffdg46/ddg27/dddg29/df7ff5g29/77f7g173/dd",
  "g217/7fff7g11/7dg22/7g36/dfffddg11/7g24/7g11/7ffff7g26/5g35/dffdff7g33/7g37/7fffff7g47",
  "/7fff7g11/dfffdg22/dg27/ddfdfffffffddfffffdg16/dfddfdg24/dg23/dffffffffdg19/775g11/5ff",
  "7g20/dfdg92/dg23/dfffffddg126/7g82/7g119/dfffffdg17/dfffdg265/ddg28/dg42/dg16/dg55/ddg",
  "29/dfffffdffffffffdg23/77g193/77g13/7ff7g26/7ff7fffffff7g41/ddffdg20/dffdffffddg26/dff",
  "fdg36/77ff7fffffff5ffdd7ddddddg16/5ff7ffffffdfdf7fff7ffdg22/5ddd5ffffff7g36/7g71/7g36/",
  "7g38/dff7dfffffdffff5g23/ddfdff77fffff7g135/dg12/7g10/dffff7dffdfdg15/dff75g10/5dg29/7",
  "fffffffff7g47/dg17/7g12/dg23/dffffddg10/7g12/"]

/-- Packed bitset 61 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask61 : Nat := sunMask% [
  "g27/dffffffddg18/7fffdffffd5f7ffdg23/ddf7ffdffffffff7g25/7f7g15/ddg17/d5ffddg10/dfd7g1",
  "4/dfdfffddg13/7g13/dg11/7fff7g39/5g12/d7g16/dffffdg11/7fff7g23/7f7g15/dfdffdg48/77g22/",
  "7g12/dddg10/7f7g13/ddddg28/7d7ff5g16/ddfdg12/7g142/dg30/ddg16/ddg30/dg168/7g11/7fff7dd",
  "g26/dg14/dg16/dffffdg11/7g26/7g41/5ffffffffdg26/dffdg36/7g43/7fffff7g21/7g19/7fff7g11/",
  "dfffdg22/dg25/dg12/ddg22/ddddddg24/dffdg23/dg65/dg61/dg15/dg14/dffdfffdg16/dfffffddg47",
  "/7g24/7g53/7g29/7g69/77g16/77ffff7g42/dg21/dg13/dfffffdg17/dfffdg49/7ff7g25/777g45/777",
  "f77g133/ddg28/dg59/dg41/77g10/7fddg29/dfffffdffffffffdg13/dfffffffff7g194/7g13/77ff7g2",
  "6/7ff7fffffff7g275/7g71/7fffff7g31/7g40/7dfffff5g22/7fffffddfdff7ffffff7g138/dffffffff",
  "f7g10/dfffffdffdg17/dff75g10/5dg19/dg14/77g40/dg10/dg17/5g12/dg17/dfffffdffffddfffff7f",
  "ff77g12/"]

/-- Packed bitset 62 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask62 : Nat := sunMask% [
  "g24/7ff77fffffddg18/7ff7dfffffff7ff5g23/ddf7ff5ffffffff7g27/7g16/dg21/df7fffffffffdf57",
  "g27/7ffffff77g13/dfdfffffffff7g17/dg25/5g12/d7g21/ddg10/7fff7g43/dffdg31/7ffffffdg61/7",
  "g38/7f7fffffffff5g30/7ffffff7g14/dffdg26/dg35/dffdg29/dg23/dg30/ddg30/dg26/dfffffdg33/",
  "7ff7ffffffff7g29/7g41/7g35/7g11/7fff7ddg25/7dg14/dg16/dffffdfff7fffff7f7g29/7ffffff7ff",
  "ff7g26/5g33/dfdffdg12/7g67/77g38/7f7fffff77ff7g11/dffddg61/ddg22/dddddg25/dffdg53/7g12",
  "/7g22/dff7ff7g55/dg30/dg23/dfffffdg48/7f7g41/7g34/77g83/7g117/dfffffddg16/dfffdg49/7f7",
  "7g25/777g45/7f7777g133/ddg28/dg42/dg16/dg101/dg232/77f77g26/7f7ffffffff7g275/7g77/7g72",
  "/7dfdg32/ddfdff7ffffff7g135/dffdfffffffff7f7g14/dffdg20/75g10/5dg31/7ff7fffff7g46/dg30",
  "/dfff7g19/dffffddfffff7fff77g12/"]

/-- Packed bitset 63 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask63 : Nat := sunMask% [
  "ffffff9d999f3f3377bfbfbf9f999f1515155f5555959f95f573d55df11f177157151595bdf9ddffffff15",
  "11151f911555f55f1553153f3f3715111d1df19f9df99fbf333f3f3f3fffffff1d1f3f5d5dff9d9f9f1df1",
  "1ffdf11f9fd9ff5df55fbdfbdfffffff5d55ff3d91ff7fff7f3f111f3fff3f1d3d1f175b7f9fb9ff37fb7f",
  "3f3f7fffffff171d7f575d7f179bff17397fdff9ff1f59ffff197ffffdg10/99ff3f997f57fd7f17197f3f",
  "3f7f575d7f555fff9d9ffd3f7ff73f3ff7f71ff7151ff5171ff5159ff5373fffd5ffff9ffffd975ff5bdff",
  "fdffffff9d9ffd159ff555ffff151ff53f3ff7151ffd55555fddddfd77777fffffff5775df55555dd5755d",
  "55f5df557f5f77ff7f57555d55f55dfdfdddffffff55f55d55f55d77ff7f7f777f7f7f7fdddddd9ff9bfbf",
  "bbbfbfbbbfffffff9f999f9fbf9fdfdddf9f999fbfb99fdff99fffffffdfddfffff9dfffffff9f9bbf9f99",
  "9ffffdfffffb9fffffffbf999f9ffd9fffbfbf37b7377f373717f53757bf151775f59fb5955f371557f5ff",
  "1775559fbd9fbffdddffffff17351517b5ff57f55f17355f3f3f3fffff9df5515fddddfd777777ff777797",
  "355f1515dd1511df1591d5ffffff55f15fb75155ffffffbdfdddffffff15155d17915555f5df153955ff3f",
  "7ff5115dddfdfffffffff7f777fff777d7fd57d5f555d5f555d5f5d5d5f555fdf55fd7fd5fd5f5f5fdfddd",
  "g15/755d5f55fd5f757ffff77d5f5dd95531f9d9b9df73337bfbfbffffffff517159513f595b395b73b37d",
  "7f31f9fffddb71f1fbdfbddffffff951315959315d5f75fffffffbf3f37b7333ff759ff9f99fd373bf73f7",
  "ff7f719f7571df5171ff517d9f51739f557f9ff575df5fffffffffdfdffffff1f1ffd1799fd57fdff1719f",
  "57ffff7171ffd57f55fffffff77f7777ff777ffd5f75fd55f55d55555dfd555f55555f55f5ff57f55df55f",
  "ffdddg12/55d55555f55f55df557fff7755d55d15f51fddddfdb7f737ffbfff17151715171555351515959",
  "f15355575f51fbfdddd15159fbdfdfdg12/15f51555f55f1f15153f3f3f55971df5539f9dd99f3773f73f7",
  "7b7ffffff15d5959551fd9fd99f1f719557f19f1771dffffffffdf9ddg12/15db9f55f7df1555d5bfffbf1",
  "551dd77777fffffff77f77f7f777f57555f55d55fdddddfffffff55755f5fffdf5755ff55555ffdfddffff",
  "fff55555f55f55f55f55f5d555f7f7f7f555d5f37733fbfbbbfff33bf3f3f3f37337f373f3f77f77f3fb3b",
  "f77733ff7f33f77777f37333fbffbffffffff373b3f37b33f77f7fff7b33f3f3f3f37333f9dd9fffd99fdb",
  "fbbffffbfffdf99ff9d9fffbfbbff9d99fd9db9fdffffff9ff9fd9d99fdfdfffdffffff9d9ffd9db9fdddf",
  "fff9d99fdbfbfff9d9bfd15511fffffffbfbbbf7f373797113f555555151915159f9f9fbfdd55f11f37737",
  "71f3115bdfdddffffff151115ffffffd5fd5f1511157fff7715111df5515f9db9fd373377bfbfffffffff9",
  "dbddd3f37771791f5173f5775f15f17f9559f99ddfffbffffffff35115575d5fdg12/3f3f771551dd75513",
  "f9d99fdffffffffb7f7171337ffffff15313595d1bf55ff7f5ff17f9f71751f1fb5bdf9fdffffff3593351",
  "5f175f5f57f1711353fff3715113dffffff9d99dd37337fffffff17115f373f771f11551591d5ffffff55f",
  "15f975955555555bdfbfdffffff55555537f777f7f7fff55f55ffffff15197dffffffddd99d37f3373f77f",
  "79f711f3777f795f11517d19555f11555f51fffffff155515bdfbddffffffdddfddf5d3155df55f1d51157",
  "fffb715591d15f15f9ff99d37f33fffffff57f55f15f51d55f59d95f1bd1ff11dddf99f17f15d15f11dfdf",
  "dfdffffff15f11dfffffff5f55f9dfd9d3fff3f55ff5d9df9ff9ff9fffffbbfffffbfffffffbfffff9df9f",
  "dbffbbf9dff9dddfddfdffdddfffffffdfdfdfffffffdf99d9df9fdddfddf9df99dbfffff9df99dg12/377",
  "33f7f373f1711bfffffff15111f37b3bf55755f55f11f17f15f15331ffdf9dfffffff9d999f1f9f1f7df75",
  "f1d111f3f3f7f15111fbffbbfbfbbbf3f33373f37373f37773f3737bf33373fb3b7ff3377fffb3fffffff3",
  "f3337bffbffffffffbfbbbfffffff7ff77f3f3b373fff373fb73f377bbf9d9fdf3f33bf3f3fbf17319f373",
  "7bf95199f159f9fffffff57ff9f9751fffffffffdf9dfffffff37b3bf15959fd5f7fff5119f3f3fbf15119",
  "f15ff1f9dff9f77ff773fff771fff1715ff1795ff1755ffd79dff9f55ff1f97ffd71fff1fbdffdfffffff3",
  "7ff375fff5777ff7f1fff1f3fff3715ff1ff7d1ff9d9dffb733ff3f37ff9753ff9d9dff77f7ff37b3ff357",
  "1ff75f3ff1f51ff1511ffbdf9ffffffff9f99ff55d5ff57f5ffffffffbf3fff1511ff15df1f9d9f9d77ff3",
  "f3fbf37d79f17159f35159f15159f95f5ff1555ff5f17df55159f17bdffddffffffdddffd159f1555ff5f1",
  "59f15ffffff159ffd"]

/-- Packed bitset 64 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask64 : Nat := sunMask% [
  "ffffff9d999f3f3337bfbfbf9f999f151515555555159f95f5311555f11f175157151115bdf9ddffffff15",
  "11151f911555f55f1511153f3f3715111d1df11f9df99f3f333f3f373fffffff1d1f1f5d55ff1d9f9f1d31",
  "1ffdf11f9fd9df5df55fbdf9dfffffff5d55ff1d91ff7ff77f1d111f3fff3f1d111f17597f9f99ff373b7f",
  "3f3f7fffffff171d7f575d7f1799ff17397fdff9ff17597ff7197ffffdg10/99ff1f997f57fd7f17197f3f",
  "3f7f575d7f155fff9d9ffd3f3ff73f3ff7f71ff7151ff5151ff5159ff5373fff55ffff9ffffd151ff5bdff",
  "fdffffff9d9ffd159ff555ffff151ff53f3ff7151ffd55555fddddfd77777fffffff57555f55555d55555d",
  "55d5df557f5f77ff7f57555d55f55dfdfdddffffff55f55d55d55d77f77f7f777f7f7f7fdddddd9ff99fbf",
  "bbbfbfbbbfffffff9f999f9f9f9fdfdddf9f999f9fb99fdff99fffffffdfdddfbff9dfffffff9f99bf9f99",
  "9fdffdfffff99fffffff9f999f9ffd9fffbfbf3737373f373717f517173f151735f51fb59517351557f5ff",
  "1775559fbd9fbffdddffffff17351517b5ff57f55f17351f3f3f3fffff9df5515fdddddd777777ff377717",
  "115f15155515115f1591d5ffffff55f15f175155ffffffbdf9ddffffff15115515915555f55f151155ff3f",
  "77f5115dddfdfffffffff7f777fff777d7f557d5f555d5f555d5f5d5d5f555f5f55fd7f55fd5f5f5fdfddd",
  "g12/dff555d5f55fd5f557ffff77d5f55d95531f9d9b9db73337bfbfbffffffff517159513f5959395b733",
  "37d5f31f9ffbdd951f1fbdfbddffffff951315959315d5f75fffffffbf3f37b7333ff759ff9f99fd373bf7",
  "3f3ff7f719f7171df5171ff51799f51739f557f9ff575df5fffffffffdfdffffff1f1ff51799f557fdff17",
  "19f53ffff7171ffd55f55fffffff77f7777ff777f7d5f755d55755d55555dfd555f55555f55f57d55f55df",
  "55fdfdddg12/55d55555f55f55df557fff7755d55d15f51fddddfd37f737ffbfbf17151715151515151515",
  "959f15351555f51f9fdddd15151fbdfdfdg12/15f51555f55f1f15153f3f3f15151df5519f9dd99f3773b7",
  "3f77b7ffffff1555951551f59fd99f1f719555f19f1751d7fffffffdf9ddg12/15d19f55f5df155195bfff",
  "bf15519d77777fffffff77f77f7f777f57555f55555fdddddfffffff55755f5fff5f5755ff55555ffdfddf",
  "ffffff55555f55f55f55f55f55555f7f7f7f55555f37733fbfbbbfff333f3f3f3f37333f373f3f77f77f37",
  "b3bf37333f77f33f77777f37333fbffbffffffff37333f37b33f77f7fff7333f3f3f3f37333f9dd9fffd99",
  "fdbfbbffbfbfff9f99ff9d9fffbfbbff9d99fd9db9fdffffff9ff9fd9d99fdbdfffdffffff9d9ffd9d99fd",
  "ddffff9d99fdbfbfff9d99fd15511fffffffbfbbbf3f373717111f555555151115159f9f9dbf9d55f11f37",
  "73771f1115bdf9ddffffff151115ffffff55f55f1511157fff7715111df5515f9d99fd373377bfbfffffff",
  "ff9d9ddd3733771591d5153f5755f15f17f1559f99ddfffbffffffff15115555d5f5g12/3f3f7715115d15",
  "513f9d99fdffffffff37f7171137ffffff1511351591bf55ff7f5ff13f1751751f1f35bdf9fdffffff1511",
  "3515f135f5f57f1511353fff3715113dffffff9d99dd373377ffffff17115f3737771f11551591d5ffffff",
  "55f15f175155555555bdf9ddffffff55555537f37777f7fff55f55ffffff15117dffffff9dd99d3773373f",
  "77f71f511f3777f715f11515d19515f11555f11fffffff155115bdf9ddffffffdddfddf5d11555f55f1551",
  "153fff3715511d15f11f9ff99d37f33fffffff57f55f15f51d15f11d15f19d1ff11dddf99f17f15d15f11d",
  "fdfdfdffffff15f11dfffffff5f55f9df99d3fff3f55ff5d9df9ff9df9ffbffbbfffffbfffffffbfffbf9d",
  "f9fdbffbbf9dff9dddfddfdffdddffffbffdfdddfffffffdf99d9df9fdddfddf9df99dbfffbf9df99dg12/",
  "37333f3f373f17111fffffff15111f37b3bf55755f55f11f17f15f15111ffdf9dfffffff9d999f1f9f1f55",
  "f55f15111f3f3f3f15111fbffbbfbfbbbf3f33373f37373f33373f37373f33373fb3b7ff3337fff33fffff",
  "ff3f3337bffbffffffffbfbbbfffffff7ff77f3f33373fff373f333f3773bf9d999f3733bf3f37bf17119f",
  "3737bf15119f159f9fffffff55ff9f1751fffffffffdf9dfffffff3733bf15919f55f5fff5119f3f3fbf15",
  "119f15ff1f9dff9f77ff773fff371fff1715ff1715ff1755ffd79dff9f55ff1f17ff571fff1fbdffdfffff",
  "ff37ff375fff5777ff7f1fff1f3fff3715ff1ff551ff9d99ff3733ff3f37ff1711ff9d9dff77f7ff37b3ff",
  "1531ff55f1ff1751ff1511ffbdf9ffffffff9d99ff55d5ff55f5ffffffff3f3fff1511ff15df1f9d9f9d37",
  "ff3f3fbf37179f17159f15159f15159f95f5bf1555ff5f17df55159f17bdffddffffffdddffd159f1555ff",
  "5f159f15ffffff159ffd"]

/-- Packed bitset 65 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask65 : Nat := sunMask% [
  "g34/ddfffffff5ffd7f5ffd57ff7df77f75775f7f5fdffddg12/7ff775fdffff7dff557g11/7ff7g14/7f7",
  "f7fffffffffdg11/dfdfdff75ffdf7fffffffffdf7fffdffdfffffff5d7fff7fd7ff7fff7fff575f7fff7f",
  "ffffff5fdf7g13/7f7f7fffffffdfdfffffffff7fdfffd77fffffffff5f5fffff5g21/7fdf7fd7ff7ff7ff",
  "7f7f7f7g127/5577g20/577fdfddffddfffffff5f7dfd57f5fffffff777f5d55f77ffdfffdffffff55f75f",
  "57f7fd77g10/7f7f7g127/dg17/7f777f57fff7g18/dfff5557ffff5f7755g10/ddffffffdg11/57f75f5f",
  "77g156/77d7ff5ffdffddfffffff5f7d7d5f75ffff7dfd7ffffd5fff5fdffddg15/77ffff77ff5ff57ffff",
  "7fffffffff57g27/ddfddg21/7dfdfffddf75ffffdffddg13/7f7f7f5f7dfffffffff7g27/7f7g21/7g11/",
  "7fffffff7g27/7g11/7f7fff7g11/d7ffdg21/dff7dfdfdffffffff5dfd7d5ff55f5f7dfdfff7fd5df75ff",
  "ffdg13/d7d775dff75fd5fff5ffff7ffffffffdg29/dg11/dg11/dfffffffffdfdfffffdfffdg17/dfdg23",
  "/777g14/7ff7f7fffffffddffdffffffffdfdfdf77df57f7df7f77dffffffffdffddg12/57dfff55f7df55",
  "57f5g13/777g17/7fff7dfdfffdfdg19/5g11/5557fffdffdfffffff7777ff57f7ff5ff7df5d57dg31/7f7",
  "f7g19/7ffffff7ff7ff7ffff777f7g19/777f7f77ff7f7ffffff7ff7f7f7g40/dg11/dg21/dfffffdfdg21",
  "/dfdfffffdfffdg12/77777g13/7ff777f77f7g14/7g10/77f7ff77777f7f7777g12/77777ffffffff7ff7",
  "f7777777fff7ffffffff5575g25/ddffddffffff77d7f7f77f7775ffdf57ff55dfdffdg12/75775777d7g1",
  "4/7fff7fffffff7557g17/7g21/5d7fff5ff7f7ff7ffff7775ff5ff5fdg10/75f77f77f775f7f77fffffff",
  "7g35/d75f5g25/55f7dff75f7f75577ffdg10/5f775ffffffff7f7g38/7f7fffffff7g13/7ffff7f7f777g",
  "12/777777g21/777ffffff7f77f77g11/5ff7g44/dff7ffdg11/5ff7fffffffdffffffdg14/7ffffffff7g",
  "11/dg53/dfffffdffffdfffffffdfffdfffffffdffffdffffdffffffddfffdg150/7ff7ff7g17/7ff7g56/",
  "7f7fff7g31/7fffd77fdg15/dfdfffffffd7ffffff5g10/dffdffffffff7f7ffd7dffff7f7fff757dfff7g",
  "249/5fdf5g17/77ffffffdddffdffffff7fdfd7f5ffd555ffffd7dffdd5dff7fdffdfffffffddfffff7df7",
  "555ff5f5dff55g12/"]

/-- Packed bitset 66 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask66 : Nat := sunMask% [
  "g54/7ffffff7ffff7g23/7fff7fffffff7fffff7g14/7g16/7f7g28/7g17/7g23/7ffffff7fff777fffff7",
  "fffffffdfff7g13/7fff7g25/d7g10/5g29/7fff7g11/7f7g131/d5g22/777g16/dffdfd57fffffffff777",
  "ffd5ff7fffdfffdfffffff5f75ff7f7fd7g143/dg17/7f777f77fff7g18/dffff557ffff5f7ffdg10/ddg1",
  "8/5fff7f5f77g156/7ff7ff5g14/dffdff5f7ffffffffd7g11/dfffdg15/7ffffff7fffff57g150/7g71/7",
  "g11/7fffff7g174/dg11/dfffffffffdfdg27/dg70/dfdfffffdfffdg14/dffddg12/dfffffdfffffddg19",
  "/7g17/7ffffdfdg25/5g11/5dfffffdg13/7fffff7ffffffff5d57dg33/7g28/7g11/7g23/7ffff77g11/7",
  "ff7f7f7g52/dg27/dfdg21/dfffffffdg38/7ff77f7g25/77ffff7777ff7ff77g14/7f77g13/777777ffff",
  "7ffffffffdffdg50/dffdfdfffffdg18/dffdg32/dg41/dg21/dfffffdfdg11/dfffffffffdg49/7dg28/5",
  "fffff75ffff7fffffdg64/7g32/7g41/77fffffff7f7fff7g11/dff7g44/dff7ffdg11/5g10/dg30/7g65/",
  "dfffffdg12/dfffdg17/dffffffddg154/7ff7ff7g83/7g31/7ffff77g27/d7ffffff5g22/7fffff7dg10/",
  "77g255/dfff7g17/7g26/7fff557fffffffffdd7g23/7ff7ddfffff5fff77g12/"]

/-- Packed bitset 67 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask67 : Nat := sunMask% [
  "g54/7fffff77ffff77g26/7fffffff7fff7g31/7fff7g63/7g21/7fff7fffffffdg21/7g37/dg45/7g133/",
  "5777g20/777g18/7fff7g10/77fffd5g24/7fffdg144/dg19/77ff7ffff7g24/5fffffdff7f5g10/dg25/7",
  "ff7g156/7ff7ff7g16/7f7f7f7ffffffdffffffffdfff5fdffdg29/57g14/dg55/dffffffdg10/dg61/7g8",
  "3/7fffff7g196/dg29/dg42/7ff7g29/7ff57g17/dg17/7g10/75f7g17/7g17/7fff7g28/5g11/55dffffd",
  "ffdffffffff7f7g14/7ff7g32/7f7g21/7ffffff7fffff7ffff77g23/77ffff7g11/7ffff7f7g74/dfffff",
  "dfdg21/dfffffffdg16/777f7g16/77ff7ff7g25/77ffff77f7ff7f7ff7g30/7777777fff7ffffffffddfd",
  "g55/dfffffdfdg23/dg28/5f7g41/7ffffffff7ffffffff7f5fffff5g13/5f77fffff75g12/7g65/d7ffff",
  "ffdffff55ffffdg12/7g51/7f7fffffff7g13/7ffffffff7g42/7fffffff7f77ff7g11/7ff7g47/7g14/7g",
  "41/7g11/dg53/dfffffdg24/dg17/dg157/7ff7g17/7g65/7g31/7ffff77g27/d7ffffffdg22/7f7fff7dg",
  "10/777ffff7g249/dfdf5g17/7g30/75fffffdfdffddfdff7ffffdg17/7dffffff7fff57g12/"]

/-- Packed bitset 68 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask68 : Nat := sunMask% [
  "g34/ddg18/7fffdffff75f7ffff5g21/775ffffff7ffff77g33/7g29/5ffdg11/dfffffdg11/dg14/7fff7",
  "f5g13/dfdg15/7f7f7fffffffdfdg59/df7ffffffff7ff7f7f7g129/d5g23/7g36/7f7ddffffffdg16/d7f",
  "7fdg14/7g129/dg23/7ffff7g22/d55fffffff7fddg30/5ff7df5f77g156/77f7ff7ffdffdg23/dfffffff",
  "f7fff5fdg19/77ffff77ffdff57g14/dg28/dfffdg29/dfffffffdg17/7fff7fdg40/7f7g33/7fffffff7g",
  "39/7f7fff7g11/dfffdg48/dg12/ddfffdg18/dfdffddfffdg84/dg29/dg59/dg37/dg16/dfffffddffffd",
  "dg17/7f7g17/7fff7g59/7f7g16/77g69/7g28/77fffff7g11/7ffff7f7g40/dg39/dfdg21/dfdfffffdg3",
  "4/7fff77f7ff7g25/77ffffff7fff7fff77g30/777777g133/dg69/dg13/dfffffffffdg49/7g29/5fffff",
  "fdffff7fffffdg97/77g13/77ff7g22/77fffffff7f7fff7g11/dff7g47/7g14/5g32/7ffffffff7g272/7",
  "ff7g77/7g37/7ffff7ffdg26/7ffffff5g22/7fffff7dg10/75fdg253/dfff7g17/77g11/dg17/5g12/dff",
  "ff7g22/75dfffff5fff77g12/"]

/-- Packed bitset 69 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask69 : Nat := sunMask% [
  "g53/77ff7fffff7777ffff7g22/77ffffff7ffff7g34/7g29/7ffdg17/dffdg27/7f5g35/7fffffffdg75/",
  "7g157/77g40/7g24/7g16/7f7g153/7ffff7g23/75g21/dfffffffdg17/5f77g156/77f7ff7ffdffdg22/7",
  "dg12/5fdffdg29/57g15/7g27/dffddg21/7dfffffddg10/dg14/7fff7g14/7g27/7g35/7g47/7fffff7g2",
  "26/dg42/7ffff7g11/dg15/7ff5ff7g15/dg16/d7g10/55f7f5g13/7f7g17/7fff7g28/5g11/5dfffffdff",
  "dfffffff77f7g14/7ff7g32/7f7g34/7g28/77g17/7ffff7f7g40/dg33/dfffffdfdg21/dfffffffdfffdg",
  "13/7f77g13/7fff77f7ff7g25/77g10/7fff77g30/7777777g12/5d75g25/ddffdg17/77fdffdfffff57dg",
  "17/75f75ff7dg15/7g12/dg69/dg13/dfffffffffdg52/7g25/57ffffffdfff7fff7ffdg10/5fff5g59/7g",
  "22/77g41/7fffffff7f7fff7g14/7g47/7g32/dg23/7g272/7ff7g77/7g37/7ffff7g28/d7ffffffdg22/7",
  "ffffd7dg10/757dg257/5g17/77ffffffdffffdg17/75g11/dffff7ffffdfffffffdfffffffff75ffffff5",
  "fff55g12/"]

/-- Packed bitset 70 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask70 : Nat := sunMask% [
  "g47/7fffff77ff7ff77f7777g27/77g17/7g13/dg10/7fff7ffffffffdg12/dfffffff7g13/7ffffffdg10",
  "/7f7fffffdg13/df7fff7f7d7g25/7fffffffdg29/dg51/7ff7g124/5f775g19/777g15/7ff7g14/57fffd",
  "5fffffffffdg14/7fffdg12/7f7fffdg125/dg19/77g32/5fffffdff7d5g10/dfffffff5777d7g12/dg158",
  "/777f7ff7ffdffdg10/7f7f7f77ffdf75ffffffffdfff5fdffdg29/dfffff77f5f7ffff77dg26/ddfddg17",
  "/7fff7dfdfffddff5fffffffdg14/7fff7g14/7ff7f77g21/7g13/dfffffffff7g11/77ffffd7dg21/dfff",
  "fff7dfffffffffdfdfff7fffff5fdg261/7ff7ffffffffdffffdg12/7fffff57f7g15/dg17/7g10/ddfffd",
  "ffffff75f7fffff77g16/77f77g28/5g11/5ddffffdffdfffffff77f77g25/55dg21/7f7fff777g15/7fff",
  "ff77fffff7ffff77g22/777ffff7g16/7f7g16/dg57/dfffffdfdg21/dfffffffdfffdfffffffdffffff77",
  "7g13/7f7777f7ff7g13/7g11/77f77f77f777g42/7fff7f7777ffffff5ffdg22/ddffdfffffff7fffff77f",
  "f7f75ffdf57ff5fdg24/7g16/7fff7f55ffff7ff7g40/d7ffffffff5ff7ffdff775df5ff5g12/75f7f7f7f",
  "f75g11/d7fffff7777fffffffffddfdg31/7ff7ffffffff57ffffdfdfdf7ddff7fdg10/557757f7fff7fff",
  "ffffddfdffffffff55g10/ddfdfffffff7f7fffff7f7g13/7fdfff7ff77f55ff5fffffffddfffffdffdfff",
  "ffffddffffffff7fffffffdddfdf7fffff555g188/dg29/dg164/77ff7f7f77g12/7ffffffff7g56/7fff7",
  "77ff7fffffffffddfdfffffffff7fff777g15/7fdfffffffff57ffffffdg10/dffdffffffff7f7fff7dg11",
  "/dfdf7f7fffd75g243/dfdf5fffffdfffffff7fff7fffffffdfdg11/dfffffff7f5fff7fdfdf5f5fdfffff",
  "ffdg17/7g19/5fdfff"]

/-- Packed bitset 71 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask71 : Nat := sunMask% [
  "g54/7fffff7fffff7g27/7g43/7g65/7f7g21/7fff7f7f7g25/7g37/dg51/7ff7g124/5f775g19/777g18/",
  "7g14/57fffd5g28/dg12/7f7g129/dg19/77g32/5fffffdff7f5g195/777f7ff7g18/7f7f7ffffffdg12/7",
  "g34/dffffffff7f7g140/7g13/dg21/7fffffdfdg21/dfffffffdg11/dfff7g269/7ff7ffffffffdg17/7f",
  "ffff57g35/7g11/dg10/77f7fffff7g17/7fff7g28/5g11/5fdg15/7ff7g26/77g22/7f7g21/7fffff77ff",
  "fff7ffff7g23/7f7ffff7g16/7f7g74/dg29/dfffffffdfffdg14/777g16/777f7ff7g25/77ffff7ff7g44",
  "/7fff7f7ff7ffffff5g25/ddffdfffffff7fffff77ffff77ffff57ffffdg24/7g16/7fff7f77ffff7ff7g5",
  "0/5fffffdff7f5dffff5g12/7df7f7f7ff75g12/7fffff7777g44/7g11/57ffffdfdfff7fdg15/5f7fdg26",
  "/77g21/7f7fffffff7g13/7g11/55ffdfffffffdg17/ddffffffff7ffffffffddfff7fffff777g384/7fff",
  "f7f7g83/7ffff7g22/7ffff77g27/d7ffffffdg24/7fff7dg11/dfffff7ffff77g245/df5fffffdg11/7ff",
  "fffffffdg21/7fffffffdfff7fdg25/7g19/7fffff"]

/-- Packed bitset 72 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask72 : Nat := sunMask% [
  "g94/7g167/7g89/7g129/777g20/77g18/7g64/7g149/77g41/7f5g195/777f7ff7g18/7f7f7ffffff5g12",
  "/7g34/dg165/dg28/7dg41/dg276/7g69/7g11/dg19/77g16/7fff7g42/dg18/7g52/7fffff7g22/7g36/7",
  "ffff7g35/dg57/dg29/dfffffffdfffdg14/77g16/77fff7g37/7f7g58/5g26/dffdg14/7g11/7g29/7g20",
  "/7g10/7g59/7f5fffffdg13/df7f7f7ff75g86/dfffffdff7g13/d77d7fffff7fffffffddfdg20/ddfdg15",
  "/7f7g29/5g35/7ffffffffddg395/77ffff7f77g21/7g60/77g14/dfdfffffffff7fffff7g35/dg24/7fff",
  "fdg11/dfdfff7g251/df5fffffdg11/7fffffffffdg25/7fffdfffffdg51/"]

/-- Packed bitset 73 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask73 : Nat := sunMask% [
  "g53/77ff7fffff7777g27/77g17/7g24/7fff7ffffffffdg41/dg12/7g19/df7fff7fff7g25/7fffffffdg",
  "81/7ff7g148/7g41/7g24/7g16/7f7g183/5fffffffffddg10/dfffffff5777d7g172/77f7ff7ffdffdg14",
  "/7f77ffff7dffffffffdfff5fdffdg29/dfffff7ff7f7g33/dffdg22/7dg17/dg14/7fff7g14/7ff7f77g2",
  "1/7g35/7g53/7g269/7ff7ffffffffdg23/5ff7g15/dg17/7g10/ddfffdffffff77f7fffff7g17/7fff7g2",
  "8/5g11/5dfffffdffdfffffff7ff7g50/7f7g28/7fffff7g28/777g23/7g74/dfffffdfdg21/dg11/dg14/",
  "777g13/7f7f7ff7ff7g25/77f7g50/7fff7f77ffffffff5g25/ddffdg14/7ff7ffdffdfffff5fdg24/7g16",
  "/7fff7f77ffff7ff7g50/5ff7fffff775dffff5g12/75f7fff7ff75g12/7fffff7777g56/5fffffffdfff7",
  "dfffffdg10/5d7f5g27/7g31/7g65/7g13/7ffffff77g384/7ffffff77g78/7fff777ff7g22/7ffff7g28/",
  "d7ffffffdg22/7f7fff7dg11/dfdfff7ffff77g245/df5g17/7fffffffdfdg21/5g11/5fffffffffdg17/7",
  "g25/"]

/-- Packed bitset 74 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask74 : Nat := sunMask% [
  "g54/7ff7fffff7777g27/77g31/dg10/7g12/dg54/7g21/7fff7g29/7g89/7g151/7f7g39/7g41/7f7g193",
  "/ddg18/5f77d7g171/777f7ff7g20/7f77ffff7dffffffffdfff7g105/7g33/7fff7g42/7g35/7fffffffd",
  "g21/dfffffffdfffffffffdfdg273/7ff7ffffffffdg17/7fffff57f7g33/7g10/ddg19/7g17/7fff7g28/",
  "5g11/5ddg15/7ff7g50/7f7g27/77fffff7g28/777g23/7g74/dg29/dg11/dg14/777g15/777ff7ff7g25/",
  "77f7fffffff7g42/7fff7g127/7ff7g50/5ff7fffff775dfdff5g12/75f7f7f7ff75g78/5fffffffdfdf7d",
  "dff7g56/dg19/7g25/5fffdfffffffdg17/dfffffffff7fffffffdg202/dg195/7ffff7f77g78/7fff77g1",
  "3/ddfdg13/777g27/57ffffffdg22/7f7fff7dg11/dfff7f7g251/df5g13/7fff7fffffffffdg21/7fffff",
  "ffdf5f7fdg51/"]

/-- Packed bitset 75 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask75 : Nat := sunMask% [
  "g15/7f7g14/dfddg18/7ff5dffff55f7ff5f7g12/7fff55ffdddf7ff5ff7fdff7fffff7fff7fffdf5dffff",
  "fffff7f7g34/55ffdf5fffffffffdf55ffdg11/df5g17/55fffffffff7f7fdfdfffffffff77g16/dfddg18",
  "/7fffffffff5dfffffd7g16/dffffddfffffdfff75d7f7g12/ddg28/ddffdg14/7g16/7fff5fdg11/dfffd",
  "fffffff7fffff55ff7fffffff77g17/777g10/7g27/7ffffff7f7ff7g17/7f7fffffffff7fffffff7g14/d",
  "g29/dfffdg17/dg13/dg17/dg35/dffdffffffff77f7f7ffffff7ff7f7ffffddg14/77d55g11/dffddg13/",
  "d7f7d5dffdff77f7g21/5f55ffffffff7g11/7f77g26/7f7fffff55dfffffffdg13/55dfffddff5fdfff5f",
  "d5ffffffff7f77g14/7g11/7ff77fdffdg22/7dfffff7ffffff5fdg21/dfff7ffddf757fffffff7f7g15/7",
  "7ff7g13/dfffdg18/dff7g15/dg22/d5f7g13/7f777g14/7g41/7fffffff7g39/7f7fff7ffff7ff7fffdff",
  "ddg61/ddffddg18/ddddddddfddg19/dffdg26/dffffdg21/dfffffdfdg27/dfdg27/7ffffffff77g21/dg",
  "15/5ff5ff5fffffdfffffffffdg16/ddffff55f7ffdg11/77f7fff7f7g11/7fffffffff7f7g23/5df5fffd",
  "fffddff55f5g14/ddfddg13/5dd5df7g25/7g40/7f7fffff7fffff7g14/77g17/7ffff7fffff7777fffdfd",
  "g27/dg19/dfdfffffffffdfdfffdfdfdg11/dfffdfffdfdfdfffffdfdg17/7g21/7f77g25/77ffffff7fff",
  "7ff777g30/7777777fffff777f7ff5d57fffffff777777g12/ddfddg15/7f77fdfddffffd5fdffddg13/75",
  "f557fdddg14/7fffff777ffffdfdg81/dfffffdfdg80/ddfddfffdfdffffffffdg10/dffdddg42/77ff7g3",
  "4/77g13/77f77g31/7f7fff7fffff777f7fd5f75g25/dfffddg16/7ffdffdffffffff5f75dg12/55ffddff",
  "fffff5f7dfffffff7ffffff7g256/7g11/7ffff7g72/7g10/77ff7fff7g12/7g40/7ffdfff5g22/7fffffd",
  "dfdff7fffff75fdffffffff77g124/7ddfffffffff777fffffffff7f7ffdffdg16/75ff75ffffff77ff55f",
  "ffffdg10/dffdffdddffffff7g14/7777g32/dffffdg17/55fffffffff7fdfff77g12/dffffddfffdd5fff",
  "df5fff57ffffff7fffff"]

/-- Packed bitset 76 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask76 : Nat := sunMask% [
  "g15/7f7g16/ddg18/7ff7dffff75f7ffff7g22/df7ff7ff7ffff7g15/7g10/7f7g34/75ffdf7fffffffffd",
  "ff7ffdg11/df7g17/77g13/dfdfffffffff77g16/dg39/7g21/dg10/77fff7g46/dg14/7g20/5g32/7ff7g",
  "26/7f7g10/7g34/7f7g32/7g154/77f7f7ffffff7ff7f7ffffddg15/7dd5g33/dfffffff77f7g165/7ffff",
  "fdffdg22/7dg12/5fdg21/dfff7fffffff7g25/77ff7g13/dfffdg37/dg22/ddg34/7g41/7fffffff7g39/",
  "7f7fff7g11/dfffdg61/ddfffdg18/dddfddg24/dg64/dg29/dg59/dg37/dg16/ddffffddg25/7g21/7f7g",
  "77/7g28/7g40/7f7fffff7g20/77g17/7ffff7g42/dg21/dg17/dfdg21/dfdg25/7g21/7ff7g25/77fffff",
  "f7g39/777777g133/dg83/dfffffdg82/ddffdfffffdffffffffdg10/dfffdg151/dff77g25/dffffdg16/",
  "7g17/7g13/dg14/7ffffffff7g263/7g11/7ffff7g72/7g18/7g12/7g40/7ffffff5g22/7fffffddfdff7f",
  "ffff77g136/7g11/7f7g11/7ffdg23/75fffffff7ff5dg22/ddfffffff7g55/dg17/5g12/dffff7g12/dg1",
  "0/ddfffff7fff77g12/"]

/-- Packed bitset 77 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask77 : Nat := sunMask% [
  "g15/7f7g36/7ff7fffff77f7ffff7g30/7ffff7fffff7g20/7f7g35/dffdg14/7ffdg11/dg20/7g15/dg10",
  "/7g16/dfdg29/dg29/dg10/77f7g14/ddg28/dg39/5g17/dg14/7ff7g26/7f7g235/77fff7ffffff7ffff7",
  "g22/d75g29/dfffddg175/7ff7ffdffdg22/7dg12/5fdg32/77g25/77ff7g13/dg25/7g55/7g60/7g47/7f",
  "7fff7g226/dg78/dg66/7g13/7fffffffff7g28/5fffdfffdfff5dg34/7ff7g69/7g28/77g17/7g47/dg33",
  "/dfffffdfdg21/dg27/7g21/7ff7g25/77g10/7fff77g31/777f77g12/5d77fffffff777777g12/ddffdg1",
  "7/77fdffdfffff5fdg17/75f757ffdg15/7g12/dg83/dg88/dfffdfffdfdffffffffdg10/dfffdg43/77ff",
  "7g34/77g13/7fff7g31/7f7g18/77g47/7g17/7g13/dffffdg18/7g263/7g11/7ffff7g72/7g10/7g20/7g",
  "40/7ffffffdg22/7ffffffdg10/77g136/7dg10/777fffffffff7ffffdg23/75fffffff7ff5dg16/dfffff",
  "ffdg57/dg22/75fffffffff7fdffff7g12/dffffdfffffdffffff7fff77g12/"]

/-- Packed bitset 78 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask78 : Nat := sunMask% [
  "g15/7g18/dg19/7ff5dfffffff7ffdg19/dfffddg26/dfddfffffffff7f7g38/df5fffffffffdfd7ffdg11",
  "/df5g17/77g13/dfdfffffffff77g16/dg38/d7g16/dffffddfffffffff77fff7g12/ddg29/dg38/5fdg29",
  "/77ff7g26/7f7g10/7g27/7g31/7g17/7g14/dg29/dfffdg31/dg17/dg69/dg19/5g11/dffdg19/dfffdg3",
  "9/7g11/7f7g27/7f7g29/7g45/7g11/7fff7fdg25/7dg12/5fdg21/dfffffffff7f7g26/7ff7g36/dg58/7",
  "g60/7g47/7f7fff7ffff7ffffffdffddg61/ddfffdg19/dddddg24/dffdg53/dg35/dfdg81/dg87/7f7g30",
  "/dg10/dg15/dfdg17/7g28/7g40/7g29/7g17/7g85/dfdfdg11/dfffdfffdfdg49/7f77g25/77g46/77f77",
  "7g133/dg89/dg82/ddfddg14/dg10/dffdg260/7g263/7g11/7ffff7g72/7g10/7g20/7g40/7ffdg26/7ff",
  "fffddfdffffffff77g148/7f7fffffffff7f7ffdffdg20/75g10/5dfffffdg13/dfffdg94/dfff77g12/dg",
  "10/dffffff7fff77g12/"]

/-- Packed bitset 79 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask79 : Nat := sunMask% [
  "g24/bfffbfbg20/7ff7ff7fffff77f3fffffbg29/bfffbg13/3fffbg13/7fbf3ffffffffdbg15/9dff9g17",
  "/5fbdffdfffffffff7g17/bfbf7fffffbf3fffffdg15/bf3f7fffffff9f9g15/9fff7fffffffffdffffffb",
  "g22/9g11/dbffbf3ffff77fffffdg28/dg33/dfffff5g13/dfffdg13/dfffdg36/7g29/77fffffff7ff7g4",
  "1/7f7g193/ddffffffbfffdfffffff1737d5g34/7g15/7ff7f7ff7g26/7ffdg14/dffdg15/dfddfffffffd",
  "ffffff3g31/77f7ff7ffdffdg22/7dffffffffdfff5fdffdg26/dg11/7f7g20/bfffbffffffffdffdg22/3",
  "9fffffdg11/dg17/bg13/bf7ff7f77g21/3f7g11/bg21/7g29/bfbfffffbfffffffffbfbbff7fffffbfbg1",
  "27/9g23/bfdfdfdg13/dfbfffffff9fffdfdfdg28/dg26/73bg13/7f77f7ffffffdfdg15/5ff7bf7ff3g36",
  "/bfffffffddfffdfffffffffbff7g20/7fff7g28/5fffdfffdfff5dfffffdffdfffffff5ff7dg13/ddg11/",
  "7g22/7g29/77fffff7f3bffff7g20/77g20/bfffffffbffbg41/bffffffff9dbg14/d9ffbfdfdg18/bffdf",
  "fffff9fbffdffffffffbbffff733g13/7f7f3fb7ff3g10/bffffffffbfffff77f3bffffff77ffb3g31/bfb",
  "bbf7fffff373fffff735g13/bfbfffffffff9dbfdg13/57ff57fffbdfffff5f9ffbdg13/757757g18/3fff",
  "f7377fff7ff77g49/5ff7fffff7775ffff5g12/75f7fffffffdffffffdffffd7ffff777f7g26/bfffffbfb",
  "g21/dffbdfffdfdffdffddfdg10/ddffddg26/bbg26/bfff3fbg17/5ff73f5ff7bfffffff1dff3ffdg10/d",
  "g17/9dg10/b77bg144/bg85/bfffffbg129/bg13/bfb7ffbfff77bg21/7g19/bg11/bg17/bfbffffffff73",
  "ff7fffffbg16/3g33/d7ffffffdg22/7f3ffff9g11/9g10/73g125/d3g16/bffff7ffffdd9g15/75fffff7",
  "fffffff7ff5ffbfffdg10/dfbfffffdg17/bffff777ffbfdf1g13/bfff37ffffbf9f9g19/b75fffffffdf5",
  "f5fff57bfffdfffffffdfffffffdfdg21/bfff"]

/-- Packed bitset 80 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask80 : Nat := sunMask% [
  "g54/7ff7fffff77f7g75/7g26/dffdg20/dffdfffffffff7g29/7fffffdg17/7f7fffffffdfdg15/dg13/d",
  "g29/dg11/dfffff7g153/7g41/7g41/7f7g205/dfffffff5777d5g172/77f7ff7ffdffdg22/7dg12/5ffff",
  "dg38/7f7g33/dffdg22/7dfffffdg11/dg33/7ff7f77g21/7f7g33/7g215/dg35/dg28/dg42/7ffff7ffff",
  "ffdg17/dff7ff7ff7g44/ddg37/7fff7g28/5fffffffdfff5dg16/7ff7g14/ddg34/7g30/7fffff7g28/77",
  "g82/dg16/ddffffdg23/dffffffdg19/777g13/7f7f7ff7ff7g25/77g10/7g41/7fffff777fffff775g25/",
  "ddffdg14/7ff77ffffdfffff5fdg18/57757g18/7ffffff77g57/dg11/dffffdg13/dfffffffffdffffffd",
  "g71/dfffdfffdfdffffffffdg10/ddffdg59/7g22/77g13/7g48/77g384/7fffffff7g83/77ff7g57/7fff",
  "fffdg22/7ffffffdg11/dg10/77g125/dg22/7ffffdfdg16/5fffff7fffffff7ff5ffffffdg10/dfffffff",
  "dg22/777ffffff5g17/77ffffffdg22/75fffffffff7fdffff7ffffdg43/"]

/-- Packed bitset 81 in the quad geo6r06pos z certificate. -/
noncomputable def certificateQuadGeo6R06PosZMask81 : Nat := sunMask% [
  "g54/7ff7g80/7fff7ffffffffdg41/dg12/7g21/7g33/7fffffffdg233/7g83/7f7g193/ddg10/dfffffff",
  "5777f5g172/77f7ff7g28/7dffffffffdffffffffdg74/dffdg22/7dg17/dg61/7f7g33/7g323/7ff7ffff",
  "ffffdg17/7fffff7ff7g44/ddfffdg12/7g20/7fff7g28/5g11/ddfffffdffdfffffff7ff7g14/ddg34/7g",
  "29/77fffff7g28/77g99/dg29/dg11/dg15/77g13/7fff7ff7ff7g25/77f7fffffff7g42/7g131/7ff7g59",
  "/777dffffdg12/75f7fffffffdg78/dfffffffdfdffdfffdfdg74/7g25/5g11/ddg16/dg17/ddg428/7g60",
  "/7g60/d7ffffffdg22/7f7ffffdg11/dg257/df5g17/7fffffffdfdg21/5fffffffdf5fdfffffffffdg43/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R06PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R06PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R06PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R06PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R06PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R06PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R06PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R06PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R06PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R06PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R06PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R06PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R06PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R06PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R06PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R06PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R06PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R06PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R06PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R06PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R06PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R06PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R06PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R06PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R06PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R06PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R06PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R06PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R06PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R06PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R06PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R06PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R06PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R06PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R06PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R06PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R06PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R06PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R06PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R06PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R06PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R06PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R06PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R06PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R06PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R06PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R06PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R06PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R06PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R06PosZMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R06PosZMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R06PosZMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R06PosZMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R06PosZMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R06PosZMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R06PosZMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R06PosZMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R06PosZMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R06PosZMask58
private noncomputable def m57 : Nat := (sunMask% ["g3600/"])
private noncomputable def m58 : Nat := (sunMask% ["g3600/"])
private noncomputable def m59 : Nat := certificateQuadGeo6R06PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo6R06PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo6R06PosZMask61
private noncomputable def m62 : Nat := (sunMask% ["g3600/"])
private noncomputable def m63 : Nat := certificateQuadGeo6R06PosZMask62
private noncomputable def m64 : Nat := certificateQuadGeo6R06PosZMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo6R06PosZMask64
private noncomputable def m65 : Nat := certificateQuadGeo6R06PosZMask65
private noncomputable def m66 : Nat := certificateQuadGeo6R06PosZMask66
private noncomputable def m67 : Nat := certificateQuadGeo6R06PosZMask67
private noncomputable def m68 : Nat := certificateQuadGeo6R06PosZMask68
private noncomputable def m69 : Nat := certificateQuadGeo6R06PosZMask69
private noncomputable def m70 : Nat := certificateQuadGeo6R06PosZMask70
private noncomputable def m71 : Nat := certificateQuadGeo6R06PosZMask71
private noncomputable def m72 : Nat := certificateQuadGeo6R06PosZMask72
private noncomputable def m73 : Nat := certificateQuadGeo6R06PosZMask73
private noncomputable def m74 : Nat := certificateQuadGeo6R06PosZMask74
private noncomputable def m75 : Nat := certificateQuadGeo6R06PosZMask75
private noncomputable def m76 : Nat := certificateQuadGeo6R06PosZMask76
private noncomputable def m77 : Nat := certificateQuadGeo6R06PosZMask77
private noncomputable def m78 : Nat := certificateQuadGeo6R06PosZMask78
private noncomputable def m79 : Nat := (sunMask% ["g3600/"])
private noncomputable def m80 : Nat := certificateQuadGeo6R06PosZMask79
private noncomputable def m81 : Nat := certificateQuadGeo6R06PosZMask80
private noncomputable def m82 : Nat := certificateQuadGeo6R06PosZMask81
private noncomputable def m83 : Nat := (sunMask% ["g3600/"])
private noncomputable def m84 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [9084, 54792, 22306, 52526, 9122, 63113, 214793, 30949, 54838, 30979, 235479, 119876, 40855,
    127085, 75686, 54968, 34760, 22783, 63204, 85345, 170270, 80287, 54894, 129386, 246913, 51087,
    261604, 9463, 27672, 63303, 85827, 27567, 53942, 9446, 119969, 246944, 23213, 75733, 399,
    9956, 23338, 241987, 90959, 474, 120022, 63751, 76018, 296673, 267322, 63458, 232542, 246970,
    252566, 134136, 23029, 100706, 104188, 55196, 301654, 279719, 55615, 101081, 76597, 1556,
    76258, 27866, 173199, 127539, 222217, 23844, 1202, 113796, 109727, 131121, 183525, 54036,
    104475, 1630, 127709, 11004, 221467, 314635, 119533, 105087, 120635, 241172, 209823, 183191,
    226105, 10599, 766, 127601, 223560, 173160, 10530, 249223, 144858, 83439, 120285, 263193,
    302517, 211732, 55395, 102214, 76682, 80434, 50913, 112026, 104429, 10890, 164193, 10658,
    146787, 10693, 55431, 55463, 27987, 134906, 262656, 195257, 221780, 188680, 23713, 315100,
    131143, 28130, 55942, 28390, 64100, 145531, 25091, 181469, 89586, 76870, 1714, 1749, 159157,
    176754, 211044, 129993, 165492, 181527, 203849, 219713, 99726, 164834, 11470, 1769, 147024,
    312999, 188870, 302187, 200210, 261837, 56714, 23775, 12238, 252991, 196216, 247109, 308624,
    234982, 87397, 235769, 127810, 24542, 112177, 166257, 104739, 263345, 92874, 35865, 156017,
    137618, 11168, 321442, 89475, 11492, 236829, 65144, 232662, 215401, 65184, 100985, 156071,
    77269, 102839, 33910, 14201, 256285, 267363, 154283, 42119, 2548, 2042, 82430, 170456, 297321,
    92796, 170709, 154132, 223413, 153599, 37934, 275286, 181504, 316997, 173488, 121118, 176427,
    223641, 14387, 231771, 223648, 155115, 201342, 81447, 36042, 3721, 110144, 183333, 278714,
    132466, 66948, 267510, 262704, 293917, 166941, 81467, 177403, 221506, 115587, 67442, 33818,
    276438, 195540, 176744, 163676, 159379, 265760, 161082, 36137, 160569, 147282, 164950, 28983,
    11197, 243325, 261890, 13035, 247404, 40367, 153766, 31560, 147320, 236775, 200332, 105127,
    94154, 163570, 138081, 12637, 267388, 235085, 185709, 40514, 66842, 243559, 238096, 185726,
    15432, 251793, 68538, 338071, 177329, 32388, 138611, 90268, 58479, 24615, 260902, 215864,
    67987, 252940, 128487, 243819, 114654, 106321, 253075, 68097, 78410, 210227, 66156, 39577,
    220241, 154381, 148173, 119270, 165781, 263412, 53236, 67168, 226661, 173929, 66311, 39094,
    341884, 181615, 13911, 146052, 165870, 25827, 93375, 112939, 148221, 30538, 253385, 198083,
    262721, 59076, 67540, 77927, 241675, 121421, 284561, 120858, 219798, 137529, 33722, 53371,
    54096, 56490, 51832, 11921, 88464, 203742, 25411, 231755, 92982, 115074, 147370, 215760,
    143340, 290884, 185985, 203149, 128291, 36294, 115175, 308851, 94166, 105321, 235797, 34583,
    58374, 232885, 105441, 32039, 106191, 152155, 209327, 166353, 24739, 209212, 38081, 303647,
    101357, 123126, 85709, 36468, 87655, 270327, 42931, 106697, 211091, 114898, 32568, 68854,
    166643, 165935, 181884, 284654, 289303, 261755, 51442, 130456, 25306, 200346, 164046, 215747,
    89007, 40499, 163458, 32305, 189094, 232922, 314760, 290964, 152242, 68209, 170491, 190315,
    14948, 89857, 106608, 78674, 216109, 39104, 362480, 295017, 156692, 303917, 251189, 110353,
    357701, 106972, 306262, 144576, 353413, 241759, 207709, 207717, 190379, 163155, 159907,
    115943, 207770, 214454, 350040, 116001, 107158, 244151, 15921, 237772, 139546, 44044, 287441,
    357952, 259055, 263647, 285557, 212093, 84465, 349896, 357724, 69747, 253675, 192704, 311809,
    333254]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [346237, 44153, 307700, 362505, 315289, 70018, 321519, 171849, 319355, 211181, 302252, 116457,
    5377, 257447, 355515, 240542, 178218, 148930, 208031, 87845, 249736, 309230, 16560, 87874,
    167378, 30581, 16684, 350110, 273247, 118997, 16753, 287623, 44436, 227740, 70408, 216835,
    332011, 238684, 167586, 167630, 313096, 16872, 360979, 116879, 227819, 50480, 101973, 300874,
    278171, 149307, 167699, 298052, 163766, 247765, 208219, 175975, 157207, 315425, 280249,
    162056, 200465, 315443, 100181, 163826, 202850, 99267, 254067, 313303, 352215, 167836, 149553,
    309450, 291522, 291536, 178696, 336942, 217067, 352137, 289356, 336552, 251297, 254216,
    149639, 32926, 271518, 237146, 308710, 348025, 103191, 228088, 263039, 267113, 329469, 71417,
    307863, 357396, 102020, 187073, 337891, 45224, 193446, 324351, 309980, 30604, 6657, 342489,
    259454, 307910, 193568, 270678, 300551, 342506, 178970, 322367, 279276, 53677, 351064, 174446,
    144773, 160217, 357416, 358803, 45623, 334881, 261095, 355540, 209904, 360132, 204661, 287998,
    17963, 214530, 278784, 337151, 150076, 290524, 347799, 345186, 354903, 356487, 150141, 254467,
    305485, 355448, 287134, 72288, 275509, 140748, 99352, 72410, 45960, 355112, 140761, 353806,
    187233, 131265, 310062, 283559, 100208, 214201, 7668, 84923, 128920, 268676, 18372, 124543,
    338863, 314693, 242186, 245533, 325408, 281985, 254770, 315741, 325012, 284495, 308159,
    304561, 81902, 46406, 280739, 282617, 154917, 234166, 217989, 310231, 298678, 362525, 162253,
    61391, 96666, 168665, 235901, 264427, 61459, 298782, 201981, 203036, 308246, 351185, 351203,
    351220, 221064, 125401, 73142, 8626, 283930, 280906, 130761, 317021, 349196, 284022, 174918,
    234267, 79862, 174982, 37801, 336763, 125991, 361048, 61767, 90867, 310675, 73673, 169282,
    141797, 237004, 97397, 301414, 246053, 169381, 237536, 47398, 61914, 277611, 187907, 329073,
    299076, 110745, 343520, 62203, 237028, 129821, 326913, 36912, 20379, 308354, 250651, 307043,
    338443, 311070, 234448, 20734, 205431, 117299, 297509, 182829, 20913, 20994, 21037, 201185,
    197519, 229572, 274377, 274725, 318096, 169452, 272144, 21074, 108560, 142283, 261360, 296277,
    176146, 340015, 327882, 203112, 357451, 246502, 175157, 262998, 113993, 316688, 328135,
    255550, 264888, 143943, 275012, 356736, 275637, 323337, 324661, 199710, 180797, 362542,
    199772, 292894, 313195, 199801, 275037, 341426, 213552, 240014, 21632, 111007, 229785, 205565,
    21774, 183761, 355269, 316975, 327372, 194995, 208947, 286709, 21839, 221270, 29687, 335430,
    196173, 326265, 181221, 209008, 314458, 301645, 221390, 118843, 325704, 175349, 52507, 102504]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [38268, 39, 34147, 90908, 27469, 29822, 9097, 22390, 102356, 75487, 29846, 75442, 75469, 54809,
    27597, 219435, 30937, 22406, 82078, 104160, 82102, 214862, 9145, 127277, 82222, 52712, 169957,
    33620, 119921, 164276, 131701, 50777, 54908, 27608, 85367, 54949, 109522, 219483, 232496, 329,
    35347, 55008, 119850, 256229, 242831, 236762, 75757, 316, 134870, 10496, 117776, 664, 9856,
    170144, 184651, 173091, 164351, 136631, 249269, 98408, 85873, 222167, 234816, 89526, 10757,
    38147, 223549, 83324, 23044, 127994, 52986, 145508, 146935, 10556, 1668, 49894, 35839, 23392,
    10831, 30237, 80255, 54541, 1398, 31298, 219624, 76612, 10477, 30199, 104564, 31382, 153306,
    165505, 273001, 1635, 1657, 80772, 22832, 76340, 131775, 89559, 143110, 76373, 219636, 28441,
    306099, 173389, 191618, 224850, 36161, 77334, 24006, 88899, 65896, 2595, 262157, 200905,
    232425, 65961, 263323, 29061, 30269, 252753, 138848, 295159, 257878, 161683, 143387, 128366,
    243599, 67755, 122306, 185770, 148015, 287279, 66163, 35416, 12911, 297520, 114996, 67579,
    321720, 40448, 134932, 63816, 10286, 299531, 103833, 1989, 28939, 304940, 80677, 235694,
    152922, 36206, 83698, 11852, 206382, 24063, 48561, 144524, 250313, 90171, 237789, 122189,
    279821, 122209, 181764, 29136, 43529, 3857, 39532, 253214, 87282, 105520, 66191, 38066, 84293,
    67118, 135319, 283127, 24139, 94231, 12924, 216136, 58632, 202645, 81630, 105901, 4340,
    134353, 362545, 244666, 240608, 135400, 17508, 287848, 335707, 155429, 6956, 228443, 131482,
    7740, 355752, 168543, 362574, 356784, 324700, 18865, 206270, 361578, 295897, 314237, 125463,
    245741, 323190, 351288, 234317, 255190, 151078, 169366, 20228, 246087, 103284, 269483, 345315,
    73838, 188033, 180375, 328571, 205449, 328003, 308491, 348515, 275688, 339730]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [230814, 27433, 22280, 91353, 37277, 33579, 34185, 256886, 109560, 222131, 22667, 34850, 99571,
    114167, 240234, 64351, 232007, 31147, 28382, 55746, 129492, 145859, 120786, 316197, 136889,
    111875, 48301, 98532, 145701, 155068, 23455, 117854, 102859, 197947, 48403, 11687, 92778,
    177218, 101225, 39420, 198237, 93753, 43457, 301694, 112971, 66433, 150532, 7973, 317899,
    355390, 342633]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27433, 22280, 91353, 37277, 119814, 119998, 22346, 33579, 34185, 109560, 48240, 33611, 22754,
    222131, 146640, 27779, 22667, 114165, 83466, 64351, 119906, 31147, 99571, 260704, 36126,
    28382, 170295, 316197, 136889, 111875, 40955, 48279, 213702, 23455, 117854, 197947, 48403,
    177218, 185549, 42209, 105061, 67947, 177032, 300248, 112965, 24979, 24246, 289327, 289519,
    60073, 7973, 47318]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [230814, 91353, 219404, 34165, 54830, 34185, 252540, 256886, 75524, 48240, 33611, 222131,
    257333, 40955, 64351, 232007, 232557, 166122, 249198, 716, 31147, 214092, 117854, 93601,
    120786, 48528, 324679, 38294, 48301, 63873, 55746, 51178, 23701, 82234, 153984, 197947, 48403,
    92179, 238290, 145937, 93753, 43457, 112899, 150532, 311457, 7973, 179578, 72955]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [230814, 27433, 91353, 219404, 37277, 119814, 251509, 34187, 33579, 256886, 48240, 33611,
    338653, 146640, 129492, 39420, 119906, 111875, 48279, 55746, 51178, 213702, 83466, 48528,
    38294, 98532, 117854, 170605, 316197, 11687, 177218, 196626, 105349, 43457, 300248, 112971,
    15533, 150532, 96449, 7973, 179578, 72955, 117219]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 22280, 27469, 34147, 27433, 22331, 29822, 22390, 37277, 75442, 34187, 27597, 75459, 30937,
    82102, 9145, 100769, 119998, 251509, 33579, 91353, 48240, 96, 50754, 232000, 52710, 127130,
    144825, 119850, 83100, 119814, 109549, 82222, 119906, 98408, 27608, 54949, 214907, 48279,
    113811, 54908, 119921, 29899, 232496, 82078, 146640, 75768, 109522, 131701, 89233, 22667,
    257028, 137203, 111875, 297197, 215008, 86783, 48264, 52767, 9856, 164581, 131080, 89526,
    154150, 1465, 30199, 83466, 134102, 27779, 85873, 33611, 127201, 134870, 23044, 34520, 213702,
    120563, 184651, 249269, 80255, 36126, 76373, 28463, 23517, 82311, 159335, 37609, 10477, 746,
    164546, 89289, 306099, 43805, 1355, 260704, 22832, 40448, 76340, 131775, 52986, 35839, 63816,
    219636, 35361, 10757, 206348, 2409, 65896, 316197, 24063, 248964, 273001, 66191, 38066, 35416,
    127927, 14052, 104035, 67579, 64835, 137662, 101138, 81112, 243137, 137409, 30237, 165305,
    56324, 103833, 198158, 262153, 50448, 200905, 220138, 122189, 186000, 39420, 257876, 15384,
    243599, 313052, 287279, 39567, 173565, 131455, 66163, 249394, 105553, 118352, 153946, 135315,
    15533, 94231, 94069, 12911, 24979, 243755, 118470, 32138, 130279, 76612, 134932, 3243, 137928,
    35886, 282540, 215256, 225059, 224079, 155830, 211306, 104620, 309677, 3324, 258597, 146935,
    173391, 86067, 236745, 28939, 11687, 177205, 177218, 65961, 235045, 36206, 83698, 226212,
    48559, 206382, 270297, 48561, 112415, 276341, 234925, 76740, 202602, 58081, 138848, 66729,
    250829, 242128, 138181, 14646, 181764, 271323, 257620, 67947, 201388, 87282, 105520, 145029,
    223715, 4122, 177032, 67065, 300248, 112971, 85727, 216136, 24246, 340445, 192498, 311120,
    344235, 36512, 267014, 244338, 174097, 287509, 167234, 174158, 5470, 233326, 32761, 161402,
    5792, 281530, 208243, 134353, 333615, 71323, 309961, 319460, 6948, 178929, 210459, 149893,
    84790, 60073, 297024, 323374, 79573, 362574, 96449, 340888, 174765, 19510, 315908, 303219,
    321197, 351288, 234317, 8889, 246087, 103284, 74171, 194618, 328571, 205449, 133296, 281460,
    117650, 137120, 360069, 75311]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [38268, 90908, 22346, 104160, 132, 214862, 9097, 54809, 231706, 219483, 22754, 22406, 54561,
    9746, 91362, 10496, 29846, 48311, 170144, 223549, 31147, 664, 55178, 127994, 170364, 35347,
    136631, 54541, 10556, 49894, 219624, 279290, 783, 36161, 30269, 80258, 49596, 55008, 28382,
    64691, 170295, 173091, 23455, 101548, 48403, 38973, 232425, 56391, 134947, 263323, 11852,
    105061, 11919, 250313, 13192, 143387, 3845, 3900, 13734, 77851, 114996, 135400, 276884,
    155429, 163039, 356784, 18865, 206270, 36847, 73219, 359571, 151078, 345315, 361546]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [221775, 75418, 22346, 88374, 31035, 9097, 132, 75603, 127116, 22754, 9746, 91362, 98460,
    257013, 91509, 120104, 55178, 54561, 250446, 49509, 206917, 31147, 88875, 54541, 10454, 31365,
    30269, 63325, 49596, 28401, 170295, 1159, 83339, 170364, 23129, 1282, 34904, 101444, 271154,
    243292, 102870, 56363, 38973, 263323, 105061, 31978, 147964, 3900, 160755, 6107, 271587,
    276884, 155429, 298856, 318843, 73219, 361546]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [38268, 230814, 90908, 104160, 219404, 214862, 75487, 22382, 85367, 219481, 49509, 164351,
    54541, 10496, 35347, 48311, 55999, 127994, 223549, 664, 236762, 134816, 170144, 219624, 80258,
    49894, 173091, 56391, 29846, 164276, 206917, 136631, 1398, 41245, 28441, 131391, 224850,
    101548, 56363, 48528, 38973, 152922, 263323, 30269, 250313, 43529, 58912, 52040, 297520,
    114996, 244666, 150528, 18865, 206270, 36847, 125463, 206890, 359571, 331776, 151078, 169366]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [221775, 38268, 22346, 132, 127116, 22382, 219481, 9746, 91362, 49509, 120104, 29846, 98460,
    86044, 257013, 63325, 329, 89414, 155137, 170144, 127994, 102872, 49596, 206917, 170295,
    219624, 41245, 41184, 1159, 83339, 170364, 1282, 10728, 183851, 243292, 137351, 56363, 38973,
    252323, 132282, 11919, 105345, 147964, 222581, 3845, 3900, 176630, 244666, 271587, 276884,
    36847, 274326, 321257, 202022]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38268, 39, 90908, 219404, 230814, 22390, 34165, 102356, 75442, 29846, 30937, 9145, 9349, 75524,
    33620, 249198, 50777, 214862, 169975, 54874, 127277, 85367, 164276, 48279, 219481, 109522,
    131701, 9408, 127130, 85873, 329, 54949, 38294, 144825, 35347, 9879, 113811, 55210, 316, 9976,
    183161, 48301, 154150, 117776, 33611, 55114, 1668, 279732, 119850, 83324, 222167, 80290,
    37872, 153984, 86783, 134816, 89526, 23392, 54908, 256886, 664, 256229, 257333, 136631, 38588,
    136904, 100870, 131648, 38705, 76134, 23926, 55357, 145701, 38147, 263214, 223549, 170144,
    206917, 25085, 127562, 136686, 100856, 23044, 1424, 89559, 243015, 214092, 164351, 63873,
    127994, 1079, 64196, 23701, 219636, 338658, 265261, 154008, 10420, 155467, 31298, 10196,
    219624, 231689, 134932, 288947, 252970, 166710, 120786, 77334, 39420, 295159, 66163, 324679,
    215960, 1657, 56134, 127405, 80772, 55746, 41245, 34294, 127460, 55895, 28441, 249269, 29950,
    299531, 266412, 191618, 153306, 170664, 171182, 166122, 120805, 229996, 65896, 28939, 198158,
    2595, 48528, 11702, 197830, 53119, 232425, 89108, 24063, 15200, 144524, 90171, 161683, 147964,
    243377, 67755, 43529, 48778, 42662, 68779, 128559, 222606, 135319, 283127, 122536, 115547,
    15010, 15532, 3139, 12911, 332863, 50032, 297520, 90418, 251179, 105901, 111963, 55793, 82355,
    30199, 10091, 222182, 170605, 65423, 2050, 128126, 322983, 196626, 152922, 166185, 221575,
    102434, 134947, 87242, 33923, 112368, 171311, 284197, 307524, 58727, 250313, 153779, 279821,
    196828, 35818, 210089, 105349, 43457, 138181, 122306, 102764, 226609, 128393, 43517, 257620,
    67932, 58912, 115310, 42528, 243627, 66934, 87282, 195498, 278033, 66191, 156333, 39586,
    105553, 130099, 133779, 257653, 114755, 4745, 177469, 220360, 39741, 216118, 128628, 100003,
    58632, 114996, 48962, 59255, 134353, 362545, 244666, 315518, 135400, 232399, 189411, 17508,
    211204, 287806, 209599, 140267, 346916, 287848, 123784, 337133, 140495, 193758, 131482, 7542,
    72467, 230284, 329270, 187287, 303722, 143719, 168543, 356784, 150532, 311457, 311260, 18865,
    206270, 7973, 179578, 72955, 295897, 310205, 356102, 228916, 52326, 351160, 33072, 287082,
    19283, 203012, 316614, 206890, 205212, 73599, 229275, 245972, 351288, 297458, 246021, 206903,
    293793, 103284, 319113, 239709, 180375, 351483, 297147, 310390, 342074, 133939, 142402,
    355244, 255651, 151754, 109026, 151820, 188531, 275688]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [29822, 75487, 34185, 104160, 54830, 22406, 54809, 63160, 9097, 251509, 82222, 252540, 222118,
    9856, 163292, 184651, 10496, 146935, 119921, 48240, 232495, 82102, 164693, 51178, 143110,
    232557, 82078, 232007, 50808, 214894, 54541, 137265, 10757, 165356, 80255, 716, 55008, 134842,
    1635, 89318, 171016, 52986, 35835, 252621, 25141, 39155, 209180, 262157, 263323, 93753, 4340,
    232496, 98455, 53992, 49894, 10477, 82234, 219560, 88899, 92179, 200905, 185523, 235694,
    238290, 112640, 243778, 273001, 3645, 143387, 148015, 93182, 29136, 35416, 24139, 12924,
    127945, 216136, 202645, 71666, 228843, 248322, 224671, 245741, 337992, 256833, 205875, 246798]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [34147, 29822, 75487, 75518, 91353, 104160, 37277, 251509, 82222, 169957, 22382, 119814, 33579,
    75757, 9856, 232496, 35510, 10496, 82078, 82102, 184651, 119921, 50754, 54541, 164693, 51178,
    10757, 165356, 48240, 80255, 1635, 85899, 306099, 36161, 262153, 263323, 148015, 153946,
    242831, 55008, 321720, 49894, 23593, 76340, 52986, 98532, 143110, 213702, 209180, 88899,
    238290, 243778, 242367, 273001, 143387, 35416, 300248, 112971, 94231, 166668, 12924, 216136,
    4340, 189442, 71666, 306641, 228843, 349660, 96449, 361578, 234317, 256833, 218856, 274716,
    246798, 219391]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [75487, 246900, 63160, 104160, 54809, 54830, 80238, 35510, 214808, 214894, 82053, 31266, 222118,
    100682, 252540, 163292, 113756, 30969, 146935, 82078, 119921, 232495, 54541, 28781, 146783,
    224051, 98455, 120077, 89318, 137265, 10753, 55008, 164693, 171016, 64178, 232557, 39187,
    12223, 165356, 243773, 262157, 48558, 15338, 105420, 53496, 68378, 4340, 1635, 53992, 321720,
    49894, 76325, 10839, 76424, 30055, 82234, 88674, 76649, 120905, 185256, 209180, 92179, 152056,
    258617, 127838, 42384, 13269, 112640, 243778, 237196, 3645, 4473, 128312, 198265, 93182,
    93206, 216205, 24691, 177027, 15512, 127945, 136781, 135386, 178749, 17317, 71279, 268276,
    222974, 336390, 218506, 337992, 218856, 74260, 318094, 357152, 21993]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [34147, 75518, 91353, 63160, 22382, 35510, 251509, 119814, 82222, 29957, 113756, 252540, 48240,
    100682, 22597, 9856, 214894, 184651, 28781, 10757, 232495, 63390, 137265, 53966, 80255,
    260704, 89318, 24277, 262153, 263323, 48558, 207441, 211369, 14052, 49964, 53992, 49894,
    23595, 76325, 85899, 143110, 89571, 30055, 170391, 82234, 185256, 243773, 92179, 241576,
    78175, 294986, 243778, 15338, 237196, 273001, 3645, 128312, 148015, 153940, 147678, 35416,
    300248, 68378, 90396, 94231, 77800, 127945, 85727, 135386, 178749, 349580, 163032, 326376,
    349660, 218506, 337992, 256833, 331250, 48020]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [38268, 34147, 219404, 230814, 22390, 29846, 22382, 22473, 75518, 75524, 91353, 146640, 49509,
    82222, 119814, 29899, 48240, 251509, 54874, 169957, 222151, 22597, 155137, 50219, 214830,
    35510, 48279, 219481, 98408, 89233, 75911, 9408, 232496, 63390, 27608, 258500, 120035, 329,
    100682, 55114, 144825, 9856, 134816, 30020, 136622, 33611, 131645, 37872, 164581, 342881,
    1424, 51178, 109549, 164351, 206917, 37857, 64196, 34520, 64387, 119850, 136631, 63683,
    155467, 127994, 89571, 275754, 120342, 28089, 10757, 249269, 99935, 235953, 89904, 38705,
    38588, 91020, 85899, 76373, 213702, 29950, 306099, 63325, 33736, 127405, 41245, 100870,
    222266, 184651, 303607, 251149, 80255, 23044, 219624, 83339, 2409, 134163, 77334, 285196,
    82311, 104782, 1657, 10420, 41110, 159331, 130279, 143110, 127460, 266412, 165297, 1989,
    120805, 236745, 198158, 262153, 185552, 165460, 24063, 11919, 307473, 39420, 273001, 131462,
    211369, 226151, 260704, 136904, 55895, 88899, 230701, 247370, 77360, 293835, 31889, 65928,
    183217, 31731, 121071, 102434, 11285, 11966, 58727, 122882, 3576, 186000, 43805, 105349,
    147964, 148015, 176630, 153940, 35416, 77731, 68845, 90396, 68414, 43007, 94231, 220360,
    14052, 49964, 12911, 302622, 297520, 103645, 99087, 243755, 114996, 48962, 99097, 236843,
    261879, 65423, 56363, 51436, 173214, 65961, 267425, 36206, 101197, 11306, 206382, 111652,
    190139, 250313, 13192, 163515, 290595, 232818, 242367, 42470, 43357, 242128, 35818, 161683,
    14646, 306222, 209329, 237977, 278033, 170794, 105553, 145721, 67114, 114755, 66276, 283123,
    24139, 226684, 25818, 177134, 90321, 43655, 173949, 173956, 89061, 191784, 172751, 270352,
    172922, 166617, 300248, 112971, 13993, 177469, 67402, 159305, 114961, 85727, 216136, 25972,
    93479, 59255, 244666, 353467, 189442, 319455, 249801, 327206, 307851, 71435, 344887, 346916,
    316448, 45434, 312767, 210459, 132867, 331609, 301136, 162364, 278228, 232276, 193887, 230252,
    245202, 46166, 321008, 326376, 308110, 150528, 286145, 310624, 349660, 311457, 18865, 206270,
    96449, 179578, 72955, 36847, 83029, 46791, 158596, 125463, 316614, 221102, 262569, 335952,
    8800, 315908, 303219, 182689, 213229, 256833, 97376, 169340, 187843, 151078, 293781, 126048,
    317971, 231950, 74171, 310390, 342074, 357879, 108802, 352026, 265712, 339609, 308530, 265918,
    343885, 277883, 221741, 272443, 304925, 297261, 205615, 151896, 219391]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39, 90908, 34187, 29822, 75442, 102356, 37277, 27597, 33579, 30937, 214862, 9145, 50777, 85367,
    35347, 131041, 82102, 111875, 131701, 54908, 249198, 127130, 54949, 9879, 50754, 86783,
    154150, 119921, 113811, 263214, 25085, 23392, 173091, 316, 55746, 83466, 10728, 10496, 223549,
    222167, 170144, 24006, 295159, 82078, 164276, 109522, 80766, 89526, 22832, 40448, 76340,
    55999, 76612, 1465, 136912, 30199, 63816, 28441, 170605, 90022, 224850, 103833, 229996, 65896,
    28939, 2595, 11687, 145836, 152922, 165481, 189003, 250829, 243599, 313052, 58334, 43529,
    121693, 58912, 287279, 66163, 135315, 115547, 15010, 15533, 216118, 166668, 24979, 90418,
    105901, 4340, 134353, 189411, 17508, 212516, 140267, 123784, 337133, 228435, 72467, 187287,
    228843, 324700, 311260, 361578, 345256, 206890, 292574, 218856, 97732, 246798]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [88360, 39, 29822, 75459, 34187, 37277, 40264, 54862, 27597, 196706, 9145, 136147, 127130,
    50777, 257013, 164269, 100769, 9875, 30929, 54908, 91567, 119921, 98495, 143024, 54949, 98460,
    86783, 50754, 131701, 303593, 80766, 154150, 22832, 40448, 99622, 23376, 76612, 131775,
    147458, 54423, 24006, 113811, 112238, 37609, 41184, 83466, 90022, 235984, 115035, 258783,
    15347, 250829, 237196, 243599, 121693, 66913, 106312, 287279, 207509, 104035, 121893, 105901,
    4340, 134353, 17334, 271587, 238980, 317151, 245232, 326774, 202022, 314378]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [88360, 29822, 37277, 9349, 34165, 102356, 164276, 30937, 164269, 127130, 54949, 196706, 9875,
    206992, 127277, 54908, 222118, 91567, 302014, 214248, 164634, 87107, 86783, 131648, 9914,
    76511, 265748, 223549, 249198, 232495, 222167, 154150, 28781, 263214, 214092, 25085, 89526,
    99624, 35657, 170222, 166710, 54423, 109522, 113811, 55793, 215152, 76424, 23392, 191618,
    235984, 340986, 198096, 77800, 3139, 77170, 56134, 24277, 76325, 55746, 10027, 76033, 243015,
    82355, 23701, 104564, 52967, 82234, 55370, 323027, 170605, 3388, 65349, 87242, 119595, 115035,
    144919, 243778, 186027, 295159, 237196, 128312, 67753, 28306, 161323, 52079, 170869, 77689,
    192052, 43695, 216118, 90418, 100003, 324679, 105901, 134353, 362559, 244696, 335652, 189411,
    17335, 17508, 249790, 140267, 256634, 131482, 157916, 124195, 336571, 72207, 270250, 349580,
    329270, 168415, 187287, 303722, 239709, 350722, 314378, 288649, 199985, 88263, 114037, 62816,
    331250, 188531, 219350]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [88360, 40264, 54814, 51, 257013, 54949, 52940, 164269, 196706, 249198, 31422, 536, 302014,
    143024, 91567, 98495, 50754, 91442, 98460, 99624, 263214, 223549, 312654, 3231, 10027, 28781,
    38188, 41169, 27527, 41184, 35657, 1880, 54423, 131701, 56134, 56144, 222024, 55746, 215152,
    23392, 52967, 82234, 170222, 207383, 54412, 147458, 340986, 24464, 195359, 77689, 77800,
    38412, 34451, 55713, 37609, 76325, 76033, 129983, 323027, 90022, 191683, 57188, 115035,
    144919, 243779, 15347, 250829, 237196, 128312, 28306, 58912, 66913, 152203, 106312, 287279,
    161323, 111314, 4123, 52079, 77701, 93356, 68389, 186096, 181851, 145585, 100094, 12919,
    58650, 271253, 115619, 189411, 348493, 6221, 312311, 140267, 256634, 281842, 230180, 228407,
    317151, 157943, 336571, 270250, 132934, 349580, 245232, 217771, 303722, 202000, 202022,
    314378, 288649, 362591, 353676, 209778, 246798]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [40264, 257013, 75418, 235622, 9130, 63117, 27597, 155137, 54862, 144825, 246927, 31039, 54894,
    143024, 222, 127116, 52940, 30967, 49509, 146640, 224038, 214830, 30979, 50754, 40853, 9479,
    33728, 88735, 88428, 129935, 214907, 222151, 31422, 246958, 131701, 75911, 329, 9444, 89233,
    40992, 50866, 41042, 154018, 240171, 498, 91567, 231706, 275254, 120043, 120062, 9746, 137203,
    134816, 120151, 231183, 120104, 131645, 9564, 127201, 318943, 82311, 260704, 103917, 1121,
    104543, 104914, 1282, 120635, 215152, 41245, 41184, 127994, 1159, 188672, 28401, 89904, 52986,
    35839, 81040, 64387, 28089, 219560, 76659, 127539, 159335, 76825, 164006, 83439, 211772,
    302517, 38188, 183018, 10375, 129983, 302237, 55999, 120551, 185154, 184651, 76494, 23296,
    275754, 303605, 29970, 10599, 127601, 235741, 195257, 37609, 181370, 120285, 145508, 91857,
    144002, 10757, 35706, 265291, 98495, 99935, 183851, 1424, 131129, 911, 10728, 164581, 64282,
    112238, 80766, 202240, 51178, 312656, 28868, 127647, 170456, 56363, 297321, 247370, 163487,
    293835, 134625, 173488, 11306, 84125, 134163, 90994, 77334, 173404, 1989, 82405, 145915,
    154115, 91955, 316197, 266707, 38973, 65928, 145836, 153599, 56436, 37934, 252323, 272346,
    42242, 240275, 130343, 65543, 11966, 258625, 275353, 307473, 57188, 181469, 297335, 321795,
    1749, 312999, 188870, 109921, 161736, 185893, 146900, 211044, 90007, 306097, 236081, 90022,
    77325, 102870, 252305, 171237, 2591, 28237, 138021, 2666, 133995, 177205, 247404, 267439,
    295150, 147197, 36206, 51252, 2717, 80927, 24449, 48692, 202507, 112275, 104735, 42384,
    137577, 135117, 105211, 25609, 276211, 66729, 37690, 43341, 230918, 31995, 190290, 34573,
    110116, 14646, 148015, 258696, 58479, 59006, 14746, 105520, 192222, 243727, 152242, 211950,
    177098, 89865, 106648, 231244, 80601, 3241, 89614, 164810, 236829, 224079, 155830, 117925,
    155863, 173374, 2409, 261414, 25227, 215457, 164994, 32248, 185549, 112415, 247486, 102929,
    77460, 200332, 112546, 203232, 92958, 89692, 93692, 58081, 290848, 215760, 106036, 119164,
    188828, 243779, 115175, 250829, 250479, 147964, 138181, 135234, 98959, 243381, 4580, 58374,
    52009, 121675, 201388, 115310, 209329, 278706, 173850, 36387, 138907, 94213, 261510, 152203,
    42600, 54175, 237979, 111306, 220241, 153946, 145721, 170469, 215595, 13832, 225927, 32524,
    287344, 152287, 270352, 300248, 68852, 68358, 181851, 99793, 114979, 4825, 99087, 289303,
    25024, 261755, 118470, 99095, 80633, 64803, 196976, 154219, 65634, 104620, 176454, 155693,
    349950, 309677, 3298, 308645, 56324, 12619, 66712, 99768, 36290, 186027, 39420, 308855,
    106066, 66842, 185726, 243599, 235797, 128369, 105441, 200282, 58418, 93850, 249365, 177554,
    303806, 301694, 287291, 128519, 340227, 42800, 257653, 112882, 53236, 278600, 156615, 226663,
    175673, 170491, 173949, 181615, 25827, 177654, 133807, 90336, 68414, 207321, 94069, 132169,
    127927, 66426, 198141, 59114, 261531, 243755, 146874, 282540, 165250, 135154, 177292, 66688,
    198294, 13639, 38066, 249394, 243694, 207509, 291038, 34874, 191761, 53507, 166624, 166643,
    33818, 174005, 195548, 58660, 32138, 181641, 156683, 156688, 94284, 291053, 15643, 78875,
    262760, 111705, 207627, 238419, 291192, 82745, 295226, 235177, 286924, 190379, 227217, 86485,
    250967, 296945, 313854, 5056, 323443, 272539, 285499, 331351, 44044, 5134, 90539, 216456,
    263647, 167006, 69673, 212093, 84465, 148701, 16187, 346844, 5254, 278761, 259214, 346520]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [285648, 257155, 332363, 52253, 342346, 16630, 220503, 227575, 44426, 263886, 328814, 244491,
    26157, 266780, 273327, 287675, 333035, 344056, 119538, 216865, 330548, 240558, 81722, 167586,
    320831, 16872, 149272, 348321, 327309, 328321, 360739, 103120, 157315, 129728, 129759, 186788,
    344097, 140006, 345052, 212371, 59325, 135420, 289341, 217094, 320909, 237146, 17460, 182333,
    353467, 217122, 211199, 254251, 6221, 350470, 123605, 45031, 228138, 95365, 157449, 154772,
    71417, 310568, 238973, 347275, 212516, 59788, 355608, 328835, 140321, 256634, 346916, 328052,
    204584, 71594, 6846, 59889, 6881, 271735, 328456, 324358, 344487, 323666, 220729, 209690,
    224241, 210477, 26425, 298261, 208656, 160217, 301075, 196446, 135594, 217466, 204661, 236403,
    342532, 259674, 268493, 331609, 193858, 152409, 220918, 266255, 36778, 212748, 328913, 321774,
    45960, 143707, 145771, 140761, 353806, 310037, 357492, 259787, 193953, 145783, 153508, 355464,
    326774, 321008, 295755, 202885, 198831, 339459, 353126, 32980, 198835, 96041, 124717, 251000,
    316727, 187458, 286042, 254679, 245439, 296708, 306746, 271924, 297052, 286111, 18811, 223067,
    242186, 338871, 125051, 153080, 245634, 234153, 326844, 179627, 362287, 18997, 96552, 125164,
    354523, 310643, 213012, 295909, 282129, 282617, 154917, 154957, 61218, 310231, 314784, 162253,
    332430, 305593, 321101, 349293, 125258, 199208, 223129, 320233, 158577, 174765, 351216,
    168868, 330741, 34673, 280919, 125512, 85001, 86225, 274113, 294555, 302333, 321109, 339949,
    158682, 316874, 301300, 310289, 194350, 213155, 133086, 50053, 190985, 286350, 187738, 311358,
    275731, 19967, 191496, 169115, 287156, 331107, 335952, 8799, 284084, 169197, 213190, 174999,
    305153, 301397, 303219, 145804, 33195, 169240, 163971, 79896, 281109, 141797, 158798, 160438,
    305954, 141837, 357618, 281123, 278961, 187843, 73791, 187907, 218633, 237020, 239638, 97479,
    99400, 231330, 252503, 218726, 126158, 194490, 180245, 357633, 345532, 129821, 326913, 326942,
    293706, 239747, 200804, 250105, 39994, 136521, 201117, 230493, 229500, 189842, 274326, 143913,
    20864, 304809, 229572, 314378, 362601, 246414, 250151, 175064, 231016, 229589, 353355, 37100,
    142301, 49286, 342638, 50119, 357652, 292836, 319244, 21331, 21350, 352026, 310434, 135980,
    255608, 339085, 341426, 133422, 288876, 130959, 229766, 219126, 236516, 349100, 250284,
    359861, 200741, 205565, 21766, 225970, 327372, 301564, 333236, 343885, 246691, 277888, 353676,
    172614, 225658, 40709, 339666, 109232, 109304, 234776, 353287, 224826, 75215, 133551, 185007,
    75311, 142961, 169889, 151896, 234812, 246857, 175378, 63049, 63068]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [221775, 27433, 30937, 22331, 22280, 34147, 88374, 54814, 9145, 22346, 75459, 214793, 34187,
    27469, 91486, 37277, 48220, 249183, 34209, 127235, 98408, 109549, 132, 129386, 75841, 82078,
    63191, 145394, 127085, 75768, 82222, 48240, 119814, 48170, 91353, 98460, 54337, 80255, 85827,
    38347, 119921, 54908, 54563, 258500, 52710, 63204, 83100, 89210, 119969, 75733, 111875, 63458,
    215008, 22667, 257028, 170121, 49596, 9511, 63863, 30020, 23713, 82172, 2142, 36126, 10454,
    63816, 250446, 104306, 27547, 91509, 23029, 31147, 63683, 23376, 240206, 129516, 1355, 76561,
    55395, 48279, 154150, 230884, 23543, 91817, 105087, 55615, 104429, 170364, 89386, 38546,
    64669, 181506, 273001, 1556, 120563, 22832, 170295, 76340, 76612, 1465, 37945, 104475, 1630,
    164193, 31365, 51340, 219713, 137351, 188792, 147320, 102690, 215747, 147388, 43805, 242128,
    303647, 89061, 115410, 251811, 197805, 181478, 28820, 237949, 282994, 2015, 171215, 28939,
    133724, 235045, 318224, 24472, 136997, 88464, 112397, 156574, 198162, 226752, 147799, 34983,
    163570, 14292, 40499, 67648, 147563, 186000, 203149, 257876, 15384, 313052, 34583, 166441,
    247610, 38081, 13785, 171602, 272482, 42931, 165870, 78674, 41103, 40448, 23129, 213727,
    64835, 101444, 11492, 225059, 232662, 211306, 238176, 170573, 243137, 219991, 263302, 154269,
    258197, 147282, 2031, 243315, 190204, 261890, 13035, 130456, 258892, 177218, 137529, 42209,
    215704, 51832, 83698, 104842, 48658, 276331, 138427, 159428, 112444, 226850, 234925, 248964,
    267388, 201342, 243792, 251793, 119173, 156218, 106262, 215864, 66948, 112794, 145556, 52059,
    166405, 67065, 293917, 165781, 263476, 173929, 25818, 38121, 13902, 336174, 295017, 238414,
    356758, 207729, 244117, 192645, 275376, 167378, 26140, 167513, 202844, 225261, 339343, 271587,
    294235, 290230, 238980, 6948, 174400, 328895, 310000, 278228, 84817, 287134, 306710, 292122,
    187450, 296657, 319541, 96102, 96118, 351940, 349063, 256747, 125021, 162281, 325850, 73219,
    172333, 96930, 338356, 332210, 277665, 317971, 300176, 73966, 213347, 189885, 234576, 133296,
    362613, 292919, 322749, 88244, 176211]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [39, 22306, 75442, 29822, 235475, 82045, 96, 9186, 34760, 55178, 267322, 164255, 27608, 54792,
    85873, 22754, 104188, 29893, 134102, 85345, 137160, 134870, 51305, 159011, 30199, 35361,
    120793, 48264, 219481, 109727, 183525, 131775, 10477, 173199, 134932, 89414, 86044, 203849,
    25091, 222342, 82593, 236745, 132282, 215533, 176427, 237131, 15432, 152216, 278883, 285292,
    344235, 182402, 254955, 74171, 338474, 327024, 312945]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [88360, 50680, 75442, 40865, 96, 50790, 82045, 22397, 76018, 63315, 55178, 54382, 29893, 267322,
    164255, 83380, 22382, 27775, 197572, 163433, 22754, 31164, 134870, 1202, 10477, 83163, 236550,
    243086, 31288, 51305, 41372, 23943, 143074, 120793, 25349, 48264, 63290, 118884, 76555, 1398,
    131775, 83591, 98507, 203849, 28811, 24328, 92671, 222342, 225729, 144866, 82593, 147458,
    12456, 290814, 15395, 67812, 152216, 39544, 211996, 30282, 35008, 227147, 344235, 309420,
    266995, 267697, 350030, 253979, 338747, 182402, 327024, 312945, 21388, 297351]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [39, 88360, 75442, 96, 34760, 29846, 63325, 267322, 164255, 85345, 104188, 22382, 27608, 34904,
    54792, 23213, 219481, 83339, 30949, 197572, 1202, 176421, 48264, 137160, 222217, 41372,
    113796, 109727, 131775, 10477, 173199, 89414, 315100, 27987, 203849, 25091, 302187, 271154,
    147458, 215533, 24063, 115035, 105345, 222581, 15432, 67812, 152216, 350030, 103191, 196392,
    103207, 74171, 327024, 108802]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [88360, 51, 50680, 40865, 40280, 50790, 87, 29846, 33647, 63325, 85345, 35527, 51305, 83380,
    83163, 27775, 1202, 249223, 163433, 197572, 296673, 31164, 184802, 41372, 63290, 243086,
    98507, 92671, 22382, 40825, 137160, 236550, 28382, 222217, 1604, 65012, 203849, 25091, 51202,
    222342, 120793, 43207, 11359, 12456, 181781, 110189, 206461, 39544, 24833, 35008, 148402,
    69151, 227147, 309420, 266995, 349345, 350030, 253979, 94651, 331021, 108810]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [88360, 221775, 22331, 50680, 30937, 88374, 82045, 54814, 37296, 87, 22382, 22346, 34185, 22397,
    214793, 63155, 27469, 54382, 52710, 40865, 91486, 50790, 37277, 151913, 119814, 82076, 113,
    99552, 54908, 40825, 119969, 40893, 119921, 98460, 33647, 54337, 89210, 63315, 258500, 23213,
    83163, 118884, 145394, 158897, 34231, 184802, 103384, 89225, 31147, 83380, 75700, 197572,
    31164, 30020, 55395, 98507, 35527, 236550, 76561, 91353, 91509, 224020, 63718, 2142, 164193,
    243051, 163433, 109576, 1202, 23376, 104475, 262660, 104842, 243086, 31288, 51664, 257057,
    1630, 155495, 318224, 48279, 80394, 28382, 51305, 41372, 40448, 10454, 23481, 170364, 206942,
    65349, 127799, 43805, 134576, 170987, 127405, 22832, 170295, 76340, 230884, 1604, 37945,
    64042, 170391, 49979, 197805, 51340, 24328, 237949, 170573, 78033, 222342, 120793, 100309,
    48656, 173779, 181506, 11359, 25349, 24542, 92270, 171307, 156574, 34983, 147388, 132406,
    186014, 143355, 240403, 203778, 42506, 81447, 15395, 191926, 34583, 263476, 24833, 272482,
    35008, 251811, 1388, 76612, 1465, 38755, 23129, 64835, 261620, 210616, 51202, 232662, 211306,
    262271, 263302, 225729, 137351, 258197, 24038, 112397, 166257, 102690, 111188, 215747, 25590,
    147567, 163519, 153779, 159484, 122949, 243792, 58404, 206461, 159525, 66948, 106312, 41846,
    112794, 135293, 39544, 66233, 166441, 231827, 247610, 317293, 38121, 110304, 86457, 189180,
    114865, 112950, 291084, 352505, 69151, 156920, 309420, 266995, 267697, 356758, 139394, 69565,
    171911, 167517, 202844, 253979, 94651, 193113, 339343, 208203, 290230, 238980, 45483, 259498,
    160198, 174400, 324947, 338747, 183718, 124069, 239250, 288204, 95738, 117227, 246210, 266588,
    117347, 312945, 133304, 133364, 21388, 345413, 362613, 108810, 337417, 281436, 221314, 343800]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [22280, 27433, 98408, 9145, 82222, 249183, 75442, 127235, 75469, 31324, 109549, 55178, 63683,
    30994, 63204, 27547, 111875, 23272, 86663, 104306, 48170, 134870, 27835, 1398, 1556, 154150,
    131775, 219713, 27581, 80255, 34275, 22667, 83591, 30326, 240206, 28811, 77971, 225059,
    258597, 160569, 82593, 112444, 106262, 173929, 25812, 171602, 336174, 296513, 353387, 237575,
    246519, 322749]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [51, 22280, 27433, 98408, 9145, 127235, 75469, 22878, 31324, 30994, 111875, 164762, 27835,
    23274, 86663, 31506, 75846, 134870, 1398, 109706, 164496, 219713, 101214, 30266, 27581, 22667,
    111840, 10057, 83591, 30326, 55544, 316177, 213727, 92018, 28811, 77971, 225059, 240333,
    274874, 25411, 192300, 203149, 51997, 147989, 25818, 114917, 349349, 296513, 356886, 238691,
    270685]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [51, 22280, 98408, 40280, 9145, 82222, 34209, 75459, 127235, 22878, 109549, 99593, 63683, 63204,
    164496, 203149, 48170, 80255, 22667, 109706, 145531, 240206, 104306, 65012, 22750, 10057,
    30326, 213727, 219713, 225059, 226307, 30444, 222577, 147989, 13785, 173929, 25818, 349349,
    296513, 192645, 207819, 118531, 228443]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [55, 98408, 40280, 37825, 22431, 75469, 75784, 22878, 91392, 109549, 63683, 30994, 274753,
    34275, 86663, 75846, 841, 13074, 83135, 203544, 134870, 162696, 30326, 65012, 41696, 30266,
    68303, 22750, 111840, 164661, 109706, 91848, 85899, 145531, 55492, 297403, 28811, 77971,
    66091, 43312, 51997, 147989, 148314, 271333, 349349, 296513, 207819, 118531]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [88360, 22331, 40280, 51, 54814, 22382, 29846, 164269, 134803, 91392, 98408, 63204, 85345,
    119814, 82222, 54563, 109549, 34209, 170066, 113, 27567, 235953, 30949, 136147, 80287, 63390,
    80255, 63325, 91353, 75733, 399, 127188, 98460, 258500, 35510, 232496, 246962, 23213, 91442,
    215067, 127085, 30020, 296673, 9856, 10131, 275277, 55196, 63683, 23713, 64421, 221780,
    145531, 48240, 137160, 35527, 86816, 82373, 314635, 129516, 145394, 33611, 236550, 34451,
    1202, 88674, 76561, 164193, 55463, 119533, 80434, 103486, 22597, 159320, 28037, 222024, 54036,
    230884, 82234, 155174, 240206, 181506, 261612, 219481, 1657, 222221, 52967, 55395, 23618,
    50927, 263337, 48279, 41372, 23376, 89414, 211805, 147320, 127810, 24542, 41103, 104782,
    105083, 41110, 127405, 56144, 55615, 28745, 170391, 197805, 181478, 101444, 89997, 231408,
    137351, 147458, 247109, 24464, 11256, 166257, 51873, 39022, 247213, 43805, 203149, 1556, 3231,
    170314, 76837, 89586, 137613, 76870, 2220, 1769, 80652, 138014, 266050, 276272, 247073,
    147075, 234982, 171307, 115035, 163568, 147388, 237196, 257876, 273001, 81447, 222581, 15432,
    170794, 90298, 247610, 152226, 84312, 123126, 315152, 175475, 24833, 290169, 89061, 85981,
    272482, 13911, 42922, 35008, 42931, 93373, 166617, 68907, 25091, 164785, 323550, 104979,
    232662, 102837, 170573, 176754, 263302, 188889, 191683, 252783, 57996, 58727, 94152, 67648,
    25586, 138075, 144992, 163515, 153779, 12637, 286908, 248964, 252914, 303134, 89787, 260770,
    15347, 143355, 201342, 90268, 58966, 39544, 136281, 78470, 211996, 283123, 82674, 173929,
    25818, 29272, 13849, 24812, 38121, 13902, 256376, 66336, 172751, 235727, 110333, 112971,
    206415, 68389, 14052, 181884, 121893, 59076, 4786, 103645, 247244, 93479, 159712, 241711,
    192526, 69151, 347997, 313814, 271333, 342760, 309420, 266995, 313839, 349345, 251893, 139252,
    186348, 350030, 94529, 192645, 207819, 118531, 275376, 167378, 216736, 44436, 336852, 300441,
    336869, 253979, 149224, 334477, 113236, 178472, 149307, 149540, 186765, 244666, 291522,
    356463, 103146, 271587, 312311, 140267, 210459, 317151, 212676, 168041, 157943, 45911, 140748,
    245232, 163190, 214201, 72483, 245302, 317971, 255341, 229470, 20531, 218818, 199482, 191542,
    272144, 218980, 113479, 180706, 108802, 250255, 240006, 362591, 40682, 50584, 313326, 196173,
    137120, 347624, 221344, 182967, 85243, 136868, 301645]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [38268, 221775, 88374, 34187, 75459, 9145, 9084, 54838, 214793, 137226, 37277, 50219, 63191,
    40893, 54792, 22473, 48220, 252290, 27461, 119921, 63751, 54908, 55431, 119876, 54337, 27608,
    9511, 129386, 119969, 87117, 36126, 55942, 55790, 170295, 40448, 23044, 76340, 76612, 11919,
    11391, 92270, 38347, 28390, 113796, 104429, 104306, 121118, 12500, 34983, 32305, 3576, 267388,
    232818, 34583, 67932, 210713, 39532, 176630, 143255, 173956, 115410, 110304, 86457, 103207,
    307863, 231950, 74171, 205449, 362613, 21719, 221741, 29687]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [221775, 50680, 75459, 88374, 22346, 37296, 9145, 214793, 127235, 27469, 50790, 37277, 40893,
    33647, 83163, 117765, 91486, 22667, 119969, 83135, 119921, 63191, 54337, 252294, 129386, 9511,
    36126, 54908, 38347, 23158, 130297, 257057, 98507, 103384, 109706, 315100, 83380, 163433,
    104306, 197572, 63718, 92270, 132406, 40825, 52710, 89210, 2142, 55942, 22832, 40448, 249223,
    76340, 76612, 10454, 1465, 1604, 63816, 64525, 49979, 213727, 51340, 64835, 2205, 51202,
    261837, 207101, 30444, 121118, 11359, 112397, 156574, 34983, 147563, 267388, 15384, 112470,
    34583, 110189, 206461, 210713, 49994, 13785, 176666, 165027, 171602, 226691, 134673, 270139,
    110304, 86457, 148402, 197064, 156920, 69427, 139394, 116108, 178390, 95193, 242437, 354803,
    117227, 297509, 342074, 199653, 354713, 362613, 50130, 337417, 265151, 270107]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [38268, 9084, 22390, 54792, 230814, 54337, 54968, 22473, 137226, 83135, 53942, 170102, 185109,
    119876, 63751, 55431, 129386, 100682, 27608, 55788, 163433, 23158, 143071, 226159, 76227,
    120197, 35657, 173160, 22810, 113796, 28781, 11391, 42428, 119969, 10420, 38588, 22894, 23844,
    109706, 100870, 257057, 85899, 120182, 207383, 120891, 165297, 136701, 195359, 11919, 171641,
    89896, 35288, 63941, 155467, 76325, 76033, 104429, 183191, 236843, 308624, 121515, 121118,
    161654, 34983, 226851, 131395, 144919, 3576, 267388, 232818, 40514, 58300, 110189, 67932,
    135274, 67987, 39532, 176630, 52079, 188740, 90321, 39094, 165052, 13875, 317286, 115435,
    303650, 138821, 105832, 215960, 189442, 140193, 103207, 307863, 261572, 354803, 349183,
    128920, 235391, 231950, 234448, 310390, 342074, 169434, 21074, 242601, 50130, 52432, 333230,
    109123, 142706, 219240, 221741, 205615, 200099, 339778]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [38268, 88374, 9145, 22577, 37825, 37296, 40825, 27469, 22473, 63191, 54337, 137226, 252290,
    9917, 151913, 134119, 119921, 170102, 63751, 303595, 111932, 251586, 9511, 146749, 206999,
    163433, 88432, 41143, 83135, 152983, 63718, 36126, 162696, 23158, 35657, 2142, 130297, 55788,
    28781, 120182, 33947, 11391, 89210, 38347, 155269, 23844, 257057, 248709, 120891, 173779,
    12500, 34020, 171641, 166498, 80481, 28058, 22894, 76325, 76033, 109706, 76227, 91848, 23481,
    100870, 85899, 37962, 236594, 64402, 80658, 12291, 30444, 121515, 258557, 165505, 161654,
    144919, 132406, 3576, 40515, 94166, 58300, 240413, 135274, 176630, 52079, 226691, 34402,
    270139, 68303, 86457, 89896, 4264, 91152, 57623, 361322, 307863, 261572, 208649, 302815,
    168148, 245003, 264302, 306698, 323749, 344824, 246210, 20630, 342074, 21074, 345415, 362613,
    130220, 37109, 50130, 337417, 21718, 142706, 265151, 219240, 281419, 308562, 62907, 200099,
    40759, 126856, 339778]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [88360, 221775, 50680, 40280, 55, 54814, 37825, 37296, 22346, 22382, 27469, 37277, 22577, 91392,
    99552, 83135, 40893, 50790, 235647, 170066, 151913, 33647, 40825, 80255, 63325, 89210, 119969,
    127188, 63191, 91509, 23213, 54337, 22750, 127085, 83163, 252294, 38347, 50882, 103384,
    146717, 111840, 267260, 36126, 75700, 215067, 63683, 51664, 137248, 145394, 109576, 275277,
    100847, 63718, 55492, 9511, 296673, 2142, 257057, 119921, 158897, 274753, 236550, 31164,
    22878, 222024, 76837, 52967, 146749, 28037, 129467, 266027, 243051, 163433, 23158, 129961,
    316177, 197572, 137160, 80556, 130297, 104946, 56230, 221780, 23376, 64042, 37962, 162696,
    35527, 164661, 1202, 91848, 37945, 112086, 82373, 127369, 28172, 225706, 34451, 80394, 56144,
    41372, 247056, 41208, 23129, 48686, 33947, 201634, 30266, 24542, 156574, 132406, 203149,
    68303, 93356, 134576, 1657, 127405, 22894, 222217, 109706, 28745, 1604, 170314, 30055, 76561,
    155174, 49979, 65012, 104798, 86990, 51340, 64835, 181478, 2205, 24328, 307447, 232592,
    137351, 173779, 24038, 11256, 127799, 13074, 51873, 24073, 241222, 226798, 136259, 144711,
    249302, 147567, 163519, 137852, 143355, 240403, 15432, 177333, 206461, 335490, 135293, 135300,
    231827, 13784, 176666, 165027, 24833, 226691, 166498, 284882, 272482, 67309, 86457, 50019,
    155269, 80419, 10454, 56042, 236594, 11086, 164778, 323550, 65135, 159398, 51202, 117908,
    257359, 226307, 80658, 101003, 147075, 144866, 65329, 88903, 30444, 102690, 162752, 211071,
    57996, 66626, 57243, 67648, 138075, 263373, 24587, 185985, 252914, 159484, 226897, 42506,
    78344, 102469, 57357, 222577, 251793, 147989, 119173, 90208, 267608, 138611, 110189, 156230,
    132445, 66913, 25726, 112794, 39544, 122424, 4713, 170794, 24139, 13849, 34402, 290169,
    253132, 185401, 270139, 42922, 35008, 189180, 148402, 192526, 271333, 197064, 309420, 266995,
    267697, 349349, 43977, 296513, 207819, 118531, 69565, 287465, 358126, 259118, 174076, 332669,
    52642, 70059, 285696, 349139, 267927, 220525, 116768, 202844, 167551, 70416, 174303, 102296,
    305082, 123371, 359613, 162947, 90738, 313979, 290506, 312311, 140267, 123917, 174400, 208649,
    179002, 183718, 347777, 245003, 288204, 246210, 126242, 20511, 313152, 240726, 356727, 342074,
    266588, 272144, 199653, 354713, 223510, 21388, 345413, 362613, 108810, 250255, 126638, 50130,
    337417, 74814, 142706, 265151, 270107, 321944, 281419, 221314, 321631]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [22331, 88374, 87, 134803, 98408, 40865, 9145, 34209, 119814, 113, 29846, 82222, 127235, 89225,
    30020, 63390, 258500, 83380, 52710, 91486, 55395, 129386, 54908, 51305, 56209, 145531, 164193,
    12040, 109549, 48279, 170987, 82234, 197805, 222342, 181506, 25349, 163570, 81447, 34231,
    118884, 243086, 11053, 1388, 22832, 104475, 10057, 170391, 240206, 171307, 112296, 147388,
    43805, 303134, 40515, 15395, 148314, 247610, 173929, 25818, 317293, 38121, 134673, 110304,
    342760, 69427, 192645, 139394, 336869, 167513, 95193, 209640, 354803, 45911, 330092, 74554,
    362591]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [88374, 87, 75469, 40865, 22431, 54382, 22397, 219436, 82045, 34209, 119814, 75784, 134119,
    104237, 30020, 83380, 55395, 104842, 109549, 54908, 152983, 91486, 56209, 145531, 170391, 841,
    52710, 75846, 80540, 75638, 51305, 164193, 246997, 12040, 48279, 203544, 118884, 183234,
    170987, 160942, 80796, 104475, 1626, 296425, 197801, 222342, 121944, 196763, 112296, 51997,
    110304, 258500, 27615, 243086, 1372, 85899, 170364, 11004, 297403, 237949, 65211, 262271,
    171307, 147388, 153779, 43805, 40515, 181593, 81447, 226438, 15395, 58404, 148314, 12740,
    317293, 43672, 38121, 114865, 352505, 69427, 15914, 116322, 44380, 336869, 351915, 354803,
    74554]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [22331, 134803, 98408, 219436, 29846, 63390, 34209, 119814, 82222, 99537, 22680, 75784, 109549,
    91442, 235953, 30020, 75638, 164197, 35657, 55395, 152983, 35510, 11094, 246997, 48279, 80481,
    1556, 160942, 197805, 219990, 222342, 247213, 227008, 89061, 85981, 243086, 11043, 1372,
    76033, 34294, 85899, 143110, 170391, 82234, 88674, 297403, 159036, 65164, 1815, 316380,
    163568, 147388, 226406, 3576, 43805, 40515, 300615, 181593, 58300, 81447, 90306, 247610,
    173929, 307515, 84312, 43672, 13902, 171641, 287362, 342760, 186348, 44380, 227531, 336869,
    302815, 132880, 342668, 297356, 219240]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [87, 9168, 219436, 40865, 22397, 22431, 80342, 63390, 54940, 75638, 22689, 158970, 134119,
    91442, 75784, 104237, 22680, 22781, 104842, 52710, 54908, 152983, 51305, 267335, 120299,
    35657, 27615, 170016, 160942, 164197, 246997, 118884, 56209, 80796, 170515, 841, 197801,
    159036, 219990, 87058, 38667, 12040, 77017, 300615, 333736, 307515, 110304, 243086, 1372,
    1388, 170987, 76033, 38735, 34294, 85899, 104552, 89571, 248709, 297403, 51381, 152045, 92102,
    2548, 317101, 316380, 112296, 144960, 90126, 112443, 3576, 40515, 250525, 181593, 58300,
    226438, 58829, 279767, 12740, 4193, 78652, 43672, 287362, 115497, 84510, 44380, 227531, 95028,
    95193, 99285, 197110, 360580, 249031, 234633, 117414, 342668, 321380]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [88360, 75418, 235622, 9084, 22473, 82076, 164269, 54874, 91392, 27911, 85347, 119814, 83100,
    214810, 54968, 129386, 99537, 22706, 22783, 235647, 27563, 27527, 249198, 113756, 109549,
    222118, 158924, 102522, 98439, 127291, 261604, 38380, 23103, 235953, 55074, 75638, 63390,
    312654, 63751, 246962, 302014, 100682, 261788, 91567, 154018, 258501, 76080, 27608, 219481,
    35510, 127188, 33611, 127341, 536, 38412, 28346, 240171, 104230, 63427, 31198, 137235, 11032,
    303607, 38705, 10420, 120635, 104429, 183525, 31630, 10658, 55431, 27987, 263193, 223549,
    214092, 64477, 51087, 105087, 10839, 31606, 146787, 64421, 9424, 24277, 23844, 23701, 82234,
    250447, 83562, 83452, 154008, 50913, 23198, 9446, 226159, 99624, 219624, 51176, 55662, 82355,
    31596, 64751, 55357, 222266, 240235, 28781, 27664, 10027, 100870, 10091, 236602, 214248,
    35657, 211757, 101081, 120727, 76033, 104349, 134932, 88674, 38588, 136912, 260704, 234841,
    30055, 41245, 231689, 155467, 100856, 145529, 266412, 159213, 307379, 236638, 224850, 24400,
    12304, 31721, 261879, 76724, 130343, 166250, 266394, 181527, 25407, 100965, 136904, 323027,
    215643, 288947, 161600, 88885, 12280, 183061, 170664, 308624, 221972, 316999, 87242, 127810,
    38684, 213780, 11966, 11392, 11999, 12009, 119595, 77451, 29114, 76325, 307468, 261626, 1769,
    155830, 147020, 161287, 102839, 243137, 1800, 1815, 271119, 236843, 211044, 207383, 185493,
    3388, 56724, 81209, 236862, 343840, 128073, 1880, 2481, 144331, 340986, 101197, 165460, 56588,
    196966, 220116, 88464, 112166, 112177, 173833, 243206, 23838, 226296, 181469, 80825, 164785,
    65044, 114204, 2229, 261812, 92569, 114223, 138382, 88980, 137675, 159090, 11549, 159169,
    35909, 100590, 170605, 77304, 155540, 247145, 252847, 118058, 36294, 303134, 112658, 128312,
    161749, 98980, 32417, 235820, 195371, 58912, 37734, 112771, 253064, 138941, 32483, 275304,
    87657, 173949, 12818, 77689, 92449, 105694, 93356, 152287, 216109, 138810, 166606, 215606,
    2166, 164778, 35865, 31826, 161080, 307447, 28474, 138362, 303837, 42041, 13149, 200346,
    58727, 164044, 100041, 94152, 138061, 103581, 58072, 99756, 32300, 40499, 92315, 35002,
    143336, 57283, 237789, 294986, 234931, 119164, 66825, 222456, 14560, 235110, 52602, 177313,
    4554, 106154, 144792, 138575, 57383, 216178, 38042, 93206, 165598, 43517, 250533, 256347,
    93856, 67932, 93899, 128450, 138224, 28306, 101793, 243627, 25707, 231821, 2932, 112797,
    42662, 165747, 161317, 51578, 131462, 222606, 4123, 222326, 67114, 263477, 166454, 215568,
    253103, 68259, 226680, 25818, 13833, 211695, 84312, 203813, 123189, 13875, 24833, 170936,
    287348, 251816, 287362, 172922, 303650, 306227, 159625, 206411, 68378, 114951, 221506, 77800,
    14052, 43021, 12911, 173662, 262721, 181851, 91152, 321452, 307524, 115035, 190254, 250313,
    252363, 25551, 13192, 89693, 67648, 31920, 105199, 147388, 12611, 147581, 105272, 24587,
    243546, 14397, 186027, 94166, 250501, 42470, 78315, 237955, 105349, 147964, 43457, 183297,
    243377, 128393, 279767, 262700, 121675, 115310, 159525, 252940, 195485, 111692, 132494, 24646,
    123041, 24691, 238129, 111314, 41883, 66233, 133779, 114739, 42782, 165781, 114755, 66276,
    283123, 4745, 24739, 145049, 105641, 152246, 38081, 101357, 32520, 341884, 242048, 185401,
    115435, 66336, 191784, 13993, 177469, 165935, 114961, 211962, 201494, 4786, 48947, 114996,
    165124, 48986, 324677, 330256, 348559, 159785, 339133, 203936, 233027, 148430, 238415, 203959]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [311120, 227136, 291157, 159832, 342276, 285348, 330906, 156881, 267696, 163155, 163181, 204004,
    272496, 94467, 207762, 263536, 222729, 190431, 307631, 354875, 139330, 340257, 116001, 15897,
    263591, 356620, 139428, 237768, 139546, 69601, 87772, 346663, 357954, 256403, 279979, 167054,
    357714, 256440, 204153, 333254, 87829, 309756, 307700, 346827, 362505, 315289, 236128, 192822,
    216736, 287598, 356864, 287621, 328814, 299437, 149127, 336869, 247732, 331442, 275415,
    149224, 244513, 186568, 167540, 278148, 167563, 167586, 348006, 298046, 315392, 360979,
    113236, 348321, 298136, 17212, 244658, 17270, 291536, 305747, 233506, 320909, 137029, 346009,
    217117, 362624, 294184, 39783, 309030, 44881, 211204, 249801, 212480, 59652, 140193, 350470,
    95337, 6340, 270550, 228138, 291847, 103686, 258023, 328100, 59771, 140267, 287810, 140315,
    346916, 233617, 279429, 321865, 276774, 193446, 324349, 287848, 6627, 230168, 143626, 360713,
    316448, 162982, 17656, 6862, 225302, 17740, 284913, 60015, 6972, 259502, 161469, 71710, 71735,
    86555, 315573, 71884, 359616, 71958, 217474, 323711, 124162, 134727, 337593, 193795, 301136,
    288091, 302858, 357562, 187156, 280631, 162364, 84817, 324534, 174548, 272748, 150214, 254493,
    305488, 72288, 72319, 271838, 193938, 18151, 288205, 300510, 158029, 95793, 212748, 275509,
    270250, 99352, 353806, 146618, 179135, 289755, 289767, 349580, 18298, 187277, 46166, 7627,
    72483, 217771, 128920, 217776, 158132, 212826, 60246, 300195, 72550, 274240, 274862, 73834,
    358457, 130857, 73966, 308340, 133247, 141963, 318408, 74024, 277696, 188090, 36945, 182777,
    255300, 250094, 251033, 341394, 231950, 272099, 338443, 180375, 269602, 255341, 262894,
    297147, 108197, 344195, 74336, 188272, 108345, 237043, 108364, 20957, 180632, 304822, 191542,
    288649, 169414, 169434, 260452, 129087, 223487, 296268, 241950, 131316, 142283, 37049, 117387,
    288720, 281295, 328522, 208839, 296277, 307105, 49286, 278340, 47545, 135932, 250185, 308491,
    353227, 85120, 358075, 321698, 184558, 234688, 308530, 324167, 294706, 357794, 223403, 74818,
    221247, 229808, 333230, 327062, 97958, 191565, 194982, 169605, 362650, 342001, 333236, 327081,
    255869, 142700, 172614, 169648, 240064, 221311, 274449, 201293, 195133, 50165, 133472, 126781,
    205615, 188531, 263138, 137120, 98284, 82000, 310851, 297551, 234797, 339778, 109469, 270916,
    126967, 210739, 75374]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [38268, 219404, 230814, 30937, 54792, 75524, 54830, 22382, 102356, 9145, 34165, 22390, 63113,
    9130, 75820, 164276, 109522, 9349, 34760, 63160, 50219, 119989, 50777, 232495, 235479, 29846,
    75733, 85367, 82053, 329, 75943, 214894, 54908, 117776, 76018, 246944, 232542, 127277, 119876,
    9976, 131652, 120077, 222167, 63672, 127982, 137265, 104112, 561, 104188, 89318, 23213, 25085,
    145701, 164634, 246997, 119533, 31099, 80757, 56134, 64100, 64387, 146783, 206322, 127994,
    111149, 23392, 183191, 120472, 261697, 23325, 23075, 119969, 83324, 88733, 301654, 279719,
    30144, 113796, 241172, 263214, 29950, 42119, 185552, 36008, 53992, 221780, 222217, 171016,
    10196, 76266, 76649, 91806, 12223, 131391, 185256, 153306, 166710, 235769, 48558, 210034,
    9408, 63873, 111963, 55793, 85899, 37599, 165297, 191618, 252991, 196216, 247109, 77334,
    102432, 13269, 243559, 198251, 32003, 122249, 195498, 339817, 1657, 127562, 55746, 1424,
    99696, 243015, 76424, 64196, 76134, 170391, 247073, 267363, 234982, 183601, 121178, 11921,
    129637, 170761, 112546, 58104, 153779, 153190, 279821, 128291, 243778, 207441, 196828, 147892,
    40514, 35818, 3645, 4473, 192304, 215796, 198265, 236898, 81447, 93182, 2909, 145997, 138611,
    90268, 132442, 184268, 48778, 267510, 171481, 156333, 216205, 53496, 148173, 114694, 14841,
    293917, 266137, 209212, 42875, 177134, 170869, 34402, 181615, 146052, 111624, 93373, 43695,
    105710, 68318, 171671, 66375, 90363, 30538, 32568, 261938, 186096, 115587, 3139, 159305,
    14078, 216118, 50032, 181884, 135386, 178749, 34614, 17508, 132709, 204465, 257763, 209599,
    45106, 6694, 342489, 259454, 270678, 303136, 299908, 172034, 287998, 362029, 337151, 18084,
    157881, 354903, 336571, 356487, 72207, 288097, 288186, 26659, 303722, 163032, 97478, 103284,
    229345, 260265, 110829, 79995, 230493, 308411, 74260, 205431, 342074, 20864, 196915, 316975,
    74994, 252266, 181093, 221741, 304925, 297261, 48020, 48038, 301645]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [39, 40259, 90908, 104160, 54894, 214793, 170270, 246938, 9879, 35347, 63303, 23029, 98408,
    30979, 127130, 76597, 50808, 29868, 89559, 316, 80290, 54541, 55615, 23926, 120905, 9463,
    86805, 1635, 31298, 10432, 226104, 262656, 252970, 120786, 24063, 235085, 143387, 24625,
    42698, 278033, 128559, 131206, 15010, 221632, 90418, 100003, 136781, 77927, 193596, 84923,
    187287, 142458]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [22413, 90908, 170270, 54894, 246938, 76597, 251509, 246913, 30979, 63303, 23029, 9879, 87107,
    127130, 196706, 30026, 275754, 265748, 144825, 31014, 22597, 3223, 55463, 28089, 54423, 316,
    48279, 55615, 23926, 155301, 55395, 252970, 24063, 9463, 80290, 104782, 1556, 89559, 104475,
    188680, 104564, 262656, 120786, 25586, 235085, 339098, 357036, 24625, 278033, 128559, 153940,
    135319, 85981, 13911, 42935, 106697, 105790, 15010, 90396, 89896, 90418, 100003, 315518,
    232399, 336552, 348493, 230180, 298415, 7538, 84923, 142458]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [40259, 37834, 27452, 90908, 9218, 246938, 320525, 103403, 104552, 114059, 63590, 196706, 87107,
    50808, 89559, 55463, 252970, 54423, 50226, 86816, 104782, 3223, 23595, 55615, 10432, 10857,
    87096, 23926, 28089, 57737, 165051, 86805, 111858, 127227, 1635, 80751, 75872, 1668, 23813,
    219636, 104564, 226104, 92692, 173737, 101512, 28217, 215533, 330888, 339098, 357036, 105487,
    42698, 278033, 290702, 128559, 131206, 156431, 240860, 85981, 42931, 105790, 15010, 15512,
    182317, 348493, 208376, 186990, 222930, 315590, 320050, 220936, 228648, 72567, 327007, 142458]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [22413, 27452, 49515, 9218, 51, 83127, 114059, 82222, 50808, 22680, 196706, 120043, 104552,
    226104, 22597, 3231, 87096, 55463, 275758, 54955, 86805, 111858, 10432, 10857, 28089, 28206,
    134163, 252970, 57737, 54423, 183545, 242287, 80751, 1556, 1668, 50279, 155301, 101512, 57087,
    25586, 261493, 105458, 215883, 153940, 114813, 51624, 240860, 85981, 13911, 105790, 224385,
    15512, 29374, 89896, 315518, 208376, 186990, 230180, 222930, 53635, 306641, 304323, 330665,
    320050, 150051, 298415, 152396, 220936, 277084, 343016, 72567, 111773, 304724, 184500]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [38268, 219404, 40264, 230814, 54792, 75524, 22382, 51, 34165, 22390, 63113, 9130, 9349, 34760,
    49515, 82222, 29846, 399, 75943, 53942, 196706, 9408, 120043, 232542, 119876, 22597, 137220,
    48240, 104188, 301654, 55463, 120342, 119533, 120067, 279719, 1556, 64387, 28089, 99935,
    342881, 127982, 275754, 173160, 56134, 23392, 163435, 63325, 23213, 119969, 48279, 329, 3231,
    113796, 127994, 153572, 120472, 231408, 37599, 41169, 104782, 1657, 127405, 55793, 215152,
    85899, 183262, 54423, 127435, 41372, 50279, 104451, 131121, 112087, 76258, 263214, 159185,
    134163, 234982, 102434, 235769, 195359, 11391, 252783, 307473, 41110, 28130, 221780, 1202,
    249223, 99696, 89571, 88695, 52967, 188889, 247073, 165297, 247109, 191683, 11256, 11919,
    66626, 185709, 40514, 261493, 122249, 58814, 195498, 53496, 148173, 338084, 177130, 85981,
    105790, 90396, 106828, 112978, 315145, 303878, 99087, 289303, 127562, 55746, 1424, 143110,
    170391, 176833, 253179, 279306, 147837, 122882, 25586, 138849, 153779, 144919, 257609, 243778,
    222545, 235085, 39420, 39452, 58212, 237196, 242128, 35818, 215796, 81447, 58390, 32388,
    261922, 132442, 306222, 184268, 41825, 132052, 48778, 36387, 263379, 267510, 111288, 237977,
    279786, 223715, 176630, 153940, 35416, 209212, 29272, 307515, 123126, 170491, 39094, 170869,
    325568, 13911, 146052, 93373, 68318, 106697, 86478, 112933, 77771, 32568, 198096, 122818,
    220360, 159305, 89896, 49964, 181884, 67503, 103645, 115619, 276479, 268095, 70961, 336552,
    232221, 348493, 17502, 208376, 59674, 103207, 45014, 71435, 249864, 335689, 17565, 230180,
    320027, 342489, 259454, 312767, 306641, 276916, 228407, 232254, 298328, 172034, 124189,
    157943, 354903, 336571, 356487, 26576, 268557, 140761, 132934, 212775, 303722, 168484, 319113,
    308411, 74260, 205431, 97656, 184496, 342074, 20841, 20994, 329690, 357879, 264965, 184840,
    196915, 181093, 221741, 191231, 255952, 114037, 304925, 361087, 182967, 301645, 169897, 80191,
    256185, 136129]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [30937, 102356, 257013, 63204, 164276, 50219, 54894, 214830, 63160, 75820, 232495, 31014, 75733,
    82053, 170270, 9976, 131648, 63672, 30979, 54908, 23029, 246944, 63303, 127277, 80255, 75911,
    214894, 30026, 89318, 164634, 40853, 55008, 63683, 80757, 145701, 137265, 252991, 246913,
    75686, 88733, 54036, 29950, 185552, 235479, 117776, 316, 31099, 25085, 64196, 183191, 23732,
    55395, 246997, 34383, 166710, 267363, 42119, 24063, 186096, 9463, 222167, 63873, 55615,
    222217, 104475, 64100, 155301, 55370, 153306, 196216, 285196, 284197, 128291, 207441, 273001,
    278033, 173929, 42931, 111624, 77731, 171671, 68845, 30538, 300248, 198083, 3139, 216118,
    145585, 176744, 14187, 362559, 244696, 34614, 17508, 45106, 193568, 270678, 210459, 357416,
    157881, 331609, 72207, 288097, 288186, 204772, 168415, 292008, 163032, 317971, 88263, 62816,
    48020]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [102356, 257013, 54930, 63204, 52940, 54814, 170074, 30979, 214830, 80287, 83135, 54894, 31014,
    63303, 75733, 75911, 83293, 170102, 80434, 22810, 246913, 23029, 206992, 109706, 38188, 98495,
    112026, 252991, 63683, 29970, 55395, 102214, 40853, 232497, 9463, 214894, 31422, 143071,
    56144, 54036, 183191, 98460, 246944, 33728, 209112, 222024, 155301, 195257, 236095, 24464,
    177098, 34020, 186096, 145585, 80255, 35288, 34451, 28037, 103917, 55615, 37609, 222217,
    100820, 104661, 258557, 57188, 135017, 77015, 248946, 186000, 43805, 203149, 115183, 242367,
    66834, 273001, 58300, 58794, 131410, 278706, 135274, 215883, 211996, 173929, 35008, 42931,
    68289, 198083, 100094, 12919, 210150, 58650, 362559, 238828, 249790, 329469, 256634, 258135,
    193568, 337126, 210459, 195797, 331609, 232276, 193887, 204772, 317971, 234448, 202022, 27230,
    205565, 21774, 353676, 209778]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [30937, 27452, 102356, 54930, 164276, 50808, 9218, 83135, 75820, 54955, 82053, 63160, 9976,
    33656, 54908, 131652, 153151, 114059, 75733, 561, 22810, 246944, 285105, 170102, 63672,
    137265, 55008, 143071, 80796, 22680, 232497, 88733, 214894, 111858, 80757, 89318, 10857,
    185552, 29968, 246997, 195261, 222167, 63873, 129555, 10432, 64196, 104552, 183191, 155301,
    164634, 28206, 252991, 36008, 176673, 186096, 31099, 80751, 196606, 145701, 64100, 232971,
    153306, 166710, 57087, 258557, 121178, 183545, 173814, 135017, 13269, 128291, 207441, 242367,
    243559, 32003, 234959, 184241, 89804, 14679, 215883, 14784, 266137, 29286, 156648, 224385,
    90363, 30538, 261938, 198083, 135386, 14187, 34614, 196646, 186990, 45106, 222930, 157881,
    288097, 343016, 283539, 124517, 229349, 111773, 79995, 304724, 310705, 225589, 276100, 48020,
    142922]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [27452, 37825, 54930, 52940, 127116, 22577, 82053, 9218, 83135, 153151, 54955, 109605, 91434,
    131648, 63672, 75911, 33656, 9900, 89318, 22680, 114059, 31422, 55008, 23029, 170102, 137265,
    22810, 118884, 285105, 63683, 232497, 99647, 88733, 214894, 143071, 100941, 206992, 80757,
    10857, 111149, 30086, 29968, 98495, 246997, 112020, 246958, 33728, 119960, 129555, 100820,
    64100, 202240, 166772, 22689, 35288, 63873, 159335, 222024, 55788, 27885, 76363, 10432,
    155301, 236095, 232971, 242367, 145585, 80255, 34451, 28037, 56144, 103917, 155269, 86872,
    76227, 196606, 57087, 258557, 135017, 136726, 242718, 77017, 58081, 58300, 58794, 131410,
    184241, 135274, 215883, 226482, 266137, 29286, 156648, 115408, 35008, 90363, 100094, 58650,
    135386, 14187, 154753, 34614, 186990, 45106, 222930, 193568, 337126, 195797, 288097, 302887,
    283539, 322533, 229349, 111773, 79995, 36998, 274751, 27230, 52701, 142922]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [219404, 27452, 54793, 51, 30937, 34165, 33525, 22413, 75524, 54828, 52712, 9145, 248678, 63113,
    102356, 29846, 9218, 83135, 22680, 75820, 50219, 34760, 137149, 50808, 9349, 50777, 223,
    119989, 54955, 38336, 63160, 119876, 82222, 34217, 27746, 82053, 285105, 127982, 38294,
    196706, 75557, 114059, 88733, 222167, 9976, 120077, 63672, 232542, 9524, 63590, 134119,
    243006, 515, 146717, 80757, 56134, 30949, 54908, 214894, 131652, 561, 86805, 127227, 10196,
    87096, 64291, 129555, 240178, 104244, 114119, 9408, 111858, 136686, 113796, 10857, 35844,
    137265, 275758, 246997, 53992, 50279, 104451, 76649, 83379, 104273, 22914, 329, 63458, 127562,
    164661, 30144, 222221, 248907, 85899, 76134, 237730, 48464, 145701, 55463, 164634, 80253,
    55008, 226006, 267255, 89318, 127435, 111963, 55793, 1424, 86872, 10432, 104552, 76245, 23392,
    103418, 232143, 185142, 195261, 251532, 36008, 31099, 3231, 1668, 80772, 171016, 55771, 76258,
    28089, 225022, 238014, 12223, 28206, 57737, 143128, 102432, 75872, 77170, 321722, 55746, 1056,
    64178, 261697, 38621, 176445, 99726, 171037, 321795, 102796, 53054, 232585, 104979, 41521,
    247289, 247073, 101512, 54423, 247441, 134947, 263345, 135017, 253179, 251073, 198251, 143375,
    122249, 198265, 2909, 58449, 105458, 145997, 224097, 316353, 177134, 114813, 29286, 240860,
    165051, 85981, 43695, 77771, 15512, 14078, 22551, 84053, 80751, 63873, 1657, 159016, 99696,
    34294, 127460, 55895, 127709, 56078, 56185, 64100, 30345, 183202, 156017, 33897, 236829,
    161736, 2389, 92692, 165297, 166710, 236279, 247109, 85963, 11383, 190139, 181685, 34988,
    15200, 144524, 209273, 279306, 226851, 242718, 258765, 203682, 222412, 37398, 290595, 196828,
    235081, 138124, 4473, 186040, 155967, 93742, 58300, 176899, 32003, 216171, 210089, 166316,
    240430, 106210, 132442, 105487, 215883, 243901, 14732, 105499, 4727, 216205, 253426, 53496,
    130109, 68798, 13691, 177027, 14841, 209202, 132505, 221502, 307515, 339817, 51624, 305904,
    14948, 42896, 170869, 68289, 42960, 81009, 105790, 224385, 90363, 39633, 30538, 221632,
    261938, 29374, 102545, 216118, 85997, 57569, 135386, 160756, 227068, 327573, 307609, 342723,
    250363, 233245, 216470, 174035, 259118, 90596, 113168, 16613, 198676, 328020, 149169, 253994,
    334470, 300874, 317632, 182317, 34614, 232221, 208376, 103205, 186990, 248004, 45106, 88631,
    123771, 311656, 342489, 222930, 53635, 306641, 304323, 228407, 330665, 304341, 54715, 140620,
    150051, 298415, 152396, 157881, 220880, 288097, 298445, 288186, 220936, 343016, 283539,
    341356, 72567, 184492, 141878, 110745, 229349, 191144, 250651, 111773, 79995, 304724, 308411,
    74260, 282898, 20864, 278375, 310705, 21586, 339958, 181093, 324185, 304925, 301645]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [38268, 37834, 40259, 9130, 144231, 22382, 109522, 22390, 164276, 75733, 320525, 235479, 246944,
    10267, 252970, 85367, 111532, 1557, 23595, 221780, 23926, 54585, 34480, 64387, 66537, 114409,
    235769, 85535, 50226, 23813, 64196, 28217, 183601, 121136, 242287, 81447, 138611, 184268,
    156333, 156431, 171671, 237680, 186096, 331540, 6694, 259446, 299908, 343547, 230493, 288524,
    342173, 205431, 142458, 27360]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [38268, 54930, 22382, 22390, 235479, 49515, 120043, 232497, 37327, 99935, 246944, 63683, 22597,
    50226, 221780, 80796, 163435, 64387, 211732, 209159, 134161, 66012, 235769, 11919, 22689,
    104188, 23813, 64196, 188902, 28217, 250811, 258557, 183545, 234959, 89804, 184268, 14679,
    153940, 278013, 43655, 93373, 186096, 276479, 331540, 259454, 154787, 298261, 281945, 157943,
    205431, 27360, 142922, 230607]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [9069]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [9069]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [38268, 230814, 27452, 22413, 75524, 51, 248678, 34165, 75405, 63160, 63113, 54930, 9349,
    127116, 34760, 223, 50808, 49515, 54955, 9218, 82222, 91434, 22810, 83135, 153151, 99647,
    82053, 134119, 38336, 63672, 114059, 285105, 22551, 91596, 143071, 76305, 22680, 9524, 37327,
    196706, 109605, 63683, 33728, 22689, 246958, 30086, 99935, 64609, 1668, 137265, 55463, 246997,
    55008, 35288, 56144, 28089, 235741, 119533, 342881, 170102, 127982, 80796, 163435, 55551,
    232497, 214894, 80757, 129555, 100820, 87096, 195261, 258557, 36008, 109876, 9479, 63873,
    159335, 27885, 215152, 52967, 145701, 184597, 230646, 64100, 80518, 38797, 209159, 127647,
    102432, 166772, 63315, 80481, 127344, 3231, 41110, 28037, 104451, 164735, 104552, 196606,
    38466, 313360, 28206, 134161, 54423, 57087, 81299, 195359, 109843, 101205, 80253, 164661,
    76220, 28401, 111963, 171016, 50279, 99696, 85899, 89571, 56185, 302519, 188902, 12291,
    120959, 234982, 1975, 83831, 121515, 247156, 250810, 85963, 183545, 25498, 242367, 101726,
    266956, 132442, 41804, 53496, 177130, 84331, 176673, 185796, 302617, 80556, 1556, 127435,
    10267, 86872, 120431, 56078, 170391, 247073, 83770, 130418, 166710, 236279, 66012, 121493,
    191683, 11919, 128169, 11391, 163147, 147837, 242718, 77015, 144992, 153619, 207441, 185685,
    235081, 308851, 200768, 198251, 93742, 176899, 58794, 230085, 184241, 240430, 106210, 93844,
    58449, 105458, 224097, 89804, 83932, 66913, 41825, 159556, 138645, 216057, 93937, 196838,
    261510, 271204, 262343, 122389, 42639, 198296, 52850, 129664, 173557, 216205, 253426, 13691,
    128560, 41889, 266137, 29286, 156648, 175476, 89061, 84343, 115408, 215944, 287207, 86478,
    238317, 112933, 105790, 224385, 90363, 115547, 90396, 83998, 84406, 159305, 89896, 67474,
    58650, 103645, 121908, 135386, 276479, 14187, 254251, 350594, 267102, 196646, 186990, 95377,
    238953, 157449, 322940, 45106, 336295, 236390, 71552, 6683, 230180, 311656, 310792, 222930,
    259454, 154787, 308820, 298261, 304323, 26446, 298349, 124152, 132832, 265922, 354802, 26544,
    335720, 298415, 228539, 157881, 157943, 302887, 160240, 268593, 283539, 290329, 30688, 187341,
    7747, 72567, 141878, 191144, 108047, 111773, 79995, 329886, 74260, 349209, 318040, 282343,
    328970, 342074, 223325, 315978, 246462, 242601, 210566, 264965, 260586, 21586, 206167, 304925,
    129263, 262964, 301645, 230607]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [219404, 40264, 30937, 22382, 75579, 102356, 75820, 53942, 131652, 86805, 29846, 52940, 9976,
    119876, 88733, 561, 232542, 196732, 50219, 222167, 111858, 137226, 267255, 56134, 231408,
    235769, 104188, 127562, 89318, 113796, 64387, 164634, 252783, 27746, 22597, 329, 127405,
    221780, 1424, 129467, 143110, 88695, 76258, 185142, 173160, 64350, 188889, 92692, 165297,
    101512, 247109, 215796, 32003, 122249, 306222, 243901, 195498, 66977, 209202, 170869, 30538,
    57569, 71182, 59674, 103205, 249864, 123771, 208552, 343157, 26540, 240646, 135601, 250651,
    308411, 225589, 88315, 324185, 142864, 48020]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [219404, 40264, 37825, 22382, 75579, 54339, 222147, 52940, 22577, 53942, 29846, 131652, 196732,
    54980, 48240, 118884, 561, 38428, 137226, 56134, 55937, 104489, 162696, 9408, 119960, 89318,
    55788, 76363, 185142, 98495, 231408, 252783, 1657, 127562, 127405, 221780, 113796, 1424,
    76227, 143110, 56042, 111932, 188889, 236095, 155731, 122882, 227022, 215796, 215896, 114633,
    59035, 66977, 3012, 35416, 209202, 338084, 67201, 263455, 170869, 101845, 59674, 249864,
    357423, 195797, 323496, 135601, 46240, 250651, 324092, 308411, 276241, 181210, 52701, 47940,
    88315]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [9069]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [37825, 40264, 30929, 29828, 63088, 75579, 75687, 219436, 54339, 75768, 118884, 86805, 131652,
    50219, 561, 232143, 52940, 91605, 266912, 54980, 137226, 104489, 76649, 231408, 9408, 120541,
    38484, 55788, 143110, 55771, 162700, 86662, 64350, 10401, 188889, 87016, 119960, 22597, 1588,
    55639, 129467, 76134, 34480, 183018, 98495, 227022, 215896, 114633, 48784, 68734, 67201,
    263455, 66426, 259390, 301000, 217229, 195797, 168371, 324092, 329861, 272144, 151401, 47589,
    276241, 52701, 47940, 246799, 85291]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [38268, 22306, 52526, 40264, 22473, 170066, 75524, 164269, 52712, 150, 49515, 82222, 75768,
    54930, 52940, 50754, 161546, 29957, 169975, 30967, 22810, 83135, 22680, 222147, 48240, 134119,
    158920, 55074, 99647, 33728, 127283, 119960, 295, 22597, 102522, 214894, 35510, 143071,
    120035, 170102, 91567, 91442, 63576, 63751, 90959, 54980, 232497, 98460, 63325, 63390, 9408,
    35288, 185109, 63683, 265232, 162347, 163287, 35563, 120022, 120003, 145374, 38428, 50927,
    127539, 28037, 56144, 37609, 28401, 163433, 162696, 86969, 127574, 35706, 98495, 183851,
    235741, 9479, 159335, 38735, 10942, 265291, 342881, 9524, 80481, 215152, 91848, 85899, 28172,
    30086, 303605, 326482, 223608, 134103, 246958, 3231, 55788, 41372, 32177, 55662, 64751,
    145529, 236594, 35657, 31507, 129961, 23618, 88420, 76227, 56042, 82363, 52967, 35673, 28781,
    111932, 100815, 103917, 76325, 137321, 89571, 23129, 222024, 64525, 56125, 1556, 34294,
    222221, 41208, 34451, 80556, 51176, 56714, 185493, 232775, 289138, 127647, 137687, 11256,
    203339, 196966, 11359, 128169, 200861, 252783, 260868, 166772, 153572, 76837, 80658, 236095,
    134163, 147240, 12280, 131102, 297618, 12291, 261475, 57769, 234982, 53332, 43197, 48686,
    121515, 77411, 118056, 81337, 12009, 252852, 24073, 57188, 76033, 188889, 231408, 87016,
    120891, 56324, 236638, 81209, 143128, 91038, 173404, 83499, 68481, 13035, 13041, 65928, 80683,
    267439, 235045, 78175, 236876, 243498, 76724, 191683, 83831, 173488, 195359, 220116, 49939,
    258557, 143152, 185941, 185347, 121576, 66033, 42428, 104390, 101495, 13005, 88887, 43140,
    120693, 76708, 134968, 51772, 297321, 28964, 51436, 92169, 85938, 171253, 155761, 151993,
    162655, 236678, 133743, 56512, 56979, 30444, 121161, 92848, 176867, 308855, 242367, 58300,
    267568, 183297, 166796, 110189, 258817, 58483, 328078, 68011, 165641, 52844, 133805, 68345,
    39659, 89896, 181884, 82707, 164082, 303878, 101845, 165974, 77927, 215960, 181641, 271306,
    56878, 28526, 2050, 28237, 53119, 137698, 35770, 165004, 34973, 276368, 161656, 226798,
    163147, 39022, 249302, 226851, 242718, 286875, 25586, 231486, 138849, 183284, 235085, 138498,
    58212, 186060, 155965, 357036, 138535, 43487, 93138, 58794, 312674, 122302, 15413, 131410,
    68547, 57412, 90208, 93832, 170783, 279767, 297643, 89804, 156230, 66913, 162426, 243635,
    132052, 135274, 215883, 87289, 114633, 93952, 237977, 171432, 161772, 253244, 198296, 129664,
    13639, 170794, 129689, 290957, 249394, 119773, 66233, 90306, 12754, 24723, 278604, 266987,
    309727, 177098, 41922, 78632, 177130, 307515, 138739, 32524, 39094, 171641, 89061, 325568,
    272482, 192052, 272929, 162552, 110329, 112971, 253384, 90396, 81575, 106814, 122818, 100094,
    297520, 4786, 58650, 43068, 67540, 135386, 67580, 2664, 12556, 90126, 198187, 13155, 131395,
    31920, 58081, 138075, 144992, 163515, 263373, 12619, 147581, 37398, 237789, 24587, 152075,
    186027, 197016, 89787, 102230, 94166, 14466, 31993, 101726, 222577, 15432, 147989, 161749,
    177333, 171320, 93206, 267608, 138611, 3857, 260902, 114616, 216057, 196838, 42600, 301679,
    39544, 279786, 4713, 176630, 154380, 238129, 105553, 211996, 219879, 138300, 133779, 279847,
    35416, 24747, 145049, 156615, 29272, 13849, 24812, 35008, 243824, 51634, 68289, 86478, 172922,
    77771, 156514, 294749, 94069, 33822, 132169, 102545, 128628, 262725, 99793, 115619, 25972,
    247244, 186774, 103146, 193263, 95091, 305747, 304212, 335667, 290506, 309030]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [249801, 291786, 195729, 157419, 59652, 340376, 143579, 349465, 322940, 209627, 71435, 261572,
    6420, 301000, 355608, 359258, 272333, 328835, 6499, 224593, 315550, 140315, 149719, 325639,
    334056, 236390, 71552, 257198, 281842, 276784, 17565, 323308, 259454, 17636, 53635, 279441,
    154787, 223002, 268456, 26392, 259498, 350637, 160194, 167892, 129798, 130653, 84790, 303136,
    287955, 149911, 160236, 304341, 172034, 130147, 324332, 354415, 274952, 193733, 317151,
    254402, 183718, 217466, 30668, 217508, 18017, 172132, 140569, 284937, 132832, 195797, 288091,
    153044, 157943, 245003, 302858, 278228, 256680, 217648, 221705, 95682, 140719, 239242, 18151,
    95801, 270250, 84843, 168345, 306151, 305124, 146618, 140772, 302887, 132934, 237671, 289767,
    310062, 18317, 182493, 341365, 100208, 322541, 7625, 39880, 336578, 223040, 286123, 96276,
    18811, 18825, 356785, 236963, 338879, 72884, 198919, 214413, 7959, 315029, 153084, 245634,
    201427, 73008, 250413, 61119, 326844, 358040, 96554, 242492, 19107, 286982, 349690, 154959,
    280779, 199072, 168605, 332430, 282193, 289933, 351149, 321101, 349293, 141236, 314718,
    213046, 223129, 168775, 231281, 19511, 362665, 8669, 348900, 347030, 230379, 141349, 329605,
    293458, 141397, 320362, 172333, 359572, 352257, 347596, 298948, 8785, 284022, 182689, 125983,
    47289, 256831, 256833, 136445, 158798, 145358, 279574, 97376, 97397, 326889, 262207, 73722,
    293781, 332252, 206896, 355392, 351573, 224746, 187907, 191073, 319737, 141878, 304666, 81990,
    318008, 213287, 300071, 107939, 180353, 269589, 313152, 255341, 262894, 202000, 205431, 97656,
    348432, 234510, 264788, 74336, 194639, 108240, 110843, 328970, 342074, 20994, 329690, 246414,
    250153, 266588, 175083, 272144, 352005, 261201, 223325, 338526, 225562, 328522, 218980, 47517,
    246462, 250700, 224759, 108645, 62695, 239976, 142353, 308495, 113500, 362678, 172574, 126414,
    292836, 108810, 74716, 137112, 357794, 332300, 344964, 331183, 117546, 229785, 266701, 194849,
    279260, 74818, 21766, 206167, 97958, 327290, 313326, 255859, 277883, 109123, 353676, 219240,
    80082, 255952, 219253, 188462, 286811, 299330, 98075, 52701, 88315, 181263, 195146, 21956,
    263138, 144112, 358386, 347624, 33487, 360069, 136868, 310851, 310876, 129319, 205633, 75326,
    142961, 117738, 357830, 275689, 297551, 314934, 184569, 325704, 234789, 169889, 339778,
    234812, 230603, 256185, 136129]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [88360, 40280, 9084, 51, 257013, 91392, 29846, 230814, 37825, 54814, 63117, 9122, 22577, 127116,
    85347, 119814, 22382, 75911, 242927, 31422, 137226, 127188, 275254, 246970, 143024, 235953,
    196704, 109549, 120151, 120104, 28089, 99935, 103486, 231183, 170030, 260704, 55463, 64421,
    314635, 119533, 101398, 38188, 80434, 22894, 257057, 223539, 80255, 23213, 131701, 329,
    219481, 226159, 1202, 41184, 100965, 40492, 165460, 38750, 120197, 1657, 41110, 127405,
    155269, 23844, 82234, 121478, 11391, 28355, 10267, 219624, 120431, 1078, 104543, 188672,
    23158, 207383, 147075, 84125, 247109, 54423, 261879, 104661, 127810, 11966, 104782, 64282,
    100820, 1424, 55999, 127994, 2154, 100870, 88674, 236843, 266412, 147458, 24464, 101197,
    11285, 307473, 66626, 77017, 93692, 188828, 243779, 232856, 215796, 58390, 195498, 78611,
    175821, 84312, 181615, 13911, 190365, 166606, 206411, 4240, 49964, 210150, 104946, 221780,
    109706, 143110, 170391, 115035, 138427, 135017, 94152, 252363, 163568, 147388, 66712, 3576,
    248964, 252914, 119164, 203149, 222545, 66825, 40515, 39452, 216157, 122249, 58814, 148015,
    52009, 236323, 83932, 138224, 42535, 58966, 198008, 59006, 335490, 243819, 59035, 173530,
    25733, 226482, 89817, 90298, 52079, 67114, 263477, 24139, 34020, 68259, 175673, 173949, 38142,
    290169, 256376, 77689, 85981, 115435, 287207, 166617, 13993, 68378, 68414, 166643, 43021,
    181851, 4264, 198141, 201494, 114977, 48947, 99087, 25024, 99097, 188838, 356463, 359516,
    283195, 154753, 347252, 99285, 59674, 350470, 95337, 228138, 291847, 313448, 140267, 123917,
    168041, 357847, 331609, 193887, 339911, 174548, 272748, 275517, 46129, 245232, 262834, 187277,
    344824, 330092, 326473, 235391, 330124, 126214, 188090, 308411, 202022, 202423, 33388, 191542,
    135884, 266605, 142301, 49294, 47545, 242601, 88214, 113479, 27230, 52432, 200707, 349100,
    305205, 109052, 205565, 333230, 248534, 142706, 188421, 182944, 205615, 75215, 200099, 133551,
    22081, 355977]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [37296, 54792, 214810, 146640, 54968, 22390, 54866, 54894, 214830, 80287, 30979, 249198, 203534,
    129935, 89233, 399, 129433, 302014, 275754, 27527, 40853, 9917, 127201, 55746, 55431, 29970,
    173160, 65543, 33611, 184651, 76494, 112026, 246913, 75638, 88735, 258501, 53942, 312654,
    89904, 10420, 129983, 261604, 27608, 9444, 242885, 38588, 120285, 64609, 165297, 316999,
    188740, 165052, 221506, 198096, 48279, 38412, 82311, 101081, 38705, 155467, 104429, 41245,
    99696, 159185, 3388, 308624, 13192, 43805, 303134, 115183, 39420, 66842, 257876, 273001,
    128312, 4554, 216178, 58479, 28306, 25707, 111288, 53494, 177050, 215595, 13875, 317286,
    303650, 105790, 300248, 243755, 114996, 324677, 268095, 6221, 103207, 210459, 140761, 353806,
    349183, 128920, 317971, 20630, 304809, 21074, 74490, 357652, 354718, 345415, 250737, 246729,
    274449, 221344, 182967, 301645]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [27469, 37296, 54792, 146640, 40825, 136147, 30979, 80287, 219436, 257560, 152983, 203534,
    89233, 22689, 224038, 267260, 91596, 146749, 54894, 119921, 127201, 129935, 9444, 151913,
    75638, 399, 48279, 9858, 160942, 251586, 246913, 118884, 33611, 55937, 246997, 316177, 65543,
    40853, 222, 9465, 89904, 155174, 89997, 31039, 103384, 75700, 111539, 130297, 82373, 184651,
    137265, 129983, 248688, 137351, 109790, 33947, 202507, 104735, 188740, 88735, 63718, 82311,
    164661, 41245, 52986, 64402, 202240, 64609, 211805, 127799, 275353, 57996, 43805, 227008,
    106066, 122424, 215595, 173929, 315152, 225927, 165052, 166498, 270139, 285219, 231244,
    300248, 243755, 30316, 68907, 43087, 210459, 168148, 132880, 306698, 317971, 345532, 274751,
    342638, 357652, 345415, 130220, 337417, 199902, 52476, 297356, 246729, 308562, 30909, 40759,
    301645, 48133, 221410]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [75405, 34165, 214810, 54968, 34760, 9349, 22689, 153151, 249198, 9218, 54339, 285105, 114059,
    91596, 146749, 399, 100941, 281740, 160942, 113756, 91434, 118884, 53942, 127201, 302014,
    246997, 27527, 55008, 33611, 109605, 75638, 98439, 9465, 258501, 9900, 9917, 312654, 55937,
    266912, 117880, 55431, 137265, 29968, 23198, 112020, 261604, 38380, 9446, 76363, 99696, 64100,
    202240, 12304, 82053, 38412, 105087, 38588, 164661, 129555, 99624, 104489, 1505, 64609,
    316999, 243155, 303134, 165052, 48279, 101081, 38705, 10420, 155467, 76220, 10027, 55793,
    80518, 256910, 3388, 279306, 128285, 128312, 4554, 216178, 223692, 28306, 25707, 111288,
    68695, 53496, 222326, 165781, 29286, 13875, 287362, 285219, 303650, 90363, 104033, 77813,
    114996, 268095, 186990, 45106, 45553, 149980, 7242, 283474, 217776, 36998, 274751, 208874,
    357652, 354718, 264965, 199902, 221247, 327073, 182923, 274449, 48133]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [27469, 75405, 37296, 214810, 40825, 80540, 153151, 249198, 257560, 54339, 22689, 219436,
    267260, 281740, 119921, 146749, 91434, 9218, 89233, 230629, 27527, 9444, 91596, 109605,
    302014, 246997, 118884, 312654, 171016, 113756, 75638, 9465, 258501, 98479, 55937, 160942,
    117880, 89997, 120281, 137265, 112020, 63718, 164661, 76363, 1505, 82373, 76649, 64609,
    129983, 251586, 41628, 65543, 236015, 188740, 89872, 111539, 104519, 202240, 80518, 316177,
    256910, 3388, 2427, 181421, 207134, 127799, 33947, 243155, 177268, 128285, 303134, 227008,
    106066, 58286, 250479, 223692, 284430, 101793, 25699, 36415, 111288, 4193, 215595, 12810,
    203452, 29286, 225927, 287362, 285219, 90363, 77813, 313648, 336948, 358000, 45557, 149980,
    7242, 283474, 132880, 160261, 310839, 36998, 274751, 208874, 199902, 213628, 182923, 229848,
    30909, 48133]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [88360, 40280, 51, 27469, 257013, 91392, 22431, 29846, 37296, 37277, 37825, 54814, 63117, 9122,
    257560, 40825, 89210, 127116, 22577, 219436, 136147, 249172, 152983, 40893, 31039, 22382,
    33647, 89233, 22689, 23213, 242927, 75638, 119921, 75700, 231706, 9444, 275254, 151913,
    143024, 170016, 146749, 267260, 91596, 63718, 101398, 246997, 98429, 120104, 230629, 160942,
    329, 130297, 137265, 28089, 316177, 251586, 111539, 55937, 22894, 267335, 184890, 202240,
    314635, 1202, 266912, 257057, 64133, 23179, 129481, 40492, 129983, 131701, 109576, 9465,
    120151, 231183, 252676, 41184, 76825, 23158, 155174, 89997, 41628, 104735, 1372, 1424, 41245,
    247056, 80796, 104543, 104552, 49910, 219990, 84125, 121327, 87058, 43207, 316380, 127799,
    33947, 127188, 164661, 155269, 80419, 38750, 82234, 147073, 24464, 173779, 65543, 24542,
    275353, 307473, 66626, 215796, 58286, 250479, 176899, 4193, 89165, 127405, 104946, 221780,
    100820, 109706, 129467, 143110, 248709, 37962, 82373, 30213, 2427, 308645, 170648, 162536,
    11285, 202507, 11966, 162752, 144960, 215732, 57262, 77017, 93692, 128285, 66712, 122141,
    66729, 252914, 243779, 159484, 227008, 40515, 106066, 84217, 226897, 250525, 181593, 135229,
    122249, 226438, 58829, 14666, 148015, 224889, 175737, 115310, 209329, 42535, 198008, 59006,
    335490, 78410, 130126, 67148, 24139, 192222, 188740, 175673, 12810, 29286, 225927, 173949,
    256376, 166498, 166515, 270139, 67309, 287362, 32586, 206415, 4264, 100003, 347647, 289303,
    25024, 30316, 57623, 99097, 188838, 166678, 43087, 283195, 267113, 99285, 59674, 350470,
    140267, 187073, 45557, 322366, 174400, 17869, 7242, 7321, 212672, 168041, 331609, 132880,
    290254, 321774, 174579, 46129, 245232, 60130, 308340, 151177, 326942, 296160, 188090, 341985,
    180405, 314971, 356727, 274751, 142301, 49294, 88203, 342638, 342668, 337417, 199902, 297356,
    142706, 221262, 235456, 30909, 353287, 75215, 200099, 133551, 40759, 48133, 221410]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [54377, 50680, 224038, 30979, 158866, 1121, 34209, 54894, 40853, 129935, 127201, 252294, 303595,
    63191, 9858, 137226, 80434, 88432, 127085, 203534, 235953, 226159, 99935, 119533, 11391,
    80255, 103384, 82311, 266027, 184651, 64609, 137351, 201634, 88735, 100847, 260704, 41110,
    131129, 52986, 23481, 64042, 145508, 30266, 57996, 144711, 163568, 147567, 119164, 92386,
    144792, 112757, 67114, 165027, 84312, 226691, 34402, 77689, 49964, 198141, 210150, 99087,
    243759, 204402, 242601, 223510, 126638, 52432, 349100, 74810, 246691, 256023]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [221775, 9083, 50680, 40865, 30979, 27597, 224038, 158866, 252294, 129935, 83163, 127201, 91353,
    54894, 63191, 1121, 80540, 75720, 64042, 103384, 100847, 82311, 51305, 266027, 317101, 88735,
    181297, 80394, 170987, 1505, 145508, 302236, 137351, 201634, 30266, 32279, 57996, 144711,
    77038, 119164, 15395, 112757, 165027, 123108, 226691, 34402, 152287, 115497, 204402, 194792,
    246691, 265151]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [54377, 75405, 85347, 153151, 230814, 249190, 91434, 119814, 80540, 113756, 137226, 246970,
    76649, 302236, 235953, 226159, 56185, 99935, 80438, 54339, 181297, 98479, 1505, 117880,
    119533, 181421, 56759, 114244, 127810, 236015, 201634, 11391, 260704, 51664, 104519, 120431,
    64609, 256910, 53388, 163568, 232856, 232746, 25699, 67114, 173222, 78652, 203452, 77689,
    290921, 132572, 39633, 49964, 210150, 99087, 358000, 347248, 149980, 191067, 330092, 126237,
    36998, 33388, 208874, 242601, 353227, 223510, 313704, 213628, 181210, 169819, 256023, 354760,
    188490, 62956]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [9083, 34162, 75405, 50680, 153151, 158866, 55929, 38307, 76649, 91434, 185070, 137226, 303595,
    80540, 64042, 99935, 201634, 11391, 28026, 37857, 11043, 82311, 226159, 41110, 266027, 1505,
    117880, 56185, 119533, 114244, 145590, 181297, 170083, 98479, 80305, 51664, 170987, 104519,
    1588, 37945, 23481, 302236, 243292, 224437, 39341, 53388, 341800, 39347, 32279, 57996, 144711,
    77038, 92386, 144792, 67959, 165724, 165027, 78652, 29330, 39633, 49964, 210150, 243755,
    204402, 274647, 74014, 36998, 33388, 208874, 52432, 199849, 345577, 181210, 188490, 62956]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [88360, 51, 75405, 54377, 91392, 230814, 75579, 37825, 27452, 219436, 63117, 214810, 22577,
    127116, 34760, 75687, 80540, 85347, 54339, 153151, 119814, 114059, 27527, 249198, 9218, 98439,
    22689, 222118, 113812, 91596, 91434, 109605, 37327, 91605, 63672, 312654, 113756, 9424, 22551,
    33611, 285105, 137226, 261604, 82053, 9446, 55463, 155301, 23198, 51664, 137265, 246997,
    99935, 118884, 38412, 10420, 263193, 28089, 64421, 119533, 302014, 101398, 171016, 155063,
    223539, 75638, 258501, 55937, 76363, 99696, 56185, 120281, 3388, 41628, 165328, 51087, 105087,
    164661, 23844, 104489, 100870, 196606, 202240, 316177, 317409, 191598, 147073, 12304, 171274,
    64972, 181527, 219483, 104782, 226159, 38705, 38484, 24277, 10267, 56078, 76649, 175562,
    80518, 207383, 257579, 256910, 120923, 145864, 247156, 127808, 236015, 11391, 48281, 63873,
    100820, 183525, 86872, 80419, 120431, 80796, 87096, 82234, 88674, 127615, 271119, 323027,
    313360, 181421, 155731, 236279, 51467, 11966, 137567, 119595, 87255, 77017, 303134, 237955,
    306013, 224097, 42535, 52850, 123136, 175476, 206411, 138323, 89872, 28355, 260704, 100856,
    76220, 50279, 104451, 164735, 143110, 65304, 236843, 41613, 159213, 147458, 54423, 236227,
    232026, 11285, 250810, 33947, 144960, 13149, 226760, 164044, 25498, 207251, 197987, 128285,
    14356, 85461, 119160, 36290, 118205, 227008, 66856, 213798, 198251, 176899, 216178, 262581,
    232746, 223692, 238115, 54479, 152149, 43496, 67932, 83932, 41804, 101793, 41825, 93937,
    262343, 68625, 138688, 122389, 195485, 114654, 48784, 132494, 42639, 165747, 53494, 89817,
    222326, 42763, 66276, 13823, 176666, 84312, 203452, 29286, 263455, 84343, 256376, 77689,
    13920, 287362, 287207, 285219, 303650, 166617, 90363, 84406, 14052, 104033, 77813, 302617,
    201494, 114977, 203721, 210150, 67564, 276479, 256562, 345667, 154753, 287171, 95292, 331551,
    99285, 342477, 59771, 140267, 228210, 321865, 6683, 230180, 162982, 71710, 26446, 149980,
    7242, 146428, 168041, 72055, 72080, 331609, 324534, 179135, 329073, 191067, 108047, 324092,
    108138, 199430, 311070, 310839, 36998, 21037, 108413, 329861, 180632, 274751, 241950, 131316,
    74454, 21205, 208874, 49286, 242601, 210566, 176165, 47589, 358075, 221247, 276241, 300096,
    182923, 181210, 47940, 202141, 342688, 355294, 362700, 256023, 169827, 30909, 195133, 246799,
    360047, 358957, 40220, 205615]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [40280, 9084, 34165, 29846, 248678, 54955, 27563, 9349, 54968, 31422, 22382, 146749, 241048,
    76080, 109549, 55008, 230629, 11032, 196706, 80757, 22894, 27885, 214092, 38380, 127188,
    160942, 129555, 99624, 55431, 100366, 261879, 165460, 1657, 127405, 104946, 221780, 10027,
    1424, 41184, 170391, 10091, 214248, 316999, 101197, 85963, 203877, 135024, 147388, 66714,
    207455, 122249, 263379, 14716, 231821, 90298, 92449, 4240, 226960, 67474, 4264, 59674, 135594,
    298349, 193795, 160240, 217776, 290329, 72567, 345527, 308411, 135884, 188345, 256012, 336093,
    274449]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [40280, 9084, 27469, 29846, 248678, 37296, 257560, 31422, 181297, 146749, 22382, 54968, 267260,
    143024, 9465, 275254, 230629, 241048, 136147, 98479, 63718, 9983, 196706, 22894, 84125,
    165460, 120104, 104946, 160942, 41184, 314635, 251586, 261879, 235953, 23213, 53978, 1657,
    221780, 1424, 2154, 104543, 76134, 170391, 86662, 38188, 100366, 224437, 24464, 101197, 53388,
    307473, 66626, 203877, 66714, 215796, 58286, 122249, 58966, 230105, 225927, 156444, 4264,
    336948, 59674, 135594, 258269, 193795, 272717, 132880, 74198, 308411, 202020, 135884, 47558,
    151476, 201225, 256012, 318862, 335160]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [34165, 9084, 27461, 63088, 29828, 248678, 223, 63160, 54955, 83100, 55008, 181297, 146745,
    136147, 230629, 146855, 54968, 76305, 111149, 76080, 196706, 27885, 104552, 165460, 127188,
    127344, 87369, 99624, 170391, 164650, 86662, 219541, 214092, 64350, 101197, 56588, 235953,
    38380, 75872, 10175, 129467, 76134, 55431, 40420, 10530, 122038, 207455, 271204, 14716,
    231821, 270327, 226960, 67474, 95377, 346916, 210440, 308820, 298349, 354802, 45878, 160240,
    217776, 290329, 74211, 108345, 354233, 248578, 274449]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [9065]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [40280, 75405, 257012, 230814, 27469, 37825, 54377, 100632, 91392, 22429, 82076, 37277, 75579,
    63117, 37300, 22382, 153151, 249198, 113756, 257560, 136147, 127116, 80540, 9289, 22577,
    40893, 75687, 249172, 54339, 113812, 219436, 143024, 119814, 251517, 53978, 22689, 109605,
    101398, 22750, 137226, 232513, 91434, 9465, 91596, 170016, 275254, 267260, 63718, 9424,
    185070, 222118, 9718, 131346, 183161, 55937, 22894, 155137, 119921, 75638, 181297, 170083,
    146749, 230629, 247056, 56185, 133979, 76363, 272800, 161050, 31503, 127188, 98479, 56230,
    41184, 117880, 137265, 305888, 246997, 80438, 1372, 10267, 120431, 104552, 249205, 10507,
    23213, 55050, 137203, 252676, 63873, 104946, 28419, 41241, 129467, 82234, 201540, 323354,
    99935, 316177, 251586, 48281, 118884, 9983, 38366, 28355, 160942, 155269, 76220, 221780,
    80419, 1272, 257057, 1505, 76649, 120281, 146855, 64722, 100366, 41628, 85601, 111539, 134576,
    226159, 51664, 80796, 104543, 164650, 249254, 119533, 147073, 249331, 87058, 114244, 236015,
    173833, 1378, 1588, 28058, 109706, 11105, 170515, 127385, 64133, 144866, 12160, 82405, 252428,
    82430, 262297, 266707, 173214, 51784, 57800, 243471, 76965, 284413, 11285, 53388, 11391,
    33984, 14503, 215796, 176899, 58829, 224889, 262581, 232746, 175737, 41804, 111288, 173530,
    78652, 166515, 290921, 90363, 39633, 206415, 15120, 49964, 145590, 48947, 57623, 37327, 88876,
    104519, 164661, 127405, 10241, 100820, 81040, 28745, 170314, 164735, 87096, 30055, 202240,
    155731, 54431, 224868, 90074, 171237, 56381, 247404, 92796, 86084, 224437, 24464, 250810,
    33947, 307473, 144960, 181546, 57241, 207251, 135174, 112443, 197987, 77017, 66714, 122141,
    66781, 119160, 260770, 226897, 213798, 128312, 198251, 58286, 250525, 110076, 14562, 256323,
    57357, 43841, 238115, 54479, 42535, 67959, 265400, 326531, 25699, 230105, 135293, 253416,
    287272, 161777, 135300, 78470, 226482, 4123, 222326, 42782, 4189, 127914, 78600, 173222,
    123108, 12810, 203452, 29286, 240860, 225927, 42896, 156444, 242048, 270139, 287362, 89165,
    137012, 132572, 166624, 68378, 161341, 40550, 85997, 4264, 210150, 112500, 324677, 118485,
    95046, 313648, 345667, 358000, 99285, 59674, 270538, 187073, 71710, 210477, 45557, 123992,
    149980, 135594, 7242, 146428, 168041, 272717, 331609, 46129, 212798, 288222, 361531, 254857,
    52326, 264436, 313129, 323908, 254944, 46760, 19550, 266294, 314244, 284032, 97136, 191028,
    279093, 357618, 126059, 126071, 191067, 330092, 235391, 340611, 126237, 36945, 202020, 36998,
    33388, 282422, 234608, 274751, 142301, 208874, 47558, 176165, 353227, 319812, 199849, 199902,
    109052, 213628, 347944, 182923, 181210, 229880, 169819, 256023, 354760, 30909, 62956, 169924,
    48133, 103737, 221410]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [88360, 214810, 29846, 54814, 31039, 85347, 246970, 258501, 22551, 55463, 9444, 33611, 235953,
    28026, 171016, 1424, 23296, 223539, 314635, 84125, 41613, 147458, 171274, 127808, 82053,
    120104, 80305, 82373, 3388, 181421, 236279, 51467, 341800, 163568, 284430, 101793, 198008,
    36415, 188740, 287207, 235727, 15084, 99097, 350470, 286948, 283474, 324530, 329073, 282336,
    49294, 358075, 281629, 205615]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [88360, 34162, 9083, 9122, 83087, 29846, 89210, 54814, 40825, 89233, 55929, 31039, 9444, 104451,
    201634, 33647, 75656, 11043, 260705, 1424, 266027, 232152, 314635, 40420, 285096, 84125,
    129620, 104151, 28026, 80305, 82373, 30213, 3393, 56759, 341800, 162752, 148015, 115310,
    198008, 188740, 242045, 29330, 43087, 204402, 271576, 267113, 273516, 350470, 338771, 286948,
    296160, 282336, 49294, 88203]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [9065]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [9065]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,7,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,5,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,7,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,5,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,3,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,3,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,1,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,3,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,1,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,1,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,7,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,5,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,7,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,5,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,3,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,3,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,1,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,3,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,1,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,1,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,-1,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,-3,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,-1,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,-3,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,-1,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,-5,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (3,0,1) (7,-7,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,-5,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (3,0,1) (5,-7,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,-3,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,-1,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,-3,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-1,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-3,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-1,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,-5,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (3,0,1) (3,-7,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-5,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-7,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-3,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (3,0,1) (1,-1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,7,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,5,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (3,0,1) (-3,7,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (3,0,1) (-3,5,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,3,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,3,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,1,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (3,0,1) (-3,3,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (3,0,1) (-3,1,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,1,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (3,0,1) (-5,7,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (3,0,1) (-5,5,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (3,0,1) (-7,7,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (3,0,1) (-7,5,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (3,0,1) (-3,3,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (3,0,1) (-5,3,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (3,0,1) (-5,1,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (3,0,1) (-7,3,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (3,0,1) (-7,1,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (3,0,1) (-3,1,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,-1,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,-3,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (3,0,1) (-3,-1,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (3,0,1) (-3,-3,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,-1,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,-5,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,-7,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (3,0,1) (-3,-5,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (3,0,1) (-3,-7,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,-3,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (3,0,1) (-5,-1,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (3,0,1) (-5,-3,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (3,0,1) (-7,-1,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (3,0,1) (-7,-3,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (3,0,1) (-3,-1,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (3,0,1) (-5,-5,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (3,0,1) (-5,-7,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (3,0,1) (-7,-5,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (3,0,1) (-7,-7,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (3,0,1) (-3,-3,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,-1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (3,0,1) (0,0,1) (1,1,0) R06.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (3,0,1) (0,0,1) (1,1,0) R06.union 0 :=
  done0

end Sun273568.Quad.Geo6.R06.PosZ

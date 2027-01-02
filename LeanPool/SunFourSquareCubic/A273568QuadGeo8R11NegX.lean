/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R11Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R11.NegX
/-- Packed bitset 0 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask0 : Nat := sunMask% [
  "f4f0f059f1ff55f5f5c0f4f0eafaffc5fff648f0f144f6ff44f4f479fbf1ffffff48fff442f2ff55f5f548",
  "faf062f2f258f0f06af2f262f2f241f0f0cff8f0fff6f1dffdfdeafafaff6f1f120f0fcecfcfc64f4ffbbf",
  "bf830f0ffa8f0f464f4f464f4f333f3f82cf0f424fff82ff2f97df1fffffff222f2f3aff6f0a2f0f226fff",
  "931fff820f1f2f0f0fcecfff333f3ff040406f222fcccccec02440eaaaafc300046a66a344446f544474f5",
  "ddf5404800e14ff042f2ff55911f408f006f322a5880304820026667664000f0c2025f4f1200fccdfc6222",
  "22fa541082f01fd7d555a21470aabaffcf5f54ea3273c65454dfddddb39911825a90c25ff082fa1fb7bb33",
  "e6f676a2b2f29a1038ea3012e676769311f1g12/cedcffb23233f2410002000f464444820440afbaaf8308",
  "054a40f3667666f645c43319f102f800424fff1ef20f3fbb3f0282002322275a00200a24022222f6f644f4",
  "c6665c0f0202ceccfcaaaaeafff5755f55ff5f5555df5555g12/5f5555ff5575dfddfd7f5d55ffffff5f5f",
  "f55ff75f7ff7f7dfd755ffffff5f55f55f75d7ffffff5f57f5ffffff5f5755dfddff7f7777ffffff59111f",
  "4d4555ce0541eaabffc90185ffffff6e67674c4d4f7ddd556e6f6748cff14af30f5d991148c309fbbbbbfa",
  "f3234c21076a2323480ff1ce4557cf2301cccdff7b3b33f17f11f11f1ff55f55f11f51fbbfbff11f15fbff",
  "11fffffff55f5df11f11f15f11f15ff7f3ff1ff59ff1ffff55f77f77ff1f31f93f53f33f33f99ff9f35f15",
  "ff1f11fddffdf73f33f37333f3733ff77777f3377bfbbbfff3333g20/77f7ffb7b33f37ff3f3f33ff7b333",
  "fffffffbbbbffffffffb3333ff3337f333fff33333ff3f37fffffff33333fff1119ff99f7ff5559ff553bf",
  "fbbffff1155ff3315ff5557ff7773ff91fffff335ffff11ff37f1ff1111ff3113ff3b31ff1311ff113ffff",
  "ff1ff1f1dfff111ff711dffdfd3ff333f1610021000fc5444481f440abfaef910004490005ffffffcdcccf",
  "777f7733eaa64d4ff003f2ff5591110f920033222219012209200223f2221131f1cfccde0f0f20ddddfd23",
  "2222f0c080ffffff44f444800440ffffffcfeccd480001444444cdcccdf1f91f004a14604ff002f20fffff",
  "ff808240323f225824200820f22222264800f0920f145f464cdcccfc322222f0f00411151f544444900440",
  "bbbbbf911044faaaeb544f44554444331911f04900504fffb2f20f77f77755ce6cbaaafa190020182f02ff",
  "ffff1400f09200301f1600dccffe3a2222ffffffc4f4ffeff6f6c0f4f2ebfafffff0f4ffffffccfcfcc4f6",
  "f4f3f9f1c4fcf4e0fff0e2f2ffffffffcff2f0e2f2f2ffffffc8f6f2eff2f2c8f8fcffffffcff2f0cefcfc",
  "eafefaf362a282000f45444480044fabaaaf83240449f02144446445f544ffffff084802404ff006f20f1f",
  "9ff100c221baaabafaaeba082002222222ffffff8200100f0a08ffffff222f22f4c44400000f54c6448104",
  "48aafaafffffff582021444444c44445337b33226a22404fff12f24f9f9999c88a982a2f2218c02488a88a",
  "a22232ffffff8200102f0200ccccfdf22222fa4f0f8a8fafceefcf8a6f4feaafag14/e4f4f4e4f4fffffff",
  "fa4f0f4e4fff0eff0f5f9f1f2aaf2f2a6f2fff0f2f0a2f4faaafaf2a2g15/decffffe6f6ff44000ffffff4",
  "f4444888cc8aaaabf810a244800014c4445c4f444f999998ac889414ff202f2ff55d75544c6442a2232fff",
  "fff1820822222220000f08304142f2a22cccffc236a22f1531100020f4ff444818440ffffff81000f4c000",
  "1f4554f44f644b99bd9ffffff404ff08aff0f37b333848208222622f888a808200a3a2a2222f2f29ac8f88",
  "f8a98cdccfeaaaaaaff460093111fc454448004c4bfaaafa181f4c80001c44444e6666fffffff806900c04",
  "ff082ff0f95f1118fa300a222229f0020cc6002a6232f80f0f2f3f911cf8e88cfccfcf22af2f8c889444f4",
  "fcccccc8004c0baaaef8f888cc98a8fc5c444446444755d55284880c8fff002f20f9dd99bffffff226f221",
  "800f01828022f33f20040f0a200101f5311fffffff22f22f26322f51f3fc4c564a0f560aaabaf8309f4482",
  "121e6776644456475dd75004920cfcff8g12/00c3a02a2322591139ffffff2ff3720001f08f01322f332fc",
  "ecdfc32ff23fae888080f4f4fc44faa0640faaaaff900045f9f116c54f44c4444391f11f85c0048fff00af",
  "20fffffff0896006e66f61c182f08202a2a22225911f18a0010ff6200fdccfc2a2322fffffff0003ff4447",
  "4f0067ffaaabffffffffa2233ffc474f44474f119f1ff4930f04ff0fafbbff5f531f5c674fa2232fffffff",
  "c6f32fe6776f000faf20030fffab0fccffdfaaabaf455f400100f45ff54ffffffeabaaf931195f81045f45",
  "f47c45444ffffff005a0cfffffffafa8f37bb3700920422322658902f0c3f066e77663ff1f58214144f564",
  "4ccdcfc2a3a26ffcf0d0f00cfcfcccdaff645affabfffffff4f0005ef7667cf44453f3f153f6a27cfdffd0",
  "ff20f1f911fff92052f2227ffffff0f60f7ff2a270f00f5cf4455ffffffcfccfd2f2227f2400040000f444",
  "444e11448eefaafffffffd8020144fc47446444775f55444804404ff042f32f559d1fffffffeaaaab58002",
  "04820026222224c4ff4c210904f0201ecccff622222f24010a2f22f464444820440aeaaff8300044a01094",
  "64444ceccdc33b9f1ffffff425ff402f20f77f333228220222622ffffff1e218222af720200f08b40104f0",
  "200eecffc222222g288/"]

/-- Packed bitset 1 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask1 : Nat := sunMask% [
  "f0f0f051f1ff55f5f5c0f4f0eafaffc1fff448f0f144f4ff44f4f471f9f1ffffff40fff042f2ff55f1f140",
  "f2f062f2f258f0f06af2f262f2f240f0f0cff0f0fff2f0ddfdfdeafafaff4f0f020f0fcecfcfc64f4fbbbf",
  "bf830f0ffa0f0f464f4f464f4f331f1f024f0f424fff02ff0f179f1fffffff222f2f1aff2f0a2f0f222fff",
  "131fff820f1f0f0f0fcecfff333f3ff040006f222fccccccc00440eaaaafc100046a222344444f44444475",
  "5d55404800404ff042f2ff55911f408f006f22225800204820026666664000f0c2001f4f0200ccccfc6222",
  "22f2501082f01fd75555821450aababfc75f54ea3233c65454dfddddb31911825810c25ff082f21fb7b333",
  "e6f676a232329a10308a3012e676769311f1g12/cedcfca23232f2400002000f464444820440aaaaaf8300",
  "044a00f1666666f644443319f102f800424fff02f20f37b3330282002222221a00200a20022222f2f644f4",
  "c644540f0200ceccfcaaaaaaff55555f555f5f5555df5555g12/5f55555f5555dfdddd7f5d55ffffff5f5f",
  "f55ff75f7ff7775fd755ffffff5f55755f7557ffffff5f55f5ffffff5f5755dfddfd7f7777ffffff59111f",
  "4c4545c80541eaabafc90105ffffff6e67674c45457d5d556e6f67484ff14af30f5d9111488301fbbbbb7a",
  "f3234821036a2323480ff1ce45554f0301cccdfd7b3333f15f11f11f1ff55f55f11f51fbbfbff11f15f9ff",
  "11fffffff55f55f11f11f15f11f15ff1f3ff1ff59ff1f5df55f77f77f91f31f93f13f33f33f99ff9f31f11",
  "ff1f11fddffdf33f33f37333f3333ff77777f33773fbbbbff33337g19/77f77f37b33f37ff3f3f33ff7b33",
  "3fffffffbbbbbfffffffb3333f33333f333f3f33333ff3333fffffff33333fff1119ff99f5ff5559ff551b",
  "ffbbf9ff1155ff1115ff5557ff7773ff91f3ffb335ffff11ff31f1ff1111ff3113ff3331ff1311ff113fff",
  "fff1ff1f19fff111ff311dffdfd3ff333f1400001000f45444481f440abaaaf810004490001ffffffcdccc",
  "c777f77236a22414ff003f2ff1591110f820023222219002009200223f2221111f1cfccdc0f0f00ddddfd2",
  "32222f04000ffffff44f444800440ffffffcdcccc480001444444cccccc31f91f004800404ff002f20ffff",
  "fff008200222f221800200820f22222220000f0820f104f4644ccccfc222222f0f00011111f54444490044",
  "0bbbbbf910004faaaab544f44544444311911f04800504fff12f20f77f77754c644baaaaa180020182f02f",
  "fffff1000f09200101f0200dcccfc322222ffffffc0f0ffe6f6f6c0f4f0eafaffcff0f4ffffffccfcfcc4f",
  "4f4f1f9f1c4fcf4c0fff0c2f2ffffffffcff2f0e2f2f2ffffffc8f0f2eff2f2c8f8f8ffffffcff2f0ccfcf",
  "ceafafaf2622200000f44444480044faaaaaf81000448f00144444444f444ffffff004800404ff002f20f1",
  "59ff1008200aaaaaabaaaaa082002222222ffffff8200100f0200ffffff222f22f4444400000f444444800",
  "440aaaaafffffff480001444444444444333b33226a22404fff02f20f9d9999888a88222f2218002088a88",
  "a222222ffffff8200100f0200ccccfcf22222fa4f0f8a8f8fcecfcf8a0f4faaafag14/e4f4f4e4f4ffffff",
  "ffa4f0f4a4fff0aff0f1f9f1f2aaf2f2a2f2ffa0f2f0a2f0faaafaf0a0g15/cecfff6e6f6ff04000ffffff",
  "4f4444888cc8aaaaaf81000448000144444444f444b9999988c888404ff002f2ff55d55544c644222222ff",
  "ffff0820022222220000f08200102f2222ccccfc222222f1511100000f4ff444800440ffffff81000f4800",
  "01f4444f44f444b99999ffffff404ff002ff0f37b3330082002222229888a808200222222222f2f28a8898",
  "8f8a88ccccfcaaaaaaff400091111fc44444800440aaaaaf8100f4c80001c44444e66666ffffff804800c0",
  "4ff082ff0f9591118f8200a222229f0020882002a2222f80f0f093f1118f8a88ccccfca222f2f8c888444f",
  "4fcccccc800440aaaaaf89888cc88889444444444444755d5500480040fff002f20f9d9999ffffff222f22",
  "1800f00820022f22f20000f08200101f1311fffffff22f22f26322111f3f44456480f560aaabaf8101f448",
  "0121666766444564755d75004920cfcff8g12/008320222322191131ffffff2ff3220001f08f01300f032f",
  "cccdfc22f322f8c888080f0f4c444f880440aaaaaf890004591f114c44f44c4444391911f8480048fff00a",
  "f20fffffff0882006e666618002f0820022a22221911f18a0010ff0200ccccfc2a2222fffffff0003ff444",
  "74f0047ffaaabffffffffa2233ff4474f44474f11931ff4830f04ff0fafabff59131f4c674f22232ffffff",
  "f82f32f66676f000f0f20030fff230fcccfcfaaabaf050f400100f445f44ffffffaabaaf911115f81005f4",
  "5f44445444ffffff005804fffffffafa8f37b33700920422322618102f083f066676661ff1f58210144f56",
  "44ccdcfc223226ff4f050f000fcfcccd8ff445afaaafffffff4f00056f66674f44453f19152f6a27cfcffd",
  "0ff20f1f9115ff82052f2227ffffff0f20f7ff22270f00f5cf4455ffffffcfccfd2f2227f0400040000f44",
  "4444c00440eaaaafffffff48000144f444444444755d55404800404ff042f20f55911fffffffeaaaaa5800",
  "20482002622222444ff4c200104f0200ccccfc622222f2400022f22f464444820440aaaaaf8300044a0001",
  "464444cecccc3319f1ffffff424ff002f20f37b333028200222222ffffff0a2002222f220200f08200100f",
  "0200ceccfc222222g288/"]

/-- Packed bitset 2 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask2 : Nat := sunMask% [
  "f0f0f051f1ff55f5f5c0f4f0eafaffc1fff648f0f144f6ff44f4f471fbf1ffffff40fff442f2ff55f5f540",
  "f2f062f2f258f0f06af2f262f2f241f0f0cff0f0fff6f1dffdfdeafafaff6f1f120f0fcecfcfc64f4ffbbf",
  "bf830f0ffa0f0f464f4f464f4f333f3f024f0f424fff02ff2f17df1fffffff222f2f3aff6f0a2f0f226fff",
  "131fff820f1f2f0f0fcecfff333f3ff040406f222fcccccec02440eaaaafc300046a662344446f544474f5",
  "5df5404800614ff042f2ff55911f408f006f32225800304820026667664000f0c2025f4f1200fccdfc6222",
  "22f2541082f01fd75555a21470aabaffcf5f54ea3273c65454dfddddb31911825a10c25ff082f21fb7b333",
  "e6f676a232f29a1030aa3012e676769311f1g12/cedcffb23233f2410002000f464444820440afbaaf8300",
  "054a40f3667666f645443319f102f800424fff12f20f3fb33f0282002322271a00200a24022222f6f644f4",
  "c666540f0202ceccfcaaaaeafff5755f55ff5f5555df5555g12/5f5555ff5575dfddfd7f5d55ffffff5f5f",
  "f55ff75f7ff7775fd755ffffff5f55755f7557ffffff5f57f5ffffff5f5755dfddff7f7777ffffff59111f",
  "4d4555ca0541eaabffc90105ffffff6e67674c454f7d5d556e6f67484ff14af30f5d911148c301fbbbbbfa",
  "f3234c21076a2323480ff1ce45574f2301cccdff7b3333f17f11f11f1ff55f55f11f51fbbfbff11f15fbff",
  "11fffffff55f55f11f11f15f11f15ff7f3ff1ff59ff1ffff55f77f77ff1f31f93f53f33f33f99ff9f35f15",
  "ff1f11fddffdf73f33f37333f3733ff77777f33773fbbbfff33337g19/77f77f37b33f37ff3f3f33ff7b33",
  "3fffffffbbbbffffffffb3333ff3337f333fff33333ff3f37fffffff33333fff1119ff99f7ff5559ff553b",
  "ffbbffff1155ff3315ff5557ff7773ff91fffff335ffff11ff37f1ff1111ff3113ff3331ff1311ff113fff",
  "fff1ff1f19fff111ff711dffdfd3ff333f1610021000f45444481f440abfaef910004490005ffffffcdccc",
  "f777f77336a26414ff003f2ff1591110f920033222219012209200223f2221131f1cfccde0f0f20ddddfd2",
  "32222f04000ffffff44f444800440ffffffcfeccd480001444444cdcccdf1f91f004a14604ff002f20ffff",
  "fff008240323f221824200820f22222260000f0920f145f4644dcccfc322222f0f00411151f54444490044",
  "0bbbbbf911044faaaeb544f44554444331911f04900504fff32f20f77f77755c664baaafa190020182f02f",
  "fffff1400f09200301f1600dccffe322222ffffffc4f4ffeff6f6c0f4f2ebfafffff0f4ffffffccfcfcc4f",
  "6f4f3f9f1c4fcf4e0fff0e2f2ffffffffcff2f0e2f2f2ffffffc8f6f2eff2f2c8f8fcffffffcff2f0cefcf",
  "ceafefaf3622202000f45444480044fabaaaf83240449f02144446445f544ffffff004802404ff002f20f1",
  "f9ff100c221baaabafaaeba082002222222ffffff8200100f0200ffffff222f22f4444400000f544644810",
  "440aafaafffffff582021444444444445337b33226a22404fff12f24f9f9999888a98222f2218402488a88",
  "a222232ffffff8200102f0200ccccfdf22222fa4f0f8a8fafceefcf8a6f4faaafag14/e4f4f4e4f4ffffff",
  "ffa4f0f4e4fff0eff0f1f9f1f2aaf2f2a6f2fff0f2f0a2f4faaafaf2a2g15/decffffe6f6ff04000ffffff",
  "4f4444888cc8aaaabf81022448000144444544f444f999998ac889414ff202f2ff55d75544c644222232ff",
  "ffff1820022222220000f08304142f2222cccffc236222f1531100020f4ff444810440ffffff81000f4800",
  "01f4554f44f644b99bd9ffffff404ff002ff0f37b333048200222622f888a808200232222222f2f29ac8f8",
  "8f8a98cdccfeaaaaaaff460093111fc45444800444bfaaafa101f4c80001c44444e6666fffffff806900c0",
  "4ff082ff0f95f1118fa300a222229f00208c6002a6232f80f0f2f3f1118f8e88cfccfcf222f2f8c889444f",
  "4fcccccc800440baaaef8f888cc98a8f454444446444755d5520480040fff002f20f9dd99bffffff226f22",
  "1800f01820022f33f20040f0a200101f5311fffffff22f22f26322f11f3f444564a0f560aaabaf8301f448",
  "2121667766444564755d75004920cfcff8g12/00c320222322191131ffffff2ff3720001f08f01322f332f",
  "cecdfc32ff23fae888080f4f4f444faa0640baaaaff900045f1f116c54f44c4444391f11f85c0048fff00a",
  "f20fffffff0896006e66f61c102f0820222a22221911f18a0010ff6200fdccfc2a2322fffffff0003ff444",
  "74f0067ffaaabffffffffa2233ff4474f44474f119f1ff4930f04ff0fafbbff5f531f5c674f22232ffffff",
  "fc6f32f66776f000f2f20030fff230fccffdfaaabaf455f400100f45ff54ffffffaabaaf931115f81045f4",
  "5f47445444ffffff005a04fffffffafa8f37b33700920422322618102f0c3f066677663ff1f58214144f56",
  "44ccdcfc223226ff4f050f004fcfcccdaff645affabfffffff4f00056f76674f44453f3f153f6a27cfdffd",
  "0ff20f1f911fff92052f2227ffffff0f60f7ff22270f00f5cf4455ffffffcfccfd2f2227f2400040000f44",
  "4444e11440eafaafffffff58020144f447446444775f55404804404ff042f32f55951fffffffeaaaab5800",
  "20482002622222444ff4c210104f0201ecccff622222f2401022f22f464444820440aaaaff8300044a0101",
  "464444ceccdc3339f1ffffff425ff402f20f37f333228220222622ffffff1e2102222f720200f08340100f",
  "0200eecffc222222g288/"]

/-- Packed bitset 3 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask3 : Nat := sunMask% [
  "g290/7ff77ffbg16/abffffffff7f7g21/7f7ff3effff6g17/6g15/3faffffffffeffaeg13/effe7g11/b7",
  "g18/bg27/bfd9bfb7ffb2dfdff0f6fa3fffbffbg12/9f9238g30/dfddffb7bb3g10/ecff7ffffff5fcffff",
  "eeffffffffeg26/6ffffffffeff6ffffffff7f75g26/7dffff7f7fffff77fffdcg164/7dddf5fffffffbbb",
  "fff94985g21/ddfffffff6fcff5fbfb0ffd9bfd7dff4dg24/7dg19/dg446/a1f98fd5ddd7ffffcfffffff9",
  "90987cf2f8g19/b7efa7g13/dbbdbffffc7ffffff9989ag13/d5fffbfffdffffefe7fffffff33bf3ffffc4",
  "ffffff55f575fffdc4fffffffffdfdg21/ddg25/d5f6c7ffffff5cfc69fff3f2fffffffcfff8d7fffdffff",
  "fffcffff37ff73fffe7e3bffdf5fd55g13/9998fcffbg15/bfdddbffff7ag18/7dfe7cffffff999078ffff",
  "faffffff1c9ff8faf4f8g12/3bbb7bfffffffffcfffff7fffff5f2fffffffff9fdg21/dfbg11/2feg15/dg",
  "15/7f7fffffffcfffcg11/2fefcfdfffffbffffffafff8f75ff57ff5f4fafffffa3af967bffbg19/3b6f7a",
  "g14/bffbg14/bfbfffbf2ag22/2affffff333f37ffff7fffffff57d755fff568fbfbfffffffffbbf6g13/b",
  "ffbfbf77ff74fdffffefecfdfdfdddfffdfffffff7fcf6cffbafag18/2ffbf6cecdfff33b73ffff4fafffa",
  "fffffdfff7f7fefafbg35/bfefffffffff4fffbfdg15/9fbfff3f4fffffffffag23/7ffff4df6fffffff5f",
  "d557ffcdcfeabafff7faa6g19/bfbbbfbfffbefeffaf2fbfffddfdf7ff77g15/3f86g12/dffdf6fffff7df",
  "dfff737b33ffffff35facg19/ddf5df4cff6g13/bffbdfffffff5ffffffeff0g10/64ffffffffcfceefff0",
  "1afffffff6fffa9ffffeeffffefffcfebfffbbffffffb7f9g10/15ffffffffb19fffff3g21/b3fffbdfdff",
  "bf7ffffddfbfbfff7ffffffff9f11fbfffdfffffffffdfffbg25/effef6fffcffdffddff0fc1ffafefafaf",
  "eef9ffeg21/6ff2effff0f3fffffddffbg12/bb3ffbg12/35cffaa2fff6g22/66ffffffdfdfffffff62efa",
  "fafcf0g23/dfffff7f22cffff9g16/eeg24/df8ff9cffff2efffffffeffeffff3fffffffbfffdfffffffff",
  "bg10/911dg19/bbdfdfff7fff7ffffffbfbdfffffff5dffdfffffff1df9ffff31ffffffff7d9ffffff5g16",
  "5/efffffbf89ffffff5fffffffffeeffffffffaff4g23/eefffffffaff9ffffbfffff744fffffffaf0ffff",
  "ff46g22/66fefcfcfbfbg722/"]

/-- Packed bitset 4 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask4 : Nat := sunMask% [
  "g290/7ff66ffbg16/abffffffff7f7g21/7f7ff3effff2fffbffffffff7ffff6g15/3f2ffffffffaffaeff",
  "7g10/effe7f7fffffffffb7ffbg15/bbg26/bfd9bbb7ffb2dfdff0f6fa3fffbbfbg12/9f9038g30/dfddff",
  "b7bb3g10/ccff7f7ffff5f4ffffeeffffffffe7g22/7ff6fffdffffeff4ffffffff7f75g26/6dffff7f7ff",
  "fff76fffdcg164/7dddf5fffffffbbbfff90985g20/dddfffffff6fcff5fbfb0ffd9bdd7dff4dg24/7dfff",
  "dg14/ddg446/a1f98fd5ddd7fffdcfffffff910987cf2f8g19/b3efa7g13/d9bdbdfffc7ffffff9989ag13",
  "/95fffbfffdffffefe7fffffff33bf3ffffc4ffffff55f555fff544fffffffffccdg21/ddg25/d5f645fff",
  "fff5cf469fff2f2fffffffcfff8d7fff5fffffffcffff37ff73fffe7e39ffdf5fd55g13/9998fcffbg15/b",
  "fd9dbfbff7ag18/5dfe7cffffff199078ffbffaffffff1c9ff8faf4f8g12/3bbb7bfffffffffcfffff7f7f",
  "ff5f2fbfffffff1f5g21/9fbg11/0f6g15/5g15/7f7fffffffcfffcg11/2fefcfdfffffbffffffafff8f75",
  "ff57ff4f4fafffffa32f867bff3g19/3b6f22g14/bffbg14/afbbff3f22g22/2affffff333f33ffff7ffff",
  "fff57d755fff548fbfbfffffffffa2f6g13/bffbfbf77ff74fcffffefecfdfdfdddfffdfffffff5fcf6cff",
  "bafag18/2ff3f2ceccfff33b73ffff4fafffafffffdfff7f7fefafag35/3f6fffffffff0fff9fdg15/1f3f",
  "ff3f4fffffffffag15/dfffffff7f7ff45f4fffffff5fd557ffcdcfeaaafff3faa6g19/bfbbbfbfffbefef",
  "faf2fafffddfdf7ff77g15/3f82g12/cff4f6fffff7dfdfff737b33ffffff25fa8g19/d5f5df4cff4g13/b",
  "ffbdfffffff5ffffffeff0g10/64ffffffffcfceefff00afffffff6fffa9efffaeffffefffcfebfffbbfff",
  "fffb3f9g10/15ffffffffb19fffff3g21/b37ffbdfdffbf3ffff9dfbfbfff7ffffffff9f11fbfffdffffff",
  "fff5fffbg25/effef6fffcffdffddff0fc0ffafefafafeee9ffcg21/6fe2effff0f3fffffddffbg12/3b3f",
  "fbg12/34cff8a2fff2g22/66ffffffdfdfffffff60efafafcf0g23/dfffff6f22cffff8g16/eeg24/df8ff",
  "9cffff2efffffefeffeffff3fffffff3fffdfffffffffbg10/911dg19/b9dfdfff7fff5ffffffbfbdfffff",
  "ff5df7dfffffff1df9ffff31ffffffff5d9ffffff5g165/efffffbf88ffffff5fffffffefeeffffffffaff",
  "4g23/eefffffffaff8ffffbfffff644fffffffaf0ffffff06g22/66fefcfcfbfbg722/"]

/-- Packed bitset 5 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask5 : Nat := sunMask% [
  "g486/bffdffbffffefffffefefeg20/9g366/9g34/efefffffffeffdbffffdffeg497/bg19/99ffbfefffe",
  "g19/bfffag31/99bg66/dg11/dg62/dg36/eg40/99fdg51/dfffcffffff99fffdg17/dfefffeg27/eg11/d",
  "g11/dg55/dg29/dg13/efcg32/effffffbg66/bfffffbg60/dfdfbg14/eg25/cffffffefeefffffffdg16/",
  "dg30/cfeg19/bg13/efag37/bg33/bfffffbg11/eg52/afeffffffbg26/bffffefeffefag30/bfbg18/eff",
  "ffffdg20/eg21/dfdfffdg35/effag11/eg17/bg18/efffffefffcfeg27/dffffffffb9bg27/bbffffdg12",
  "/dg16/9ffdg48/eg18/dffafeg11/eg24/eeffffcg24/bfbg17/efffbg28/eg20/afbfffbg31/befffffdg",
  "44/affdfffffeg11/eg37/9bg21/bg18/bg10/ddg10/9dfdffffbg192/cbg17/eg11/eg35/bg11/edfffff",
  "ffffdg30/effffcfdg726/"]

/-- Packed bitset 6 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask6 : Nat := sunMask% [
  "g290/7ff77g19/afffffffff7g23/7ffff7effff7g17/7g15/7g10/effeg17/e7g59/bffdffbffffedffff",
  "5g24/bff7g32/dffdg17/eeff7ffffff7fffffffeg35/7ffffffffeff7ffffffff7ff7g26/7fffff7fffff",
  "ff77ffffcg177/bbffffd7g40/bff3ffdbffffdffeg493/e1f9aff7g17/d7fffcf2feg19/b7ffag14/dbbf",
  "fffffefffffffbbbbg14/d5fffffffdg16/7g16/7f7f7fffdf4fffffffffdfdg49/7fff7g10/7ffffff6g1",
  "1/cd7g20/7fffffff3bfffffff7g14/ddddffffbg15/bfddfffffffeg18/7dfffcffffffbff7g14/1e9ffc",
  "faf4feg12/7g14/efffff7fffffdf7fffffffffdfdg35/7g17/dg25/cfffdg11/7fefcfdg16/affffff7ff",
  "ff6g12/77bg22/7fff7g33/bfbfffbf2g31/7f7f7fffff7ffffffff7f7f7fffd6cfbfbfffffffffbff6g13",
  "/bffffff7fff74fdffffefeffffdffddg15/7g25/2ffffffeefffff7f7fffff7fafffbg13/efafbg35/bg1",
  "1/7g21/bfbfffbf7fffffffffeg23/7ffff4g13/7f7ffffffeffefffffff7g21/bbffbffffefeffff2fbff",
  "fdffff7fff7g15/bfa6g12/dffff6fffff7dfdfff7f7f7fffffff35feg20/ddf5ff4cff7g25/5ffffffeff",
  "3g11/7g16/73ffffffff6ffffbfffffeffffffffcg14/b7fbg21/7g28/b3g19/bg14/bff3g45/effff6g13",
  "/7ff5ffag10/dg27/7effff5f3g22/bb3g15/35efffa2fff7g22/66g16/eeffafafff5g23/dfffffff2eg2",
  "2/eg27/8ffdfffff6ffffffffeffeffff7g32/d5g23/dg27/5dg10/7g17/7ddg180/8bffffff7fffffffff",
  "eeg11/6g24/eg15/bffffffe4fffffffff3ffffffeeg22/66fffcfcg726/"]

/-- Packed bitset 7 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask7 : Nat := sunMask% [
  "g314/ag44/eg44/efffeg16/eg60/bffdbfbfffbffffffcfefebg19/bfffbg344/ddg11/bffffddfdg23/d",
  "g20/d9ffffdffcg494/9ff8ffdg17/ddfdg25/bfffag15/bg15/bbbfbg13/ddg12/efeg26/dfdfffffdg11",
  "/dg50/ddg29/eg40/dfdg39/bfdg28/dfffcffffffbbbg16/cdffdfafffeg27/eg23/dg81/cfffdg13/efc",
  "fdg19/dg84/bfffffbg51/dffffdfffffffbg28/bg13/dffffefeefffdfffdfffdg45/dg13/cfffffag13/",
  "efag37/bg11/efffbg17/bfbfffbg11/eg39/dfdfffffffffeafeg33/bffffffeffefaffffffdg44/effff",
  "ffdfdg18/edg19/ddfddg23/dg14/effbg11/dg17/bffffffffeffffbfffffeffffffffcg68/bbg34/bg51",
  "/efffffcffffffdffefedffafeg42/eg24/bfbg17/eg32/effffffffdffffffffeffafbfffdg23/dffffff",
  "fbg51/cffdfffffeffffffffeg40/dddg20/bbdg16/bg10/ddg10/bfffffffbg10/ddg172/efffffffcbg1",
  "6/eeg35/effffffffaffbg11/ecfffffffbg32/eefffdfdg726/"]

/-- Packed bitset 8 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask8 : Nat := sunMask% [
  "g486/bff9ffbffffag17/bg12/bffbfbg33/dffbffbg11/eg18/effffffffeg38/eg58/cg183/dfffdg30/",
  "efeffdffffaffdbffdfdfffdg492/affbbg19/ddfdffcfffeg19/bfffag14/dfbg57/bfbg23/dg11/dg104",
  "/bffffffffefebbg22/ddfdfdg21/dg27/dfffcffffffbffbfbg12/9ffff8g18/bg14/eg11/dg11/dfdg21",
  "/dg13/eg17/dg29/cg11/afefcg14/eg53/bbg36/bfffffbg33/bfbg28/bfbg12/eg16/bffffffffcfffff",
  "fffeefffffffdg47/ceeffffbfbffffffffafffbg13/efafbg69/bg17/eg54/bg29/bfffbfffbefeffefff",
  "bfffdg52/dffffffbffbg10/eg21/dfdg42/eg28/ebeg11/ag11/efffcfeffffbfffffffbffbg11/dfffff",
  "ffffdg28/bbffffdg11/ddfbg14/bfbbg45/effffeg16/dffag10/dg27/beffffdg11/bg12/bbbffbg14/e",
  "ffbg28/eeg20/bfbfdg33/aecffffdg17/eg26/affdffffffefffffffeffeg37/dg52/ddg211/abg16/eg1",
  "2/eg40/bfffffffdfffffffffbffffffeg23/effffcfdfffbg722/"]

/-- Packed bitset 9 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask9 : Nat := sunMask% [
  "f5f5f5d9f1fff5f7f5f9fff5fbfbffddffff5bffff57f7fffffff5fffbfdffffffddfffd73fbfffdffff59",
  "fffff7g13/3f7f3f3f7d1ffffdff9f7fff7f7dffdfdffffffff7f7f1bg12/5f7ffbbfbffffffffb9f7f5f5",
  "f7f7fffffbfffff93ffff57dfffbbffbfffdfbg11/3fbbffff9fff3f737fff9b1fffd3ffff3f3f3fdfdfff",
  "3f7f3ffd5f757f37fffdddffffffffeaefefdffdef6affff4c756f7fff7ffffffffa7ff4effff76afffffd",
  "ffffe89f6fffffffffag10/e6766fc55ffdg12/efffefffffffef4f4g13/afff7g11/ceaffffc6fcffdffd",
  "fdbff9fd82fbfccefff5aafaffffffffe6f6fff2f6f7bafafefff3f6e6f6g20/cefdfffffbffffffffaf33",
  "g14/efffeffffcfffbffffef7666ffffffbfffff8ef9f6c6fffffeff7fffffffcff72ff7fff7fbbffeffff",
  "ffa237f6f775ffc6ffffbff337cefefebfbbg160/dfffff5f6feabfffcdcfefffffff6e6fff4f6f7ffffff",
  "f6e6fffcccfffeaff3ffd9fbf48dfaffbbfbfffffafcfff7f6aafffffffffceffffef2f2g452/111fff5f5",
  "g15/dddffd91f7fffffffdffdffffffffbbfffffddffff3fbffffb9bfff9f7ff3f73fbbbbbfffffffb3f37",
  "ff333ffdffdffbf3f3fddddffff3b3g14/5f5f5fbff77ffffffcffcfdfbff7ff7fc74cffcfdfff9bf03fbf",
  "f67ffff33fb3fffffffe3f6fff3ff36fbfebf8ff1f623f2364dfdffd3fff7fff67eg10/3ffdf5f55f55fff",
  "fd5f5ffffffbbbbffddddfdfbbfff5d5ff75f7ff5ff9dfdfff9f75fdfffbffbffffffffddfffffbbfffbfb",
  "bg14/1f11ff9bf1f7g12/3f3fffffffffd5f7fffff7fff8ffffebfag14/eefefecffefcfffffdcefffcf5f",
  "ff5f3g10/cffffff2f6ffffffffcff6f6eff6ffc8g10/eff6f6cefefdffffffff6fe7b2bffffffff5f81f6",
  "fffffffdfeffd5bff7f544f655fff65ffffff5e6fff55dff576ffffff9ffd50dffffaafbffaafbfdfff777",
  "faf27ffffffdffff7g12/3f3f3ff5d575fffffff5f7f5f90f6dabfaafffffff583f6f44f4ffcf64e5bfffb",
  "fffffff44dfff33fb7fff9dbdcf9ebffaaf27baebae8ff8fea22ff6ffffff8ff0f72f3a3fecedffffbb3ff",
  "e6f6f8ag11/a6f6feaefbg14/e6fff4f6g10/affff5fffff3fff3fffffbfeaffaffaefafffffff8fffffee",
  "efef3b7g15/decfffff7ffff4c5f5ffffffffddf5f88fefaebeffcddeecf80f7f4cf46fcffc74ffb9bdfae",
  "9fd55dff722fbfffdfffdfffffffa263effffff9ff0b6222fffffffff83f5f63f3b37dccffc3f7f3ffffff",
  "f041ffffffff7fd8f77ffffffcdccff4c4f7ff4557f4ff676ffdfffffffff55dff7aeff3fffbbbff4963ff",
  "63f36feaabefff33e3f2a3626f3ff9ff8feaffbbefdccfebfbfbfffc6f4933ffff5d5f5f8g16/cf0fffc44",
  "ff4eff6ffffffff9379f5d5dfffaffffffdf9fdefb7fffbbfffbfaafecff0f7a623fff8f1fffff9f7efbff",
  "ecfccfcffbbfffcdfed645ffffdfdfdff5fe5bfaaefefccedf98feff5c4656ff565ffddfd2f69f5ecfff53",
  "3fb7ffffbfffffffff26f67baaaffbff8772f33f720f1ffa2f2f7g16/7ffeef66ff3ffffddffdf8ff65aaa",
  "fafcfcfffd9ffffeeff66ffefffffdffd8a6ffecfeffdg12/ccdfeg26/81fffaffff6efffefffffffbfff3",
  "ffefdef8f1fffffddfffa0f7ffaaaaffdccefff9f7f6c54ffdffdffbf9fbffe7dfffcffff3bfbffffffff5",
  "9973ffe6fffffffff8fffff2af22f59f5fffaf0ffff6a2fffffff3f3b3ffffffffbf1fff7d5f5fbdf7ffff",
  "bbfffffffff3f7g10/575ffbbffff79f5fffffffbfbbffffdbdf7f77fff3737g10/37ff7777f311fff3f9f",
  "fffffb7ffdffdffbbbffefffe8ff1fffdfff5g19/cff6g19/aafbfefffffffafebffffbbfc8f6effffefff",
  "afaff8fff36eeff66fff5ff9bffffeffe66ccfcfcbffbbfffff7d5f11ffffddfdffff75fffbbfffffff5f9",
  "fffff7777ff7575ffbfbd7f7ff7dfdffdffffffffddffff973fff3f37ffffffdffbf7ffffffdf1ffffff5f",
  "7ffffffffdffd7f3b3ff6f4f640f1fff5fdf5f9fffdeffaffffffffdcg10/4ff4f4fffffd46f9f4ffffff7",
  "2fbfffdfdg11/effffffffcff0f666f2f64cffffc2f0f76ff2f7eefeff7ffbfff64f7fa2fffff7dffffa0f",
  "6feeefffffffff4a0f7f664f6fffefffbfbfffffffff47dg13/bf629f2ff22f2fffffff9fffbfffffff021",
  "fffabffff6f2f6ffecfff3fbf3g289/"]

/-- Packed bitset 10 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask10 : Nat := sunMask% [
  "f5f5f559f1fff5f5f5f9fff5fbfbffddffff59ffff55f7fffffff5fffbfdffffffddfffd73fbfffdffff59",
  "fffff3fff7fffffffff3f7f3f3f751ffffdff9f7fff7f7dffdfdffffffff7f7f13g12/5f7ffbbfbfffffff",
  "fb9f7f5f5f7f5fff7fbfffff93ffff57dfffbbffbfffdfbg11/3fbbffff9fff3f337fff931fff93ffff3f3",
  "f3fdfdfff3f3f3ffd5f756f37fffdddffffffffeaafefcffdef6affff4c456f7fff7ffffffffa6df4effff",
  "76afffffdffff489f6fffffffffag10/e6766fc55ffdff7fffffffffefffefffffffef4f4g13/afff7g11/",
  "ceaffffc6f4ffdffdfdbff9fd82fbf4c6fff5aafaffffffffe6f6fff2f6f6bafafefff2f6e6f6g20/cefcf",
  "ffffbffffffffaf33g14/efffeffffcfffb7fffef7666ffffffbfffff82f9f6c6fffffeff7fffffffcfb62",
  "ff7fff7fabffeffffffa232f6f675ffc6ffffbff337cefcfebfbbg160/dfffff4f6feaafffcdcfefffffff",
  "6e6fff4f6f6fffffff6e6fffcccfff6aff3ffd9fbf48df2ffbbfbfffffafcfff7f6a2fffffffffceffffef",
  "2f2g451/b111fff5d5g15/dddffd91f7fffffffdffdffffffffb3ffffdddfffb3fbffff99bfdf973ff3f73",
  "fbbbbbfffffffb3f33fb333ffdffdffbf3f3fddddffff3b3g14/5f5f5fbff77ffffffcffcfdf9ff7ff5f47",
  "4cffcfdfff9bf03fbff65ffff33fb3fffffffe3f6fff3ff36fbfebe8ff0f623f23649f1ff93fff7fff67eg",
  "10/3ffdf5f55d55ffffd5f5ffffffbbbbffddddfdfbbfff5d5ff55f7ff5ff99fdfb79f55ddfffbbfbfffff",
  "fff5dfffffbbfffbfbbg14/1d11ff9bf1f7g12/3f3bffffffffd5f7fffff7f7f8ffffebfag14/eefefecff",
  "efcfffffdcefffcf5fff5f3g10/cff6fff2f6ffffffffcff6f6eff6ffc8fbffffffffeff2f6cefefcfffff",
  "fff6fe7921ffffffff5f80f6fffffffdfefed59ff7f544f655fff65ffffff5e6fff55dff536ffffff9ffd5",
  "0dffffaafbffaafbfdfff773f2f27ffffff9ffff7g12/3f3f3ff5d575fffffff5d7f5f90f6daafaaffffff",
  "f582f6f44f4ffcf6465bfffbfffffff44cfff33fb7fff99bdcf9ebffa2f26baeaae8ff8fea22ff6ffffff8",
  "ff0f62f222fccccffff3b3ffe4f6f8adg10/a6f6feaefag14/e6fff4f6g10/a6fff5fffff3fff3fffffbfe",
  "affaffaefafffffff8fffffeeefef3b7g15/decfffff7f7ff444f4ffffffffd5f5f88fefaaaaffcdceecf8",
  "0f6f4cf46fcff464ff99bdfae9fd55dff722fafffdfffdfffffffa2636ffffff9ff0b6222fffffffff83f4",
  "f63f3b37cccffc3f7b3fffffff041ffffffff7fd8f77ffffffcdccff4c4f7ff4557f4ff676ffdfffffffff",
  "55dff7aeff3fffbbbff4963ff62f36feaabefff23e3f2a3626f3ff9ef8feaffabefdccfebfbfbfff46f493",
  "1ffff5d5f5f8g16/cf0fffc44ff4eff6ffffffff9379f5d5dfffaffffffdf9fdefb7fffbbfffbfaafecff0",
  "f6a623fff0f1fff3f9f7efaffecfccfcffbbfffccfed645ffffdfdfdff4fe5bfaaefefccede98feff5c465",
  "6ff465ffddfd2f69f5ecfff533fb7ffffbfffffffff26f67baaaffbff8772f33f720f1ffa2f2f7g16/7ffe",
  "6f66ff1ffffddffdf8ff65aaafafcfcfffd9bfffeeff66ffefefffdffd8a6ff4cfcffdg12/ccdfeg26/81f",
  "ffaffff6afffafffffffbfff3ffefcef0f1fffffddfffa0f6ffaaaaffdccef5f9f7f6c54ffdffdffbf9fbf",
  "fe7dfffcffff3bfbffffffff59973ffe6fffffffff8fffff2af22f59f1fffaf0ffff622fffffff3f3b3fff",
  "fffff3f1fff7d5f5fb1f7ffffbbffffffffb3f7g10/575ffbbffff79f5fffffffbfbbffffdbdf7d77ffb37",
  "37g10/37ff7777f311fff3f1f7ffffb7ffdffdffbbbffcfffc8ff1fffdfff5g19/cff6g19/aafbfeffffff",
  "fafabffffbbfc8f62ffffefefafaff8fff36eeff66fff1ff9bfdffeff666ccfcfcbffbbfffff7d5f11ffff",
  "ddfdffff75fffbbfffffff5f1f7fff7777df7575ffbfbd7f7bf7dfdffdffffffffddffff973fff3f37ffff",
  "ffdff1f7ffffff5f1fffdff5f7ffffffffdffd7f3b3ff6f4f440f1fff5f5f5f9fffdeffaffffffffd8g10/",
  "4ff4f4fffffd46f9f4ffffff62fbfffdfdg11/effffffffcff0f662f2f64cffffc2f0f66ff2f7eefeff7ff",
  "bfff64f7fa2fffff7dffffa0f6feeefffffffff4a0f6f464f6fffefffbfbfffffffff46dg13/bf629f2ff2",
  "2f2fffffff9fffbfffffff021fff8bffff6f2f2ffecfff3f3f3g289/"]

/-- Packed bitset 11 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask11 : Nat := sunMask% [
  "g289/d5f757g29/7bg23/b7ff7effff76efffffdffffefff6g26/ddfffdg46/7g30/bffdffbffffedffff5",
  "g15/6ffffffffbffefeg48/bffbg27/bg16/bffffffefff6e6fffffeff7fffffffdff77g26/7ffffd7ffff",
  "bff337g187/defeg27/6g10/bff3ffdbffffdffeg17/7g476/9f9fff7f7g15/dffffd9g22/bbg19/bg14/b",
  "bfbbg14/7fffffffdffbfffbg26/7f7f7ffff77ffffffcffffdffff7g25/7fffff77ff7fffffffe7f6g11/",
  "effaff7f6fffffffdffffd7g20/7ffdfffd7g23/dddffdffbg17/dg27/ddg10/bg17/9f9fff9bg16/7f7g1",
  "0/7fffffff7fff8g47/7fff7fbg31/7f7fffffffcg13/7f7g18/bg10/7fc7f6fffffffffefff7bg22/7e6f",
  "ff77fff7f7g23/affbfffff77g17/7g12/7f7f7ffff777fffffff7f7f7ffff6dg13/8bf6g13/bg11/46fff",
  "f7bff7fffdffddg13/efeeaffefeg18/2ffbg12/7fff7f7fag13/7f7g43/dfffff7fff7g25/8g11/7g25/7",
  "ffff4dg14/7fcefeg10/eeeg21/bbffbffffd7fff762fffffdg26/b6g12/8ffdf6ff7f77ffffff7f7f7fff",
  "ffff24g22/cdfcff4cff7g25/57ffffeeg13/67ffffffffefabffff73fffffff36ffffbfffffafffbg16/7",
  "f5b3g11/9g40/b3fff7d7g11/dfbfdfff7ffffffffbfbbffdff5fffffffffdg29/cfffd65g12/7ff5fffff",
  "fefcffdfdg24/6ff7eeffff73g22/baag15/24ffffa2fff7g19/eff66g13/aff67ffffffcfcg23/dffffa6",
  "fffcffffdg12/cfffeg26/e9fffeffff6g16/7fffffffbg12/b3g10/dddg20/bfdfbfff7fffffffff7bg10",
  "/5dff7g13/9g11/5dg12/7f3g163/eff9fffffff7g19/eff6g20/afffefffffffaffbffffbffcff6ffffff",
  "fffafaffcfff76g18/efff66g157/6f4f6f4f9fff7fff7f9fffdg37/6fff6g13/dg25/7f7fffffffcfffff",
  "2fef7fff7f7g14/7f7fag13/7f7g13/4fef7g13/bg29/6fff6g13/9fffbfffffff2f9fffffffff6f2f6fff",
  "ffff7fff7g289/"]

/-- Packed bitset 12 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask12 : Nat := sunMask% [
  "f5fff7fdf9fff5fff7g13/dg21/7fffbg21/dg11/7g33/7fffff7g16/7g35/7fffffff7fffffbg25/dg13/",
  "7fbg17/bf9fffffffff3fff7fffffff3fff7ffddff5ffbffffddg19/eg17/7g26/dfffffcff7fffffffffa",
  "g13/7ffddg28/efff4g13/eg15/ceeg13/dfdbffffdaffffdg19/efefffffff7befefefffffeg42/bffbg2",
  "3/cg13/7ffffffbfffffaffff7g29/7fffffeg15/dffffffffbffb3fffffffbffbg168/efffffffedefeg1",
  "7/7fffffffefeg16/dffbffcffbfffbfbfffffafeg17/eeffffefff2g452/dfdfff5fdg35/dffffffffbg2",
  "0/9fffffffff7ff3ffffbbffffffff7ff7ff7fbffffffffbfff3g11/7g14/5fdf7g17/dg15/dg11/bg30/3",
  "7ffffbffffdfffffffffdfdfffffff7ffff7g11/7ffdfff57fdffffffff7g14/dffdffffff7ffff77ffff5",
  "ff9g28/dffffffbg21/bfbg21/3fbg22/eg33/cg53/effffffeeg15/7g17/7bfbffffffff7ffbg14/dffff",
  "7g11/75g32/dfffffbfffffffbg37/3fbf7ffddffdfffffffdffffffefeg27/ecedbg25/9dfdff9effffef",
  "effeefefaffcfeg12/affeffaffeg10/bfffffff7feeg14/eg71/afffffffeg42/ceg12/dfffcafeffffff",
  "feffefefceg12/efeffb9bfffe9g15/dg12/aebefffffffffefeg18/bffbbfffffffbg11/2g10/7ffaffff",
  "fffffefcfff6fcf7fffffff7ffe77ffdg30/e7fffff77ffaeg12/7f3ffbffbffbffaffbg16/dff4bfbg10/",
  "cg27/7g12/bff9f5g13/df9fdffbfffffffffbfbbfefffdfff7fffffcfdg13/eg13/cdffff5dg23/ecfffd",
  "dffffffff7ffff77ffffffffeff7g15/bfffffffff7ef77fefafffffcfffffffff4fffff6faf7g16/7g14/",
  "dfffffcffefffffffeffffffdfffffffff7g12/ag24/cg29/cffffaffff7eg11/bfffffffffefafbg11/bg",
  "10/dddefffffff7g11/bf9fbffffdg21/d9f3g13/afffffffff7ffdfdg11/b2g53/7g11/75ffbffffffff5",
  "g16/bdffffffffbff7g10/bfffff7ff79g13/b7g13/effffaffffffdg23/cff7g19/ag24/cg11/effffaff",
  "ffeffff7fffffffbg17/bfffffffff7d7ff9g13/dg23/7fffd7fffffbdg21/dffffff3fffff37g29/7g19/",
  "6fff6ecf9fffffdf7fdfffdg13/dg10/7ffdfdfffffdg19/dfdg11/eg15/7fffffdffffe6faff6ffef7fff",
  "fff7ffffff6ef7fbffffff7g22/6ecfff7fffffffefffbfbg25/bffffffff7bfbfffffffbfffbfffffffae",
  "9fffbfffff6fff6fffffffffbf7g289/"]

/-- Packed bitset 13 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask13 : Nat := sunMask% [
  "f5fff7fbfffff5fff7g13/dfffffbfffff7fffffffff7fffbg15/3fbfffdfffffdg37/bfffffff7g157/dd",
  "ff5ffbffffddg11/efefffffeffbg27/7g13/dffffffdfefffffffffbg16/ddg32/5g13/eg16/eag10/dff",
  "ffdbffdffbg11/aafeg11/effffffffbafefeg51/bg14/efffeg18/7ffffffbfffffbffbf7g35/eg24/bff",
  "b3g171/dfffffffefffbffffdcfeg15/ef7fffffffffeg16/ddfbffddfeg11/ag482/1b9fff5fdg44/bg19",
  "/bbbfffdf7fffffffbbbbbg14/3g10/bfff3g11/7g14/5fdf5g12/cffefdffff7ff7fdg14/bffbffffffff",
  "7g14/eg11/eff8ffdfffffffffdfffff7ffffffff7eg10/7ffdffffffdfffffdff5ffffffbfbg11/bfff5d",
  "dfff5ffff5ffdffdg12/bg12/dg28/9fdfffbffff7g12/7g29/eg23/cffffdfffffdg13/3g28/dg11/c8g1",
  "5/7g17/7ffbffffffff5g17/dffffff7fdfff7fff75g18/7fffffff9ffdg14/bfbg37/7fff7ffdfffdffff",
  "fffdfffdffffefaffefffffffffbbffffdfdffdffffdbfffbg13/bbffffffbfbdg14/efee8ffcg20/ag21/",
  "7g14/effefeeg22/5g23/3fffbg25/cg11/3bg29/7g15/7feefefaefefffffffeg17/efffbbffffbffffff",
  "ffb3fbg49/7fffb37ffffff7fff7g18/7g15/cff6fff7ffffdffffff77g18/ag14/e7g10/ebfffff3fffff",
  "ff3fffffbffaffaffbbg18/5fbbffffdddfdfdg22/d5dff5eg11/bffbf7ffffffaffffffdfbfdg12/bfaaf",
  "ecffcfffffffffcg10/effffeg13/dfffff4dg13/efbfafefefefeff9ffeff5fff7efffefffffffffeff7f",
  "fffff33g22/baffffbg11/20ffffa6fff7g31/ddffdfcffeffeefefffdffff9g12/eg11/eg22/ddfeg26/a",
  "fffffffffeg26/9g22/ddfffffff7f7ddfffdfffffbfdfbg13/3bg11/ddf7g13/9g11/59g14/3g166/9fff",
  "ffff7g19/eg25/bfffffffffafeg11/efffffffffafaffcg186/7fff7fcf9fffffff5fdfffdfffefffffff",
  "ffdg15/cfffffdfffbfffffffff6fffffdg25/efffffffffdfffff6fafffffff7g13/7ff7fffffffffdfff",
  "ffffffeeefffffffff7fbffff7dfffffefffbg47/9fffbfffffffa6g10/6fff6g11/7g289/"]

/-- Packed bitset 14 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask14 : Nat := sunMask% [
  "g148/7g33/dg15/bfffffbfffff5fdg11/dg13/7fbg11/7fffffdfffffdfffff3fff7fffffff3fff7ffddf",
  "f5g28/eg44/dfffffddf7g23/7fffdg16/efffeg41/cg18/bffbfdbffbfeg21/efffffef7bffafefffffeg",
  "27/dfffffbffffffffbffbg23/dg20/bffffffffbfeg22/7g12/eg15/dffdfffffbffb3ffffefebffbg176",
  "/cdefeg27/efffcceg10/dbffffdfffffbffbfffffffeg17/ceffffffff3g452/9fbfff7g23/dff7g19/bf",
  "fffffdg13/bbffffffff3ff3g13/b3fbfffffbfffffdffbffffffdfdfffffb3g14/7fff7g15/dfdg21/9bf",
  "fffffff7g23/7ff37ffffbffffffff7fbfffffdg12/7g11/3ffdfff55g10/7g12/ddddfdg20/ddfdfffbf7",
  "g19/dg28/1f9dg20/3fbfffffffffd5g11/ag47/5fffdg19/3g10/effffeg23/7eeg14/e7bg10/7f8bg11/",
  "efff7g25/effff7g17/ddg10/aefbfffffff7fbg14/7g12/3fbf3fffdf75fffffff7fff7g22/7g25/5ddg1",
  "1/dffdffdfffffffefffffefeffefeg18/7fffffecefffffff7fffff7f8ag11/bg46/5g15/bffffffffaff",
  "bg38/eg11/cg17/8ag12/eeeg21/dbdffffffddg11/dfffdfffffffbffbg12/ebfbfffffffffdffdffbfff",
  "bffcefffbfffbfffffff04g11/dg10/cdffff6cff7g25/55g19/e7ffefffefefefefffffe3fff7f2ffbff9",
  "ffffebffffffdfcfeg11/593g11/9g40/bffbf7d5g11/dfbfdfffffffbffffbffbffffffffb7fbfffff9ff",
  "fffff7g19/cdffdf5g15/5ffffffffeffdfdcg23/eff7fcg26/77ffag11/bg10/6fff7g16/7g20/ag10/cf",
  "cg29/efffcfeg17/dg29/9fffeg21/7ffeffefag12/aag10/dcceg19/bfdfbffffffffcg17/ddf7ffeg10/",
  "bfffff3bfb3fdffdg12/3fffffffbfbbbg151/cg33/eg19/bffbfeg21/efffffefffffbffaffffeg12/9g1",
  "1/effefebffbbg146/6fff66cfffffffff7f9fffdg55/dg13/eg14/7ffbfffffffff7fdff7ffff7eefefff",
  "ffbffffff7fbg13/eg15/6fcg15/bg11/6g15/bfffdfffffffafffffffbfffbfffffffaf9fffbfffff7fff",
  "7fffefffffff3g289/"]

/-- Packed bitset 15 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask15 : Nat := sunMask% [
  "f5f5f5fbfffff5f5f5fff6f7fbfffff5fffff9fffff5f7g11/bfffffffffbfffff3f2fffdfffdfdfeg15/b",
  "f3f6fffffff1fffffffefefff7f5g157/455e4ffb3afdddfffffffffeaabaff7f5ff6ag23/37bb7e3fff5e",
  "6f7fffdfffff7dfefffffff7fb3bfdbf1bfffffff51cfffe2afff6ff3ag16/575ffff3ffffffff6fe77g12",
  "/eeff7g13/b7fd3fb2febfc2fff5a2fe3ffffffff7f67fffffffbafebeefff76g44/99aff77ff7f664f7af",
  "baaffffffffb7fffff77f7ffffffbffff7b2fa37c2fffffef76fffffffd7d77g13/8bfffefffffff6g10/a",
  "ff226g17/5ffdg11/7g23/5ff5ffffff7fdffdffffff7ffff7g24/7f7ffffffff7ffffff5fdfffffffff7f",
  "dff5g19/bbffffd5fffff6ffffbbffffddg11/7g13/7fffeg10/bff2ffd9ffffddfeg11/2g482/1912fd57",
  "5fff7f76fbbfbfff5577fcf2f6g14/77f7fb3efafcg13/9bffffdf6fffffffbb332fedf56fffffff91ffff",
  "efefffaf1f2g14/5f6e4ffffff55f5f5f5f465ffffffdffdff6fff6ff7f5f5g15/ag20/d5f6ffffffff7ff",
  "e6eaff3f6fffffffdffffb7fff6fff66cg19/b9fffdf5ffdffffffbbbg11/afef5d5fffffffff3f5ffdfae",
  "fef5eg17/dffefffffffbb2fee99bfeeffffff9ccfffbag29/7f7fffff7f7f4f4g11/df7g23/5g11/5fbf2",
  "g27/9f7f7fffffff8g15/5g20/bbaffdfffdfcfeeg38/eeeffeffffdeffeefffbfffffffeffffffffeafbe",
  "ffbfaeg12/eeafbeg30/57fff5fff46dfbfafffffffffa3f6f57fff5ffffff377f37337bb742ffffbaf26f",
  "ffdffddfdg11/e72eabbbfeg18/2f0af4g14/5f6fff9fafdfffffff6f6fefafeg15/7g19/3fcfffffefff6",
  "fffbg17/3fbf8fbf6fffffff3feg28/45fefffffff5f55f7fcecefeaaefff5ff77fb3f7f7df5g15/bfbffc",
  "bffffe2f3fffddg21/ddfde6g12/ebaeb6ff3b37g19/0ffbffffffff5ff75ffffffddf57f4cfffff5f5fff",
  "ffffffdg10/53ffffaaff3g10/67ffffffffafabf99f53ffffffff2ffffbbffffaffbbdg15/7f7f7b3ffff",
  "fffff777f7fffffff7fff7fffffff77ff7g12/b3fbf7f3fff7b7fffffffbg14/bff3fffff3g39/cffeff4d",
  "feffdfffff46fe7baafefffffffe9ffeff5dff7ffffff75dff73a6ff7eaffffb3g22/3bbg15/30cfffa2af",
  "f6ff5g19/66ffffffffdfffffff67ffafafff5g14/7ffffffffdf75ff6f27fffffdg14/dfeg27/cfffffef",
  "36g26/9g11/7g10/d5d7fffffff7dddffffffff3f5f3fff7f7fffffffbbfb3fffffff5ddf7fffffff3ffb3",
  "f99bfffffffff59dfffffbf3fff7f3g158/edffcff912f5ffff7g14/55fffa3f6g19/7a7a2ffffffffafea",
  "fffbbff5ff6efffffff7ab22fcfbfaeg18/6f5e64g157/6f4fcf4f5fff5fffff5f5fdfeg11/dfffff5g11/",
  "7fffdf6fefff6fffdf6f7fffdg25/7fefffffffcfffff6fefefff6fdg13/6767ff2ff2f5f5ffff7777feef",
  "efff7777f5b3f7ff75fffffffff3g11/c2g16/7ff66g13/9fb7bfffffffb2fffffbff7f6f1f6g301/"]

/-- Packed bitset 16 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask16 : Nat := sunMask% [
  "f5f5f5f9fffff5f5f5fff6f7fbfffff5fffff9fffff5f7g11/bf7fffffffbfffff3f2fffdfffdfdfeg15/b",
  "f3f6fffffff1fffffffefefff7f5g157/455e4ffb3afdddfffffffffeaabaff7f5ff6ag23/37bb7e3fff5e",
  "6f7fffdffff57dfefffffff7fb3bfdbf1b7ffffff51cfffe2a7ff6ff3ag16/575ffff3ffffffff6f677g12",
  "/eeff7g13/b7fd3fb2feb7c2fff5a2fe3ffffffff7f67fffffffbafebeefff76g44/99aff77ff7f664f7af",
  "baaffffffffb7fffff77f7ffffffb7fff7b2fa37c2fffffef76fffffffd7d77g13/8bbff6fffffff6g10/a",
  "ff226g17/5ffdg11/7ff7g20/5ff5ffffff7f5ff5ffffff7ffff7g24/7f7fffdffff7ffffff5fdffffffff",
  "f7f5ff5g19/bbf3ffd5fffff6ffffbbffffd5g11/7g13/7fffeg10/bff2ffd9ffffddf6g11/2g482/1912f",
  "d575fff7f76fbbfbfff5577fcf2f6g14/77f7fb3efafcg13/9bffdfd76fffffffbb332fcdf56fffffff91f",
  "fffefefffaf1f2g14/5f6e4ffffff55f5f5f5f465ffffffdffdff6fff6ff7f5f5g15/ag20/d5f6ffffffff",
  "7ff66eaff3f6fffffffdffffb7ff76fff66cg19/b9fff5f5ffdffffffbbbg11/afef5d5fffffffff3f5ffd",
  "faefef5ag17/dffefffffff3b2fee99bfeeffffff9ccfffbabg28/7f7fffff7f7f4f4fffbfffffff5f7g23",
  "/5g11/5f3f2g27/9f7f7fffffff8g15/5g20/bbaffdfffdfcfeeg38/eeeffeffffdeffeefffbfffffffeff",
  "ffffffeafbeffbbaeg12/eeafbeg30/57fff5fff46dfbfafffffffffa3f6f57f7f5ffffff377b37337b374",
  "2ffffb2f26fffdffddfdg11/e32eabbbfeg18/2f02f4g14/5f6fff9fafdfffffff6f6fefafag15/7g19/3f",
  "4fffffefff6fffbg17/3f3f8fbf6fffffff3feg28/45f6fffffff5f55f7fcecefeaaafff5ff777b3f7f5df",
  "5g15/bfbffcbffffe2f3fffddg21/ddf5e6g12/e3a636ff3b37g19/0ff3ffffffff5ff75ffffffd5f57f4c",
  "fffff5f5fffffffffdg10/53ffffaaff3g10/67ffffffffafabf99f13ffffffff2ffffbbffffaffbbdg15/",
  "7f7f3b3fffffffff777f7fffffff7fff7fffffff77ff7g12/b37bf7f3fff7b3fffffffbfffff7ffffffffb",
  "ff3fffff3f7fffffff7g29/cffeff4dfeffdfffff46fe7baafefffffffe9ffeff5dff7ffffff755ff73a6f",
  "f7eaffffb3g22/3b3g15/30cfffa2aff6ff5g19/66ffffffffdfffffff67ffafafff5g11/7ff7ffffffffd",
  "f75ff6f27fffffdg14/dfeg27/cfffffaf36ffbg22/b9g11/7f7ffffffffd5d7fffffff7d5dffffffff3f5",
  "f3fff7f7fffffffbbfb3fffffff5ddf7fffffff3ffb3f99bfffffffff59dfffffbf3fff7b3g158/edffcff",
  "912f5ffff7g14/55fffa3f6g19/7a7a2ffffffffafaafffbbff5ff66fffffff7ab22fcfbfaeg18/6f5664g",
  "157/6f4fcf4f5fff5fffff5f5fdfeg11/dfffff5g11/7fffdf6fefff6fffdf6f7fffdg25/7fefffffffcff",
  "fff6f6fefff6fdg13/6767ff2f72f5f5ffff7777feefefff7777f5b3f7ff757ffffffff3g11/42g16/7ff6",
  "6g13/9fb7bfffffff32fffffbff3f6f1f2g301/"]

/-- Packed bitset 17 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask17 : Nat := sunMask% [
  "g290/dffdffffffdfdg11/eg38/7g39/7ffffffff5fcfffeg33/7ffffffffeff7g44/6fffff6ff7fffffff",
  "f7ff7g12/eg55/7fffffe7ffffffeg33/eff7ff6fffffeff7ffffffff7ff7g26/7g13/77g170/ddg16/ddg",
  "43/7ffddffffdffeg494/7ffeff7g17/75g28/7ffeg23/eg11/eg13/d7g10/efffeg14/5g11/dg70/d5f6f",
  "fffffff7ffefffff7g15/7g36/dg41/dffdfeg23/dg12/7ffeg12/dcdffffeg37/7g43/dg45/7f7fffffff",
  "cg15/7g25/dfffffeg41/eg35/eeffeg54/77fff7g42/77fff7f6fffffefe6g21/efeeg64/efefffeg35/7",
  "g11/6g21/7fffffff7g38/5dfffffffff5fdff7feefefeefeg45/7fffffddg26/7g23/7g19/4g22/ddff7g",
  "32/7fffffeff7g10/67ffffffffefefffff77ffffffff6g10/eg171/eg15/efeg31/7ffff7g48/7feg32/7",
  "ffffffffdffffffff7ffefefff5g26/dffff67g22/eg27/cffffffffeg49/d5f7g21/dfffffff7g11/7g19",
  "/7fff7g13/7ddg13/7g159/dg58/eg22/5ff6ffffffff7ef6g189/7fffdf4fffff5g11/eg33/dg19/dg35/",
  "cfffff6fffeg450/"]

/-- Packed bitset 18 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask18 : Nat := sunMask% [
  "f5fff5fffffff5f7f5fffff7fffffffdg13/7g27/7f7fffffffffdg19/7g23/7f7g157/ddffdfff7efdddg",
  "11/efeg33/7ff7g13/dffffffdfeg26/dcfffffefff7ff7eg18/5ffff7ffffffffeff77g37/eg11/eg14/7",
  "ffffffffefffeffff7g47/effffff7ff7fffeffeeg15/7ff7g16/77g10/efffffffdff77g40/77g171/dff",
  "fff7g10/ddg11/7g17/eg16/ddffffddfeg11/eg482/7d77fd7f7g45/7efeg21/df6g11/eg14/7ffffefef",
  "ffef7f6g14/5fff5ffffff75f7f5g12/dg12/7fff5g36/d5f6g11/effeff7fffffffffdfffff7fffffff6f",
  "eg20/dfffffdffdg24/5d5g11/dffdg25/dg30/dg42/7g43/dg15/7g27/df7fffffffffcg15/7g229/efee",
  "g21/efeeeg26/eg16/5fffffdfffdfffffff7f6feg19/7g19/7g37/cfffefffffff7g30/77fffffffff7ff",
  "7f7feefefeefeg45/7f7g30/eg21/7f77g19/4g11/5ff77fffffffdg11/5f7g26/eg14/67ffffffffefeff",
  "fff77ffffffff6g10/eg162/dfffff5dfeg15/efeg14/5dff7g12/7f6g10/7g40/77eg41/dfffffffefffe",
  "feg33/efeg21/dfeg33/effeg26/dg22/ddfffffffff7ddg11/dfffff7f7g20/ddf7g13/ddg10/5dffffff",
  "ff7fff7f7g166/7ffdffff7g43/eg13/effffffffdff6fffffffffefeffcg186/7fffffcfffff5fffff5ff",
  "fdfeg33/dfeg13/7fffdg25/7fffffffffcfffff6fefefffeg16/7ffffeff6f5fdfffff7f7feefeg16/7g3",
  "9/7ff66g13/dff7fffffffffeg14/eg301/"]

/-- Packed bitset 19 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask19 : Nat := sunMask% [
  "fdfffdfffffff5f7f5fffff7g21/7g27/7g11/dfeg17/7g17/efffff7f5g165/7g16/eg38/7g30/7ff7fff",
  "ff7g10/eg12/7g24/7ffffffffeff7g50/eg14/7ffffffffefffeg56/7ff7ff7g23/7ff7g16/77g18/dfff",
  "7g40/77g18/5g14/7g23/7ff5ffffff7fdffdg38/7g17/dfffffffff7fdff5g32/6g23/7g13/7g20/ddfff",
  "fddfeg11/eg482/7f77ff7f7ffffff7g33/7f7ff7g26/7g11/7ffff77ffffffff7g12/df7g14/5g11/dfff",
  "ffdg23/7g40/d5f6g11/efffff7fffffffffdfffff7g36/5g27/5d7fffffffff7f5ffdg25/dg29/ddg42/7",
  "g43/5g15/6g27/df7fffffffffcg15/5g229/efeeg21/efeeg29/eg24/dfffffffffefefffeg15/7g19/7g",
  "11/eg68/77fffffffff7f7ff7feefefeefeg45/7f7g44/efffffffff77g19/5g11/dff75g19/5f7g69/7g1",
  "5/dg182/eg17/dff7g12/7g55/eg11/dg201/7ddfffffffff7f5f7fffff7g38/dg11/dffffffff7fffff7g",
  "162/dfff7g50/7g23/5ff6ffffffff7ff6g764/"]

/-- Packed bitset 20 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask20 : Nat := sunMask% [
  "g290/5ff5g20/efffffffff6g28/7effff5g44/cg46/efff7g13/eg16/bffdffb6ffffd6fff5g13/7f6fff",
  "fffffbffefefffff6g45/9aff7fff7fe7ff7ffffeffffffffbg16/bfffffbeff37c2fffffeff6fffffffd7",
  "f77g26/7g10/bff33g182/bbffffddg40/bff2ffd9ffffdffeg494/1f9aff7g17/dffffcf2feg19/b3ffag",
  "15/bbffffffefffffffbbbbag13/d5g10/efffeg14/5fff4fffffff7f7f7ffff77ffffffdg54/7f6g11/e7",
  "ffff7f6fffffffdfffff7g29/bg16/bbbg11/bg15/bfdffdg25/dg10/bf7g15/9fdfffbbg37/7fffefdg37",
  "/dg11/7g33/7f7fffffffcg15/7g22/affffffffeffeg38/eg14/efffbg16/ebfbfffffeg50/7fff7fffd6",
  "dfbfbfffffffffbbf6g13/bfffff77fff746fffffefe6fffdffddg13/ef6effbffeg18/2ffbg18/6fffffa",
  "g13/efag37/3fcfffffffff6g27/bfefffffffffeg28/4dg12/7f7feedefeafefffdg29/bfffffbfffff2f",
  "bfffdg26/e6g17/6ff7ff7g19/4g22/ddfdff4cg28/57fffffeff3g10/67ffffffffefefffff53ffffffff",
  "6ffffbfffffafffbg16/7f7f7fbg50/b3fff7f3fff7fffffffffbg14/bff3g45/cffeff4ffeffffffffe6f",
  "e7ffafeffffffffdffeg24/7eafffff3g22/bbbg15/34cg31/66g16/67ffafafffdg23/dffdffff2g23/eg",
  "27/cffffffff6g49/dddg20/bfdfbfffff7ffffffffbfb3fffffff5dff7fffffff3ffb3fffbfffffffff7d",
  "g12/7f3g158/efffffff9bffffff7g19/aff6g20/aff2ffffffffafeaffffbffdff6effffffffaf2ffffff",
  "aeg181/6f4fef4fdfff7fffffffdfdfeg33/df6g17/dg25/7fffffffffcfffff6fffefff7g446/"]

/-- Packed bitset 21 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask21 : Nat := sunMask% [
  "g146/7f3f1g11/df5f6g15/efeg13/bfffbfbfefff5f4fffdfffffffdg15/3fffffff6f7f3f7fffdfffff9",
  "fffff3f3f3fdfffff3f3f3ffc4f646g11/d8ffeg37/7b7bf7ef7ff64afffffdff7f4dcf75g12/6f267fff7",
  "77fff99fcdff7fffffffffccdfc7ff77g36/4g18/bff9ffbffbfedffff4g11/7fffeffffffffbffbfffff6",
  "fffff7ffdffdg14/dffdffbff3fff65ffc13faffffffffdb1ffdfffffff75dfd4efcg14/bfffff7ffbfe6e",
  "7fff5eff3fffffff5fd77dffffff7f3g17/5dfcc6ffff2f332ecedcfcbbfbg165/eff67ffffffcdefedg24",
  "/7f6ff74ceff54aff3f7dbff54deffdg12/6fef77g11/5eefff7ff3f37g157/7fb3ff3fbg12/7ffffffff7",
  "f7g39/7ff7ff7fbbg22/7fffff33ffffbg12/3g163/a9faffffffff99fdeeffffffddf4eecdg22/bffffef",
  "fffffe3fffff5f3bfcffefeg18/b3f3ffdff9fffffcfeffffffddfdfffbf3bg22/decffffffeffcedeefce",
  "dg15/dfffffffefeeffefeffbfffffffefeeg14/afeffeffffffffddfcg18/bfffbffcf1f419g10/be3ff6",
  "ffffffdd55f4fefeg16/d9fffffbf6fffffffaffff7ff7f75dfefcffffff3f73f77f7ff6ffffff1f19f4fa",
  "f4f6ffffffdddfff3b37fffffffff5fefffffffff8fdf6fffffffff5fdg21/dfffffffffefff6fag15/5g1",
  "5/6f6fff7fffff9fcfffffffff3f6fefcfefbffffff6fa6bg12/c5f6ffffffff7efe67dff6g19/3b6g23/c",
  "g10/bbfff3f2f367f3f3ffffffff6fff63f6f2effffff333f3fffd575g12/bbbf6eg12/deec6dg12/bffbf",
  "fffffff4e5fffdag10/dfdfffffffff3fff77afaefeb73fffffffffdff5f72ff3feceecfff3337fffff3f8",
  "g11/9f7f7g43/df4fffffff3fffff3g15/bf7f2f2fffffffff7f7g23/7f7ff4c02g13/dcddefffffffff7e",
  "e4g21/bbffbfbffcd4ff642ffff75f77555d77dg14/2fb673ff3fffffffcff5f6ffffffdfcfff73ff3ffff",
  "3ff05fag20/d5fdff4cfc6g25/5dffffceffff37fb7fc5f67g13/2ff67e3ffb7f2ffbfe9efffeaffffecdf",
  "cfebffffffff7f593fbffffffff99fdfffffffff5dff5fffdf5g18/b3fbf7dddff5fffffff5f3f5fff7f7f",
  "fffffbfb3f7fff7ffb7bbfffff9g27/cdfbd4g11/993ff5ffffffcfcffdddg24/6ff7ccfff553ffffbg17/",
  "bb3ff73fff373f3fff0ffffda2g23/6e326g13/afdecffffffc74df4g20/ddfff36ffecfeffcg12/c7c7f4",
  "ffffffff33g16/19f4cff5f6effbaffffffff3ff7g21/5g10/d5g23/dfffffffff7dffff5fff7fffffff5d",
  "df7fffffff7fff7f7f777f7ff77f7f5dg10/7f7g166/ag29/e65g21/bfeg10/bffffb37fff674fffffffff",
  "3ffffff76ffff7g17/66fffcfcfffbg147/6f1f64dg11/97dfdg12/dffff7g19/76ff6ffffff4afffff5g1",
  "6/7f77f77f77f77ff3ff4ffff4d3f5f76f67f7eeeffff3f3ffff6fbfag13/7feg13/6fefeg13/bg11/6f7f",
  "ff6fffbf7fffbf6feg15/3f3fbf3fffff2f3fffbfffff6f2fafefffff3g293/"]

/-- Packed bitset 22 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask22 : Nat := sunMask% [
  "g146/7f3f1g11/df5f6g15/efeg13/bfffbfbfefff5f4fffdfffffffdf7g13/3fffffff2f3f3f7fff9ffff",
  "f9fffff3f3f3fdfffff3f3f3ffc4f646g11/d8ff6g37/7b7bf7ef7ff64affff7dff7f4dcf75g12/6f267ff",
  "f777fff99fcdff7fffffffffccdfc7ff77g36/4g18/bff9ffbffbf6dffff4ffffffbffff7fffeffffffffb",
  "ff3fffff6fffff7ffdffdf7g12/dffdffbff3fff65ffc13faffffffff9b1f7dfffffff75dfd4e7cg14/bff",
  "fff33fbfe6e7fff5eff3fffffff5fd77dffffff7f3g17/5dfcc6ffff2f332ecedcfcbbbbg165/eff67ffff",
  "ffcdefedg24/7f6ff74ceff54aff3f7dbff54def7dg12/6f6f77g11/5eefff7ff3f37g157/7f33ff3fbfff",
  "ffffffbff7ffffffff7f7g39/7ff7ff7f33g22/77ffff33ffffbg12/3g163/a9faffffffff99fdeeffffff",
  "d5f4eecdg22/bffffeffffffe3fffff5f3bfcffefeg18/b3f3ff9ff9fffffcfeffffffddfdfff3f3bg22/d",
  "ecffffffeffcedeefcedg15/dfffffffefeeffefeffbfffffffefeeg14/afeffeffffffffd9fcg18/bffbb",
  "ffcf1f419g10/ba3ff6ffffffdd55f4fefeg16/d9fffb7bf6fffffffaffff7ff7f75dfefcffffff3f33f77",
  "f7ff6ffffff1f19f4faf4f6ffffffdddfff3b33fffffffff5fefffffffff8fdf6fffffffff5f5g21/9ffff",
  "fffffefff6f2g15/5g15/6f6fff7fffff9fcfffffffff3f6fefcfefbffffff6fa6bg12/c5f6ffffffff76f",
  "e67dff67g18/3b6g23/cg10/bbfff3f2f363f3f3ffffffff6fff63f2f2effffff333f3fffd575g12/bb3f6",
  "eg12/5e6c65g12/bffbffffffff4e5fffdag10/dfdfffffffff3fff77afaefeb33fffffffffd7f5f72ff3f",
  "6ceecfff3337fffff3f8g11/9f7f7g43/5f4fffffff3fffff3g15/3f7f2f2fffffffff7f7g23/7f7ff4402",
  "g13/dcddefffffffff7ee4g21/bbffbfbff4d4ff642ffff75f77555d775g14/2fb6733f3fffffffcff5f6f",
  "fffffdfcfff73ff3ffff3ff05fag20/d5f5ff4cfc6g25/5dffffceffff37f37fc5f67g13/2ff67e3ffb7f2",
  "ffbfe9efffeaffbfecdfcfebffffffff7f593fbffffffff99fdfffffffff5dff5fffdf5g18/b3fbf7dddff",
  "5ffffffb5f3f5fff7f7ffffffbfb3f7fff7f7b7b3ffbff9g27/cdfbd4g11/993ff5ffffffcfcffdddg24/6",
  "ff7ccfff553ffffbg17/3b3ff73fff373f3fff0ffff5a2g23/66326g13/afdecffffffc74df4g20/ddfff3",
  "6ff6cfeffcg12/c7c7f4ffffffff33g16/19f4cff5f6effbaffffffff3ff3fffffff7g13/5f7ffffffffd5",
  "g23/dfffff7fff7dffff5fff7fffffff5dd77fffffff7fff7f7f777f7ff77f7f5dg10/7f7g166/ag29/e65",
  "g21/bfeg10/bffffb37fff674fffffffff3ffffff36fff77g17/66fffcfcfffbg147/6f1f645g11/97dfdg",
  "12/dffff7g19/76ff6ffffff42fffff5g16/7f77f77f77f77f73ff4f7ff4d3f5f76f67f7eeeffff3f3ffff",
  "6fbfag13/7feg13/6f6feg13/bg11/6f7fff6fffbf7fffbf6feg15/3f3fbf3fffff2f3fffbfffff6f2fafe",
  "fffff3g293/"]

/-- Packed bitset 23 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask23 : Nat := sunMask% [
  "g290/7ff77g53/7ffff7effff76g11/effff7g12/eff7g28/efff7g59/bffbffbffffefffff7g24/bffbg3",
  "8/bffbfffffffff3fag10/7g16/eg50/7g40/bbffffefffbfbg180/eg25/7ffff76ffff76g29/effff7g11",
  "/7g462/abfbg23/7efeg23/bg20/bbfeg56/bg32/effeeg49/eg17/eg35/bffffffefffe7bg27/eg29/eg1",
  "8/7ffffeffffff7ff3g14/7ffffeg18/7g28/7fffffffff7g37/6g17/7g17/eg25/efffeg26/7g10/7efff",
  "7g23/3b6g63/3g11/bfffffffff7g17/7g31/bffbffffffff7g35/effefeg18/3ffbffeeeffff3fb7fffff",
  "7fag13/7f7g59/bg57/7g36/eeeg30/efeff66g11/77ff7g49/77ff7ffffffff7feg75/7ff7g30/eg15/ef",
  "eg11/7b7fbg21/7fff7g35/7fffffffffbfffffff7ffffffbff3f7g43/effff6g13/7ff7ffffffefeg29/6",
  "ff7effff77g23/bbfff7g12/2g59/e76g28/36g21/eg44/bg311/ag30/eg24/eg16/bfffff76fffffffff3",
  "ffffff7g23/7ffffefefffbg296/ag29/6fffeg13/bg27/bg31/2g11/7fffbfefffff3g293/"]

/-- Packed bitset 24 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask24 : Nat := sunMask% [
  "g146/7f7g15/7g39/bfffff7f7g27/bfffffffff7fff7g15/3fff3fffffff3f7f3fff7ff7g55/b7ff7ffff",
  "feg16/77g15/7fffff77ffffffeg13/eeffeffff7g36/eg18/bffbffbffbfeg21/effffffffbffbfffff7f",
  "ffff7g29/bfff77ffebffag29/eg14/bffffffffbfeg21/77g27/7ffeffffffbffbbffffefebbfbg169/7f",
  "fffffefffeg30/7eg17/eg17/efff77g11/7g10/3g454/bg50/bg20/bbg25/b3f3fffffbg23/bbg146/ef7",
  "f67g28/efefeg23/bf6g18/7ffefeg24/7f7bf7g18/7b7g10/7g11/afffeg65/7g15/7f6fff7fffffbg11/",
  "3fffefffffbffffff6fefbg12/e7g11/efff7g23/3b6g34/bg10/7fff3g13/3fff3fffffff377f3ffff777",
  "g17/eg42/7f7g33/effefeg18/7ff7ffeeeffff77f7fffff7fag11/bf7g47/7g13/bg57/7fffffeg16/eg1",
  "3/eeeg30/efeffeg78/77feg56/7g18/7f6g20/3ffb7f3ffbfeffffffbffffffffefefffffffff7f7b3g10",
  "/bbg21/7g18/bffbf7g15/bfffff7f7ffffffbffbffffffffb7fbfffffbg27/effff6g13/7ff7ffffffefe",
  "g29/6ff7feg28/bfffff3fff773f7fff2g48/ag10/efeg28/b6fffffeg15/eg31/7g22/bff7g328/eeg22/",
  "bfeg21/efeg17/eg27/efefffbg151/eeg12/b7g40/76ff6g39/7f7fff7ffeffff6fffffffff7ffeeeffff",
  "3fbffffefffag13/7g15/6fefeg13/bg13/7g13/bfeg17/3fffbfffffffag11/7fffffefffff3g293/"]

/-- Packed bitset 25 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask25 : Nat := sunMask% [
  "g289/d5ff57g53/7b7ff7effff64afffffdffffedff75g12/eff77fffffffff9ffcdg16/e7fff7g55/bff9",
  "ffbffffedffff4g24/bffbg32/dffdg17/ag63/eff3g11/7g32/6fffffff33ffffeg174/6ffffffffdefeg",
  "25/7f6fffffffff6bff3ffdbfff6dg16/efff7g13/eg462/9fbg21/df7ffddg22/bg18/dfbbg31/dffffff",
  "ffdffffffffddfdg31/effffffeffdfdg21/dg13/eg12/eg17/effffeg11/cg25/efffe3bg22/ddddfcg20",
  "/ddfffffffeg18/5dfffcffffffbg17/1f9ffcfaf4feg12/7g14/eg11/dfeg47/6fag15/5g29/cg11/6fef",
  "cg14/bg13/7f6fffffffffeff77g23/7f6g34/bffffffff77g18/3fff2fffffff7f7f7ffff77g17/6eg16/",
  "6g13/bg11/4fdfffdg11/dg11/bfffffefbefeg18/2ffbffceefffff7f7fffff7fag13/7f7g53/7fffffbg",
  "19/efbg35/7ffff4dg18/deg10/ee6g21/bbffbffffefeff662fffffdffff77ff7g15/bfb6g12/dffdf6ff",
  "ffffdfdfff7fff7fffffff25fag20/ddfdg32/5fffffceg14/7g13/eff67effffff2ffffebffffeaffffef",
  "ffcfefffffffff7f5b7g13/dfffffffff5dff5g24/b3fff7dfdff5fffffffdfbfdfffff7ffffffbfbbg45/",
  "cfffd6g13/3ff5ffffffefeffffdg24/6ff7effff573g22/bbbg15/2fffffa2g44/ecffffffcf4g23/dfff",
  "fb6ffecfeffcg12/cffff4g26/9ffdcffff6eg15/7g32/d5g23/dg15/5fff7fffffff5dff7g25/7fdg11/7",
  "f7g166/ag30/6g24/eg15/bbffffff4fffffffffbffffff76g22/66fffcfcg296/7fffag13/7g15/6fffeg",
  "13/bg27/bf6g19/bfbfffffff2fbfffffffff6f2fefefffff7g293/"]

/-- Packed bitset 26 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask26 : Nat := sunMask% [
  "g146/7f3g15/7g17/eg21/bfefff7g39/7fff7g15/bfffbfffffff3f7f3fff7ff7g55/bfff7g22/77g15/7",
  "fffff77g28/77g36/eg18/bffbffbffbfeg17/7g21/6fffff7g34/7ffffffeg10/7g10/77g55/7g27/7g18",
  "/eg182/efffeg30/7eg35/effff7g11/7g169/7fb3ffffbg23/7g45/7fbbg22/7fffff73g17/3g163/bffb",
  "g50/bg18/7f3bg25/b3f7g29/3g149/bf77g13/7ff7g11/7g29/7g15/7f77g22/7ffffff7f7ff7g18/7f7g",
  "74/eg17/7g17/efff7g21/efffefbg10/bg13/7g11/efff7g23/3b6g39/bfffff7g17/3g11/bfffffffff7",
  "7g31/eg28/7f7g33/effefeg18/7ff7ffeeeffff7f77fffff3fag11/bf7g47/6g13/3g57/7fffffffeg28/",
  "eeeg30/efeffeg75/bfffffeg75/7g25/b7g22/eg13/7bg11/bg22/7g37/7f3f7fffff7g18/b7fbg36/bf7",
  "g95/bfff373f7fff3g60/76g28/36g22/7g30/7g13/bg1165/"]

/-- Packed bitset 27 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask27 : Nat := sunMask% [
  "ffffffffddffff8902ffcfabfffc02ff8843ffde4ffff917fffef6ff999bffeff6g14/9913ff880fffeaf3",
  "ffaa32ffffffff8862ffbbffffaa22ffffffffaf02ff9f42ffffffffddfffff942fffffffffc40ffcc45ff",
  "cc44ff8846ffce5fff9951ff88f0g14/99d9fffe6fffef6fff8852fffadcff9f71ffbbffffebf2ffffffff",
  "af40ff9840ffffffffdfffff9f93ffcf89ffffc4ff9f91ffcfd4ffafa6ffffc4ffdff5ff8g17/dfd5ffff8",
  "fffefe6ff8fd8ffffffff8fa8ffffffffafa3ffffffffafag21/99fbffcff9fffcfaff88fdfffcfcff88fc",
  "ffcefcff9bf9ff98f8g14/ddfdffccfffffbfbff88f8fffafcff88f8ffffffffaafaffffffffaff9ff98fc",
  "g27/cfcfff88bfffc5cfff88cfffe6efffb3bfffff8g15/b3ffff8ffffff2afff919fffa98fffc6cfffbff",
  "fffa2bg10/2afff959g158/89afffcfaffffc9fff888fffcccfff888fffdfdfffbbbfffaag16/d99fff898",
  "fffeaafff88bffffa9fff88afffffffffafafffffffffafcfff99dg15/8902ffefabfffcf0ff8801ffccd6",
  "ff8804ffcef4ffffffffa8f0g14/d919ffffffffea2fffa810fffaf8ffa8a8ffbbffffaa22ffffffffaf40",
  "ff9840g152/ddffff8902ffcf8ffffc02ff8c01ffcc44ff8c8cffcef4ff9b91g26/8c0fffea2fff8810fff",
  "edcff8820ffffffffaa6bffffffffaf0fff9840fffffffffdffffed4effcf89fffc44ffffffffdd55ffa80",
  "4fffe44ffffffffaaf6g14/9911ffa88ffffbb3ff9890fffa98fffa62ffbbffffaa22ffffffffaf00ff994",
  "0g15/913ffffbbffff11fffd11ffddf5ffb995ffdfdfffffffff9bf1g14/99f1ffff7ffffb33ff9911fffb",
  "99ff993fffbbffffbb33ffffffffbf5fff99dbffffffffddffff9902ffcf89fffc00ff8909ffcc44ffcf46",
  "ffdf5dff9911ff8cf8g20/cc6fffef22fffffffffa98ff8c20ffbfffffbb33ffffffffaf22ffbee2g14/9f",
  "02ffff89ffff00ff9f19ffdf4cffbffeffdf44ffffffff9ff4g14/9f11ff9f0g11/10ffff9cff9f20ffbg1",
  "7/bf00ff9f40ffffffffddffff99dbffdf99fffdf3ff9911ffdd55ff99f5ffdf55ff991ffffff7g20/d91f",
  "fffbfbffbf11ffffddff9d39ffffffffbb3g11/11ff9f51fffffffffdffff8d8affcfcdfffc88ffffffffd",
  "cccff8e8cffcecfffbf99ff8g17/9db9ff8c8fffefffff9c98fffeb8ff9ea8ffbfffffafaaffffffffaf88",
  "ff9cc9fffffffffdfffff902ffffa9fffd00ffff01fffffffff904fffffffff911fff9f0g21/92ffffb22f",
  "ff991ffff98fffdeg10/ba2g10/00fff940fffffffffdffffa99affef8dfffc88ffa989fffcccffe98cfff",
  "effffb99dffa8f8g15/d99fff8ffffeafafffffffffabaffe8a8ffbfffffabaaffffffffaf88ffb8c8g14/",
  "890fffcf8ffffe0fffcc6fffce4fff880fffce4fffd91g21/993ffff88fffffffff991ffffa9fff8f2fffb",
  "fffffaag10/af0fffb8cfffffffffddfffffd13ffdff9fffd11ff9ff1ffdf57ffdf55ffff77ff9f11ff9df",
  "1g14/9d13ffbf3fffff3fff9d11ffff99ff9d31ffbfffffbf33g14/9d51fffffffffdffff8dfaffcff9fff",
  "cf0ff99f1ffccfffff8f4ffffffff99f5ff8ff8g14/9bf1ffffffffeaf2ffaaf6fffaf8ff88f0ffffffffe",
  "af2ffffffffeff0ff98f0fffffffffdfffffdf6ffff8bfffc02fff803fffc4effff8efffffffffbf3fff8f",
  "2g21/82g10/812g21/af2g10/02fff8c2fffffffffdffffb913ffff99ffffffffb911fffd55ffb915fffff",
  "5ffb951fffdf5g15/911ffb91fffff77fff91ffffb9ffffb33ffbbfffffb73ffffffffbf11ffbf51ffffff",
  "ffddffff89aaffcfa9fffca8ffaa2fffcc64ffaa2effce64ff9bf1ff88f0g14/9931ffaf2ffffaf2fff830",
  "fffab8ff8864ffbbffffaa62g10/60ff9860g14/8f4ag10/40ff8f41ffcf4g21/8ff4g14/df5fff8f4ffff",
  "fffff8f50ffffd8ffffe8ffbfffffafe2ffffffffaf40ffbf6fffffffffddffff8906ffcf8dffff06ff8f0",
  "5ffcc46ff8826ffcf4fff9915fffcf4g14/d91fff880fffea26ffccf4fffa9cffcce4ffbbffffaa26fffff",
  "fffaf8cff98ccg14/8f02ffdf99ffff20ff8fa1ffcf4cffffffffcf64ff9f11g20/bf11ff8f0fffef2ag14",
  "/9ff9ffffffffaf23g10/00ff9f40g15/902g10/00fffffffffc54fff99ffffec4fffd11fff8f0g15/911f",
  "ffffffffa26fff81cfffb99g15/aa2g10/04fff840ffffffffdfffffaf8bffefebffff1cff8f2fffef6eff",
  "ef2effcf5dff9f19ff8ff8g14/9f1fffcf4fffef2affaf9cffffffff8f28ffffffffaf2g11/08ff9f48g15",
  "/982g10/80fffca9fffcf4fff884fffec4fff9f1fffaf2g15/991fff88ffffab3fff8f4fffedefffee4fff",
  "bfffffee6g10/a1fffcd8"]

/-- Packed bitset 28 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask28 : Nat := sunMask% [
  "ffffffffddffff8902ffcf8bfffc02ff8803ffdc4ffff917fffef6ff999bffcff6g14/9913ff880fffeaf3",
  "ffaa32ffffffff8822ffbbffffaa22ffffffffaf02ff9f42ffffffffddfffff942fffffffffc40ffcc45ff",
  "cc44ff8846ffce5fff9951ff88f0g14/99d9fffa6fffef6fff8852fffad8ff9f71ffbbffffabf2ffffffff",
  "af40ff9840ffffffffdfffff9f93ffcf89ffffc4ff9f91ffcfd4ffafa6ffffc4ffdff5ff8g17/dfd5ffff8",
  "fffefe6ff8f98ffffffff8fa8ffbfffffafa3ffffffffafag21/99fbffcff9fffcfaff88f9fffcfcff88fc",
  "ffcefcff99f9ff98f8g14/ddfdffccfffffbfbff88f8fffaf8ff88f8ffffffffaafaffffffffaff9ff98f8",
  "fffffffffdg17/cf8fff88bfffc5cfff88cfffe6efffb3bfffff8g15/b3ffff8ffffff2afff919fffa98ff",
  "fc6cfffbfffffa2bg10/2afff959g158/898fffcf8ffffc9fff888fffcccfff888fffdfdfffbbbfffaag16",
  "/999fff898fffeaafff88bffffa9fff88afffffffffafafffffffffaf8fff99dg15/8902ffefabfffcf0ff",
  "8801ffcc56ff8804ffcef4ffffffff88f0g14/9911ffffffffea2fff8810fffaf8ff88a8ffbbffffaa22ff",
  "ffffffaf00ff9840g152/ddffff8902ffcf8ffffc02ff8801ffcc44ff888cffcef4ff9911g26/880fffea2",
  "fff8810fffedcff8820ffffffffaa23ffffffffaf0fff9840fffffffffdffffcd46ffcf89fffc00fffffff",
  "fdd55ff8804fffe44ffffffffaaf2g14/9911ff888ffffb33ff9810fffa98fffa22ffbbffffaa22fffffff",
  "faf00ff9940g15/913ffffbbffff11fff911ffddf5ff9915ffdfdfffffffff99f1g14/99f1ffff7ffffb33",
  "ff9911fffb99ff993fffbbffffbb33ffffffffbf1fff99dbffffffffddffff9902ffcf89fffc00ff8901ff",
  "cc44ffcf46ffdf55ff9911ff88f8g20/cc4fffef22fffffffffa98ff8820ffbfffffbb33ffffffffaf22ff",
  "ba62g14/9f02ffff89ffff00ff9f11ffdf44ffbffeffdf44ffffffff9ff0g14/9f11ff9f0g11/10ffff98f",
  "f9f20ffbg17/bf00ff9f40ffffffffddffff999bffdf99fffdf3ff9911ffdd55ff99f5ffdf55ff991fffff",
  "f7g20/991ffffbbbff9f11ffffddff9931ffffffffbb3g11/11ff9f51fffffffffdffff8d8affcfcdfffc8",
  "8ffffffffdcccff8c8cffcecfff9d99ff8g17/9d99ff8c8fffefffff9c98fffeb8ff9ca8ffbfffffafaaff",
  "ffffffaf88ff9cc9fffffffffdfffff902ffff89fffd00ffff01fffffffff904fffffffff911fff9f0g21/",
  "92ffffb22fff911ffff98fffdeg10/b22g10/00fff940fffffffffdffffa99affef89fffc88ffa989fffcc",
  "cffa98cfffeffffb999ffa8f8g14/b999fff8ffffeafafffffffffabaffa8a8ffbfffffabaaffffffffaf8",
  "8ffb8c8g14/890fffcf8ffffc0fffcc4fffcc4fff880fffce4fff991g21/991ffff80fffffffff991ffffa",
  "9fff8f2fffbbffffaag10/af0fff98cfffffffffddfffffd13ffdff9fffd11ff9ff1ffdd57ffdd55ffff77",
  "ff9d11ff9df1g14/9d13ffbf3fffff3fff9d11ffff99ff9d31ffbfffffbf33g14/9d51ffffffffddffff89",
  "faffcff9fffcf0ff99f1ffccfffff8f4ffffffff99f1ff8ff0g14/99f1ffffffffeaf2ffaaf2fffaf8ff88",
  "f0ffffffffaaf2ffffffffaff0ff98f0fffffffffdfffffdf6ffff8bfffc02fff803fffc46ffff8effffff",
  "fffbf3fff8f2g21/82g10/812g21/af2g10/02fff842fffffffffdffffb913ffff99ffffffffb911fffd55",
  "ffb915fffff5ffb911fffdf5g14/b911ffb91fffff77fff91ffffb9fffbb33ffbbffffbb33ffffffffbf11",
  "ffbf51ffffffffddffff8922ffcfa9fffca8ffaa2fffcc64ffaa26ffce64ff99f1ff88f0g14/9931ff8f2f",
  "fffaf2fff830fffab8ff8820ffbbffffaa22g10/20ff9860g14/8f42g10/40ff8f41ffcf4g21/8ff0g14/d",
  "f5fff8f4fffffffff8f50ffffd8ffffe8ffbfffffaf62ffffffffaf40ffbf6fffffffffddffff8906ffcf8",
  "dffff06ff8f05ffcc46ff8806ffcf4fff9915fff8f4g14/991fff880fffea26ffccf4fffa9cffcc64ffbbf",
  "fffaa26ffffffffaf8cff9844g14/8f02ffdf99ffff00ff8f01ffcf44ffffffffcf44ff9f11g20/9f11ff8",
  "f0fffef22g14/9ff9ffbfffffaf23g10/00ff9f40fffffffffdfffff902g10/00fffffffffc54fff99ffff",
  "e44fff911fff8f0g15/911fffffffffa22fff810fffb99g15/a22g10/00fff840ffffffffdfffff8f8bffe",
  "fabffff18ff8f0fffef6effaf2effcf5dff9f19ff8ff8g14/9f1fffcf4fffef2aff8f18ffffffff8f28fff",
  "fffffaf2g11/08ff9f48g15/982g10/80fff881fffcf4fff884fffec4fff9f1fffaf2g15/991fff88ffffa",
  "b3fff8f0fffedefffce4fffbfffffee6g10/a1fff8d8"]

/-- Packed bitset 29 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask29 : Nat := sunMask% [
  "g302/9fbfffefadffffefff9fbdffcff6ffefeg15/8g17/dff5ffffafffffffff8ffeffffffffafaefffff",
  "fffbfeg33/9g17/9ffdfffffeg11/cff9ffdff9ffcg35/cfffffcffbg11/bg14/dfffffcg33/8effffdfef",
  "ffcecfffffffffb3ffffffcg21/8g11/9bdfffebcfffefefffffffffa6g12/efff9fdg160/afffffafffff",
  "bfffffaffffdfffffdg35/9bffff9afffffaffff9bg23/eg16/9g443/dffffff7g11/7fffffffffddfffff",
  "dffffff7g28/97ffff9fffffbbfff99bffffbbffffb7fffbbffffbbbg35/3g11/7ffffdfdffddf5fffdfff",
  "fdg12/bfdg14/99f5ffff7ffffb37ff99bdfffbfdffbbffffbfffffbb37g26/ddg10/dffdffffffff99fdf",
  "fddfdffdff7ffdffdff9ff7ff9g32/7g14/bfffffbfffffbbg13/7fffff7g14/9ffffffffdg23/effdffcg",
  "26/dff5ff9g14/cfffffeffbfffffbg20/5fffffefffffffffdg10/dfbfffffffff99bdffdd75ffddffffd",
  "f75ff993ffffff7g20/dfbffffbffffbfbfffffffffbg11/bb3g12/7fffff5g14/efffffcffdffffbg15/c",
  "efcffeeg10/cg17/9dbdff9ebfffefffffbfbffffefcg14/afbeg15/cfdfffffffffdffffffefffffeffff",
  "f3fffffag10/dg11/b3ffff9g29/bag11/bfffffeg28/9g16/afbfffefag10/dfdfffcedfffffffffeffff",
  "b9bdffe9fdg21/affffeeg11/abfffeaag24/dfffeg22/efbfffffffffccffffde7fffffffffce7fffdd3g",
  "21/b93ffff8bfffffffff9dbfffffbfffaf3fffffffffeag28/dg11/dffdg14/dff7ffdff5fffff7fffff5",
  "ff9df5g14/9df7ffbg11/9ffdffffffffbfffffbfffffbff7g17/7g23/dffffffffb9fdffcefffffcf5fff",
  "fffff9df5ff8ffdg14/bbf5ffffffffeaf7ffaafffffefdg14/ebf7g40/afffff6fffffbfffffeeffffeeg",
  "11/7g28/2g11/beg23/6g11/6fffff6fffffffffdffffff7g16/9bffffd7ffffdg10/b97ffffdg18/3fffb",
  "93fffff7g10/bbffffb3ffffbfffffb7g28/dffffffafffefadffffag10/d75ffeeeeffee64ffbbf7ffa9f",
  "dg14/b935ffbf6ffffaf6fff8bcfffabcffaa6effbbffffaag13/4fff8f4g16/6g11/6fffffedffff6g24/",
  "4g16/7g18/dfffffcffffeeg10/eeg11/6g14/ddffff8f2fffcfadffff2fff8fadffccffffcce6ffcf6fff",
  "9d35fffdf6g14/dd7fff9cbfffee26fffffffffebcffeeeeffbfffffbf37g11/cfffffcg22/bdffff2g11/",
  "6g11/64ffff7dg22/35ffff2fffffaeg28/2g18/7g16/7g24/4g10/ecffff35fffff4g16/b7g10/26g10/b",
  "dg17/6g11/4g14/dfffffafafffefefffffffffafafffefefffefefffcfffffffbfff8g17/9fbfffdfefff",
  "ffafffbfbg21/bfag52/dfdfffdfcg11/cfff9fdfffbfeg17/dfff8fffffafffffcfcfffefefffefefffbf",
  "ffffefeg15/cfc"]

/-- Packed bitset 30 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask30 : Nat := sunMask% [
  "g302/9ffffffffdg11/dffffffffefeg33/dfffffffefffffffffag11/effeffffffffbg74/cfffffdffff",
  "fcg35/eg75/cfffffdfffffeeg10/bfffffffeg34/bfffffbffffefeg27/9g180/eg47/bfffffafffffag4",
  "90/dg35/dg35/9g12/bffffbbg10/b7ffffbfffffbg55/dfffdfffffdg17/bg30/37fffbbffffbfdfffbg1",
  "1/bf7g26/dg23/dffdffdfffffdff7fffffdff9g53/bfffffbg41/bffffffffdg29/cg62/bg47/dfbfffff",
  "ffffdffdffdf7fffdfffffff75g32/dg13/bfffffffffbg11/bg35/efffffeffdg20/efffffeeg31/dfffe",
  "ffffeg12/efdg14/effeg15/eg11/dg84/ag11/bg34/dg16/efffffefbg16/eeg10/effffffbfffeg29/ee",
  "g11/ebffffeg29/eg22/eg11/cfffffde7g15/ddg22/bffffffeg10/bg11/af7fffffffffeag40/dg23/dg",
  "18/dg17/dffffbg11/bg11/bg66/dffffcefffffcf7fffffffffdffffeg17/bbg17/afffffeg16/ebf7g40",
  "/bg17/efffffeg78/7g51/dg11/dg10/bffffffdg22/bg18/bfffffbg41/dg12/bdg16/7g11/77fffbffff",
  "f9g16/bdbdg11/7fffffffffbbdffff7fffbbffffbbg17/bg42/7g66/dfffffeg11/eg26/ddffffdfffffd",
  "fbdg14/ddfffffff7ffff7fffbdbdg20/dfffff9fffffff77g10/bdffffffffbffffffff7g40/bdg29/4g2",
  "8/bdffffbfffffbg102/dffffbdfffffdg28/2g11/bdg324/"]

/-- Packed bitset 31 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask31 : Nat := sunMask% [
  "g302/dfbfffffbg12/dg10/eg15/9g17/dfffffffefffffffffbffeg11/effffffffbfeg60/eg11/cffbff",
  "ffffffeg41/effbg11/bg20/dg33/deffffdfeffffeg10/bfffffffeg21/9g12/bffffffdfffffeg27/bfd",
  "g160/bfffffeg16/dfffffdg35/dffffffefffffag29/eg460/dffffff7g28/dffffff7g28/9fffffbg10/",
  "bbbg10/b7fffbbffffbfbg35/3g18/dfffffffffdg35/bffffff7ffffbb7fffbbg22/bf7g26/ddg22/ddfd",
  "fffdfdffdff7ffffffff9fffffdg32/7g14/bfffffbg26/7g53/eg122/dffdffdf7fffffffffdf7dffdfff",
  "fffff7g34/bfffffffffbg32/5g44/eg17/eg24/effffeg14/cg14/effeg17/dg94/eg65/bfffffag16/ee",
  "g10/eg10/eg24/eg23/eg238/9g17/ddg28/bg199/bg17/efffffeg53/beg23/6g63/dg10/bbg29/9g65/d",
  "ffffffbfffffbg16/dfffffeeffffefefffbfffff9g17/9bg12/efffabefffffcfffffffffbfffffag17/b",
  "g36/edffff6g66/dfffffeg11/eg26/dfffffdfffffffafffffffffcfedffcg13/efff9ffdg20/dfffff9f",
  "ffffefeg12/dffeffeffbfffffbg20/dg22/bg17/eg12/cg40/eeg100/eeg40/ag12/dg17/eg80/bg17/9f",
  "bfffdfffffffbfffbg23/bfbg52/dfffffdfdg11/dfff9fdfffbg23/dg56/"]

/-- Packed bitset 32 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask32 : Nat := sunMask% [
  "g304/bfffffbdffffefffffbdfffff7ffffeg33/dfffffffefffffffffbffeffffffffbfeeffffffffbg62",
  "/eg11/cg11/cg35/efffffdg35/dg41/effffeg10/bfffffffeg21/bg12/bg12/eg27/bg162/bfffffeg65",
  "/efffffafffffbg556/bfffffbg10/bbbg10/b7fffbbffffbbbg35/bg11/7ffffffdg45/bg11/bb7fffbbf",
  "fffffdg15/bf7g26/dg32/dffdff7ffffffff9ff7ffbg47/bfffffbfffffbg20/7g14/dffffffffdg29/cg",
  "56/bg32/eg20/dg11/9bbdffdf7g11/7dg39/bffffbfbfffffffffbg11/bb3g18/5g23/dg21/efdfffeg10",
  "/eg17/bffffffeffffeg14/dg14/affeg15/efdg63/bg29/bag17/eg28/bg18/bfffefag16/eeg10/eg10/",
  "ebg47/ag29/eg166/dg41/bg23/bg23/bg65/bbffffcefffffef7g11/7ffag30/bfffffag22/ebf7g40/af",
  "ffff6g11/efffffeg12/7g40/beg23/6g51/bbfffff7g15/bg25/bffffb7g22/bg11/b7g35/bfffffbdfff",
  "fbg11/7g11/7ffffbf7fffbg17/bbg10/bf7fffbfffffffdffff7ffffbfffffbg17/bg37/dg71/dfffffeg",
  "11/eg32/dfffffcffdffffefffffffffeeffffdeffffffefffbffdg20/dfffff9effffffeg12/dffffffff",
  "bg26/cg22/bdg16/7g11/65fffffdg28/6g35/7g71/eefffffdfffffdg28/ag65/bfffffefffffffffbfaf",
  "ffffefffffeg15/bg17/9fbg11/afffbfbg21/bg165/"]

/-- Packed bitset 33 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask33 : Nat := sunMask% [
  "g302/dg20/dg10/eg15/dg17/dfffffffeg24/eg10/eg54/dg17/cg11/eg41/eg35/dg33/deffffdfffffd",
  "eefffffffffbfffffffeg34/bdffffbdfffffeg10/7g12/efffffdg160/bfffffbg11/eg53/afffffag29/",
  "eg460/dffffff7g22/dfffffdg35/97ffffdg23/b7ffffbffffffbg35/3g16/dfdffddf5fffdffffdg43/b",
  "7ffd9bdfffbg17/bf7g26/ddg22/ddfdffddfdffdff7ffffffffdfffffdg95/dg32/effdffcg32/dg79/bf",
  "ffffffffdffdffdf7fffffffffdf7dffdg43/bg36/7fffffdg14/eg29/cg41/deffffeg12/efcg14/effeg",
  "17/dg16/eg28/dg48/ag11/bg34/bg16/efbfffffbg16/ceg10/efffffdffffeg24/effffeg13/bfffefbg",
  "63/cfffffde7fffffffffdg31/7ffffcg10/ddg10/ef7fffffffffeag58/dff7ffdg14/dffdff7g15/dg16",
  "/dffdg23/7g184/bg17/efffffeg53/bg88/dg17/dg23/dg17/bg47/dffffffafffffbg30/efffbffffe9g",
  "17/dbg12/efffffffffabfffebg10/eeg13/efffbg36/edffff6g41/7g24/cfffffeg11/eg11/6g14/dfff",
  "ffdfffffffbfffffffffdfffffdffffffff7ffdf7fffdffdg20/df7fffdffffffff7g10/bdg17/7g11/dff",
  "fffdg53/cg28/bfffffbfffffeeg89/7g23/6g16/bg11/36g10/bdg17/7g195/dfdfffdg13/cfff9fdg27/",
  "dg11/dfcfffffefffffeg11/eg17/d"]

/-- Packed bitset 34 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask34 : Nat := sunMask% [
  "g27/dfbfffeffffdefffffdg10/d9fbffeffeg14/d9ffffe8ffffebfbffebfaffffffffddfeffffffffeaf",
  "ag50/decfffcecfffbbefffdedfff9bffff8eg16/9bdffffeefffffffffeg11/bg11/ebg10/bfdg23/bfff",
  "ff9fffffffffdfd5ffdfdfffbfafffffffffdff5ff9g25/dfffffe6ffbffeffffffffdffcg10/eg11/bg36",
  "/bffccfdfffefefffffffffefcfffbfbfff8fag20/effffffbfbg11/cffcffcfffffffffbfbg17/dg29/df",
  "ffdeffffffefffbafffff6eg11/bg15/b3ffff9g11/b3bfffff9fffdfcfffffffffbfbg17/dg160/bfffff",
  "ag15/dfdffffaafffdfdg10/eg16/dfdfff8fcfffefafffaabg21/efeg11/dg23/7g10/df1ffff77fffdf7",
  "ff99bfffdff5fffffffffdf7g15/dg11/b3fffbfbffffffdfff9fdffbbffffbb3bffffffffbf5ffffffdg1",
  "52/ddffffffbfffffbffffdf3fffdfdffddd5ff9fbfffdff5ffbg29/bf7ffffb3fffff77ffffffff99fdff",
  "ffffffbf7fffffffffbf1ffffff7fffffffffdffffff7g12/dfffffffffdddg10/6cffffffffebfeg15/95",
  "ffff9cfffffffffbbbafffff8fffbfeffbbffffaf2affffffffbf9g23/3g12/5ffff55ffddfdfff9bfffdf",
  "dg12/7g15/bffffff7fffffb7fffbf7ffffffffddfffffbg18/5g15/ddg12/8ffffdf9ffddcdfffcc4ffdf",
  "efffffffff9ff3ff9ffag20/deefffffa6g20/bfffffbfbbg10/bffffff7g16/3fffffbg11/7g17/eg12/e",
  "g14/bg19/3affffffffbg25/7g15/dg20/3ffdf7fffffffffbbffffff7dffdffffffff7g22/7ffffbfbfff",
  "f33ffffffff9ffdffffffffbbbg11/3ffffff5g22/dffffffbg10/dfffbg17/ag17/bfbfffaedfffefffff",
  "bfbbfffff8g14/affaffffffffbf9ffffffdg29/7ffffc5fffffffffdg11/dg30/effffffefffff7fffffd",
  "g35/5g16/bfffff8ffffdf9fffdddfffccg10/efffffdfdffecfbg21/cg19/bfffdg13/bg10/dg160/dfff",
  "fffbg39/9fffff9g17/ddg28/9dg10/bfbg185/bffffff7fffe6ffffeefffffag10/bf3g27/ag11/bb3g21",
  "/efeg57/dfdffb9g10/bbg23/9fffff9g28/bg26/dg16/bfffffbffffdf9fffeeffffdfffffeaffffeffff",
  "fff5fffcg17/dbg12/afffeb3fffffcg15/efag50/df5dffefeg21/cg17/df5g15/eff6fffffdfffffcfff",
  "fffffeffeg10/7g29/afffffffffef5dffefcg11/cfffbffdg22/3fffafffffefffffeffefffffdffeffcf",
  "fffffffbg11/bf9ffffffdg16/bfffff9ffffff9fffff7g16/75g28/1fffff7fffff7g29/7bg17/dg16/bg",
  "23/d7g11/7fffff1fffff7g28/37ffff7ffffff9g28/9ffffffdg22/eg11/efffefefffffafffffffff9ff",
  "fff8g17/9fbfffff7fffef3fffbg23/af2g11/3g36/5fffdfffffcf4fffffffffef5fff9fdfffff7g15/9f",
  "ffff8g13/efffffefffffcfffffffffefeg18/"]

/-- Packed bitset 35 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask35 : Nat := sunMask% [
  "g310/9fffffffffdffdg10/efffffffffdff5ffdg38/eg11/eg10/eg51/cffdfffffeg11/cg11/eg20/eff",
  "ffffffbg11/cffeffeg29/dg34/effffffeffffeg34/b3ffffbg11/bbffffff9fffffeg190/bfffffag22/",
  "eefffffdg10/eg24/efffffaffffabg23/eg467/7g12/dg22/7dfffffffffbg17/b7ffffbg11/bbffffff9",
  "fffbg12/bg11/9g23/3g18/dg14/dfdg12/7g15/bffffff7fffffb7fffbf7g34/dg29/9ffffff9ffdffdff",
  "fffdffdg11/dff7ffdg23/dfffffffb7g40/bffffff7g101/eg71/bffdf7g17/7dffdffffffff7g22/7fff",
  "fbfbffffbg42/5g22/dg39/eg19/bfffeeffffefffffffbffffffcg14/effeg10/9ffffffdg34/eg125/bf",
  "ffffaffffff9fffffdfffeeg10/efffffffdffeeg23/eg19/bg196/bg39/dfffffdg61/bg185/bg10/e6ff",
  "ffeefffffeg12/7g27/ag11/bb7g21/efeg59/dg39/bfffffbg55/dg16/bfffffbffffffbg15/eeffffeg1",
  "1/eg31/afffebffffffeg15/eg52/df7dffefeg21/cg19/7g15/eff6fffffdfffffeffffffffeffeg40/ef",
  "ffffffffeffdffeg13/cg33/efffffeg14/dffeffeg22/dffffffdg22/9ffffff9fffff7g16/7dg28/7fff",
  "ff7g35/7g18/dg16/bg24/7g17/7fffff7g28/b7ffff7ffffff9g28/9g63/dg25/bg11/bg29/bg11/bg36/",
  "dg11/dg11/dfffffdg21/bg62/"]

/-- Packed bitset 36 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask36 : Nat := sunMask% [
  "g39/eg41/bfffffag35/ag58/cg17/dfffffcg59/eg43/dg33/dff5ffdg31/e6g14/dg13/eg72/dg32/eff",
  "ffffffbg11/cffcg32/dg41/efffbffffff6eg27/b3ffffbg19/bg196/bfffffag22/affffffdg10/eg30/",
  "bg65/7g33/dffdg11/7g27/bbg16/bg11/bg12/5ffffffdg160/bg12/3ffffffffdfffffdfffffdffdg34/",
  "7ffffbbg48/7g16/7g12/dg11/dg10/6g28/b7ffffbeg18/8fffbg10/efag11/9g23/3g12/5ffffffffdff",
  "dfffbg19/7g15/bffffff7g21/dg25/dg29/8ffffff9fffffffffefcffdg11/dff7ffdffeg29/6g28/bg11",
  "/bffffff7g173/bg15/bg10/dffffffff7g22/7g21/dg12/bbg11/3ffffff5g22/dg59/bffffeg19/cg14/",
  "eg13/9ffffffdg160/bfffffaffffff9fffffffffeg19/dffeg44/bg196/bg45/dg47/dg13/bg185/bg16/",
  "eg19/7g27/ag35/eg61/dfffbg41/bg55/dg16/bfffffbffffffbg15/eg17/eg31/ag11/eg15/eg58/eg23",
  "/cg19/7g24/dg14/eg43/eg15/eg13/cg33/eg20/dffeg25/dffffffdg16/bfffff9ffffffbg22/7g29/7f",
  "ffff7g114/7fffff7g29/7g11/9g28/dffffffdg56/dg25/bfffff7fffffbg29/bg60/dg11/dfffffdffff",
  "f7g15/bg62/"]

/-- Packed bitset 37 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask37 : Nat := sunMask% [
  "g33/efffffeg16/dfffffeg24/ag10/ebg22/eag180/bfffffdfffffffffdff5ffdfdg15/dff5ff9g25/df",
  "ffffffffbffeffffffffdg13/eg51/dffdfffffeg11/dg32/effffffffbg11/cffcg32/dg29/dffffeffff",
  "ffeg10/7g54/9g196/bfffffag22/effffffdg10/eg24/efffffaffffabg23/eg48/5g20/dffdg11/7g382",
  "/7g12/dg23/dg33/bdfffffffffbbbbfffff9fffbffffbfffffbf3g35/3g17/75g16/dg12/7g22/7g10/bg",
  "66/8ffffff9g10/ddffdg11/dff7ff9ffeg20/deffffffa6g20/bfffffbfbg18/7g173/bffdf7g17/7dffd",
  "ffffffff7g22/7g11/3fffffffff9g11/bbbg18/5g22/dffffffbg32/ag23/eedfffefffffbfbbfffff8g1",
  "4/ag20/dg29/7ffffe5g124/bfffffaffffff9fffffdfffeeg18/dffeg241/bg39/dg53/9g11/bfbg185/b",
  "ffffff7ffff6ffffeeg18/7g27/ag11/bbbg21/eg61/dg45/bg28/bg26/dg16/bfffffbffffff9fffeeg10",
  "/eg13/dfffeg31/afffebbfffffeg15/eg52/df7dffefeg21/cg59/eg43/efffffffffeffdffefeg11/cg3",
  "3/eg20/dffeg11/bg20/dg22/9ffffff9fffff7g16/7g35/7g35/7g18/dg40/dg18/dg34/bfffff7g65/eg",
  "11/efffefeg15/dfffff8g29/efbfffbg23/afbg60/dg11/5fffffdfffff7g78/"]

/-- Packed bitset 38 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask38 : Nat := sunMask% [
  "g176/deffffceg22/cg18/bfffffeg10/eg23/eg43/9g72/7fffffeg22/eg11/bg39/cffdfffffeg11/cg1",
  "1/eg20/effffffffbg11/cffeg32/dg33/deffffffefffbg19/bg15/b3ffff9g11/b3ffffffbg15/bfbg17",
  "/dg160/bfffffag22/affffffdg10/eg30/bffffbbg23/eg395/7ffffbbg41/3g16/dffffff7g22/dfdg10",
  "/6cffffffffebg17/b7ffff9eg18/8fffbg12/bbg10/9g23/3g18/5ffddfdfff9g19/7g15/bffffff7ffff",
  "fb7fffbf7g34/dg16/dg12/9fffffffffddddfffdf5ffdg17/dffbg28/bg41/bffffff7g100/3eg34/7g39",
  "/dg32/7g22/7ffffffbffff37g41/5g82/bffffeg12/bffffffcg14/effeg10/9ffffffdg160/bfffff8g1",
  "0/dddfffcg11/eg10/eefbg21/cg19/bg28/dg160/dffffffbg45/dg61/bg202/eg47/ag11/bb7g21/efeg",
  "57/dfdfff9g35/bg61/dg16/bfffffbg16/dfffffeg17/eg31/afffebffffffeg15/efeg50/dfddffeg23/",
  "cg19/7g18/6fffffdg14/effeg10/7g29/efffffffffefddffeg13/cg29/bfffeg11/effefffffdffeg25/",
  "9ffffffdg35/7g17/dg28/bg42/bg34/bg24/7g23/7g29/7ffff7ffffff9g28/9g89/bfffff7fffff3g29/",
  "bg52/dfffffcfdfffffffffefdg27/bfffff8g13/efffffeg15/efeg18/"]

/-- Packed bitset 39 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask39 : Nat := sunMask% [
  "g14/df5fffffag10/a7ffffe6fffffdfffffffffdbffffeg17/dbffffdeffffeg29/eag180/9fffff9dfff",
  "ff5ffdfb5ffdfdg11/dfffdff5ff9g17/dfdfffffcfffffffffbffeffffffff9ffcffffffffbfag39/eg11",
  "/affffffffeg11/cffffffff9ffcg29/bffaffbfffffcff8ff8ffffffffag20/dg34/ebffff7eg10/7ffff",
  "bfbfffffeg21/bg19/afffffeg188/dfbfffcfag15/dfdffffedfffdfdfffbffffffeg16/dfdfffbfefffe",
  "eafffaebg21/efeg33/dfffffeffbfffff1g11/7ffdff5ffdffdffffffffaff5g26/eg14/9ffeff9ffbg33",
  "1/5fffdffdfffffdg17/dfffffdfffffffffbg17/bdffffbg10/bbbbfffff9fffbffffbbffffbf3g18/dg1",
  "6/3g18/dg10/dfffffdg12/5g15/bffffff7ffffbb7fffbbffffffdg15/bg28/dfffffdfdfffdf99fffff1",
  "g10/ddffdff7ffffffff9ff3ff9g23/dfffffffb3g20/bfffffbfbg18/7g23/bg29/eg11/eg35/afffffff",
  "fbg32/effffffffdfffffdfffffdffdffffffff9bb5ffdf7fffffffffdf7dffdffffffff7g27/bfbffffbf",
  "ffffffff9ff9ffffffffbb3g18/5g22/ddfffffbg15/efdg14/ag17/bfbffffedfffefffffbfbafffff8ff",
  "bffbffffffffafbg16/efdg23/9fffff1ffff23g11/7fffffffffbfbfffbf4g27/bag12/ag35/4g16/bfff",
  "efaffffff9fffffdffffeg18/dffeffdg21/ag23/af8g27/efcg160/9fffdg35/9fffffdg17/dfdg27/9g1",
  "1/bfbg185/bbfffff7fffa2bfffeeg16/bf3fffafeg21/ag11/abag21/ag19/eg16/5fffffbbg16/5dffff",
  "fdfffffdffbbfffffffdg16/9ffffb5g22/bfbffbfffffff7g18/dg16/bfffffb9fffff9fffa2g10/effff",
  "ff7efffbf1fffag24/6ffffaf2fffabafffff8fffff4fffbfffffbg34/dfdg15/df75ffef6g21/cg17/dfd",
  "g24/efffffcffffffffeg29/dg11/eg11/8ffdffefefffdfffffffcfff9ffdg20/dfffff9fffffefeg12/c",
  "ffcffcffbfffffbg20/cg14/dfffffdf9ffffff1ffbff3ffff6fffffffffdf6g29/dfff9f4fffffeg27/bf",
  "7g18/dg16/9g12/bg23/efffff9fffffdg28/ag48/cg16/9fffffefffffffff9fafffefeg15/dfffff8g17",
  "/df9fffdfdfffefafffbg11/9g11/afag35/9g12/5ffffbffffff5g11/5fffbfdfffff7g15/b9fffffdfff",
  "fbb7g17/7fffbg26/"]

/-- Packed bitset 40 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask40 : Nat := sunMask% [
  "g304/bfffffbdg10/bdg26/dg35/bffeffffffffbffcffffffffbfbg60/eg11/effffffff9ffcg29/bg14/",
  "bffaffffffffbg20/dg40/7eg15/bfbfffffeg47/eg188/dfbfffcfeg15/dffffffeg17/eg16/dfffffbfe",
  "fffefafffaebg556/bfffffbg10/bbbbfffffffffbffffbbffffbfbg35/bg48/7g15/bffffff7ffffbb7ff",
  "fbbg22/bg28/dfffffdg26/dffdg11/9ff3ff9g32/3g20/bfffffbg20/7g53/eg56/bg41/dg14/dfffffff",
  "f9bbdffdf7g11/7dffdg36/bfbffffbfffffffffbff9ffffffffbb3g18/5g23/dg21/efdg14/bg17/bfbff",
  "ffeffffeffffffffeg20/afbg16/efdg23/9g41/6g28/ag48/6g16/bfffefag17/eg70/afag27/efeg164/",
  "dg35/9fffffdg47/bg199/bbfffffffffaabfffeeg18/3g27/ag11/abg22/eg42/bg17/7g15/bg25/bffff",
  "f7g35/7g35/bfffffb9g10/bg17/7g42/3fffffbg11/7g65/dg77/eg50/eg17/efefffdfffffffefffbffd",
  "g26/9fffffffeg15/effcffbfffffbg20/cg14/dfffffffbfffffffffbffbffff6g11/6g33/9f6g33/bf7g",
  "72/efffff9fffffdg77/eg16/bfffffefffffffff9fag27/9g17/dg13/afffbg23/bg37/bg17/bffffff7g",
  "15/bfdfffff7g16/bg10/bb7g17/7g30/"]

/-- Packed bitset 41 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask41 : Nat := sunMask% [
  "g33/efffffeg16/dg30/eg34/eag180/bfffff9dffffffffdff5ffdfdg11/dfffdff5ff9g25/dfffffffff",
  "bffeffffffffdffeg10/eg39/eg20/eg23/eg29/bg14/cffeg29/dg34/effffffeg10/7ffffbfbg53/eg19",
  "0/bfffcfbg15/dffffffeffffdfdfffbffffffeg22/bfffffefbfffaebg21/eg44/bfffff5g14/dfffffdf",
  "fdg11/7g382/7ffffffdg29/dg33/bg10/bbbbfffffffffbffffbbffffbf3g35/3g35/dg12/7g22/7g63/d",
  "g11/df99fffff9g10/ddffdg11/9ff3ff9g23/dfffffffb7g20/bfffffbfbg18/7g152/dg11/dffdffffff",
  "ffdg19/7dffdffffffff7g34/bfffffffff9g11/bbbg18/5g22/ddfffffbg32/bg24/edfffefffffbfbbg2",
  "0/ag18/efdg23/dfffff3fffff7g21/bg35/bg66/bfffefaffffff9fffffdffffeg18/dg51/afeg27/efcg",
  "160/bfffdg35/9g53/9g11/bfbg185/bffffff7fffe6ffffeeg16/bf3g27/ag11/bbg22/ag19/eg23/bg17",
  "/dg14/bbg29/bg28/bg26/dg16/bfffffb9fffff9fffe6g10/effffff7g10/eg31/efffefbg11/eg62/df7",
  "dffefeg21/dg59/eg41/eg11/cffdffefefffdfffffffcfff9ffdg26/9g23/cffeffffffffbg20/cg22/9f",
  "fffff9fffff7g14/df7g35/7g33/bf7g18/dg59/dg106/eg11/efffffeg15/dfffff9g25/dfffffafffbg1",
  "1/dg11/bg50/7g27/bfdfffff7g22/dg55/"]

/-- Packed bitset 42 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask42 : Nat := sunMask% [
  "g14/dfffffffag10/ag12/dfffffffffdg29/deg34/eag180/bfffff9dffffffffdfb5g20/dff5ffdg35/b",
  "ffeffffffffbffcg95/eg29/bg17/ag29/dg52/7ffffbfbfffffeg47/eg188/dfbfffcg24/edfffffdg10/",
  "eg22/bfffffffbfffaebg21/eg35/dfffffeffbfffff7g17/5ffdffdg11/7g26/eg17/effdg405/bg10/bb",
  "bbfffffffffbffffbbffffbf7g35/bg29/dfffffdg12/7g22/7g63/dg13/99fffff1g14/dg11/9fffff9g2",
  "3/dfffffffbbg20/bfffffbg20/7g310/ddfffffbg15/eg16/bg24/edfffeffffffffeffffffffbffbg27/",
  "efdg23/9g23/7g112/bfffeffffffffbg81/afeg27/efeg164/dg35/9g53/bg206/7fffafbg21/bf3fffaf",
  "eg21/ag11/bg23/ag42/bbg32/bg31/5g24/bg10/7g41/b9fffff9ffff3g17/7ffffffbg41/bg11/7g65/5",
  "g77/cg50/eg11/9ffdffffffffdfffffffcfff9ffdg26/9g23/effcffbg26/cg14/dfffffff9ffffff1ffb",
  "ff3g14/df6g35/4g33/bf7g72/efffffdg83/eg16/bfffffefffffffff9fag21/dfffff9g31/afffbg11/b",
  "g11/bg55/bg22/bfdfffff7g22/dffffbbg18/7g30/"]

/-- Packed bitset 43 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask43 : Nat := sunMask% [
  "g304/bfffff9fffffffffdffdffdfdg21/9g25/dfffffffffbffeg11/cg10/ag60/eg11/cffffffffdffeg",
  "29/bg11/cfffff8g29/dg41/eg15/bfbg27/bg19/bfffffeg190/bfffffeg17/dffffeffffffdg10/eg24/",
  "efffffaffffebg23/eg467/7g12/dg23/dfffffffffbg17/bfffffbg10/bbbbfffff9fffbffffbbffffbfb",
  "g35/3g18/dg16/dg12/7g15/bffffff7fffffb7fffbbg51/dg13/9ffffff9g10/ddffdg11/9ff3ff9g23/d",
  "fffffffb7g20/bg26/7g53/eg47/affffffffbg41/dg23/dffdg14/df7dffdffffffff7g27/bfbffffbfff",
  "ffffffbff9ffffffffbbbg18/5g22/dffffffbg32/ag17/bfbffffedfffefffffbfbffffff8g14/ag20/dg",
  "29/1ffffeg22/bfbg33/bg13/bg35/5g16/bfffffaffffffbg10/eg21/eg24/eg23/eg232/9fffffdg47/b",
  "g11/bg187/bffffff7fffeeffffeeg16/bf3g27/ag11/bbbg21/eg76/bbg29/bg28/bg43/bfffffbffffff",
  "9g22/7ffffff7g35/bffffbbfffffbg68/dffdffef6g21/cg50/cffffffffeg53/cffdffeg13/cfff9ffdg",
  "26/9fffffefeg12/cffeffcffbfffffbg20/dg22/9ffffff9g10/6g11/6g35/4fffffeg29/7g18/dg16/bg",
  "36/efffff9g34/ag48/dg22/eg11/efffefeg15/dfffff8g19/bfffffdfffffafffbg23/bfag48/5g11/5g",
  "11/5fffbfdfffff7g15/bg62/"]

/-- Packed bitset 44 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask44 : Nat := sunMask% [
  "g182/ceg11/effffdbffffebg16/dbfffffeg10/cff7fffffcfffffbffffffffeff6g15/bf3g22/cg23/eg",
  "15/dg17/dfdfffffeffffff7ffffdeg22/e7g50/ecfdfffefeffffffffeefcfffbfbfffdfeg15/dffffeff",
  "ffffbfbfffffffffafcffeffbfffffffffbfbg15/bfdg33/deffffdfcfff9ag10/bfbfffffag15/b3ffff9",
  "fffffffbfffb3dffffb9g15/bfbg10/3ffffff9g160/bfffffag10/cdffffcfffff88fffffdg34/9afffff",
  "affffcfffffeg18/eg316/dg12/9g22/e9ffffeg35/c3ffffbbg10/edffffb3g11/7g11/1ffffbg11/dfff",
  "fff7g22/dfdg10/5dfffffffffbg17/95ffff9g17/b99fffb7ffffbffffffbbg10/1ffffbfbg16/3g18/df",
  "fddf5fff99fffdfdg28/bffffff7ffffbb7ffd93dfffbbg10/bfffffbf7g15/bg10/ddffffffbfffff9fff",
  "ffffffddddfffdf5ffdg11/dffbffdg23/dfffffffbg10/bbfffffbg23/bffffff3g16/2fffffcg27/dffc",
  "g26/dfdfffdf2g11/54ffff9fffff7g23/1g29/bfffffffffdffdffdg11/df7dffdffffffff7g22/3fffff",
  "fbffffbg12/bg29/5g14/efag27/cf8g15/cg19/bffffebg11/bffffefcg17/eg10/9ffffffdg16/eg17/c",
  "g10/dg42/efffffeg11/dg51/efbfffff8g10/dcdfffcfdfffddffffefffffdfdffeffbg21/cg18/bbffef",
  "bg23/dg160/dffffffbg24/7ffdfdg12/9ffdff3g14/ddffffffbfffffbg11/ddffffbg11/b3g17/3g166/",
  "eg16/effffffag10/bfbg27/ag11/b37g21/ef6g15/bfbg39/dfdfff9g11/bfbg21/9fffffbg17/bg37/9f",
  "ffffffffdffffffafffffag16/dfffffaaffffefefffbfffff9g17/9bg12/afff8bffffefffffbfffffbff",
  "fffefeg34/eg15/cfcdffcg23/cg17/df5fffcfefffffffffcfd4ffffddg14/effeg10/7g15/dg13/8ffff",
  "fffffcfcdffdfffffff2fffcf4g12/6g14/df1fffcfffffffe7ffcff4ffff9dffeg25/9ffffffdg16/ag36",
  "/cg28/9fffffbfffffeg41/dffffff9g16/bg22/df7g11/efffffbfff9f2g27/bf6fffd5ffffbf9g17/6g1",
  "0/1ffffbg10/dg37/7fffdf7dffdff9fffffbg14/dfbfffff7fffff3ffffffdg22/3g11/3ffffff9g33/df",
  "ffffcfcfff9fffffefcfffbf9fffbfbg15/bfffff8g11/9fcfffffeg15/efeg17/9"]

/-- Packed bitset 45 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask45 : Nat := sunMask% [
  "g334/eg33/dfdfffffeg35/e7g50/ecfdg15/efcfffbfffffdfeg20/eg18/afeffeg12/bg17/bfdg33/def",
  "fffdfdfffdag40/bg12/bdffffbdg35/dg160/bg22/dfffffdcfffffdg34/9afffffeg29/eg460/dffffff",
  "7g22/dg12/5g28/95ffff9g23/bfffffbffffffbg16/bg18/3g18/dffddf5fffd9fffdfdg28/bg12/b7ffd",
  "9bdffffbg10/bfffffbf7g26/ddg22/ddddfffdfdffdg11/dfffffdg97/6g36/cg34/6g17/9g69/dffdffd",
  "g11/df7dffdffffffff7g22/7g54/dg14/efeg27/cfcg58/efcg17/eg17/dg45/dg48/eg63/efbg17/efff",
  "fcfdfffffffffefffffdfdffeg24/dg18/bfffefbg216/7g17/dfffff7g15/dg25/dg17/7g208/eg53/bg8",
  "8/dg35/9fffffbg17/bg47/dffffffag22/dfffffeaffffffefffffffff9g17/dbg12/efffffffffefffff",
  "bg11/efeg50/cffdffeg23/cg19/5g15/cfdcffffddg14/effeg52/dg11/7fffff5g42/7fffffdffff9dg3",
  "5/dg16/eg65/9fffffbfffffeg88/df7g21/9f6g29/6fffddffffffdg17/6g15/bg48/7fffdf7dfffffdg2",
  "0/dfbfffff7g12/dg22/7g18/dg33/dfffffdg13/cfffbg29/9g11/9fcfffffeg35/d"]

/-- Packed bitset 46 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask46 : Nat := sunMask% [
  "g182/ceg22/eg18/bg16/eg23/eg67/eg33/dfdg12/7fffffeg22/eg51/ecfdfffeg11/efdfffffffffdg1",
  "7/dffffeffffffbfbfffffffffafdffeg12/bg19/dg33/deffffffefffbeg18/bg15/b3ffff9fffffffbff",
  "fb3fffffb9g15/bfbg17/dg160/bg28/aefffffdg35/eg16/eg18/eg395/7ffffbbg11/dffffbg24/3g16/",
  "dffffff7g22/dfdg10/7dfffffffffbg17/95ffff9g17/b99fffbfffffbffffffbbg10/9g23/3g18/dffdd",
  "fdfff9g35/bffffff7fffffb7fffbfffffbbg10/bg34/ddg22/ddddfffdf5ffdg17/dg31/bg11/bg36/7g5",
  "0/dg29/dg19/7fffffbg29/5g72/7g22/7ffffffbg47/5g14/efag27/cfeg35/bg17/bffffefcg17/eg10/",
  "9ffffffdg158/efbg16/dddfffcg11/eg10/effbg21/dg18/bbg28/dg160/dffffffbg45/dg17/ddg24/dg",
  "17/bg202/eg47/bg11/bb7g21/efeg57/dfdfff9g35/9g23/bg37/dg16/ag22/dfffffaeg16/9g17/9bg12",
  "/afffabffffefffffbg11/efeg34/eg15/dffdffcg23/cg17/df5g15/eff6fffffdg14/effeg10/7g39/ef",
  "dg11/efffffeg33/effffffff7ffeff6ffff9dffeg25/9ffffffdg82/bg77/bg22/df7g23/7g27/bf7ffff",
  "7ffffff9g28/9g72/bg14/dfbfffff7g47/7g40/dfffffdfffffbfffffffcg11/bg15/bfffff9g13/effff",
  "feg17/eg18/"]

/-- Packed bitset 47 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask47 : Nat := sunMask% [
  "g310/dg23/eg15/dg17/dfdg41/eg51/effdfffffeg11/cg11/eg20/effffffffbg11/effeg14/bg17/dg3",
  "3/deffffffcffffag18/bg21/9g11/bbffffff9g15/bfbg17/dg160/bfffffag23/8fffffdg34/befffffa",
  "g29/eg460/dffffff7g35/7dfffffffffbg17/95ffff9g19/9fffbfffffbffffffbbg10/9g23/3g18/dffd",
  "dfdfffd9fffdfdg28/bffffff7ffffbb7fffbbg16/bg34/ddg12/9fffffffffddddfffdfdffdg11/dfffff",
  "dg23/dfffffffbg41/bffffff7g16/3fffffdg27/dg29/dfdg18/eg34/1g39/dffdg16/7dffdffffffff7g",
  "22/7ffffffbffffbg42/5g44/eg17/eg24/eg19/cg17/eg10/dffffffdg34/cg10/dg48/eg65/bfffff8g1",
  "0/dfdfffcg11/efffffdfdffeffbg21/cg19/bg28/dg160/dg52/dg17/ddg245/effffffag40/ag11/bbg2",
  "2/ef6g57/dfffffdg35/9fffffbg65/dffffffbfffffag16/dfffffeaffffefefffffffff9g17/9bg12/af",
  "ffabg22/eg52/dfddffeg23/cg17/df5g15/effefffffdg14/effeg10/7g29/dg11/ddg16/dg29/7g12/7g",
  "11/dg28/9ffffffdg16/bg36/cg28/9g11/eg48/dg16/bg24/7g11/eg11/2g29/6g11/9g17/6g10/9g63/d",
  "g23/dfbfffff7fffff3g29/3g11/3g40/dfffffdfcg11/cfffffdfffffbg15/bfffff8g13/efffffeg15/e",
  "feg18/"]

/-- Packed bitset 48 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask48 : Nat := sunMask% [
  "g182/ceg22/ebg17/bg16/cffffffffcfffffbg27/bg48/eg33/dfdfffffeffffff7g80/ecfdfffeg13/df",
  "ffffffffdg22/effffffffbfffffffffaffffeffbg27/bfdg33/deg10/dag34/b3ffffbg11/b3dffffb9g3",
  "5/dg160/bg29/cfffffdg35/eg388/ebffffeg36/7ffffbbg10/edfffff3g23/7ffffbg11/dffffff7g22/",
  "dg12/ddfffffffffbg17/9fffff9g18/99fffbfffffbg18/1g159/ddg22/ddddfffdf7ffdg17/dg187/9ff",
  "fff7g96/7g22/7ffffffbg17/bg29/dg14/efeg27/cfeg58/eg30/dffffffdg158/efbg17/eg10/ddffffe",
  "g10/effbg21/dg18/bbffeg25/dg192/7ffffdg18/3g15/dg24/ddg226/ag53/3g88/dg35/9g23/bg47/df",
  "fffffag28/eag16/9g17/9bg12/afff9bffffefffffbg64/dfffffcg23/cg17/df5fffcfefffffffffcfdg",
  "35/7g41/dg11/7g35/dg12/7fffff5ffff9dg28/9g23/eg65/bg11/eg88/df7g23/2g27/bf6fffd5ffffff",
  "9g28/1ffffbg48/7fffdffdg11/bg14/dfbfffff7g12/dg75/dfffffdfffffdfffffffcg27/bfffff9g11/",
  "9fcfffffeg35/d"]

/-- Packed bitset 49 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask49 : Nat := sunMask% [
  "f51bb1fe1f26f407e4fefaabf4022ff50af0f4f620f546e4f46e64f6222bfe2f30fffffff622a3fc9af8fc",
  "9afff53f33feaaaefea22g14/6a232fc0220ffffffff027cg144/151f319f132f0507a5fdbbb98d8aafc52",
  "a202726a22726a6557f75ffffff276230ffffffaffaa38d9ab805d22ff5126aafaaae0d82af053660f7466",
  "f27aa3f070222ffffff0ff26e9d1f31ccff66fffffffeafab8c8fafffffffac2f20aefff2cd6f648c0f288",
  "eafb8ffffffaeafa38cbfb88e9f2ffd8f62aeaffe8eaf2f8c2f62fd1f3faeafba8c8fafffffffff4f65dfd",
  "fff9f13aa8f07a6ffaaffaf022fcf8affff1733af2ea2fffe668f8222cf6232ffffffef6fe7ffffff8f933",
  "fff3f33ffbfbf8f822f8f26668ff62fffffff8f023fffffff9f13771d1ff5041ff7ffffffffafff041fff4",
  "c2ff4240ff4840ff4446fff14cff4g12/262ff79c9ffca6fffff70ff6febffe0c8fff042ff4040ffffffff",
  "f040ff4ffffff0ffff6151f310ff7238f8fadfeeeed8c8eff440f612f063324f6a1446f7524f6f52666f3f",
  "fffff2f26a3cc9eb944972ff71733aebeaf8c862f9caee9ffffff66f677262623ffffff0f1665g432/5f1b",
  "3f1533331537b5fdbbb915133fff3f33ffffff1517b1557ff5151771177f31g12/9f9bb937b37ff51333bf",
  "bbbfbd9bbf15337137333f3fb333951331ffffffff1375959b31a7333215f7b5fdaab955467fcdfaf8f726",
  "32f50eb04d6e74ffffff072230ffffff2732b38f9ab805b23ffd1337ffaabe0d82ff2522f005063f27a232",
  "554674ffffff1fff751d9fb11d1fb39d1fb5fdffbb1f1fbffffffffd1fb55d5fb15d7ff51d1fb1ffbfb9ff",
  "ffffbf3fb39d9fb9ddfffffd9fbbbfbfbfffffff1d3ffffd9fbf3fbfb3g12/3f1ff5g12/c417acfcbaa944",
  "122ffffffff416f84496a8c47f6cffffff4e323cffffff67b2abfcdab8cfffag13/5cf22f45326fc41f2ff",
  "fffff551f39ffffff4f126c1f1bf10fb3220f87a4fffaa90f022f4f0aa0ff16200f06a15fff754f466c0f6",
  "23fffffff2f22a38f9ab90f9fafff026affaaaf0f9f2f0f22612fff2f2fa2328f8aa8ffffff0f4f64fdbbb",
  "98fbbaa8dffadfdaba98daaafffffffafbeaa9dfea8cdeeec9daea98faabeffffffafaaab8fbab88dbaaff",
  "daaffffefee8daaaf8dbaea8daaffafafba8dbaa8ffffff8faaec15ff3144ff268cfffdfcffe905g10/34f",
  "f2266fff6ffffff04ff2006ff30ffffff26ffa38cfff8fffffff5ff22ffffff8cffaf04ff6004ff2ffffff",
  "f35ff35g10/64777f77ffffff3f67b6feeaab3e623f766a32366622ffffff766ef6366226f66abaffffffb",
  "773f3fefefffffffff7622abfeaae3ee22f7662f236f22f37f333366222ffffff3f6276151b31041f37fff",
  "fffffbbbb0f42ff440a316406711517b144fe758c8abf062231ffffff2722b38c9eb924f23ff5f733aeaeb",
  "fffffff1f2275060a3f26aaf3840331ffffff0f0ff5151bf91733fb5517fdfdbbff1f1fffffffff3737fbf",
  "55ff95dfffd5557fd1733f9ffffff373ffb9d9bf91593ffffffffbfbbff1f93ff9dbff9f5fbffffffff9d9",
  "bf9ffffff1f13fd9d9ffb041372fffffffceeef04026fc50a63251662f406e2446e6645c6664e227ffffff",
  "f2622e38d9afa0ff3fff50262aeaaee0e826g13/26e272151f7fffffff0f03669f5b71ffffff04c7a4fceb",
  "a9e4476f465b20accfa80547e0f46f642663222663b2ffffff267ba39cdbb844d76fffffffeeebae0cf32f",
  "177375f5533f26e3320c43a8g12/151b31041332fffffffeeabb15533f444a2424f6200406a0cdefec0606",
  "38462630ffffff3622fb8c9fbf04922ff54226ffffff0c932f2622f215f33f26a232050220g18/d7577fbf",
  "ffbdffbfb99717bfd75f31b717339797b1d7ff75f73733b73739ffffffb737b39fffb9d7d77ff79733bfbf",
  "ff9f973fdf777597f7ffb7bfb3f71731g12/dfffff0ff3g20/6cfaf0fcf6f4fcfefa4cfef44df6ff2ef2f8",
  "ffffff2ef6fb8cfaf80cf2ffffffffaefaff1cf2ff0cf2f0ffffffeefafag12/4ff6f5171bf116936f0647",
  "e4feaaf9860f6f460a60f606e0060ee0466e64062670g18/8e9ff84f926ff73262ffffff4e826f07a660c6",
  "026f26a2728e8fe8ffffff0f0374179bf18cfbea149ff4fdbbf904d26ff69a64a49660059fe244fe6c44d6",
  "6406b278ffffff36b6f3acfef806926ff592faafbaee2eb26f14b2610c926f66ba7244d6e5ffffff0f9664",
  "153f39061f2a263fbefdbfb98c9faf773f3b241ff8f63faaccffec0f9f28173f39g12/cd9ffa049f2ff51f",
  "2fffffff0c9faf8cffe8041f2f26bf3a04ff68ffffff0f1f6e9f9bbfaf9baf8f8fafffafaf8f8aefcf8faf",
  "af8eef8faeefcfeeef8ffbff8faabfffffffbfbbbfcfdeg10/9aafafbeafffffff9fbbff8f8aafefbaff8f",
  "afffffffffcfceef551bf13513331517b5fdbbbf15133ff51b31359733ffffff557ff5159331173331ffff",
  "ffbfbbbbdd9fb915933ff55333bfbfbf5d933ff7b37717333f37b3f3151f3fffffff5f33ff"]

/-- Packed bitset 50 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask50 : Nat := sunMask% [
  "f51b31f41f22f407a4fefaabf4022ff40af0f4f620f446e4f46e64f62222f62f30fffffff622a3fc9ab8fc",
  "9afff51f33feaaaefea22g14/6a232f40220ffffffff0264g144/151b3105132f0507a4fdbbb98d8aaf450",
  "a202506202726a2557f75ffffff072230ffffff27f2a38d9ab805922ff50222afaaae0d822f052260f5466",
  "f27a23f050220ffffff0ff2649d1f31ccff66fffffffeafab8c8fafffffffac0f20aefff2cc6f648c0f208",
  "eafb8ffffffae2fa38c9fb88c9f2ffd0f22aeaffe8c8f2f8c2f609d1f3faeafba8c8fafffffffff0f64dfd",
  "fff8f13228f07a6ffaafb8f022fcf0affbf1733af26a2cffe668f02228f2232ffffffef6fe7ffffff8f922",
  "fff1f33bfbbbf8f822f8f22628ff22fffffff8f022fffffff9f1377151ff5041ff6fffffffeafff040fff4",
  "40ff4240ff4040ff4446fff040ff4g12/262ff78c9ffc26bffff50ff6aeaffe0c8fff042ff4040ffffffff",
  "f040ff4ffffff0ffff4151f310ff7238c8fadfceeed8c8eff440e212f062104f6a1446e6504f6f10626f1f",
  "fffff2626a38c9eb904962ff51733aeaeaf0c862f8caee9ffffff66e677262623ffffff0f0665g432/151b",
  "3f1513331517b5fdbbb915133f773b33ffffff1517b1557f75151331173f31g12/9d9bb937b33ff51333bf",
  "bbbf9d9bbf15337137333f37b333151331ffffffff1375151b3127333215f7b5fdaab945467fcdfab8f726",
  "32f506b0456e74ffffff072230ffffff2722b38d9ab805923ff51333afaabe0d82ff05227005023f27a232",
  "454674ffffff1fff751d1fb11d1fb31d1fb5fdbfb91d1fbfffffff3d1fb11d1fb15d7ff51d1fb19fbfb9ff",
  "ffff3f3fb39d9fb95ddffffd9fbbbfbfbfffffff1d3ffffd1fbf3fbfb3g12/1f1ff5g12/4417acfcbaa944",
  "122fffffff6416f84416a8447e6cffffff463238ffffff6632abcc9ab8ccffag13/4cf22f44326f441f2ff",
  "fffff551f39ffffff4f126c1f1bf10f13220f07a4fffaa90f022f4f0a20ff06200f06a05f7f754f46640f2",
  "23fffffff2f22a38f9ab80f9f2fff0222afaaae0f8f2f0f22600fff2f2fa2328f8aa8ffffff0f0f649dbbb",
  "98dbbaa8dffacfdaaa98daaafffffffafaeaa8dfea8cdeeec8daaa88faab8ffffffafaaab8dbab88dbaaff",
  "daaffefeeee8daaaf8daae88daaffafafba8daaa8ffffff8faaec15ff3104ff2204fff4fcffa904g10/24f",
  "f2066ffe6ffffff04ff2006ff30ffffff26ffa38cffb8fffffff5ff22ffffff8cffaf04ff6004ff2ffffff",
  "f15ff31g10/64777f77ffffff3667a6feeaab36622f766a22366622ffffff766ef6366222366232ffffff3",
  "773b3fefefefffffff76222beeaae3ee22f3662f236f22f37f333366222ffffff3f6266151b31041f33fff",
  "fffffbbbb0f02ff440a312406311517b144fe758c8abf062231ffffff2622b38c9ab904f23ff5f233aeaab",
  "fffffff0f227104023f26a2f3040231ffffff0f0f75151bf91513fb1517fdfdbbff151fffffffff3737fbf",
  "517f9557ffd5557fd1733f9ffffff373ffb9d9bf91593ffffffffbfbbff1d93ff9dbbf9f5f3ffffffff9d9",
  "bf9ffffff1f13fd9d9bfb041362fffffffceeef04026f440a62240662f406e2446e6644466606227ffffff",
  "f2622e38c9afa0ff2fff50262aeaaee0c826g13/26a272151f7fffffff0f0266155b31ffffff0447a4fceb",
  "a944476f444b20accfa80447a0f46f64266322266332ffffff2663a38cdbb844d76fffffffaeebae0cf32f",
  "157371f5533f26e332044320g12/151b31041322fffffffeaaab15133f440a2024f6200406a0cceeec0402",
  "20062230ffffff2622f38c9fbf04922ff50222ffffff0c822f2622f215f33f26a232040220g18/d757779f",
  "ffbdffbfb997173fd71f31b717319717b1d77f75b73733973731ffffffb737b39fffb9d7d77ff71733bfbf",
  "bf9f973fd7777597f7ffb7b733971731g12/ddfffd0cf3g20/4cfaf0fcf6f0fcfef84cfef44cf6ff0ef2f0",
  "ffffff2ef2f38cfaf80cf2ffffffffaefafe0cf2ff0cf2f0ffffffaefafag12/4ff6f4171b7106136f0607",
  "e4feaae9060f6f460a60f606600606e0466e64060260g18/8e9ff806926ff70262ffffff0e826f06226006",
  "026f26a2728e8fe8ffffff0f0264159b718cfbea0497e4fdbbf904926ff49a60249660049fe044fe6444d6",
  "6406b270ffffff26b2e38cfaf804926ff592f2aebaee2eb26f04b26004926f26b27244d664ffffff0f9264",
  "151f39041f2a263faefdbfb98c9faf773f3b241ff8f63faaccffec0f1f28173f39g12/8c9fb8049f2ff51f",
  "2fffffff0c9f2f8cbfe8041f2f26bf3a04ff28ffffff0f1f6c9f9bbf8f9baf8f8fafffafaf8f8aafcf8faf",
  "af8eaf8f8eafcfeeef8ffaff8faabfffffffbfbbbfcfdeg10/8aafafaaafffffff9fbbff8f8aafafaabf8f",
  "8fffffffffcfceef151bf11513331517b5fdbbbf15133f551b31351731ffffff557f75151331173331ffff",
  "ffbfbbbb9d9bb915933ff51333bfbbbf1d933f37337315133f37b3f3151f3fffffff1f137f"]

/-- Packed bitset 51 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask51 : Nat := sunMask% [
  "f51bb1fe1f26f407e4fefaabf4022ff50af0f4f620f546e4f46e64f6222bfe2f30fffffff622a3fc9af8fc",
  "9afff53f33feaaaefea22g14/6a232fc0220ffffffff027cg144/151f311f132f0507a5fdbbb98d8aaf452",
  "a202726a22726a6557f75ffffff276230ffffff2ffaa38d9ab805d22ff5126aafaaae0d82af053660f7466",
  "f27aa3f070222ffffff0ff26e9d1f31ccff66fffffffeafab8c8fafffffffac2f20aefff2cd6f648c0f288",
  "eafb8ffffffaeafa38cbfb88e9f2ffd8f62aeaffe8eaf2f8c2f62fd1f3faeafba8c8fafffffffff4f65dfd",
  "fff9f13aa8f07a6ffaaffaf022fcf8affff1733af2ea2fffe668f8222cf6232ffffffef6fe7ffffff8f933",
  "fff3f33ffbfbf8f822f8f26668ff62fffffff8f023fffffff9f13771d1ff5041ff7ffffffffafff041fff4",
  "c2ff4240ff4040ff4446fff14cff4g12/262ff79c9ffca6fffff70ff6febffe0c8fff042ff4040ffffffff",
  "f040ff4ffffff0ffff6151f310ff7238f8fadfeeeed8c8eff440f612f063324f6a1446f7524f6f52666f3f",
  "fffff2f26a3cc9eb944972ff71733aebeaf8c862f9caee9ffffff66f677262623ffffff0f1665g432/5f1b",
  "3f1533331537b5fdbbb915133fff3f33ffffff1517b1557ff5151771177f31g12/9f9bb937b37ff51333bf",
  "bbbfbd9bbf15337137333f3fb333951331ffffffff1375159b3127333215f7b5fdaab955467fcdfaf8f726",
  "32f50eb04d6e74ffffff072230ffffff2732b38f9ab805b23ffd1337ffaabe0d82ff2522f005063f27a232",
  "554674ffffff1fff751d9fb11d1fb31d1fb5fdffbb1f1fbffffffffd1fb55d5fb15d7ff51d1fb1ffbfb9ff",
  "ffff3f3fb39d9fb9ddfffffd9fbbbfbfbfffffff1d3ffffd9fbf3fbfb3g12/3f1ff5g12/4417acfcbaa944",
  "122ffffffff416f84496a8447f6cffffff4e323cffffff67b2abfcdab8cfffag13/5cf22f45326fc41f2ff",
  "fffff551f39ffffff4f126c1f1bf10fb3220f87a4fffaa90f022f4f0aa0ff16200f06a15fff754f466c0f6",
  "23fffffff2f22a38f9ab90f9fafff026affaaaf0f9f2f0f22612fff2f2fa2328f8aa8ffffff0f4f64fdbbb",
  "98fbbaa8dffadfdaba98daaafffffffafbeaa9dfea8cdeeec9daea98faabeffffffafaaab8fbab88dbaaff",
  "daaffffefee8daaaf8dbaea8daaffafafba8dbaa8ffffff8faaec15ff3144ff260cfffdfcffe905g10/34f",
  "f2266fff6ffffff04ff2006ff30ffffff26ffa38cfff8fffffff5ff22ffffff8cffaf04ff6004ff2ffffff",
  "f35ff35g10/64777f77ffffff3f67b6feeaab3e623f766a32366622ffffff766ef6366226f66abaffffffb",
  "773f3fefefffffffff7622abfeaae3ee22f7662f236f22f37f333366222ffffff3f6276151b31041f37fff",
  "fffffbbbb0f42ff440a316406711517b144fe758c8abf062231ffffff2722b38c9eb924f23ff5f733aeaeb",
  "fffffff1f2275060a3f26aaf3840331ffffff0f0ff5151bf91733fb5517fdfdbbff1f1fffffffff3737fbf",
  "55ff95dfffd5557fd1733f9ffffff373ffb9d9bf91593ffffffffbfbbff1f93ff9dbff9f5fbffffffff9d9",
  "bf9ffffff1f13fd9d9ffb041372fffffffceeef04026f450a63251662f406e2446e6645c6664e227ffffff",
  "f2622e38d9afa0ff3fff50262aeaaee0e826g13/26e272151f7fffffff0f03661f5b71ffffff04c7a4fceb",
  "a964476f465b20accfa80547e0f46f642663222663b2ffffff267ba39cdbb844d76fffffffeeebae0cf32f",
  "177375f5533f26e3320c43a8g12/151b31041332fffffffeeabb15533f444a2424f6200406a0cdefec0606",
  "38462630ffffff3622fb8c9fbf04922ff54226ffffff0c932f2622f215f33f26a232050220g18/d7577fbf",
  "ffbdffbfb99717bfd75f31b717339797b1d7ff75f73733b73739ffffffb737b39fffb9d7d77ff79733bfbf",
  "ff9f973fdf777597f7ffb7bfb3f71731g12/dfffff0ff3g20/6cfaf0fcf6f4fcfefa4cfef44df6ff2ef2f8",
  "ffffff2ef6fb8cfaf80cf2ffffffffaefaff1cf2ff0cf2f0ffffffeefafag12/4ff6f5171bf116936f0647",
  "e4feaaf9060f6f460a60f606e0060ee0466e64062670g18/8e9ff84f926ff73262ffffff4e826f07a660c6",
  "026f26a2728e8fe8ffffff0f0374179bf18cfbea149ff4fdbbf904d26ff69a64249660059fe244fe6c44d6",
  "6406b278ffffff36b6f3acfef806926ff592faafbaee2eb26f14b2610c926f66ba7244d6e5ffffff0f9664",
  "153f39061f2a263fbefdbfb98c9faf773f3b241ff8f63faaccffec0f9f28173f39g12/cd9ffa049f2ff51f",
  "2fffffff0c9faf8cffe8041f2f26bf3a04ff68ffffff0f1f6e9f9bbfaf9baf8f8fafffafaf8f8aefcf8faf",
  "af8eef8faeefcfeeef8ffbff8faabfffffffbfbbbfcfdeg10/9aafafbeafffffff9fbbff8f8aafefbaff8f",
  "afffffffffcfceef551bf13513331517b5fdbbbf15133ff51b31359733ffffff557ff5159331173331ffff",
  "ffbfbbbbdd9fb915933ff55333bfbfbf5d933ff7b37717333f37b3f3151f3fffffff5f33ff"]

/-- Packed bitset 52 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask52 : Nat := sunMask% [
  "fffff5fffff6fff7f5fffffffffefffffff6fffffffff7g29/6g11/eg17/eg17/efffff6f5g158/dffdfff",
  "fff5f7ffffffffdffefeg19/7ffff7ffffffff6ff7g20/d7efff5fffffefeedfdg11/47ffffffff7ff7eeg",
  "17/dffff6eg10/eg25/cfffecffffffeg11/efffeffffffeefff6ffffffefffffeefffeg45/dfffff7ff7f",
  "fffffff7g17/7ff7ffffffffdff7fff777g18/dfd77ffffff7ffffffdfdg12/7g12/7g15/7ff7ffdff7g30",
  "/df5ff5dfffff7g17/7g10/dg20/dg11/dfffffffff7fdff5g22/efffffffffefefffefffffef6g15/6f7f",
  "ffffffffeg17/dfffffdfefffff7fffffeg27/efeg454/77f5ff7g16/7f7fffffff5f77ff7f7fff7f7f7f7",
  "g23/7ff77g15/dg11/77fffff77fffd7g19/5ffffff7ff7f5fffffdfffefffffffeg11/5fffffdffffffef",
  "feffffffff7ff7fffffefc4ff6fffffff7fffefecg14/eg13/cg20/dff7ff5ff5g24/5f5fffdfffff7f5ff",
  "5g56/dg42/7g10/7eg16/dffdff7ffdfffffffffeg11/eg52/dffdg180/efeeg32/efeeg10/eeeffffefee",
  "ffeefffefffffefeeefeeg10/eeg11/eeg18/dffff7fdffffdffffefeg17/7g11/7fff7d6fff7fffffff6f",
  "ffeffffffcg10/6fffffffcg23/7g19/7fffffffff7f7ff7ffefefff6eg20/7f6g11/eg12/7fffffeg10/e",
  "eeeffeefeffeeeg10/6g11/777g46/7fffffff5ff7f5ffff75g18/7ff7fffffffdfffffffff777g33/775g",
  "180/ef6g17/d7f7ffefee7fdff76f66ffffffff6ff6efffdefe7g11/efeefeffceeg21/dg167/dg17/7fff",
  "ff7f6fffffffffdfffdfffff7f5f7fff7f7g21/df6fff5fffffffffdfdg19/7f7fdf6g23/7g41/7fffff77",
  "ff7f7g39/dg26/7g21/7g38/cffffcffffff7ff7g11/6fffffefc6g14/eg23/eg169/dffffef5g15/effff",
  "f6fffffff5fffff4fff6f7fff7dfff67fffffff7ff7fffffefdffff6ffffeffffffffeffeeg10/6ffeffef",
  "f7ffeedg14/7fffffdf6g13/efffff7f7f7g19/7g29/6fff6g15/dfeg17/7f7fff6g301/"]

/-- Packed bitset 53 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask53 : Nat := sunMask% [
  "fffff5fffffffff7f5fffffffffeg17/7g41/eg35/efffff6f5g182/eg21/7g13/6ff7g50/e7ffffffff7f",
  "f7g19/dffff7eg36/cffffcg18/eg15/7ffffffefffffeg50/dfffff7ff7g29/7g16/77g18/dfff7g28/7g",
  "12/7g18/7fffff7g30/dffff5dg67/dfffffffff7fdff5g32/efffffeg23/7f7fffffffffeg17/dfffffdg",
  "498/77ffff7g40/7f7g29/7g28/7fffff7ffffdg20/7ffffff7ff7f7g29/7g36/dff6g11/efeg15/eg13/e",
  "g26/5ffdg24/5fdfffdfffff7f5ffdg56/dg42/7g34/7ffdg21/eg55/dg180/efeeg47/efffffeg10/efff",
  "ffeffeg27/eg26/dg11/eg29/7fffff6fff7fffffffeg53/7g19/7fffffffff7f7ff7ffeffffffeg22/6g1",
  "1/eg12/7fffffeg10/effeffeefeg15/6g11/777g57/7ffffff75g75/775g182/eg17/dff7ffffff7fdff7",
  "6f6fffffffffefffffffdg47/dg167/dg35/dfffdfffff7f5f7fff7f7g27/dg31/7f7fff7g23/7g41/7fff",
  "fff7ff7f7g66/7g21/7g38/cffffcg27/eg17/eg23/eg740/"]

/-- Packed bitset 54 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask54 : Nat := sunMask% [
  "g15/7g29/7g29/6g11/eg202/dffdg17/dg38/eff7g22/efffffffffefeeg14/eg13/eeg17/dg16/eg30/e",
  "g22/eg11/6ffffffefffffeg105/777g21/77g28/7g12/7g18/7ffdg38/5g83/7g32/efefffffffffefeg1",
  "7/7fffffffffeg17/dfffffffeg11/eg485/7ffff7g72/7g34/77g34/7f7g57/7g11/7g64/dfffffdff5g2",
  "6/dg11/dff7g99/7g37/dfffffffffeg286/eeg11/efffffefffffeffffefffffeffeg15/eg36/7g11/eg4",
  "1/7g29/eg66/7ffeg29/eg11/eg12/7g16/eefffffefeg15/6g11/777g57/7f5ffff75g21/7g53/775g201",
  "/7f7ffefeeffdff7ffeg12/6eg219/dg25/efffffffffdg11/df7fffff7g21/df6fffdg31/7fffffeg23/7",
  "g41/7ffffff7ffff7g88/7g43/cfffffffff7g11/efffffeg17/eg23/eg318/7g113/7fffff6g301/"]

/-- Packed bitset 55 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask55 : Nat := sunMask% [
  "fffff5fffffffff7f5fffffffffefffffff7g51/eg43/dg158/dffdffffff7f7g33/7ffff7ffffffff6ff7",
  "g20/dg11/eg17/cfffffffff7g65/effffeg18/eg11/eg10/efffffeg56/7ff7ffffffff7g38/7g18/dff7",
  "g29/7g28/7ff7ffdff7g30/dffff5g35/dg32/dfffffffff7ffff7g32/efffffeg23/7g11/eg23/dg498/7",
  "g22/7g15/7f7fff7f7fff7g23/7ff7g35/7fffff7g19/7ffffff7ff7f7g29/7g36/7ff7g70/7g27/7g11/7",
  "f7g102/7g10/7g17/dffdff7ffdfffffffffeg11/eg55/dg182/eeg46/eefffffefeeg13/effeg15/eg11/",
  "eg19/dffffffdffffdg24/7g11/7ffffd6g11/eg10/cg42/7g19/7g11/7ff7ffefffff6eg22/6g11/eg12/",
  "7fffffeg10/effefffefeg15/6g11/7f7g54/dffff7fffff5g21/7g53/7f5g182/6g20/7ffeffeffdff7ef",
  "6fffffffffeg10/eg212/dg17/7fffff7g11/dfffffffff7f5g29/dfffffdg33/7g76/7ff7g90/7g38/eff",
  "ffcfffffffff7g17/efcg15/eg23/eg338/7f7g21/7g377/"]

/-- Packed bitset 56 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask56 : Nat := sunMask% [
  "fffff5fffffffff7f5fffffffffeg17/7g29/6g11/eg35/efffffff5g158/dffdffffffdg13/efeg19/7g1",
  "3/6ff7g22/eg27/cfffffffff7fffeg18/dffff6g11/eg25/effffeg18/efffefffffffefff6ffffffefff",
  "ffeffffeg81/7ff7g16/77g18/dff77g13/dg14/7g12/7g177/efefffeg23/7f7fffffffffeg17/dfffffd",
  "feg11/eg484/77f5ff7g32/7f7fffffffff7g27/7g60/5ffffff7ff7f5g35/dg21/7ffffffffdff7ffffff",
  "f7ffffffdg28/dg20/dfffff5ff5g24/5f5fffdfffff7f5ff5g56/dg42/7g37/dg77/dg180/efeeg47/eef",
  "ffffffefffffffefffffefeeeg14/eg11/eeg25/dfffffffffefeg39/7g29/efffffffcg23/7g19/7fffff",
  "ffff7f7ff7ffefefffeeg34/eg12/7g16/eefefffeffffffeg22/777g57/7ffffff75g21/7g19/7g33/775",
  "g182/eg20/7ffeffe7fdff77f6fffffffffefffefffffff7g21/eg189/dg35/dfffdfffff7f5f7fff7f7g2",
  "1/df7fff5fffffffffdg21/7fffff7g23/7g41/7ffffff7ff7f7g66/7g21/7g50/7g14/effffffff6g14/e",
  "g23/eg176/5g29/5fffff4fffff7ffffdg15/7g17/effffffffeg14/6ffeffeff7ffefdg14/7fffffff6g1",
  "3/eg29/7g69/7f7fff6g301/"]

/-- Packed bitset 57 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask57 : Nat := sunMask% [
  "ffdfffffdfffffdffffffaafffffffffeag22/eb2g15/efffffdbffffdaffffffbg27/eaffffffag11/7g1",
  "47/dffdffffffffbfbfffffb9ffffffffefa0g29/7g22/efffffffffafeeffffffffbfe0ffefefffbfbfff",
  "ffa2g14/dffdg14/efafffdg25/eeffffffffbffdffffffffefefffffffffbfefffdffbffaffeffffffffa",
  "feaffffbfffafbfffffag11/edg16/bg11/bg23/6efffb3bg16/eg34/e6effffeg10/b3g18/7ffdg17/bff",
  "ffffff6g11/7g29/7ff9g17/bffeffdfffffbff7g17/6g11/6ffff77ffffffff9fbfffeeedff9fffffafeb",
  "fffffffffef5ffff75fffff5fffef7g14/dfffffbfefffffbbffbeag22/e7ffffe77fffffffffef7g436/7",
  "g16/bfbffbg20/7fffff7ffbffffffff7g15/bfffffb7fffffffffbbbg10/b73ffbbbfffbb3ffffbf3g10/",
  "77g16/bg48/7g15/bbfffff7ffffbbg16/bffffff3ffffb7fffff77g20/dfffff9fffffffbbffdfbg15/dg",
  "11/9fb3ffbg14/7ff9fbg11/bbffbfbfffffffffbfffffbfbfffbfbg18/7g14/9g11/9g17/dffdfffffcff",
  "fffffffefdg14/dbg28/bfffffbg14/9g11/dg149/dg16/b9g21/eg16/beg10/efffffbfbffffeffffeeff",
  "ffeffeffefffffbffbfffeffffafbg16/efcfffffdg16/e9g23/7g10/bffffff5g10/eg17/ag17/efffffa",
  "g11/7dg10/eg17/bfffeaabg29/effefag40/efeffffffffeafafffeag10/aaafffffffffeffffdffdg15/",
  "bbbffffffff9bbbffffffffdffdfffffdffdg23/bfbg15/bfbfffffffffbbffffbfffffbbfffffbg13/dff",
  "dg11/9ffffffbffff9g29/dfffffbbg22/9bg11/bg10/bffffffbg28/dg17/eeffff9ffffffff3ffffffff",
  "fef7ffffffffeff7ffbg12/ef7ffdg18/afeffeg17/eag19/6g148/77ffdg11/efbbffdfffffcf66ffffff",
  "ffdff7ffffeeff8f7ffffff7g14/dfbfff9f6fffffaeg17/affff3fffef7fffffaag34/b9ffffbfffff3g1",
  "7/7ffffffbfffffdg11/7g10/7g23/77g16/31g47/0g17/6g59/0g29/5ffdg11/dfffffeaf9ff9ffffffff",
  "9ffffffffdeffffffefffaff9g20/dfffff9afffffaeaffffffffcfffffeeecffaaeffffafffffffag11/c",
  "ffdff5ffffffff9ffffffbfbffdfffffbef7g16/6fffdf65ffbffdfffffffffeg10/9a6fffdefffffag16/",
  "bb7fffba7ffffee5fffffffffe6fffff7g21/bg25/ecffbf29fffffdg14/bg31/e8ffff2fffbf7fffff68g",
  "10/6eg288/"]

/-- Packed bitset 58 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask58 : Nat := sunMask% [
  "g58/7g231/dffdg17/dg10/e7g29/7g22/efffffffffefeeg10/eeffeg13/eeg17/dg59/dg35/eg11/eg29",
  "/dg52/7fffff7g71/7g161/7fffffffffdfffffefefffffffffefeg17/7g10/eg16/dfffffffeg10/eeg22",
  "/efffffe7g10/eg438/7g83/7g35/7g84/7g64/7g21/dfffffdg29/dg11/dg380/dg57/eg10/eg12/effff",
  "efffffeffeg15/eg23/efcg22/eg24/7g17/7g28/eg69/eg32/eg45/efeffffffffeefefffeg23/eg46/df",
  "fdfffffdg89/dg14/dg41/dg89/dg44/7g11/7g15/eg23/efeg20/eeg19/eg148/77ffdg25/eeffffffffd",
  "g11/df7g21/dfffffdf6fffffeeg17/eg10/7fffffeeg35/dg10/7g17/7g12/dg64/7dg47/eg107/dffdg2",
  "0/dg20/dfffffffeffffffdg20/dfffffdefffffeeeg14/eeecffeefffffeg19/dffdff5ffffffffdg20/7",
  "g16/6fffdf75fffffdfffffffffeg10/df6fffdefffffeg23/efffffee5g10/efffff7g53/7g65/7fffff7",
  "g301/"]

/-- Packed bitset 59 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask59 : Nat := sunMask% [
  "g14/dfffffffbfffffffffebg277/dg11/6g65/eg11/5g92/bffdg20/bffffffffbg14/bffaffffffffbg2",
  "0/dg52/7ffffbbbg52/7g189/9fbfffeffdffbg18/eg13/dfffeg22/bfffffffbbfffebg22/eg478/bg60/",
  "b7g10/bbg10/b7fffbbfffffb3g17/7g17/bg48/7g22/7g63/dfffffdg13/bg15/dg11/9fbfffbg53/bfff",
  "ffffbg18/7g333/eg16/beg28/eefffffffeffffffffbffbg27/efcg23/9g34/bffffff5g76/eg17/bfffe",
  "ffbg29/eg57/afeg27/eg160/bg41/dg42/bg10/bffffffbg334/efbbg29/effbf7g29/7fffffbg18/afff",
  "fffffef7g41/b9ffffbfffff3g17/7ffffffbfffffdg22/7g23/77g65/2g17/6g59/1g53/bffbffffffffb",
  "ffffffffdeffffffefffbff9g26/9ag22/eefcffbbfffffag19/dg14/bg17/bff7g16/6fffffffffbg25/6",
  "g33/bf7g17/6g54/cffff7dfffffdg77/eg288/"]

/-- Packed bitset 60 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask60 : Nat := sunMask% [
  "ffffffffdfffffdg17/eg25/7g15/eg236/dg10/e6g29/7g22/efffffffffeffeg11/7ffefeg11/eg33/ef",
  "eg29/eg12/dffffffffefeg11/efffdfffffeg11/effeg28/edg52/7g59/7g17/7g48/6g11/7g95/eg14/d",
  "fffffeeg10/eg30/eg35/eg23/eg564/7g29/7g66/7g22/7g29/7g11/7g21/dfffffdg29/dg11/dg86/7g3",
  "51/eg28/efffffeffeg15/eg25/cg23/dg41/5g10/eg41/eg11/7g11/eg21/eeg31/eg45/efeffffffffee",
  "fefffeeg183/dg41/dg143/eg18/eg25/eg20/eeg19/eg152/dg35/dfffffffeeffdf7g29/6fffffeg18/e",
  "g10/7fffffeg36/dg10/7g17/7g12/dg46/77g16/7g48/6g17/6g59/5g29/5g21/eg22/dfffffffeffffff",
  "dg26/deg22/eeffffefeffffeg19/dg35/7g16/7g65/7g23/7g54/cffff7dfffffdg47/cffff7fffff7fff",
  "ff7g11/7eg288/"]

/-- Packed bitset 61 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask61 : Nat := sunMask% [
  "g22/bg10/ag47/bfffffeg35/ag18/7g159/bfffffffbdg10/bcg52/efffffffffaffeffffffffbff6ffff",
  "ffffbfbfffffe6g65/effffffffbffdg26/dffffffffeffffffffbffeg29/dg57/b3g53/7eg16/7g171/9f",
  "ffffefefffbfffffafeg10/eg17/eg16/dfffffbfefffffbfffbebg22/efffffeg11/eg515/bfffffb7fff",
  "ffffffbbbg10/b7fffbbffffbb3g17/7g66/7g15/bg11/bbg16/bg11/bffffff7g21/dfffffdg29/dg11/9",
  "ff7ffbg47/bfffffbfffffbg20/7g14/9g11/bg26/cg11/dg44/bg20/dg201/eg16/beg16/bfbffffeffff",
  "effffffffeg20/afbg16/efcg23/dg23/7g17/5g28/ag47/eg21/eg32/effffbg40/efefffffffffafeg15",
  "/eeefffffffffeg160/9g41/dg29/bbg11/bg10/bffffffbg52/bg18/ef7g11/7ffbg36/bfeg20/ebg19/6",
  "g164/efbfffffffffefeg21/bf7g23/bfffff6fffffeg27/ef7fffffeg35/bdffffbfffffbg17/7g12/dg2",
  "2/7g23/77g17/5g47/cg77/6g29/5g20/efffffbg17/deffffffefffbffdg26/9afffffaeeg14/eefcffbb",
  "fffffafffffffeg11/cg14/9g17/bg19/6fffdf75ffbffdg20/9f6fffdg29/bf7fffffe5g10/6g53/ecfff",
  "f3dg70/6cg10/6eg288/"]

/-- Packed bitset 62 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask62 : Nat := sunMask% [
  "ffdfffffdf7fff57fffffeg10/6g12/7g10/666fff6f7fffffffffe6efffdfffffdeg52/cg149/dffdffff",
  "ff7f7ffffffffdg11/7g12/7ffff5ffffffff6ff5g12/efffffcfdfefffffffffefeeffffffcfffefff4fe",
  "fffffff7fffeeg11/efffffdg16/eg25/efffefffffffcffffdffffffefffefffffffefffeffffffeg12/c",
  "fffeeg28/edg12/df5g11/7g25/7fdfd777df7f77ffffffff7fffffffffdfd77g19/dfffffdff7g12/7g15",
  "/7ff7ffdff7g18/6f7ff6ffffffdffff5ff7fffffdffcg12/ef7fffdfdg32/e4f5fffffffff7ffff6g11/e",
  "ffff7ffff7g10/eeefffffffffefeg10/7ffff7f7ffff6fffff6g10/7fffffdfffffffeg10/eeg22/6ffff",
  "fe7g445/7f7f7ffff77g31/7ff7ff7f7fffff777fff7g21/7ff7g26/7fff7ffff77g31/5ff7g37/7ffffff",
  "fff7f7fffffffff7ffdfffff5ff7g29/7ffffffff7g19/dfffffdfffff5g27/5fdfffffffff5f5ffffffff",
  "dg42/dfffffffdg368/dffeeffcfeeg10/efffcffeffcfffffffefffffeffeffffffeffefecffeg25/d7ff",
  "f7fffff77g10/eg19/7ffff7ffffff5fffff4fff75ffffffefffefcg15/eg13/cffffd4fffefffffff7fff",
  "7g15/7g17/eeffff7g23/6fffffff6fff6g11/77fffffeg10/efeffffefeffffffffeefefff66g11/77fff",
  "fffffefff7f5f75g28/77ffffff5fd7f5ffff75dfffff5f7775fffffffff7g42/7g11/75ffffffffdffdg1",
  "46/dg23/7g18/7f7ffefeeefe6e6ef6fffffffffeff6efefdfffeg11/effeeeg38/efeeg144/7f5f77ffdg",
  "17/7fffff7f66ffffffdfdfffffffee7f5f7edg13/7g11/df6fffdfeg18/e5fff7fffff7fffffeeg20/d77",
  "g21/7f7g17/7ffff777ff7f7fffffffff77g10/d7g29/7g12/7g43/6ffffeg12/6ffff44ff7fffff7fdg12",
  "/cg29/dffffdg29/dffdffdffffffffdffffffefdg18/dfdffdffefefcfeffcg18/dfdfffcfdeffffffeeg",
  "12/cfeeeccfefeg24/d7fdff5ffffff5fdg20/7g11/77fff7f5fdf75ffff7dfffffffff7ffffffff5fd77f",
  "ffdg21/5fd77fffffff7ffff5ffffffffdffdg30/7f7f7g13/efffff6fff7f7f7f7g13/eg29/efffffefff",
  "7fffff7f7fff7g171/57g10/7fffff7f77g12/7f7ff75fd775fffffdg12/dfdfff5fd77fffdg21/5f7f7ff",
  "ff7g20/"]

/-- Packed bitset 63 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask63 : Nat := sunMask% [
  "ffdfffffdfffff57fffffeg10/7g12/7g10/7effff7g23/deg202/dffdffffff7f7ffffffffdg24/7ffff7",
  "ffffffff6ff7g20/dg11/eg17/6fffffffff7ffffeg60/eg11/eg11/eg11/eg10/eg62/7g11/7g29/dff7f",
  "ffff7ffffffff7fffffffffdfd7g29/7g28/7ff7fffff7g30/dffff5g24/ef7g41/dfffffffff7ffff7g32",
  "/eg11/eg17/7g534/7g32/7ff7ff7f7fffff7g27/7ff7g35/7g32/7ff7g47/7g11/7ffdfffff7ff7g98/7g",
  "11/7f7g432/effefeeg14/effeffeg13/eg18/eg68/7g11/7fffff6g11/efffffeg47/7g19/7g17/eeffff",
  "7g23/6g11/eg12/7fffffeg10/effffffeg17/6g13/7g47/7fffffffff7f7g27/7g55/7g182/7g18/7f7ff",
  "effeeffff6ef6fffffffffeff7ffeg214/7ffdg17/7fffff7ff6ffffffffdfffffffff7f5g17/7g11/dfff",
  "ffdg38/eg44/7g26/7ff7g11/7g122/c6ffffffff7g14/cg383/7f7g21/6g23/eg47/7g175/57g10/7g21/",
  "7f7ff77fdffdg18/dfffff5fd7g28/7ffffff7g20/"]

/-- Packed bitset 64 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask64 : Nat := sunMask% [
  "ffdfffffdf7fffdg17/eg23/ef6g15/efeg213/dffdg17/dg41/7g20/dfefffffffffeffeg10/efffefeg1",
  "1/eeg34/eg25/efffefffffffcffffdffffffefffeg31/cfffeeg28/edg52/7fffdfffdg25/dg21/dg21/7",
  "g43/7ffff6ffffffdffff7g24/eg41/eg16/6g11/effff7g15/eeg10/eg19/7g10/eg35/eg29/e7g445/7f",
  "ff7fffff7g31/7fffff7fffffffff7g25/7g33/7g37/5g52/7g86/dg33/5fdfffffffff5fdg51/dg383/ef",
  "feg10/eg23/effeg12/effeg36/7g11/eg24/7ffffffdfffffcffff5ffffffefffeg31/efffffefffeg11/",
  "7g33/eeg36/6g33/efeffffefeg15/e6g11/77g302/dg47/effeffeg18/eg23/efeg41/eg146/df7fffdg2",
  "5/66ffffffdfdfffffffeeffdf7fdg25/df7fffffeg18/eg10/7fffffeeg22/7g23/7g17/7fffff7g71/7g",
  "43/7ffffeg12/7ffff6dg58/dg29/dffdffdg15/eg20/dfdffdffffefcffffdg24/dfdeffffffeeg12/cfe",
  "eefefefeg24/dg192/efffff6fff7f7g53/efff7fffff7fffff7g191/77g12/7fffff5fff7dfffffdg18/d",
  "g59/"]

/-- Packed bitset 65 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask65 : Nat := sunMask% [
  "ffffffffdf7fffd7g29/7g11/77fffff7fffffffffeg215/dffdffffff7g35/7ffff5g24/efffffffdg11/",
  "efffffffffcfffffffeg14/eg60/eg11/eg11/eg83/dg43/df7fffff77g18/dfd77g19/dg77/dffff7g24/",
  "eg58/7g16/7ffff7g35/7g11/7fffff7g66/7g449/7ffff77g31/7ff7ff7ffffffff77g25/7ff7g30/7fff",
  "f7g32/7ff7g37/7fffffffff7f7fffffffff7ffdfffff7ff7g29/7g518/effeg14/effeffeg13/efffffff",
  "ffeffefffffeg36/77g48/efff77ffffffefffffeg29/eg93/7g16/7g16/effffffeg17/67g11/77g46/77",
  "fffffffff7f7g15/777g52/7g11/77g206/effefffffeeg17/eg217/dg25/76ffffffdfdg11/df7g27/df7",
  "g29/7fffff7ffffffeg21/77g23/7g22/77fffff7g10/7g11/7g29/7g12/7g66/efff7fffff7g426/7g19/",
  "eg39/7fffff7fffff7g205/7fffffffff7dg18/dfffff5fd77fffdg30/7g20/"]

/-- Packed bitset 66 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask66 : Nat := sunMask% [
  "g10/7ffff7fffffeg23/7g12/7g28/eg202/dffdg17/dg11/7g29/7g20/dfefffffffffefeeg10/efffeg1",
  "3/eeg17/dg16/eg29/eg23/eg11/eg23/eeg82/7fffff77fffff7g21/7g29/7g12/7g18/7ffdg38/7g83/6",
  "g16/7g15/eeefffffffffefeg10/7ffffff7g10/6g16/dfffffffeg10/eeg28/e7g455/7g34/7g12/7g64/",
  "7g35/7g47/7g11/7g11/7g29/7g28/dfffffdfffffdg29/dg11/dg438/eg10/effffffeg16/effefffffff",
  "ffefefffeg36/77g10/eg24/7g17/7g28/eg69/eeg36/7g16/7g16/efeffffefeffffffffeefefff6g12/7",
  "7g46/77fffffffff7f5ffff75g21/7g54/7g202/7f7ffeffefffff7g15/6ffffdg18/efeg190/77ffdg25/",
  "66ffffffffdg11/df7g27/df6g24/eg10/7fffffeeg21/77g23/7g17/7fffff77g15/7g11/7g29/7g12/7g",
  "66/eg436/7g65/7fffff7g301/"]

/-- Packed bitset 67 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask67 : Nat := sunMask% [
  "f5fff7fefff6f5fff7feffbff6fe7ffffafef6ff7ff7fffff4fef6fffb3ffffff7fffffff6fafffcfafefc",
  "fafff7g29/7fa36fcff76fffffffffbfeg145/5df75ffbffff59ffffdffbdffefeffdffacf7fffff7fffff",
  "7ff7fffffffffeff5g13/d9fbcfdff2fffffffffafeefffffff7bf66ffefffffaf7ff7ff26g17/5g13/eg1",
  "7/eg15/4fffffdfffffdfffffffeg11/efffffffff7fefffefefffffeg17/eg15/5fffffffffbfeg15/e6f",
  "fffaffffff7ffffff7fffffffffbf7fffef7g10/eg10/bfffffff7fffffffffa2ffffe66fffeg11/b3g10/",
  "b77g158/9fffffefeffeaffffd8feffffffff5fffff5ff7fffffffffeg16/cdfbffebfaff79fbfffbfafff",
  "fffffeg11/6ff7ff6ff2fffffffffdf7g440/5fffff5bg10/7g17/5dffff5g30/bbfffffb7ffdfbbfffbbb",
  "ffdfbbff7fb7ff7bbffffbb3ff5ff3fffffffffdf7ffdfffdfffffff5fff5fffffff7ff7ffffffdf7ff7ff",
  "5fffffdg13/bfffffffff7fbbffffbbdfdfbfffdfbb7fffbbffdfbfffffbfff5fffff7fb37f5ff7dg13/df",
  "fffffdff7fd9ff5ffffffffbg10/ddffffddff5fdfff5ff9ff7ffbg22/dfffffd9g17/bfffffbffffffff7",
  "g14/dff7g13/7bffffffffdffbefffffffff6g11/cfffcfffffffffefdfffffff7fbg27/dfafff7bafff4b",
  "g10/5fffdffffffffdefeffdff5ffbbf7ff9ff5ffffbfffffffff9fbdffdf7fffdfffffff75g21/bg10/df",
  "bfffbbffffbbbfffffffffbbf7ffffffffbb3ffffbbdffffffffdf75fdfffdfffffffdfffdffefafffaeag",
  "18/dfdfffdffffbfffaeg12/afffbebcfdbeaffdefffffefeefdfefffffeeefdfeffffafbefffeafffffff",
  "ffeeecf7ff7ffffffefffffffeffeff7g11/6ff6ff7g14/7g14/7ffbffefffeg10/affffffffeffaffeffe",
  "ff6g11/7g35/eefaffeeeffffeefefeefeffffffffefefefffbbfffeag11/bfffeg12/eabefffeaefefaaf",
  "ffeafeg13/efaaeffffffffeag10/9ff7g10/bfffffffff8abfffcf7fffdff5fffe75ffdg18/affffbebdf",
  "ffa3fffffb7ffbfbfffffffffaa77fffaffffeafffffb7fffffffffcff5fddffdffbbfff79ffdg19/7ffff",
  "f5dffdg14/bbfdg13/dfbfdffbbg10/bbfffffbffffbffffdg15/dffffffffdbfffddffff4dff6g10/efff",
  "af6ffdfaeff5df6ff5fff7fcfeeeffdf77ffabfffffffff6faeffffefefffffff5fbfffefafefefa6g14/6",
  "ea76g14/cf66ffff75g13/cffadfeff6ffffffffcffeffffff7fcfffdffff77fffff7fffffffeffeffffff",
  "ffcff6g14/eff2g14/effb6fcffacg13/5ff7ffd9g13/bff7ff3fffdfafffff6ff5dffffdffffff9f3g14/",
  "7fffffddffffd9f2ff7ffaffffffffdfffff7fffff5fffff7ff7ff5ff2g21/dg13/bdffffbfffdfbff7df7",
  "ffffffff7ff75ffbff7ffbffdg10/bfffffbdffff7fffffffffbfffffff3fffff77f7fffff7bfbff7ffb5g",
  "21/bg21/dfafdfcg25/afdfffffffefefffcfefffeg11/efafffcfffffefff6fffffffefafeg15/ef5f7ff",
  "f5ff9bffffdff5feeffdf6af6ffffffff6cfefffdff7f6ee6fffbf75g20/dfffff9a6ff7bae6fffffffefa",
  "6ff7aee6feaafffeee76g14/ebfcf7dff5fcfbffff9ff5fdfffdf6fe6ffffffff5df7ffffffffcfe6dffdf",
  "75ffbafdfffffff6fefffcfefdfe9b6fffbaffffbaeffffffff6faf7fdfffff6bafff6fee5ffffffffde67",
  "f7ff7dffbffef7bffffdffbdfeg11/5dg10/cffecff9f3dffbg16/dfffefffffff7ffaffffffffdffbffff",
  "ffff6bffff7bffff7ff6cffffffffdf6eg288/"]

/-- Packed bitset 68 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask68 : Nat := sunMask% [
  "fdg11/5fffffefffffefefffffefffffffff7g13/bg15/7fefffffffffcfafff7g31/ag165/5dff5ffffff",
  "f5dffffdfffdffefefffffeg27/eff7g13/dffbfffffefffffffffeg23/bfffffffe6g17/5g13/eg33/eg1",
  "9/eg11/efffffffff7fefffefeg49/bg17/eeg18/7fffffffffbf7fffff7g10/eg10/bfffffff7ffffffff",
  "feg11/eg11/b3g171/dfffffefefffaffffdcfeffffffff5ffffffff7fffffffffeg16/ddfbfffffaff7ff",
  "bfffffag29/ag452/7fffff7g66/bbfffffb7fffffbffffbbffffbfffffffff7fbg12/3g14/dfffdffffff",
  "f5fff5g17/dfffffff5g19/bg23/bfffdfff7fffffffffbfffffffffdfffff7g30/dffffddff5ffffffffb",
  "g16/ddffffffff7ff9ff7g25/dfffffd9g77/beg25/dg19/7fbg27/dfafffffffffcg25/eg159/dfffdfff",
  "fffffeeg19/dfffffdffffbg17/bfffbfbdfdbebffdefffffefeffdfefffffffffdfeg11/eafffffffffef",
  "eeg19/effeg53/bg17/affffffffeg59/eefeffefeffffeffeg26/ebg11/bg16/eebefffefffefeg23/bbf",
  "ffffffffeeg10/9g23/deg10/dfffffff75g21/ag11/a3fffffb7g21/afffffafffffb7g18/dffbffff7df",
  "fdg25/5fffdg15/bg15/dfffdffbbg11/bfffffbfffffffffdg29/dg20/efffafeffffeeffffffff5fff7f",
  "fffeeffdff7ffebfffffffff7faeg22/afefffag15/7fag16/efeeg19/cffeffeffeg24/dg31/cffeg32/e",
  "ffbg26/d9g23/dfeffffffffddg11/9f3g26/d9f2g14/dg11/dffffffff7fffff2g21/dg19/bg23/7dffff",
  "f7g16/bfffffbdffff7g26/7fffff7ffbfffffb7g21/bg23/eg29/bfffffffffefefffdfffffeg11/efaff",
  "feg17/efeg17/eg147/7fff7fcfbfffffff7fdffffffffeg23/6fffff75fffbg15/dfffdfefbeffffeg21/",
  "dfffff6fafffffee7g10/eff7g23/eg30/bg58/6ffffffbfffffff6g11/eg289/"]

/-- Packed bitset 69 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask69 : Nat := sunMask% [
  "g33/affffff7g16/bbg22/bfffffag35/a3g177/bfffffffbdffefefffffacg26/eg25/afffffffffaffef",
  "fffffffbfe6ffefffffbfffffffe6g65/efffffdfffffdg35/eg41/dg57/bg29/bg23/e6eg16/7g10/b7g1",
  "59/9fffffefefffafffff8feg45/dfffffbfafffffbfffbfbg555/bbfffffb7ffffbbfffbbbg10/b7fffbb",
  "ffffbbbg17/7g82/bbg10/bb7fffbbg10/bg11/b7fffff7g21/dfffff9g29/dg11/9ff7ffbg29/dg17/bff",
  "fffbg26/7g14/bffffffffdffbg26/cg11/dg44/bfffffbg26/eg166/bfffeg20/dg14/ag17/bfbffffeff",
  "ffefffffeg18/effffafbffffeg11/efcg22/eg17/7g53/ag17/eg51/efafffeg24/efeffffbfffeg36/eb",
  "g10/afeg15/eeefffffffffag24/bfffffffffdg11/dg11/dg23/bfbfffffbfffffbfffbfbfffffffffbg1",
  "2/bg34/9g47/bbg22/bbg10/bbg10/bg30/bg28/affffffag13/7ffffffffdff7ffag36/ag22/ebg19/7g2",
  "2/afffffeg11/eg89/eg35/bg11/efffff6g15/bf7g29/2fffffeg29/7fffffeg21/dg13/bdffffbfffffb",
  "fffff7g11/7fffffffffbffdg16/bfffff7fffffffffbg13/77ffffffffbffffffff7g47/dg29/dg47/6g2",
  "9/5g14/dfffffeffdffafefffffffffefefffdfffffffefffbffdg20/dfffff9afffffaeeg20/aafffffeg",
  "17/bfcg14/9g25/7g11/6fffdf75ffbg23/9f6g33/bfffffffe7g10/6g53/ecffbf3dg62/bfffffff6eg10",
  "/6eg288/"]

/-- Packed bitset 70 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask70 : Nat := sunMask% [
  "g27/efffffeg41/eg11/eg35/eg166/dffdg17/dffefefffffeg30/5g22/efffffffffefeeg14/eg13/eeg",
  "17/dg47/eg11/dg35/eg41/dg27/eeg30/7fffef7g10/eg18/7fffffffffeeffffeeefffeg12/7g171/dff",
  "fffefefffefffffefeg17/7g27/dfffffffeg11/eg563/7g35/7g24/dg89/7g34/7dg20/dfffffdg29/dg1",
  "1/dff7g32/dg78/eg25/dfffffffffefdg39/efffffeg19/dfffffffffeg151/dg20/eeg19/dg15/eg17/e",
  "fffffeffffefffffeffffffefffffefefffeffffeffffffeg13/eg22/eg71/eg17/eg51/efefffeeg25/eg",
  "38/eefffffeeefffeefffeefeg27/eg46/dffdfffffdg104/dg131/dg23/effffffeg13/7ffffffffdff7g",
  "15/eg23/efefffeg16/eeg19/eg148/7fffdg25/efffffffffdg11/df7g21/dfffffdf6g35/7fffffeg21/",
  "dg43/7dfffff7fffffdg22/7g42/dg77/dg47/eg29/dg149/5g46/6fffff75fffffdg15/effffff6ffffeg",
  "29/efffffee5g10/efffff7g125/6g11/eg289/"]

/-- Packed bitset 71 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask71 : Nat := sunMask% [
  "fffff7g11/7g35/7fffbg23/bg41/bf7fffff7g158/dff5ffffffffdfffffffbdffefefffffeg27/eg17/9",
  "fbfffffafffffffffag13/e6ffffffffbfffffffe6g17/5g47/cfffffdfffffdg29/7fffffeg75/eg23/bg",
  "47/ebffffefeg16/7g10/bg166/efefffafffffefeg17/7fffffffffeg19/bfffffafffffbfffffbg23/7f",
  "ffff7g526/bg12/bffffbbffffbbfffff7ffffbg12/7g11/7ffffffdg11/7g17/dg27/bg30/b7ffffbffff",
  "bg17/b37ffff7g21/dffffffff7ffffffffbg17/dff7ffffffff9g35/dg23/bffffffff7g41/dffbg26/cg",
  "11/dg74/dfffffdff7ffffffffdff7g14/dffdffdf7fffdfffffff75g32/dg11/bbbg21/bb3g15/df7ffff",
  "ffdg14/efffffeebg51/bfbdffbebfffefffffeffffffeg16/afbffffeg36/eg17/7g53/ag11/bfffffeg5",
  "1/efaffffefffffeffffefeg10/effffffbfffeg29/eeg11/abfffeg30/eg24/bfffffffffceffffcf7g10",
  "/e7fffdg23/bfbffffe3fffffbfffbfbfffffffffef7fffffffffeag22/dg41/dg18/bg22/bg11/bbg40/d",
  "bffffdg23/affffffeffffdffffffff7ffffffffdfffffeg36/afffffeg16/eaf7g14/dffffffff5g16/ad",
  "ffff6g11/eg47/6g36/6g40/bg11/efffff7g15/bg29/bf3fffffeg29/7fffffeg21/dg13/bfffffbg11/7",
  "g11/75ffbffffffffdg16/bdffff7g17/bfffff77ffffffffbffffffff7g77/dg47/6g11/eg23/dfffffff",
  "fdff7fffffdffff7fffffffffdffffffff7ffff7fffbffdg20/dfffff9ffffffff7fffffffffbg10/bbfff",
  "fff77g20/dff7ffffffffdff7fffffdffffeg23/edffdffdg23/dff9feg33/bfffffffe7ffffffffdfefff",
  "ff7g33/dg17/9g37/ag11/bfffffffffbfffffbfffffff6fffffffffdf6g289/"]

/-- Packed bitset 72 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask72 : Nat := sunMask% [
  "g144/af4004ffffffff40a7ef4cf4ffffffefccec6f4c45ffffff3ff555afc98fafc9ff6f445cffffff6f4",
  "4d4eff4052fe6263fc00fefcfdc3f622eeff1642f6f043fd11d2f40f42f702ef840f5f86ff4f95177f848f",
  "4fffffffffdfdfffffff86466fff555fffffff859f5fef67efffffff84844fa4645ffef66fac8ffffccfff",
  "ce44cf951ccff7155fbfbfffc40f4f8706c646454fffffff06136a868f4ffffffecedfc666f77a9ec9e7f7",
  "155aae99d2279f4f4645cffffff246f3f64665f22f63722f016efeebe246f1cf07f54f4605531f115a8e8f",
  "ff8f8bc7040447f62f6f04fe6b048fcfffffffcccec74ccf53065063f41c6b8c98d304bf4fccf5cg12/744",
  "60533f7373ac404bfdd9d74646cf951f474644c31f115b8c8fc30703cg144/a8f8fcbff1f5fff236e8fcf4",
  "ffffffecfcefecfccda8f446bff846a8fd8de8f9f4ecfc5cffffffa8f084e8fc8dbaf626ffffffeffcdcec",
  "ff4faaff66acf404b9f115a8f8fcg150/20f02f20f0fff0ff6fa0f8ffffffffeffdefffffff20f42f7ff06",
  "fa9f9af6cffff64f47fffffff21fa2fffffff22f6ffa2f42ffffcff28f02f20f17f24f02fb1f13f20f1g15",
  "8/bff9fdf5f13g14/dfdfdf5fd5db1f5ffbff9ddb9f99dbbfffffdf55dffffffb1f11dfffd9db3f73fffff",
  "ffbfffddb3f31db1f15dbff13db1f91df1f1fdb9f13df8c88cf4fff4f0f226f0f9f4ffffffffccfcf44c45",
  "f04416ff40c6f8c99df0f9fcf4445cfffffff262a6f046f5f3ff37f2c00cffcf9cf0601cf05d44ff6104f1",
  "d11ff040f4f0782c3951157555f5ff5137bdd9fdfffffffdddfdf55d553155173f5155f9d99d755df7g12/",
  "31711771f71533f73ffff555bfdd9d31711d315555fffffff3d1f53151f531753d35ff3520fff4ffff26a8",
  "fffcg18/20ff063fff44a8ff8fffffff64ff5cffffff20ff0460ff05g12/afff9e66ff6f22ff6425ff4431",
  "ff1530ffffa8ffbf3362273060f5f1ff37b048g10/cced744c4534440fbf5175f8c98d304df574455dg12/",
  "704405b2e627bacf8fbfcc9d3fe00d7c55457f644539d9153362f7317f3d654644654ff4f54667e54ef4ff",
  "fffffdceec755f5567464f7f46c4efefffffffff7d575fffffff6546646fc6cd67e66f67c645efcedcg12/",
  "65664477f777e546f5f5766d33f1952af1f4f241a6a34ff4g18/3245f6ffffffafcb8dfafffc764ddcg12/",
  "e245a52af7a6ffffffafcd9c22698cffffff2f618fffffff2241f42a71acb8cd8cb8ccfff8ccaeb8ccfcff",
  "fffffffeeefcfccdb8cdcebfccfff8cd8db8cdfcfcccdcffffffb9ec9cf8ccedbaeeaeffffffbfdc9cb9ef",
  "8cf8ddccfcedccbfdd9db8ccfcb8ffbc31f1f7fffffff05066e048f6ffffffecccee644e47ffffff3f4046",
  "b8c9cff05fff64445effffff326a66e244f722e6663ac056afeefe2f604e205147346146b9f9df2040f6ff",
  "ffff304004315ff5ffffffa059f4g12/644c4564444f3f4264a8f9fd2049f46544dfffffff606085626405",
  "bafeae22c224efcedd20600c205145246f0431d1153153f5ffffff28501560c0f5f0f03g13/ececfd64cc5",
  "ff144373f7f55a8e99d244ff574445dffffffa8c8fd60441522ef3722c015ffdddd31711d20f1752660173",
  "1d115f042g21/26f3fa14fffffffffeccfffeecfcfa04f0fffffffa8cf8fa04fffe46fdfffffffb26fffe4",
  "4f8fa2ef2fa6cf0fffffffafefcff05fffaf6f2ffbg16/b9d99f3fdffff151bff159fffffffffdddffffff",
  "ffb9fd9fffffffb9d99f3159ff75f5dfffffff3373bf71559fb3ffbfffffffbfddff3ff39f7155df7575df",
  "31d19ff1f1ff3371bfe8f88e6a40f6f05027e248f6g12/644c47706c067f4546e8f98ff249f6g12/606407",
  "ffffff62e62662c006efcc9f60e00e6159f66f600e71d11f68f0f660722ea0528c3f53f5ffffffa05ff4ff",
  "ffffeedeec645e45715737ffffffa9db8d227bf664d75cffffff64564464564d2ff62662d304afde9c3072",
  "0effffffacfa8cf9d3172e72f6207a2c7f7115797g10/979f5fffffffdfdff7dfd5dfb77377f7955f9ff9d",
  "7b7bf77d755dffffff7f75557d75957bff377bf315fffd9d79791d7b73f77d7155ffffff7971fdfdffbd20",
  "ff8620f1f4f0f1e6a0f9fcg12/64fdc5a8ff8e3ff1f4baf9cf20f9f4g13/0f98471f595aaffae77f5d5bff",
  "d9d6ff5cc60f1c424f18f31f595a8f9fc64f5ed226b3ea049f6f06926e44df6fffffffccdee66cd47214d1",
  "63f49cfacef8f6049f6656d5fffffff226b26604d8722efa66fc926bfdd9f30f94ea8dfce2c690671d91f2",
  "04bf621f92f31f1f57155f5f355ffb359f5fffffffdfdfd755d5f7f5d773f5355bbf99d3159f5fdddddfff",
  "fff31591571551533f73f3fd115bfddfdffffff35515535795533d11f3151f531713df8fcfff8c8fcfaeaf",
  "eg13/cedfcfecdfff9ddffffc9fcfaebfffffffffdddfdfffffff8dffff8ccfdfaeefefaf8fcfffcfcf8ec",
  "fefcd9fcfce8fef9d9fdf8c8fef8f8fc"]

/-- Packed bitset 73 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask73 : Nat := sunMask% [
  "g144/2f4004ffffffff4026ef4cf4ffffffefccec6f4c45ffffff3ff155afc98dafc9ff6f445cffffff6f4",
  "4446ff4052fe6262fc00fefcfdc2f622e2ff1442f6f043fd1152f40f42f702cf840f4f84ff4f95177f848f",
  "4fffffffdddfdfffffff84446fff155fffffff849f4fef67efffffff84044f84445faef66fac0ffffccdff",
  "c644cf85144fd7155fbfbfff840f4f8706c646454fffffff06036a068f4ffffffececfc666e77a8ec9e3f7",
  "155a8e99d2069f464645cffffff206f1f60641f22e63622e014afeebe206f1cf07f54f4601431f115a8e8f",
  "fa8f8bc3040043f62f6f04f26b048f4fffffffcccec744cf53044063f4044b8c98d3049f4744f5cg12/704",
  "40533f73732c004bfdd9d74644c3051f434600431d115b8c8fc30702cg144/a8f8fcb9f1f5fff026a8f8f4",
  "ffffffecfcefecfccda8f406bff044a8f98da8f9f4ecf45cffffffa8f004e8fc8daaf626ffffffeffcdcec",
  "ff4faaff66acf004b9f115a8f8fcg150/20f02f20f0fff0ff2fa0f8ffffffffecfcefffffff20f42f3ff06",
  "fa8f9af64fdff64f47fffffff20f02fffffff22f6ff22f02feffcff20f02f20f16f24f02f31f13f20f0g15",
  "8/bff1fdf1f13g14/dfdfdf5fd5db1f5ffbff9ddb9f99db3fbfff5f55dffffffb1f11df9fd9db3f73fffff",
  "ffbffd9db1f11db1f15db5f11db1f11db1f1fdb1f13df8c88cf0fff4f0f026f0f8f4fffffffcccecf44c45",
  "f04406ff4044f8c98df0f9f4f4445cfffffff26226f044f5f3f737f2c004ffcf9cf0600cf05144ff6004f1",
  "d11ff040f4f0702c3151157555f5ff5137b9d9fdfffffffdddfd755d553155173f5155b9d99d755df5g12/",
  "31511571f51533f73777d555bfdd9d31711d315155ffffff31d1f53151f531713d31ff1520fff4ffff26a8",
  "fffcg18/20ff063fff44a8ff8dffffff64ff5cffffff20ff0460ff05g12/afff9c66ff6e20ff4424ff0431",
  "ff1520ffff20ff2f3262273040f5f1ff37b048fffffffffccced744c453044073f5155b8c98d3049f57444",
  "5dg12/70440532e627bacf8dbfcc9d3f600d7455457f644531d1153262f7317f3d654644654ff4f54666e5",
  "4ef4ffffffedceec755f5565464f7f4644efefefffffff75575dffffff65464465464567e66f67c644efce",
  "dcg12/65664477f7776546f465766c33f19522f1f4f241a6a24ff4g18/2245f6ffffffaac98daafffc6645",
  "dcg12/62458522e7a6ffffffafcd9c22618cffffff26618fffffff2241f42271acb8cc8cb8ccfff8ccaeb8",
  "ccfcfffffffeeeeefcfccdb8cc8ebfccffb8cd8db8cdfcfcccdcffffffb8cc8cf8cc8dbaeeaeffffffbfcc",
  "9cb8ef8cb8ddccfcecccb9dd9db8ccfcb8ffac31f1f7fffffff04066a048f6ffffffecccee644c47ffffff",
  "3f4046a8c9cff04fff64445effffff2262666044f722e66622c046afeefe2f604e205146246046b9d9df20",
  "40f6ffffff204004315ff5ffffffa048f4g12/644c4564444f3f4044a8f9fd2049f464445fffffff204004",
  "604405aaeeae22c004efccdc20600c205144246f0431d1153151f5ffffff2040152040f5f0f037g12/eccc",
  "fd644c5ff044173f4f55a8c99d204ff564445dffffffa8c8fd60441522ef3722c015ffdddd31711d20f155",
  "24601531d115f040g21/26f2fa04fffffffffeccfefeccfcfa04f0fffffffa8cf8fa04fffe44f5fffffffa",
  "26fffe04f0fa2ef2fa2cf0fffffffafef8fa05fffaf6f0fbbffbg13/b9d99f3f5ffff151bfb159ffffffff",
  "fdddffffffffb9dd9fffffffb9d99f3159ff75f5dfffffff3373bf71559f33f7bfffffffbfddff3f719f31",
  "51df7575df31d19f31f1ff3171bfe8f88e6040f6f04026e048f6g12/644c476044067f4046e8f98f6049f6",
  "g12/604006ffffff62e62662c006efcc9e60600e6051f66f600671d11760f0f660702e2052043f53f5ffff",
  "ffa05ff4ffffffecdeec645e45315717ffffffa8db8d227bf664565cffffff6456446456452ff62622d204",
  "afde9c20720cffffffacfa8c31d3152272f620722c797115797g10/979f5fffffffdfdfd7d7d557b77377f",
  "7155f9ff9d7b7bf77d755dffffff7d75557975157bf7377bf115fffd9d79711d7b73777d7115ffffff7971",
  "f5f9ffbd20ff8420f1f4f0f1a6a0f9f4g12/64fdc5a8fd8e3ff1f4a8f98d20f9f4g13/0f18471f595aaffa",
  "e77f5d5bffd9d6ff5cc20f1c424f18f31f195a8f9fc64f5ec226b262049f6f04926e44df6ffffffeccdee6",
  "44d47204d063f494fa8cf8f2049f6644d5effffff226b26604d0722ef262fc906bfdd9f20f90ea8dfce246",
  "90631d9172049f620792e31f1f53151f5f151f7b159f5fffffffdddfd755d5f7555573f5155b9d99d3159f",
  "5fdddddffffff31511571551533f73733d115bfddfdffffff31515535711531d11f3151f531713df8f8fff",
  "8c8fcfaeafeg13/cccfcfcccfdf9ddffffc8fcfaebfffffffffdddfdfffffff8cffff8ccfdfaeefefaf8fc",
  "fffcfcf8e8fcf8d9fcfce8fcf9d9fdf8c8fcf8f8fc"]

/-- Packed bitset 74 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask74 : Nat := sunMask% [
  "g144/2f4004ffffffff40a7ef4cf4ffffffefccec6f4c45ffffff3ff555afc98fafc9ff6f445cffffff6f4",
  "4d46ff4052fe6263fc00fefcfdc3f622e6ff1642f6f043fd11d2f40f42f702ef840f5f86ff4f95177f848f",
  "4fffffffffdfdfffffff86466fff555fffffff859f5fef67efffffff84844fa4645ffef66fac8ffffccfff",
  "ce44cf951ccff7155fbfbfffc40f4f8706c646454fffffff06136a868f4ffffffecedfc666f77a9ec9e7f7",
  "155aae99d2279f4f4645cffffff246f3f64665f22f63722f016efeebe246f1cf07f54f4605531f115a8e8f",
  "ff8f8bc7040447f62f6f04fe6b048fcfffffffcccec74ccf53065063f41c6b8c98d304bf4fccf5cg12/744",
  "60533f7373ac404bfdd9d74646cf951f474644c31f115b8c8fc30703cg144/a8f8fcbff1f5fff236e8fcf4",
  "ffffffecfcefecfccda8f446bff846a8fd8de8f9f4ecfc5cffffffa8f084e8fc8dbaf626ffffffeffcdcec",
  "ff4faaff66acf404b9f115a8f8fcg150/20f02f20f0fff0ff6fa0f8ffffffffeffdefffffff20f42f7ff06",
  "fa9f9af6cffff64f47fffffff21fa2fffffff22f6ff22f42ffffcff28f02f20f17f24f02f31f13f20f1g15",
  "8/bff9fdf5f13g14/dfdfdf5fd5db1f5ffbff9ddb9f99dbbfffffdf55dffffffb1f11dfffd9db3f73fffff",
  "ffbfffddb3f31db1f15dbff13db1f91df1f1fdb9f13df8c88cf4fff4f0f226f0f9f4ffffffffccfcf44c45",
  "f04416ff40c6f8c99df0f9fcf4445cfffffff262a6f046f5f3ff37f2c00cffcf9cf0601cf05d44ff6104f1",
  "d11ff040f4f0782c3151157555f5ff5137bdd9fdfffffffdddfdf55d553155173f5155f9d99d755df7g12/",
  "31711771f71533f73ffff555bfdd9d31711d315555fffffff3d1f53151f531753d35ff3520fff4ffff26a8",
  "fffcg18/20ff063fff44a8ff8fffffff64ff5cffffff20ff0460ff05g12/afff9e66ff6f22ff6425ff4431",
  "ff1530ffff28ffbf3362273060f5f1ff37b048g10/cced744c4534440f3f5175f8c98d304df574455dg12/",
  "70440532e627bacf8fbfcc9d3fe00d7c55457f644539d9153362f7317f3d654644654ff4f54667e54ef4ff",
  "fffffdceec755f5567464f7f46c4efefffffffff7d575fffffff6546646fc6cd67e66f67c645efcedcg12/",
  "65664477f7776546f5f5766d33f1952af1f4f241a6a34ff4g18/3245f6ffffffafcb8dfafffc764ddcg12/",
  "6245a52af7a6ffffffafcd9c22698cffffff2f618fffffff2241f42a71acb8cd8cb8ccfff8ccaeb8ccfcff",
  "fffffffeeefcfccdb8cdcebfccfff8cd8db8cdfcfcccdcffffffb9ec9cf8ccedbaeeaeffffffbfdc9cb9ef",
  "8cf8ddccfcedccbfdd9db8ccfcb8ffbc31f1f7fffffff05066e048f6ffffffecccee644e47ffffff3f4046",
  "b8c9cff05fff64445effffff326a666244f722e6663ac056afeefe2f604e205147346146b9f9df2040f6ff",
  "ffff304004315ff5ffffffa059f4g12/644c4564444f3f4264a8f9fd2049f46544dfffffff606085626405",
  "bafeae22c224efcedd20600c205145246f0431d1153153f5ffffff20501560c0f5f0f03g13/ececfd64cc5",
  "ff144373f7f55a8e99d244ff574445dffffffa8c8fd60441522ef3722c015ffdddd31711d20f1752660173",
  "1d115f042g21/26f3fa14fffffffffeccfffeecfcfa04f0fffffffa8cf8fa04fffe46fdfffffffb26fffe4",
  "4f8fa2ef2fa6cf0fffffffafefcff05fffaf6f2ffbg16/b9d99f3fdffff151bff159fffffffffdddffffff",
  "ffb9fd9fffffffb9d99f3159ff75f5dfffffff3373bf71559f33ffbfffffffbfddff3ff39f7155df7575df",
  "31d19ff1f1ff3371bfe8f88e6a40f6f05027e248f6g12/644c47706c067f4546e8f98ff249f6g12/606407",
  "ffffff62e62662c006efcc9f60e00e6159f66f600e71d11f68f0f660722e20528c3f53f5ffffffa05ff4ff",
  "ffffeedeec645e45715737ffffffa9db8d227bf664d75cffffff64564464564d2ff62662d304afde9c3072",
  "0effffffacfa8cf9d3172e72f6207a2c7f7115797g10/979f5fffffffdfdff7dfd5dfb77377f7955f9ff9d",
  "7b7bf77d755dffffff7f75557d75957bff377bf315fffd9d79791d7b73f77d7155ffffff7971fdfdffbd20",
  "ff8620f1f4f0f1e6a0f9fcg12/64fdc5a8ff8e3ff1f4baf9cf20f9f4g13/0f98471f595aaffae77f5d5bff",
  "d9d6ff5cc60f1c424f18f31f595a8f9fc64f5ed226b3e2049f6f06926e44df6fffffffccdee66cd47214d1",
  "63f49cfacef8f6049f6656d5fffffff226b26604d8722efa66fc926bfdd9f30f94ea8dfce2c690671d91f2",
  "04bf621f92f31f1f57155f5f355ffb359f5fffffffdfdfd755d5f7f5d773f5355bbf99d3159f5fdddddfff",
  "fff31591571551533f73f3fd115bfddfdffffff35515535795533d11f3151f531713df8fcfff8c8fcfaeaf",
  "eg13/cedfcfecdfff9ddffffc9fcfaebfffffffffdddfdfffffff8dffff8ccfdfaeefefaf8fcfffcfcf8ec",
  "fefcd9fcfce8fef9d9fdf8c8fef8f8fc"]

/-- Packed bitset 75 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask75 : Nat := sunMask% [
  "g146/6f3g15/eg17/eg23/efffff6g31/6fffffffff7fffffff6g11/3fffefffff7f3ffffff7ff7g10/bfb",
  "g30/7ffffffffb7bf7g15/b7fff7f77g21/77ffffbg17/7fffff77ffffefeg29/eg17/7fffbfffffbfeg21",
  "/efffff6f7fffef6fffefeg11/eg15/efffffffff77feeff72fffffffffbfbg11/eeeg15/3g10/7bfeg21/",
  "67ff7ff7g11/bg22/bbffffefef3f7g165/efffeg10/eg17/efffffeffefff6fefffeg13/efffffaffaeg1",
  "1/eg10/e6g10/bg158/7fb3ffffbg11/bg36/bffffffff7g11/7g11/bg17/bf33ffffb7g10/77g166/bg69",
  "/7f33ffffffffbg17/3f3fffffb7g22/33g147/7bffff77g11/bg16/7ff7g19/77ff7g13/7f7f7f7fffff7",
  "f7fffff7f7fffffff377ffff7ff7g19/37ffff7g17/ag33/6ffffaffffffff6fffefffffff7ffb7f6fff7g",
  "17/ef7fffffffff7g10/bffefffffbffbfffffafffeg10/ag12/efeg17/7fffefaff26ffff77g16/eeffff",
  "fffbfffffefffffbfffff3g17/3fffeffff77f3fff7f77ff6g11/eefeffffffffeeeg15/eeeeffeg11/7g1",
  "8/efff7f6g11/efeg21/7ffffe6fff7f77ffffbbg63/eg17/effffff7bg16/bbg21/e7ffff7fffffeffeff",
  "eefffffffffeeeg11/eeeg15/effffefeffeeffeffeefeg13/eeeg45/eeeg11/bg16/eafefffffffeeeeg2",
  "1/ebeff7fffff66ffefffffff7fb7ff666fffffeeeg14/7b7g20/ef6fffffffff7fbf6g13/bfbg19/7ffff",
  "fffff3g11/bf6g13/7f3f7fff7f7fbfffffff7f6fffffffffbfffffbg17/7g10/7f37g44/7f77ffffbffff",
  "ffff77g25/37fffff7fffffff37f3g63/efffffeg17/efaff6ffffff6g16/77ffffaffag21/7g463/7g16/",
  "bg60/77fff7f7fffff7g23/7g25/7fff6g15/bfeg17/7g19/6fff6g13/7g17/7f7f7g15/bf6fffffffff7f",
  "ffeg11/7efbeff6g10/eeffeg13/eeg11/efffffefbffffff6f77g10/7ffb7ff6ff7f2fff6fffff6ffffff",
  "f3fffffffffeg10/bffffffef3g292/"]

/-- Packed bitset 76 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask76 : Nat := sunMask% [
  "g146/6f3g33/eg23/eg47/7g19/3fffefffff7f3ffffff7ff7g52/bfff7g22/77g22/7ffffbg23/77g58/b",
  "fffffbg23/efffff7f7fffffffffeg29/efffffffff77fffff7eg77/67ff7g43/eg186/eg17/eg12/7feg2",
  "3/affag23/e7g10/bg158/7fb3ffffbg81/bg17/bff3fffff7g11/7g166/bg69/7f3bffffffffbg17/3fbg",
  "29/3bg148/bffff7g29/7g26/7g15/7f7g32/7ff7g20/7ffff7g65/eg11/7fffff6fff7g43/efffffbffff",
  "ffffefffeg23/efeg26/b6g49/7g17/7ffffffff77f7fff7f77ff6g23/eeeg16/eefffeg11/7g18/efffff",
  "6g11/eg23/7ffffeffff7f77fffffbg63/eg24/7bg45/7fffffeg30/eeg16/effffeg11/eg64/eeeg11/bg",
  "53/bfffffffffeg11/7fb7ff6f6g23/b7g22/efffffffff7fff7g35/7fffffffffbg27/7f3f7fff7f7fbg1",
  "9/bfffffbg28/7f37g88/37g14/7g65/efffffeg17/eg34/affag21/7g463/7g77/7ffff7f7fffff7g23/7",
  "g600/"]

/-- Packed bitset 77 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask77 : Nat := sunMask% [
  "g206/efffff6g41/7g29/7ffffffff7ff7g53/7ff7g20/7f77g89/eg21/bfffffffeg21/efffffff7fffef",
  "efffefeg40/eefffeg23/eeeg29/eg21/e7g17/bg22/bbg191/eg17/eg12/6fffffeg22/eg12/eg22/bg16",
  "1/7g107/3ffffbg12/7g238/b7g28/bfffffbg23/b3g183/7ff7g23/7g53/7g20/7g56/eg35/7g17/eg11/",
  "7g86/7fffff7g71/7f7fff7f77ff6g23/efeg15/eeg16/7g18/efffffeg11/eg36/7g87/efffffffbg45/7",
  "g11/eg24/eeg16/effffefffffefffffeg17/eeg124/6ffefffffffffb7ffffefffffeeeg14/7f7g36/eg3",
  "5/7fffffffffbg11/bf6g15/bf7fffff7g11/efffffffffbfffffbg28/7f37g62/7g25/37g14/7f3g63/ef",
  "ffffeg17/eg11/eg17/7fffffffag21/7g541/7ffffff7fffff7g23/7g29/6g35/7g77/7g456/"]

/-- Packed bitset 78 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask78 : Nat := sunMask% [
  "g148/3g33/eg23/efffff6g41/7g19/3fffefffff7f3ffffff7ff7g10/bg41/b7ff7g22/77g21/77g66/eg",
  "21/bfffffbfeg21/efffff7f7fffffffffefeg27/efffffffff7fffefffag55/eg21/67ff7g37/bbffffef",
  "efbg171/eg10/eg17/effffffffefff6fefffeg19/effeg12/eg11/6g10/bg454/bg69/7f33ffffffffbg1",
  "7/3f3fffffbg23/33g210/7g19/7fffff7f7g22/7ff7g19/37ffff7g17/ag33/eg35/7g17/eg25/efffffb",
  "ffffffffbg14/bg32/7ffffffffb7fffff7g25/bg35/3ffffffff77f3fff7f77g17/effffffffeg17/eeeg",
  "15/7g18/eg17/efeg21/7ffffeefff7f77fffffbg89/bg45/7fffffeffeffeg10/eg13/eeeg15/efffffff",
  "ffeffffffeffeg61/eeeg31/eg37/7fffffefffefffffff7fb7ff7f6fffffeeg17/7g22/eg13/7g13/bg21",
  "/7fffffffff3g11/bf7g13/7f3f7fff7f7fbg19/bfffffbg28/7f37g46/7g15/7g25/37g14/7g65/efffff",
  "eg22/6ffffffeg16/7g30/7g463/7g77/7ffff7f7fffff7g23/7g25/7fff6g35/7g37/7g39/6fffffffff7",
  "fffeg11/7efbfff6g10/eg17/eeg11/eg17/7g10/7ffbffffffff2g17/3g29/3g292/"]

/-- Packed bitset 79 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask79 : Nat := sunMask% [
  "g148/bg57/eg37/7g29/3fffefffff7f3fffffffff7g52/b7g25/7g46/7fffff77g64/bg23/efffff7g11/",
  "eg29/efffffffff7fffffffag23/eg29/bg23/67ff7ff7g34/bbffffffff7f7g180/eg17/effffffffefff",
  "ffeg23/effeg194/7ff7ffffbg48/bg50/bff3ffffb7g10/77g236/7f7g27/7g31/7g148/7g35/7g22/77g",
  "16/7f7fff7fffff7f7fffff7g16/7g28/7g56/affffffffeg11/7ffbff6g23/7g20/bffffffffbffbg62/7",
  "7g49/7g17/7ffffffff77f7fff7f7fff6g23/efeg16/eefffeg11/7g18/efffff6g11/eg23/7ffffe6ffff",
  "f77fffffbg63/eg17/effffff7bg16/bbg22/7ffff7fffffefffffeg24/eeg21/efeffeffffffeeg64/eeg",
  "66/effffffffeg13/b7ffef6fffffeeg17/7g22/6fffffffff7g49/bg11/bg15/7f3g17/7g11/bfffffbg1",
  "7/7g10/7f3g63/7g25/3g14/bff7g63/efffffeg17/efag27/7ffffeffag21/7g541/7ffff7g135/7g17/7",
  "f7g476/"]

/-- Packed bitset 80 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask80 : Nat := sunMask% [
  "g149/cg11/7g20/ceg13/dffdbffffcbfffffeg10/def4g14/ceffffcffcfffffffffbg11/bg11/bffffdf",
  "f5fffffeg32/efe6g23/effffffffdfd5g10/e6g41/dfffffdffef77ffffffffef7g15/edfcffeff7g10/d",
  "dfffbfffffdfeg16/3fffef7fffff37fffcdeffeebeffef3g17/77fff9fffff9fdffff4cfffefeg21/ceef",
  "ffdfdfffd0eg17/eg22/7g10/e0cffff9dg21/bbg10/dfdg149/cfffffdffffbeg15/ceffffcfdfffcceff",
  "fbdg10/dfefffefeg15/dbfffffeefffffffffefcg21/bbffffbg156/6g11/6ffffbg11/deg10/d7g10/9g",
  "12/7g29/6g11/7ffffbg12/7ffffdg161/dfdffff7g16/dfdfffdfdfffdffffffddfff9fdg10/7g10/95df",
  "ffdg18/ddfffbfffffbg17/bfdfff9g148/df5fffddfdffff77g14/ddfdffddf5ffdf57ffffffffdfffffd",
  "ff7g15/dffffff7fffff7fffffffffdfdfffff7g18/7fffdg12/b7fffffcfffffeg29/efffffcg17/eg11/",
  "dffff3g17/9effff7g17/bg17/77fffff5g26/dff7ffdfffffdffdffdffdfffff7g22/7g54/dffcfccffef",
  "fcffeg17/efefffffffffcecg34/efcg10/efffffffffcedcg35/dffff9ffffdffffffbg28/dg10/dbg28/",
  "efbfffffag16/bbg22/9fffff9g10/efffffefaffffeg11/eeffffcfdfffddfffeefffffdfdffeffffffeg",
  "16/edg18/9dffeg19/bg29/6ffffeg10/cfefffceg17/bg10/ef7g10/e7ffffdg12/5fffeeffffef7g16/b",
  "fffff9g12/ccfffff5g27/ef7ffffcfffffecfffbfdfff9f6g15/8f7ffff7fffffeefffa66fffeddfffb7f",
  "fffbg12/77fffbg10/dffffffdffffffbg16/dfdffddffffddg11/dfdg21/bg12/bfffd9ddffdfddfffbbg",
  "16/bbg29/3g29/0g47/6fffff0g51/dg23/dg12/dg16/d9g17/bffffddg16/dg24/bfffff9fffff9ffffff",
  "cfffccfeffffaffffag16/cfffffeeaeffcfcefffbffffc9g17/c9g12/effff9fffce9fffebg17/bfffff9",
  "fffffbg150/15g40/77g17/7ffff7g11/dfffffbffffff7fffff5ffff9dg29/dg10/86fffff4ffffe6g21/",
  "df7ffff8efffffffffdg23/d94ffffbfffffaeg35/7fffdg10/ef3effddf7ffeff6g14/cfffffcdf7fffff",
  "fffebg10/c9f6ffeg12/b36fffdbffffff6ffed7fffdfdg22/b3ffffbfffff9g290/"]

/-- Packed bitset 81 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask81 : Nat := sunMask% [
  "g227/7g65/7g77/7g11/7g50/eff7ffffffffeg17/effeffeg18/bfffffffeg20/effffffff7fffefefffe",
  "feg23/7fffffffffbffffffeefffeg23/eeeg10/eeg17/eg22/7g11/7effffbg22/bbg173/bg17/eg11/eg",
  "41/bg41/bg526/bg29/bfffffbg23/bg187/7g23/7g65/7g65/eg34/7g18/effff7g36/7g82/7g63/effff",
  "feg17/efefffffffffeeeg47/eg10/eg190/efffffefag16/eeg16/eg10/effffffeg16/eg43/bg29/eg15",
  "/efefffeeg28/eg13/7g29/7g16/bg18/eeg35/7ffffefffffeefffbfffffbf6g15/bf7g16/eefffffffff",
  "bfffffbg12/77g28/bg77/bg16/bbg47/bg83/eg124/bg59/bg10/eeffffffbg21/efffffeeaeffefeefff",
  "bffffebg18/bg12/eg10/bffffbg17/bg162/b7g82/bffffff7fffff7ffffbg42/7g35/7g41/7g47/7g14/",
  "ef3eg11/eg14/efffffeg11/ebg11/bf6ffeg12/b37ffffbffffff6ffff7g28/b3g10/bg290/"]

/-- Packed bitset 82 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask82 : Nat := sunMask% [
  "g242/defffffffdg33/bg49/7g32/dfddg11/7g80/effdffeg13/ddfffffffffdg18/bfffeg18/ebfffeg2",
  "4/dfffff9fdg34/eg11/3g53/6fffffbg197/bg22/dfffffdcfffffdg10/dg23/dbg496/dffffff7g24/dg",
  "39/9fdfffdg23/bfffffbg19/dfffbg154/ddfffffff7g14/dffdffdff5ffdff7g14/dff7g69/dg25/eg65",
  "/dffff3g17/9g102/7g22/7g54/dg14/eg29/cfeg47/eg10/edg36/dg158/efag17/eg10/ddfffeeg34/ed",
  "g22/eg216/ef7ffffcffffffdg11/7g15/df7g10/eg10/eddg226/1g47/6fffff4g51/dg23/dg12/dg35/b",
  "g59/dg10/ddffffffbg21/cfffffeeag15/c9g17/d9g12/effffdfffffdfffebg23/dg198/77g17/7g16/d",
  "fffffbffffff7fffff5ffff9dg29/dg22/eg65/b7ffffbfffffag66/6g21/df7g23/6g21/dfffffff6fffd",
  "7g40/dg290/"]

/-- Packed bitset 83 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask83 : Nat := sunMask% [
  "g161/7g20/cg17/dfffffeg35/cffffffffdg41/7g40/e7g32/dff5g62/eg11/eg17/edfdffeg14/dfffbf",
  "ffffdfeg20/eg12/cfefffefeffeg24/dfffff9ffffff6eg27/ceffffdfdfffd6g18/eg34/adffffbdg33/",
  "dg162/bg17/eg10/deffffbg35/dbfffffeg490/dffffff7g22/dfffffdg35/97ffffdg23/bfffffbg23/b",
  "g154/ddfffffff7g14/ddfdffddf5ffdff7ffffffffdfffffdff7g95/eg35/cg34/3g17/bfffff7g36/7g3",
  "2/dfffffdfffffdffdffdg31/7g57/efeeffffffffeg17/efefffffffffcfeg36/dg10/eg10/eg42/bg40/",
  "dg42/bfffffag40/dfffff9g16/efag17/effffcfdfffffffffefffffdfdffeg23/edg22/eg49/6g15/dfe",
  "fffdeg42/7ffffdg22/ef7g22/dg13/eg33/ef7g11/efffffdfffff6g15/df7g15/efefffefdg196/3g29/",
  "6g53/ag51/dg23/dg12/dg16/ddg17/bg59/9ffffffefffddffffffag21/cfffffeeafffcfeeffffffffc9",
  "g17/dbg12/efffffffffeffffebg23/dg156/3g41/77g17/7g22/bffffff7fffffdffffbdg29/dg10/a6g1",
  "0/e6g64/b5g10/aeg52/3eg11/6g21/df7fffffffffbg11/9f6g15/b37fffdbffffff6fffdg41/9g290/"]

/-- Packed bitset 84 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask84 : Nat := sunMask% [
  "g213/eg13/7g15/eg17/bg23/bfffffff7g41/7g47/7g80/efffffeg47/eg12/effffeeg35/bfffffffeff",
  "fefeg21/eeg11/7g18/eg22/7g11/6effffbg197/beg15/eg11/eeffffbg13/efffefeg16/bffffffeffff",
  "fffffefeg196/eg83/6g11/7g191/7g64/bg29/bfffffbg23/bg163/7g29/7g101/7fffffefffffeg53/eg",
  "16/3g17/bg42/7fffff7g53/7g22/7g63/effeg20/efefffffffffeeeg47/efffffffffeeg190/efffffff",
  "ag16/eeg16/eg34/eg73/eg17/efffeeg28/eg12/eg67/eg35/7ffffeffffffeg11/6g15/bf7g10/eeg15/",
  "bfffffbg186/3g29/3g47/6fffff6g124/bg59/bg11/efeffffbg21/efffffeeg16/ebg18/bg12/effffff",
  "ffeffffffbg181/7g40/77g40/bffffff7fffff7ffffbg42/7fffff7ffffe7g23/7ffffag35/b7ffffbfff",
  "ffag60/7fffff7g77/7ffff7g331/"]

/-- Packed bitset 85 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask85 : Nat := sunMask% [
  "g144/afff67ffffffffdfeg19/7fcf65ffffff7fffffafcfefafcfff6fcg11/dff5ffff7f2fef6fffcfefe",
  "ffffd7fffffefff6f6ffff73fff7f6feff73fff7fffdff5ffefffffdf77ffcff4g20/ef66ffff7ffffffff",
  "fdffffffffeffffffffdf7fffef7fffffffffcg13/7fffdfeffffff7ffffffffeff6ffffff6ffff4ffffff",
  "fffbf7g15/dfc6ffff7efffff7ff9fdaffbfdeffdfcg21/eff3ffff7bff8fefffefe3g23/effcfffff9ff7",
  "fff64fffeg23/ceefffcf77ffd66ffffffbff9adbffff4g21/e3f7ffff7bfffacbfffbd7ffffffffdff7ff",
  "fff3ffb37fffefe3ff9g146/eg15/3feg11/efffefffffffefffffffff7fffffffefffffeg15/bfffffbff",
  "fff2fffffffeg17/efffffffff3g454/dfffffb7g23/7ffffdffbff9ffffffffbg20/97ffffdffbfff3g13",
  "/bffb3ffffb7fbffbffbffffffffdffbff93fffdfbdfffffffffb37g14/ddfdffddf5ffdd7fffddg11/bfd",
  "ffdg25/37fff9bdfffffdfffbffffdd7ffffbf7fffb3g10/93f3ffff57fddfffffbf7bfdffdffffffffddf",
  "dffddf57fdff7bfdffdffddffffdff7g24/3g17/3ffbff3g17/7fffff3ffdff7fffff6g11/effffcg18/ef",
  "fffefffffcefffefffffff7ffffdg11/7g18/effffe7fffffffffef6ffff67ffff77g11/3fffb73g11/bfd",
  "g11/dffd7fdf75ffdfffbfdf7dffdfbdbfdfff7fdffdg14/dfffbfffffffffbfffffff3g11/7ffff7bfffb",
  "f7ffff73fff3fefcfecffffffffceffefcffcffffffffefecffffffffceefffceedeg13/dg11/dffdffcef",
  "fefefefffeeefeffefcg12/effefeffffffefeeffffffff3fffbf2ffdffffebefbfcg21/7fcdg20/7fdg17",
  "/efbfafffag11/bg13/6g13/edff7ffdffffeffcbfefffffeeaebfeg12/eeefffcedffefeebffeffffedad",
  "bfedfcfffffcg11/dffecffbfffbg10/efcffffbg13/bfffbfffecfcbfffbg16/a66efcff6ffffffefcfef",
  "6fce67ffffff3fdfffffefefffffff6fcffefffffffffb77ffdcffafefeebfcffefffffe3fff7f2ffb6f3f",
  "fbf6bffbfffffcf6ffffff3ffff43g11/bg17/7ffff77fffff7ffffcbffbffbff9f47g14/9f5ffffffbfff",
  "fffffbfcfffffd3ffbffbff9fffffff63ffff77ffff5ffffffffdff7ffcffffffa3g16/dfdffceffffcc77",
  "ffff7dffedbdffcff5ffcg12/bg10/ef37ffc8fdfffffdfffb3ffff97ffffaf7g32/ef3fag11/efcfffefc",
  "fefefff6fffffffafefffefffffefeg17/cfbfffffffbfcfbg15/dfffag27/bfbfffffffdbffffdg11/ddg",
  "11/dffffffffbfdfbfffddg22/ddbg19/3ffbbfffddff7fffffbffbbfffffff7ff9bfffffffefccffffdea",
  "fefcff6g12/efee677fec6e7fcd6efffbffffc9f6g15/d37ffffff6feef6ffffffeffebffffb7fffd9ff6f",
  "fafe7fff3f6ffcf6fffb3fafffacg12/effff4g12/efff6dg18/affff6effffeg10/77ffff7fafffbfffff",
  "ffafffbcffff7fffffffaffffeffff37effff6ffffff7fff3d7g16/5fffffffffdff7ffdfdffff77g10/bd",
  "fffff7fffffdfffffffffd7ffffdbf7fff37fffbfdffffbdfffffffffbff7ffbf7g11/dffffff7fffa66ff",
  "dfffffbe6bffffdg12/7ffdffffffff7ffffcbfffeg22/9b5fffdffafffaeffffffbfffbdfffffffffdef3",
  "ffbff7fffb7efffff7ffdff6fef3ebfffffffeb76g14/cdfe6fcdff6fcf7fffcdffafefbfefd9f66feg12/",
  "b37ffcdbfafefb6ffffffbfffbfffffffafdfff3ffbf77ffb3f6feff6fff93g289/"]

/-- Packed bitset 86 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask86 : Nat := sunMask% [
  "g182/cfffffffff7g11/afcfff7feg11/dg17/efffefffff7g17/bfffffefefff3fffffffdff5ffeg11/eg",
  "31/7fffffffffdffffffffeffffffffdf7fffff7g23/7fffdg17/effeg11/cg29/cg12/7ffffdbffbfdfff",
  "ffcg21/efffffff7bffafefffefe3g26/cfffffbffffff6eg27/efffffdg14/bffffdfffffeg21/e7g12/e",
  "bfffbg19/3ffb3ffffefe3ffbg164/eg11/efffeg17/7fffffffefffffeg27/efffffffeg27/3g493/bff9",
  "ffffffffbg20/97g11/7g13/bffbfffffbg17/dffbffb3g150/57fdg11/dg11/dffdg17/dffddffffdff7g",
  "48/7g23/7g23/eg34/cg17/dg30/effffeg42/bg13/dg15/7g11/bfff7fffffffffdg23/dg13/bfffffff3",
  "g17/bfffbfffffff3fff3fffdffdffffffffeeffefeg11/eg17/eeedg14/dg17/deg11/eefeffefeg24/ef",
  "eg15/afffffffefffbfcg45/7fdg25/bg39/edg10/effcbfeffffffeeebfeg12/efeg12/bffefffffdbdbf",
  "edfdfffffdg11/dg10/bg17/bg21/eeffbfffbg16/eeeffcg11/cfef7fcg27/7fcffefffffffffb7fffdef",
  "fffffeeffeffefffffe3fff7g13/bffffffffcfeg11/4bg11/bg22/7g18/bff9f4g15/9f5g15/bfeffffff",
  "bffbffbff9g28/dff7ffcg29/cg13/7dffffffffcff5ffcg25/37ffebg11/bfffff9g40/efffeg11/efcff",
  "fefeg15/bfffffefffffefeg17/dg11/eg17/dg33/bg13/dg11/dg21/bfffbfffddg22/dg21/3fffbffffd",
  "g12/bfffffff7ffbbg181/effffdg18/affffeg28/bfffffffaffffeg24/effffeg10/7d7g29/7ffffdg16",
  "/bdfffff7fffffdg10/7g11/b7g21/bg19/dg11/66g10/eg21/dg41/dg44/7fffffeg13/ef7ebg10/eg18/",
  "6fcg11/efffbfffbfefdffeg16/37ffdffffffff6ffffffbg11/afdfffffffff7fff7ffffffeffff7g289/"]

/-- Packed bitset 87 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask87 : Nat := sunMask% [
  "g182/cff5g14/dfffffcg17/dffdg14/cg26/7g23/7ffffffffdff7g26/efe6g14/dg17/dg96/dfdg17/df",
  "ffbfffffdfcg33/8fefffefeg27/cfffff9ffffff6efffeg23/ceffffdfffffd6eg17/cg21/eg12/acffff",
  "bdg27/efefffdg162/bg17/eg47/bfffffbfffffeg490/dffffff7g28/dfffffbg29/97ffffdg23/bfffff",
  "bg23/9g154/ddfffffff7g14/ddfdffddfdffdff7ffdffdffddffffdff7g125/efffffcg53/eg17/7g23/7",
  "g26/dffdffdff7ffdfffffdf7dffdffdg86/efeeffffffffcg17/effdffffffffcfeg36/dfffeffffefeg1",
  "0/efcg27/eg17/dffffffeg28/dg42/bfffffag11/bg28/dfffffdffffefffffefffffefag16/efffffcfd",
  "fffffffffefffffdfdffeg24/cg19/dffffbg22/eg24/7g15/cfffffdeg41/b7ffffcg10/cg13/7g22/cg1",
  "3/eg35/7g11/eg11/4g15/df7g17/efffffdg17/6g51/dfdffdffffffdfffffffdfffdfdfffffdg15/bg17",
  "/bfffffffdfffbg48/3g29/6g41/bg11/bg57/dg17/ddg11/dg16/ddg22/ddg53/9g10/ccffffdfag21/eg",
  "11/cfeefffbffffc9g17/dbg12/efffffffffebffffbg11/efefffffffffcfefffbfffffffeg101/cg17/e",
  "g11/eg10/7g28/dfffffdffffff77g11/dfffff7g21/dbffffff7fffffdffffbdfffffffffbfffffff7g11",
  "/dg10/e6g10/e6g21/dg41/db5g10/aeg52/7eg11/6g21/dg23/9f6g15/b37fffdfffffff6g29/7g15/9g2",
  "90/"]

/-- Packed bitset 88 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask88 : Nat := sunMask% [
  "g148/7g33/df7g15/dg23/dg13/7g35/7g11/7ffffff7ffffffffdfffffeffdg20/efeg33/dg17/eg50/7g",
  "29/dfffff7g11/dfffffdfffffcg21/efffffff7fffefefffefeg27/cg12/6eg27/cfffffdffffff6effff",
  "fffff9fdfffffcg21/eg13/effffbdg21/b3ffffefefffbg180/eg17/7g29/bfffffbfffffag35/3g454/d",
  "g30/7g10/bg29/9g29/b7ffffbg17/dffffff7g16/bf7g14/ddfdffddf5g21/bg30/37fffbbg10/bg11/bf",
  "7fffb7g10/b7ffffff7ffdffffffff7ffdffdffffffffdffdg11/7fffffdffdg110/dg23/efffffcg53/eg",
  "17/7g23/7g14/dg14/dffdf75g10/7dg32/dg13/bg29/bg11/7g15/efffffcffdg21/effffeeg31/dfffef",
  "fffefffffeffffffefcg15/efeffffffffeg24/bg72/bfffffag11/bg28/dg10/eg17/eg12/efffffcfdff",
  "fffffffefffffdbdffedfdg39/eg24/bfffeefdg21/bffffeg11/cfffffce7g40/bfffffeg10/eg13/7g10",
  "/bfffffbfffffcg13/eg35/7g11/efffffffffdf5g15/dg19/efffffdg17/7g51/dfdffcefffffef7fffff",
  "dfffdfdffeff5g15/bg10/eff7ffeafffffffdg15/af7g58/efffff6g41/bg69/dbg16/ddg29/dg22/dg24",
  "/bg17/bg22/ddg10/dg19/77g10/7ffffbfffff9g17/dbg12/7g10/bfffff7g10/bffffffbffffff7fffb7",
  "g41/6g24/6g40/bcg17/effff3ffffff6g10/7g18/dg15/dffffff77g10/bdfffff7g15/dffffffbfffff3",
  "7g11/dfffffffffbfffffff7g11/dg11/6fffdfffffbf6fffffdg15/dg13/cg27/9g41/bfffffff7g16/7e",
  "fffffffffbfeg21/dg18/bffff9feg15/bbg11/beg10/bg22/b7ffffffefffb7g289/"]

/-- Packed bitset 89 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask89 : Nat := sunMask% [
  "g182/eg23/efffffeg29/eg35/eg14/7ffeg11/effeg20/efeeffff7g18/eg10/7fffef7g45/effeg41/eg",
  "21/bfffffffeg29/7fffefefffefeg27/efffffbffffffeefffeg23/eeeg29/eg22/3g12/effffbg22/bbf",
  "fffefeg166/bg17/eg53/bfffffeg35/bg496/bg29/b7g28/bfffffbg23/bg187/7g23/7g125/efffffeg5",
  "3/eg40/b7g46/7g77/bg27/efffffeffeffffffffefeeffffffffeeefffeeg42/eg10/efeg26/eeg12/bff",
  "fffffffefffffeg23/eg41/efbfffffbg39/eg11/efffffefffffffefffeg12/efffffeffffefeffffefff",
  "fefffffeg23/eg25/bg17/bfffeeg24/efffeg11/efefffeeg28/eg12/b7g15/eg13/7g16/bfffffeg13/e",
  "g35/7g15/bfffffbf6g15/bf7g17/efffffffffbfffffbg13/7g106/bg16/bbg47/bg29/eg41/bg196/bg2",
  "94/bg60/7g16/7fffffbfffffb7g21/bg31/6g11/eg113/7g14/ef3eg11/eg20/eg11/efffffeffffffff6",
  "g16/37ffffbffffff6g34/3g301/"]

/-- Packed bitset 90 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask90 : Nat := sunMask% [
  "g159/ag41/bffffebffff6efeffffffff66f6fff6f7fffffffff6ffffefffff7ffffffbf7fffffffffbg10",
  "/73fffffff7fb7g34/bg17/b7bf7fff7fffffffffb7b77fbf777fffff7g39/7fffbf3ffffeff7g26/effef",
  "f6g18/bfffffffefff7g10/6fffff6ffffff7f7fffefeffeefeff7fffff7g14/7g13/7ffeefff2feffffeg",
  "16/eeefffffffafffefffffffefffffafbfeg21/63ff7ff3fffff7fffffbg22/bbffffffff7f7g162/beg2",
  "5/affeeffffeffffffffefffefefffeg13/affbffefffeg11/eg22/bg158/7ff6ff2f3ffffffeg29/effff",
  "ffffbfbfffffffffef7g11/bag10/7fff6f76ffffffffbff3ffffb7g10/77g166/bg33/bg35/3f3ffffffb",
  "g20/3fbfffffbg11/bg11/3g153/7fff7g26/7ff7g19/77g17/77f7fff7fff7f7g15/77fffff7ff7ffffff",
  "f7f7f7g13/7fff7f2fffeg31/affbffffffefag11/efffefffffff3fffff2ff37g17/ef7ff7fffff77ffff",
  "fff7fff7g13/7ffffff7g46/bfffff37fffff7g17/7f7fffff7g44/37fffffff77ff6ff6fffeg16/efefff",
  "ffffffeeeffffefeffeg11/77g13/6fff6fffff6g10/eeg23/7fffff7g159/aefffffffbg16/eeffffffff",
  "eefeffffefffaeffffafffffffeg10/eefffaeeffffffbg64/eeeg13/eefeeg19/efbfffefffffe6ffefff",
  "ffffe6e6efef6fffffeeeg14/7f7g16/bfffff7g12/eef3fff7g29/7ffffeffffbfefffffffffbf6fff7ff",
  "fffffff7f3e7fbffffffffeefff766fffffffbfbfffffbfffffffff7f377fff7g12/37fffff7fffbbg51/7",
  "g10/bfffff37737ffff37ffff77fffffff37b3g14/7f337g28/bg26/bffbffffffffag23/27fffff7fbff6",
  "ff2ff6ffeg194/afefeffffbg26/aeeaeffffeefbfbfffaebg15/afeag10/efeffffffffefbffbfbbg16/b",
  "bg10/bg151/7ff7g53/7bffff77g10/7f77fff7f7fffff7fff7f7g14/7bf7g25/7fff7fefff7g29/7feg11",
  "/eg23/6fff7f7f7f7fefffff7f7f7g43/7ff3ff37bf7fffbbg34/bfffffffff37bf7ff7g10/3fb37ffffb7",
  "f7fff7ffff7g11/7g14/7fb3ffffffff3fbfffffffff3f7f7g26/7g12/bfffbfbfff37bf7g13/37b37ffff",
  "bff7f77ffff777g33/7ffff73g146/"]

/-- Packed bitset 91 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask91 : Nat := sunMask% [
  "g206/ebg16/e7fffff7g11/7ffffefffff7ffffffbg11/bg10/73g10/7g52/b7bfffff7g11/b7fffff7g46",
  "/7fffff7g95/7fffffefffffeg39/7ffeffff6g23/eg29/bg23/67ff7ff7g11/bg22/bbffffffff7f7g198",
  "/effffffffefffffeg17/efffffeg197/7ff7ffffbg57/ef7g39/bff3fffff7g10/77g236/7f7g27/7g216",
  "/7g22/77g18/7fffffffff7f7g15/77fffff7g28/7g53/eg11/eg11/7fffff6g23/7g89/bfffff77fffff7",
  "g17/7g52/77fffffff7fff6g23/eg18/effffeg11/7g18/efffff6g10/eeg23/7fffff7g160/eg24/eg21/",
  "eeffffeg18/effffeeeg111/eg11/e7g10/eff6ffef6fffffeeg15/7f7g22/7g12/eg46/bg11/bfffff7ff",
  "fffffff7f3g17/76g10/bfffffbg12/7ffff7g12/7g63/7g31/7fffffffff7f7g86/ag23/6ffffff7fffff",
  "ffag550/7g12/7ffff7g11/7g45/7g53/eg23/6g17/7f7g197/7g28/7g16/bfffff37bg15/7fbbffffffff",
  "7f77g40/7ffff73g146/"]

/-- Packed bitset 92 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask92 : Nat := sunMask% [
  "g213/efefffffffffef6g15/eg17/bf7fffffffffbg11/bfffffff7g37/bg19/bg17/bfffbfffffffff7g5",
  "0/eff7g26/eg53/effffffff7fffeffffeeg25/7g16/eefffefeg21/eeg12/eg15/bfeg22/7g17/bg22/bb",
  "g173/beg25/affeeg19/efffeg13/affbffefffeg11/eg184/6ffeffffffffeg50/eg29/7ff6ffffffffbf",
  "f7g218/bg35/3fbg27/3fbfffffbg181/7g49/7g21/7fffffff7g17/7fffffffff7fffffff7fff7g17/7fe",
  "fffeg31/eg23/efffefffffffbfffffaff3g18/effff7ffffff7g112/7g50/3ffffffff77ffeff6g20/efe",
  "g16/efeg29/6g20/eeg189/eeg24/eeg34/eg15/eeg73/eg15/efeg33/eg12/eg11/eeg34/bg18/eeg35/7",
  "ffffeffffffefffffffffbf7g15/bf7fbffffffffeeffff66fffffffbfbfffffbg11/bf7g172/bg29/bg32",
  "/bg11/7ff6ff7ffeg194/efefeffffbg26/aeefeffffeefffffffbebg15/affbg12/effffffffeffffbfbb",
  "g16/bbg162/7g77/7g11/7fffff7g17/7g29/7fefff7g29/7g37/6fff7f7fffffeg257/bg17/3ffb7ffffb",
  "ff7ffffffff77g186/"]

/-- Packed bitset 93 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask93 : Nat := sunMask% [
  "g206/eg20/7g20/efffff7ffffffff7g20/7ffffffff7ff7g53/7g19/77ffff7ffffff7g50/eff7g26/eff",
  "eg21/bfffffffeg20/6ffffffff7fffefeffeefeff7g20/7g16/eefffeg23/eeeg11/eg15/bfeg22/7g11/",
  "7fffffbg22/bbg203/eeg17/efffffeg23/eg11/eg22/bg161/6g107/7ffffbg12/7g238/bg29/bfffffbg",
  "11/bg11/bg184/7g44/7g26/7ffffffff7g77/eg34/7g18/effff7fffff77g32/7g53/7fffff7g17/7g53/",
  "7fffffff77ff6g23/efefffffffffeeeffffefeg14/7g14/7g20/eeg190/eg24/eefffffffffefefffffff",
  "ffeg12/eg16/eg89/efeg22/bg10/6g13/7g10/eeg15/7f7g35/eeg35/7ffffeg16/bf6g15/bf7g16/66ff",
  "fffffffbfffffbg12/77g17/7g62/7g25/37ffff77ffffffff7f3g125/eg486/7ff7g53/7fffff7g13/77g",
  "11/7fffff7g14/7ff7g29/7g35/7g41/7g492/"]

/-- Packed bitset 94 in the quad geo8r11neg x certificate. -/
noncomputable def certificateQuadGeo8R11NegXMask94 : Nat := sunMask% [
  "g213/eg10/7ff7fffff7g20/7ffffffbf7g20/7bg45/bg17/b7bf7g15/bf7ffff77g49/bfffffffff7g74/",
  "7fffff7g23/7fffff7g14/7g16/effffeg23/efffffffffag11/efffffffbg27/7ff3g34/bbffffffff7g2",
  "15/eg17/efffffeg200/7g62/eg41/bff7g474/7g26/7g22/77g17/7ff7fffffff7g17/77fffff7ff7g11/",
  "7g55/eg11/eg11/eg17/eff77g28/77g32/7g46/bfffff77fffff7g17/7f7fffff7g44/77fffffff77ff6f",
  "f7g20/eg18/eg16/7g14/7g212/eg24/efffffffffeeg10/eeffffeg23/eeg112/eg26/effefffffffeeg5",
  "3/effffff7g29/7g21/bf7g15/bf7g16/67fffffffbfbfffffbg30/77fffff7g74/7f77g10/77ffffffff7",
  "f7g111/7fffff7fffffffeg486/7ff7g53/7fffff7g11/7ff7fffff7g11/7g14/7ff7g29/7fffff7g29/7g",
  "13/eg27/7g242/7g12/bfffbfffff37bf7g16/b7fffffff7g196/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R11NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R11NegXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R11NegXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R11NegXMask3
private noncomputable def m2c0 : Nat := certificateQuadGeo8R11NegXMask4
private noncomputable def m3 : Nat := certificateQuadGeo8R11NegXMask5
private noncomputable def m4 : Nat := certificateQuadGeo8R11NegXMask6
private noncomputable def m5 : Nat := certificateQuadGeo8R11NegXMask7
private noncomputable def m6 : Nat := certificateQuadGeo8R11NegXMask8
private noncomputable def m7 : Nat := certificateQuadGeo8R11NegXMask9
private noncomputable def m7c0 : Nat := certificateQuadGeo8R11NegXMask10
private noncomputable def m8 : Nat := certificateQuadGeo8R11NegXMask11
private noncomputable def m9 : Nat := certificateQuadGeo8R11NegXMask12
private noncomputable def m10 : Nat := certificateQuadGeo8R11NegXMask13
private noncomputable def m11 : Nat := certificateQuadGeo8R11NegXMask14
private noncomputable def m12 : Nat := certificateQuadGeo8R11NegXMask15
private noncomputable def m12c0 : Nat := certificateQuadGeo8R11NegXMask16
private noncomputable def m13 : Nat := certificateQuadGeo8R11NegXMask17
private noncomputable def m14 : Nat := certificateQuadGeo8R11NegXMask18
private noncomputable def m15 : Nat := certificateQuadGeo8R11NegXMask19
private noncomputable def m16 : Nat := certificateQuadGeo8R11NegXMask20
private noncomputable def m17 : Nat := certificateQuadGeo8R11NegXMask21
private noncomputable def m17c0 : Nat := certificateQuadGeo8R11NegXMask22
private noncomputable def m18 : Nat := certificateQuadGeo8R11NegXMask23
private noncomputable def m19 : Nat := certificateQuadGeo8R11NegXMask24
private noncomputable def m20 : Nat := certificateQuadGeo8R11NegXMask25
private noncomputable def m21 : Nat := certificateQuadGeo8R11NegXMask26
private noncomputable def m22 : Nat := certificateQuadGeo8R11NegXMask27
private noncomputable def m22c0 : Nat := certificateQuadGeo8R11NegXMask28
private noncomputable def m23 : Nat := certificateQuadGeo8R11NegXMask29
private noncomputable def m24 : Nat := certificateQuadGeo8R11NegXMask30
private noncomputable def m25 : Nat := certificateQuadGeo8R11NegXMask31
private noncomputable def m26 : Nat := certificateQuadGeo8R11NegXMask32
private noncomputable def m27 : Nat := certificateQuadGeo8R11NegXMask33
private noncomputable def m28 : Nat := certificateQuadGeo8R11NegXMask34
private noncomputable def m29 : Nat := certificateQuadGeo8R11NegXMask35
private noncomputable def m30 : Nat := certificateQuadGeo8R11NegXMask36
private noncomputable def m31 : Nat := certificateQuadGeo8R11NegXMask37
private noncomputable def m32 : Nat := certificateQuadGeo8R11NegXMask38
private noncomputable def m33 : Nat := certificateQuadGeo8R11NegXMask39
private noncomputable def m34 : Nat := certificateQuadGeo8R11NegXMask40
private noncomputable def m35 : Nat := certificateQuadGeo8R11NegXMask41
private noncomputable def m36 : Nat := certificateQuadGeo8R11NegXMask42
private noncomputable def m37 : Nat := certificateQuadGeo8R11NegXMask43
private noncomputable def m38 : Nat := certificateQuadGeo8R11NegXMask44
private noncomputable def m39 : Nat := certificateQuadGeo8R11NegXMask45
private noncomputable def m40 : Nat := certificateQuadGeo8R11NegXMask46
private noncomputable def m41 : Nat := certificateQuadGeo8R11NegXMask47
private noncomputable def m42 : Nat := certificateQuadGeo8R11NegXMask48
private noncomputable def m43 : Nat := certificateQuadGeo8R11NegXMask49
private noncomputable def m43c0 : Nat := certificateQuadGeo8R11NegXMask50
private noncomputable def m43c450 : Nat := certificateQuadGeo8R11NegXMask51
private noncomputable def m44 : Nat := certificateQuadGeo8R11NegXMask52
private noncomputable def m45 : Nat := certificateQuadGeo8R11NegXMask53
private noncomputable def m46 : Nat := certificateQuadGeo8R11NegXMask54
private noncomputable def m47 : Nat := certificateQuadGeo8R11NegXMask55
private noncomputable def m48 : Nat := certificateQuadGeo8R11NegXMask56
private noncomputable def m49 : Nat := certificateQuadGeo8R11NegXMask57
private noncomputable def m50 : Nat := certificateQuadGeo8R11NegXMask58
private noncomputable def m51 : Nat := certificateQuadGeo8R11NegXMask59
private noncomputable def m52 : Nat := certificateQuadGeo8R11NegXMask60
private noncomputable def m53 : Nat := certificateQuadGeo8R11NegXMask61
private noncomputable def m54 : Nat := certificateQuadGeo8R11NegXMask62
private noncomputable def m55 : Nat := certificateQuadGeo8R11NegXMask63
private noncomputable def m56 : Nat := certificateQuadGeo8R11NegXMask64
private noncomputable def m57 : Nat := certificateQuadGeo8R11NegXMask65
private noncomputable def m58 : Nat := certificateQuadGeo8R11NegXMask66
private noncomputable def m59 : Nat := certificateQuadGeo8R11NegXMask67
private noncomputable def m60 : Nat := certificateQuadGeo8R11NegXMask68
private noncomputable def m61 : Nat := certificateQuadGeo8R11NegXMask69
private noncomputable def m62 : Nat := certificateQuadGeo8R11NegXMask70
private noncomputable def m63 : Nat := certificateQuadGeo8R11NegXMask71
private noncomputable def m64 : Nat := certificateQuadGeo8R11NegXMask72
private noncomputable def m64c0 : Nat := certificateQuadGeo8R11NegXMask73
private noncomputable def m64c450 : Nat := certificateQuadGeo8R11NegXMask74
private noncomputable def m65 : Nat := certificateQuadGeo8R11NegXMask75
private noncomputable def m66 : Nat := certificateQuadGeo8R11NegXMask76
private noncomputable def m67 : Nat := certificateQuadGeo8R11NegXMask77
private noncomputable def m68 : Nat := certificateQuadGeo8R11NegXMask78
private noncomputable def m69 : Nat := certificateQuadGeo8R11NegXMask79
private noncomputable def m70 : Nat := certificateQuadGeo8R11NegXMask80
private noncomputable def m71 : Nat := certificateQuadGeo8R11NegXMask81
private noncomputable def m72 : Nat := certificateQuadGeo8R11NegXMask82
private noncomputable def m73 : Nat := certificateQuadGeo8R11NegXMask83
private noncomputable def m74 : Nat := certificateQuadGeo8R11NegXMask84
private noncomputable def m75 : Nat := certificateQuadGeo8R11NegXMask85
private noncomputable def m76 : Nat := certificateQuadGeo8R11NegXMask86
private noncomputable def m77 : Nat := certificateQuadGeo8R11NegXMask87
private noncomputable def m78 : Nat := certificateQuadGeo8R11NegXMask88
private noncomputable def m79 : Nat := certificateQuadGeo8R11NegXMask89
private noncomputable def m80 : Nat := certificateQuadGeo8R11NegXMask90
private noncomputable def m81 : Nat := certificateQuadGeo8R11NegXMask91
private noncomputable def m82 : Nat := certificateQuadGeo8R11NegXMask92
private noncomputable def m83 : Nat := certificateQuadGeo8R11NegXMask93
private noncomputable def m84 : Nat := certificateQuadGeo8R11NegXMask94

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [93931, 9993, 121, 63115, 111820, 301752, 111505, 108343, 10037, 179, 10058, 269598, 38846,
    10092, 10117, 266363, 199447, 10133, 10163, 293761, 10252, 100690, 496, 129694, 115387, 10281,
    34555, 10405, 42626, 10300, 10416, 157838, 10313, 128567, 10355, 10380, 94449, 48526, 27106,
    10464, 49300, 10346, 27143, 10485, 10460, 139298, 70168, 253593, 27426, 104299, 10678, 10992,
    104360, 10518, 10630, 330952, 243134, 10790, 109298, 10560, 168404, 53596, 27357, 10694,
    293800, 266408, 11222, 125137, 10730, 10918, 317032, 755, 10755, 100884, 199512, 10666, 45816,
    10598, 193496, 1300, 11066, 11030, 11148, 1500, 11158, 1593, 28270, 108372, 280395, 299134,
    95474, 2279, 11072, 11093, 11115, 136349, 11289, 11567, 27822, 11324, 269624, 12090, 11125,
    28523, 1176, 11434, 10953, 187047, 11452, 11962, 53822, 94904, 11692, 140334, 11196, 115794,
    112219, 189221, 10985, 27470, 11801, 330155, 199559, 11820, 37837, 11663, 1631, 195345,
    101021, 11699, 261047, 11829, 124935, 11849, 10970, 365064, 163831, 11045, 198433, 300271,
    11859, 187489, 71517, 1791, 35415, 11670, 37879, 196098, 12000, 61812, 11253, 12261, 54053,
    12282, 198631, 199784, 12133, 46120, 11984, 291508, 95378, 11494, 70999, 12170, 12233, 95419,
    13685, 200129, 299374, 12874, 101326, 255390, 168487, 12908, 12917, 68604, 338075, 82942,
    372206, 2837, 317592, 13052, 2876, 151207, 293251, 13116, 217959, 383518, 267031, 12473,
    147323, 13317, 95931, 12505, 244293, 12604, 12250, 158408, 193511, 12613, 40584, 208871,
    12378, 12773, 81838, 67356, 12810, 13679, 13717, 2636, 13743, 97490, 12895, 176024, 14819,
    2697, 13820, 13833, 81323, 71780, 13910, 312187, 4005, 104891, 64849, 189246, 13984, 65005,
    13066, 71357, 293511, 65309, 291566, 164110, 195864, 101836, 65038, 13196, 13228, 13242,
    13251, 140132, 40733, 96564, 244215, 175892, 54552, 54575, 299476, 12490, 50157, 14246, 12518,
    14262, 13333, 54958, 80872, 54582, 12575, 96653, 13388, 161966, 1861, 64805, 13433, 282375,
    14713, 2373, 13477, 13498, 13529, 28779, 200888, 12741, 13541, 62183, 80759, 242027, 142855,
    136663, 13594, 364398, 320648, 223211, 36242, 28893, 13870, 13898, 185791, 101768, 13920,
    13004, 13977, 14890, 13100, 272632, 253970, 13171, 17776, 50578, 14288, 158337, 117476, 15020,
    50654, 14399, 14407, 96754, 16550, 244036, 102132, 16678, 140749, 185981, 286688, 195886,
    16764, 16822, 53105, 15327, 36536, 15328, 371592, 69042, 113358, 15580, 15584, 220426, 15651,
    18042, 320125, 163250, 294932, 29154, 47085, 16086, 39816, 14691, 17690, 16268, 193949, 12415,
    13638, 293656, 14026, 38308, 240973, 28980, 14170, 14202, 17804, 13292, 229656, 14287, 14986,
    81588, 16476, 128889, 113131, 140680, 14442, 15094, 170296, 190356, 163192, 277985, 15136,
    343682, 127466, 16662, 17946, 143331, 72424, 223384, 15225, 5402, 56366, 50923, 259393, 5439,
    369137, 4367, 113224, 188509, 15311, 137391, 4447, 15360, 68462, 16927, 16949, 15391, 117044,
    15481, 288327, 14543, 15510, 152566, 67052, 113380, 17113, 30180, 261678, 17126, 4827, 206061,
    295063, 132189, 15644, 132253, 313021, 236925, 270594, 235553, 3501, 14591, 31629, 18074,
    15791, 15795, 236939, 15872, 362009, 17299, 54678, 17315, 17369, 15932, 273575, 132523,
    177486, 14666, 16051, 30414, 30446, 16106, 139165, 54704, 38532, 16176, 18140, 229092, 17669,
    17721, 261490, 131565, 56248, 5121, 16309, 123502]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [16351, 340535, 158989, 293502, 46804, 2198, 14108, 54175, 170209, 303236, 17846, 73303, 16517,
    322766, 143911, 17871, 97742, 5372, 16716, 15205, 40253, 3157, 4167, 16771, 16790, 278196,
    290081, 41025, 4351, 15276, 131998, 15455, 15456, 4877, 309138, 15683, 320109, 85102, 17251,
    17276, 17343, 212653, 381389, 325063, 18102, 196667, 186438, 237214, 226705, 17516, 117233,
    67570, 4943, 17536, 17567, 18117, 30520, 17737, 84232, 138865, 16355, 5203, 14800, 175874,
    17824, 254706, 16969, 16981, 85003, 143527, 15855, 17402, 327321, 98331, 16022, 17605, 141012,
    72724, 85559, 189937, 379877, 413004, 295102, 18176, 102382, 18219, 18272, 18300, 41389,
    18316, 18345, 18362, 311207, 18384, 177525, 300786, 132977, 352120, 18520, 144841, 282878,
    171579, 18572, 18591, 352167, 213092, 288498, 18611, 383582, 320770, 18752, 248590, 392731,
    379486, 18864, 18885, 313280, 320802, 267262, 331809, 56837, 295518, 133309, 5952, 18943,
    213326, 274177, 19039, 247885, 6077, 313314, 213351, 19072, 19103, 19113, 323054, 262840,
    423140, 323133, 6254, 19254, 19295, 222444, 19308, 213483, 19354, 230514, 230541, 6415, 19360,
    19381, 182349, 19407, 19443, 191191, 19503, 19507, 19532, 431026, 19612, 19632, 267344,
    191277, 114114, 65916, 352334, 19738, 19750, 19766, 19778, 344679, 398766, 133701, 383715,
    19894, 19945, 32299, 376343, 118692, 20010, 401121, 114235, 114244, 344830, 241543, 325156,
    20112, 20128, 271799, 202539, 20147, 20179, 271045, 259305, 383757, 221717, 20236, 194577,
    20281, 20294, 427539, 20330, 189394, 196866, 241160, 6709, 6726, 323339, 224233, 214001,
    416388, 379047, 214052, 20384, 20412, 296168, 172100, 20444, 106238, 20501, 74628, 20518,
    20528, 20575, 20585, 325937, 387725, 74676, 20592, 119035, 162457, 20751, 20758, 364499,
    20822, 178027, 20876, 310984, 300983, 98971, 263684, 57834, 318166, 153960, 154020, 214351,
    88129, 402227, 154124, 293700, 397964, 389059, 372003, 296483, 401247, 88242, 183056, 344954,
    224747, 433572, 176291, 349273, 21004, 338562, 315349, 418411, 323767, 21120, 21193, 7449,
    21254, 32792, 251800, 371197, 21299, 21338, 21347, 397504, 21375, 425851, 326471, 296612,
    367720, 21401, 21424, 398898, 21462, 327953, 426968, 21519, 88722, 21573, 21606, 21740, 21756,
    423631, 21782, 58579, 21801, 88882, 58694, 21840, 88920, 345250, 367779, 21942, 7927, 33079,
    414305, 21952, 172904, 177690, 275496, 398939, 22115, 22140, 231693, 296775, 154827, 203177,
    343178, 398961, 173105, 165199, 431703, 328254, 22271, 356168, 366994, 347150, 22298, 389617,
    360747, 311844, 338930, 192397, 214989, 407305, 275796, 361358, 215039, 51559, 22515, 275884,
    22531, 22566, 22588, 364781, 162653, 249895, 108171, 22688, 173410, 195640, 399025, 215121,
    215137, 416605, 22728, 22761, 399086, 387841, 368513, 235086, 22790, 22806, 399101, 22819,
    314068, 220710, 114504, 264362, 22956, 22968, 177765, 23001, 23013, 8582, 347421, 215457,
    297192, 399143, 363335, 23215, 23247, 90505, 264458, 427176, 264478, 23306, 173890, 155601,
    386529, 336468, 23349, 284053, 424915, 199099, 23392, 163306, 162688, 284066, 423316, 355076,
    399169, 33470, 121038, 197341, 339828, 69565, 416663, 23584, 174095, 9050, 60011, 23612,
    90632, 203629, 386222, 307281, 310030, 276388, 9146, 176521, 370166, 23689, 420739, 156077,
    333063, 385399, 370200, 297366, 23706, 379294, 189067, 23804, 215842, 23833, 23845, 401567,
    23909, 246277, 203966, 184654, 330593, 342388, 23983, 399201, 318765, 396267]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [24022, 91180, 24047, 24063, 24083, 24144, 24160, 24186, 312598, 156457, 324492, 91368, 60492,
    287165, 24207, 45709, 24213, 402643, 24275, 372377, 121573, 399291, 340760, 24346, 24361,
    160145, 179886, 399314, 24506, 384248, 24618, 146290, 42116, 24652, 24659, 399335, 134184,
    24700, 141451, 24735, 246545, 24773, 77710, 121904, 24867, 146378, 24928, 265306, 276995,
    399371, 24972, 265358, 385928, 174968, 51969, 386937, 134610, 314465, 25036, 78098, 370397,
    25151, 42327, 25177, 25190, 25206, 232798, 252373, 78209, 129326, 25264, 269432, 60762, 66102,
    207810, 360268, 25280, 252423, 25311, 219933, 161154, 25350, 25364, 157014, 416163, 386261,
    25450, 25462, 160353, 160372, 324727, 346488, 25500, 60979, 285943, 141630, 25596, 277252,
    25673, 277408, 363634, 25722, 319069, 25760, 260027, 34004, 407960, 359663, 157238, 317450,
    176713, 359224, 333480, 25811, 25836, 146801, 265912, 135464, 308532, 25868, 335074, 265934,
    25913, 52369, 135547, 399499, 374552, 25956, 25983, 402362, 303554, 25989, 350168, 395524,
    334827, 405039, 26063, 135701, 374625, 139819, 401889, 204884, 394163, 34205, 26080, 26105,
    26122, 26182, 26201, 236123, 124324, 399572, 48081, 26367, 280076, 377275, 429929, 220067,
    407574, 61499, 26403, 157533, 26426, 26438, 399597, 226409, 26448, 175640, 136135, 26506,
    26537, 26553, 357430, 247069]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, 1, 1) (0, 1,
  1) c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2c0 : List Nat :=
  [78779, 26649, 69636, 34326, 69617, 34387, 34378, 78792, 34502, 260648, 26686, 37548, 104,
    26698, 94142, 27036, 10177, 38787, 292, 34646, 34485, 109175, 38937, 34423, 123084, 94050,
    34677, 26896, 42546, 94295, 100782, 10076, 160735, 27277, 26895, 34533, 27125, 100807, 27299,
    79041, 160764, 34574, 44577, 38867, 49312, 42686, 38861, 39277, 38959, 44625, 27180, 147106,
    261035, 49657, 49877, 28324, 1655, 12038, 34959, 353, 115777, 80632, 39658, 28419, 39471,
    79677, 243163, 39097, 35187, 39525, 37975, 158945, 114828, 196430, 222471, 400341, 28319,
    10537, 109319, 286881, 39130, 95492, 281640, 39638, 235282, 39068, 205613, 35823, 291495,
    34844, 189109, 79790, 163044, 52634, 272045, 35866, 28533, 39851, 112536, 196125, 52879,
    61786, 72792, 79959, 36025, 28607, 268148, 54010, 53658, 169464, 70590, 80532, 34848, 35082,
    63320, 208818, 39884, 28438, 40569, 208523, 52706, 39248, 39481, 70251, 136383, 260781, 45897,
    79243, 287351, 79449, 70049, 28175, 1578, 95111, 28709, 71048, 11264, 376030, 142770, 39440,
    222564, 53674, 80332, 39578, 27694, 303896, 80481, 128625, 35979, 70833, 49635, 39545, 39859,
    28723, 53688, 39418, 369524, 136262, 37734, 303812, 30691, 35855, 1365, 205687, 272161,
    260909, 80193, 49475, 221068, 139986, 123140, 28150, 37815, 39501, 39119, 129453, 35894,
    80420, 293964, 125662, 150523, 180236, 158053, 11910, 35462, 140200, 206276, 69418, 178775,
    169601, 178930, 161868, 49685, 28935, 185760, 82926, 71303, 12965, 67395, 40069, 272861,
    36367, 31299, 130916, 35750, 152801, 28486, 158040, 150852, 28106, 52888, 35130, 124918,
    266644, 150454, 364356, 39429, 79767, 68573, 36111, 206253, 40655, 29514, 35321, 126991,
    13660, 82872, 209486, 240748, 169690, 343378, 400365, 243752, 268315, 50694, 159262, 65388,
    279380, 5504, 85716, 4790, 5586, 137593, 248055, 82808, 221448, 2329, 36092, 267854, 13509,
    127030, 40614, 35482, 170659, 355281, 30788, 209012, 239768, 272715, 12722, 3815, 169882,
    196506, 36156, 261528, 52950, 294187, 314980, 2657, 72900, 294299, 36268, 325742, 55641,
    169702, 378803, 104905, 255638, 127796, 107946, 211725, 82323, 101863, 371277, 36335, 167365,
    239647, 223313, 74342, 131573, 40159, 291656, 35725, 50733, 40234, 17997, 74500, 73655,
    109867, 187180, 65201, 117755, 125972, 31465, 73863, 198241, 53145, 82683, 181491, 149275,
    162309, 170086, 152745, 40393, 113438, 56081, 40407, 41231, 118132, 223444, 293549, 288241,
    267158, 206132, 105804, 278228, 252956, 4952, 39834, 47151, 40483, 29194, 29202, 45586, 51194,
    252986, 50389, 212717, 35910, 12068, 39596, 235438, 166987, 185888, 303928, 2608, 373835,
    103601, 389752, 81967, 321406, 322237, 46828, 129178, 71842, 189161, 359711, 29721, 163946,
    71890, 40127, 40757, 153099, 39785, 284743, 50621, 284823, 140639, 340964, 40826, 181359,
    143223, 29945, 16566, 304734, 113146, 164549, 107436, 170008, 42823, 83380, 40261, 55003,
    248237, 222968, 40278, 40301, 41013, 83582, 130866, 250473, 3217, 31356, 41084, 36588, 73874,
    55216, 152578, 309166, 55998, 36643, 56076, 31600, 53179, 105766, 36757, 30310, 41205, 341031,
    279407, 51105, 177468, 35769, 125007, 190539, 200610, 51146, 31747, 47119, 176972, 209709,
    82756, 325258, 64403, 236986, 123443, 36820, 73965, 30533, 164421, 5100, 388276, 346801,
    47165, 159554, 295079, 279425, 36861, 5228, 355355, 313144, 267211, 30681, 199988, 250783,
    394280, 321463, 351988, 41367, 391291]
private theorem eq2c0 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 3, 3) (0, 1, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [389573, 426584, 137842, 316236, 41430, 244539, 171613, 41449, 18730, 18745, 118529, 431910,
    400795, 365614, 244643, 355501, 331836, 256298, 209880, 357966, 171807, 344604, 19625, 305569,
    357249, 333836, 369752, 256519, 401166, 20204, 210821, 194707, 38638, 32570, 167689, 245158,
    41622, 396142, 161060, 341765, 172428, 124129, 327928, 417165, 245301, 245324, 433834, 37037,
    372293, 7559, 251963, 172736, 32972, 21709, 183496, 322320, 421141, 75682, 187909, 324026,
    89469, 51520, 385382, 393518, 22632, 155174, 428531, 363239, 41871, 360846, 44999, 120730,
    387888, 260376, 393207, 328680, 174010, 37231, 76882, 45038, 232057, 420585, 60075, 177799,
    204100, 66050, 102879, 349752, 156364, 333205, 197431, 317010, 42102, 24683, 45064, 411693,
    174795, 91969, 421360, 375138, 42259, 42281, 42303, 42340, 246697, 242682, 188037, 375921,
    388856, 277203, 252454, 42412, 61033, 42419, 139229, 239081, 217010, 102936, 394127, 34070,
    277453, 239195, 34134, 308654, 135820, 239333, 135884, 122859, 411822, 284510, 37468, 210708]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 3, 3) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 3, 3) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [13, 9970, 26656, 93943, 43541, 9952, 160674, 220081, 42611, 43609, 43851, 199377, 43631, 43573,
    93975, 146, 43584, 44616, 43706, 10435, 243501, 70221, 44547, 43791, 94161, 43856, 109262,
    43760, 79838, 43814, 288024, 78823, 44725, 38902, 64516, 38883, 43718, 266449, 27204, 80089,
    147435, 49403, 42601, 103115, 26997, 49356, 279266, 160799, 42729, 42650, 158136, 208241,
    268139, 369107, 199357, 42787, 163069, 101248, 147442, 180202, 79320, 676, 44006, 97322,
    43686, 1767, 1431, 140100, 44069, 44085, 303704, 294286, 211644, 185819, 253907, 402247,
    14859, 44165, 40009, 200209, 2249, 176073, 43141, 44279, 188363, 105017, 43242, 72627, 143489,
    63464, 320715, 56101, 304958, 30345, 85536, 262407, 5259, 6222, 86828, 223953, 6755, 259594,
    153759, 428710, 32805, 90385, 53236, 184507, 41992]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 7, 7) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [9970, 26656, 127373, 27055, 34527, 66909, 220081, 42611, 78952, 42538, 38902, 64516, 10435,
    70221, 27791, 124461, 139837, 26787, 27318, 53444, 43714, 27200, 27386, 217524, 34960, 94798,
    169406, 42588, 34768, 70014, 34809, 10715, 45217, 27967, 160775, 235401, 97322, 303704,
    125207, 369107, 42973, 199357, 34981, 49403, 69383, 42601, 11381, 107867, 78823, 44725, 27398,
    302488, 42729, 268139, 27980, 1010, 80318, 27836, 27676, 199630, 81858, 30896, 43082, 299223,
    105352, 161557, 131624, 65162, 303309, 51171, 103115, 26997, 254647, 42949, 35881, 80507,
    287240, 1431, 196094, 142177, 150972, 28675, 44085, 70987, 12058, 1753, 42665, 269963, 68402,
    30800, 180813, 185819, 14859, 40009, 2249, 107933, 233869, 176073, 340906, 362072, 188363,
    162271, 105017, 383534, 40332, 29029, 248961, 63383, 72627, 31493, 236903, 143489, 46997,
    322366, 197719, 320715, 162339, 85132, 290242, 206749, 56161, 55435, 31804, 211042, 51215,
    74021, 30547, 31964, 45623, 295417, 223953, 6755, 256863, 21475, 357004, 315361, 341867,
    174035, 369041, 337566, 203649, 174713, 354354, 134382, 330240, 279516]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 5, 5) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 26656, 43541, 127373, 45155, 27055, 9952, 220081, 42611, 43573, 43609, 52586, 43631, 43698,
    144, 78952, 44616, 243501, 45349, 78823, 199399, 42588, 27200, 70221, 79298, 27791, 43856,
    160811, 303704, 79838, 46035, 94367, 43718, 45366, 49963, 147435, 44725, 38902, 64516, 38883,
    80089, 112502, 34960, 369107, 42973, 36053, 34809, 28053, 160799, 43686, 28675, 45382, 12058,
    115719, 268139, 42601, 187428, 200209, 51171, 171116, 26997, 180202, 49356, 45225, 80507,
    97322, 35219, 1431, 150972, 44085, 36045, 44784, 45276, 117965, 111368, 310209, 81858, 123568,
    14859, 30896, 176073, 50810, 105017, 63383, 171187, 45551, 236903, 143489, 320715, 56101,
    304958, 30345, 201412, 31964, 102352, 190590, 45623, 418714, 351167, 223953, 153759, 341730,
    172470, 373774, 32805, 367800, 33048, 290520, 186514, 53236, 156371, 166714]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 7, 5) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [13, 9970, 93943, 27055, 63057, 127373, 160674, 220081, 42611, 93975, 43851, 199377, 208660,
    44608, 43586, 42538, 43706, 44547, 79111, 27157, 44725, 169406, 43714, 10435, 42700, 124461,
    109262, 97322, 38105, 43760, 125521, 139841, 27204, 270744, 80089, 44661, 78823, 38902, 64516,
    266449, 115908, 147435, 125207, 94798, 199357, 170151, 10715, 42729, 43913, 287240, 140020,
    142177, 140100, 101623, 208241, 49403, 253907, 104870, 303309, 16066, 103115, 79320, 279266,
    53936, 44687, 1433, 196094, 107969, 44085, 303704, 1753, 27967, 49422, 46143, 81858, 40009,
    151330, 30896, 167306, 44211, 127080, 188363, 105017, 72627, 31493, 4733, 144093, 46997,
    320715, 113454, 290242, 30458, 85536, 262407, 5259, 392692, 295417, 408688, 325885, 6755,
    259594, 290520, 89329, 420092, 385732, 363276, 90385, 210262, 211322, 184507, 111040, 166714]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 5, 7) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [9970, 26656, 26682, 37544, 104, 26698, 94142, 27036, 127373, 27055, 160731, 27273, 26896,
    42546, 26956, 94222, 26822, 103060, 234, 10264, 26895, 34529, 61591, 26809, 27014, 279556,
    106996, 518, 27221, 34743, 100782, 10076, 157869, 106975, 169425, 26755, 27299, 79041, 139837,
    26787, 38861, 39279, 27281, 107089, 43714, 27200, 27125, 100807, 27180, 147106, 103115, 26997,
    199399, 27157, 53577, 63611, 27318, 53444, 27791, 124461, 261035, 49657, 27398, 302488,
    114828, 196430, 80318, 27836, 169406, 42588, 375988, 27894, 28319, 286881, 27615, 561, 266637,
    53807, 27980, 1010, 27722, 312808, 80532, 28438, 27386, 217524, 27807, 46093, 80507, 95111,
    28216, 1816, 28709, 1753, 27676, 199630, 39481, 70251, 53658, 169464, 70049, 28175, 1257,
    70603, 125203, 42973, 27770, 28200, 128625, 45217, 293915, 39393, 54067, 1801, 28723, 27967,
    27840, 80332, 27692, 228034, 123140, 28150, 68482, 1578, 28326, 28088, 28671, 28113, 28696,
    28560, 12036, 71048, 80264, 107910, 28005, 147191, 249563, 28457, 28053, 29258, 115777, 53786,
    68536, 101623, 38984, 28419, 69001, 303787, 272045, 1353, 28486, 1269, 1384, 158263, 28550,
    266644, 163787, 28607, 150523, 158053, 140200, 69418, 70829, 1151, 150532, 45990, 96151,
    30764, 29370, 29386, 142836, 112952, 189582, 29493, 71166, 29756, 229346, 209168, 31274,
    319400, 30691, 287240, 28533, 129927, 29274, 70552, 79959, 48949, 272161, 12058, 29401,
    170659, 80647, 294059, 355281, 28757, 96285, 81858, 54291, 29600, 67136, 2719, 96401, 151138,
    226798, 17761, 30896, 28975, 83047, 31013, 143223, 83145, 311607, 402667, 43173, 40261, 74530,
    281041, 40346, 273443, 84866, 5533, 209295, 55904, 273505, 143560, 31632, 30291, 15859,
    109889, 278034, 56128, 211147, 206749, 223444, 392918, 201412, 206132, 148708, 39834, 30462,
    29194, 30470, 98360, 30547, 273278, 30565, 51260, 74109, 5183, 27942, 38116, 68402, 28742,
    29418, 140117, 96232, 80663, 29450, 170680, 30800, 286916, 71521, 185819, 197618, 2746, 28912,
    36274, 63368, 159104, 2249, 30915, 30972, 71992, 29820, 29836, 242297, 208283, 272866, 96606,
    31066, 130258, 131624, 164499, 137067, 40790, 31180, 235019, 31196, 262337, 31209, 322612,
    50694, 137153, 151680, 348678, 84610, 279380, 46195, 84627, 83435, 346057, 112494, 97966,
    50857, 152433, 17956, 65162, 29029, 209629, 31317, 30016, 3215, 197489, 31439, 158782, 15534,
    5538, 3290, 369565, 55212, 198744, 30175, 54656, 188541, 309036, 30227, 140930, 403207,
    158829, 197719, 31583, 346067, 212770, 56466, 226955, 288137, 125003, 136882, 267166, 31804,
    211040, 4952, 31884, 30533, 5628, 30581, 282471, 5244, 38573, 95006, 29308, 2329, 272715,
    30835, 166987, 29536, 14768, 2608, 13776, 30873, 61890, 46843, 71842, 399617, 29721, 222062,
    168498, 211725, 201159, 109563, 149153, 149011, 56297, 125829, 239647, 140639, 31109, 31152,
    167150, 43141, 16566, 83380, 44279, 46940, 50905, 165998, 40301, 83582, 130866, 29996, 67024,
    66808, 43198, 357815, 30060, 250674, 30111, 151767, 31356, 41084, 31413, 244082, 63383, 68733,
    31493, 73874, 236903, 55216, 29087, 140919, 30208, 46997, 309166, 55998, 56016, 41197, 235685,
    30245, 218110, 170524, 162030, 56076, 31600, 181122, 206730, 399634, 31693, 290242, 30345,
    84034, 239914, 380302, 16039, 82756, 30428, 164771, 31829, 236986, 123906, 16116, 31840,
    162379, 85869, 30508, 31897, 262407, 153041, 30652, 31964]
private theorem eq7c0 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 1, 1) (0, 1, 1) c7c0
  = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat :=
  [250769, 410000, 181801, 113641, 351988, 313176, 388961, 430153, 133032, 141162, 133190, 383599,
    402711, 408670, 145047, 18730, 118529, 227031, 400795, 399662, 221615, 365614, 409661, 423979,
    244643, 382947, 69478, 295563, 148080, 331836, 262817, 133462, 19203, 182260, 365729, 32195,
    357966, 32217, 145586, 381359, 344604, 274420, 19625, 19660, 432633, 305569, 428145, 356925,
    357249, 369752, 141264, 399719, 344800, 365778, 213957, 194707, 399746, 32570, 187222, 387736,
    32700, 224572, 74973, 88315, 335274, 32713, 389979, 407740, 21475, 41769, 32972, 58546, 88855,
    286366, 367800, 33048, 418237, 68952, 379960, 267492, 33061, 341867, 356104, 228664, 208352,
    22198, 192265, 33145, 110839, 421141, 186155, 214853, 44490, 356185, 51520, 397097, 33324,
    400510, 59279, 33385, 348237, 259328, 414930, 114515, 238130, 330232, 90310, 210262, 211320,
    399883, 392607, 33434, 33450, 59702, 291932, 23477, 289392, 8965, 45038, 369041, 60018,
    215781, 360136, 33573, 203847, 156255, 156274, 111083, 63900, 33645, 376866, 66050, 207735,
    60456, 24075, 321575, 60505, 259511, 156507, 60533, 197431, 423938, 91444, 24442, 336810,
    174713, 300206, 350690, 51856, 354354, 134382, 421360, 375138, 330240, 279516, 325488, 403122,
    126796, 235932, 314568, 188037, 48783, 388856, 219963, 400050, 33875, 47997, 175123, 33920,
    378628, 400110, 45134, 421872, 366768, 277390, 33978, 386013, 420849, 48035, 61137, 34070,
    61164, 162965, 301570, 34102, 239195, 122503, 34134, 34156, 359735, 204924, 135820, 52469,
    26163, 93655, 68177, 285422, 284510, 205253, 139285, 210708, 413870]
private theorem eq7c450 : m7c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 1, 1) (0, 1, 1)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 1, 1) (0, 1, 1) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat :=
  [69617, 34387, 69636, 34326, 166782, 34348, 34502, 260648, 34378, 78792, 34527, 66909, 34485,
    109175, 34677, 94295, 34915, 103037, 292, 34646, 34768, 70014, 160764, 34574, 272237, 34591,
    34816, 249490, 220104, 34442, 34959, 353, 49877, 1655, 125521, 46035, 291495, 34809, 10715,
    189109, 205613, 35823, 34844, 79790, 10537, 109319, 35187, 158945, 80193, 49475, 136383,
    260781, 37815, 37734, 303812, 39501, 34960, 94798, 293964, 125662, 103208, 150650, 52706,
    39248, 49685, 71303, 35855, 35881, 95492, 34848, 1433, 44091, 70987, 208818, 39638, 260909,
    369107, 199357, 268148, 54010, 82323, 223313, 31299, 152801, 278228, 51194, 35866, 35894,
    39851, 35082, 28106, 52888, 80420, 72792, 63320, 36025, 180232, 34981, 53674, 11910, 69383,
    303896, 39596, 235438, 36092, 149047, 127030, 35482, 30788, 239768, 12722, 36133, 180813,
    261528, 303928, 107935, 107946, 163946, 272861, 36367, 411230, 162252, 198241, 181491, 40407,
    51105, 118132, 62474, 322813, 209396, 250563, 252986, 50389, 36861, 158040, 150852, 35130,
    124918, 11381, 107867, 267854, 147335, 36117, 36156, 128765, 373835, 13744, 123568, 13764,
    35520, 169601, 14859, 38248, 36268, 104698, 325742, 40009, 67395, 14898, 151330, 115030,
    279298, 189161, 43071, 49789, 242342, 223300, 167391, 325779, 159262, 35725, 65388, 50733,
    338129, 117755, 36556, 130916, 152745, 35750, 85806, 85293, 293549, 56161, 325258, 36820,
    40483, 51215, 47171, 256298, 209880, 47322, 114178, 414118, 402551, 191301, 202644, 383824,
    283256, 161060, 408559, 88575, 256863, 183578, 419240, 173020, 360728, 120730, 432842, 400264,
    178881, 203649, 260417, 193226, 204302, 42102, 51849, 42340, 219863, 326415, 375921, 351537,
    394127, 204817, 175454, 308654, 37443, 353740, 37468]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 3, 3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [66877, 66319, 266311, 37513, 70, 38756, 166782, 34348, 10031, 284605, 78836, 34630, 124420,
    10102, 37602, 66928, 37667, 94189, 79011, 68317, 312, 37594, 69902, 27184, 303109, 302475,
    272237, 34591, 104333, 463, 34809, 10715, 45829, 236295, 144, 43586, 37621, 300215, 37806,
    732, 79298, 42700, 333719, 34997, 1609, 266471, 34960, 94798, 322462, 268148, 11872, 54010,
    10328, 374, 95469, 12205, 11535, 53919, 107842, 464, 272003, 26749, 1481, 1685, 44703, 881,
    34983, 272353, 931, 69381, 61581, 495, 139857, 37763, 35881, 1433, 44091, 70987, 61628,
    177310, 293645, 34623, 80481, 35894, 28498, 3696, 158218, 38964, 158041, 150852, 35131,
    124918, 80420, 79648, 1206, 39859, 260882, 68392, 140051, 286065, 95039, 139965, 319301, 875,
    125223, 37989, 260168, 321268, 272699, 208995, 81729, 2486, 38201, 3882, 104872, 151111,
    206469, 187428, 55680, 38332, 72162, 200366, 137115, 29966, 65436, 137257, 72587, 368315,
    368561, 143475, 4841, 3401, 325245, 3549, 139031, 158234, 1766, 44068, 162040, 54021, 169550,
    39152, 36076, 63338, 169848, 193534, 255887, 43032, 95741, 159055, 35541, 252850, 38248,
    104692, 29647, 67152, 82043, 239581, 3002, 50093, 49789, 331060, 39773, 136562, 284735, 49808,
    244006, 167391, 162095, 82506, 140668, 278090, 241236, 117617, 159263, 65389, 125843, 211974,
    97864, 153256, 280830, 4333, 54613, 262123, 69239, 400135, 143509, 167589, 50263, 38457,
    294642, 45579, 38495, 56161, 65720, 140528, 363953, 193646, 51215, 149374, 338213, 5164,
    423533, 236079, 47326, 57503, 414118, 202644, 66653, 283260, 422197, 75350, 7495, 368482,
    88575, 58684, 330971, 401415, 326094, 379623, 59641, 375726, 178881, 9196, 9261, 307416,
    351328, 401653, 389318, 403047, 330689, 342691, 420197, 146484, 279054, 400241, 34170, 333549,
    308699, 308729, 61517, 68195, 124408, 129116]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 1, 1) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [69617, 69636, 38756, 37513, 266311, 166782, 34502, 78792, 34378, 284605, 66909, 157849, 43631,
    63982, 94189, 37667, 109175, 160764, 144, 34485, 44725, 66928, 114833, 103037, 79011, 292,
    272003, 10102, 34574, 70014, 139070, 272237, 70221, 34677, 42838, 374, 49447, 236295, 300215,
    157887, 10715, 44013, 34623, 79298, 205613, 322462, 10328, 35823, 34809, 687, 221359, 312,
    69837, 136383, 37734, 1655, 44703, 931, 37621, 37811, 45366, 39501, 1609, 79648, 160811,
    34960, 79912, 80193, 69383, 50522, 61581, 464, 609, 37763, 12205, 35187, 49877, 158218, 28106,
    28185, 44085, 28403, 70987, 1206, 258413, 53674, 205544, 150650, 235438, 46065, 169835,
    190006, 36133, 169702, 51194, 149098, 495, 139857, 95469, 35894, 38964, 150852, 63320, 36025,
    260882, 369107, 293964, 49475, 321268, 267854, 248870, 2486, 151397, 116178, 2640, 104872,
    187428, 14898, 268315, 261371, 158662, 223313, 241236, 117617, 130753, 137257, 116946, 4705,
    143475, 152745, 228407, 325235, 140528, 31820, 36820, 209396, 220873, 152067, 49571, 103511,
    39531, 158041, 124918, 95399, 39859, 12068, 11910, 199658, 260168, 272699, 236421, 30788,
    193534, 193652, 373835, 250269, 95741, 159055, 151111, 104692, 29647, 82043, 71826, 279298,
    163169, 49789, 49808, 200366, 162095, 82506, 45518, 278090, 389399, 112760, 35727, 65388,
    347844, 194177, 351907, 4176, 153256, 280830, 159322, 31299, 137426, 31465, 64238, 3466,
    301993, 152801, 113438, 293549, 147541, 3549, 101512, 50367, 153068, 63519, 36863, 372610,
    427394, 400324, 321182, 202644, 230823, 372786, 88575, 58684, 379979, 207420, 183578, 173020,
    154900, 423562, 379217, 375726, 9257, 193226, 351328, 246404, 389318, 42102, 111095, 403047,
    276922, 42340, 52403, 135721, 308699, 429208, 78568]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [34387, 34326, 70, 266311, 37513, 34348, 260648, 34378, 78792, 10031, 34527, 49227, 199377,
    37564, 37667, 94189, 34485, 34574, 43586, 78823, 109175, 37600, 53427, 34915, 68317, 34646,
    26749, 124420, 160764, 34768, 34476, 34591, 10435, 94295, 93988, 10328, 27509, 45829, 37621,
    61613, 34809, 687, 293645, 42700, 35823, 11872, 374, 205613, 10715, 44013, 94989, 37594,
    37647, 260781, 303812, 49877, 881, 272353, 300215, 37811, 270744, 39501, 28498, 38105, 266471,
    94798, 37930, 34981, 49475, 123592, 107842, 495, 37843, 139857, 35881, 158385, 38964, 1433,
    52888, 123243, 1655, 68392, 53919, 158945, 103208, 101226, 185743, 303896, 39596, 46019,
    272676, 149047, 44825, 72900, 312228, 278228, 61581, 37763, 3696, 39851, 35082, 124918, 80420,
    1206, 11535, 199357, 125662, 80193, 321268, 357480, 2486, 36156, 38217, 35321, 13744, 104870,
    187434, 71826, 169927, 67008, 82323, 130468, 36416, 137115, 65395, 125843, 211974, 117755,
    368561, 46547, 252925, 241015, 62474, 325258, 3549, 193646, 270962, 62009, 80481, 35910,
    53845, 150852, 35131, 299009, 208181, 37977, 180232, 104564, 36076, 127030, 268119, 38201,
    3882, 35520, 2640, 95741, 35541, 38248, 206469, 29647, 2815, 239581, 189161, 38294, 38332,
    136562, 38399, 167391, 397528, 82506, 140668, 14370, 96737, 236790, 228355, 159262, 50733,
    143317, 131850, 97864, 65452, 153256, 4333, 187180, 16891, 273432, 31299, 180748, 82683,
    300656, 152801, 325745, 17281, 303282, 51105, 14630, 325245, 335675, 40483, 5984, 6480,
    288773, 414118, 245068, 87670, 418175, 7495, 58684, 58806, 326094, 360728, 394828, 358702,
    400264, 59689, 375726, 178881, 399912, 60582, 204302, 42102, 420197, 225928, 405365, 42340,
    146484, 61258, 138618, 308729, 400779, 337137]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12c0 : List Nat :=
  [9952, 69636, 34326, 69617, 9970, 26656, 78792, 34502, 34378, 166782, 26686, 37544, 104, 27036,
    284605, 127373, 136222, 42611, 27055, 144, 109175, 26896, 34485, 160735, 34677, 43631, 292,
    34646, 44725, 106996, 78952, 27014, 10076, 34442, 106975, 34533, 107091, 79041, 160764, 34574,
    49316, 27125, 272237, 103037, 70014, 34623, 70221, 27318, 43718, 27281, 27200, 39279, 27791,
    27180, 49260, 10835, 107023, 26997, 38861, 236295, 49877, 49657, 199399, 42588, 34959, 34816,
    34848, 353, 27615, 235401, 63611, 35866, 158152, 39481, 79298, 254647, 205613, 39097, 109319,
    45217, 115777, 39393, 196125, 28709, 28438, 46035, 27386, 136262, 49356, 302488, 94776,
    109234, 261035, 217581, 69001, 169464, 34809, 95492, 236165, 52706, 35823, 79421, 34731,
    10584, 266637, 46065, 11381, 260781, 37734, 45366, 49571, 49722, 28560, 80304, 293964, 39578,
    69383, 45276, 70251, 28200, 107828, 303812, 39119, 28106, 45382, 63320, 28419, 42973, 114828,
    243529, 322462, 125694, 53674, 80193, 49475, 123140, 28457, 79243, 35187, 44085, 70552, 28403,
    12036, 39884, 271377, 28607, 28723, 42736, 312832, 53688, 80332, 49462, 39418, 37815, 39531,
    27950, 49635, 72792, 38984, 268139, 142770, 268148, 42601, 235438, 140200, 350436, 39501,
    80507, 1578, 1384, 28533, 112536, 35130, 80420, 160811, 39859, 12068, 34960, 158053, 30788,
    206253, 193989, 117965, 209486, 187428, 268315, 36367, 223313, 30175, 35894, 158040, 49612,
    158263, 293880, 70987, 1664, 36025, 266644, 260909, 11910, 150650, 200830, 68573, 236421,
    170659, 239768, 190006, 30800, 36133, 375442, 303928, 348652, 17761, 50533, 36335, 50621,
    130258, 72267, 65388, 50735, 188340, 65201, 167512, 4705, 198241, 31534, 170547, 50294, 1365,
    35219, 136411, 369107, 150532, 36076, 13509, 35482, 355281, 272715, 29477, 142893, 151397,
    193648, 261528, 373835, 81858, 103601, 211794, 71271, 112679, 193681, 50026, 177274, 30875,
    14859, 43046, 82043, 272471, 67395, 169262, 378803, 115030, 50501, 279298, 71842, 2249, 30896,
    30915, 43082, 176063, 250401, 36463, 36464, 45514, 304734, 35725, 84610, 83380, 44279, 116946,
    162252, 162271, 301921, 31274, 66829, 36556, 63383, 197489, 31465, 41114, 64238, 5538, 85716,
    51040, 5596, 143489, 36643, 41197, 273505, 143560, 152745, 197719, 35750, 31583, 152801,
    51107, 118132, 293549, 288241, 113474, 201412, 148708, 85399, 29202, 51194, 51215, 51230,
    50367, 51260, 50389, 313144, 35910, 150852, 28675, 158136, 322472, 3789, 282401, 193534,
    169882, 299199, 185888, 169900, 13776, 81967, 163113, 38248, 36268, 325742, 242158, 30972,
    163169, 49789, 223300, 49808, 151376, 244226, 29945, 322612, 389399, 292520, 50694, 137153,
    107397, 104990, 248237, 223003, 50895, 50905, 40301, 186002, 117755, 4429, 125927, 31413,
    67276, 84866, 5504, 105676, 36560, 51036, 35743, 73874, 162309, 152644, 140919, 30227, 56016,
    162339, 56076, 344085, 53179, 113438, 279407, 346067, 212770, 218455, 30345, 206068, 51146,
    136882, 322813, 147541, 82756, 278228, 36820, 162379, 209396, 39834, 30533, 153011, 30565,
    30652, 330397, 36863, 31964, 337917, 85937, 171609, 274075, 41449, 295417, 221615, 368626,
    69478, 372610, 331836, 230462, 428558, 258620, 426049, 344604, 357249, 47322, 114178, 223953,
    358073, 344800, 260118, 182687, 161060, 164856, 172316, 372786, 417527, 256863, 88599, 263857,
    51381, 172736, 275420, 33048, 267492, 183578, 172933, 173020, 322320, 51472, 208352, 429595,
    421141]
private theorem eq12c0 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 3, 1) (0, 1, 1)
  c12c0 = m12c0 := by decide +kernel
private noncomputable def c12c450 : List Nat :=
  [154900, 22347, 183804, 51520, 397097, 51580, 414930, 8466, 53236, 45692, 432842, 173957,
    162674, 422676, 289400, 174035, 369041, 387522, 394897, 307268, 350607, 204100, 193088,
    156364, 387558, 333207, 51849, 42137, 45064, 134382, 415553, 400029, 92056, 42234, 42255,
    42259, 330240, 279516, 216731, 219859, 279740, 403908, 52105, 235932, 188037, 326415, 375921,
    388856, 52179, 277203, 62847, 47997, 426712, 52195, 42412, 175142, 396576, 52285, 175222,
    102936, 106843, 386020, 428247, 377147, 52330, 52403, 34134, 175454, 308654, 326327, 239333,
    429208, 411822, 284510, 37443, 37468, 432678, 205337]
private theorem eq12c450 : m12c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 3, 1) (0, 1,
  1) c12c450 = m12 := by decide +kernel
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 3, 1) (0, 1, 1)
  (c12c0 ++ c12c450) = m12 := (fastChain eq12c0 eq12c450)
private noncomputable def c13 : List Nat :=
  [111277, 78779, 34387, 45155, 260648, 52537, 27273, 43609, 52586, 243501, 48459, 26698, 63982,
    38945, 78823, 64516, 44616, 42838, 100782, 66917, 94295, 150273, 53576, 80089, 39248, 69339,
    42546, 94050, 45349, 38883, 369524, 291495, 52778, 28319, 12205, 129700, 44577, 28175, 38877,
    10537, 52634, 70945, 39145, 53895, 45301, 1054, 35161, 42812, 44625, 136383, 52793, 28047,
    163044, 80532, 112502, 39130, 39638, 49963, 44786, 376030, 114908, 312901, 100807, 94982,
    35082, 54077, 80372, 79959, 79975, 36045, 39440, 211626, 161557, 52765, 153116, 236666,
    170355, 85806, 56081, 149327, 83981, 27299, 35855, 80632, 129970, 52880, 124916, 40554,
    196430, 180236, 27569, 52915, 248870, 206276, 201593, 111368, 310209, 288104, 380993, 40757,
    39785, 124731, 113146, 159262, 212311, 42823, 170403, 40332, 255331, 130916, 201271, 31356,
    73863, 320715, 177468, 190539, 252956, 40483, 45594, 212717, 30681, 199988, 102352, 418714,
    251042, 369752, 210821, 180068, 187911, 173380, 186514, 53293, 91969, 219787, 61033, 135820]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 7, 3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [111277, 38756, 45155, 52537, 27273, 94222, 157768, 26956, 63982, 26698, 66930, 48459, 114833,
    234, 100782, 26822, 157849, 69837, 42838, 66917, 10328, 53895, 150273, 221359, 28175, 12205,
    112502, 208181, 27770, 163050, 28324, 11602, 34743, 147106, 53658, 226491, 112261, 35161,
    125223, 96151, 321268, 45349, 52793, 12058, 114908, 79912, 147191, 228407, 103115, 158218,
    287240, 95111, 293915, 158902, 70603, 95399, 260882, 125662, 27676, 248870, 29418, 111368,
    29536, 2640, 200366, 52765, 149327, 40460, 30470, 159545, 128625, 28185, 293032, 124918,
    49963, 196431, 150523, 2329, 193914, 206276, 201593, 116178, 96285, 288104, 54115, 151111,
    380993, 109563, 131624, 162095, 153116, 153151, 365446, 124731, 41084, 143448, 181491, 209295,
    320715, 115164, 102291, 227979, 30428, 273618, 171116, 152067, 351988, 118529, 230288, 372627,
    428145, 224572, 74973, 386762, 253697, 341867, 22198, 173380, 186514, 42102, 42154, 42220,
    33920, 385979, 135783, 100415]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 5, 1) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [111277, 78779, 26649, 38756, 45155, 52537, 34411, 66930, 157768, 243501, 43609, 94222, 48459,
    38821, 44616, 38945, 301591, 66917, 234, 63982, 26822, 103060, 157849, 94161, 42838, 193334,
    39184, 12205, 10191, 64516, 34423, 45349, 150273, 221359, 53576, 48503, 114833, 70945, 94050,
    38877, 10328, 52634, 53895, 35161, 125223, 163050, 48606, 124918, 44786, 44097, 114908,
    112261, 312901, 129700, 103107, 52793, 112502, 28088, 270039, 158902, 95399, 260882, 42812,
    211626, 161557, 52765, 35689, 255761, 281003, 56081, 83870, 228407, 147106, 100970, 287240,
    80632, 129970, 129927, 293032, 80372, 198151, 49963, 111870, 248870, 130355, 206276, 201593,
    111368, 52963, 288104, 109563, 72049, 162095, 153151, 365446, 124731, 113146, 212311, 118050,
    152462, 383534, 40332, 201271, 41080, 171187, 209295, 212767, 41179, 320715, 115164, 271633,
    163267, 117918, 102352, 418714, 365729, 32147, 197884, 274531, 178497, 154538, 22198, 173380,
    186514, 246608, 430959, 33920, 385979, 100415, 258330]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 7, 1) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [78779, 34387, 260648, 34527, 27277, 38959, 34423, 26698, 94222, 94295, 26822, 129700, 26895,
    94050, 124461, 42546, 64516, 38877, 100782, 53577, 147106, 369524, 291495, 52778, 160775,
    12205, 112502, 39248, 100807, 28319, 10537, 27694, 28175, 35855, 199630, 26787, 79790, 142177,
    1655, 281640, 158945, 96151, 29756, 10715, 80532, 28324, 129927, 35082, 54077, 272161, 39638,
    27980, 1010, 54010, 208523, 147191, 71303, 12965, 279380, 236666, 181491, 103115, 27299,
    136383, 293915, 52879, 52880, 125662, 221068, 36156, 185819, 2746, 63368, 169690, 104905,
    255638, 343378, 161557, 131624, 159262, 53145, 369565, 320715, 85806, 56081, 125007, 267158,
    45586, 30470, 35797, 252986, 400341, 128625, 287240, 95111, 150972, 124918, 79959, 48949,
    208818, 12058, 260882, 71048, 196430, 27836, 2329, 68402, 147335, 80663, 206276, 29493,
    294187, 13764, 180026, 107933, 101863, 109563, 40757, 167365, 162095, 151680, 124731, 42823,
    40261, 73666, 65162, 170403, 31299, 130916, 31356, 31493, 73863, 209295, 46997, 319400, 40407,
    109889, 290242, 177468, 206749, 62474, 40483, 74021, 128961, 355355, 354970, 30681, 85976,
    351988, 118529, 431910, 365614, 209880, 369752, 256519, 210821, 224572, 88575, 315361, 32972,
    253697, 341867, 187911, 400264, 203649, 33573, 66050, 207735, 156507, 197431, 42102, 354354,
    350359, 394127, 34070, 239195, 204817, 135820, 122859]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 5, 3) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [160674, 69636, 34326, 34387, 26656, 9970, 34378, 260648, 78792, 34348, 37548, 26682, 26698,
    94142, 10031, 27055, 44572, 220081, 127373, 34485, 43586, 42546, 109175, 27277, 94295, 199377,
    34646, 292, 78823, 518, 42538, 279556, 100782, 220104, 157869, 26895, 27281, 27299, 160764,
    34574, 42686, 100807, 34591, 34915, 34768, 293645, 10435, 53444, 27204, 107089, 43714, 38861,
    124461, 147106, 45790, 247729, 161389, 103115, 39279, 45829, 261035, 1655, 27157, 169406, 353,
    249490, 208818, 34959, 561, 160775, 53577, 44602, 72792, 70251, 42700, 42949, 243163, 35823,
    10537, 80532, 95111, 54077, 52879, 27967, 28419, 125521, 217524, 369524, 27398, 282330,
    279266, 37692, 49657, 46063, 53658, 303787, 10715, 39638, 129831, 39248, 205613, 64591, 45861,
    10826, 53807, 46019, 107867, 136383, 270744, 303812, 68482, 150952, 299009, 27826, 125662,
    222564, 34981, 49422, 39481, 27770, 94342, 37734, 129453, 115777, 35082, 140020, 52888,
    125207, 196430, 147147, 80193, 11872, 268064, 49475, 303896, 28150, 249563, 45897, 70590,
    53971, 272045, 128625, 158385, 28324, 1433, 29274, 158945, 834, 80164, 53688, 235470, 27694,
    39418, 39501, 29258, 42729, 35866, 70833, 38124, 37977, 39440, 49403, 54010, 39596, 69418,
    243734, 37811, 80481, 35894, 35910, 38105, 158040, 61786, 28550, 79959, 71048, 1753, 94798,
    150523, 46143, 112391, 36111, 127030, 35321, 104870, 240748, 82323, 272861, 369565, 28486,
    35855, 35881, 70914, 1269, 40538, 39851, 310446, 35130, 80420, 180232, 103208, 369328, 272676,
    68402, 149047, 35482, 355281, 40655, 268119, 46284, 72811, 54291, 196462, 163946, 30972,
    40127, 371277, 244314, 159262, 35725, 164265, 151884, 181491, 46547, 161994, 56083, 188568,
    200685, 107969, 46693, 205687, 199357, 45990, 80907, 46719, 2329, 170659, 239768, 193534,
    3815, 71521, 2608, 185819, 81858, 13764, 299383, 35520, 169601, 2657, 250252, 46341, 35541,
    243989, 35571, 40009, 177044, 71320, 46841, 12424, 2181, 46176, 189161, 30896, 359711, 38290,
    107946, 169927, 66499, 151581, 105352, 36416, 411230, 233869, 43141, 151680, 16566, 107436,
    50733, 65448, 131917, 304466, 117755, 29029, 40346, 273443, 31299, 130916, 209629, 3217,
    30111, 72627, 5518, 44908, 180748, 82683, 218360, 54656, 4790, 46997, 30227, 319400, 85806,
    244287, 62371, 30310, 40407, 17281, 278034, 31728, 56161, 105804, 278228, 208233, 47151,
    40483, 30458, 30470, 63676, 252986, 36861, 42650, 142177, 124918, 12068, 221448, 36076, 3789,
    299199, 198659, 325770, 36220, 36268, 104698, 325742, 322237, 61890, 101803, 62224, 71890,
    97602, 136562, 242342, 38399, 167391, 130258, 140639, 168589, 31109, 181359, 243833, 348678,
    143317, 46460, 279380, 226650, 46195, 125895, 55003, 4304, 83580, 365415, 250473, 187180,
    248961, 250674, 267878, 31413, 197489, 73863, 212578, 344158, 201341, 48942, 55216, 168654,
    55904, 5586, 140919, 47013, 62352, 152745, 47027, 399634, 212627, 51105, 290242, 247139,
    117181, 211147, 125007, 62474, 223444, 325258, 31829, 335675, 236986, 51194, 31884, 250563,
    5082, 388276, 201497, 262407, 279425, 5244, 38573, 41367, 244437, 391291, 45623, 47247,
    365614, 395134, 145347, 19228, 357966, 230556, 6480, 380000, 274420, 356925, 395165, 365778,
    220916, 146183, 6755, 383824, 194707, 283256, 259594, 153698, 338380, 224572, 47439, 47450,
    325393, 37084, 21475, 315361, 58554, 47462, 347031, 47472, 419240, 75682, 187909, 75764,
    225042, 385382, 66690]
private theorem eq17c0 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 1, 3) (0, 1, 1)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [394828, 120730, 47558, 211322, 276174, 400264, 59702, 76882, 264623, 33513, 47689, 432457,
    203649, 400750, 66050, 207735, 385817, 216078, 9589, 197431, 60582, 423938, 317010, 196386,
    204302, 417335, 394059, 279678, 249318, 51853, 47849, 354354, 134382, 410584, 238605, 91969,
    412426, 279516, 134675, 373695, 219863, 242682, 400587, 47973, 45113, 238884, 252454, 33893,
    135002, 221012, 126859, 377102, 403942, 161757, 165672, 217010, 426561, 48035, 351537, 394127,
    34070, 277453, 301565, 301570, 239195, 175355, 391252, 204817, 308654, 135820, 135884, 138618,
    122859, 351525, 353740, 37468, 337137, 210708]
private theorem eq17c450 : m17c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 1, 3) (0, 1,
  1) c17c450 = m17 := by decide +kernel
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 1, 3) (0, 1, 1)
  (c17c0 ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [48111, 26649, 69617, 63057, 34502, 48137, 160731, 43851, 208660, 44547, 48217, 104, 37564,
    44625, 44725, 38902, 43706, 93988, 10076, 150263, 34677, 48227, 63610, 147435, 52706, 48473,
    26896, 123084, 79111, 266449, 136262, 189109, 94568, 286881, 53919, 42934, 38867, 70049,
    44577, 163044, 109319, 48597, 125707, 35107, 28299, 44640, 39339, 242142, 38959, 260781,
    321387, 52634, 147201, 53936, 95492, 44661, 115908, 281640, 28438, 11264, 63630, 66459, 27125,
    221348, 44741, 44687, 28533, 35238, 39407, 63320, 142770, 220792, 14159, 299223, 73233,
    270024, 102162, 65201, 36556, 48591, 200689, 79041, 1288, 150852, 28098, 48608, 39658, 260909,
    114828, 11906, 375421, 235151, 35462, 69403, 357480, 48298, 167306, 44211, 153099, 284743,
    36387, 164549, 107449, 170008, 65388, 48549, 105017, 162309, 309166, 83721, 17217, 322366,
    35750, 309169, 105766, 113454, 341031, 41231, 293549, 252956, 45586, 164421, 5218, 48716,
    392692, 256519, 32570, 345446, 111040, 66006, 333205, 411177, 42259, 48753, 239081, 284510]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 3, 7) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [48111, 70, 63057, 48137, 160731, 26956, 48170, 94222, 37564, 104, 37600, 48217, 53427, 10264,
    10076, 103060, 49227, 37647, 93988, 150263, 374, 48597, 48227, 94989, 70049, 103511, 115908,
    53919, 28200, 52628, 12038, 101244, 27221, 27180, 169464, 188231, 48249, 39339, 37989, 2486,
    29493, 79111, 321387, 287240, 63630, 37930, 28005, 62009, 27005, 3696, 1257, 53845, 150900,
    12058, 1801, 28709, 68392, 293964, 199630, 357480, 170680, 71826, 222062, 167306, 14159,
    38332, 320679, 148708, 131330, 200689, 44661, 150852, 62106, 123243, 28723, 114829, 158053,
    35462, 69403, 272715, 101288, 206469, 299409, 48298, 67008, 28975, 56297, 36387, 107449,
    152404, 123757, 102162, 65162, 4333, 105017, 351950, 5533, 5562, 198241, 55998, 252925, 16066,
    62492, 123906, 363981, 137669, 250783, 381586, 18730, 382947, 368417, 414930, 114515, 393224,
    37187, 111040, 66006, 91444, 174713, 299838, 174904, 42340, 277390, 49077, 327069, 48437]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 1, 5) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [26649, 69617, 34502, 66909, 160735, 44625, 38937, 104, 26956, 34677, 103060, 42934, 123084,
    34533, 27791, 38902, 26896, 44577, 10076, 63611, 27180, 136262, 189109, 94568, 235401, 115908,
    53919, 52706, 27125, 109319, 286881, 80332, 70049, 260909, 27676, 139837, 34844, 35187, 49877,
    39130, 28675, 29493, 71166, 34809, 30691, 95492, 39407, 48949, 63320, 12036, 28438, 27980,
    1010, 268148, 40569, 28005, 49685, 28935, 50694, 270024, 198241, 26997, 79041, 260781, 196125,
    28098, 1801, 293964, 139986, 267854, 13660, 294187, 314980, 82872, 2746, 63368, 2249, 299223,
    65388, 65162, 105017, 65203, 36556, 149275, 30175, 118132, 40443, 252956, 148708, 4952, 30533,
    222471, 3696, 1578, 287240, 28533, 129927, 34848, 150852, 196094, 12058, 28709, 28723, 114828,
    80318, 35462, 96151, 140117, 36117, 272715, 30800, 180815, 177320, 115030, 104905, 101863,
    284743, 167365, 56297, 131624, 280464, 143223, 164549, 107449, 84610, 4333, 31274, 63383,
    5533, 236903, 162309, 309166, 17217, 35750, 152801, 36757, 341031, 190468, 31663, 293549,
    55435, 209396, 30547, 50389, 5183, 31964, 5218, 250783, 394284, 18730, 400982, 256298, 344604,
    256519, 210821, 32570, 88315, 256863, 183578, 192265, 421141, 51520, 397097, 414930, 37187,
    174035, 45038, 178881, 333205, 174713, 330240, 42340, 188037, 375921, 388856, 185353, 239333,
    284510, 37443]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 3, 5) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [48111, 26649, 78779, 70, 63057, 48137, 48809, 37600, 48170, 44547, 43851, 26956, 48217, 285623,
    43706, 44639, 48821, 150263, 10264, 37564, 26822, 103060, 49227, 43791, 93988, 124484, 205474,
    53919, 38797, 38902, 38937, 79111, 48227, 94989, 63610, 64485, 53427, 35107, 123084, 44591,
    374, 163044, 48597, 39339, 37989, 52628, 53936, 64755, 150852, 53900, 63630, 188231, 66459,
    42934, 27005, 321387, 3696, 53845, 111845, 150900, 115908, 28698, 242142, 220792, 14159,
    71419, 299223, 65203, 66617, 36723, 62009, 62064, 27180, 331048, 377868, 44661, 35238, 63285,
    62106, 48608, 48949, 12058, 39658, 35462, 69403, 205921, 357480, 81361, 48298, 167306, 29875,
    56297, 43132, 143200, 107449, 170008, 48549, 152404, 123757, 4333, 55103, 105017, 351950,
    49001, 243949, 5533, 4733, 55994, 83721, 322366, 85132, 113454, 55440, 327357, 392692, 113985,
    315262, 19203, 146257, 49039, 240152, 111040, 66006, 91444, 265266, 277390, 49077, 433457,
    319256, 327069]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 1, 7) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [32, 267838, 266311, 37513, 57, 70, 38756, 38779, 96, 26690, 68212, 121, 63115, 134, 144, 172,
    111505, 179, 43586, 208158, 27014, 279556, 161309, 234, 10264, 271, 94322, 27791, 396, 124461,
    293, 34647, 314, 37592, 124420, 10102, 106996, 100690, 496, 518, 403, 315979, 104333, 107842,
    61581, 312785, 441, 463, 464, 495, 37602, 66928, 303109, 293170, 228016, 302475, 630, 650,
    37851, 617, 205492, 27912, 95181, 27601, 575, 579, 69359, 104205, 64531, 298925, 107072,
    46019, 70274, 46065, 319309, 44703, 198433, 196023, 881, 11859, 875, 272353, 917, 931, 38964,
    1206, 857, 243579, 1257, 1385, 1593, 96116, 1433, 63279, 1449, 1158, 44091, 43949, 35259,
    70603, 28551, 280395, 1269, 158263, 1353, 28216, 1766, 44068, 1818, 163787, 161501, 71517,
    1609, 1631, 266471, 101021, 1791, 5311, 1500, 233646, 279588, 1395, 1419, 1306, 11032, 1830,
    70561, 2297, 299134, 1324, 260952, 1481, 293915, 1466, 1685, 1801, 331687, 1875, 205917,
    148767, 101265, 1925, 180456, 4074, 130567, 170743, 222207, 309000, 137115, 137257, 65466,
    4293, 163581, 3189, 3759, 189623, 63338, 169848, 2469, 327245, 1973, 126990, 200974, 2608,
    185819, 71227, 2636, 255627, 101326, 228350, 2656, 168487, 2675, 206424, 250269, 72882,
    270004, 97537, 2746, 96324, 2780, 247985, 2090, 2815, 2819, 63368, 2102, 2118, 2837, 13052,
    2857, 2172, 378802, 71842, 2249, 2265, 291566, 112359, 400364, 2988, 40159, 167412, 50640,
    162113, 322593, 340984, 152287, 131721, 170258, 29966, 127089, 281676, 97742, 53086, 5372,
    65436, 311587, 123419, 4144, 340669, 4195, 5421, 4218, 4246, 16754, 17997, 74513, 273432,
    117005, 72587, 368315, 4527, 273175, 304349, 218069, 4841, 3401, 3439, 3466, 167251, 1555,
    2275, 80507, 1578, 35265, 11089, 71048, 1753, 1861, 3781, 117374, 2508, 299191, 62183, 1941,
    325652, 161840, 43032, 2009, 255390, 3930, 2719, 116279, 2789, 96401, 113064, 82075, 2876,
    337842, 5334, 3002, 158567, 82337, 312887, 67189, 28993, 29795, 12477, 46420, 242934, 95935,
    322583, 136579, 96609, 159157, 73155, 226618, 163433, 31126, 15045, 14370, 109828, 73303,
    170286, 378848, 131781, 268652, 117638, 299269, 16647, 131863, 268686, 15188, 45522, 4140,
    3142, 3157, 279655, 4176, 123768, 44299, 193764, 205982, 5439, 48650, 4406, 4428, 130931,
    3215, 273160, 4496, 170900, 15481, 4591, 4613, 4627, 4650, 132103, 304833, 301960, 4825,
    280157, 66594, 3414, 331725, 158829, 69066, 362180, 137512, 47026, 321452, 31629, 52801, 3696,
    1715, 260882, 13505, 3811, 2640, 46173, 3999, 71826, 66494, 217958, 14202, 38342, 181275,
    136562, 49808, 229656, 31044, 136601, 130524, 244292, 16513, 116871, 3061, 4163, 180658,
    153297, 14454, 285746, 4447, 5477, 5504, 4675, 334849, 5596, 55927, 236925, 3520, 4896, 4915,
    144260, 396425, 250758, 147919, 410000, 98450, 433566, 402680, 149461, 222431, 415323, 262532,
    355409, 239951, 5690, 237377, 5765, 408670, 362576, 197862, 410064, 221595, 427064, 335825,
    5831, 230349, 365614, 5926, 201790, 380356, 6060, 133376, 209839, 145347, 374286, 427981,
    426049, 57118, 414760, 344604, 6604, 6630, 424275, 263542, 20514, 367569, 119046, 402078,
    392140, 292988, 32700, 306099, 274936, 398845, 20851, 371419, 227231, 214277, 300966, 356984,
    6924, 311323, 352616, 6995, 416462, 369821, 339742]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [88129, 416475, 331154, 318209, 7132, 7178, 7194, 432584, 376487, 385501, 7226, 374001, 417874,
    7242, 381998, 231170, 186100, 7449, 7459, 367671, 415832, 7484, 7495, 51364, 417527, 317172,
    88542, 313751, 231326, 321508, 7558, 402290, 416514, 7651, 7686, 32957, 41767, 283528, 207357,
    255224, 378308, 7789, 7801, 51426, 172808, 33050, 7866, 419256, 237875, 402590, 297016,
    432515, 423296, 361976, 339096, 249114, 406165, 313999, 155279, 361276, 22819, 231929, 354544,
    168012, 238034, 248105, 328550, 90033, 375601, 297099, 301144, 8454, 8502, 8515, 22941,
    120690, 238130, 22989, 8565, 429826, 8624, 421384, 427180, 8719, 264504, 8810, 211320, 429128,
    192715, 345424, 8922, 8934, 382287, 8965, 47658, 8991, 417584, 9009, 393236, 342287, 59904,
    302064, 9062, 9072, 9097, 9114, 420584, 9130, 47689, 385399, 297357, 9225, 9238, 33554, 9261,
    420762, 9328, 9372, 398559, 401674, 356458, 318865, 232625, 297897, 398427, 353440, 351363,
    299838, 390133, 259124, 134468, 91969, 51951, 330689, 241978, 308000, 77944, 342701, 129618,
    42220, 232727, 358918, 235873, 228854, 42259, 432573, 329234, 424505, 78171, 403107, 336936,
    425768, 314547, 238845]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [9970, 26656, 26686, 37548, 34502, 260648, 301752, 10058, 26822, 103060, 150287, 48237, 10355,
    94449, 108351, 10045, 38861, 39279, 157868, 27180, 106974, 147106, 157944, 226458, 27318,
    53444, 26956, 94222, 69919, 286013, 277838, 186576, 293467, 287205, 107240, 240714, 53535,
    115485, 115364, 248198, 125203, 195262, 42973, 976, 136349, 11567, 258388, 241190, 115406,
    52620, 45829, 236295, 28521, 10955, 70590, 158041, 35131, 39884, 53658, 169464, 69453, 53845,
    28671, 28113, 67007, 95399, 68550, 64836, 104422, 11670, 11158, 28088, 129927, 46246, 29274,
    129892, 70552, 61812, 108372, 28696, 48949, 267668, 302517, 95741, 29647, 303159, 130553,
    31209, 83435, 193627, 83582, 56076, 142829, 54053, 287240, 35095, 29285, 198631, 12058, 44815,
    321268, 272446, 54812, 2486, 211752, 3919, 13743, 54855, 30873, 247093, 46841, 65309, 5354,
    211869, 140639, 241236, 117617, 311607, 190356, 111913, 278109, 362059, 153231, 125843,
    211974, 43173, 16662, 40301, 54613, 262123, 31284, 125925, 30079, 136849, 200434, 143429,
    131079, 105728, 47015, 179581, 56003, 348694, 50263, 38457, 261035, 103511, 208181, 49657,
    369124, 46730, 170136, 195288, 38217, 151279, 67356, 364398, 13679, 29600, 13833, 300599,
    312187, 54869, 226798, 13100, 71357, 164110, 261371, 222397, 71992, 158592, 13242, 267031,
    29820, 13317, 96606, 31066, 80872, 123650, 82506, 15020, 137059, 140668, 16566, 244036, 83380,
    16678, 50849, 153256, 195886, 280830, 153319, 310495, 64192, 31413, 67052, 5533, 168627,
    209295, 261678, 67505, 140919, 267890, 167245, 194293, 351973, 250769, 195466, 287481, 362262,
    41395, 98637, 292587, 133252, 341400, 118543, 18811, 5914, 69478, 86638, 56915, 315263, 56947,
    244817, 197885, 171745, 171772, 202184, 274420, 318056, 187707, 167662, 332274, 341587,
    302373, 433844, 387736, 422197, 20876, 419667, 32739, 400461, 399805, 401275, 245435, 397504,
    391784, 7733, 154522, 58661, 58684, 345250, 367800, 267492, 172840, 247709, 22946, 176474,
    90310, 379623, 302235, 188944, 358636, 363357, 45014, 23277, 210262, 59702, 432730, 162688,
    423783, 375726, 360936, 373095, 411946, 386222, 367173, 419043, 393263, 203765, 195133,
    228800, 300206, 43481, 174802, 106713, 325435, 219804, 407931, 126796, 246706]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, -1, -1) (0, 1, 1)
  c23 = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [93931, 9993, 169425, 26755, 127373, 27055, 166782, 34348, 27125, 100807, 160731, 27273, 169406,
    42588, 43714, 27200, 139850, 94356, 27299, 79041, 157849, 49227, 322462, 11872, 27479, 193433,
    10694, 27807, 375988, 27894, 46093, 317032, 272237, 34591, 125630, 129744, 258413, 185743,
    195345, 11699, 150532, 45990, 302305, 123123, 117571, 136817, 49571, 28326, 1176, 28533,
    291508, 11494, 299009, 11434, 79959, 12036, 104564, 199658, 85588, 67078, 14819, 64849, 31401,
    15456, 368561, 143475, 270587, 309138, 70183, 94489, 35894, 28498, 37887, 266637, 53807,
    80420, 79648, 11261, 169550, 39152, 149122, 261076, 2458, 206288, 261508, 14768, 200129,
    97490, 308952, 13776, 13820, 36242, 127438, 82883, 28893, 402247, 185791, 13920, 54380, 44165,
    61890, 189246, 2129, 308982, 13984, 293251, 168498, 30950, 39773, 284735, 31152, 178966,
    229674, 247197, 140680, 44882, 43141, 143223, 236790, 152416, 40261, 44279, 347844, 5402,
    229940, 241268, 218031, 165998, 209629, 4542, 69042, 15584, 4812, 31583, 244390, 18272,
    419226, 407844, 383582, 148008, 148080, 145586, 21108, 88575, 423631, 58569, 197341, 370043,
    178881, 23770]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -1, -1) (0, 1, 1)
  c24 = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [10006, 43556, 166782, 34348, 127373, 27055, 199430, 64452, 45772, 136238, 129717, 260727,
    139850, 94356, 157805, 63183, 79171, 94273, 94142, 27036, 157849, 49227, 27299, 79041, 69752,
    199194, 125630, 129744, 104527, 310148, 103217, 112138, 161792, 26914, 114868, 11302, 302305,
    123123, 258413, 53724, 185743, 319326, 49571, 299009, 160731, 27273, 127380, 39014, 95124,
    10939, 68518, 61737, 13820, 193695, 39956, 35581, 48966, 189246, 117575, 131766, 316164,
    136821, 61945, 137371, 102233, 288235, 35894, 35920, 282187, 37887, 115859, 128734, 28233,
    35219, 163795, 199756, 36011, 107969, 95249, 158281, 80420, 11261, 284657, 280354, 104564,
    199658, 2409, 149122, 261076, 2458, 229399, 206288, 303929, 14768, 52963, 167275, 81885,
    111422, 117416, 222620, 54317, 308956, 13776, 127438, 82883, 107325, 402247, 54380, 68671,
    44165, 61890, 2129, 237086, 206511, 308982, 220172, 13082, 81361, 65017, 200255, 163947,
    168498, 96509, 109536, 200351, 72156, 304688, 130589, 236759, 330184, 178966, 83145, 212260,
    115058, 15115, 226918, 226624, 402667, 211993, 229940, 169269, 73610, 243874, 376095, 322020,
    4542, 72627, 69042, 15584, 4812, 143489, 36622, 188584, 390368, 393444, 393706, 171646,
    213238, 420276, 432384, 313716, 346100, 88575, 202874, 210178, 172792, 8494, 388602, 23420,
    359848, 401546, 178881, 203690, 234458, 353467, 329225]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -3, -3) (0, 1, 1)
  c25 = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [52537, 43556, 26755, 93931, 166782, 45772, 136238, 139850, 157805, 127373, 79171, 42838, 27200,
    27036, 199194, 79041, 103217, 260727, 27479, 27807, 11434, 270572, 11302, 322462, 125630,
    10598, 375988, 112138, 114868, 64715, 302305, 160731, 157849, 43714, 284614, 53786, 160811,
    150532, 258413, 54010, 94489, 39014, 11699, 117575, 105495, 199230, 53938, 49571, 95124,
    10939, 150839, 266637, 11261, 284657, 12036, 199203, 85588, 161880, 130589, 212260, 131766,
    316164, 109851, 136817, 159322, 143475, 270587, 309138, 31583, 272237, 35894, 35920, 37879,
    291508, 199756, 109997, 61737, 158281, 79648, 199658, 2458, 190006, 193534, 12722, 322491,
    206288, 229636, 54317, 308952, 194062, 127438, 193695, 82883, 107325, 96367, 402247, 13920,
    44165, 64849, 169702, 266980, 13082, 293251, 291550, 163947, 168498, 169214, 178966, 229672,
    44892, 43141, 143223, 115058, 170032, 402667, 249771, 137242, 44279, 347844, 218031, 169269,
    50915, 165998, 3179, 16790, 73610, 15584, 4812, 143489, 36618, 102233, 82729, 197719, 413004,
    244390, 390368, 268898, 422852, 191120, 432384, 423631, 58569, 202874, 210178, 159899, 8494,
    388602, 359848, 401546, 423361, 155811, 23566, 9027, 203690, 23749, 301239, 419265, 160188,
    290621, 353467]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -1, -3) (0, 1, 1)
  c26 = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [48135, 10006, 169425, 9993, 34348, 136238, 45772, 94356, 63183, 27055, 94273, 93988, 43714,
    94142, 69752, 27299, 104527, 129717, 193433, 46093, 1176, 61646, 114868, 11872, 45816, 129744,
    310148, 27894, 11302, 284645, 123123, 27273, 49227, 27200, 103364, 38105, 68536, 268148,
    45990, 185743, 70183, 127380, 195345, 72229, 136821, 236396, 28326, 37887, 115859, 28245,
    53807, 68518, 61737, 299009, 44784, 189485, 67078, 67386, 397528, 117571, 137129, 131766,
    226918, 316164, 376095, 209629, 31401, 15456, 368561, 34591, 28498, 282187, 10939, 128734,
    129987, 11494, 80420, 11253, 280354, 104564, 36076, 272676, 36092, 130329, 149122, 261076,
    303929, 14768, 200129, 13708, 81270, 117416, 14819, 36242, 72900, 402247, 48284, 54380, 35581,
    68671, 193597, 44165, 2129, 206511, 308982, 54454, 130188, 46441, 303236, 236759, 330184,
    128881, 31152, 247197, 136808, 43141, 236790, 83145, 73314, 82549, 226624, 152430, 40261,
    44279, 229940, 241268, 29029, 137371, 166359, 322020, 4542, 72627, 69042, 47184, 171646,
    148008, 379486, 309410, 230566, 420276, 432384, 398875, 313716, 58433, 390003, 401361, 339932,
    202874, 172792, 8494, 429769, 23420, 359848, 197341, 370043, 329225, 257886, 285295, 433267,
    122101]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -3, -1) (0, 1, 1)
  c27 = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [10006, 43556, 78968, 69786, 127373, 27055, 34527, 66909, 157948, 226462, 128480, 100786, 10117,
    199449, 45772, 136238, 63094, 78804, 69752, 199194, 10375, 48517, 129717, 260727, 139850,
    94356, 94142, 27036, 161792, 26914, 79171, 94273, 157868, 106974, 69919, 286013, 310148,
    112136, 272242, 129152, 373536, 79506, 255, 272141, 104527, 103217, 106978, 10192, 236398,
    199228, 260270, 53404, 45829, 236295, 11205, 266567, 312832, 303847, 235470, 108313, 94383,
    38813, 166966, 258413, 185743, 195816, 317093, 139912, 46059, 129851, 221048, 217577, 11687,
    140325, 195262, 976, 114868, 11302, 217563, 217641, 115859, 35095, 29285, 284657, 142770,
    39440, 104564, 199658, 289947, 284633, 158385, 142164, 193882, 28401, 198193, 50051, 72777,
    53834, 53845, 95124, 10939, 35219, 163795, 46246, 107969, 95249, 129892, 68518, 61737, 299080,
    95399, 293899, 112206, 11724, 68550, 369124, 64836, 195286, 376039, 71697, 201651, 71861,
    140652, 44892, 15089, 143877, 31209, 150090, 15134, 301900, 338120, 83399, 83435, 152430,
    223391, 176174, 139024, 68482, 11670, 139354, 28343, 80362, 28392, 168469, 61812, 208760,
    28560, 54018, 13489, 357762, 200883, 211056, 364398, 158476, 408407, 117416, 54317, 200992,
    127438, 13833, 68639, 68655, 54380, 163586, 312187, 38029, 400893, 206497, 209157, 13082,
    13100, 62254, 236759, 254950, 117571, 212260, 249585, 152318, 228264, 143306, 226918, 364419,
    226668, 136817, 169269, 241284, 36517, 310481, 158756, 64192, 200444, 140902, 267890, 105728,
    167235, 159511, 103492, 12186, 158015, 95474, 35920, 189297, 158218, 61702, 282187, 80610,
    28088, 128734, 28233, 199756, 36009, 151012, 158281, 28698, 71032, 205840, 150918, 176013,
    11072, 280354, 64947, 68392, 80047, 361421, 112588, 149122, 116686, 206288, 170711, 339886,
    303929, 293656, 13820, 14844, 12935, 201622, 357784, 43999, 3972, 166253, 189246, 351854,
    200186, 176037, 14026, 163947, 201141, 200300, 54484, 96509, 109536, 74324, 266737, 143056,
    201228, 38367, 266766, 116413, 143123, 326514, 200351, 140278, 72156, 117462, 304688, 162108,
    164500, 261599, 14429, 153182, 143894, 111913, 115058, 131750, 15115, 362059, 226624, 82596,
    211993, 65068, 40884, 153247, 152438, 112814, 255933, 243874, 46220, 4367, 115099, 61945,
    229524, 137369, 15371, 66844, 322020, 143404, 4542, 31493, 69042, 236903, 15584, 4812, 36622,
    136878, 36670, 102233, 270601, 288235, 152726, 233678, 3501, 312217, 126420, 188584, 262455,
    132839, 390368, 18300, 212929, 352048, 371982, 144735, 419873, 133088, 378895, 327502, 171646,
    320770, 256169, 320266, 213238, 262729, 253023, 359375, 251117, 282970, 317946, 113985, 56947,
    32147, 313368, 171745, 288712, 209901, 237695, 333805, 162427, 413743, 422197, 432384, 248398,
    253139, 355241, 224679, 392229, 389059, 194769, 301046, 401275, 195943, 313716, 191979, 88575,
    323866, 318313, 367697, 318333, 385574, 58506, 283564, 210128, 202863, 363047, 202874, 210186,
    58661, 345247, 404467, 22708, 399847, 387841, 243003, 238005, 414369, 173696, 8494, 23161,
    379623, 411573, 23420, 359848, 423783, 366221, 318562, 414461, 342245, 386488, 241790, 121076,
    219484, 314183, 427199, 114595, 90741, 178881, 203690, 203765, 9321, 141427, 350685, 314418,
    290621, 353465, 51920, 139734, 238620, 329225, 146420, 284290, 301742, 285295, 325487, 134720,
    265473]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, -3, -3) (0, 1, 1)
  c28 = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [52537, 48135, 26682, 37544, 34502, 260648, 301752, 10058, 26822, 103060, 199430, 64452, 45713,
    100707, 10355, 94449, 298947, 298977, 150287, 48237, 53493, 115559, 125606, 186884, 48492,
    115694, 28671, 28113, 284645, 64715, 157805, 63183, 39195, 205481, 127380, 39014, 28521,
    10955, 150435, 94673, 193695, 35581, 40733, 12575, 45328, 320174, 49571, 158041, 35131,
    299009, 111422, 206398, 39956, 243720, 400378, 48966, 220172, 291340, 294077, 13242, 80872,
    239839, 130553, 237089, 193627, 170371, 195466, 133252, 420276, 393041, 377395, 388602,
    297949, 297956, 134534, 216671]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -5, -5) (0, 1, 1)
  c29 = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [52537, 48135, 52552, 195210, 48503, 268028, 103086, 64485, 45713, 100707, 10302, 157836, 63121,
    157747, 199430, 64452, 150287, 48237, 128465, 69715, 127380, 39014, 125606, 186884, 39195,
    205481, 260925, 147225, 108875, 71087, 70312, 284645, 369462, 64715, 139070, 34476, 108357,
    12238, 35958, 1124, 112308, 205830, 95420, 11511, 150435, 94673, 188322, 82960, 143910, 15204,
    157805, 63183, 1374, 49571, 266637, 53807, 205692, 299009, 211532, 310690, 111422, 206384,
    243720, 400378, 220172, 291340, 294077, 239839, 237089, 292487, 236813, 198607, 74421, 170371,
    136854, 295031, 132149, 56004, 394337, 239983, 425820, 381944, 420276, 393041, 312468, 377395,
    215302, 388602, 238370, 76710, 297956, 134534]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -7, -7) (0, 1, 1)
  c30 = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [52537, 26682, 34502, 34359, 166782, 10058, 48503, 268028, 100707, 157747, 103060, 48237,
    199430, 103086, 260750, 150287, 53493, 39119, 161258, 302305, 27106, 186884, 69715, 79041,
    39014, 28671, 160811, 150505, 40631, 209141, 139070, 39195, 205481, 28521, 35958, 35108,
    11511, 150435, 115694, 223121, 269998, 39956, 82960, 72222, 126097, 45328, 157805, 100898,
    49571, 45242, 95348, 266637, 108875, 95420, 150611, 64715, 85604, 200896, 229636, 193671,
    167275, 206398, 194062, 95741, 193695, 44129, 220172, 221164, 266980, 304241, 237089, 152250,
    72273, 292487, 44270, 40904, 218031, 292952, 193627, 30060, 295031, 193814, 177519, 394337,
    419857, 374270, 274781, 43384, 162407, 425820, 313979, 173617, 377395, 76710, 192783, 265212,
    24867, 297956, 216671]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -5, -7) (0, 1, 1)
  c31 = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [48135, 37544, 260648, 37525, 34348, 301752, 64485, 103086, 45713, 63121, 26822, 150287, 64452,
    268028, 49276, 48237, 115559, 129453, 79000, 123123, 10464, 125606, 128465, 27299, 127380,
    38105, 28113, 109387, 13445, 113031, 34476, 39195, 205481, 108357, 70950, 112308, 10955,
    94673, 48492, 3804, 64979, 188322, 48966, 320174, 65043, 41004, 63183, 12238, 70785, 147225,
    53807, 136614, 64920, 299009, 199728, 284645, 235154, 54790, 211651, 111422, 272126, 81270,
    48284, 29647, 35581, 29651, 291340, 65017, 54454, 16405, 130553, 223338, 247197, 131740,
    127578, 74421, 56371, 302644, 170371, 110180, 132149, 218110, 144719, 239983, 86433, 202044,
    381944, 317139, 393041, 318249, 270525, 238358, 241677, 238370, 59603, 297949, 134534, 314465,
    265406]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -7, -5) (0, 1, 1)
  c32 = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [52537, 166782, 26686, 34502, 10006, 43556, 69786, 66909, 157948, 226458, 48503, 10058, 127373,
    100786, 45772, 136238, 26822, 103060, 260727, 199194, 199430, 139850, 161792, 260750, 26956,
    27106, 161258, 150287, 27036, 69919, 129717, 157805, 94449, 112138, 79171, 293467, 103217,
    157868, 53493, 272141, 10192, 79041, 125630, 186884, 160731, 189248, 115485, 39014, 258413,
    139914, 169464, 199230, 236295, 114868, 319326, 108315, 46059, 160811, 129811, 11302, 150532,
    302305, 303774, 208760, 150611, 284657, 217641, 64715, 11687, 95124, 95249, 976, 111534,
    150435, 217563, 199658, 289947, 115694, 221050, 217577, 139070, 49571, 61702, 158387, 45242,
    27942, 35095, 109997, 199203, 11724, 361421, 106978, 11670, 129927, 10939, 28671, 158041,
    129892, 61737, 299080, 167022, 64836, 195286, 81950, 39956, 357784, 209141, 303159, 130589,
    368845, 117575, 44892, 31209, 150090, 311623, 176145, 193627, 100898, 150711, 287240, 11158,
    28521, 28090, 29274, 199756, 158281, 28401, 28698, 48949, 28568, 101623, 54018, 150918, 80047,
    68550, 321268, 211568, 223121, 46730, 269998, 2486, 200883, 211056, 167275, 222620, 54307,
    13776, 194062, 200992, 127438, 95741, 44129, 12931, 82883, 294299, 30875, 29647, 312187,
    29678, 206511, 151138, 291340, 209157, 200255, 163947, 200284, 12575, 137067, 152250, 14429,
    126097, 241236, 117617, 212260, 131750, 131766, 45328, 362059, 153231, 316164, 152416, 136817,
    347844, 218031, 153256, 212034, 73610, 61945, 30060, 295031, 105742, 36670, 102233, 167245,
    3501, 17247, 95474, 35920, 158218, 103511, 80610, 158234, 28233, 35219, 46246, 80362, 151020,
    95399, 71032, 208181, 64947, 220453, 272446, 407896, 2458, 136967, 348728, 229399, 322491,
    206288, 39706, 229636, 52963, 364398, 308952, 280444, 193695, 163930, 68639, 201622, 107325,
    402247, 54380, 220172, 266980, 235711, 13082, 201110, 14026, 164110, 261371, 5354, 201141,
    128844, 96509, 109550, 158640, 266766, 116413, 206591, 80872, 123650, 200351, 72146, 304688,
    72273, 178966, 115058, 15115, 226624, 211993, 300469, 212008, 139462, 56362, 152438, 163203,
    176174, 46220, 158746, 125925, 136849, 158756, 200429, 200434, 15584, 4812, 143489, 36622,
    267890, 4861, 136878, 82729, 159511, 152828, 413004, 369588, 390368, 18316, 393444, 144735,
    197767, 393706, 378895, 171646, 320770, 256169, 222319, 268898, 213238, 201753, 69278, 69478,
    352319, 171745, 209901, 333805, 202239, 214114, 43384, 162403, 387740, 413735, 422197, 432384,
    87951, 296343, 219180, 415138, 224679, 407144, 374875, 245323, 202874, 210178, 345250, 159899,
    202912, 197065, 313977, 411092, 377395, 392312, 328574, 8494, 388602, 379623, 358613, 302233,
    23420, 33437, 59702, 359848, 423783, 423361, 9027, 90741, 178881, 203690, 297342, 367173,
    203765, 330580, 386113, 160188, 290621, 24867, 353467, 139734, 219804, 350035, 257899, 319908]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, -1, -3) (0, 1, 1)
  c33 = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [9970, 27143, 260648, 37544, 114833, 26755, 94222, 38861, 147106, 266567, 34879, 157849, 150255,
    11567, 11434, 12036, 270572, 157887, 42626, 10598, 375988, 284614, 29285, 70552, 11261,
    169702, 42838, 39279, 53444, 189440, 53845, 37879, 115859, 266637, 43796, 220526, 268637,
    65048, 53938, 35894, 150839, 35131, 28113, 36025, 36045, 151046, 44815, 54044, 105309, 29600,
    159011, 247093, 168498, 13242, 43141, 110113, 302363, 389399, 82567, 170032, 249771, 109851,
    137242, 188470, 165998, 212557, 310495, 30079, 31413, 209295, 140919, 140481, 309138, 179581,
    56016, 197719, 237176, 162339, 327502, 410700, 191120, 274781, 318056, 118968, 306034, 20630,
    20682, 379928, 332348, 68897, 423631, 172793, 238005, 289287, 367944, 192783, 286461, 23749,
    265212]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -1, -5) (0, 1, 1)
  c34 = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [34359, 27055, 114833, 34527, 69715, 298934, 157747, 128480, 104527, 94356, 48517, 189440,
    79506, 266567, 53404, 239550, 211477, 195816, 260270, 199449, 142164, 35958, 29285, 107969,
    270572, 72222, 373536, 45829, 115859, 95348, 266637, 158926, 150505, 13489, 201651, 206485,
    82960, 268637, 152318, 170032, 40884, 137242, 170492, 72777, 158015, 282187, 53845, 35108,
    108875, 293899, 54044, 43796, 284633, 369124, 357762, 85604, 200896, 170711, 29600, 159011,
    116260, 2728, 166253, 247093, 189246, 36314, 188134, 143123, 326514, 322751, 220526, 110113,
    143877, 153182, 178281, 112760, 82596, 40318, 243874, 137369, 310481, 4542, 140902, 193814,
    270601, 237176, 163248, 132839, 352048, 394337, 327502, 309353, 274781, 332348, 355239,
    316382, 202863, 58661, 275912, 399849, 238005, 173617, 340242, 192783, 350685, 265212, 51920,
    329225]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -3, -7) (0, 1, 1)
  c35 = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [45155, 157768, 34359, 157733, 26755, 53508, 157747, 104527, 266567, 150255, 189440, 150314,
    157849, 150298, 34879, 11261, 11565, 195816, 34704, 239550, 147106, 284614, 211477, 157887,
    42626, 208206, 52647, 169702, 72222, 10606, 49877, 95348, 35958, 266637, 107969, 158926,
    270572, 150505, 13489, 13529, 178824, 206485, 190337, 268637, 40884, 98002, 170492, 42838,
    39279, 53938, 35894, 72777, 158015, 115859, 35108, 108875, 44772, 158431, 54044, 189478,
    43796, 222554, 85604, 209455, 268119, 29600, 159011, 67136, 116260, 49751, 294241, 36314,
    168498, 220526, 110113, 389399, 82567, 112760, 249771, 109851, 137242, 115149, 338173, 209295,
    56016, 304593, 237176, 189920, 38457, 394337, 327502, 274781, 318056, 20630, 20682, 224452,
    88152, 202863, 162581, 188897, 275912, 173617, 192783, 23749, 265212, 156803]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -1, -7) (0, 1, 1)
  c36 = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [37544, 260648, 27055, 45713, 34527, 69752, 26755, 94273, 94222, 94142, 94356, 48237, 157849,
    38861, 34879, 266567, 128480, 286013, 106974, 104527, 11567, 195816, 29285, 107969, 70552,
    39279, 373536, 45829, 53845, 142164, 293899, 185743, 13489, 48966, 140668, 228264, 40884,
    72777, 158015, 53834, 282187, 115859, 128734, 35131, 28113, 267668, 195262, 149122, 170711,
    193671, 303929, 29600, 67136, 163586, 189246, 168498, 13242, 143123, 326514, 236759, 82596,
    195886, 243874, 15371, 310495, 4542, 338173, 140902, 288235, 15764, 188584, 262455, 352048,
    327502, 133252, 230253, 244817, 171772, 58661, 188897, 399847, 238005, 350685, 329225]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -3, -5) (0, 1, 1)
  c37 = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [48135, 34348, 37548, 260648, 10006, 43556, 78968, 34527, 157944, 226462, 64485, 301752, 27055,
    128480, 136238, 45772, 103060, 26822, 129717, 69752, 64452, 94356, 26914, 49276, 94222, 10464,
    79000, 48237, 94142, 286013, 260727, 63183, 10355, 310148, 94273, 287205, 104527, 106974,
    115559, 255, 106978, 27299, 129744, 125606, 27273, 114862, 53535, 127380, 185743, 221048,
    236396, 53658, 45829, 11302, 303845, 53724, 217577, 38105, 315693, 114868, 45990, 123123,
    68348, 139354, 70785, 115859, 284645, 217563, 163795, 68518, 140325, 195262, 53708, 104564,
    94673, 217641, 48492, 139912, 46059, 284633, 34476, 129987, 29285, 151012, 28401, 64920,
    299009, 38116, 189485, 112206, 80047, 10192, 64656, 53834, 10939, 46246, 35131, 61737, 28113,
    61812, 48949, 68550, 369124, 302517, 113031, 30892, 48966, 200186, 130553, 221379, 96773,
    338120, 83435, 152430, 136821, 170351, 376095, 139024, 103492, 68490, 28053, 282187, 158385,
    28088, 129927, 128734, 70552, 125781, 108372, 10955, 28696, 12058, 199728, 361421, 321268,
    13489, 357762, 3804, 170136, 12706, 64836, 2486, 64979, 311118, 303929, 81885, 206398, 408407,
    54317, 67136, 95741, 13833, 223580, 48284, 54380, 163586, 29647, 29651, 61890, 55641, 46841,
    176033, 2129, 237086, 206497, 65017, 40733, 82506, 330184, 179456, 247197, 117571, 44892,
    236790, 111913, 278109, 131766, 320174, 226918, 82596, 316164, 125843, 211974, 65043, 153247,
    50857, 302644, 4367, 65533, 137369, 310495, 66844, 200444, 132149, 218110, 288235, 12186,
    189297, 61710, 53845, 103511, 36011, 107969, 129892, 28392, 162040, 205840, 208181, 11072,
    280354, 68392, 2409, 130329, 149122, 217749, 199802, 261076, 54812, 80730, 97419, 211752,
    170711, 409998, 38217, 67356, 49156, 293656, 111422, 81270, 272609, 117416, 127438, 3972,
    35581, 68671, 44165, 40024, 400893, 308982, 36302, 81361, 13100, 103672, 54454, 96509, 109536,
    158592, 13242, 136717, 46398, 201228, 38367, 200351, 72156, 16472, 164500, 170769, 140652,
    247178, 170244, 115058, 15115, 83191, 226624, 211993, 229940, 56371, 243874, 65502, 36517,
    166359, 64192, 322020, 30143, 143404, 4542, 72627, 69042, 140902, 315039, 105728, 47013,
    56003, 233678, 242456, 188584, 47184, 132839, 126449, 390368, 18300, 212929, 393444, 393706,
    419873, 233993, 288498, 171646, 237434, 379486, 407021, 253023, 359375, 56947, 111741, 57164,
    274420, 393003, 302375, 420276, 422197, 332331, 432384, 393041, 162522, 352668, 224648,
    374875, 318249, 396159, 401275, 338586, 313716, 296560, 245435, 191979, 88575, 58433, 390003,
    202874, 210178, 58661, 68959, 267492, 393513, 197065, 238005, 404506, 241625, 8494, 370929,
    329810, 414412, 90310, 23161, 379623, 59580, 238358, 241677, 429769, 23420, 429266, 359848,
    162688, 324513, 168841, 315462, 174802, 329225, 146420, 257886, 285295, 314465]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, -3, -1) (0, 1, 1)
  c38 = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [26656, 10485, 34502, 26682, 53427, 169425, 26956, 39279, 27180, 11205, 235453, 49227, 45197,
    136349, 28326, 1176, 61646, 61613, 10416, 45816, 27894, 103364, 37887, 35095, 29274, 72900,
    38861, 93988, 27318, 79186, 53807, 95399, 11253, 284657, 11898, 126106, 96831, 46956, 199716,
    142829, 49902, 44687, 39851, 28671, 158041, 28245, 80420, 44784, 80751, 14768, 54855, 39729,
    226798, 80872, 273316, 31152, 136808, 137129, 73314, 82549, 302165, 143317, 56325, 44279,
    65091, 29029, 309082, 248961, 30077, 250674, 31413, 144067, 15456, 5533, 140919, 179581,
    167245, 138831, 352048, 309410, 6142, 283385, 224679, 398875, 67967, 270525, 69530, 337826,
    403482, 90456, 176492, 292708, 45014, 59603, 386854, 401547, 197341, 413571, 265406]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -5, -1) (0, 1, 1)
  c39 = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [37525, 127373, 53427, 66909, 128465, 64600, 63121, 100786, 103217, 139850, 10375, 79186,
    373536, 11205, 260270, 252748, 285707, 166966, 53404, 10123, 35095, 35219, 193882, 112308,
    61646, 41004, 79506, 236295, 12124, 53807, 136614, 284657, 109387, 200883, 188322, 71697,
    362087, 136808, 143894, 73314, 226668, 96831, 164302, 72777, 49902, 70950, 147225, 158281,
    95399, 293899, 176013, 11898, 289947, 235154, 54790, 195286, 211056, 28788, 217944, 54855,
    13820, 43999, 212166, 179450, 39729, 226798, 201141, 266737, 143056, 304688, 273004, 131750,
    131819, 131850, 83399, 65068, 65091, 84717, 46956, 309082, 15330, 15371, 158756, 110180, 4812,
    102235, 167235, 309291, 352048, 239983, 327502, 256169, 361692, 317139, 224679, 275050,
    392229, 270525, 320972, 242997, 337826, 59603, 423783, 414461, 353465, 284290, 265406, 325487]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -7, -3) (0, 1, 1)
  c40 = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [26682, 34502, 127373, 100707, 66909, 199194, 169425, 79171, 26956, 27036, 139850, 150287,
    49227, 39279, 235453, 11205, 100786, 69919, 157868, 103217, 136349, 166966, 35095, 35219,
    29274, 38861, 79506, 236295, 72777, 193882, 95399, 258413, 200883, 39956, 143894, 143306,
    280830, 104422, 28671, 158041, 199756, 299080, 158281, 293899, 284657, 176013, 976, 206288,
    14768, 13820, 200992, 151138, 226798, 16405, 163947, 201141, 266737, 143056, 80872, 304688,
    15020, 131750, 169269, 267862, 61945, 158756, 4575, 4812, 270601, 167245, 195466, 181827,
    352048, 327502, 213238, 262729, 86638, 56915, 224679, 392229, 402099, 423783, 353465, 325487]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -5, -3) (0, 1, 1)
  c41 = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [63057, 48170, 37525, 100631, 169425, 186646, 63121, 103217, 11205, 45197, 79186, 198484, 49227,
    123096, 235453, 37887, 136349, 166966, 123042, 252748, 27180, 103364, 285707, 61613, 10416,
    38092, 243549, 72900, 41004, 45816, 12124, 35219, 53807, 136614, 112308, 1655, 61646, 109387,
    28779, 200883, 362087, 315722, 124688, 143894, 96831, 65107, 164302, 38861, 93988, 79686,
    66477, 49902, 70950, 147225, 80420, 293899, 284657, 44784, 176013, 199208, 11898, 109352,
    269981, 236421, 54790, 14768, 217944, 294195, 212166, 299205, 39729, 151138, 226798, 136808,
    137129, 82549, 143317, 131850, 56325, 65091, 46956, 262123, 162275, 309082, 137314, 250674,
    14527, 4575, 5533, 352048, 239983, 317139, 275050, 402099, 398875, 270525, 155306, 65962,
    90456, 292708, 45014, 59603, 23463, 414461, 92193, 265406]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -7, -1) (0, 1, 1)
  c42 = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [166782, 38756, 9970, 52537, 66319, 26686, 104, 37544, 34502, 63982, 26956, 160731, 10102, 179,
    199430, 26755, 34647, 26822, 103060, 248198, 66930, 144, 127373, 199399, 106996, 114833,
    27014, 27143, 26809, 147106, 464, 34623, 157849, 139837, 34529, 42838, 107828, 157868, 42626,
    49256, 150287, 272003, 10328, 69919, 39279, 272237, 66347, 186647, 115559, 10893, 709, 222462,
    168397, 687, 34879, 27807, 375988, 34809, 302475, 94489, 27722, 34731, 235401, 10630, 243134,
    235453, 45850, 115485, 221359, 236295, 284614, 44068, 44091, 70552, 42973, 11107, 42736,
    111534, 114889, 199658, 142104, 27601, 48949, 260882, 1020, 104487, 115592, 163050, 69449,
    199756, 80304, 79912, 805, 327121, 158053, 28047, 39859, 12064, 243579, 64715, 266567, 319326,
    48263, 28200, 11663, 10598, 293190, 79549, 39884, 94744, 27840, 123140, 39481, 125223, 79202,
    169464, 357734, 95469, 1555, 80507, 11801, 217581, 271478, 69001, 28457, 37806, 45242, 36025,
    11196, 258413, 302305, 39471, 53938, 48606, 1419, 70829, 271377, 28607, 34960, 11571, 69359,
    12205, 71517, 158218, 28216, 299080, 95399, 79648, 11261, 11072, 12261, 150532, 49571, 95378,
    280395, 115777, 2297, 12090, 322462, 11670, 260952, 28088, 266637, 158041, 29274, 39393,
    28098, 28696, 160811, 44786, 139031, 12133, 35910, 28521, 150839, 28560, 289947, 37879,
    158234, 35894, 287240, 11158, 279588, 129927, 299134, 193511, 54919, 151525, 50157, 31066,
    3759, 260168, 40586, 130289, 5323, 54778, 170136, 30800, 40662, 13910, 17761, 200255, 217665,
    50100, 140180, 209168, 12575, 315601, 161938, 36381, 200366, 161966, 285719, 272053, 321268,
    193914, 13477, 272446, 46730, 85604, 354391, 248870, 169871, 143038, 30822, 2640, 54115,
    284688, 250269, 50026, 44144, 3948, 104692, 312187, 36274, 169702, 166305, 65005, 71357,
    293251, 162048, 292445, 164115, 178015, 4111, 13171, 140250, 151510, 279888, 13317, 272097,
    72162, 130602, 43141, 304402, 209274, 201343, 162301, 51040, 143509, 56016, 159511, 301993,
    29088, 31619, 4943, 131565, 153043, 51260, 143016, 13529, 2458, 299191, 38015, 206288, 96285,
    39706, 161840, 193652, 52963, 81224, 29600, 71271, 13776, 127438, 193695, 218220, 360414,
    64849, 13984, 159104, 13052, 300417, 161925, 261371, 222062, 168498, 54175, 71992, 40710,
    50565, 49808, 38376, 130534, 127831, 162095, 15020, 137067, 170778, 171144, 153151, 329986,
    82567, 16593, 29973, 31253, 304745, 162202, 153256, 382695, 165998, 304491, 159322, 83582,
    5425, 200409, 4372, 407645, 125925, 170900, 4650, 187200, 143448, 196237, 209295, 15584,
    167575, 179583, 194293, 47026, 152846, 31695, 132441, 206068, 334365, 208545, 261847, 236986,
    123906, 30458, 29194, 171116, 30470, 30581, 50367, 30607, 5164, 16309, 63519, 5183, 193842,
    36133, 130431, 13638, 267953, 13820, 95741, 294299, 300599, 163113, 30873, 159055, 220483,
    180610, 248010, 82380, 109563, 147323, 31033, 236446, 130258, 304688, 244226, 178966, 14370,
    29945, 83237, 151680, 83357, 50748, 5372, 55763, 109572, 140709, 402667, 16676, 131895,
    109851, 4140, 189822, 176145, 346057, 223003, 179514, 4176, 186421, 40941, 16790, 162271,
    140760, 16810, 218313, 130866, 72523, 194202, 278014, 67203, 65201, 55107, 3215, 30060, 3216,
    62319, 136849, 16949, 41084, 31413, 67276, 212337, 31442, 84901, 5538, 4705, 28639, 284902,
    268691, 158805, 4841, 270587, 4861, 4877, 313021, 144210, 143560, 162339, 17247, 50263,
    344085, 4896, 15791]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [181556, 29152, 166436, 237214, 30414, 30428, 201412, 30444, 205809, 187541, 41268, 55529,
    30495, 17605, 74029, 117918, 128958, 273278, 17721, 261494, 31938, 63249, 5198, 104817,
    159002, 248894, 399617, 49789, 128889, 72273, 365446, 190097, 159263, 170032, 211974, 249771,
    347844, 194177, 242368, 140749, 212008, 218031, 50857, 56371, 193627, 159343, 140829, 30079,
    64211, 200477, 84870, 65612, 3290, 369565, 168646, 140919, 131092, 30245, 403207, 270594,
    189920, 31679, 63769, 273690, 17402, 153465, 30345, 30359, 97064, 222699, 51201, 30652, 31964,
    244366, 413004, 102382, 351117, 317058, 408630, 392053, 18325, 32051, 288429, 331766, 368850,
    433247, 47211, 190871, 144784, 402689, 335721, 316237, 373925, 362534, 133165, 402711, 316576,
    393544, 248590, 268898, 227029, 18811, 5831, 293321, 373601, 313276, 251069, 221615, 317296,
    69478, 18998, 295521, 6060, 148080, 283019, 86642, 19142, 355536, 133494, 365729, 244817,
    410700, 374286, 243396, 295669, 415990, 171745, 145444, 413495, 171772, 191120, 230541,
    429013, 283110, 236079, 344604, 255121, 427394, 391689, 320509, 389586, 293130, 237768,
    230648, 337934, 145902, 223953, 305761, 87316, 288823, 355679, 133765, 213789, 98807, 114235,
    111750, 334503, 32346, 194577, 365832, 427539, 194630, 87533, 66653, 57683, 202680, 213957,
    220598, 313496, 102510, 191471, 195610, 6847, 102545, 32549, 283260, 32570, 274781, 230856,
    371291, 381932, 214114, 20682, 401193, 292205, 389937, 20822, 178027, 332348, 20836, 352571,
    191607, 419667, 230980, 202756, 340005, 429355, 245519, 21585, 58482, 21640, 259842, 423631,
    359608, 7823, 418878, 328068, 172793, 33048, 68952, 267492, 379979, 207420, 231541, 415695,
    341832, 346456, 231570, 358539, 51461, 275462, 348203, 368756, 408164, 231645, 322320, 154810,
    264089, 154827, 419662, 173105, 119953, 165199, 364759, 154900, 328254, 186155, 203254, 33238,
    347217, 22347, 203301, 192401, 285116, 33350, 59185, 245734, 22419, 8114, 183912, 51593,
    196366, 8286, 356235, 106455, 418907, 324124, 378187, 332825, 173482, 416601, 376730, 401470,
    155280, 361276, 354544, 22847, 238030, 332872, 402852, 363308, 326128, 402887, 22924, 414940,
    429826, 48725, 51663, 90310, 358613, 173818, 99547, 176492, 292730, 336439, 90525, 188944,
    363357, 312040, 402904, 59641, 59702, 432730, 240881, 291932, 356301, 423783, 210294, 375726,
    401546, 399169, 121038, 370043, 174029, 289400, 339828, 155794, 155811, 174035, 369226,
    289523, 9086, 33551, 380899, 397209, 367173, 60122, 203765, 419834, 347667, 23749, 422713,
    9353, 346516, 174272, 195133, 421830, 160052, 179781, 9461, 301185, 216121, 364956, 195167,
    9552, 375759, 356428, 364032, 62804, 121575, 340758, 402984, 33780, 388718, 24361, 179897,
    91549, 246404, 204297, 204311, 370349, 329131, 174672, 401653, 361984, 9930, 114799, 134108,
    318856, 421496, 232625, 350690, 134219, 141451, 121850, 403029, 111095, 77710, 43481, 350712,
    185090, 307944, 265219, 400029, 403047, 413920, 92103, 252305, 403065, 25004, 363501, 300160,
    174970, 379322, 219804, 368147, 175021, 126796, 25186, 319908, 317242, 246738, 373304, 78306,
    326415, 48783, 175059, 388856, 409360, 160293, 336995, 204534, 221916, 409744, 33920, 385979,
    400110, 37354, 106781, 384376, 319069, 279813, 168261, 407465, 407960, 106843, 386020, 314708,
    359224, 381323, 63570, 34083, 308532, 298475, 366961, 162965, 375829, 52373, 25942, 34124,
    25956, 333549, 394163, 63005, 403181, 204986, 227668, 93457, 217253, 210647, 26182, 226331,
    391149, 160576, 93655, 387291, 34278, 285422, 280076, 78568]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, 1, -1) (0, 1,
  1) c43c450 = m43c450 := by decide +kernel
private noncomputable def c43c900 : List Nat :=
  [220067, 205274, 175608, 185672, 26506, 333696, 43528, 335400, 104040, 136181, 363845, 205337,
    169150, 266301, 157676, 168364]
private theorem eq43c900 : m43c450 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, 1, -1) (0,
  1, 1) c43c900 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, 1, -1) (0, 1, 1)
  ((c43c0 ++ c43c450) ++ c43c900) = m43 := (fastChain (fastChain eq43c0 eq43c450) eq43c900)
private noncomputable def c44 : List Nat :=
  [111277, 32, 9952, 45155, 69617, 157768, 34378, 34411, 93931, 9993, 48459, 284605, 63115, 43631,
    38821, 108343, 124420, 157838, 193334, 70014, 94161, 34485, 301591, 79041, 26997, 10405,
    10133, 48503, 27200, 157873, 27036, 496, 38861, 43718, 27791, 27318, 48526, 34566, 352, 66917,
    10252, 27426, 114828, 79421, 94457, 69902, 79298, 52793, 52634, 10560, 243558, 27283, 157919,
    109234, 53991, 112261, 45349, 106975, 94606, 177310, 235438, 46065, 139070, 10518, 39145,
    95154, 104151, 158136, 199203, 284644, 236165, 234, 375972, 42812, 128567, 314913, 100970,
    112502, 45285, 10939, 291508, 11030, 45382, 49722, 111870, 140200, 169835, 39531, 1384, 95197,
    270039, 63285, 158902, 11066, 10953, 12170, 11093, 64947, 80332, 222872, 36367, 158662,
    350462, 124706, 5042, 220873, 27701, 49877, 63278, 28185, 28113, 68536, 38984, 53895, 49963,
    151046, 49657, 28723, 28419, 187047, 200830, 242396, 3804, 96232, 130355, 201593, 169900,
    81286, 67136, 28893, 209486, 50465, 72021, 169779, 272866, 261117, 14262, 140271, 52765,
    170277, 389399, 163192, 292520, 137153, 152335, 130753, 16716, 40243, 255761, 53105, 190405,
    31530, 206034, 189361, 261707, 31583, 206731, 159545, 17669, 201497, 5628, 149098, 11125,
    11148, 261047, 293032, 11045, 101021, 151012, 44097, 28438, 369107, 267854, 271531, 112952,
    170693, 151255, 206360, 13679, 288104, 13743, 176024, 321406, 71976, 163169, 272819, 267031,
    12490, 95931, 13333, 151376, 50621, 108996, 131624, 368845, 45518, 126097, 277985, 104990,
    35727, 304445, 65396, 55731, 84610, 46459, 83380, 143331, 294781, 137233, 15225, 5402, 118050,
    16771, 152462, 116946, 113201, 15327, 4447, 50176, 313099, 105676, 35743, 243170, 55935,
    29086, 206679, 159493, 15644, 151941, 151964, 85102, 152784, 271633, 15795, 85399, 36820,
    162379, 209396, 96069, 51230, 181199, 17690, 30565, 270838, 330397, 16351, 152067, 18213,
    383582, 221594, 244643, 19022, 19039, 113950, 430393, 197884, 20294, 20330, 189394, 146107,
    141384, 323339, 172089, 393027, 219180, 172316, 287766, 159830, 256954, 41769, 51430, 159891,
    366023, 183578, 432295, 183804, 311844, 89472, 397097, 423562, 51559, 173380, 186514, 146290,
    249291, 51856, 415553, 160188, 121970, 265358, 385928, 53325, 279516, 25151, 279740, 403908,
    221893, 219963, 265590, 252433, 232916, 25552, 25583, 45134, 260027, 146782, 25795, 333480,
    52330, 373346, 157338, 314724, 284510]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [298909, 26649, 78779, 43609, 34704, 10191, 94222, 129700, 43804, 79284, 266408, 70251, 10092,
    160764, 10584, 34423, 10355, 39097, 53622, 42611, 129970, 52716, 109319, 70945, 198151,
    293880, 140334, 169808, 236421, 206253, 112624, 12604, 170296, 95995, 281003, 56248, 79083,
    10281, 35187, 35095, 1300, 150852, 195345, 101065, 196125, 80372, 199784, 115719, 211626,
    54190, 13685, 17776, 255314, 12505, 14986, 72267, 31209, 3157, 293266, 369137, 201271, 68462,
    15391, 31465, 41179, 320715, 162367, 17276, 16246, 101512, 5121, 355355, 372610, 149610,
    327953, 269194, 154538, 330534, 229243, 47997, 26367]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [267838, 37513, 26649, 157733, 78804, 45772, 161258, 37592, 34704, 300215, 43804, 94222, 134,
    976, 61581, 495, 266399, 129970, 220396, 1609, 2719, 310755, 72587, 10281, 35187, 161409,
    28671, 43949, 198151, 140334, 163787, 1753, 29418, 80647, 169848, 158310, 167275, 81858,
    159011, 13870, 130011, 17790, 31044, 168566, 54990, 31209, 117617, 3157, 98002, 369137, 31328,
    67505, 218383, 3401, 3466, 179609, 218602, 352167, 145037, 341471, 113918, 381911, 422197,
    232579, 342628, 298071, 160307, 47997, 135157]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [298909, 53385, 157733, 26649, 37592, 112095, 160764, 43804, 34704, 300215, 10586, 100730,
    79431, 53622, 61581, 293851, 129970, 52716, 299953, 206253, 42611, 134, 150255, 94207, 109319,
    1609, 35095, 198151, 205572, 54534, 229117, 281003, 235666, 161409, 28671, 150854, 80362,
    80372, 140334, 158922, 28709, 49592, 158954, 211626, 169848, 158310, 185820, 159011, 300578,
    13870, 17776, 320046, 142272, 255314, 31044, 72267, 31154, 95995, 310755, 31465, 218383,
    218396, 41179, 179609, 393425, 16246, 372610, 218836, 355844, 395394, 232579, 160307, 157081,
    162986, 147080]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [26690, 37592, 107091, 121, 94222, 10264, 160764, 10092, 300215, 10584, 42611, 100690, 10355,
    254647, 35823, 1609, 1816, 140334, 61581, 53658, 39014, 104360, 129970, 43949, 27676, 236421,
    292, 109319, 261035, 28671, 11494, 163787, 29418, 159011, 2719, 13242, 12604, 170296, 117617,
    310755, 236925, 56248, 10281, 233558, 35187, 293915, 150852, 195345, 198151, 208181, 28709,
    71048, 3789, 80647, 206253, 169848, 13685, 81858, 13870, 17776, 96606, 14986, 72267, 46896,
    113131, 31209, 3157, 139116, 369137, 31465, 67505, 218383, 3401, 3466, 39816, 31897, 16268,
    101512, 5121, 396037, 352167, 288498, 145037, 372610, 172100, 224572, 160307, 47997, 26367,
    325697]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [267838, 32, 37513, 266311, 45155, 157768, 34411, 93931, 9993, 10076, 48473, 208158, 45772,
    233546, 10058, 300215, 48503, 37592, 272141, 161258, 78804, 279556, 34704, 157948, 495,
    199194, 61581, 518, 94457, 104333, 157887, 193334, 100690, 157805, 180187, 37602, 396, 79041,
    186884, 150255, 260727, 298925, 125630, 205492, 27036, 27912, 139850, 79298, 111304, 976,
    287998, 931, 79171, 266399, 103217, 43796, 108315, 46065, 66909, 189248, 61684, 189440, 617,
    61702, 121, 139070, 95124, 109997, 52647, 317047, 46019, 375972, 158387, 53989, 221993,
    199230, 27942, 129892, 1206, 199203, 28671, 28185, 28551, 36045, 209455, 309000, 10939, 1609,
    11032, 70561, 168469, 158926, 1691, 208181, 63338, 211056, 30896, 303159, 72222, 131626,
    110113, 117636, 143575, 142829, 39531, 293915, 45285, 1395, 95197, 80362, 293032, 1641, 61737,
    68540, 1801, 151046, 52898, 217641, 105309, 64974, 272699, 211568, 169835, 12931, 159035,
    158325, 197393, 29647, 2090, 206485, 206511, 384871, 151138, 161880, 209165, 13082, 378802,
    14026, 198589, 130011, 97630, 95931, 151580, 200384, 54990, 168438, 368845, 29966, 389399,
    130753, 138791, 65396, 311621, 294781, 212034, 310755, 72572, 72587, 295031, 368315, 51020,
    115149, 67505, 55904, 143475, 267091, 351102, 136327, 266854, 233646, 158281, 49722, 158431,
    150918, 54044, 35265, 64947, 96151, 112588, 2390, 80647, 101663, 169848, 2508, 322491, 180448,
    299344, 151279, 39937, 167275, 364398, 161542, 308952, 159011, 67136, 68639, 151452, 38246,
    50465, 54354, 101790, 4005, 209141, 266980, 2857, 226798, 291340, 340653, 71842, 151219,
    164110, 117446, 268315, 194084, 54534, 169214, 29018, 116413, 139416, 52765, 362103, 167412,
    117575, 14429, 284846, 126097, 378848, 117617, 304754, 153231, 218292, 55786, 152416, 137257,
    96910, 16771, 40301, 116946, 176174, 158746, 4470, 83591, 281003, 200429, 273175, 206034,
    260311, 4827, 229750, 273502, 143489, 218383, 267890, 3401, 309138, 105742, 102233, 236925,
    167245, 3466, 179609, 362180, 15702, 85108, 206730, 15795, 181777, 141170, 182097, 145124,
    341471, 86690, 56902, 6112, 197884, 6338, 380035, 357511, 213583, 318056, 362722, 398484,
    20630, 387736, 172280, 422197, 292988, 224452, 269135, 219180, 227264, 154468, 7722, 7733,
    68897, 58569, 210153, 159891, 7866, 328574, 161683, 90184, 8466, 8515, 343570, 8565, 379623,
    128318, 8624, 427180, 280871, 429128, 120976, 8876, 203428, 292762, 192783, 423361, 222144,
    413800, 9062, 9225, 386113, 215846, 328868, 301239, 236264, 324554, 216444, 128405, 265212,
    160188, 324575, 375138, 122045, 363542, 315936, 280037, 176639]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [111277, 26690, 157747, 27791, 496, 63115, 27283, 108343, 235263, 157838, 103010, 124461, 27200,
    38821, 301591, 234, 157733, 284605, 27318, 189478, 220396, 10254, 177310, 140200, 314913,
    1818, 28723, 236305, 112952, 277959, 269624, 49877, 161409, 150777, 63279, 53895, 49963,
    147254, 105294, 29418, 81858, 142272, 140271, 190337, 112746, 304445, 316164, 55731, 137233,
    44279, 98002, 300640, 4447, 147505, 31583, 18034, 309041, 113438, 367246, 394337, 390766,
    195519, 19022, 306034, 159625, 21607, 232579, 146290, 249291, 51920, 385928]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [57, 10006, 43556, 34359, 38779, 496, 157747, 26690, 315979, 157788, 234, 70, 63115, 252747,
    64531, 27318, 124461, 239550, 346689, 208760, 68212, 38821, 95348, 129745, 284657, 11567,
    196023, 157733, 301591, 49877, 161409, 150777, 49963, 39031, 211477, 11772, 147247, 1257,
    1593, 38964, 35207, 35108, 95249, 12038, 189478, 11302, 222554, 82083, 36314, 190337, 40884,
    98002, 111505, 579, 11687, 35958, 43949, 163787, 199601, 147254, 1861, 211599, 189965, 357784,
    261206, 201141, 54484, 142272, 303194, 229366, 137085, 137115, 362059, 316164, 97933, 163581,
    73610, 147493, 4812, 212767, 131079, 170492, 18034, 309041, 367246, 394337, 327502, 221595,
    274153, 427981, 428807, 227215, 21607, 167900, 202912, 188897, 392312, 23077, 307268, 192929,
    9114, 215733, 203690, 366556]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [111277, 38779, 293755, 53404, 157747, 27791, 108343, 34359, 38821, 43556, 252747, 208760,
    189478, 157733, 94025, 27318, 284605, 129745, 211477, 199601, 301591, 64531, 10254, 108739,
    95348, 177310, 150351, 53895, 140200, 180343, 159173, 94844, 579, 235666, 11125, 49877, 11144,
    161409, 158381, 12250, 193503, 150777, 95249, 49963, 147254, 80976, 211599, 180790, 357784,
    142272, 303194, 140271, 229366, 137085, 194118, 113158, 56305, 316164, 190399, 40884, 137233,
    97886, 97933, 98002, 73610, 105523, 74530, 147493, 67308, 31583, 18034, 309041, 394337,
    221631, 322962, 388019, 234207, 159625, 179687, 21607, 134083, 385928]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [26656, 43556, 38779, 496, 26690, 315979, 70, 269866, 234, 27791, 63115, 108343, 38861, 124461,
    53444, 94222, 27318, 157838, 196023, 68212, 42588, 129745, 10264, 441, 11567, 64531, 28113,
    107842, 579, 1257, 63279, 1818, 49963, 236305, 2719, 201110, 36314, 98002, 11144, 35920,
    53845, 38964, 291508, 43949, 162040, 11434, 266644, 53895, 114868, 2608, 81858, 71661, 357784,
    2837, 2876, 235711, 291550, 29756, 201141, 242934, 108996, 137115, 304445, 362059, 316164,
    311587, 44279, 4144, 73610, 4447, 4812, 131079, 140481, 31583, 85102, 309041, 221595, 5914,
    322962, 427981, 187707, 306034, 159625, 9114, 203690, 146290, 265358]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [111277, 32, 45159, 157768, 157733, 34411, 157747, 9993, 235263, 103010, 34704, 48459, 53404,
    284605, 38821, 37592, 43631, 100728, 157795, 300215, 193334, 301591, 70014, 161258, 150255,
    45772, 27200, 157948, 78804, 157873, 169411, 61581, 48503, 27791, 27036, 108343, 79431, 70106,
    134, 79421, 109234, 10254, 27283, 79041, 10560, 199599, 298925, 157919, 53622, 45349, 142724,
    976, 177310, 95154, 46065, 375972, 10586, 189478, 287998, 43804, 27318, 79298, 42854, 158136,
    39145, 317047, 100970, 284644, 52643, 150661, 235438, 205572, 139070, 53989, 109989, 1221,
    160741, 299953, 209455, 80846, 108739, 161409, 35095, 168469, 28281, 80332, 142272, 235666,
    269624, 112502, 158387, 27942, 28671, 1609, 270039, 68540, 53895, 52898, 111870, 35265, 49594,
    140200, 188304, 101663, 169835, 130011, 350462, 52765, 35057, 61702, 95197, 261047, 150854,
    63278, 80362, 293032, 49722, 1206, 49963, 151046, 147254, 105294, 2314, 68557, 80976, 180448,
    81824, 158476, 12895, 50465, 29018, 255314, 158660, 140271, 151580, 151376, 280372, 142317,
    131624, 181336, 35705, 110113, 190341, 29966, 170277, 389399, 153184, 56305, 72587, 200429,
    159493, 36666, 67308, 31583, 51194, 103851, 159545, 201497, 16246, 153011, 30565, 200757,
    5638, 158892, 314913, 136327, 11125, 49877, 35207, 112536, 167022, 150918, 44097, 54044,
    64947, 28438, 223121, 180790, 54086, 180526, 169848, 158310, 49729, 167275, 364398, 180365,
    159011, 300578, 321406, 158325, 17790, 31044, 159157, 50621, 54990, 217714, 72222, 158716,
    362103, 137085, 194118, 368845, 126097, 117617, 35727, 164549, 130753, 138791, 137230, 65396,
    55731, 294781, 40253, 152416, 137233, 97886, 212034, 98002, 65160, 310755, 53107, 212557,
    74530, 313099, 151772, 83591, 359348, 72572, 181021, 295031, 368315, 16981, 15453, 35743,
    206670, 178319, 206034, 67505, 152579, 143475, 218383, 55935, 261707, 190222, 151964, 147505,
    235553, 179609, 362180, 15702, 152784, 85108, 18034, 393425, 16154, 325822, 144505, 51230,
    17644, 351963, 3642, 304654, 200742, 63498, 270838, 149098, 220873, 153068, 16351, 152077,
    337917, 98429, 431201, 218602, 394337, 390766, 141170, 195519, 221594, 274153, 341471, 372610,
    113918, 197884, 141384, 182709, 159603, 167718, 224445, 393027, 224452, 219180, 386420,
    418183, 159891, 313891, 177729, 8256, 173380, 395394, 236264, 146290, 249291, 160188, 160204,
    51920, 297933, 342628, 390147, 385928, 122045, 315936, 25151, 298071, 216773, 403908, 160307,
    45132, 428109, 370446, 413650, 25795, 425942, 157338, 157353, 319104, 165802, 52390, 429208,
    396363, 284510]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [53385, 298909, 26649, 34378, 69617, 94161, 34485, 9952, 43718, 198420, 112095, 10518, 94207,
    12170, 10405, 69902, 217511, 27426, 11030, 169553, 66917, 142767, 104151, 39363, 11066, 28723,
    302146, 81286, 209486, 261117, 55698, 281003, 206731, 346798, 330397, 129970, 63285, 101076,
    28185, 208818, 28419, 158954, 271531, 112952, 185820, 67136, 272819, 12490, 95931, 14262,
    304082, 143223, 14429, 292520, 218396, 190429, 15644, 162379, 158870, 5628, 274696, 159843,
    385595, 41769, 366023, 231523, 183578, 159941, 51559, 186514, 91901, 91924, 219963, 260027,
    147072]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [37513, 266311, 26649, 180187, 198420, 121, 374, 303798, 282330, 94207, 188167, 279556, 396,
    68313, 189440, 66917, 272141, 111304, 61684, 150351, 107187, 211477, 208771, 340019, 94844,
    39090, 199601, 123547, 211568, 100690, 260727, 27701, 266399, 161475, 28551, 221993, 11631,
    209487, 49796, 159173, 386190, 94025, 158381, 12250, 150777, 129892, 208818, 268139, 46019,
    64974, 63338, 29387, 161542, 67136, 357784, 217775, 303194, 95931, 200384, 309000, 117575,
    268637, 212316, 190399, 180953, 40884, 137257, 48653, 267091, 218396, 102233, 236925, 309041,
    18584, 144922, 234207, 57589, 333949, 274696, 387736, 172280, 316781, 356766, 159927, 41854,
    324575, 124377]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [37513, 298909, 26649, 34378, 94161, 45175, 34485, 9952, 27246, 112095, 198420, 268023, 94025,
    94207, 340019, 189440, 53412, 10405, 217511, 12170, 199601, 66917, 94844, 39363, 150351,
    161475, 142767, 260727, 95227, 11066, 1641, 28551, 44772, 28026, 188167, 123547, 220473,
    261117, 55698, 152991, 346798, 330397, 27616, 266399, 1365, 1257, 129970, 1306, 150777, 46246,
    101076, 129892, 208818, 28722, 158954, 1241, 221993, 189612, 63338, 112952, 185820, 71606,
    161542, 129488, 158346, 14429, 268637, 292520, 279346, 304445, 152377, 190399, 180953, 158746,
    281003, 117813, 197498, 267091, 218396, 56425, 236925, 206731, 17660, 158870, 5628, 213975,
    274696, 219201, 51444, 183578, 316781, 356766, 186514, 134389, 91924, 279989, 219912, 315655]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [267838, 37513, 26649, 34378, 93931, 9952, 63115, 496, 157838, 10518, 34485, 279556, 189440,
    28723, 396, 495, 266399, 11032, 1641, 12170, 112952, 168438, 48653, 281003, 66917, 104333,
    34566, 12250, 46246, 28551, 28419, 236305, 220396, 221993, 63338, 29418, 161542, 67136,
    261117, 95931, 168566, 200384, 143223, 292520, 304445, 190399, 16712, 137257, 4693, 267091,
    218396, 206679, 236925, 206731, 306034, 41767, 366023, 183578, 324575, 47997, 135157]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [267838, 26656, 37513, 266311, 93931, 26690, 9993, 284605, 63115, 312, 27125, 300215, 10076,
    94222, 10264, 518, 496, 79011, 108343, 37592, 279556, 27036, 43586, 37602, 124461, 61581,
    27200, 157838, 301752, 10058, 495, 38861, 234, 37667, 94449, 103115, 27318, 27791, 157887,
    10281, 463, 79041, 39014, 10252, 42588, 931, 27180, 43714, 79298, 186576, 27912, 139857,
    95039, 112219, 26896, 617, 11434, 44703, 104151, 53444, 108372, 236305, 220396, 10985, 28005,
    266399, 1609, 291508, 199203, 177310, 28671, 11032, 1816, 1479, 39531, 233646, 27942, 1631,
    1433, 28113, 199512, 269624, 28533, 63279, 70603, 68536, 28723, 187047, 85588, 169835, 142829,
    1353, 128625, 261035, 1257, 293915, 80362, 11699, 43949, 28270, 101623, 208181, 208835, 11093,
    1753, 2719, 28893, 30896, 158662, 54990, 29966, 84610, 143575, 11148, 1269, 103511, 28185,
    11829, 28551, 1206, 12058, 49657, 28419, 105294, 272699, 3781, 117374, 54086, 29418, 169848,
    193534, 205720, 123565, 223154, 12835, 348498, 2608, 167275, 81858, 168487, 67136, 2697,
    107998, 104872, 13920, 29647, 13004, 115009, 161880, 14026, 303167, 30915, 5334, 101836,
    50093, 14202, 169779, 31013, 95931, 168438, 40790, 152287, 143223, 241236, 117617, 50694,
    152335, 130753, 304445, 3061, 83380, 44279, 137257, 286688, 3157, 5402, 50915, 3173, 310755,
    43198, 15327, 190405, 261678, 67505, 38432, 143475, 55935, 233923, 188541, 143527, 309138,
    31583, 196667, 267166, 85374, 392918, 228407, 325235, 140528, 267735, 31820, 38964, 158263,
    266644, 38984, 12036, 163787, 96151, 63338, 80647, 112952, 190006, 2486, 151397, 116178,
    255887, 346543, 288104, 71661, 12895, 44129, 68639, 166800, 13870, 81323, 82043, 299446,
    151138, 226798, 71826, 339640, 71842, 2249, 291550, 164110, 29756, 28975, 253970, 13228,
    267031, 29820, 29018, 17806, 96606, 322583, 229656, 151376, 131624, 82506, 309000, 167412,
    229674, 368845, 73303, 278090, 31209, 311607, 190356, 163192, 117636, 277985, 244036, 125843,
    43173, 143331, 65436, 311587, 351907, 96910, 4218, 50905, 16771, 40301, 259393, 262123, 66808,
    369137, 4447, 313099, 31328, 105646, 67529, 55904, 4825, 218383, 67071, 267890, 3401, 108082,
    140930, 236925, 3466, 197719, 85102, 348694, 181122, 206730, 15795, 399634, 322643, 303282,
    346067, 227837, 125435, 212447, 98331, 380302, 16039, 181777, 244390, 287923, 327442, 376143,
    352167, 133190, 145124, 19023, 413762, 188653, 430393, 32283, 19766, 305656, 331018, 318056,
    274795, 187707, 87747, 387736, 422197, 292988, 220238, 202813, 41767, 7733, 381401, 338824,
    319748, 22067, 126693, 22198, 33176, 154873, 421141, 369895, 161683, 358579, 8466, 8515,
    22946, 297165, 8565, 379623, 324379, 286429, 23263, 386529, 203428, 246097, 9062, 386222,
    307268, 9196, 385399, 9261, 433530, 398559, 146290, 300206, 389318, 51856, 77944, 375138,
    265358, 42220, 385928, 92228, 235873, 356803, 351811, 34134, 400241, 138579, 122638, 175481,
    205070, 52469, 308699, 319283]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [34378, 69617, 45155, 157768, 61591, 34555, 121, 111820, 235263, 10092, 161258, 27055, 106975,
    44725, 69837, 27283, 34485, 269598, 48503, 45349, 39217, 100782, 100690, 53658, 301774,
    317032, 11452, 139070, 48526, 561, 27894, 226491, 35161, 46065, 66909, 45366, 11962, 124420,
    52793, 49877, 1384, 45285, 150852, 111870, 287441, 293964, 10970, 140200, 338075, 53991,
    261047, 195345, 158902, 196098, 45382, 140334, 49963, 158152, 369107, 235438, 170296, 389399,
    137153, 65388, 294781, 16716, 15225, 116946, 261707, 30227, 149327, 303787, 1500, 53807,
    11494, 49722, 10953, 63320, 151046, 64947, 68402, 28742, 140117, 12415, 151255, 185819,
    159011, 13898, 28951, 187428, 35347, 50522, 53001, 268315, 71976, 13242, 163169, 28980,
    299234, 13333, 117476, 140668, 31152, 140680, 45518, 126097, 170277, 292520, 16550, 112760,
    104990, 56325, 300640, 53105, 137426, 5533, 151964, 18074, 113438, 181526, 186438, 239914,
    117233, 16086, 396037, 288498, 383582, 407004, 19039, 241456, 86852, 19625, 202326, 393027,
    219180, 172316, 224572, 21756, 414814, 275364, 183578, 187446, 173020, 296775, 343178, 22271,
    399814, 184108, 199099, 162688, 423316, 342235, 156054, 370200, 215846, 160188, 227568,
    374552, 25983, 135721, 34215]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [32, 157768, 38779, 70, 199194, 315979, 79171, 272141, 45772, 269866, 48503, 193334, 180187,
    157948, 396, 104333, 208158, 157805, 161258, 100782, 976, 69837, 100690, 196023, 46019,
    107842, 375972, 53786, 95124, 46065, 64531, 579, 303774, 205492, 121, 298925, 94322, 53658,
    125203, 211056, 400364, 106978, 139850, 53845, 61737, 1685, 317047, 193989, 266980, 378802,
    137115, 389399, 65048, 51020, 95006, 61702, 1385, 53991, 11494, 129892, 70561, 168469, 158281,
    5311, 151046, 52898, 35265, 311084, 322491, 81905, 308952, 159011, 194062, 36242, 270004,
    96367, 2837, 2857, 13074, 340653, 151219, 130011, 54534, 13242, 242934, 140668, 126097,
    378848, 65396, 153231, 53086, 152416, 136817, 44299, 195886, 105495, 116946, 163581, 158746,
    273432, 72587, 200429, 5477, 206034, 4812, 36670, 151964, 102233, 62352, 152745, 132794,
    396037, 141170, 5914, 407707, 197884, 187863, 219180, 7722, 68897, 51430, 356030, 210178,
    159899, 7866, 343570, 8624, 398381, 429128, 203445, 342235, 419016, 423361, 203690, 215842,
    328868, 301239, 265212, 160188]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [32, 111277, 34378, 45155, 34411, 157768, 161258, 235263, 272141, 45772, 103010, 193334, 396,
    27283, 157948, 976, 301591, 180187, 104333, 48503, 189440, 375972, 46065, 139070, 139850,
    106975, 134, 298925, 48526, 39145, 140200, 124420, 80562, 1384, 111870, 369107, 389399,
    150255, 61702, 45285, 11494, 70561, 158281, 63320, 49963, 35265, 317047, 211672, 159011,
    130011, 71976, 350462, 31044, 200384, 52765, 140668, 45518, 126097, 378848, 16550, 104990,
    65396, 316164, 55731, 46459, 16716, 15225, 105495, 300640, 132024, 72564, 295031, 261707,
    147505, 113438, 218602, 390766, 141170, 383582, 407004, 428346, 19039, 241456, 197884, 378463,
    393027, 219180, 68897, 159891, 232579, 249291, 160188, 342628]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [32, 169429, 70, 169406, 315979, 27273, 269866, 34630, 27055, 208158, 34743, 396, 121, 269598,
    100690, 100782, 104333, 94322, 48526, 303109, 46093, 317032, 976, 27283, 107842, 34591, 27894,
    195262, 196023, 46065, 205492, 34983, 123123, 124420, 139850, 561, 579, 104205, 46019, 249563,
    53658, 195345, 125203, 53845, 1593, 5311, 140200, 338075, 137115, 137153, 16662, 163581,
    303787, 95006, 53786, 1500, 1385, 1176, 53807, 11045, 129892, 1830, 67003, 79959, 10953,
    199784, 1685, 11535, 68402, 29386, 208871, 311084, 180456, 81905, 14819, 36242, 12917, 96367,
    252850, 54869, 55641, 2837, 3002, 170178, 383518, 130011, 13196, 13242, 67189, 136562, 13333,
    136579, 158337, 200384, 117476, 140668, 31152, 140680, 325779, 378848, 83145, 16550, 65389,
    153231, 53086, 45522, 152416, 40261, 15225, 44299, 195886, 16836, 54613, 273432, 40346, 72587,
    31493, 189361, 206061, 62352, 320109, 38457, 181801, 141170, 383582, 407004, 262817, 274420,
    19625, 393027, 32700, 224572, 296386, 402290, 7866, 8624, 184233, 210262, 429128, 162688,
    423316, 342235, 419016, 23566, 370200, 215842, 356458, 353440, 24972]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [70, 34348, 66877, 26656, 48135, 26682, 37548, 26698, 260648, 37564, 124420, 27273, 94222,
    111505, 64452, 169425, 293, 26822, 103060, 115364, 37600, 27157, 43586, 27055, 10485, 279556,
    53427, 518, 61591, 27180, 107842, 293645, 49227, 26787, 26895, 93988, 94342, 106974, 10416,
    45786, 48237, 26749, 374, 286013, 38861, 34591, 37573, 53471, 53493, 53509, 175735, 53539,
    157888, 44013, 70183, 303109, 10715, 27894, 46093, 235453, 312808, 104360, 45861, 160775,
    53596, 53535, 258424, 34879, 103364, 45829, 94989, 1766, 1433, 29274, 125203, 53708, 834,
    11281, 255591, 104564, 561, 53606, 3696, 129927, 27970, 805, 52628, 148662, 128734, 67003,
    104487, 27826, 37930, 45983, 150523, 147201, 80481, 35906, 857, 284645, 11205, 53724, 53925,
    37837, 27770, 111304, 45816, 70590, 53967, 228034, 11946, 28150, 70251, 37989, 330332, 53658,
    61684, 11535, 35265, 1753, 112219, 46063, 27560, 249563, 303787, 732, 39851, 64920, 115794,
    185743, 123123, 79677, 53971, 272045, 1151, 2297, 53900, 44784, 94798, 129457, 104205, 35415,
    28498, 95474, 53834, 53845, 37887, 1818, 1791, 68392, 53919, 45990, 1593, 11984, 299009,
    269624, 1419, 28419, 11872, 53936, 28090, 38105, 54067, 52880, 53807, 35131, 70552, 61812,
    28698, 1466, 68482, 28245, 70999, 10953, 54021, 12068, 284633, 162040, 11253, 1830, 80420,
    108372, 12058, 1500, 48949, 12773, 71992, 54575, 67447, 54597, 107300, 68402, 143016, 46730,
    54195, 55593, 327245, 12376, 3882, 54243, 81885, 54291, 71780, 54895, 54896, 14131, 13196,
    38332, 40733, 229346, 54934, 54982, 222045, 127020, 38165, 357480, 170136, 54790, 54812, 2486,
    46293, 101288, 136663, 3895, 54831, 123565, 292177, 195661, 13679, 163986, 200129, 29587,
    12895, 13833, 72900, 28912, 38248, 268286, 299409, 198514, 2815, 12424, 220498, 71826, 196436,
    55680, 54499, 267031, 280082, 139416, 140260, 158337, 44279, 55792, 223044, 5425, 16891,
    248946, 36517, 250674, 400135, 111608, 35741, 55887, 44898, 17299, 31693, 278034, 117233,
    3781, 198349, 149122, 261076, 54778, 28779, 38217, 158989, 13619, 152135, 29536, 14768, 97490,
    197618, 101326, 14819, 56284, 54380, 35581, 261182, 61890, 226798, 2181, 81361, 55658, 103672,
    337842, 38294, 28975, 239588, 136562, 29018, 222663, 31066, 209588, 397528, 82506, 164485,
    31152, 217993, 299512, 304779, 55763, 74395, 83367, 56325, 56336, 123757, 55018, 50857,
    163208, 195886, 55045, 4333, 54636, 153319, 4428, 30077, 55141, 341138, 113327, 69042, 5533,
    5562, 301960, 3414, 47015, 4895, 56076, 31619, 36694, 261755, 294642, 236939, 109889, 325745,
    17281, 96993, 55388, 226955, 82756, 30428, 201412, 206132, 16066, 148708, 3567, 55507, 55529,
    5082, 261895, 153041, 107293, 149047, 54272, 163857, 29647, 189246, 54869, 55641, 101803,
    46841, 239581, 54403, 38308, 13164, 30972, 136699, 12505, 40140, 56297, 35384, 143754, 310739,
    303236, 195400, 195691, 179079, 233869, 14370, 243833, 180872, 235019, 268620, 221379, 137129,
    170286, 129191, 83145, 85630, 97742, 179093, 244038, 16593, 217862, 220555, 105447, 84610,
    55003, 229940, 4176, 243874, 4304, 54613, 365415, 180658, 188509, 40346, 248961, 65533,
    137391, 50176, 72587, 370711, 31401, 30143, 15455, 41140, 49185, 17069, 55888, 54656, 46547,
    168654, 181079, 38051, 140919, 295063, 55998, 36642, 151965, 56003, 158829, 218110, 315105,
    31600, 66856, 55273, 55292, 198753, 56083]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [299980, 31679, 55368, 15932, 56128, 273575, 56144, 123425, 55427, 98331, 55440, 261847, 56198,
    54712, 123906, 17536, 55503, 282603, 30462, 16178, 38074, 43318, 16270, 30835, 55628, 62264,
    54467, 167391, 130553, 158717, 137067, 72273, 247178, 247197, 273010, 14399, 236790, 228355,
    241236, 73314, 82549, 65389, 55747, 152404, 50923, 56371, 137314, 357815, 31317, 15360, 31413,
    56406, 67268, 198744, 30175, 55908, 31550, 385185, 55951, 179581, 56035, 399634, 290242,
    56175, 54725, 116582, 5113, 72724, 335687, 262407, 227879, 63249, 147588, 351973, 396425,
    18176, 218542, 287015, 18255, 47184, 113643, 389190, 430153, 341176, 424799, 400939, 355438,
    433247, 355447, 137843, 402689, 56540, 367429, 56569, 56579, 357892, 110427, 127149, 196840,
    86411, 56707, 56748, 56784, 379486, 18864, 401019, 423533, 365614, 56803, 5984, 145287,
    145316, 86638, 309410, 19103, 133376, 56902, 56915, 6142, 56947, 19125, 56982, 295623, 401060,
    311284, 19203, 6338, 256372, 57056, 244857, 57091, 57104, 145586, 317988, 274420, 194562,
    313438, 57215, 356925, 57231, 369153, 401112, 57317, 369752, 47326, 334701, 57386, 305724,
    399719, 19908, 305761, 57418, 57450, 401121, 207060, 57487, 57503, 20179, 20216, 20281, 57589,
    57601, 57621, 352420, 57637, 57653, 336033, 57683, 208342, 57708, 6755, 171994, 32508, 149648,
    194680, 6826, 57823, 312774, 167662, 177990, 74660, 355737, 32597, 306034, 341587, 37007,
    32644, 387736, 332331, 392140, 428805, 368961, 224562, 57866, 351218, 57877, 389278, 57916,
    57942, 75102, 172386, 339742, 331154, 214381, 154152, 369836, 424345, 183031, 166888, 401243,
    323698, 58111, 401256, 428699, 58138, 51319, 47418, 269163, 231218, 32743, 401275, 401284,
    398875, 421124, 7357, 119591, 381047, 245435, 401313, 370893, 88528, 283453, 21606, 58524,
    401361, 315361, 210120, 58543, 58554, 21756, 58569, 58579, 58611, 58655, 286366, 252136,
    58661, 58684, 172792, 330971, 267492, 172840, 119698, 340482, 214616, 401405, 352857, 401415,
    33091, 22083, 58806, 173019, 289205, 58874, 58884, 58908, 398939, 382811, 214734, 154798,
    58973, 430306, 296773, 343172, 89170, 58998, 176427, 401437, 337826, 59386, 8549, 247709,
    59401, 22968, 177773, 59450, 23091, 59503, 420107, 59580, 292708, 59603, 245990, 8757, 192658,
    211322, 358702, 370029, 59676, 33434, 59689, 59702, 59738, 23446, 401547, 197341, 59754,
    59776, 59811, 59824, 411597, 59878, 59945, 59973, 60144, 114651, 421852, 38677, 307465, 60217,
    23936, 60266, 336740, 156302, 370228, 60291, 204081, 225463, 33667, 60419, 385817, 307652,
    121496, 9548, 60492, 60505, 394328, 9571, 45709, 60565, 60582, 24275, 265035, 372377, 317010,
    180134, 9775, 60646, 365225, 60656, 114759, 333289, 38708, 9901, 60710, 24586, 60727, 321592,
    174730, 246480, 300206, 42112, 234624, 315462, 219617, 318895, 174802, 300146, 265304, 156856,
    426515, 401755, 277038, 342655, 387938, 345669, 420197, 405365, 325435, 25036, 325450, 349984,
    308058, 265441, 373695, 25064, 394073, 403107, 325488, 134745, 25177, 78270, 246730, 388842,
    60762, 60773, 25307, 160283, 260508, 60831, 219963, 25350, 60853, 219969, 399447, 25462,
    33893, 135002, 60938, 279755, 204555, 60950, 60979, 92660, 60995, 421872, 420222, 277390,
    49077, 345970, 335373, 301512, 351537, 61137, 357117, 34070, 217070, 356635, 342967, 254295,
    175355, 61178, 337354, 135614, 321982, 374552, 373388, 265999, 61222, 357410, 279098, 142634,
    61258, 401889, 100360, 204924, 26094, 93524, 52469, 398249]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, -1, 1) (0, 1,
  1) c64c450 = m64c450 := by decide +kernel
private noncomputable def c64c900 : List Nat :=
  [61343, 141890, 61365, 266103, 61429, 124324, 387103, 391416, 423910, 48081, 53359, 385043,
    61517, 357430, 271316, 384558]
private theorem eq64c900 : m64c450 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, -1, 1) (0,
  1, 1) c64c900 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-2, -1, 1) (0, 1, 1)
  ((c64c0 ++ c64c450) ++ c64c900) = m64 := (fastChain (fastChain eq64c0 eq64c450) eq64c900)
private noncomputable def c65 : List Nat :=
  [48111, 267838, 160674, 63057, 34387, 48170, 78792, 48809, 9993, 93931, 48217, 10031, 121,
    199377, 285623, 10037, 10102, 10300, 124484, 34768, 43791, 109175, 48821, 27299, 34555,
    103115, 266363, 64485, 43714, 61613, 94142, 100690, 39279, 27204, 124461, 10380, 53444,
    160756, 34958, 150263, 129692, 10992, 196430, 64591, 10363, 27184, 42700, 321387, 163044,
    49380, 109298, 107089, 37692, 94577, 27525, 188231, 79111, 157869, 27920, 61628, 39596, 46019,
    34476, 330952, 125707, 61648, 39173, 42650, 189485, 64714, 129831, 10264, 136310, 242142,
    10313, 37955, 331048, 377868, 150952, 1300, 140020, 11494, 189543, 61737, 115908, 44825,
    69418, 2279, 189297, 28523, 46120, 193496, 111845, 198151, 150900, 61807, 28550, 37977, 27694,
    130468, 248912, 272861, 222266, 65072, 241015, 62428, 217543, 199716, 29258, 128625, 115777,
    11125, 261035, 53786, 48597, 44661, 28671, 123243, 43948, 1655, 69403, 205921, 29450, 269998,
    81790, 46284, 185789, 240748, 61875, 151138, 360452, 62224, 14159, 151517, 96543, 96564,
    29836, 348609, 130055, 322766, 17857, 317773, 65395, 143317, 17946, 226650, 46195, 4135,
    66809, 209629, 17013, 62320, 15539, 151880, 82711, 15649, 36723, 56466, 312228, 218455,
    132523, 320679, 64755, 80532, 61702, 163831, 1631, 62106, 11829, 28270, 187047, 199357, 29370,
    288071, 270777, 36156, 46828, 13066, 371546, 71357, 48298, 65309, 65317, 97602, 40127, 12473,
    244215, 54552, 13317, 38399, 200369, 36410, 170209, 43132, 36416, 113131, 143200, 140680,
    136803, 143245, 277985, 50719, 151680, 16566, 104985, 233759, 130758, 50733, 46460, 143331,
    65043, 65452, 170351, 65162, 66566, 55103, 15276, 56384, 369137, 68462, 113255, 62318, 4487,
    209237, 5485, 68732, 239728, 201341, 48942, 67561, 236925, 144210, 320125, 61983, 212627,
    252925, 17361, 271576, 294932, 211147, 294945, 31728, 62474, 226699, 208233, 325258, 31829,
    149460, 18272, 18885, 315262, 69291, 391644, 182349, 62560, 305569, 305643, 19945, 114244,
    146025, 133818, 325156, 20112, 66690, 329810, 155517, 429761, 400264, 345417, 345428, 8965,
    353272, 184388, 276292, 111040, 66006, 246277, 399912, 321138, 207735, 382373, 216078, 312598,
    279678, 249318, 246545, 134382, 324575, 146378, 24972, 129424, 257886, 134675, 403122, 25264,
    146569, 69322, 69212, 395652, 25366, 238884, 400077, 386261, 62848, 366768, 135281, 322190,
    62906, 384431, 265880, 162965, 302135, 135820]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [102995, 78779, 26649, 43851, 123042, 38797, 26956, 42934, 11898, 39290, 10730, 39481, 38846,
    34574, 10826, 38937, 94449, 243163, 150056, 220081, 48608, 39248, 10537, 40538, 11692, 63285,
    35107, 208210, 36111, 268119, 62194, 383518, 244265, 127466, 66617, 54678, 115387, 537, 12282,
    43913, 35238, 52879, 29285, 11030, 124916, 11699, 12027, 158945, 63644, 220792, 151207, 28980,
    147323, 236448, 50578, 73303, 101964, 83435, 164265, 105017, 131998, 187805, 49001, 82683,
    132189, 15644, 83721, 15795, 36757, 17315, 14630, 15960, 424088, 6480, 240152, 174095, 269304,
    215908, 47897, 48035, 34205]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [32, 266311, 78779, 100631, 63094, 136238, 79000, 312, 123042, 37621, 11890, 26956, 68212,
    195262, 61581, 495, 266445, 48608, 282354, 266471, 96401, 4841, 5601, 115387, 1353, 80507,
    11692, 63279, 63285, 28113, 63299, 158945, 63338, 28757, 170680, 13004, 39729, 65017, 30896,
    314996, 50108, 376116, 38342, 50588, 116457, 124688, 73303, 125843, 83435, 273432, 337883,
    368315, 130993, 168627, 108082, 15795, 171331, 18345, 144996, 133564, 362717, 379623, 430329,
    134277, 363542, 92497, 175195, 48035, 366989]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [96, 314, 27281, 63115, 26956, 234, 34574, 38846, 37621, 10826, 220081, 496, 94449, 42949,
    205613, 11692, 28218, 266471, 495, 169464, 127380, 10630, 63279, 48608, 199630, 268119, 34646,
    10537, 1353, 291508, 28113, 49657, 170680, 96401, 39729, 383518, 80872, 127466, 125843, 4447,
    5601, 54678, 115387, 94536, 1578, 103511, 95111, 63285, 124918, 11699, 1801, 158945, 63338,
    36111, 28757, 299199, 13004, 151207, 30896, 28980, 29820, 50578, 304398, 73303, 83435, 15225,
    171154, 164265, 273432, 368315, 130993, 168627, 82683, 15795, 17315, 14630, 29154, 16039,
    16086, 171331, 18316, 18345, 213195, 6480, 19750, 414930, 48035, 366989, 34205, 61267]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [102995, 26619, 100631, 78779, 314, 161245, 34574, 11898, 123042, 37621, 10824, 64644, 63989,
    150056, 495, 52677, 48608, 39248, 64099, 36111, 68212, 220081, 45197, 310429, 10537, 63285,
    266471, 29285, 199670, 351887, 272500, 66617, 27856, 12120, 64170, 35192, 11692, 95111, 35238,
    124916, 28392, 28113, 63299, 63338, 220792, 13004, 236512, 39729, 2254, 314996, 38342, 175906,
    236448, 50588, 36348, 244265, 165996, 164265, 30003, 337883, 49001, 113278, 130993, 82683,
    5601, 15960, 133430, 6480, 245898, 386592, 92497, 430791, 366989, 417370, 93592]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32, 267838, 266311, 37513, 63057, 48170, 48809, 9993, 93931, 100782, 69339, 172, 136238,
    260664, 301752, 37621, 64485, 312, 255, 79000, 63094, 27014, 123042, 226462, 61581, 69752,
    495, 106996, 10363, 463, 61613, 124484, 496, 63169, 94025, 66928, 94322, 27299, 125606, 45197,
    129717, 64531, 129744, 650, 94142, 630, 94356, 42700, 293190, 195262, 64012, 881, 94273,
    104527, 266445, 303845, 11898, 46019, 34527, 114862, 79186, 357734, 37851, 151012, 63115,
    34476, 129987, 68518, 243549, 901, 46065, 136310, 27525, 28401, 11735, 236396, 38964, 46246,
    38116, 189485, 44687, 1385, 123243, 28113, 269981, 65466, 12124, 1481, 103511, 1395, 28343,
    1306, 266471, 61737, 357762, 169848, 302517, 81858, 15190, 65091, 41004, 65160, 67237, 199716,
    64768, 53790, 293915, 10939, 101579, 62106, 28392, 189543, 70561, 61807, 1801, 37977, 44815,
    217563, 44825, 12706, 80751, 139404, 38201, 158975, 293656, 408415, 67386, 2656, 117416,
    54317, 69029, 67136, 206424, 95741, 362087, 35567, 236503, 176033, 12441, 50108, 236402,
    176062, 12473, 66524, 116457, 179456, 96775, 50719, 130741, 130758, 65395, 143317, 65436,
    170351, 55060, 14476, 267057, 84866, 14527, 368561, 168627, 401982, 46574, 4841, 132149, 3401,
    5601, 66477, 103492, 49902, 1555, 189297, 282187, 150952, 1324, 61765, 163764, 130329, 117374,
    63338, 304157, 28757, 116686, 101700, 29493, 35321, 254902, 235521, 67356, 258452, 68591,
    2608, 81270, 255627, 206398, 29600, 113031, 253628, 81323, 177024, 82910, 104692, 61875,
    400893, 308982, 331636, 39729, 151138, 13100, 65017, 261187, 222397, 167282, 4066, 14159,
    140250, 38367, 38376, 130188, 272500, 170209, 36416, 140639, 140652, 233740, 44882, 137115,
    278109, 294328, 226902, 72400, 125843, 65043, 45522, 136821, 153247, 140396, 341013, 4246,
    105556, 126230, 66808, 369137, 273432, 337883, 4406, 137371, 4447, 310481, 64192, 368315,
    15456, 200444, 15481, 255820, 72627, 130993, 55188, 62320, 4693, 218069, 315039, 132197,
    66617, 108324, 242456, 132863, 133052, 18831, 305357, 256257, 335429, 315262, 355536, 133504,
    243396, 237618, 241094, 362717, 280857, 20514, 361456, 402078, 422197, 338380, 398845, 364220,
    371419, 327869, 296410, 352668, 21000, 7290, 396159, 367671, 317172, 254818, 172730, 390003,
    253688, 270525, 357022, 21834, 7866, 328114, 66734, 120690, 65962, 329810, 120737, 90310,
    215446, 379625, 90456, 45014, 59628, 395050, 429761, 429128, 241115, 370043, 373095, 413571,
    207528, 59862, 128397, 100151, 421360, 240223, 342628, 246594, 257886, 53325, 265406, 350008,
    405223, 92334, 122101, 240266]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [48111, 96, 63121, 124461, 100690, 121, 107089, 10037, 52573, 10300, 64496, 27791, 43714,
    285623, 48821, 10264, 100631, 10031, 53444, 199208, 282354, 129692, 61628, 69418, 37955,
    128625, 28216, 357215, 29370, 43093, 48597, 44661, 163883, 43949, 1655, 63299, 12090, 170680,
    116148, 46780, 30896, 151517, 175906, 124688, 136803, 43141, 131766, 143245, 233759, 116504,
    65107, 130851, 187180, 36528, 209629, 132019, 236925, 300706, 18401, 392272, 239983, 65792,
    62560, 176492, 264423, 339829, 146378, 284290, 92497, 25264, 146569]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [38779, 10006, 43556, 57, 37525, 100690, 63121, 96, 441, 101042, 10264, 38756, 121, 239545,
    298925, 27791, 53444, 252748, 595, 139354, 134, 285623, 136614, 125631, 115859, 136349, 917,
    100631, 48821, 44661, 163883, 1655, 63299, 217625, 285707, 250126, 28324, 70950, 163795,
    64901, 70603, 280395, 1206, 208845, 199208, 114868, 109352, 217944, 179329, 124688, 143894,
    65107, 179, 95181, 1353, 63279, 112308, 140325, 45923, 12355, 97405, 116148, 62183, 170711,
    261124, 200186, 261380, 175906, 137016, 140278, 222207, 330184, 147679, 111913, 131766,
    137257, 15247, 130851, 36528, 164302, 4542, 243949, 143429, 262151, 85991, 149461, 352048,
    239983, 65792, 209839, 398827, 162522, 402099, 313716, 388543, 47450, 256875, 321508, 324353,
    48725, 276158, 429266, 339829, 345694]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [9970, 10006, 57, 100690, 96, 441, 38756, 78856, 10264, 124461, 121, 10037, 27791, 39279, 27318,
    26956, 53444, 10300, 917, 134, 169406, 125631, 234, 315979, 136349, 298925, 28671, 464, 95181,
    44661, 28216, 43949, 70603, 357215, 49156, 217944, 96401, 124688, 28486, 48597, 1176, 158234,
    63279, 11494, 95399, 28266, 1206, 280354, 11302, 170711, 71166, 13708, 255390, 272609, 168487,
    200186, 13039, 71842, 30896, 46420, 330184, 43141, 170258, 127089, 111913, 131766, 233759,
    137257, 66566, 130851, 15276, 209629, 144067, 4542, 143429, 236925, 149461, 209839, 202184,
    349008, 313716, 321508, 176492, 264423, 23269, 24972, 25264]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [48111, 57, 125497, 260270, 63121, 124461, 10037, 37525, 285623, 10006, 239545, 139354, 199208,
    100631, 180187, 53444, 10031, 125631, 285707, 45923, 48821, 298925, 129692, 273, 136614,
    61628, 10509, 48597, 147285, 69418, 72487, 63150, 95181, 27856, 44661, 163795, 11069, 163883,
    158408, 1655, 28266, 63299, 129919, 187047, 198498, 97405, 209044, 116148, 200186, 151517,
    261380, 175906, 137016, 124688, 330184, 233873, 147679, 136803, 44252, 143894, 131766, 73341,
    189780, 137203, 241252, 15247, 130851, 36528, 209629, 105582, 262151, 31632, 239983, 383629,
    389793, 349008, 316765, 264423, 339829, 423349, 146378, 122129]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32, 9970, 266311, 37513, 9993, 96, 93931, 10031, 121, 37594, 100807, 37621, 100782, 26956, 234,
    106996, 100690, 68317, 10037, 312, 27014, 94142, 144, 66928, 27791, 43714, 10300, 495, 10058,
    301752, 61581, 39279, 10264, 94189, 10355, 26997, 53444, 124461, 61613, 115387, 104333, 27299,
    127380, 129692, 169406, 881, 147106, 27200, 42700, 277838, 630, 37763, 139965, 11801, 42546,
    37851, 1176, 272353, 39173, 27318, 11158, 357215, 282354, 330155, 147191, 266445, 266471,
    11494, 189485, 61628, 28216, 1300, 28113, 28671, 101021, 44091, 38116, 1685, 37977, 1324,
    10666, 128625, 11125, 1257, 53786, 43949, 79959, 12090, 44825, 67078, 147233, 28053, 11148,
    2279, 80507, 103511, 63279, 195345, 28392, 70603, 1801, 44815, 163787, 49657, 28723, 81858,
    185789, 96401, 50108, 130468, 151680, 65436, 67237, 115777, 261035, 287240, 1385, 38964,
    261047, 123243, 158263, 28270, 208181, 407610, 36076, 63338, 170680, 199812, 2508, 299191,
    46780, 38201, 71521, 325652, 81838, 255887, 302525, 293656, 67363, 67386, 36242, 95741, 13870,
    279340, 104891, 187434, 2837, 151138, 71842, 65017, 30896, 290865, 67168, 67408, 4111, 83047,
    12473, 348609, 229656, 46441, 128881, 73303, 140680, 96754, 43141, 137115, 116871, 16566,
    233759, 317773, 65395, 125843, 211974, 279380, 40261, 340669, 17956, 55060, 209629, 16981,
    15456, 5485, 206641, 31439, 389170, 368561, 67052, 168627, 82711, 170524, 320125, 5601, 3549,
    4952, 67312, 18117, 193646, 16169, 270962, 98360, 62009, 1353, 28486, 29258, 1269, 28326,
    1206, 272676, 321268, 29370, 28757, 169848, 29493, 71166, 96285, 67356, 2608, 185819, 13708,
    67098, 29600, 2640, 67136, 151284, 35541, 268290, 29651, 13004, 4005, 400893, 13039, 65005,
    48298, 4045, 169927, 67008, 50093, 97602, 67189, 14202, 29820, 13292, 38376, 13317, 96606,
    54958, 14288, 170209, 140639, 31109, 340984, 96737, 233740, 29966, 127089, 117617, 311607,
    277985, 43173, 16662, 17946, 16678, 15188, 143331, 97864, 83435, 3157, 241268, 170351, 4246,
    65466, 153256, 65162, 15276, 67024, 66808, 369137, 29029, 273432, 31284, 30016, 4447, 31328,
    64192, 368315, 115133, 117035, 84866, 15481, 130993, 3372, 67561, 108082, 236925, 14591,
    38457, 206730, 15795, 31840, 17571, 5013, 31897, 143649, 17605, 153068, 30652, 38573, 348717,
    313176, 18345, 369601, 352156, 5709, 148008, 18831, 69291, 67695, 6448, 62561, 241094, 214052,
    6794, 354872, 263513, 405089, 291731, 349125, 422197, 338380, 398845, 20876, 371419, 296323,
    327869, 227293, 376504, 7449, 7495, 368482, 397504, 317172, 47450, 67939, 21834, 367779,
    120690, 90310, 379623, 45014, 276101, 23277, 393937, 8965, 373095, 343615, 59900, 77099,
    62773, 197431, 91444, 399274, 166727, 333233, 361226, 423899, 210486, 351363, 146378, 299838,
    47862, 241978, 421360, 24972, 403122, 126796, 146484, 238845, 25264, 246972, 314769, 93655,
    308729, 354917, 185580, 147053, 68195, 34289, 168321, 210708]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [78792, 34387, 63057, 48170, 26809, 10405, 63115, 269598, 38846, 52573, 79000, 127373, 157869,
    78823, 37647, 107089, 111820, 109175, 64485, 79111, 10863, 10076, 496, 169464, 10694, 27408,
    53822, 34476, 10380, 27615, 375988, 48249, 39339, 46019, 34527, 270744, 94904, 10102, 321387,
    377868, 124918, 189543, 1655, 28550, 142767, 125662, 365064, 69418, 12917, 44602, 11692,
    44661, 140020, 12000, 11829, 11699, 150900, 27525, 199357, 39596, 36416, 113131, 322766,
    50719, 159262, 127466, 143317, 46195, 197489, 17013, 200689, 69001, 199716, 189297, 150952,
    28523, 35082, 266637, 291508, 299134, 193949, 80663, 30800, 286916, 35321, 123592, 282635,
    189137, 104870, 169621, 101768, 39729, 2249, 65317, 244215, 61920, 80872, 38399, 14986, 36410,
    82567, 102132, 131850, 46460, 226650, 65043, 4135, 65452, 5402, 280830, 165998, 16822, 187180,
    113224, 62318, 209295, 300656, 15651, 300706, 4943, 16116, 39816, 30520, 168952, 18272, 18316,
    213195, 400795, 69110, 249650, 182349, 427038, 395192, 128034, 21004, 21254, 410856, 363029,
    21801, 58694, 345250, 66690, 414930, 329810, 155517, 400264, 69142, 121038, 419004, 287165,
    399956, 121573, 340760, 204302, 417508, 24898, 257886, 66277, 400779, 26506, 247069]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [267838, 48170, 57, 38756, 69752, 441, 255, 94273, 136238, 78856, 64485, 124484, 94025, 226462,
    94322, 463, 172, 63183, 79000, 10076, 195262, 37647, 496, 917, 46065, 464, 136310, 68518,
    68536, 46019, 298925, 95181, 68348, 650, 63115, 64531, 396, 169464, 42973, 357762, 126990,
    10192, 94356, 1481, 10939, 95399, 901, 112391, 81270, 2656, 126106, 143317, 137257, 401982,
    199716, 64768, 161501, 1555, 282187, 1395, 28343, 46246, 291508, 27525, 151012, 28551, 29308,
    101134, 130329, 235521, 68591, 255627, 117408, 168487, 13920, 48284, 193597, 2118, 308982,
    39729, 68675, 46420, 80872, 116457, 272500, 72229, 36416, 222207, 163433, 15020, 117571,
    44882, 278109, 281676, 130758, 65043, 45522, 280830, 186002, 117755, 137371, 66844, 62318,
    4542, 62320, 55927, 4841, 315039, 3466, 242456, 133052, 213195, 98680, 68841, 315262, 202184,
    427615, 402078, 364220, 21004, 7290, 313716, 380250, 390003, 252071, 363029, 7866, 329810,
    431241, 429769, 336508, 23420, 429128, 345428, 413571, 207528, 257886, 265406, 122101]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [267838, 26759, 38756, 42588, 441, 160731, 78856, 127373, 78836, 172, 27221, 94322, 63115,
    111820, 496, 10076, 463, 10380, 396, 10694, 27807, 302475, 195262, 107089, 272237, 464,
    375988, 976, 917, 46019, 650, 69381, 302305, 10102, 94356, 95181, 27601, 69359, 46065, 169464,
    28457, 11699, 42973, 161501, 95399, 280395, 69418, 12917, 222207, 190356, 46195, 137257,
    69001, 95469, 12282, 69449, 1481, 28521, 28533, 279588, 266637, 163831, 46246, 68536, 28551,
    11434, 299134, 29308, 12613, 101134, 142836, 30800, 43032, 168487, 294299, 300599, 13920,
    338075, 193597, 67152, 64849, 68675, 4074, 13171, 236402, 28993, 244215, 49808, 322583, 80872,
    209600, 12604, 161966, 116457, 212470, 163433, 15020, 113131, 44882, 143223, 378848, 278109,
    281676, 159263, 402667, 102132, 45522, 338129, 5402, 280830, 165998, 16822, 262123, 4351,
    186002, 14543, 15539, 236903, 4841, 3466, 143560, 50263, 18272, 133052, 145047, 400795, 69478,
    32195, 427038, 362775, 402078, 21004, 21254, 380250, 339932, 363029, 58694, 345250, 367800,
    7866, 414930, 297116, 238130, 155517, 429128, 59904, 265358, 329234, 336936]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [267838, 48111, 78792, 63057, 48809, 48170, 79000, 52573, 255, 136238, 64496, 124484, 94322,
    107089, 226462, 195262, 48821, 94025, 463, 64485, 79186, 136310, 46019, 34476, 94356, 157869,
    68212, 64531, 10380, 125707, 69418, 10102, 377868, 70720, 28550, 199357, 143317, 45197, 1555,
    282187, 44661, 35082, 1395, 291508, 189543, 151012, 901, 39729, 35626, 236402, 14159, 38342,
    248912, 116457, 36410, 72229, 113131, 322766, 131766, 143245, 104985, 130758, 102132, 46460,
    65043, 45522, 65452, 280830, 187180, 132019, 17013, 46566, 132149, 147514, 300706, 18272,
    133052, 392272, 144996, 315262, 249650, 182349, 57128, 427038, 329810, 155517, 367889, 429761,
    413571, 363542, 257886, 92497, 146569]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [48111, 267838, 63061, 48170, 100631, 48809, 63121, 93931, 52573, 64496, 123042, 48217, 260270,
    10031, 285623, 314, 199377, 64644, 63169, 37621, 124484, 48821, 34768, 79000, 45197, 136238,
    43714, 226462, 63094, 61613, 94077, 495, 64485, 124461, 94142, 10037, 312136, 63989, 68212,
    64591, 37692, 129692, 107089, 27299, 109298, 140045, 64531, 150056, 94577, 79111, 64634,
    195262, 61628, 61648, 46019, 136310, 10824, 199208, 64012, 11898, 53444, 42700, 210868, 42650,
    125707, 901, 331048, 64714, 243549, 334907, 39596, 199670, 34476, 70679, 129995, 27525,
    100935, 64099, 269981, 65340, 273, 150807, 28343, 29285, 63299, 27694, 175906, 27856, 64768,
    64168, 1555, 377868, 53790, 48597, 266471, 111845, 28113, 28401, 115908, 38116, 12090, 44825,
    304157, 80690, 69418, 14159, 248912, 116457, 199716, 150952, 44661, 38964, 62106, 124916,
    11829, 43948, 28392, 61807, 151012, 53759, 198498, 64847, 116148, 66408, 46780, 61875, 65005,
    62254, 4066, 101826, 62303, 97602, 35366, 151517, 176062, 130468, 236448, 38376, 137203,
    73378, 143317, 65436, 4135, 195435, 65091, 65111, 236842, 65162, 209629, 66840, 105582, 4487,
    4841, 315039, 117090, 131224, 178219, 218455, 15960, 117181, 211147, 320679, 17477, 278228,
    37955, 103492, 64656, 64755, 80532, 49902, 189297, 61786, 64901, 1655, 61765, 187047, 63338,
    199812, 236748, 64979, 209044, 236503, 236512, 46828, 39729, 359983, 13100, 65017, 381619,
    314996, 312887, 50108, 40127, 38342, 50588, 131624, 124688, 179456, 136803, 44882, 44252,
    17871, 143245, 50719, 31244, 130741, 130758, 42823, 50733, 65395, 125843, 65043, 241252,
    170351, 341013, 15247, 244064, 41004, 159342, 105556, 56386, 126230, 30003, 15311, 337883,
    4406, 36528, 62318, 132019, 159372, 5485, 17013, 368561, 130993, 63404, 333757, 62320, 168627,
    36589, 201341, 46574, 55967, 132149, 3401, 143527, 4877, 132197, 65654, 67561, 235694, 15649,
    138831, 31632, 5601, 65667, 303282, 252925, 17361, 247139, 240772, 312228, 271576, 241023,
    85268, 65232, 54692, 132533, 31732, 261822, 137552, 330359, 206148, 85991, 149460, 18401,
    133052, 392272, 239983, 144996, 113839, 315262, 6480, 133564, 362717, 352343, 133818, 65962,
    329810, 176451, 155517, 289304, 307117, 429761, 197366, 62709, 421282, 66006, 386592, 215985,
    66035, 412375, 249318, 246545, 134277, 146378, 240223, 246594, 238637, 363542, 298015, 284290,
    257886, 314494, 25264, 240266, 146569, 246766, 382487, 395652, 232852, 122212, 391544, 400077,
    78380, 377056, 366768, 161171, 366989, 135820, 138618, 422505]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [26619, 102995, 78779, 78792, 34387, 43791, 109175, 160674, 27204, 129142, 161245, 330952,
    310429, 46120, 34555, 27184, 66361, 10992, 1300, 66387, 150263, 287441, 39173, 311041, 128625,
    193496, 11536, 240748, 360452, 139088, 96543, 66809, 66617, 212627, 237184, 115777, 35192,
    34848, 125766, 123243, 198151, 48608, 29370, 270777, 151138, 2254, 136464, 12473, 96564,
    54552, 200369, 226650, 40261, 153247, 68462, 181471, 113278, 56464, 244136, 31829, 133690,
    400264, 345417, 410353, 8965, 155833, 37249, 111040, 246277, 47735, 258966, 238719, 386261,
    162965, 417362]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [266311, 37513, 78779, 94025, 129142, 63115, 10328, 94776, 64564, 310429, 129765, 27014, 94322,
    79015, 79186, 150263, 255, 293190, 357734, 10509, 210929, 285707, 180273, 94157, 63150,
    243152, 45923, 12706, 142217, 496, 129717, 217543, 266445, 239553, 1385, 11735, 205553,
    240749, 211558, 72487, 41232, 180187, 42729, 34848, 46246, 163883, 158408, 129919, 46065,
    142837, 169848, 139404, 335565, 200186, 331636, 151138, 236402, 12473, 137016, 137115, 143894,
    73341, 84587, 48558, 96831, 136821, 65466, 130851, 137371, 4447, 267057, 113278, 137519,
    391556, 132982, 383629, 133690, 202303, 133767, 90310, 215446, 393340, 193109, 91279, 174432,
    53325, 290779]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [32, 266311, 78779, 78792, 9993, 160674, 121, 100690, 10300, 330952, 109175, 27014, 79186,
    128625, 94322, 61581, 266445, 46120, 1300, 101579, 29370, 55060, 66617, 137519, 150263,
    160756, 463, 115777, 1385, 129892, 158408, 357215, 282354, 11735, 170680, 169848, 331636,
    151138, 236402, 376116, 96543, 12473, 137115, 322762, 73341, 233759, 226650, 40261, 66809,
    4447, 209237, 267057, 113278, 260311, 176492, 400264, 345417, 8965, 53325, 175195, 48035]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [266311, 102995, 78779, 78792, 125129, 43791, 109175, 160674, 34796, 161245, 129142, 103077,
    180187, 310429, 94157, 79186, 78982, 34555, 66361, 46120, 45923, 150263, 63150, 311041,
    239553, 10509, 287441, 129717, 79686, 1385, 193496, 101579, 101609, 359960, 129765, 316107,
    142217, 139088, 96543, 212627, 237184, 140977, 396002, 266445, 128624, 35192, 97307, 34848,
    46246, 125766, 11032, 163883, 129892, 70603, 205687, 48608, 11735, 29370, 169848, 127742,
    331636, 2254, 243604, 13176, 147378, 73341, 84587, 233759, 228379, 279360, 226650, 96831,
    153247, 66809, 4447, 377579, 267057, 113278, 131115, 30232, 66617, 242456, 56464, 424242,
    244136, 133690, 19925, 240127, 238406, 400264, 111040, 91279, 174432, 278714, 280247, 258966,
    146439, 146761]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,7,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,5,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,7,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,5,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,3,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,3,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,1,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,3,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,1,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,1,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,7,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,5,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,7,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,5,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,3,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,3,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,1,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,3,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,1,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,1,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (5,3,3) (-2,1,1) (0,1,1) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-1,-1) (0,1,1) R11.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-3,-3) (0,1,1) R11.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-1,-3) (0,1,1) R11.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-3,-1) (0,1,1) R11.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,-1,-1) (0,1,1) R11.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-5,-5) (0,1,1) R11.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-7,-7) (0,1,1) R11.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-5,-7) (0,1,1) R11.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-7,-5) (0,1,1) R11.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,-3,-3) (0,1,1) R11.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-1,-5) (0,1,1) R11.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-3,-7) (0,1,1) R11.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-1,-7) (0,1,1) R11.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-3,-5) (0,1,1) R11.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,-1,-3) (0,1,1) R11.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-5,-1) (0,1,1) R11.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-7,-3) (0,1,1) R11.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-5,-3) (0,1,1) R11.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-7,-1) (0,1,1) R11.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,-3,-1) (0,1,1) R11.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (5,3,3) (-2,-1,-1) (0,1,1) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,7,-1) (0,1,1) R11.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,5,-3) (0,1,1) R11.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,7,-3) (0,1,1) R11.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,5,-1) (0,1,1) R11.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,3,-1) (0,1,1) R11.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,3,-5) (0,1,1) R11.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,1,-7) (0,1,1) R11.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,3,-7) (0,1,1) R11.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,1,-5) (0,1,1) R11.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,1,-3) (0,1,1) R11.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,7,-5) (0,1,1) R11.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,5,-7) (0,1,1) R11.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,7,-7) (0,1,1) R11.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,5,-5) (0,1,1) R11.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,3,-3) (0,1,1) R11.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,3,-1) (0,1,1) R11.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,1,-3) (0,1,1) R11.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,3,-3) (0,1,1) R11.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,1,-1) (0,1,1) R11.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,1,-1) (0,1,1) R11.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (5,3,3) (-2,1,-1) (0,1,1) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-1,7) (0,1,1) R11.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-3,5) (0,1,1) R11.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-1,5) (0,1,1) R11.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-3,7) (0,1,1) R11.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,-1,3) (0,1,1) R11.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-5,3) (0,1,1) R11.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-7,1) (0,1,1) R11.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-5,1) (0,1,1) R11.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-7,3) (0,1,1) R11.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,-3,1) (0,1,1) R11.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-1,3) (0,1,1) R11.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-3,1) (0,1,1) R11.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-1,1) (0,1,1) R11.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-3,3) (0,1,1) R11.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,-1,1) (0,1,1) R11.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-5,7) (0,1,1) R11.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-7,5) (0,1,1) R11.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-5,5) (0,1,1) R11.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (5,3,3) (-8,-7,7) (0,1,1) R11.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (5,3,3) (-4,-3,3) (0,1,1) R11.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (5,3,3) (-2,-1,1) (0,1,1) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,0,0) (0,1,1) R11.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,0,0) (0,1,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo8.R11.NegX

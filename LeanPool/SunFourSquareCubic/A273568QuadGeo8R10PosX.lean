/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R10Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R10.PosX
/-- Packed bitset 0 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask0 : Nat := sunMask% [
  "fcf98af8998af0f590f08f82f299a9f4f5f6fff1f1g13/ccdccf8838ff4c5c4fa8988f1f3b9fffffff081c",
  "ff09191feffe6ffd5c4ffbba8f8ff8ff1f191f0c1a8ffc9f8a8f98888998b40f180008f868081af44f5f6f",
  "0f190g12/88f9885cc7cc2291f489a988009389ffffffa08fc080af904cefe45fd5d7ccfb9a4081f291f19",
  "14481a800c190g288/aafbaa9b9dbg13/888fa055f5f7f0d1b0ffffff66e7f6f8c9afc083a823a7a60081a",
  "0089fe9ffffff8885f0f081bf5cdfe4ffffffeabbaa1191b333f3b31881aff0c1b0g145/af988feddcefaf",
  "988fa8f8afb99f9fefdeefad998fffffffeffeefbdf99fa8b8cfaa98cfa898aff9b8ffffffffa89c8faa9b",
  "8ffdfddffcdeffa9b88faf9fafbf999fa8bf8fae998f9fff98f9fff45fff1018ff3ffffffc5fff7f5dffdf",
  "fffff27eff389cffdd18ff9a98fff27aff381fffbg12/01cff56fcff5ffcfffffffff218ffb99fff9fffff",
  "f41cff1e8ff88c8998eddf191408f86c081a0ccffeef0d190ffffff62f3a2f8e9cf40a3ac608184ffffff6",
  "7ffefffffffc089c042c1904ccfd44fc5ccd8ff88ffffff73f3b3e89da840c1b8aaf9c8eeddfe62f1c0238",
  "fc2a2a1e0f6ffe6ffd1d1ffffff22effaeaebeaffffffa281c4f281c02293dfffffffe6e7e62391d2eecfc",
  "4efcdccffffff2281c2bbfbfb2281e8a2c9d0bfffbfffffff6fffa21fff8fff8fa04fffe6g14/eff28fcf8",
  "84f8f896fcfc40f8f8f0f9f89ffffff8f8fc00f9f914fcfc44fcfd4efdff8ffffff1fff915fdffdffffffa",
  "8f98888b98a50f180ffffff80a1a044f5e7f0f1d0ffffff33f7b38ae9f8g12/22a3aa19fbb9ffffffffa1e",
  "488a9b84cefc4efe7e6fabbea89a9cf99f9f9ffffff15f191acff9aacf9aafcf98f04cf83e6a3a3f4f5e6f",
  "4df98ffffff26e3a2ffffff66a3ba24858444e5c444938fffffff9481c00481fc4ccfc45fc5c4cc9b8a048",
  "9a215f39f24c1a854c194eaffaaffbfaff2f7fa6fafaee2a7ae66f7fef2f7baffffff62e7aaeaffaa62f7a",
  "a6aa7be66f7aa62b7abffffffefa7eae2a7ba6eefee6fe7feeabfaaffffff73f7bb62a7afeaefbag145/cf",
  "98cffffff56ffc494ff86d4efe4fffffff4fdd4ffffff3feba6dce98cffffff35ad8fffffff16fbcdfffff",
  "fb6a9ccffffff5cefc45fedcfdcbb8c54edc615f99514f9fe1fe9f5effdddcffdcfcffdcdffdfd7cfc5e5c",
  "ffdffffd5d5ffffffefe7e7ffffffcfd7cfefc5cdcfc5c7cfd7cdffffffcfc7c5cfc7ddcfcfc5cfc5e7cfd",
  "fcdffc5cfdff5d5ffffffcfd5d5a8f9f88f9f8f50f9c02affa28489a0c4fde6f4dfd5ffffff2aeba288c98",
  "864dfcc20898cffffff209bc9ffffff8089c80289906ccfc4ffcdc4d8db8811898f15f9910089a800c990a",
  "cf9bfaaf99ff3f19f209f9fffffff66fffff0d1bfffffff32f3bfa8df9fffffff2091ff71f19f2093bffff",
  "fffa0b1dff0919feeg16/2c919f31f19f2fb3bf31d1ffadf99fffffffcaf9ffc88f9faaafbfcdfdfff8d99",
  "g19/c88b9ff98bbf88899f889b9ffffffff889df8cf99fccdfdfdfdddfc89b9f8a899fdffddf9889bf88c9",
  "9fa8f9a8ffffffc0f3a8ffffffc283a8c5f5eg13/a2ffaa8fefaae2a3aaa0a1ac84afe8c097affffffff18",
  "1e8c08fb8cccfecdfcdecc89be88181fb95f1fb8081a880c1b8bbf999fb99ff53f19f139f93ff91b157f5f",
  "7g18/9fd9995393df33d59557d5d5939399ffffffff91d133f3f37ffff75fd5d5fbbfbf1b919b93f3911b9",
  "1bb17d191a8f989a8998a71f191f08fc2e4f5f464f5f7f0d590ffffff62e3a2ffffff62838c22aff6fffff",
  "ff09389ffffffa181c02081d06fefef7fd5d5ffffff64c5c639f1912081a860c1f0a8ff8889b98a40f180e",
  "fefe688a9a864f5e6g12/23e3f688c9a8ffffff208184108180f49389ffffff8889c8048590fccfd45fc5c",
  "4c89b8a8081f613f1914081a848cf90ffffff8899cacff1c0088fc28a81e04cf5eef8dfd0ffffffaae3e2c",
  "8c9c84883c82889c42afbe2889bcfffffff8881c0088fd44ccfc4ffdddfc89fc82aa3e2fdf1f10881ecfff",
  "fffeefdcfcefdcf56f5cf46cfcfcecdef46f5eff6d5dfffffff66e7efcecdcfc6c7cff6e5cf46c5cfc6d7c",
  "fffffffc6cdcf46c5ff4ecfcf4fc5cg14/7ffff46cfefcecdffa8f98c88998e40f18c0f9f86f0ffaf4ef5e",
  "6f0d1fcffffff23e3a6aaebae4483ccf181840081840093fdffffff8881c4f889b44ccfc44fc5c4c89b8c0",
  "f818691f995ffffff88c9fefbfbaaf9b99afff180f1af82f1a5affdf5e6f9f190fffffff3e3f2fffffff1a",
  "388f1f184f1a192f1b3c9fffffff9a9c8f1a190fdefc4ffe5cff9bbd8f5e7c6f3f3b3f1a1a8f1eff0g144/",
  "affd9cc89d9e60f59484cf9691d7b5g18/2ae7bf88cd9c40a7fca0859f11959f00b79dffffffc4e5d522a7",
  "becccff56fc5dccc9ffc0fd5b711f5954087bc44c5dc"]

/-- Packed bitset 1 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask1 : Nat := sunMask% [
  "f8f988f8998af0f180f08f82f081a0f4f5e6ffd1f0g13/ccdccf0838ff4c5c4f88988f1f399fffffff081c",
  "ff08190feefe6ffc5c4ff9b88f0ff8ff1f191f081a8ffc9f8a8f98888998a40f180008f828081af44f5e6f",
  "0d190g12/88f98844c7cc2081f4888988009389ffffff808fc0008f904ccfc45fd5d5c8fb880081f211f19",
  "10081a800c190g288/aafbaa9999bbg12/808fa055f5f7f0d1b0ffffff66e7e6f8c9af4083a822a3a60081",
  "a0009fa9ffffff8081e0f081bf4ccfe4ffffffeabbaa1191b333f3b30081aff0c1b0g145/af988feddcefa",
  "f988fa8f8afb99b9fefdeefad998fffffffeefeefbdf99fa8b88fa898cfa8988ff9b8ffffffffa89c8fa89",
  "98ffdfddffcdcffa9b88faf9fafbf999fa89f8fac998a9fff98f9ffb41fff1018ff3ffffff45fff7f5dff5",
  "ffffff23eff389cff9418ff9a98ffd23aff301fff9g12/018ff14dcff5ffcfffffffff018ff399fff9ffff",
  "ff01cff1e8ff88c8998a51f191408f82c081a0ccfdeef0d190ffffff62e3a2f8c98f408388608184ffffff",
  "66f7efffffffc081c04081904ccfc44fc5c4c8fb88ffffff73f3b3c889a840c190aaf9c8eeddfe62f1c022",
  "8fc2a281e066ffe6ffd1d0ffffff22efe2aaebeaffffff2281c4f281c02293cfffffffe6e7e62281d06ecf",
  "c4efcdccffffff2281c2bbfbfb2281e822c1d0bfffbbffffff6fffa20fff8fff8fa04fffe6g14/eff28fcf",
  "884f8f886fcfc40f8f8f0f9f89ffffff8f8fc00f8f904fcfc44fcfc4cf9ff8ffffff1fff915fdffdffffff",
  "a8f98888b98a40f180ffffff80a1a044f5e6f0f190ffffff33f3b388e9f8g12/22a3a211b399ffffffffa1",
  "c088a9984cefc46fe7e6eabbaa88a98f99f9f9ffffff11f191acff888cf98accf98f048f82a6a3a2f4f5e6",
  "f4df90ffffff26e3a2ffffff66a3aa24818444c5c404938fffffff8481c00481f04ccfc44fc5c4cc9b8804",
  "818215f19f0481a804c190eaffaaefbfaf62f7fa6fafaae2a7aa66f7eef2f7baffffff62e7aaeaefaa62f7",
  "aa62a7ae62f7aa62b7abffffffefa7ea62a7ba6eefee6fe7eeeabfaaffffff73f7bb62a7afeaefbag144/b",
  "cf98cffffff54fdc414ff86d4ede4fffffff4fdd4ffffff3feba69ce98cffffff34a98fffffff14bb8dfff",
  "fff94a9c4ffffff5cefc45fedcfdcbb8c54edc615f99514f9fc1fe9f4effdcdcfddcfcffdcddfdfd7cfc5e",
  "5cffdefffd5d5ffffffefe7e7ffffffcfc7cdefc5c5cfc5c5cfd7cdffffffcfc5c5cfc5d5cfcfc5cfc5c5c",
  "fdfcdffc5c7dff5d5ffffffcfc5d5a8f9f88f9f8f40f98022ffa28089a044fde6f4ddd4ffffff22eba288c",
  "98844cfcc208984ffffff009b89ffffff8089c00089904ccfc4ffcdc4c89b8800898f11f9910089a800c99",
  "0a8f99fa8f99f71f19f209f9fffffff66f7fff0d19fffffff22f3bfa8df9fffffff2091ff31f19f20939ff",
  "fffffa091dff0919f6eg16/20919f31f19f2fb3bf31d1ffa8f99fffffffc8f9ff888f9faaabbfccfdfff8d",
  "99g19/c88b9ff8899f88899f889b9ffffffff889df88f99fcccfdfdfdddfc89b9f88899fddfddf8889bf88",
  "c99fa8f9a8ffffffc0f1a8ffffff8081a8c4f5eeg12/a2efaa8fcfa8e2a3aaa081ac808fa88093afffffff",
  "f081e8808fb8cccfeccfc5ecc89ba88081fa91f1b98081a880c1b8bbf9999b99fb53f19f139f939f91b157",
  "f5f7g18/9bd99953939f33919557d5d5139399ffffffff91d133b3b37ffff75fd5d5fbbbbb13919313f191",
  "1391b913d191a8f988a8998a71f191f08f82e4f5e464f5e6f0d190ffffff22e3a2ffffff60838822aff6ff",
  "fffff09389ffffffa081c02081906eefef7fd5d5ffffff64c5c631f1912081a820c1f0a8ff8888998a40f1",
  "806fefe68889a844f5e6g12/22e3f288c988ffffff208184008180f09389ffffff8889c8008190fccfc44f",
  "c5c4c89b880081f211f1910081a800cf90ffffff8899ca4ff1c0088fc28881e04cf5e6f8dfd0ffffff2ae3",
  "e288c9c84883c82881c42af3e2889bcfffffff8881c0088fd04ccfc4dfddddc89bc82aa3e2f9f1d10881e8",
  "ffffffeefdcfceddcf46f5cf46cfcfcecdef46f5eff6d5dfffffff66e7efcecdcf46c7cff6c5cf46c5cf46",
  "d7cfffffffc6c5cf46c5df4ecfcf4fc5cg14/7ffdf46cfefcecddfa8f98c88998e40f1840f8f86f0ffaf44",
  "f5e6f0d1f4ffffff22e3a6aaebae40838cf081840081840093fdffffff8081c4f081944ccfc44fc5c4c89b",
  "8c0f818611f195ffffff88c9fcfbfbaaf9b98afff180f1af82f1a1aff5f5e6f1f190fffffff3e3f2ffffff",
  "f1a388f1f184f1a180f1b389fffffff9a9c8f1a190fdefc4ffe5cff9bb88f5e5c6f3f3b3f1a1a8f1eff0g1",
  "44/affd9c889d9e40f594008f969195b5g18/22e7bf88cd9c4087fc20859f11959f00979dffffffc4c5d42",
  "2a7b64ccfd44fc5d4c89ffc0f859611f5950085bc44c5d4"]

/-- Packed bitset 2 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask2 : Nat := sunMask% [
  "fffbfbffbffbfbfffff7fff7g37/bbg14/bg13/3fbfffffbf3g14/bffbfbg11/7g16/bfbffff3fbg21/3ff",
  "f3g12/bbfbfbg14/bffb3ffffbffffffb3fff3fffff3g20/bg315/9g23/dffdffffdff3ffffff7ffff7fff",
  "fffffdfffbfbffffffff15fdffdffffffbffff3fff9fffffffdg12/9f9dffffffffdffdg160/dffffbfbff",
  "ffbffbg31/bfffbffdffffbfbffffdfffff9g10/bdg14/dffffffff9bf9g11/dg13/bffff9fdfffd5fffff",
  "fbff7g11/7fdg17/bg11/b9fffffbff7g23/7fffffdg13/99fffdg25/9fffddfffff7g10/ddfffff1dg23/",
  "bffffbg10/7g11/dfdfffdg17/d9g17/dg22/73ffff7ffffbg17/3ffffff33fffffbfffbffffffbbffffff",
  "fff33g12/7fff73ffff3g72/dffff7g17/7dg13/dffdffffffdf9ffdg12/dg35/dfdg10/bfbfbffbbfbfff",
  "9g33/bfffbfbf9g16/bffbfffff9g15/9fbfffffdfffffffbbffbffbffffffdfdg169/3ffffffbg10/7fff",
  "ffbfffbfffffff7fffffffffbfffffbfbbffffffffb7g16/bfffffbg31/7g191/5g10/7ffbffdg36/7fbff",
  "fffffffdg11/dbbg11/dfdg21/dffdffdg52/ddg20/dfdff7dg10/dg14/dfffdffdfdg24/77ffff7g29/7g",
  "42/7ffff7g36/7g19/dfffffffff7g10/77fffffffbffffffff77ffffbbg22/3fdfffffffffb1f9fffffbg",
  "20/bd9dg20/bg11/dbg23/dfbg20/d9bfffffbbffffbfffdg12/9g11/dg16/dfffffdfffffddg10/bg11/d",
  "5g16/d5g30/bffffffffdffbffddf9g10/5dfffdffffffdfffdffffffdd9fff9d9fffdg162/bfbffffddff",
  "f3fbffffbg16/bg11/3g41/3g37/dffffddg167/dg15/dfffffdfffbfffffffbfffbf9f9fffffffdg12/bf",
  "bg22/dfffdfffffff9fff9bfbffffffdg158/bffbffffffff73ffffffbfffffffff7ffffff3g11/3g17/bd",
  "9ffffffff3fbfffffffffbbfbg35/dg22/bg10/7g17/9g11/3g11/9bffdfbg12/bg10/9g11/dfffdffffff",
  "fdfffdfdg178/7ffdfffffff7g24/3fffff9ffdffffbfffbf9dffffdfff1ffffdffffffdffdf73g23/9fdd",
  "fffffffddg11/"]

/-- Packed bitset 3 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask3 : Nat := sunMask% [
  "fffffbg55/bg15/bg13/bfffffffff3g14/bffbfbg96/bffbbffffbg11/7fffff3g20/bg339/dfffffffdf",
  "ffffffff7ffff7ffffffffdg14/77g20/dfffffffdg15/dffffffffdffdg167/bg46/dg11/dfffff9g10/b",
  "g24/9bfbg36/dg22/7fdg36/bff7g23/7g19/99g33/dg17/ddfffff1g24/bg33/dg17/d9g17/dg58/33g16",
  "/bg29/bffff3g72/dffff7g18/dg13/dffdffffffdfdffdg12/dg35/dfdg12/bfbg43/bfffbfffdg19/bg2",
  "1/9fbfffffdfffffffbbffbg233/bg29/bg229/dg13/bg41/bfffffffffdg11/dfbg38/dffdg52/ddg25/7",
  "dg10/dg14/dg196/7fffffffbg38/bg12/3g28/bg23/bg38/bg21/bbfffffbbffffbg69/bg11/dg17/dg31",
  "/bg14/ddfdg10/7ffffdffffffdg10/dd9fffbd9g166/bg13/bg21/bg11/3g41/3g42/ddg167/dg15/dfff",
  "ffdg11/bfffbfdfffffffffdg12/bfbg34/9fff9bfbg168/bg26/7g18/7g40/bbfbg87/9g11/3g11/dbffd",
  "g14/bg10/bg11/dfffdfffffffdfffdg183/dg32/3fffffdffdffffbfffbffdffffdfff3g16/7g24/bfddf",
  "fffffffdg11/"]

/-- Packed bitset 4 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask4 : Nat := sunMask% [
  "fffbfbg56/bg30/bfffffffbg14/bffbg462/9g23/dg17/7ffff7g12/bg10/57g20/dfffffffdg12/bffdf",
  "fffffffdffdg160/dffffffbffffbg41/dffffffbffffdfffff9g26/dg11/dg30/9fdfffdg10/7g11/7g41",
  "/7g23/7g20/9g29/9fffdg17/dg31/bg51/dg52/bg24/3g17/bg10/73g17/3ffff3g72/dg22/7dg13/dffd",
  "ffffffdfdffdg12/dg35/dfdg12/bfbffbbfbfffbg37/bg45/dfbfffffdffffffffbffbfffffffffdfdg17",
  "6/bg44/bffbg32/bg234/7ffbg41/bg23/bg11/dg23/dffdffdg52/dg27/dg10/dg14/dfffdffdg62/7g47",
  "/7g77/7g17/7g29/3g11/bg29/bg23/bg38/bg22/bfffffbbg74/bg11/dg17/dg31/bffffffffdfffffddf",
  "dg15/dg17/df9fffbf9g173/ddfffffbg113/dffffddg167/dg37/bg24/bfbg26/dg12/bfbffffffdg310/",
  "bg53/bffdg14/bg26/dg11/dg183/dfffffff7g24/3fffffdffdffffbfffbffdffffdfff3g17/3g23/bfdd",
  "fffffffddg11/"]

/-- Packed bitset 5 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask5 : Nat := sunMask% [
  "g101/7g504/dfffffffdfffffffff7ffff7ffffffffdfffbfbffffffff37g11/bffff3fff9fffffffdg12/",
  "bfbdffffffffdffdg214/dffffffbffffdfffff9g10/bg24/9bf9g36/dg22/7fdg39/7g23/7fffffdg13/9",
  "dg33/dg17/ddfffff1g24/bg15/7g35/d9g17/dg51/7ffffff33g16/bg10/3g13/7fff73ffff3g72/dffff",
  "7g17/7dg16/dffffffdffffdg12/dg35/dg14/bg45/bfffbfffdg16/bffbfffff9g15/9fbfffffdfffffff",
  "bbffbfffffffffdfdg205/7g15/bg11/bg17/bfffffbg223/7g10/7fffffdg36/7fbg22/bbg11/dfdg24/d",
  "ffdg52/dg26/7dg25/dfffdffdfdg187/7fffffffbfffffffff7g28/bg11/b7fffffffbg20/bffdg20/bg3",
  "6/dfbg21/9bfffffbbffffbg16/bg11/dg29/dg10/bg11/dg17/d7g30/bffffffffdffffffdfdg10/7ffff",
  "dg17/dd9fffbd9g180/bg33/3g41/3g37/dffffddg167/dg15/dg17/bfffbfdfdg20/bfbg34/9fff9bfbg1",
  "65/bffbg33/3g11/7g19/dg20/bbfbg35/dg51/9g11/3g11/dbffdg14/bg10/bg15/dfffffffdfffdfdg18",
  "1/dg32/3fffffdffdffffffffbf9dffffdfffbg16/73g23/bfddfffffffddg11/"]

/-- Packed bitset 6 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask6 : Nat := sunMask% [
  "g157/7g64/7g22/7g336/dg23/dg17/7ffff7g23/75g53/dg217/dg11/dfffffdg69/dfdfffd5fffffffff",
  "7g11/7fdg39/7g23/7g19/ddg29/dfffdffffff7g10/ddfffff5g52/dfffffdg17/ddg41/7ffff7g29/77g",
  "51/7g72/dg22/7dg13/dffdffffffdfdffdg12/dg35/dfdg116/dg505/dg10/7g54/dg11/dg40/dg77/dff",
  "fffdg10/dg14/dg39/7g29/7g42/7ffff7g36/7g41/7g17/7g30/dg10/5g29/ddg195/dg46/ddfdg10/5ff",
  "ffdg10/dffffffddfffffddg173/dffff7g35/7g41/7g42/dg478/7g11/7g28/7g84/7g17/dg11/7g11/df",
  "ffdg25/dg11/dfffdfffffffdfffdg242/dfffdffffdffffffdg31/dg21/"]

/-- Packed bitset 7 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask7 : Nat := sunMask% [
  "fffbdffffbfbffffd0ffaffefffbg11/bf1g17/eff9bdfffefdfffffdcfffbf9g16/d9fffff6ffdfd7ffbf",
  "fafffffffffbddfffffdg444/bg17/9fffffdg10/0ffffff7ffff7ffffffdffff8bffffefffff45ffffdg3",
  "5/a7g10/bg159/b8fffdfdefffb98ffbfag11/eeffdb98g10/eeffff9bffdffdffab8cffcfceg22/b8ffdf",
  "fdffcg12/bg10/dffdfffb9g153/dfaedfffffffbfffdg10/effdfb8g10/aeffffef7fbfbd7fefacffffff",
  "7fffeg18/85fcffc5fcfeddfffa8g10/bbfffffd5fdfffbffbffffdfff7ff7fdbfaffabffbg10/d3f3ffff",
  "ff3feffafffbfaffffffbfebfeffe7f43f93g14/3ffff2ffcffcffdffdffffff7fa3ffffffff7ffffdbfdf",
  "ffbfffbg11/a2bfffbfffffffdfffeg15/eff69ffffedfff89ffefc4ffffdf9fbfa9g12/9ffff1dfefe4ff",
  "eff7fffff9ffffff9fff9bdg11/bffbffbfbbfeg12/bffbff7ff7fffff3fafffffffff7fbbffffag14/e7f",
  "e3ffbg14/bffffa7feffeffe7ffffbbfaffbfffbffbfbffffff3ff3fbg10/eeg10/eg10/7f6ffdfdcfffff",
  "fffe7e6ffffffffe7ffffc7c5ffe7c4g18/dff7fcdfcfe4dff7c5ffdfceffefeg10/7fddfffd7g10/affff",
  "7ffffffag10/7fffff7bbfffffffff7fbffffabfff7bbfff7bfffffeffff7eg16/7bbffffeg11/bbg22/bb",
  "g147/bffffffff5ffff5bg22/7g26/afffffffff3g23/5ffff7ffffffdfbbff7feffffffbfdffffff9ffbg",
  "14/dffffdg12/dg10/7ffffffffeg17/c7ffffffffdfdffdg12/dffffdffcffddfc7f7dfdffdffe7ffdg11",
  "/dfdg15/5fffcfffffefdfffffdfffeg13/7fefffffffff7fdfcg17/eg13/5fffdf7fefefffcfcfdfdfcg1",
  "3/5fffffdfdfdfffffffbffb9ffff39g13/7ffffffff3ffffffff3ff3bfbfffbfffffff3f93g29/79g22/3",
  "ffbffb9fffffff3fdbffbffb9g10/bffffafbg16/bbg21/ab9fffabbfffffdfbffb9g17/bg11/dfffff9ff",
  "fafffffffdfffffffbffbbfbffbffffffffdffbacffffffdffbffdfffeg17/bg10/baebffbacffffecdfff",
  "eg13/dfffbcdfffecdfffeddffbeefffbff9ffbffdffffdffffbfbffb9fff9bff5ff39fbfbffbfffbff7ff",
  "7f7g18/bfffbf5f9bdf3fd79fffd7d79f9b99g12/3ff7f37ffff75fdfd5fffffffff3bffffbb9ffffff1fd",
  "393fffbdfffdfcefff3d5g20/dfd4fffffffffbg10/cfccg14/93eg16/7d4ffffffffd7d5fffffffff7eff",
  "ffbddfff7fdg10/cfffffeeffffccffefefdfffff7ff7e6g12/7ff7f6dg19/c7d4ffdfcdg12/5fffdfffcf",
  "f47fe7efdfffdfffe7ffdfffdd5fdfff5fdfdg12/edff3ffbfbffadfffff5ff7ffffdff0ffffffbfe3f2g1",
  "2/3f8bf4fffff69f9bg14/1ffff45fcff6ffdfffff9ff87ff3ffffffff5fd7fdg10/dfffffef5ff7dg13/7",
  "ff7efffd7dfffffff7ff7efffffffdfd7cfffffefffffcfdfdfcg19/5fdfefdfd7g20/5fdfffdfdg150/bb",
  "fffbb9ffff395ffbfbg12/7fff39dfffffffff3g10/bb9dfff7d7fff7d7ffb3dg17/9dfffff5fff7dfffbb",
  "ddfffffffffbbg165/bffe7ff7d4bfeffe9g23/3fe7ff9fffdeffffffbf87dfffd7df3fb7ddg12/3ff7fed",
  "fdff57fe7ffdf9ffcffffff9fffddffffff5ff7df"]

/-- Packed bitset 8 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask8 : Nat := sunMask% [
  "fffbfffffffbffffdfffbg43/dfffffdffffffdfffffdg17/bg14/bffbfffffffffbfdg450/bg23/dg17/7",
  "ffff7ffffffdfffffbg10/57g40/bg11/bg159/bbfffdffffffb9fffbfbg36/bffdffffffb9fffdg32/dg3",
  "4/bg153/dfffdg25/dg13/bfffffffffbffdffffbg30/bg12/dffffdg10/bbfffffddfdg15/7g10/bg24/3",
  "g10/bffffffbg10/73g17/3ffff3g30/7fffffbfffffbg15/b7g12/dg22/79fffffffff9fffffddffffffd",
  "ffffdg12/9ffff3dg16/9ffffffbfffbfdg14/bffffbbg43/bfffffbg41/bg14/bffbffbffffffbfbfffff",
  "ffffbfbg166/bg17/bg12/bffffbbffffbbg34/bbg40/bbg147/bffffffff7g55/bfffffffff7g23/5g11/",
  "dffbg11/bg11/bg14/dffffdg50/dg27/dg17/dg11/dg29/5fffdg31/7g11/7fdfdg37/7g11/dfdg15/5ff",
  "fffdfdfdg31/7g17/7fffbfbfffbg67/bfffbfffffff3fdfffbffbbg10/bg23/bbg21/bbbfffbg31/bg21/",
  "bg15/bffbbffffbffffffffdffffdg12/dg21/bg10/bfffffbbdfffffddg23/dffffdffffffdg11/bffbg1",
  "2/bfffffffffbfff5fff9fffbffbg11/7g18/bfffbf5fdfdfbfdf9fffdff79f9fd9g12/3ffff37ffff7g16",
  "/bg13/1fff93fffbffffdffffffbf7g113/dg171/bg37/3g24/bfbg21/7ffff7g24/7g23/5fffdg13/7fff",
  "ffffdfffffffff7g11/dfdfdg13/dfdfdg19/5g31/dfffdfdg155/bfffffff9dffbfbg39/bffdg14/bfdg1",
  "7/9ffffffdg11/dg10/bg169/7ffff5g30/3fffff9g11/bf9fffffdfff7g17/3fffffdffff5ffffffdf9g1",
  "4/dffffff5fffff"]

/-- Packed bitset 9 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask9 : Nat := sunMask% [
  "fffbfffffbfbfffff5fffffffffbg11/bf5g22/dfffffdffffffcg29/effdfd7fffffbfffffffffbddg468",
  "/bg52/dg41/bg11/bg454/aedfffffffbg19/bg11/bfffffffffbfbg42/edfcffddffffdg10/bbg15/bfff",
  "fdfff7ff7ffffbffag15/3ffffffff3feffffffffbffffffbffbfffffff6g18/3g10/effdfffffffff7fb3",
  "ffffffff7fffffbfdfffbg16/eg12/dg19/eff6dfffffffff8fffffddg24/dfffffdfeff4ffeffffffff9f",
  "fffff9fff9g13/bffbfffffbfeg18/7ffffffff3g11/7fbbffffbg15/7feg24/7feffeffe7fffffffbffff",
  "ffbffbfbg22/eg11/eg10/7ffffffddg21/7ffffd7d5fff7fdg18/dfffffdfcfffdff7d5ffdfdfffffeg10",
  "/7g18/effff7ffffffeg10/7fffff7g11/7g11/7g236/5fffffbg22/7g26/bg33/5ffff7g48/dffffdg23/",
  "7g54/dg11/dfdff7g12/dg29/5fffffffffefdfffffffffeg25/7fdg39/7fefffffcfcfdfdfdg13/7fffff",
  "ffdg33/7g17/7g17/7g33/dg29/dfffffff7fdg67/dg47/dfffffdg28/bffffffffdffffcfffffffffbffd",
  "g32/bag12/cg22/bffffffedfffefdffbfffffbffbffbg14/bg11/5fffffbffffbg30/bfffff7fdfdfffff",
  "dffffff7g18/3g13/dfd5g16/bg16/bffffdfceg28/ddg20/dfcdg33/7dfffffffffd7d5fffffffff7efff",
  "fffdfff7g12/efffffeeffffffffefefdffffffff7g14/7ff7feg21/7g20/dfffdfffcffe7fe7efdfffdg1",
  "3/7fffff7fdfdg12/eg11/afffffffff7fffffffdfffffffffbfag15/bf5fffff6g41/9fff3g32/5ff7g14",
  "/7ff7g29/7g38/5fdfffdfd7g20/7fffffffdg155/bb9ffffff5ffbfbg16/39dfffffffff3g10/bb9dfff7",
  "f7fffff7g22/9ffffff5ffffffffbbddg176/bffffffff5ffffff9g23/3fffff9fffdfffffffbfbg27/3ff",
  "fffdfdff57fffffff9ffdffffff9fffddffffff7fffdf"]

/-- Packed bitset 10 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask10 : Nat := sunMask% [
  "g17/6g23/5g17/effffdg11/dcg29/eg22/ddg450/bg23/dg10/bffffff7ffff7ffffffdg16/5g41/b7g10",
  "/bg164/dfdffffffeg40/9bffdfffffbbdfffcfcg23/baffdffdg26/dffdg158/dfbg41/bfffffff7fbg39",
  "/5fdfffffffffdfffbg11/bg25/7g28/3ffffff3feffffffffbffffffbg10/4g18/3ffffafffffcg12/7g1",
  "1/7ffffdbfffffbg15/a6g12/dg19/eff69ffffedfff89ffffddg24/9ffff3dfeff5g11/9ffffffbfffbfd",
  "g11/bffbffbfbbg20/7ffffffff3fbfffffffff7fbbffffbg14/eg21/bffffb7feg11/bffbffbfffbffbfb",
  "ffffff3ff3fbg154/eg47/eg17/eg214/bffffffff7g28/7g26/bg33/5ffff7ffffffffbbff7ffffffffbf",
  "dffffffbffbg43/7g26/dg27/dg10/dg18/dg11/dg17/7fffeg43/7fdg37/df7fefffffffffdfdfdg13/5f",
  "ffffffdfffffffffbffb9ffff3bg13/7ffffffffbffffffff7ff3bfbfffbfffffffbf9bg29/7dg22/3ffff",
  "fbbfffffff3fdbg64/eg81/bffbg12/eeg12/dfffeg28/bfefffbfdffffecg22/befffffeffffffdffffff",
  "ffbffbffbg22/bfff7g41/bfffbf7f9fffffdfdfffdfd7g18/3ffff3g36/9fdffbfffbffffdg29/dff5fff",
  "ffffffbg71/7effffbfdg186/dfffffffdff5g26/9bfdfffffeg18/5ffff65fdff6ffffffff9ffd7ff3fff",
  "fffff5ffffdg16/effff7g14/7ff7ffffd7ffffffff7ff7eg10/7eg11/cg25/5g29/5g163/bf9ffff7bg22",
  "/79dfffffffff7g10/bf9dg10/d7g22/9ffffff5g11/dg10/bg169/7ffff7g30/3fe7ff9g11/bfbfffffd7",
  "g20/3ff7fedfdff5ffffffdf9ffdg11/dffffff5ff7ff"]

/-- Packed bitset 11 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask11 : Nat := sunMask% [
  "fffbfffffffbfffffbfffffefffbg31/effffdfffffdffffffdfffffdg17/bg17/ag11/dfffffdg462/9ff",
  "fffdg17/7ffff7ffffffdffffbfffffeffffffdg40/a7g10/bg454/efdfffffffbg14/effdfbg11/bfffff",
  "efffbfbfffefaeg10/eg18/bg12/dfffecg10/bbfffffddfdg15/7g10/abg23/3feffffffffaffffffbfef",
  "fefffff6g18/3ffff3g18/7fefffffffff7fffffbg21/a2ffffbfffffffdg22/7dffffeffff8fffefdcg24",
  "/dffff7g17/9g10/bbg12/bffbffffbbfeg12/bffbg25/bfffffeg36/bffffbg15/bfaffbfffbffffbffff",
  "ffbffbfbg159/7g17/7g17/7fbfffffbfff7fbfff7g29/7g19/bg180/7ffff7g50/bg69/dg17/dffffdg12",
  "/dg37/c7g26/dg25/efffdg29/5fffefffffefdg23/7fefffffffff7fdfcg17/eg31/dfffcg13/5fffffdg",
  "15/bg41/bg87/dfffbffbg11/bg23/bbg22/bbg35/bg37/bffbbffffbffffffffdffbacfffffffffbffdg2",
  "1/bg10/bafffffecfffffcg18/dg17/dfffeefffbff9fffffdffffdffffbfffffffffdbff7ff7bffffffbf",
  "ffbfffff7f7g24/5fdbdfffff9ffff7f7dfdfddg12/3ff7f3g21/bbffffffdffffffdfffdffffbffffdfce",
  "g28/dg58/7f7g21/7fffffffdfffffdg165/bfffffffag29/ag15/bfeg51/bg30/ef5g17/7fffffffdffff",
  "fffff7ff7efffffffdfd7cfffffefffffffdfdfcg49/5fdfffdfdg155/bf9fffffbfffbfbg17/9g21/bffd",
  "ffffdg11/dg17/9g17/ddg10/bg165/bfff7ffff5ffffff9g23/3g17/bf9fdg11/ddg12/3g34/dffffff5f",
  "ffdf"]

/-- Packed bitset 12 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask12 : Nat := sunMask% [
  "fffffffdfdfffffdd7g23/5g16/dffddfdfffdddffffdddg13/7fffff5fdd7g27/dfdf7g448/dfdg21/dff",
  "fffffdfb9ffffff7ffff7ffffffdfdfffbfbfbf5fdff5g12/bffff3g24/bf9fbbbfffbb5fdg161/dddffff",
  "ddg16/dg21/bff9bffdffffff99fffdddg14/bfbfbfffbbbffdffdfffffffffb99g14/dffdfbffbffffffb",
  "dfdfffdffff1g17/7fdfffdffffffb7ffff9bg21/7g18/d7fff7ffdffdg13/9dffbf9g10/d1dff3fffffff",
  "dddffdff9bg13/ddfffff1dg12/bbfffffff53bbfffffbbg20/7fbfffff9bg13/d9ffbffffffffbfbbffdd",
  "dff51d9bffbfffbffffff7g28/3ffffff33fffffbfffbffffffbg10/5g13/7fff737fff3fffff5g24/7fff",
  "fdbbffffbg15/b3g12/dffff7g17/79fffffdfffb9fffffddg17/bffff39fffb3g17/9ffffffbfffbfdg14",
  "/bbg10/999g13/5fdf7g13/7ffb3g41/7fdf9bbfffff5ffffffffbffbfdfffffdf9f9fffffff5f993g161/",
  "bg13/7fffffbffbbfffffff7ffbfffffbbffffbbg29/bf7ffbbg25/bg14/bbg156/7g24/7fff7g26/bdg20",
  "/b7fbg20/dfbbfffffdff9ff9fdffffff3ff9f7fffffffffdffdffdfdg50/dffddfddg19/7dg10/dffffff",
  "dfffffffddffdffdg20/dfdfdf5ffbdg43/7fdfffff99g20/bffbff77fddffddfffffffffdfdb9ff99d9fb",
  "ffbbf55ddffbdd99g10/ddg19/77fffffffbbfffffff77fbbfb9ff9fffffffff99g20/b3fffffffbbg19/b",
  "ffd9fbbffbfffffff31dbffbffbbg32/9fb9g20/9bb9fffbbbg20/bfbfffffdbffdg16/bfbdfffffdfffdf",
  "dffbff9bfbg11/dffffdg12/d5g29/7ffffffffbddffffdg13/7ffffd5g16/ddffffbdffffbdg11/5ffbg1",
  "3/5fff9g18/7g18/9fff9b7fdfffbfdffd7fdfd7g18/3ffffbfffff7g16/9b9fffbbffffff1fdf93fffbff",
  "fdddff7ff9f1g13/dfdfff5dff1ffffff73fbf3g37/3fbf7g31/9f9f9ffddg167/dg15/dffffffdff5ffff",
  "fffbfff7f9f9g14/7g22/73ffff7fddff5fffffff99ffdbbg10/7ddg298/bfbbffffdfffff99g20/9fb95f",
  "ffffffbfbfffffffff1bb9dfffdfffffdd7g13/bfbfffff997fdfff5fffffffdfffdfdfffffbffbfffffff",
  "f1fff7g144/bfffbfffffff7ffdb5g30/3fffbf9ffdbf7fffffbf9fbf5fddg19/73fffbfffdff5ffffffdf",
  "9ffdbfddbffffdbf5fffff5ffdff"]

/-- Packed bitset 13 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask13 : Nat := sunMask% [
  "g17/7g83/7g504/dg10/bffffff7ffff7g12/bg10/5g12/bffffbg24/bg10/b5g210/bfffbg31/bfbg23/b",
  "f9g36/dffff7g19/dg10/b7ffffdbg21/7g23/7fffffdg13/9fffff9g28/dg17/ddfffff1g76/d9g17/dg2",
  "2/7g28/3ffffff33fffffbfffbg17/7g18/3ffffbfffff5g24/7g11/bg16/7g12/dg22/79g16/dg18/bfff",
  "ff9ffff7g24/bfffffdg26/9g37/3g45/9fbfffff5g11/bfffffffff9f9g197/bfffffff7fffffffffbg41",
  "/bg25/bg172/7g24/7fff7g48/bffbg20/dg11/9ff9fdg24/dffdg80/dg29/dffdg26/7g83/7g35/77g40/",
  "77fffffffbffffffff77ffffbg35/bffffffffbg20/bffdg20/bg36/dfbg29/bg21/bfbfffffffffdg29/d",
  "g22/dg17/d7g39/dg24/dg17/ddg11/dg28/5g41/9g11/bffffdfffff7g18/3ffffbg24/9ffffbg27/bg17",
  "/dg15/3g41/bg35/bf9g173/dg15/dg23/9f9g57/9ffffbg11/7g300/bg35/9fbf7fffffffffbg25/7g13/",
  "bfbg21/dfffdfdfffffbg172/7ffdf7g30/3fffff9ffdffffffffbg29/3g26/dffffffff5g11/"]

/-- Packed bitset 14 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask14 : Nat := sunMask% [
  "fffffffdfdfffffff7g43/ddg12/dddg19/5fdd7g27/dfdf7g448/dg23/dg10/9ffffff7ffff7g23/5g53/",
  "bg164/ddg23/dg21/bff9bffdffffff9g29/bbbffdffdg26/dffdg166/bg13/dffffff9g14/bffffffffbb",
  "g51/d9ffbffffffffbffbffdffff57dffffbg10/7g28/bffffff33fffffbfffbffffffbg10/5g18/37fffb",
  "fffffdg24/7ffffdbbffffbg15/b3g12/dg22/79fffffffffb9fffffdg24/9ffff3g17/9ffffffbfffbfdg",
  "42/5fdg15/7fffbg43/dfbfbfffff5ffffffffbffbfffffffdf9f9fffffff5f9f3g193/7g250/7g55/bdg4",
  "6/bbffffffffdff9fdg21/dg58/dg27/dg10/dg18/dffdg26/7g49/dfffffddg26/7ffddffddfffffffffd",
  "fdfdg13/5dfdfffdddg12/dg19/77fffffffbffffffff77fbbfbfff9fffffffffb9g29/bbg25/bbffbffff",
  "fff31fbg39/9fb9g20/9ff9ffffbg29/dbffdg25/dfffdfdffbff9bg31/ddg39/dfffffdg36/ddg11/dg11",
  "/dg16/7g41/bfffbfffdfffffdffdffdfd7g18/3ffffbg36/9fdf9bg31/dfffffffff9fffffffbfbg75/df",
  "bf9g187/dg23/bf9g38/7ffffffddg10/bbffffbg10/7g308/dfffffbg21/9fb9dfffffffffbfffffffff9",
  "ff9dfffdfffffdd7g22/9ffdfff5fffffffdfffdfffffffbffbffffffff3fff7g144/bfffbfffffff7fffb",
  "7g30/3fffbfbffdbfffffffbfbfffffddg20/3fffbfffdff5ffffffdf9ffdg10/bf5fffff5ffdff"]

/-- Packed bitset 15 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask15 : Nat := sunMask% [
  "g17/7g83/7g515/9ffffff7ffff7g18/7ffff5g12/bffffbg29/bbffffb7g188/dg21/bfffbg31/bffffff",
  "fbfbfffffdfffffffffbfdg17/dfbg21/3g19/dfffdffffffb7ffffbbg21/7g18/dg10/dg13/bfffbg13/1",
  "g41/9g13/bg39/7fffffff9g15/9g17/dfdfffff9g43/bffffff33fffffffffbg17/5g18/3ffffbfffff5g",
  "24/7fffffbbffffbg16/7g12/dg22/7bg17/dg17/bfffff9ffff7g24/bfffffdg26/bfbg13/7g17/7fffbg",
  "45/9fbfffff5g21/bfffffffffdfbfbg193/7g250/7g56/dg20/bg35/9ff9fdg83/ddffdg20/dg29/dffdg",
  "26/7ffbg53/9g26/7ffdfffdg10/dffbfffbg10/55ffffbdf9g32/77fffffffbffffffff77fbffbg71/bbg",
  "10/3g104/dfffdg25/dfffdfdfffffdg32/d7g59/7g23/dg11/dg28/7g41/bg16/d7ffff7g23/bg23/b9ff",
  "ffbffffffbffffbg31/dfffffffffbfffffff3fbg39/3g37/bf9g211/bf9g14/7g23/7ffffffdg11/bg16/",
  "7g599/7ffff7g30/3fffffbffdg14/5ffdg20/3g10/5ffffffdg17/5fffff5ffdff"]

/-- Packed bitset 16 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask16 : Nat := sunMask% [
  "fffffffffdfffffdd7g44/dfdffffddfffffddg21/dg29/dfdg450/dg23/dfffffffffbbffffff7ffff7ff",
  "ffffdfffffbfffbffffff5g12/bffffbg24/bfffbg171/ddfffffddg16/dg25/bffdffffff9dg22/bfbg54",
  "/dfdfffdffff5g17/7g12/bg28/7g29/dg44/dfffdg17/dfffffffdg13/bfffffffdfbfffffffbg43/dfff",
  "bg37/7g28/3ffffff3g10/bffffffbg10/7g17/73ffff3fffffdg24/7ffffdffffffbg15/b7g12/dffff7g",
  "17/79fffffffffbffffffdg18/bffffb9ffff3g17/9g12/dg14/bbg10/99dg34/bbg45/bbbfffffdffffff",
  "ffbffbfffffffffdfdg196/bbg10/bfffffbbffffbbg29/bffffbbg198/7g28/7g26/bdg20/bffbg20/dfb",
  "bg11/dfdg21/dffdffdfdg50/dg26/7dg17/dg11/dffdg26/7g83/7g35/7g20/dg20/7ffffffffbfffffff",
  "f7ffbffbg35/bffffffffbg20/bg23/bffbbg34/bbg21/bbffffbbbg29/bg19/bfbg21/bg11/dffffdg12/",
  "dg39/bdfffffdg18/dg17/dfffffbg35/5fff9g18/7g18/bfffbfffdfffbfdffdffdfd7g18/3ffffbfffff",
  "7g16/bg22/bg11/bg22/dg90/dffffddg167/dg22/dff7g11/7fff9g49/5g11/dbg11/7g308/dfffffdbg4",
  "5/bffdfffdffffffd7g22/9ffffff5g11/dg180/7ffdb5g30/3fffbf9ffdbfffffffbf9fbfffdg20/73fff",
  "bg31/5g11/"]

/-- Packed bitset 17 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask17 : Nat := sunMask% [
  "fffbfbfffffbffffdffffffafffbfffffffeg20/cffcffffdfffffddffffd8fffffdfffffffffbfffffffb",
  "fffffefffffffffbfaffffdffffffdfffbg14/bfbf9b7ff38f7fbfb7bff3ag30/9ffffcdffb7f5ffef893f",
  "ff99g16/b37fefedg10/dfffa7fffff7ff7ff3bfffff9bg294/9fffbg13/9fffff5ffff7g12/7ff7f7ffff",
  "afdff3abbfffbeffffe25g11/dff7fffff7ff5g14/baaffffff7ff7f7g10/b3g147/bafffffdefffb9fffb",
  "faag10/eeg16/eefffff9ffdbffffab9cffcfcaff9g25/ddg10/ecg11/dfffbfffffbbbffffff9fdfff5ff",
  "fff7ffff7g11/7ffdfffffffffbfffffffdffdg17/7g18/7ffff7g18/3f9fffdffffdffffff7fdg13/efdf",
  "ffffffbff7dfffafdfffeeffdg13/bbffffffffbfbdffafb6g10/efffffffdfffffdffff3fffffeffffffd",
  "fffecg16/bdffdfbbfffffbfffffe7fffff7ffff2bg10/6g12/3fefffffefffffffffbfeffeffffffbg17/",
  "3ffff3ffeffeg12/7feg15/bg21/af7fffbfffffbf5fffeg18/3dfcf9affff8f7fcff4ffffaf5fdfcdffff",
  "ffdfffffdfffffdfefeg19/7ffff75fdffdffffffbffbafbfbbfafffbafffffffbffbafffffeg17/bbffff",
  "feg14/efaabfffbg13/bfffbbffeffefffffffffbeabfbg15/bffbbbg152/bfaffff7ff7fafaeffffbf7ff",
  "7feffffbfffffff7ff7aaffffaafff7ab7fb7ffffffff7fffeg10/7fffff7bb7fefeeg10/aaffffff7ff7f",
  "fffffbfffffbbg168/dg23/7ffbf7fffffdffffff7g11/7g14/bffffffff5ffffdfffffffffbg14/7fffff",
  "5ffbf7g12/dg37/eg17/c7g20/dff7ffdg25/cfffdffff5ffffffffdg15/5fffcf7fffefdfffeg19/7fefe",
  "fffffff7fdfcf7fcfdfffffff7fffefffffffdfffff7fffff7fefefffffffdfffefffffffdfffff5fffffd",
  "fffdg11/dfffffffffbfbg31/bfffbg17/9fbfdfbfffffffbg29/bf9g15/bfdfffbffbbg10/bg23/bbg22/",
  "bbg11/bg19/bfffbg23/bfffffffbffbbfbffbbffffbbfffffffdff7eg10/3afdg21/aaffefaaffb3abbfa",
  "3bcffffe8df9fag10/bffdffffbdfefecffffffdfffe89f8fffdff7ff9ff3fddfdbbbg147/bbfffdfcefff",
  "3bg23/9g11/b7g45/7f7ffefeg15/c7dffff7f5ffdbbdffd3f7g159/bffffffeabffbefffffeeg12/bfeff",
  "ag12/bfabfeffffeaffffeg23/eeg10/efbfag27/dfffcf5fffdf7fffffdfffef7fffffffdfdfffffff7ff",
  "7ffdfdfffdfd7cfffffffffdfcfdfdfcg19/7fffeg25/5fdfffdfdg155/bf9bffff9fffbfbfffffbg11/9g",
  "12/bffffffffbff9ffff9fffff9bffbfdg17/9bffffddg10/ddg174/dfbfdf7ff7dffffff79g23/3ff7g10",
  "/b7ffbff7dfffdfdf5fffddffffffdfffff3ff7ffdffffdffffffdfffff1fd7fffff7f57ff7ff5fd7df"]

/-- Packed bitset 18 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask18 : Nat := sunMask% [
  "g162/7ffff7g54/7g22/7g336/dg23/dg47/5g268/dffdfffffffdfffdfdfffdg69/dfdfffdg10/7g11/7g",
  "41/7g23/7g20/dg33/dg17/dfffffffdg51/dg23/dg41/7fffff7ffff7g72/7ffff7g72/dg23/dg13/dff7",
  "ffffffdfdfddg48/dfdg327/7g35/7g11/7g275/7g11/7g77/dg77/dfffffdg25/dg33/5fffdf7g47/7fff",
  "dg19/dfffff7g17/dg109/dg41/dg195/dg40/dfffffddfdg15/dg17/dg17/dg163/dg125/dg303/dfffff",
  "5fffdg13/7fffffffdg21/dfdfdg11/dfdfdfdg221/dg48/dffffdfffffdfffffdg17/dg18/dg174/dg71/",
  "dffffdffffffdg29/dfdg21/"]

/-- Packed bitset 19 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask19 : Nat := sunMask% [
  "fffbfffffffbg15/bg28/dfffffffdfffffdffffffdfffffdg17/bg17/bg11/dfffbg16/bfff7ff7ff7fff",
  "ffbg44/7ffffefff3g44/7ffffffff7ff7g320/9fffff5ffff7g12/7ff7f7ffffffdffbfbbffffefffffe5",
  "g38/bfag23/7g444/dfffffffbff7ffffffdfffffffdg13/bbffffffffbffdffbfb7g29/bg12/dffffdg16",
  "/bdffdg15/7fffff7ffff2bg23/3fefffffefffffffffbfeffeffffffbg17/3ffff3g18/7feg15/bg21/ef",
  "7g11/5g22/7dfcfdaffff8f7fcff4ffffff5fdfcdg48/7fdfffffffffbffbafffbbfag12/bffbffffffeg1",
  "7/bbfffffeg18/bfffbg13/bfffbbg15/beabfbg15/bffbbg153/bffffff7ff7faffeffffff7ff7feg12/7",
  "ff7fafffffbfffffb7fbg30/7g19/ag246/7g59/5ffff7g12/dg37/eg17/e7g26/dg25/efffdg13/dg15/5",
  "fffcf7fffffdg23/7g15/cg17/eg31/dfffeg19/dg15/dfffffffffbg33/bg23/bfffbg37/bfbg15/bfdff",
  "fbffbbg34/bbg22/bbg35/bg23/bg10/bffbffbbffffbg23/bffdg21/abffffeffffbabfffffcfffffcg18",
  "/dffffbg12/dfffe8bfffffdfffff9ffbfdffffbg148/bbfffdfcefff7g24/9g58/7f7g21/7fffffffdffd",
  "fbdfff7f7g298/ef5fffdf7g11/7fffffffdfdg10/7ffffffffdfdfcfffffffffdfffdfdfcg49/7fffffdf",
  "dg155/bf9fffffdfffbg19/9g21/bffdffff9fffffffffbfdg17/9g17/ddg176/bfff7fffdffffff7dg23/",
  "3g21/dfffdfff7fffddg12/3g23/3g10/dffffffdfffdf"]

/-- Packed bitset 20 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask20 : Nat := sunMask% [
  "fffbfffffffbffffdg10/bg36/dfffffdffffffdfffffdg17/bg17/bg11/dg450/9g23/dg17/7ffff7ffff",
  "bfffffffbfffbffffff75g23/5g14/bbbg183/b9fffbfbg36/bffdffffffb9fffdfdfff9g26/dg192/dfff",
  "ffffbfffffffffdfffffffdg13/bfffffffffbfffffffbg43/dg41/7fffff7ffffbbg23/3g17/bg11/bg17",
  "/3ffff3g58/bfffffbfffffffdg22/7dffffbffff9fffdff5ffffffdfdfddg12/dfffffdg29/dfdg12/bbf",
  "ffbbfbfffbbg35/bbg28/bg17/bbg17/bffbg185/bfbg17/bg11/bfffffbbffffbbffbg31/bbg234/7g29/",
  "7g14/bffffffff5g14/bg38/dg55/dg27/dg25/dfffdg29/5fffdf7g29/7g11/7fffdg31/7fffff7g11/dg",
  "17/5g65/bg23/bg11/bg29/bf9g21/bffbbg10/bg23/bbg22/bg36/bg23/bg31/dg17/dg21/bfffffffffb",
  "fbfffffbdfffffddfdg15/dfffffdffffdffffffdfffffbfbg168/bffffdffffffbg24/dg81/dfdfffffff",
  "ffdg168/bffffffffbffbg25/bg66/bfbg27/dfffff5fffdg13/7fffffffdfdg19/dfdfdg11/dfdfdfdg19",
  "/7g29/5fdg161/bfffffff9fffffbg39/bffdffff9fffffdfffbfdg17/9ffffffdg11/dg180/7g10/7bg23",
  "/3g13/bfffbfffffffdfff7ffffdg12/3fffffdg11/dfffffbfdffffffffd7g11/"]

/-- Packed bitset 21 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask21 : Nat := sunMask% [
  "g70/ddfffffdfffffdg40/dffffffdg22/dffff7dffffff7g40/ddfff7f5ffefff7fffddg17/7g16/dfffe",
  "g12/7g320/dfffffdg40/efffffe5g40/effffff7ff7g458/dg10/7ffffffdfffffffdg26/dfffff7g24/d",
  "g17/dffffdg17/dg18/7g10/7g11/eg32/effeg24/7ffff7g20/eg51/dg23/dfffdeffffff7fcff7ffffff",
  "5fdfddg48/dfdffdg329/eg30/7g59/7g185/dg41/7g11/7g77/dg56/7g26/dg25/dfffdffffdg24/7g53/",
  "7fffdfffffff7g47/dg97/dg41/dg195/dg28/effffffffeffcfffffcdfdg15/dg29/dfffffdffffdg158/",
  "dffffff7g24/dg81/cfdffff7ffffdg307/dfdfffdg21/dfdg19/dfdfdfffffffffdfffdfdfdg221/dg48/",
  "dffffdg11/dg17/dg17/ddg178/dfffffdfffffffdg45/dfffffffdfffddg36/dfdffffffffdg12/"]

/-- Packed bitset 22 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask22 : Nat := sunMask% [
  "ffffffffb88bffffffff9f89ff888bff0f09ff3915ff0801ff9841ff1ff1ff8889ff0bf9fffc01fff80fff",
  "3911fffef3ffffffff0ffffffb33ffe889ff6e67ffcf89ffffffff5911g152/baa3ffffffff8f89ff888bf",
  "f888ffffdd5ff8c91ff98a1ff9fd5ff8fa9ff89f3fffc81ff8981fff889fffaf3ffcc8fff88f1ff8a81ff8",
  "f89ffefe7ffffa9ffa985g12/9f151fffffff1f5f11ffffffff55191ff5155f1d11ffffff1f1f51bfffb91",
  "f15f11ff511ff15111f3511fff7f33f373fff77f71f9711ff9d997ff7f7ffdf9b5fbd111f5511g18/3ffff",
  "f2f60ff3f21ffffffff7f3fff2fb0ffffffffafaaff2f23g10/a0ffff33ffaff2ffff64ff2f22ff2f23ffb",
  "fb9ff6f66ffffffff6ff9ff3f73g10/5447ffffff6f6f456f444f7f444d7f75756f45476ff645ff5f55efc",
  "ccd6f55f5ffffffff54456f644feffeffffcccf6f4ff56f6645efcccdffeeefefcfedefedcdff55f5fffff",
  "fcfd567ffffff4f4f454f444f5f445d5f75554f44454ff4c5g12/5f6df54ff645ffc4457f7557effef7ffc",
  "ccf4f44f5ffffffcfcfed6f6667cfcffd4fefc55f55f5ffffff9ffffbffffff5ffff11ffffb1ffff95ffff",
  "55ffff11ffff11ffff9bffff99ffff91ffff1fffff19ffff1bffff31fffff1ffff5fffff39ffff97ffff79",
  "ffff95ffff19ffff1ffffffcf5647ffffff1f1f112f622bff445d1f3f154f00010f90019f1f51ff88898f0",
  "9f1ffffffff444f0f700faff2f71f0f8f0f00f10f0201cfcccdef666f8fcf9g19/cf5447ffffff4f1f411f",
  "915b1f40491f31554ff0491fffc95f1f51af88cbaf2bf38ff443ff55552f2f63aff2f71f444f9f19f16f46",
  "459f8cc96f66678fcff96fab635f5f55g18/8f0f01g12/bf3315cf20018f9001df5f57af888f8f01f1cffc",
  "21ff88ffffffffaff2ff9f042f8f00f18f0f018f9889ff666f8fcf89cfad419f5191ffffff8f90f7ffffff",
  "ff0f019f020b1f04091fff55ff00090f90499f1f51afa8891f11f11ff401fff0010f20f1aff2f3ff040f0f",
  "00f12f22238f8c89efeeefffcf894fa901g12/affaabffffffffcf8bafce8bffd9f9ffffffdfd9fbaffaab",
  "9fffffafc9898ff9f9cffccdffc8898fec89effafb9fcc8f8fc8f98fca8d8fcf8befeeefcfcfcdcffdcd9f",
  "df99ffffffdf5d57ffffff5f5f55ffffff5fdd5d5f7d55ff5d55ffffff5fdf55fffddd5f7ff75ffd75ff5d",
  "555f7d55fffff75f5f5f7f7ff75f5f55dfddfdff7f77dfdfdddffd555f5d55ffffffff135fffffff8f8fcb",
  "cf44ffffffff1f315f5f00570f904b1fff53aff8cb0f09ff8fff43ff08434f6447bff7f31f044f2f10f32f",
  "2367ff88cb6f666f8fcfcbffadfb1f5153g18/1fff150f0fff5f0f0d3fbf354fff054fdf057f7f77ffffff",
  "0f0ff50fff05ff0f250f2f05ffffff3f3f2f5f4ff70f8f15ffbf9d7f6f678fdfff4faf05g12/cfdc47ffff",
  "ff4f4f45ff464f5f444d7f75555f55554fff457f7f77efcccfffefff5ff555ffccdd6f6445effeffff444f",
  "4f44fd4f4f45dfdddd6f6767ffffffcfedff5f5555ffffff8f1003ffffff0f8f098ff08bff00091f31154f",
  "0f018f98891f1f51efccfdffffff2ff663ff88890f2001aff2ffff0f0f4f44f50f06018f8889ff6667efef",
  "fb5ff9111f5511g150/cffcc7ffffff4f4fc5ffffff5f5fcd5f75ff4f64e55fd5d5ff5fd5efcfcd5f45f54",
  "fffc5ff44c54f64cfeffeff5ff4cf4f44f56f46cfcfcccd6f66e7cfefcd4fedc55f77d7ffffff8ff02g11/",
  "2f0ff02b1ff8299ff3354ff0218ff8a9ffffffaff8ab0ff1f50ff621ffffff0ff02faffafbffff2f2ff2f3",
  "8ffaa99ffdb9eff6678fffa96ffb23g12/8f5013ffffff0f4f03fff08bff60091ff1154f400f0fdf013f7f",
  "73afc889ffffff2ff62fffdd990f6001aff2f39f440fffffff0f42018fcc8dffffffafefab5fe90f1f51f1",
  "ffffff8f1843ffffff4f4f454f444f1f0049ffffff4f28410f90f3ffffffafa8c90f01f91fff51ff0f450f",
  "3141bffff31f044f4f44ff1f13518fa8c96f66f7ffcfc9g18/8ff207ffffff2fff338ff8fbfff0091ff115",
  "ffffff0ff1095fff55aff8891ff1ff0ff40ffff0412ff021aff2f3ffffff1ff0f30ff3218ff8896ff6f78f",
  "ff894ff9119ff131ffffffaf9043ffffffff8f010f848f1f84091ff11d4f80018f98895f9f5faffaab1f81",
  "f10ff401ff88f90fa011affff3ffffffff80ff0f8f019f88896fe667g12/1fd111ffffffcf5cc7ffffff0f",
  "1f010f040b3f0f09g18/3f3ffbafaaab0f0ff10ff401ff0881cff8a9aff2f35f4f4f0f00f10f06058f8989",
  "6f66f78fcf8f5ff9111f5111ffffffff32f3ffffffff3fffff66ffffeffffff3f7g11/3ff3ffbffaafbfff",
  "ffffff7f3ffaefbff22f3fff2f3ff26fffff3ffff26f3ffaafbff6efffffffbffabf3fff3f3ffffffff120",
  "3ffffffff0f1fff020bff0209ff3315ff0ff1ff9201ff1f51ff8a89ff47f5fff601ff0a01ffff03fffaf3f",
  "f068ffffaf9ff1331ff9b99ff66f7ffffffffab01g14/5f4fffffff4f4f4fcfff4f5f4f5f5f7f5f4fff4f4",
  "fff4fffffffefcfcf4f4fff4fff6fff4f4f4f6f4fefffff5f4f4f4f4fffcf4f4fcfcfff6f6f7g13/5fffdf",
  "ffffff9ff5g10/3fff0f050f3f240f1f351f4f041f0f940f3f1f5faffeaf4f65ff8ff41fff04ff0ff40faf",
  "f6ff3f266f0f84ff4f66cf8f8c8fffffff8fdf8fffaf2f5f555f"]

/-- Packed bitset 23 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask23 : Nat := sunMask% [
  "ffffffff988bffffffff8f89ff888bff0f09ff3915ff0801ff9801ff1ff1ff8889ff09f1fffc01fff80fff",
  "3911fffaf3ffffffff0ffffffb33ff8889ff6e67ffcf89ffffffff5911g152/baa3ffffffff8f81ff888bf",
  "f888ffffdd5ff8881ff9881ff9fd1ff8f89ff89f1fffc81ff8881fff881fffaf3ff8c8fff88f1ff8a81ff8",
  "f89ffeee7ffff89ffa981g12/9f151fffffff1f1f11ffffffff15191ff5155f1511ffffff1f1f51bffd991",
  "f15f11ff511ff15111f3511bff7f33f373f7f77f71f1711ff9d997f7777ffdf995fbd111f5511g18/2ffff",
  "f2f20ff3f20ffffffff7f3fff2fb0ffffffffafa8ff2f21g10/20ffff31ffaff2ff7f64ff2f20ff2f22ffb",
  "fb9ff6f66ffffffff6ff9ff3f71ffffffffef5447ffffff6f4f456f444f7f444d7f75556f44456fd4457f5",
  "f55efcccd6f45f5ffffffff44456f644feff6f7ffcccf6f4ff56f4645efcccdefeeefefcfcdefedcd7f55f",
  "5ffffffcf5447ffffff4f4f454f444f5f444d5f75554f44454fd445g12/4f45f54ff445ff44455f7555eff",
  "6f7dfcccf4f44f5ffffffcfcfcd6f6667cfcffd4fed455f55f5ffffff9ffff3ffffff1ffff11ffffb1ffff",
  "91ffff55ffff11ffff11ffff1bffff99ffff91ffff1fffff11ffff1bffff31fffff1ffff1fffff19ffff97",
  "ffff79ffff95ffff11ffff1ffffffcf5447ffffff1f1f112f222b5f444d1f3f154f00010f90011f1f51ff8",
  "8890f01f1ffffffff444f0f200faff2f31f0f0f0f00f10f0201cfcccd6f66678fcf8g19/cf5447ffffff0f",
  "0f411f115b1f00491f31554ff0410fff411f1f51af88c92f23f30ff441ff55552f2f63aff2f31f044f1f11",
  "f14f46458f88c96f66678fcff96fab635f5f55g18/8f0f01g12/9f3115cf00018f9001df5f55af888f8f01",
  "f18ff401ff88ffffffffaff2ff9f040f8f00f18f0f018f8889ef66678fcf89cfa9019f5111ffffff8f10f3",
  "ffffffff0f010f000b1f00091fff15ff00010f90011f1f51af88891f11f10ff401fff0010f20f1aff2f3ff",
  "040f0f00f12f22238f8889efeeefffcf894fa901g12/affaabffffffffcf898fc88b9fd9f9ffffffdfd9f9",
  "affaab9fdfdfafc8898ff9f9cffccdffc8898fe889affafb9fcc8f8fc8f98fca898fcf89efeeefcfcfcdcf",
  "edcd9fdf99ffffffdf5d57ffffff5f5f55ffffff5f5d5d5f7d555f5d55ffffff5f5f55ffdddd5f5df55ffd",
  "55ff5d555f7d55fffff75f5d5f7f7ff75f5f55dfdddd7f7f77dfdfdd5ffd555f5d55ffffff9f115fffffff",
  "8f8fcb4f44ffffffff1f31574f00430f90431fff53aff8cb0f01ff0fff43ff00434f6447bff3f31f044f0f",
  "00f32f2263ff88cb6f66678fcfcbffa9fb1f5153g18/1fff150f0fff1f0f0d1f3f154fff050f9f057f7f77",
  "ffffff0f0ff50fff05ff0f050f2f05ffffff3f2f2f4f4ff50f0f05ff9f9d6f6f678fcffd4faf05g12/cf54",
  "47ffffff4f4f45ff444f5f444d5f75555f55554fdf457f7f77efcccdefefff5ff555ffcccd4f6445effeff",
  "ff444f4f44f54f4f45dfdddd6f6667ffffff4fedf55f5555ffffff8f1003ffffff0f0f010ff00bff00091f",
  "31154f0f018f98891f1f51efccfdffffff2ff623ff88890f2001aff2ffff0f0f4f44f50f02018f8889ff66",
  "67afeffb5fb9111f5111g150/cff4c7ffffff4f4fc5ffffff5f4fcd5f75df4f44c55fd5d5ff5fd5efcfcd4",
  "f45f54fffc5ff44c54f64cfeffeff5ff4cf4f44f54f46cfcfcccd6f66e7cfcfcd4fedc55f55d5ffffff8ff",
  "02g11/2f0ff02b1ff0291ff1354ff0218ff8a9ffffffaff8a90ff1f10ff421ffffff0ff02faffafbffff2f",
  "2ff2f38ffaa99ff9b96ff6678fffa96ffb23g12/8f5003ffffff0f4f01fff00bff40091f71154f400f0fdf",
  "013f7f73afc889ffffff2ff62fffd9990f6001aff2f31f440fffffff0f42018fc889ffffffafefab4fe90f",
  "1f51f1ffffff8f1043ffffff4f4f454f444f1f0049ffffff4f00410f90f1ffffffaf88c90f01f11fff51ff",
  "0f410f2041affff31f044f4f44ff1f13518f88c96f66f7ffcfc9g18/8ff003ffffff2fff238ff8fbfff009",
  "1ff115ffffff0ff0015fff55aff8890ff1ff0ff40ffff0010ff001aff2f3ffffff0ff0f10ff2018ff8896f",
  "f6f78fff894ff9011ff111ffffff8f9003ffffffff8f010f800b1f80091fb1154f80018f98891f9f5faffa",
  "ab0f81f10ff401ff88f90fa001affff3ffffffff80ff0f8f018f88896fe667g12/1fd111ffffffcf5447ff",
  "ffff0f0f010f000b1f0f09g18/3f3f73afaaab0f0ff10ff401ff00018ff889aff2f35f4f4f0f00f10f0201",
  "8f88896f66f78fcf8f5fb9111f5111ffffffff32f3ffffffff2fffff66ffff6ffffff3f7ffffffffbff3ff",
  "3ff3ffaafbfffffffff6f3ffaafbff22f3fff2f3ff26fffff2ffff22f3ffaafbff66f7ffeffbffabf3ff73",
  "f3ffffffff1203ffffffff0f0fff020bff0209ff3315ff0ff1ff9201ff1f51ff8a89ff47f5fff601ff0201",
  "ffff01fff2f3ff060ffffaf9ff1311ff9b99ff66f7ffffffffab01g12/cf5f4fffffff4f4f4f4fff4f5f4f",
  "4f5f7f5f4fff4f4fdf4fffffffefcfcf4f4fff4fff4fff4f4f4f6f4fefffff5f4f4f4f4fff4f4f4fcfcfff",
  "6f6f6g13/5fff5fffffff9ff5g10/0fff0f040f1f040f1f351f4f040f0f940f1f1f5faffeaf4f45ff0ff40",
  "fff04ff0ff40faff6ff3f262f0f04ff4f464f8f8c8fffffff8fcf8fffaf2f5f555f"]

/-- Packed bitset 24 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask24 : Nat := sunMask% [
  "fffffffffbfbg11/dff9bdfff8fffffffd5ff8bbdff9bd3ffdfffffff9fffcffffffff1ffffffff3ff1g14",
  "/8ffffffbb3fffbbbg10/9dffffffff5ff1g154/efffffffffdfcdffffdfffcffffffffdffcfddg10/dfff",
  "dfedffcffffffffdg26/cffdffefcdffcfcfffffefffffeg21/97ffffffff9fdfdfffffffffd7ff7ff7f75",
  "f1fddffffffdfffffbffffd3f1ff5fff7f5ffffffff3ff5ffffff3ff7ffff77f7dfdfddffffff7ff7f7fff",
  "fdf7fbff73fd7d5g18/bfffffbfffff7fbg15/3fbfffffffffbfbfff6f2g17/3g15/2fafff2f2fffbfbfff",
  "7f7g461/7fe7ffffff9f9ff9bfffefffcfff7ffff7dfdfbf1fffb3ff9fffffbfabff6ff1g14/7fffffffff",
  "9fffbf0f0ff50f0ff1dfcfedffffffafefbg21/57g10/9ffbbf9bff5fc7ff5ff7f7fff3ff1ffffbffffffe",
  "fdfffafbbfbfffff3g18/1ff7ff9ffbfb6f57f7ffffff6f77f7ffffff6ffff37f5ff7g18/dfffdg17/ddcf",
  "338d8fb3f3dfffdfaffb8f8fabf9fffff3g18/9ff7ff8f23f1afafabffbf99ff77efafefc9ffffe3ff73g1",
  "0/b3g14/bfbbff7fefff7fffffffafffffb3fbbfbffbffffff7f33fbfff7fbffffffff3ffbfffffffff7ff",
  "6f67ff2f33fbffbffbffffffffeffbefabfbg16/efffffffffdfcfffdfcfffdfffffffffdfdfffefffefdf",
  "ffffffdffdcffffdfffffdg11/dffffffdfffffcfcfffcfffcdffcfcfffffefffffffefffefffffddg10/d",
  "fffffffdffffdg12/5fffd5ffffddffffffdfffdfffffdf7ffff7g17/5g10/df7ffff75fffd7dffffdffff",
  "f7g11/7g24/afaffbg12/7ff7ff7ff3ffafbbfbbffffbbffbfb2fabfffffff3ffffffff6ff7ffffff7ff7f",
  "f2f33f32f2ff7ffaffb6f7fffafeffbg30/9fff9dff9fffff8fff7ffff54fffbf4fdfd7g12/2f0ff5fffff",
  "7ffffffffeff5ffffff3fffff5ffff78f8f95ffbf9f7f7ff7ffffff6fafb7g16/eg15/dfcg12/5dfdfddcf",
  "ffd7g14/eg17/eg15/cfcffdcfcfc5dfdfddffffe7ffffffffefffffdfd5g18/cfffcfdffbcfffb3ff5ff7",
  "ffff2fefffffffdf9ffbefdffdg20/2ff1g10/df6f67f7df07c1dfcbcffff7f7ffffff7ffbf37f57f1g155",
  "/7ffffffcfcfedffffffdfdfffdfffffcf6feddfffd7ffdfdfefdfcddf4ff5fffff5ffffffff6fffffffff",
  "dfffffcf4fffef4fcfefefcdef7fe7efefcdffeff7ff7fd7g22/afbffbefdffbffdffffdfffbbdg12/affb",
  "ab8ffffdfffff9g22/bfaffbfb8fffeb9fffb9efffefafffaffffbabg24/afdffbfffbdfffe3fffff7d54f",
  "43dfffff9fbfffffafdb9g10/7g10/6ff1ffffff9ff79fffffffff6b918fcfbdffffffffefbb7ffbbfbfdb",
  "fbffffffff5bc3ffffffffdfcdffffffffd3g10/7fcdffdbfbfffffffffbd9g23/1fffffffff7dffffffff",
  "f53d1fffbcbff77f7ffffdbg21/7e7ffffffefffffdg11/7ff7d7ffffff4ff7ffffffdfffffff5ff7fffff",
  "7g13/5g12/5ff7f74ff7efcfffdd6ff7f7efffef6ffffffff7g10/b3c3ffffffff8fc9dfdfcf5fa7fffff7",
  "ddffffff9f9bfbff9fdfbffbab1f83f5fff7f3ffffffffaff1g14/83ff1f8f81bf8b89g18/3ff3bfffffff",
  "ff5fcfffffff8fff8fbf9fcf7f8g23/bfffafbbaf8f0g27/5fffdf0f03ff0f07ff8ffb8g13/7fffff3fdb9",
  "g153/33c3ffffffff8fdffffbefff87fffff7ddff1ffdff93cfffbffbff9bc9ff47f5fff7f1g11/3g10/df",
  "fffbf9ff13ffff9bd9ff77f7g10/ebg159/7g10/bfff9fdfff7ff7ff5ff7ffdfffff1fb7ffbfbfffffffff",
  "5f77fffff7g20/3ff7ff1f97ff5f77ffff9fffffffffbg11/7ff7ff"]

/-- Packed bitset 25 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask25 : Nat := sunMask% [
  "fffffffffbfbg15/bffff8fffffffd5fffffdg16/dg12/5g33/bf3fffffbg10/ddg308/dfffffffffbg13/",
  "d7fffff7ffdf7fdg19/bf5ffffff7g20/bff7ffffffffdfdfdg21/bfffbfffdg25/bfffffffbg27/bfbfff",
  "ff3g41/6fffffbfffff7g463/efffffffbg13/cg15/bfffbg11/ag35/bfcfcfff8f4fffdfffeg11/bg21/d",
  "g11/bffbg15/7fffff7ff3ffffbffffffefdfffbfbbfffffff7g18/3fffffbffffbef57f7ffffff7f77fff",
  "fffffeffffb7f5ff7g42/dff7ddeff7f7dfffdfaffb8fbfbbfdg24/9ff7ff8faff9ffffffffbfd9ff77eff",
  "fffdfffffffff73g11/bg14/bffbff7fefff7g14/7fbbffffbg15/7g23/7ffffffffaf73fbg17/bg22/eg1",
  "1/efffffffffdfffffffffdfdg26/dfffffdg18/dfffffcfcfffdfffddffdfdfffffeg11/eg17/dg25/dff",
  "ff5ffffddffffffdfffdfffffdffffff7g28/dfffffffdffff7dffffdg186/bg17/7ffff75g25/1g33/dff",
  "fff9fcfffffbfff7f7g11/ag50/7dffffdeffff7g48/efefffcfeff7g29/7g18/efffefdffffffff7ff5ff",
  "7ffff7fffffffffdfffffefdffdg34/dfefefffdf47c5dfdfcffff7g16/57f7g166/efffffffdfffffdg21",
  "/dfffffddfffff5fffff5g24/dfffffffffcfffffcg23/d7g24/bfffffdffbg13/dg12/affbfbg11/dg30/",
  "9ffffbdffff9eg14/bfbg38/e7fffff7f75f57dg13/efdfdg10/7g20/dff7dfffffffff6ff7dfdg23/dg11",
  "/dbdg11/efffffffffdbg10/7fddg16/ddg33/7dfffffffff53ddfffbffff77g30/efffffffefffffdg11/",
  "7fffdfffffff6g53/dfffffcfffefcfffdfeg11/eg20/bfbg11/bfffffffff7fffffffdg11/bg23/7g35/9",
  "fffbf9g21/3g12/dg13/bfffffff8g27/afbbbfffbg33/8fcfff8fcffffffb9g19/bfdg155/bbdbfffffff",
  "fbffffffbffffbffffff7ddffffffffb7g10/bbd9ff77f5fff7f7g22/dffffff9ffffffffbbd9g192/9g17",
  "/dfffff3ff7ffbg20/7g20/3ff7ff9f9fffff77ffff9g21/7ff7ff"]

/-- Packed bitset 26 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask26 : Nat := sunMask% [
  "fffffffffbfbg14/bbg13/dfffffdffdfffffdg29/bff9g41/dg11/9g164/dfeg18/dffcffdg20/dffffff",
  "ffdg26/dffdffffedg10/efffffeg31/9fdfdg13/7ff7f7df1fdfffffffdg11/3f1ff7fffff7ffffffffbf",
  "ffffffffbg11/dfdfdfffffff7ffff7ffffffffbg59/bg11/bfffff3g41/ag11/7g461/7g47/bg47/8ffff",
  "fcg41/77g10/dg15/5ff7fffffbff1ffffbffffffefdfffbfbffbfffff3g18/1ff7ffdffffbefdffffffff",
  "f7f7ff7g171/3g17/bg16/effffff7ffbffffbffffffff77fbfffffbg11/bg18/affbfbg14/effbefebfbg",
  "16/efffffffffdfcg19/dfdg32/dg11/dg12/cfcfffcfffcdg10/efffffffefffeg48/5fffffdffffffdg1",
  "1/7ffff7g17/dg17/7dg16/7g41/bg15/7fffff7ffbfffffbffffbbffbfbg11/3g21/7ffff7ff3bg53/9ff",
  "fffffbfffffffff7ffff7cg25/1ff5fffff7g11/dffffff3fffffdffff78f8ffdffffff7f7ff7ffffffefa",
  "g19/eg33/dfddg38/eg25/cdg10/eg37/cffffffffbffffffffdff7ffff7fffffffffdfdfffefdffdg23/9",
  "g10/dfef6ff7dfcffdfffffffff7f7fffffffffbfbffdff9g155/7g30/dfeffddg13/dffddf5ff5g14/eff",
  "fffffffdg13/cg11/7ff7ffefffffeg45/dffffdfffffdg12/affffbdg10/9g35/bffffffefffffaffffff",
  "ffbfbg158/7fd7ffffffffdfcg21/7fefffdg13/ddg23/dfffffffff7dfffffffffdfddg40/efffffffeg1",
  "7/7ffff7ffffff4fffffffffdg43/dffff7efffefffffff6ffff7efffeg24/3g10/cbg17/dg16/dg18/3g1",
  "1/9g22/9bg28/bg19/cfffffffbg33/afbbffff9g27/dfffffcfffff9f8g29/dbdg153/bfdbffffffffcfd",
  "g18/dffffffff9fdfffbffbffffffffdffdfffff9g22/dffffff9ff9g14/7g204/dfffff1fffffbfbg18/7",
  "g20/3ff7ffdf9fffdg17/bg17/"]

/-- Packed bitset 27 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask27 : Nat := sunMask% [
  "g11/bg29/5ffbfffff9ffbg32/bff9g23/3g17/dffffffffdff9g296/bfffffffffbg25/3g21/bf5g27/bg",
  "11/dfdfdg21/bg71/bfffff3g17/7g35/7g471/bg17/7g11/1g37/7g15/0f0fff0f0g41/dg27/dg11/1g11",
  "/efdfffbfbg27/1fffff9fffff6f5fffffffff7f7g62/dg11/7ffffdfffffdffffffdg35/5g22/dg21/bg2",
  "7/7fffffffafffffbfffbffffbg26/7g15/6f6fff2f3ffbg17/befaffbg28/eg31/dg16/dfffffdg11/dg1",
  "2/cfffffcfffcdg10/eg11/eg17/dg25/dfffd5g12/dfffdg12/7g17/5g10/dffffff7dffff7g11/7g36/b",
  "ffffbg18/7fffffaffffbbffffbbffffb3fbffffffff7g24/2f3ff32f3ff7ffffff7f7g39/bg17/7ffff76",
  "g25/1ff7fffff7g11/5ffffff7fffff5ffff78f8fffffffff7f7ff7ffffffefag50/5ffffffcffff7g32/e",
  "g15/cfcffdcfcg14/7g17/dg18/eg17/dfffffff2fefffffffdfffffefdffdg20/bff9g10/dfef6ff7df3f",
  "f5g11/7g11/bffdff9g164/eg27/dffff7ffffffffdffdff5ff5g14/6fffffffffdg13/4g11/7ff7g40/ag",
  "13/dffffdffffbg13/afffebg11/dg22/bfaffffb8fffebffffffefffeg12/bg158/dfdbg10/eg21/7feff",
  "fdg13/ddg23/1g10/dfffffffff5fd9g11/7g28/efffffffeg17/7fffdfffffff4fffffffffdg43/5ffff7",
  "6fffefffffffeffff7ffffffeg19/bffbffffffffbffbg24/9f9ffbg12/3fbffffffff7g11/dg14/9fff1f",
  "9ff3g24/bg65/afbfffff1g27/5fffff0f0fff0f0g27/bfff9g153/bfdbg28/ddffffffff9fdffffffbff9",
  "fd9ffdff5fffff5g11/7g10/dffffff9ff9g14/7g210/1fffffbg41/3fffff9f9fffff7g33/"]

/-- Packed bitset 28 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask28 : Nat := sunMask% [
  "fffffffffbfbg20/ag35/effffffff7g26/bg12/bfbg20/7ff7g306/bg20/7ffff3g21/bf3ffffff7g20/b",
  "g26/7g10/bg33/bfffffffbg15/3fbfffffffffbfbfff6f2g35/bfffffffffbfbfff7f7g461/7fffffffff",
  "bfffffbg31/bfffffbffbff7ff7g24/bg11/ag17/ag25/77g10/bffbbfbbffffeffffff7fffffbff3g11/e",
  "fffffafbbfffffff7g18/3g10/beff7ffffffff6f77g14/7f7ff7g45/3fffff7g11/bbffffbg29/7ffffff",
  "fbg10/bbfff7fffffffbfffffbfff7g11/3g14/bffbffffeg18/3ffbffffbffffff7f73g29/7ffffffffaf",
  "f3fffffffbffffffffeffbg22/eg11/efffffeg19/eg17/eg57/efffffffefffeg48/7g29/7g53/7g11/7g",
  "24/efeffbg15/7fffff3ffaffbffbffffbbffbfbffeffffffff7g21/7fffffffbafffffffeffbffffffafe",
  "ffbg30/bfffffffbfffffffff7fffff7g23/2f2g39/afffffffbfff7f7fffffffff6fag77/eg56/7ffffff",
  "ffeffffffff7g18/efffefffffefffffff7ff7ffff7g15/eg50/7ffffefeffff7f7ffffff7ffff7g318/bf",
  "fbfffffbg11/bg14/affffbeg41/bfffffbffffbffffffaffffffffbfbg24/effffbfffbffffebfffff7f7",
  "7f73ffffffffbfffffbg14/7g20/bff7g11/bbfeg13/efbbfffffffffbfbg22/eg21/7g54/7g11/7ffffff",
  "efff7g31/efffffffeg17/7ffff7ffffff6g59/efffefefffff6ffff7efffef7g21/e3g10/ebffffeg10/7",
  "g24/ebfff7f7fffff7g40/ebg21/7g20/efffbfffffffffag27/afbfbfafag39/bfffffafffbg19/bffbg1",
  "54/33fbffffffffbffffffbffffbffffff7ffff3fffffb3ffffbffbffffffff77g46/bbfbg192/bg23/3fb",
  "fffbg11/7f7g27/3fffffffbg11/bfffffffffbg11/7fffff"]

/-- Packed bitset 29 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask29 : Nat := sunMask% [
  "ffffffffb9fbffffffffdff9ff9ag16/98ffffdefdffbffdffffffff8bg11/bffffb9f9fffeg47/bf9g164",
  "/cff9fff8g11/df5ff9fffff9affffbffdffdff9ff89fbfffef9ffabg11/effffccffff9bf9g14/eff7fff",
  "ff9fffff5g24/bfdfbg13/7ffff7ff1dg10/dfffffffff3f1ff3bffffbffbfbb7f3dffffffffbfbfbg19/7",
  "ffff7ffdfbfffbfbbg68/bfffff3g11/bfffff3g11/7g23/7g193/eg19/effffdg17/dg28/effffffdg18/",
  "effffdeffffdfffffdg152/7eg41/effffdffffffeffffcdg11/effff7cg10/efffffdg17/eeg28/76g10/",
  "dfff7f9bffffffff7ff5fffff8ff3ffffbffffffaf99fbaf3ff3fffffffff7ff6f6ff7eff6ff3f66fffffb",
  "f3g12/7f7ff7affffbg165/ag12/abff7ag16/eaff7fffffbffffbffffffff7ffb3ffffbfffaaf6feafbaf",
  "ffffffeeaf7ffbg16/eeefffefab6fffabg16/bg11/bffffeg17/9ffaffabg10/dfdffffffeffefffffabf",
  "fffdfdfffbfffffcfffffbfdg24/effffdg47/7fffdg17/dfd7ffff7fffdfdfffff77ffdf5g12/7ffff7g1",
  "7/7fffffffffdf7g29/bff7g18/7ffbffbffbffffbbffffbfffbffbfffffff7bffff77f7bff7g11/bfbg18",
  "/bffffbfffffbg30/7f5fffffffff7g11/6fdg15/6f5fffefffffff7fff6g11/7f7fff7f5g15/7f6ffffff",
  "fff7feg18/cf7ffffffffdffdg12/7ff5f5ffd7g16/ddffffefff7ffdfdffeeff7ffcf5fffeffffe6ff7fd",
  "ffdg14/efefffffffffedfffffdg11/8bbffffffafdffffff8ag10/5ffff7fbfffffffbfdff9g21/bebfff",
  "bf9bg13/77f7g14/76e7fffffffff9bdfffdb9g153/cf7g32/eeffffdffdffdffdffdffdff45f5ffffffff",
  "6ff7fff5g34/7ff7ffeffffffdf5g15/4g17/eg11/7fdffffbfbffbb9ffffffaffcfbfff1f5bffff9g22/b",
  "ffffbfbg15/7f7affff9g20/77f7g10/bbfffbg11/7ffff77ffbfffbfbffffbfffbffffffff7fffffffffb",
  "b7f73f3bfffffbff7bg25/bfffbf7ffbbffffbfbffffffff7ef7ffffffffdfed7f5ceg15/7fefefdeg11/d",
  "ffefddfdg12/6ff5f5ffffff7fddff7fd7g14/6g32/7ffffffffeffffffffcffffffff7ff5f5ffffff6ff7",
  "fdffffffeffcefffffff7ffdfffff6ef6ff7e7eff6ffffffff7ff7f7g12/7fffffefffef7ffff5fffdfdg1",
  "1/7g10/a97fffafffffff7ffffdffffffbfffbdg18/3ffff9ffffff7ffff1bg349/77g10/dffffffeeg21/",
  "d6g23/effff7fffffffefffffffff46eg21/66g40/dg25/eg13/efdfefffcfff6fffffffefef6g11/7f4fe",
  "fff7g15/6f6g66/eff3g11/bffeff7f6ffffffeg20/3f7fff7g31/efffffffff"]

/-- Packed bitset 30 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask30 : Nat := sunMask% [
  "fffffffffbfbffffffffdff9g20/9affffdeffffbffdg26/bbf9fffeg49/9g164/cffffffag13/5ff9g11/",
  "bffdfffffbff9ffbfffef9g15/eg10/9ff9g23/9g30/bfdg20/7ff1g21/3f5ff7g14/bfffffffffbg23/7f",
  "fff7ffdfffffbg71/bfffff3g53/7g461/7g95/dg47/77g10/dfffff9bffffffff7ff7fffffbff3ffffbff",
  "ffffaf9bfbbf3ff3g18/efffff3ff7fffffffbg12/7f7ff7g171/bg17/bg31/bffffffff7ffbfffffbffff",
  "fffffbfbbg40/bfffffbg33/eg37/dfffffffffeg13/dg42/eg52/7g29/7g17/dg17/7g17/7g41/bg21/7f",
  "fbg10/bbffffbg24/bff7g13/bg18/bffffbg48/7g11/6fdg15/7f5g27/7fffffff5g15/7f7g11/eg18/ef",
  "7g32/dg17/dg24/efffffeg10/dffdg16/eg28/afbg15/aeg10/7g19/dg27/bf9g17/7g15/6f7fffffffff",
  "bfffffff9g155/7g32/eeffffdfffffdfffffdffdff77f5g50/7ff7ffeg42/eg11/7fdffffffbffffbffff",
  "ffaffefbfffff5fffff9g45/7f7affff9g164/7ff7ffffffffdfedg20/7fefefdg38/dffffff7g23/6g32/",
  "7ffffffffeg17/7ff7f7ffffff6ff7g38/eff7g13/7g12/7fffffefffeg12/dg11/7g10/e9ffffag12/dg1",
  "0/bg24/9g11/9g678/3g47/3g47/"]

/-- Packed bitset 31 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask31 : Nat := sunMask% [
  "g11/bffffffffdff9g21/affffdefffffffdffffffffdg18/bf9g51/bf9g164/cg20/dg14/bffdffffffff",
  "9g11/ag17/cffffffffdg14/effffffffdg30/bfdg15/7ffff7g14/dfffffffff3f5ff3bffffbfffffbff3",
  "fffffffffbfbg21/7ffff7ffdfffffbffbg74/3g17/7g497/7g42/effffdffffffeg17/effff7eg34/eeg4",
  "0/dfffffdg18/aff3g11/efdfffbf7ff3fffffffff7fffffff7ffffff3feffffffff3g12/7ffff7g184/bb",
  "g21/bff7fffffbffffbffffffff7ffb3ffffbffffbffffbfbbfffffffffbg36/bg71/dg23/dg17/dg77/7g",
  "23/dfffff7g11/7fffff5g17/7g17/7g41/bg30/bffffbg12/bfffffff7bffff77f7bff7g13/bg18/bffff",
  "bg38/dg21/6fdg15/7fdg35/dg15/7feg32/7g77/5g17/dg46/bbg16/eg10/7g19/dg21/bebfffbf9bg16/",
  "7g15/6e7g10/bffffff9g155/7g32/eeg10/dffdffdffdfffffdffffffff6ff7fff7g40/eg56/dffffbfbf",
  "ffbfffffffeffefffffff5g28/bg22/7f7affff9g164/7g11/dffdffdg17/7fffefdg17/dffdg17/7fffff",
  "f7fdg21/7g32/7ffffffffeg20/7f5ffffffeff7g29/7fffff7ffeff7g32/efffeg12/dg11/7g10/afffff",
  "ag23/bg19/3g16/7g506/dg25/eg13/efdfefffdfff7fffffffefeg13/7fffefff7g87/3g47/3g47/"]

/-- Packed bitset 32 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask32 : Nat := sunMask% [
  "fffffffff9fbg11/9g21/afffffefffffffdg27/9f9fffeg47/bf9g164/effffffcg11/dfdffbfffffbfff",
  "ffbffdfffffbfffdfbfffff9g15/effffeeffffbbf9g23/9fffffdg24/bfffbg13/7ffff7ff3g21/3f7ff3",
  "bffffbffffff7f3dffffffffbfbfbg19/7ffff7ffffbfffbfbbg68/bfffff3g17/7g35/7g193/eg19/eg51",
  "/effffffdg23/deffffdfffffdg152/7g42/eg11/eg22/7g11/eg24/eg46/bbffffffff7ffdfffffbff3g1",
  "1/afb9ffbf3g27/3ffeg22/7g174/bg13/bff7bg17/bff7g10/bffffffff7ffb3ffffbffffff7ffbfbbg46",
  "/bg28/bffffeg17/bg17/dfdffffffeg14/dfdfffbfffffefffffbg26/effffdg47/7g21/dfffffff7g15/",
  "df5g17/7g17/7fffffffffdg31/bg35/bbffffbfffbffbg32/bfbg18/bffffbfffffbg32/7fffffffff7g1",
  "1/6g17/7f7g15/eg17/7f7g48/dg13/dg12/7ffdf7g21/dffffffff7ffffdffffff7ffdf7g12/7ffffdg45",
  "/9bbg15/8ag10/5g19/9g27/bf9g15/7f7g15/6e7fffffffff9bdfffdb9g155/7g53/dfffffdg56/efffff",
  "fffdg15/5g31/dffffbfbfffbbffffffaffcfffff1ffbffff9g22/bffffbfbg15/7f7affff9g164/7g13/e",
  "dg20/7fefeg35/6ffff7g12/7g17/7g32/7ffffffffeffffffffdg11/5f5ffffffeff7g12/eg25/eff7g32",
  "/efffeffffffdfffdfdg11/7g10/efffffafffffff7g15/bg19/3g11/7ffff7bg531/eg13/efffefffffff",
  "7g11/6g11/7fefefff7g15/7f7g69/3g14/eg32/3fffff7g41/"]

/-- Packed bitset 33 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask33 : Nat := sunMask% [
  "fffffffffbfbg11/bg20/bafffffeg16/ag17/bbfbg53/bg164/eg20/7ffbg11/bg11/ag11/ag17/efffff",
  "bg17/eg39/bg22/7ffbg21/3f3ff3g14/bg11/bg21/7ffff7ffffffffbffbg74/3g17/bg497/7eg41/eg11",
  "/eg17/efffffeg35/eg28/76g35/aff3g11/efffffaf7ff3fffffffff7g14/3fe7fffffff3g12/7ffff7af",
  "fffbg165/bg49/bffffffff7ffb7fffffffffbffffbfbbfffffffffbg30/b7g59/effeg80/eg82/7g11/7g",
  "23/7g17/7g11/7g29/bg21/7ffbffbfffffffbg20/7bffffffffbff7g13/bg18/bffffbg167/7g56/eg11/",
  "eefffffeg10/eg23/efefffffffffeg18/abbg16/eg10/7ffff7fbg34/bebfffbffbg13/7ff7g15/eeg11/",
  "bg162/7g32/eeg22/6g11/6ff7g44/effffffff7g45/7ffffffffbffbffffffffeffefffffff7g53/7afff",
  "fbg35/bg24/bfffbffffffbg22/bbffffffbfffffbfffbg25/bg16/bffffffff7ef7g10/efffffeg15/7fe",
  "feffeg44/7g23/7g41/eg17/7ffff7ffffff6g23/7g17/eg16/7g12/7fffffefffef7ffff7g17/7g10/abf",
  "fffag23/bg36/bg678/3g17/7f7g27/3g47/"]

/-- Packed bitset 34 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask34 : Nat := sunMask% [
  "ffffffffb9fbffffffff9ffbffbaabfffffffffdd5ff9ae7ff9ccfff9ff9ff88cg21/b9f9fffef7g15/bb3",
  "g10/efffdf9dffffffffdf99g164/dffffffeg11/dfdffffffffddfffffffdfffffffffdg23/efffffefff",
  "fcefdffeeg19/dg20/159fffffff9fdfbg13/7ff7f77f1ff7g10/ddffffff1f5ff5fff5f5ffffff5f7dfff",
  "ff7f73g11/5fd7d5ffffff7ffff7ffdfbfffbd9dg56/bg11/bfffff3g17/7g23/bg11/7g29/dg35/7fff7g",
  "10/dffdffd7f5ffdg12/7f7g15/7fdfff7f7ffdg14/dffdfffffdg12/dfdg17/eeefffffffdff7f76f47c7",
  "4ff4c7g14/7dg14/7f7df7fffffffffcdfff6ff5g12/6f76f7ffcffdefefddffddfdg150/df57ffffffffd",
  "g17/7g11/7ff6f7dfffffffeeg20/cf7dg14/cfcfff4fcfffffffffeffeffcg23/df57ffffffffdfdg15/5",
  "ff5fffffbff1g11/af89ffbfbbfffff7g14/eff7ff1fffffdffbff6f47ffffffff7f7g171/dffff7ffffff",
  "ff9ffbffbbfbg14/bbfb5f9dfbbffffbffffffff19f3fffff7ffffff1f39f3bffff3ffffff5f1bf33f3bf3",
  "g14/dffbffb9fbg15/bg12/affffeeg16/bg17/dcdbffffffffcedffffff9ffdfdeffafffffcdfcffaff8f",
  "fa8dg10/eg10/dcdg45/dd5ffffd7ffffffdfffddfffdfffffff7fffdfdffffffdffdf5fffff7dfffdffff",
  "ff7dffff7g11/7fffffffffddg15/33g13/bg12/7ff7ff7ff7f7affffbbffffbbffbfb3fbbfffffff3g12/",
  "bff7f3ffffff6f33f36f3ff7ffffff6f7fffeg43/afffffffff7ffff76fffff4fdg17/1ff5fffff5ffffff",
  "4ffff5ffffff3fffff5f4ff70f8ff7ffffff7f7ff7efffffffbg15/dffdffffffffcfffefffefefffffff7",
  "ffdd57fdfd74fffc7ffffffefcddg12/5ffffff6fedf7effefffffeff4fcefdffffcfffffffefffeg37/cf",
  "8ffffffaebffffffdff5fdff3ff3ffffffdf9ff9efccfdfffffffffeffffffffdfbbf9effaffffffdfef66",
  "f7df17f5ffffffff77f7fffffffff9f9ffddd9g162/cfcg27/dfdff7fffffdefcffddf57f5g12/ef6fffef",
  "ffffdffeffffffffef5eg10/77f7cfeffffffffdg12/dff1g12/affffeabffffffdff7fdffffaf9ffdbbff",
  "ffffaffeef5ff1fffff6a1ffffff4ffdffaffffbffffbfeffafbfffaadfffffffff6e7afffebg164/5fd7f",
  "fffffffdfeg21/7fe7ffdg13/ddg20/7ff5fffff7ffffdfff5fffff5fddg11/7g24/dff7ffffffffefffff",
  "fffeffffffffdff5d7ffffffcff5cfdfffddeffccdfffffffffceg13/eff6ffffffffdff6f7eff7effffff",
  "feffef7efffefeffddffffdg10/bbf3ffffffff9febffffafffffff7fffffff9aaf9f9c8bff9fdg16/eb3f",
  "fffff7ffff5bffff7ffffffff9affff9f83g48/afbfffffafbg31/afaaffff1ffffff5g11/dfffffeff5ff",
  "fff4f8aff0f069fffffff6f7fffafefbffff99fbff99g153/9ff7ffffffffdfffffffeg12/dffffffff9fe",
  "fff9ffdff8fedffdff5ffffe5g11/7g20/dg23/afedg48/6fffef5g11/efffef5f5fffffffefffffff4g11",
  "/5fffffff6fffcf4fefffffff7f7g30/7g16/eg15/effeff2fffffbg20/7g14/bff7ff3fffff7ff7ffef66",
  "g14/eg17/"]

/-- Packed bitset 35 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask35 : Nat := sunMask% [
  "ffffffffb9fbffffffff9ffbffbaabfffffffffdd5ff1ae7ff9cc7ff9ff9ff88cg21/b9f9fffef7g15/bb3",
  "g10/efffdf9dffffffffdf99g164/dffffffeg11/dfdffffffffddfffffffdfffffffffdg23/efffffefff",
  "fcefdffeeg19/dg20/159fffffff9fdfbg13/7ff7f77f1ff7g10/ddffffff1f5ff5fff5f5ffffff5f7dfff",
  "ff7f73g11/5fd7d5ffffff7ff7f7ffdfbfffbd9dg56/bg11/bfffff3g17/7g23/3g11/7g29/dg27/7fffff",
  "ff7fff7g10/dffdffd7f5ffdg12/7f7g15/7f5fff7f7ffdg14/dffdfffffdg12/dfdg17/eeefffffff5ff7",
  "f76f47c74ff4c7g14/7df7g12/7f7df7fffffffffcdfff6ff5g12/6f76f7ffcffdefefddffddfdg150/df5",
  "7ffffffffdg17/7g11/7ff6f7dfffffffeeg20/4f7dg14/cfcfff4f4fffffffffeffeffcg23/df57ffffff",
  "ffdfdg15/5ff5fffffbff1g11/af89ffbfbbfffff7g14/eff7ff1fffffdffbff6f47ffffffff7f77g170/d",
  "ffff7ffffffff9ffbffbbfbg14/bbfb5f9dfbbffffbffffffff19f3fffff7ffffff1f39f3bffff3ffffff5",
  "f1bf33f3bf3g14/dffbffb9fbg15/bg12/affffeeg16/bg17/dcdbffffffffcedffffff9ffdfdeffafffff",
  "cdfcffaff8ffa8dg10/eg10/dcdg45/dd5ffffd7ffffffdfffddfffdfffffff7fffdf5ffffffdffdf5ffff",
  "f7dfffdffffff7dffff7g11/7fffffffffddg15/33g13/bg12/7ff7ff7ff7f7affffbbffffbbffbfb3f3bf",
  "ffffff3g12/bff7f3ffffff6f33f36f3ff7ffffff6f77ffeg43/afffffffff7ffff76fffff4fdff7g14/1f",
  "f5fffff5ffffff4ffff5ffffff3fffff5f4ff70f8ff7ffffff7f7ff7efffffffbg15/dffdf7ffffffcfffe",
  "fffefefffffff7ffdd57fdfd74fffc7ffffffefcddg12/5ffffff6fedf7effefffffeff4fcefdffffcffff",
  "fffefffeg37/cf8ffffffaebffffffdff5f5ff3ff3ffffffdf9ff9efccfdfffffffffeffffffffdfbbf9ef",
  "f2ffffffdfef66f7df17f5ffffffff77f7fffffffff9f9ffddd9g162/cfcg27/dfdff7fffffdefcffddf57",
  "f5g12/ef6fffefffffdffeffffffffef56g10/77f7cfeffffffffdg12/dff1g12/affffeabffffffdff7f5",
  "ffffaf9ffdbbffffffaffeef5ff1fffff6a1ffffff4ffdffaffffbffffbfeffafbfffaadfffffffff6e7af",
  "ffebg164/5fd7ffffffffdfeg21/7fe7ffdg13/ddg20/7ff5fffff7ffffdfff5fffff5fddffffffff7ff7g",
  "24/dff7ffffffffeffffffffeffffffffdff5d7ffffffcff5cfdfffddeffccdfffffffff4eg12/7eff6fff",
  "fffffdff6f7eff7efffffffeff6f7efffefeffddffffdg10/bbf3ffffffff9febffffafffffff7fffffff9",
  "aaf9f9c8bff9fdg16/eb3ffffff7ffff5bffff7ffffffff9affff9f83g48/afbfffffafbg31/afaaffff1f",
  "fffff5g11/dfffffeff5fffff4f02ff0f069fffffff6f7fffafefbffff99fbff99g153/9ff7ffffffffdff",
  "fffffeg12/5ffffffff9fefff9ffdff8fedffdff5ffffe5g11/7g20/dg23/afedg48/6fffef5g11/efffef",
  "5f5fffffffefffffff4g11/5fffffff6fffcf4fefffffff7f7g30/7g16/eg15/effeff2fffffbg20/7g14/",
  "bff7ff3fffff7ff7ff6f66g14/eg17/"]

/-- Packed bitset 36 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask36 : Nat := sunMask% [
  "g20/dfffffbfeg15/bfefff9fcfff9fffffdfcg21/bff9g23/3g16/ddffffffffdff9g164/dg29/dg53/cf",
  "fdffeg20/dg32/dfbg21/3g13/dfffffffff5g17/7g23/dg19/bfffbf9g69/bfffff3g17/7g23/bg11/7g1",
  "71/dg19/efeg13/7f7fff4fffcg15/7g15/7ffff7g10/dfff6ff5g12/6f7ff7ffffffffefddffdffdg162/",
  "dg29/7g13/eg21/cf7g15/cfcfff4fcg15/dg23/dg11/dfdg27/1g11/af8fffffbg27/3g11/6f4g11/7g18",
  "8/bffbg17/bfffffbffffffffbffffffff3ffffffff7ffffffff3ff3g12/7f3ff3bf3ff3g17/bffbffbg28",
  "/afffffeg35/eg11/edffffff9ffffdg10/dfcfffff8fff8dg10/eg11/cdg60/dfffdg12/7g12/dffff5g1",
  "0/dffffff7dffff7g11/7g41/bg18/7fffffaffffbffffffbffffb7fbffffffff7g24/6f3ff36ffff7ffff",
  "ff6f7g47/ag15/6g25/1ff7fffff7ffffffcffffdffffff3fffff5fcff78f8ff7ffffff7f7ff7g24/dg35/",
  "7g17/eg16/dffffff6g17/5ffffdg12/eg41/dfcfffffffeg15/bfffffffffdf9ffbg24/dfbff9g10/dfef",
  "6ff7df3ff5ffffffff7ff7g11/9ffdff9g162/cfcg27/dffff7ffffffefcffddfdffdg12/ef6g21/ef5g11",
  "/7ff7dg10/dg12/dg15/afffffeg17/ag13/afffeg12/dffffffcg15/bfeffffbffffedg10/eg173/dffff",
  "fffffdfeg21/7fefffdg13/ddg23/5g10/dfffffffff5fddg11/7g24/dg11/eg29/cfffcfdfffdfefffcdg",
  "36/dffff7efffefffffffeffff7ffffffefffdg27/dg27/9fdfffff9g47/9fffff9g59/eg33/efefffff5g",
  "27/7fffff4fcfff4f4g25/dfffffdg197/eg11/edfffff5ffffe5g11/7g46/edg48/6fffeg17/ef5f5ffff",
  "fffefffffff6g11/7fffffffefffefdfefffffff7f7g47/eg15/efffff2g47/3g13/6g33/"]

/-- Packed bitset 37 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask37 : Nat := sunMask% [
  "fffffffffdg13/bfffaag16/beffffefffffffdfffceg22/9f9fffeg36/bg12/9g171/eg65/efffffeg62/",
  "bfffbg21/3g21/3f7ff7g12/7ffdffffffff3g23/7ffff7ffffbfffbdbg69/bfffff3g53/7g193/eg19/6g",
  "35/7ffff7g17/dg17/7g11/dfffffdg152/7g42/eg11/eg23/dg35/eg65/bff3g11/afbdffbfbbg23/7ff3",
  "g25/7g188/bfffbg20/7g10/bffffffff79f3g12/7ff9f3bg11/7f7bf3g27/dfbg28/bffffeg17/bg17/df",
  "dg21/dfdfffbfffffcfffffbg31/dg69/dfffffff7g15/df5g17/7g17/7fffffffffdg31/bg36/bffffb7f",
  "fbg35/bfbg12/7g49/ag21/6g19/3g15/eg11/3fffffff7g15/7f7fffeg26/dg53/dg13/dffffff7ffdf7g",
  "12/7ffffdg54/effffffffaeg30/9g27/bf9g15/7f7g15/7f7fffffffff9f9fffff9g203/dfffffdfffffd",
  "g56/effffffffdg15/5g12/bfffffbg17/bfbfffbbffffffaffefffff1fffffff9ffffffeffdg12/bffffb",
  "fbg15/7f7affffbg164/7ff7g10/eg21/7feg18/dg23/7g35/7g27/7ffffffffeg29/eff7g11/deg28/7g1",
  "1/7f7g18/efffeffffdfffffdg24/efffffag16/affbffebfffbg19/bfffffff7fffffbg531/eg13/efffe",
  "g11/efffffff6g11/7fffffff7g15/7f7g69/3g47/3g47/"]

/-- Packed bitset 38 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask38 : Nat := sunMask% [
  "g20/dffbffbfebg14/bfefff9fcfffbff9ffdfcg24/9g34/efffffddffffffffdfd9g164/dg29/dg53/cg8",
  "3/7g13/ddg11/dg41/dg16/bfffbf9dg68/bg59/7g65/7g20/dg38/dfffff7ffdg17/dfffffdg48/7f7ff7",
  "7fffdg31/7ffff7g10/dg19/7f7ff7g10/ddffdffdg150/dg11/dg43/eg21/cg17/cfcfff4fcg15/dg35/d",
  "fdg27/1g11/af8fffbg29/3g25/7g171/dg13/dffbfffffbg17/b5fdffffffffbg11/bg12/5ffff3g17/bf",
  "f7g20/bfffffbg28/bg41/ddg18/9ffffdg10/dfcfffffcfffddg22/ddg53/7g23/7g12/dffff5g10/dfff",
  "fff7g17/7g41/bg18/7ffff7effffbffffffbffffb3g35/effffb6g11/6f7g47/ag15/6fffffdfdg33/cg1",
  "1/3fffffffcfff4fcfffffffff7f7g27/dg11/cg23/7ffff7g12/eg23/6g17/5ffffdg54/dfcfffffffeg2",
  "7/9ff9g24/dffff9g12/ef6ff7ff7g11/7ff7g11/9ffdff9g162/cfdg27/dffff7fffffdefcffddffffdg1",
  "2/eg23/ef5g15/dg10/dg12/dg15/eg23/eg13/efffeg19/cg17/eg10/dg10/eg183/dfeg21/7fe7ffdg13",
  "/ddg34/dfffffffff5fddg36/dg11/eg29/cfffcfffffffefffcdg36/dffff7efffefffffffeffff7fffff",
  "feg31/dg27/9fdfffff9g47/9fffffdg93/efeg33/7fffff4fcfff4f4fffffffff6f7g13/dfffffdg331/6",
  "fffef5g11/efffef5fffffffffefffffff7g11/7fffffffefffcf5fefffffff7f7g69/3g47/3g13/6g33/"]

/-- Packed bitset 39 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask39 : Nat := sunMask% [
  "ffffffffbbfbffffffffdfffffbag16/9affffdeffffbffdffdeg22/bff9g53/9g164/dffffffeg13/dg17",
  "/dg44/dffdg23/dg20/bfffffffffbfdg15/7ffff7ff1g21/3f5ff7g14/7fffffffff3g23/7ffff7ffdfff",
  "ffbg59/bg11/bfffff3g17/7g35/7g461/7g77/7g17/cg47/77g10/dg15/7ff7fffffbff3g11/af9bffbfb",
  "bg26/3g25/7g188/bfffbg31/bffffffff7bfbg14/7ffbg12/7f7bg25/bfffbfbg33/eg37/dfffffffffeg",
  "13/dg12/effeg79/5g29/7g17/5g17/7g17/7g26/73g13/bg15/7ffffffffbg10/bbffffbfffbg35/bfbg1",
  "2/7g49/bfffffffff7g11/6fdg17/1g27/3fffff7f4g15/7f7g57/7ffff5ffdg17/dg23/eff7g12/7fdffd",
  "g16/eg37/efcffffffaeg10/7ffff3g11/9ff9g26/bff9g12/ef67f7g14/77f7fffffffffbfbffdff9g164",
  "/cg41/dffdff5ff5g14/6g35/7ff7ffeg37/bffffeg13/dffffbfbfffbbffffffaffeg13/9g22/bffffafb",
  "g18/affffbg164/7ff7ffffffffdfeg21/7fefffdg14/dg23/5g14/dg48/7ffffffffeffffffffeg11/7f7",
  "ffffffeff7ffffffffeffeeg40/6f7g12/effeffefffeg24/3g10/ebffffag19/bffffbg23/bg11/5g72/e",
  "g41/effeffffdg35/dg373/eg13/efffefffdg27/7fffffffeg15/7f7g66/eff2g47/3fffff7ff7g38/"]

/-- Packed bitset 40 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask40 : Nat := sunMask% [
  "fffffffffbfbg26/7fffff6efffffeg16/affffffff7fffbffffbbfbfffeg10/3g12/eg13/bg11/7g152/b",
  "afbffffffffefbg18/7ffbfbfffffffffbff7ffffffffeff7fffef7ffabfffffabbfffaffffffbfffbff3f",
  "ffabfffffbfffeff7ffffbbffeff7g24/bg22/7ffbfffffffff7f3f7bffffff3f3ff37ffff7ffff7fffbff",
  "bffffffbg19/bffb7ffff7fffffb7fbf73g30/ag23/3fbbg14/2f27g16/bbffaff2fffff7ffff7fffbffff",
  "fffbbff6f66ffffffff6fffff7ff3g314/bg71/bg55/7feg11/bfffffeg15/bfafffbf3fff3f7fffffffff",
  "3ff3ffffffff7f6g17/bfffbg13/efffffeg27/76g13/bbfbfffffffff7f77f7fffaff3fffffffbffbefff",
  "ffafbff3ffffffff77f7ffffffaff2ff3ff7ffff3ff3efffffffeefb6f6ef7affffbffffff7f7ff7g153/2",
  "g14/bfffeg15/7f7ffff2ffff7f7befffff3f77fb7fffffffff2bffeafbfff2ffffff6fffffffaffaafffe",
  "eabefefefffefeb6fff6g17/efffffffffefefefffeg19/effeffffffffefffeg10/effffffefffffffeff",
  "eg14/effeeg10/eefffffffefffeg15/7ff7g24/7ffff7ff7fffffffff7g11/7f7ff7ffffffff7ff7g20/7",
  "ff7g14/7ff7g11/7g29/bg15/7fffff3ff3ff37f7fff73ffffffff7ffffffff7ff7b7fffffffbff7g10/7f",
  "f3bffbfffffbfbffffffbffffbg165/ee7g32/777fffffffff7f7fffffffffeffffff7f7ffeefffffeefff",
  "fefffff7g12/efffffffff6767ffffffffefffff7777ffffffff7fefffffffefefefefffefffffff7f77ff",
  "ff7f7feffeff7fff77effeg16/efefffffffefffffffffefff7ff7efffffffeeeffff7f7ffefff7fff77g1",
  "59/ef7g33/eff7g17/7ff7f7g11/7fffffffffeff7g20/eff7ffff7ffffff7fffff7ff7f7g24/ag14/7ffe",
  "ff3ffbg11/effeff7ffff77ffff7g15/ag14/bg10/beffff7afffff7ffbf3g14/76f7ffffffeffffbg15/7",
  "ffef622fffffff7f7f73ffffefffffff7ff6ffffffbbffefabaff2ffbff76g10/aafefefefffffffafefab",
  "fffbaf7ff3f3ffffffff7ff7g10/efefffeg13/ef7f6feg17/eg21/efffffff7ff77g17/ef6f7g30/eefff",
  "ffffeg17/7ffff7ffffff6fffffffff7g13/7ffffffffef7fffeefeffeg13/7efffefeffeff6ffef7efffe",
  "f7fff77ffff77g10/e7g10/abffffeg17/2fffffbg24/7g10/bbg28/abg22/33fffffffffeffffffffefff",
  "bfeg35/effeffafaffffffeffffafbffffebffffeg14/bffebfefbfbg11/bfffffbffffbg154/33fbg16/e",
  "fffffffff77ffff3fffffb27fffff77ffffffff77fffffeffffbeebffffebfffaffffffeffffffbfffbfff",
  "fbbfbfffeg188/bfbg21/3fbfffffff7fffffff7f7g27/3fff7fffbg11/bfffffffffbfffffffbf7f7f7f7",
  "f"]

/-- Packed bitset 41 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask41 : Nat := sunMask% [
  "fffffffffbfbg32/6efffffeg16/affffffff7fffbg22/bg12/eg25/7g153/bfbg10/bg23/bg34/bg18/bf",
  "fffffbfffbbfffffbg11/bbg30/bg22/7ffbg21/3f3ff3fffff7g18/bg22/b7ffff7fffffbffbff3g30/bg",
  "23/3fbg15/2f27g38/bg11/7f76g14/7g445/7g37/bfffbfbfffbg11/7ff3ffffffff7g19/bg51/77g13/b",
  "bfbg18/bff3fffffffbffbefffffafbffbffffffff77g14/3g11/efffffffefff6f7ff7affffbffffff7f7",
  "ff7g153/3g14/bg26/3fffffffbefffff7f77fbg36/affaffffeffbffffffffeffbg22/eg11/efffffeg19",
  "/effeffffffffefffeg10/effffffeg40/eefffffffefffeg43/7g29/7ffff7g11/7g41/7g11/7g29/bg21",
  "/3fffffbfffffffbg17/7ff7g26/bbffbfffffffbffffffbffffbg201/7g22/eg11/eeg17/7g23/7g10/ef",
  "fffff7g20/efffefffffefffffff7ff7ffff7g15/effeg16/efeg25/efffffffefeffff7f7g11/7g159/eg",
  "35/eg71/eg50/bg20/bffbg11/effeg44/bg17/affffffffbg26/effffbg15/7ffef62bg28/6ffffffbbg1",
  "2/bff7g11/abfeg13/efbbfffbbf7ff3f3ffffffff7ff7g10/eg21/7feg52/7g18/eg34/eefffffffeg17/",
  "7ffff7ffffff6g34/7g24/efffefeffeff6ffef7efffeg12/7g10/e7g10/efffffeg17/eg30/7g40/eg34/",
  "effffffffefffbg37/effeffafag11/afbg25/bfffffefffbg11/bg10/bg154/33fbg16/eg10/7ffff3fff",
  "ffb2g16/77fffffeffffbeebg32/bbfbg192/bfbg21/3fbg15/7f7g27/3fffffffbg11/bfffffffffbg11/",
  "7fffff"]

/-- Packed bitset 42 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask42 : Nat := sunMask% [
  "fffffffffbfbg39/eg16/ag12/bffffbbfbg209/bg10/bg18/7ffffbg12/7g11/7g17/bg17/bg17/7ffffb",
  "bg30/bg22/7ffbfffffffff7f3f7bffffff3f3ff37fffffffff7fffbfffffffffbg23/7ffff7fffffb7fbf",
  "73g30/ag41/7f37g16/bbg32/6fe7ffffffff6fffff7g445/7g47/7g11/7ff7ffffffff7g71/76g14/bg20",
  "/aff3g17/affff3fffffffff7g14/3g10/7g12/7ffff7affffbffffff7ffff7g153/2g14/bg19/7ffffff6",
  "ffff7ffbefffffff7ffb7g13/eefbg10/6g21/efefffefeb6fff6g27/efefefffeg19/effeffffffffefff",
  "eg10/eg47/eefffffffefffeg73/7ffff7g11/7g23/7g17/7g11/7g29/bg21/7ffbffbff7ffff3g20/7g45",
  "/bffffbg167/7g32/777fffffffff7g11/effffff7ffffeefffffeeg10/7g22/efefffffffffefffff777g",
  "19/efefffefffeg10/7ffff7f7feffeffffff77g20/efeg21/7ff7g189/eg35/eg122/bg23/bg14/eg62/b",
  "ffffffffbg16/77g13/bg15/7ffff777fffffff7f7f7bg12/7ff7ffffffbbg12/bff77g25/bg11/7ff7fbf",
  "fffffff7ff7g10/efefffeg15/7f6feg47/7fff7g19/7g41/eg17/7ffff7ffffff6g23/7g34/7g12/7ffff",
  "7efffef7fff7fffff77g11/7g10/abffffeg17/3fffffbg36/bg52/33g18/efffbfeg35/effeffag13/aff",
  "ffffeg42/bfffffbffffbg155/7g18/eg22/67fffff77g15/eg12/eg11/eg22/eg212/3fffffffff7fffff",
  "ff7f7g27/3fff7g25/bfffffffff7fffff7f"]

/-- Packed bitset 43 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask43 : Nat := sunMask% [
  "fffffffffbfbg33/efffffeg29/bffffbbfbg242/bg11/bg11/effffffeffffabg22/bffbg23/bg30/bg22",
  "/7ffbg21/3f3ff7fffff7ffffffffbfffffffffbg23/7ffff7ffffff7fbff7g30/bg41/7f3g17/bg33/7f7",
  "g461/7g59/7ff7ffffffff7g71/77g14/bfbfffffffff7ff7fffffbff3g11/efffffafbffbfffffffff7g1",
  "4/3g10/3g12/7f7ff7affffbg165/3g14/bg26/3fffffffbffffffff77fbg14/eafbg38/effbeg33/effff",
  "feg19/effeg12/eg10/eg47/eefffffffefffeg48/7g29/7g11/7g23/7g17/7g11/7g29/bg21/7ffbffbff",
  "fffffbg17/7ff7bg25/bg18/bffffbg165/ef7g56/eg11/eefffffeeg35/efffffffffeg27/efffffffffe",
  "g10/7ffff7g35/efeg21/7ff7g15/7f7g173/7g33/eg23/7f7g11/7g41/7g42/bg23/bg11/effeg62/afff",
  "fffffbfbg29/bg15/7ffff77g13/bg15/7ffffffbbfffffbffffffbff7g26/bfffbffffbbffffbfbffffff",
  "ff7ff7g10/eg21/7feg75/7g39/eg17/7ffff7ffffff6g32/efffffeg19/7g12/6ffef7efffef7g22/7g10",
  "/ebffffeg17/ag30/7g11/bg52/bg19/efffbg37/effeffafaffffffeffffafbffffeg42/bg10/bg154/b3",
  "fbg16/eg21/b6g17/7fffffeffffbeebffffebg10/effffffbg204/bg23/3g17/7f7g27/3g29/bg17/"]

/-- Packed bitset 44 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask44 : Nat := sunMask% [
  "fffffffffbfbg39/eg16/ag12/bg35/eg25/7g153/bfbg10/bg18/7g17/7g11/7fffff7fffbg36/bffffff",
  "7g36/bg22/7g12/7fbf7bffffffff3ff37ffff7ffff7g13/bg19/bffb7ffff7ffffffffbf73g30/ag23/3g",
  "19/37g50/6fe7ffffffffefffff7ff7g490/7f7fffffffff7ff7ffffffff7f7g69/77g14/bg23/3g10/bg1",
  "1/3ffffffff77f7g12/3g23/6feff7eg11/7f7ff7g153/2g14/bg26/3ffff7ffbefffffff77fb7g43/efab",
  "efefefffeg25/eg13/efffeg19/effeg12/eg10/eg47/eefffffffefffeg15/7ff7g24/7fffffff7g23/7f",
  "f7ffffffff7ff7g53/7g29/bg21/7fffff3ff7ffff3ffffffff7ffffffff7ff7g36/bfbg212/77g10/7g11",
  "/eg11/eeg17/7g22/e7g10/efffff77g10/7fefffffffefffefefffefffffffff7fffff7f7feffefffffff",
  "7effeg16/efeg33/eeefffffffffeg168/eg35/eg71/eg50/bg23/bg14/eg71/bg16/76ffffffffeffffbg",
  "15/7ffef766fffffff7f7f73ffffefffffff7ff6ffffffbbg12/bff77g25/efefffffffaf7ff7f3fffffff",
  "f7ff7g10/efefffeg13/ef7f6g49/7ff7g18/eg43/eg17/7ffff7ffffff6g23/7g47/6ffef7efffffffff7",
  "7ffff77g153/effffffffefffbfeg35/effeffffag11/afbg31/efbfbg22/bg154/b3fbg16/efffffffff7",
  "7ffff7fffffb27fffff7fffffffff77g10/beebg32/bbg194/bg23/3fffffffff7fffffffff7g27/3fff7g",
  "37/7f7f7f"]

/-- Packed bitset 45 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask45 : Nat := sunMask% [
  "f08f498889f9ffffff8889ebf8f9c988014f880141a2a36382014b8889c98889cfffffffcccdcdffffff91",
  "1ff1c6474780f15f808349931153f33b73c2f341dff9d9e2236bafc9c9g146/cdccg14/ddeeffffccffcdc",
  "fffcdccffeffeffcdceffedccffffeeffdffdg14/cfffffcfcdfffddfffcfccffefccffddddffddccfffdd",
  "dg13/0810cf223fefffffff8c9aef0f90cf0050ff8010cf6676efffffffc491cf889acf159fdfc456cffff",
  "fff44ffff89b8df2f33ff4c74cf0810cfffffff2110df9f99df8898cf5450ca1b509af051g14/bff88b195",
  "1fa98d88f32722ef4746a90d00abafaeb117f1fd5555ffffffa14ffab98f89e5f55fffffffa32722f11551",
  "e315a0fbffbbf90508ffffffe6cf5cf6cf4cffffffdfdffff6ff5c465f4feeef6f6f6f6e464fffce4f5cce",
  "efccf75fff4e4f4cffffff465ffd464fcd4eff5f6f4f4c464f4d575f5d465f4cdffffdfffffff75f5fa081",
  "08010120ffffff8899aff0f98811391f2a232233333300038fa80910ccddcc3119f34c4544ffffff00fff0",
  "80034188f99f000f04ffffff51f111525300ffffff400f1c21c1f5b5d11999d9bdffffff9fd9fbf1f9f991",
  "f11fb9dd9d377333115f3f99dd1fbbfbbf3b51f1dd5555ffffff115ff1ffffff55fdff3f531191f1115151",
  "115351f9ffffff7f5119f15115f1810f09410fffffff9999fff1f98f03211f090f0fffffff01f10f8f290f",
  "89a98f333fff5f55ffffffffc90fff05030ff9f99f03031f010f0f51911f43910fdbf99f49f10f21410fac",
  "8148440144ffffff9d9bfbf4fd4cffffff0c014026f3621403c2cc0b408c89fabd99f96c4744ffffff040f",
  "f064476504f15f8cfbc80c01c0ffffff571151fffbfb4f0148f54144a48f08ff0f04g18/940f0f8c0f08a6",
  "ff62f56f469c0f448c8f89bd9ff9dd5f7fffffff951ff18c0f0184ff1f850f40840f08df1f11c61f0fddff",
  "9fdf1f08a5fff0b591390401f4ffffff8c89aaf4ff6d64012f2e2323f6272215117bae2ff2fffffff511f1",
  "4f4764ffffff040ff0c44f6504f13f040320262722f515314699a1ddf9f9440128254120b5911926f323ff",
  "ffff8c89abf4fd0f0401ff0c01012623a30c01f38c0f018c89c93551f14c454dffffff1d1ff124030186f9",
  "1f8c8bcb0ff105551191461101fdf999f40109ffffffe5c54c444546ffffffcecdeffcfd4c44454f4c4544",
  "666766666766dd5d55ddfddd7777f74c4f47ffffff444ff44fc74546f55f55575544c544555555g12/4445",
  "4c6767eea2a32a6223f2ffffffaaabfaf2fb2affffff2a2322333333aaabfaaa2b22aaffaa3333f36e6f66",
  "ffffff22fff222a72366f77f2a332222af227333f3623b22g12/236322a299fag12/9a89fbf2f9f8ffffff",
  "2aa3f22a23g14/8a89f8f315f34e45f4ffffff020ff00203f122f1ff02c7f0028ff0fb99fb4719f0dbf9f9",
  "g12/e099f8419df8ffffffcff9fff0fff8ffffff4819f0777ff7455df6c81dffc899f8ff99f9ccddfcffff",
  "ff601fffcc9bfbf8ffff401ff84019ffffffff4219f0d9f9ffffffff61f9f0e4f54cg12/8899aaf4f90800",
  "1f0f0803f0222f22ffffff888988ccddfcf111ff4f554fffffff080ff000130f40f15f4447661021205311",
  "1ff35111ffffff410108214100b0910c001104ffffff999dbff3f91f4011ff2c1144223366101306af3904",
  "88998d3111f5g12/001ff400330500f11f021704ffffff511175c65544d9ff9d4f9f0c215114a0f9fcg12/",
  "88c9aeffffff80591f88c98da36b2680f90788690488c99cb359f5cc4d44ffffffa66fff8ccb8df0f93f80",
  "4f06804904f15995e259f4d9f99ff049fcaf4904a8818810f100ffffff8ff9aafff90800210f8a89886223",
  "22ffffffcf4d4f8889883131ff4cc544ffffff040fff010301f0ff1f222322808900d111134f1120fdf99b",
  "f8f9f8f54f44ffff99g12/bf99fbfff9bd3f119f3f33b3ff73f3ff119fbfffb7bf999d3f11f15f57d7ffff",
  "ff3f1ff9ff1f911ff19f1f13b11f19915f75d5dff1d1dff999ff119bbfd9f9f49108f11911fffffff99dae",
  "fffffff8110fff1f00f23f22f01122fff900feddccfffffffc5f44fffffff21ffff05325f1f11ffffffff0",
  "1110f11111fa5140fdf999f2110afffffff5df5f446544ffffffefcdeefefdccfc454f4c4f4f6667664445",
  "4effffffeccdccffffff5d5555fffffff66ff64447454ff55f44474444454f555557e677f6ffffff4645cc",
  "65454fa0a1f8af23f2ffffffc89bfaf6fdff0001ff2a23f2ffffff8889fa8809ffffffff3311f16e6ff6ff",
  "ffff000ff00003f540f1ff0003f00001f27111f142f1f0ffffff4ff3f82143f0b39119f22101ffffff9b9d",
  "fbf3f98922430f0f01f1af2f2302010fce4f4d8aa989f315f14e4f45ffffff020ff58b8f8906f15f020b0f",
  "020521531115421503fbfbbf42f10923f101g144/b281289f1111ffffff8889baf0f90820014f080100fff",
  "fff48010f8f09008889883911f14c45c6ffffff041ff6888b8d8bf99f08030000010251151142f120d9f99",
  "9400108214500a88f08080300ffffffac89eaf8f98808010f880f402a632248030388890088f9883f11f16",
  "e7766ffffff2a0ff00813010aff1ffc8302889988fd5d554a5110d9fff948010fffffffa18108011120fff",
  "fffcdcdeef1f90823232f0901002bf32201f10fa90900ababaaffffffdd555fffffff050ff001030123f33",
  "f911311614104511111ffffffddf999f1434f254140"]

/-- Packed bitset 46 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask46 : Nat := sunMask% [
  "a08f498889f9ffffff8889ebf8f9c980014f880141a223638001438889c98889cfffffffcccdcdffffff91",
  "1ff1c4474580f15f800341911151f33373c2f141d9f9d9e2236ba9c9c9g146/cdccg14/cdeefffdccffcdc",
  "fffcdccffefeeffcdceffcdccffefeeffddfdg14/cfffffcfcdfffddfffcfccffcdccffddddffddccfffdd",
  "dg13/0810cf223fefffffff889aef0f90cf0010ff8010cf6676efffffff8090cf8898cf111fdfc454cffff",
  "fff44ffff88b8df2f33ff4474cf0010cfffffff2110cf9f99df8898cf1410ca18508af050g14/9fd88b115",
  "1fa98d88a32722e54546a90d00abafaab115f1fd5555ffffffa10ff0a98f89e5f55fffffffa32722f11511",
  "e31500fbffbbe10508ffffffe6cf4cf64f4cffffffdfdffff6ff4c464f4f6e6f6e666f6e464ffece4f4cce",
  "cfcc775ffd4e4f4cffffff464ffc464f4d46ff5f464f4c464f4c575f5d465f4cdfffddffffff775f5da081",
  "08000100ffffff8889aff0f90811111f2a232233333300010f880900cccdcc3111f14c4544ffffff00fff0",
  "00030188f99f000300ffffff51f111421100ffffff400f082141f0b1d11999d999ffffff99d9bbf1f9f911",
  "511f99d999337333115f1f99591fbbfbbb3151f15d5555ffffff115ff1ffffff55f5ff1f53111151115151",
  "115351f1ffffff5f5119315111a1810f01010fffffff9999bff1f90f01010f090f0fffffff01f10f89090f",
  "89898f3333ff5d55ffffffff010fff01030ff9f99f01030f010f0f51111f43110fd9f99f41f10f21410fa4",
  "8148040140ffffff9d99fbf4fd4cffffff0c014026f3620401428c09408c89f8bd99f94c4544ffffff040f",
  "f044474504f15f8cfbc8040140ffffff571151fffbfb4f0148f54140a48f08ff0f00g18/840f0f8c0f00a6",
  "ff22c44f468c0f008c8f88bd9ff9dd5f5fffffff951ff1840f0184ff1f840f00840f00d51f11c61f0fddff",
  "9fcf0f08a5fff0b591390401f0ffffff8c89aaf4fd6c04012f2e2322f62322151133ae2bf2ffffff3511f1",
  "4c4564ffffff040ff044476504f13f040320262322551131461120ddf9b9440128254120b5911926f323ff",
  "ffff8c89abf4f90f0401ff0c01012623230401f38c09018c89893511f14c4545ffffff151ff104030104f1",
  "1f8c8b890ff101551111461101ddf999f40109ffffffe4c54c444544ffffffcccdeef4fd4c44454f4c4544",
  "666766666766dd5d55dddddd7777f74c4544ffffff444ff44f474544f55f555755444544555555g12/4445",
  "4c676766a2a32a2223f2ffffffaaabfaf2fb2affffff2a2322333333aaabfaaa2b22aaabaa3333f36e6766",
  "ffffff22fff222232366f77f222322222f227333f3623322g12/236322a281f8g12/8a89faf2f9f8ffffff",
  "2a23f22223g14/8a89f83311f14e45f4ffffff020ff00203f102f1ff0203f0020ff0db99f94211f0dbf9f9",
  "g12/e099f84019f0ffffffcf99fff0f9f8ffffff4819f0777ff7445df6c819ffc899f8f999f9ccddfcffff",
  "ff401fffc89bf9f0ffff401bf04019ffffffff4219f0d9f9ffffffff6159f0e4c54cg12/8889aaf0f90800",
  "0f0f0801f0222322ffffff888988cccdfc3111ff4c454fffffff000ff000030f00f11f4447440001005111",
  "1f531111ffffff400108214100a0910c001104ffffff9999bff1f91d0011ff0811042233260011068f1904",
  "88998c3111f5g12/001ff400130500f11f001304ffffff511115465544d9ff9d4f1f0c215104a0c9fcg12/",
  "88c9aeffffff80490f88c98ca26b2680f90688490488c98cb159f5cc4d44ffffffa26fff88cb8df0f91f80",
  "4b04804904d15915c259f4d9f99dc049fcaf4904a0810800f100ffffff8ff9aafff90800010f8889882223",
  "22ffffffcc4d4f8889883111ff4c4544ffffff000fff000301f0ff1f2223220001005111114f1100d9f999",
  "c8f9f8654f44bf9f99g12/9f99bbfff9991f119f3f33b33f33b3ff119fbf3bb39f99993f11f15f55d5ffff",
  "ff1f1ff1ff13911ff19f1f13911f11915f55d55ff191dff9995f1199bfd9f9f09108f11111fffffff899aa",
  "fffffff0110fff1f00f23322f01102fff900fcddccfffffffc5544fffffff01ffff01301f0f11ffffffff0",
  "1100f11111f21100f9f999f01108fffffff5d55d444544ffffffcccdeefcfdccf4454f4c454f6667664445",
  "46ffffffcccdccffffff5d5555ffffff666ff64447454ff55f44474444454f5555556677f6ffffff44454c",
  "65454fa081f82f23f2ffffff8889faf4fdff0001ff2a23f2ffffff8889fa8809ffffffff3111f16e67f6ff",
  "ffff000ff00003f100f1ff0003f00001f05111f142f1f0ffffff4ff1f82141f0b39119f20101ffffff9b99",
  "bbf2f90902010f0a01f12f232302010fce4d458a89893311f14e4545ffffff020ff18a8b8902f11f02030f",
  "020101531111421101fbfbbb42f10923f101g144/a081081f1111ffffff8889aaf0f90800010f080100fff",
  "fff00010f8f09008889883111f14c4544ffffff000ff0888b8988f99f00030000010051111142f100d9f99",
  "9400108214100a88f08080100ffffff8889aaf8f90808010f080f002a232208010288090088f9883911f16",
  "e6766ffffff080ff008030108ff1ff803008889885d55554a1100d9fff948010fffffffa18108010100fff",
  "fffcdcdeef1f90823232f09010023f32201f10f890900ababaaffffff5d555fffffff010ff001030123f33",
  "f111311010100511111ffffffd9f999f1010f214100"]

/-- Packed bitset 47 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask47 : Nat := sunMask% [
  "f08f498889f9ffffff8889ebf8f9c980014f880141a2236382014b8889c98889cfffffffcccdcdffffff91",
  "1ff1c6474780f15f800349931153f33373c2f341dff9d9e2236bafc9c9g146/cdccg14/ddeeffffccffcdc",
  "fffcdccffeffeffcdceffedccffffeeffdffdg14/cfffffcfcdfffddfffcfccffefccffddddffddccfffdd",
  "dg13/0810cf223fefffffff8c9aef0f90cf0050ff8010cf6676efffffffc491cf889acf151fdfc456cffff",
  "fff44ffff89b8df2f33ff4474cf0010cfffffff2110df9f99df8898cf5450ca1b509af051g14/bff88b115",
  "1fa98d88f32722ef4746a90d00abafaeb117f1fd5555ffffffa14ffab98f89e5f55fffffffa32722f11551",
  "e31520fbffbbf10508ffffffe6cf5cf64f4cffffffdfdffff6ff5c465f4f6e6f6f6f6f6e464fffce4f5cce",
  "efccf75fff4e4f4cffffff465ffd464f4d46ff5f6f4f4c464f4d575f5d465f4cdffffdffffff775f5fa081",
  "08010120ffffff8899aff0f90811311f2a232233333300030fa80910ccddcc3111f34c4544ffffff00fff0",
  "00034188f99f000704ffffff51f111525300ffffff400f1c2141f5b5d11999d9bdffffff9fd9fbf1f9f911",
  "f11fb9dd9d377333115f3f995d1fbbfbbf3351f15d5555ffffff115ff1ffffff55f5ff3f531111f1115151",
  "115351f9ffffff7f5119f15115f1810f01410fffffff9999fff1f90f03211f090f0fffffff01f10f8f290f",
  "89a98f333fff5f55ffffffff410fff05030ff9f99f03031f010f0f51111f43110fdbf99f41f10f21410fa4",
  "8148440144ffffff9d9bfbf4fd4cffffff0c014026f362140342cc0b408c89fabd99f96c4744ffffff040f",
  "f064476504f15f8cfbc8040140ffffff571151fffbfb4f0148f54144a48f08ff0f04g18/940f0f8c0f08a6",
  "ff62f56f469c0f448c8f89bd9ff9dd5f7fffffff951ff1840f0184ff1f850f40840f08df1f11c61f0fddff",
  "9fdf1f08a5fff0b591390401f4ffffff8c89aaf4ff6d64012f2e2323f6272215117bae2ff2fffffff511f1",
  "4f4764ffffff040ff0444f6504f13f040320262722f51531461121ddf9f9440128254120b5911926f323ff",
  "ffff8c89abf4fd0f0401ff0c01012623230401f38c0f018c89c93551f14c454dffffff151ff124030106f1",
  "1f8c8bcb0ff105551111461101fdf999f40109ffffffe5c54c444546ffffffcecdeff4fd4c44454f4c4544",
  "666766666766dd5d55ddfddd7777f74c4f47ffffff444ff44f474546f55f555755444544555555g12/4445",
  "4c6767eea2a32a6223f2ffffffaaabfaf2fb2affffff2a2322333333aaabfaaa2b22aaffaa3333f36e6766",
  "ffffff22fff222272366f77f223322222f227333f3623322g12/236322a291fag12/9a89fbf2f9f8ffffff",
  "2a23f22223g14/8a89f8f315f34e45f4ffffff020ff00203f122f1ff0247f0020ff0fb99fb4711f0dbf9f9",
  "g12/e099f8411df8ffffffcff9fff0fff8ffffff4819f0777ff7455df6c81dffc899f8ff99f9ccddfcffff",
  "ff601fffcc9bfbf0ffff401ff84019ffffffff4219f0d9f9ffffffff61f9f0e4f54cg12/8899aaf4f90800",
  "1f0f0803f0222f22ffffff888988ccddfcf111ff4f554fffffff000ff000130f40f15f4447661021205311",
  "1ff35111ffffff410108214100b0910c001104ffffff999dbff3f91f4011ff2c1144223366101306af3904",
  "88998d3111f5g12/001ff400330500f11f021704ffffff511175465544d9ff9d4f1f0c215114a0f9fcg12/",
  "88c9aeffffff80591f88c98da36b2680f90788690488c99cb359f5cc4d44ffffffa66fff8ccb8df0f93f80",
  "4f06804904f15915e259f4d9f99ff049fcaf4904a0810810f100ffffff8ff9aafff90800210f8a89886223",
  "22ffffffcf4d4f8889883131ff4c4544ffffff040fff010301f0ff1f2223220001005111134f1120fdf99b",
  "f8f9f8f54f44ffff99g12/bf99fbfff9bd3f119f3f33b3ff73f3ff119fbfffb7bf999d3f11f15f57d7ffff",
  "ff3f1ff9ff17911ff19f1f13b11f11915f75d55ff1d1dff999ff119bbfd9f9f49108f11111fffffff99dae",
  "fffffff0110fff1f00f23f22f01122fff900feddccfffffffc5f44fffffff21ffff05325f1f11ffffffff0",
  "1110f11111f25140fdf999f2110afffffff5df5f446544ffffffefcdeefefdccf4454f4c4f4f6667664445",
  "4effffffeccdccffffff5d5555fffffff66ff64447454ff55f44474444454f5555576677f6ffffff46454c",
  "65454fa0a1f82f23f2ffffffc89bfaf6fdff0001ff2a23f2ffffff8889fa8809ffffffff3311f16e67f6ff",
  "ffff000ff00003f540f1ff0003f00001f27111f142f1f0ffffff4ff3f82143f0b39119f22101ffffff9b9d",
  "fbf3f90922430f0f01f12f2f2302010fce4f4d8aa989f315f14e4f45ffffff020ff58b8f8906f15f02030f",
  "020521531115421503fbfbbf42f10923f101g144/b281281f1111ffffff8889baf0f90820014f080100fff",
  "fff40010f8f09008889883111f14c4546ffffff041ff6888b8d8bf99f00030000010251151142f120d9f99",
  "9400108214500a88f08080300ffffffac89eaf8f98808010f080f402a632248030388090088f9883f11f16",
  "e7766ffffff2a0ff00813010aff1ffc0302889988fd55554a5110d9fff948010fffffffa18108011120fff",
  "fffcdcdeef1f90823232f09010023f32201f10fa90900ababaaffffff5d555fffffff050ff001030123f33",
  "f111311614104511111ffffffddf999f1434f254140"]

/-- Packed bitset 48 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask48 : Nat := sunMask% [
  "ffcfddfddg28/dffdffffffff7ffffffffdg17/ddfffffff55ff7fffffff5ffdffdcffdg11/7g10/ddf7g4",
  "50/9fbg21/dg20/7g14/3ff7ff5ff7ffffffff4g23/bfbbffffffff1fb1ffffbbff5ffdg150/ab9ff89b9f",
  "b9g22/dfffffbbffffffbbffbfbbff9bffffffffbfffffcfcfffffff8bfffeg10/bfdfdfffffffffdbff99",
  "g14/dffcabeffffffff999fffdg18/dffffffdfffdffffffb37fff9bg18/7ff7ffffff99g10/d7ffffff7f",
  "f59ffff9fffffff37ff9g14/7ff7ffeffffdffbg19/57fffff9ffbfffffffabffag13/7f7g15/c98g13/bf",
  "478fbf8f8faf59ffbffffffffbffbf6dg12/bff9ddbg32/bffffff376ff7fffffbffffffffbffffffff5ff",
  "ffffc56ff6ffffff07ffffcdfffc8faff9ffffff77fff1ffffff6f7ffcfdffffafaf88ffbf9dg18/d57fdg",
  "14/76fe69fffceg12/df7g21/85ff9fd52fe5afafbbdfff91e73fafffffbfdf7fffa7fffabfbfbf9dbffdg",
  "18/67ffffffffbbffffff37fffbbffffag14/efefffffff05afffffffff8dffbf45ffe4afafabffbfbbf7f",
  "fa3ddfff9ddffffadefbabfbfbbbfffbbg18/ef7fffffffbbg32/6fefffffffbf3ff7g18/afffafffbfb3f",
  "f3fa7ffffffff7g14/dddffdg19/cfffffffffddffffffe7ffe7ffffdg12/7dfffc7ffffffc5fff7ffffff",
  "efffdg13/ddffddg12/cdffffefffffafffaaffbffbg28/bbg24/7f3fff7f6fe7ffffff2g11/67g42/6fb2",
  "ffdffeg62/bfff5f4ffdffffff1f4ff7ffffffbfffff5ffff69fffffff9fff7fdff6dffffdg14/9ff9ffff",
  "fdg29/9g26/dffddfdfffffffff6f3g15/4ffffccf9fffffffff6f3ff2dg17/eg67/1g16/d0fffffffff67",
  "ffdfffffffffbfbf5fbf9fff5f9fffffff455fffadcfffbbbfaebfffbg19/677g15/337fa7bfffaeffffff",
  "ff3g15/233ffeg12/e73fa6g11/7efffe6fbffbfffffff2f7ff6g31/ddfdffdffdg33/efffffffffefeg10",
  "/dfffffdcfefffdfdffddfdfffdfffffffdffddfffefefdfeffffcfffffdg18/cdfffffffffdg30/dfffed",
  "ffffffedg11/dffffefffeedfffedddffffeffffcfdg167/ddffdg19/ddffffffff9fffffffbffeag31/7g",
  "11/dg12/dff9ff9g10/dfff9f7dg153/efffffbfbg21/effffffbg16/bbg12/5fff7g12/5g10/65fffffd9",
  "fffff9fff7bbfff63g10/6fffffa9ffffbb9f9ffbbfbg19/efdfdg13/ebefafdfffcfffffffffbfffdfffc",
  "fffffff8bg10/9fffdfcf8fbfcf8fafffffffefdfcfffffffcg189/dff9ff9g11/bg18/dffffd7fffffff5",
  "fff7g10/9ffdffbdffff9ffdfff5f7fff5fbffbff5fffdf3fff7ffffff99ff99g19/ddfdff9ffd9g12/9bf",
  "f9bg16/efffffffbb9fffffffff8fff9fffffae8f9f89fddfddffdf98dffff9dddfffffffffaf9fb8g35/b",
  "ffffff3fffbfbfffbbg12/df5g11/9fffffffff2fffbfdf1fb5efffff5f9ff1g10/bfffffff7f7fff"]

/-- Packed bitset 49 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask49 : Nat := sunMask% [
  "ffffdg71/ddg19/dffdffdfffdg11/7g10/ddg574/bg191/dg23/dbg59/dg17/dfbg52/b3ffffbg41/dg10",
  "/5g13/bfffbg17/7g37/dg77/9g17/dg58/3g10/bg17/7g18/37g46/bg29/dg22/7bg17/dg23/9fffbg17/",
  "bg11/bfdg11/bfffbg26/7g16/b7ffffbg41/9dffbffffff5g10/bg19/bdffbbg193/7g310/7g142/dg54/",
  "dg113/77ffdg13/5g17/55fffffdg34/77g16/77ffbfbfffbg68/bffbfffffff3g45/dg56/dfffffdg11/d",
  "g14/dffdffffffffdg98/dg17/dg11/dg191/dg17/bg81/9g228/7g23/7ffffffdg10/7bfffffbg10/7g58",
  "7/bfffbbg42/3fffbfbfffbbg36/3fffbffffff5ffffff5ffff5g10/bfffffff7fffff"]

/-- Packed bitset 50 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask50 : Nat := sunMask% [
  "ffcfffffdg80/7g10/dfffcffdg11/7g10/ddg452/dg23/dg35/7fffff7g219/9fdfbg37/bfffbfbfff9g2",
  "5/9g15/bfdfdfffffffffdfff9dg14/dffcefeg177/dg17/bg19/7g33/cfcfff8fcfffdg34/bdg41/3f7ff",
  "7g23/7g11/7ffffff1g11/bfeffbg11/bg11/effffffffefeeg24/df7g20/7dfffcg15/7g21/cfffffdf6f",
  "ffefefffdfffd5efffefffffffdg17/9g41/3fffffbffffag14/efffffffffcg11/afffff4ffff7afeffbg",
  "11/bffffffdg15/bbbg67/efefffffffbg23/afffag11/ag29/dg19/cg22/7ffffdg17/e7ffffffdffff7f",
  "fffffefffdg13/dfffddg12/cfffffeg16/bg56/7fffff6ff7ffffffbg11/6g43/6ff2ffdffeg68/6g27/7",
  "fffffbg16/efffffdg80/dffdg12/6g17/4ffffdcg16/bg86/dg31/dg13/5fffdg13/dg15/bfbg23/6f7g1",
  "5/3f7fffbfffafffffffff7g15/ag17/eg27/bfffffff2f7g87/eg19/cfffffdfdfffffdg11/dfffdfffff",
  "efdg31/cg45/efffffffeg17/efffffdfffedffffffeg220/bg59/9g17/9g162/bg47/bg13/dg27/7fffff",
  "ffdfffffdfff7g23/bg35/efdg19/bg31/cg11/bfffffcfcfffcfcfbg19/cg305/9fffbbg20/dg21/9fffb",
  "bg16/efffffffbg11/8fffbg15/dffdg26/dffag42/3g25/7g21/2fffffdf5ff5ffffff5fdff5g18/7f7ff",
  "f"]

/-- Packed bitset 51 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask51 : Nat := sunMask% [
  "g49/7g26/ddg19/5ffdffffffdg11/7g10/ddg780/bfffffbfffdg25/9g29/dfffddg17/dg181/7g83/9g1",
  "1/bfffffdg58/3g28/7g18/37g10/bffffbg11/bg48/dg22/7g18/dg23/dg35/dg42/7g16/37ffffbg29/d",
  "g11/9g10/7bffffbg11/bffffffddg14/bbg78/bg23/bfffbffffff7ffffbg68/7fff7g23/7g71/bg66/7f",
  "fff7ffffffbg58/3g72/7g11/bg11/bg118/dg168/77ffdg13/5fffdg13/55g14/bg25/77g16/33ffb7bff",
  "fbg25/bg22/7g19/bffbfffffff3ffff7g97/dg14/dffdffdg11/dffdffffffffdg31/ddg81/dfdfffffff",
  "ffdfdg191/dg65/dg33/9g210/bg59/7ffffffbg10/7g474/dg64/dg18/dfffdfffffddg22/bg42/3g47/3",
  "g10/5ffffff5ffff5g18/7fffff"]

/-- Packed bitset 52 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask52 : Nat := sunMask% [
  "ffffdg71/ddg22/dffffffdg11/7g10/ddg766/dg17/bfffff9bg16/dg23/bg17/99g17/dg180/dg21/bg4",
  "7/bg13/5fffbg11/bg61/3g10/bg17/5g18/3g10/dfffffdffffff7ffff3g11/dffffffbfffbg25/dg22/7",
  "9g41/9fffbffffff5g10/b1g12/dg11/bfffffdg23/7g17/3fffffbffffbg36/9g10/5g11/bffffffdg526",
  "/dg42/7ffff7dffffdg83/dg35/ddg16/bdg113/7fffdg13/5fffdg13/5g11/bfffbg25/7g17/7fffbfbff",
  "fbg71/bfffffff3g117/dfffffdg11/dg11/dg31/dg46/dg30/dffffdg227/bg77/9g252/7g17/7fffff7g",
  "388/7g22/bg18/7fffff7ffffbg12/7g144/bg47/3fffffbg41/3g10/5ffffffdffffdg18/7fffff"]

/-- Packed bitset 53 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask53 : Nat := sunMask% [
  "ff8ffbfffffdffffffffdffbffffffff5g11/bfefffcfcbffbffbg16/eg12/1g10/dg12/bg10/efffffddf",
  "fffffffdfd9g164/dg29/cg53/cfffffeg53/cffeffffffff5g11/7feeg10/deffffffff7fffffffeg27/c",
  "ffdff8fadffffffff5ffdffffbfffaf8cffdffdfffffbg41/3fffff7g14/3ff1g17/bg20/bg11/7ff7ffff",
  "ffffbff9ffffffffeffeffdffdg18/7f5fffffffff6f7ffe6fcfffeffffeffffffff7g15/7ffffdg12/6fc",
  "fff6f6ffdffffff6fdffcfffffdg18/dfdg21/7g11/3f3ff70fff8faf9fdeffffffff3fffffffefffffff1",
  "ffff5ffffff9fff9f4f1g15/5f5ff4ffffffff8f9cbfdffdg150/dfdfffffffff9fdg11/6g15/9fffff8fb",
  "g27/cg17/0f0fff0f0g15/dg23/dfdfffffffff9fdg21/6fffff3feg17/bg27/1g11/6f4fffffffff5f5g2",
  "3/efceffffdg19/df7fffffffffefffffffffc6dfffceg36/dfffffdf6ffdcf6fcdffffffff7fefdfffdff",
  "ffffdfffffdfffffbdfdffdffffffffcffaffffffff6g11/bffa1fdfffafbffaffffffff3ff1g12/4ffff0",
  "g12/0ffff3af2ffbg11/5fffff9efcffaffffffff9fdbg16/abffffffcfdfffffffffaffffbg23/bffffef",
  "ffffff9ffff9g10/9f8f8ffb8fff8dffffffcfdfefffffffffcfcdg11/effffdg11/efffffffeg15/e7g23",
  "/7ffffefffffffdffff4ffffffdfffdfdffff5cfffcg19/effffeffffffffbffbg12/bfeg21/7ffff7afef",
  "faafbffeffffff7fbg27/7fffff2f3ff32g11/6f7ffeg12/bffffbff9ffag36/2f3g23/3ff3g12/8ffff8f",
  "fffff3fffff5fcff50f8ffbffffff5f7ff4dffff9g18/dffffdffffffcg23/7ffff7ffffffcf9g11/bffbg",
  "12/6g17/4fbff94f9g14/6g22/cg13/9fdffbffffffdf5fffffffffafbfabffffff8f9fcbg16/efffffff8",
  "ffff9g10/dfef6ff7df3fbdffffffff5ff5g11/9bfdff9g149/eg12/dfdg11/7g15/cfffc7ffffceffffff",
  "ff7ff5ffffefffffffeg17/cfcfffef4fcfffffffff5ff4dfffffffdffcffdfdfffffcfdfffdfffffffeff",
  "fefffffff6g15/eg19/7fffffffffefffffff4g15/dfefffffdfffedffffffcffff4ffffdg159/dfdfffdf",
  "ddffffffffdfeeg20/7fe2ffdffafffffag16/eg23/dfffffffff5fd9ffffffff5fe4ffffd9g18/dg11/ef",
  "eg11/4g15/cfffceg35/eg12/cf4ff7ef6fefffffffef7ff6ffffffefcfdfffffffffbg17/dfffffffff7g",
  "17/9fdfff9f9fffffffff7g29/5fffff1f9fff1f9fffffffff5g17/bfdg21/9fdffbffffff6f4fffffffff",
  "ef3fb3g20/3ff3g12/cg11/7fffff0f0fff0f0fbfffffff4f5ff7ffffbfefff9bffff9bg148/efdffffdff",
  "ffffbfffbfffffffeg17/cfffaf8fffeeg11/dffffefffffffaffffeffffff9fffbf8ffffd9fffbfffffff",
  "cffffcffffbdefffacffffffff8ffag12/bfffeaffffffff6fffffffff2fffaf4fffffafbfeaffffff7f3f",
  "f9ffffefffffff2ffff8ffffff1fffbffffffb8f9fe9ffffff5f5ffdg20/cffedfdffdg18/6f6fffffffff",
  "affffa0fffffaf9ffag36/3fffff9f1ff9ff6ffdg26/dffd"]

/-- Packed bitset 54 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask54 : Nat := sunMask% [
  "ffcg29/5g13/eg42/7g10/dg29/ddg332/5g13/eg11/dfffffffff7fffffffeg27/dfffff9fag17/bg18/b",
  "g47/7g14/3ffdg38/bg183/dg41/bfffbfffffdeg24/9g15/bfcg33/dcbffffdg176/6g15/bfffff9g47/8",
  "f4fff0f0g39/dg41/3g19/bg27/1g49/efeeg24/df7fffffffffeg10/7dfffceg36/dfffffdf6ffdefefeg",
  "13/dfffdg19/dg25/eg14/ebfffffbffffaffffffffbffdg12/cg17/8ffff7afaffbg17/9g14/9fdbg26/d",
  "fffffffffeg33/efffffff9g15/9fffffff8fff8g23/cdg11/effffdg19/eg15/eg29/efffffffdffff7g1",
  "0/dfdffff5ffffcg19/eg59/bffffbfffffeffffffffbg27/7fffffafbg38/bfffffeg36/eg25/3g15/ag1",
  "1/3g10/76fag20/9g96/6g17/cffffd4fdg75/eg41/cg23/df3g29/dg179/7g20/7g14/7g15/eg17/efcff",
  "fff4fcg24/effdfdfffffffdg23/eg45/efffffffeg17/efffffdfffedg182/dfdg35/eefffffbg46/dfff",
  "ffffff5fd9g16/d9g18/dg25/4g56/eg12/cf4fffef6feg19/efffdfffffffffbg27/7g23/9g41/dfffff9",
  "f9fff1f9g63/ef4fffffffffeg25/3g15/cg17/8f0fff8f0fbg19/efff9bffffdg197/bg18/dg24/bfffbf",
  "bffffdbfffbg17/bdffffbdffffffffcg29/efffffffffefffefffffffbfffeaffffffffbffdffffefffff",
  "ffbg11/bfffbg45/dffeg24/efefffffffffeffffe3g47/3g13/6ffdg30/"]

/-- Packed bitset 55 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask55 : Nat := sunMask% [
  "ff8g17/dffbg20/bfefffdfcfffbffbg29/9g10/dg23/efffffddffffffffdfd9g164/dg29/dg53/cfffff",
  "eg53/eg23/7g13/dg45/effdffefedg16/bfffaf8dfffffdg53/7g17/3g17/bg32/7ff7g26/dg35/7fff7g",
  "35/7g19/dfff7f7ffdffffffffdffdfffffdg20/dg35/3ff77fffdg31/7g15/9fff1g15/7f5ff5ffffffff",
  "bf9dffdffdg150/dg41/dg35/cg17/cfcfff4fcg15/dg37/dg27/3g47/3g25/7g23/efcg37/efffffffffc",
  "7g48/dffffdcf6fcdffffffff7fefdfffdg12/dffffffdfdg11/dffbg20/bffb7g10/bg11/9g12/dffff9g",
  "12/dffffbg23/9fffffbg10/dg17/abg23/bg23/bffffefffffff9ffff9g10/9fcffffbcfffcdg10/eg11/",
  "cdg53/7g23/7g12/dffff5g10/dffffff7dg82/7effffbg48/ef7ff36g11/6f7g20/bffbg39/eg28/3g12/",
  "effffdffffff3fffffffeff7ffefffffffff7f7ff5fffffbg18/dg40/7g36/6g17/cffffdg40/dg15/dffb",
  "g32/dfdbg24/9ffff9g12/ef6ff7ff7g11/5ff5g11/9bfdff9g164/dg27/cffff7g17/dg12/eg23/ef4g11",
  "/5ff5dg10/dg12/dg15/eg23/eg37/cg17/efffffffffedg11/5g164/dfdfffdfdfffffffffdfeg21/7fe7",
  "ffdg49/dfffffffff5fddffffffffdfeg25/dg41/cfffcg49/dffff7efffefffffffeffff7ffffffeg31/d",
  "g35/9g39/7fffffdf9fff5fdfffffffff5g43/dg21/eg53/7fffffcfcfff4f4fffffffff4f7g13/dfffffd",
  "g435/eg45/2g47/3g13/6g33/"]

/-- Packed bitset 56 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask56 : Nat := sunMask% [
  "ffcg43/eg53/dg29/ddffffffffdfddg400/eg17/bg18/bg47/7g17/dg62/bff9g14/dg104/dg17/dg64/b",
  "g47/9g35/9dfffffdg150/dg41/bg53/8fcfffcfcg81/3g47/1g49/efcfffffdg31/eg10/7ffffeg37/dff",
  "fffdf6fffcfefcdg12/dfffdg12/dffffffdfdg35/bffbffffffffbffbg24/dg46/9g16/dg37/ag33/efff",
  "ffff9g15/9fffffffcfffcg23/cdg52/eg29/efffffffdffff7ffffffdfffdfdffff5ffffcg19/eg13/bg4",
  "5/bfffffffbg45/afbfffeg37/bffbg36/afbg39/eg19/eff5ffeg20/bg96/6g17/cffffdcg77/eg41/cg2",
  "56/7g30/eg17/cfcfffffcfdg13/dg13/dfdfffffeg61/7g17/6g23/dfffedg184/dg35/ebfffffbfffffb",
  "g16/eg23/dg29/d9g18/dg95/cfffffefffeg19/eg67/9g39/dfffff9f9fffdfdg75/efffbg37/cg17/cf4",
  "fffcfcg21/efff9bffffdg197/bg18/dg12/bg11/bfffbfbg27/bdffffbdffffffffdg39/bfffbg12/bg11",
  "/dg12/3g11/3fffbg45/dg45/3fffffffdg39/3g13/effdg30/"]

/-- Packed bitset 57 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask57 : Nat := sunMask% [
  "g44/bfefffffeffffffbg29/9g23/bg16/ddffffffffdff9g332/7g13/dfffffffff7g41/dg19/bfffbfbg",
  "54/3fffff7g14/3ff7g17/bg20/bg11/7ff7g26/dg35/7fff6g19/7g33/6fffff6f6ffdffffffeg10/dg18",
  "/dfdg33/7f3ff76fffag15/3fffffffefffffff7g15/9f4f1g15/7f7ff7ffffffffaf9dffdffdg162/bg29",
  "/bg35/cg17/0f0fff0f0g15/dg23/dfdg39/3g19/bg27/1g11/6f4fffffffff7f7g63/efffffffffe7dfff",
  "dg37/dfffffdf6ffdef6fefffffffff7fefdfffdg19/dfdg14/bg20/bffbbfffffbffffbffffffff3ff5g1",
  "2/dffff1g12/1ffff3bf3ffbg17/9g34/abg23/bg28/efffffff9ffff9g10/9f8ffffb8fff8dg10/eg11/c",
  "dg53/7g23/7g12/dffff5g10/dffffff7dfffdg49/bg23/7ffff7affffbbg11/7fbg33/2f3ff36g11/6f7g",
  "15/bffffbg42/6g25/3ff7g12/cffffdffffff7fffff5ffff70f8fffffffff7f7ff7fffffbg18/dg35/7ff",
  "ff7g36/6g17/4ffffd4g16/7g41/bg18/efbfebffffffdfffdg17/efffffffdffff9g12/ef6ff7df3ffdff",
  "ffffff7ff7g11/9ffdff9g197/7g30/eg23/ef4g11/7ff7dg10/dg12/dg15/eg53/efffffffcg17/efffff",
  "dfffedffffffeg175/dfdg11/eg21/7fe3fffffbg46/dfffffffff5fd9g10/e7g24/dg11/eg29/efffeg49",
  "/dffff7efffefffffffeffff7ffffffefffdg61/9g41/5fffffff9fff1f9g101/3g15/cg11/7fffff0f0ff",
  "f0f0g25/9fffff9g167/bg29/bg18/dg28/bffffffdffffbg23/bdg48/6fffeg19/7f7fffffffefffffff7",
  "g11/5g11/cfdfefffffff7f7g27/dg35/effffb2fffffbffffbg36/3g13/6ffdg30/"]

/-- Packed bitset 58 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask58 : Nat := sunMask% [
  "ffcf6ffddg37/eff77f7g21/efeg12/7f77f77f5ff5g14/7ff77g10/ddg448/5bg25/5dg17/7f77g13/97f",
  "fdg19/9dfd9g37/9dfd9g156/9fffbg37/bfffbfbfff17g24/8ffffedfffdfafffbf8fffafffffffdfff9d",
  "g16/dcaffff5g146/ef8fddff9g21/eg15/bbffbf9fffcffffffffbg22/dddfdff9ff9f8fcf9f8fcfafd9d",
  "f9ffffffffbffbfc9ff9g14/7fff7g36/3f7ff7g35/7777ff737g33/bfffffaffffffffefceffff5g19/d5",
  "7fffffffffefffffffff77dfff46g31/d7f55c5ff7fdf6f4fefefeedf7fd5ffffffddffdfdg17/1dfffdg1",
  "9/7eg14/a37ffffbffffafffffff5ffffefefffffffffcfffffddfff507ffff8ffff6afeffafffffdfffff",
  "ffdfff9ddg14/9bbg23/cfdfffffffffafffag25/efefefffffff9ffffffdff99ffff9fffffff8fff8fddf",
  "ffdfffffffdfffffddfddffffffffdffff55fd7g18/cfdg13/eff77f77ffff77fffffff77fffffffefffff",
  "ffdffff7dfdff5cfff5fdf5ff5ffdfcfd55f55g12/cddfffefffefffff6bfffffbg41/bg14/7fffefefeg1",
  "4/7ff7767ff7fafffeeefffeeg26/6fe2fffffeg36/ag25/7fffefefffffffff2ffff77f7ff3afffffefff",
  "f4efeffag17/9g19/bfff9g56/dffdg12/6fffffdfdffbfbffffcffffccg77/eg41/cfffff5dff5f45ff5f",
  "ffffffdfffff577f5g13/dddg13/2f3f7g21/6f7g15/3f7f7fbfff6fffffffff7g15/ag17/afff2fffffff",
  "ff7g13/bfefffbf2f7g34/77g19/77g14/7fffeg11/effffffddfddfdff7fffcfceffcfcfffdfddfffffff",
  "dffdffddffeff4fceffffeef7ff7g19/45g26/6fffffff75ffffefffefffffff6fffff55ff75f7ff7fffff",
  "eedfffecf5ff77fffffffdg170/75g19/dg11/bffeaf7fff3fffffag16/eg14/5ff75f9g17/3fff5g11/9g",
  "18/d5ff7g20/d5g13/eef77f7g36/ed55ffdffffffcf5fcfcfffcfddffdg13/cfdfdcg12/bg23/77g22/9g",
  "13/dg21/5ddfffddffff9fdfffdfdfff77g22/39dg10/3fff5g18/efcfffffffffaffffbf3ffffdg12/3df",
  "fdg12/8ffff7dfdffff7ffff8fcfffcfcg21/cffff9fffff5g290/cfef195f31g20/6fffffffffafffafff",
  "ffff9fff22ffffffffdffdefffefffffff3ffff7f95f310fffbfffff26fffffffd5ff5g26/dffag24/ef7g",
  "15/3g41/5f7ff52g16/c5f5ff5g18/6f7ff5"]

/-- Packed bitset 59 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask59 : Nat := sunMask% [
  "g97/5ffdg18/7g10/ddg448/dg331/bfffffbfffdg55/dfffddg16/dceg198/bg47/dg17/9g11/bfffff9g",
  "58/3ffff7g42/37g39/ag10/cg25/d5g10/eg10/7dfffcg37/c5g10/efffeg19/dg42/7g15/affffffbg41",
  "/cg35/ddg40/eg11/ag65/ag65/cg15/eff7fff7g22/eg19/efffdg13/ddffddg12/cdffffeg77/efffeg6",
  "6/6fffffeg36/ag29/eg23/ag34/9g83/dg36/eg77/eg53/75ffdg13/5fffdg13/ddg14/ag25/6g17/3fff",
  "ffbfffeg71/bfffffff2g77/eg24/dg14/dfffffdg11/dffdffffffffdffffffeg24/c5g34/7fffffefffe",
  "g20/7g14/edfdfff7fffffffdg191/dg11/bffeag49/dg33/9g210/bg42/dg16/7g23/bbg34/eg11/bffff",
  "ffbffffdg53/eg23/dg341/bg11/bg41/bg10/7fffffffdfff5g29/ag24/eg17/3g47/2g17/5ffff5g18/7",
  "fffff"]

/-- Packed bitset 60 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask60 : Nat := sunMask% [
  "ffeg43/eg869/bg84/eg342/3g47/3g51/eeg36/eg15/eeg36/efffffff7fffefefeg78/ag11/eg36/6g89",
  "/ag33/eg31/efffeg77/eg29/eg19/eg15/eg19/eg107/6fffffafffffeg40/eg36/ag67/eg20/bg114/ef",
  "ffffeg77/eg355/efeg24/eg10/eg53/efffffff7g45/eg221/eag11/eg71/bg114/ef7fffefffeg19/eg1",
  "13/bg83/eg59/ag29/effffbg336/bfffbg11/bg37/3g52/ag42/3g47/2g47/"]

/-- Packed bitset 61 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask61 : Nat := sunMask% [
  "ffffeg41/eg29/eg20/7g545/bg65/bg206/bg53/ag30/eg301/7g40/3g41/77ffff37g50/eg37/eg15/ee",
  "g36/efffffffffefefffeg37/7g40/affffffbg12/7g28/eg77/eg11/afffbg47/bg13/eg42/7g22/eg15/",
  "eg20/7ffffffffeg19/eg15/eg19/efffffefffeg77/eg65/effffffeg36/ag47/7fffffag34/bg114/eff",
  "fffeg77/eg54/7g50/ag25/eg17/3fffffbfffeg43/afffag23/bfefffbf2g111/efffffeg29/efffffeef",
  "7g58/77ffffffffeg13/77fffff7fffffffffeffffeg218/bffeag11/eg31/7g39/bg58/eeg64/eg24/eg6",
  "0/bg35/7g11/bg48/7g22/eg11/affffff3g17/3g34/ag371/bg48/bffff3g52/ag24/eg17/3g47/2g47/"]

/-- Packed bitset 62 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask62 : Nat := sunMask% [
  "ffcfeg41/efff7g25/eg12/7g10/dg18/7g10/ddg448/dg45/7g17/7g225/dg41/bfffbfbfffdg25/bg11/",
  "afffbfcg11/dfff9dg16/dceg197/bfffff9g47/8fcfff8fcfffdfdg75/3f7ff7g35/7ffffff3g40/affff",
  "ffffefceffffdg19/df7fffffffffeg10/7dfffceg36/cfffffdf6fffefefefdfffd5ffffffdfffdg19/df",
  "fffdg35/e3fffffbffffeg24/cg11/efffff8ffff7g40/9bg24/cfdfffffffffeg33/efffffff9g15/9fff",
  "ffffafff8fdg19/dfddg16/dg19/cg15/eg29/efffffffdffff7ffffffefffdfdffff5ffffcfdffffdg12/",
  "efffffeg58/bg42/6g43/6ff2fffffeg36/eg25/7g15/ag11/ag10/7efeg20/9g23/dg59/dg12/6g17/cff",
  "ffdcg77/eg41/cg23/dfffffdfffdg15/dg13/bg25/6f7g15/3f7g17/7g15/ag17/eg27/bfffffff2f7g87",
  "/eg19/cfffffcfcfffffdg11/dfffdfffffefdg31/eg45/efffffffeg23/dfffedg185/dg34/eefffffbff",
  "fffeg16/eg54/9g210/9g41/dfffff9fdfffdfdfff7g23/3g35/efdfffffffffeg41/cg17/8fcfffcfcg21",
  "/eg307/dffdg42/bg29/bg11/bfffbg15/dffdg26/dffag24/eg17/3g47/2g16/d5fdff5g18/7f7fff"]

/-- Packed bitset 63 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask63 : Nat := sunMask% [
  "ff8fcfffd9fbffffffffbffffff9f9ff8fffffffd5ffefe7ff6bebfffdcfff9bcfffffffffcdcdffffffff",
  "3ff7fffffffff9dfff8ff9ff1fd3fffff3fffffffff9ddffffebg296/89dfffbbg10/efbffffbffff4dg10",
  "/6g12/ddfff8fbfff5fffff4dg10/7g12/bffffefffff8b9fffffffffbbfffff99fffabbffffd9fbfbfffa",
  "fbg20/8ffbg14/7ef6ff6ffffffafaffeff3ff7ff7ff5ffffffaf6ffeg20/7ff7ffbff3ff3ff2fffffbg16",
  "2/8f9faeffffffafbfaffffdfddff9g14/afffafbff9dfdfdffdffb9ffffcfcfffffff9g14/99fdf9ffdg1",
  "5/bfeffffffff8ffcbff9g154/dbafffffffbfbg11/67g14/aff3affffbefefabaf3f7g15/cf6g12/dbf0f",
  "0fff0f0fff5f91bfffffffdff9bfffffafffffffafa9ffcf99ffffffffbfbffbfffdfdfffffffff7f76ff7",
  "fe3f6ffafffbfacfcffebfbbffff47f4ffffff6f6ff7ffffff0ff5ff8ffff96f47f5ffffff7f33f3ffffff",
  "4ff3f8ff5ff7afafeg25/df2ffffffffdefffe6ff6fe6dfffce8fff89fffffdff7g21/8fffbf8f2ff1af2f",
  "abdfbf91ef3fafdfffdfdf7ffffffff3bfb9ff8fb9feg17/d6f2dfffff7f7ffeffebf73fbbffffag14/67f",
  "cffffffcf7ff6fffffffff9ff4f6ff72f27f3ffb7f1ffbff7dff9f9cff9ffffffffbf99dfaffbabg10/abf",
  "fffffff11ffffffddeff7f7bf63f39fffffafafebbf51f5ffc5cdffffff9f7ff7ffffff8ff99f8f8ffb8ff",
  "385ff9f93ff3fa3ffffffff11c9ffffffeffdffcffdcfffffffefffeffffdfdcff5fffff7d5fff7e7eff7e",
  "6dffddfdfffdffffff7ffffefffffffdffff6ffffffefffdfdffff5cff7c7dff5ddg12/cff5fffff7g11/b",
  "faffffffbfaffag15/7ff7ff7ffaffbfabffbfabffffb3fb3ffff6ff6ffffffeffff6ffffff6ff7ff2f3ff",
  "3ffffffffbff37f3bg14/3f73f3bf99g14/bffffbfff9f8g11/77f6g23/1df7ff4ff4ffffffdf6ff7fffff",
  "f7fffff1ffff31f8fffff99fb7f3bf6dffbf9g14/ddffeffdg19/dg11/57ffff76ffff7g14/dffdffddfff",
  "fffff6g17/4fdffd4fdfffffffff6ffff7g12/7ffdf7effdg14/efffeffffbff4f1g11/6fefffffffdffdc",
  "fcfdg11/77efffffffcf2g12/5df4f4fff5f27ef5fd1dfff73ffffffff5ff1df7f55ffffdfdfeffdg17/df",
  "f6f7ffffff7ff6f77ff7f77effffdcfffffef7f55g14/ef7g12/ddfeg11/7fd5g12/dfffffff7f55ffeg29",
  "/ef5dffffffffef6fe6g12/efcfdcff7ff7ff5fc4ffffffef6g12/dffef4fffff4fcdfffdd5ef7ff6fffdd",
  "fff4dfeff5dd7aff9g23/bf8cff9fffffffdfffffeg12/affbaabff9ffffffecffffff8g15/bfaffffb9ff",
  "be9dffdbbeffbfbfff9bffff9f8g10/dg13/bfbffbfff9fd7f35fffff7f7ff77f7ffffbfbfffffbf9bffff",
  "1ffdff57d7ffffff3f3fffffffff3ff3bfffffffff1b915ff5f5g18/bfd9fbff99dfff99dbffffffffbfee",
  "ffffffff99ffffffd5ff7feefffbfaffffffffdfccg20/7g12/9dfffffffff13d1ff99d1ff73e2fff9d9ff",
  "f9caffffffffdfdfcfffeeffffffffeffffffdfcff45ffffffdfffffff6ff7eeg20/55dfffffffff6ffeff",
  "ffffcfffdf5f4ff74f47cf5fd5d7ef77f6ffffff4f4fcf7f57dfbfadffbfbbfaffffffffbffafffdff7fa3",
  "fffffff7ffffffbfebfa9ffdffffffff3f9ffffffff6ffffffffeffeffffff5fffff1f8fff1f9ff37f9ff9",
  "7ff3f2ffffffdffffc3ff3ffbf99dfffb99bg18/6f43fffffff7g18/afafbbff15f7ff5fd5ffffff4ffff7",
  "ffffff0fffff0f0fff0f07g20/4fff99fff593g154/9g11/bffffffdg10/ddg10/bg11/9dfffff5ffffd7g",
  "11/7g10/9ffffff5ffff9fffffd5fffff7ffffbfffff9dffffffafafff8f9baaffffffefffeeffffffcf89",
  "ffffffffefefefffffff9ff9eafffba8g10/efffffffbfbfffffffff8fffbffffffb8f9be9ffddfdffffff",
  "dffff9g12/af89g23/9f96f23fffffff5efffff2ff3ffbff9fag14/55g10/3fffffffff2ff3ff9f1ff56f4",
  "3f55f93f1ffffffdff9f9ffffff7f75ff"]

/-- Packed bitset 64 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask64 : Nat := sunMask% [
  "ff8fcfff99fbffffffffbffbfff9f9ff8fffffffd5ffefe7ff6bebfffdcfff9bcfffffffffcdcdffffffff",
  "3ff7fffffffff9dfff8ff9ff1fd3fffff3fffffffff9ddffffebg296/89dfffbbg10/efbffffbffff0dg10",
  "/6g12/ddfff8fbfff5fffff4dg10/7g12/bbfffefffff8b9fffffffff3bfffff99fffabbffffd9fbfbfffa",
  "fbg20/8ffbg11/7ff7ef6ff6ffffffafaffebf3ff7ff7ff5ffffffaf6ffeg20/3ff7ffbff3ff3ff2fffffb",
  "g162/8f9faeffffffafbfaffffdfddff9g14/affbafbff9dfdfdffdffb9ffffcfcfffffff9g14/99f9f9ff",
  "dg15/bfeffffffff8ffcbff9g154/dbafffffffbfbg11/67g14/2ff3affffbefafabaf3f3g15/cf2g12/9b",
  "f0f0fff0f0fff5f91bfffffffdff9bfffffafffffffafa9ffcf99ffffffffbfbffbfffdfdfffffffff7f76",
  "ff7f63f6ff2fffbfacfcffebfbbffff47f4ffffff6f6ff7ffffff0ff1ff8ffff96f47f5ffffff7f33f3fff",
  "fff4ff3f8ff53f7afafeg25/df2ffffffffdefffe6ff6fe6dfffce8fff89fffffdff7g21/8fffbf8f2ff1a",
  "f2fabdfbf91ef3fafdfff9fdf3ffffffff3bfb9ff8fb9feg17/d6f21fffff7f7ffeffe3f73fbbffffag14/",
  "67f4ffffff4f7ff6fffffffff9ff4f6ff72f27f3ffb7f17fbff7dff9f9cff9ffffffffbf99dfaffbabffff",
  "ffffbfabffffffff11ffffffd5eff7f7bf63f39fffffafabebbf51f5ff45cdffffff9f3ff7ffffff8ff99f",
  "8f8ffb8ff385ff9f93ff3fa3ffffffff1189ffffffeffdffcffdcfffffffefffeffffdfdcff5fffff7d5ff",
  "f7e7eff7e6dffddfdfffdffffff7ffffefffffffdffff6ffffffefffdfdffff5cff7c7dff5d5g12/cff5ff",
  "fff7g10/bbfaffffffbfaffag15/7ff7ff7ffaffbfabffbfabffffb3f33ffff6ff6ffffff2ffff6ffffff6",
  "ff7ff2f3ff3ffffffffbff37f3bf7g12/3f73f3bf99g14/bffffbfff9f8g11/77f6g23/1df7ff4ff4fffff",
  "f5f6ff7ffffff7fffff1ffff31f8fffff99fb7f3bf6dffbf9g14/ddffeffdg19/dg11/57ffff76ffff7g14",
  "/dffdffddffffffff6g17/4fdffd4fdfffffffff6ffff7g12/7ffdf7effdg14/efffeffffbff4f1g11/6fe",
  "fffffffdffdcfcfdg11/77efffffff4f2g12/1df4f4fff5f23ef5f91dfff73ffffffff5ff1df7f51ffffdf",
  "dfeffdg17/dff6f7ffffff7ff6f77ff7f77effffdcfffffef7f55g14/6f7g12/5df6f7fffffffff7fd5g12",
  "/dfffffff7f55ffeg29/ef5dffffffffef6fe6g12/efcfdcff7ff7ff5fc4ffffffef6g12/dffef4fffff4f",
  "c5fffdd5ef7ff6fffddfff4dfeff5dd7aff9g23/bf8cff9fffffffdfffffeg12/affbaabff9ffffffecfff",
  "fff8g15/bfaffffb9ffba9dff9bbeffbfbfff9bffff9f8g10/dg13/bfbffbfff9fd7f31fffff7f7ff77f7f",
  "fffbfbfffffbf9bffff1ff5ff57d7ffffff3f3fffffffff3ff3bfffffffff1b915ff5f5g18/bfd9fbff99d",
  "fff99dbffffffffbfeeffffffff99ffffffd5ff7fe6fffbfaffffffffdfccg20/7g12/9dfffffffff13d1f",
  "f91d1ff73e2fff9d9fff9caffffffffdfdfcfffeeffffffffeffffffdfcff45ffffffdfffffff6ff7eeg20",
  "/55dfffffffff6ff6ffffff4fffdf5f4ff74f47cf5fd5d7ef77f6ffffff4f4fcf7f57dfbfa9ffbfbbfafff",
  "fffffbffafffdff7fa3fffffff7ffffffbfebfa9ff9ffffffff3f9ffffffff6ffffffffeffeffffff5ffff",
  "f1f8fff1f9ff37f9ff17ff3f2ffffff5ffffc3ff3ffbf99dfffb99bg18/6f43fffff7f7g18/afabbbff15f",
  "7ff5fd5ffffff4ffff7ffffff0fffff0f0fff0f07g20/4fff99fff193g154/9g11/bffffffdg10/d5g10/b",
  "g11/9dfffff5ffffd7g11/7g10/9ffffff5ffff9fffff95fffff7ffffbfffff9dffffffafafff8f9baafff",
  "fffefffeeffffffcf89ffffffffefefefffffff9ff9eafffba8g10/efffffffbfbfffffffff8fffbffffff",
  "b8f9ba9ffddfdffffffdffff9g12/af89g23/9f96f23fffffff5efffff2ff3ffbff9fag14/55g10/3fffff",
  "ffff2ff3ff9f1ff56f43f55f93f1ffffffdff9f9ffffff7f75ff"]

/-- Packed bitset 65 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask65 : Nat := sunMask% [
  "ffffdg71/ddg29/dffdfd7fffff7g10/ddg358/dfffffffffdfffffdg35/dg19/9g11/9fffffffffbg41/e",
  "ff7g14/bffffffff5g38/bff3ffbff3fffffbg164/9faeg40/efffffdfffffffffbfffffcfcg23/bfffdff",
  "dg26/dffdg160/bg37/efffag47/bf4fcfff4fcfff5fffbg11/bg19/eg41/3feffffffffbg17/5g18/2fff",
  "ffeffffdeffffdffffff7ffff3ffffff7ffffdfffff7bg29/dg19/eff6dffffeg36/8fffffdfeff5efefff",
  "ffff91ffffffdfffdfdg10/bbfffff8fbffeg18/7g17/bffffbbffffag14/eg27/4fefffefefffffbfffff",
  "bfffdffff9g18/efffeg57/dffdffefcg19/cfffffdfdfffffffc5ffdfd7ffffe7g11/dg12/efffeg37/eg",
  "27/eg19/eg259/9ffffffff5g24/5ffff7ffffffff9fff7ffff7dg23/eg61/dffdffdg27/cfdffdcfdg32/",
  "7eg53/dfffcg41/df4fcfffffffff5fdfdg13/5fffffffdfffffffffeg23/7g17/7fffffffffdfffffffff",
  "dg31/dfeg13/dg21/7fdg77/dg27/efcfffffdfdfffffdfefffffffffdfffdfffffdfdfeg29/dg45/edg24",
  "/efffffdfffeddfffffeg175/9ffbg41/ag56/dff5ff9ff9ffffe6fffff9g162/bg61/9g27/5fffff5fdff",
  "f7fdfff7fbfff7g11/dg15/dfffbfbg19/7g37/bfffffffdg19/2fffff4fcfff4fcg21/5g231/d7g22/9ff",
  "ffff5ffffdffffff5fffff7ffffbffffffdg150/ag47/2fffffbg19/dg21/2fffffdfdff56fffffdf9ffdg",
  "11/dffffff7fffff"]

/-- Packed bitset 66 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask66 : Nat := sunMask% [
  "g11/bg20/cg20/bg10/dg11/ddffffffff3ff7g23/bfffff3g10/ddg308/bg13/bfffffffffdg11/7g13/d",
  "fffffffff5g41/dg19/bfffbfbfffffdg54/7ffffffffbfffff3ff7g14/7g29/bff3ff7ff7g170/dg43/eg",
  "23/cg23/dfffdffdg17/effffffffeffcg158/dfffffffffbfbg11/eg15/ag13/eg21/cf7g15/0f0fff0f0",
  "fff5fdfffffffffdg23/df9g11/bffbg23/e3ffffeffffffefcffeffbffffffff7g18/1g11/6f5ffdfffff",
  "f7f7ff7g11/ag48/efffffffffe6dfffdfefffcg31/dfffffdf6ff5ef6fefdfffd5ff7fefdfffdg19/bfbg",
  "23/eg11/effebfffffbffffbg24/ef7ffeg12/6f6fff2f2ffbffbg14/beg17/bffffbg10/abffffffffdg2",
  "1/9fffffffeg13/efffffff9g17/8fcfff8fff8dffdf9bffffeg11/cdg16/dg36/7ffffffdfffdg12/7g12",
  "/dffff7g10/dffffff7dfffdfdffffdg42/bfag21/7fffffaffffaffffffbffffb7fbffffffff7g18/7fff",
  "ff2f3ff7ffffffffbff77f7g15/bffffbg42/7g25/1ff7fffff5ffffffdfeff7ffffff7fffff1ffff79f8f",
  "ffffbffb7f7ff7dffffbg59/7g36/eg17/cffffdcfdfffffffffeffff7g40/efffffffffdg11/6feffffff",
  "fdfffdfefdg13/efffffffcfag13/df6f6fff5f3fff5fffdfff7g17/dg207/efcffcff7ff7ffffcfffffff",
  "ef6g15/efcfffff4fcfffffd5ef7ff6ffffdffffffeffdfdg61/afffaag10/edffffffeg15/bfafffff9ff",
  "fe9dfffbbeg175/dfdbg10/eeffffffffdg11/7feefffffag10/ddg34/dfffffffff5fd9ffdff1ff7ff6ff",
  "ffd9ffffcbg12/dg41/effffeg22/dg12/eg12/dffff7efffefdfffdfeffff6ffffffefffdg15/bg11/bff",
  "fffffff7g23/bg11/7f9g27/5fffffff9fff1f9fff7fbfff7g17/bg15/9g19/7fcg27/afafbfff1fffffff",
  "dfffffffcg11/5fffff0f0fff0f0g21/efff9fffff9g155/9g11/bg29/bg11/9dfffff5ffffd7g11/7g10/",
  "9ffffffdffff9fffffddfffff7g10/9dg180/7fefffffffffefffff2fffffbffffbg36/3fffff9f9ffdff6",
  "ffdff9ff9g24/"]

/-- Packed bitset 67 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask67 : Nat := sunMask% [
  "ffcg73/eg12/7g10/dg18/7g10/ddffffeg297/dfdfffbg23/dg25/dfffffffffdg41/9fbfffffffffbfff",
  "ffffbg11/dg51/7ff7g14/3g47/bff3ff3ff3fffffbg162/9f9fbg37/afffafbfffdfffffffffbfffffffe",
  "fffffff9g15/bfdfdg29/9ffcbg197/ag53/0f0fff0f0fff5g35/dfbg39/3f6ffeg14/bffffffff7g11/7f",
  "fffff0g11/efeffdffffff7ffff3g11/8ffffffffefeg25/df7g17/6fe6dfffceg36/cfffffdf6ff5ef6ff",
  "fdfffd5ff7fefdfffdg19/9fbg39/bfffffbffffag24/cffff6g12/4ffff7afaffbffbffffffff7fffff9e",
  "g13/9fdfbg25/dg21/dg21/efffffff9g15/9fffffff8fff8fff9f9bffbfabffffffffdfcdg16/dg19/cg2",
  "7/dg17/efffffffdffff7ffffffefffdfdffff5ffffcfdffffdg12/eg22/bg41/afffffeffffff7fbfffff",
  "fff7g18/6fffff2f3ff7g14/bg20/bffdg65/1ffffffff7ffffffdg17/5ffff71f8fffff9ffb7ffff6dfff",
  "f9g80/dffdg12/6g17/4ffffd4fdfffffffff6g77/dfffcg41/dfffffff5f3fff5fffdfff7g17/dg179/7g",
  "35/7g15/eg17/efcfffff5fdfffffdfef7fffffffdfffdfffffdfdg31/eg45/efffffffeg17/efffffdfff",
  "eddfffffeg175/dffbg20/dg20/ag56/5ff9ffdff9ff7fe6fffff9g18/dg25/5g15/efffeeg35/eg12/df4",
  "fffcfcfcfdfffdfef7ff6ffffffefdfdfffffffffbfffbfbg45/9g13/dg27/5fffff1f9fff1f9fff7fbfff",
  "7g17/bfffffff9fdfffffbg19/6f5g35/3g15/4g11/2fffff0f0fff0f0g21/efff9g203/bg18/dfffff7g1",
  "1/7g10/9ffffffdffff9fffffd5fffff7ffffbfffff9dffffffffefffbf9fbbg42/bfffebg16/efffffffb",
  "g11/8fffbfffffff8f9fe9ffdffdg26/dg45/2g47/2fffff9f1ff5fffffd5f9ff1g24/"]

/-- Packed bitset 68 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask68 : Nat := sunMask% [
  "ffbffffffbfbg15/bg12/d5g22/dg11/ddg34/d3fffff3g10/ddg302/bg19/bg39/9fbfff5g41/dfdg17/9",
  "g11/9fbfbfffffbg41/efffffffffefbffeff3g41/7fffffbffbff3ffffffffbg454/afffffffbfbg27/af",
  "ffafffffffefffaf3f7g31/bf0f0fff0f0fff5g15/bg13/afabffffdg11/bffbg15/7f7ffffff3feg15/bf",
  "bbfffffff4g18/3ff7ffbffff96f57f5ffffff7f33g16/5ff7bfbg47/eff6dfffdfefff89fffffdg24/9ff",
  "fff8f2ff1af2fbbffbfd1ffffffdfffdg12/bbfbbffffbbg20/7g20/7fbbffffbg15/7feg24/6fefffafb7",
  "fbffb7ffffbffffffffbg34/eg17/ddffffffffeg20/dffffcdg18/dfffffcfcfffdfffcdffdfdfffffeg1",
  "9/efffffffffcfffffffefffefffffffdff7fffff7d5g12/dfffdfffffdffffff7ffffeg23/dfdffff5cff",
  "fffdff7fdg168/bfbg15/bg22/7g26/1g33/1ffff79f8fffffbfff7f3g62/5ffffffeffff7g48/efffffcf",
  "dg32/7g18/efffeffffbg26/dfffdfefdg37/df6f6fff5f2fef5fdbdffffbg16/5g147/eg59/efffdg11/c",
  "g25/efffffffffdfffffdfefffffffffdg11/dfaffbg23/bffdffbg26/effbaeg10/ecg22/bfefffff9ffb",
  "efdfffffeffbffffffbg75/dfffff7ffffffff7g32/5fd57g25/dffffffbffffdbdg22/bffffffd5g11/eg",
  "10/ccg34/dfffffffffd3d5ffdbddfff3ffffffddg22/eg22/7ffffffdfffffff6ff7feg21/7dg27/cff74",
  "f47ef5ff7d7ef77g14/7f57dfbfaffffffbfbffffffffbffaffffff7ff7g32/3f9ffffffff6g18/dffffff",
  "f8fffbf9ffb7fbffb7g23/bfbbffffbf9g19/7g29/efbfbfff3fffffffdg19/7fffff0f0fff0f07g186/9g",
  "11/bg17/ddg10/bg11/9dfffff5ffffd7g22/9ffffffdg10/ddg216/3ff7ffbg20/7g20/3ff7ff9f1fff7f",
  "77ffff9fffffffffdg11/7f77ff"]

/-- Packed bitset 69 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask69 : Nat := sunMask% [
  "2f2a3ffffa984ffedc8ffa940f9a521f8ff0ff0a140f0f1c2f2a324f4e56cfff99ef8a98df5ff52ffa11g1",
  "6/71ffffff0f6a51afaaba0f4a108f9a980f4a101f1f17ffffffff8aa84ff6c6df46d40f1f425f83000f0f",
  "142f0f0f2f02000f02f2cfdac92f06004f46ff0f0201g15/733ffffff1f42818ffa889fd3110f02084f464",
  "f1f1b133f333fff3333ffffffdff3915f57573f93111f1335dfdfdfffffffff1353df9bb97f57575f5ff51",
  "f1311g12/1ff711ffffff1f5393bf9b991f7311ff13195f5755ff13133f333fff13f1ffffff9f1f91fffff",
  "f1fd3111f33151fff1d3f5f111f1373dffb993f13115f57f51f1311g12/1ff715ffffff1f5311ff9f991f5",
  "311ff131b3fb333ff1b132f222fff1391ffffff8f02810f12431f83012f62370f0f0d3f82010f0343df9a8",
  "92f0201cfcefd4ff655g24/2f62a3afaaab0f46010f12490f02011f97132f2fffff0f2c5fffc48f1f983f3",
  "f731f8f000f0f1c0f0f1c6f4f45ff0f42cffff9g12/0f8ff9g12/9fff99ffffff8fcf898fffcf0f4f001f0",
  "f091f0f001f1fb3g296/6f66cfffe78f0ff0af3f629fcf20af9f348f4facff1f31cf0f6affbfbbef0f20df",
  "5ff5cf0f2g13/9fff31ffffffbf6f2bcfcfec8fcf608f0f288f8fa89f1f33ff23ffff67f66ff7ffaf33f22",
  "f33f23fa3f2ff33f6afaffe2f23f32f23f2effffbaf23f26f6ff62f23f3g12/3ffff3ffffff2f63f3efeff",
  "e2f63f22ff3fa2f23f27f77ff3f2f2fff46c44ff6c49ff391ff12421f8ff12ff27e0f0f0c2f22400f0242e",
  "fbaab2f02804f47ff0f0201g12/1ff7g16/9f990f42088f8a896f464c1f1313afaaafffa3aa6fffeeff22a",
  "aaf32ea7fafaa2f22bf2f2faeff33ea2f3feaeffafb2f22ff7f77ff3ffbag13/3ff7bbffffff2f72abffaa",
  "eaafefaa2f22fa2f22aa3f33bfbfffbffffa88effecc8fcb88affaefbfcb88cfda9cdfdf9fafea8affffff",
  "effbbbafca89cffefccfca89g12/9ffff9ffffff9fdb9d8fce98ffda888fcafaaffa88dfdfdf6f66ffff4e",
  "f46ff6f6cf4efccffefedfcffc4f46f54f4ffc7f46f44f66f6cffefd6f66f44f4ffc6f46f5g12/7ff7fdff",
  "ffff4f46f5cfcefcffffff6f66ffff4ef45f57f72f226fffffff6ff6e68f8a8a0f92425fc745ff8bbc8f8f",
  "8cff02010f0652cf9a99ff0280ff46f40f020g13/5ff755ffffff0f62418f8b888fca888f2a099f9f991f1",
  "3132f3fffff0f0f4fffc48f8f8c0f1ff6ffffff0f8f140f0f0f6f4f446f0f46ffffff2f0f04ffffff2f0f0",
  "5g24/0f4f07ff8f8e0f6f04ff1f0c2f2fa61f3f17af2affff8afccffefc8f02ffffffff9f83f0ffa6f68f0",
  "ffdaf02f08f02f2ffffffafaaffffffffcf8ag14/9ff7ffffffff8f43f19f8af8ff42f88f02f8ff02f89f1",
  "7f3ef666fffffff5ff6c5eff7c54f76475fe7456f6677ff6f7f6f46654f4647cfdecdefcecdffffff6f666",
  "7g24/4f4645cfcecf4ff7ff4f665f4f46655f57f72f3f3fff0f10ffffffaf2fbf0f1f521f8f300fff140f0",
  "f1c3f1f312f2f72ffffff2f2f10ffffff0fff11g12/1ffff1g12/8faf981f5ff00f0f98ffffff1f1f13bff",
  "aaffffafcdfffdd9ffaaabffaeb9ffb889ffabcbfffaefffecdffffffdffa89fffa88dffefc9ffb99g12/b",
  "fffbbffffff9ffa8f9ffe889fff88ffffff9ffa889ffb9bffaaafffffffcffecc8f8a88afbaea9fbb998f8",
  "f9cff8f9cbf8e89af8acacf9a8befcecccfcefc8f8ff9g12/9fff99ffffff9fcacb8f8ac88ffa898f8a888",
  "f8a889f9b9f2f62afff42804ff6c4af52f00f52c3ffe3801f42942f4f9fffffff2f42c6dfdf8f2fff8a4f4",
  "6f48f4281g12/1ff7d1ffffff2f6aa3cfceec8fca880f42889fca881f5393bf333fff8b8c6ff7c5cf47c40",
  "ff3461f83840ff3140f4f0caf2b141ff35fcf9b8d3f131dg24/1ff755ffffff1f5315afabae0f4304ff032",
  "c0f1304fff7f7ffeaefffc240ffffff8fc2c01fd2c23fe3f20fc274ffcfcf2fc2f80fc66affffff2fc2c04",
  "fc6f68fcf41g12/1ff751ffffff0fc2419ffbdb0fca44afc24a0fc2501fd35f2ff2affff6446ff7c4afff8",
  "83ff2cf3ff300fff21c2fff0c2ff2f0ffffffeffa893ff2006ff6f42ff245g24/2ff201affa882ff3802ff",
  "a086ff644bffb9befeeffffcecccffecccfceccefdeceffcfccefcedcffffffefcecceffeeecfdecfefeee",
  "ecfdefcdfcecdg16/ddffffffcfceg14/cfceccdfdfdddfdfff2fa22fff12ffeff6efbf5fbfffffff3f832",
  "f2ff23f3f0faf2f6f2f2f0a6fffbfafffffff6f46ff2f022g13/bfffbfffffff2f4f2faf8aaf2f6bff2f02",
  "2f2f022f3f13ff2f322fff32084fffccff12986f32ef3fb36a1f131d0f1f0cff12080f125acf9a892f1208",
  "ff56fe0f120g13/9fff19g12/9f9b99ffffff0f1208aff22f1f1f5bffffffff1a00effee68f0a80ffffff1",
  "f8b000f0a348fff1f2ffaf10f0a42cf9a8b3f1b114f4ef40f4a41g12/9fff11ffffff8fca89afcaa80f5a0",
  "01f1a480ffa00bfbbbbffffffff1f515fffd5df5fd51f9f531f9f511f1f559f1f5f3f1f591f3f53ffffd93",
  "f5f515f5ff51f1fd1g12/1fff59ffffff5f7f55ff9fd91f5ff11f1fd9ffffff5f3f53"]

/-- Packed bitset 70 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask70 : Nat := sunMask% [
  "2f2a3ffffa984ffed48ffa900f1a521f8bf0ff0a140f0f1c2f2a324f4e56cfff99af8a985f5ff50ffa11g1",
  "6/11ffffff0f4a11afaaba0f4a108f8a980f0a101f1f13ffffffff8a884ff6c4cf46c40f1f421f83000f0f",
  "140f0f0f2f02000f02f2cf9a892f02004f46ff0f0201g15/733ffffff0f42018ffa881f53110f02084f464",
  "f1f13133f333fff3333ffffff9ff3915f57571f93111f1315dfdfdfffffffff1353df9b997f57555f57f51",
  "f1311g12/1ff711ffffff1f53119f9b991f5311ff13195f5755ff13133f333fff13f1ffffff9f1f91fffff",
  "f1f93111f13151fff1d3f1f111f1353dffb993f13115f57f51f1311g12/1ff711ffffff1f5311ff9b991f5",
  "311ff13193f3333ff13132f222fff1311ffffff8f02810f12431f83012f22370f0f0d2f02010f0243cf9a8",
  "92f0201cfcefd4ff645g24/2f6223afaaab0f42010f02090f02011f13132f2fffff0f004fffc48f0f803f3",
  "f731f8f000f0f140f0f0c6f4f44ff0f42cffff9g12/0f0ff1g12/9fff99ffffff8fcf898fff8f0f4f000f0",
  "f080f0f001f1f13g296/6f66cfffe48f0ff0af3f629f8f208f0f348f0f2cbf1f318f0f62ffbfbbaf0f20df",
  "5ff58f0f2g13/9fff31ffffffaf6f23cfcfec8f4f208f0f288f8fa89f1f33ff23ffff67f66ff7ffaf23f22",
  "f33f23fa3f2ff23f6afaffe2f23f22f23f2efbbfb2f23f26f67f62f23f3g12/3ff7f3ffffff2f63f3efeff",
  "e2f63f22ff3fa2f23f27f77ff2f2f2fff46444ff6c49ff391ff12421f8ff02ff2360f0f0c2f02000f0242e",
  "fbaab2f02004f46ff0f0201g12/1ff7g16/9b990f42008f8a884f46441f1313afaaafff22aa6fffeeff22a",
  "a2f32ea3fa3aa2f22be2f2faeff22aa2f2feaefbafb2f22ff7f77ff2ff2ag13/3ff7bbffffff2f62abffaa",
  "aaafefaa2f22fa2f22aa3f33bbbffbbffffa88cffecc8fca88affaef9fcb888fca9c9fdf9fafca88ffffff",
  "effaabafca88cffefc8fca89g12/9ffff9ffffff9fdb998fca88ffca888fcaf88ffa88dfdfdf6f66ffff46",
  "f46ff6f6cf46f4cfdefedfcffc4f46f44f4ffc6f46f44f46f6cfdefd6f46f44f4ff44f46f5g12/5ff7f5ff",
  "ffff4f46f5cfcefcffffff6f66feff46f45f57f72f222fffffff6ff6e68f8a880f12425fc744ff8a9c0f0f",
  "0cff02000f0242cf9a89ff0200ff46f40f020g13/5ff755ffffff0f42018f8a888fca880f02089f9b991f1",
  "3132f2fffff0f0f4fffc48f8f8c0f1ff6ffffff0f0f140f0f0f6f4f440f0f46ffffff2f0f04ffffff0f0f0",
  "5g24/0f4f05ff8f8c0f4f04ff0f0c2f2f261f1f17af22ffff8af8cffefc8f02ffffffff9f83f0ff22f68f0",
  "ffcaf02f08f02f2ffffffafaaffffffff8f8ag14/9ff7ffffffff8f42f18f8af8ff42f08f02f8ff02f09f1",
  "3f36f666fffffff4ff6c5cff6c54f56475fc7456f66776f6f6f6f46454f4647cfdecdefcecdffffff6f666",
  "7g24/4f4645cfcecf4ff6ff4f464d4f46455f57f72f2f3fff0f10ffffffaf2fbf0f1f521f8f100fff140f0",
  "f1c3f1f112f2f72ffffff2f0f10ffffff0fff11g12/1ffff1g12/8f8f980f4ff00f0f18ffffff1f1f13bff",
  "aaffffaf8dfffdd9ffa88bffaea9ffb889ffa9cbfffaefffeccffffffdffa89bffa88dffefc9ffa89g12/b",
  "fffbbffffff9ffa8f9ffa889fff88ffffff9ffa889ffb9bffaaafffffffcffecc8f8a88afbaea9f9b998f8",
  "f9cff8f8caf8a888f8acacf9a89efcecccfcefc8f8ff9g12/9fff99ffffff8fca898f8a888ffa888f8a888",
  "f8a889f9b9b2f62afff42804ff6c48f42f00f52c2ffc3800f42940f4f8fffffff0f42c2cfdf8f2fff804f4",
  "6f40f4281g12/1ff791ffffff2f62a3cfcecc8fca880f42888fca881f53933f333fff8b8c4ff7c4cf47c40",
  "ff3461f83040ff3140f0f0c2f03041ff35fcf9b8d3f1315g24/1ff715ffffff1f5315afabae0f4304ff030",
  "c0f0304fff7f7ffeaefffc240ffffff8fc2c00fd2423fe3f20fc254ffcfcf2fc2f00fc242ffffff2fc2404",
  "fc6f40fcf41g12/1ff751ffffff0fc2419fdbd90fc2400fc2480fc2401fd35f2ff22ffff6446ff6c4afff8",
  "82ff24f3ff300fff2142fff0c2ff2f0ffffffeffa892ff2006ff6f42ff201g24/2ff201affa882ff2002ff",
  "2086ff644bffb9befeeefffcecccffecccfcecccfdecedfcfcccfcedcffffffefceccefeeeecfdecfefeee",
  "ecfcefccfcecdg12/dfffddffffffcfcefdg12/cfceccdfdfdddfdfff2f222fff02ff6ff6efbf13bffffff",
  "f3f832f2ff23f2f0f2f2f0f2f2f026fef9fafffffff6f46ff2f022g13/bfffbfffffff2f4f2faf8aaf2f42",
  "ff2f022f2f022f3f13ff2f322fff12084fffccff12882f326f3fb32a1f131d0f1f0cff12080f124acf9a89",
  "2f1208ff56fc0f120g13/1ff719g12/9f9b99ffffff0f12082ff22f1f1f1bffffffff0a006ffee68f0a80f",
  "fffff1f8b000f0a140fff0f2ffaf00f0a42cf9a893f1b114f4ef40f0a01g12/1fff11ffffff8fca898f8a8",
  "80f4a000f0a080ffa00bfbbbbffffffff1f515fffd5df5fd51f1f531f9f511f1f551f1f5f3f1f511f1f53d",
  "fffd93f1f515f5ff51f1f51g12/1fff51ffffff5f5f55ff9fd91f5ff11f1f59ffffff1f1f53"]

/-- Packed bitset 71 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask71 : Nat := sunMask% [
  "ffbbbfffffbb7g11/bfbbg54/b7g17/bg11/3fffbbb7fffffbfffbffffbb7g14/bffb6ff7effffff7bfffe",
  "g25/afaff3fffbebffb7f7ffe7ff3fffb3g16/b3g10/abfffffffff3bfffffff7ff7ffffffbb3fb33fffbb",
  "fbg11/3g12/3fff3g16/373ffbbbbg11/73fbf33g29/3fffbfb3ff33ffff73f7ff777ffff33g144/6ff76f",
  "fffbbbg12/bfff7fffffff3ffbffffffff3ff7f76fff67fffbabaffbbfffffff6fff77g30/effbebffffff",
  "6ff76fffffff3fffb33fag17/bffabfbg21/6g11/effffbg12/eg31/effbefffff2fefffffefffbfeff73g",
  "303/eeffffffffbff7efbf6fffffeeg14/bfb3ffbf6fffbfbfefbfb6fffff7efbf6g18/3g12/efffeeffff",
  "7fffff3fefffaeffffb3ffb3ffffeffe6ff7ffeffff2aff3fffffffeg12/3ffff32fa3f2ffffffefebfeff",
  "ffffafbg15/3ffff3g11/bffffffffe3fffffffeg12/7fbfffffffff7fffeffffff3ffbf7g19/7fb7f76fa",
  "f62ffffff6fa7f7ffefff6fff67g36/6ff7bfefefaf7ff77f7ff7f7afabffffabaaefffffffaffaffbbeff",
  "fffeeffffbfffffffffbfeaefffeeffffffafebffffffffbfffbg13/bffffbg10/affffbeabfffffbfeffe",
  "ffffffbffbbg11/efffffefefffffefffefffffeeg12/efefeeffffffeg16/eefffeg36/eg12/efffeefff",
  "fff7fefffffeffeffffffffeffeg11/e7g11/7ff7fe7ffffeffffff7g32/7g10/effffffffeffffff7fe7f",
  "fffeffeg21/7g11/37g10/bbg10/3b3fff77bfffbbbffffb7fffff7ffff3g17/77g11/3g16/7g10/33bg36",
  "/7g11/7ffff77ffff7ffffff7g11/7ffff7g48/7ffff77ffff7efefffffeffeg23/eg12/efe7g16/efffff",
  "ffffeg31/eff7ffffffffe7g10/e7feffffffffe76fffffff7ff7efefffffefff6g19/6fe7eg11/efefeff",
  "fffffff6fff6g27/ef6fefffefffffff6fefff6fff6ffff7ffffbf3ffffffeffffffffbfffffff7ffffffe",
  "g14/bfb3ffbf7g23/33g17/3g16/bag22/33bffbbffffbfeg11/eg12/bffbbg22/bbbfffffefffffeg18/b",
  "fffbbg18/bfffbfffffffbffbbebffbbbffabefffffffefffffefaffabfbbeg23/ebffafeaefbbebefeffe",
  "fffffebfbffbg12/bffffbffffffffeffbefffeag12/afebeefffbff3ff3bffffbbf6ff7ffeffffffff3ff",
  "ffffffbffbbg16/3ffffffff2fffbfffffffag17/3ff7g14/efffffaffbbffff7ffbfffbf7ff7ffffbb3ff",
  "fefeefff7g23/bbfffffffffbfb7g10/ag34/77g11/77g14/e76ffff7a6fff7f7ffebefffebefffffffefe",
  "ffbbffbeffffffebffbg11/bfeafefeaffffffafebfeffeffeafffeg13/bffffbffffffffefebffffffafe",
  "fffbfffffefebffbg159/efffffffeffffeefffeg19/efffeeffffffefffefeffffefffffeffffeg43/eff",
  "feeg12/2fa73fffbfffeff7g20/3ffb3fffffffffefbf2fbb7g15/efff2g31/ef3feffbffffffffafefbg1",
  "0/bg10/bfbb7fffffffbffbffbfffffffff3fff3fffffffffbffb3fbf7bffbfbb3fff3fffffffffbf3g13/",
  "bfffbbg24/7fff7g165/bfff7g10/7bg23/3fbg19/7fffffff7ffff7g12/3fff7g11/7fffffff3g23/"]

/-- Packed bitset 72 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask72 : Nat := sunMask% [
  "g83/7g53/7g21/7effffff7ffffeg27/efffffffeffff7f7ffe7g25/7g21/7g391/7g45/7g13/7g122/eg3",
  "19/eg12/7ffff6fffffeg36/6fffff7ffff6g35/eeg32/eg14/7g32/eg11/eg32/7g20/eg37/eg11/7g27/",
  "efeeffffffffeff7g10/e7g88/efffffeg24/eg58/eeg176/effeg23/eg63/7g29/7g241/7g53/7fffff7f",
  "fffffffeg151/eg11/6g35/eg17/6g35/eg17/7g35/7g53/7g59/7g149/eg23/eg27/efeeffffffffeffef",
  "ffffeg40/eeg172/7fffefeefff7g83/7g28/e7fffffff7fff7f7ffffefffffeg57/effeffeffeffffeg39",
  "/eg175/eg17/eg35/eg17/eg47/eg16/7g124/eg55/7g29/7g11/7g47/7g180/7g46/7g73/"]

/-- Packed bitset 73 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask73 : Nat := sunMask% [
  "g10/bb7g69/b7g33/bbbffffffbfffbffffff7g159/bfbg11/bg33/bfbfffbbbg12/bfffbbg39/bbfffffb",
  "g11/bbg147/7fffffbg53/bfffffbg47/bg468/eeffffffffbff7efffefffffeg15/bfbfffbf6fffbfbfef",
  "bff6ffffffefff6g31/efffeeffff7fffffbfffffbg15/efffeg10/3ag23/bfffff3fa3f3ffffffefebfff",
  "fffffafbg20/3g20/e3g36/effffff3g26/bfff7fbf73ffffffefafffffeg45/6ff7ffefefbf7g11/efeff",
  "fffefffeg15/efffffeg18/effffefffffffafebffffffffbfffbg18/bg10/bffffbeaffffffbfefffffff",
  "ffbffbbg11/efffffefffffffefffefffffeeg12/efefeeg23/effffeg49/efffeeffffff7fffffffeg11/",
  "effeg11/e7g16/eg12/7g52/effffff7fefffffeffeg21/7g35/bbffff77bfffbbbfffff7fffff7ffff3g1",
  "7/77g28/7g10/33bg36/7g17/7ffff7ffffff7g11/7ffff7g48/7ffff7ffffffffeg32/eg14/eg17/eg53/",
  "e7g13/efffffffff7ffffffff7ff7efefffffefffeg19/efffeg11/efeg11/efffeg35/efffffff6ffffff",
  "fff6ffff7ffffff7ffffffeg38/bfbfffbf7g23/33g17/3g16/bag22/3g10/bg53/bbbg34/bg23/bffffff",
  "fbffbbfbffffbg24/bg35/effbfbeffffefffffeg36/eg17/affbfefffbg11/bbf6ff7ffeg38/3g20/ag20",
  "/7g14/eg17/bfffbf7fffffffff7fffefeefff7g34/bg13/ag34/7g12/7g15/ef7fffffa6ffffffffefeff",
  "fefefffffffefeffbg27/bfeg14/effefffffeafffeg18/bg18/efefffbfffffffefffbg159/efffffffef",
  "fffeefffeg19/efffeeffffffefffefeffffefffffeffffeg63/e7ffffbffffff7g34/efffffbbg16/eg42",
  "/bg10/eg12/bg10/bfbbffffffffbfffffbg23/bg29/bfbg17/bbg198/7g11/bg23/bfbg27/7g21/7g19/7",
  "g23/"]

/-- Packed bitset 74 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask74 : Nat := sunMask% [
  "fffbfffffffbg14/bbg89/bfbg15/bf7g447/bfbg12/bg14/bffffffff3ff7f7fffffffffbfbbg11/7g38/",
  "bfbffffff7ff7ffffffff7ffff7g442/eeffffffffbff7ffbfefffffeeg16/bbffffefffbfbfffbff6g10/",
  "eg18/bg16/eeg10/bfffffbg15/efff7g10/3bg10/eg12/3fffffbfeffaffffffffeffeffffffbg17/3fff",
  "f3g20/eg37/eg31/7ffff7ffefeaffffffffag61/af7g11/bffbffffabaag14/bbefffffeg18/bfffffeg1",
  "8/bfffbg13/bffffbg15/beaffffffbg11/bffbbg11/efffffeg11/efffffeeg14/efeeg23/effffeg69/e",
  "g26/eg12/7ff7fefffffeffffff7g32/7g19/effffff7ff7g224/7g11/7g53/7ffff7g14/eg41/eg17/eg5",
  "3/eg33/7fffeg11/eg19/7fffeg11/eg17/eg35/efffffff7g21/bg15/bg61/bg35/bg23/bfbffbbg34/bb",
  "g22/bbg31/bfffbg23/bfffffffbffbbfbffbbffffbeg22/beg23/ebffffeffffbebfffffefffffeg18/bf",
  "fffbg16/eag12/bffbg155/bbfffefeefff7g37/7g45/7g29/7efffffb7fff7f7ffffeffffbeg12/bg11/e",
  "g15/bfeffefefffffffffebfeffeffeffffeg13/bffffbg20/efffbg171/eg17/eg23/eg11/eg17/eg69/b",
  "g30/bg10/efbffffbg20/7g38/bg12/bg10/bg10/bfbbffffffffbfffffbg13/bg12/bffffffffbffbg14/",
  "bfbg17/bbg198/7g10/7g24/3g29/7g17/3g23/7g23/"]

/-- Packed bitset 75 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask75 : Nat := sunMask% [
  "g83/7g75/7g40/eg12/7ffffe7g47/7g43/7g33/7f7g23/7g39/7fffff7fffff7f7fffff7g147/7g55/7g2",
  "3/7g45/7g13/7g122/eg11/eff7g305/eg11/7g47/6g29/7g17/eg32/eg14/7g35/7ffffffffeg32/7g20/",
  "eg77/eff7ffffffffe7f7g51/7ffffeffffff7fffff7f7g35/eg83/effffffffeg167/effeg23/eg63/7g1",
  "9/effffffffe7ffffeffeg21/7g55/7fffff7g23/7g39/7g61/7g23/7g53/7g128/eg24/7g11/7g125/7g1",
  "3/eg71/7g17/7g17/eg35/eg59/efffffeg59/eg62/eg11/effefffffeg56/effeg158/effefff7g112/e7",
  "fffff7f6g41/eg32/effefffffeg56/eg224/efffffeg69/7g70/eg53/eg326/7g120/"]

/-- Packed bitset 76 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask76 : Nat := sunMask% [
  "fffffffffbfb7ffffffffbffffffffbfaffbffffff7fffff7feg17/abfbfffff73ffbg35/bfbffffffbfbf",
  "fbffffffff7ff7g153/bb3g10/bg18/7g15/373fffffbfff7f7fffffffff333g27/3bfffffbffff33fffff",
  "bbffff77g24/bg11/bffbfbg18/7fb37bfffbfb3f33f37f77ff3f737g13/3ff777fffffffff77ffffffb7f",
  "f3ffffbffbffbb73fffb73ffffffff33g14/bfbfffbfbbffff7fffffffff3fbb7fffffffffbfef2f33ffff",
  "ffff6ff77g25/bff3efafffef6f776fffffffefff6f3fb77g443/effffff7bfffffafffefffffafffffffe",
  "fffefffbf3fff3f6fffbfbbef3ff3ffffffef7f6g13/bg11/bfffffefffefefffefafbfbbg20/77f77ff7f",
  "ffffbfbbfbg15/efffff3ff3ff6f23f3effffbafaff3efffff2f23f3g12/3ffff3ffffffeff7ffffffff6f",
  "63ffaffffbffffff7f7g18/7f7fffbbbg27/3fffff777fffffffffbfbg46/bbfff3fffffffbfffffffff7b",
  "g10/bfbg12/bfffefffefeg16/bffffffebfffffbafebffffffffbffbbg13/bffffbffffffaffbafffffeb",
  "efefafffeffbffffffbffbbg11/eg13/efffeg19/efeg21/efffffffefeg41/efffefffefffeg15/7ff7g2",
  "4/7f7g15/7g11/7f7ff7ffffffff7ff7g50/7ff7g18/7ff7f7efffebefffffffefeg15/e37f7ff773effbf",
  "bff6ff3ff6ff77f7f7g13/7ff777ffffffeff76ffffbebffebefeffffbfffffffff37bg176/eg17/efffff",
  "67g10/eg11/eg18/7g11/7g10/67g10/efffff77g20/efffefefffefffefff7f7fffffff7fefefff6fe7e7",
  "efffefeg11/efefeg25/eff7ffffffefffffffffefffefff67g159/bffffffffbffbbbg10/abg10/eg16/b",
  "abfffffbffffffbffbbbg12/bfffbbffffffbffbafffffefffffbg10/bffbffbfbg24/afbfffbfbbfbg12/",
  "bfbfffefffffefbbfbefffffeg23/bffffbffffffbfffffbffffffffbffafbffbefbbfbbfbbg10/77ff7ff",
  "7ffeg13/efffff7fff6g11/6f6g15/7f67ffafeg15/bff7ffffffffafffbfeg11/afefffffefbf7ff7g10/",
  "bbaffff7f7efffefafffefbfbfafffffff6fff6fbfbbg10/bbafbfbbg26/7ff7g11/33fffffeg35/efffff",
  "ffefeg27/eg19/efffffffffefeg27/efffefffffffefefffefefffffeg163/efffffffefffefefffefffe",
  "g27/efffefefefffefffffffefeg69/bffffff7g34/efffff3bffffbg11/67ffff23g35/bfffffbffffbff",
  "fff2bffff33g10/b3fbfffffffffbffffbfefffbbfbff7g11/b37fff337bffffffff73fffff7ffffbfeg17",
  "/7bg15/bfbg20/7ffbg156/7g11/bfbfffbfbg13/7f3fbf7fffff7fffffff7f7fffff7fff3f7g15/3fff7g",
  "25/bfbfffffffff7f7fff"]

/-- Packed bitset 77 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask77 : Nat := sunMask% [
  "fffffffffbfbg23/bg33/bfffffff7fffbg35/bfbg177/bfbg45/bfbg21/bbbg28/bg11/bfffffbg67/7ff",
  "77fffffffff77f7fff7ff7ff77g16/777g18/7ff7g12/77ffff77g64/effff7g11/77g35/eg23/7g443/ef",
  "fffff7bfffffafffefffffafffffffefffefffbf3fff3f6fffbfbfff3ff3ffffffef7f6g31/efffeffffff",
  "fbfffbg36/bbg23/3fffff6f23f3ffffffffaffbffffffbf33g14/3ffff3g20/63g14/7f7g18/7f7fffffb",
  "g27/3ffffff77fffffffffbfbg47/bfff3g17/7g30/efffefeg16/bffffffebffffffffebffffffffbffbb",
  "g13/bffffbg10/bfffffebffffffffeg25/eg13/efffeg19/efeg31/eg45/efffefffeg43/7f7g29/7g11/",
  "7g78/7f7fffffbg10/eg16/37ffff77bfffbfffffff3fffff7ffff7g16/777g21/bg17/37bg176/eg17/eg",
  "17/eg53/67g38/efffffefffeg17/7fefffff7ff7f7efffeg13/efffeg35/eg13/efff67g184/eg133/aff",
  "fffbffbfbg24/effbg32/bg38/bfbbffbg14/7ff7ffeg13/efffff7fff6g13/6g21/ag17/bff7g12/bg15/",
  "efffffefbf7ff7g12/affff7f7g14/bg13/6fffbbg11/bafffbbg29/7g12/3g41/efffffffeg49/effffff",
  "fffeg41/efefffefefffffeg163/efffffffefffffefffefffeg27/efffeg17/eg69/bffffff7g34/effff",
  "f3bg16/67ffff37g35/bg22/33g10/bffbg14/bfffffbffbff7g11/bf7fffbf7bg20/bg19/7bg17/bg180/",
  "7g11/bfbfffbfbg13/7f3fbf7fffff7fffffffff7fffffffff7f7g15/3fff7g37/7f7fff"]

/-- Packed bitset 78 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask78 : Nat := sunMask% [
  "fffffffffbfbg56/affffffff7fffbg61/7g155/bg10/bg18/7g16/77g21/bf3g34/bfffff7g11/7g25/bg",
  "35/7fbf7bffffffff3ff37fffff3fff7g13/bg22/bg14/bf73fffff3g38/7g13/7g15/37g48/eg17/7ffff",
  "77g443/effffff7g10/eg17/efffbf3fff3f7fffffffff3ff3ffffffff7f6g35/efffffeg27/77g14/bg23",
  "/3fffff7f7ff3g11/3ffffffff77f7g12/3g25/67ffeg11/7g158/bg41/bfffffffbffffffffeg27/bg21/",
  "ebefefefffeg25/eg13/efffeg19/efeg73/efffefffefffeg15/7ff7g24/7g31/7ff7ffffffff7ff7g53/",
  "7g29/bg27/37f7fff73g11/3fffff77fff7g34/bfbg224/7g11/eg11/eg18/7g22/67g10/effffff7g20/e",
  "fffefefffefffffff7fffffffff7fefffff7ffff7efffeg13/efffeg35/eg17/77g318/bg23/bg47/bg38/",
  "bg16/77ffffffffeg23/6g11/7f7g21/bg17/bff7g26/efefffffffbf7ff7g17/7f7ffffefefffeg13/6ff",
  "f6g71/eg35/efffffffeg29/eg29/eg41/efffffeg179/efffffeg35/eg19/eg71/bffffff7g40/7g23/27",
  "g52/affffff7g10/bffbg14/bfefffffffff7g11/bf7fff7f7fffffffff7g11/bfeg229/bg23/3g19/7fff",
  "ffffff3f7g15/3fff7g37/7fffff"]

/-- Packed bitset 79 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask79 : Nat := sunMask% [
  "fffffffffbfbg20/affbg32/affffffff7fffbg61/7g153/bfbg10/bg58/bfbg27/bbfffffbg11/bbg66/7",
  "fff7fffffffff77f7fff7fffff77g37/7ff7g12/77ffff77g32/bfffff7g11/bg17/37g516/effffff7bff",
  "fffafffeg13/efffefffbf3fff3f7fffffffff3ff3ffffffef7f6g13/bg11/bfffffefffeg34/7fffff7ff",
  "fffffbbfbg21/3fffff7f3ff3efffffffbffbffffffbf33g14/3g11/eg13/77fffffffbffffff7f7g18/7f",
  "7g33/3ffffff77g11/bg46/bbfff7fffffffbfffffffff7bg10/bfbg16/efffefeg16/bfffffffbfffffff",
  "fefffffffffbffbbg25/affbafffffebffffffffeffbg22/eg13/efffeg19/efeg29/efeg45/efffefffeg",
  "15/7ff7g24/7f7g15/7g13/7ff7ffffffff7ff7g53/7g29/bg27/37f7fff73g17/77fff7g28/7fffffffbg",
  "11/bg188/eg17/eg17/eg11/eg42/7g10/effffff7g20/efffefefffefffeg13/7fefefff7ffff7efffeg1",
  "3/efefeg25/eff7ffffffefffffffffefffffff77g318/afffffbffbfbg12/bg11/eg35/bg11/bfffffbg1",
  "1/affffffffbfbg24/eg13/efffffffff6g11/7f7g18/7ffbg17/bff7g12/bfeg13/efffffefbf7ff7g12/",
  "effff7f7g16/eg11/6g52/7g11/77fffffeg35/efffffffeg29/eg29/eg29/efffefffffffefffffeg179/",
  "efffffefffffffeg27/eg19/eg71/bffffff7g40/7g18/7ffff27g59/7g10/b3fbg14/bfefffbffbff7g11",
  "/b37fffff7fffffffff77g10/bfeg34/bfbg192/bfbfffbfbg15/3fbfffffff7fffffffff7fffffffff3f7",
  "g15/3fff7g25/bg11/7f7fff"]

/-- Packed bitset 80 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask80 : Nat := sunMask% [
  "fffffffffbfb7g22/bffffff7g34/73ffbg35/bfbg179/bg46/77g21/3f3g34/bffff77g11/77g60/7fff7",
  "g13/7fffff7fff7g29/7g23/77fffff7g26/bfffffbbffff7g12/b7g15/37g48/eg21/b77g443/effffff7",
  "ffffffafffeg13/efffefffbf3fff3f6fffffffff3ff3ffffffefff6g31/efffeg49/bg17/efffff3ff3ff",
  "6ffff3ffffffffeff3efffffaff3f3g12/3ffff3g20/67g14/7f7g179/efeg16/bffffffebffffffffefff",
  "ffffffbffbbg13/bffffbg10/bfffffebffffffffeg12/bbg11/eg13/eg23/efeg21/eg55/eg51/7f7g29/",
  "7ff7g11/7g53/7g21/7fffffffbg27/37fffff73g11/3fffff7ffff7g34/bfbg21/37bg176/eg17/efffff",
  "6g11/eg53/67g16/77g20/efffffffffefffffff7g11/efffff7ffff7efffeg13/efffeg35/eg18/7g318/",
  "afffffbffbg14/bg11/eg11/eg23/bg38/bfffffbg20/eg19/7fff6g13/6g17/efffag17/bff7g12/bg15/",
  "efffffffbf7ff7g12/effff7f7ffffffeg17/6fff6g49/7ff7g12/7fffffeg35/efffffffeg49/efffffff",
  "ffeg41/efefffefefffffeg163/efffffffefffffefffefffeg27/efffefffffffefffffffffeg69/bffff",
  "ff7g34/efffff3g17/6ffffff7g59/7g30/efffffffff7g13/7fff7f7g23/eg217/7g11/bfbfffbfbg15/3",
  "fbg17/7fffffffff7g17/3fff7g37/7f7fff"]

/-- Packed bitset 81 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask81 : Nat := sunMask% [
  "bfbbfffffbbb7fffffafffbeafbbff3faff2ffbbf77g13/efffefffbfeffbfffffff72ffbb3g24/affbf3a",
  "ffbbaffffffafffbf6ffff6g152/bbffffbbbbg10/bbffffffffbbbbg21/bfbfffbbbg14/bbbbg16/bg10/",
  "bbbfffbfffffbbfffffbbfffffffffbbbg153/7g14/bfffff3ff7ff7ff7ffffffff3ff7g14/aff7fffffff",
  "f6ff7g29/7ffafffff6ff7g14/7g445/6fe6fffff7bfbfffafffefffefb6ffbfb7ffffffffbfb3ffafefff",
  "bfbbef2fe6ffffffef6feg13/bffffbffffffbf6ffbefffeeffffffaf6fbbffffaabf7fffffabffffe7ff6",
  "ff7ffffbffabfbbffffe7f6ff33ffffffff3ffffbbfabfbeffffbafabfefffff6bf33g14/3ffff3ffffffe",
  "g11/6f63fffffffb2ffff27f7g15/eff7f6bfffbfffffefbfag11/7fffafa3f2bfbfebeffbabafabfeg24/",
  "bff7g19/bef63bfafefabeffffeffffffbfebefffe3bag12/affbef7fefeffffbg11/3eaffffebeffffb2f",
  "6bfffff7ff3ffbag16/7fbffffffaf73abfffbeaffffffbfeffbffffff3f73bg11/eeffffffefffeeefffe",
  "fffeffeg12/efefeeffffffefffffefffeffffffeefefeg36/eg12/efffeeffffffefffffff7fff7ff7ffe",
  "ffffeeg10/e7f77f7ff7fff7ff7f6ffffffefffff6f7ff6ffffff6f77f7g15/7ffffffffef77g22/7ff6g1",
  "50/bfbfffffffff7ffff7bfag15/7fbff77f7fff7feff7ffefffffffff3f2ff7ffffff3f6ff7g24/bf6ff7",
  "ffffff7fffffff7fff7f3ff7ffffffefefffffeg23/eff7fffff7ffffffefe7f7g12/efeg11/eg27/efe7f",
  "7ffffffffe7g10/effffff7f7ffefefffffff7ff7f7efffefefffefffe7e7ffffffff7fff6fe7e7ffefefe",
  "fffeg13/ef6fe7g24/ef67e7ffffeffff7ff6f6fff6fffe7ff77f7ffbfffff3fbg11/bfffbg17/7fffffbf",
  "bfffbg25/bg35/bfff7fffff7fbg11/bfbffbeffffbfeffffffbfffaaffffffbfffaafffbbg22/babfffbe",
  "efffffebffbbbg12/bfffbbffffffbffbafbfffafffffbfffffffbffbfabffbfbffffefffffffeffffefff",
  "fffaffbefbffbbbffffbg11/abbfffefeffbabefffeefffffeg18/bfffbbffffffbffffbaffbeafffbffaf",
  "ffafbffbaafffbbfbfebffff63bf6ff7ffaffffbfffbffffe3bbff73bf7f7fffffffffbfefffffffffafff",
  "fffff7ffafefbbg12/3ff7fbffffffaf6bbbeg13/6fbbbfebbb7f77ffffbbffffabaefff7f7g14/abfefff",
  "fffff7fffffabfeffffffffbbag34/7g10/73b7ffffffff77ffff6fafffffa6ffffffffebefffe3e2fffff",
  "fafefebbffbff3ff3f27ff3f7ffffffaff3faffefefffffffffe3e6fff7f6ffffe3g12/bff7f3ffffffafe",
  "3e3bffbfb6febffbffffb2fefff3ff3ffffffeffff7e6g10/eafffbeffff3f3g15/3f2fffffffffbebfff3",
  "e6fff7f6fffbg29/bfffffbeafff3g28/efeeefffffeffffeefffefffefeeg12/efefeeffffffefffefefe",
  "feefffffeffefeg63/abffffbbfffff7g23/3g10/efffffabffffbg12/7ffff27g28/6ffffffbg10/6g11/",
  "73ffffbbffff33bbffffffffbfbfffbbffffbffbffb3bfff7fffffb3bfffbbfbffbbbbfff3fffff7ffff33",
  "bg17/bbg15/bfbg16/bg159/7fff7g11/bfffff3g17/3fbfffbfbfffffffff3f7fffffffff7f7g15/3g13/",
  "7g15/3f7fffffffff7f7fff"]

/-- Packed bitset 82 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask82 : Nat := sunMask% [
  "fffffffffbfbg11/efffbfffffff6g77/7fffbfag17/6g462/bfffff7g17/3g537/eefffff7g17/eg16/b3",
  "ffefefffbfbfffeff6g10/eg18/bffffffffefffffffeeg10/bfffffaeg18/7ff7ffffbffabffbg20/3fff",
  "fbffebfbffffffffebfefffffffff7g14/3ffff3g18/7fe3g37/6ffffbg28/7f7ffffebffffafffaffeg47",
  "/bg10/bg22/bbag12/bffbffffffeg18/bffffeg42/bg10/abfffbeaffffffbg11/bffbbg11/eeg10/eg12",
  "/eg14/efeeg23/eg58/eeg29/eg11/eg12/7ff7feg12/7g14/7g17/7g200/7ffff7g48/7g65/7ffff7g57/",
  "7f7g14/eg41/eff7ffffffffe7g32/7fffffffffeg25/7feg13/eg17/eg27/efefffffefffffff7fffff7f",
  "ffeg17/bg41/bg65/bg23/bg40/bbg23/bg31/bfffbg23/bg10/bffbffbg19/efffffffffbg24/ebffffff",
  "fffbebfffffefffffeg18/bffffbg11/bffffeafffbffbfffffbffbeeg15/bff7ff7g11/bfffff7fffffbb",
  "g15/eg18/7g20/3ff7g10/eg43/eeg52/eg34/7g13/7g22/e6g16/efffffffffefebbg10/eg17/effefeff",
  "fffffffeffefffffeffffeg13/bffffbffffffffefefffffffffefffbfffffffeg163/eg41/eg11/eg17/e",
  "g213/bfbbffffffffbfbg17/bg21/bfbbg34/bbg198/7g11/bg23/3fffffbg41/3g47/"]

/-- Packed bitset 83 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask83 : Nat := sunMask% [
  "fffffffffbfbg20/affbfffff7g27/bfffffff7g39/bfbg480/bg23/3g17/eg11/eg35/afffff7g465/eff",
  "ffff7bfffffafffeg21/bfbfffbfffffbfbbef7ff7ffffffef7feg13/bg17/efffefffffffafffbg22/7ff",
  "6ff7ffffbffbbfbbffffeg15/3fffffffbbfbefffffafabg10/77g14/3g25/73fffffffbffffff7f7g25/b",
  "g28/3g17/bg49/bfff3ffffffebg21/bg14/bffbffffeg18/bfffffffbeffffbfffbg49/bffffffffeffbg",
  "22/eg11/efefffeg19/efeg15/eg65/efffeg43/7g29/7ffff7g11/7g53/7g167/7g18/7ffff77fffff7g1",
  "7/7ffff7ffffffff7ff7g48/7fbff7g38/eg35/eg11/eg42/7g10/effffff7g20/efffefefffefffeg11/7",
  "g15/eg17/efefeg35/efffffffefefff7ffff7g184/eg29/eg47/efffffeg37/eg11/affbfffffbfbg24/e",
  "ffbfbeg29/bg17/bffffbfffbffaffffffffbfbg18/7ff7ffeffffbfffbffffebbbff7fff7f7fffffffffb",
  "g20/7g20/bff7g12/bfeg13/efbbg20/bbeffff7f7g14/bbg10/7fffffbbg10/bbeg34/7g54/efffffffeg",
  "17/7ffff7ffffffeg33/e7g28/efffffff6g11/7g20/7f7g10/efffffeg35/effff7f7fffff7g40/eg37/e",
  "g11/efffffffeg27/efffffefeg11/eg71/bffffff7g40/bfffffbg12/7ffff67g59/7g10/b3fbffffffff",
  "bfffffbbffffbffbffffffff7fffffb3ffffbffbfffffffff7fffff7g41/bfbg180/7g11/bg23/3fbfffbg",
  "11/7f7g11/7g15/3g29/bg11/7f7fff"]

/-- Packed bitset 84 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask84 : Nat := sunMask% [
  "fffffffffbfbg15/bfffffffbfffbf7g35/7g35/3fffffag17/6g462/bfffff7fffff7g11/3g65/afffff7",
  "g465/eefffff7bfffffag10/efffff7g10/b3ffffffffbfbbfffff7g10/eg27/effbffffeeffffffbfffbf",
  "ffffaag18/6ff7ffffbffabffbg11/bffffffff3ffffbfffbfbffffffbffbfffffff6fff7g14/3g23/6ff3",
  "ffffffff6ffff27g17/effffebfffbg25/efe7f6ffffffeffbabbfbbg26/bff7g19/bffffffbfffbg22/bf",
  "eg12/affbff7ffffffffbg11/7fafffffbg15/7g23/7g13/bfffffag34/eg11/efeg23/efefeg79/efffeg",
  "307/7ffff7bg17/7ffff7g26/bg51/7g11/7ffff7g47/7ffffffeffff7g56/eff7g29/7g18/efffefeg35/",
  "eg21/eg27/efefffffeg13/7g177/eg89/efffffeg37/effffeffffffeffbfffffbfbg24/effbfbg11/eg3",
  "5/bbffbfbfffbffbffffffffbfag18/7ff7fffffffbfffbfffff7fbfffbg14/bg20/7g20/bff7g10/efbbe",
  "g15/bg23/eeg21/bg17/bfeg10/eg34/7g13/7g22/e6g16/eeffffffefefefffffff7ffffeg12/effffeg2",
  "3/6ffffeg27/efefffffffeg11/6fefff7g27/eafffffffff3fbg15/bfag15/3f7fffff7g40/eag34/eg13",
  "/eg35/efffeg17/eg213/bbbbffffffffbfbg12/bfffbg10/b3g17/7fffff7g24/bg16/bfbg16/bg163/7g",
  "11/bg23/3fbfffbg41/3g29/bg11/7fffff"]

/-- Packed bitset 85 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask85 : Nat := sunMask% [
  "fffffffffbbb7fffffefffbeafbfffbffffag30/effbfffffff72ffbbg31/effbbbffffffafffbffffff6g",
  "159/bfbg10/bg34/bfbfffbfbg15/bbbg39/bbfffffbg208/7g29/7g504/eefffff7bfffffafffefffffbg",
  "15/bfbfffbfefffbfbbefbff6ffffffefffeg13/bg17/efffeeffffffbfffbg25/efffffffbffabg10/eg1",
  "2/3fffffbfabfbffffffefebfefffffebfb3g14/3ffff3g20/e3g37/7ffffbg28/7g67/bg10/bg22/bfbg1",
  "6/efffffeg23/ebffffffafebffffffffbffbbg18/bg10/afffffeaffffffbg27/eg13/efffeg19/efeg26",
  "/effffeg49/efffeeg42/7g11/7g17/7g233/7ffff7g18/7g11/7g17/7g11/7ffff7g48/7ffff7g56/eg17",
  "/eg53/e7g10/eg27/efffefefffeg19/eg11/efffeg17/eg29/efffffefffffff6fffff6fffeffff7g10/b",
  "fbg11/bfffbg23/bfbfffbg25/bg35/bg23/bg10/bffffffffbfffabffffffbfffabg28/bbg30/bfffbbg1",
  "0/ag11/bg10/bffbffffbg12/effffeffffffafffffbffbfbg24/effbfbeffffefffffeg18/bg20/bfffff",
  "bg11/bfeg15/bbf6ff7ffag14/bbg21/eg21/ag17/bff7g14/eg15/bfffefbf7ff7g12/eefff7f7g15/bfe",
  "g14/bg12/bag34/7g12/bg23/a6g15/befffffffafefebffffffbffbfbg15/bg16/ebfefffffeffffeg29/",
  "efffffffefebffbfffffffefffbffbg156/efffffffeffffeefffeg31/efffefeffffefffffeffffeg69/b",
  "ffffff7g34/efffffbbg17/7ffffb7g35/bg23/3g10/bfbbffffffffbfbfffbffffffffbg14/bg29/bfbg1",
  "7/bbg17/bg180/7g11/bfffffbg17/3fbfffbg11/7g11/7g17/3g41/7fffff"]

/-- Packed bitset 86 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask86 : Nat := sunMask% [
  "fffffffffbbbg18/bffffbg33/bfffffff7bffbb7g33/bbbbffbg11/bbg15/affaeff7effff7ffbfffeaff",
  "abfag18/afabg10/b7fbefe7g24/bbg12/effbabbff3bfefeg11/bfbffff77ffffffbg45/373fffbbbg12/",
  "bff3b3g34/bfbff33fffff7fffff77ffffb3fff77g47/77fff777g15/7ffffff7g16/777g10/7g10/7ffff",
  "ff7fffff7fffff77fff76ffffbfbg17/bfffbbbg10/7ffff3f7ffff67ffffebfff3f3fffffffff777g28/b",
  "fffffebg10/7g11/b3g23/effffffffefeeffffffefff7eefff7fffffffeg17/eg41/efefffffef7fffff6",
  "6g304/eeffffffbfbff7afffeabfffafffffffefffefffbf37ffbf6fffbfbbffbff2ffffffefff6g31/eff",
  "fefffff7fffffffbfbfbbg18/eg11/efbffbg12/effffffff3f7eff3f3ffffffffabfbefefffeff3f3g17/",
  "3g12/efffffffe3g17/7g17/7fffffff3fffffbg21/3f7ffff73fffffffffbfbfff7g47/3g12/7ffff7f7e",
  "fefffffefffeg15/eaffefeag17/effffebffffffffebffffffffbffbbg18/bg10/bffffbebbfffffffeff",
  "fffffffbffbbg10/babefffefffffffefffefbfefaeg12/afebfefffffffffbfbg11/effffabg28/bfffff",
  "bbfffbbfffefffafffaaffffffffefffffeffeg17/effeffeg11/efffffeg17/eg56/efffffeffeg21/7eg",
  "11/eag16/eefff33ffff773fffbbbfffff2fffff6ffff3g16/777g15/bfbfffbbfffff7g10/33bg46/7fff",
  "ff77ffbf77g22/77g34/bg15/bff7ffffffffeg29/affag14/e7ffffe7f7ffffffffag50/bffe7ffffefff",
  "fffffaffb7fffff7eg10/7efeff7f7ffffeg19/effff7fff7f7efffeg13/efffeg31/efffefffffffeffff",
  "fefffe7g10/7fffeffeg14/bffaffafbbg10/7effbf37ffaf7g23/37g17/3g16/bfffffffffeg13/3fffff",
  "effffbfeffffffbg15/aag27/bfbfffffafffffebffbbg17/bg19/bfffbfffffffbffbbfbfffbbffeg21/a",
  "fbffabfbbfbg12/bfbfffffafffefbbfbffeffeeffffeaffffbg30/effbg14/afabfabfbbffeff7efffffa",
  "feff7efaff7ffbfffffffffefffffffeg14/7ffffffefffffffefffffafffeg16/7g12/bfefffefbfffbff",
  "fffffbfffaffff7fffff77fffefaefff7efffffffaffffebfafffffffffefff6ebfbb3fbff37ffffbbfffb",
  "3g29/7g12/7fefffefffffffffef7fafbf26ffffffffefefffefefffffffaffffbffffffbffbfbg15/bfeg",
  "14/effbfffffeag22/bg18/afebffefffffffeffabffbg146/efefffffefeeefffefeffffeefffeeg18/ef",
  "effeffffffefffefffffffeffffeffffeg61/efe7ffffbfffeff7g34/efffafbbg14/efe7ffaff3g32/eff",
  "bg22/b3g48/7fffff7fffff7g41/7g211/bfbfffbfbg13/7fbfbg49/7g19/bg19/bfff"]

/-- Packed bitset 87 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask87 : Nat := sunMask% [
  "g83/7g72/eff7fffff7g32/efeg12/7ffffe7g47/7g77/7f7g23/7g39/7g13/7fffff7fff7g53/7f7g39/7",
  "g23/7g19/7fff7g200/eg17/eg41/efeg14/7g305/eg11/7eg46/6ffffffeg35/eg41/eg11/eg29/eff7f7",
  "ffffffffefffffffffeg35/efffffffe7g43/7g35/7g63/7g17/7f7efefffffffffeg22/eg92/eg50/eg41",
  "/eg50/effffffffeffffffffefffffeffeg23/eg92/efffffeffeg21/7g41/7g13/7fffff7g21/7g41/7g6",
  "1/7g23/7g53/7ffffffffeg32/eg86/e7g13/efffffffff7g11/7fffff7g56/eg47/eg25/effeg71/7g71/",
  "eg59/eg74/eg53/eg11/effefffffeg36/eg19/effeffffffeg11/eg65/eg73/effefff7g41/7g70/eg17/",
  "efffffeg59/effffffffeeg41/efffffefffffffeffeg174/eg35/eg16/eg68/e7g11/7g125/7g434/"]

/-- Packed bitset 88 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask88 : Nat := sunMask% [
  "fffffffffbfbg18/bffffbg33/bfffffff7bffbg35/bfbfffbg175/bg45/373fffbg14/bff3b3g34/bffff",
  "33fffff7ffffff7g64/7g23/7g17/7g11/7g17/7g46/bg17/bffffff6fffffeffff3g11/77g35/eg11/7g4",
  "55/efffffffbfffffafffeg13/efffefffbfbfffbf6fffffffffbff3ffffffefff6g31/efffeg51/bg15/e",
  "g11/eff3f3ffffffffaffbefffffeff3f3g38/e3g196/efeg23/efffffffffebffffffffbffbbg18/bg10/",
  "bfffffebffffffffefffffffffbffbg12/efffffefffffffeg23/efeg77/eg174/7eg34/bbffff77bfffbb",
  "ffffff3fffff7ffff3g16/77g16/bfbfffbbfffff7g10/3fbg176/affbg14/efffffe7g10/ag50/bffe7g1",
  "3/bffbg19/efefffffffffeg19/eg10/7efffeg13/efffeg35/efffffffeg10/7g159/bffffffffbg15/ab",
  "g27/bfffffffbffffffbffbbg17/bg23/bg10/bffbffffbg24/afffffbffbfbg12/bg23/efffffbffffbg5",
  "1/bfbbffbg20/eg23/eg35/ag33/bg41/affff7ffffffffafffffbfafffffffffefff6fbffbbffff37ffff",
  "bbfffbbg42/7fffffeg35/efffffffeg49/efffffffffeg41/efefffefffffffeg163/efffffefefffffef",
  "ffeg31/efffefffffffefffffffffeg69/bffffff7g34/efffffbbg16/e7fffff3g35/bg22/b3g48/7g11/",
  "7g41/7g211/bfbfffbfbg13/7fbfbg49/7g43/"]

/-- Packed bitset 89 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask89 : Nat := sunMask% [
  "g11/bg65/7fffff7g35/bg179/bg45/bfbfffbfbg15/bfbg39/bg77/7g17/7g23/7g23/7g19/7fffffffff",
  "bg59/bg11/7g518/eg17/efffffffbfffffbg11/bff3ffffffeg35/eg71/effffffffbffeff3f3ffffffff",
  "ebfbffffffeff3g19/bg20/e3g43/bg27/bfffffff7fffffffffbfbg51/3g17/7f7g68/ebffffffffbffbg",
  "19/bg15/bfbffffffffefffffffffbffbg26/eg23/efeg77/efffeg170/7g35/bfffff7fbfffbfbfffff3f",
  "ffff7g21/7g23/bg17/3fbg59/7g23/7g53/7g56/eg17/eg53/e7g38/eg29/eg10/7g18/eg47/efffffeff",
  "ff7g32/bg23/bg32/7g17/bg51/bg53/bfbfffffbg60/bffbffbffffbg24/bfbg29/bg75/effbffbffbg17",
  "/7ffag23/eg14/7g20/ag20/7g32/bffffffff7g17/7g41/3fffffbg35/7g28/effffffff7g24/affffbg2",
  "7/bg16/effbffffffag41/efebffefffffffefffbffbg164/efffffeg23/efefffffffffeg91/bffffff7g",
  "34/efffffbbg16/e7fffff3g35/bg23/3g314/bg23/bfbg93/"]

/-- Packed bitset 90 in the quad geo8r10pos x certificate. -/
noncomputable def certificateQuadGeo8R10PosXMask90 : Nat := sunMask% [
  "g77/7fffff7g75/7fffff7g34/eg12/7ffffe7g47/7ffffeg72/7f7g23/7g39/7g13/7fffffffff7g53/7g",
  "17/7g23/7g23/7g23/7g65/7g116/efffffeg11/eg17/eg41/eg16/7g317/7eg17/eg35/eg77/eg11/eg17",
  "/eg11/eff7f7ffffffffefffefffffeg35/efffffffe7g17/7g146/efefffffffffeg115/eg63/efeg77/e",
  "g174/7g41/7g19/7g21/7g41/7g61/7g23/7g53/7ffffffffeg47/efffffe7f7g62/e7g23/7g14/eg29/eg",
  "10/7g18/eg47/eg10/7g89/7g260/eg11/efffeg61/efffffffffeg11/efffffeg23/eg35/eg89/eg17/eg",
  "71/eg31/eg15/eg49/efffffffffeg41/efffffefffffffeg153/efefffffffffefffffefffffeg23/efef",
  "ffffffffeg11/eg73/e7g11/7g34/eg23/e7g65/7g434/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R10PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R10PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R10PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R10PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R10PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R10PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R10PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R10PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R10PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R10PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R10PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R10PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R10PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R10PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R10PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R10PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R10PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R10PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R10PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R10PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R10PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R10PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R10PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R10PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R10PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R10PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo8R10PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo8R10PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R10PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R10PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R10PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo8R10PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo8R10PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo8R10PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo8R10PosXMask34
private noncomputable def m33c0 : Nat := certificateQuadGeo8R10PosXMask35
private noncomputable def m34 : Nat := certificateQuadGeo8R10PosXMask36
private noncomputable def m35 : Nat := certificateQuadGeo8R10PosXMask37
private noncomputable def m36 : Nat := certificateQuadGeo8R10PosXMask38
private noncomputable def m37 : Nat := certificateQuadGeo8R10PosXMask39
private noncomputable def m38 : Nat := certificateQuadGeo8R10PosXMask40
private noncomputable def m39 : Nat := certificateQuadGeo8R10PosXMask41
private noncomputable def m40 : Nat := certificateQuadGeo8R10PosXMask42
private noncomputable def m41 : Nat := certificateQuadGeo8R10PosXMask43
private noncomputable def m42 : Nat := certificateQuadGeo8R10PosXMask44
private noncomputable def m43 : Nat := certificateQuadGeo8R10PosXMask45
private noncomputable def m43c0 : Nat := certificateQuadGeo8R10PosXMask46
private noncomputable def m43c450 : Nat := certificateQuadGeo8R10PosXMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R10PosXMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R10PosXMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R10PosXMask50
private noncomputable def m47 : Nat := certificateQuadGeo8R10PosXMask51
private noncomputable def m48 : Nat := certificateQuadGeo8R10PosXMask52
private noncomputable def m49 : Nat := certificateQuadGeo8R10PosXMask53
private noncomputable def m50 : Nat := certificateQuadGeo8R10PosXMask54
private noncomputable def m51 : Nat := certificateQuadGeo8R10PosXMask55
private noncomputable def m52 : Nat := certificateQuadGeo8R10PosXMask56
private noncomputable def m53 : Nat := certificateQuadGeo8R10PosXMask57
private noncomputable def m54 : Nat := certificateQuadGeo8R10PosXMask58
private noncomputable def m55 : Nat := certificateQuadGeo8R10PosXMask59
private noncomputable def m56 : Nat := certificateQuadGeo8R10PosXMask60
private noncomputable def m57 : Nat := certificateQuadGeo8R10PosXMask61
private noncomputable def m58 : Nat := certificateQuadGeo8R10PosXMask62
private noncomputable def m59 : Nat := certificateQuadGeo8R10PosXMask63
private noncomputable def m59c0 : Nat := certificateQuadGeo8R10PosXMask64
private noncomputable def m60 : Nat := certificateQuadGeo8R10PosXMask65
private noncomputable def m61 : Nat := certificateQuadGeo8R10PosXMask66
private noncomputable def m62 : Nat := certificateQuadGeo8R10PosXMask67
private noncomputable def m63 : Nat := certificateQuadGeo8R10PosXMask68
private noncomputable def m64 : Nat := certificateQuadGeo8R10PosXMask69
private noncomputable def m64c0 : Nat := certificateQuadGeo8R10PosXMask70
private noncomputable def m65 : Nat := certificateQuadGeo8R10PosXMask71
private noncomputable def m66 : Nat := certificateQuadGeo8R10PosXMask72
private noncomputable def m67 : Nat := certificateQuadGeo8R10PosXMask73
private noncomputable def m68 : Nat := certificateQuadGeo8R10PosXMask74
private noncomputable def m69 : Nat := certificateQuadGeo8R10PosXMask75
private noncomputable def m70 : Nat := certificateQuadGeo8R10PosXMask76
private noncomputable def m71 : Nat := certificateQuadGeo8R10PosXMask77
private noncomputable def m72 : Nat := certificateQuadGeo8R10PosXMask78
private noncomputable def m73 : Nat := certificateQuadGeo8R10PosXMask79
private noncomputable def m74 : Nat := certificateQuadGeo8R10PosXMask80
private noncomputable def m75 : Nat := certificateQuadGeo8R10PosXMask81
private noncomputable def m76 : Nat := certificateQuadGeo8R10PosXMask82
private noncomputable def m77 : Nat := certificateQuadGeo8R10PosXMask83
private noncomputable def m78 : Nat := certificateQuadGeo8R10PosXMask84
private noncomputable def m79 : Nat := certificateQuadGeo8R10PosXMask85
private noncomputable def m80 : Nat := certificateQuadGeo8R10PosXMask86
private noncomputable def m81 : Nat := certificateQuadGeo8R10PosXMask87
private noncomputable def m82 : Nat := certificateQuadGeo8R10PosXMask88
private noncomputable def m83 : Nat := certificateQuadGeo8R10PosXMask89
private noncomputable def m84 : Nat := certificateQuadGeo8R10PosXMask90

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [100653, 34395, 26601, 53383, 37510, 9990, 157769, 26689, 69659, 93969, 94318, 34629, 233547,
    27052, 161799, 37561, 157810, 26925, 104179, 266336, 27270, 27060, 314902, 107780, 139845,
    94327, 139328, 208122, 70001, 34614, 239, 285, 68232, 49240, 260749, 100741, 34949, 38887,
    27105, 64528, 260681, 161228, 300210, 79174, 303780, 357729, 79314, 28450, 104261, 586, 79230,
    79378, 53488, 79407, 186591, 39489, 66947, 195990, 150384, 37809, 267945, 260807, 79285,
    27395, 49358, 10848, 168390, 303824, 70107, 402481, 136307, 150333, 52736, 243125, 136277,
    243562, 95247, 12334, 101085, 70513, 107107, 10779, 370652, 70915, 125703, 94629, 129808,
    64021, 272176, 94745, 103202, 266658, 37889, 147242, 104417, 28050, 49636, 115651, 63681,
    53806, 79951, 129880, 974, 42974, 299040, 80044, 208717, 222498, 11723, 180261, 235411,
    233568, 208176, 229036, 317048, 272403, 217589, 868, 53903, 1804, 163790, 205679, 1155, 96128,
    115766, 94686, 11794, 289940, 27573, 123151, 188166, 205829, 48919, 111857, 287450, 258414,
    357146, 299958, 294020, 158372, 266620, 220753, 375413, 70886, 28064, 71518, 97335, 11037,
    11828, 226556, 66980, 198628, 71084, 129918, 161371, 368545, 254492, 150944, 210952, 168474,
    72786, 49650, 44755, 28130, 377863, 1833, 280396, 12179, 112280, 11493, 80389, 79653, 104534,
    268251, 300379, 330276, 285693, 54383, 339645, 268306, 36083, 170692, 379415, 13612, 179299,
    71625, 29577, 253958, 346710, 71725, 30891, 270905, 360449, 44835, 186913, 46365, 267023,
    338104, 128857, 346190, 285724, 13432, 80988, 97355, 1872, 200024, 288084, 112936, 268126,
    247117, 169878, 261103, 46791, 36182, 259704, 261144, 116183, 310213, 277908, 310870, 45467,
    346536, 13645, 310177, 163909, 35529, 104858, 344106, 72914, 243644, 254972, 38243, 107333,
    325740, 243986, 50069, 36315, 229469, 35602, 255713, 96506, 73025, 221369, 95903, 40747,
    242290, 123688, 304088, 136779, 40801, 95606, 15121, 357180, 178171, 36756, 117127, 322635,
    271595, 144452, 206096, 233820, 209721, 3586, 193827, 96211, 36149, 142938, 176859, 29543,
    271562, 169616, 208895, 237081, 279312, 55691, 240964, 223620, 29775, 28994, 136494, 360288,
    169784, 17821, 301825, 159152, 286674, 262326, 153111, 317831, 143177, 97683, 212233, 14398,
    273027, 378834, 97721, 83221, 291654, 304724, 113140, 153216, 55739, 16654, 104993, 319473,
    3112, 97940, 65165, 205958, 130860, 69244, 343703, 72531, 239896, 273165, 126259, 243931,
    140856, 105678, 31488, 38402, 229730, 143496, 15682, 163251, 319527, 83871, 98246, 110326,
    97047, 228406, 147542, 341055, 317732, 149328, 55496, 5014, 382990, 72680, 30525, 262265,
    85462, 223062, 115183, 132729, 348133, 131533, 273638, 72744, 193868, 206835, 348763, 308920,
    260211, 112918, 45431, 269654, 357336, 97505, 402526, 280940, 95833, 211866, 253971, 72074,
    142150, 103440, 14276, 397521, 217983, 96688, 179084, 31123, 152276, 72303, 143815, 72316,
    143215, 151626, 325788, 268628, 217865, 83292, 147697, 212335, 302633, 169994, 4114, 113167,
    83337, 304320, 211958, 300124, 180958, 280134, 198699, 74456, 84702, 139469, 198707, 218024,
    198735, 73544, 105546, 41005, 317790, 137282, 29991, 278007, 140452, 304822, 294614, 72602,
    250385, 400136, 291607, 181033, 168624, 344133, 159460, 166378, 142412, 201356, 46554, 136871,
    364410, 83704, 190215, 152697, 252910, 181095, 235686, 50255, 159529, 152814, 309208, 259080,
    147830, 416295, 304619, 97101, 299589, 252952, 137579, 327291, 113505, 170586, 136915, 131469,
    383034]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [5212, 350921, 153626, 140577, 340542, 208988, 81755, 107374, 217810, 322736, 131709, 143862,
    270154, 304746, 127584, 147716, 123395, 302172, 15191, 83438, 4198, 113174, 300506, 166038,
    343417, 164598, 159306, 374443, 170884, 139495, 368570, 31451, 4664, 51037, 83681, 67544,
    107548, 140929, 304904, 36701, 190515, 344176, 117199, 51193, 117334, 396428, 418645, 387572,
    144645, 381542, 310516, 222422, 418678, 144740, 196757, 273931, 331769, 300793, 268794,
    171465, 331785, 86201, 405788, 248661, 428305, 237236, 182017, 337994, 327514, 417030, 253807,
    319607, 222312, 274172, 392949, 98691, 113866, 285029, 379531, 425085, 313375, 202006, 262970,
    426050, 145433, 288661, 310674, 6491, 32220, 218902, 331963, 191278, 398741, 19777, 393464,
    150193, 227069, 305684, 305727, 223979, 344742, 19905, 344755, 288813, 148251, 149904, 111753,
    401148, 325082, 312370, 408829, 230732, 374212, 350525, 210819, 194593, 191324, 197920, 6672,
    383809, 198954, 148304, 219068, 171978, 327780, 305944, 263490, 188778, 395957, 6892, 68889,
    318055, 188113, 118990, 87770, 74685, 353980, 74704, 364184, 283339, 338328, 230912, 274881,
    74767, 396925, 153820, 379074, 408910, 412087, 409562, 234304, 318173, 418777, 309788, 88115,
    153921, 384567, 75082, 224653, 416455, 316324, 416466, 224695, 407143, 256719, 224725, 418793,
    327931, 311802, 163491, 20962, 335262, 309833, 326438, 323717, 355046, 323808, 346918, 119633,
    323850, 355967, 364620, 433024, 108604, 367059, 393122, 360255, 385586, 269215, 183426,
    306455, 374945, 327972, 202817, 347011, 313807, 358488, 108622, 58574, 252083, 382049, 88901,
    44465, 313853, 359429, 366017, 347073, 319745, 398912, 126661, 419492, 407225, 203025, 99122,
    210200, 382102, 196961, 264080, 126724, 387434, 275594, 154866, 264129, 259902, 290524,
    388572, 264197, 89318, 356200, 349314, 124246, 316776, 75807, 299664, 306740, 426820, 192445,
    356772, 155103, 159983, 235181, 89646, 227384, 349343, 351255, 215177, 318479, 360754, 401461,
    173551, 106532, 367151, 257302, 339157, 306984, 299755, 394413, 397653, 76400, 225298, 168045,
    343569, 401518, 249165, 285842, 347400, 238173, 23123, 23146, 418956, 430162, 245908, 264395,
    340505, 90405, 416968, 370964, 293347, 245978, 413990, 286758, 410359, 281837, 184284, 418999,
    194981, 289452, 219460, 155767, 343612, 348012, 238500, 160038, 37258, 427188, 177199, 156032,
    334120, 375559, 394923, 9170, 379660, 162736, 203741, 234507, 168804, 215895, 91063, 264833,
    276534, 215920, 364927, 38672, 406531, 307464, 396568, 184664, 396226, 340477, 281923, 246321,
    370251, 24055, 418049, 321576, 393361, 165477, 342505, 410533, 207796, 91369, 404554, 77102,
    336765, 392883, 395442, 174500, 276674, 60530, 174559, 316530, 60610, 234584, 68123, 316088,
    257701, 220731, 91604, 384271, 385303, 307857, 9929, 379984, 246475, 53292, 102904, 100077,
    324543, 278743, 141426, 77646, 284221, 350691, 291295, 128400, 24817, 293393, 216487, 299837,
    47888, 324589, 51929, 388749, 421870, 92554, 221894, 345809, 253858, 419129, 146622, 375639,
    168229, 278924, 308294, 410885, 226101, 239221, 329391, 93189, 175361, 343012, 395678, 26016,
    139784, 401878, 426117, 412700, 61286, 403182, 343048, 271994, 419152, 277643, 334216, 100422,
    390184, 404004, 241926, 419194, 146952, 66272, 128446, 160617, 356683, 379406, 330313, 249458,
    122877, 239446, 353686, 149881, 314829, 373460, 100531, 375693, 390494, 26441, 78650, 373483,
    185706, 185719, 300074, 271297, 26561]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [49204, 26586, 266306, 9954, 34351, 78784, 81, 34410, 69619, 243482, 157850, 10036, 269869,
    34382, 150257, 311019, 125130, 157951, 142032, 78866, 279242, 78861, 128466, 208662, 260663,
    178917, 94062, 34421, 193316, 38853, 157871, 26870, 10331, 94351, 26740, 124438, 220099,
    282294, 63140, 205495, 43781, 160760, 128598, 69803, 266400, 277871, 161274, 303859, 222457,
    45263, 37637, 772, 664, 34828, 303816, 293816, 249962, 179058, 101222, 248843, 44566, 34545,
    179927, 198487, 166963, 94871, 287359, 189111, 158100, 70267, 70375, 48508, 26939, 49288,
    12002, 300282, 80181, 27448, 302306, 100760, 54060, 101539, 205861, 1718, 49405, 94763,
    385129, 63216, 70254, 267651, 196009, 158006, 100997, 206236, 28258, 1319, 39881, 28273,
    64395, 112049, 103338, 384884, 293949, 49886, 3703, 189304, 1765, 36002, 95256, 281642,
    151035, 38120, 150927, 28446, 38214, 29562, 248213, 169249, 127798, 236569, 236605, 82313,
    178218, 299996, 35873, 299062, 43915, 1382, 28091, 39843, 261040, 129948, 49609, 107982,
    124917, 12017, 70562, 1782, 11260, 123217, 103318, 12265, 158973, 266951, 12843, 35491,
    187062, 81259, 2002, 198200, 13944, 38018, 209162, 408606, 200223, 13097, 329638, 292373,
    167304, 82998, 160851, 136592, 81564, 31326, 15362, 244089, 197501, 64228, 291688, 335419,
    44324, 393428, 85299, 143650, 140571, 153037, 62017, 1361, 12152, 1652, 39151, 158296, 205855,
    1218, 49599, 71178, 378292, 300396, 108391, 327187, 116239, 67387, 81951, 28864, 12934,
    292388, 218221, 62228, 340883, 272635, 315003, 16439, 40759, 129342, 130485, 244001, 253536,
    291347, 101890, 56296, 143160, 268601, 212469, 280473, 273349, 124697, 131640, 261923, 147654,
    168616, 211943, 282554, 127574, 341115, 72350, 304411, 14444, 378859, 143891, 117607, 194154,
    72513, 305039, 53111, 281048, 43219, 310494, 115132, 130971, 110199, 201327, 46499, 385085,
    62351, 17107, 267090, 15608, 200567, 259759, 105756, 132187, 304531, 334342, 301996, 309183,
    167602, 164673, 17242, 18089, 259412, 361632, 273536, 186034, 65262, 200616, 51150, 331421,
    344200, 30382, 208294, 206126, 16147, 273627, 84123, 5098, 113537, 137675, 294413, 3647,
    65777, 181634, 143726, 284787, 16364, 262279, 128987, 153079, 182846, 274829, 361317, 172620,
    346124, 7557, 207356, 379133, 416911, 183520, 397036, 203098, 376604, 203288, 8299, 120419,
    187942, 184067, 59705, 332989, 416651, 232016, 318623, 334093, 395425, 59956, 162720, 411963,
    366396, 357653, 203722, 90850, 207659, 367212, 90997, 345590, 386358, 400275, 370262, 370277,
    197196, 337330, 204183, 400319, 361910, 265040, 307706, 100012, 246542, 410590, 354275,
    404791, 126904, 389719, 326338, 175611, 419302, 243465, 160650]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [108714, 94072, 100714, 60, 111514, 78948, 38795, 27124, 123082, 127260, 69751, 94274, 277817,
    53578, 111563, 42771, 49334, 53878, 54070, 28021, 2629, 291529, 107809, 199239, 209411,
    321884, 95620, 95150, 95278, 63301, 199669, 248812, 81238, 84500, 163235, 29041, 65623,
    338197, 34531, 150786, 35997, 28677, 27534, 125673, 189512, 94897, 64729, 139874, 179351,
    200132, 40022, 161873, 82145, 54583, 270126, 123703, 46907, 143909, 67243, 51012, 17079,
    159492, 282588, 387363, 152758, 31652, 288142, 387149, 66638, 245166, 318121, 355784, 21266,
    21515, 422045, 399168, 219499, 368986, 419334, 414531, 121305, 60337, 264935, 387492, 377263]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [43, 34511, 26654, 111514, 48478, 100714, 78948, 78986, 27124, 480, 126932, 42771, 115430,
    49334, 68445, 34531, 95150, 81238, 2629, 84438, 84500, 29041, 65623, 35199, 80234, 101014,
    40556, 94897, 64729, 200132, 161873, 82145, 250326, 109003, 131625, 270126, 123703, 239870,
    3241, 51012, 17079, 4793, 152758, 144278, 170562, 62539, 7396, 283445, 260142, 8069, 90054,
    22922, 219499, 368986, 297426, 354578, 24709]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [34511, 108714, 94072, 100632, 111514, 100714, 280292, 123082, 150697, 127260, 104255, 42771,
    49334, 53878, 42658, 53681, 150503, 28021, 2629, 199239, 248812, 81238, 163235, 29041, 338197,
    12194, 95150, 80234, 94897, 179351, 200132, 389756, 161873, 82145, 2885, 315721, 116379,
    240992, 46373, 130232, 242315, 109751, 278048, 270126, 365498, 327209, 267082, 51012, 17079,
    159492, 300672, 282588, 152758, 31652, 170562, 62539, 318121, 7402, 21515, 267780, 358530,
    328168, 422045, 260142, 399168, 219499, 232316, 121305, 60337, 33716, 324473, 264935, 387492,
    359749]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [111274, 52530, 78948, 60, 78942, 115374, 78986, 34467, 480, 277817, 27124, 42771, 49334, 79540,
    150529, 248812, 28021, 111537, 199669, 150786, 321884, 95620, 54070, 95150, 286842, 63301,
    94897, 64729, 158433, 280990, 242315, 54583, 250326, 140287, 123703, 84500, 239870, 65623,
    152758, 288142, 245162, 362792, 355784, 202841, 356032, 358528, 422045, 343185, 8069, 24709,
    226276, 266078, 377263, 383453]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [43, 285602, 52530, 69637, 34511, 26654, 37543, 10036, 27138, 27257, 150257, 45185, 48478,
    178917, 63097, 268, 260671, 78866, 94081, 100760, 155, 260271, 303752, 94143, 69781, 69367,
    26939, 42842, 127347, 10097, 48508, 94062, 123060, 63140, 94261, 293783, 480, 68244, 45353,
    768, 269881, 369109, 157908, 236312, 150697, 303859, 280966, 10419, 80234, 129466, 179062,
    39318, 210730, 114849, 115430, 272305, 80510, 1146, 150400, 242278, 70254, 94016, 287359,
    70026, 34847, 42658, 248843, 39059, 94911, 150849, 28252, 129797, 104553, 52732, 129992,
    80048, 35022, 35199, 95106, 63270, 125765, 124917, 68525, 79806, 95466, 68481, 101588, 49609,
    101014, 40548, 45322, 67019, 107419, 94997, 12209, 107968, 45381, 39637, 11075, 243617,
    240487, 112945, 242009, 39705, 1978, 13097, 82998, 72167, 116857, 36469, 262371, 136331,
    294010, 267651, 12112, 115778, 35053, 128709, 28372, 129903, 1652, 123217, 103318, 311090,
    1218, 95438, 321275, 2338, 200059, 199809, 112632, 13589, 189294, 81259, 223562, 2651, 116252,
    46162, 211093, 101761, 151317, 371385, 408606, 169249, 199887, 71853, 243753, 50554, 14934,
    292373, 304029, 209547, 243787, 277890, 170731, 348670, 209175, 244001, 277966, 136592,
    400917, 239870, 170793, 282669, 362064, 372244, 170342, 55063, 66573, 346552, 144125, 105756,
    44324, 144278, 139166, 85835, 273621, 313042, 62539, 228071, 220864, 272089, 150786, 266641,
    208198, 158940, 268130, 28446, 2322, 69396, 116058, 64128, 325016, 97422, 286934, 139382,
    50002, 243983, 43035, 250230, 67387, 95732, 71773, 161873, 261190, 188434, 261377, 96518,
    61906, 96585, 46409, 61935, 130582, 152225, 268601, 212469, 109003, 236756, 147654, 171143,
    84500, 211943, 137122, 124728, 162162, 407621, 43168, 128916, 223006, 181415, 4181, 50880,
    40281, 170364, 241349, 259394, 55098, 41038, 4348, 294787, 190151, 16882, 281048, 14475,
    15356, 137357, 105604, 31359, 241363, 3241, 288328, 249534, 255815, 147807, 55891, 144104,
    63421, 218338, 385085, 304860, 369581, 196234, 15589, 109872, 309147, 273201, 30254, 4961,
    41294, 171115, 143650, 5098, 270835, 190567, 313145, 166469, 419212, 86018, 262505, 132932,
    327451, 351133, 309301, 392715, 295348, 258567, 379483, 177892, 309501, 374277, 258651,
    419385, 383668, 389829, 312341, 428148, 110612, 167681, 274819, 362761, 43387, 420016, 380458,
    361317, 371638, 419429, 292217, 368477, 129257, 75099, 214363, 102635, 7153, 231127, 354055,
    387770, 202763, 380648, 383392, 275315, 356031, 360750, 7947, 7998, 22370, 324078, 361947,
    8156, 338992, 328320, 426848, 419516, 311381, 406771, 76276, 184067, 394963, 387877, 345403,
    392396, 417581, 23476, 286452, 386215, 380914, 90850, 23840, 267802, 391970, 24709, 221330,
    146373, 77837, 204413, 148477, 433731, 386510, 146642, 135966, 281366, 333633, 419302]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [49204, 266306, 69619, 78784, 81, 27124, 78942, 34351, 26740, 193316, 49465, 10393, 517, 27179,
    126932, 179927, 279242, 78861, 69803, 94957, 293816, 49288, 266400, 70323, 128466, 28258,
    291323, 302306, 64729, 82145, 78948, 10892, 303808, 12152, 1592, 1765, 12002, 300282, 385129,
    260835, 54060, 39843, 261048, 36002, 39881, 53916, 112049, 158973, 378292, 2629, 50045,
    169198, 248213, 13012, 128790, 209162, 340883, 272785, 131640, 127574, 72350, 131921, 162195,
    153257, 387361, 31847, 16147, 101539, 28091, 281642, 151035, 39151, 11260, 12053, 104103,
    28273, 49599, 81795, 151244, 266951, 344234, 81238, 116239, 292388, 206450, 13944, 312850,
    291588, 131625, 73193, 84438, 217832, 124697, 168616, 282554, 341115, 117607, 181675, 164565,
    143339, 5390, 299280, 131937, 55836, 74471, 17979, 212542, 188488, 15439, 170897, 130971,
    206017, 113389, 334342, 301996, 167602, 212131, 137675, 3647, 278247, 278271, 138887, 51265,
    74647, 128993, 426627, 88042, 57962, 191728, 183399, 231736, 260142, 120419, 187942, 184105,
    429115, 163508, 240876, 432836, 59705, 162720, 411963, 368986, 264655, 329085, 431107, 363410,
    92075, 329890]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [34361, 93957, 303686, 61564, 201, 10232, 42579, 217461, 78906, 27179, 42674, 10393, 68219,
    147111, 222487, 63112, 27097, 10272, 42766, 94224, 78861, 199433, 199190, 126932, 199486,
    104244, 34459, 142828, 61740, 64729, 115415, 115486, 222006, 128547, 79309, 189455, 70131,
    277848, 3705, 1592, 39866, 221081, 114902, 114880, 235467, 46018, 70405, 372480, 97495, 2765,
    43628, 10894, 64777, 44029, 1262, 1497, 268096, 123256, 12053, 158424, 28201, 127061, 248905,
    299352, 344234, 127527, 189142, 13012, 277941, 292437, 236590, 109543, 261112, 117483, 73240,
    127574, 117607, 228280, 248230, 236278, 271615, 387361, 104725, 363980, 310417, 61605, 300189,
    53978, 70670, 266853, 158206, 49886, 48903, 70562, 11260, 12065, 49599, 130096, 378818,
    130132, 2511, 80756, 200967, 314983, 116239, 189187, 187078, 71703, 346720, 179427, 253630,
    211682, 72952, 13113, 201203, 164177, 253536, 72155, 229115, 73193, 96742, 236805, 386707,
    394222, 125868, 74471, 300491, 164585, 73677, 252884, 170897, 206017, 36567, 113389, 108069,
    288365, 17242, 54719, 40500, 110344, 212131, 74022, 278247, 161642, 97204, 278271, 138887,
    383110, 119003, 127976, 270277, 269082, 263559, 427284, 162501, 191728, 58555, 253388, 260142,
    259918, 99265, 389637, 8171, 275859, 196367, 155297, 432836, 59705, 368986, 314368, 396273,
    432317, 246520, 284269, 286573, 160183, 47871, 48780, 326294, 142598, 314594, 66116, 92709,
    246822, 26301, 286660, 378725]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [34361, 69619, 81, 78784, 100632, 34522, 61564, 10232, 94351, 34351, 78906, 27179, 279242,
    280292, 68219, 49288, 179927, 49465, 1821, 28258, 78861, 107849, 36002, 28301, 199190, 70323,
    266355, 78948, 268043, 199486, 70131, 277848, 28091, 361395, 94228, 27097, 53978, 268223,
    3705, 39866, 291323, 97495, 240992, 72350, 66478, 54060, 1497, 123256, 39151, 114902, 187496,
    169851, 266951, 299352, 272785, 109543, 291588, 117607, 386707, 138795, 131937, 248230, 16147,
    250581, 260760, 10894, 1361, 196130, 70562, 11260, 28273, 53916, 11286, 70405, 130132, 302503,
    209452, 304187, 253873, 97429, 151244, 71178, 200967, 127527, 187078, 71699, 206458, 211682,
    13944, 268335, 312850, 130232, 72155, 73193, 402372, 341115, 228280, 394223, 164565, 83465,
    55836, 74471, 17979, 41040, 188488, 105620, 229585, 73926, 108069, 110220, 30145, 351649,
    105130, 236278, 291707, 387361, 110344, 212131, 131453, 363980, 278243, 153590, 138886,
    305115, 295270, 108487, 51265, 291755, 362883, 191728, 362971, 89306, 231736, 260142, 99265,
    309982, 184105, 339978, 240876, 59705, 236251, 372380, 91512, 314368, 431107, 381280, 121851,
    228845, 430401, 142598, 360180, 246822]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [157742, 69619, 93957, 78784, 81, 205398, 27124, 78942, 37637, 94458, 157871, 126940, 49288,
    44556, 199433, 10393, 111537, 44566, 61605, 53516, 193316, 42766, 179927, 220091, 94957,
    266427, 293816, 36002, 78861, 45757, 10272, 147111, 277848, 39866, 63216, 302306, 2765, 78948,
    115415, 42674, 1592, 261048, 1765, 299112, 286842, 150529, 114880, 64729, 277941, 109543,
    94038, 43628, 79309, 300189, 45869, 3703, 68497, 300282, 53916, 385129, 101664, 127061, 50045,
    169198, 13012, 359703, 84438, 127574, 117607, 116502, 131921, 387361, 17242, 16147, 363980,
    69795, 10597, 115745, 49886, 101539, 151035, 39881, 1718, 112049, 211621, 96227, 130132,
    375295, 209452, 2511, 80756, 266951, 200967, 116239, 189187, 346720, 179427, 163865, 28901,
    253630, 127765, 72952, 194076, 340883, 82266, 105341, 286223, 164177, 131625, 280802, 300455,
    137196, 394222, 319380, 143339, 74471, 280821, 164585, 305039, 188488, 310500, 15439, 170897,
    206017, 273180, 167184, 113389, 108069, 170081, 63452, 98137, 301996, 4936, 40500, 110344,
    3647, 85523, 278247, 36857, 278271, 138887, 182092, 383110, 128993, 245341, 259438, 377641,
    163508, 246124, 343747, 162720, 314368, 329890, 430401]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [49204, 266306, 34511, 34361, 78784, 26654, 81, 34351, 100632, 111514, 69619, 10036, 48478,
    34382, 208153, 78861, 123082, 78866, 280292, 94072, 10331, 100760, 178917, 94351, 128466,
    26740, 26870, 34421, 279242, 27179, 49288, 293783, 160760, 205495, 303752, 269881, 248572,
    127347, 248843, 26939, 49314, 179927, 664, 80234, 150697, 303859, 68244, 287359, 94957, 70026,
    95466, 28091, 36002, 179058, 158100, 45381, 281642, 361395, 187496, 42842, 123062, 10807,
    28258, 129464, 53681, 45263, 94871, 42771, 303816, 35199, 101539, 12002, 70323, 42658, 49472,
    70254, 123258, 175785, 39059, 94897, 103338, 125139, 260835, 136331, 293949, 54060, 267651,
    12194, 35873, 299062, 12017, 68525, 1652, 39151, 103318, 39881, 187052, 315598, 151244,
    248213, 13097, 68481, 12209, 1361, 189304, 95106, 28372, 95150, 124917, 129903, 70562, 1782,
    28273, 53916, 12265, 28446, 291323, 13589, 300396, 71773, 218221, 13944, 177375, 384884,
    329638, 240992, 82998, 4096, 277966, 97798, 299996, 94997, 161421, 28217, 107982, 28699,
    11260, 123217, 81795, 71178, 266951, 378292, 116239, 2002, 198200, 50045, 371385, 199887,
    315003, 209528, 250156, 129342, 136592, 105383, 124697, 131640, 166834, 300455, 107419,
    407621, 226680, 84658, 3241, 110199, 369581, 29041, 4793, 309231, 374456, 29120, 405722,
    144374, 65262, 85299, 139166, 16147, 170562, 278243, 10419, 294002, 198150, 12065, 385129,
    150503, 243983, 250051, 12804, 223562, 28864, 95732, 29665, 151182, 315721, 261190, 268335,
    272785, 272635, 46373, 272200, 312850, 130485, 244001, 291345, 101890, 130232, 67484, 291588,
    312903, 143160, 311139, 268601, 127828, 109003, 29888, 73193, 217832, 270126, 168616, 282554,
    36469, 341115, 72350, 14444, 137122, 117607, 228280, 181675, 180917, 327209, 73385, 164565,
    143339, 46207, 140408, 299280, 83465, 131937, 248230, 55836, 262371, 17979, 55063, 212542,
    301925, 313087, 53111, 15363, 16948, 65583, 130971, 108051, 255815, 46499, 346552, 217896,
    105130, 105756, 334342, 44324, 105768, 18089, 181144, 361632, 31652, 273536, 38465, 331421,
    132641, 17539, 4961, 41294, 84123, 143650, 62539, 124789, 305014, 228069, 143726, 153079,
    138886, 51265, 74647, 167681, 274829, 380458, 361317, 419429, 426627, 368477, 420675, 323552,
    75099, 191728, 316356, 318276, 387764, 414194, 376521, 424600, 7402, 172620, 395246, 202767,
    183520, 202915, 358530, 187442, 296695, 172949, 369882, 397036, 203098, 419641, 328168,
    119962, 89306, 231736, 260142, 220274, 283700, 99265, 8299, 120300, 426848, 376725, 406771,
    309904, 240876, 59705, 238420, 399168, 219499, 90850, 264655, 337594, 184687, 47742, 174406,
    370277, 197196, 33716, 324473, 387492, 91512, 431107, 391978, 134178, 135648, 370634, 419302]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26586, 69615, 9954, 63075, 34712, 108714, 157850, 38853, 311019, 94062, 63140, 150257, 142032,
    123099, 303106, 27097, 220099, 10892, 368866, 70267, 129149, 48508, 198487, 44737, 158296,
    125690, 166963, 27448, 70375, 772, 158006, 12152, 39843, 300282, 49405, 82912, 236605, 273349,
    190538, 104286, 49886, 199239, 150890, 151035, 94763, 248812, 38214, 252819, 158973, 293492,
    96276, 179351, 389756, 50434, 327187, 292388, 61872, 54395, 229444, 198571, 103346, 236569,
    243787, 253536, 109751, 365498, 261923, 211943, 72513, 305039, 240755, 31326, 36572, 259412,
    56112, 164746, 309233, 74580, 422045, 203288, 311381, 416651, 232316, 337330, 267802, 248473,
    361910, 204331, 156705, 381280, 227674]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [69637, 37543, 34522, 155, 150257, 78906, 63140, 94062, 129689, 108734, 123099, 480, 45353,
    272305, 95452, 68477, 80510, 94016, 368866, 268223, 39866, 189278, 129149, 27097, 34463,
    94261, 109307, 28178, 11075, 53730, 209175, 48508, 129696, 109361, 109289, 12112, 101588,
    196130, 79806, 3719, 169234, 80272, 94889, 286202, 2651, 211093, 71908, 109543, 240755, 94081,
    440, 35053, 3705, 1821, 178250, 127527, 96518, 243787, 109751, 211943, 153173, 131776, 394223,
    138795, 362064, 128922, 126184, 181415, 50880, 229710, 72513, 5541, 30145, 55891, 144104,
    385085, 131189, 222673, 177448, 190538, 164746, 196660, 110344, 212131, 363980, 289068, 75432,
    179267, 428221, 281763, 59032, 372474, 311381, 309982, 387877, 339978, 361076, 215949, 232418,
    267802, 372380, 314368, 156705, 381280, 392118]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26586, 69615, 78782, 34522, 63075, 108714, 155, 10234, 142032, 78906, 123099, 311019, 280306,
    79085, 272305, 68477, 27097, 139304, 10756, 95452, 39866, 70375, 109307, 1402, 189278, 198324,
    29522, 319518, 187819, 129149, 109361, 248858, 368870, 70589, 44593, 150728, 300282, 248812,
    389756, 261162, 61872, 236605, 109543, 82338, 180835, 153173, 14482, 85198, 65765, 142056,
    772, 3705, 42645, 321885, 28178, 147416, 61777, 1821, 38214, 252819, 286202, 96276, 2651,
    327253, 151083, 54395, 36299, 14934, 73040, 109751, 195694, 365498, 261923, 341126, 316717,
    72513, 150107, 259412, 190538, 196660, 72662, 316191, 110344, 212131, 325322, 74580, 128993,
    338392, 58126, 318427, 422045, 281763, 423758, 372474, 225089, 311381, 417558, 299785, 372380,
    156705, 381280, 392118]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43, 9954, 269869, 157850, 155, 38853, 63140, 150257, 94062, 129733, 480, 49465, 78948, 220099,
    198487, 80510, 124438, 44566, 266400, 10892, 158006, 300282, 48508, 12152, 39843, 772, 12112,
    28178, 3719, 1218, 163061, 158973, 2651, 273349, 127574, 131921, 153257, 153037, 517, 279585,
    101588, 151035, 158296, 49599, 94763, 38214, 179351, 50434, 292388, 14934, 236605, 96518,
    243787, 73040, 140155, 365498, 211943, 50743, 362064, 128916, 5382, 162195, 181415, 72513,
    240755, 31326, 385085, 63452, 85835, 273627, 3647, 418609, 75432, 346124, 58409, 203288,
    311381, 90357, 332989, 416651, 411963, 248473, 24709, 246542, 146373]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [43, 285602, 52530, 78798, 81, 26654, 34410, 69619, 150257, 157951, 269869, 78942, 78986, 27124,
    34467, 27138, 178919, 268, 63097, 78948, 260671, 260271, 100760, 303752, 127347, 37637,
    157871, 94143, 69367, 193316, 126932, 235277, 94062, 480, 49288, 48508, 63140, 44566, 772,
    78861, 69803, 111537, 222242, 199433, 280966, 61605, 269881, 39318, 94038, 747, 128598,
    236312, 123062, 189455, 179927, 199457, 357214, 266400, 36002, 242278, 28021, 64729, 220091,
    115570, 53608, 94957, 298971, 293816, 129464, 302310, 199446, 303808, 115453, 261048, 281582,
    94763, 79309, 115430, 45869, 12112, 35062, 40548, 1718, 104553, 112049, 49578, 35997, 286842,
    101014, 45381, 28446, 64395, 150400, 63216, 95620, 49609, 80234, 158100, 28258, 11075, 150529,
    385129, 10597, 94997, 43915, 1765, 300282, 95150, 107968, 63301, 95438, 112945, 242009,
    158433, 68445, 38018, 408606, 82145, 359703, 292373, 282120, 348670, 82471, 65440, 223006,
    46939, 293949, 294010, 260920, 49886, 101539, 3703, 39843, 279585, 1524, 12017, 1652, 208198,
    39881, 150927, 49599, 149125, 170685, 101664, 127061, 233611, 158973, 266951, 327144, 344234,
    378292, 322557, 189294, 81259, 49172, 116239, 2010, 67387, 253630, 68652, 167052, 13012,
    72952, 128790, 71829, 209162, 169253, 236569, 272785, 167304, 82266, 82998, 351637, 304029,
    277890, 40759, 130485, 222665, 244001, 160851, 277966, 400917, 131625, 84429, 84438, 131640,
    147654, 127574, 117607, 239870, 5375, 116502, 131921, 372244, 162195, 259268, 65183, 31326,
    206017, 344251, 105756, 65623, 63452, 44324, 387361, 167602, 17242, 16147, 273621, 123486,
    3647, 107565, 153037, 272089, 268235, 150786, 12152, 1782, 281642, 151035, 11260, 5304, 1218,
    2322, 147286, 243617, 69012, 269991, 209452, 2511, 42999, 3848, 97408, 12404, 286934, 139382,
    81795, 1953, 243983, 43035, 226565, 250230, 28864, 346720, 292388, 355301, 13944, 29665,
    29695, 291529, 338082, 322315, 188434, 340883, 14934, 272635, 209528, 243658, 54537, 272200,
    140181, 227813, 170731, 208286, 54583, 266780, 116436, 81564, 250326, 180835, 143773, 123703,
    84500, 211943, 341115, 362126, 137196, 112774, 327209, 16673, 319380, 143339, 362064, 128916,
    46207, 5390, 299280, 50795, 181415, 83493, 50880, 195874, 280821, 105511, 241349, 74509,
    66573, 212542, 65196, 294787, 305039, 188488, 15356, 253933, 310494, 241363, 15439, 197501,
    3262, 273180, 167184, 144104, 385085, 304860, 105130, 271615, 200567, 159492, 291688, 56019,
    301996, 209334, 144278, 4936, 31870, 73982, 126397, 65777, 346822, 270835, 220864, 36857,
    112863, 3648, 102354, 278271, 138887, 98499, 295278, 133110, 235749, 313233, 268907, 251047,
    379481, 177892, 249003, 118567, 145399, 235803, 357999, 428148, 363885, 128993, 274829,
    361317, 408868, 88042, 315339, 57921, 259438, 313779, 7841, 356032, 316447, 347931, 376604,
    7984, 203288, 219340, 8069, 8156, 8299, 120419, 302218, 332887, 173656, 192591, 316632,
    297220, 163508, 392367, 418487, 332989, 293366, 360958, 246124, 318623, 59956, 162720, 366396,
    417477, 419827, 297424, 90997, 264953, 340617, 361910, 354578, 24709, 249352, 174843, 386398,
    430401, 122200, 156944, 265578, 374608, 277258, 363793, 383453, 185593, 124361]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [111274, 49204, 266306, 9954, 157742, 60, 34322, 243482, 311019, 108348, 115374, 517, 94351,
    161274, 70323, 70254, 103338, 26939, 38853, 94470, 61750, 35873, 112497, 136592, 128466,
    124438, 129733, 158006, 38103, 28360, 206236, 123217, 79540, 187062, 29562, 81273, 286223,
    56296, 268601, 280473, 282554, 50668, 83109, 164565, 222989, 262371, 153257, 74476, 190131,
    73648, 181737, 62539, 5098, 181634, 31982, 128985, 186764, 245162, 330842, 402455, 202841,
    183520, 361941]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [93957, 157742, 48813, 37543, 79001, 94458, 10393, 78866, 10379, 69637, 69781, 68244, 94261,
    155, 269597, 266355, 42766, 34745, 43628, 48478, 124438, 94016, 53429, 94470, 303859, 115415,
    300189, 68497, 277941, 94081, 287355, 125765, 79627, 68525, 123217, 79540, 96227, 250185,
    101981, 181737, 157908, 35022, 267651, 1592, 38103, 34849, 272517, 130424, 13589, 179427,
    28901, 46162, 185765, 127765, 199841, 164040, 29660, 199900, 261190, 38307, 66491, 129328,
    286223, 209175, 233724, 137042, 268601, 109003, 280802, 36469, 162162, 394222, 244252, 83320,
    55826, 279662, 4181, 164585, 55063, 281048, 209259, 55982, 241407, 139166, 132708, 40500,
    143650, 62539, 5098, 228071, 313145, 392201, 352086, 309501, 231127, 202763, 202841, 377641,
    22370, 328320, 114449, 184071, 433757, 155622, 322139, 9719, 307831, 66116, 353697, 26418]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [49204, 34511, 9954, 266306, 37543, 48478, 10036, 517, 78866, 94351, 111514, 108348, 69781,
    26740, 94897, 160760, 248843, 70254, 38853, 129733, 70323, 303859, 39059, 26939, 287359,
    12002, 125765, 329638, 128466, 94081, 70026, 42771, 54060, 35925, 161873, 82313, 136592,
    262371, 153257, 94470, 267651, 35199, 161421, 80510, 124917, 123217, 158940, 13589, 166978,
    46162, 95786, 13097, 103654, 261190, 292433, 268601, 109003, 280473, 273349, 124697, 282554,
    36469, 378859, 143891, 170793, 164565, 55836, 55063, 281048, 55982, 273201, 132187, 334342,
    309183, 49019, 143650, 62539, 5098, 137675, 228071, 181634, 354972, 416078, 260142, 22370,
    361947, 187942, 184067, 90357, 59705, 90850, 207659, 367212, 329085, 354275, 26418]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [111274, 298901, 157742, 9954, 34322, 93957, 37543, 115374, 69637, 94223, 26939, 48813, 94016,
    10393, 53595, 34745, 38853, 107849, 161274, 266355, 28301, 43849, 128466, 124440, 43628,
    94470, 287355, 321384, 112497, 61750, 111369, 39721, 157798, 129733, 157914, 97310, 35925,
    1592, 38103, 34849, 28360, 108876, 11042, 79627, 79540, 39050, 28764, 189675, 81273, 290125,
    179427, 28901, 62291, 129328, 286223, 280473, 162162, 377891, 181737, 40500, 105184, 181634,
    5249, 128985, 426558, 387630, 412529, 330842, 318277, 354072, 202841, 328320, 353697]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [41, 102994, 160677, 38771, 43562, 34497, 155, 111514, 69667, 78866, 266336, 124440, 94135,
    63112, 94224, 199190, 129689, 239, 10272, 26994, 195245, 10232, 26925, 78906, 69811, 293762,
    252749, 26768, 235277, 34667, 34467, 303686, 310417, 208122, 377, 34612, 260733, 68244, 34697,
    115415, 27105, 129678, 34794, 260749, 94261, 42523, 44580, 103034, 400, 107092, 69916, 94941,
    168392, 27650, 37850, 291492, 37741, 279884, 280757, 107247, 70070, 94578, 94537, 53636,
    259172, 27864, 28450, 136277, 94722, 10661, 27700, 104244, 115430, 115453, 300189, 186577,
    266383, 95660, 94686, 179221, 43685, 299044, 335144, 198324, 703, 268096, 269911, 1215,
    272162, 39067, 180263, 114880, 43831, 199448, 28130, 180227, 125681, 27669, 11899, 235415,
    69388, 221055, 46072, 108829, 285658, 242278, 233598, 319343, 142828, 53976, 70670, 12304,
    1497, 70513, 125765, 68535, 95466, 28489, 158394, 12152, 150971, 268474, 11416, 70254, 80427,
    38989, 70589, 217729, 96128, 266641, 49650, 272089, 68477, 12194, 1181, 27937, 68497, 107966,
    158206, 53792, 1346, 35053, 39548, 63705, 70592, 205886, 108367, 44029, 35416, 54070, 124917,
    272420, 70684, 30723, 79646, 186375, 13012, 186913, 196535, 95866, 82266, 95901, 209560,
    116005, 198150, 28741, 97353, 292425, 116677, 288144, 180570, 252818, 158982, 13589, 310870,
    28784, 14779, 300371, 221135, 376041, 71632, 177325, 314983, 223562, 97495, 197621, 206388,
    2651, 176873, 12890, 228342, 12924, 177260, 179437, 311540, 116300, 96431, 187427, 82097,
    360449, 268304, 50534, 128857, 107370, 272671, 71446, 96585, 103705, 46409, 48987, 181290,
    254978, 261112, 158663, 151556, 107391, 44272, 126173, 233775, 392789, 181444, 116949, 40970,
    243893, 259274, 136850, 159379, 291607, 212746, 211114, 273180, 30198, 144128, 132171, 364410,
    143553, 209677, 320718, 152814, 144486, 350921, 161640, 5652, 108104, 248255, 35036, 49918,
    13415, 35461, 357750, 104579, 169813, 205894, 268487, 180781, 35477, 375434, 405457, 255689,
    29404, 29411, 12363, 140068, 242009, 320455, 158433, 222781, 185805, 299352, 302524, 2010,
    243646, 81324, 2070, 294442, 112436, 247990, 272464, 2113, 222862, 44835, 199887, 13113,
    228196, 337860, 117973, 196074, 222396, 300089, 211886, 123631, 116436, 250322, 229503,
    147462, 73240, 273366, 73282, 290827, 167147, 218278, 147685, 304411, 226889, 389545, 170317,
    386707, 258513, 50730, 65115, 279662, 17998, 14455, 30001, 43189, 107160, 272936, 326678,
    180676, 72535, 179522, 179543, 147474, 31326, 67253, 151737, 16944, 84835, 241363, 49004,
    115132, 268204, 117024, 15490, 108051, 5513, 371591, 131056, 143496, 51067, 46567, 209652,
    132231, 212618, 370721, 229796, 348538, 49020, 39819, 162372, 105213, 382990, 212141, 250581,
    74022, 51253, 159598, 278247, 36856, 38574, 259621, 282711, 116045, 288072, 255871, 97407,
    322487, 272593, 81194, 208895, 281490, 209138, 361565, 40062, 338082, 40673, 379856, 229351,
    29819, 72074, 301829, 159156, 258505, 95942, 170760, 16467, 109809, 31123, 261906, 153127,
    217843, 84494, 127083, 168596, 299524, 15058, 127576, 190347, 187786, 137160, 189769, 226903,
    72379, 163634, 138795, 170019, 320169, 42816, 258471, 48548, 362051, 226919, 153230, 190370,
    176135, 248230, 181415, 50875, 40281, 55098, 118074, 188500, 229522, 72544, 270402, 66581,
    186027, 62351, 31525, 55966, 3406, 397877, 241407, 218405, 375456, 132289, 62355, 153360,
    137508, 312211, 270826, 248021, 186725, 41294, 110344, 55526, 229095, 147577, 65777, 84201]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [178409, 72744, 190567, 97217, 98407, 130392, 46279, 96267, 28801, 35529, 189142, 95833, 243795,
    97663, 185949, 131775, 290065, 175933, 279631, 372244, 50811, 252884, 248039, 212583, 110220,
    144096, 63421, 181093, 144204, 304569, 229761, 304906, 313038, 40479, 40480, 161027, 31900,
    141021, 3586, 144527, 220562, 84308, 190883, 260234, 419865, 171572, 256150, 144939, 182062,
    335788, 274099, 341377, 237415, 258567, 237428, 400977, 320260, 171708, 374136, 218740,
    182157, 56844, 365638, 409652, 391202, 268928, 392979, 19034, 213346, 309415, 320837, 274276,
    221675, 409486, 32137, 335905, 365734, 348937, 415985, 427970, 19367, 348971, 86978, 334383,
    334676, 191278, 270487, 383110, 419967, 20207, 365815, 408085, 251449, 427985, 230769, 411298,
    146176, 332182, 408843, 87581, 182749, 87624, 305962, 6838, 274792, 323411, 119003, 87785,
    353980, 20663, 270277, 420016, 263593, 274865, 407121, 396135, 296280, 87861, 379924, 355830,
    408868, 214265, 32691, 166488, 161067, 230987, 128078, 214310, 296458, 315339, 191676, 153911,
    228623, 394658, 393081, 331155, 352687, 274992, 362883, 420042, 214407, 389068, 407940, 7167,
    88247, 106271, 289068, 301071, 335263, 398878, 258798, 335293, 355929, 7436, 75528, 397509,
    47449, 318318, 306398, 365938, 326554, 326736, 88632, 202775, 231385, 416990, 315891, 108604,
    21521, 398015, 330074, 291856, 313807, 280547, 210143, 165101, 231492, 275361, 51433, 252137,
    386763, 252155, 428001, 202914, 33258, 106413, 296887, 286368, 155032, 316449, 372472, 391822,
    225122, 75986, 76012, 8156, 363211, 339063, 243260, 420091, 316823, 301103, 120384, 22712,
    428475, 399079, 421981, 283811, 22853, 403464, 41897, 394963, 364833, 23028, 355189, 369502,
    76622, 76644, 416968, 287629, 210261, 404520, 241699, 286758, 334037, 59705, 373037, 332964,
    240886, 121005, 307138, 420112, 334077, 121035, 194951, 343294, 413588, 393243, 289509,
    184342, 257429, 23634, 370184, 375050, 184476, 420128, 257514, 297419, 321255, 391967, 195138,
    348566, 310849, 330106, 402989, 336803, 68123, 257701, 271212, 184929, 376927, 168825, 77527,
    77585, 389315, 176592, 424481, 391978, 342550, 91884, 106704, 121894, 366528, 160183, 290609,
    392120, 216487, 280026, 77781, 47871, 174871, 301339, 216524, 403737, 431616, 384782, 252326,
    298024, 265393, 317220, 269409, 265500, 238812, 345779, 129323, 326412, 317353, 134886,
    358994, 424536, 391088, 298196, 409740, 359038, 25534, 292125, 135028, 204558, 204624, 378631,
    315519, 432418, 392550, 216949, 427941, 375569, 107740, 25694, 403959, 298344, 185442, 364302,
    382869, 394112, 141773, 287434, 146821, 298453, 157390, 163695, 52352, 246967, 350261, 135972,
    298723, 175515, 226358, 234941, 102983, 330313, 26308, 298824, 254638, 415619, 227742, 373456,
    26398, 329577, 371372, 388944, 279191, 433111, 298854, 254308, 353777]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [52530, 53383, 26601, 34361, 93957, 26689, 9990, 69637, 37543, 26654, 94182, 178917, 94062,
    27257, 157790, 69367, 219, 69762, 27270, 10393, 43595, 10097, 45185, 768, 217461, 10091,
    10156, 43628, 100740, 27095, 199433, 38910, 123060, 45353, 94016, 293783, 10419, 199486,
    189455, 272149, 63140, 586, 79473, 293838, 221964, 222487, 158268, 222588, 79410, 129466,
    53809, 34459, 115521, 287355, 10865, 123256, 11075, 288020, 78892, 228019, 107804, 79836,
    236312, 70322, 42658, 290002, 104227, 27138, 12065, 128547, 369460, 52732, 70405, 188166,
    43709, 714, 103290, 49613, 70562, 205855, 177927, 269629, 254492, 177301, 280966, 39419,
    95293, 115778, 35861, 124606, 79951, 64662, 12209, 368553, 1573, 63681, 107968, 49928, 1741,
    983, 151283, 186672, 236549, 200287, 109543, 104725, 30586, 136331, 12287, 44593, 70915,
    128709, 95247, 12334, 70725, 11260, 5304, 208176, 111865, 35291, 101701, 325016, 1978, 43035,
    13836, 50069, 270081, 164177, 404888, 130572, 233848, 143177, 282669, 83493, 218024, 4773,
    109872, 236278, 218114, 159533, 29226, 132777, 220864, 241446, 12112, 35393, 35827, 161421,
    101588, 169230, 127061, 372480, 243983, 189187, 45485, 187078, 261557, 372201, 151349, 36315,
    243753, 147388, 170731, 209175, 181307, 73093, 381195, 130582, 244233, 29908, 236756, 31143,
    143797, 84519, 325788, 273027, 137122, 262340, 16563, 170000, 113167, 125868, 255905, 198707,
    170364, 105525, 241309, 110166, 4393, 48930, 218338, 144125, 387361, 132305, 56440, 18033,
    17242, 85835, 273621, 40500, 171115, 51195, 252974, 383034, 153044, 334922, 16314, 50377,
    147595, 313145, 97204, 35022, 70800, 28252, 10944, 351086, 149030, 321275, 2378, 266895,
    112618, 63733, 2476, 268124, 179390, 2600, 330276, 272727, 13761, 346720, 253630, 211842,
    266977, 103652, 44189, 164109, 2973, 164173, 96518, 243787, 129328, 208286, 109756, 304292,
    152225, 357155, 36469, 83148, 162162, 83312, 116916, 280134, 362068, 281036, 117680, 241349,
    44313, 74518, 41038, 29991, 190151, 200400, 105032, 159369, 229559, 170897, 84851, 415018,
    268432, 147807, 284889, 288365, 151896, 44324, 403202, 266816, 36701, 144278, 236989, 3562,
    132708, 67317, 47150, 109064, 17714, 294740, 287257, 241439, 190934, 18658, 309340, 270245,
    369666, 348918, 36934, 222088, 258651, 269012, 331926, 6514, 274423, 32235, 312341, 191288,
    428183, 402818, 392896, 194593, 191324, 195919, 359948, 191400, 312724, 32579, 381929, 412751,
    274819, 127976, 98918, 269082, 364480, 74804, 389252, 20837, 191595, 280952, 399789, 251578,
    429101, 323620, 75099, 191796, 291810, 402097, 119305, 390224, 159784, 154208, 354055, 176292,
    202763, 395977, 418416, 251982, 383392, 88833, 41778, 360640, 384934, 332640, 291882, 47471,
    347048, 292238, 360750, 75771, 231767, 120179, 120225, 387181, 328320, 89610, 22585, 419516,
    249915, 215218, 311381, 225210, 184071, 106554, 367864, 245890, 176483, 326825, 353214,
    162709, 203576, 179990, 334120, 90850, 410451, 234507, 271911, 210476, 314368, 134122, 146373,
    276963, 24893, 420805, 353517, 165615, 148469, 122306, 314594, 246822, 385343, 265700, 301491,
    425623, 428676, 345973, 25756, 100296, 260056, 100477, 399579, 277774]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [157769, 100653, 260671, 124417, 93969, 10210, 147111, 94318, 61605, 27060, 42842, 61564, 10053,
    38845, 42674, 37561, 69781, 94351, 284596, 268, 150257, 109185, 397, 48508, 26939, 34992,
    48478, 127347, 303832, 229272, 27745, 260271, 157798, 79174, 303752, 161400, 64799, 49636,
    139964, 317048, 150400, 11662, 94997, 28050, 123217, 210910, 303780, 271366, 95106, 158940,
    39318, 28201, 269881, 107107, 1262, 95501, 150817, 68525, 168474, 226556, 280396, 222006,
    222498, 235467, 261190, 83681, 402481, 266853, 150786, 3705, 80585, 125703, 80234, 61730,
    151011, 158415, 66980, 44755, 229036, 94911, 64729, 130096, 103597, 344234, 346708, 115970,
    321347, 39967, 101802, 267023, 236590, 73193, 97683, 393644, 14398, 127584, 252796, 181170,
    62539, 228071, 64777, 12187, 70698, 101085, 1146, 300570, 196130, 210952, 103389, 1467, 1804,
    104769, 80933, 40585, 3864, 97429, 198189, 235523, 250230, 346249, 117411, 116252, 95740,
    277941, 71845, 28994, 168918, 277966, 72234, 268601, 217810, 343328, 95606, 96742, 212269,
    236805, 97848, 407621, 382692, 281048, 137357, 243931, 255815, 84949, 201356, 143550, 101472,
    266835, 136925, 350485, 248673, 285551, 391437, 6672, 74685, 364184, 274881, 254146, 313574,
    427817, 418793, 363082, 278428, 359429, 188858, 124246, 7998, 195771, 166902, 120899, 369095,
    9145, 360125, 430213, 351327, 410478, 384180, 91778, 292086, 122230, 168229, 135966, 128446]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [48117, 66778, 34401, 195208, 103009, 235251, 147111, 139305, 69710, 61564, 69781, 79176, 94351,
    38845, 397, 39274, 44634, 157860, 308, 42541, 42674, 235467, 100734, 48513, 63602, 303753,
    94458, 161322, 94010, 10848, 346698, 139964, 42790, 11059, 27745, 94561, 68525, 157980,
    293987, 157798, 39193, 1283, 150817, 151011, 197536, 199663, 70394, 64491, 272391, 161400,
    127386, 408046, 64754, 80585, 233644, 70531, 80234, 226557, 95547, 222004, 255582, 200087,
    107523, 105821, 94921, 64777, 293949, 260920, 45233, 95501, 95106, 80631, 12003, 1146, 52895,
    1782, 1752, 12712, 344234, 346708, 67117, 169174, 82030, 241318, 161930, 236590, 261225,
    129472, 176056, 159207, 402660, 152483, 243909, 164326, 164672, 136925, 228069, 367117, 31941,
    290997, 248829, 12187, 70698, 300570, 196130, 80371, 79627, 115768, 2298, 61730, 158415,
    70980, 281645, 1465, 28278, 54042, 64949, 205578, 104769, 80983, 196473, 200829, 36102, 38200,
    45313, 197587, 95740, 277941, 35585, 177406, 167324, 235728, 187772, 130186, 96614, 272900,
    96742, 312970, 236811, 190102, 5440, 105619, 118089, 132060, 367382, 98052, 244338, 105702,
    319490, 132147, 143550, 17606, 116589, 315574, 274080, 18793, 293320, 6533, 118764, 372723,
    306033, 254146, 427817, 191871, 192112, 252093, 278428, 275900, 188901, 361524, 391846,
    225241, 428082, 379739, 369095, 23673, 215786, 430213, 260420, 333267, 417519, 297855, 385901,
    280644, 77847, 210496, 122230, 277206, 432359, 129119]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [93888, 48117, 34401, 195208, 260671, 78843, 161242, 93969, 61564, 235251, 37561, 69781, 94351,
    38845, 268, 44634, 103061, 26939, 109185, 42842, 39274, 27060, 100734, 49277, 48513, 303832,
    161322, 48478, 127347, 303752, 139964, 260271, 68525, 11662, 64155, 271366, 1283, 49636,
    158940, 11286, 255582, 94911, 266450, 34590, 233644, 320577, 54042, 290997, 64777, 70698,
    95106, 70541, 150817, 80234, 61730, 158287, 226557, 266530, 205578, 123543, 180472, 67093,
    54410, 2850, 261250, 50574, 308999, 97683, 159207, 102075, 62539, 228069, 12187, 260920, 1146,
    300570, 196130, 80371, 151011, 70980, 1465, 222006, 196429, 104769, 36102, 97429, 45313,
    197591, 346710, 200994, 95740, 293609, 248882, 82030, 169709, 2879, 71845, 35585, 81382,
    267023, 261225, 46393, 72234, 272900, 73193, 95602, 393644, 96742, 212269, 402660, 302173,
    179490, 98006, 130838, 206668, 108069, 132147, 143550, 164672, 266835, 17606, 116589, 136925,
    126405, 191095, 6533, 424318, 241552, 306033, 403262, 254146, 427817, 228647, 346967, 172682,
    124246, 188901, 361524, 225241, 215380, 174183, 215786, 360125, 430213, 379836, 260420,
    350628, 91507, 91778, 285223, 368083, 432359, 425607, 265760, 373338, 128446, 337100, 356683,
    129119, 100585]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [48101, 100653, 124417, 260689, 268024, 34420, 103061, 94215, 100677, 397, 147111, 284596,
    285629, 42541, 150257, 260681, 34992, 161322, 136265, 48478, 260271, 34590, 42674, 235467,
    11372, 27745, 79176, 11662, 157798, 109185, 39274, 64155, 139964, 157980, 303752, 48513,
    61605, 222004, 293987, 104499, 127347, 402481, 28048, 260920, 107124, 868, 209535, 68481,
    150786, 11059, 367117, 94010, 1262, 125703, 68525, 168474, 280396, 95520, 1752, 94911, 64729,
    220405, 130096, 371385, 161930, 268538, 129472, 187772, 151387, 181170, 94921, 293949, 64799,
    45233, 95501, 150745, 80371, 79627, 1833, 226557, 1782, 281645, 1467, 1800, 80983, 222036,
    178944, 277941, 261190, 176056, 96614, 65356, 95606, 236805, 190102, 137195, 127584, 402660,
    5440, 74535, 137357, 105619, 180992, 267886, 273474, 107523, 56428, 164672, 84110, 302673,
    17606, 302561, 63516, 350485, 293320, 118764, 372723, 430675, 420540, 394405, 238173, 340505,
    389679, 397164, 8970, 379739, 386921, 285210, 60645, 333267, 204363, 417519, 77547, 297855,
    401679, 385901, 280644, 77847, 292086, 168225, 428098, 68192]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [9971, 66879, 69618, 53383, 195208, 48117, 34383, 66776, 26689, 26654, 37539, 45717, 235251,
    27257, 205426, 43606, 239547, 64535, 27270, 104335, 10097, 308, 104179, 69367, 42541, 43595,
    293783, 79101, 147107, 38876, 78986, 106984, 10156, 49221, 44634, 10395, 43628, 27290, 298999,
    48513, 43715, 42569, 48239, 10419, 266450, 286008, 139305, 94921, 109255, 70184, 226477,
    189455, 293838, 235467, 11372, 247974, 160717, 34459, 221954, 115521, 123256, 80078, 39274,
    637, 312809, 157908, 94799, 376023, 42790, 945, 293987, 53809, 39193, 228019, 260920, 139954,
    53865, 27138, 161322, 640, 193399, 127386, 28310, 1299, 79951, 11042, 177301, 109464, 35438,
    68320, 128547, 158031, 199663, 52728, 303753, 123060, 248829, 94561, 54060, 35291, 95285,
    53520, 103221, 290997, 1283, 70800, 12334, 95631, 12003, 52895, 64884, 158415, 64949, 161421,
    1592, 125641, 70531, 158255, 1752, 196429, 299959, 205578, 40690, 367382, 27915, 147245,
    64754, 70698, 35861, 39125, 233644, 158082, 261048, 1146, 11059, 80234, 49928, 151011, 208198,
    95547, 39649, 1741, 104769, 36102, 64822, 112618, 303668, 151345, 284714, 241318, 164132,
    167324, 261250, 167352, 71472, 43220, 166365, 236278, 103290, 64777, 293949, 44593, 115778,
    1366, 95104, 80631, 142162, 34884, 95245, 28186, 80371, 193878, 2298, 70725, 70980, 11505,
    103389, 260894, 44118, 12608, 29346, 46151, 375263, 266895, 378819, 170664, 112633, 170692,
    272571, 36149, 229410, 354405, 43035, 179390, 254698, 197587, 223179, 189187, 44131, 220496,
    270905, 193607, 81362, 101820, 101835, 14128, 288275, 235728, 176056, 50574, 48366, 54938,
    95913, 209175, 181307, 130186, 316689, 243826, 302328, 140687, 36465, 31208, 16563, 223437,
    16736, 18002, 98006, 84768, 5440, 137382, 15363, 346772, 84861, 36591, 236910, 170976, 105702,
    140904, 151926, 132147, 56440, 161457, 266816, 262265, 367117, 315574, 158236, 140313, 95218,
    129992, 44074, 115768, 28126, 163889, 226557, 281645, 71010, 53902, 176009, 107306, 322471,
    177385, 13532, 81022, 96227, 2433, 12712, 38200, 42884, 12404, 36200, 372480, 123556, 45485,
    71285, 115970, 151283, 13836, 346720, 325035, 39981, 113062, 339645, 177406, 261225, 67019,
    35646, 82354, 129342, 96540, 236455, 317614, 208282, 73093, 96614, 72219, 272900, 29888,
    116467, 304709, 195840, 84501, 72316, 159207, 188457, 44707, 262340, 312970, 115064, 236811,
    83180, 104983, 212490, 190102, 162162, 137195, 143356, 139444, 44256, 311164, 4348, 16882,
    285749, 339711, 118089, 31381, 181681, 229559, 132060, 267067, 294839, 261683, 67546, 151896,
    17180, 312982, 218114, 152030, 4893, 164672, 273621, 84111, 47136, 109064, 84157, 252974,
    201462, 17709, 17714, 200721, 54743, 50377, 31941, 97204, 149506, 378885, 274068, 5908,
    244594, 240452, 274186, 392974, 428347, 389121, 400674, 378976, 86974, 357967, 331926, 6533,
    419946, 118764, 125445, 394315, 296072, 38623, 259585, 119062, 426737, 191595, 405879, 191604,
    381981, 424851, 400460, 114338, 67853, 245451, 7517, 422221, 338689, 251988, 416543, 360648,
    313818, 334783, 155160, 245768, 419516, 257284, 363269, 429629, 391846, 215380, 23140, 409138,
    264463, 412868, 189421, 422340, 379739, 59753, 369095, 23746, 91507, 204363, 417519, 45069,
    51910, 342588, 276963, 280644, 48780, 210496, 416170, 258081, 412459, 432359, 157188, 407423,
    234813, 424989, 408021, 25756, 100296, 53375, 141972, 141985, 353769]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [52530, 34361, 34401, 69710, 9990, 78782, 37586, 93957, 178919, 94062, 61564, 79176, 10091,
    38845, 45185, 34420, 217461, 63140, 94465, 79473, 177927, 199433, 94182, 45353, 396004,
    199486, 272391, 169230, 1782, 95520, 288020, 397, 157885, 42674, 310725, 12209, 220358,
    109446, 222588, 161400, 150817, 49613, 196130, 61730, 5304, 205855, 111865, 39419, 70405,
    61853, 67117, 244315, 12187, 12287, 128709, 95501, 124606, 35997, 300570, 28252, 208176,
    94897, 12381, 96315, 201623, 35585, 29787, 96518, 140348, 233899, 364428, 137240, 74518,
    159369, 144278, 220864, 206861, 269082, 176234, 74804, 20837, 420403, 252093, 41778, 326825,
    162709, 215786, 360125, 317293]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [52530, 34401, 78782, 37586, 94182, 115404, 93957, 27078, 48884, 45185, 61554, 10091, 79176,
    38845, 100677, 34420, 61579, 138, 34730, 108319, 217461, 199396, 147204, 361411, 288020,
    205379, 94465, 470, 1782, 48257, 78942, 94358, 43667, 281605, 272391, 266439, 12209, 1543,
    220358, 187496, 235142, 206553, 78892, 220100, 157885, 161400, 163352, 35852, 70503, 150817,
    169230, 266485, 385134, 199800, 61853, 67117, 35585, 130067, 162306, 143470, 147808, 206861,
    94010, 35022, 12287, 95501, 125696, 279585, 1134, 29273, 300570, 28252, 61730, 95405, 53757,
    95520, 111865, 70405, 94897, 218186, 116644, 116119, 140125, 321399, 82186, 175810, 83037,
    389022, 140348, 67449, 54959, 244315, 394222, 268662, 137240, 282697, 316714, 30091, 151771,
    159369, 271614, 267121, 143721, 417773, 171906, 352483, 219142, 154479, 420403, 221306,
    215786, 360125, 285223, 92084, 345891, 122978]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [93950, 34361, 34401, 37586, 78782, 61564, 157885, 49277, 48884, 38845, 220100, 79473, 108319,
    48257, 138, 308864, 147204, 61730, 100734, 45353, 199486, 124606, 115705, 70256, 94465,
    161400, 310731, 272285, 220358, 187496, 70405, 94897, 206553, 78892, 12209, 101557, 320577,
    150817, 158287, 5304, 95520, 266485, 39419, 199800, 83037, 235486, 389022, 96742, 244315, 219,
    79195, 39233, 260835, 35022, 12187, 35852, 101208, 125696, 49613, 300570, 95405, 101624,
    218186, 103551, 170141, 249513, 2600, 67117, 186679, 50069, 82186, 139040, 140348, 54557,
    54957, 84518, 153145, 233899, 130838, 55999, 127679, 152046, 117927, 143721, 206861, 417773,
    357945, 145433, 133873, 171906, 352483, 323330, 419739, 269082, 219142, 176234, 291755, 74804,
    352567, 428713, 164981, 409546, 326825, 339819, 269285, 215786, 360125, 285223, 92084, 420805,
    345891, 342937, 163017]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [48101, 69710, 37586, 26627, 9990, 78782, 115404, 27078, 48478, 45185, 69834, 79176, 61579,
    10091, 34420, 93957, 199433, 288020, 27745, 42674, 310725, 34730, 361411, 94182, 397, 396004,
    272391, 147206, 1782, 220358, 107124, 291477, 100677, 103488, 208176, 111865, 385134, 70405,
    199800, 61853, 341063, 72016, 130067, 206861, 220100, 94010, 148673, 12287, 35393, 95501,
    1134, 124606, 43749, 169230, 95520, 116119, 97376, 12381, 169249, 35585, 175810, 83037, 29787,
    140348, 67449, 299516, 97826, 65383, 137240, 282697, 170364, 74518, 316714, 30091, 151771,
    159369, 15439, 15538, 267121, 144278, 262249, 220864, 133328, 171906, 324161, 99320, 297113,
    162709, 417354, 259132, 156944, 240357, 317293]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33c0 : List Nat :=
  [195208, 48117, 53383, 34361, 66778, 34401, 37543, 26654, 108348, 94062, 178919, 235251, 205426,
    27257, 138, 219, 157790, 10097, 37586, 10128, 27270, 10156, 10091, 768, 42569, 43595, 49277,
    157885, 293783, 100740, 61564, 157860, 44634, 38845, 100734, 39274, 123060, 303753, 45353,
    38876, 42541, 161322, 199486, 49255, 10419, 70184, 286008, 266450, 79473, 10848, 70044,
    308864, 34459, 79195, 637, 222485, 346685, 272285, 123256, 11075, 303859, 222588, 27506,
    12003, 247974, 78892, 586, 94962, 1283, 43807, 369460, 160717, 107835, 147245, 158415, 112207,
    53809, 43709, 94561, 70541, 80234, 104213, 109446, 266530, 165970, 70256, 177927, 959, 49525,
    48257, 161400, 70146, 39233, 64754, 35861, 124606, 300570, 196130, 158287, 222006, 11286,
    177301, 39419, 94897, 290997, 54060, 115778, 12209, 28178, 79951, 61730, 151011, 39649, 54042,
    35291, 158031, 70394, 70405, 95293, 205582, 260835, 64777, 260920, 70698, 233644, 140313,
    320577, 260894, 196429, 255582, 123543, 200994, 13836, 54410, 235728, 103290, 12187, 35393,
    44593, 35827, 80631, 34884, 293030, 150817, 1146, 49613, 28252, 49928, 281645, 116058, 112633,
    12712, 303668, 229414, 250206, 372480, 43035, 38228, 71285, 71773, 372201, 288275, 404888,
    367382, 236278, 132147, 304361, 105821, 164799, 84157, 171126, 136925, 228069, 315574, 104745,
    12287, 95106, 70800, 95247, 80371, 79627, 115768, 70725, 226557, 70980, 103389, 49957, 176009,
    129918, 218186, 322471, 12608, 321275, 217755, 13532, 36102, 272571, 123556, 45313, 282730,
    179390, 197587, 330272, 189187, 67117, 321984, 151283, 357780, 82030, 270905, 268170, 2879,
    81362, 151349, 177406, 236590, 167324, 82354, 261250, 50574, 206538, 181307, 31024, 96614,
    143177, 308999, 243826, 159207, 96742, 273027, 116881, 105525, 110166, 74518, 222283, 4393,
    337872, 151713, 137380, 229559, 132050, 55876, 4692, 105702, 164326, 140904, 170505, 161457,
    108857, 261751, 38520, 17606, 116589, 14674, 14696, 206174, 153044, 54741, 35022, 71010, 5308,
    103551, 104769, 29346, 177385, 266895, 288084, 112618, 63733, 170141, 36137, 1953, 2600, 2619,
    50435, 13761, 169174, 177332, 13801, 95740, 187078, 343932, 39981, 261347, 95786, 221166,
    261225, 129342, 360292, 108947, 244216, 170731, 209175, 73093, 168565, 130582, 152225, 272900,
    317831, 236756, 143776, 168930, 176100, 153145, 137122, 83148, 83172, 190102, 137195, 16629,
    302173, 140746, 288197, 179490, 270181, 281036, 292948, 152483, 98006, 82662, 130838, 69244,
    139487, 15363, 190402, 288211, 105619, 267067, 244104, 206668, 98052, 229730, 55999, 344261,
    56440, 218114, 266830, 3515, 164672, 36701, 132708, 266835, 84111, 47136, 152046, 17714,
    287257, 126405, 241446, 138874, 31941, 223527, 149506, 86298, 244530, 274068, 244594, 431469,
    426768, 389121, 374701, 395725, 6209, 191095, 312334, 145595, 6533, 331963, 191288, 102515,
    354996, 241552, 369793, 259585, 87770, 306033, 214122, 98916, 269082, 51286, 176234, 291755,
    74804, 20837, 191604, 6963, 254146, 413978, 427817, 191796, 183032, 365363, 119305, 354055,
    176292, 75432, 313692, 400460, 67809, 275216, 321789, 251988, 362986, 192112, 252093, 41778,
    360648, 286353, 260142, 315396, 287340, 76060, 275900, 419516, 317380, 188901, 380732, 120453,
    306937, 398574, 365376, 90041, 215380, 47572, 371227, 109146, 409138, 184196, 412868, 326825,
    318551, 219459, 379739, 369095, 215786, 360125, 391939, 379836, 409210, 260420, 350628,
    232418, 423945, 24345, 91507, 370329, 417519, 366507, 91778, 278743]
private theorem eq33c0 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, -1, -3) (0, 1, 1)
  c33c0 = m33c0 := by decide +kernel
private noncomputable def c33c450 : List Nat :=
  [285223, 225764, 219683, 265237, 368083, 146373, 342588, 276963, 420805, 48780, 165615, 210496,
    122230, 45106, 400055, 42380, 403147, 432359, 290719, 425607, 106799, 138432, 25756, 100296,
    337100, 239429, 168305, 308787]
private theorem eq33c450 : m33c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, -1, -3) (0, 1,
  1) c33c450 = m33 := by decide +kernel
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, -1, -3) (0, 1, 1)
  (c33c0 ++ c33c450) = m33 := (fastChain eq33c0 eq33c450)
private noncomputable def c34 : List Nat :=
  [93888, 45157, 69637, 26689, 157817, 440, 37561, 42842, 142077, 123099, 109185, 69367, 127347,
    27060, 78843, 287355, 293838, 208152, 470, 39193, 248600, 94016, 27138, 27915, 64884, 70562,
    2298, 68525, 39318, 48478, 300210, 10756, 310731, 368545, 1909, 228019, 128709, 193878,
    205855, 346710, 54557, 206553, 96947, 94351, 402481, 271366, 267649, 35199, 70915, 161421,
    101208, 158268, 196473, 378818, 61866, 272727, 253630, 293609, 2264, 267023, 149000, 130481,
    130206, 244233, 143797, 84519, 17866, 113167, 406968, 282669, 131908, 151896, 250535, 403202,
    294991, 30483, 147882, 131481, 383034, 244551, 182297, 383670, 332268, 403262, 429101, 245251,
    172682, 120099, 89426, 303088, 283855, 429629, 225241, 184067, 245894, 264463, 99731, 165942,
    383461, 410879, 289811, 163017, 399579, 160617, 356683, 26358, 78634]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [69618, 93950, 66879, 34383, 45157, 9971, 78782, 43606, 48884, 220100, 26689, 208152, 43715,
    42943, 78986, 79101, 298999, 94465, 48239, 293838, 123099, 94799, 235467, 79267, 640, 376023,
    108319, 226479, 27138, 139305, 94921, 189455, 127386, 64884, 220358, 139954, 42790, 40690,
    308, 79163, 107171, 310731, 1752, 228019, 312809, 39391, 199232, 142162, 101557, 266485,
    35438, 293987, 53865, 299959, 83037, 54938, 206553, 103744, 223437, 166355, 294370, 27915,
    35852, 161421, 101208, 52895, 44074, 193878, 2298, 28126, 163889, 28278, 80078, 44118, 375263,
    378819, 249513, 354405, 223179, 2264, 284714, 272842, 54557, 278048, 116467, 188457, 84518,
    44707, 312970, 113167, 131908, 365422, 73800, 255830, 162321, 152002, 299306, 262265, 5908,
    417773, 6113, 194569, 118764, 182637, 419739, 219142, 119062, 424851, 283855, 429629, 189421,
    59753, 356337, 162709, 301176, 99731, 9735, 373259, 169339, 345891, 157188, 163017]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [93888, 45157, 78782, 69637, 34444, 34638, 129149, 37561, 42943, 142077, 157817, 42842, 27236,
    123099, 298999, 127347, 78843, 27060, 45181, 376023, 208152, 39193, 45836, 235467, 199396,
    49509, 300210, 470, 553, 248600, 12236, 64884, 2298, 95405, 94016, 79163, 27915, 35438, 39318,
    42814, 81180, 40690, 301793, 109269, 128709, 48903, 53725, 40560, 303923, 71252, 83037,
    272842, 143188, 299306, 94351, 267649, 35199, 70919, 35951, 39391, 101208, 52895, 1639, 70562,
    158268, 266485, 293987, 222036, 211585, 196473, 378818, 169831, 206267, 249513, 61866, 211801,
    284714, 267023, 169741, 158577, 54557, 206557, 74362, 143797, 188457, 17866, 394223, 406968,
    282669, 131908, 337605, 96947, 403202, 152002, 113507, 147882, 137674, 182297, 383670, 194569,
    354446, 332268, 6932, 245251, 394650, 88816, 313818, 89426, 283855, 416612, 433766, 99731,
    165942, 373259, 383461, 406295, 410879, 289811, 163017, 160617, 226412, 419302]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [69618, 66879, 52530, 93957, 69637, 9971, 78782, 26689, 157817, 94182, 147107, 298999, 94016,
    79101, 48513, 235467, 104335, 189455, 293838, 94799, 157798, 376023, 69367, 45185, 63140,
    139305, 226479, 68320, 217461, 308, 27138, 10395, 396004, 221954, 39193, 64884, 288020, 52728,
    40690, 38910, 94921, 310731, 127386, 28310, 139954, 42790, 293987, 2413, 228019, 27915,
    158268, 104227, 80078, 188269, 196473, 200829, 354405, 2264, 54938, 367117, 368553, 101208,
    12334, 44074, 193878, 2298, 169230, 208198, 205855, 28278, 111857, 127502, 170664, 96315,
    223179, 44131, 284714, 241318, 116467, 188457, 84519, 44707, 233899, 312970, 83493, 159369,
    244338, 255830, 151896, 403202, 273621, 220864, 16314, 5908, 427354, 247876, 118764, 189403,
    119062, 191595, 313818, 257284, 429629, 184067, 264463, 59753, 162709, 301176, 297855, 280644,
    345891, 410879, 157188, 260056, 163017, 129119]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [48101, 195208, 66778, 26689, 26627, 93957, 103009, 69710, 26654, 27078, 9990, 150257, 10097,
    27257, 308, 10091, 199433, 45185, 10395, 79176, 42541, 34420, 178917, 43595, 157798, 397,
    42674, 48513, 78986, 104335, 139305, 63140, 147111, 115404, 48478, 100677, 123062, 61605,
    260689, 94182, 43628, 104069, 94010, 189455, 293838, 1058, 94763, 64491, 39274, 400348,
    288020, 235467, 100740, 396004, 136265, 221964, 408046, 222004, 139964, 369460, 11372, 268024,
    94921, 228019, 293987, 27745, 80078, 27138, 107105, 103290, 52728, 94458, 148673, 107804,
    272391, 27915, 310725, 293949, 260920, 177301, 64754, 140054, 107124, 280966, 1833, 42741,
    209535, 248829, 39125, 161421, 125641, 261048, 12334, 169230, 208176, 64662, 115778, 368553,
    35861, 124606, 63683, 1782, 111865, 1741, 220405, 36102, 266895, 12712, 222717, 341063,
    400381, 164132, 30980, 167352, 236638, 140451, 220864, 95501, 80585, 80631, 1299, 158082,
    95247, 35997, 12003, 11059, 107982, 70725, 226557, 70980, 205855, 1752, 188269, 222036,
    112618, 12680, 112633, 269991, 272571, 38200, 97557, 201100, 48345, 36315, 241318, 161930,
    268538, 160913, 82354, 235728, 176056, 187772, 400907, 73057, 242937, 209175, 381194, 67449,
    65356, 302332, 140687, 364428, 125868, 143356, 282697, 170364, 16882, 166365, 140845, 62312,
    346772, 126259, 105619, 168624, 284889, 17208, 267121, 56424, 56440, 104725, 14682, 262265,
    223062, 367117, 12287, 70698, 268236, 150728, 45233, 128709, 1283, 142162, 95218, 52895,
    80234, 11042, 79627, 101014, 2298, 281645, 208198, 95520, 1800, 322471, 80983, 260216, 46151,
    116644, 378819, 292457, 375295, 2433, 12404, 71807, 371385, 372201, 247167, 277941, 67019,
    208282, 130186, 96614, 14317, 244233, 304709, 357155, 273019, 44707, 233899, 115064, 212490,
    244315, 190102, 217865, 162162, 137195, 402660, 280134, 223415, 212009, 198707, 4254, 74518,
    29991, 5440, 53110, 74535, 153281, 105032, 340093, 43220, 159369, 267886, 322018, 267067,
    36591, 113379, 244338, 170976, 272945, 288357, 107523, 105130, 17180, 3472, 161457, 266816,
    320114, 144278, 36823, 47136, 74015, 51193, 252974, 84168, 302561, 294413, 17699, 200721,
    241439, 74092, 241446, 50377, 63516, 97204, 190934, 343763, 243214, 118523, 293320, 5908,
    365613, 425107, 221637, 274186, 392974, 322993, 115193, 428347, 400684, 309433, 86821, 378976,
    258617, 376282, 395085, 288682, 331926, 118764, 271074, 194593, 372723, 263391, 41569, 38623,
    420540, 249915, 424387, 22797, 225210, 394413, 184071, 428082, 297113, 372435, 238173, 394840,
    120763, 238216, 59594, 90572, 318551, 375544, 48382, 348547, 269249, 162709, 333048, 420582,
    339487, 333267, 204363, 417519, 134133, 366501, 356484, 285236, 104011, 121911, 265222,
    146373, 342588, 276963, 280644, 77847, 216644, 134741, 252339, 371797, 156944, 210496, 185237,
    277206, 375639, 265660, 33921, 291308, 410645, 407967, 421234, 329319, 135426, 317293]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [53383, 69637, 100653, 27270, 260681, 124417, 45353, 112127, 94016, 10198, 768, 79836, 11541,
    78892, 10419, 115521, 161274, 34459, 94062, 199486, 12065, 109446, 285629, 127347, 125779,
    45940, 95293, 130096, 37543, 220091, 285994, 101588, 123256, 11075, 280362, 151345, 181307,
    85835, 35022, 28048, 12112, 44593, 150786, 35882, 1262, 150745, 34849, 195350, 5304, 260894,
    2322, 80965, 2794, 178944, 211724, 170731, 73093, 316689, 72219, 152225, 164492, 72316,
    102031, 282669, 241349, 65183, 200400, 273113, 137357, 151747, 16912, 105604, 4773, 273474,
    51049, 236278, 159533, 84110, 270851, 153044, 211200, 376194, 395709, 312341, 392896, 419516,
    231904, 311381, 106554, 220985, 90850, 410451, 210476, 385343, 25756]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [48117, 69637, 69618, 104179, 260681, 161322, 239547, 112127, 226477, 205426, 61579, 10419,
    109255, 111329, 34459, 285994, 103221, 34730, 195350, 28126, 220358, 945, 385134, 43709,
    125779, 291477, 187740, 255580, 299958, 205578, 104769, 167324, 37539, 233644, 64884, 64822,
    180533, 101271, 35646, 72016, 40690, 181307, 65183, 367382, 190239, 315574, 79101, 35393,
    44593, 95104, 1592, 158255, 48908, 44074, 49928, 11505, 54042, 260894, 114864, 180303, 44118,
    116119, 97376, 54196, 63371, 284714, 101820, 177406, 261225, 315008, 54959, 316689, 71472,
    72219, 152225, 243826, 195840, 72316, 97826, 65383, 137240, 139444, 73469, 97940, 16736,
    18002, 137357, 16912, 105604, 31381, 15538, 98052, 236278, 312982, 228429, 109064, 17729,
    31941, 18793, 171906, 155160, 419516, 231908, 324161, 8571, 347528, 314368, 45069, 259132,
    298065, 416170, 412459, 385343, 25756, 100296]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [48117, 53383, 69637, 69618, 235251, 27270, 104179, 205426, 94016, 45353, 293783, 768, 78892,
    10419, 109255, 38876, 199486, 115521, 222588, 53809, 34459, 94062, 161322, 64949, 945, 70405,
    103221, 70800, 28126, 12065, 109446, 255580, 12112, 233644, 196130, 64884, 49928, 123256,
    95293, 205578, 94897, 180533, 101820, 40690, 181307, 236278, 315574, 79101, 35393, 44593,
    95106, 1592, 101588, 70531, 79951, 151011, 5304, 54042, 11075, 260894, 36077, 104769, 116119,
    170692, 42884, 12381, 151349, 177406, 261225, 35646, 164169, 167324, 170731, 73093, 316689,
    152225, 195840, 84500, 72316, 236811, 137240, 139444, 83493, 367382, 312982, 159533, 84111,
    109064, 17714, 322829, 18793, 395709, 6533, 312341, 191280, 392896, 231872, 155160, 419516,
    106554, 326825, 203509, 265040, 314368, 416170, 146607, 412459, 25756, 100296]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [69637, 100653, 69618, 157742, 48813, 52581, 269869, 260681, 10053, 94016, 112127, 205426,
    127347, 11541, 34730, 161274, 111329, 70288, 220091, 125779, 109446, 945, 43709, 138733,
    52809, 195350, 45940, 385134, 37543, 285629, 285994, 28048, 35882, 35062, 49892, 101588,
    12035, 280362, 291477, 205578, 101271, 42884, 35646, 270851, 35022, 150786, 71518, 34849,
    35078, 63277, 70531, 48908, 114864, 302306, 180533, 112959, 2794, 261225, 124973, 73093,
    316689, 80891, 72219, 222204, 164492, 195840, 102031, 319381, 273113, 137357, 16912, 105604,
    139488, 83672, 51049, 144211, 159533, 17729, 191052, 383625, 310952, 376194, 19512, 214019,
    220688, 106554, 156879, 406939, 227606, 317442, 100296, 384811, 412482]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [34361, 160677, 26601, 26654, 34511, 78843, 48478, 78866, 124440, 10097, 37561, 68219, 61564,
    10156, 27257, 78906, 293762, 157790, 78892, 303686, 27097, 219, 178919, 268, 100734, 104179,
    199448, 129689, 38910, 768, 142077, 42842, 127347, 303752, 94351, 49314, 38887, 300210, 38951,
    49255, 377, 64633, 199486, 79473, 10848, 136307, 107247, 161473, 10807, 236377, 109307, 27489,
    79357, 627, 180209, 11229, 10521, 157908, 101528, 94512, 70044, 222487, 303824, 70107, 186577,
    586, 268251, 158394, 129918, 11075, 179221, 271366, 272305, 107107, 95106, 70562, 123256,
    115651, 49472, 163712, 360399, 79685, 136331, 35053, 94747, 53681, 150589, 64777, 222588,
    180263, 39318, 128709, 49650, 64114, 112019, 259580, 79736, 45940, 95466, 12187, 97335, 68525,
    268474, 151011, 123231, 46001, 188238, 142088, 267651, 28372, 124934, 211526, 198324, 53730,
    150503, 827, 70254, 236361, 68477, 12287, 71518, 254492, 79951, 129903, 221081, 114902,
    104227, 70405, 125181, 53809, 1573, 150817, 80234, 48903, 158268, 280388, 269907, 12065,
    177301, 287448, 49525, 28201, 49870, 3705, 196130, 158415, 5308, 49613, 11260, 266641, 12053,
    1804, 42814, 272162, 44593, 150728, 35199, 1146, 1346, 35393, 12194, 293030, 64945, 151244,
    243983, 104841, 2002, 123613, 54139, 311540, 187427, 186927, 13097, 228182, 293258, 30928,
    4096, 201213, 96518, 360292, 108947, 181307, 97663, 35827, 267841, 378818, 200059, 64128,
    189674, 170692, 189692, 1909, 197579, 285494, 38200, 138777, 211641, 229414, 372480, 176859,
    127513, 310868, 364368, 299352, 330276, 189138, 2651, 321984, 261549, 200994, 321355, 193683,
    400874, 71773, 293609, 211682, 3996, 29695, 95786, 71845, 267023, 253971, 123334, 327300,
    149000, 140155, 170731, 261112, 54957, 101890, 229503, 303967, 321275, 104769, 116045, 116058,
    38151, 288084, 130132, 304187, 61866, 38014, 286934, 140229, 250206, 261144, 300371, 197591,
    2619, 13761, 67117, 95732, 343932, 82030, 321153, 371385, 272464, 211842, 29665, 270905,
    266997, 261190, 300418, 169741, 109543, 14128, 243787, 129328, 272671, 229351, 29819, 248929,
    17821, 181290, 130232, 95584, 308999, 143188, 73282, 143797, 304411, 110122, 72388, 170000,
    138795, 83312, 407621, 170833, 74471, 281036, 193754, 40281, 55085, 110220, 30145, 385085,
    144125, 250535, 143550, 132305, 229835, 222673, 36756, 267153, 84157, 212131, 327080, 266895,
    375434, 247867, 116677, 268126, 205713, 242011, 97429, 221133, 116239, 209138, 243753, 292437,
    130481, 164177, 14249, 242937, 35672, 130582, 143160, 131604, 29908, 236756, 15033, 261910,
    176100, 96742, 327370, 101981, 83109, 268630, 137122, 17866, 83148, 212269, 102075, 198605,
    97940, 82625, 4298, 127660, 259274, 44313, 36493, 317802, 273446, 337872, 137339, 72535,
    338268, 130983, 288328, 108051, 137432, 372523, 118113, 36596, 206668, 144092, 262131, 272947,
    346552, 369581, 229730, 4793, 236278, 36610, 170505, 337418, 403202, 56440, 101472, 209677,
    348697, 259082, 309231, 179400, 18089, 190264, 56114, 171221, 344176, 15890, 98246, 206079,
    369270, 190538, 227834, 196660, 392921, 30389, 140537, 201409, 16077, 148717, 132698, 270826,
    266835, 143650, 229093, 62539, 170580, 30586, 51253, 159598, 5284, 84308, 2879, 236590,
    159156, 268185, 258505, 109003, 73193, 217843, 243826, 282518, 151626, 95602, 273027, 29959,
    262340, 166834, 290069, 190092, 362126, 170793, 386707, 83350, 153216, 262044, 125885, 96882,
    248230, 229076, 362150, 98020, 110166, 259394, 194198, 313087, 4393, 15356]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [105610, 72544, 31359, 150107, 200437, 73839, 84861, 212746, 14520, 244104, 344133, 108069,
    194282, 209660, 300544, 98171, 108857, 53171, 113439, 85120, 178171, 181144, 105155, 105788,
    175985, 346301, 153501, 132554, 110326, 244137, 199951, 102309, 103815, 299589, 206126,
    139166, 72662, 147563, 3562, 132708, 41294, 228311, 51195, 152046, 136925, 305014, 228071,
    315574, 273638, 51241, 228122, 178419, 84332, 101910, 226596, 95942, 272900, 273390, 105408,
    85653, 104982, 72405, 4284, 152483, 170364, 241349, 98038, 351947, 15363, 73800, 15446, 3241,
    31488, 17035, 181093, 83717, 166418, 282604, 110344, 141042, 149407, 290286, 327382, 218533,
    273820, 262494, 380315, 420623, 418676, 262543, 329680, 86069, 86118, 190782, 113696, 198390,
    190817, 139584, 86210, 149506, 419865, 310340, 337992, 285551, 385366, 133174, 18645, 262689,
    258567, 251030, 400977, 373945, 404138, 369666, 182297, 415985, 171773, 424260, 244844, 65880,
    397819, 423152, 237658, 6483, 391672, 334676, 274423, 241505, 389829, 32248, 428148, 191288,
    267369, 315311, 19713, 331999, 57285, 256464, 394367, 303357, 145866, 305684, 145995, 202360,
    263234, 202468, 274611, 323228, 323233, 381871, 428183, 350525, 210015, 195919, 313463, 20382,
    305944, 87624, 20405, 57777, 98888, 134043, 87723, 51265, 188113, 87770, 227160, 74685,
    167681, 274829, 250074, 306033, 362761, 370809, 287083, 179976, 269082, 423230, 153741,
    263593, 98935, 274881, 380458, 245183, 403262, 291755, 355828, 341655, 343311, 214310, 420675,
    256655, 432283, 358229, 388456, 413978, 191694, 253169, 75099, 288948, 102610, 362883, 423872,
    420040, 167805, 166871, 323691, 214457, 289047, 289068, 404369, 385103, 20962, 376521, 38653,
    420703, 432208, 410163, 427270, 21164, 278378, 7483, 401314, 371192, 283409, 88514, 400717,
    253328, 424868, 365938, 251901, 380576, 256887, 88707, 172682, 251982, 269211, 347011, 253664,
    108622, 88816, 192112, 414801, 252093, 360648, 363060, 58681, 245578, 385629, 359429, 366017,
    256978, 388218, 331025, 411426, 88989, 260246, 332704, 347101, 178873, 178997, 296695, 47526,
    359812, 22068, 58786, 119822, 400488, 345319, 386439, 382102, 22158, 340837, 281763, 126724,
    22214, 406761, 380718, 326093, 369888, 367009, 260142, 352893, 360750, 75771, 124246, 299678,
    183792, 324031, 173236, 415855, 89426, 161674, 155032, 340204, 33357, 99265, 372474, 59224,
    22424, 377678, 89553, 203361, 8156, 338992, 173280, 76060, 22548, 22583, 120300, 235603,
    426848, 422311, 228711, 378180, 120384, 22735, 313996, 380732, 376725, 361524, 76202, 363269,
    155297, 311381, 406771, 414342, 414375, 99438, 394963, 179020, 373021, 225298, 90153, 411536,
    297115, 8512, 309982, 336398, 315915, 280924, 59443, 411554, 287584, 364854, 429757, 173811,
    76622, 176483, 405118, 389678, 292735, 336432, 8665, 8712, 173931, 343720, 353137, 8854,
    59705, 240886, 359843, 173965, 384020, 280616, 360923, 318551, 422340, 307138, 197128, 289452,
    59753, 286452, 307189, 347543, 162711, 417007, 433544, 257429, 62692, 336591, 155960, 232075,
    365010, 370148, 9065, 314231, 370984, 276352, 90781, 380896, 215786, 369244, 360125, 311923,
    9335, 234495, 393530, 348566, 23840, 339357, 393974, 328918, 215949, 364913, 345572, 328972,
    318743, 414536, 177229, 184687, 246307, 216003, 165417, 364940, 409262, 307521, 24080, 321576,
    156420, 324471, 387494, 396525, 372380, 257648, 197454, 257701, 60632, 68129, 395467, 77365,
    386247, 184963, 91675, 400819, 228807, 100077, 396273, 391978, 246520, 139721, 318901, 286573,
    121894, 160183, 392118, 368083, 24893, 420805, 387943]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1,
  1) c43c450 = m43c450 := by decide +kernel
private noncomputable def c43c900 : List Nat :=
  [302257, 42254, 78026, 129311, 78063, 221885, 134646, 321905, 317220, 269409, 142562, 351423,
    259020, 265504, 226049, 260531, 165615, 430654, 265567, 431420, 148477, 375177, 400055,
    409385, 326294, 370422, 134906, 168229, 252474, 204558, 204561, 284407, 392550, 61058, 383383,
    66174, 258149, 363610, 234797, 185397, 107730, 277381, 157177, 25694, 410879, 289811, 265760,
    428676, 392015, 366836, 233129, 135376, 359200, 100296, 394126, 351453, 34084, 157390, 359235,
    217125, 239223, 303546, 409780, 233239, 334868, 149826, 141800, 138587, 382589, 246921,
    266027, 122644, 204870, 370634, 343065, 242087, 377221, 205034, 126904, 210611, 298635,
    373427, 61340, 298717, 135972, 128446, 277682, 281366, 247028, 93704, 333652, 356683, 411810,
    106897, 277754, 239429, 254638, 284513, 26449, 106940, 308787, 373483, 357433, 329609]
private theorem eq43c900 : m43c450 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1,
  1) c43c900 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1)
  ((c43c0 ++ c43c450) ++ c43c900) = m43 := (fastChain (fastChain eq43c0 eq43c450) eq43c900)
private noncomputable def c44 : List Nat :=
  [93888, 69637, 53383, 34316, 63085, 34395, 100632, 34351, 69659, 78784, 26689, 34401, 34463,
    107780, 26939, 103014, 94318, 27052, 27060, 198422, 112091, 10036, 138, 93969, 208122, 129149,
    280292, 123099, 157793, 64528, 440, 94228, 123082, 26868, 34949, 10234, 260681, 100760, 10419,
    248201, 94016, 49240, 10331, 260271, 123062, 260749, 34612, 100741, 139845, 103152, 314902,
    68244, 148673, 125550, 287210, 94570, 129464, 44634, 42771, 402481, 95452, 109318, 279254,
    185745, 291323, 27266, 142056, 114849, 103268, 189461, 53978, 39134, 299040, 266620, 42658,
    66364, 68351, 269881, 285672, 287359, 125139, 109361, 66957, 10756, 70323, 210921, 94897,
    142100, 104261, 27626, 44662, 103518, 80044, 361395, 303859, 39059, 70026, 248572, 35873,
    70915, 1361, 39151, 37889, 45275, 27597, 103338, 79378, 12301, 43685, 61740, 28273, 11286,
    45263, 335473, 104534, 112280, 12334, 45380, 193878, 163773, 236312, 229036, 150697, 94686,
    210730, 66478, 260835, 189306, 80609, 42645, 95247, 11697, 2298, 112315, 79653, 28446, 369109,
    412986, 101034, 161421, 2278, 287236, 70521, 115766, 103318, 129880, 180315, 39480, 200024,
    50329, 17620, 94997, 54060, 294002, 123186, 49636, 95150, 198150, 1821, 272426, 44755, 63201,
    1852, 260211, 97366, 169851, 205730, 259704, 266951, 1978, 13927, 54408, 292372, 54168,
    315003, 211724, 209528, 82338, 250156, 43086, 163559, 291588, 405707, 223053, 295051, 3328,
    105130, 55958, 259721, 241076, 141021, 70589, 28064, 269629, 61781, 210952, 124917, 11828,
    80389, 170651, 123543, 96183, 62125, 123295, 3885, 178250, 243706, 286202, 310213, 39705,
    81194, 405395, 29577, 163909, 35529, 151083, 208895, 112436, 30891, 13944, 209117, 186672,
    46832, 116307, 193603, 71908, 272635, 164169, 40747, 49807, 320040, 142261, 169950, 209175,
    40152, 268601, 127828, 176087, 110101, 14424, 327209, 394223, 302172, 65165, 66573, 46499,
    351649, 201356, 109872, 273201, 105756, 69061, 138824, 36701, 36732, 319518, 143586, 244124,
    331421, 132641, 294983, 109065, 249748, 116589, 147882, 383034, 287002, 153079, 12209, 11495,
    169234, 105313, 36083, 80988, 302511, 103559, 112936, 2523, 170716, 81795, 379415, 312948,
    81180, 12804, 49165, 293655, 250230, 37945, 223562, 344106, 261162, 38243, 243986, 247986,
    240964, 46373, 206527, 40673, 312850, 139040, 169774, 400634, 142247, 109751, 304691, 397521,
    97683, 137064, 74362, 402372, 36461, 15058, 142343, 131776, 95993, 169994, 300124, 180958,
    164565, 280134, 140408, 300132, 123763, 343417, 55063, 268432, 304860, 29041, 38421, 261684,
    83704, 139135, 309208, 131189, 178360, 360541, 299577, 31652, 40400, 177448, 164746, 65271,
    309233, 97047, 334367, 38508, 16147, 18125, 29204, 194324, 132729, 131453, 124789, 170623,
    138886, 208988, 396485, 305115, 313212, 295278, 390751, 372269, 237236, 325831, 145017,
    405817, 148146, 114102, 295867, 137984, 20227, 374301, 410142, 6672, 87530, 256582, 355218,
    313505, 394627, 429258, 194737, 420016, 74767, 318121, 332336, 419429, 87993, 231125, 202767,
    202768, 67904, 345193, 336196, 313807, 306497, 177149, 126667, 356085, 419494, 369882, 183672,
    89270, 306681, 89318, 220274, 407248, 328257, 347954, 338987, 231807, 59315, 8299, 285835,
    371445, 402888, 66699, 90405, 219499, 375559, 9121, 99703, 412818, 418268, 90850, 414974,
    382388, 114683, 115349, 356420, 103973, 225667, 279489, 24732, 232685, 420982, 141727, 384388,
    217029, 386414, 52447, 234901, 379406, 136037, 419302]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [69615, 49204, 100653, 108714, 69619, 9990, 78782, 34382, 128464, 43595, 161797, 34421, 157769,
    193317, 139328, 81, 44579, 139304, 150380, 100812, 161316, 70001, 175785, 66927, 27123, 94327,
    248858, 163067, 103111, 272299, 243125, 147242, 289940, 248812, 29522, 82998, 155, 233547,
    150256, 26925, 70886, 28050, 158138, 28699, 187052, 128578, 96284, 389756, 131640, 28489,
    299062, 28091, 125703, 288037, 28178, 112369, 123151, 250051, 327253, 198200, 61872, 73040,
    123688, 195694, 217983, 286969, 365498, 124697, 14444, 153173, 117607, 304746, 341126, 73544,
    212542, 85198, 273536, 85299, 164763, 144452, 316191, 287262, 364554, 187442, 318427, 231684,
    183811, 398984, 225089, 225239, 174406, 431107, 100372, 138666]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [41, 48128, 37543, 45157, 42943, 199396, 78782, 128464, 161242, 310127, 10414, 155, 199190,
    94327, 38845, 45353, 53837, 150380, 44579, 161316, 168390, 27474, 69762, 286008, 26732,
    142818, 35291, 271406, 150256, 26768, 43709, 94261, 248858, 222006, 112207, 104405, 64734,
    94062, 103489, 127423, 187042, 128546, 70886, 108367, 39506, 11999, 28186, 49997, 260897,
    364363, 292425, 271494, 200943, 189742, 14034, 54557, 195694, 131640, 250581, 212706, 94978,
    12112, 35416, 368545, 101208, 125703, 49928, 28130, 95438, 94629, 233598, 35461, 103551,
    63643, 12768, 300412, 402526, 221166, 266977, 2850, 29854, 36334, 124697, 116906, 326645,
    73677, 130838, 144096, 67518, 164321, 200555, 144183, 331713, 113507, 316191, 30483, 284927,
    367110, 294740, 72744, 124808, 387572, 126467, 282793, 352115, 283142, 219029, 399728, 362782,
    228621, 231058, 364554, 58083, 395977, 351245, 106413, 416576, 328396, 225239, 22897, 342074,
    403613, 48084, 53361]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [69615, 49204, 108714, 45157, 78782, 37543, 34382, 63955, 128464, 161242, 195238, 161797,
    193317, 139304, 69710, 26884, 34421, 44579, 66927, 10414, 286008, 45353, 161316, 139328,
    150380, 112207, 79144, 175785, 150256, 248858, 94850, 163067, 303041, 147242, 142818, 70483,
    29522, 279242, 69762, 282176, 125634, 11899, 178074, 96284, 389756, 147616, 131640, 233547,
    103111, 94146, 103489, 28489, 35416, 377863, 53837, 53844, 97326, 28186, 79641, 49997, 112369,
    187052, 280884, 250051, 300412, 279342, 285505, 14034, 195694, 286969, 365498, 153173, 117607,
    116906, 15852, 85198, 85299, 316191, 17678, 212706, 248340, 362782, 364554, 58083, 428221,
    183596, 183811, 398988, 225089, 225239, 318809, 403613, 165942, 100372, 138666]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [69615, 49204, 41, 9990, 100653, 45157, 34629, 34382, 37543, 94081, 208153, 34421, 161797,
    157769, 161381, 44579, 81, 94062, 286008, 70001, 168392, 175785, 94327, 45353, 155, 233547,
    222498, 289940, 94261, 142818, 70886, 11723, 177927, 304275, 195694, 217983, 279242, 147242,
    28050, 294020, 282178, 125703, 39419, 220753, 188166, 300412, 123688, 124697, 117607, 139469,
    62502, 316191, 313042, 287262, 364554, 349318, 259642, 225239, 367864, 431107, 102904, 34229,
    138666]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [41, 93888, 45157, 53383, 69637, 63085, 48119, 43562, 34351, 37543, 34401, 42943, 199396, 94135,
    138, 49509, 208152, 69762, 27060, 199190, 69667, 235251, 49277, 440, 34612, 161242, 123099,
    27270, 10414, 27052, 38845, 161322, 129149, 286008, 10419, 94261, 39362, 150380, 26768, 10232,
    10661, 94062, 123060, 68244, 287355, 279859, 114863, 27474, 45353, 38876, 199226, 27915,
    45836, 10280, 142100, 27506, 94537, 125476, 79163, 107835, 43709, 66957, 44634, 211460,
    115768, 268096, 35291, 335144, 303859, 39067, 10756, 34884, 187042, 165970, 42658, 94897,
    108367, 158952, 28489, 320577, 2298, 61730, 68535, 39649, 195263, 412986, 222006, 355278,
    112207, 27669, 107075, 205582, 300189, 233644, 158287, 1465, 49957, 127423, 11286, 142828,
    217729, 115778, 70919, 79627, 124917, 49928, 63709, 49997, 364363, 233598, 95293, 48257,
    130410, 261684, 284927, 277848, 272089, 70676, 101208, 43685, 300570, 196429, 290002, 35461,
    243706, 45313, 107327, 294442, 177406, 218338, 30198, 3328, 153387, 281060, 109064, 74022,
    147882, 287002, 190567, 282711, 248255, 139025, 70589, 260835, 53976, 35022, 54060, 1181,
    125765, 208823, 12083, 48493, 13432, 103551, 268487, 123543, 292425, 36137, 220475, 248905,
    139382, 212145, 266917, 43035, 200943, 340632, 71252, 151083, 300412, 208891, 116300, 281490,
    62245, 82165, 270754, 288275, 101862, 116005, 54557, 130206, 73093, 152225, 317831, 74362,
    15058, 196594, 116881, 16542, 163185, 244037, 394223, 170816, 149196, 406968, 300132, 181415,
    50875, 337605, 66573, 144096, 96947, 304569, 30254, 304906, 338273, 273524, 3515, 270608,
    113507, 40480, 30483, 116589, 84201, 153044, 212706, 100978, 104745, 35416, 35036, 61781,
    243334, 369135, 239613, 2523, 211060, 270067, 101714, 29502, 196052, 81194, 314983, 38228,
    272744, 82871, 261162, 159029, 243646, 243731, 317638, 39981, 2113, 221166, 288177, 71924,
    71446, 261250, 209175, 404888, 130596, 159169, 16471, 36443, 16559, 190102, 226903, 284853,
    107466, 362051, 270181, 279662, 163215, 294599, 98006, 326645, 55042, 220832, 344261, 331713,
    212618, 218114, 179586, 36686, 36701, 149299, 97133, 294991, 40457, 162372, 250581, 206174,
    178409, 5652, 124808, 18402, 426589, 137839, 352115, 190883, 118325, 86298, 419625, 191095,
    268970, 19611, 371142, 333800, 312341, 221730, 296019, 365815, 6672, 230783, 256582, 399728,
    354996, 299634, 241552, 242571, 274792, 259585, 47361, 377844, 214122, 98916, 270279, 362782,
    51286, 321192, 411850, 433786, 254146, 57890, 245251, 228621, 354055, 58083, 259451, 21496,
    58395, 21521, 398001, 374914, 41778, 313818, 364694, 428001, 202914, 172873, 33258, 106413,
    192390, 264293, 387181, 431077, 339025, 275900, 419516, 188901, 301103, 283855, 225239,
    283929, 371227, 292719, 186276, 412818, 356420, 367043, 165942, 339627, 389315, 258938,
    285223, 219683, 233026, 425607, 138432, 25756, 226358, 160617, 419302]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [63066, 100632, 26689, 10053, 310127, 94318, 64505, 26939, 260271, 48232, 100760, 103152, 63605,
    53837, 280292, 109185, 285672, 402481, 39391, 287236, 248201, 168392, 94978, 189461, 160785,
    12236, 150663, 26925, 64528, 37850, 45380, 299040, 104405, 93969, 94016, 68351, 103268, 94997,
    12112, 12301, 44662, 11828, 39151, 235127, 258409, 27597, 111353, 1978, 147245, 11999, 96128,
    28273, 163773, 260897, 11559, 150697, 39419, 97366, 12804, 268289, 14034, 115994, 272635,
    40690, 29854, 55700, 40152, 249748, 72744, 269629, 28186, 70541, 11493, 1821, 28130, 169234,
    271406, 266620, 361395, 259167, 177927, 29404, 302511, 170716, 379415, 37945, 402526, 48350,
    65308, 147387, 147616, 304691, 397521, 268601, 97683, 170768, 294766, 110101, 327209, 140408,
    341020, 55063, 65165, 84949, 109872, 131189, 241076, 141021, 131453, 367110, 335694, 153079,
    313212, 244436, 188608, 295867, 20227, 263367, 74608, 420016, 394650, 202767, 407248, 328257,
    8299, 8451, 380887, 417450, 24322, 78634]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [9985, 102994, 195208, 78782, 34638, 45181, 34444, 34531, 42569, 157817, 10128, 260733, 63605,
    39274, 266450, 37586, 129678, 94085, 94561, 408047, 95405, 40560, 27236, 168392, 12236, 53725,
    104405, 330146, 42541, 26925, 27864, 248600, 1283, 299044, 205426, 100740, 37850, 703, 12112,
    39391, 1821, 235127, 258409, 293987, 164799, 470, 147245, 70698, 43943, 299084, 70725, 266485,
    299959, 81180, 28784, 228342, 188329, 14042, 158577, 29854, 84111, 47136, 313049, 14696,
    44033, 142186, 70541, 12003, 260894, 28130, 161360, 266530, 199662, 36102, 29404, 170666,
    288144, 228160, 123556, 81148, 167273, 35527, 65308, 284714, 167324, 95901, 209560, 301793,
    40718, 50574, 206557, 81542, 84495, 127615, 302173, 55063, 68740, 313038, 164672, 131189,
    241076, 105821, 17606, 367110, 241446, 202020, 393900, 427985, 186622, 224332, 194737, 420016,
    394650, 183373, 377927, 89368, 219420, 306937, 90441, 391939, 417488, 24345, 373259, 24772,
    383461, 375569, 290719, 106799, 141716, 395515, 163017]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [63066, 100632, 195208, 102994, 34638, 45181, 94318, 64505, 310127, 103014, 34444, 70010,
    150256, 48232, 285672, 64455, 280292, 63605, 260271, 266450, 168392, 402481, 39391, 37586,
    10128, 260733, 94978, 160785, 79112, 176829, 189461, 100760, 470, 103268, 235127, 299044,
    150663, 104405, 93969, 109185, 26732, 53837, 12236, 44662, 287236, 80590, 299084, 965, 258409,
    53725, 553, 37850, 147245, 282176, 11999, 151002, 28273, 11559, 166945, 268289, 14034, 115994,
    29854, 249748, 51213, 45736, 103489, 269629, 28186, 142186, 70541, 12003, 45380, 193878, 1821,
    260894, 161360, 163773, 271406, 361395, 259167, 228035, 111353, 170666, 228160, 123556,
    379415, 81180, 37945, 112449, 208930, 40690, 147616, 50574, 54929, 304691, 40152, 268601,
    170768, 143776, 294766, 131640, 31190, 159243, 327209, 127615, 341020, 65165, 85767, 179572,
    131189, 241076, 313049, 17606, 367110, 127686, 97239, 295867, 263367, 189403, 74608, 394650,
    202763, 328257, 8299, 366154, 380887, 419710, 24345, 24772]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [102994, 195208, 38771, 155, 94318, 260671, 195245, 208122, 63112, 26939, 260733, 34794, 100740,
    37586, 168392, 39391, 129678, 39274, 330146, 26925, 266450, 27864, 39419, 109185, 402481,
    1283, 95660, 93969, 260271, 94016, 69916, 37850, 703, 12112, 70698, 368545, 299044, 1978,
    144486, 147245, 44029, 193878, 177927, 123556, 28784, 372201, 266977, 206557, 109872, 85767,
    383034, 241446, 138874, 470, 269629, 35861, 161421, 27937, 70541, 12003, 96128, 11493, 1821,
    158940, 205855, 260894, 28130, 266530, 97366, 36102, 29404, 12363, 288144, 36200, 14779,
    37945, 35529, 228342, 211831, 169709, 35585, 261225, 95901, 209560, 163369, 50574, 304691,
    233848, 40152, 268601, 97683, 84495, 113167, 282669, 341020, 73560, 84949, 49020, 131189,
    47150, 17606, 141021, 108104, 153079, 393900, 427985, 420016, 274865, 394650, 202763, 202775,
    407248, 316449, 306937, 184067, 417488, 24772, 432359, 375569, 395515, 26358, 78634]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [93888, 45157, 63066, 34316, 48128, 78782, 63085, 100632, 34351, 37543, 26689, 69659, 34401,
    64505, 103014, 199396, 49509, 112224, 94318, 42943, 310127, 138, 69762, 94146, 38845, 26939,
    198422, 63955, 26884, 193317, 93969, 129149, 286008, 66372, 123099, 10234, 280292, 150256,
    26768, 161242, 45736, 79144, 10414, 26868, 45353, 49240, 68244, 48232, 79019, 100760, 34612,
    94327, 103152, 103111, 27052, 123062, 150380, 26732, 63605, 142818, 287210, 68351, 199226,
    287359, 68270, 39059, 142100, 285672, 402481, 217497, 189306, 53837, 142056, 189461, 10756,
    94978, 139025, 103489, 53978, 299044, 42658, 94897, 103268, 260835, 104534, 198150, 28273,
    35291, 112207, 291323, 266620, 248858, 44662, 287236, 11697, 193878, 39151, 271406, 70483,
    45275, 233598, 27597, 37994, 44634, 70589, 108367, 39391, 233644, 34884, 11828, 115768,
    187042, 369109, 11286, 258409, 11899, 70886, 94997, 70676, 1181, 42645, 320577, 235127,
    243580, 150697, 104405, 100951, 111353, 35663, 100978, 2278, 12226, 34849, 125765, 2298,
    299084, 103318, 205886, 163773, 412986, 221974, 112222, 364363, 103744, 373904, 28489, 54060,
    282176, 158287, 67004, 12083, 49997, 112369, 351616, 48257, 1978, 38228, 272744, 151083,
    268297, 97607, 101862, 40690, 130471, 40152, 294766, 131640, 74362, 15095, 66573, 241076,
    116589, 147882, 35416, 101208, 43685, 11999, 28186, 61781, 45380, 1821, 61740, 163894, 127423,
    96183, 97366, 379415, 286202, 81194, 12804, 114978, 37945, 71252, 300412, 208891, 294442,
    63353, 211831, 308989, 14034, 177406, 288177, 112449, 292372, 115994, 206527, 158617, 288275,
    147616, 139040, 244216, 29854, 54929, 81489, 109751, 14979, 268601, 127836, 262326, 159183,
    16471, 196604, 190102, 226903, 284853, 16629, 304772, 116906, 340998, 65433, 16721, 181415,
    73677, 65165, 3328, 28642, 132472, 294983, 249748, 96085, 284927, 287002, 212706, 127686,
    35022, 269629, 11495, 169234, 95293, 35461, 123543, 29411, 302511, 2523, 270067, 81114, 38214,
    200943, 108391, 261162, 81973, 159029, 285505, 281490, 2113, 237081, 52986, 82966, 101353,
    272635, 272842, 261258, 201697, 397521, 137064, 170768, 36443, 261923, 110101, 31190, 116881,
    16542, 95993, 273066, 327209, 169994, 149196, 406968, 152393, 218301, 140408, 300132, 279662,
    341020, 163215, 236833, 130838, 196235, 211126, 288365, 164321, 96947, 200555, 109872, 261684,
    153328, 273201, 144183, 331713, 31643, 36701, 131189, 36732, 85198, 249776, 267727, 55363,
    177448, 294948, 144431, 144445, 310295, 123424, 84054, 97133, 16147, 316191, 29204, 30483,
    194324, 400642, 248071, 131453, 124789, 367110, 270851, 282613, 153044, 178409, 124808, 97239,
    149414, 313212, 126467, 348858, 171439, 398654, 148146, 19611, 283142, 20227, 6672, 263367,
    189403, 256582, 355218, 399728, 365885, 394627, 274792, 74608, 214122, 362782, 374773, 433786,
    421118, 352661, 228621, 354055, 58083, 202767, 67904, 21521, 44437, 374914, 385584, 21704,
    172862, 306497, 119754, 428221, 183596, 183672, 296796, 429596, 89270, 351245, 411493, 328257,
    374044, 8299, 225239, 371445, 366154, 349393, 22897, 8451, 399150, 90405, 342074, 339364,
    225339, 102853, 384113, 318809, 382388, 114683, 115349, 417450, 165942, 103973, 47825, 225663,
    350684, 285223, 24772, 91893, 169339, 371938, 363539, 391059, 228858, 238863, 403917, 228920,
    146553, 292784, 135514, 431958, 384448, 176775, 334819, 333545, 408356, 100355, 329514,
    357667, 217345, 423909, 48084, 37490]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [69615, 69637, 108714, 100652, 53379, 34421, 78784, 161316, 112085, 199190, 123082, 64455,
    139304, 53447, 100741, 114849, 27474, 279254, 44579, 303041, 27266, 139845, 10331, 163067,
    193351, 104257, 94850, 248572, 44033, 125634, 151002, 236312, 266951, 96284, 157793, 269881,
    294002, 53844, 12301, 35950, 97326, 80609, 260899, 259167, 45263, 29530, 40747, 209175,
    291588, 405707, 141021, 260681, 64528, 186641, 12209, 64866, 80590, 95245, 112538, 123186,
    124917, 112315, 168477, 139896, 1852, 260211, 310213, 206487, 211724, 304691, 195694, 286969,
    365498, 14424, 14444, 153173, 304746, 143309, 55063, 360541, 244124, 244185, 282793, 393901,
    118850, 207237, 428026, 220274, 407248, 114497, 403613, 279489, 333702]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [48100, 41, 26610, 53383, 43562, 98, 69637, 100652, 195208, 64455, 94135, 208152, 48119, 199190,
    70010, 94062, 114863, 27474, 34638, 235251, 10280, 34444, 94537, 27060, 45206, 45181, 79112,
    49277, 43709, 136264, 94850, 44579, 44033, 80590, 151002, 68531, 80964, 50875, 250581, 51213,
    10419, 147245, 95245, 70541, 170666, 206487, 65308, 81382, 152225, 195694, 159243, 73718,
    333771, 313049, 299306, 352115, 419625, 114497, 339627]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [48100, 69615, 26610, 53383, 98, 100652, 208152, 48119, 64455, 94215, 70010, 94062, 79112,
    34638, 78989, 193351, 114849, 139845, 49277, 247940, 128573, 94850, 103518, 80590, 125634,
    151002, 376023, 45206, 100741, 44579, 248572, 12301, 97326, 162035, 205582, 220487, 40747,
    44033, 101565, 95245, 124917, 63705, 168477, 260899, 1852, 80964, 206487, 2921, 65308, 211724,
    277890, 136745, 152221, 195694, 365498, 14436, 304746, 73718, 31696, 31847, 313049, 163648,
    182017, 249627, 118850, 114497, 342400, 226121, 233379, 128458]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [41, 69637, 53383, 78784, 161322, 64455, 10419, 208152, 248201, 199190, 10053, 100741, 27060,
    94062, 114849, 27474, 27506, 10280, 44579, 94016, 260681, 43709, 279859, 109318, 44033, 27270,
    139845, 27626, 94850, 259167, 250581, 104257, 269881, 300189, 294002, 103518, 205707, 27669,
    292425, 54557, 195694, 405707, 64528, 12209, 12301, 123186, 124917, 63705, 260897, 205582,
    1852, 243334, 12768, 310213, 167273, 82871, 68652, 46832, 206487, 221166, 40747, 209175,
    55700, 291588, 304691, 97683, 143309, 279631, 50875, 55063, 268432, 281060, 294740, 153079,
    352115, 230769, 353980, 420016, 394650, 202768, 395977, 7917, 214914, 407248, 416576, 403613,
    33762, 279489, 25756]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59c0 : List Nat :=
  [41, 69637, 53383, 37543, 26689, 43595, 155, 94224, 26939, 93969, 10053, 27060, 94143, 94318,
    260671, 94081, 94062, 69781, 440, 208122, 201, 69762, 199190, 157860, 64528, 34459, 248201,
    10232, 100760, 68244, 34614, 94327, 10419, 107780, 286008, 79174, 94261, 26925, 109185, 94016,
    293783, 260271, 267945, 291494, 123060, 103152, 27650, 109318, 239, 45353, 314902, 114863,
    28450, 269881, 285672, 287359, 168392, 189461, 402481, 27270, 43709, 27474, 714, 303859, 664,
    277848, 66957, 104534, 35291, 299040, 129466, 94911, 108367, 53792, 42658, 300189, 142828,
    68481, 368545, 1497, 268096, 28273, 187042, 208717, 53978, 49636, 68535, 111857, 115801,
    112207, 39059, 80069, 242278, 210730, 12112, 268223, 70915, 80510, 12301, 95247, 28252, 63681,
    222006, 229036, 266620, 233598, 115778, 123186, 125765, 96128, 193878, 53903, 208176, 95438,
    94629, 150697, 177927, 95293, 94997, 35022, 294002, 43685, 71010, 28130, 260897, 27669, 39419,
    375413, 158206, 39506, 161421, 70513, 107968, 11828, 95660, 364363, 130410, 346710, 116300,
    236549, 144096, 218338, 74022, 50329, 272089, 124917, 198150, 101624, 1465, 158940, 97366,
    240487, 36200, 1978, 179299, 177325, 37945, 223562, 97495, 151083, 208895, 189742, 186672,
    294491, 164169, 209175, 404888, 73093, 40152, 268601, 159169, 97683, 73240, 97848, 29991,
    56387, 374443, 14455, 180676, 343703, 252796, 310496, 55891, 304860, 3328, 55966, 62502,
    104725, 250581, 141021, 147882, 131481, 190567, 153079, 269629, 35416, 12209, 11493, 103389,
    35461, 103551, 29341, 96183, 200024, 62121, 292425, 63733, 12363, 97407, 248905, 259704,
    104858, 209058, 97505, 169709, 266977, 2850, 193603, 279312, 36315, 196535, 31018, 277966,
    130572, 152225, 397521, 218278, 402372, 393644, 406968, 304320, 300124, 55739, 125868, 83465,
    50811, 73677, 65165, 66573, 41040, 4348, 46219, 200400, 43189, 14475, 252884, 229559, 291607,
    371591, 4645, 4692, 84949, 362173, 109872, 44324, 30254, 179590, 152814, 97133, 294983, 30525,
    363980, 383034, 334922, 72744, 282711, 34849, 210952, 272420, 42872, 205855, 80988, 112936,
    42997, 180570, 139382, 12768, 81118, 29541, 14779, 302524, 35529, 189187, 344104, 194050,
    28868, 13836, 29623, 402526, 30891, 221166, 54408, 116307, 35585, 13113, 151349, 188434,
    16438, 139040, 40747, 46393, 168918, 12588, 304691, 244233, 143177, 31143, 73278, 127452,
    84519, 15058, 325788, 190347, 196604, 241245, 187786, 131775, 83292, 162162, 169994, 394223,
    175923, 74392, 282669, 223006, 279662, 50875, 294599, 55042, 55063, 167490, 53110, 281048,
    65514, 126259, 16944, 83586, 359352, 365519, 248039, 159379, 147791, 243931, 139495, 140856,
    368570, 268432, 288365, 83704, 304906, 218114, 36686, 3515, 159529, 309208, 36701, 236989,
    47150, 105213, 171115, 181170, 206174, 261902, 294740, 153044, 178409, 348744, 98407, 387572,
    313212, 126467, 18382, 18402, 380094, 302701, 351133, 309340, 5788, 425150, 269012, 317976,
    397569, 419385, 383668, 19465, 19611, 312341, 20289, 392896, 6672, 263367, 427985, 399728,
    146229, 241552, 283271, 74608, 353980, 274846, 98918, 270277, 420016, 362782, 74767, 420240,
    74804, 248357, 419429, 227222, 427817, 228621, 274992, 231058, 7167, 228647, 354055, 58102,
    75264, 7309, 415307, 75307, 420715, 7396, 254597, 119633, 355953, 32874, 326554, 88632,
    398903, 21459, 202767, 433024, 395977, 313807, 386763, 7917, 252185, 106413, 407248, 110866,
    8299, 349343, 419516, 257267, 405351, 173421, 416600, 347291, 320333]
private theorem eq59c0 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, 1, -1) (0, 1, 1)
  c59c0 = m59c0 := by decide +kernel
private noncomputable def c59c450 : List Nat :=
  [184067, 281225, 367864, 401518, 283929, 245894, 371227, 120899, 210261, 345403, 334037, 121005,
    203437, 400859, 23441, 8970, 47663, 8995, 59804, 168091, 393243, 419038, 179990, 334120,
    174183, 184458, 184476, 90850, 321255, 215895, 384049, 278640, 367043, 378574, 314368, 77232,
    389315, 420915, 279489, 216405, 285223, 128402, 221330, 216487, 366557, 77781, 146373, 47888,
    92554, 78320, 134869, 92709, 246822, 375573, 403972, 429190, 25756, 425396, 34229, 217321,
    379406, 26301, 48084, 422833, 350825, 53361, 26358, 78634, 419302]
private theorem eq59c450 : m59c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, 1, -1) (0, 1,
  1) c59c450 = m59 := by decide +kernel
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, 1, -1) (0, 1, 1)
  (c59c0 ++ c59c450) = m59 := (fastChain eq59c0 eq59c450)
private noncomputable def c60 : List Nat :=
  [93888, 37510, 63085, 100653, 78784, 9990, 157769, 34395, 34401, 100632, 34629, 68232, 45157,
    161228, 233547, 34351, 45185, 63097, 161797, 123099, 10036, 279242, 139845, 70001, 27700,
    129149, 291323, 100741, 188166, 44634, 142100, 79378, 294020, 236312, 361395, 222498, 52732,
    280292, 10756, 11559, 11723, 289940, 66478, 147242, 1821, 2298, 61740, 39151, 63201, 412986,
    42974, 94686, 260211, 123543, 189326, 142938, 304275, 136494, 124681, 117607, 140408, 262371,
    201356, 38421, 295051, 83681, 259760, 105756, 5014, 313042, 138886, 54060, 28050, 1361,
    150944, 125703, 12334, 61781, 115766, 44755, 169234, 268130, 129797, 369109, 11286, 220753,
    302503, 103559, 200864, 71178, 379415, 286202, 310213, 12804, 200967, 29577, 250230, 206409,
    54383, 243986, 229469, 128857, 54168, 272635, 209528, 67426, 128867, 291588, 212215, 164565,
    302172, 280134, 362064, 181415, 139469, 170342, 218024, 63421, 351649, 85757, 273201, 291707,
    177426, 131189, 16147, 29226, 249748, 170623, 295278, 237236, 379497, 258651, 402818, 383809,
    256582, 119003, 361317, 245251, 231127, 163491, 406495, 374945, 202915, 316776, 214914, 7998,
    195771, 375559, 380914, 410478, 68123, 333303, 225667, 102904, 160617]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [93888, 38771, 9990, 34401, 10272, 43562, 45157, 34351, 161242, 260733, 138, 235251, 123099,
    69811, 69667, 129678, 26768, 161322, 100740, 63112, 27052, 69367, 272149, 34794, 70001, 10661,
    27506, 45836, 38845, 44634, 142100, 27864, 27700, 103268, 10756, 158287, 188166, 94537,
    124606, 236312, 279884, 101208, 233644, 412986, 290002, 43831, 52728, 48257, 37850, 54060,
    320577, 80371, 11286, 30198, 144486, 1181, 34884, 30723, 300570, 39548, 2298, 61730, 1215,
    49957, 196429, 48493, 123543, 112618, 266917, 45313, 43035, 28784, 314983, 38228, 372201,
    81362, 159207, 16542, 244037, 280134, 387361, 143553, 40500, 30483, 116589, 241446, 36856,
    217729, 44029, 35036, 27937, 70954, 61781, 49928, 1821, 63705, 70725, 1741, 205886, 129797,
    288144, 339880, 252818, 286202, 81194, 50435, 206409, 228342, 82871, 300412, 248882, 294442,
    39981, 13012, 2113, 40673, 101862, 116005, 261250, 16471, 212215, 127576, 116881, 163185,
    3047, 149196, 152393, 279631, 255905, 181415, 198707, 162247, 130838, 17242, 15760, 40480,
    17714, 65777, 335694, 212706, 124808, 396485, 190883, 212996, 113845, 191095, 258651, 348971,
    6533, 221730, 256582, 332268, 119003, 254146, 245251, 405921, 75179, 253201, 67904, 315891,
    21521, 374914, 280547, 202914, 328257, 387181, 328439, 195771, 283855, 225239, 371445, 215380,
    430213, 165509, 376927, 311967, 257742, 24651, 425607, 403959, 345973, 373338, 399579]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [93888, 63085, 34395, 100632, 34401, 10280, 42943, 45157, 43562, 34351, 138, 10414, 235251,
    161242, 199396, 123099, 129149, 26768, 280292, 27626, 139845, 161322, 27052, 27506, 38845,
    100741, 45836, 287236, 291323, 44662, 142100, 10756, 101208, 39151, 44634, 68351, 94978,
    63705, 290002, 27597, 48257, 103268, 28489, 70676, 2278, 233644, 1181, 320577, 2298, 61740,
    44755, 412986, 11286, 11559, 361395, 38421, 116589, 298920, 66478, 139025, 54060, 160785,
    11999, 300570, 49928, 63201, 12083, 260211, 123543, 200864, 266917, 81194, 38228, 272744,
    294442, 14034, 129472, 136494, 181415, 351649, 201356, 153387, 30483, 249748, 17620, 284927,
    270851, 212706, 1361, 12334, 61781, 1821, 103318, 205886, 163773, 49997, 369109, 196429,
    302503, 2523, 379415, 286202, 310213, 200943, 12804, 340632, 82871, 300412, 159029, 248892,
    54383, 243986, 281490, 46832, 270754, 115994, 272635, 196439, 67426, 206527, 40673, 101862,
    169774, 54557, 291588, 127836, 170768, 294766, 74362, 316133, 149196, 279631, 140408, 130838,
    220832, 196235, 30198, 261684, 69061, 139135, 15760, 131189, 270608, 149299, 241076, 162372,
    40480, 131453, 335694, 287002, 124808, 432048, 190883, 237236, 419625, 295867, 221730, 256582,
    254146, 245251, 231127, 58083, 67904, 374914, 202817, 202914, 328257, 338987, 106450, 195771,
    283855, 225239, 371445, 22897, 412818, 347767, 102904, 24651, 420982, 420221, 425607, 160617]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [52530, 100653, 9990, 157769, 34395, 93957, 161228, 45185, 10272, 43562, 217461, 48508, 27138,
    10210, 63097, 78861, 10036, 26768, 43628, 42523, 61605, 139845, 38845, 63140, 235411, 100741,
    63112, 199433, 69388, 189455, 10661, 27700, 27573, 69367, 34667, 27179, 94537, 294020, 1821,
    63705, 150400, 290002, 46018, 188166, 34794, 115415, 279884, 10779, 147242, 168474, 248843,
    94686, 52732, 268037, 115430, 66478, 101085, 1155, 236312, 142938, 344234, 30198, 83681,
    144486, 161400, 1262, 1181, 49928, 44755, 39151, 40548, 1218, 222498, 180315, 27597, 286202,
    116183, 43035, 12852, 314983, 13012, 372201, 277941, 128857, 304275, 28994, 261377, 273366,
    302172, 68712, 273180, 387361, 72680, 44029, 125703, 27937, 12334, 30723, 72786, 66980, 79653,
    1215, 260211, 180781, 142884, 71632, 250230, 206409, 346249, 117411, 253630, 54870, 2113,
    240964, 67426, 40673, 147623, 294111, 217810, 14398, 279631, 280134, 362064, 255905, 181415,
    198707, 218024, 130838, 241363, 170897, 15490, 284889, 85759, 196234, 201356, 397877, 17242,
    177426, 144278, 273621, 40500, 29226, 17714, 220864, 97204, 97295, 372268, 132932, 212996,
    237236, 222088, 258651, 393786, 402818, 383809, 191400, 119003, 127976, 153911, 315891, 21521,
    280547, 173200, 316776, 7998, 195771, 371445, 249157, 166902, 413588, 333013, 430213, 410478,
    68123, 225667, 257742, 47871, 314594, 277401, 135966, 399579, 160617, 26308]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [43, 52530, 157742, 69637, 100653, 37543, 93957, 94143, 220091, 48478, 269597, 266336, 124440,
    78861, 43628, 199433, 34794, 285629, 157810, 150257, 78906, 157798, 94016, 260681, 26768,
    69367, 193316, 282296, 127347, 147111, 64468, 10393, 178917, 285, 94081, 94458, 123060,
    126932, 115415, 63140, 49251, 61605, 42766, 303832, 79436, 27700, 269881, 287355, 94941,
    10779, 114849, 79285, 79309, 228019, 104244, 53595, 189455, 221964, 300189, 107804, 198452,
    229272, 321384, 293838, 272149, 79230, 314918, 272263, 284623, 115430, 220343, 129464, 150786,
    261048, 1833, 150430, 242278, 1262, 64799, 42974, 236312, 109446, 139964, 101222, 45256,
    280966, 150602, 188166, 64729, 140054, 94686, 335507, 43831, 52732, 70288, 64084, 294010,
    158125, 71010, 1741, 195263, 412986, 150400, 114880, 142088, 42741, 302306, 268251, 54070,
    169230, 280388, 101014, 208198, 38989, 64395, 35022, 71518, 115766, 70851, 111865, 185745,
    266853, 34849, 95247, 12334, 101588, 158424, 11075, 368553, 104534, 12152, 28372, 101085,
    107966, 63681, 163790, 125703, 11037, 107968, 53806, 11828, 95652, 95438, 1592, 39881, 28604,
    61771, 1218, 13415, 266674, 272517, 2338, 2378, 81038, 325016, 107333, 400381, 164040, 169249,
    277941, 201100, 44194, 38307, 300089, 129472, 36334, 316689, 357750, 130096, 96227, 375295,
    97376, 197459, 127061, 288144, 299192, 140225, 50002, 1953, 36200, 198189, 277908, 243983,
    103597, 364372, 189294, 346708, 101327, 151283, 112680, 39967, 71699, 50021, 270005, 300600,
    185765, 270798, 2070, 167052, 371385, 2786, 13012, 36315, 67413, 235715, 5331, 222396, 50088,
    229335, 211724, 160913, 62291, 105341, 149000, 373565, 286223, 208286, 116436, 151387, 396475,
    211951, 362126, 236676, 270181, 83493, 164585, 132096, 55982, 364408, 304573, 212618, 62355,
    301996, 85026, 17242, 144278, 39819, 273621, 200745, 282613, 194348, 206835, 97353, 247867,
    67079, 190003, 2511, 3826, 320604, 36182, 139382, 188422, 229439, 250216, 235523, 226565,
    250230, 189187, 206388, 67387, 112669, 115970, 116252, 261557, 346720, 71725, 151455, 55611,
    198214, 81324, 211842, 103654, 71384, 30930, 67019, 128857, 82266, 223620, 54537, 95903,
    71428, 71446, 46409, 206586, 109756, 107391, 14979, 54594, 54977, 143773, 103782, 177069,
    340961, 302332, 168596, 95606, 277973, 290065, 290916, 16612, 304772, 229923, 5375, 364428,
    116502, 362064, 54994, 236691, 46939, 198707, 304482, 116951, 170364, 140779, 241309, 44313,
    83552, 50940, 117778, 151747, 310500, 3241, 115132, 55160, 221220, 41137, 15559, 170976,
    284889, 317468, 46554, 132171, 17208, 170081, 337418, 194290, 233679, 50247, 159533, 163249,
    244285, 123909, 281073, 67317, 31870, 186733, 163272, 113505, 47136, 110344, 129374, 29245,
    47178, 367117, 85554, 5631, 270851, 220864, 153044, 16314, 63516, 350485, 278247, 206193,
    138887, 243617, 72914, 179427, 28888, 253630, 247986, 181290, 96614, 81564, 14276, 229503,
    130582, 72234, 153111, 16467, 147654, 261940, 31191, 325778, 196594, 282453, 226889, 83148,
    74378, 15121, 190092, 97794, 212321, 302633, 394222, 211958, 50751, 282669, 280134, 300350,
    223415, 300491, 241349, 205958, 16882, 53110, 132031, 31359, 72575, 267882, 170897, 17022,
    408619, 65609, 236892, 36567, 163240, 209259, 48930, 63411, 105082, 82695, 241407, 15624,
    375464, 387361, 259082, 126373, 40500, 51193, 29226, 55526, 126397, 117941, 248255, 168974,
    278271, 314983, 130505, 160959, 400913, 29908, 84500, 136815, 14424, 123720, 389400, 190353,
    127584, 74518]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [344126, 54639, 240755, 137357, 16960, 159460, 196234, 181093, 47020, 212592, 117927, 190605,
    305079, 199266, 98445, 387574, 86018, 262543, 352086, 329684, 410019, 372268, 86071, 113670,
    197766, 190778, 282809, 288440, 18426, 171449, 397563, 141137, 190883, 273999, 248673, 118436,
    133110, 41450, 319607, 262678, 191018, 226999, 305242, 65800, 309340, 171662, 227009, 400977,
    227045, 305268, 5865, 402760, 69099, 365613, 376165, 373622, 335165, 115193, 113935, 213356,
    19070, 376194, 243217, 323087, 407054, 415937, 395699, 191075, 374711, 365734, 149595, 348918,
    244830, 414090, 258617, 222088, 397583, 234206, 235803, 322073, 133626, 256417, 427103, 32235,
    383110, 171877, 133633, 416769, 241523, 315297, 20207, 98847, 365802, 323289, 20280, 220925,
    6672, 237839, 57626, 110606, 115264, 332182, 213993, 430675, 359948, 391466, 371400, 191400,
    194663, 172034, 228503, 383853, 41569, 221761, 395957, 214082, 271136, 305990, 172182, 230874,
    87785, 74675, 274819, 352536, 127976, 214123, 159630, 274881, 427284, 371638, 296278, 182926,
    87861, 393034, 397940, 219191, 292217, 291765, 404305, 6961, 162501, 258712, 323620, 358289,
    214406, 418793, 291810, 164940, 114293, 58032, 371684, 7153, 183061, 390224, 376482, 159784,
    224787, 331173, 202763, 289085, 165062, 287706, 287117, 21496, 58395, 395256, 21521, 332587,
    408270, 253388, 291856, 416911, 88833, 374975, 21785, 358505, 231473, 363060, 7814, 386761,
    58681, 47471, 418579, 306494, 347048, 264193, 377641, 264211, 250016, 89396, 7984, 407248,
    120152, 395584, 75857, 22408, 374044, 8069, 228689, 8143, 364031, 155073, 8146, 33406, 76019,
    328320, 22585, 106424, 188190, 173377, 341919, 114449, 420540, 351255, 120384, 297038, 89807,
    311381, 184071, 129603, 402888, 364105, 66699, 155457, 349432, 363326, 249157, 285842, 103967,
    245890, 281247, 22988, 347400, 238173, 421193, 289288, 59535, 243042, 76622, 292359, 410348,
    8665, 215567, 203419, 429760, 59673, 417581, 59682, 353214, 293366, 23540, 241791, 269249,
    358740, 393243, 161723, 421203, 177199, 375848, 297341, 307374, 328782, 381252, 431842,
    276463, 410451, 189060, 23809, 321255, 276474, 216124, 160148, 60610, 24405, 403647, 276812,
    225619, 316088, 232514, 60645, 370344, 378578, 386247, 384229, 9838, 24556, 77527, 77547,
    102904, 176606, 278739, 141436, 387927, 219663, 225764, 342546, 221330, 265205, 121911,
    279972, 160183, 47863, 24893, 351391, 252287, 92055, 329890, 77876, 373679, 141504, 390148,
    280665, 232722, 141528, 374406, 216615, 92280, 298036, 405224, 292043, 375167, 122094, 141553,
    298101, 249388, 265500, 317235, 358959, 246747, 388838, 292086, 242066, 33810, 235931, 25306,
    326412, 48780, 148477, 375639, 314594, 204543, 204592, 395629, 246822, 252555, 308311, 138341,
    122459, 291308, 239011, 363610, 345937, 138490, 386414, 329319, 291242, 394112, 289886,
    239146, 346024, 282051, 163687, 93112, 141908, 78546, 422523, 356656, 407546, 359544, 136058,
    353686, 415646, 373460, 138678, 298846, 138693, 302960, 68192, 353777, 78729, 428504, 229022,
    334332]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [48101, 37510, 26601, 34395, 9990, 48813, 69659, 27052, 94223, 94228, 340521, 27138, 45185,
    63175, 48508, 94038, 319, 26925, 34745, 44556, 260271, 93986, 107835, 111537, 772, 157871,
    44566, 53431, 267993, 480, 27060, 69803, 239, 157951, 94062, 303752, 69862, 161228, 100924,
    266382, 357733, 186591, 79836, 27124, 266427, 205829, 402481, 195990, 293816, 247084, 243562,
    79818, 53608, 298971, 107105, 45869, 124499, 63216, 222547, 100847, 10597, 104417, 260920,
    12112, 97310, 158050, 448, 28048, 974, 107124, 11723, 189492, 112049, 126944, 100760, 35078,
    168474, 104553, 220753, 289948, 49576, 300274, 45381, 357214, 747, 128638, 196009, 35882,
    49609, 108876, 286842, 11495, 1638, 49599, 272089, 94997, 158372, 150944, 5304, 287450, 13432,
    42990, 101664, 348670, 291570, 293949, 115778, 112497, 35062, 101543, 2278, 95620, 79949,
    79627, 96128, 226556, 40548, 1804, 28130, 260897, 217920, 272054, 301857, 2765, 255899, 38018,
    209162, 82145, 167073, 50069, 359703, 62245, 292373, 167304, 217668, 66491, 381001, 29942,
    125868, 212542, 85835, 98345, 97153, 123486, 85533, 62017, 115745, 39134, 49892, 43915,
    254492, 38103, 260868, 35997, 52895, 1155, 11042, 43749, 1652, 79653, 1671, 151035, 260855,
    158151, 2322, 147286, 170685, 112959, 282399, 209452, 3850, 36149, 242009, 97408, 46791,
    104795, 335555, 12947, 13944, 128790, 62228, 96506, 304029, 240964, 250156, 282120, 170731,
    226596, 72316, 378834, 261963, 190102, 128916, 319473, 113174, 50880, 17979, 195874, 116986,
    322777, 144015, 180992, 3262, 291607, 31488, 311673, 16147, 85414, 103869, 107565, 149376,
    350921, 223512, 28360, 66982, 125779, 12166, 1698, 150927, 28743, 96211, 268126, 233611,
    80736, 286934, 205733, 38270, 169198, 197474, 67407, 338082, 351870, 340883, 14113, 221369,
    136494, 243787, 261401, 208259, 152165, 17821, 253536, 38387, 266780, 250326, 272885, 35682,
    152225, 124681, 97683, 167413, 50649, 195847, 212233, 14398, 329995, 84554, 284768, 16600,
    170002, 320169, 42816, 316171, 236826, 125852, 241333, 55781, 143387, 50795, 3112, 139469,
    255423, 300506, 280829, 164598, 396674, 73636, 285742, 130860, 65183, 65196, 16869, 284864,
    188488, 15356, 4431, 239896, 84839, 15439, 339897, 294614, 63378, 260280, 197501, 206017,
    15497, 149256, 31451, 17035, 311463, 240730, 144104, 96934, 200567, 159492, 252908, 312993,
    107548, 190436, 30254, 83750, 132289, 313038, 315045, 282252, 152814, 189929, 209334, 4918,
    117276, 73982, 171113, 4981, 209721, 252974, 220569, 383026, 270835, 5168, 3648, 140577,
    97281, 196689, 415893, 426558, 273931, 351133, 381688, 428305, 86309, 313247, 148055, 258651,
    237623, 310674, 133537, 317995, 349036, 387689, 194582, 245093, 141406, 327780, 172110, 6850,
    202738, 6908, 385240, 207306, 215144, 120419, 106532, 339157, 370920, 328512, 394413, 192607,
    316049, 315909, 287861, 278523, 394840, 429115, 433799, 340505, 155622, 343612, 246137, 69164,
    162720, 429140, 319835, 417477, 174240, 380914, 356397, 234507, 215865, 99861, 264953, 340617,
    174500, 267802, 24354, 9719, 366476, 349877, 60744, 385847, 396556, 24709, 307949, 216544,
    92191, 371024, 229240, 397347, 419116, 353528, 252425, 122200, 359038, 66116, 238952, 92775,
    126839, 286149, 135966, 135992, 175520, 354630, 353697, 383453, 314829, 333680, 354931]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [111274, 285602, 315665, 34322, 69619, 93969, 63097, 27270, 157769, 43849, 94261, 85, 68232,
    34410, 94327, 289969, 38887, 49288, 100741, 139845, 48908, 39050, 27573, 107093, 94470, 42731,
    94629, 316155, 65165, 293748, 70886, 129967, 268235, 70915, 35925, 209411, 151066, 129948,
    36002, 111847, 115833, 28446, 28764, 189675, 103559, 152144, 129328, 137052, 72248, 117639,
    190068, 143934, 137196, 97848, 319381, 97940, 259268, 305039, 64228, 291688, 31643, 300793,
    348911, 408744, 387630, 375113, 92036, 329907, 375908, 430401]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [34497, 10073, 26689, 78892, 43595, 123048, 44637, 94261, 103034, 175717, 68244, 268024, 115404,
    44580, 107092, 397, 208122, 310711, 129689, 111305, 272309, 10091, 260689, 299112, 48908,
    217622, 289969, 34671, 208176, 109464, 54475, 112127, 94014, 138733, 129754, 103152, 70070,
    70886, 158206, 150971, 11059, 210952, 53902, 243334, 164177, 293748, 42523, 95466, 68477,
    68497, 115833, 95534, 280362, 235467, 211095, 82011, 103705, 117468, 277874, 372227, 280473,
    65165, 181737, 302561, 64491, 44029, 269629, 161421, 107056, 27937, 70513, 44077, 12035,
    79542, 28278, 112368, 108829, 220405, 247847, 169717, 360449, 239816, 164120, 151497, 129328,
    30980, 137052, 357155, 180850, 300445, 101981, 190068, 389545, 83292, 97848, 190390, 319381,
    279662, 351922, 259274, 4348, 30001, 82685, 241423, 220446, 17712, 97204, 102354, 330000,
    419847, 300793, 320237, 235746, 177609, 349007, 118764, 194593, 241613, 342165, 194975,
    391967, 207648, 384778, 269749]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [285602, 53383, 93969, 34497, 34410, 157769, 26689, 69619, 63097, 68232, 27270, 94327, 43849,
    94261, 49288, 208122, 314902, 68244, 66947, 300210, 139845, 39489, 39318, 38887, 150333,
    365063, 100741, 34614, 272305, 222526, 100881, 49636, 115833, 27573, 43738, 68477, 70886,
    294020, 68497, 299112, 36002, 68525, 80427, 208176, 94629, 109464, 170692, 211095, 199841,
    164177, 44707, 101981, 117607, 291654, 12179, 269629, 27937, 129948, 70513, 210952, 48919,
    53903, 129918, 385129, 360449, 236569, 194076, 14089, 129328, 244001, 137052, 375272, 389545,
    83292, 162162, 131921, 97940, 279662, 65165, 4348, 305039, 64228, 344133, 291688, 31643,
    181737, 193827, 5098, 302561, 241439, 102354, 300793, 388628, 215483, 76656, 90583, 433757,
    155767, 375627, 404554, 307831, 91604, 249352, 430401]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [111274, 26586, 285602, 315665, 34322, 69619, 43849, 68232, 27168, 111305, 49288, 109356, 85,
    289969, 94629, 293748, 95466, 109464, 115404, 68477, 129967, 299112, 49636, 48908, 280362,
    70647, 243334, 28764, 152144, 124665, 372227, 137052, 280473, 151637, 190068, 143934, 305039,
    161978, 64228, 82685, 291688, 148795, 31643, 419847, 408744, 310665, 177609, 374234, 286542,
    375113, 92036, 416161]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [48101, 102994, 26601, 34497, 38771, 9990, 26627, 26689, 48813, 43562, 43595, 10091, 94223,
    78866, 45185, 26925, 63175, 27257, 26849, 64153, 103034, 10097, 129689, 34576, 44566, 107092,
    260689, 208122, 111537, 44580, 10053, 42523, 94224, 93986, 397, 48513, 100677, 268024, 48508,
    112127, 377, 236321, 34671, 272309, 45869, 94537, 79836, 124499, 288020, 103063, 115404,
    179221, 195227, 70070, 34992, 198150, 243580, 70483, 293987, 235467, 64491, 28489, 35882,
    107124, 369460, 11899, 291477, 27138, 42579, 94010, 94921, 310725, 260920, 112182, 108829,
    138733, 28450, 53976, 196422, 42606, 27915, 1346, 28048, 217729, 299112, 1752, 12304, 35078,
    208176, 103705, 400348, 103488, 161421, 68497, 11059, 96128, 43749, 70725, 53902, 1800,
    177301, 2973, 161274, 64662, 293949, 158206, 35062, 150971, 108876, 48908, 268474, 108383,
    12035, 293230, 44166, 82044, 293258, 241318, 82252, 30980, 73057, 167352, 151556, 46859,
    287379, 125868, 95466, 44029, 35053, 45233, 27937, 35997, 70513, 52895, 79627, 268096, 80427,
    125779, 266641, 95520, 260855, 28278, 28130, 188269, 282399, 222717, 140068, 3850, 2765,
    71807, 116300, 372201, 360449, 13113, 164109, 129328, 96577, 164177, 67449, 29856, 80891,
    200361, 233848, 299516, 167147, 83312, 190390, 402660, 279662, 392789, 259274, 16912, 180992,
    181681, 84948, 144104, 304878, 56428, 132231, 69255, 162372, 370698, 350921, 97204, 12287,
    35416, 38103, 30721, 11042, 63705, 68535, 1782, 205855, 303975, 12610, 104579, 220405, 80965,
    96211, 54187, 112959, 247847, 180570, 242011, 38200, 208895, 361565, 104704, 82354, 292509,
    65356, 72219, 211934, 280473, 357155, 50649, 16481, 273019, 378835, 102031, 190074, 389545,
    212490, 244315, 147697, 316156, 65383, 153230, 175933, 319381, 282697, 130787, 218024, 4250,
    255758, 280829, 181444, 17998, 118074, 188486, 273113, 30001, 105032, 84835, 15431, 322018,
    368304, 300534, 268204, 5513, 105684, 198380, 113379, 280524, 62351, 408416, 149276, 30166,
    291708, 132289, 152773, 18033, 162344, 241077, 36823, 282596, 84110, 302673, 74015, 105213,
    252974, 220446, 302561, 17683, 17712, 84233, 383034, 181217, 178409, 50377, 30647, 190567,
    206211, 309255, 256166, 230248, 320260, 18768, 177609, 6455, 133537, 230575, 118764, 194593,
    251449, 263391, 219069, 422577, 62663, 6838, 394413, 241613, 367864, 394840, 293595, 429115,
    340505, 238312, 238387, 397164, 432731, 192717, 48382, 372339, 41921, 69164, 203613, 412626,
    360105, 156123, 386476, 391967, 412930, 179843, 420596, 410547, 204363, 385847, 246560,
    297919, 285236, 104011, 265222, 276963, 160248, 252312, 403737, 368111, 384782, 406939,
    359038, 265660, 269499, 429067, 375569, 363661, 413662, 410645, 421234, 364302, 317442,
    384805, 412482, 26308, 353697, 254638, 233458]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [10232, 78926, 44637, 78892, 52581, 157871, 267993, 480, 340521, 27060, 293748, 100847, 768,
    69862, 357733, 68244, 157826, 34612, 53431, 94062, 186887, 10597, 129754, 104417, 109464,
    45940, 10731, 266382, 142828, 2278, 11495, 289940, 260271, 272089, 12112, 128638, 49576, 1652,
    2322, 54475, 304029, 152165, 117468, 72308, 300506, 291607, 85835, 98345, 97153, 85533, 42951,
    107105, 94578, 94997, 196009, 112497, 52809, 101539, 28360, 266477, 1155, 5304, 81632, 40585,
    255689, 180420, 335555, 169717, 128790, 270081, 170731, 124973, 180850, 316171, 125852, 65138,
    97930, 113174, 285742, 65183, 15356, 260280, 82685, 267129, 252908, 312993, 16147, 107565,
    149376, 270835, 223512, 56732, 429018, 271074, 407086, 351209, 172057, 22797, 166902, 287861,
    353190, 121035, 121111, 215865, 210403, 307949, 168258, 407967, 387118, 383453]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [69618, 195208, 269869, 27078, 66776, 10232, 52581, 310425, 44637, 63112, 308, 42541, 157871,
    139305, 69667, 303686, 10272, 260733, 211437, 26792, 222004, 111329, 80078, 68244, 34612,
    272391, 103290, 49576, 205886, 907, 385134, 39274, 148673, 142818, 125641, 195350, 109464,
    69388, 285658, 222862, 239, 100847, 186577, 94578, 10561, 70589, 63277, 945, 35461, 405457,
    255689, 97557, 48345, 139051, 176056, 152165, 291607, 285994, 107105, 272089, 52809, 2298,
    208843, 45940, 180420, 112618, 12680, 71354, 261225, 291570, 124973, 14317, 222204, 143934,
    140726, 212009, 18010, 105599, 341147, 212361, 44902, 267121, 229761, 315109, 3472, 152030,
    97153, 17729, 241446, 223512, 242477, 293320, 86821, 331926, 19479, 38623, 220688, 22797,
    22853, 238216, 90572, 90892, 269377, 77871, 413936, 252326, 235382, 241843, 252339, 324720,
    382869, 383453]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [10232, 78926, 42541, 44637, 308, 78892, 27078, 63112, 310425, 52581, 94261, 69667, 303686,
    10272, 34612, 94062, 260733, 68244, 39274, 768, 272391, 268236, 222004, 239, 26792, 103290,
    104431, 205886, 10597, 199486, 266383, 142828, 907, 45940, 95293, 40730, 176056, 100847,
    186577, 272089, 70589, 49576, 1652, 95509, 12065, 35461, 405457, 255689, 97557, 48345, 200287,
    270081, 72308, 15058, 291607, 85835, 98345, 97153, 104725, 94578, 40533, 168474, 5304, 40548,
    208843, 2322, 81632, 180420, 112618, 71354, 136494, 187772, 170731, 244233, 36469, 162162,
    125852, 212009, 65183, 200400, 15356, 255815, 341147, 212583, 244338, 267121, 229761, 74022,
    159562, 241446, 223512, 331926, 271074, 419516, 22853, 238216, 90572, 195138, 269377, 252326,
    252339, 373739, 324720, 407967, 382869, 431958, 383453]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [10234, 78926, 269869, 239547, 66776, 42541, 94198, 44637, 27078, 27060, 267993, 52581, 310425,
    340521, 69862, 69667, 100847, 157826, 53431, 39274, 10597, 314938, 80078, 129754, 104431,
    109464, 100663, 285994, 157871, 287201, 272391, 49576, 125641, 907, 385134, 176056, 152165,
    10731, 248829, 10561, 95509, 208843, 129868, 2322, 54475, 322567, 66530, 291570, 117468,
    212583, 148795, 85533, 27124, 42951, 107105, 94578, 272089, 12112, 128638, 52809, 80561,
    63277, 94622, 286834, 168474, 40548, 81632, 112618, 12680, 149151, 169717, 128790, 261225,
    253971, 124973, 262039, 125852, 140726, 97930, 212009, 300506, 18010, 285742, 15356, 105599,
    44902, 82685, 85016, 252908, 315109, 83792, 85835, 152945, 97153, 17729, 107565, 149376,
    178224, 5263, 223512, 428321, 341422, 86821, 255446, 351209, 22797, 22853, 238216, 90892,
    216296, 269377, 413936, 252326, 235382, 252339, 324720, 92957, 383453]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [48101, 26601, 53383, 34497, 157769, 9990, 26689, 69659, 27270, 284596, 45185, 78892, 26925,
    10091, 94224, 10053, 48508, 103034, 42674, 480, 44556, 10097, 260271, 768, 314902, 94327,
    94261, 111537, 34671, 107092, 303752, 27138, 68244, 44580, 42523, 208122, 10272, 94062,
    103152, 94537, 79836, 43738, 272309, 45940, 111305, 28048, 299112, 277848, 266382, 100881,
    243580, 239, 186591, 70070, 34992, 168474, 229036, 868, 70254, 42579, 10597, 402481, 235467,
    187741, 70131, 169545, 70886, 377, 161421, 28130, 94629, 129797, 287448, 95293, 94997, 208176,
    68477, 64662, 104431, 158206, 49613, 80427, 1652, 108383, 229282, 2765, 82011, 2973, 70670,
    12112, 44029, 269629, 35827, 196009, 68497, 125765, 226556, 266641, 40548, 79806, 42990,
    198656, 242009, 116300, 337860, 222049, 136494, 164177, 170731, 223662, 152225, 218338, 85835,
    98345, 370698, 302561, 272089, 147242, 95466, 12194, 115778, 35053, 254492, 27937, 300274,
    5304, 205855, 1804, 272054, 2322, 81632, 40585, 69396, 80965, 255689, 80756, 286934, 142938,
    142884, 54383, 44166, 128790, 360449, 40062, 400367, 164109, 255713, 239816, 73025, 28994,
    96585, 73093, 277966, 72155, 200361, 137052, 343328, 72308, 239870, 124728, 83292, 162162,
    83312, 125868, 300506, 291607, 243931, 415018, 255815, 55891, 144104, 186942, 385085, 378145,
    252910, 63452, 132289, 62502, 41294, 181170, 74022, 193827, 350921, 97204, 35997, 70513,
    96128, 11493, 198150, 70725, 222036, 12363, 180570, 3850, 46791, 12385, 12404, 81118, 199841,
    338082, 29718, 14089, 129328, 50581, 404888, 381195, 244233, 357155, 322736, 50649, 152278,
    36469, 273027, 101981, 137122, 236805, 389545, 291654, 317107, 107419, 270154, 244252, 97848,
    300124, 316171, 128916, 372244, 279662, 218024, 46959, 40281, 181444, 118074, 65183, 41038,
    4348, 190151, 105032, 15356, 260280, 249534, 5513, 4586, 73885, 304860, 4872, 397877, 44324,
    30254, 18033, 189929, 139166, 84110, 171115, 252974, 388273, 84233, 270835, 178409, 50377,
    36856, 190567, 140577, 97295, 330000, 327451, 300793, 351133, 181999, 260234, 392931, 123992,
    182092, 258567, 268907, 244588, 351164, 309501, 258651, 313375, 349007, 428904, 271074,
    194582, 194593, 87616, 118922, 309689, 385240, 315827, 419516, 339127, 225210, 319796, 394405,
    241613, 401518, 166902, 287861, 394840, 340505, 416968, 90495, 155622, 121035, 194949, 423366,
    286452, 373100, 189032, 379660, 23746, 349554, 184563, 234507, 391967, 207648, 358831, 351586,
    307674, 60726, 390268, 276897, 216487, 160356, 204511, 359038, 66116, 92580, 92854, 377499,
    351540, 363708, 431958, 135966, 26301, 217414, 383453, 353754, 122975, 412505]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [285602, 37510, 48813, 38771, 93969, 27052, 205398, 63175, 26654, 157871, 267993, 161228,
    139845, 34614, 37561, 44566, 28450, 266574, 69781, 340521, 100760, 293783, 357733, 158050,
    100741, 53608, 100924, 39489, 66947, 293816, 94038, 27124, 195990, 68481, 260920, 974, 39059,
    39318, 63216, 27573, 268, 107105, 45757, 294020, 220753, 289940, 27060, 107780, 93986, 45869,
    49636, 123217, 189492, 34395, 298971, 150333, 95620, 124917, 45381, 68525, 39866, 260855,
    104553, 112945, 170692, 101664, 71853, 292373, 109543, 304029, 190102, 16147, 747, 136331,
    293949, 12179, 115745, 35882, 49576, 49892, 101539, 38103, 63270, 79949, 1155, 210952, 43749,
    125779, 151035, 44755, 39637, 129918, 112049, 13432, 220405, 96211, 170685, 209452, 169198,
    13944, 197474, 50069, 359703, 261190, 194076, 322315, 340883, 66491, 250156, 17821, 142150,
    123688, 97683, 14398, 127574, 284768, 139469, 4181, 280829, 317790, 188488, 15439, 206017,
    311463, 98137, 152814, 309208, 132708, 363980, 85533, 97190, 149376, 250782, 273931, 402583,
    215144, 215158, 106532, 339157, 59415, 433757, 423357, 343612, 417477, 380914, 90850, 351327,
    404554, 174500, 9719, 366476, 314368, 91604, 175520, 314829]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [102994, 38771, 10232, 93969, 27257, 34612, 205398, 94223, 260689, 397, 43562, 43595, 64153,
    63112, 10198, 100677, 340521, 44566, 268024, 34576, 267993, 78866, 45353, 303686, 28450,
    45869, 222004, 10419, 369460, 27745, 129678, 129689, 48513, 293783, 68481, 260920, 123256,
    39067, 94038, 260733, 45757, 108876, 12065, 107124, 907, 108829, 714, 12304, 63270, 11059,
    177301, 109543, 209535, 287379, 94010, 199486, 142828, 53976, 28489, 35882, 150971, 268096,
    95520, 112049, 35461, 405457, 255871, 30980, 103705, 229115, 304531, 97153, 94921, 179221,
    94578, 70589, 136331, 217729, 35861, 35062, 49872, 38103, 124917, 63705, 1782, 125779, 272162,
    158940, 260855, 28278, 104579, 140068, 308932, 101280, 361565, 199887, 236549, 13113, 196543,
    73057, 261112, 65356, 72219, 170760, 167147, 218278, 147685, 102031, 190102, 316156, 190390,
    402660, 248230, 280829, 188486, 268204, 212583, 63425, 56428, 229761, 98137, 143553, 152814,
    164672, 162372, 17712, 97190, 30647, 282711, 320260, 18768, 118764, 392896, 6838, 394963,
    367856, 59705, 8979, 90850, 210476, 314368, 204363, 160248, 168229, 384805, 412482, 246967,
    26308, 404870]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [37510, 38771, 61564, 10232, 93969, 27257, 205398, 34612, 26654, 161228, 397, 26939, 37561,
    267993, 340521, 26994, 27060, 45353, 201, 303686, 28450, 129678, 100760, 357729, 221081,
    27745, 69781, 293783, 280757, 69762, 34459, 100741, 139845, 100924, 68481, 294020, 123256,
    39067, 39318, 289940, 108829, 63112, 714, 142828, 11059, 27573, 94911, 261190, 64491, 268,
    199486, 150333, 45865, 49636, 80234, 268096, 68525, 290002, 70405, 34395, 78866, 179221,
    79951, 1155, 210952, 48919, 123217, 39866, 12065, 35461, 13432, 104579, 101280, 13113, 109543,
    261112, 229115, 68712, 152814, 228071, 747, 70589, 53976, 136331, 12179, 35882, 63270, 1146,
    124917, 70562, 44755, 158940, 177301, 211621, 3864, 248905, 308928, 361565, 199887, 50069,
    71853, 243753, 292373, 287379, 236756, 97683, 14398, 248230, 139469, 374435, 281048, 98137,
    132305, 162372, 212131, 62539, 363980, 17714, 97190, 282711, 273935, 282826, 285551, 374277,
    392896, 191324, 188776, 394963, 59705, 343612, 168091, 238500, 380914, 90850, 351327, 314368,
    91604, 204363, 391088, 168229, 128446, 26308, 314829]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [37510, 38771, 48813, 63175, 103063, 43595, 100677, 340521, 161228, 397, 44637, 157871, 267993,
    94223, 268024, 129678, 44566, 357733, 28450, 260689, 64153, 100924, 115404, 300210, 260920,
    217622, 27124, 129689, 93986, 45869, 27060, 94038, 100760, 94921, 179221, 107105, 12304,
    189492, 108829, 209162, 34395, 34576, 142828, 1346, 11059, 12035, 112049, 289940, 82252,
    292373, 112127, 94010, 128638, 294020, 49892, 101539, 1181, 150971, 79949, 108876, 1155,
    11042, 210952, 48908, 268096, 109464, 107124, 104579, 209452, 304029, 151556, 287379, 117468,
    167147, 190102, 311673, 16147, 97153, 149376, 223512, 138733, 747, 70589, 53976, 293949,
    35882, 35062, 49872, 49576, 38103, 35078, 52895, 43749, 115833, 260855, 177301, 220405, 96211,
    142839, 247847, 140068, 97408, 38270, 197474, 361565, 62228, 293258, 13113, 250156, 152165,
    73057, 348670, 211934, 280473, 180850, 16481, 14398, 190074, 244315, 16600, 325287, 241333,
    130787, 97930, 139469, 280829, 259274, 285742, 16869, 30001, 15439, 206017, 268204, 311463,
    190232, 304531, 312993, 56428, 152814, 5098, 220446, 17712, 85533, 190640, 381688, 320237,
    133537, 118764, 407086, 225158, 339148, 429115, 342165, 59705, 423357, 343612, 69164, 380914,
    215865, 351327, 366476, 168144, 26308, 353697]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [48101, 315665, 37510, 26601, 9990, 48813, 269869, 43595, 10073, 78926, 239547, 94038, 10053,
    103063, 48508, 94228, 94223, 10091, 34745, 293762, 129689, 260271, 63175, 93986, 340521,
    107092, 111537, 52581, 27060, 267993, 94198, 268024, 53431, 480, 44637, 157951, 100847, 69862,
    42523, 397, 44556, 94014, 64491, 26849, 27124, 34671, 175717, 310711, 10731, 45869, 115404,
    260689, 43857, 111305, 70070, 293748, 42951, 205829, 124499, 10597, 129754, 222547, 138733,
    107105, 28048, 151066, 49127, 448, 94921, 260920, 235467, 129868, 108829, 157871, 34576,
    64153, 35882, 150636, 109464, 107124, 291477, 44566, 12112, 299112, 289969, 112049, 312825,
    289948, 126944, 112127, 157826, 104417, 35078, 300274, 48908, 53902, 109356, 68477, 196009,
    163881, 1638, 168474, 108383, 115833, 40548, 12035, 211095, 82252, 94997, 129967, 112497,
    49576, 101543, 52895, 79949, 108876, 286834, 266641, 1804, 280362, 243334, 112959, 222717,
    209452, 104793, 335555, 2973, 167302, 54475, 95466, 103488, 12287, 128638, 35062, 49872,
    49892, 43915, 27937, 35997, 94622, 1155, 11042, 79627, 64914, 95534, 205855, 1698, 208176,
    112368, 107306, 303975, 188269, 2322, 221089, 112618, 282399, 247847, 170145, 242011, 46791,
    2765, 44166, 169717, 291543, 164120, 103705, 164177, 170731, 66530, 291570, 239855, 372227,
    72219, 29942, 261963, 190068, 151689, 244315, 190390, 262039, 348682, 125868, 65138, 113174,
    300506, 164598, 116986, 144015, 16912, 180992, 260280, 197501, 82685, 148795, 117276, 85533,
    107565, 84233, 62017, 149376, 223512, 272089, 293949, 44019, 80081, 80561, 38103, 266477,
    44077, 43749, 68535, 1215, 36040, 79542, 28278, 127698, 220405, 293230, 96211, 112633, 97407,
    149151, 268126, 3850, 233611, 220510, 128790, 67407, 266994, 54448, 63245, 151497, 209560,
    30980, 96585, 152165, 73057, 124665, 63744, 292509, 67449, 250326, 117468, 137052, 226596,
    211934, 303242, 280473, 357155, 50649, 180850, 300445, 16481, 195847, 162158, 151637, 101981,
    378835, 229690, 153172, 312964, 329995, 129193, 261970, 212490, 190102, 143934, 244252,
    175933, 311628, 236826, 125852, 17949, 319381, 128916, 282697, 255905, 97930, 218024, 280829,
    73636, 259274, 285742, 152496, 218318, 322777, 65183, 65196, 4348, 15267, 30001, 15356, 46971,
    84839, 15439, 368312, 294614, 113264, 243945, 105069, 44902, 131023, 5572, 159492, 304531,
    312993, 30254, 83750, 132289, 313038, 152773, 315045, 282252, 4918, 311673, 85835, 282596,
    152945, 97153, 220446, 43305, 17712, 72730, 383034, 5263, 206211, 97281, 196713, 190705,
    250893, 273935, 419847, 351133, 381688, 419916, 56732, 428321, 313255, 235784, 177609, 319687,
    310674, 133537, 372691, 138013, 118764, 194582, 255446, 219069, 6850, 202738, 114261, 207306,
    354231, 76170, 173454, 237942, 120417, 22797, 240050, 428605, 394413, 416939, 343569, 315909,
    278523, 394840, 429115, 433799, 340505, 114540, 369988, 238312, 329865, 416636, 242637,
    342165, 155622, 432731, 194975, 343612, 41921, 174059, 69164, 121111, 59956, 391967, 207648,
    339311, 210403, 99861, 340617, 174500, 410547, 384271, 385847, 356485, 246560, 168189, 252312,
    403739, 92191, 216570, 384778, 235384, 146553, 210533, 346484, 333362, 185339]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [111274, 26586, 34322, 34395, 27138, 161228, 43849, 94062, 27168, 103034, 69803, 44580, 64061,
    39118, 100760, 11495, 319, 768, 97310, 357214, 104553, 115745, 52809, 95620, 49609, 49636,
    111847, 12162, 70647, 139906, 149117, 272054, 28764, 170685, 97408, 286934, 304029, 250156,
    208259, 149158, 17821, 348670, 72316, 159207, 84554, 16600, 200418, 311463, 301983, 147512,
    105184, 4981, 356706, 140577, 196689, 408744, 310665, 374234, 349036, 245093, 141406, 172110,
    307949, 416161, 359038, 126839]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [102994, 34497, 38771, 43562, 123048, 45185, 66776, 26689, 27257, 10491, 44580, 26627, 100663,
    226448, 103034, 314938, 272309, 79836, 27138, 27168, 28450, 195227, 186887, 80078, 10097,
    48513, 39118, 95509, 112182, 243576, 103360, 12304, 111847, 46703, 268096, 70483, 140068,
    310725, 1346, 217729, 35416, 158206, 52809, 63277, 70725, 101631, 139906, 104579, 104634,
    180570, 208895, 343372, 50060, 359703, 164109, 322567, 304019, 82354, 167352, 287379, 167147,
    316156, 130787, 4250, 18010, 118074, 188486, 273113, 181681, 200418, 408416, 291708, 164672,
    74015, 350921, 341422, 148055, 194593, 251449, 422577, 238387, 76922, 377741, 204363, 285236,
    307949, 265222, 416161]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [26586, 102994, 34497, 27052, 38771, 123048, 45185, 44580, 26689, 768, 78892, 27138, 103034,
    272309, 161228, 111563, 28450, 10097, 195227, 26925, 94062, 747, 39118, 111847, 298971,
    186591, 68497, 49609, 11495, 112182, 220753, 2278, 46703, 287448, 243576, 209162, 72316, 377,
    1346, 52809, 254492, 1181, 272054, 104579, 180570, 338082, 359703, 13113, 340883, 304029,
    250156, 348670, 287379, 188488, 200418, 206017, 311463, 291708, 147512, 164672, 103869,
    270835, 350921, 194593, 141406, 172110, 246137, 380914, 377741, 356397, 234507, 215865, 99885,
    307949, 265222, 359038]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [111274, 26586, 102994, 123048, 161228, 108705, 66776, 27168, 103034, 157882, 147136, 69803,
    100663, 44580, 39118, 243576, 103360, 94981, 287448, 96650, 52809, 49636, 111847, 70647,
    139906, 272050, 104579, 13462, 104626, 28764, 304019, 287379, 72316, 200418, 408416, 178338,
    311194, 291708, 312919, 105184, 356706, 140577, 331881, 422577, 141406, 172110, 307949,
    265222]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,7,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,5,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,7,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,5,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,3,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,3,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,1,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,3,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,1,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,1,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,7,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,5,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,7,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,5,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,3,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,3,7) (0,1,1) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,1,5) (0,1,1) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,3,5) (0,1,1) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,1,7) (0,1,1) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,1,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (5,2,5) (2,1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-1,-1) (0,1,1) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-3,-3) (0,1,1) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-1,-3) (0,1,1) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-3,-1) (0,1,1) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,-1,-1) (0,1,1) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-5,-5) (0,1,1) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-7,-7) (0,1,1) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-5,-7) (0,1,1) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-7,-5) (0,1,1) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,-3,-3) (0,1,1) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-1,-5) (0,1,1) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-3,-7) (0,1,1) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-1,-7) (0,1,1) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-3,-5) (0,1,1) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,-1,-3) (0,1,1) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-5,-1) (0,1,1) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-7,-3) (0,1,1) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-5,-3) (0,1,1) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-7,-1) (0,1,1) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,-3,-1) (0,1,1) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (5,2,5) (2,-1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,7,-1) (0,1,1) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,5,-3) (0,1,1) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,7,-3) (0,1,1) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,5,-1) (0,1,1) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,3,-1) (0,1,1) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,3,-5) (0,1,1) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,1,-7) (0,1,1) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,3,-7) (0,1,1) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,1,-5) (0,1,1) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,1,-3) (0,1,1) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,7,-5) (0,1,1) R10.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,5,-7) (0,1,1) R10.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,7,-7) (0,1,1) R10.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,5,-5) (0,1,1) R10.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,3,-3) (0,1,1) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,3,-1) (0,1,1) R10.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,1,-3) (0,1,1) R10.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,3,-3) (0,1,1) R10.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,1,-1) (0,1,1) R10.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,1,-1) (0,1,1) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (5,2,5) (2,1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-1,7) (0,1,1) R10.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-3,5) (0,1,1) R10.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-1,5) (0,1,1) R10.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-3,7) (0,1,1) R10.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,-1,3) (0,1,1) R10.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-5,3) (0,1,1) R10.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-7,1) (0,1,1) R10.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-5,1) (0,1,1) R10.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-7,3) (0,1,1) R10.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,-3,1) (0,1,1) R10.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-1,3) (0,1,1) R10.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-3,1) (0,1,1) R10.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-1,1) (0,1,1) R10.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-3,3) (0,1,1) R10.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,-1,1) (0,1,1) R10.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-5,7) (0,1,1) R10.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-7,5) (0,1,1) R10.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-5,5) (0,1,1) R10.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (5,2,5) (8,-7,7) (0,1,1) R10.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (5,2,5) (4,-3,3) (0,1,1) R10.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (5,2,5) (2,-1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,0,0) (0,1,1) R10.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (5,2,5) (1,0,0) (0,1,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo8.R10.PosX

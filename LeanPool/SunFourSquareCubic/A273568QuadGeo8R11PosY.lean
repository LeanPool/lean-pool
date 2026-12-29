/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R11Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R11.PosY
/-- Packed bitset 0 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask0 : Nat := sunMask% [
  "aaa2f22a22b22e22bf2f22b22a22b73b33bf3a22b22e23fafaf2b3ff33bfffffff2b72f2aaf2b22f23fa2a",
  "f2f2fffffffff2b26bf2b2ffffff3fb7ff6e66f72fa6b26a26f2aa3fb20ff0b60afcb0faf0b00af0b00bf0",
  "b5ffffff2af2b20af1bcfaf0b02af2bf3bffb24bffb08fffbf0af2f90affb0fffffffff0b0fbf0b8ffffff",
  "0ef4ff4ef4f50af0b16af2f0aafff0g144/0880b34cc4d40880908890984880f41b999198c8980881b8f8f",
  "8dg13/4fb09489a0d0f88af808f0f0fffffffff0b04990ffffffffaeb6ff4cc6d70881b24c8ff0aaaff2g1",
  "45/c8092f82091fffffffa32b2fc0094f911b1f844b0f865bff8f092f93f9ffb2fb2f91f95f8a090fffefc",
  "f82f90fffffffff9b9g13/c04fffcfcddf800f0f802d0f80f900f10f20814f2g12/081ffe5951fb4e54f60",
  "815faf8f2f30830ffffffff2d10f2c870f21913fbf9f1f3g11/ag12/1d35ff4f5ff7ffffff5832f289fff2",
  "eaaabafaf898888898ffffff888c9c9b999989889889c9b8f8f8d888a99fbbafba8d9c9888a8f88aaaf8f8",
  "a898fffffffff8b8f9989fffffff8f8cffcccddd8888b8ca8af8c98f9fa888ba88e89faabaff88ff9888f8",
  "dcb9999998889c99b9b9fcfa9898889fbbaffadddcdc98af98888afc88f899g10/b9cddedcffffff8c8fff",
  "ccccdd89f8b8c88adc8a8f9bffffff0801f80801d8082fd88801dc1d9fd90801dcfffffff8f1d80f01df3f",
  "2ffa0991d88f21dc2aa3fa0c23d8g12/5913d9fffffffc05ff4c55dd0901f8f803df880fd8f808f2fa10f1",
  "fffffff800f0f800f5fd31f5f800f2f801f8f8f0f2f820ffff6ff6f910f0f820f0fc0ff8f820g11/af8f91",
  "8f0fffffffc06fffc44f5fc00f4f802f0f80ff00800ff0800f0cccffc0800f02a22f6f999f9480ff0fffff",
  "ff9f0f05c44ffbfbffbg12/080ff80f62f0fffffffff0f0c910f8ffffff2c04ff4c54f50800f0c802f0880",
  "ff4f80a92ffffff4812904802b008029c5d5fd50802920c07f8f8f290aa22ffffffff899a98ffffff280ff",
  "8fc67d4fffffffff2b2f91290ffffff1c06ffecf6d52802b04802d0991f91fffffffe67f6ff7ff7fc54f4f",
  "c44d6fff5f7fc44f4fc45fcfff4d4ff54ffff6ff6fd54d4fc64d4fc46fffc74d5fffffffff6f4g13/c44ff",
  "fcc4ddfc44f4fc4ed4fc4ff54ff4924af492cefcfefaf492ffffff5bf5934afcb2ffffbafff4926af69f7b",
  "ffb24bff92dbf5934af6fa4af4f2fffffffff4b25bf69affffff6ef6g14/4af6f6eaffb22a2fbfaaaabf2a",
  "23bfffffff2a22bf7bf3bffb22bf2a23bffaf2bf2a23bf3f3fff2b3fbfea22bffb33ff2a22bg10/2bf6f32",
  "bfffffff2f2fff6e66ff2af2ffffffffaa3fbf485f9a0810b86a32ba48309808109c19559ff8d898fc11b8",
  "fdf5df0811bf3bffba2b32facc74dcg22/b8491098ffffff0c34ff4c54dd4c54fc4812d8f91fb9ffffff4f",
  "00f8ffffffff1ff00ff0f5ffffff0f00f22f01f8fff5ff1f21ff3f2ff20f10f1ffffff0f02fcff20f0ffff",
  "fffff6f44f10f0ffffff2f66ff5f44f50f02f4ff13f18f0fffc82bb24809904809904c09904c09b45959d1",
  "48099448f9b8f8f990f9999f7b2fb24b1990cf29984f0bfcf93991fffffffff9f44dddd4ffffff4f0dff6e",
  "6ff74d4df46a2bf6c88ff0g144/18329218109148109288109008f49419119fcedcdc2c15b8fbf19f48909",
  "f3b3fbf091191d931910f13fc083090g24/7f15ffffffff0910b24816d0881f919f999b9f9999ff99bfbf9",
  "999ffffff9fb9999f999fbfbbbbfff9999f999fbfbfbbg12/9ffbf9bfbbbbfffffffff9b9df9999ffffff9",
  "f9dffffdfdd9fd9f9df9bddbfbfbb1880925a809038809098f8ff1880941991911888905cc5fff8f090f88",
  "09f3bafb2199090f8bf941882f818a890fffffffff0b259ffb0ffffff1f84ff5cf4d55880b05892d8988f9",
  "ffc44d65d55d54c44d46cf4dffefff65dd5d54c44f44c45fcfcf4d44dc4df7f6ff6cddcdccc64d4ffffff4",
  "c65d4fffffffff4f44df4d4ffffff4c44ffccccddfc44f46f66ffec4fd41911f3f931f91911f19991ff19f",
  "1f51911f1fd11f11d11fdf9f3f33b37ffbfbff31935f99931f1f91ff91933f1g12/7f33f3ffffff1d15fff",
  "fffff19f1f5ffffff991ff1faf3f2fa22f2fa2af6fa22f2fa22f6fb33f3fbaafbfb3ffbfaf3f3fa22fffb7",
  "ffbfb32f2fa22fafa22fafaf2f2fffffffffaf2fbf2f2fffffffe27fffe66f7fb22f3fb33f7fa2ff688f8f",
  "a08faff4cfff408f8ff08fff5d9f9f90af8f008f9f8fafaf308fcff3bfff20ff8f089f8f019fff908f8f0f",
  "ffffffff8fff9f8f0ffffff2cfcfffffffff8f8f85ffbf188fff08800f2081ff00800f00820f02800f5191",
  "1f108f1f04c45fef8f0f00800ff3b2ff20910f88820f00816f82ea2f2g12/4f10ffffffff0c04ff4ef4f5f",
  "ffffff913f188fff8ffffff0824d20805f2888cffffffff99dddb0805dafffffffef4d2080fdfbb2ff2091",
  "cd28f34d26e67fe4824d2fffffffff4ff5f5dd7ffffff4c0cff4c44d7f804f2480ef2882fd2fa0ff2fe4fd",
  "4f82f9ff80f90f90f95f99f91f88fb8fc4ffcf8ff98fc0fdffbafb2fd5fd4f8ff90f90ffff82f90g10/b8f",
  "9fff4fffffffc0ffffdffd5f80fb0g12/"]

/-- Packed bitset 1 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask1 : Nat := sunMask% [
  "2a22b22a22b22a22bf2f22b22a22b63b33bf2a22b22a23bafaf2b2fb33bfffffff2b32b2aaf2b22f22fa2a",
  "f2b2fffffffff2b26bf2b2ffffff3f37ff6e66f72f22b26a22f2aa2fb20ff0b20af0b0faf0b00af0b00af0",
  "b4ffffff2af2b20af1b8faf0b02af2bf3bffb20bffb08fffbf0af2f80affb0fffffffff0b0fbf0b0ffffff",
  "0ef4ff4ef4f50af0b04af2f08affb0g144/0880924cc4d40880900880900880f41991918888980881b8f8f",
  "09g13/0f909088a090f882f808f0f0fffffffff0b04990ffffffff2ea6ff4cc4d50880b0488fd0aaafb2g1",
  "45/80092f80090fffffffa22b2f80094f91191f80090f801bff8f090f91f9ffb2fb2f91f90f82090fff6fc",
  "f82f90fffffffff9b9g13/c04fffcfcddf800b0f802d0f80f900f10f20810f2g12/081ff61911f34c54f60",
  "811faf8f0f20810ffffffff0910f28830f21913fbf9f1f3g11/2g12/1d15ff4f5ff7ffffff4812f288fff2",
  "aaaabaf8f898888898ffffff88889c9999998888988889b8f8f89888889fbbafba89989888a8f8888af8f8",
  "a898fffffffff8b8f9989fffffff8f8cffccccdd8888b8c88ad8888f9f88889a88889faaaabf88ff9888f8",
  "9c9999998888989999b9f8f89888889fbbafbacddcdc88af98888af888f898g10/b9cddcdcffffff8c8fff",
  "ccccdd88f8b8c88ad8888f98ffffff0801d80801d8080fd80801dc191fd90801d8fffffff8f1d80f01df3b",
  "2ffa0911d88f21d82a23fa0821d8g12/5911d9fffffffc05ff4c45dd0801f8f803df880fd8f800f2f800f0",
  "fffffff800f0f800f4f911f1f800f0f801f8f8f0f0f800ffff6ff6f910f0f820f0f80ff8f820g11/8f8f91",
  "0f0fffffffc04fffc44f5f800f0f802f0f80ff00800ff0800f0cccffc0800f02a22f6f999f9080ff0fffff",
  "ff8f0f04c44ffbbbffbg12/080ff80f20f0fffffffff0f04910f0ffffff0c04ff4c44f50800f04802f0880",
  "ff0f80292ffffff0802900802900802945d57d50802900803b8f8f2902a22bfffffff899a98ffffff080ff",
  "8fc66d4fffffffff2b0f91290ffffff0c06ff4cf6d50802b04802d0991f91fffffffe66f6ff77f7fc44d4f",
  "c44d4fdf5d5fc44d4fc45fcfff4d4ff44dfff6ff6fd54d4fc64d4fc46fffc64d4fffffffff4f4g13/c44ff",
  "fc44d5fc44f4fc46d4fc4fd44ff4924af492cefcdefaf492ffffff5bf5934af492ffffbafff4924af49f7b",
  "ffb24bff92dbf5934af6fa4af4f2fffffffff4b24bf492ffffff6ef6g14/4af6d2eaffb22a2fbfaaaabf2a",
  "22bfffffff2a22bf3bf3bffa22bf2a23bffaf2bf2a22bf3b3fbf2b3fbfaa22bffb33ff2a22bg10/2bf6b32",
  "bfffffff2e26ff6e66ff2af2bfffffffaa2fbf081f9a0810982a32ba08109808109c19119ff89898f811b8",
  "fdf5dd08109f3bffba2b32bacc74dcg22/b8491098ffffff0c14ff4c54dd4c54fc4812d8f91f99ffffff0f",
  "00f0ffffffff0ff00ff0f4ffffff0f00f00f01f8fff0ff0f00ff3f2ff20f10f0ffffff0f02f8ff20f0ffff",
  "fffff4f44f10f0ffffff2f26ff4f44f50f00f0ff13f18f0fff480992480990480990480990480994591991",
  "48099048f9b8f8f990f9199f7b2fb2491990cf29904f0bf8f93991fffffffff9b04d5dd4ffffff4f0dff6e",
  "6ff74c4df46a2bf2c80ff0g144/08109208109008109008109008f09419119fccdcdc0811b8f9f19f08109",
  "f3b3fbf0910909931910f12f8083090g24/1d15ffffffff0810b04812d0881f909f999b9f9999ff999f9f9",
  "999ffffff9f99999f999fbfbbbbfff9999f999fbfbfbbg12/9ffbf9bfbbbbfffffffff9b9df9999ffffff9",
  "f9dffdfdddd9f99b9df9bd9bfbfbb18809218809018809098f8ff1880941991911880905cc5fff8f090f88",
  "09f3bafb2199090f8af901882f818a090fffffffff0b059ff90ffffff1f84ff5cf4d51880b05882d0988f9",
  "ffc44d65d55d54c44d44cf4dffefff65d55d54c44d44c45fcfcf4d44c44df7f6ff6cddcdccc64d4ffffff4",
  "c64d4fffffffff4f44df4d4ffffff4c44ffccccddfc44f46e66ffcc4fd41911f3f911f11911f11911ff19f",
  "1f51911f1f911f11911f9f9f1f13b33ff3b3ff31911f19931f1f91ff91931f1g12/7b33f3ffffff1d15fff",
  "fffff19f1f1ffffff991ff1faf2f2fa22f2fa22f2fa22f2fa22f6fb33f3faaafafb3ffbfaf2f2fa22fffb3",
  "ff3fb32f2fa22f2fa22fafaf2f2fffffffff2f2fbf2f2fffffffe26fffe66f7fa22f2fb33f3fa2ff208f8f",
  "208f8ff4cfff408f8ff08fff499f9f908f8f008f9f8fafaf208f8ff3bfff20ff8f088f8f019fbf908f8f0f",
  "ffffffff8fff9f8f0ffffff0cfcfffffffff8f8f05ffbf188fff00800f2080ff00800f00800f00800f4191",
  "1f108f0f04c45fcf8f0f00800ff3b2ff20910f08820f00802f82a22f2g12/4f10ffffffff0c04ff4cf4f5f",
  "ffffff913f188fff0ffffff0804d20804d2888cdfffffff999ddb0804d2fffffff8f4d2080fdf3b2ff2091",
  "4d28f24d26e66fe0824d2fffffffff4ff5d55d7ffffff0c04ff4c44d7f804f24806d2880fd2f80ff2fc4fd",
  "4f80f9ff80f90f80f94f91f91f80f90fc4ffcf8ff90f80f9ffb2fb2fd5fd4f8ff90f80ffff82f90g10/b0f",
  "9fff0fffffffc0ffffdffd5f80fb0g12/"]

/-- Packed bitset 2 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask2 : Nat := sunMask% [
  "2aa2f22a22b22e22bf2f22b22a22b73b33bf3a22b22e23fafaf2b3ff33bfffffff2b72f2aaf2b22f23fa2a",
  "f2f2fffffffff2b26bf2b2ffffff3fb7ff6e66f72fa6b26a26f2aa3fb20ff0b60afcb0faf0b00af0b00bf0",
  "b5ffffff2af2b20af1bcfaf0b02af2bf3bffb24bffb08fffbf0af2f90affb0fffffffff0b0fbf0b8ffffff",
  "0ef4ff4ef4f50af0b16af2f0aafff0g144/0880b34cc4d40880900890984880f41b999198c8980881b8f8f",
  "8dg13/4fb09489a0d0f88af808f0f0fffffffff0b04990ffffffffaeb6ff4cc6d70881b24c8ff0aaaff2g1",
  "45/c8092f82091fffffffa32b2fc0094f911b1f844b0f865bff8f092f93f9ffb2fb2f91f95f8a090fffefc",
  "f82f90fffffffff9b9g13/c04fffcfcddf800f0f802d0f80f900f10f20814f2g12/081ffe5951fb4e54f60",
  "815faf8f2f30830ffffffff2d10f2c870f21913fbf9f1f3g11/ag12/1d35ff4f5ff7ffffff5832f289fff2",
  "eaaabafaf898888898ffffff888c9c9b999989889889c9b8f8f8d888a99fbbafba8d9c9888a8f88aaaf8f8",
  "a898fffffffff8b8f9989fffffff8f8cffcccddd8888b8ca8af8c98f9fa888ba88e89faabaff88ff9888f8",
  "dcb9999998889c99b9b9fcfa9898889fbbaffadddcdc98af98888afc88f899g10/b9cddedcffffff8c8fff",
  "ccccdd89f8b8c88adc8a8f9bffffff0801f80801d8082fd88801dc1d9fd90801dcfffffff8f1d80f01df3f",
  "2ffa0991d88f21dc2aa3fa0c23d8g12/5913d9fffffffc05ff4c55dd0901f8f803df880fd8f808f2fa10f1",
  "fffffff800f0f800f5fd31f5f800f2f801f8f8f0f2f820ffff6ff6f910f0f820f0fc0ff8f820g11/af8f91",
  "8f0fffffffc06fffc44f5fc00f4f802f0f80ff00800ff0800f0cccffc0800f02a22f6f999f9480ff0fffff",
  "ff9f0f05c44ffbfbffbg12/080ff80f62f0fffffffff0f0c910f8ffffff2c04ff4c54f50800f0c802f0880",
  "ff4f80a92ffffff4812904802b008029c5d5fd50802920c07f8f8f290aa22ffffffff899a98ffffff280ff",
  "8fc67d4fffffffff2b2f91290ffffff1c06ffecf6d52802b04802d0991f91fffffffe67f6ff7ff7fc54f4f",
  "c44d6fff5f7fc44f4fc45fcfff4d4ff54ffff6ff6fd54d4fc64d4fc46fffc74d5fffffffff6f4g13/c44ff",
  "fcc4ddfc44f4fc4ed4fc4ff54ff4924af492cefcfefaf492ffffff5bf5934afcb2ffffbafff4926af69f7b",
  "ffb24bff92dbf5934af6fa4af4f2fffffffff4b25bf69affffff6ef6g14/4af6f6eaffb22a2fbfaaaabf2a",
  "23bfffffff2a22bf7bf3bffb22bf2a23bffaf2bf2a23bf3f3fff2b3fbfea22bffb33ff2a22bg10/2bf6f32",
  "bfffffff2f2fff6e66ff2af2ffffffffaa3fbf485f9a0810b86a32ba48309808109c19559ff8d898fc11b8",
  "fdf5df0811bf3bffba2b32facc74dcg22/b8491098ffffff0c34ff4c54dd4c54fc4812d8f91fb9ffffff4f",
  "00f8ffffffff1ff00ff0f5ffffff0f00f22f01f8fff5ff1f21ff3f2ff20f10f1ffffff0f02fcff20f0ffff",
  "fffff6f44f10f0ffffff2f66ff5f44f50f02f4ff13f18f0fff482bb24809904809904c09904c09b45959d1",
  "48099448f9b8f8f990f9999f7b2fb24b1990cf29984f0bfcf93991fffffffff9f44dddd4ffffff4f0dff6e",
  "6ff74d4df46a2bf6c88ff0g144/18329218109148109208109008f49419119fcedcdc2c15b8fbf19f48909",
  "f3b3fbf091191d931910f13fc083090g24/7f15ffffffff0910b24816d0881f919f999b9f9999ff99bfbf9",
  "999ffffff9fb9999f999fbfbbbbfff9999f999fbfbfbbg12/9ffbf9bfbbbbfffffffff9b9df9999ffffff9",
  "f9dffffdfdd9fd9f9df9bddbfbfbb1880925a809038809098f8ff1880941991911888905cc5fff8f090f88",
  "09f3bafb2199090f8bf941882f818a890fffffffff0b259ffb0ffffff1f84ff5cf4d55880b05892d8988f9",
  "ffc44d65d55d54c44d46cf4dffefff65dd5d54c44f44c45fcfcf4d44dc4df7f6ff6cddcdccc64d4ffffff4",
  "c65d4fffffffff4f44df4d4ffffff4c44ffccccddfc44f46f66ffec4fd41911f3f931f91911f19991ff19f",
  "1f51911f1fd11f11d11fdf9f3f33b37ffbfbff31935f99931f1f91ff91933f1g12/7f33f3ffffff1d15fff",
  "fffff19f1f5ffffff991ff1faf3f2fa22f2fa2af6fa22f2fa22f6fb33f3fbaafbfb3ffbfaf3f3fa22fffb7",
  "ffbfb32f2fa22fafa22fafaf2f2fffffffffaf2fbf2f2fffffffe27fffe66f7fb22f3fb33f7fa2ff608f8f",
  "a08faff4cfff408f8ff08fff5d9f9f90af8f008f9f8fafaf308fcff3bfff20ff8f089f8f019fff908f8f0f",
  "ffffffff8fff9f8f0ffffff2cfcfffffffff8f8f85ffbf188fff00800f2081ff00800f00820f02800f5191",
  "1f108f1f04c45fef8f0f00800ff3b2ff20910f88820f00816f82ea2f2g12/4f10ffffffff0c04ff4ef4f5f",
  "ffffff913f188fff8ffffff0824d20805f2888cffffffff99dddb0805dafffffffef4d2080fdfbb2ff2091",
  "cd28f34d26e67fe4824d2fffffffff4ff5f5dd7ffffff4c0cff4c44d7f804f2480ef2882fd2fa0ff2fe4fd",
  "4f82f9ff80f90f90f95f99f91f88fb8fc4ffcf8ff98fc0fdffbafb2fd5fd4f8ff90f90ffff82f90g10/b8f",
  "9fff4fffffffc0ffffdffd5f80fb0g12/"]

/-- Packed bitset 3 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask3 : Nat := sunMask% [
  "fffffffbg12/bg15/bb7fbg32/bffbfff7g33/bfffffff7fffbfbg11/3fbfdffdg13/ddffffdg15/7g17/7",
  "bfffffffdfffbdg33/dbfffffffdfffffdff5fdfff7g165/df7ffffbfdfffffffcfadg12/bg25/cff7dffd",
  "b5dffdeg22/dg10/aff7fffff7fffffffffeg155/daf9ffbf6g13/bfffefffffffffbf7bbg28/bdfbbffff",
  "ffefdg31/d67fffdfffdf926fdffeg16/d77g16/bg11/77g14/bg19/7ffbfd77g32/bf77ffff7g10/9bfff",
  "fffffbfabebffbffffbffefbffffffbfbg28/eg10/afbfbffabffbg36/affeg16/befbfbbfbffcfcffb9fe",
  "g14/9ffeffffffffbbbfbg14/afebfffffffdffdfff9ffb9g25/dffdfffffffdcg10/99fcf9fcfefffbfff",
  "bfffffffdefffdffdfdffffffffeddg37/cffdddfffddfeg41/ddfddddfedfdfceffffdefddg151/d6fffd",
  "feffddfbff9efag51/eeeg22/dg10/efffffff7ffff82ff9fffffffbag155/67ffff7ffffffffdffecdfff",
  "ffffff7g18/6g15/cf5dffef6g33/cf4fffffdfdfef4fdfffffffdeffdcff4ffffffffdffcg38/eef6g20/",
  "eff6g21/bfffbffffffeff6g15/efefffbfffbba6fbfabfeffbf6g22/bffbg14/affbg14/e7fffff7g33/a",
  "f6fffff7g21/ef7fbfaf7ffffffefffff7fbg16/bg13/eff7ffffffffaf7fffff7g31/bfffffffaf76ffff",
  "f7ffff76g12/bbfffffffff6g26/bfb7g14/bff7ffffffffafb7fbffffffcfe6fdg30/afeeffdffffddff6",
  "g14/d8affffd7g12/ddbg13/bffbg14/bffbg16/df9cf6ffdg19/dfddfffffffff6dfffffffffd6ffdfaff",
  "fffbbffbg144/9ef6bfffb6ffffbfffbfbffbg31/bf7bfffffffffb5dfffffffdg38/7ffffffffdffcg14/",
  "dg14/dfffffddg82/ddfffffffdffdffffffddfffdfdg13/ee4dfffe6g11/dffffefdg40/7fdfcffddfffe",
  "g21/dg12/e5fffffffffce4fdfcfffffdefdg146/b3ffffb37ffff37fbffb7g17/7fbg29/bg32/bffbffff",
  "fffff7fffffffffbf7fffffffffbbg153/bbg16/8g12/bg16/aag10/8ffffffdg29/9fdffffffffacfefff",
  "ffffff8fcfffffffff9ffff88afffadbfff9fffff9fffffffag39/bffffff8ffffccg34/cceg16/9g298/"]

/-- Packed bitset 4 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask4 : Nat := sunMask% [
  "g20/bg55/bfff7g47/bg11/3fbffffdg13/dfffffdg47/dg33/dg17/dg171/df7ffffffdfffffffdffdg38",
  "/dfffdffdf5dffdg37/7fffff7g166/ef9ffbg15/bg46/bdg43/deffffdfffdffeg22/d7g29/7g15/bg19/",
  "7ffbg38/7fffff7g10/bbffffffffbffbebffbffffbffefbffffffbg30/eg17/abg42/eg16/bffffbbfbff",
  "ffcffbffeg26/bg29/dffdffffffbdg28/dg22/cf9g11/bfffffffdefffdffdfdfffffffffdg38/cffdfff",
  "fffffeg49/edfdfdfffffdefdg152/d6fffdfffffffbg57/eeeg46/82g10/bag155/67g13/dg51/7dffff7",
  "g35/7fffffffdfff7fdffffffffefffcff4ffffffffdffcg38/eef6g23/7g35/6g21/bffffff6ffffffeg2",
  "7/bffbg14/bffbg14/e7fffff7g35/7fffff7g23/7fbfbf7ffffffeg24/bg16/7ffffffffaf7g37/bfffff",
  "ffff76g64/b7g14/bff7ffffffffafb7fbffffffdff7fdg32/efffdffffdfff6g14/dfaffffd7g12/dg15/",
  "bffbg14/bg19/dffdf7ffdg19/dfddfffffffff6dfffffffffd6ffdfbg154/9ff6ffffb6ffffffffbfbffb",
  "g31/bf7g10/bfffffffffdg38/7g11/cg14/dg14/dfffffdg83/dg18/dffffdg309/bf7fffff7fbg21/7fb",
  "g75/7fffffffffbf7fffffffffbg154/bbg16/9g12/bg16/eeg10/8ffffffdg29/9fdfffffffffeg11/8fc",
  "fffffffff9g10/eg11/9g47/bffffff8ffffcdg35/dg17/9g298/"]

/-- Packed bitset 5 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask5 : Nat := sunMask% [
  "fffffffbg12/bg15/bbg35/bffbg37/bfffffff7fffffbg11/3fbffffdg13/dfffffdg34/bg12/dg34/bg1",
  "6/dg180/dfffffffdg15/bg25/dfffdffdf7dffdg23/dg10/bff7fffff7g168/9ffbg15/bg13/bffbbg28/",
  "bdg43/df7fffdfffdfbf7g52/7g15/bg19/7fffff7g33/bf7fffff7g10/bbg11/bebffbffffbffefbfffff",
  "fbg30/eg17/bbg39/affeg16/bffffbbfbfffffffb9g16/bg11/bbbg16/afebfffffffdffdfff9ffbdg25/",
  "dffdfffffffdg12/9fcfbfdfffffbfffbfffffffdffffdffdfdg48/dg11/eg49/edfffdfffffdefdg152/d",
  "ffffdffffdffbff9g54/eeeg41/7ffff82ffbfffffffbag170/dg33/6g17/7dffffeg35/efffffffdg14/e",
  "g15/dffcg38/eefeg20/effeg32/effeg21/bfffbffffbfabffffbg24/bffbg14/affbg15/7fffff7g33/b",
  "f7g31/bfbffffffffefffffffbg16/bg16/7ffffffffbf7fffff7g31/bfffffffaf7eg10/76g12/bbg38/b",
  "7g14/bff7ffffffffbfbffbffffffcfe6fdg30/afeeffdffffdfff6g16/ag34/bffbg14/bg22/ef6g35/6g",
  "11/6ffffbg154/bffeg51/bf7g59/7g11/eg160/ecg17/dg49/dfcfffdg38/eg12/5fffdfffffdeg154/bf",
  "ffffff7fbfff7g17/7fbg29/bg45/7g11/7fffffffffbg154/bg17/9g12/bg16/eg11/9ffffffdg29/9g10",
  "/aefefffffffff8fcfffffffff9g22/bg47/bffffff8ffffedg35/dg17/9g298/"]

/-- Packed bitset 6 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask6 : Nat := sunMask% [
  "g20/bg15/bbg35/bffbg51/bg11/bfbffffdg13/dfffffdg34/bg11/bdg33/dbg221/bg25/cfffdfffffff",
  "fdg23/dg185/def9g18/bfffeg42/bdg43/deffffdfffdf9eeg40/bg27/bg88/bfabebfffffffbffefbfff",
  "fffbfbg28/eg17/bbffbg39/eg16/bffbffbfbg153/efffdffdfdffffffffeddg37/cffffdffffffeg41/d",
  "dfdddfffdfffdffffffefddg152/efffdfefffffbfffefag51/eeeg22/dg23/8ag11/ag155/eg14/dffecd",
  "g52/eg35/cfffffffdfffcg10/effdcg11/dg41/eeg22/eg24/bg39/bfaffbfffffffbfeg22/bffbg14/bf",
  "fbg14/eg74/bfbffffffffeg24/bg25/ag39/bg10/eg64/bg15/bg11/afbffbffffffdffefdg32/eeffdff",
  "ffdfffeg14/d8ag18/ddbg13/bffbg14/bffbg44/dfddfffffffffedfffffffffdeffffbg154/9efeg51/b",
  "g13/dg59/cg159/efcg17/dg49/dfeg55/dfffdg155/bbg11/bffbffbg20/bg62/bg35/bg153/bg17/8g12",
  "/bg16/abg10/8g36/9fdfffffffffeg11/8fcg20/afbfffffffffbfffffffbg39/bffffffaffffeeg36/eg",
  "16/bg298/"]

/-- Packed bitset 7 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask7 : Nat := sunMask% [
  "g20/bg16/bg35/bffbg51/bg13/bfdffdg13/ddffffdg42/dffffdg33/dg14/dg237/dffffffffdg53/eg1",
  "55/daf9g18/bg46/bdfbbffffffffdg31/deffffdfffdfdaffdffeg63/bg22/bg65/bfabebfffffffbffef",
  "bffffffbg30/eg17/ebffbg39/eg16/befbfbbfbffffdffbg29/bg21/bfffffffdffdffffffbg29/dg19/b",
  "ffdf9g20/efffdffdfdffffffffeddg37/cffddfffffffeg49/edfdfdfffffdefdg157/dfffffdfffffeg1",
  "02/8bg10/bbg155/eg14/dffefdg44/efffffeg35/cfffffffffdfefffdffffffffefffcffdffffffffdff",
  "dg87/bg29/efffffbfffffafffffffeg27/bffbg14/bffbg14/eg42/eg27/efffbfaffffffffeg24/bg13/",
  "eg11/ag39/bg10/eg35/eg26/bfbg15/bg11/afbffbffffffdffefdg32/eeffdffffddffeg15/aag19/dbg",
  "13/bffbg14/bffbg44/dfddfffffffffedfffffffffdeffdfag154/befebfffbeg58/bddg55/dffcg14/dg",
  "14/dfffffdg83/dg18/dffffdg304/bg17/bg20/bg62/bg22/bg11/bbg291/aaafffafbfffbfffffbg47/b",
  "ffffffaffffeeg35/eeg16/bg298/"]

/-- Packed bitset 8 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask8 : Nat := sunMask% [
  "ffffffeaffbfffffffffaafeefaag14/afebfffffbbg16/bfffafabeefeg26/effffffffbg11/aeffffeef",
  "effbfbefffffffbffbffffbfdfbfbbdg27/bbffffbbffffffffbfffdg31/bfbbdg17/dfffffffbfffdg150",
  "/9fbbbfceffdffffeffdffedfcfabg14/dfeg21/dfffdffdfedffdaeg21/dbfffffffffafbeffddffdffff",
  "ffffdefffffag151/9af9ff9g10/afafffafeg31/bffbff9ff9dfdfefcg37/dfffffdffddfffbfffffad8g",
  "12/dg17/bfbg15/dffffffdfbfbbbfbg15/dffffddbbfbg30/9fbfffdg12/9bbfffffffbffaabffbffbfaf",
  "eaffffffffafaefeg12/efeffffffffeaafbbffbffbffffffffabafaffbbg32/afaeg10/abffffaafaffaf",
  "bfefffffa8ff9fffffffbaff99bffafcg12/bbbbbffffffffafabffbfffffdfffdf9bfb9g25/dffdcfffff",
  "fefbffffdffddfffafffdbadfffbffbffffffccffffcffffdffffffefeffeg19/dffdcg12/dffffdffffff",
  "feeffeg19/dffddfffffffcefffddffdddfeffffdefdfffefdcg150/98g10/9abffaafbg28/eg22/eeg23/",
  "dfffcffffffafffffddfffddfffffffbff9ffbfffffaebbg14/aebag18/afafffffffffaffeffffffffbfb",
  "fbbffffffefaffag20/bfbbffffffbg13/eeffffaffeffbffbg23/cffeefeg21/eddfffeg17/edffffeg34",
  "/eefffffffdfffefffffffdffeffdffffffceffffcffeg30/bfffffffeafebffbffbg11/9fcefffeg30/ee",
  "feg17/efffffffaffffbfaaffbfafebg26/abebbffffefffafbbg11/bffbfabffffbg32/bg27/bfefffbfb",
  "fffffeffffbffffbbg22/bg11/bfffffffbg39/bfffffffag27/bbg20/bff98g17/bfabffffffffbffbfff",
  "fffffbfbbfbffffffcfaafcg20/bbfdffffffafeefffffffddfffffffbbfbffafffffabbeeg13/bbbg19/e",
  "ffffffffbbefbfbbfffffbffbbbfffffbbfffbg26/effffffffag11/effffbebfeffbffeg144/9ffafa9ef",
  "fffeffafbg24/bffffffffbffeafafffbffffdffbf9fffffffffbg44/dffag13/9g146/eefefeg18/eefdg",
  "19/dfefcg17/dfcfffcfffffcg23/cffffffffeffffdfffdffeefffdffffffeg149/bbfbfbffffbfbbfbbb",
  "bbffbffbg23/bg14/bffffbfffbfbg27/bffffffffbfbg23/bffbg144/8ffaff9fffffcg11/8g17/9bfbff",
  "fffbffeffefffbffff9ffffffdffffdg24/9fbffffffffaefeg11/ag29/bff9afaffffaag14/efeffffffa",
  "g14/ddfffff8baffcdfeg33/daeffdg12/9bbg296/"]

/-- Packed bitset 9 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask9 : Nat := sunMask% [
  "fffffffbg12/bg21/bg30/bg54/bg32/dfffffdg34/bg12/dg34/bdg17/dg180/dfffffdfbg39/dfffdfff",
  "ffdfffeg23/bfffffffffafbg23/ag151/9bf9g15/bg46/bdfdg41/dfffffdffddg44/bg22/dfffbbg24/d",
  "g34/bfbg16/9bg11/bebffbffffbffeffffffffbfbg15/eg12/eg17/abeg38/afbeg22/bfbfffffffb9g16",
  "/bffffdg12/bfbfbffffffffaffbg12/df9bfbdg25/dffddffffffffbg12/efffdfffffffffbfffffffdff",
  "fffffffdg34/ddg17/dfffffffeg41/dfffdffeffffdffffffefdg152/dg12/bffbffbg51/eeg60/bg170/",
  "dg27/eddfffeg17/edffffeg35/efffffffdg14/eg15/dffeg38/eefeg20/eg35/effeg25/bffffbfabfff",
  "fffeg27/efeffffffefffaffbg16/eg38/bg33/bg18/bg22/bg59/bfffffffeg27/bbg44/afffffffffbg2",
  "3/cfeefdg23/dffffffafeefffffffdg20/ag39/efffffffffbffbffbg57/ag16/bffffffbg147/bffefbb",
  "g10/bg36/eafeg85/bg146/eeg67/dfcfffdg29/dffffffffeg16/dffffffeg152/bfbfffffffffbg53/bg",
  "71/bg144/8fffffbg17/9g29/eg11/9ffffffdg29/9g10/aefeg11/eg32/9fffffffbg15/efeg28/8feffd",
  "dg35/daeg15/9g298/"]

/-- Packed bitset 10 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask10 : Nat := sunMask% [
  "g20/effeg18/afeg62/eg20/ag22/bffbffffffdfffffdg27/bfffffbfffffffffbfffdg31/bffbdg17/dg",
  "162/9fbbbg10/eg10/bg17/eg25/dg10/eg22/bfffffffffbfbg181/dg12/efffbg39/bffbdfffeg48/ddf",
  "ffbfffffbg32/bfbg22/dfbfbbbfbg15/dfffffdfbfbg30/9fbg16/9bbg10/bbbffbffbfbffeffffffffbf",
  "bg15/eg11/aafbffffffbfffffffffbafbg36/afbeg32/bbg16/bffbfdg12/bfbbbffffffffafbfffbffff",
  "fdfffdf9fffdg28/ddffffffffbffffdffddfffafffdbbg15/efffffffffdg53/dg11/eg19/dffddffffff",
  "ffeffffdfffdffeffffdg160/bag16/bfbg28/eg22/eeg23/dfffdg38/bfbg37/ag11/affeg12/bg43/bg1",
  "9/bg32/cg27/efdg21/edffffeg35/efffffffdg166/bffaffbfffeg27/abebbffffefffafbg15/bfabfff",
  "fbg32/bg143/eg52/dg18/bfebffffffffbffbg20/effafeg23/dffffffafeeffffffffdg19/bbbg37/eff",
  "fffffffbffbfbffffffbffffbffffffbg39/ag16/bg157/bffbg10/bg33/bffeafafffbfffffffbfbfffff",
  "ffffbg47/bg229/dfdfffdg43/dfffdfffffffdg157/bfbfbfffffffffbfffffffffbg23/bg19/bg219/bf",
  "fbfffffdg11/9g26/bfffffffffbg11/dffffdg24/9g10/bffeg11/ag33/effffffbbg14/eg24/dfffff8f",
  "affddg35/daeg15/9bg297/"]

/-- Packed bitset 11 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask11 : Nat := sunMask% [
  "g20/bfffefag15/efeg83/bfffffeg16/bfffffffffdfbfffdg27/bg15/bg35/bfbbdg17/dg162/dfbbbg1",
  "0/effffffdfffbg17/eg31/dffffeg22/bg11/bg176/bfdg15/bfffag39/bffbffffffdg37/dfffffdffdd",
  "fffbfffffadbg12/dg19/bg22/dfbfbfbfbg15/dfffffdfbfbg30/dfbfffdg12/9bbg10/bbbffbffffefea",
  "g10/bg28/eg18/bafbg36/efag11/ag165/dcffffcffffdffffffeg24/dfffdg25/eg23/dffddg12/ddfff",
  "dfffffffdeg159/d8g11/bbffbefbg51/eeg23/dfffdg18/dg10/bffffffffbfbg37/eg14/eg71/effffag",
  "32/dffeeg23/efdg21/edffffeg43/dfffeg162/bffaffffefebg26/ebebbffffefffffbbg11/bffbfabff",
  "ffbg74/eg154/9cg19/ebg35/ag23/bfdffffffeg10/ddffffffffbfbffffffffbbbfeg13/bg21/eg12/bf",
  "bbfffffffffbbfffffbbg39/ag16/beg158/bg11/bg37/bg15/bg245/dg19/dfffdg19/dfffdg55/dg159/",
  "bfbfffffffbfbfbfffffffbg23/bg19/bfffbfbg27/bg185/bg39/bfbfffffbfffffeg15/dg29/9g25/ag3",
  "3/bffffffaag14/efeg28/9bfffddg36/ag16/9bg297/"]

/-- Packed bitset 12 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask12 : Nat := sunMask% [
  "fffffffbg12/bg21/bg30/bffbg51/bg11/bfbg18/dfffffdg34/bg47/bdg17/dg184/dg19/dg30/dffdff",
  "dg23/dg10/bg177/9bfdg15/bfffeg42/bffdg41/dfffffdfffdg44/bg22/dfffbbg24/dg34/bg18/9bfff",
  "fffffbffbebffbffffbffeffffffffbfbg28/eg18/befbg36/ag19/bffbffbfbg152/dffffdffffdffffff",
  "efeg26/dg25/eg23/dffddg12/ddffddfffffffdg161/dg12/bffbefbg51/eeg23/dg10/eg31/ag20/bg18",
  "/afafffffffffag25/eg23/bfbbffffffbg13/efffffbg32/dffeeg23/efdg21/edffffeg43/dfffeg10/e",
  "ffdg12/dffeg38/eefeg20/eg35/eg33/bffbffffbfeg27/ebefbffffeffffffbg16/eg38/bg197/8g19/a",
  "fffffffffbg11/bfbffbffffffffeefdg23/dffffffafeffffffffddg13/bfffffafffeg35/eg12/bffbg5",
  "7/eg16/bffffffbg147/9ffefbbg47/eafeg71/eg13/9g173/dg43/cfffdg55/dg156/bffbfbffffbfbffb",
  "ffbfffbg41/bffffbg42/bg25/bffbg217/dg29/9g11/eg13/eg40/aeg14/efeffffffeg21/afeffeffeg3",
  "4/eg16/bg298/"]

/-- Packed bitset 13 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask13 : Nat := sunMask% [
  "bbbffbbfbg11/affbafafffbbbfbfffffffaeaffffbfffbg13/bfffbfaffbbffaffbaafffbg12/eg17/eee",
  "fffbfbfffeaaffbffbfbbffffbf9ffff9fffffdfafff9fffffdg12/9afbbffafbfdg13/bffbbffffbfdbfb",
  "f99bffb9g13/bfbbbfffffffeffffdefffd9ffbfffefffffffff9g144/99ffbfcfffffeffbfffcffdg19/d",
  "eg29/9fbdff8fffff8fbg14/ebfbg20/9ffbbg158/dff9bfffffdfffffffafefbfffaddfdfbf9g31/bffbf",
  "fceffdfffffff9ff99g25/dcffffcffddffcaffffcadbffcfd9ffdffbcf9ffbg12/efbffff9fbfbg13/9fb",
  "fb89fag20/d99bfbfbfbfbg30/cg11/d9bbfbfffffbfbbfbffffffbafaaffffffffbfbfffbbbbbbffffffa",
  "fefbffffefffeg10/bffebfffaafbeaaffffaaabbg13/bfabfffffffffefffefffffbfag11/afbg151/afa",
  "fffaffbfffaafffeg29/affbffffffffbfbfffffffffeaabffaeabg15/bbbfffffffffeefffeefffffffbf",
  "ffaag10/bbffbg13/eaefbffaafffffbfffffffffaabfffbfbfbfafafffffffffbbbfbfaaffbfeaffbfaae",
  "g16/bafffffffffeeg11/aaffffaafbffaffbdb9fff8f9ffbcfdffff89ffbafbg22/9fffbdg23/c89ffbag",
  "17/eg17/ccdfff9f9fffccdffbfffffffb9f9bffffffef9ffffffff9ff9fddffffdfffffffeedffffafff9",
  "aag23/b9ff9feffddg13/bbfbbffffffffdfffeeffddbfdfbffb9fdfff9fd9ffffffffeg17/cedg15/cfff",
  "fffefdg19/ceeddfccefffffefdg25/cffffffcfddffcefffefedfffcffdffffffeffffbcg17/dg22/beag",
  "11/bfffbfffffbfffffffafffbg13/bg41/bffbfffffffafebffffffffafeffffbffbfffffffaaebbffefe",
  "ffaffbbfffffffbbffbffaeabffbfbffaaeag14/effebg13/eeeg19/bfffffbbefbffbefbafffabefbffba",
  "ffbbffbffffffffebbbfffffffeeg10/bbbafffefeg27/bbbfffffffffefffffefffffffeg20/cf8ff9fff",
  "fffffbff98ffafdg12/afabffffffff9g11/bfbafbffffffff8afdffeff9g12/effeg10/effffffffd9f9a",
  "ffff9bfbff8fffd9bfbbcf8ff9fffffffc8fd9ff8bfdf9ffdbffffffcafbbff8fbf9f9fbbffffffffbbbbb",
  "ffebbg39/cfffeeffffdfcfffeaafffff8ff9g144/99ffdb9ffffbcffafffffedbfffffff9fbdg14/bfbff",
  "ebfaffffffffbbfbfff9ffd9fffbff89faf9g36/dffeffc9ffdbffffd9g152/9ff9bf9ffdffffff9f9ffdb",
  "fbffbfffffffedffff8fff9f8ffbfffffffbbbfbbfcbfbdd89fff99bfb9g16/bbffffffffdg11/9fbff8ff",
  "fbffdg148/99ffbfffff99f9bfdf99fff9ffbffbbbbfbffffffdffffff9fbffbbg10/bbfffbffbbf9fffff",
  "fd9bff9g14/bbg10/dfffffffffdg13/9ff9fffffbfffffbfffefffffefbfffefffffffbg17/bg21/efbff",
  "fefbfffffbg15/efbg186/afbffbfffffffafefbffaaffbbbbfbffffffeeeffffafafbbbfbffffffffbbbb",
  "fbfaaffbeafefbaeaeg14/efbafffffffffeefffeeg11/bfffbg12/8ffffbaffffff8g10/9bfffbg15/efb",
  "88g11/bfffbfffefbeeg35/cffffccfffffffeffddfffffffffbg144/"]

/-- Packed bitset 14 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask14 : Nat := sunMask% [
  "g20/bffbffbg15/bfbg26/bfbffbbg48/bfbg11/bfbbg17/dfffffdg79/bffbg18/dg168/dg35/dg36/dg2",
  "09/dff9g18/bfffeg42/bg44/deffffdfffdffeeffffeefbg14/bg17/bg27/bg24/dg63/bfbbfbfffffffa",
  "fbeffffffffbfbg15/afffbffffffffeg10/bfffbfffbefbg62/bfbg153/efffeg11/eg53/efeg52/eeg15",
  "9/dfffffcfffffffbfffefbg93/ddffffffbg17/bfbg18/bg18/eg11/ag49/bffbg26/bg17/eg17/eedg46",
  "/efffffeg43/dfffeg10/effdffffffefffffcg132/bffbfffffffafeg27/ebefbg11/bg11/bffefeg74/e",
  "fffffeg155/8g19/afffffffffbg11/bfbffbffffffffeefdg32/effffffffddfffffffbffbffafffd9bff",
  "fcfeg13/dbg18/cg12/bffbg57/eg11/effffbafffffbffbg144/9fffff9fffffeg41/ebfeg68/dffeg13/",
  "9g152/bg17/bg41/bfbffebffffcg26/bg21/bffffcg155/9bg17/bfff9g17/dg23/bffffbg54/dg13/bff",
  "bg15/efffffffbg51/efbfffeg25/bg186/afbg14/bffaeg14/efeg28/abffbeefeg33/eeg16/bfffbg294",
  "/"]

/-- Packed bitset 15 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask15 : Nat := sunMask% [
  "g20/bfffefag15/efeg28/affbg51/bfffffeg26/dfbfffdfffffdg13/bfbbffffbg15/bg13/bg21/bfbbg",
  "18/dg162/ddffbfcg15/dg50/dfbdffdg25/bg183/dfffbg13/bfffbfffag39/bffbffffffdg37/dfffffd",
  "ffddfffbfffffadbffffddfffffbdfbg17/bg22/dfbfbfbfbg20/ddfbfbg36/dg12/9bbfbfffffffbffbff",
  "fffffefeag39/eg19/afbg25/bfbbfffffffffeg11/eg11/efbg151/efafffeffbffffffffeg32/bg10/bg",
  "10/efbg21/bbbfffffffffeg13/bfffbag159/dfbg10/bbffbeg24/dg28/ccg40/ddffffdg10/bffffffff",
  "bfbfffffffeg10/bg18/eg10/beg49/bfbbg26/bfffffbffbffffffffeg17/eeg23/efdg21/eddg46/dfff",
  "eeg10/effdg145/bffbfffffffefebg26/eafbbg10/bbg11/bffbfabffffbg74/eg154/9cg17/efebg23/b",
  "fbfffffffffag43/ddffffffffbfbffeffffbbfbbffbg11/bffbg19/bfbbffffbfbfbffbffffffffbbbfbf",
  "ffbbg56/bbfffffbffbg145/bfffbdfffffeg41/ebg70/dg16/9g173/dg19/dfffdg19/dfffdfdg53/dg15",
  "5/9bffbffffffdfbbfffbbfffdffbg14/dffffffdfbg15/bfffbffbbfbg27/bg20/dg13/bffbg294/eg12/",
  "bffffffaag14/eeeffffffag21/bbg41/eg16/bg16/dfffffeg38/effeg20/eg44/dffffffffeg158/"]

/-- Packed bitset 16 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask16 : Nat := sunMask% [
  "g42/eg89/eg28/dfffffdg29/dg35/dg198/ddg17/eg23/eg35/dfffffcg40/dg165/dg14/efefffffedg5",
  "9/ddg31/eg13/edfffffffffdg46/dffffdg23/ddg76/efeeg39/eg18/eefffffffffefeg28/eg11/eg11/",
  "eg310/eefffffeg16/eg11/eg17/eeg10/eeg28/eeg11/eg11/efffdfdg16/ddfffeg24/dffffdg23/ddg4",
  "0/dcdfffffffffccg22/eg29/efdfffffffffeg28/dffffddg26/dfffffffdg15/dfddffffffffeg17/cfd",
  "g15/dffffffefdg20/eeg13/dg34/dfffcefffffeffffcg159/efeg39/eg19/eefffffffffeeg35/eg33/e",
  "ffefffefefffffeg15/eg11/eg17/efeg39/eg13/eg22/cg14/dcffeg14/eg38/effffeg39/dg13/cg345/",
  "eg71/dfffffefffdfffffddg152/dg17/dg17/dffffdg28/ddg36/dg11/dffffdffffffdg148/dg18/dfff",
  "dg17/dffffffdg34/ddg40/dg13/dg18/efffffefffffeg47/efffffeg362/effffffdg31/effceg19/eg3",
  "9/cffffdcfffffffeffddg154/"]

/-- Packed bitset 17 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask17 : Nat := sunMask% [
  "g161/dfffffdg18/dg77/dffffddg203/deg35/eg212/dffffffdg61/eg42/effffffffdffeeffffeeg39/",
  "dg22/eg24/dg76/efeeg26/eg12/eg19/effeeeg35/eg11/eg11/eg334/eg11/eg59/eg28/dg11/cg11/eg",
  "95/ddg10/eg34/dffffdfffffdfffffffeeg10/eeg27/dg41/dg16/ddffffffffeg17/efdg44/efeg39/cf",
  "fffffffdg15/eg15/cg143/efeg27/efefffffffffeg20/eg80/eg41/eg97/effdg12/cg17/efeg36/efdg",
  "32/effffffffddffeg10/efffddfffffffffdg19/dffdfffffffdg100/dg156/cg21/dg91/dfffffefffdf",
  "ffffddg168/dg53/ddg53/dg155/dg22/dg17/dg83/dg461/eg41/eg20/effeg41/dffffffffeffdg155/"]

/-- Packed bitset 18 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask18 : Nat := sunMask% [
  "bbbfffbfbg15/bfbfffbfbfbfbbffbfbfbg26/bfbffbbg25/bffbbg18/bfbffbfbbffbffffbb9ffdbf9g10",
  "/ddffffd9ffdffffffffbbffbbg12/bbffbg11/bbffffbg22/df9fbffbbg12/dffffd9bfdg164/cfffffde",
  "g16/dfffdffdff9fcdg22/eg12/eg53/eg155/caf9ffffeg31/df9ffbg21/bfbffbbffbfffefdg31/defff",
  "fdfdfdffacfdffaffbg12/eg17/efbffffffffbffffffa9bffbffffffeg11/bfbg32/bg37/bfffbeabebff",
  "fffffaebeffffffffbfbfffbfbfbbbbbfbbafffbbfffffffeg10/afffbffebefbfefeg51/abefbfbbfbg15",
  "3/afff8efdfdffffff8faddfffffffbfbfddg12/afefffffffffafbffbffffffefeg34/cffffddfdddfdfd",
  "f9fcaffffcefddfcbfffffbg28/dbffff9bff9fffffffag23/eg21/bfbbffbfffffffcg12/bffdffbffffb",
  "bff9ffffffdfffffceffffdfffffefbg10/dg65/bbg10/effffddfffff8bg10/affffffff9fffffffdffff",
  "fdffffddfffdfdfffdfbdfffbcffffdffffffabg23/cfffdg16/bbfbfffbg17/dadfff9f9g18/eg12/dfdf",
  "fecdffffffffdg35/efefffeeeg19/dg13/cfffffffdddfefefdfdffffffeffdcffdffcfffffcefdfffffd",
  "ffffffffdg35/effffbg27/dfbfbg29/efffffafffbfaefbfffeeffafefffffffffbfffffffffbffbffbfe",
  "befbfffffffbbefbg11/bffefeg24/bg15/eg22/bffffefffbfafbfffefbeg10/beffffffbfffffbbffbfb",
  "bffffffag11/afbffffffeg24/bbffbfbg27/befbg12/dffeg26/bfbfffffaffbffffffbfefffffffffafb",
  "ffbfffffffffefdg17/dg14/efffdffffdcffefdffbffbffafffd8afffdfffffdfbdfdffffdfefafffdfff",
  "dff9bf9fcdfffdfffffffbffbfffffffffbfbbffbg26/dg14/efffffffffedeffdfaaffffabff9g144/bef",
  "eff9fbeffcebdffdffffffffeff9fffffffffddfffffdg18/afbffffbbffbfffffdg42/cffcfffefefffbb",
  "fd9dfbf9f9fbfffffbdfffffdfdffffffdfffdfbfbfffbfffbg11/bg40/db9ffffbbg16/dd9ffdf9g12/9a",
  "bcffffbeg14/9fbfff9fbfffb9bffffdg22/bfbffffabfffdcfeg21/bg23/8bffffcfefff8bg148/9bdg23",
  "/dfffffffffdfff9g26/bffbfbbffbfdfffdg20/bg10/dg13/dfdfffffff9bffdg720/"]

/-- Packed bitset 19 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask19 : Nat := sunMask% [
  "ffbg21/bfbfffffffffbbffbg32/bffbg29/bg21/bg13/bfdffdg13/ddffffdg96/dffffdfffdg192/dg44",
  "/eg53/eg155/dbf9g68/bbffffffffdg31/dfffffdfffdffbffdg36/eg29/eg46/bg41/bffbebfffffffaf",
  "feffffffffbfbg28/eg17/ebffbfffeg52/befbffbfbg153/efffdffdfdffffffffeddg37/eg11/eg41/dd",
  "fdddfffdfdfdffffffefddg156/cfffffdfffffefbg100/8bg167/eg12/dfdffefdg44/efffffeg35/cfff",
  "ffffffdfefffdffffffffefffcffdffffffffcffdg87/bg29/eg11/aefffffeeg27/bg17/bg17/eg42/eg2",
  "7/efffbfafbfffeg13/bg13/bg13/ag11/eg37/bfbg27/bffbg15/eg26/bfbg15/bg11/eg14/efdg32/eff",
  "fdffffddffeg10/bffffeag35/bfbg17/bg15/bg41/eg10/deffdfeag153/befeffffbeffeg70/dg42/dff",
  "cg14/dfbfbfbfbffffffdfffffdg16/bg68/bg16/dd9ffdg303/9bg24/dg13/bg62/bg10/dg13/dfdfffff",
  "fffbffdg720/"]

/-- Packed bitset 20 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask20 : Nat := sunMask% [
  "ffbg21/bfbg15/bfbg28/bffbg49/bfbg13/bffffdg13/dfffffdg34/bg11/bg35/bg13/dffffdfbfdg200",
  "/dg246/def9g65/bg44/dfffffdfffdffeeffffeg15/eg17/efbg15/afbfffffffffeg46/bg41/bffbebff",
  "fffffaffeffffffffbfbg15/afffbffffffffeg10/bfffbfffbefbg56/befbffbfbg153/eg15/efeg51/eg",
  "54/eefffffeg159/cg11/efbg100/abg167/eg14/dffecdg44/efefffefeg33/cfffffffffdfefeg10/eff",
  "fcg11/cg90/bg41/affbfffffffffeg28/befbg11/bg11/bffefeg40/eg27/efffbfafbfffefbg11/bg17/",
  "bfbfffffffeg11/bfbg32/bffbfbg81/afffffffffbg11/bfbffbfffffffffefdg32/efffdffffddffeg10",
  "/bfffdcag19/dg19/cg15/bg57/eg11/effffeafffffbffbg144/befeffffffffeg113/dffcg12/d9g145/",
  "eg71/efffffcg53/cg155/9bdg23/dg76/bg24/dg10/bg723/"]

/-- Packed bitset 21 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask21 : Nat := sunMask% [
  "bbbfffbg17/bfbfffbfbfbfffffffbfbg28/bffbbg50/bffbfbbffbffffbbdffdffdg10/dfffffdfffdg92",
  "/dffffddffdg164/cg35/cg36/eg212/9g72/bg45/dfdfffdfdfffffbg32/bffffffffbg18/eg46/bg41/b",
  "ffbebfffffffafbeffffffffbfffffbfbfbbffffffaffffbfffffffeg18/befbfeg60/bfbg290/cg41/bff",
  "f9fffffffeg45/bg13/cg15/dg11/9ffffffdfffffcg11/efbg76/bg16/ddffffffbg19/bg18/dg10/dfff",
  "ffffeffffdffffffabg27/dg19/bfffbg17/dbffff9g20/eg17/efdg44/efffffeg35/cfffffffdddfffff",
  "dffffffffefffcfffffcfffffcg17/dg72/bg41/ag12/eg29/eg11/eg16/efeg68/efffbfafffffefbg11/",
  "bfffffffbfffffffffbffbffffffeg46/bffbfbg27/bffbg12/dg37/affbg33/eg34/efffdfffffdffefff",
  "fbffbffaffffeafffdg19/afffdfffdfffffffdffffdg10/bg15/bg41/eg11/effdfeafffffbff9g144/bf",
  "ffff9fffffcfbg32/dg26/bffbfffffdg42/dg13/bfd9g144/bbbg21/9fbfff9fbg40/abffffcg23/bg24/",
  "bffffcffffffbg148/9bdg23/dg45/bbffbg26/bg24/dg10/bg723/"]

/-- Packed bitset 22 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask22 : Nat := sunMask% [
  "fbbg23/bfffffbfbfffffffffbg28/bffbg29/bg21/bffffbbfffffffbg295/dg35/ddg35/eg209/dbf9g3",
  "8/9g29/bbffbfffffdg31/dfffffdfffdfffdfdffbffbg32/bg15/b9bfffffffffeg84/bffffffbebfffff",
  "ffafbeffffffffbfbfffffbfbfffffffaffffbfffffffeg10/efffffffbffbfefeg51/abffbfbbfbg332/9",
  "fff9g53/bfbg27/dfffffffbfff9ffffffdfffffcfffffdfffffefbg77/bg22/abg10/effffffffbg29/dg",
  "19/ag24/eg53/dg31/dfdffffdg44/efffffeg21/dg13/cffffffffddfefffdg12/cfffffcfffffcg90/bg",
  "35/afffffaeffffffeffffeg41/eg16/eg42/eg27/efffbfafffffffbg11/bfffffffbfffffffffbffbfff",
  "fffeg11/eg37/bfbg27/bffbg12/dffeg34/affbffffffffefffffffffeg14/eg34/efffdfffffcffeffff",
  "bffbffbffffebfffdfffffdfbdfdffffffefbg15/cdfffdg10/bg15/bg26/dg24/effffdffbffffebffbg1",
  "44/beg10/efbg32/dg18/effffffbbffbfffffdg42/effffffefffffbbfd9ffbfff9fffffffbdfffffdg84",
  "/bg17/dd9ffdg14/9efcfffffeg14/bg48/afffffeg47/afffffefefffag149/9bg70/bbffbg26/bg10/dg",
  "13/dfdffffffffbffdg720/"]

/-- Packed bitset 23 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask23 : Nat := sunMask% [
  "ffbffbffffffeeafeafeaffaeeafeaffbffbffffffeeefeaeeffeaffffffeebfebffbffbffefebfffffffe",
  "bffaffafefffffffeebffafeafefeeaffafeaffaefafeffeafeaffffffffdfddcd9f8acfce88fe8e88cd8e",
  "f8ffbfbbffffffcc8f8aeeeeaacc9e88eebeabfd9f99ffffffccff98ddff99dfce8cffffffccff88dc8e88",
  "cc9ef8dc8ea9cfcecg15/9b99cc8f8acd8a88fc9a8affffffffbbbbffffffccfb8aeccaf8ccfac8eebeabf",
  "d9b99fc8a89dffb99ccaabcfe8e8dffffffcc9b98ffffffcc8af8feaaaaff8a8fffeeeeffffffdf9b99cc8",
  "f8accfa88fc8a88ec8e88ffbfbbfffffffeabaaefeaafffffffeeffbbfddfddfc8ac9cdfa98ccaa98dc8a8",
  "cffffffdc9b8bfd9b9bddbbf9fc9a88cf8a8g13/df9bdbcdcf8acd8a8afdfa8acd8afaffbbbbffffffefaf",
  "aaeddf8acdda8aefbaabfd9b9bfd8a8bcffededdbf9bdd8a8fffffffefffeedffa8acd8afadd8a8adfaa8f",
  "fdda8affffffdffbf9ccffcfccfa89fefaaaccfa88fffbbbffffffcdffcefcfeccccfa88eefaabfdfb99ff",
  "fecdfcfb98dcfa99dcfe8cffffffccfb98fefaaaddfffddcfa88dffbfffcfa88ffffffdf9bf9cfaffaffff",
  "fffd8af8cd8ffaffbbfbg12/edcaf8cd9af8ffbafbfd9bf9fd9bf9ddfaf8cdaaf8dd8afcg14/aafbcd9af8",
  "ffffffcf9afffd9bf9ffffffffdb9bfdff8aecca8afcfaffefeeaafffbbbffffffeccfcfecdf8aecfb8aee",
  "faaffddb9bfeca8bffffbbecfabafcca8effffffecdb8affcb8aeccafafcca8affffffffca8affffffff9f",
  "9fec8fcaec8faffc8a88g10/bfffffffed8b8beccbc8ec9ab8eebaabfd9bfdfcaf89eefabafffffffddecc",
  "ffffffecbb88fd9b99fc8af8fc8a88ff8a8ffc8a89g12/cccfceccab8cfe8ffccc8fccffffbfffffffdc8f",
  "feeccb8ccc9b8eeefbfffd9f9dfffffffcfb9ccfab9cfebbaefffffffd9b8cdd9b9dcc8bfedc8b8cff8b8f",
  "fc8f8dg150/df9fd9dc9fcafffffffd9ffbcf9ec9g12/ddffdbecdee8cc9ec8ffbefbfd9fd9fcfecfccfed",
  "8ccfedffebeeeffffffcc9fd8dc9ec8eebefadc9fc8cfbfcffc9ec8ffffffdf9f9fcf8f8fcf8aa8ffff99f",
  "fffffffbbbbffffffcf8b8aefca88cfbag10/9b9dfffaf9ffffffffea98df8a8cffffffcf9b99df8a98ef8",
  "bf8ff8ac9cfdeefff8a8cg12/efeffecffecfffcfccdfceccg12/cfcfceefceeccfdecdeffeefffdfddffc",
  "ecdcffedccfeefcffeeeeg10/ccffceeccfcefcdffecccfcecfffdeccg152/9bbbfc8f8aeeaaaaffaf88ed",
  "8f88ffbbfbffffffecab8aecceccec9b88eebaabff9b99fc8a8fecfa98fcaa9ffd9b9dffffffecfb88fc8a",
  "88ed8af8feaeaaef8bcffcaaa8ffffffdfdfdfeeefeeeeefeefccfccfccfcg13/ccdfcefddfddfedfcceef",
  "feffffffffccfcdccffdcccefdcfeefffffffffccdfcedccffcefcffcdeffcdcfcfcffccfdcffffffdfdfd",
  "dfccf8afffffffcdaa9ccfa88fffbbbffffffcccb8aefcea8ccfacffffbbbfddb99fcfa89ecfa9aeeefbad",
  "cceccffffffccdb88dcfb8fccdaf8ffffffdfdb9ffcda88ffffffffbbbbeeafaaeeaabefeafaaeeaaaeg12",
  "/eeebaaeeeaaaefbeaaefbaabffbbbbfffaaffffffffeaabafeaaaefffffffefbaeffaabaeeabfefeaafaf",
  "fbbbffeaabaffffffdf9bfffc8fffcc8afffc8fffdd9bfffffbffffffffccabffeefbfffd9affeebafffd9",
  "bfffecaffeffaffcdfaffdc8affffffffcd9bffffffffcc8afffeaaffcf8afffcceg11/bbbcffffacefa88",
  "fffffffefafafffbbbffffffeeffcfeefa88cefaafeefaaffffbbbfefa89fefa9fcefa98defeceg12/defa",
  "88dffbfdffffffcffaaffeff88ffffffdfff99cfaf9acfaa98ffba98cfaa98ffbfbbffffffefabfaefebfa",
  "cffeddefbabbfffb9fffaa99ffffffcfaa98ffaabeffffffcffb9fffaa98cfaaf8ffafb8dfaf9fffaa99g1",
  "2/cc8faaccfffaffffffcd8fafffbfbbffffffcc8feefccfa8cc9fa9eeffbbfd9fb9fc8fe9ddffbfffafbf",
  "dc8fadffffffefbfeadc8fa9cc8ffadcffa8efafaffc9fa8ffffffff9bf9ffffffccaa88fc8a88ffffffff",
  "fbbbffffffcc8b8aefca88cc9a88effbfbfd9b99fccefdccfa98cfaf98dc8a9cffffffddfb99de8a88cc8a",
  "f8dc8a88cf9a8g13/df9bf9ccaffedf9bf9fc8bffcc8bffffbbfbffffffccfffeeccbfcccdffceebbfbfd9",
  "ff9ff8bfbffffffccaff8fc8bfeffffffccbbf8de9bf8df9bf9dc9bf8cf8ffffc8bf8g152/9b99fc8f8bfc",
  "8a8ffc8a8ffc8b8affbbbbfffffffccb8afcca88fcdefcfebaabfdbb99fc8f89fcffb8fcaa98fcfa8fffff",
  "fffc9f88fddb99ff8afafeaaaaff8a9ffd9f99g12/ccff9ffffffffcaa9fcc8a9fffbbbfffffffcccbdfff",
  "ca9fcc9a9feefabffddfdffc8abfddfbdfccaf9fdcaaffffffffccbb9ffeaabfcc8ag15/c8affffffffdf9",
  "b9bcc9f8aecba8afc9afaeebaaaffbbbbffffffddff9beeda8acc9f8aeebaabfd9b9bff9a8bccfa9addbb9",
  "bdc9a8effffffdcdb8fdfba8acf9afadc9f8aef9a8ffcdefeffffffff9f9fcc8f8fcc9f8ffeaebfccab8ff",
  "fbbbfffffffec8bafeccf8fcc9aafeffaeffd9b9fffffffddfb9fccee9ffeaeafffffffcddbaffc8a8fcc8",
  "afffc8f8fefaaaffc8a8fffffff"]

/-- Packed bitset 24 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask24 : Nat := sunMask% [
  "ffbffbffffffeeafeafeafeaeeafeaffbffbffffffeeafeaeeefeaffffffeebfebffbffbffafebfffffffe",
  "affafeafefffffffeebfeafeafefeeaffafeafeaefafeffeafeaffffffffdfddcc8f8acf8e88fc8e88cc8e",
  "f8ffbfbbffffffcc8f8aeeeeaacc9e88eebeabfd9f99ffffffccff98ddbf99df8e8cffffffccff88dc8e88",
  "cc8ef8dc8e89cfcecg13/df9b99cc8f8acc8a88fc8a88ffffffffbbbbffffffccfb8aeccaf8ccfa88eebaa",
  "bfd9b99fc8a89ddfb99ccaa98dc8a8dffffffcc9b88ffffffcc8af8feaaaaff8a8fffeeeeffffffdf9b99c",
  "c8f8accfa88fc8a88cc8a88ffbbbbffffffeeabaaefeaafffffffeeffabfddfddfc8a89ccfa98ccaa98dc8",
  "a8cffffffcc9b89fd9b99dd9bf9dc8a88cf8a8g13/df9b9bcd8f8acd8a8afdfa8acd8afaffbbbbffffffef",
  "abaaedcf8acd9a8aefbaabfd9b9bfd8a8bcffededdbb9bdd8a8fffffffefffeedffa8acd8afadd8a8acf8a",
  "8ffd8a8affffffdffbf9ccffceccfa88fefaaaccfa88fffbbbffffffccffcefcfeccccfa88eefaabfdfb99",
  "fffecdfcfa98ccfa99dcfa8cffffffccfb88fefaaaddfffddcfa88dffbfffcfa88ffffffdf9bf9cd8ffaff",
  "fffffd8af8cd8ff8ffbbfbg12/edcaf8cd9af8ffbafbfd9bf9fd9bf9cdfaf8cdaaf8dd8afcg14/aafbcd8a",
  "f8ffffffcf8afffd9bf9ffffffffdb9bfcff8aecca8afcfaffefeaaafffbbbffffffeccfcfeccf8aecda8a",
  "eefaaffddb9bfcca8bffffbbecea9afcca8effffffecdb8affca8aeccafafcca8affffffffca8affffffff",
  "9f9fec8f8aec8f8ffc8a88g10/bfffffffec8b8becca88ec9a88eebaabfd9bf9fc8f89eefabafffffffcce",
  "ccffffffec9b88fd9b99ec8af8fc8a88ff8a8ffc8a89g12/cccfcecc8b8cfc8ffccc8b8cffffbfffffffcc",
  "8ffeeccb8ccc9b8ceebbfffd9b9dfffffffcfb9ccfab9cfeabaefffffffc9b8cdd9b9dcc8bfcdc8b8cff8b",
  "8ffc8f8dg150/df9fd9cc9fcafffffffd9fd9cf9ec9g12/ddffdbecdec8cc9ec8efbeebfd9fd9fcfecfccf",
  "ed8ccbedffebeeeffffffcc9fc8dc9ec8eebefadc9fc8cf9fcffc9ec8ffffffdf9f9fcf8f8fcf8a88fffb9",
  "9ffffffffbbbbffffffcf8b8aefca88cf9ag10/9b99fffaf9ffffffcfaa98df8a8cffffffcf9b89df8a88c",
  "f8af8df8a89cfcecfff8a88g12/efeffecffecfffcfcccfceccg12/cfcfceefcecccfdecdeffeefffdfddf",
  "fcecdcffedccfeefcffeeeeg10/ccffcecccfcefcdffecccfcecfffceccg152/9b99fc8f8aeeaaaaff8f88",
  "ec8f88ffbbfbffffffec8b8aecceccec9a88eebaabff9b99fc8a8fecfa98fcaa9ffd9b9dffffffecfb88fc",
  "8a88ec8af8feaaaaef8a8ffc8a88ffffffdfdfddeeefeeeeefeefccfcccccfcg13/cccfcefddfddfcdfcce",
  "effeffffffffccfcdccffdcccefdcfeefefffffffccdfccdccffccfcffcdcffcdcfcfcffccfccffffffdfd",
  "fddfccf8afffffffcca88ccfa88fffbbbffffffcccb8aefca88ccda8ffffbbbfddb99fcfa89ccfa98eeefb",
  "adcceccffffffccdb88dcca8fcccaf8ffffffdfdb9ffcca88ffffffffbbbbeeafaaeeaaaafeafaaeeaaaag",
  "12/eeabaaeeeaaaefbaaaefbaabffbbbbfffaaffffffffeaabafeaaaeffffffeebbaafeaaaaeeaafafeaaf",
  "affbbbffeaaaaffffffdf9bfffc8fffcc8afffc8fffdd9bfffffbffffffffcc8bffeeeafffc9affeebafff",
  "d9bfffc8affeffaffccfaffdc8affffffffcc9bffffffffcc8afffeaaffcf8afffcceg11/bbbcffffacefa",
  "88ffffffeefafafffbbbffffffceffcfeefa88cefa8feefaabfffbbbfefa89fefa9fcefa98defeccg12/de",
  "fa88dffbf9ffffffcffa8ffeff88ffffffdffb99cfaf9acfaa98ffaa98cfaa98ffbbbbffffffefabfaefea",
  "facffeddefbabbfffb9fffaa99ffffffcfaa98ffaabeffffffcfbb9fffaa98cfaaf8ffaf98cfaf9fffaa99",
  "g12/cc8faaccfff8ffffffcc8fafffbfbbffffffcc8faaeccfa8cc9fa9eebfabfd9fb9fc8fa9ddffbfffaf",
  "bfdc8fadffffffefbfaadc8fa9cc8ff8dcffa8efafaffc8fa8ffffffff9bf9ffffffcc8a88fc8a88ffffff",
  "fffbbbffffffcc8b8aefca88cc9a88eebafbfd9b99fccefdccfa98cfaf98dc8a8cffffffddfb99dc8a88cc",
  "8af8dc8a88cf8a8g13/df9bf9cc8ffadf9bf9fc8bffcc8bffffbbfbffffffccfffeeccbf8ccdffceebbfbf",
  "d9bf9ff8bf9ffffffccaff8dc8bfcffffffcc9bf8dc8bf8dd9bf9dc8bf8cf8bfffc8bf8g152/9b99fc8f8a",
  "fc8a8ffc8a8ffc8a88ffbbbbfffffffc8b8afcca88fcdefcfebaabfd9b99fc8f89fcff98fcaa98fcfa8fff",
  "fffffc9b88fd9b99ff8af8feaaaaff8a8ffd9b99g12/ccff9ffffffffc8a9fcc8a9fffbbbfffffffcc8b9f",
  "efca9fcc9a9feebabffddfdffc8a9fddfb9fccaa9fdc8affffffffcc9b9ffeaabfcc8ag15/c8affffffffd",
  "f9b9bcc9f8acc9a8afc9afaeebaaaffbbbbffffffddfb9becda8acc9f8aeebaabfd9b9bff9a8bccfa9addb",
  "b9bdc9a8effffffcc9b8bdf9a8acf9afadc9f8acf9a8ffcdefeffffffdf9f9fcc8f8fcc8f8ffeaaafcc8a8",
  "fffbbbfffffffcc8b8feccf8fcc9a8feebaaffd9b9fffffffddfb9fccaa9ffeaaafffffffcc9b8ffc8a8fc",
  "c8affdc8f8fefaaaffc8a8fffffff"]

/-- Packed bitset 25 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask25 : Nat := sunMask% [
  "g19/eeffefeag15/efeg16/effeg11/effffffffebg15/effffeffffffeeeg11/afffffefeeffffffffdff",
  "dff9f8ffffffdfecfdcffaefeffbfbffffffffedfaffeeeaeg14/9ffdfffffffefffcffff9g17/9dffffff",
  "fe9efffffffdg164/dffdg13/defccfc8efcffbfbfffffffffebag20/ddfddfffffffdfe9cccfedeg12/dd",
  "9bcfffffffffbbg10/ag17/9bdbddcfcffffffbfdffcefd8ffaffbbbg13/efdffafffa8effffeffdfb9fff",
  "fedfcffedefdff9g13/efffeeffffffcdfbffddffdfdfafffffdeceg16/cffffffdfffffefffaf8fffbbbg",
  "10/eg17/efffff99fffecdg10/bbg15/b98g16/ddfffbfffffad8fffffffffbfbdfbffbg14/bffbffbbfbg",
  "13/dfbfbfffbg15/dffffddfbfbg30/ddbfffffffffdffbfffdbbfbfffffffffbbbffffabg14/eefafffbb",
  "fffffffeeefefeeffeffffbaeg13/efafbffffbfeefabag24/efeag33/cfffbffbffffcffccg10/bffffff",
  "fffbbbg10/bbcfefffffd9ffdfcfff9eefabag18/edbb88ffffffffbafffddfddfffafffd9acg21/bfffff",
  "effefffffeffffbfffffffffag12/baeffffffffbfbg10/bfeffabbeg14/bbaeffffffffabg10/ebffffaf",
  "eg151/dfdffddc9ffbfffffffddfffffbefbg18/eedef8fffeg15/efeffcefef8eg17/ddfffdg12/dddfff",
  "dg10/9ffffffffbfbg52/eg12/bg15/eg27/eg14/effffag17/efffdfffffffdfcfffeefcg12/efefefefc",
  "eecg10/eg10/ecdcffeddcfeeg26/efceffdfffdddffeffffdffdg154/bbfebfag15/affeffbbfbffffffe",
  "eafafefffeefffbafffffefffbbbbfffaaffffbbbfeeag28/bbg26/dfdfffffffeffffffffcdfccfcdg15/",
  "cedfeffdffdfffffccfeg11/cffcdcdffdcccfffeg12/cfdfeg44/ccg11/dffdfcfaf8fffffbffffffdecb",
  "eg10/bg20/effafefeeffag12/cfdbecffffffeefaffffffffdfdbfffddaefffffffffbbbfffbfbg31/eff",
  "befefebafffffbfffffeffffbffffffbfffffffffeg19/afffffffefabg16/ag164/bg30/eeg13/ag11/bf",
  "bfefffffefaffeefafag27/bg11/bfffffffag175/dg16/dffffffdfffdg17/dfdfffddg35/dfffffddfff",
  "dfffffffdfffdffffffffdg14/dfccfcg19/dfdfffffceddg13/dffddfcfefdffffffffeffeg25/eeeffdd",
  "dfdddfdg18/bfbfdffffdffffbfddffffdfbfffffbfbffffffdffffffddbg15/dfffbfffbfbffffffddfff",
  "bg15/bffffffffdfdbffdddfffdg163/bbffff9fdg14/c8fffffbg10/ecbfffffbg15/dbffffcffdffdfff",
  "ffcfadg14/d9fdfffffffffaag10/8afffd9fdg26/cfffffc8ag14/eecfffffdffffffafffefffffddffff",
  "cfeffddfffffeeg28/d8ag15/d9bg14/dfdfdbfffffbg40/aeffffffff9ffbfffa8fffffffdfbb9bg14/df",
  "cfffffffdf9bg10/9affffdg11/bfffffbfbfffbffffeeg11/bfbfffffffffefeffeefafffffefffffeg41",
  "/afffffffffbg11/afffffefefffffff"]

/-- Packed bitset 26 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask26 : Nat := sunMask% [
  "g20/effefeag15/efeg40/ebg20/eg20/afffffeg19/bffffffdffeffcffaefeg21/ebeg14/bffdg16/bg1",
  "7/bdfffffffebefffffffdg206/ebbg23/dg10/e9g21/bg11/bbg187/dfffffefffafeg40/99fffeddg10/",
  "bbg34/ddfffbfffffadg18/bg14/bg24/bfbfffbg23/bfbg30/dfbg17/bbg11/bfbfffffbg14/eefeg12/e",
  "feg12/bg15/efafbffffffeefafag24/efeag33/dfffbfffffffefffdg20/bbbg10/bfffffffffdbffdfdf",
  "ffdg28/ddffffffffbafffdffddfffafffdbadg27/effefffffeg53/effeffeg17/effffffffeg11/effff",
  "feg160/cfffbg14/bg52/effffeg18/dfffdg38/bfbg52/eg12/bg15/eg47/ag35/eefcg21/eg23/edfcff",
  "edfcfeg27/efeefffffffdg166/bbfeffbg31/efefbffffffefffbg12/bbfffabffffbbbfeeag29/bg193/",
  "dg20/ebg11/bg23/afeffeffag17/dffffffeffaffffffffdffffffffag10/bbbg37/effbffffffbg16/bf",
  "fffffbg37/efabg16/eg164/bg45/ag11/bfbfffffffefbffeefafag27/bg11/bg207/dg21/dfdfffdg43/",
  "dfffdfffffffdg157/bfbg11/bfffffffffbg23/bg19/bfffbfbg11/bg27/bg215/bg27/dg11/cfeg15/dg",
  "13/ag11/ag33/efffffeaag29/ag15/cfefffdg36/aag15/dbbg14/dfffdg64/edfffffffdfffdg17/dfff",
  "ffffdg14/eg28/bfffffeg23/eg71/bg27/"]

/-- Packed bitset 27 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask27 : Nat := sunMask% [
  "g19/eg65/ebg15/eg11/eg13/ag17/dfffff9fbffffffdffffddffaefeffbg10/effbffeeebg15/9ffdg16",
  "/bg17/ddfffffffeg191/dfffcfcdffcffbg35/dffdfffffffdfffcg18/dd9g23/bg17/9fdbg11/bffffde",
  "fd9fffffbbbg15/dg16/dfb9fffffffcffedg31/cdffffdfffdfdfbfffffdfdg30/efffafeffffbg35/ddf",
  "ffeddg10/bbg15/bd8g16/dffffbfffffad9g17/bg14/bffffffbfbg21/bg25/bg45/bffffbbfbg32/eeff",
  "fffbg14/effffffffbg15/efaffffffffeefag26/eg36/cfffbffbffffcffdcg20/bbbg10/bbcfffffffdd",
  "ffdfefffdg44/dfdffffafffd9adg21/bffffffffefffffeffffbfffffffffbg12/bbfffffffffbfbg12/e",
  "ffabbeg14/bbfeg20/ebffffeg155/dffffcbffbg15/eg22/defffffeg15/efefffefeg21/dfffdg29/9g6",
  "3/eg56/eg19/bg304/ebfbg15/affeffbbfbffffffeeg13/bbfffffffffbbfffffefffffbbbfeeag56/dfd",
  "g16/cffdcfcg16/eefffffdffdfffffdcg13/cfffdcdffdcccg16/cfdg47/cg14/dfffag17/bg32/effbfe",
  "ffeffag14/dbffffffffeg11/dfdbffffdag53/bg12/bg10/bffffffbg253/eeg13/ag11/bfbfffffffeff",
  "ffeefafag39/bfffffffbg175/dg23/dg21/dfdfffddg35/dfffffdg12/dfffdffffffffdg14/dfeffdg28",
  "/edg14/dffddfcfefdffffffffeg28/effffdfdfdfdfdg20/bffffffdffffbfdfffffdfbfffffbfbg13/dd",
  "bg15/dfffbfffbfbffffffddfffbg24/dg11/dg169/dfdg14/ecg16/eg23/dffffffffdffffffffdffdg40",
  "/efffddfdg26/efffffc8ag15/effffffdffffffafffffffffddg10/dg53/d9bg19/bfffffbg41/effffff",
  "ffdffbfffa9fffffffdffb9bg14/dfdg21/daffffdg11/bg11/bg17/bfbg14/eefbg75/afffffeffffffff",
  "f"]

/-- Packed bitset 28 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask28 : Nat := sunMask% [
  "g20/effeffeg15/efeg40/ebg20/eg20/afffffeffeg16/bffffffdfeeffcffaeg15/effbffefebeg14/bf",
  "fdg16/bg18/dfffffffebffffffffdg184/dfffbg18/bbg23/dg10/e9g21/bbdfffffffffbg181/dg12/ef",
  "ffafeg40/9dffffddg10/bbg16/dag16/ddfffbfffffad8g12/dffffbg14/bg24/bfbfffbg20/dffbfbg30",
  "/dfbg17/bbfbg10/bbffffbbg45/bbg16/afbffffffeffabag24/efeg34/cfffbffbffffcffddg20/bbbg1",
  "0/bbffffffffdbffdfdfff9g25/dffdcffffffffbffffdffddfffafffdbadg27/effefffffeg53/effeffe",
  "g26/eg17/eg159/dcfffbg41/cg24/ceffffeg18/dfffdg12/ddffffdg10/9ffffffffbfbg52/eg12/bg15",
  "/eg27/eg14/effffag31/dfffeefcg21/efcg21/eddffffffcffeg26/efffffdfffdddffefffffffdg157/",
  "effbg31/eeffbg10/bbfffffffffbfbffffabffffbbffeeag28/bg194/dfffeg16/ebg35/afeffeffag15/",
  "bffffffffeg11/dffffffffag12/bfffffbg34/bffffffbfffffbg10/bffffffbg222/bg30/eg14/ag11/b",
  "fbfffffffffbffeffafag39/bg207/dfffdg17/dfdfffdg43/dfffdfffffffdg159/bfdffffdffffbfdfff",
  "ffffbg14/dffffffdfbg15/dfffbfffbfbffffffddfffbg15/bffffffffdg11/dg204/efbfffffbg33/cfa",
  "g41/ag33/effffffaag14/eeeg12/afffffffffdfffffdffffddfffffeeg29/ag16/dbg15/dfffdg64/edf",
  "ffffffdfffdg17/dfffffffdg14/eg16/bg11/bfffffeg23/effffeg66/bg27/"]

/-- Packed bitset 29 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask29 : Nat := sunMask% [
  "g14/bffffefffffeg42/bfffffefeffffffffeg16/eefffffeffefeg11/efefffffbfefffffffffdffffd9",
  "f9fffff9dfffffdffaefeg16/affeeebffffefcffffffff9ffdg16/bfffff9ffffffffdffddfc8e8cfffff",
  "fffeebfffceg177/dfffcfedefcg13/efbffeffag16/dffdffffffedfafefefffeddbfffffffffddfffffd",
  "bbffddfffffffafedfdg17/9fdbfffffffdffdbfdffcefd9fffffbbg14/efdg18/bdfffdeffcffefffffff",
  "fddbfdfffffffefffeefffbcacdffffdffadafffafffddfdg23/dffffffefffafeg16/eg10/bddg10/ddff",
  "fecdg11/bffffddg10/ddfffaeefffffffffac8fffbfffffad9g32/9ffffffbfbg21/bg10/dfffffdfffff",
  "fffbffffffffbg17/bbfbg14/dbffffbbfbg13/dg18/eefffffbffffffffeeffefeefffffffbcg11/dffee",
  "acfffffffecfag23/bdfeg36/dfffbfdbffffcfffcg10/bfffffffefbbbffcdbdffffbbdffffffffdffdff",
  "ffffeefafafffffffdffddg13/d9b99ffffffffda88ffdafffd9a8g21/bfbffffffeffaffeffffbfffffff",
  "ffbfffeffbbfffffaeffffffffbfbg10/bfeffabbeffffbfffffffffbfeeg14/effeffebffffffag151/df",
  "dfffddbffbg14/defdg19/edefffffffdg11/9fefefffefefadfffffffbfffffffffddfffddc9ef8ffffff",
  "dfffffcfffffffbffbg10/bg11/bg31/effbbffffag11/bbg16/effffbg17/babfeffffffffeefffffffff",
  "bebg305/bbg14/effefffbfbffffffeeg13/bbefffffffffbffffeeeffefafafeeabfffffbg14/eeaabfff",
  "fffffeeaaffebfffffafbffffffdfdg16/dffccfddg15/efffeffdffdfffffccg13/ddffdeffffecdfffeg",
  "12/cddffedddffdg12/eg17/dfdfdg14/dfffdfcfaffffffbffffffffefbafefeeg16/dbffffff99eefbff",
  "feefbadffffdffffffffdfeffefbbfccg10/dfdbfffdda89g14/bg33/effbefefeefffffeag10/bffffffb",
  "fffffffffeeffffbg13/effffbbfefffffffeafffffbffffaeg15/dbfffddbffffefffffdbg15/eebfffeg",
  "25/efffffffffddffffddbg10/dbfffffffffccffffffefffefeffffdeg34/efbg14/eeffefeeffbffffag",
  "11/bbbffffaffeffffeefabag19/efaaag15/bffffffabg156/ddfffbg13/dafffffbfbfffffffffbffffc",
  "efbfffffbdg11/dfcfffddg11/dfbfbfffffffefbffbdcafb9ceffffdfffb9efeffffdbfbdffffffffdg16",
  "/cg28/efcefffffffcg13/ccefdg12/dg19/eefefeffffdfceefcfdeg19/bffffffdffffbfdfffffdfbfff",
  "ffbfbg13/ddbg19/bfffbfbffffffddfffbg20/dbfbdfffffdffbffdg165/dfff9f9ffdbffffeffcffe8ff",
  "fffffbffffffffefbfffccf9g15/bbbffccf8g26/c9fcffddb9g16/afffd9f9g26/effdffccag15/efbfff",
  "fdffffffa9fffffffffdfdffffffffdfffffceffffdg17/ebabffeg18/bbg18/bffdff9bfdfffefffefeg2",
  "8/aeffffffffdb9bffda8ffdffffddfb9bffffbfffffffffdfcfdffa8ag10/aeffdaffffdg15/ddffdfddf",
  "fdffeg22/efffeffeg28/ddg22/cfffeffcffdfdfffffffdfcfefffffffdfffffffff"]

/-- Packed bitset 30 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask30 : Nat := sunMask% [
  "g14/bffffefffffeg42/bfffffefeffffffffeg16/eefffffeffefeg11/efefffffbfefffffffffdffffd9",
  "f9fffff9dfffffdffaefeffbfbfffffffffbfaffeeebffffefcffffffff9ffdg16/bfffff9ffffffffdffd",
  "dfc8e8cffffffffeebfffceg177/dfffcfcdefcg13/ebbffeffag16/dffdffffffcdfafefefbfeddbfffff",
  "ffffddfffffdbbffddfffffffafedfdg17/9fdbffffffddffdbfdffcefd9fffffbbfbg12/efdg18/bdbffd",
  "effcffeffffffffddbfdfffffffefffeefffbcacdffffdffadadffafffddfdbg22/dffffffefffafefffff",
  "bg10/eg10/bddg10/ddfffecdg11/bffffddg10/ddfffaeafffffffffac8fffbfffffad9g11/bg20/9ffff",
  "ffbfbg21/bg10/dfffffdffffffbfbffffffffbg17/bbfbg14/dbffffbbfbg13/dg18/eefffffbffffffff",
  "eeffefeefffffffbcg11/dffeeacfffffffecfag23/bdfeg36/dfffbfdbffffcfffcg10/bfffffffefbbbf",
  "fcdbdffffbbdffffffffdffdffffffeefafafffffffdffddg13/d9b99ffffffffda88ffdafffd9a8g21/bf",
  "bffffffeffaffeffffbfffffffffbfffeffbbfffffaeffffffffbfbg10/bfeffabbeffffbfffffffffbfee",
  "g14/ebfeffebffffffag151/dfdfffddbffbg14/defdg19/cdefffffffdg11/9fefefffefefadfffffffbf",
  "ffffffffddfffddc9ef8ffffffdfffffcfffffffbffbffffffffbfbg11/bg31/effbbffffag10/bbbg16/e",
  "ffffbg17/babfeffffffffaefffffffffbabg305/bbg14/effefffbfbffffffeeg13/bbefffffffffbfbff",
  "eeeffefafafeeabfffffbg14/eeaabffffffffeeaaffebfffffafbffffffdfdg16/dffccfddg15/efffeff",
  "dffdfffffccg13/ddffdeffffecdfffeg12/cddffedddffdg12/cg17/dfdfdg14/dfffdfcfaffffffbffff",
  "ffffefbafefeeg16/dbfffffb99eefbfffeefbadffffdffffffdfdfeffefbbfccg10/dfdbfffdda89g14/b",
  "g33/effbafefeefffffeafffffffffbbbfffffbfffffffffeeffffbfbg11/effffbbfefffffffeafffffbf",
  "fffaag15/dbfffddbffffefffffdbg15/eebfffeg25/efffffffffddffffddbg10/dbfffffffffccffffff",
  "efffefeffffdeg34/efbg14/eeffefeeffbffffag11/bbbffffaffeffffeefabag19/efaaag15/bffffffa",
  "bg156/ddbffbg13/dafffffbfbfffffffffbffffcefbfffffbdg11/dfcfffddg11/dfbfbfffffffefbffbd",
  "cafb9ceffffdfffb9efeffffdbfb9ffffffffdg16/cg28/efcefffffffcg13/ccefdg12/dg19/eefefefff",
  "fdfceefcfdeg19/bffffffdffffbfdfffffdfbfffffbfbg13/ddbg19/bfffbfbffffffddfffbg18/dfdbfb",
  "dfffffdffbffdg165/dfff9f9ffdbffffcffcffc8ffffffbbffffffffefbfffccf9g15/bbbffc8f8g26/quadGeo8R11PosY_c9",
  "fcffddb9g16/afffd9f9g26/cffdffc8ag15/efbffffdfbffffa9fffffffffdfdffffffffdfffffceffffd",
  "g17/ebabffeg18/bbg18/bbfdff9bfdfffefffafeg28/aeffffffffdb9bffda8fddffffddfb9bffffbffff",
  "fffffdfcfdffa8ag10/aaffdaffffdg15/ddffdfddffdffeg22/efffeffeg28/ddg22/cfffeffcffdfdfff",
  "ffffdfcfefffffffdfffffffff"]

/-- Packed bitset 31 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask31 : Nat := sunMask% [
  "g19/eg54/efeffffffffeg16/eefffffeffefeg11/efeg22/ddfffffffdffffffdffeffeg16/eg12/cffff",
  "ffffdffdg22/dg12/dfcg12/efffffeg182/cfefffeg13/effffeg19/dffdffffffedfffffefffffdg10/d",
  "dfffffdffffdg10/edfdg19/dg11/dfffffeefdg22/efdg27/cffefffffffffdg10/effffeffffcfcfffff",
  "fffedeg34/dffffffefffefeg28/ddg16/edg33/eeg10/eccg44/dg124/dg18/eeg20/eeffffffffcg15/e",
  "fefffffffecg26/dfeg42/dfffffefffdg25/ddffffffffdg31/dffddg16/dfffffffffdeddffdeg62/eff",
  "fffffffeeg29/eg17/eg17/eg162/dfffffdg19/defdg19/efefffffffdg21/eg20/ddfffddcfeffffffff",
  "dfffffdg74/eg53/eg11/eeg333/effeg12/eg16/eg19/efefffeeg22/efeefffffffffefeeg18/dg21/cc",
  "fdg23/dffffffffccg13/dfffdffffffcffffeg12/cddffeddg16/eg42/efeg20/efeeg26/eefffffeeffe",
  "g19/eg76/effffffffefffffeg56/effffffffeg39/eg28/eg25/eg39/efffffffefffefeg57/eeffefeef",
  "ffffffeg18/effeffffeffffeg204/ddg17/dg33/dg11/dfdfffddg29/dfffffdfffffdffffdg66/eg10/e",
  "g66/cg29/dg12/dg23/ddg63/dfffffdfffffdg165/dfffdffffdffffffffcfffdg22/dg23/dffeg32/dff",
  "dg16/eg36/dffcg17/effffffdg28/dfffffeeg22/eg50/dffffffefffefeg38/dfffffffefffffffdfffd",
  "g15/dfffdffecg11/eeffdg21/ddffdffdffdffeg29/eg28/ddg22/cffffffeffdfffffffffdfcfeg17/"]

/-- Packed bitset 32 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask32 : Nat := sunMask% [
  "g19/eg56/effffffffeg16/eefffffeffefeg13/efffffffefffffffffdfffff9fbffffffdfffffdffaefe",
  "g16/affeeeg16/9ffdg16/bg17/ddfefeg195/dfffcfedffcg13/eg24/dffdffffffedfffefeg16/ddffff",
  "fdg36/9fdbg16/eefd9g21/efdg18/bffffffffcffeg20/efffeefffbcfcdffffffffdg11/dg30/efffafe",
  "g16/eg28/ecdg11/bg16/ddfffaeg10/bcffffbfffffad9g32/bg56/bg53/bg13/dg18/eeg20/effffffff",
  "bcg14/efacfffffffecfag23/bdfeg36/dfffbfdbffffcfffcg20/bbbg10/bbdg11/dfffffffffbfbg27/b",
  "dfffffffffdfdfffdafffdfa8g30/efffffeg18/effbffffffaeg10/bg10/bfefffbbeg16/eeg21/bfffff",
  "fag151/dfdfffddfffbg15/eg21/edeg21/efefffffefag18/ddfffddcfeffffffffdfffffdg10/bg63/ag",
  "11/bbg40/affefffffffffeg10/ebg305/bg15/effeg12/eeg13/bbg10/bfffffeeffefafafeeag21/efae",
  "g16/bg14/dfdg16/dffdcfddg22/dffffffffdcg13/dfffdeffffecdg16/cddfffddg36/dg20/dfffag49/",
  "deffbffffefbag14/dffffffbffeg13/dbfffffaag52/bg12/bg10/bffffffbg34/bg11/bg34/bffffefff",
  "fffbg15/eebfffeg55/bfffffffffefffffffefffffeg57/eeg13/ag11/bbfffffbffeffffeffabag19/ef",
  "ag17/bffffffbbg161/bg13/dg18/bg13/bdg11/dfdfffddg25/bffbddffffdfffffdfffbffffffffdffbd",
  "ffffffffdg16/cg28/effeg21/cfefdg33/efffeffffffffefdfdg20/bffffffdffffffdfffffdfbg21/dd",
  "bg19/bfffbfbg11/bg21/bffdfffffdffbffdg169/dffffdfffffeffdffecg16/efffffeg23/cffdg26/eg",
  "25/eg39/cceg15/effffffdffffffeg10/dg10/dfffffceg22/eg57/efffefeg29/effffffffdfbbfffa8f",
  "ffffffdffb9bg14/dfcfdffacg11/afffdag27/dfffffeg26/effeg29/dg26/effcffdg11/cg19/"]

/-- Packed bitset 33 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask33 : Nat := sunMask% [
  "ffbfffffffffeeeffffeag27/eeg24/eg10/eg16/eefffffeffffffefffffffffefeffffeg14/dffdffbff",
  "fcfddffbf99fd8ffcffbffbfffffffebfbbfeeffffffff8ffffffff9fb9g16/9ffffffcfffffffdffd9fcf",
  "ffffd9ffffc8fbfffefdg165/bfbffffffffcbffcfefffeffbfbffffffffeffffeg19/dffdffffffcdffbd",
  "fcbffffcbfbfffffffdddffffdffffddbffdfc9fbfcfdfbg15/bfdbfdffdfcffedefffefefddeffffbbg14",
  "/efdfffffdfdbfffffffffbfbff9bfbeffedffffffffdffdfffffffeffffedffedfdd9ffbfdfbdffffffff",
  "dffdeg11/bfffffffefffffefabafefadefffbbg14/efefffffb99g11/dfffefdfffb9dfefabbg19/efeff",
  "fffffdfffa9ffffbffffff9cg17/bg14/9fffffbffbg20/9g17/dff9fffff9ffbffbffbffdg20/9ff9ffff",
  "ffffdffffffffdg10/9ffdff9fffcedfffffffffeebg19/eedffffffb9fffffffffdfffffcabfffffbfecf",
  "abffeeg10/ddfdfffffdffcdg34/d9fdbecfffffcba98g20/bbbbeddbffff9ab8ffffffffdffdfffffffff",
  "bbffffffffdffddg16/dffebffffc9adfffdabffcfffdg23/dg11/eg18/effbg29/bbdeffbbeffffbeg11/",
  "cg21/bbfffffbg151/dfffdfddbffbffffffffbffbffdedg18/bfcdeffffdedeg13/efefffffedbfefffff",
  "efffeffffffdd9fdbdcfedfffbffbdcffdfdg10/eg18/effffeg14/bbfbg12/effbffffbag10/bbg19/eff",
  "fbfeffffffffbffbfffefffffffbffbaffeffefffffffeg304/9bg13/dcf9efffbfbfffffffefbfbfddfff",
  "ffdf9affffffffdbbffffffffefa9bfeeb9ffdfb9ffffffffeffdafffedffddfffffefbfffdbdffcffbeff",
  "ffffdfffdg14/cffdcfcg17/efffffddfffffdffcg14/dffdefffffcfffdefeg10/dddfffddffffffdffdf",
  "fffffcfffdffcffdcg27/bfbfffaffffffbbg12/efeeg17/bbfffffbbeffbbbefefbaffeffeg33/bbfffff",
  "beg16/bffffefffeffbbfefabg13/eefbfbeefafffffebbg11/bffffbg10/abbfefbbffffffffefffffffe",
  "fffefffffefafffffbbffeg22/eeeffffebg27/efffffffbg17/eg16/eag11/bg10/eeffffeafffefeffff",
  "eg52/eeffffeffffffffabg10/bbffffabbfeffbfeefabag39/bbffeffbeg10/9bffffdfffeefdffbf9aff",
  "fa9cffbfbbffffffffbbfbffebffffffddfffffffffbbffffaf9fffffffffedcffabbeg10/dfffffdfffbf",
  "f9ffffffffef9fffff9dg12/dd9ffbddg11/ddfbfffffbfffffffffbffffddfffff9fb9g10/b9fffffdg14",
  "/bfbfffffffffbffbddffffdd9ffbdfffbfffffbffdffbdg23/efffbbg10/bg14/effbfffffffeg10/bffe",
  "dffffcg11/cfffeg18/dccffffeefbfcfdbg14/dg11/dffffffcebfffccbfffffbffffffffeefffffccbff",
  "ffdffcffffffffdffdfffbfbffffffeeeffafcfbfeffffffcdfffafeffffdfdffbdcdbffcfcffffdfffdg1",
  "52/bfdbfd9fdbfccefffeaadffcafdefffbfbfffffffefbfbfcffffffdefeg11/dfe8ff9g13/cfbdg12/af",
  "dffdfff8ffbfeaaffffcadg35/dffcg24/cfffffffdg19/ddffffeeeffffcg10/eefffffefffffeeg16/cg",
  "12/bffbffbfbffffedeffbbfaffbabeg16/bffffag16/9fbbff9abbfffeg22/dfdfdffedfffffffffbf9ff",
  "fdf9ffffffeg12/ddffdffddfdffffeg34/dg21/ddffdfcdfedg13/cffffffdfedffddffffddfdfeffefff",
  "dffdfffffff"]

/-- Packed bitset 34 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask34 : Nat := sunMask% [
  "ffbfffffffffeeeffffeag27/eeg18/bfffffeg10/eg16/eebffffeffffffefffffffffefeffffeg14/dff",
  "dffbfffcfddffbf99fd8ffcffbfbbfffffffebfbbfeeffffffff8ffffffff9fb9g16/9ffffffcfffffffdf",
  "fd9fcfffffd9ffffc8fbfffefdg165/bfbffffffffcbffcfefffeffbfbffffffffeffffeg19/dffdffffff",
  "cdffbdfcbfbffcbfbfffffffdd9ffffdffffddbffdfc9fbfcfdfbg15/bfdbfdffdfcffedefffefefd9afff",
  "fbbg14/efdfffffdfdbfffffffffbfbff9bfbeffedffffffffdffdfffffffeffffedffedfdd9ffbfdfbdff",
  "ffffffdffdeg11/bfffffffefffffefabafefa9efffbbbg13/efefffffb99g11/dfffefdfffb9dfefabbg1",
  "9/efefffffffdfffa9ffffbffffff9cg14/bffbffffffffbfffff9fffffbffbg20/9g17/9ff9fffff9ffbf",
  "fbffbffdg20/9ff9ffffffffdffffffffdg10/9ffdff9fffcedfffffffffeebg19/eedffffffb9ffffffff",
  "fdfffffcabfffffbfecfabffeeg10/ddfdfffffdffcdg34/d9fdbecfffffcba98g20/bbbbeddbffff9ab8f",
  "fffffffdffdfffffffffbbffffffffdffddg16/dffebffffc9a9fffdabffcfffdg23/dg11/eg18/effbg29",
  "/bbdeffbbefffbbeg11/cg15/bfffffbbfffffbg151/dfffdfddbffbffffffffbffbffdedg18/bfcdeffff",
  "dedeg13/efefffffedbfefffffefffeffffffdd9fdbdcfedfffbffbdcffdfdg10/eg14/bfffeffffeg14/b",
  "bfbg12/effbffffbag10/bbg19/efffbfeffffffffbffbfffefffffffbffbaffeffefffffffeg304/9bg13",
  "/dcf9efffbfbfffffffefbfbfddfffffdb9affffffffdbbffffffffefa9bfeeb9ffdfb9ffffffffeffdaff",
  "fedffddfffffefbfffdbdffcffbeffffffdfffdg14/cffdcfcg17/efffffddfffffdffcg14/dffdefffffc",
  "fffdefeg10/dddfffddffffffdffdffffffcfffdffcffdcg27/bfbfffaffffffbbg12/efeeg17/bbfffffb",
  "beffbbbefefbaffeffeg33/bbfffffbeg16/bbfffefffeffbbfefabg13/eefbbbeefafffffebbfffffffff",
  "bfbffffbg10/abbfefbbffffffffefffffffefffefffffefafffffbbffeg18/bfffeeeffffebg27/efffff",
  "ffbg17/eg16/eag11/bg10/eaffffeafffefeffffeg52/eeffffeffffffffabg10/bbffffabbfeffbfeefa",
  "bag39/bbffeffbeg10/9bffffdfffeefdffbf9afffa9cffbfbbffffffffbbfbffebffffffddfffffffffbb",
  "ffffaf9fffffffffedcffabbeg10/dfffffdfffbff9ffffffffef9fffff9dg12/dd9ffbddg11/d9fbfffbf",
  "bbffffffffbffffddfffff9fb9ffffffffbfb9fffffdg14/bfbfffffffffbffbddffffdd9ffbdfffbfffff",
  "bffdffbdg23/efffbbg10/bbg13/effbffffffbefffffffffbbffedffffcg11/cfffeg18/dccffffeebbfc",
  "fdbg14/dg11/dffffffcebfffccbfffffbfbffffffeefffffccbffffdffcffffffffdffdfffbfbffffffee",
  "effafcfbfeffffffcdfffafeffffdfdffbdcdbffcfcffffdfffdg152/bfdbfd9fdbfccefffeaadffcafdef",
  "ffbfbfffffffefbfbfcffffffdefeg11/dfe8ff9g13/cfbdfffffffffbffafdffdfff8ffbfeaaffffcadg3",
  "5/dffcg24/cfffffffdg19/ddffffeeeffffcg10/eefffffefffffeeg16/cg12/bfbbffbfbbfffedeffbbf",
  "affbabeg16/bffffag16/9bbbff9abbfffeg22/dfdfdffedfffffffffbf9fffdf9ffffffeg12/ddffdffdd",
  "fdffffeg34/dg21/ddffdfcdfedg13/cffffffdfedffddffffddfdfeffefffdffdfffffff"]

/-- Packed bitset 35 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask35 : Nat := sunMask% [
  "g19/eg54/eg10/eg16/eeg24/eg25/bg11/dfff8ffeg16/bffeeg17/9g19/9g17/dg15/8fffffeg178/dff",
  "fcfefffeffbg10/eg24/dffdffffffedfffffcg16/dddfffffffffddfffdffbfffdfdg17/bfdbffffffdff",
  "ffffffefefddfffffbbg16/dg18/bfbffdfffeffeg20/effffeffffffddfffffffbdffffffffdffdeg25/e",
  "fefefefafeffffbg36/dfffffdfffffffeffbbg29/dfffb9g11/9cg17/bg14/bffffffffbg38/dffdfffff",
  "bg53/dg10/bffdffbg37/effffffffb9fffffffffdfffffcabfffffffecfabg14/ddfdg210/eg18/effbg2",
  "9/bfffffbbeg17/eg21/bffffffbg151/dfffffddbffbg15/eg21/ddeg21/efefffffefbg18/dfdg15/dff",
  "fffdg10/eg54/effbfffffag10/bbg19/eg32/bbg13/eg304/bbg14/effefffbfbg22/bg10/bfffffffffe",
  "fafbfefbg15/efffag14/efbffffbg14/dg18/dffdcfdg23/dfffffffffcg14/dffdefffffcfffdg13/ddd",
  "g14/dg51/affffffbbg12/efeeg17/bbfffffffeffbffefffbag39/bffffffbg52/bg12/bg17/bg46/bfff",
  "ffbg33/eg28/eg25/eg29/bg17/afffffeg57/eeffffeffffffffabg10/bffffffbbfeffffeefabag39/bf",
  "fffffbeg156/ddfffbdg12/dffffffffbfffffffffbffffdffffffffbdg11/dfffffdg26/bffbffffffdff",
  "fffdfffbffffffffdffbdg39/bg14/effbg18/bffeg41/effffffffbfdg17/dg11/dffffffdfffffddbfff",
  "ffbg15/ddbg23/bfbg11/bg24/dg11/dg169/dg10/efedffeeffeg13/efffffcfffffffefeg13/ecg32/eg",
  "21/eg36/dffcg24/dfffffffdg19/ddffffeeg29/eg17/dg33/efffafeg38/dfbbffdabg27/dfdg17/9fff",
  "dg93/ddffffcdffdg13/cg12/dffffffdfdffffffffdg10/"]

/-- Packed bitset 36 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask36 : Nat := sunMask% [
  "g19/eg54/eg10/eg23/eg16/efeg22/dg17/dcffeg29/effffffffdg40/cg11/eefffffeg178/dfffdfeff",
  "feg18/eg19/dffdffffffeffffffefffffdg17/dffffdffffdffdfffdfdg19/dg11/dffffefffdg22/efdg",
  "23/dfffeffefffffffffdg20/dfdffffffdffdg38/efefffefefeg28/ddg17/dfffffffeg23/efefffffff",
  "dfffedg45/dg47/dffdg17/dg23/dg28/dffdffdfffffdfffffffffeeg20/eeffffffffdfffffffffdffff",
  "fcfffffffffecg26/dg38/dfffffdfffffefffdg24/eddg40/dffddg16/dfffffffffdeffffdeg43/eg18/",
  "eg40/eg198/dg25/deg21/cfefffffffeg21/eg13/eg12/dcfeffffffffdcffffdg65/effffffffeg31/ef",
  "ffffeg15/eg11/eg318/dg15/cffeg28/deffffffffdg10/efefffeffdffdffdg16/edfffffffffefffffd",
  "g15/dg24/dg23/ddffffffffcg14/dffdefffffcffffeg18/ddfffffffffdffffffeg44/eg20/efeeg26/e",
  "fffffeffffeffeg102/efffffeg65/eg94/eg17/eg28/eefffffeg63/effffffffeg21/effffeffffeg204",
  "/ddffffddg35/dfffffffffdg11/dfffffdg30/dfffffdfffffdg71/eg10/eg31/dg22/dffffffeffffcg2",
  "9/dffffffcffffffcg22/ccffffffffcffffffffdffdg19/dg22/dffffffeffffcg168/dfffffdffffffff",
  "dfffffdg20/dg24/dg16/dffdg14/dffdg53/dffcg24/cg28/dffffeeg23/eg50/dg10/efeg38/dfffffdg",
  "33/dffedg11/dfffdg21/ddffdffdffdffffeg56/dfffffcdffdg22/edfffffffffdfdfeffeg14/"]

/-- Packed bitset 37 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask37 : Nat := sunMask% [
  "g14/eg33/eg25/eg53/eg41/cg23/eg77/eg188/eg18/eg29/dg35/dffffdffdg25/dfffffffdg61/dg33/",
  "dfffffdfffffffffdg11/dg28/efffffefeg21/efffffffdg17/dg33/efffffffdfffedg11/dg33/dg29/d",
  "g17/dffdg17/dg23/dffffffffdg19/dfffffffffcg33/eg25/ceffffffffeg27/dg39/dg14/dg70/ddg16",
  "/dfffffffffdedfffdeg43/eg18/eg35/effffeg198/dg26/eg23/effffdffeg15/efffffeg26/dffeffff",
  "ffffdfffffdg74/eg31/efffffeg15/eg346/cfdeg26/dffeg21/effffffdfffffdg16/eg16/dfdg13/dg5",
  "5/dffcg14/dffdefffffcffffeg18/dg10/dffffffdfffdfffffdg34/eg20/efeeg26/efffffeffffeffeg",
  "209/eg33/eg25/eg17/eg29/eg69/effffffffeg26/effffeg68/efffffffdffffffeg20/effffffffdg17",
  "/dg10/dcg22/dffffffdffffffffefdfffffdg15/dfffdg13/dg29/dg57/dfffffdg71/eg10/eg54/dg11/",
  "dg17/dg11/dg13/cg23/effffffffcg54/dg13/cg353/eg33/eg86/efeg44/defffffeg26/dffedg11/dff",
  "fdfdg27/dffffffeg56/dfffffdfffdg22/edfffffffffdfdffffeg14/"]

/-- Packed bitset 38 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask38 : Nat := sunMask% [
  "g13/eeg59/eg10/eg30/eg11/effffeg36/8g22/eeg65/9ffffeffffffeg178/efffffefffeffbg45/ddff",
  "fdfcg28/dfbfffff9g23/bffbfdffffdg13/dg29/dfdbg11/bffdbffffffdg31/dffffbfdfbdffffffffdf",
  "fdg12/bg13/efafbfefafeg47/dfffffffefafbg29/dfffbdg11/dg18/bg14/9fffffbg23/9g17/dffdfff",
  "ffbg32/bffbg28/dffdffffffcg33/effffffffbdg15/caffffffffecfag28/dg35/dffffefffffffbf9g2",
  "7/bfffffeg58/bfffff9bdfffdafffeg27/dg11/eg18/effbg32/effbfeg39/bg158/dfffdfffbffbg11/b",
  "fffedg20/dfeffffdedeg13/efefffffedbfeg30/bfffdcffdfdg34/eg14/bbg17/bffffbag10/bg20/eg2",
  "9/bffbffffffeg327/defdeg26/dfdafffffffffbfffffffffefedbfeffdg39/dfdg13/dfffdg14/efffff",
  "cg23/dffffffdffcg14/dffdefffffcfffdg27/dffdffffffdg38/bfbfffeg20/efeeg17/bffffffffefff",
  "fbeffffag39/bg41/bg23/bg35/bg35/bfffffbg27/eeffffeg28/efffffffbg17/eg41/effffeafffffef",
  "fffeg58/eg35/effffag204/dd9ffbdg13/dg22/dffffff9g14/bg42/df9ffbdg12/dg27/eg15/bg14/eff",
  "bg21/efffffdg34/dffffffeffffdg17/dg11/dffffffcfbffffcffffffbg15/cebffffdffdg15/bfbg36/",
  "dfdffbdffbffdfcg325/dffcg24/efffffffdg20/dffffeeg47/cg12/bffbffbffffffffefffffbg27/ag1",
  "6/bffbff9afbg46/dfffdfdg19/dfffffffdffffffeg56/ddffdfcdfedg32/ddfdffffefffdffdfffffff"]

/-- Packed bitset 39 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask39 : Nat := sunMask% [
  "g12/eeefffffaffaffffffffbffbffffffeefffffffffbg20/effbfffffffebffag12/effffeffffffeeaf",
  "fffeefffffaffffefffaffffffffdfdfffffbfffcefcfe8e9cff8efcg13/effbffeeefeg14/bg19/9dg16/",
  "dcfffffffe9ffffedfffffcedg157/dfdfffce9f9acefefcfc9a98fd9f9dffbfbbfffffffebbbg26/ebafb",
  "edfe98fcfa9ag12/dd9bdfffffffddbffffcdfdfdf9a9g15/9ffbcddf9fcffefefdfa9afd9affffbbbffff",
  "fffefbfbffffffaddfa9efffffffffbbbfdffdfcffedg31/cdffffddffdfdfbffffdfa9ag11/bfeg11/efa",
  "fafefadcfffbbbg34/bfffffddfffffffeff99g15/bfag11/dfeffdffffbfffefa98ffffffff9fffffbffb",
  "ffffffffbbfbffbfffffbbfbg13/dfbf9fdfbfdg13/dfffdfdfbf9g32/bg12/bfffdfbf9g10/bbffffbafe",
  "eefefeg28/effffafefbbg15/eafbffffbbeefabag15/bffffffffefeffffeeg177/dffffdffaffccffffc",
  "ffffbg13/efebfcdffbbg22/bbfcfabbcg14/bbfcffffffffafffdfeffffffbbfffffbg151/dfdfdbdcbff",
  "affffffff9ffbeffedg20/dfefbdcfedeffffffffbffffcfedfcfffdaeefeg14/cddfffffffffeebfffdcd",
  "fdfdfbffffcfedag12/efffffeffffeg14/bffbffffffefffffeffefafffeg10/bffffffffbg11/eg12/ef",
  "bffbffffffefbg12/efffffefeg12/efeg15/dfcfdcg12/efdfffffeefcg20/eeddffffffcfeefcg24/cff",
  "ffddfffdfdfcedffffedcg157/ebfbg13/efafbffffbffffffffeefbbffefffffffbbfffffffffbbbfffaa",
  "bffefabffeaag14/eg13/bfffffeg21/dfdfdfeefffeeefffefcffdcfcffdg13/ccdffffdfffffefffcg13",
  "/cffddcdfffcccffdg13/dddg11/dffdffffffdg25/cffafffffffffbf9cffafdg12/effbfffffffdg15/b",
  "fbffffffeffbfeefeffag14/dbffffffffeg11/dfdbfffffaf9g10/bbffffbbg10/bbfffbg17/bbffffbfb",
  "ffffbg10/bbbfffbbg60/bffffffffbffffeafffeeeefffeag12/bffffffffefbbffeefbfffffag10/bbff",
  "feeaffffffffeffag14/efbbffffffffefeffffeefffffaafffefeg13/bdffffbg30/eeffffeefff8feg17",
  "/effd9feffdfcefff8g29/dffffffdffffffeffd8g157/d9fbbg13/d9fbg14/d9ffffdfff9ddffbdffffff",
  "ffbfbbfdfffdddg24/bffbffffffdf9fffddffffffbfbffdffb9ffffffffdffbfffffffeeefcfe8a98ffff",
  "fffffbbbg12/effaf8dcfeg10/bbbbfceefdeffa98cfaf99g12/ddfbd9ffffffcc8ffddccfdfdg17/dfbff",
  "bfcfffedfdffdfc8bffccabffffbbfbffffffccffffecebfcdcfffdg11/bffbbfbffffffddbff9g12/dfbb",
  "feffffffdf9fffffffffdfcg161/dffffccfdffecg10/ccfdg14/cdffffeeefffdfefcg14/efddfffffffc",
  "eedeg17/effffffffeg11/cedffdffddg12/eeffbffffffffefadfcc8abfffbfbfffffffccdffffffaffdc",
  "fa9g19/ddffffecafbg13/cdbbdfffffffce8g16/dg16/cc9fdaeffefefc9g12/bbbffffffddffbffefafa",
  "dcfffeffffffffbfbbffba9bfefffeg18/dfdfdfffffffcf9fffdcffdfff9a9ffcfefeffffffffbg10/eff",
  "fffeffbfeeffbfffbfbfffffffefffffeeeffffeg26/bfeeefbg13/eg12/eaffffeefffffafbffeffbffff",
  "fff"]

/-- Packed bitset 40 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask40 : Nat := sunMask% [
  "g20/ag21/eg42/ebg15/eg25/bg17/dg14/dfe8ffcff8ffcg13/effbffefffeg14/bg19/bg18/cfffffffe",
  "9g190/cffdg11/bg11/bg32/dfffffcffdg14/dffdg14/dffdg168/bg17/afffafefffbfbg34/bffffffdg",
  "10/bbg17/ag16/dffffbfffffadag14/bffbg14/bfffffbbfbg13/dfbfbfffbg21/dfbfbg32/bg12/bfffd",
  "fbfbg10/bbfffffbg41/afffbbg15/eafbffffffeefabag15/bffffffffefeg191/affefffffeg27/bg23/",
  "bffffabfeg14/bbg10/ag12/bg164/dcbffaffffffff9ffbg25/dfffbg24/cffffaeg17/cdg10/eeffffdd",
  "dfffdg10/ag57/efafffeg10/bg20/eg24/eg14/efffffffeg12/efeg17/cffcg21/efcg20/eeddffffffc",
  "ffeg26/efffffdfffdfdfceg165/ebg17/bffffffbffffffffeefbbg10/bbfffffffffbbbfffaabffffbff",
  "feaag28/bg38/eg11/eg60/eg67/cg14/9fffafdg12/effbg35/bfeffeffag14/dbffffffffeg11/dfffff",
  "fffafbg10/bg40/bfffffbffffffbg10/bfffffbbg222/bg72/effffag47/ag176/dg17/dffffdfffdg19/",
  "dfffdfdg36/dffffdg11/dg156/bffbfdffffdffffffd9ffffffbffffbbfbffffffdffffffdfbg19/bffbb",
  "fbffffffddbffbg15/bffffffffdf9fffffffffdg204/efffffefefffffeg27/dg43/efffdg16/eeg11/ef",
  "fffff8ag23/afffffag21/dffffeeag29/8g16/dg16/dfdg42/efeg21/edg27/dfdfffffffdfdfffdfffff",
  "ffdeg16/bg16/eg12/bfbg14/eg35/eefbg26/eg28/"]

/-- Packed bitset 41 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask41 : Nat := sunMask% [
  "g74/eg10/ebg15/eg13/eg11/ag17/dfffffffbffffffdffffddff8ffcg13/effbffeeg17/bg19/9g17/dd",
  "ffffffff9g190/cfffcffffffffbg10/eg35/dfffdfcfffeg12/dd9fffffffffddbfffffdfffffbg17/9ff",
  "bedffdfdg10/efd9fffffbbbg23/9efffffffffbbfffffdfcffedg31/ddffffffffdfdfbfffffff9eg13/e",
  "g11/efffefefafefffbbg41/ddfffffffeffbbg17/eg16/dffffbfffffa98g17/bg14/bfffffbffbg47/bg",
  "32/bg20/bg10/bfffffbffffffffeg28/effffffffbbg15/eaffffffbfeefabg27/eg194/efffffeffffbg",
  "13/effbffffffbg22/bfffffbbeg17/eg21/bffffffbg151/dfdfffdcbffag15/eg21/dfefffffeg15/efe",
  "fffffffbg18/dddg15/dfffffdffffffffefag54/effefffffeg31/eg39/efffffffeg301/ebfbg15/afff",
  "fffbffffffffeeg14/bfffffffffbbbfffeefffffbbffeaag34/eg21/dfdffffffffefffffffcffdcfcg16",
  "/eefffffdfffffffffcg17/dedfffdccffdg13/dddg47/cg14/dfffafdg39/bfbffffffeffbffffeffag14",
  "/dg21/dfdbfffffaf9g16/bg34/bfffffbffffffbg10/bffffffbg253/eeg35/effffeefffag47/ag157/d",
  "dffbg13/ddg17/bffffdffffffffbdg17/dddg27/bffffffdf9fffdfffffffbffffdffbdffffffffdg16/e",
  "ffdeg24/effeg21/eeeffffffffefeg28/eefffdfcfdfdg17/dffffbfdffffdffffffdfffffdfbfffffbfb",
  "g13/dfbg19/bfffbfbg11/bg12/dg11/dfdfffffffffdg169/dfdg14/ccg16/efffffeeefffffeg16/efdf",
  "fffffffdffdg27/eg12/eg20/eeg17/ceeg29/eg20/ddffffeceg29/eg16/dg16/efbffeg47/effffffffb",
  "fbbffba9g27/dfdg13/dfffdfff9ag33/efffffeg23/eg65/eg28/"]

/-- Packed bitset 42 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask42 : Nat := sunMask% [
  "g13/eefffffag53/eg10/ebg29/eg11/bffffeg12/dfdfffffbfffcffffeaf9fff8g16/effbffeeg17/bg1",
  "9/9g27/9ffffeffffffefdg163/eeffbefffffffeg14/bffffffffeg35/dffbdfcfffeg25/dg10/dfffbg1",
  "5/9ffbfdffbfdg13/9bffffbbg19/bffff9g11/bbffffdfffffdg32/dg10/dfbffffdff9g12/bfeg11/efa",
  "fbfefafefffbbg41/ddfffffffeffbbg29/dffffdg11/9effffffff9ffffffffbfffffffffbffffbfffffb",
  "bg23/bg19/dfffbf9g32/bg12/bg18/bbffffbbffeffefeg28/effffbfffbbg15/eafbffffbbeefabag26/",
  "eg188/dfffffdg24/effbfdffffbg22/bbfeffbbcg39/bbfffffbg151/dfdfdfdcbffbffffffffbffbfffe",
  "dg20/dfefbfffedeg13/efedfcfffdbfeg29/ebfffdcffdfdfffffffffdeg12/eg10/eg14/bg15/effffbg",
  "14/bg20/eg349/effbg15/eg16/efbfffeffffffffbg10/bbffffffffefabffefbg34/eg21/dfffdfeffff",
  "efffffffefffffdffdg13/ccdffffdfffffffffcg17/dedfffdcfffdg27/dffdffffffdg25/cffefffffff",
  "ffbf9fffafdg23/dg15/bfbfffffffffbffeffffag36/dffbg24/bg11/bffffbg17/bfffffbffffffbg10/",
  "bffffffbg69/bffffeeffffeeffffebg23/bfffeeg18/bfffffefffffffffeg31/effffeefffffaffffeg8",
  "6/d9ffffdfcffff8g29/dffffffdfffffffffdeg158/9ffbg13/ddfbg14/d9ffffdfffbffffbfffffffffb",
  "fbbg44/9fffdfffffffbfbffdffbfffffffffdffbg27/bbg16/bfbg14/bbbbfffffffffb9bg31/d9fffddd",
  "fffdg17/dffffbfcfffefffffffcebfffcebfffffbffffffffccfffffcebfdfffffdg15/bfbg38/dffffff",
  "fffdfcg309/eeg14/dffceeg23/efffffedg20/dffffeeg29/eg17/dg16/efbffefffffeffbg21/dffffff",
  "ffafbg14/bfbbffba9bg42/dfffdfff9ffffffffeg150/"]

/-- Packed bitset 43 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask43 : Nat := sunMask% [
  "g12/efefffffeffeg65/eg26/eg20/effffffffdfdfffffffffcffffecfdfffcg16/efffffeg38/dg26/ed",
  "ffffeffffffcfdg163/cefffefffffcfefffeg19/eg29/efffffdfffdfcfffeg25/dg10/dg168/eg11/efe",
  "fefefefeg58/ddg34/dg10/edeffffffffdg46/dfffffdg23/dg78/eefeg35/efeg18/eeffffffffeefefe",
  "g26/efffffeg453/dfdfffdcg12/dfffeffeg21/dfefffffeg20/dffffffefeg27/effffdcdfffdfffffff",
  "fefeg18/effffeg35/eg35/eg349/eg16/efeg47/eefffffffffeeg35/eg21/dfffdfeffffeeffffefcffd",
  "cfdffdg14/efffffdfffffeg17/eg10/ccg40/dg25/cffeg11/dcffefdg12/eg43/effeg36/dg431/dffff",
  "fffffdeg158/dg16/ddg16/ddffffdfffffdg22/ddg36/dfffdg12/dg154/dffffffcfffefffffffecfffc",
  "ceg15/ccfffffcfffefeg60/dfffffffffdfcg309/eeg17/ceeg23/efffcfeg21/dffffeeeg46/dg16/eef",
  "ffeeffefefcdg30/efefcg19/eg44/dcffdfffdefffdg154/"]

/-- Packed bitset 44 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask44 : Nat := sunMask% [
  "ff57d7fe46ff6e46f57ec6d4ffffff7e46d46fe6ff6ed7d46e76f56f56d4fe6ef66e66f6fecfd4ffffdd6e",
  "46d4fecedceecfdc7f57d5ffffffff47d4eecedf7fc6f46ef6f6ffffff5ddfdf6cffff5f4ffffc4fdf4c4f",
  "ff7fffff4ccfdffcffdffc6fffffffffee6fff6e6g15/5c4fdffccfffccffdf5d5fdf4dffdffc4fdf4cffd",
  "f7fefff5dffdfffffffdfdfdf6c46f54e46f45c46d4cc66d4fffffffec6df5df7f54c66f46d56d46e66f66",
  "e66f6ff46dfcce6ddfc46fffeeefecccedc5d57dd4df6dffe46d44cd6df7fd6dc6cf6f6ffffff5d5fff6e4",
  "ff4fffffc7e6ff66e6ff67f6fff4ccfffffffff4ceffcg12/6f6ff6fe6ff6dcfffdec4ff4fccffcddeffc5",
  "d5ff54dfffcfc4ff64fcfffffffff5ffff5ffffff5d5fd77fd7fd5f77f5fd57dd5f57d57d57f55df7df5dd",
  "7d55d7ff57d57d57f7ff77f77f7ff5fd5fdf7dd5d57d5fddfffdddfdd7d57d55ffffdfd57d55df7df5fdff",
  "55df7d5ffffff5f57d76e46f4ffffff5e56f46ef6f67e46d44ec6df4ff6d4ceeefeffdedc7e66ff6e66f6f",
  "e47d4cfe6dd4e46d4fedefdffcfdc7f77f7fff6ddfec6d4ffcedf5fc6d44ff6d4ffffff5d57d76c66f4fff",
  "fff5f46d44c4edcfccedcfce6df4cd6f44c6ef46dd6dfeee6f6ffffffff46d4ddffdd4c46f4fccfdcccced",
  "f5dfff56df6ddfd57d5ffffff5fc6f4ccfedcffffff7fd7d76c46f46ee6f47c4fd47d57d5ffffff6cc6fff",
  "fffff6c76f4fd56df7f77ffee66f6ff46d4ece6dd6c56d4fcdedceccedc7d57d56df6defc46d4g12/6ef7f",
  "6fffffffff7dffcfff4fffffffef6d4fcf7d4fffffffef6dffdf6d6fcf6f4fdf6f4fef6f6fef6f6fef6d4f",
  "df7fffcf6d4fcfedcfcfedcfdf7d5fff6dcfcf6dffff6dffff6d4fcf6f4g294/5d57d7eceeff7ec7f67e6e",
  "f64c46d67cc6d66ef6ff4dd6d6fc66f66d56d6ff77fffffffffe46d6cfeedf6e66f6fccedecceede5f57f7",
  "4ff6defc46d64ccfdf5feffe4ff7d6g12/7e76ff7e7ffeffffff7ef6fe7e76fe7ffeff7ef6fefefefe7f76",
  "fe7ef6fefe76feg12/7e77fefefefefefefe7f77ff7ff7fffefefe7ef6ff7ff6ff7eg12/57df6e66f6fe46",
  "fcffffff5c46d47c46d44cc6df4cded4ff66f46d56d4eeeefefffffffe4ed4cce6dd4c46d4ffffffcccedc",
  "5d57d54df6dcfc4fd44cc6df5fc6f4ccfedcg156/eccefcg12/4d46fc7c46fc4cc6dffed6dc5ee7fc6d56d",
  "c6e66fe6e6efffecedccce6df4c46dcfccedcfdcedc5d5fdd4ff6dcfc46dcffffffffc6dc5df7fdffffff5",
  "df7df6c56f6cedefc7e7efe6df6df7f56f44cd6df6cd6d45d76f66d56d46e7ef6fffffffe56d4ccf6fdec5",
  "6d4fcdfdfccdedc5d57f54df6fcfc56d45dd7df5fd6d4dcfedcffffffdf57f76f46f44f4ff4df66f44f46f",
  "5ffffff4fe7ffffffff4f66f4ffffffefefff6f66f6fff7f5cfe6fd4f46f4ffcefccfcefc5f5fff5ffffdf",
  "fc6f6cfceff5fc6f44ff6f4ffffff5df7f7fdf7fd5ff7f55df7f55df7fdfdf7f7fdffff5df7f55df7fdfdf",
  "ffd7ff7f77ff7f7fff7fdffffff5ff7f5ffffffddfffd5df7f5fff7fdfff7f7ffffff5ff7f55dfff5g150/",
  "5f5fd7g12/7f66f66f46ffffcedc5ff6df6ff6f64f66fc6f56f66f66ff6ff6ffff46d4cfe6dd4f46d4ffce",
  "dccfcedc5f7fd5ffffffff57d54fc6df5fc6d4cffedcg150/5dffd7fddfff5fdff75fffd75d5fd7fd7fd75",
  "ddfdfdddfff5d7ff77d5fdfffffff7f7ff7ff5fd7ffffff5f5fd7ffdfdfdddfdf5d7ff75dffdffd5fd7dfd",
  "fdf7fdfd7fdffd7ffffffdddfdf7d77f77f57f7ffffff5dd7d77d57d77fffff5ff7f75d77f77df7d77f77f",
  "f7f77f7ff57d7ddffdf5d57f7fddfdfdddfdf5d5ff75ff7fffd57d75dd7ff5fd7d75ff7dfffffff5f57f7f",
  "e46f4ffffffdec7f44e46f47e66f64ec6ffcedefc4e66f46f56f5ff77f76e66f6ff77f5g13/ecefedffefc",
  "5f57ff4ff6fcfec6f64ec6ffdfcef45ff7fdffffffdd57d7ffffffce46f6fc66f47ee6f67cf7dc4cc7df4c",
  "d6f44c66ff6d56d46e66f66e66f6fe46d6cceffd4c46d6fccedcfccefc5d57d56ff6fefc6fd4ffffff5ff7",
  "d54cffd4g151/d57ff6e6fffffffff7d5fdf6c6edf7c76df7ef6fffffffffc66ff6df6df6e66ff6f66ffff",
  "ffffece6ff6e66fffddfdfecceff7d57df6df6dffef6ffffffff7fd6df6cf6ffffffffdd5fd76c5ff4effe",
  "fe5c5ef4cc5ed47c5ed54cdedfccffd44c7ef46dffd46f7ef6fe7ef6fe5ed7dcfefdfffffffddffdffffff",
  "5d5ff54ffedeffffff4cdeff5fded44cfed5ffffff7f77f76cf6f44e46f45cf6dc4cf7dcfcdedccccfdfff",
  "ffff4c66f66d57dc6e6ef6fffffffe4fd4cdeedd4c46d5fccedccccedc5d57f5fdfedcfc46d44cc6dfdfc6",
  "d44cf6d4ffffff"]

/-- Packed bitset 45 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask45 : Nat := sunMask% [
  "7f57d76e46ff6e46f57e46d4ffffff7e46d46ee6ff6ed7d46e76f56f56d4fe66f66e66f6fe4fd4ffffdd6e",
  "46d4fecedceecfdc7f57d5ffffffff47d4eecedf7fc6f46ef6f6ffffff5d5fdf6cffff4f4ffffc4fdf4c4f",
  "df7cffdf4ccfdffcffdffc6fffffffff6e6fff6e6g15/4c4fdffccfffccffdf5d5fdf4dffdffc4fdf4cffd",
  "f7fefff5dffdfffffffdddfdf6c46f54e46f45c46d44c46d4fffffffcc6df5df7d54c66f46d56d46e66f66",
  "e66f6ff46dfcce6ddfc46dffeeefecccedc5d57d54df6dffc46d44cd6df5fd6d44cf6f4ffffff5d5ff76c4",
  "ff4fffffc7e6ff66e6ff67f6fff4ccfffffffff4c6ff4g12/6f6ff6fe6ff6ccfffd4c4ff4fccffccccffc5",
  "d5ff54dfffcfc4ff44fcfffffffff5dfff5ffffff5d5fd77d57f55f57f5fd57d55f57d57d57f55df7df5dd",
  "7d55d7ff57d57d57f77f77f77f7ff5fd5fdf7dd5d57d5fddfdfdddfdd5d57d55ff7ddfd57d55dd7df5fdff",
  "55df7d5ffffff5f57d76e46f4ffffff5e46f46ef6f67e46d44ec6df4ed6d4ceeefcefdedc6e66ff6e66f6f",
  "e47d4cfe6dd4e46d4fedefdfecfdc7f77f7fff6ddfe46d4fecedf5fc6d44ff6d4ffffff5d57d76c46f4fff",
  "fff5f46d44c46d4fccedcfcc6df4cd6f44c66f46d56df6e66f6ffffffff46d4ddf7dd4c46d4fccfdcccced",
  "f5dfff54df6ddfd57d5ffffff5fc6f4ccfedcffffff7d57d76c46f46e46f47c4fd47d57d5ffffff6cc6fff",
  "fffff6c76f4fd56df7f77ff6e66f6fe46d4ece6dd6c56d4fcdedceccedc7d57d56df6dcfc46d4g12/6ef7f",
  "6fffffffdf7d7fcfff4fffffffcf6d4fcf7d4fffffffcf6dffcf6d4fcf6f4fdf6d4fef6f6fef6f6fef6d4f",
  "df7ddfcf6d4fcfedcfcfedcfdf7d5fff6dcfcf6dffff6dffff6d4fcf6f4g294/5d57d7ecceff4e47f67e66",
  "f64c46d67c46d66ef6ff4cd6d6fc66f66d56d6ff77fffffffffe46d6cfeedf6e66f6fccedecccede5d57f7",
  "4df6defc46d64ccfdf5fcfd64ff7d6g12/7e76ff7e77feffffff7e76fe7e76fe7ef6ff7ef6fefefefe7f76",
  "fe7ef6fe7e76feg12/7e77fefefefefefefe7f77ff7ff7fffefefe7ef6ff7ff6ff7eg11/d57df6c46f4fe4",
  "6f4ffffff4c46d47c46d44cc6df4cd6d4ff66f46d56d4eeeefefffffffe46d4cce6dd4c46d4ffffffccced",
  "c5d57d54df6dcfc4fd44cc6df5fc6d4ccfedcg156/eccefcg12/4c46fc7c46fc4cc6dffcd6dc4c67fc6d56",
  "dc6e66fe6e66fffecedccce6dd4c46dcfccedcfccedc5d5fdd4ff6dcfc46dcffffffffc6dc5df7ddffffff",
  "5df7d76c56f4cedefc7e76f64c56df7f56d44cd6df4cd6d44c76f46d56d46e76f6fffffffe56d4ccf6fd4c",
  "56d4fcdfdfccdedc5d57f54df6dcfc56d45dd7df5fd6d4ccfedcffffff5f57f76f46f44f4ff45f46f44f46",
  "f5ffffff4fc7ffffffff4f66f4ffffffefefff6f66f6fff7f5cfe6fd4f46f4ffcefccfcefc5f57ff5ff7fd",
  "ff46f4cfceff5fc6f44ff6f4ffffff5df7f7fdf7f55ff7f55df7f55df7f5fdf7f5fdf7ff5df7f55df7f5fd",
  "fffd7ff7f77ff7f7fff7f5ffffff5df7f5ffffffddfffd5df7f5fff7fdfff7f7ffffff5ff7f55dfff5g150",
  "/5f57d7g12/7f66f64f46ffffcedc4ff6df6ff6f64f66f46f56d46f66ff6ff6ffff46d4cfe6dd4f46d4ffc",
  "edccfcedc5f5fd5ffffffff57d54fc6df5fc6d4cffedcg150/5dffd7fddfff5f5ff75dffd75d5fd7fd5fd7",
  "5ddfdfdddfff5d7ff77d5fdfffffff7f7ff7ff5fd7ffffff5f5fd7fddfdfdddfdf5d5fd75dffdffd5fd75d",
  "dfdf5fdfd7fdffd7ffffffdddfdf7d57f75f57f7ffffff5d57d77d57d77fffff5ff7d75d77f77df7d77f77",
  "f77f77f7ff57d7ddffdf5d57f7fddfdfdddfdf5d5fd75ff7dffd57d75dd7ff5fd7d75ff7dfffffff5f57f7",
  "fe46f4ffffff5e47f44e46f47e66f64ec6ffcedefc4e66f46f56f5ff77f76e66f6ff57f5g13/ecefccefef",
  "c5f57f54ff6fcfe46f44ec6ff5fc6f45ff7f5ffffff5d57d7ffffff4e46f4fc46f46e66f67cf7d44cc7df4",
  "cd6f44c66ff6d56d46e66f66e66f6fe46d4ccefdd4c46d4fccedcfccefc5d57d56ff6fefc4fd4ffffff5fd",
  "7d54cffd4g150/7d57ff6e6fffffffff7d57df6c46df7c46df6ef6fffffffffc66ff6df6df6e66ff6e66ff",
  "ffffffece6ff6e66fffddfdfecceff7d57df6df6dffef6ffffffff7fd6df6cf6dfffffff5d5fd76c5ff4ef",
  "fefe5c5ef44c5ed47c5ed54cdedf4cffd44c7ef46dffd46e7ef6fe7ef6fe5ed5ccfeddfffffffddfddffff",
  "ff5d5fd54ffedcffffff4cdedf5fded44cfed5ffffff7f77f76cf6f44e46f45cf6d44cf7d4fcdedc4ccfdf",
  "ffffff4c66f46d57d46e66f6fffffffe4fd4cce6dd4c46d5fccedccccedc5d57f5fdf6dcfc46d44cc6df5f",
  "c6d44cf6d4ffffff"]

/-- Packed bitset 46 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask46 : Nat := sunMask% [
  "ffdfdfff5fff6f4ff5ffcff6ffffff7e7fd4ffffff6edfd46e7ff7ff5ff4ffffffff7fffffeff7fffffffe",
  "dfdcfeefdfffffff7f5fd5ffffffffcff6eecfdf7fcfff6efff6ffffffffdfdf6effff5fcffffecfdffecf",
  "ff7g12/efffffeeg33/decfdg17/dffffffffecfff4effff7fefff5fffdg157/6efffcfffffcfefffeffff",
  "ff7g17/5g24/effffdcfffffcfffefffffcg19/dg30/dfff7fd7fd5f77f5ff57fdff5fd5fd7fffffffff5f",
  "dfd55d7ffd7d57d5fffffffff7f7ff7ff7fdfffdfffffffdg10/7f7ff7fffffffdfff5ffffff5fdfff5df7",
  "d7ffffffff5fd7fefef4fffffffe5ef4fefef6fe7ed4fffffffffedcfeeefeg14/7ff7ff6ff7fffffffeff",
  "dcfefffdffffffff7ff7ffffffffcff5ffcedfffdfdffffed6ffffffffdff7ff6ff7ffffffff4ff5fd4fff",
  "fdfffdg13/d7ff5fdg18/eff7fdffffffdffdfdfffdfffffffdfff5g11/7g24/7ff7f7ffffff6eeef6g11/",
  "7g18/6f76f6ff76g10/77f7ff67f7eefffffefefefefffeffffff7f77f7ffffffffeff6g456/5f57f7ecee",
  "fffecffeff7ff7fc6ef77eg10/4ddff6fd66f76d56f6g13/ef6f7cffffffeeefffeeffeffffffdf57f7fff",
  "ffffeeff64cdfff5fefffdff7f7g12/7f7fff7f7ffeg17/effffff7g10/e7f7ffeg29/efffffeffffff7f7",
  "g14/e7fffff7g19/77ff6e66fffff7fffffffffe6ff7fe7ef7ffffff6ffff7ff66f7g19/e6ef7fffffffee",
  "eg16/77f7fffffffefff76fe6ff7ff6ffeefeg159/efeg16/efff7efefffffffffefeff7ef7ffeffeg16/e",
  "efffefefffeeffffeefffffffff7g41/5ff7df6c56feeefefefefefefdfedf7ffefeffffff6efeff5df7ff",
  "6d57fcg13/e7effedfefdfcffdffeg10/5d57fffffffffcdffcdfd7df5fd6dfddffdfffffffff7ff76f4ef",
  "44f4ff4ff7ff5ffcefdg18/4f6efcg14/7ff7fffff7ffffffffeffeffeffcffffff5f5g14/6ffceffdffff",
  "f4ffef7g15/7fdfffffffdf7f5fdfffdfdfff7ffffffddfff75df7fdfffffdfffffffff7fffff7g26/5df7",
  "f5g11/7ffffff5ff7fffffff7g150/7f7ff7g14/6g26/6dfeffc6f7ff6g17/7fffffdffffffffefdefffff",
  "f5fffd7g11/7ffffff5fcfdfefffdeg157/ddfff5fdg10/ddfd7ff7ff7fffffffddfff5dfff77d5fdg15/7",
  "ff7g24/7f7ff7fffffffddff7dfffdf7fdfdffdffd7ffffffdfdfdf7d77f77f57f7g12/7dffd7g12/5ff7f",
  "77df7d7ffffffff77f7fff7f7ddffffdfdffffdffdfffffff5d5ff7fffffffddff7dddfff5fffdg13/5fff",
  "f7fef6f4fffffffefffefefef67efef6ffffffcefefccefefc6ff6f5fffffffff7f7fff7f7g13/efffefff",
  "fffdg16/6ffffffdg17/dfffdfffffffcefefefcfefefefeffffffdcffffff4cfefefcffff6dfedcg13/ef",
  "effccfffddfffdefefffeffffff7dffddfffffffdfffdffffff5fffdfdfffdg157/6e7g10/d5fdffc7eff7",
  "c7fdg15/76ff6df6dfffffffff7g10/dfffffefeg14/7d57dffffffffeg16/7dg10/df7fdfeeffffefffff",
  "fc5fffffffff7e7fdg13/4c7fff6dg18/7ffffcg11/dg10/5f5g15/ccdfffffdfff4cg154/"]

/-- Packed bitset 47 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask47 : Nat := sunMask% [
  "ffdfdfffffffffdfffffdffeg10/dfffffffefdg14/dg28/deg26/dffeefdfdfffdfffeg23/dfcfffffcfd",
  "fffcg23/eg33/dfffdg27/cfffdfffffffefffffffdg158/efffcfffffcfefffeg49/effffdcfffffcfffe",
  "g25/dg179/efffdfffffffefefdg25/efeg67/dffffdg10/edfffffffffdg28/dg47/dg77/eeefeg30/eff",
  "ffeg20/efffeefffffefefeg26/effeg458/dffffcfffffedffefffffffffeg50/dffffffefeg27/efffec",
  "cdfffdfffffdg28/eg35/efffffeg29/eg62/eg17/eg23/eg23/eeg10/eeg34/eg12/eg159/eg18/eg22/e",
  "g24/eefffefefffeeg61/dffefffefefefefefefefdfedg14/eg12/dffcg13/efeg40/dfffdfdfdfdfdfff",
  "ddffdg15/cffcg15/efdg56/effeg29/effffffdfffffdg353/eg71/dfffffefffdg159/dg16/ddg16/ddg",
  "10/ddg59/dfffdg12/dg161/efffcfffffffefffffeg16/ceffffeefefeeffefdg66/dg32/efefffefefff",
  "eg26/effefcg15/eg13/eg29/dg175/eg11/dffdffcfeg23/effedfedg20/dfffffefeg27/eg17/dg14/df",
  "feg11/ddg13/dg13/efffffeg24/cg40/ccdfffffdfffccg154/"]

/-- Packed bitset 48 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask48 : Nat := sunMask% [
  "ffdfdfffffffffcg16/efffeffffffffdg14/dg14/eg10/effdfffffdg21/cffeffffffffcffffeg12/dfd",
  "g14/eefdfffcg22/eeg37/dg27/dffffeffffffefffffffdg157/eefffefffffffeg58/ddfffffcfffffff",
  "ffdg19/dg30/dfffffffffdffffdfffffdffdg26/dg29/dfffffffdg23/dfffdffffffdffffffdffdg14/e",
  "g11/efefdfefefefefffeg49/effdg30/dffffdg11/dfffffffffdg22/ddg52/dg11/dg65/eeffeg30/eff",
  "ffffffeg16/efffeefffffefeg28/effeg458/dfffecg19/efffeg10/ddfffffdffffffdefeg13/efeffcf",
  "fffffeg29/effffdcffffdg34/eg101/eg319/eg18/eg22/eg29/efefffeg62/dfeefffefffffffefeffff",
  "fedg27/dffcg13/effffeffefdffffdg27/dffdffffffdfffffffffdg15/effeffeg11/eeg20/efeg68/eg",
  "438/dfffffffffdg158/ddfffdfdg10/ddg16/ddffffdffffffdg58/ddfffdg12/dg12/dg75/ddg11/dg23",
  "/ddfffdddfffdg24/efffefffffffeg11/efffeg13/efffdfffffdg66/dg311/eeg14/dffcfeg29/eg21/d",
  "fffffeg29/eg17/dg14/dfeg113/dfdfffffdg159/"]

/-- Packed bitset 49 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask49 : Nat := sunMask% [
  "ffdfdfffffffff5ff5fffff7ffffff7f7ff6ffffff7fdfd56f7fffff5ffcg14/eg11/dfdfffefdg21/cff6",
  "ffffff7fefff7g310/cg18/7g17/7g29/dg16/cg59/d7ffff7ffffffff5fdg13/5fffd5fffffdg20/7ffff",
  "ffffdg35/5ffffff5fffffdfffdg12/7fffeg11/ef5fffef7g16/ddg71/5fffedg11/dfffffffffdff7fff",
  "ff7ffffffff7fffffdg23/7ff7g32/dg60/7f7g11/7g11/7g20/7ff7fff7g16/7g44/7g458/57f7ffeefff",
  "fdfffff7ff7ff6ef7g12/5ffff7ff7ff7g24/cg37/eff74fffff5feg69/7f7g384/eg16/eg30/eg23/eg66",
  "/dg37/7fffff7fffffffdffcg14/7fffeffffdffffdg27/dffddfdfdf5fdfdfdfffdg15/eefe7ffff7ffff",
  "ffffeeg20/6feg41/effeg23/6g12/6g34/7g11/7g11/7g27/7g217/7g41/7ffffffeg64/7g16/dg159/dg",
  "17/dfd7ff7ff7ffffffffdfff7ffff77f5g17/7g41/dff7dfffdf7fffffffffdg11/dffffff7g45/7g17/7",
  "g10/dfffffffdg24/7ffdfffffffdg24/4g18/7g22/d6ff7fdg15/7g19/eg23/6g332/7fdfffffff7f7g17",
  "/7fffeg77/7g299/"]

/-- Packed bitset 50 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask50 : Nat := sunMask% [
  "ffdg11/dffffffffeg20/dfdfeg37/dfdfffffdg21/dfffefdfdfffdg314/cfffffdfffffeg54/dg16/cg5",
  "6/dffdg14/dfddg12/dfffddg35/dg35/dffffffdfdfffdfffdg16/efdfffffffffefffffeg18/ddffeg23",
  "/eg41/cffdffdfffffdfdffffeg10/dfffffeg11/efffffdg47/eg11/dg642/eg17/eg14/dg35/cfffffff",
  "feg32/cg76/eg41/eg123/eg59/eg161/eg16/eg30/eg16/eefffffeffffefffffeg55/dfffdffeg11/eff",
  "ffdg25/efdffcg18/eg37/dffedfdfdfdfdfdfdfffdg15/cefedfdg12/eg22/eg35/efffffeffeg23/eg12",
  "/dg22/dg11/dg18/dg83/dg211/effeeffffeg32/efdeg32/cfdfffffdg159/dg17/dg17/dg11/dg59/dff",
  "fdfffffffdg19/dg81/dfffffffdg27/dfffffffdg22/efcg11/eg24/effffeeffefdg35/eg23/effffffd",
  "g569/cfdfffffdfffcg155/"]

/-- Packed bitset 51 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask51 : Nat := sunMask% [
  "ffffffffdfffff47f5fff7f7ffffff7f77f7ffffff7fdfd56f7fffff57fdg14/cfdfffffddffffffffefdf",
  "efefddg14/cff7ffffff7feff7eg11/dfdfffffffffdfffffffefffffcg23/eg33/dfdg29/dfffcfffffff",
  "efffdg11/dfdfdfffffff7f67f4ff66d7g18/5ff7ff6fefffff76g17/6dfeffeg10/effeffcedg10/6dfff",
  "ffff4fd6df7fdfdeg20/dffdg14/7ffe7f7g15/6g29/dffffdffdffffffffcdg19/dffe6fdg23/dfffffff",
  "fd5ffff7ffffffffdfdg13/dfdfddff7fffff5ffdg14/5fdfffffddg12/dfdfddffffff5g10/5ffffdf7ff",
  "fffdfffdg12/7g15/ef5fffef6fffff6g10/d5g11/cg16/dffffeddfffedg11/dg10/edffffff5fffedfff",
  "fff7ffffdfffffffffd7d7fffff7ffffffff77dfff5fdg16/7f5ffffffffd7g16/57dfffffdg12/dg15/7f",
  "fffdffdffffffffdff7ffffdg11/dffffffdffeffcffffddffdg21/effffffffeg16/cedfeffeffefdefff",
  "fffdcffeedfffffffeffedfffdffcg28/dffffff5fffffffff7f5g21/7d7fffffffff6g18/dg17/ddfffed",
  "g11/dg10/edffffff6g300/5f57d7ffffffffc7ffff7ff7ff4ed7g12/5ffff7ff6fffff56feg14/c6dfcff",
  "edfffffffffeffeffffdfffffff4ff6fffffff74fffff5feffeg18/7g10/efffffffffeffff77feg20/76g",
  "41/eg19/e7fffff7g331/cffefffffeg20/defeg18/effedfefdfdfffffdeffcedg10/effffdffefffffff",
  "fdfdg13/5fffdf7ffff7g30/7fdffd7f7fffffdffcg14/5fdfefffffefdfdfffffffefdfddffffffdfffff",
  "ffdff55fdfdfdfffd6dfffdfffffffff7fff7ffff77fefffff7ff7ff6ef7g18/ef6g27/efffffefffffffe",
  "ffeeffeffffffff7g10/6ffffff7fffffeg23/7ff7f7fffff7fffffffff7f7fffffffff7f77g62/7g19/7g",
  "161/7g70/dfffffdfcfffdfffffffcg22/7g11/eefffdg159/dfffdfdfffffffdfff5fd7ff7ff7ffffffdf",
  "dfffff7fffff5g19/dg17/dfdfdfdg15/dff7dfffdffffff7ffffdfffffffdfffdffffff7fff7g14/7ff7g",
  "14/7ffffffff7g16/77ffdfffdg36/77ff7ff5fffdg13/5g10/5g17/67ffff6ffffffdg14/7fdg15/7g20/",
  "dffffdffffff5ff7fffffff65ff7fffffff6dg11/dfdfdfffffffdfcffeffeeffffeefffffffeg14/effff",
  "fdefcg16/dfeffffdcfdfdfffeffeg12/effefffffffdffffffdfffdfdfffdg171/7fdfffefff7f7g17/6g",
  "33/efffffffffdfffcg33/eg155/7f7ff77ffff5ff57f5fff7dffffffdg18/7f7ffffffffdg16/dfdfffdd",
  "dfdfdfffffffffdfdg11/dffffff5dfd7dfffffffdg11/"]

/-- Packed bitset 52 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask52 : Nat := sunMask% [
  "g14/6g15/7g17/6f7fffff7g17/eg17/eg23/efffffffff7feg41/cg23/eg65/dg11/eg188/e7f7g15/7g3",
  "4/dg11/cg24/7fdg33/5ffff7ffffffffdg23/7fffff5ffdg14/5fffffffddg35/5ffffdf7fffffffffdg1",
  "2/7g15/ef5fffef6fffff6g10/ddg39/edg30/5fffedg11/dg12/7fffff7ffffffff7fffff5g29/dg17/dg",
  "20/dg20/dffdg28/dfffffffffeffcffffffffdg21/effffffffeg16/ceffeffffffffeffffffdcg20/dff",
  "cg28/dg18/5g22/d7fffffffff6g36/ddg27/edg307/5f77d7g14/7ff7ff7ed7g12/5ffff7ff7fffff56fe",
  "g15/6ffcffedg12/eg23/75fffff5g23/7g10/eg14/7ffeg20/7g62/effffff7g331/effefffffeg23/eg2",
  "1/eg13/eg48/5fffdf7ffff7g32/dfff7fffffffdffcg14/5fffefffffffffdg27/dff5ffffffdfffdffff",
  "fdfffffffff7fff7ffff77fefffff7ff7ff6ef7g18/ef6g27/eg13/effeg30/7g40/7g11/7g11/77g321/d",
  "g36/7g16/dg159/dfffdfdg11/5fdfff7ff7ffffffffdfffff7fffff5g59/dff7dfffdg34/7g14/7g17/7f",
  "fffffff7g16/7fffdfffdg36/7fff7ff5g17/5g10/7g18/7ffff6g21/7fdg15/7g43/75ff7g328/7ffffff",
  "fff7f7g17/7g381/"]

/-- Packed bitset 53 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask53 : Nat := sunMask% [
  "g14/eg15/7g17/ef7g23/eg51/7feg41/dg23/eg77/eg19/dfffffff7f67ffff6fd7g18/dfffffefefffff",
  "f7g34/eg27/7fd6dfffdfdg61/eg46/cg26/dg33/5g37/7fffffdg17/5g33/dg15/df7fffffffffdg12/7g",
  "15/ef5fffff7fffffeg11/7g11/cg51/efffffff5fffedg11/dg10/7f7fffff7fffffffff7ffff5g29/d7g",
  "16/d7g19/dg23/dffffffffdg19/dfffffffffeg33/effffffffeg16/ceffeg15/dcg16/dffffffcg35/7g",
  "11/5g21/7d7fffffffff6g36/ddg16/dg10/edg307/dfffdg15/7ff7ff5fdg13/5ffff7ffffffffd6feg15",
  "/6fffffeg26/5ff6fffffff7dfffff5feg47/77feg21/6g61/effffff7g331/dffffffffeg20/defeg18/e",
  "ffeffffffdfffffdeg15/efffffffeffffffffdfdg13/dfffdffffff7g32/dfffff7fffffdffcg14/5fffe",
  "g29/dg10/5ffffffdfffdfffffdg13/7ffff77fefffff7ff7ff7ff7g18/eg29/efffffefffffffeffeg30/",
  "7g32/7fffffff7fffffffff7f7g11/7g63/7g295/7g176/dfffdfdg11/5fffff7ff7ffffffdfdfffff7fff",
  "ffdg63/dg56/7g44/dg40/7fff7ff5g17/5g10/7g17/77ffff6g23/dg48/7g10/77g23/dfffdg15/eeg28/",
  "efffffdffcg18/efffffcfffdffffffeg15/efffffffdffffffdfffffffffdg171/7fffffffff7f7g17/6g",
  "33/eg347/"]

/-- Packed bitset 54 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask54 : Nat := sunMask% [
  "ffffffffdfffff57fffff7ffffffff7f7ff7g20/57fdg14/cg19/dfefefddg14/cfffffffff7feg15/dg25",
  "/dg23/eg33/dfdg29/dfffdfffffffeg19/dfffffff7f7fffff6fdg25/6fefffff7g21/eg13/effeffcfdg",
  "11/dfffffff7fdfdfffdfdg61/eg37/dffffffffcg26/dg33/5g29/dfffdfff7fffff5g17/5g23/dfdffff",
  "fff5g15/df7fffffffffdg12/7g15/ef5fffff7fffff7g10/d5g11/cg21/efffffedg11/dg10/eg11/edg1",
  "1/dg10/7d7fffff7ffffffff77dfff5fdg16/7f5ffffffffd7g16/57g19/dg20/dg11/dfffffffdg11/dg6",
  "9/dg19/ddffffdg11/dg35/dg18/7g21/7d7fffffffff6g36/dffffeg12/dg10/edg307/dg19/7ff7ff5g1",
  "5/5ffff7ff7fffffdg17/d7g35/7ffffffffdfffff5g49/7g23/7g69/7g362/efeg21/eg13/effeeg11/eg",
  "32/dfffdffffff7g32/dffdff7fffffdg17/5fffeg17/efdfddffffffdfffffffdg13/dfffffdg19/7ffff",
  "fff7ff7ff7ff7g18/eg29/eg13/efffeffeffffffff7g23/eg34/7g11/7g11/7g63/7g308/efffdg159/df",
  "ffdfdg11/5fd7ff7ff7ffffffdfdfffff7fffff5g41/dfdg19/dfffdg30/7g45/7g65/7g20/5g10/7g18/7",
  "g26/7g17/7g32/7ff7g11/7g20/dg11/dfdffffffeg28/efffffdffcg18/efffffcfdfdffffffeg12/effe",
  "g14/dfffffffffdg171/7fffffffff7f7g17/7g33/eg47/eg176/7fffffffdg20/7ffffffffdg18/dfffff",
  "dfdfdg23/dfffffffffd7g20/"]

/-- Packed bitset 55 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask55 : Nat := sunMask% [
  "g14/5ff5fffff7ffffff7f7ff7ffffff7fffd56f7fffff5ffdg14/eg17/efdg21/cfffffffff7feff7g12/",
  "dfdg23/cg23/eg33/dfdg29/dfffcfffffffefffdg203/6g46/cg50/dffffffffd5ffff7ffffffffdfdg13",
  "/dfffddffffffff5ffdg14/7fffffffddg35/5ffffff7fffffdfffdg12/7g15/ef5fffef6g16/d5g11/cg2",
  "7/edg30/5fffedffffff7ffffdfffffffffdff7fffff7ffffffff7fffffdg68/dg20/dffdffffffffdff7g",
  "29/dffffffffdg67/ddg23/dg28/dg16/7f7g22/d7fffffffff6g36/dg28/edffffff6g300/dfdg11/d7ff",
  "ff7ff7ff4ef7g12/5ffff7ff7fffffdefeg15/effcffeg37/7cfffff5feffeg44/7ffeg20/7g62/e7g337/",
  "effefffffeg21/efeg21/eg13/eg23/eg24/5fffdffffff7g30/7fdfff7f7fffffdffcg14/7fffefffffff",
  "ffdg27/dff55fdfdfffffdfdfffdfffffffff7fffffffff7fffffff7fffff6ef7g18/ef6g27/eg13/eg39/",
  "eg34/7g11/7g11/7g83/7g238/dg49/efffdg159/dg17/5fd7ff7ff7ffffffffdg11/5g62/7dfffdffffff",
  "7g12/dfffdffffff7g45/7g16/77ffdfffdg36/7fff7ffffffdg13/5g10/5g18/7ffffeg21/7g17/7g43/7",
  "fff7ffffffffdg319/7fffffffff7f7g17/7g81/eg299/"]

/-- Packed bitset 56 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask56 : Nat := sunMask% [
  "ffdfdfffdfffff57fffff7f7ffffffff7ff7fffffffff7d5ff7fffff77ffff6ff7ffffffffeg11/dffffff",
  "fddffcfddg26/effdg156/dfdfdfffffff7f7fffff7fdg25/6feff4ffffffff66g14/eff6ffff56fffffff",
  "effcedg15/66df7ff6ff7fdfdcg41/eg18/eg46/cg36/dg22/d5f7g11/dfdg13/dfffddfffffd7f57fd7ff",
  "ff7ffffffff7ffffffffd5f57dfffffffffdfddg15/7dfffffff5fffffdfffdg10/7f7fff7f5fffffffff6",
  "f5fffef67ffff6ffffffdff7d5eg10/cg15/7fffff6ddeff6g12/ddg16/dffffeff7ffff74fffdg10/7f7f",
  "ff7f7ffffffff66d5ffcedcfffffefffffffff7f5ff7ff5fff6ffffe6g10/77ffffffdfff77ffffffddfff",
  "eg36/dg10/7g22/5g23/7ffdfff7ffff7g11/7ffffff7ddg10/ddffffdg17/dg28/7dg16/7f7ffffdg16/7",
  "d7fffffffff6fffff7f7fffffffff6fffff7fffff6dfffffdffffedg16/edffffefffffff6g300/dfdffff",
  "fffff7ff7ffff7ff7ff5ff7fffff7g11/7ff7ff7fffffffff7g14/dfffff7f77g28/57ffffffff5g46/eg1",
  "2/7g10/e7f7g63/7g11/7g325/eefefffffeg21/efeefeeg14/effeffeg13/eeg44/5fffdffffff7ffffff",
  "ff7g21/7fdffd7f7ff77fdffc6ffff7ffffffff7fffeffffdg32/5fdf7fffff7fdfdfdfffdfffffffff77f",
  "fffffff7ffffffff7f7ff6ef7g18/6f6g11/eg12/7ffeff6g10/efffeffeg17/6g14/6g32/7f7g11/7ffff",
  "fffff7f7g12/7ff7f7g65/77g155/dfdfdg21/4g18/7f7ffeffeeff7feef6g12/7ffcff7dfcfffdg43/dff",
  "fdg151/dfffdfffdg14/7ff5fd7ff7ff7ffffffdfdfff7f7ff77f5g17/7g11/dfdg29/dfffffff7ffff7g1",
  "2/dfdfdffff7f7g14/dfdg28/7ffff7g11/77ffdfffdfdf57ffffffdg22/7dffff7ffffdfdfdg11/dg10/5",
  "g11/7ffffff7ffffeg17/c6ff7fffff7f7g57/7ffffffff5g11/dfdfffffffffdfdffffffefdffeeg14/df",
  "dffdffefffefdffcg18/cffffdcfdedffffffeg20/efdg13/dfffdg171/7fffffffff7f7g17/7fff6g23/e",
  "fffff6g41/7fffff6g164/7f5ff57fffff7dffffffdg18/7f7ff77fdffdg18/dfffdd5f57ffffffddffdfd",
  "dg14/7fdffff7ffdffffdg12/"]

/-- Packed bitset 57 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask57 : Nat := sunMask% [
  "ffffffffdfffff57fffff7f7ffffffff7ff7g11/5ffffffff77g16/eg11/dg11/effdg26/eg161/dffffff",
  "fff7f7fffff7g27/7g37/defffffffeffceg20/7ffeff7fdffeg60/eg46/cg59/d5g29/dffffdffffffff5",
  "ffdg14/7ffffffffdg14/dffdg24/5fffffdg16/7g15/ef5fffff7g12/dffff5eg10/cg21/efdg17/dg21/",
  "eff7ffff74g31/7g29/7g23/7g95/7g30/7g16/7g20/dg482/dfffffffff7ff7ffff7ff7ff7ff7g17/7ff7",
  "g27/dg37/5fffffffff5g73/7g63/7g346/eg21/efeg18/effeg16/eeg55/7ffffffff7g21/7fdfff7f7ff",
  "fffdffcg14/7fffeffffdg32/5fff7fffffffdfffdg13/77ffffffff7ffffffff7ffff7ff7g18/7f6g24/7",
  "g16/effffffeg32/7g32/7f7g11/7g11/7g83/7g203/7g30/cg217/dg14/7ff7ff7ff7ff7ffffffffdffff",
  "f7fffff5g17/7g80/7g62/7g11/dg68/5g18/7g26/7g65/7ffffffffdg319/7fffffffff7f7g17/7g81/7g",
  "299/"]

/-- Packed bitset 58 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask58 : Nat := sunMask% [
  "ffffffffdfffff57fffff7g10/7g13/dfffffffff77g16/eg19/dfffefdg187/dfffdfffffff7f7fffff7f",
  "dg25/6feg27/efffffffdffffffffeffcfdg19/7fffff7fffdeg60/eg46/cg60/5g13/dfdg13/dfffdffff",
  "fffff5g17/7g23/dfdg25/7fffffffffdg28/ef5fffff7g16/d5g11/cg21/edffffeg12/ddg21/efffffff",
  "7ffffdg10/7fffffff7ffffffff77d5ffdfdg16/7f5fffffffff7g16/77ffffffdg11/ddg40/dg33/7g23/",
  "7ffffff7g16/7g20/dg51/7dg16/7ffffffdg16/7dg10/6g36/dffffeg23/eg308/dg11/7ff7fffffff7g5",
  "4/dg47/5g73/7g432/efeg18/effeffeg13/eeg44/dfffdffffff7g66/eg51/dfffffdg10/7g17/7f7ff7f",
  "f7g62/effffffeg67/7g11/7g11/7g83/7g156/dfffdg40/7g11/7g24/dg53/dg151/dfffdfffdg14/7ff5",
  "fd7ff7ff7ffffffdfdfffff7fffff5g91/dffffff7g45/7g17/7ffffffdg40/7g20/dg10/5g18/7g26/7g8",
  "6/dg11/dfdffffffeg28/effffffffcg24/cfdefffffffeg40/dg171/7fffffffff7f7g17/7g258/7fffff",
  "ffdg18/7f7ffffffffdg18/dfffdfdfdg29/7ffffff7g20/"]

/-- Packed bitset 59 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask59 : Nat := sunMask% [
  "ffffffffdfffff57fffff7g10/7g12/7g10/77ffff7g11/eg23/eg191/dfffffffff7f7fffff7g27/7g13/",
  "7g23/5g11/eg21/7fffff7ffffeg60/eg46/cg60/dg43/dffffffff7ffffffff7fffffffffdf57g79/7g18",
  "/dffff5g36/eg41/7ffff7g21/7g10/77g23/7ffff7ffffff7fffff7g10/77g10/77g82/7g47/7g90/7g23",
  "/7g11/7g17/7g11/7g356/7ff7fffffff7g39/7g14/dffffffff7g29/7ffffffff5g73/7g432/effeffeg1",
  "4/effeffeg13/eg56/7g48/effff7g12/eg67/7g18/7f7ff7g48/7fffffeg10/effffffeg17/6g47/7f7g1",
  "1/7fffffffff7f7g15/7f7g65/7g201/7f7fffffffff7ffeg17/cg217/dg14/7ff7fffff7ff7ffffffdfdg",
  "11/5g29/dg66/7f7g45/7g17/7g11/7g29/7fffff7g50/7ffffeg21/7fffff7g388/7fffffffff7f7g17/7",
  "g285/7f7ffffffffdg18/dfffffdf57fffffffdg20/7ffffff7g20/"]

/-- Packed bitset 60 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask60 : Nat := sunMask% [
  "ffffffffdfffff57fffff7f7ffffffff7ff7g11/5ffffffff77ffff6ff7ffffffffeg11/dg11/eg32/dg15",
  "8/dfffffffff7f7fffff7g27/7ffff5ffffffff6g23/5ffffffffeffeg17/6fff7fffff7ffffcg60/eg46/",
  "cg62/7g41/d7fffffff7ffffffff7fffffffffdf57g29/7ffffffffdg22/7g17/7g18/dffff5eg10/dg23/",
  "dg42/7ffff7g32/6g29/7g11/eg11/7g657/7ff7fffffff7g29/7g24/dffffffff7g29/7g68/7g10/e7f7g",
  "63/7g368/effefeeg14/effeg16/eg87/7g11/7fffff6g17/effffdg42/7g19/7g18/7ffff7g23/6g11/eg",
  "12/7fffffeg10/effffffeg17/6g47/7f7g11/7g11/7g12/7ff7f7g65/7g182/7g20/7ffeffeeffffeef6g",
  "15/eg217/dg14/7ff7fffff7ff7ffffffffdfff7f7ff77f5g17/7g11/dg68/7g50/7g11/7g11/5g87/7g22",
  "/c6ff7fffff7g388/7fffffffff7f7g17/7fff6g23/eg218/7ffff57fffff7g26/7f7ff77fdffdg18/dfff",
  "fdff57fffffffdg27/7g20/"]

/-- Packed bitset 61 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask61 : Nat := sunMask% [
  "ffd7f7ffcfffff57f5fff6f6ffffffff7ff7ffffffffdff5ffffffff76feffeg23/ceg10/cffcg15/7ffff",
  "eeffffc6f5g168/7f7fffffffffefeffeg18/7ffff7ffffffff67f7g20/67fffffffeefeg17/e7ff6fffff",
  "7ff7feg23/cg11/eg24/cffffcg24/dg16/cdffffcg50/dffdff7ff7ff77ffff7g15/dffff5fffff5g11/7",
  "ffffffff7ffffffffddf57ffffffffdfdffdg15/7ffffffffdg19/7ff7fffef5ffffffff7ffdeffeg14/df",
  "fff5cfefffffdefdfffeg10/6g23/effdg14/ceffffeeff5fcef5g14/5fffffeg11/6fffffeg23/6g11/eg",
  "11/6g11/5g636/7f7fffeff7ff7f7fffff7fffefeg17/7fffff7g24/cffffffff6ffffffffcffefeg15/ef",
  "f6g10/eg24/7f7g14/eg12/7g10/e7f7g38/efffffeg18/7g25/77fffffefffff7g10/7fff7f7fffffffff",
  "7fffffff7ffffffefffffeg11/eg23/eg26/7g170/eg14/efeefeg27/efeg14/eeffeffeffffefffffefff",
  "ffeefeg26/eefeg20/dfffdfdffdff7ffeeg17/7fffff5f7ffe6ffffc6g13/7fffcffffdff5g11/dffdg14",
  "/dfffffffff5fdffdg14/77ffffffff7f7ff7fff7ffefeeg20/6f6g11/eg12/7fffff6ffffeeffffeffeef",
  "eefeg15/6ffefeefffff7f7g21/7fdfffffffff7f5g11/7ffffffdffff7fffffdffffff7ff7f7fffffffff",
  "7g20/dffffdg24/dff7f5g158/7ff7g20/6g20/7ffeffe6fdff67f6g15/dg13/cffeg32/cg164/7ffdg14/",
  "7ff7fffff7ff7ffffffffdfff5f7ff77f5g17/7g17/dg23/dfffffffff7fdff7g23/7g20/7g26/7ff7g11/",
  "7g11/5g66/6fcg11/cffffff7g17/cffffc6ff6fffff7g11/7g19/edffeg23/6g328/7fffeffeff7f7g17/",
  "7fff6ff6g20/effeff7f76ffffffffeffeg17/7g314/"]

/-- Packed bitset 62 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask62 : Nat := sunMask% [
  "ffdg11/57f5fff6f6ffffffff7ff7ffffffffdg11/76feg26/deg10/dffdg21/effffd7f5g311/cg11/eg2",
  "4/effffeg24/dg16/cdffffdg50/dfffff7ff7ff77g20/dffff7g26/7g21/dfdg27/dg19/7ff7fffff5fff",
  "fffff7g21/dffffdffeg23/6g23/effdg14/cfffffffff5fdff5g14/dfffffeg11/6g29/7g23/eg11/5g63",
  "6/7f7fffeff7ffff7fffff7fffefeg17/7fffff7g33/6ffffffffdffeg20/7g10/eg24/7f7g27/7g10/e7f",
  "7g38/eg24/7g25/77fffffefffff7g16/7g17/7g24/eg23/eg197/eg16/eg30/eg16/eeffeffeffffeffff",
  "fefffffeeg52/dfffdfdffdfffffeg24/7f7fff6ffffcg14/7fffeffffdg14/dffdg14/dfffffffff5fdg2",
  "7/7ffff7fffffffffeg22/eg35/eeffffeffeffeeg20/efeg30/7fdg11/5g18/dffff7g48/dffffdg24/df",
  "f7f5g158/7ff7g20/eg20/7ffeffe6ffff6g68/cg167/dg23/7g11/dfffffffff7f5g17/7g41/dffffffff",
  "f7fdg26/7g20/7g26/7g26/7g66/6fcg11/eg24/effffe6ff6g37/edffeg764/"]

/-- Packed bitset 63 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask63 : Nat := sunMask% [
  "ffdfffffdfffff57f5fff6f7ffffffff7ff7g11/5ffffffff76feg26/deg10/dffdg27/ef7g311/dg36/ef",
  "fffcg24/dg16/cg59/dff7ff7ff77ffff7g15/dffffdfffffdg20/7ffffffffdg14/dffdg24/dg19/7ff7f",
  "ffff5ffffffff7ffdg18/dffffdefefffffdffdg14/6g26/dg14/cfffffefff5fdff7g14/dg17/6fffffeg",
  "23/7g23/7g11/dg636/7f7ffffff7g10/7g23/7fffff7g24/dg41/7g52/eg12/7g10/e7f7g63/7g38/7g16",
  "/7g17/7g24/eg23/eg214/effeg27/efeg18/effeg16/eeg64/7g21/7fffff7f7fff6ffffcg14/7fffefff",
  "fdg14/dffdg14/dfffffffff7fdg17/7fffffffff7ffff7ffffffffeeg20/6f6g41/effeeffeg67/7g11/7",
  "g11/7g83/7g182/6g20/7ffeffeeg23/dg49/cg167/dg23/7ff7ffffffffdfff7f7ff77f5g17/7g51/7fff",
  "f7g23/7g62/7g11/dg66/7g20/7g22/c6ff6g17/7g23/eg23/6g328/7fffffffff7f7g17/7fff6g41/eg33",
  "5/"]

/-- Packed bitset 64 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask64 : Nat := sunMask% [
  "ffdff7ffffffff57f5fff6f7ffffffff7ff7g11/5ffffffff76g28/deg43/dg168/7f7g33/7ffff7ffffff",
  "ff67f7g21/7g10/eg17/e7ffefffff7g65/effffeg41/eg62/7ff7ff77g43/7ffffffff7fffffffffdff7g",
  "29/7g28/7ff7fffff5ffffffff7g21/dffff5efefffffdffdg14/6g41/cfffffffff7ffff7g32/6fffffeg",
  "23/7g11/eg23/dg638/7ffffff7ff7f7fffff7g23/7g30/dffffffff7g98/7g11/7f7g102/7g34/7g12/eg",
  "11/eg238/eeg29/eg20/effeg16/eg53/dfffdfdffdff7g21/7g11/6ffffc6g13/7fffeffffdg32/dfffff",
  "ffff7fdg17/7fffffffff7ffff7fff7ffffeeg22/6g11/eg12/7fffffeg10/effefffeg17/6g13/7g35/7g",
  "18/dffff7fffffdg21/7g55/5g182/eg20/7ffeffeefdff6ff6g230/7ffdg14/7ffffffff7ff7ffffffffd",
  "fffffffff7f5g17/7g17/dg33/7ffff7g44/7g26/7ff7g11/7g78/7g38/effffc6ff6fffff7g35/eg23/eg",
  "328/7fffffffff7f7g17/7fff6g23/eg353/"]

/-- Packed bitset 65 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask65 : Nat := sunMask% [
  "ffdff7ffffffff57f5fff6f7ffffffff7ff7g20/7g29/deg13/eg21/effffd7f5g180/efeg38/7g21/7g10",
  "/eg17/efffeffffffff7g25/cg83/efffffeg56/7ff7ff7g26/7g17/7g18/dg61/7ff7fffff5ffffffff7f",
  "ffeg17/dffffdffffffffdffdg56/cfffffffff7fcff5g14/5g17/6g65/dg638/7ffffff7ffff7fffff7ff",
  "feg19/7g39/6g11/efeg29/eg26/7g27/7g11/7f7g102/7g59/eg236/efeeg47/effeffeg10/efffffeg29",
  "/eeg26/dfdffdff7fffeg29/7fffff6g17/cffffdg32/dfffffffff7fdg17/7fffffffff7f7ff7ffffffff",
  "feg53/eg10/effeffeefeg21/efffffff7g21/7fdg11/7g18/dffff7g81/7f5g182/eg20/7ffffff7fdff7",
  "7g67/dg191/7g11/dfffffffff7f5g69/7g76/7g93/7g89/eg764/"]

/-- Packed bitset 66 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask66 : Nat := sunMask% [
  "bbbaae3f33bff73737ff7666abbfaf33333fffffff233f2f233232f37222afffaaf3b22af33a33bbbbfbbb",
  "faea6f7f6f333f26f77333ffffff23ffa22b3e227ff7f72bb2322b322ag144/0f00f50f00f08fccfcffcff",
  "c8f88ff1f31f3g12/3f33fbffffff0ffff2fff0f8ffa6f3ffffff5f64f44f6ff41f00f8fff3f3ffffff0fc",
  "ff00f04fffff0f04fcff40f80ff88ffaf0ff56840f52cfcfd6cg18/44f56daafbfa10f12882ff38f4f5ecf",
  "2f32b88fdfb10f1284fffec11f3f8ffffff89f9aa33ffbbffffff1fff3f1bf13923f32a222ff79f889cf22",
  "e36fc44d498889f111913ffffff001010222272ffffff8aff98f09f1cfa22338888f910ff10ff7f5c10001",
  "0fbfffb89f89a00ff940006100f8014089010f080900221858ff0011b1f9ffe44458a888ffb99fbffffff8",
  "f8c89f2223b02400502ff01f28209f22323ffffff1311114f6f45560005f3b333abfafb03cf81220c890f8",
  "0014b80010220ff810f874f0f02f10ff6fd4fff9d9ffff11f13ffffff232f263b3f3301ff02fffffff18f8",
  "fffef67999ffb111f024f6fc7110f02f33f33abff8a23ffb2g18/018f222222a72f62a22226f6ffffffbbb",
  "bff3333b3ffffff2ff2a22f22b2f662a632ffaff2a2aeff2aabaaaffb3222a26f6fe632f2a2f333b3abfaa",
  "a22efb22236a22fa2a22aa2a22222a2g288/002f8c4f0f00f00f06fd4f4f888f8f115f13ffffffa00f0022",
  "2f32084f6002ff00f08f08ffffffffaff9322f224f6f44108f00f77f7789ff8f00cfc8f40f004fcf442aaf",
  "a7001ff00000f40f80f0888cfcfd4df48888fff111f3ffffff400ff03333f3fffffff2fff8f080f8g12/90",
  "00f04f6ff41008f0f333f3f9f8f8fafff20004f0ff80f088c1f20000f00f3f8cffffff041f0effffff999f",
  "9f999f9fffffff445f4c22bfba005f0902ff08fcdfccfffffff8dffdf01f084f7ffc911f08f33f3b8fff8f",
  "f0df8800ff480fff88ffffff181f48f00084ff2266f3442ffd5555f88e8ff11913fffffff40f00f22332ff",
  "5040faff18f19119f66667f8caf9ff1139ff6f44f10000f33333f9f8f8f0ff80f08408ff8f00f8f000f102",
  "02ffffff4f0ff2404ff6fcfff6c88fff51fff3g12/622ff2404fff62fffff08ffaf72ff3fffffff20ff2ff",
  "ffff500ff6f33ffbc9fffa6ffff2cf2ff2ffffffff8ff2420ff6aaeaafff4001034404ffffff8ac89f33f7",
  "33ffffff0f400022e2320f400033fff3f2c008fa62238ac8fb124042ff6f445f44c4ffffffcffcdc33ff91",
  "824402ffffff0fc02813531300f18c0f0f8880050cfccdcc89898f11913bfffffff2232b23233a4445fc0a",
  "ff1cf4a148f22b6baaabfbffffff4f6f4c500188f3333bfffffff0cf889015081f9119089108050148c08f",
  "864fcc4644cf46fccc4ec8f88g13/608862f2aa3f62ea2253fff3f988aaf2fa23ff88fb718802cfefde508",
  "806f3bb37f9f98f60cf82408f824f98125f991348880f26f2a60ff40004f404fcff448cf88f55f55ffffff",
  "f95f133aefafa04f00f06ff00f4f10af6f223ffffff96f0004fff6454f444f7f7338df88cf6ffa02cfe000",
  "ff0002cff408cf8f88ff4af8f002fc88ceffd44efa88faf9195bfffffff94002fa2223f8f402fa2ff2ff18",
  "0aff2a32f8f8aff90082fffffff92106ff3333f8df8ffc0cfaff0f46fefccefcccc6f81102f2f63e60f034",
  "08f0f44ff4f44ff8beg15/47443f23f22f63621fff50ff936fff33f3ff9bf9ffffff4f6f44g12/affbc82f",
  "efe6ffffff4fc7440f83401f9359ff22e6ff0000ff041fff44f6ff888fff111g10/000ff2232ff4440ffff",
  "00fff008ff62f3fffffdff0002ff6f46ff00f0ffbbbffff898ffcf80fff400ffc000ffa222ffffff322af6",
  "1f0852g12/988f9f111953ffffff3088f233fb3212481212ff16f19f1bf23a37d88fffffffff5f6fd61448",
  "12f33b3399f8fa11df931f0c121f8f1218bc12108856g144/8280f40f0004fffffffe4444cecccg13/02f0",
  "002222360a4020cfffccf28008f226238a88f91200806f6ff65a8000fbbbff8bf8c803cf90ffffff0f8000",
  "fa80f08a8889fff1951ff1113fff77fff755bfffbf1ff11bffffff1ff1113ff3f31ff1f11fff11fff919ff",
  "fbbb9ff9fb1ff1117fff77fffffffff333dff99b1fff911ff5111ff1111ff111bff33ff1119dff544cf40f",
  "06fffffffcff8ff9999bfffffff00001fa2232f16020ffff00f4c44cf22223f88g11/6ff4f0ff0ff33333f",
  "9f888f0cf80f00f02ff8000f89001f88888g144/8001840f0040202404fdccccffffff111113g12/3f223f",
  "4e44442fff00f08008ff2223a888fbffffff5f7f44fffffff333339ff99940cfa0000cf00f800008880000",
  "0200g144/"]

/-- Packed bitset 67 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask67 : Nat := sunMask% [
  "abbaae3f333f333737ff7666abbfaf33333fffffff233f2f233232f37222abffaaf3b22af33223bbbbfbbb",
  "baaa6f7f6f333f22f33333ffffff23ffa22336227ff7772bb222233222g144/0f00f40f00f08f8cfcffcff",
  "c8f88ff1f11f3g12/3f33f3ffffff0ffff0fff0f8ff22f3ffffff5f44f44f6ff41f00f0ff33f3ffffff0fc",
  "ff00f04fffff0f04fcff40f00ff88ffaf0ff12800f52cfcf56cg18/44f56caafbba00f12802ff28f4f56cf",
  "2f32b88f9f910f1284fff6c10f1f8ffffff89f9a833ffbbffffff1fff3f19f13922f32a222fb68f8898f22",
  "636fc445488889f111113ffffff000010222232ffffff8aff98f08f18f222338888f910ff10ff6f5410001",
  "0fbbbbb89f89800cf900004100f8010088010f000100200850ff001131f1ffe44458a888f9b99fbffffff8",
  "a8889f2223302400102ff01f28009f22223ffffff1311114f6f45120001f33333abfafb02cf810204010f8",
  "0010a80010200ff010f860f0f02f10ff6fd4fff999ffff11f13ffffff232f22333f3301ff02fffffff18f0",
  "ff76f67898ffb110f024f6f46110f02f33f3389ff8a23efa2g18/010f022222a62f22a22226f6ffffffbbb",
  "bbf3333b3ffffff2ff2a22f22b2f262a222ffaff2a2aaff22a3aaaffb3222a26f6fe632f2a2f333b3abfaa",
  "a22efa22226a22fa2a22aa2a22222a2g288/000f840f0f00f00f04fc4f4f888f8f111f13ffffff000f0022",
  "2f32004f0002ff00f08f08ffffffff8ff9322f224f6f44100f00f77f7789ff8f00cf80f00f004fcf442aaf",
  "22000ff00000f40f00f0888cfcfc44f48888fff111f3ffffff000ff03333f3fffffff2fff0f080f8g12/10",
  "00f04f6ff41000f0f333f3f9f8f8f2eff20004f0ff80f00880f00000f00f1f8cffffff001f0cffffff999f",
  "9f999f9bffffff445f4c223f3a005f0802ff08fcdfccfffffff89ff9f01f084f7ffc101f08f33f3b89ff8f",
  "f0df8800ff080f9f08ffffff001f08f00084ff2222f0040ffd5555f8888ff11113fffffff00f00f22232ff",
  "4000f2ff00f19119f66667f888f9ff1111ff6f44f00000f33333f9f8f8f0cf80f00400ff8f00f8f000f000",
  "00ffffff4f0ff2400ff6fcfff6c88fff51fff3g12/622ff2404fff42fffff08ffaf22ff3ffffff500ff2ff",
  "ffff500ff2f33ff3c9fffa4fcff24f0ff2ffffffff8ff2400ff2aaeaaeff4000024404ffffff8ac88f3373",
  "33ffffff0f40002262320f400033fff3f2c008f262238ac8f9124000ff6f44564444ffffffcffccc13df91",
  "024400ffffff0ac00013511100f18c0f0f0800050cfccdcc88898f11111bfffffff2232a22233a4445fc02",
  "ff08f08108f2232baaabfbffffff4f6f4c100108f3333bfffffff0cf880005081f9119088108000108408f",
  "864fcc4644cf46fccc46c8f88g13/40880262aa3f62ea2253fff3f8888af2aa23cf88fb508802cfefce508",
  "802f3bb33c9f88f40cf82408f024f880259991340880f26f2a60ff00004f404fcff448cf88f55f557fffff",
  "f15f111aefaba04f00f06ff00f4f008f6f223ffffff14f0004fff4454f444f7f3338df888f4ff8004f4000",
  "ff0000cff008cf8f88ff0af8f002f888caffc446f888faf91113fffffff80002fa2223f8f402f82ff2ff08",
  "02ff2222f8f88ff90002fffffff90002ff3333f89f8ff80cfaff0f42fcfccefccc46f80002f2f23e60f034",
  "00f0744ff4744ff8bcg15/47442f23722f63620fff40ff834fff3373ff8bf9ffffff4f6f44g12/8ffbc82f",
  "efe2ffffff4fc7440f83401f1351ff22a6ff0000ff040fff44f4ff888fff111g10/000ff2232ff4000ffff",
  "00fff008ff22f3ffcffdff0000ff6f44ff00f0ffbbbbfff888ffcf80fff400ff8000ffa222ffffff322ab6",
  "1f0812g12/988f9f111913ffffff1008f232fa3210481212ff12f19f1bf22a33988ffbffffff5f6f561008",
  "12f33b3399f8fa11df931f0c121f8f12188812100812g144/0200f40f0000fffffffe4444cecccg13/02f0",
  "00222232024000ceffccf28008f222238a88f91200006f6ff6120000fbbbbb8bf88802cf80ffffff0f8000",
  "fa80f08a8888fff1951ff1113ff737fff555bffbbf1ff113ffffff1ff1113ff3f31ff1f11fff11fff119ff",
  "fbbb9ff9f91ff1117fff77fffffffff3339ff9991fff911ff5111ff1111ff1113ff33ff11195ff4444f00f",
  "04fffffff8ff8ff9999bfffffff00000f22232f04000ffff00f4c44cf22223f88g11/6ff4f0ff0ff33333f",
  "9f888f0cf80f00f00ff8000f88000f88888g144/0000840f0000000404fcccccffffff111113g12/2f223f",
  "4444440fff00f08008ff22238888f9ffffff4f6f44fffffff3333399f99900cf800004f00f800008800000",
  "0000g144/"]

/-- Packed bitset 68 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask68 : Nat := sunMask% [
  "bbbaae3f33bff73737ff7666abbfaf33333fffffff233f2f233232f37222afffaaf3b22af33a33bbbbfbbb",
  "faea6f7f6f333f26f77333ffffff23ffa22b3e227ff7f72bb2322b322ag144/0f00f50f00f08fccfcffcff",
  "c8f88ff1f31f3g12/3f33fbffffff0ffff2fff0f8ffa6f3ffffff5f64f44f6ff41f00f8fff3f3ffffff0fc",
  "ff00f04fffff0f04fcff40f80ff88ffaf0ff56840f52cfcfd6cg18/44f56daafbfa10f12882ff38f4f5ecf",
  "2f32b88fdfb10f1284fffec11f3f8ffffff89f9aa33ffbbffffff1fff3f1bf13923f32a222ff79f889cf22",
  "e36fc44d498889f111913ffffff001010222272ffffff8aff98f09f1cfa22338888f910ff10ff7f5c10001",
  "0fbfffb89f89a00ff940006100f8014089010f080900221858ff0011b1f9ffe44458a888ffb99fbffffff8",
  "f8c89f2223b02400502ff01f28209f22323ffffff1311114f6f45560005f3b333abfafb03cf81220c890f8",
  "0014b80010220ff010f874f0f02f10ff6fd4fff9d9ffff11f13ffffff232f263b3f3301ff02fffffff18f8",
  "fffef67999ffb111f024f6fc7110f02f33f33abff8a23ffb2g18/018f222222a72f62a22226f6ffffffbbb",
  "bff3333b3ffffff2ff2a22f22b2f662a632ffaff2a2aeff2aabaaaffb3222a26f6fe632f2a2f333b3abfaa",
  "a22efb22236a22fa2a22aa2a22222a2g288/002f8c4f0f00f00f06fd4f4f888f8f115f13ffffffa00f0022",
  "2f32084f6002ff00f08f08ffffffffaff9322f224f6f44108f00f77f7789ff8f00cfc8f40f004fcf442aaf",
  "a7001ff00000f40f80f0888cfcfd4df48888fff111f3ffffff400ff03333f3fffffff2fff8f080f8g12/90",
  "00f04f6ff41008f0f333f3f9f8f8fafff20004f0ff80f088c1f20000f00f3f8cffffff041f0effffff999f",
  "9f999f9fffffff445f4c22bfba005f0902ff08fcdfccfffffff8dffdf01f084f7ffc911f08f33f3b8fff8f",
  "f0df8800ff480fff88ffffff181f48f00084ff2266f3442ffd5555f88e8ff11913fffffff40f00f22332ff",
  "5040faff18f19119f66667f8caf9ff1139ff6f44f10000f33333f9f8f8f0ff80f08408ff8f00f8f000f102",
  "02ffffff4f0ff2404ff6fcfff6c88fff51fff3g12/622ff2404fff62fffff08ffaf72ff3fffffff20ff2ff",
  "ffff500ff6f33ffbc9fffa6ffff2cf2ff2ffffffff8ff2420ff6aaeaafff4001034404ffffff8ac89f33f7",
  "33ffffff0f400022e2320f400033fff3f2c008fa62238ac8fb124042ff6f445f44c4ffffffcffcdc33ff91",
  "824402ffffff0fc02813531300f18c0f0f8880050cfccdcc89898f11913bfffffff2232b23233a4445fc0a",
  "ff1cf4a148f22b6baaabfbffffff4f6f4c500188f3333bfffffff0cf889015081f9119089108050148408f",
  "864fcc4644cf46fccc4ec8f88g13/608862f2aa3f62ea2253fff3f988aaf2fa23ff88fb718802cfefde508",
  "806f3bb37f9f98f60cf82408f824f98125f991348880f26f2a60ff40004f404fcff448cf88f55f55ffffff",
  "f95f133aefafa04f00f06ff00f4f10af6f223ffffff96f0004fff6454f444f7f7338df88cf6ffa02cfe000",
  "ff0002cff408cf8f88ff4af8f002fc88ceffd44efa88faf9195bfffffff94002fa2223f8f402fa2ff2ff18",
  "0aff2a32f8f8aff90082fffffff92106ff3333f8df8ffc0cfaff0f46fefccefcccc6f81102f2f63e60f034",
  "08f0f44ff4f44ff8beg15/47443f23f22f63621fff50ff936fff33f3ff9bf9ffffff4f6f44g12/affbc82f",
  "efe6ffffff4fc7440f83401f9359ff22e6ff0000ff041fff44f6ff888fff111g10/000ff2232ff4440ffff",
  "00fff008ff62f3fffffdff0002ff6f46ff00f0ffbbbffff898ffcf80fff400ffc000ffa222ffffff322af6",
  "1f0852g12/988f9f111953ffffff3088f233fb3212481212ff16f19f1bf23a37d88fffffffff5f6fd61448",
  "12f33b3399f8fa11df931f0c121f8f1218bc12108856g144/0280f40f0004fffffffe4444cecccg13/02f0",
  "002222360a4020cfffccf28008f226238a88f91200806f6ff65a8000fbbbff8bf8c803cf90ffffff0f8000",
  "fa80f08a8889fff1951ff1113fff77fff755bfffbf1ff11bffffff1ff1113ff3f31ff1f11fff11fff919ff",
  "fbbb9ff9fb1ff1117fff77fffffffff333dff99b1fff911ff5111ff1111ff111bff33ff1119dff544cf40f",
  "06fffffffcff8ff9999bfffffff00001fa2232f16020ffff00f4c44cf22223f88g11/6ff4f0ff0ff33333f",
  "9f888f0cf80f00f02ff8000f89001f88888g144/0001840f0040202404fdccccffffff111113g12/3f223f",
  "4e44442fff00f08008ff2223a888fbffffff5f7f44fffffff333339ff99940cfa0000cf00f800008880000",
  "0200g144/"]

/-- Packed bitset 69 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask69 : Nat := sunMask% [
  "fbbfbfbg17/bfbfffbfbfbfffffffbbbg28/bbfbbbbbffbg22/bbfffffffbffbg13/bbbffbffbfbbg294/d",
  "fffffdefdg26/dcg29/efffffeg28/9dfdbfffffbfffffff9fffffbffdffffffbg147/af9fcffffdg10/dg",
  "24/9ffffffcfef9g15/bffbffffffdffffdffffffffeg17/efffeffffdcffff9cfaffbfffffff9bfffefff",
  "ffffbg11/bffff9fffbffffffabbfffffffffeg30/dg11/bfffbffffffbbfffffbg23/bbffbfaaebfbffff",
  "baeaeffffffffbfbfffbbbfbbffffffaffffbfffffffefeg10/efffffbebbaaaffffffefffffffffefefff",
  "fffffbbfebfffefbfffffffafaebbfffffffbaebg300/9g14/bffffdfffbfffffff8aff9fffffffaeffbg2",
  "0/eg16/aeff9fffffffbfffffafffffcefffffeffdfbbffff9bff9ffbdffdffeffcefffffffdffafbeg56/",
  "ddfefffffffffafefffbbg10/affffccfdffffbeff88fffffabeg18/9g14/9ff9ffffffffcfffdffffffaa",
  "fffbg19/efffdg13/9ff99fbfffbbfff9fffff9fecfffdfffff9g21/eg11/dfdfffedffbff9g38/efefffa",
  "fefffffffdfffffffffe9dfffffffbfefff8ff9ffffdddfffffdf8fcg14/cfffffcfeg15/ddg36/eg28/9f",
  "ffffbbg29/effffaaffffaeefffffeffffecg10/eddffbg12/eg11/eddfffffffffeffffefeffffecfffff",
  "ddfffffffffeedg10/cdffbfffffeedg10/effffbfffffbffbfaffffbffbfffffffffafbffffbbfbbfffff",
  "ffbbffbffffffeg18/bbffbg19/bffbbfbbfbbfffffffbg16/abbffbffbfffffffffdffeg17/eg14/efaff",
  "bffffffffeefbffffffffeffffffeffffbefbg14/eeg16/efffdfefffcffeffdfbffbffaefffeffffdffff",
  "ddffd9dffffffdffddfddffdfffffffddfffbfffffffffdbg14/effbg20/cfdddg10/bfffffbfeffffdeff",
  "ffdeffffffcfdf9g150/effffdefbfdg30/dg26/bffbffbffbg24/bfffdg13/efffffafbffbffbfd9ffaeg",
  "10/bcbffffdg10/bf9g12/9ffffffffecdg47/bffffddfffef9ffffdddffecf9ffeefbffffffffbg21/9fb",
  "fff99bg10/dg13/dg15/bbffff9bg22/bbffff9fdg16/bffffdfdffffbdg147/bacfffffefdg10/ddffedd",
  "g18/bfffffffbffbbffffffffeffffbbffbfffffffffdddfffffffbfcf9fbbffffbffdffbff9fffffffffe",
  "cfdfbaffbfbadf9g433/8ffffbffefbbeg16/b9fffbg39/efbfefeg29/dfffffffffcfffffffcffb8fcfbf",
  "9fffbg144/"]

/-- Packed bitset 70 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask70 : Nat := sunMask% [
  "g438/dfffffdffdg26/ddg35/eg28/9dfdg14/9ffffffffdg297/bg24/bg15/bbbfffffffffeg53/bbffff",
  "fbg23/bg447/dg23/bfffffff9fff9g49/bfffbfffffffbg21/dfbfffffbfff9ffffffdffeffcffffffffd",
  "ffffbeg69/bfffffbbg10/ag23/efeg18/9g17/dffffffffdg11/eg23/eg17/dg10/bfff9g52/dfdffffdg",
  "50/eg21/dg13/cg15/dfdfdg14/cfffffcfeg15/dg72/bbg29/effffaaffffaeffffffeffffedg11/ddg15",
  "/eg11/eg18/eg35/cdffbg32/bfag17/afbfffffffbg19/eg49/bfbg30/bg12/dg37/affbffffffffeg18/",
  "efffffeg34/efffffffffcffeffffbffbffaefffeffffdfffffdffd9g13/dfffdfffffffddg53/dg14/bg1",
  "3/eg12/efdfbg155/defbfdg30/dg60/bg17/efffffffbffbffbfd9ffag11/bcbffffdg12/dg12/bg58/bf",
  "ffffdg15/ecfffffeg10/bg21/bfbfff9fbg76/bfdg16/bffffffdffffbdg147/baefffffefdg10/dfffef",
  "dg68/bfdf9ffbffffbffdffbg13/cg10/adfdg720/"]

/-- Packed bitset 71 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask71 : Nat := sunMask% [
  "g445/efdg26/dcg35/eg46/9g163/efdffffffdg35/dg10/bg15/bg50/dfffffdffag35/bffffdg10/abbf",
  "ffffffffeg42/bg41/bfffffeeeffffffffbfbfffffffffbfffffbfbfbfffffffag12/eg18/bebfeeeg16/",
  "efeg16/eg22/befbg300/dg19/dg11/8fffdfffffffeg41/bfffdg13/efffffdfffffffffdfffffff9fffd",
  "fffdfffffeffcefffffffdffaffeg69/afefffbbg10/effffddfdffffbeffcg45/dffffffffefffdffffff",
  "aag23/efffdg41/dfffffdg40/dg44/efeg23/efdg13/cfffffffdddfffffdfefeg20/efeg82/bfffffbbg",
  "34/afffffeeffffffeffffeg11/eg17/eg11/eg16/efeg23/eg39/bg18/bfffffffffafbfffffffbffffff",
  "fffbfffffffffeg42/bffbffbbfbg26/bbg18/eg32/efag11/eg24/eg17/eg16/efffdfffffdffeffffbff",
  "fffeffffefffffffffdg15/dffddffdfffffffddg14/bg14/eg23/cfdfdg23/dfffffdeffffffcfffdg155",
  "/deg34/dg26/bg59/bfffffffddffeg11/bcfffffdg12/dg21/eeg48/bg17/ddffecfdffeeg32/bfbfff9d",
  "bg10/dg29/bbffffdg23/bg24/bffffdg156/effffffefdg14/edg45/bbg22/bfcfdffbg24/cfdfbaffffb",
  "effdg720/"]

/-- Packed bitset 72 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask72 : Nat := sunMask% [
  "g505/efffffeg38/bfffffff9g165/dffffffdg35/dffffffffef9g15/bg23/eg26/ddffffddfag23/bg11",
  "/bffff9g10/abbfffffffffeg30/dg29/bg471/dg19/dg11/8affdfffffffaeg23/eg16/afffdg13/affff",
  "fcefffffeffdffbg18/effeefffffffdffbffeg56/ddg11/efeg15/effffccfdfffffffffcg26/dg14/9ff",
  "dffffffffcg35/eg17/dffdg17/dffcfffdfffffdg21/eg18/dffbff9g38/efeg13/dfffffffffeddg13/8",
  "ff9ffffdddfffffdfefcg20/efeg82/9fffffbbg48/effffeeg10/effffbg12/eg11/eg16/efeg22/eg16/",
  "bg18/eg33/efbfffffffbg19/eg49/bfbg25/bfbg36/eg14/eg32/effffbeg16/eeg16/efffdfeffffffef",
  "fdfbg10/efffffffffdg19/dffdfffffffddg13/dg15/effbg20/cfdddg16/bffffffdeffffdg167/defff",
  "dg30/dg26/bfffffbg45/efffffffbg12/eg10/bcbffffdg10/bfbg21/edg48/bfffffffffefbffffdfdff",
  "eeffffeeg32/dffffffdg11/dg59/bbg23/bffffdg163/efdg11/dffeg28/bg17/bbg14/dfffffffbfcfdf",
  "bbg23/efffffag442/cg10/bg17/bbg47/eg41/cg10/bcg154/"]

/-- Packed bitset 73 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask73 : Nat := sunMask% [
  "g474/dcg35/eg28/ddfdg14/bg306/dg24/bg15/bbbfffffffffeg53/bbfffffbg471/9g23/bfffffff8ff",
  "f9g49/bfff9fffffffbg11/eg43/dfffffeg87/effffeeg56/9ffffffffcfffdg31/eg17/9ffd9fffffbbf",
  "ff9fffff9feefffffffffbg21/eg11/dfdffffdfffffdg40/eg24/ddfffffffffefffcffdg14/efcg112/b",
  "g29/eg10/efffffffeg17/ddg15/eg11/eddfffffffffeffffffeffffeeg29/cdffbg18/eg20/bg12/efbf",
  "ffffffbbg18/eg46/bffbfbg25/affffbg50/affbffffffffeeg10/effffffeffffbefbg32/efffffefffe",
  "fffffffbffbfffffffeg25/ddfffffdffffffffdg13/dg54/bfffffbg180/dg35/dg32/bffbg24/bg17/ef",
  "ffffbfbffbfffffffffeg17/dg10/bfbg12/bffffffffecg48/bfffffffffefbfffffffffeffffffefbg32",
  "/bfffffbg24/dg21/bbg23/bffffbfdg16/bffffffdg161/efdg11/dffefdg18/bg10/bfffffffffeg30/d",
  "f9ffbfffffffdg751/"]

/-- Packed bitset 74 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask74 : Nat := sunMask% [
  "g24/eg17/eg77/eg11/eg299/ddfffffffffdfefffdfeg53/efffffcfffffcfffddffffdfdfffdg24/dg16",
  "5/dffffffdfffffffeceg20/dffeddfeeeg21/eefffffffffdfdffddfefddffcfddg14/cfddfeffdddfced",
  "fdfeeffffffffdddfffffefffffefffffffffdddffffdg10/efefffffffffeg13/efffffefffdddfffffdf",
  "ffffefffffcg57/eeeeg26/efffffeffefffeeefffffffffeeeffffeeffeeeffffeeefffffffffefeg16/e",
  "g11/eg314/dfffffffdcffffecffffdg11/ccffdfefffffeeg23/effdfeefffffeffdfcfffdg13/ccffdfc",
  "cffdffcfffffefffffffffdg11/eefffffdffffecfeg56/dcfeffdffffffcfeg15/effffccg10/ccg22/ef",
  "dg10/ddfdffdffdfffffffecdfffeeffffeeg23/dfffdfcdfddfffffdfddfdg14/ddfddecffddg26/eg16/",
  "ccfdffdffdfffffffffcfddffeg22/eeeg10/dffdffefddffceddg13/cffddffcfddffcfdffefedg15/eff",
  "feeeffffeg28/efefffeecg10/eefffffeg10/ecg10/ecg53/efffefeeffffffffeeeg17/eefffefeffefe",
  "efffffffffeeefffeeefffeeefffeeg11/eeg20/eeeg21/dfffdfffdffdeedffffcffddedffdffdg11/eg1",
  "0/ecdffdfffffffefffffeg23/ddfddg13/cdfdddcdfdddfdfdfddffdg15/cfffefeffffffeffcffeg14/e",
  "feefffffeg16/eeg10/ceffffcfffdfefffffceg16/efffdfcfffdffeffdg22/dfffffffdfffdddfffffdg",
  "10/ddg11/dg34/dffffffdfffdg19/dffffdg169/cffdcfffffffcfdfffeg17/efffffefffefeg23/dffdf",
  "fffffdfefddg30/dfcfdfefefdg159/dg15/dddffffdg11/ddg11/dg21/dddfffffffffdfffffffdg16/dd",
  "fffdfdfffffdffffdg154/dfdffffffffdfffffffecffdcecg15/cefefdeeeeffeecefdfffffffeeeg14/d",
  "fdffdffeffffffefdg17/dffffffdfcefffeeg20/dg47/dg59/dfffffdg307/dg10/effffffdg34/eeg22/",
  "ecg10/dg24/cffffccg10/ccg154/"]

/-- Packed bitset 75 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask75 : Nat := sunMask% [
  "g445/eg65/efffffdg40/dg165/dffffffdg35/dg41/dg26/eg11/efffffeg40/dg22/eg24/dg76/eeeeg2",
  "6/eg12/eg19/effeeefffffeefffffffffefeg16/eg11/eg329/effffdg11/ceffdfffffffeg24/effdg17",
  "/dg13/ceffffcefffffefffffeg21/eeg10/effeg56/ddfefffffffffefeg15/effffccg10/ccg44/dffff",
  "fffeeg10/eeg27/dg36/eeg30/eg17/efdg15/effdg25/efeg13/dfffffffffefdg13/cffffffefdfffeff",
  "ffefeg16/efffeeeg141/efefffffffffefeg17/efffffffffeg18/efeg10/eg12/eg20/eeeg33/eg11/eg",
  "29/eg97/eg15/dffeg14/efeg36/effffeg12/eg16/efffffffffdffeg25/dg19/dg10/ddg53/dfffdg19/",
  "dg177/deg70/dg48/eg179/dffffffdg11/dg35/dg53/dg165/dg12/cfeg15/cg41/dffffdfffffffffefd",
  "g24/dffeg447/dg77/cg35/cfffffcg11/cg154/"]

/-- Packed bitset 76 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask76 : Nat := sunMask% [
  "g42/eg77/eg11/eg299/dg18/eg53/efffffcfffffcg40/dg165/dffffffdfffffffefeg25/dfefeg22/eg",
  "14/dg26/dffffeffffffdffffffeg10/dfffffeg22/dg47/ddg75/eeeeg35/efffeg18/efffeeeffffeeeg",
  "28/eg11/eg447/dg11/eeg10/ecfeg57/efeg27/effffccg11/cg22/eg13/dfdfffffdfffffffefdffffff",
  "fffeg28/dffffddg26/dfffefffdg27/eg16/ccfdffdg12/cffdg25/eeeg13/dg25/cffffffcfdfffcffff",
  "efedg163/efeeffffffffefeg17/effffeffffeg19/eefffffffffeeg57/dfffdfffdfffeefffffeffffed",
  "ffdg14/eg10/ecdffdg13/eg41/cffffdfdfdfdfdfffddffdg15/cg12/effcffeg14/efeg35/ceffffeg29",
  "/efffffffffdfffffdg22/dfffffffdfffdfffffffdg10/ddg11/dg70/dg215/eg71/dfffffefffdg159/d",
  "g15/dddg16/ddg11/dg59/dg11/dffffdg154/dg10/dffffffffcfffcfcg15/cffffffffeffefdefdg66/d",
  "fceg73/dg384/effffffdg34/eeg23/cg35/cffffccg10/ccg154/"]

/-- Packed bitset 77 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask77 : Nat := sunMask% [
  "g443/dg61/efffffcfffffffffddffffdg196/dffffffdffffffffeg21/dfffddg47/dg20/cfddffffffdf",
  "dfdfdg13/dfffffeg16/ddffffdg12/eg34/dffffffdg657/ecfeg59/eg27/effffccg11/cg24/dg10/ddg",
  "16/cg41/ddffdg25/ddfddfcffdg44/cdfdffdffdfffffffffdfddg25/efeg10/dffdg25/cffddffdfdfff",
  "fffffefedg175/efeg17/eeg11/eg17/efffeeeffffeg61/dfffdfffffdffffeffffefffdg14/eg10/eedf",
  "fdg13/eg41/edfffdfdfdfdfdfdfdfffdg15/cg12/effcffeg14/effeg35/effffcfffdfeg23/eg15/dg22",
  "/dfffffffdfffdfffffffdg10/ddg11/dg70/dg181/efffffeg17/efffffffffeg37/efdg33/cfdfffffdg",
  "159/dg15/dddffffdg11/ddg11/dg33/dg24/ddfffffdfffffdffffdg156/dffffffffdffffffffeffdcfc",
  "g27/efdefdg66/dfceg525/dg35/cfffffcg11/cg154/"]

/-- Packed bitset 78 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask78 : Nat := sunMask% [
  "g505/efffffeg46/dg165/dffffffdffffffffeg21/dffffdg50/effdg14/cfddfffffddfcfffdfeg11/dg",
  "22/ddffffdg12/eg23/eg10/ddg17/eg488/dg14/dg16/efffdfffffffeg24/eg16/efffdg13/efffdfecf",
  "fdffcg39/ecfeg56/ddfefffffffffcfeg15/effffccg11/cg24/dg10/ddffffdg11/cg41/dffddfffffff",
  "dffdg14/ddfddfcfffdg43/cffdfffffdg12/dg25/efeg13/dfffffffffeddg13/cffddffffddfffffffef",
  "eg27/eg48/eg17/eg10/eeg70/eeg17/efffffffffeg13/effffefeffffeeg16/eeg48/dfffffffffdffff",
  "fffffedffdffdg22/effffdg40/ddg18/dfdfddg42/dffeg14/eg25/eg11/deffffeg11/eeg16/efffdfcf",
  "fffffeffdg22/dg19/dg10/ddg53/dfffdg19/dffffdg241/dg47/dg183/dddffffdg11/ddg11/dg59/dg1",
  "6/dg156/dffffffffdffffffffefffcfcg15/cg25/eg15/dffffdfffffffffefdg24/dfceffffeg442/dg7",
  "7/dg35/cfffffcg11/cg154/"]

/-- Packed bitset 79 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask79 : Nat := sunMask% [
  "g296/e7f6g12/efefffff7g27/7ffff7fff7feg14/e7ffff7fff7f67fffff7g10/eff6ef7ffffff7ffffef",
  "feg16/6cfffffffeff6eg31/4ffeffffffff7fffef6ff6fdcfffff7ff6dfffffdddfffcg13/7g174/7ff5f",
  "ffff55f5fdfff6g21/dffffdffffff6fdf45efffefffefefff7f67g14/7f555f4fcdffff77ffffffffcfc5",
  "ffefff5fcf45dfcg10/55fd7ffefe6f55ff7ff6ffffddffffddf57fffffff77ff7fffffff7ff46g16/77fd",
  "dffff5df47ffffd7ff6ffef7fff7g476/ef65f7dfffffff7fdffffff75f77g20/5f64f7ffe7ffefeefffff",
  "fffefffffefe7ff6f65dfff6ef77f77fffffff7efecf7ef7edfcf64g13/5f7fffff6fffdg10/ccfeg14/77",
  "g17/eg22/d5f6ffffffff5cfefff7f7fffffffffefffff6g11/cg22/7f5fdfffffffffdg15/7d7fdffffff",
  "f7f5ffdfeffeffeffeg14/ddf6dfffffffd5f4eff7g10/cdfccfeff7eg27/667fff7fffffffffcdfdff55f",
  "57fffffff55fd5ffffffff76f5g13/6f677ffffffffd77dff7f45fd564df77777fffffffcffcdg10/65fef",
  "eg16/eff6757ff7fefff6ffffff7ffff7g18/75ffff66fffff7effef7fff7ffffffffeff7fffffffccffef",
  "7g18/6ffeffffffffdg17/e66f77f7f7ffffffefeeff77ff77ffffffff7ff7ffffff7f7e6777fff7f6e66f",
  "fe766fefeeff77e767ff6f67ff6eeeg13/7fff7g25/7ffddffffeedfdfddfeffeeefdfcf77ff7ffffffff7",
  "7fffffffff66fffc6eff7ff6ff6efe7f6feg13/7f6fff5fddff7f7ffffffff6ffeeffffff5fdffddfdg10/",
  "7dfdfffeee657dfd7feef4fcefeg14/77g24/eeeef7fff7ffdeff7fee67ffefdf5fcefef7fff7g10/e6fee",
  "fffffff77dfdg18/6ecg10/55fffffffdff5fffffffd5fff7ffffffecf64ffffffff7f7fff6ff67g16/7ff",
  "cfeccf7f777fffffff6ffe7fffeffdff644fffffeg166/ddff6fcfffcg17/dfd5ffffff6fffe67ffffffff",
  "fefff7fffffdg11/efcdg22/e6ffffffffcfcfffcg14/7ffffffffdfdfff6ff6ffefefff5g13/d5fffffff",
  "f7f45ffff67g17/dffcfcffffff7g20/cfd5ffff7effefffffeg33/dddfdffd7f5fffffff7ddfffffffff7",
  "fdf5fffff7g11/7g15/7fff5d5f5fff7f7ffffffffddfffff7f7f5fff5ffdg156/dffdffe6fcfffffffeef",
  "fccfceg14/dg11/6e76f7fffffffee6g22/6ff75ec6g26/5fcef4ffdg451/effdffdg13/775g27/7fffeff",
  "7ffefffffeffddg13/dffffffff77g10/4dffff67fff7fdffffcdg153/"]

/-- Packed bitset 80 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask80 : Nat := sunMask% [
  "g505/effeffeg16/dffffdg198/dfdfffffeg21/dffffdg10/dg17/eg19/dfcfedg14/cfcdffffffdfcfdf",
  "dfcg10/ddfdg20/ddffffdffdg23/dg20/ddffffdffcfffffffffeg491/dg65/eg37/edffefffffcfeg22/",
  "eg17/eg56/ddg10/dcfeg15/efffffeg11/cg24/dfdfffffffffdg16/dg41/dffedfffffffddfcg14/ddfd",
  "dfeg31/eg15/cg47/eg15/dfffffffffefdg13/cfffdg13/efeg27/eg48/eg17/eg10/eeg35/dg18/eg16/",
  "eg41/effffefeffefeeg16/eg49/dfffffffffdfdfffffefefdfcg25/effffdg10/efffffeg21/dfddg16/",
  "eg34/eg14/cefeg40/eg11/deffffefffffffffdfeeg21/eefffffffffdfdg40/dg10/ddg53/dfffdg24/d",
  "g177/ddffefcfffcg17/dffdg22/efffffffffdg37/efffffffffcfcfffcg177/dddfdffdffdffffffffdd",
  "g11/dfdg37/dddfdg14/ddg13/dffdg156/dffffffefffffffffeeffdcfcg15/dg11/eefeg10/eg30/eg26",
  "/dfceg561/cfffffeg11/cg154/"]

/-- Packed bitset 81 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask81 : Nat := sunMask% [
  "g443/cg11/eg47/effffffdg16/ddffffcg197/dffffffffeg21/dffffdg50/efddg14/cfddffffffffcfd",
  "dg14/dfdfffeg11/eg13/dg51/dfffffffdg634/eg17/eg56/dffeffffffffdffeg145/eg51/eg24/dffff",
  "fffffdfddg27/eg18/dfffdeddg16/ddg11/dg165/eg14/efeg30/eg11/efffffeffefeeffffeg11/eeg48",
  "/dffffffedfdffffffffeeg29/effffeg18/eg19/dfddg17/effffffffdffdg32/efffeffeg41/efefffff",
  "ffffeffffefffffefffdfcefeg17/effeg32/dg11/dg18/dg58/dg29/dg176/efdfffeg27/effffeg32/ef",
  "dg33/cfdg191/dfffffffffdg11/dg39/dfffdg15/dg13/dg159/dffffffefcg11/cg30/effeg11/eg26/d",
  "ffeg28/dffdg732/"]

/-- Packed bitset 82 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask82 : Nat := sunMask% [
  "g297/7g14/efeg38/7g21/7ffff7g23/efffeffffffff7g37/eg77/eg188/7ff7g14/6g26/dffffffffdff",
  "dg38/eg17/cfffffffff7fcff5g32/6g11/dg11/7g35/dfffffdg717/dff6g11/eg56/7f7g27/7f7ffffff",
  "fff7f7g96/7fffff7g16/5g23/7ffdg15/6g16/7g38/dg168/7g11/efeeg26/7f7fff7g14/effffeeff7ff",
  "7ffff6fffffeg50/dffffffdfdffdfffffeeg19/7fffffffff7g37/7g53/dfffffffff5fdff7ffefffeffe",
  "g52/deg10/efffffeefeg20/effffffff7g21/7g13/5g107/dg182/eg17/dff7ffffff7fffff7g19/dg11/",
  "eg35/dg191/7g11/dfffffffff7fdg35/7g23/dfffffffff7g166/dfff7g89/eg764/"]

/-- Packed bitset 83 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask83 : Nat := sunMask% [
  "g503/efeg27/eg343/ddg16/ddfdg23/dg20/ddffffdffcg497/efffdg17/dg31/eg35/eg21/efffffcfed",
  "g25/dg47/eg22/ddfefffffffffefeg15/efffffeg11/cg24/dg41/dffdfeffeg20/dffedg10/eeg13/ddf",
  "fffefffeg27/eg15/eg33/dg39/eg15/cg15/dfefeg21/dfffffeg41/eg35/eeffeg109/efffffefeeg21/",
  "efeeg46/ddffffefffdfffffffeeefffeg47/eg79/dfdfffffffffeefeg43/effffffffdg41/efffffffff",
  "dg20/eg21/dffdg23/dg14/eg23/efeg15/eg13/eddg173/dffefcfffeg53/dg47/dfdg27/dffffffffeff",
  "ffffffdg26/dg23/dg32/cffffffffeg49/dffdg21/dfdg56/ddg13/dffdg156/dffdfffeg14/eg72/efeg",
  "28/dffcg732/"]

/-- Packed bitset 84 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask84 : Nat := sunMask% [
  "g443/dg42/bdfdbebfffbefffdecfeffaffeg16/9ffffcg12/bfffbfffffff9g306/ddfdffffffeffcffef",
  "fffffbd9ffff9dfdfffffffbbaffeffffffefffdeffffffffcfffffffffbd9ffffdffceffffffffeffeg12",
  "/bbg470/9cffcfceffffcfffffff99df9ffffffff9affcffffffebeffeffffeeg14/affdg12/998f9eg12/",
  "99ffcdfdcfdeffcfecbfbg21/eefcfffffdfffffcfffffdg50/ddg10/9cfcg15/effffccg11/cg22/dfdfd",
  "fffffff999fff999fdfffffffdcg10/bffffffbfffeg19/dffccffffff999fccg13/ddfddbcfffcfffffcg",
  "21/efffffdeffffdfffcffdffbfd9g34/dfffeg15/dg10/8dg13/8ff8dfcfd9dffffadfefcfdg17/eefeff",
  "effffffe8fffff9g29/bg36/bffefbbg29/8g10/efeeffffcdddfdeccfffffffbdddfbbg10/9fcefcfffff",
  "fafcddebbffffffcfeffefeefcfceffdfffdfffffffdfcfccg12/bbg16/8fcffcg10/ccffff9cffcfcfffe",
  "feecf8fcfbfffbfffffffffeg19/bfffffefffffefffag17/9f9dffbg11/efeg13/bfbg18/ddfcfcfcefff",
  "fffe8fc8g14/aaeg15/bffffffefaefafeffff9efffdffdfffffffdcecfeffbfbfffffffffefbfdfaf9eff",
  "befedf9dg17/edeg18/ddfddffffffffdfdffffffffbffddg10/dfffeffag11/effffffffcfcceffffbfff",
  "fffffeffafbdfffecffcfefffffefffffffffdffffffffdfddfffffdffffffffb99dffffffff9dbg15/bbf",
  "fffffdfffffffffdf9fffdg11/9ffdg15/9dg11/ddffdffdg12/efffffdcefffccffefedff8feg15/cffcg",
  "12/bfffffffffefffbfffff9g37/efffffffffcfeg16/efeffffffffccfffffdfeffffffff9dg11/cfefff",
  "fffffcdfefffffefffdbdfffefffffffdg32/cfbdfffdbcffeeffffeefeg15/dg14/dddffff99dffffffff",
  "b99dffffffffbbddg10/dffffbg22/9dddfffbbfffffffffb9dfffff9fffffbffffdfdg153/edffffffcbd",
  "ffffffffededffcfcg14/afcfffffffffaffbfffffefffefeffabfbffeaeffffffcdfffffffa8c9ffbbg23",
  "/cfedfeacfdg468/bg29/bg42/bg16/bcffffbfffffbcg154/"]

/-- Packed bitset 85 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask85 : Nat := sunMask% [
  "g492/bg18/eg16/9g29/bg306/dg29/9g22/eg30/dg29/bg482/dfffffff9dff9g29/eg31/99g32/efbg32",
  "/dfffffeg56/dg11/9g18/eg17/eg35/dffff99ffdg53/efffffff99fffdg16/dfbeg31/eg15/cffdfffff",
  "9g54/dg11/dg13/8ff8fffffbfffffeffefcg39/dg29/bg42/bg29/eg13/effffeg15/bfddffbg24/eddff",
  "bffffffeffffffeefffeeffffffdg26/bg18/eg13/edfffffdg12/efbfefffffbg29/bg11/eg24/dffbg13",
  "/eg13/bg38/ecg39/effffffeffffbeffffffdfffffffdg19/efffffefffffffffdfbg40/dffdg22/ddg47",
  "/bffffffffeffag173/effffffdg11/dffffeg45/bfffffbg37/eg28/eg17/dg10/bg23/edg17/efffffff",
  "dg32/efbfffffbg10/eg39/9bg24/dg38/9fffffffbg23/bffffdfdg161/efdg14/efcg29/bfffffefffef",
  "ffffbfffffbeffffffeg10/dffffbg23/efefffag562/eg11/cg154/"]

/-- Packed bitset 86 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask86 : Nat := sunMask% [
  "g502/effeffeffeg16/dg336/dffdg20/dfffffdffdfffffffffefffffffffefffdfffffffffeg16/dffcg",
  "498/dg68/eg37/efffefffffefedg33/dfffffcfffffdg50/ddg10/ddfdg15/effffeeg11/cg26/dg14/dg",
  "11/cg44/effffffffdffddg13/dffddfefffffffffdg21/eg15/cfffffffdg39/eg15/dg11/dg13/cfffdg",
  "11/dfefcg161/eg34/efffffffffeg13/efeffefeefefeeg50/efeg13/cdfffffdffffdfffffffefffcg41",
  "/efffffeg23/ddg16/eg37/dg14/eg40/effffffefffffeg14/dffdg16/efffffefffffffffdffdg39/dff",
  "dffffffffdg14/dg14/eg23/dfddg14/effefffffffeffdg162/effffffdffffdg11/eg18/dg22/eg47/eg",
  "11/eg96/dg32/effdffffffffefffffeg18/dg14/ddfffffdfdfffffffffdg13/dg38/dffdg15/dg17/dfd",
  "g161/cfdg11/dffeg41/eg20/dfffffffffdg28/effdffeg562/eg11/cg154/"]

/-- Packed bitset 87 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask87 : Nat := sunMask% [
  "g487/dg15/efeffeg19/dffffdg344/dg16/ddfdg23/dg20/ddffffdffcg501/dg17/dg21/efffffffffeg",
  "31/dfdg29/efeg34/dg11/dg50/ddg10/ddfdg15/eg17/cg24/dfdg14/ddg52/dffecffffffdddffdg13/d",
  "dffdfefffeg27/eg15/efffffffdg55/dg11/dg13/cfffdg13/efcg220/effffefeeg55/eg15/ccfffffff",
  "fdfdfffefeeefefeg47/eg21/dffdg14/eg39/dfdfdfffffffeefeg40/effefeffffffdg15/dg35/dfdg18",
  "/edg20/dfddg23/dg14/effeg20/dfdg15/eg10/eg165/efffffdfffffddffefefffefeg51/dg68/efffff",
  "fffdffffffffeffffffffdg23/dg26/dg32/cffdfffffeffffffffeg40/dfdg22/dg39/ddfdg15/ddg172/",
  "edffffffcg45/eg17/eg15/dffffffffddg33/eg730/"]

/-- Packed bitset 88 in the quad geo8r11pos y certificate. -/
noncomputable def certificateQuadGeo8R11PosYMask88 : Nat := sunMask% [
  "g486/bdfdffbffffefffffefefffffeg16/9g366/9ffdg19/efffdfffffffffefffffffffbdbffffdffceg",
  "496/9g11/dfffffff99ff9g29/eg15/eg15/99bg29/efefffbg30/dfffffdfffffdg50/dg11/9g36/eg40/",
  "99g57/effffff99fffdg17/dfefffeg27/eg15/cfffffffdg39/eg15/dg11/dg17/dg13/efcg32/effffff",
  "9g29/bg36/bfffffbg64/bfdffbbg28/bbg11/efeefcfefffdfffdfffffffdg35/8feg13/dfffffbg13/ef",
  "afdfbfffbg29/bg33/bfffffbg11/eg15/bg36/8feg33/bffffffeffefag14/dfffffffddffffffbg20/ef",
  "fffffdfbg40/dffdg23/dg10/dfffeffag11/eg17/bg58/dffffffffb9bg27/bbg16/dfbg15/9ffdg48/ef",
  "ffffdg12/dffffeg45/bg74/eg26/bg32/eg17/dg32/effdfffffeg27/dg21/9bdg20/bbfdg15/bg22/9df",
  "dffffbg192/cbg17/cg29/bg15/bfbfffbfffffffcdffffffffbdffffbg25/efffbcfdg559/eg11/cg154/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R11PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R11PosYMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R11PosYMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R11PosYMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R11PosYMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R11PosYMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R11PosYMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R11PosYMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R11PosYMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R11PosYMask9
private noncomputable def m9 : Nat := certificateQuadGeo8R11PosYMask10
private noncomputable def m10 : Nat := certificateQuadGeo8R11PosYMask11
private noncomputable def m11 : Nat := certificateQuadGeo8R11PosYMask12
private noncomputable def m12 : Nat := certificateQuadGeo8R11PosYMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R11PosYMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R11PosYMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R11PosYMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R11PosYMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R11PosYMask18
private noncomputable def m18 : Nat := certificateQuadGeo8R11PosYMask19
private noncomputable def m19 : Nat := certificateQuadGeo8R11PosYMask20
private noncomputable def m20 : Nat := certificateQuadGeo8R11PosYMask21
private noncomputable def m21 : Nat := certificateQuadGeo8R11PosYMask22
private noncomputable def m22 : Nat := certificateQuadGeo8R11PosYMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo8R11PosYMask24
private noncomputable def m23 : Nat := certificateQuadGeo8R11PosYMask25
private noncomputable def m24 : Nat := certificateQuadGeo8R11PosYMask26
private noncomputable def m25 : Nat := (sunMask% ["g4320/"])
private noncomputable def m26 : Nat := certificateQuadGeo8R11PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R11PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R11PosYMask29
private noncomputable def m28c0 : Nat := certificateQuadGeo8R11PosYMask30
private noncomputable def m29 : Nat := (sunMask% ["g4320/"])
private noncomputable def m30 : Nat := (sunMask% ["g4320/"])
private noncomputable def m31 : Nat := certificateQuadGeo8R11PosYMask31
private noncomputable def m32 : Nat := certificateQuadGeo8R11PosYMask32
private noncomputable def m33 : Nat := certificateQuadGeo8R11PosYMask33
private noncomputable def m33c0 : Nat := certificateQuadGeo8R11PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo8R11PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo8R11PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo8R11PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo8R11PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo8R11PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo8R11PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo8R11PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo8R11PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo8R11PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo8R11PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo8R11PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo8R11PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo8R11PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo8R11PosYMask48
private noncomputable def m47 : Nat := certificateQuadGeo8R11PosYMask49
private noncomputable def m48 : Nat := certificateQuadGeo8R11PosYMask50
private noncomputable def m49 : Nat := certificateQuadGeo8R11PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R11PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo8R11PosYMask53
private noncomputable def m52 : Nat := certificateQuadGeo8R11PosYMask54
private noncomputable def m53 : Nat := certificateQuadGeo8R11PosYMask55
private noncomputable def m54 : Nat := certificateQuadGeo8R11PosYMask56
private noncomputable def m55 : Nat := certificateQuadGeo8R11PosYMask57
private noncomputable def m56 : Nat := certificateQuadGeo8R11PosYMask58
private noncomputable def m57 : Nat := certificateQuadGeo8R11PosYMask59
private noncomputable def m58 : Nat := certificateQuadGeo8R11PosYMask60
private noncomputable def m59 : Nat := certificateQuadGeo8R11PosYMask61
private noncomputable def m60 : Nat := certificateQuadGeo8R11PosYMask62
private noncomputable def m61 : Nat := certificateQuadGeo8R11PosYMask63
private noncomputable def m62 : Nat := certificateQuadGeo8R11PosYMask64
private noncomputable def m63 : Nat := certificateQuadGeo8R11PosYMask65
private noncomputable def m64 : Nat := certificateQuadGeo8R11PosYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo8R11PosYMask67
private noncomputable def m64c450 : Nat := certificateQuadGeo8R11PosYMask68
private noncomputable def m65 : Nat := certificateQuadGeo8R11PosYMask69
private noncomputable def m66 : Nat := certificateQuadGeo8R11PosYMask70
private noncomputable def m67 : Nat := certificateQuadGeo8R11PosYMask71
private noncomputable def m68 : Nat := certificateQuadGeo8R11PosYMask72
private noncomputable def m69 : Nat := certificateQuadGeo8R11PosYMask73
private noncomputable def m70 : Nat := certificateQuadGeo8R11PosYMask74
private noncomputable def m71 : Nat := certificateQuadGeo8R11PosYMask75
private noncomputable def m72 : Nat := certificateQuadGeo8R11PosYMask76
private noncomputable def m73 : Nat := certificateQuadGeo8R11PosYMask77
private noncomputable def m74 : Nat := certificateQuadGeo8R11PosYMask78
private noncomputable def m75 : Nat := certificateQuadGeo8R11PosYMask79
private noncomputable def m76 : Nat := certificateQuadGeo8R11PosYMask80
private noncomputable def m77 : Nat := certificateQuadGeo8R11PosYMask81
private noncomputable def m78 : Nat := certificateQuadGeo8R11PosYMask82
private noncomputable def m79 : Nat := certificateQuadGeo8R11PosYMask83
private noncomputable def m80 : Nat := certificateQuadGeo8R11PosYMask84
private noncomputable def m81 : Nat := certificateQuadGeo8R11PosYMask85
private noncomputable def m82 : Nat := certificateQuadGeo8R11PosYMask86
private noncomputable def m83 : Nat := certificateQuadGeo8R11PosYMask87
private noncomputable def m84 : Nat := certificateQuadGeo8R11PosYMask88

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [69617, 69636, 298909, 53385, 100613, 48459, 43575, 93975, 34481, 69676, 42611, 69735, 66917,
    311009, 27249, 78900, 293739, 104185, 107007, 125521, 108739, 178915, 537, 175718, 63589,
    69837, 45740, 104076, 42764, 106975, 100841, 79057, 37572, 64158, 545, 142034, 129700, 140013,
    299000, 108286, 353, 503, 46035, 49312, 69942, 107091, 42846, 104090, 45349, 69959, 112101,
    45918, 114944, 10835, 115495, 243163, 150374, 100862, 205474, 104282, 37815, 79785, 150325,
    293828, 136262, 66974, 291495, 104348, 179219, 94568, 115719, 35823, 158040, 112540, 71021,
    185755, 112377, 95064, 27462, 139319, 236080, 180313, 79769, 66382, 79333, 44026, 35187,
    112303, 1192, 39658, 44097, 150477, 10586, 95492, 301778, 95154, 180236, 180250, 70123, 1767,
    196125, 49634, 112563, 49971, 271377, 109450, 112176, 160870, 42601, 104159, 79856, 94947,
    253598, 39525, 109989, 70637, 80468, 115893, 180265, 96097, 52906, 147435, 114898, 64737,
    180282, 373547, 12326, 112255, 43814, 70763, 112502, 35009, 70657, 45225, 70711, 39145,
    101622, 49967, 38124, 12267, 267661, 80617, 150972, 140100, 11045, 196005, 35866, 39130,
    129970, 196098, 80380, 105251, 11160, 39545, 12150, 70790, 180815, 314980, 201011, 151307,
    159057, 280114, 13051, 115030, 151188, 82217, 107933, 12451, 178014, 170102, 42885, 180477,
    116701, 357342, 151257, 177952, 163106, 28895, 14859, 49770, 82924, 236539, 101792, 178845,
    229474, 194103, 180393, 243323, 13422, 35462, 180406, 123276, 292429, 112406, 81017, 180526,
    170659, 333732, 180336, 101699, 46782, 108908, 180490, 169900, 52950, 101152, 206408, 346241,
    2702, 166309, 167078, 361556, 359707, 266996, 343400, 379762, 14086, 39601, 50127, 169936,
    54956, 54974, 12573, 96638, 312901, 127822, 217714, 143778, 411230, 218238, 96717, 277971,
    180880, 170277, 165864, 189768, 212290, 83275, 15165, 31274, 15352, 180693, 126250, 229967,
    72546, 125992, 181475, 65560, 200452, 15499, 159420, 72654, 151843, 84934, 180748, 56052,
    17217, 320715, 124772, 97136, 153561, 17618, 159554, 5121, 117937, 206862, 128979, 180761,
    105292, 104586, 200014, 299153, 314955, 140592, 81087, 344034, 128775, 365079, 69469, 112694,
    180382, 180831, 209553, 36367, 67459, 46848, 73156, 105368, 180847, 170742, 123705, 169969,
    180879, 153143, 17880, 112746, 17912, 16550, 131800, 137186, 327213, 67488, 48653, 179542,
    46964, 30080, 61956, 105048, 181471, 181004, 132034, 181027, 105676, 181061, 241145, 113365,
    178319, 84983, 181491, 105709, 40355, 272957, 46528, 181084, 55956, 193821, 206679, 152682,
    105754, 166415, 85085, 221426, 181107, 115164, 164681, 14617, 181125, 261800, 83950, 171065,
    171082, 227979, 83959, 123843, 36813, 218158, 41279, 302552, 113530, 63672, 51230, 348151,
    152061, 105837, 85513, 181226, 16315, 50389, 17757, 310312, 97251, 168972, 180774, 180790,
    112592, 54190, 236728, 112624, 104805, 104819, 46803, 177369, 40757, 71448, 130211, 242305,
    167365, 152227, 101964, 115040, 115065, 97750, 107397, 195323, 304734, 118008, 169984, 180969,
    118039, 40258, 181379, 72438, 254714, 162233, 16811, 187805, 180723, 73837, 127133, 390689,
    64224, 163241, 201729, 105117, 107530, 279928, 137464, 83685, 267112, 250541, 195716, 131131,
    36643, 51087, 181514, 162031, 85161, 181136, 181526, 244114, 190483, 181536, 180002, 153482,
    109049, 317626, 294661, 17452, 51146, 181164, 181592, 294712, 113478, 31835, 16098, 4942,
    16115, 181731, 131360, 30533, 113541, 181185, 84222, 181209, 212717, 44358, 84256, 242843,
    116648, 206253]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [181241, 71373, 380993, 150072, 48354, 63746, 13333, 73362, 170817, 243354, 278148, 127300,
    153209, 65388, 50735, 160981, 3089, 181395, 55828, 40918, 50808, 102158, 127475, 343409,
    73555, 164636, 278177, 82648, 137292, 311175, 113254, 46596, 144319, 109936, 186036, 98280,
    117867, 144388, 4973, 181760, 85886, 317867, 422103, 426388, 244437, 295159, 250861, 181898,
    181909, 181929, 123939, 250873, 181942, 404059, 144724, 380088, 410939, 268755, 181980,
    262587, 236061, 171459, 413755, 365589, 190870, 133053, 407670, 285789, 182150, 182175,
    240451, 407039, 383102, 113919, 428346, 352295, 86612, 413040, 182208, 106084, 182240, 209799,
    323054, 262893, 399665, 106099, 19184, 313357, 86813, 191084, 182287, 218813, 405531, 391648,
    263038, 423160, 380040, 171824, 32250, 263065, 171878, 57196, 424274, 295851, 430573, 305609,
    309592, 148199, 87186, 271725, 414099, 182482, 182506, 182534, 427777, 106195, 295975, 405854,
    20014, 305784, 425796, 256519, 149618, 263288, 404262, 182629, 210823, 182646, 182687, 47346,
    237851, 351213, 359780, 182764, 182805, 421949, 391297, 98890, 428193, 417856, 87760, 87779,
    283286, 47381, 176202, 20775, 162472, 182938, 331499, 412078, 191588, 352580, 129239, 405889,
    357610, 182965, 411975, 198407, 153961, 425825, 129268, 183056, 114316, 106256, 102661,
    124156, 258760, 224759, 106277, 176291, 163493, 354085, 406481, 251707, 286109, 179258, 67774,
    183178, 296520, 183190, 177100, 21088, 404391, 263849, 401295, 251766, 253316, 183289, 114352,
    88520, 258821, 183343, 21464, 258845, 251963, 183407, 183423, 390023, 283614, 7774, 88851,
    183471, 183484, 183500, 364242, 183509, 154538, 386762, 253702, 252162, 88920, 106352, 406023,
    402307, 292232, 412155, 231521, 183578, 390049, 179269, 224855, 119737, 341822, 406091,
    383948, 348030, 165125, 411930, 340847, 356121, 183670, 338891, 196984, 119943, 429594,
    412059, 165206, 183718, 183754, 275689, 166622, 404450, 177718, 259318, 188866, 347179, 89529,
    183850, 183856, 183884, 51580, 183926, 356221, 22545, 22589, 188178, 257233, 183952, 114458,
    76140, 173393, 366080, 183977, 257248, 106474, 178547, 183999, 347281, 221321, 106526, 237937,
    314039, 89836, 227419, 339757, 198040, 167937, 398561, 412206, 354567, 184031, 243018, 184053,
    90064, 424719, 184108, 99493, 120795, 99520, 184191, 310001, 173843, 264408, 403518, 264478,
    184256, 370008, 424913, 48377, 192879, 386560, 243294, 8993, 155868, 155884, 356370, 384862,
    318593, 249203, 369096, 184377, 41975, 59954, 387522, 334126, 203704, 358798, 156143, 397226,
    346607, 203799, 184544, 418280, 321096, 9432, 297387, 203838, 177799, 23845, 184586, 187713,
    184639, 184655, 216011, 121228, 184700, 361881, 362043, 156307, 246342, 121356, 184787,
    121364, 184800, 179824, 280217, 307559, 197194, 178732, 24124, 361164, 184844, 165459, 174491,
    289686, 392893, 91398, 108215, 166714, 184870, 374078, 184902, 219570, 235213, 121626, 99973,
    77316, 220742, 184931, 186340, 359493, 47821, 185002, 187025, 166755, 405448, 24569, 9914,
    189102, 185020, 185029, 297793, 51838, 24683, 128377, 326212, 232616, 100119, 156757, 385890,
    156781, 146324, 412411, 428662, 408222, 185142, 185157, 185171, 169100, 426244, 174908,
    265546, 33816, 265555, 60846, 301410, 292108, 25434, 252456, 139753, 382507, 185322, 135133,
    92740, 377819, 281542, 92819, 122405, 185353, 185372, 92848, 25639, 258130, 185391, 403978,
    165690, 109152, 185460, 410646, 185475, 160458, 185488, 106837, 315558, 63568, 25848, 321652,
    111190, 157369, 431735, 52390, 61396, 169384, 185552, 235986, 108268, 185603, 185616, 233527,
    93852]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat := [106947,387127,205373,175685,227800,157715]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [102995, 100649, 43541, 26619, 93943, 315671, 34387, 195211, 34326, 83, 9992, 66769, 78792,
    34372, 93930, 63083, 205422, 52553, 42538, 94230, 205394, 103092, 104056, 285428, 43851,
    38926, 169410, 94240, 52698, 78940, 94076, 26941, 34751, 157869, 10222, 94060, 27229, 270382,
    66891, 100693, 38937, 10092, 38846, 525, 123074, 34423, 100656, 27281, 282292, 45897, 109189,
    27246, 34843, 43706, 111555, 34959, 79347, 45366, 195217, 270744, 158945, 11122, 312145,
    70502, 52915, 311031, 100970, 287325, 104748, 300276, 39885, 27959, 150484, 255577, 111838,
    43609, 42686, 782, 259173, 70168, 94933, 107795, 10678, 150731, 266600, 312126, 79855, 107905,
    222293, 375421, 104124, 79388, 43877, 70591, 101580, 109416, 48857, 316927, 322193, 54062,
    28052, 28675, 104620, 37975, 39858, 187040, 189128, 35881, 196094, 49620, 198636, 80447,
    104099, 247821, 107123, 103240, 101114, 178089, 108841, 95837, 70832, 123204, 210946, 80451,
    80026, 40569, 208523, 104681, 315007, 94696, 68479, 80522, 151060, 52879, 96138, 79983,
    303704, 1703, 150632, 101646, 37915, 43962, 166232, 30748, 81689, 111575, 82857, 43022, 81136,
    81882, 104662, 151119, 186678, 176956, 194066, 346184, 236619, 162363, 137669, 64755, 95313,
    12189, 97322, 101201, 53872, 1624, 196135, 101018, 1646, 188391, 96163, 270878, 12756, 96246,
    39912, 39692, 200097, 195660, 113013, 294187, 103639, 82911, 82005, 71303, 54362, 187428,
    164059, 104905, 2231, 82988, 167306, 54465, 80821, 96736, 244254, 351906, 84812, 170924,
    85706, 194247, 333757, 194257, 15539, 369348, 85729, 83651, 247202, 170964, 189361, 195702,
    162012, 190217, 85786, 68767, 85034, 152784, 144286, 395571, 190260, 218434, 267715, 83933,
    29202, 85536, 43333, 240522, 153645, 80345, 44749, 95227, 95365, 43750, 104633, 247857, 46762,
    136641, 178240, 111368, 103605, 151453, 95581, 95746, 272471, 200248, 104924, 83020, 82342,
    351044, 13230, 40111, 82394, 43076, 108972, 82446, 254980, 244027, 180633, 244293, 13398,
    17832, 72252, 73168, 365502, 72289, 84515, 112732, 294530, 193717, 131745, 112767, 137180,
    110140, 279639, 84684, 293266, 250462, 107485, 140800, 111648, 383534, 40332, 36556, 105592,
    229547, 118117, 137447, 48942, 177947, 105100, 105128, 261682, 259753, 252902, 335649, 322366,
    85069, 85119, 309169, 309184, 206718, 147528, 178173, 15815, 110300, 105151, 405085, 351019,
    166436, 47119, 105804, 85833, 209396, 383028, 153029, 259625, 262281, 206210, 127693, 98413,
    97246, 208978, 18923, 206875, 86576, 254736, 271026, 408499, 133522, 108532, 87129, 87149,
    110554, 337198, 333844, 258691, 106182, 295961, 6737, 370776, 245124, 191526, 87727, 416011,
    378452, 327828, 323512, 88030, 302776, 88170, 224718, 119206, 338536, 417896, 186089, 345015,
    88357, 253299, 256816, 345091, 289167, 154659, 257020, 325089, 264165, 411478, 22271, 51518,
    351238, 120166, 106447, 231879, 329783, 99328, 235086, 76364, 411901, 348312, 194926, 366317,
    291975, 68043, 68062, 370219, 405175, 187677, 260468, 346431, 400212, 48409, 397772, 265015,
    174532, 178739, 349867, 187402, 44529, 91632, 91683, 157048, 319944, 375204, 235233, 279744,
    359061, 92812, 33942, 61081, 175161, 359101, 292786, 169128, 279822, 321949, 269575]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [48217, 94161, 66335, 94154, 78805, 63095, 275, 277816, 94414, 340020, 44616, 79524, 49594,
    80271, 220135, 101743, 94382, 107811, 26716, 311041, 95142, 39435, 242099, 395, 48158, 35417,
    63616, 79738, 49667, 107355, 34796, 69789, 93996, 79111, 269883, 70042, 129995, 95624, 12027,
    205851, 11083, 253601, 233595, 357748, 54101, 158317, 206477, 185789, 71356, 4082, 159371,
    249612, 316727, 78975, 27204, 103272, 80581, 80632, 101065, 101590, 12000, 44069, 288024,
    107142, 11812, 169808, 3873, 71580, 107215, 81420, 163169, 80890, 109780, 194132, 147738,
    82611, 73542, 83554, 153290, 229557, 41146, 83887, 346801, 179964, 248241, 105951, 211208,
    392738, 230649, 118669, 335247, 379914, 377359, 119198, 334007, 119961, 324212, 89852, 292904,
    106627, 259540, 260512, 258147, 108236]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [94154, 198420, 125517, 94288, 34411, 78805, 63095, 275, 94844, 277816, 61560, 314910, 94399,
    211448, 340020, 26716, 79526, 49594, 80271, 101743, 94382, 27931, 260909, 291313, 150661,
    220135, 136222, 95142, 53895, 63211, 79738, 39435, 149036, 357748, 34796, 69789, 79170, 395,
    269883, 103272, 35833, 101065, 95624, 95436, 80154, 169808, 206477, 71356, 115098, 188380,
    78975, 68242, 49874, 80101, 80581, 189602, 3873, 158317, 71580, 200145, 72935, 211549, 101769,
    200209, 107215, 28981, 80890, 109780, 194132, 3114, 82611, 73542, 181684, 49194, 85017,
    412514, 85196, 190527, 83887, 109958, 179964, 74106, 248241, 316727, 228142, 86543, 230649,
    383729, 141336, 389410, 379914, 119198, 334007, 412558, 126742, 306831, 324212, 89852, 292904,
    260512, 280703, 134962, 188198, 48022, 108236]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 104, 94161, 199399, 43791, 34411, 139837, 63095, 161389, 293755, 27298, 26727, 49594,
    125517, 27204, 277816, 340020, 68242, 26716, 150854, 95142, 44616, 395, 29262, 38988, 291313,
    49667, 107355, 101065, 53895, 149036, 206477, 185789, 124561, 42588, 35417, 129995, 12000,
    44069, 205851, 169808, 29465, 3873, 71580, 45471, 101769, 200209, 107215, 109780, 73233,
    261592, 177087, 73542, 115098, 181684, 170979, 177432, 412514, 85196, 164421, 179964, 248241,
    316727, 228142, 105951, 86543, 392738, 188725, 141336, 389410, 118669, 335247, 379914, 119198,
    21038, 283397, 259540]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [15, 48217, 26649, 94161, 66335, 199399, 43791, 161389, 266363, 104210, 39040, 44616, 27204,
    63616, 101743, 107811, 79524, 150854, 253601, 80271, 242099, 273, 29262, 38988, 53895, 206477,
    107355, 93996, 79111, 269883, 195345, 124916, 11699, 11812, 254470, 280459, 185789, 294409,
    38074, 249612, 42588, 53971, 35417, 80581, 80632, 1431, 129995, 12000, 205851, 44786, 288024,
    107142, 29465, 161870, 109780, 73233, 177087, 194132, 147738, 189854, 73542, 170355, 83554,
    153290, 167512, 244339, 177432, 412514, 261863, 98343, 164421, 392738, 118669, 335247, 283397,
    409905, 173204, 324212, 292904, 429483, 260436, 106631, 370240]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [15, 45159, 52535, 100649, 93943, 195211, 66769, 9992, 78790, 34372, 93930, 34411, 42530, 52553,
    52698, 27229, 285428, 38926, 139837, 198420, 103092, 112095, 104056, 61560, 169411, 100693,
    94154, 293755, 94076, 128487, 34547, 94050, 27283, 125517, 395, 282292, 78940, 26941, 94288,
    94240, 27246, 109191, 26716, 64516, 100656, 34423, 94844, 42624, 66891, 277816, 34959, 148651,
    69789, 100871, 100970, 101580, 53895, 42588, 254321, 79363, 108730, 68242, 782, 79298, 254647,
    247731, 186892, 10993, 271364, 269963, 150484, 282305, 125191, 94497, 39040, 79855, 107905,
    311031, 125552, 61806, 291313, 108885, 312126, 52778, 95642, 1703, 49594, 260909, 1240, 79738,
    268013, 54062, 210946, 104620, 42876, 79983, 150632, 37915, 63211, 94631, 104748, 103516,
    70502, 52879, 28675, 112319, 198636, 80451, 101646, 81689, 169736, 185913, 315007, 11122,
    80522, 61742, 268466, 39885, 27959, 107123, 103240, 107215, 199883, 72970, 161906, 82307,
    101065, 95624, 39858, 79794, 30748, 54103, 46762, 375442, 81882, 186686, 164059, 200209,
    367337, 2231, 199259, 84394, 113082, 71404, 278093, 109958, 69432, 153645, 44741, 97322,
    95227, 49620, 101018, 96138, 1646, 43750, 40554, 115847, 140200, 169808, 220404, 247857,
    142132, 294187, 72935, 82005, 71303, 322337, 2193, 46359, 71356, 101385, 198536, 167306,
    44209, 83020, 104947, 262315, 212177, 72289, 84515, 341122, 244254, 383534, 105594, 188512,
    85743, 309169, 152830, 186598, 218434, 267715, 188380, 83925, 140962, 164421, 179964, 85536,
    43333, 259625, 316727, 67622, 228142, 12189, 97306, 95365, 11066, 293880, 208523, 46136,
    189602, 221092, 189316, 81728, 200868, 116130, 220473, 96246, 136641, 357355, 71580, 222628,
    84377, 151453, 103639, 151119, 95750, 404027, 101769, 112442, 186697, 235491, 300631, 17832,
    365502, 84502, 105404, 72331, 188458, 211942, 187161, 290920, 113144, 153185, 167446, 279639,
    74462, 84684, 3114, 72451, 97976, 167487, 105523, 83542, 140800, 15271, 126237, 115098, 36556,
    190160, 229547, 338258, 85706, 166374, 170964, 278017, 195702, 162012, 83706, 190217, 335649,
    56034, 38450, 412514, 190260, 190527, 102291, 132511, 98259, 190309, 47131, 164736, 273249,
    41282, 29202, 338205, 228075, 312933, 206210, 97270, 208978, 150138, 147933, 413019, 405748,
    86062, 268779, 198388, 378879, 379777, 148064, 86543, 188627, 376238, 271026, 133526, 270677,
    263092, 188725, 258691, 230649, 295961, 383729, 389410, 370776, 194657, 172035, 191475,
    423684, 379914, 191526, 87727, 312440, 188799, 88030, 88170, 119198, 214464, 58763, 257125,
    403319, 275526, 89276, 412558, 126742, 33390, 192512, 306887, 363239, 391849, 155379, 90163,
    245862, 192687, 174014, 318582, 155845, 322138, 65988, 174133, 380879, 9156, 215797, 377752,
    68062, 370219, 307429, 260468, 24022, 289636, 91200, 307630, 278692, 246377, 174532, 412941,
    91516, 232515, 91632, 43461, 91683]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [43541, 102995, 83, 78805, 34751, 63083, 525, 63095, 78975, 38937, 45897, 69873, 205394, 94399,
    123074, 195217, 109416, 34775, 42686, 34843, 104099, 247821, 220135, 43706, 158945, 40569,
    101114, 79388, 10678, 101201, 125767, 162041, 303704, 80026, 49413, 39326, 48857, 819, 178089,
    176956, 95812, 43851, 78835, 269883, 35881, 80581, 80447, 149036, 96163, 64826, 43022, 81136,
    104905, 82201, 340020, 70042, 95313, 28052, 28066, 35833, 80101, 53872, 196094, 300276,
    123204, 35274, 1735, 1746, 193516, 3873, 103605, 113013, 95581, 211549, 211699, 82911, 97563,
    187428, 200248, 164451, 54465, 294530, 96736, 290900, 110140, 96793, 351906, 293266, 126197,
    312202, 137447, 48942, 189361, 259753, 85119, 309184, 405085, 47119, 310292, 17486, 209402,
    153029, 334916, 3694, 344402, 86576, 106068, 254736, 237555, 408499, 145377, 108532, 133614,
    333844, 106182, 327828, 119206, 120166, 106447, 324212, 89852, 377409, 194926, 115333, 346431,
    44529]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R11.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo8R11PosY_c9` for the quad geo8r11pos y case. -/
noncomputable def quadGeo8R11PosY_c9 : List Nat :=
  [9952, 44722, 78805, 157768, 63978, 63095, 94207, 292, 52586, 78975, 111555, 26921, 128539,
    34775, 69873, 115478, 195217, 34843, 300183, 150585, 79170, 369523, 42769, 169591, 189567,
    109416, 199652, 78835, 94399, 34533, 142108, 79388, 11479, 104099, 220135, 150644, 82201,
    94325, 28066, 80101, 196094, 142182, 125767, 162041, 80447, 1746, 795, 80026, 39326, 46264,
    13476, 64826, 36165, 43022, 189286, 71315, 209518, 14126, 117702, 50937, 312202, 179592,
    405085, 29183, 36788, 124561, 66629, 70042, 95313, 129966, 35833, 63278, 123204, 44069, 35274,
    49413, 193516, 188272, 81670, 194018, 54232, 280882, 81136, 45471, 97563, 164451, 171148,
    294530, 166838, 290900, 112771, 196180, 96793, 96890, 126197, 41025, 84790, 142397, 15384,
    189375, 259753, 167562, 65641, 304590, 85119, 55345, 233795, 51134, 205783, 17486, 105805,
    85493, 103858, 3694, 278269, 86576, 106068, 145377, 227094, 87409, 119206, 154175, 231838,
    324212, 413902, 121066, 232062, 186272, 115333, 369238]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, 8, 1) (1, 0, 1) quadGeo8R11PosY_c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [104, 63947, 102995, 9952, 157768, 69331, 63982, 94207, 111555, 160764, 103037, 43851, 292,
    63083, 26921, 525, 34677, 34775, 53412, 128539, 10730, 28066, 199652, 287325, 220135, 94399,
    34533, 103156, 10678, 189567, 12756, 43022, 176956, 35881, 11144, 125767, 52888, 150911,
    95419, 1746, 226491, 64826, 46747, 196506, 71315, 50937, 312202, 179592, 405085, 29183, 36788,
    200610, 5100, 160799, 129966, 80101, 63278, 44069, 163888, 151046, 39326, 312875, 322472,
    13476, 29437, 54232, 45471, 284692, 97563, 14126, 171148, 96793, 41025, 84790, 142397, 30121,
    194257, 73874, 170979, 28639, 189375, 256109, 189920, 55345, 282260, 51134, 47119, 98351,
    209402, 45586, 85493, 103858, 124561, 344402, 19294, 262928, 354673, 164816, 317144, 360659,
    231838, 413902, 76775, 23558, 121066, 232062, 186272]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [43541, 104, 102995, 103037, 34751, 69331, 26921, 27204, 63083, 109416, 43851, 205394, 161389,
    525, 34677, 45897, 63095, 195217, 34843, 45366, 53412, 34533, 177310, 48857, 43706, 157873,
    287325, 52888, 40569, 38937, 272237, 10678, 100990, 11144, 303704, 158945, 247821, 101114,
    43022, 176956, 123074, 79388, 64776, 95313, 28052, 35881, 162041, 12756, 104905, 405085,
    29183, 200610, 5100, 124561, 68479, 150731, 196094, 300276, 123204, 44069, 95419, 266600,
    43804, 312875, 13476, 196506, 39692, 3873, 125720, 45471, 103605, 113013, 187428, 200248,
    82201, 54465, 14126, 310894, 72252, 171148, 294530, 96736, 137180, 130753, 351906, 187200,
    48942, 170979, 189361, 259753, 85119, 309184, 189920, 218132, 47119, 310292, 98351, 220445,
    153029, 153043, 334916, 98413, 344402, 86576, 254736, 408499, 262928, 108532, 333844, 106182,
    220916, 354673, 302776, 351234, 231838, 194926, 417634, 346431, 60674, 44529]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 102995, 52535, 45155, 104, 26649, 93930, 78792, 34411, 63083, 193313, 104056, 52553,
    103094, 69331, 63982, 161389, 139837, 43791, 38926, 150247, 94076, 169411, 27204, 34547,
    26941, 94161, 125517, 34533, 94446, 94060, 78823, 157873, 111555, 68242, 27184, 293755,
    272237, 128487, 10313, 66891, 53412, 109189, 525, 42588, 210748, 43706, 45366, 241185, 100970,
    34677, 180206, 10893, 94497, 158053, 150484, 49667, 368868, 39040, 43804, 208692, 107795,
    10730, 163765, 247821, 66391, 177310, 217602, 27298, 125552, 28066, 150837, 270039, 39441,
    147147, 291313, 287325, 79496, 10678, 12189, 150852, 163888, 39885, 95225, 95642, 36025,
    104620, 151046, 193346, 11144, 1431, 52888, 28675, 150911, 36045, 226491, 49109, 12282,
    160799, 35881, 1646, 268466, 37915, 49594, 293964, 107215, 291550, 176956, 169736, 80089,
    95626, 169593, 38988, 40554, 105317, 209028, 12756, 180365, 151087, 186904, 185791, 164041,
    187428, 186686, 164059, 200209, 101385, 199259, 164108, 236580, 218434, 17661, 100990, 294018,
    101065, 94615, 123227, 260909, 80906, 196470, 239607, 101676, 12415, 84377, 185760, 212161,
    101769, 108841, 2229, 103663, 112358, 198536, 44192, 163946, 171148, 177087, 84790, 125913,
    142397, 30121, 46480, 4670, 55896, 294635, 170979, 284882, 189361, 152784, 309169, 189920,
    147528, 179402, 105151, 267715, 29154, 102291, 29183, 200610, 47119, 392925, 56176, 68789,
    164421, 5100, 153043, 163662, 43335, 45603, 259625, 189937, 124561, 97270, 150138, 163957,
    49616, 79621, 44069, 82808, 188264, 322472, 169808, 220404, 13476, 29387, 109651, 147282,
    188304, 36117, 189658, 169849, 200868, 12747, 200097, 195660, 185820, 167267, 151290, 55612,
    54342, 185839, 185840, 185917, 14126, 73233, 365502, 261592, 110103, 72289, 96736, 211942,
    340906, 290071, 113144, 284849, 95995, 341122, 56305, 279639, 181417, 166300, 41025, 105567,
    36495, 190150, 190405, 126267, 137416, 181684, 84910, 194257, 29045, 335649, 162320, 179609,
    256109, 177424, 144268, 162363, 190513, 97013, 166436, 171088, 171243, 98288, 331709, 102308,
    186053, 39816, 98343, 41282, 220445, 103858, 74565, 312933, 152077, 5218, 112879, 228142,
    63820, 344402, 394478, 19315, 110554, 295887, 333844, 292652, 188741, 263305, 402823, 191331,
    410723, 191475, 269135, 411831, 153855, 166502, 411390, 288999, 75214, 275300, 346976, 258865,
    172869, 177690, 192192, 203162, 58985, 173193, 166133, 51557, 339054, 393518, 192512, 102715,
    361522, 388227, 235086, 391849, 242596, 245862, 128229, 106588, 47548, 23001, 90299, 303426,
    280619, 192761, 342212, 174010, 23558, 195005, 155903, 155916, 322138, 412276, 186272, 232117,
    413607, 176981, 215797, 381434, 429483, 41992, 186300, 166640, 33649, 24022, 334135, 318818,
    319863, 99834, 9673, 384259, 44529, 174701, 401653, 43461, 165577]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [100649, 43541, 93943, 66769, 195211, 34326, 9992, 205394, 285428, 100693, 38937, 26921, 199399,
    34751, 52698, 43609, 112095, 123074, 26706, 125191, 312145, 43851, 109416, 94240, 100656,
    277816, 27143, 42624, 148651, 782, 311031, 158945, 27246, 395, 104748, 29262, 195345, 44786,
    312126, 34959, 94696, 54062, 300276, 96138, 11699, 80451, 303704, 27959, 1240, 40569, 150412,
    101114, 82005, 199883, 61560, 27229, 44616, 79388, 64776, 150731, 11122, 80522, 196094, 70502,
    210946, 101018, 198636, 39858, 208523, 81689, 71303, 104905, 84394, 71396, 186598, 85536,
    334916, 67622, 80345, 44741, 97322, 103516, 151060, 70832, 95365, 52879, 293880, 104597,
    42876, 53895, 37975, 115847, 103240, 115706, 166232, 30748, 140200, 142132, 39692, 151453,
    151119, 112442, 167306, 104924, 54465, 40234, 351906, 3114, 72496, 188512, 162012, 309184,
    38450, 144286, 405085, 351019, 162373, 228075, 179964, 153645, 254736, 271026, 348903, 262928,
    87149, 295961, 370776, 191526, 354673, 378452, 323512, 88030, 302776, 51518, 377409, 186981,
    194926, 9156, 246214, 346431, 397772, 91516, 60674, 91632, 91683]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [100649, 63947, 66769, 93943, 195211, 285428, 42530, 26921, 100693, 43851, 193334, 198420,
    94207, 34372, 157768, 112095, 66346, 148651, 160764, 10993, 100871, 79855, 100656, 277816,
    199652, 94240, 292, 34423, 27283, 150505, 395, 42624, 94844, 26706, 312126, 27246, 27229,
    195234, 34959, 254647, 311031, 70502, 254321, 54062, 11122, 95419, 27959, 115706, 208523,
    64826, 199883, 61560, 69789, 782, 44741, 210946, 198636, 80451, 150632, 79794, 1240, 81689,
    161868, 211699, 82005, 50937, 188512, 282260, 67622, 268013, 97306, 97322, 70960, 291508,
    63278, 95365, 101018, 293880, 42866, 53895, 189567, 30748, 140200, 189612, 46747, 81092,
    72811, 217951, 222628, 284692, 151453, 151119, 81331, 71303, 322337, 72970, 83020, 235491,
    278093, 187161, 15136, 130753, 74462, 3114, 338258, 278017, 28639, 143560, 38450, 18077,
    98259, 164736, 304609, 112842, 273249, 338205, 179964, 85536, 153645, 74240, 429281, 262928,
    87151, 188725, 295961, 383743, 207071, 370776, 191526, 102564, 164816, 188799, 210210, 186949,
    426860, 377409, 411940, 65988, 9156, 377752, 160078, 276616, 91200]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [111277, 78779, 198420, 26686, 193334, 43631, 199399, 94207, 43609, 94844, 301591, 42854, 292,
    27221, 38883, 277816, 199230, 157768, 48503, 27143, 52620, 160764, 148651, 26706, 168396,
    243529, 39097, 150585, 61560, 27246, 243501, 70945, 44786, 79794, 169557, 29262, 1300, 70960,
    80451, 42866, 268139, 115706, 52643, 96210, 81689, 30873, 161868, 108434, 153603, 30691, 1365,
    291508, 151060, 45382, 95419, 95531, 12036, 140200, 189612, 200808, 36165, 13660, 186380,
    284692, 104680, 226602, 235491, 170026, 338258, 31465, 177947, 31516, 30188, 113409, 38450,
    15859, 30345, 282260, 369276, 176972, 125436, 162379, 179964, 153068, 153644, 372610, 295563,
    429281, 188696, 139679, 295961, 383743, 408528, 296004, 187699, 164816, 188799, 302776,
    275274, 7883, 356041, 256988, 58908, 210210, 165226, 225149]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [111277, 93943, 100649, 285428, 34326, 43851, 43631, 78779, 199399, 26686, 193334, 34751, 43609,
    94240, 104374, 66346, 27143, 292, 42626, 169429, 38937, 38883, 34959, 311031, 291508, 195345,
    150585, 27229, 160764, 243501, 104748, 115706, 40569, 259173, 376001, 151060, 11699, 80451,
    49937, 158945, 52647, 30748, 72811, 300592, 161868, 43718, 49356, 80345, 30691, 29262, 11122,
    28106, 124916, 293880, 303704, 37975, 44786, 268139, 169882, 142132, 13743, 194158, 189802,
    243846, 65201, 188512, 31465, 304593, 186598, 30345, 125436, 162373, 153645, 348903, 392738,
    383743, 187699, 102564, 188799, 302776, 172470, 165226, 51518]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 102995, 43541, 93943, 100649, 104, 78779, 9992, 34326, 26649, 78792, 93930, 34372, 104056,
    103092, 63083, 44725, 94230, 69331, 205394, 285428, 199399, 34751, 38926, 43791, 43851, 78823,
    169411, 94240, 27229, 100693, 94161, 26840, 34677, 94367, 27204, 266449, 109189, 38883, 38863,
    525, 100656, 44616, 34959, 42686, 42588, 66891, 45366, 39501, 43609, 43706, 123074, 94060,
    660, 270744, 312145, 676, 109416, 64464, 107025, 38937, 125191, 11020, 177310, 39040, 104374,
    150484, 27143, 107795, 104748, 158945, 272237, 287325, 381636, 10893, 150731, 11122, 158053,
    43718, 396002, 49356, 27967, 40569, 259173, 79388, 64776, 104210, 311031, 29262, 80089, 64912,
    123227, 49937, 39859, 247821, 166232, 360384, 208523, 28052, 260872, 150852, 195345, 28106,
    52888, 124916, 108841, 321371, 94696, 53938, 80345, 35881, 11144, 80522, 1431, 96138, 11699,
    293880, 12170, 38988, 150632, 37975, 44786, 187040, 101114, 30748, 206276, 269656, 346735,
    185789, 167069, 176956, 164451, 84394, 107355, 179402, 218434, 212404, 64403, 98343, 5259,
    97246, 35417, 294018, 101201, 27950, 1624, 151060, 61790, 79959, 40554, 37915, 293964, 43962,
    12756, 142132, 39912, 84367, 161868, 2076, 164041, 71303, 187428, 29669, 104905, 50501,
    200209, 65309, 112358, 169736, 82988, 194066, 195864, 346184, 84421, 129202, 84726, 187180,
    170924, 85729, 170979, 147528, 105766, 187120, 271655, 83840, 162373, 164421, 5100, 228075,
    334916, 259625, 124561, 228142, 64755, 97322, 129995, 95626, 101018, 44069, 43750, 80594,
    303704, 170634, 2314, 66422, 80906, 13476, 355281, 116130, 12747, 136641, 200097, 310209,
    195660, 13743, 151290, 95746, 2231, 44192, 164108, 104719, 255676, 167306, 104924, 54465,
    14126, 46439, 73233, 365502, 261592, 127082, 177087, 96736, 211942, 282544, 163190, 83154,
    351060, 277985, 291656, 113144, 243846, 40234, 131895, 125903, 351906, 279639, 293266, 170355,
    111648, 377899, 188512, 41146, 170950, 167512, 194247, 333757, 194257, 15539, 118117, 187200,
    244339, 55896, 177947, 189361, 284904, 162320, 170524, 179609, 68767, 143575, 85093, 177432,
    178173, 105151, 351019, 47119, 397860, 84029, 337901, 331709, 39816, 220445, 140573, 312933,
    153029, 152082, 262281, 112865, 344402, 254736, 271026, 348903, 262928, 392738, 87149, 393801,
    271734, 333844, 292652, 106217, 118669, 209947, 141350, 182741, 313491, 172100, 20485, 245124,
    191526, 87727, 119036, 178027, 405884, 411831, 323512, 302776, 119387, 172470, 186089, 311812,
    283397, 411392, 37033, 289167, 186794, 245599, 154659, 257020, 187269, 325091, 326066, 394705,
    257182, 22271, 51518, 51559, 231879, 350578, 329783, 235086, 89999, 414323, 225280, 377409,
    90426, 194926, 176504, 429483, 68047, 405175, 246214, 342368, 370240, 361143, 349732, 397772,
    91344, 174634, 60674, 187402, 384259, 44529, 174701, 114780]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [34387, 48217, 83, 27157, 66769, 242099, 139837, 205422, 27044, 52698, 127366, 10133, 34843,
    273, 94077, 64044, 79855, 95837, 42626, 107811, 70591, 63616, 54010, 27694, 26941, 100970,
    196094, 70502, 198636, 39885, 79111, 104124, 54062, 95313, 28533, 95227, 125662, 189128,
    254470, 43022, 103639, 151119, 280459, 206477, 82005, 186678, 117476, 190260, 405085, 139545,
    240522, 52879, 101609, 104756, 48608, 104620, 39638, 288024, 136662, 104681, 81992, 72252,
    73168, 177059, 294530, 112767, 147738, 162014, 261714, 144286, 15815, 110300, 267715, 83908,
    38540, 137669, 294409, 153645, 127693, 98413, 208978, 84330, 408499, 108532, 141290, 370776,
    107626, 378452, 187699, 88030, 338536, 21038, 172630, 37084, 22301, 76364, 41907, 366317,
    91375, 361192, 91683]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [45155, 83, 34411, 66769, 195211, 193313, 139837, 42538, 52698, 210748, 34843, 127366, 293755,
    128487, 94076, 125517, 68242, 107811, 125552, 79855, 49667, 222293, 157873, 42626, 39885,
    26941, 34533, 27298, 782, 100970, 187413, 196094, 300276, 198636, 312126, 27694, 54062, 95313,
    12189, 95227, 101065, 70502, 12000, 28675, 189128, 81689, 43022, 103639, 151119, 82005,
    186678, 164059, 107215, 198536, 190260, 139545, 95365, 52879, 104620, 103240, 115706, 96163,
    39692, 169703, 291550, 72252, 72289, 72496, 85706, 317464, 162012, 190217, 144286, 412514,
    334192, 15815, 218132, 267715, 29183, 200610, 47131, 140986, 137669, 153645, 127693, 98413,
    208978, 163957, 84330, 408499, 108532, 110554, 320509, 295961, 370776, 191475, 107626, 378452,
    187699, 88030, 21038, 192192, 22301, 393518, 41871, 41907, 370219, 121206, 91375, 91683]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [45155, 26686, 34411, 27157, 139837, 242099, 34555, 10133, 160756, 34591, 127366, 52586, 10460,
    163888, 94076, 157873, 107811, 28066, 49109, 54010, 42626, 100970, 125552, 157988, 39885,
    63616, 49667, 103077, 34533, 27298, 243501, 115706, 268148, 27694, 164059, 125517, 30691,
    158136, 36025, 36045, 280459, 220501, 139545, 160799, 95225, 101065, 39638, 208692, 169808,
    169871, 169882, 136662, 36268, 28935, 291550, 142397, 261682, 162014, 67308, 412514, 334192,
    267715, 97013, 30345, 29183, 200610, 125436, 38540, 115177, 72724, 45603, 189937, 153645,
    208978, 110554, 188741, 32379, 187699, 245264, 172630, 177690, 192192, 393518, 102715, 41871,
    41907, 373164, 307515]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [45155, 26686, 34502, 27157, 64044, 10133, 94295, 128533, 160756, 26727, 34591, 103077, 94077,
    107811, 287441, 27442, 79855, 11820, 42626, 27298, 279266, 63616, 268148, 80332, 49109,
    364356, 27694, 10416, 187413, 28533, 125662, 54010, 115663, 104124, 43913, 95225, 43022,
    280459, 117476, 85150, 132579, 187541, 139545, 282603, 104300, 68479, 52879, 104756, 48608,
    36025, 39638, 39418, 221440, 142217, 169882, 136662, 126078, 28935, 185840, 96425, 291550,
    95812, 117501, 177059, 175939, 343438, 136849, 178348, 36757, 334192, 15815, 267715, 117155,
    83908, 30345, 29183, 200610, 115177, 199988, 153645, 127693, 149406, 408499, 148868, 251543,
    141408, 378452, 187699, 161060, 245264, 338536, 21038, 326454, 172630, 37084, 325109, 393518,
    102714, 41871, 286429, 402904, 324478, 392419]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [15, 52535, 66311, 63947, 9952, 52553, 45159, 34372, 157768, 66769, 61560, 42611, 63978, 34481,
    301591, 198420, 311009, 26921, 78902, 293755, 503, 94207, 42512, 27283, 139841, 42838, 39277,
    112101, 68242, 94844, 125517, 34547, 100656, 94050, 34533, 157887, 111555, 49316, 277816,
    148651, 103037, 42854, 79249, 79269, 254647, 114944, 136262, 189440, 39363, 52586, 142108,
    79298, 42701, 293197, 79431, 291495, 66949, 94154, 70188, 168396, 39299, 11910, 39326, 11772,
    189513, 217602, 199652, 150505, 291313, 293964, 188239, 158170, 166233, 80468, 286023, 150538,
    42624, 115836, 103379, 158922, 189478, 79838, 199599, 109450, 80562, 109989, 70637, 270572,
    39040, 104415, 112038, 28471, 160799, 35057, 11991, 42866, 129966, 79794, 127394, 108885,
    95365, 151046, 44097, 150789, 112510, 1365, 95492, 28353, 95624, 40554, 44026, 39525, 1624,
    63278, 163888, 53895, 150720, 80550, 95227, 150852, 140100, 189567, 112377, 43750, 49592,
    163765, 243323, 13476, 189631, 260081, 189635, 189973, 109651, 140592, 71562, 112985, 52929,
    310187, 151307, 158902, 150873, 12267, 312875, 140200, 14711, 104586, 221092, 254882, 61837,
    97360, 35486, 81689, 54763, 30788, 101680, 222708, 188253, 194018, 36165, 112336, 71164,
    128765, 206306, 310209, 46315, 163976, 166024, 45471, 28803, 12825, 113006, 13660, 159011,
    222628, 13815, 284692, 103620, 50035, 159074, 212161, 400372, 247166, 375678, 2229, 71356,
    151209, 400365, 82806, 189612, 266695, 64826, 190329, 266913, 282488, 114961, 71628, 346735,
    49751, 161443, 163106, 14863, 161868, 112442, 101347, 169262, 107215, 199883, 180611, 103663,
    235717, 199259, 164451, 161906, 198536, 4110, 83020, 164499, 117501, 143198, 181351, 110103,
    72289, 101973, 35705, 190341, 290071, 290900, 189768, 17912, 143255, 118008, 73499, 50808,
    171155, 374606, 163578, 164618, 73555, 84739, 98046, 82669, 201729, 41162, 189884, 82703,
    190240, 348542, 113409, 152830, 18077, 188304, 165850, 116211, 193565, 123570, 186355, 168480,
    2702, 169644, 166819, 101786, 82956, 36297, 50522, 164108, 128855, 14126, 281016, 170245,
    171148, 167439, 189759, 165864, 73349, 164540, 124731, 293677, 130753, 167446, 278148, 149181,
    160981, 5373, 243870, 65048, 149215, 84684, 261620, 229086, 198622, 152458, 130804, 389566,
    50937, 105567, 147774, 41065, 185986, 166348, 116998, 125913, 113254, 105594, 105048, 248043,
    132034, 132055, 338258, 151786, 4670, 159410, 255938, 167513, 151817, 229599, 111615, 105100,
    108434, 279928, 109884, 132123, 151935, 190217, 190425, 190432, 212617, 162320, 190453,
    320715, 189920, 31591, 164698, 14617, 190268, 123793, 55345, 325799, 401995, 131239, 288137,
    15946, 290846, 190277, 171082, 102291, 282260, 164736, 147847, 244148, 97109, 322813, 327335,
    98351, 163267, 260099, 85451, 159545, 164421, 338205, 158870, 84195, 179964, 84302, 67622,
    46896, 40807, 177087, 406663, 105416, 116895, 137146, 190069, 84642, 273419, 84716, 109008,
    137274, 190150, 255761, 53107, 190405, 142397, 55135, 73851, 181025, 407824, 85706, 181061,
    209634, 159461, 166382, 268696, 370686, 170086, 375467, 149288, 43273, 152778, 139131, 53179,
    190469, 361426, 190527, 171043, 327314, 227979, 36788, 98259, 190309, 117859, 190528, 205800,
    320722, 341053, 105805, 152944, 4965, 30487, 104733, 249758, 152991, 30529, 235514, 38557,
    223073, 200766, 124561, 97251, 168972, 163957, 190576, 334631, 295118, 113593, 85946, 190633,
    221510, 113614, 111454, 48715, 381667, 290928, 177508, 230111, 262488, 390728, 391191, 392203,
    190736, 198388]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [190806, 113729, 124825, 190870, 405793, 102421, 190896, 375383, 98593, 177560, 190947, 286047,
    237249, 190960, 113817, 56615, 18596, 218701, 18609, 241025, 105865, 244571, 274153, 191068,
    341471, 355464, 258587, 425112, 429740, 240813, 310353, 6074, 182208, 106086, 376188, 270468,
    113960, 221676, 241458, 191084, 247896, 86840, 189379, 235785, 19294, 194530, 274350, 218828,
    188696, 413101, 19339, 191110, 331889, 263005, 256386, 139679, 251267, 191168, 114080, 114096,
    19486, 87075, 32229, 32250, 191290, 344624, 349034, 182534, 295898, 254065, 118626, 295904,
    425703, 332042, 57364, 295961, 330831, 322083, 333901, 87356, 410987, 254084, 344800, 404262,
    202571, 20167, 230711, 191301, 327732, 191312, 133906, 191331, 118827, 210016, 323316, 310833,
    133992, 358140, 87606, 172048, 191475, 172108, 191488, 177904, 191526, 191542, 412744, 102581,
    20686, 162407, 323479, 153726, 162445, 164816, 159665, 87910, 196322, 224535, 312440, 219201,
    228533, 191657, 343297, 153877, 254139, 411371, 98990, 390898, 313570, 153920, 164924, 88152,
    191705, 402080, 349233, 88210, 258738, 114288, 154175, 341777, 389728, 191859, 312484, 183125,
    388503, 191875, 21480, 275274, 159830, 168997, 430718, 172672, 166543, 192038, 192054, 252029,
    172783, 192108, 88851, 179711, 183484, 275364, 51409, 416549, 252162, 386110, 172803, 192151,
    192175, 292232, 356041, 192181, 192192, 390913, 360677, 383933, 58824, 37120, 345302, 413236,
    348030, 192326, 192339, 412558, 166158, 75728, 177718, 179745, 192377, 347154, 59170, 214957,
    89469, 192441, 427477, 183880, 89570, 231838, 173350, 183939, 357044, 192512, 331207, 173447,
    102693, 385732, 360821, 167930, 306914, 285160, 391849, 324269, 192549, 311901, 324318,
    379217, 257357, 406210, 23133, 186981, 120795, 160021, 90390, 385786, 245920, 398354, 347462,
    337938, 382230, 192661, 192687, 356279, 343210, 76775, 420422, 192725, 192745, 155682, 192761,
    192783, 192879, 412254, 372344, 411940, 307211, 373119, 195021, 168095, 433546, 192905,
    184379, 232062, 412619, 155990, 198091, 413319, 192944, 425049, 259605, 114612, 433089,
    410447, 431198, 184454, 203704, 316520, 168137, 174218, 23723, 192997, 184521, 161130, 193020,
    368025, 264711, 328824, 207614, 377752, 165382, 91016]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [69617, 69636, 93975, 34411, 48459, 27031, 285428, 27082, 69676, 44722, 193315, 107007, 42560,
    66917, 27249, 292, 112095, 268013, 293739, 69789, 10286, 104056, 42530, 103107, 282292, 27246,
    128487, 26941, 100728, 42588, 395, 26716, 66346, 42764, 108730, 69942, 45349, 103156, 94325,
    129700, 545, 268039, 10835, 254321, 199582, 115478, 150585, 94399, 369523, 100970, 70123,
    61806, 220135, 125552, 27427, 1746, 312126, 79855, 327125, 269963, 128539, 373547, 12326,
    193874, 115706, 43814, 94856, 70960, 70711, 142182, 94801, 27462, 177929, 267661, 101065,
    1646, 185755, 79812, 114908, 115847, 150434, 196022, 222578, 94076, 28066, 97322, 80522,
    150911, 169591, 95642, 268466, 301778, 107123, 37572, 39208, 12189, 44749, 35246, 125767,
    49634, 28675, 61742, 193459, 70721, 71021, 104620, 79975, 103240, 181241, 70657, 80101,
    115926, 80617, 44069, 115719, 95436, 81017, 112624, 200868, 197553, 81136, 72981, 97306,
    11665, 49620, 198636, 49967, 63211, 147435, 30748, 169808, 81728, 272601, 81808, 115964,
    344034, 197599, 365079, 116330, 2871, 17770, 72970, 196437, 36427, 96890, 113168, 51040,
    112303, 266548, 39658, 150920, 128741, 105317, 170102, 46136, 80918, 272540, 188272, 116069,
    62127, 271537, 392636, 228331, 101699, 247111, 38004, 220473, 96246, 39913, 252769, 250631,
    180490, 151257, 169900, 185820, 81231, 2708, 177952, 84377, 103639, 35540, 71797, 82924,
    112694, 71315, 186686, 116713, 200209, 361556, 343400, 117439, 12451, 322574, 82287, 212177,
    131685, 44716, 170277, 166838, 16551, 104990, 196180, 212522, 72438, 281682, 3114, 3166,
    117702, 113201, 65224, 126250, 312202, 31502, 181491, 170964, 105709, 164313, 211120, 170492,
    164337, 256109, 50282, 304958, 69432, 159554, 112540, 80372, 96138, 112571, 49969, 39858,
    79549, 39885, 37915, 1240, 193516, 189316, 112406, 294157, 266718, 314955, 81092, 71580,
    82005, 97563, 164059, 220164, 68680, 13051, 303137, 178845, 95855, 379762, 163136, 217975,
    73232, 365502, 136793, 222893, 105404, 127446, 180880, 112746, 217869, 16616, 44271, 74462,
    72451, 55828, 102158, 167487, 379428, 137292, 16811, 65482, 72510, 67031, 383534, 180708,
    126267, 15384, 229547, 144066, 400134, 4543, 117834, 137426, 105672, 113365, 85743, 84981,
    167535, 278017, 48312, 167216, 261682, 41179, 195722, 335649, 166388, 65641, 304910, 56052,
    152003, 166415, 309169, 164681, 38450, 261743, 412514, 186598, 341031, 244114, 188380, 181536,
    175831, 175840, 261800, 83925, 132461, 132511, 98280, 304609, 199947, 139151, 85328, 112842,
    109958, 45586, 153565, 84147, 17618, 284921, 147573, 166471, 50415, 153645, 97270, 150138,
    340686, 110390, 197740, 18334, 405480, 132925, 171463, 118277, 422534, 376159, 300804, 171641,
    305274, 145165, 86503, 407039, 413428, 86576, 106068, 429281, 357969, 344528, 344588, 263065,
    110554, 372688, 188725, 235024, 383729, 320880, 373901, 323218, 202632, 316290, 148345,
    118908, 172035, 176224, 182901, 224431, 162474, 87973, 197977, 188799, 176887, 365346, 75194,
    197999, 406481, 176367, 251963, 183407, 183423, 32989, 165091, 183509, 306486, 338781, 412155,
    202941, 256988, 306588, 186813, 275526, 296801, 33245, 249854, 33390, 339061, 59336, 363239,
    314039, 235102, 114467, 168767, 22877, 155379, 155484, 90299, 76501, 76514, 184191, 310001,
    405108, 259481, 413902, 271185, 173957, 174010, 155733, 366231, 198070, 222151, 365020,
    186272, 195050, 99705, 369238, 156143, 203817, 207622, 90953, 403575, 23845]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [43575, 93943, 298909, 78790, 195211, 103092, 52698, 195234, 78940, 106975, 78975, 109191,
    94288, 140013, 34775, 34423, 125191, 101580, 96097, 63589, 107091, 66891, 34959, 79148,
    111299, 100862, 49413, 388263, 79170, 541, 782, 79363, 70042, 35979, 150484, 243163, 79483,
    308881, 52778, 300183, 94631, 150477, 280970, 180406, 101792, 84502, 208120, 150370, 123177,
    35833, 35187, 11122, 293880, 80451, 223141, 196506, 82307, 72331, 278093, 187161, 188512,
    94240, 78835, 42769, 35009, 270039, 1767, 70502, 196125, 189548, 1192, 35274, 46264, 220404,
    81670, 45415, 247857, 13745, 151453, 28895, 211820, 71303, 236539, 13028, 71404, 198589,
    116732, 101964, 84515, 181467, 304590, 85161, 233795, 143607, 294661, 239917, 253565, 113478,
    5100, 74070, 85493, 5121, 322688, 147933, 86062, 378879, 295552, 113919, 57196, 106195,
    323207, 87409, 253112, 88016, 376466, 89018, 360659, 257125, 324212, 121066, 174133, 264801,
    91027]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, 8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [9946]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, 8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [298909, 157747, 111550, 34677, 107023, 94272, 78835, 100681, 199230, 150738, 69922, 124458,
    140013, 101580, 193334, 199375, 35979, 49413, 388263, 48503, 79148, 100858, 39217, 368868,
    198156, 205872, 63077, 150287, 70014, 220320, 34566, 150374, 70868, 151061, 39393, 95531,
    109407, 193648, 107325, 84502, 161258, 208120, 35866, 95111, 95419, 28281, 158152, 39441,
    196431, 11565, 39578, 223141, 261077, 233608, 104910, 166261, 236574, 152250, 187159, 132024,
    63431, 30245, 149327, 150806, 53872, 45382, 68519, 161333, 70620, 111870, 158954, 267688,
    46264, 71216, 2747, 71763, 211820, 222848, 151188, 196540, 292445, 198589, 143803, 15094,
    303250, 97784, 102059, 83440, 335604, 97916, 179514, 152438, 164602, 73669, 15326, 4594,
    220846, 143560, 36678, 83870, 253986, 17452, 171243, 74070, 220865, 218612, 198793, 392961,
    230462, 256351, 20014, 242034, 196874, 234249, 191407, 191622, 331182, 154579, 7887, 360659,
    281744, 416915, 275602, 59005, 275629, 75803, 324212, 215233, 167996, 173649, 194917, 414008,
    314195, 203879, 203911]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, 8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [43575, 93943, 298909, 78790, 195211, 103092, 34677, 52698, 195234, 38926, 106975, 109191,
    94288, 193334, 34423, 101580, 125521, 140013, 34775, 299000, 107091, 66891, 34959, 79148,
    100858, 39217, 368868, 291508, 63589, 782, 35979, 11565, 226491, 150477, 63083, 541, 34566,
    95419, 94631, 180406, 12756, 101792, 84502, 150374, 54062, 123177, 35187, 35866, 293880,
    80451, 280970, 46747, 152250, 72331, 187161, 143560, 149327, 35009, 11122, 53872, 1767,
    196125, 45382, 1192, 271377, 158152, 27959, 180774, 45415, 247857, 196506, 193648, 151290,
    151453, 28895, 71303, 292445, 194084, 262315, 41025, 272939, 181467, 170979, 189375, 85161,
    143607, 294661, 171243, 113478, 5100, 5121, 236061, 378875, 113919, 344402, 391648, 433870,
    141336, 20014, 242034, 51285, 360659, 275602, 186949, 198040, 225235, 173649, 418968, 121066,
    369050]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, 8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [93975, 34411, 63077, 157747, 27031, 112234, 136, 193315, 44722, 78835, 27249, 111550, 66917,
    100681, 107007, 241182, 112095, 124458, 103107, 268013, 45175, 34677, 199375, 69789, 282292,
    293739, 100728, 26941, 94272, 128487, 46040, 107173, 69922, 27246, 94399, 94926, 199230,
    34816, 94325, 161258, 26716, 45355, 254321, 266379, 198458, 388263, 70485, 79171, 79087,
    369523, 49365, 115478, 220135, 150490, 545, 39221, 368868, 222578, 312126, 128539, 208120,
    198438, 150585, 109407, 79148, 220320, 150738, 70517, 115706, 43814, 179066, 210927, 193477,
    94856, 100858, 193503, 39393, 142182, 317543, 70014, 34880, 70711, 193882, 39030, 115847,
    103240, 196022, 150370, 39208, 221976, 114908, 94801, 79463, 28066, 196005, 150711, 97322,
    80522, 128729, 70868, 198156, 193459, 11083, 205872, 185755, 39441, 42764, 70657, 12189,
    11665, 44749, 45382, 68519, 198636, 1746, 95436, 107123, 196431, 11565, 79993, 107325, 115926,
    95338, 70945, 35246, 101065, 151061, 70721, 70620, 158136, 158431, 39858, 28607, 63211,
    158954, 188272, 116069, 198655, 248866, 236728, 197553, 233608, 72800, 81808, 45323, 271506,
    71216, 71679, 103639, 116297, 116330, 200209, 17770, 151176, 198569, 72981, 117439, 12451,
    217975, 152250, 46940, 150806, 80101, 97333, 53872, 112540, 150825, 161333, 95642, 11511,
    49967, 49969, 79549, 39885, 150920, 115719, 71043, 128741, 169244, 158152, 170102, 267688,
    193516, 46264, 80918, 116608, 81663, 103563, 200868, 220473, 50009, 81136, 103430, 115964,
    151257, 81231, 71606, 194042, 71695, 71763, 13881, 186686, 68680, 13051, 166305, 52842,
    104910, 151188, 166261, 236574, 116732, 83005, 82287, 212177, 300103, 327368, 187159, 16551,
    102059, 240581, 83339, 96793, 46459, 83440, 335604, 84668, 3114, 170334, 221213, 152438,
    241351, 193631, 65224, 126250, 132024, 126267, 15384, 312202, 115126, 400134, 31502, 218336,
    63431, 30193, 229750, 288125, 164337, 85108, 131195, 50282, 188380, 181536, 175831, 261800,
    194326, 17660, 74070, 161423, 1512, 112303, 39639, 111870, 1240, 105317, 46136, 169808, 96164,
    193946, 3762, 189316, 2418, 39934, 151397, 96300, 35503, 189286, 330286, 249723, 2747, 211820,
    49770, 71315, 198677, 164059, 72970, 71373, 95855, 292445, 198589, 83067, 73232, 168934,
    194118, 162133, 127446, 117548, 83196, 303250, 151654, 97784, 196188, 196559, 127628, 15204,
    419469, 97916, 3166, 113168, 167487, 82648, 363934, 73669, 117702, 72510, 144035, 180708,
    144066, 3245, 143403, 4543, 137426, 4594, 105672, 142402, 84981, 167535, 346546, 220846,
    48312, 38419, 29070, 261682, 67071, 189899, 193804, 195722, 193814, 167539, 335649, 198164,
    15675, 36678, 56455, 166415, 38450, 261729, 178372, 326689, 83870, 63767, 17353, 405714,
    83925, 253986, 206742, 175989, 132461, 144423, 199947, 139151, 206086, 325309, 109958, 124772,
    273618, 45594, 5010, 181180, 84151, 17618, 284921, 113541, 340807, 220873, 103473, 97270,
    340686, 195458, 194375, 362232, 113622, 284936, 198793, 405480, 118277, 422534, 197802,
    221237, 213040, 198838, 376159, 255018, 196841, 237406, 320264, 409660, 413428, 145232,
    392961, 86576, 247336, 430393, 256351, 221690, 357969, 114079, 230622, 383729, 202435, 373901,
    87507, 202632, 196874, 234249, 191429, 172035, 278277, 367592, 176224, 182901, 191622, 413970,
    253171, 251602, 339733, 365346, 75194, 161090, 293341, 75252, 289041, 197999, 251963, 44448,
    58427, 32989, 165091, 7843, 7887, 202941, 256988, 433209, 119756, 172912, 177145, 312529,
    154689, 231638, 306588, 186813]
private theorem eq28c0 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 4, -3) (1, 0, 1)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [275526, 416915, 231702, 275602, 214794, 33245, 214901, 316781, 75803, 89504, 162637, 324109,
    219397, 406502, 128141, 403451, 215233, 235102, 167996, 168767, 248779, 173649, 184126,
    359836, 325423, 405108, 243274, 413902, 76748, 321028, 412567, 192797, 414008, 356305, 222151,
    199113, 199148, 413618, 369238, 203817, 207622, 321111, 271909, 210412, 203911]
private theorem eq28c450 : m28c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 4, -3) (1, 0,
  1) c28c450 = m28 := by decide +kernel
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 4, -3) (1, 0, 1)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat := [9946]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, 8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [9944]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, 8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [111277, 166782, 157849, 268023, 292, 78952, 199194, 260690, 260727, 104125, 52770, 45768,
    199376, 10302, 211514, 79187, 193445, 104349, 68227, 26809, 150287, 10472, 94972, 220357,
    53412, 157868, 34566, 66347, 69453, 95419, 111534, 127051, 95197, 101076, 300568, 79637,
    205830, 299080, 158281, 95395, 11169, 42969, 284644, 193652, 206360, 29628, 17940, 161471,
    281700, 157948, 163756, 158015, 196118, 158249, 28675, 61742, 104620, 95531, 222177, 180508,
    101699, 36133, 229397, 127517, 169890, 185820, 28840, 209079, 84450, 31196, 256071, 299275,
    50849, 194202, 113201, 55107, 164313, 229775, 218425, 152028, 96998, 17343, 83899, 164406,
    153465, 317819, 363953, 105189, 171111, 149098, 158892, 218631, 213016, 227010, 359933,
    141336, 354753, 133780, 194581, 87544, 194681, 371658, 154009, 231040, 227322, 331182, 289092,
    154579, 89070, 197347, 203244]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, 8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [69636, 268023, 260690, 107023, 52620, 48503, 195210, 193334, 10286, 292, 78952, 10472, 140013,
    94489, 42588, 150287, 53412, 37572, 180206, 100970, 193445, 49462, 66347, 61806, 94793,
    319326, 127051, 69942, 10895, 267661, 97306, 49874, 1646, 150911, 95395, 95419, 79812, 199354,
    150435, 27462, 124530, 181241, 193648, 125767, 61742, 104620, 28281, 112624, 71529, 252769,
    127517, 180490, 12791, 206360, 365079, 177952, 209079, 35540, 178057, 36427, 31196, 44716,
    17940, 179514, 113201, 30245, 34566, 28675, 268466, 95531, 268139, 208776, 180508, 266881,
    130138, 101699, 36133, 185820, 28840, 84377, 82924, 365502, 143803, 96736, 16616, 65482,
    67031, 260289, 164313, 311199, 167216, 164661, 229775, 341031, 249777, 17343, 153465, 171243,
    363953, 218631, 18334, 213016, 392270, 312292, 188725, 359933, 194681, 371658, 224431, 227322,
    331182, 203244, 363325, 309984, 90299, 259481, 59677, 155741, 156143, 160048, 280203, 156192,
    358834]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, 8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33c0 : List Nat :=
  [298909, 93973, 63077, 157747, 34630, 136, 269598, 78835, 157849, 100681, 48503, 52620, 112095,
    241182, 103107, 45175, 34677, 10472, 78952, 292, 239550, 100728, 268023, 53412, 27246, 161309,
    260690, 107173, 150287, 49300, 69922, 34566, 94399, 161258, 66347, 26706, 235666, 79243,
    199230, 327121, 43856, 125630, 193445, 208677, 34816, 266379, 79284, 298974, 39221, 150454,
    150490, 79171, 70221, 545, 100858, 70485, 220135, 140013, 49365, 125137, 368868, 46000,
    284644, 222533, 150585, 94972, 34809, 193503, 198438, 247959, 222578, 319326, 220357, 107903,
    39578, 335511, 10302, 79148, 150374, 150711, 150738, 34960, 221976, 114898, 26809, 107123,
    196431, 11565, 157868, 70014, 150837, 151061, 101076, 79637, 28607, 39441, 43796, 222501,
    96106, 104436, 95197, 128729, 70868, 70517, 49967, 150920, 150806, 53872, 142182, 28675,
    68540, 95399, 193459, 104620, 49969, 79549, 169835, 193648, 71606, 159104, 72981, 158198,
    11665, 161423, 261047, 39393, 112540, 158281, 70721, 158136, 95531, 167022, 63211, 95436,
    158954, 196470, 188272, 127051, 229397, 233608, 71529, 127517, 151397, 250631, 229644, 169890,
    206360, 185820, 29628, 107325, 293601, 166305, 2884, 166261, 164129, 28066, 69453, 53989,
    70945, 45382, 151020, 95419, 70620, 150611, 11083, 128741, 28722, 158152, 36053, 193516,
    180508, 116632, 116069, 236728, 81058, 36133, 193541, 72800, 193667, 50430, 81231, 71679,
    116260, 209079, 166800, 71763, 164024, 384871, 13977, 151136, 13051, 291330, 52842, 151188,
    72970, 359707, 198589, 112476, 82287, 82306, 193703, 152250, 162133, 222893, 83126, 299275,
    170795, 102081, 65073, 46940, 194202, 113201, 132024, 15384, 304507, 115126, 400134, 152531,
    220846, 48312, 193804, 159485, 288125, 164337, 235685, 229775, 30245, 161471, 229805, 30291,
    178202, 164406, 153465, 325309, 17660, 111629, 193829, 74066, 158892, 1504, 150825, 158249,
    161333, 299080, 123227, 95514, 266644, 12036, 111870, 169244, 268139, 193914, 193929, 193946,
    3762, 261060, 189316, 2418, 211626, 130138, 101699, 220473, 45323, 376039, 167275, 330286,
    194042, 222620, 72933, 211820, 13883, 54391, 97563, 29683, 151159, 160901, 127542, 95855,
    292445, 170743, 29912, 194118, 96736, 327368, 14391, 31196, 194131, 15094, 196592, 82567,
    97784, 102059, 72386, 194158, 159263, 196559, 40222, 152377, 96793, 17940, 46459, 127647,
    347844, 97901, 74463, 293266, 111929, 152438, 186421, 40297, 159322, 98012, 337613, 193631,
    363934, 259270, 55107, 117821, 144066, 143403, 197498, 137426, 105672, 45551, 83637, 167535,
    211120, 67071, 152611, 55935, 153334, 309036, 151909, 193814, 167539, 151941, 151964, 194293,
    15675, 50263, 261729, 49023, 4919, 393425, 186599, 218438, 15859, 83870, 63769, 17343, 17353,
    118132, 153482, 253986, 206742, 144423, 199947, 299598, 153520, 16051, 124772, 129516, 363953,
    84147, 299304, 113541, 340807, 223089, 220873, 194367, 166473, 117342, 340686, 194390, 218631,
    181970, 194419, 355440, 337670, 424802, 372610, 407039, 413428, 392961, 424000, 247336,
    258606, 218836, 106148, 177608, 194563, 393836, 251325, 331435, 230622, 235024, 327632,
    141336, 263220, 354753, 194581, 196874, 234249, 274696, 194681, 191471, 311784, 412043, 43384,
    176224, 182901, 87892, 191622, 161071, 372786, 318151, 214295, 231111, 106277, 255190, 331182,
    289092, 235578, 58427, 327993, 336237, 154579, 154627, 169023, 7887, 323903, 281734, 154689,
    231625, 389512, 203038, 224962, 275602, 214794, 186949, 203244, 364759, 214901, 167914,
    316781, 413540, 357640, 194879, 89838, 352971]
private theorem eq33c0 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 4, -3) (1, 0, 1)
  c33c0 = m33c0 := by decide +kernel
private noncomputable def c33c450 : List Nat :=
  [167955, 363308, 167996, 248779, 326128, 363325, 59496, 128318, 405108, 360874, 243274, 8692,
    165296, 357060, 412567, 194934, 155741, 194972, 307182, 174035, 293377, 361021, 195078,
    195088, 367252, 358798, 197147, 156143, 195129, 160052, 195142, 156179, 156192, 257536,
    203879]
private theorem eq33c450 : m33c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 4, -3) (1, 0,
  1) c33c450 = m33 := by decide +kernel
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 4, -3) (1, 0, 1)
  (c33c0 ++ c33c450) = m33 := (fastChain eq33c0 eq33c450)
private noncomputable def c34 : List Nat :=
  [104, 34411, 69636, 69617, 44722, 111550, 27031, 293739, 66917, 107023, 193334, 26941, 199375,
    268013, 46040, 69789, 100970, 254321, 248856, 94856, 279287, 109407, 42588, 128487, 79463,
    39208, 12189, 1646, 112029, 27462, 124458, 42764, 260727, 180206, 169464, 381636, 35866,
    28281, 317543, 115706, 196022, 312126, 116330, 17770, 12451, 193315, 94272, 267661, 44749,
    35246, 70711, 12326, 193874, 95642, 205872, 70312, 200868, 12758, 115964, 151257, 71315,
    186686, 151176, 126250, 126267, 63431, 181536, 94325, 70657, 196005, 101065, 198156, 150911,
    112303, 198636, 1746, 185755, 1241, 105317, 46264, 81136, 195660, 71695, 84377, 49770, 200209,
    236574, 73232, 143803, 300103, 127446, 44716, 196180, 240581, 74438, 97916, 3114, 73669,
    65482, 72510, 67031, 3245, 4543, 4594, 31502, 84981, 164313, 195722, 335649, 137495, 36678,
    151990, 249777, 261800, 171243, 109958, 284921, 196681, 18334, 405480, 383102, 344412, 357969,
    20014, 133780, 202435, 373901, 191407, 87644, 227322, 289041, 197999, 165091, 179718, 119756,
    187446, 416915, 33245, 162637, 309984, 90299, 259481, 23364, 210412]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [111277, 157733, 166782, 34411, 27031, 53404, 111550, 199376, 284605, 26941, 37797, 27601,
    279287, 112029, 268013, 79187, 104125, 45768, 46040, 169464, 39208, 115847, 150474, 260727,
    35095, 196022, 13614, 321406, 94272, 64684, 70711, 300568, 68519, 95642, 205830, 205872,
    317543, 70312, 46264, 103563, 200868, 103430, 218220, 84981, 153424, 175975, 226966, 193315,
    45285, 97333, 28342, 196118, 198156, 193882, 198636, 150661, 196156, 80976, 116608, 125807,
    71695, 151452, 168934, 116495, 44270, 116953, 241351, 117698, 3245, 63431, 164313, 218425,
    152028, 4896, 131195, 117121, 96998, 261800, 228296, 212681, 281700, 117881, 206809, 181180,
    284921, 149098, 97270, 313176, 218600, 181864, 409660, 383102, 209861, 234096, 359933, 373901,
    371658, 154009, 231040, 227322, 7262, 197999, 89070, 231638, 416915, 219290, 154857, 33245,
    162637, 324109]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [111277, 32, 26649, 157733, 78968, 111550, 69331, 38821, 193334, 375988, 10380, 100970, 176819,
    27601, 109277, 157948, 46040, 42588, 79187, 45768, 169464, 195226, 112029, 150474, 260727,
    69359, 34844, 284605, 94272, 11125, 28216, 35095, 11115, 52643, 103563, 12758, 13614, 125807,
    236111, 321406, 167230, 167251, 139298, 49877, 35958, 198156, 193874, 35436, 11326, 150661,
    46264, 331687, 242008, 161840, 49729, 151452, 30873, 13898, 168934, 240581, 44270, 40977,
    3245, 56425, 152028, 313176, 218600, 181864, 404148, 344412, 182260, 408754, 247408, 57918,
    154009, 214441, 197999, 21760, 179718, 214874]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [114810, 26649, 157733, 34411, 69636, 69617, 193334, 78968, 69331, 199376, 10058, 10380, 38821,
    94272, 375988, 284605, 160764, 100970, 199704, 42588, 260727, 27601, 109277, 64614, 35095,
    94325, 195226, 104299, 1646, 71021, 150474, 243501, 180206, 169464, 12189, 27462, 321406,
    293511, 167230, 69359, 381636, 267661, 11125, 35246, 101065, 95642, 63320, 52643, 200868,
    12758, 242008, 195660, 125807, 30873, 218220, 82258, 51040, 167251, 175975, 226966, 139298,
    70657, 49877, 12326, 39621, 271377, 49657, 1241, 11326, 150661, 30764, 111902, 101166, 151452,
    54354, 200209, 143803, 44716, 14429, 164265, 67031, 46220, 147493, 4594, 167174, 84910,
    164313, 346546, 206034, 195722, 56425, 151990, 15780, 153424, 171243, 226705, 113474, 36907,
    262521, 383102, 344412, 65934, 20014, 247408, 87644, 153696, 214219, 355024, 214441, 429359,
    413918, 179718, 338858, 154771, 219290, 119941, 195765, 375892, 328471, 23364, 219457, 155760,
    155916, 369041, 370151, 90830, 398121]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [298909, 69617, 69636, 93973, 104, 34411, 63077, 69331, 107023, 269598, 69676, 193334, 42560,
    66917, 52620, 112095, 292, 34677, 78952, 104056, 27246, 26941, 128487, 48503, 53412, 104090,
    49300, 299000, 140013, 26706, 160764, 545, 199230, 42764, 103156, 43856, 100970, 375988,
    248856, 10835, 39217, 150585, 180206, 104348, 100858, 368868, 42588, 373547, 94856, 150374,
    222533, 27462, 158053, 269963, 34566, 70014, 68540, 114908, 361403, 312126, 39578, 150837,
    101065, 39393, 1646, 71021, 196431, 11565, 381636, 70657, 70868, 291508, 150911, 79975,
    185755, 39441, 43804, 12189, 28066, 35246, 151061, 95531, 36045, 79549, 28281, 267661, 35866,
    53872, 12326, 44069, 95642, 150920, 266481, 348782, 181241, 12758, 196506, 193648, 17770,
    80089, 11665, 80617, 270039, 1512, 28675, 45382, 268466, 150611, 49967, 271377, 200868,
    193541, 344034, 195660, 185820, 128775, 35514, 46341, 13866, 166305, 200209, 72970, 151219,
    196437, 152250, 196005, 95111, 70945, 150880, 112571, 1192, 95419, 104620, 266644, 147435,
    158152, 1240, 170102, 169808, 196470, 46782, 151418, 365079, 151290, 84377, 82924, 186686,
    164059, 52842, 361556, 343400, 303167, 123705, 143803, 72311, 44716, 195323, 72386, 40222,
    152377, 179514, 3166, 67031, 113201, 126250, 84910, 151829, 15580, 170979, 164313, 189375,
    51040, 137495, 152003, 256109, 15713, 309169, 177424, 30291, 153465, 149327, 153561, 17660,
    354970, 166473, 310312, 12036, 268139, 299334, 220473, 71580, 180365, 28895, 101769, 112694,
    13051, 115009, 71373, 178845, 112358, 292445, 28964, 170742, 193703, 411230, 96736, 15094,
    83105, 112746, 82567, 131800, 194150, 196559, 46459, 16678, 347844, 194176, 72438, 3114,
    293266, 164602, 40934, 4292, 167483, 259270, 65482, 164265, 41025, 36495, 140445, 180708,
    30080, 181475, 31465, 45551, 167535, 48312, 195722, 335649, 164337, 30245, 143560, 51087,
    151990, 261729, 15859, 249777, 181550, 144319, 102256, 200610, 171243, 139151, 294690, 113474,
    322658, 45594, 131360, 111629, 113543, 223089, 364117, 220865, 158892, 112879, 340686, 196681,
    400399, 218612, 198793, 36907, 123939, 18362, 268755, 181980, 292824, 413755, 144780, 407039,
    383102, 392961, 344412, 230462, 429281, 19174, 63843, 145547, 357969, 344528, 110554, 65934,
    235024, 383743, 141336, 389410, 20014, 369788, 87532, 196874, 148852, 191407, 311784, 98890,
    412043, 153696, 43384, 353997, 182901, 162474, 355024, 318151, 154020, 166502, 231111, 224794,
    331182, 406481, 235578, 235589, 154579, 179718, 258865, 88920, 7887, 256988, 360659, 119752,
    166607, 365140, 275602, 59005, 186949, 126742, 188866, 75803, 192387, 197018, 162637, 51557,
    59294, 225149, 110906, 188178, 306887, 314039, 197098, 198040, 22798, 173649, 90299, 184191,
    8692, 340724, 259481, 155585, 173957, 174010, 155741, 23543, 203570, 361021, 156143, 9432,
    207687, 349656]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [78790, 43575, 48459, 103094, 27031, 195234, 42530, 293739, 27204, 103107, 109191, 285428,
    106975, 94399, 193313, 150287, 38926, 100728, 161258, 66346, 69789, 525, 125521, 268013,
    46035, 94325, 69942, 66891, 287325, 226491, 63589, 45349, 34959, 27427, 10730, 44749, 151020,
    541, 254321, 10678, 66391, 150477, 180265, 282292, 107091, 37572, 782, 125552, 1746, 27959,
    103240, 115706, 43814, 180406, 107007, 369523, 39208, 70123, 123177, 97306, 1767, 196125,
    125767, 169593, 293880, 39658, 150661, 105317, 30748, 261077, 81017, 81092, 180490, 81231,
    35540, 71315, 12451, 131685, 180880, 217869, 14556, 50282, 109958, 97322, 70960, 112540,
    142182, 49634, 112303, 193459, 198636, 266548, 49969, 115719, 128741, 322472, 272540, 189316,
    180774, 206276, 136641, 252769, 151257, 169900, 71303, 97563, 116713, 95855, 222893, 105404,
    170277, 279639, 74462, 166300, 272939, 84981, 177947, 278017, 167216, 211120, 195702, 261682,
    105754, 166415, 186598, 261800, 166436, 304609, 112842, 69432, 84147, 17618, 284921, 5100,
    159554, 153043, 5121, 74240, 97270, 145165, 391648, 188725, 207071, 191622, 188799, 75054,
    249854, 311844, 339054, 59336, 59496, 405108, 9156, 260409]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [48459, 157747, 27031, 44722, 100681, 27249, 103107, 199375, 124458, 78835, 293739, 239550,
    94399, 193315, 241182, 94272, 150287, 100728, 79243, 161258, 45175, 69922, 45349, 10472, 1746,
    284644, 220135, 268013, 282292, 79284, 254321, 125137, 319326, 69789, 79171, 369523, 221976,
    94325, 37572, 44749, 79993, 43814, 222578, 107325, 10302, 79148, 39208, 150806, 115926, 70711,
    70721, 115706, 261077, 115964, 29628, 104910, 151176, 72981, 107007, 69942, 97306, 80101,
    142182, 193874, 151020, 95395, 70620, 28607, 158954, 205633, 105317, 81017, 112624, 233608,
    71529, 252769, 151397, 206360, 197599, 81231, 71315, 12451, 217869, 144035, 197498, 31502,
    63431, 50282, 109958, 74066, 150711, 161423, 97322, 112540, 68519, 112303, 193459, 198636,
    111870, 115719, 128741, 28722, 193946, 189316, 188272, 116069, 36133, 54391, 97563, 198677,
    116713, 166261, 95855, 198589, 322574, 82287, 222893, 127446, 196180, 83440, 74463, 152438,
    363934, 72510, 15384, 144066, 143403, 312202, 4543, 84981, 278017, 220846, 167216, 211120,
    137464, 288125, 393425, 186599, 341031, 83870, 261800, 253986, 31820, 363953, 84151, 17618,
    284921, 159554, 74240, 405480, 145165, 413428, 416777, 188725, 334491, 327632, 234249, 191622,
    166116, 197999, 183407, 21878, 202941, 275629, 33245, 159941, 357640, 219399, 406502, 235102,
    167996, 248779, 76518, 405108, 174035, 369238, 203817, 160052, 210412, 203879]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [157733, 26649, 157747, 93930, 26755, 38821, 103107, 94161, 107173, 27200, 239550, 150273,
    66347, 100730, 161309, 161258, 45175, 10380, 10472, 298974, 104299, 39621, 150454, 220135,
    243501, 285642, 195226, 125137, 128729, 150490, 94325, 10300, 79284, 287325, 151020, 284644,
    222578, 27601, 34809, 35095, 101076, 161333, 28607, 272237, 169464, 49571, 38988, 44786,
    52643, 222501, 321406, 107325, 112476, 79148, 69359, 150711, 161423, 150806, 261047, 95399,
    70721, 167022, 111870, 101270, 36133, 81231, 151452, 30873, 72981, 180880, 83349, 194202,
    206034, 186599, 175975, 164406, 109277, 112536, 49635, 79637, 193459, 123227, 128741, 28722,
    158954, 150661, 322472, 193946, 29437, 142902, 180565, 136641, 169890, 72933, 293601, 13910,
    97563, 166261, 95855, 82287, 46441, 83126, 170795, 153231, 83440, 74463, 152438, 186421,
    165998, 337613, 15384, 143403, 197498, 220846, 167230, 211120, 393425, 56081, 218438, 83870,
    206742, 226705, 325309, 31820, 5100, 340078, 153043, 153068, 320232, 372610, 413428, 194563,
    393836, 327632, 32346, 234249, 247408, 274696, 391471, 166116, 165065, 289092, 21878, 323903,
    275629, 429594, 159941, 357640, 215219, 248779, 240082, 59496, 99551, 405108, 342122, 173894,
    23364, 155760, 174035, 155916, 160052, 156179, 156192, 203879]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [111277, 78792, 26649, 43573, 157747, 48459, 26686, 78823, 93930, 199399, 94161, 43609, 10380,
    125521, 243501, 150454, 45349, 150273, 27204, 243529, 10300, 79284, 287325, 27426, 151020,
    63589, 272237, 1300, 1767, 107325, 107007, 94076, 35095, 44786, 105317, 13776, 537, 69942,
    11144, 196125, 112303, 38988, 43814, 150661, 81017, 36133, 151452, 30873, 180880, 206034,
    186599, 47119, 153644, 46035, 29262, 161423, 150806, 70960, 193459, 111870, 115719, 158954,
    115706, 52643, 35462, 322472, 239607, 96210, 101270, 300304, 136641, 169900, 46441, 170277,
    83349, 44271, 167216, 105754, 56081, 218438, 171088, 125436, 17618, 5100, 159554, 153043,
    5121, 153068, 43335, 320232, 372610, 295887, 393836, 188725, 408528, 32346, 323218, 234249,
    165065, 183407, 21878, 323903, 346391, 210210, 429594]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [111277, 298909, 52535, 53385, 100613, 9952, 26649, 34411, 48459, 157768, 66769, 26686, 43609,
    63982, 69331, 34485, 26755, 292, 193334, 38821, 112095, 26956, 34704, 48503, 27133, 52620,
    260690, 94161, 94060, 27283, 10380, 45790, 139298, 34547, 150273, 10300, 26809, 243501,
    140013, 34566, 53412, 42588, 109277, 45756, 27426, 376001, 34844, 45828, 150325, 52634, 34731,
    330952, 53622, 300226, 157873, 150374, 150364, 375988, 125137, 381636, 150425, 39363, 199230,
    100970, 27701, 247731, 42846, 79284, 335489, 45881, 284644, 52643, 43804, 252754, 150435,
    150454, 53674, 150585, 37719, 270572, 114908, 39441, 104504, 52716, 11326, 150661, 112038,
    80219, 36045, 150837, 35095, 299080, 150611, 208818, 95531, 49963, 44786, 44097, 271377,
    54044, 95419, 79549, 150918, 368558, 49877, 1365, 111870, 150720, 150789, 150709, 150806,
    290987, 150825, 49616, 49635, 28675, 45382, 95399, 28403, 39145, 69449, 1411, 150873, 109997,
    151020, 95514, 39621, 151046, 11125, 45234, 95227, 39393, 80372, 158152, 151061, 150911,
    12036, 101646, 112536, 95365, 130355, 54190, 271537, 12758, 151088, 321406, 150854, 36053,
    218180, 200014, 180526, 112912, 211626, 272560, 14759, 151418, 200978, 185820, 300578, 36252,
    193695, 151452, 29628, 104680, 2747, 30873, 13881, 12490, 272866, 255314, 14262, 55698, 54590,
    151580, 14287, 280372, 54593, 52765, 261047, 63278, 268139, 221440, 188264, 200808, 104586,
    123547, 177386, 208995, 248870, 36133, 259741, 82850, 151397, 169890, 290126, 82883, 55612,
    123330, 152159, 46375, 13166, 142272, 50157, 350462, 31033, 130523, 209600, 151376, 105368,
    17846, 282526, 151632, 83105, 83134, 29966, 151654, 73349, 95995, 351102, 151990, 152003,
    15713, 49023, 30291, 161032, 30495, 103851, 346798, 364117, 220873, 62036, 153068, 153574,
    16321, 30656, 153619, 217927, 130107, 127051, 151232, 180813, 81838, 151430, 35514, 44128,
    151087, 13866, 13228, 72021, 163169, 49785, 371277, 140271, 181336, 152250, 218253, 368845,
    96736, 153151, 117588, 270024, 29996, 15276, 255761, 53107, 74530, 4372, 62319, 46478, 281003,
    147789, 151829, 171187, 151843, 151866, 167230, 206034, 3345, 179556, 220426, 190429, 132189,
    179583, 151941, 151964, 152745, 152784, 115164, 152828, 206731, 56081, 186599, 153424, 175975,
    153465, 181592, 230018, 16039, 17537, 273618, 325822, 62518, 51201, 117914, 74565, 170602,
    153029, 5628, 337383, 31978, 326498, 152122, 153644, 310312, 170609, 209553, 108972, 152227,
    46441, 46896, 14391, 140692, 143223, 105418, 14429, 293677, 233759, 102081, 236653, 48549,
    152377, 56305, 153231, 180967, 46459, 16678, 48628, 348519, 15188, 354427, 65073, 137233,
    347844, 194176, 169265, 56366, 17956, 112805, 109008, 165998, 152462, 116946, 73555, 152485,
    167483, 152505, 36495, 113201, 36536, 67218, 140445, 151715, 151744, 151772, 41080, 132034,
    151786, 14526, 152556, 151884, 267122, 113403, 212617, 50230, 190240, 137495, 153363, 83778,
    46596, 218438, 83870, 401995, 63769, 31695, 178202, 17329, 361426, 290846, 153482, 166436,
    30359, 17452, 177486, 16022, 226705, 322658, 117250, 327335, 340078, 16246, 153011, 16351,
    152077, 74236, 398610, 43353, 113614, 273815, 181887, 316743, 301647, 36907, 404059, 300780,
    181980, 18502, 320232, 393694, 368610, 255043, 249017, 6025, 251117, 133343, 335875, 407039,
    344412, 113950, 408730, 429281, 413069, 6119, 310627, 352319, 254722, 221676, 262855, 244764,
    244795, 404188, 311473, 222446, 197884, 408754, 251249, 139679, 114080, 19486, 211228, 419923]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [425281, 171878, 393836, 274535, 400324, 223872, 295927, 427777, 141336, 399718, 426419, 145999,
    355683, 87356, 410987, 209956, 87380, 20076, 32346, 344800, 221717, 146107, 141384, 432251,
    111467, 247408, 220614, 102511, 230819, 148852, 379068, 194706, 32539, 177904, 6885, 395885,
    397929, 153651, 412043, 153692, 153696, 198265, 20670, 43384, 153712, 362803, 153759, 153770,
    296237, 172253, 153822, 224445, 162472, 331499, 389255, 269135, 263656, 74929, 341652, 374814,
    153877, 153903, 318151, 75055, 153904, 309780, 57918, 153941, 172345, 153961, 153994, 154009,
    154053, 88152, 154074, 224679, 154086, 88210, 258738, 154176, 401247, 289009, 309817, 422892,
    154421, 275274, 21519, 418183, 154476, 154483, 21573, 214512, 172767, 154538, 154553, 367099,
    154569, 289127, 21878, 154579, 154598, 154614, 258865, 154646, 51444, 366023, 338812, 7883,
    356041, 154667, 323903, 346456, 406737, 187446, 154703, 58807, 154771, 214729, 106371, 154810,
    328216, 398961, 154857, 154888, 388567, 126742, 120007, 154917, 409033, 154934, 154954, 51497,
    154985, 195751, 7961, 155033, 89472, 155050, 313934, 89570, 8286, 186514, 225698, 146290,
    249291, 156688, 45066, 156757, 43481, 91901, 156796, 91924, 91939, 121933, 156803, 302241,
    185157, 156844, 303519, 156863, 421361, 121970, 92103, 342660, 141499, 92171, 235932, 157003,
    52150, 373730, 52179, 157029, 160372, 232916, 259026, 360161, 25541, 157081, 413388, 60983,
    25583, 360190, 135147, 78482, 207870, 395496, 157114, 61031, 232988, 424637, 169128, 157136,
    265736, 413650, 146782, 157238, 25783, 157263, 430855, 334173, 373346, 106861, 157338, 157369,
    175326, 135464, 366947, 146856, 157402, 25928, 157434, 363731, 298756, 412708, 53357, 357704,
    142691, 157504, 37472, 157532, 138690, 157557, 433115, 399604, 93852, 157584, 396374, 413870,
    157638, 205373, 157651, 334327, 157715]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [93973, 93930, 45155, 52553, 69617, 63083, 104, 69698, 161792, 61560, 66917, 104056, 100730,
    293755, 199399, 69919, 147106, 27200, 27184, 160764, 111555, 70014, 545, 34677, 272237, 43718,
    34533, 52586, 49365, 94154, 157919, 109319, 148651, 142108, 39097, 272301, 28047, 27462,
    317093, 403, 287325, 369107, 107262, 205628, 299000, 45349, 79496, 286173, 11197, 27569,
    94207, 112101, 293964, 104159, 42812, 79083, 27616, 160735, 293851, 28066, 35866, 112502,
    1300, 44069, 351556, 46035, 44026, 49571, 70868, 1646, 112303, 71021, 39884, 28471, 80632,
    163888, 115836, 163765, 28722, 42736, 36165, 28803, 13776, 70657, 80089, 11144, 70945, 291508,
    68540, 158136, 104620, 49592, 170102, 13422, 269940, 64826, 220473, 300304, 46782, 195660,
    159000, 13660, 151307, 161868, 163411, 261117, 312909, 130530, 162367, 63502, 267661, 160799,
    45285, 270039, 101065, 38988, 40554, 158954, 46143, 140200, 189612, 80937, 169808, 13476,
    140600, 12415, 111368, 310209, 45471, 112989, 186904, 107325, 43046, 177032, 39601, 167351,
    158660, 338007, 160950, 152213, 35689, 40805, 143803, 165864, 83209, 82567, 170312, 164313,
    28639, 131092, 159493, 370686, 164399, 181552, 164736, 205800, 84052, 4952, 124772, 41282,
    63672, 164421, 5100, 181209, 153043, 163957, 29262, 158902, 169849, 12747, 52929, 180365,
    112661, 163930, 169944, 82460, 160939, 161557, 110103, 36463, 302352, 389399, 278142, 164540,
    15136, 83283, 278148, 83349, 16712, 179514, 293266, 181417, 105523, 164265, 41039, 67031,
    15327, 66829, 125913, 126250, 30080, 142397, 301943, 84884, 139517, 4670, 31465, 73874, 15580,
    201729, 189375, 51040, 161994, 109884, 132121, 261707, 309036, 17179, 137485, 164341, 56016,
    30245, 149288, 131175, 51087, 31591, 164698, 4915, 164374, 299980, 105151, 362009, 181550,
    144319, 288137, 171080, 190528, 147847, 171243, 136883, 113474, 111629, 113543, 72737, 124561,
    196681, 212848, 18362, 198388, 341444, 63820, 274202, 372610, 392961, 115215, 413054, 182248,
    86690, 6153, 348896, 182287, 218889, 251267, 344528, 292652, 235024, 383743, 106222, 202326,
    20014, 224126, 228468, 391471, 87644, 20608, 351761, 162403, 162445, 182901, 164816, 214219,
    159657, 292983, 355844, 164837, 224535, 179648, 159721, 164848, 390898, 388490, 231111,
    166116, 165065, 179718, 7913, 404408, 207448, 413216, 203162, 58985, 275629, 290520, 165226,
    186165, 159941, 51557, 197044, 91881, 276922, 160204, 375204, 216922, 175258, 169350, 165696,
    406382, 160473, 433457, 165749, 93069, 165802, 157452, 217304, 61396, 221943, 61447, 165811,
    372427, 372409, 235986, 147080, 314882, 410791, 281389]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [15, 69636, 43573, 78823, 78792, 94316, 42611, 10313, 198420, 128487, 94844, 43631, 293645,
    125517, 39040, 150685, 66382, 277816, 195226, 302146, 169557, 114944, 44085, 70637, 243529,
    291313, 27246, 10405, 68242, 49356, 1767, 112571, 181241, 353, 180206, 291495, 158040, 136411,
    78968, 373547, 35057, 196125, 39658, 39859, 35462, 3835, 50026, 84377, 159074, 2039, 320715,
    325799, 97109, 189567, 147147, 43814, 272053, 14711, 220404, 109651, 96210, 170693, 200868,
    81087, 165850, 73303, 72289, 101973, 180880, 290071, 17912, 16566, 131800, 160981, 166300,
    50937, 65201, 338258, 309169, 244114, 176972, 171088, 125436, 97174, 179964, 5121, 244401,
    32056, 182208, 106084, 369661, 6222, 296004, 313496, 234260, 320898, 254139, 355024, 313814,
    58908, 413236, 429594, 166620]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [15, 34378, 157733, 157747, 112234, 284605, 157849, 66347, 301591, 198420, 27014, 100656, 94844,
    79431, 112219, 45175, 39040, 139070, 125517, 103115, 285642, 34809, 10405, 27601, 195226,
    161409, 291313, 27246, 128487, 68242, 314913, 168396, 291495, 78968, 169464, 42854, 176819,
    373547, 11665, 167022, 79794, 222253, 45455, 161309, 180206, 101076, 198151, 161333, 28607,
    322462, 193946, 200868, 13815, 167251, 97109, 69359, 35057, 53989, 95197, 128729, 95642,
    158263, 11261, 127394, 189567, 199599, 147147, 14711, 109651, 29437, 143038, 165850, 46341,
    166800, 159074, 50465, 101973, 190341, 97784, 340927, 279346, 40222, 160981, 65435, 163578,
    389566, 229505, 288209, 167535, 190453, 17233, 393425, 325799, 164406, 327314, 223089, 244401,
    327411, 32056, 86137, 240813, 413428, 182208, 295961, 125371, 404262, 230711, 274696, 245125,
    318109, 426635, 254139, 355024, 159830, 192024, 313814, 365140, 275602]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [32, 157733, 157747, 34378, 34502, 9993, 38756, 27036, 157849, 284605, 139070, 94844, 43631,
    10254, 128567, 199447, 78968, 198420, 27014, 10405, 68242, 44085, 301591, 109234, 198151, 861,
    79431, 285642, 27601, 10542, 27246, 161309, 157868, 34809, 150351, 161409, 158431, 199599,
    70415, 52915, 169464, 176819, 12170, 1801, 39859, 43814, 279346, 66930, 35057, 53989, 101076,
    196125, 158263, 11261, 28560, 322462, 299953, 103332, 143016, 165850, 209486, 304082, 292520,
    97784, 179964, 314913, 142724, 28053, 12205, 115777, 35207, 95197, 136411, 193459, 160811,
    63320, 28607, 189567, 28438, 302146, 282375, 220404, 170693, 201593, 159074, 50465, 158603,
    128868, 158613, 12573, 272097, 315601, 71475, 101973, 190341, 124706, 16566, 170789, 159263,
    35727, 160981, 159322, 15397, 167513, 35743, 196237, 218396, 3445, 144210, 17233, 261729,
    393425, 55292, 3567, 85399, 149098, 261490, 166074, 244401, 327411, 413428, 313496, 274696,
    254139, 159830, 231430, 192024, 7801, 58655, 160188, 297933, 107751, 351738, 391149, 350849]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [15, 32, 34378, 34502, 78823, 27036, 94316, 284605, 79041, 37544, 78779, 42611, 27014, 301591,
    43631, 861, 243579, 169557, 139070, 10405, 34809, 302146, 268148, 291313, 128567, 180202,
    44085, 198151, 78968, 353, 158263, 39859, 43814, 35462, 45455, 71271, 209486, 50465, 284882,
    320715, 176819, 95197, 158040, 35219, 136411, 196125, 79637, 198631, 53895, 158431, 28438,
    322462, 282375, 260168, 220404, 180406, 143016, 169882, 13594, 71601, 29945, 170277, 365446,
    189802, 176127, 55045, 196237, 55292, 3567, 123443, 85399, 162379, 101512, 327411, 230113,
    32056, 106103, 331886, 313496, 102512, 234260, 166084, 411357, 426635, 58092, 58655, 202923]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 157747, 157733, 9993, 45159, 38756, 63077, 69698, 199430, 27246, 100730, 10254, 136,
    100681, 78968, 157795, 157849, 104076, 301591, 42624, 68242, 284605, 34677, 147106, 94844,
    27014, 139070, 45175, 160764, 34529, 268023, 161309, 545, 198420, 503, 66930, 157868, 70014,
    217511, 176819, 49365, 94382, 27601, 211448, 161269, 235666, 79431, 157919, 10542, 142724,
    109319, 11565, 150351, 109234, 258388, 169464, 150474, 94207, 34809, 158926, 199599, 199601,
    107903, 205628, 195226, 1241, 211532, 11631, 299953, 160735, 314913, 161409, 28523, 101076,
    68540, 11261, 63320, 103379, 1801, 167022, 64947, 158954, 322462, 104415, 42812, 69359, 27616,
    28053, 44026, 35057, 68376, 70945, 70868, 150777, 163765, 28722, 27569, 140200, 180508,
    272551, 266913, 158476, 14820, 31044, 12573, 130530, 357156, 167577, 152991, 31884, 28471,
    1176, 53989, 11991, 70804, 193459, 115836, 28607, 49592, 189612, 80937, 193929, 220473, 36165,
    165850, 125720, 166987, 161840, 12810, 12825, 159002, 71606, 193565, 159055, 161868, 167119,
    160950, 304082, 229898, 190352, 97784, 170795, 340927, 143268, 279346, 46220, 105048, 161001,
    152674, 273214, 167539, 56425, 167251, 363953, 63479, 194309, 144505, 126386, 164421, 158892,
    28066, 35207, 95197, 28342, 128729, 161333, 158136, 53895, 63211, 49657, 13422, 46264, 30764,
    101248, 221092, 193946, 80976, 3762, 136952, 64826, 169835, 242008, 127517, 310209, 46315,
    49729, 163976, 52929, 167275, 125807, 159074, 43046, 50465, 151472, 82359, 128868, 158613,
    149153, 261117, 272097, 167365, 161557, 50621, 167404, 158716, 73172, 162095, 16486, 254950,
    137085, 40807, 101973, 190341, 50672, 116895, 278142, 190084, 339671, 83243, 17914, 15136,
    159263, 35727, 160981, 316164, 143329, 149215, 50849, 152438, 16737, 159289, 16771, 159322,
    161570, 29029, 230041, 125913, 15384, 117821, 200451, 197498, 84884, 280488, 4670, 167513,
    35743, 209634, 73874, 166382, 167535, 201729, 28639, 51054, 218396, 3445, 30245, 143560,
    190453, 159511, 149288, 31591, 17233, 50263, 261729, 14617, 393425, 261774, 17566, 322845,
    74021, 17660, 63498, 270838, 72737, 166473, 165900, 166074, 68820, 340686, 244401, 313176,
    262521, 300787, 198388, 320483, 425422, 372610, 413428, 392961, 426778, 182287, 218836,
    106148, 202051, 126578, 6697, 283187, 234249, 274696, 20608, 36986, 361673, 302373, 214217,
    164837, 224535, 179648, 219201, 288917, 6924, 214295, 393065, 374861, 172374, 231016, 164924,
    427112, 214441, 167830, 159830, 231430, 192024, 429355, 32947, 382044, 360646, 159891, 165226,
    89334, 214874, 214901, 179745, 33296, 8042, 395394, 160170, 279989, 297933, 241978, 165628,
    389373, 188081, 107751, 25795, 401838, 401846, 319104, 165802, 391149, 161215, 233407, 161788,
    399590, 386695, 147080]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [93973, 52553, 34372, 93930, 69617, 311009, 293755, 66917, 94972, 100656, 39097, 39040, 161258,
    112101, 168396, 39429, 272237, 111555, 291495, 208677, 11665, 70721, 222253, 42854, 101065,
    39884, 293851, 28047, 1300, 1646, 163888, 79794, 42736, 29912, 290071, 45285, 158263, 70620,
    40554, 127394, 128741, 14711, 169808, 13476, 158603, 82460, 302352, 290900, 164540, 40222,
    16712, 163578, 40977, 98046, 389566, 142397, 164313, 260311, 370686, 15780, 113543, 159561,
    5130, 168972, 182208, 213605, 87644, 432236, 179718, 51557, 160243, 403151, 246839, 169350,
    160473, 93049, 404769, 128432]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [52553, 93930, 78804, 311009, 293755, 94972, 157948, 100656, 111550, 68227, 109483, 291495,
    10651, 210777, 168396, 291313, 298925, 45768, 161258, 112101, 111555, 42854, 11665, 70721,
    222253, 70392, 94399, 79249, 80562, 163888, 54018, 79794, 188167, 54982, 163756, 79187, 35958,
    158041, 293032, 49969, 150538, 54763, 13799, 206587, 29912, 198378, 370686, 236925, 218425,
    74066, 260727, 158381, 45285, 1306, 96116, 158263, 70620, 158431, 127394, 128741, 95436,
    14711, 13476, 81663, 209455, 233608, 13614, 166024, 81231, 49751, 158603, 151525, 169954,
    72191, 290900, 45328, 163578, 40977, 142397, 15453, 196208, 193804, 152028, 15780, 163267,
    235514, 159561, 159594, 117342, 168972, 237037, 230111, 310353, 249044, 191120, 355863,
    409554, 89390, 316781, 91771, 403151, 185293, 246839, 169350, 93049, 169365, 314744, 128432,
    217312, 100468, 372154]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [106996, 37592, 199447, 61581, 78804, 293755, 94972, 157948, 66917, 68227, 109483, 45768,
    168396, 27518, 298925, 95181, 248606, 70620, 188167, 27036, 272237, 48263, 43631, 45349,
    42854, 28047, 11665, 1306, 158041, 168469, 44772, 150532, 160741, 54982, 163756, 209408,
    11160, 49722, 49969, 39884, 79794, 1221, 158016, 201696, 110113, 236925, 96069, 260727,
    158381, 158387, 129970, 45285, 266637, 96116, 158263, 28560, 158431, 29308, 1753, 128743,
    42736, 48491, 28026, 282375, 85604, 261124, 49751, 161443, 200369, 128881, 304402, 45328,
    16577, 217862, 159273, 128923, 16712, 163578, 40977, 162233, 159343, 15453, 196208, 98081,
    260311, 152028, 18034, 36820, 163267, 158853, 235514, 113543, 74066, 159561, 340807, 237037,
    218602, 191120, 213605, 409554, 234307, 58655, 33238, 89390, 316781, 347217, 51920, 301335,
    403151, 246839, 169391, 217312, 160618]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [93973, 52553, 34378, 93930, 69617, 199399, 199447, 66917, 27200, 112101, 43718, 39097, 27036,
    272237, 111555, 48263, 54982, 43631, 45349, 101065, 39884, 158016, 293851, 28047, 12205,
    11144, 1300, 158902, 163888, 12170, 28560, 49971, 39859, 42736, 143016, 201696, 29912, 96069,
    128625, 115777, 49571, 45285, 96116, 158263, 36025, 38988, 40554, 158431, 29308, 286173, 1753,
    189567, 282375, 272053, 14713, 13476, 170693, 49770, 108029, 320046, 315601, 161966, 212201,
    304402, 302352, 16566, 217862, 16712, 40977, 209295, 17179, 56016, 144210, 362180, 41268,
    36820, 113543, 159561, 149098, 218602, 283110, 213605, 159657, 432236, 426187, 58655, 33238,
    51557, 236264, 51920, 160251, 169350, 406382, 217312]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [32, 157747, 157733, 9993, 45159, 38756, 69617, 34502, 199430, 37592, 199399, 157795, 27014,
    134, 106996, 100730, 78968, 144, 66917, 42624, 301591, 199447, 157849, 94844, 284605, 147106,
    10254, 157948, 139070, 27200, 70014, 66930, 161309, 34529, 272237, 157868, 198420, 34623,
    176819, 217511, 49365, 157919, 142767, 27036, 43631, 27601, 79431, 248606, 142724, 48263,
    150351, 109234, 45349, 79298, 235666, 169464, 128625, 70552, 158016, 28047, 158926, 199599,
    199601, 299953, 94207, 34809, 35187, 28438, 103332, 42854, 158218, 129970, 266637, 49722,
    11663, 27616, 12205, 1555, 28523, 129927, 53989, 158041, 96116, 293032, 11066, 44091, 11261,
    53895, 49971, 1801, 286173, 64947, 1221, 211532, 54982, 314913, 269624, 11158, 199756, 95378,
    68540, 160811, 63320, 28560, 158431, 39859, 28722, 42812, 140200, 180508, 158310, 158476,
    80846, 31044, 130258, 35689, 28053, 112502, 35057, 49571, 1176, 28088, 270039, 158902, 70829,
    101076, 158263, 39884, 167022, 49594, 42736, 322462, 189612, 13529, 188304, 169835, 169848,
    220473, 206288, 158438, 165850, 195661, 12810, 159000, 81224, 71271, 159055, 49770, 158325,
    50465, 158613, 50565, 320046, 261117, 304082, 158346, 161966, 162095, 170277, 124706, 339671,
    97784, 117774, 196237, 209295, 98081, 51040, 158805, 159493, 3445, 17566, 159545, 158870,
    30565, 51260, 158892, 115777, 161409, 35910, 45285, 35207, 95197, 28353, 158136, 1753, 158954,
    317047, 13422, 272053, 136952, 85604, 140600, 127058, 209455, 242008, 112989, 167267, 180365,
    159011, 158518, 159074, 43046, 151472, 82359, 376116, 17790, 49808, 158660, 12518, 272097,
    159157, 315601, 239652, 200369, 50621, 158716, 73172, 128889, 254950, 137085, 31154, 14370,
    341105, 304402, 190341, 329986, 278142, 83243, 217862, 35727, 341122, 127613, 53068, 16712,
    176145, 50857, 159289, 16771, 159322, 40977, 162233, 159343, 131984, 161570, 212557, 346754,
    313099, 15397, 181021, 72587, 74552, 117813, 15453, 200451, 41140, 198379, 35743, 243170,
    168627, 4705, 28639, 218396, 36643, 15644, 56016, 30245, 144210, 159511, 362180, 149288,
    18034, 17233, 31619, 393425, 41268, 36820, 96069, 144505, 51230, 17660, 159561, 63498, 270838,
    149098, 261494, 212716, 98429, 313176, 218602, 262521, 394337, 409823, 182175, 372610, 6050,
    253054, 218836, 202051, 145444, 191120, 230541, 271077, 141394, 373989, 313496, 274696,
    159603, 214217, 159657, 159721, 219201, 432236, 327874, 214295, 57974, 346904, 427112, 159798,
    159830, 231430, 429355, 159843, 32957, 7801, 58655, 159891, 33238, 159941, 395394, 236264,
    284203, 134389, 160188, 24867, 160204, 279989, 51920, 297933, 121943, 301335, 160293, 324727,
    315655, 33920, 216922, 428109, 165690, 359153, 345986, 161762, 407465, 106843, 107751, 25795,
    401838, 298462, 319104, 165802, 93602, 351738, 391149, 233407, 217312, 280066, 147072, 185672]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [9970, 63083, 93930, 34378, 96, 69698, 100681, 78804, 45175, 27791, 43718, 10405, 108343, 34677,
    205628, 160735, 69902, 39097, 805, 160764, 68242, 128567, 12170, 211448, 293851, 70868, 63285,
    11631, 170136, 279346, 161001, 27246, 160799, 44026, 70945, 1300, 136411, 168469, 1334, 1241,
    170102, 64826, 193565, 294077, 130011, 129488, 12573, 160950, 40807, 101973, 302352, 292520,
    16566, 197498, 15580, 30256, 261729, 55292, 3567, 4952, 392961, 382044, 51557, 388856, 217304,
    161215]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [63083, 69698, 78804, 100681, 45175, 272301, 34677, 464, 545, 68227, 161258, 27518, 160735,
    45772, 79041, 27246, 61581, 161269, 205628, 188167, 94342, 260727, 805, 150532, 260750, 68242,
    95181, 10542, 209408, 1306, 70868, 44772, 160741, 14820, 300215, 211448, 161475, 70945, 11991,
    11631, 205572, 12825, 110113, 279346, 105048, 161001, 236925, 164421, 123176, 44026, 1609,
    150777, 161333, 168469, 12170, 115836, 1334, 1241, 48491, 80937, 64826, 54086, 49751, 161443,
    357784, 46173, 130011, 71992, 280795, 129488, 12573, 101973, 116895, 302352, 117617, 45328,
    17914, 128923, 152416, 304507, 197498, 196208, 280488, 167513, 167539, 56425, 261729, 16116,
    392961, 224535, 318131, 374861, 382044, 423631, 214901, 8042, 169391]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [9970, 34378, 166782, 100681, 78804, 49256, 61581, 45175, 108343, 127373, 10405, 27791, 464,
    266363, 161258, 79041, 27246, 260727, 45772, 68242, 188167, 160735, 27143, 37621, 94342,
    189440, 160703, 12170, 44772, 805, 150532, 28200, 300215, 211448, 1306, 1641, 1715, 160741,
    11631, 205572, 170136, 110113, 279346, 161001, 236925, 27106, 161475, 44026, 28671, 1609,
    150777, 63285, 168469, 280395, 1466, 1241, 28026, 64826, 13776, 13820, 163113, 46173, 130011,
    71992, 280795, 209168, 129488, 12573, 160950, 322593, 101973, 117617, 158746, 56407, 197498,
    167539, 31552, 56425, 30256, 261729, 16154, 200757, 18325, 69478, 214901, 77710, 391515,
    141638, 314708, 169391]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [9970, 34378, 96, 166782, 78804, 43718, 37544, 27791, 49256, 61581, 127373, 10405, 464, 79041,
    108343, 69902, 150532, 28200, 27143, 160764, 39097, 300215, 160703, 12170, 805, 104151,
    170136, 128567, 293851, 123176, 80332, 205572, 130011, 110113, 29973, 279346, 162379, 160731,
    37621, 11670, 63285, 2297, 168469, 280395, 1241, 302146, 13776, 13820, 163113, 209486, 46173,
    71992, 29018, 36367, 160950, 40807, 117617, 292520, 16566, 14556, 55292, 50330, 18325, 69478,
    183578, 51559, 77710, 301317, 391515, 314708, 162986]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [32, 9970, 93930, 34378, 37544, 9993, 166782, 38756, 45155, 69617, 124420, 96, 34502, 78823,
    106996, 27014, 10254, 79041, 10191, 42611, 157849, 161792, 284605, 42626, 147106, 70014,
    66917, 160764, 27200, 27791, 66930, 43718, 128567, 272237, 27036, 43631, 10405, 139070, 34533,
    144, 108343, 243558, 114828, 301591, 69902, 34623, 205628, 243579, 107240, 109234, 39097,
    109319, 28200, 199399, 28047, 157919, 369107, 302146, 42736, 104159, 79083, 129970, 136411,
    44085, 70552, 289947, 79298, 357734, 34809, 293851, 12205, 1300, 11066, 198151, 39884, 11072,
    124498, 70945, 35219, 101065, 53895, 39859, 322462, 112502, 71517, 270039, 293032, 12170,
    28560, 158431, 64947, 49592, 28438, 11663, 140200, 206253, 170136, 220473, 261262, 124962,
    161834, 270838, 35187, 35910, 28088, 95197, 291508, 63285, 196125, 158263, 49722, 11261,
    160811, 63320, 38988, 42812, 169808, 13509, 85604, 169835, 36165, 206288, 71271, 13776,
    209486, 50565, 50593, 169663, 261117, 160950, 130258, 13398, 244226, 162095, 128889, 304402,
    170277, 124706, 301921, 65201, 4705, 288366, 261707, 159493, 131143, 162367, 85399, 162379,
    96069, 30565, 149098, 51260, 115777, 49571, 11144, 80507, 1176, 45285, 158902, 28607, 272053,
    143016, 104633, 170693, 201593, 111368, 12810, 112989, 12908, 159055, 161868, 50465, 49808,
    36367, 158662, 272097, 338007, 315601, 161936, 50621, 31154, 14370, 29945, 282462, 292520,
    16566, 365446, 152335, 16623, 35727, 30080, 170900, 31465, 35743, 243170, 143448, 15580,
    196237, 28639, 51040, 304526, 55935, 29086, 140919, 105758, 36643, 15619, 15644, 56016, 30245,
    144210, 17233, 4915, 55292, 36820, 51230, 261490, 153043, 355355, 18213, 230113, 244618,
    372610, 295635, 145444, 230541, 218889, 335247, 146200, 141394, 313496, 6847, 153743, 159657,
    355844, 159830, 387519, 58482, 58655, 33296, 51557, 232579, 77710, 400029, 160188, 297933,
    301317, 92056, 169100, 388856, 160293, 219963, 391103, 324727, 138346, 279813, 106843, 25795,
    34036, 298462, 314724, 52390, 162986, 391149, 165811, 26367, 147080, 185672, 61529]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [93973, 78779, 63083, 94316, 34677, 217511, 38861, 49260, 169557, 27569, 10092, 100730, 70868,
    150532, 299000, 353, 53991, 52915, 10666, 80089, 35866, 158040, 195345, 1646, 162041, 35689,
    163192, 101512, 49365, 28113, 80332, 189612, 322472, 140600, 169849, 12747, 169882, 180365,
    163113, 17776, 17804, 82460, 161557, 73172, 108996, 277985, 40332, 15391, 63383, 4670, 167512,
    163241, 320715, 200766, 5121, 330397, 392961, 331886, 20294, 159721, 41769, 202923, 159941,
    169350, 165802]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [93973, 63083, 37592, 69698, 134, 198420, 157868, 27569, 100730, 49256, 217511, 79431, 27601,
    248606, 169557, 34677, 352, 211448, 80089, 35057, 53991, 167022, 169464, 150351, 142724,
    70868, 101076, 12261, 304082, 161966, 35689, 49365, 161409, 279588, 35207, 266637, 44068,
    71032, 40554, 299953, 189612, 180790, 64826, 188304, 140600, 169849, 165850, 180365, 159074,
    82460, 31044, 239652, 158346, 73172, 137085, 101973, 143268, 29973, 4670, 167512, 163241,
    209295, 218396, 17179, 149288, 393425, 392961, 202051, 274696, 159721, 231430, 278423, 33238,
    159941, 160204, 315655, 165749, 319104, 165802]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [127373, 37592, 134, 157868, 100730, 49256, 10630, 217511, 79431, 169557, 10092, 37621, 27601,
    79421, 142724, 150532, 26822, 352, 169464, 10560, 35057, 53991, 11030, 2297, 180508, 209168,
    27143, 128625, 101076, 35265, 805, 299953, 158310, 304082, 161966, 160731, 222462, 12133,
    161409, 158218, 11158, 37879, 279588, 1609, 266637, 158041, 80362, 44068, 48949, 158922, 1753,
    12261, 80332, 189612, 180790, 3804, 188304, 165850, 159011, 13820, 300599, 163113, 158325,
    54534, 71992, 17790, 95931, 31044, 108996, 72267, 277985, 29973, 190097, 310755, 167512,
    209295, 218396, 41179, 393425, 144505, 101512, 330397, 18325, 32051, 69478, 202051, 149610,
    159721, 231430, 41769, 278423, 202923, 159941, 160204, 169350, 319104, 165802]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [34326, 78779, 127373, 63115, 64516, 34677, 94606, 129700, 69001, 10630, 169557, 27569, 10092,
    27143, 38861, 27601, 39184, 79421, 49260, 353, 169464, 311031, 10666, 163050, 10560, 53991,
    150532, 26822, 299000, 10518, 35866, 195345, 11030, 805, 12604, 161966, 163192, 29973, 28457,
    222462, 49365, 12133, 37879, 279588, 266637, 158040, 101021, 10953, 48949, 299134, 12261,
    80332, 193511, 322472, 180790, 3804, 169882, 13743, 176864, 13820, 300599, 163113, 17776,
    82460, 108996, 72267, 277985, 190097, 201271, 15391, 167512, 73863, 163241, 209295, 41179,
    320715, 163267, 5121, 330397, 69478, 32147, 20294, 327953, 41769, 278423, 205337]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [45155, 93930, 78779, 78792, 26686, 104, 34502, 43609, 42611, 78823, 199399, 94316, 208494,
    44725, 103010, 160735, 10092, 169429, 104056, 311009, 34677, 129700, 64516, 34555, 43791,
    52586, 139841, 43698, 45349, 38877, 34574, 27204, 103037, 70221, 353, 27298, 272237, 38883,
    43718, 49316, 243501, 38945, 27143, 260690, 94060, 46035, 208651, 34533, 79083, 27184, 10313,
    34423, 35866, 290987, 150839, 70945, 158040, 198151, 112303, 44786, 39859, 312145, 94982,
    79284, 142108, 49356, 10893, 45366, 169497, 52793, 94577, 52634, 109319, 286881, 94926,
    335489, 39501, 49380, 53576, 112502, 1365, 11144, 129970, 193496, 1300, 49365, 80089, 44085,
    39441, 169557, 198478, 27694, 52716, 10666, 27722, 115485, 29262, 302146, 1054, 268148,
    180236, 150454, 39418, 42601, 104151, 42812, 52662, 303812, 79959, 39030, 861, 247821, 243529,
    158053, 27569, 39097, 53938, 30691, 49722, 52647, 43814, 53688, 150585, 150484, 53822, 70552,
    39145, 71011, 142767, 293964, 95154, 11383, 35187, 195345, 80594, 79975, 115719, 189528,
    52915, 40538, 101065, 39545, 49963, 260909, 53674, 28521, 158136, 36025, 63285, 196125, 28106,
    40554, 150852, 38988, 45225, 80562, 45234, 97322, 1431, 112540, 12038, 49971, 95492, 80632,
    101561, 158235, 2314, 35462, 13776, 209486, 169621, 211725, 50565, 82460, 169957, 169808,
    40614, 170678, 170693, 169871, 12756, 269636, 189719, 379821, 178775, 52963, 71601, 169609,
    36268, 280459, 49685, 169644, 12981, 299448, 169702, 255638, 2884, 2915, 291550, 112358,
    169738, 243752, 96508, 217959, 43076, 130456, 169801, 242305, 312901, 50617, 317662, 35689,
    170634, 221440, 272053, 322472, 13476, 272446, 239607, 97381, 30788, 206253, 170134, 80759,
    12415, 180433, 180477, 29506, 111368, 310209, 195660, 166025, 180365, 12908, 223227, 383282,
    14859, 13898, 161868, 400372, 108841, 325742, 12965, 350436, 169690, 35347, 200209, 311134,
    2229, 127796, 164451, 400365, 169932, 104924, 136997, 39785, 164221, 169663, 13341, 284743,
    96638, 223313, 12604, 284823, 15020, 218238, 29945, 170008, 170026, 357803, 170032, 226650,
    73655, 36495, 65201, 170431, 201271, 55147, 233915, 84884, 369570, 17113, 273502, 41179,
    162320, 170524, 162367, 113438, 56081, 279407, 109888, 40424, 178391, 51146, 16086, 64403,
    233808, 158843, 162379, 163267, 40483, 29202, 45594, 171116, 153011, 102352, 164811, 124561,
    196155, 40586, 169849, 12747, 169882, 180490, 159000, 35503, 12874, 151088, 112074, 35626,
    222872, 227821, 161557, 161834, 36410, 217714, 226602, 170778, 164524, 96736, 43137, 105416,
    170256, 239681, 170277, 163190, 291656, 304734, 124731, 169984, 302174, 131895, 109851, 15205,
    97901, 248237, 372241, 293266, 56366, 170355, 162252, 16822, 84773, 187180, 65231, 170403,
    50948, 113254, 136849, 280488, 105676, 170924, 31450, 167512, 64224, 15549, 198241, 151884,
    294635, 31534, 46528, 250689, 170086, 55998, 56016, 151974, 304593, 63464, 15693, 320715,
    162339, 334192, 29154, 171043, 304958, 30345, 171080, 29183, 206772, 83981, 200610, 171088,
    171241, 125436, 331709, 248028, 18117, 51194, 109974, 68779, 137656, 51230, 164421, 220445,
    47165, 153029, 181209, 200766, 153043, 5121, 212717, 5228, 355355, 50415, 62090, 112912,
    170659, 13171, 36335, 169936, 360511, 130602, 164499, 40805, 113131, 282544, 50694, 107405,
    170789, 102059, 95995, 212311, 140709, 236818, 159273, 84627, 222968, 73507, 166300, 16790,
    113199, 40332, 132014, 142397, 304818, 41114, 198379, 171187, 83643, 200523]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [31516, 162301, 189361, 51054, 162309, 131131, 190429, 30310, 56101, 401993, 171222, 51107,
    102308, 5010, 5100, 101512, 152096, 166074, 104633, 169914, 73233, 171148, 277985, 340906,
    164549, 56305, 188340, 131917, 139116, 4292, 164265, 66829, 170950, 55257, 193821, 186044,
    132573, 244366, 394225, 171295, 171331, 230113, 311207, 113679, 406834, 171475, 381233,
    171503, 139586, 137842, 171539, 273998, 234004, 171565, 177549, 282878, 171579, 352167,
    171590, 171613, 274075, 171626, 241025, 213223, 56786, 368610, 425112, 230445, 344402, 335435,
    86642, 369661, 401066, 206948, 137917, 300922, 171721, 416833, 191084, 67650, 189379, 394478,
    387618, 19315, 36931, 413101, 213496, 171772, 182306, 218889, 255105, 380040, 198914, 87024,
    171824, 431036, 416776, 425683, 309560, 309577, 414924, 422262, 57299, 292652, 263195, 398766,
    295927, 255433, 114178, 19914, 19945, 389410, 288823, 145999, 32346, 296004, 321182, 395165,
    219021, 141350, 288872, 230734, 402823, 391701, 310833, 146200, 171980, 6775, 102512, 391471,
    302733, 358204, 283256, 309719, 224311, 187699, 47366, 119019, 429256, 352532, 53200, 20686,
    172195, 74729, 172224, 214193, 361463, 153759, 159657, 388429, 172287, 355844, 161060, 172316,
    20955, 263672, 230994, 153877, 258713, 358230, 172361, 411390, 172442, 358321, 406735, 384619,
    370846, 164959, 172448, 289009, 344990, 410149, 263700, 110690, 374887, 384910, 338562, 37037,
    323832, 7368, 21177, 172630, 326471, 384916, 388039, 407750, 315888, 67944, 32972, 202839,
    334395, 172793, 172803, 172858, 7927, 172869, 263971, 154667, 341834, 41792, 172950, 58807,
    411444, 58908, 322320, 173164, 124217, 53228, 390978, 108118, 120052, 376596, 421749, 222140,
    195749, 173251, 408340, 89508, 338948, 279453, 51559, 51580, 285585, 173316, 173350, 219366,
    393518, 350578, 401444, 331207, 173459, 173474, 369928, 363239, 173494, 41871, 376719, 309899,
    430492, 227419, 235086, 235102, 173539, 173580, 257304, 240041, 391849, 178578, 324318,
    401491, 168047, 173690, 8389, 245862, 99459, 173754, 257357, 166909, 372436, 120730, 431776,
    90299, 99493, 387888, 278532, 286429, 47609, 173818, 342065, 173839, 173843, 59579, 303426,
    314164, 173877, 259483, 173894, 173914, 328680, 324398, 402904, 155623, 173957, 174010,
    289392, 37231, 286461, 384860, 174060, 155916, 289506, 343630, 337566, 381133, 174095, 186286,
    387522, 367252, 282208, 367169, 184485, 166211, 41992, 379800, 163321, 174298, 91007, 405175,
    174313, 247777, 246279, 232257, 399201, 257588, 24022, 278673, 33697, 178900, 174436, 24186,
    156371, 174463, 156439, 174495, 121531, 108213, 9589, 114681, 372377, 378776, 174570, 160137,
    297790, 174672, 174701, 174713, 43461, 252205, 318856, 51818, 51824, 385858, 100085, 24683,
    411672, 174767, 411693, 174781, 411704, 174805, 307964, 324574, 121933, 174876, 174890,
    174908, 326231, 92189, 368100, 42181, 42234, 174959, 42259, 219787, 431975, 342753, 174991,
    330240, 394071, 238740, 52045, 92360, 406917, 78209, 242680, 92477, 259988, 342820, 265546,
    335467, 260508, 175059, 188066, 161154, 277203, 62847, 375204, 411752, 366631, 277220, 42412,
    277252, 61031, 175142, 281542, 378686, 42419, 317500, 138353, 383385, 291309, 139219, 258140,
    138433, 277408, 175242, 284471, 169350, 175274, 25783, 397400, 428247, 146801, 93030, 160517,
    163692, 279537, 93141, 399497, 431992, 175370, 343015, 25975, 389694, 175454, 334846, 374625,
    135805, 63005, 334434, 175466, 204945, 175481, 246935, 138604, 350254, 61398, 165811, 175521,
    63043, 411822, 48083, 53366, 26367, 175599, 147080, 175651, 298867, 136181, 326359]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0,
  1) c64c450 = m64c450 := by decide +kernel
private noncomputable def c64c900 : List Nat := [157636,271316,334327,165827]
private theorem eq64c900 : m64c450 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0,
  1) c64c900 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1)
  ((c64c0 ++ c64c450) ++ c64c900) = m64 := (fastChain (fastChain eq64c0 eq64c450) eq64c900)
private noncomputable def c65 : List Nat :=
  [13, 102995, 298909, 43541, 93943, 43573, 48459, 26649, 34326, 63083, 93973, 34378, 103094,
    109175, 69636, 69676, 27157, 69331, 169411, 10413, 140013, 292, 107007, 38926, 107811, 94295,
    49260, 42686, 104090, 64158, 43851, 69959, 268023, 193346, 94446, 94161, 44616, 94367, 10416,
    103077, 10460, 525, 175718, 109189, 299000, 112103, 34751, 10485, 64464, 301778, 123084,
    301774, 39040, 11020, 114898, 317536, 43962, 205613, 80470, 236336, 208523, 38937, 38861,
    79249, 270744, 381636, 107795, 28066, 95225, 12261, 112176, 49109, 160870, 42934, 259173,
    311031, 94947, 64776, 199633, 136384, 259156, 54010, 49546, 180202, 287351, 27408, 129995,
    11699, 109989, 112571, 28419, 112255, 266449, 287325, 28533, 1767, 105251, 49937, 35417,
    44032, 80522, 270039, 101622, 271377, 125662, 80332, 40569, 304193, 150374, 39130, 12297,
    39525, 96097, 35979, 79637, 124916, 44069, 43750, 293880, 70637, 52906, 12068, 158945, 127756,
    13743, 29669, 166309, 65309, 82217, 123792, 83840, 137597, 104748, 35881, 27942, 196098,
    12170, 39638, 37915, 147435, 268139, 13433, 325685, 109500, 314955, 101139, 269656, 142132,
    136641, 200097, 13619, 179314, 229310, 52950, 128775, 346241, 177952, 95746, 82924, 112694,
    236539, 46828, 82159, 50501, 44192, 164108, 107436, 73362, 111640, 279380, 41055, 105017,
    43198, 163241, 178348, 105766, 36757, 31663, 105151, 244114, 181536, 177452, 17402, 17536,
    39816, 282603, 18156, 85513, 5259, 199988, 112865, 1624, 61790, 266548, 37975, 66422, 14713,
    130289, 348782, 127030, 80675, 205720, 29476, 211672, 111902, 96278, 1972, 12810, 206408,
    176024, 55612, 28895, 247101, 187428, 13964, 13066, 178057, 104905, 176956, 167306, 44211,
    54465, 346184, 14126, 178014, 180833, 195401, 261592, 101964, 127082, 105404, 177087, 137180,
    65388, 160981, 243846, 40234, 130781, 279639, 288194, 50808, 164636, 244064, 339682, 109867,
    185996, 377899, 3217, 125972, 41146, 372513, 55896, 105117, 152578, 284904, 179556, 179609,
    85085, 178175, 190483, 290101, 177458, 369276, 190539, 176972, 84019, 124772, 115177, 159554,
    84208, 72724, 138879, 152082, 410679, 268922, 417731, 335228, 182208, 6222, 201938, 262893,
    290429, 379514, 209880, 392738, 413512, 87109, 145735, 309592, 242528, 202539, 210821, 148868,
    38638, 245124, 191526, 87760, 325937, 162457, 178027, 411831, 411357, 341708, 119121, 302776,
    404341, 75214, 245264, 172470, 106277, 186089, 369210, 256795, 21088, 401295, 119698, 245599,
    326055, 325091, 325109, 183670, 58985, 89329, 51518, 89671, 366080, 106474, 178545, 311379,
    332950, 106575, 417959, 215396, 59372, 178634, 177765, 23277, 386855, 59628, 194926, 176504,
    336599, 44511, 177799, 395912, 289613, 246214, 178732, 24144, 324478, 91573, 384259, 44529,
    187025, 405448, 77425, 60710]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [37548, 26698, 9992, 260648, 63057, 26840, 220081, 48465, 100649, 503, 100656, 128533, 34591,
    205394, 94240, 34959, 63616, 78900, 150523, 208660, 66974, 253598, 70657, 27442, 125521,
    125191, 28052, 364356, 115663, 84367, 94077, 103183, 279266, 35855, 43913, 101018, 101611,
    27967, 288024, 81017, 185840, 96425, 300417, 321371, 117476, 41231, 132579, 262407, 223518,
    37811, 68479, 39851, 44097, 30748, 206276, 62194, 136662, 2568, 2702, 126078, 185789, 84394,
    365502, 177059, 97750, 343409, 286258, 188512, 118117, 113365, 178319, 142402, 84983, 50285,
    85150, 334916, 127693, 86612, 399665, 86828, 262923, 251543, 177990, 119036, 159723, 411392,
    326454, 37084, 289167, 186794, 306651, 231879, 173393, 398561, 399143, 90510, 366296, 203838,
    177817, 184655]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [26656, 69617, 260648, 9992, 10076, 100649, 43631, 285428, 503, 186576, 94240, 205394, 34591,
    79785, 402507, 66917, 42588, 108739, 150731, 545, 66974, 179219, 208692, 148775, 78900,
    178915, 42846, 100970, 253598, 104282, 39884, 186598, 142829, 291508, 36045, 95064, 80193,
    81017, 220501, 115030, 321371, 73874, 267661, 12326, 101018, 44097, 269940, 236728, 2702,
    126078, 163106, 170817, 351906, 343409, 200429, 188512, 31465, 118117, 113365, 280523, 84983,
    317464, 137464, 56076, 179402, 3567, 181731, 45603, 153644, 106084, 399665, 106099, 150177,
    262923, 19866, 295975, 176202, 159723, 124156, 286109, 177690, 306651, 90510, 203838, 160078,
    373164, 184655, 203982, 307515, 179824]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [26656, 37548, 9952, 69617, 260648, 10076, 43631, 66917, 403, 34959, 42846, 175759, 39884,
    66974, 260781, 103399, 300271, 39578, 79041, 376001, 261047, 291508, 28403, 198631, 28607,
    49475, 151219, 123443, 38902, 157873, 279266, 160799, 49877, 136411, 45382, 36045, 158152,
    11326, 81017, 158989, 52842, 268315, 250473, 73874, 273505, 31747, 3567, 36820, 27426, 35855,
    35910, 272161, 80193, 269940, 62194, 220501, 2129, 115030, 300417, 389399, 167483, 130916,
    31465, 53145, 317464, 212765, 131171, 56076, 55427, 4952, 223463, 262407, 424000, 150177,
    305800, 6845, 177990, 176202, 32644, 179146, 326452, 177690, 203166, 306651, 186514, 399143,
    177817, 203982, 384248]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [37548, 9952, 26698, 160674, 260648, 9992, 146, 26840, 220081, 48465, 100649, 100782, 10076,
    43631, 34591, 78900, 26891, 44547, 28052, 10435, 125521, 208660, 34959, 136383, 42650, 300271,
    27442, 79041, 260781, 70657, 27331, 279266, 160799, 49877, 35910, 43913, 39851, 291508,
    288024, 49475, 300417, 73874, 41231, 31747, 132579, 262407, 16351, 223518, 37815, 260797,
    175759, 125707, 52879, 150523, 80193, 364356, 407610, 206276, 62194, 365502, 170296, 127466,
    286258, 188512, 31465, 55887, 53145, 82683, 84983, 131171, 181731, 148812, 86828, 32644,
    179146, 245290, 326452, 177690, 155159, 399143, 179049, 24506, 384248]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [111277, 15, 102995, 298909, 52535, 9952, 43573, 48459, 26649, 34411, 93973, 63083, 69617,
    69331, 63982, 66917, 193334, 43631, 79041, 292, 94446, 140013, 94161, 64158, 114908, 104090,
    175781, 293755, 175718, 403, 79265, 27426, 252754, 66382, 291313, 69919, 44616, 193346,
    381636, 42846, 111555, 287325, 49109, 125517, 112101, 108286, 100970, 150374, 79496, 95225,
    1646, 37843, 291508, 101622, 180202, 376001, 28403, 42588, 28066, 44069, 112571, 36045,
    103399, 95066, 346241, 109277, 267661, 39130, 45382, 109989, 39658, 52898, 12267, 348782,
    211626, 80679, 3835, 112985, 176024, 300578, 151452, 270039, 1767, 49635, 268466, 39884,
    271377, 147435, 269940, 325685, 189658, 46782, 30875, 39714, 105117, 30188, 179556, 212765,
    179609, 56078, 177424, 144268, 105151, 98290, 159554, 153644, 160799, 97339, 12326, 52888,
    268139, 28419, 80193, 220404, 13509, 116120, 200868, 136641, 81838, 344034, 151290, 346735,
    28895, 55627, 54342, 43046, 73208, 304398, 389399, 170312, 189802, 304779, 50170, 50866,
    167483, 41055, 255761, 84790, 149961, 31465, 41146, 163241, 152668, 179402, 181550, 290101,
    177452, 17452, 176972, 181164, 181584, 322658, 82756, 124772, 152061, 17661, 113543, 153068,
    112900, 98429, 335228, 372610, 133399, 6222, 201938, 150177, 267976, 316285, 425247, 344528,
    87064, 114080, 32250, 274531, 223872, 394399, 210821, 230819, 148852, 176202, 362811, 292983,
    179648, 411357, 182965, 191633, 165065, 154579, 258865, 88920, 275420, 404408, 177690, 345294,
    413216, 203162, 58985, 203192, 33192, 173193, 166133, 165226, 51497, 379158, 89570, 110906,
    421153, 186514]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [93943, 103094, 69636, 34326, 43851, 38926, 205613, 317536, 208692, 107007, 178915, 311031,
    66974, 39363, 48503, 112176, 136384, 34751, 64464, 123084, 38937, 109189, 545, 259173, 70106,
    503, 94947, 253598, 112255, 199633, 81017, 125521, 10485, 103077, 49260, 10460, 11699, 70637,
    259156, 80332, 40569, 109500, 127756, 70657, 35881, 43686, 79637, 124916, 163888, 198631,
    158945, 142132, 179314, 13743, 300592, 96367, 170230, 284849, 243846, 343409, 84983, 284882,
    244114, 177458, 181731, 41282, 115177, 182208, 106084, 399665, 145495, 392738, 110554, 242528,
    19866, 295975, 337809, 178027, 159723, 302776, 245264, 172470, 326055, 320948, 183670, 306651,
    51518]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [52553, 66769, 69636, 157768, 61560, 68242, 148651, 107007, 291495, 199633, 48503, 70014, 503,
    545, 114944, 94947, 537, 94154, 63589, 109189, 39363, 49877, 261047, 81017, 321406, 52620,
    373547, 35881, 35095, 198631, 70637, 189612, 185820, 84377, 284882, 123443, 153603, 95419,
    163888, 95531, 44097, 54044, 111870, 140200, 200808, 221092, 188304, 181241, 180813, 186904,
    104680, 2747, 163106, 151307, 72289, 17912, 343409, 244114, 282260, 230018, 117250, 41282,
    111629, 115215, 182208, 106084, 429281, 171878, 110554, 383743, 344800, 178019, 74929, 302776,
    183407, 180080, 256988, 192181]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [52553, 66769, 37544, 157768, 34326, 27036, 61560, 243579, 112219, 48503, 10405, 158263, 49260,
    70014, 34623, 205613, 150364, 199633, 136384, 34378, 52620, 94154, 10460, 311031, 39363,
    34809, 49877, 35095, 136411, 111870, 11326, 259156, 80332, 1411, 261047, 63278, 160811,
    198631, 185820, 321406, 284882, 123443, 11125, 35910, 79637, 266548, 37975, 28607, 140200,
    189612, 200808, 13529, 130347, 13594, 180813, 151430, 52929, 104680, 2747, 176127, 354427,
    152611, 273505, 4915, 31747, 3567, 39834, 218486, 392738, 398773, 383743, 344800, 313496,
    234260, 162445, 20704, 162457, 74929, 153903, 405909, 88129, 245264, 269194, 178497, 231645,
    166189]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [37544, 69636, 34326, 27036, 10416, 94295, 178044, 317536, 205613, 291495, 112176, 199633,
    35161, 10413, 34378, 260648, 109189, 49260, 70014, 311031, 39363, 94947, 34809, 52778, 136384,
    293502, 10485, 10460, 259173, 114944, 49877, 261047, 11699, 11326, 103077, 123084, 35415,
    35881, 136411, 63278, 198631, 259156, 80332, 109500, 29477, 177011, 206408, 321406, 152578,
    123443, 369524, 35910, 43686, 79637, 124916, 39638, 37975, 111870, 158945, 13433, 127030,
    13594, 288104, 13743, 243846, 176127, 40278, 131143, 273505, 163250, 244114, 177458, 17402,
    190539, 56144, 31747, 3567, 313144, 182208, 392738, 6525, 398769, 337809, 162457, 178027,
    159723, 74929, 255477, 245264, 172470, 327953, 178497, 51430, 192180, 296712, 231645, 183670,
    306651]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [111277, 9952, 43573, 52535, 26649, 48459, 37544, 34326, 260648, 34378, 69617, 63982, 27036,
    284605, 69339, 144, 38846, 43631, 26809, 34485, 66917, 44616, 69919, 79041, 292, 94161, 42838,
    10191, 27180, 10405, 49260, 403, 10460, 10485, 38861, 27496, 109234, 35095, 27426, 236295,
    284622, 10790, 49877, 270039, 175781, 42626, 79298, 311031, 39363, 34809, 39184, 52778, 39119,
    70014, 330332, 109277, 10630, 45382, 27822, 115694, 11452, 150273, 10598, 100970, 10560,
    39884, 12261, 114828, 270562, 114908, 112219, 35161, 39481, 160764, 287325, 376001, 71517,
    136411, 95225, 11030, 79637, 198631, 150567, 235438, 35910, 291508, 101622, 49937, 36045,
    12068, 369107, 70251, 11663, 205613, 11670, 28533, 140334, 111870, 243583, 49109, 28047,
    63278, 49635, 80372, 28403, 28607, 136384, 123140, 36053, 218180, 293851, 80507, 261047,
    150972, 49616, 28675, 160811, 268139, 28419, 11326, 80332, 269940, 13509, 248870, 355281,
    29477, 38015, 158989, 13594, 293502, 12810, 140132, 17776, 12490, 50593, 160950, 130523,
    13398, 52761, 244226, 170312, 294781, 3083, 40918, 50810, 167483, 369524, 11125, 2279, 196098,
    293032, 35130, 266548, 28709, 259156, 80193, 266677, 13433, 140200, 13529, 130347, 211626,
    304172, 344034, 112989, 13660, 206408, 236111, 321406, 30972, 13228, 28980, 40733, 379867,
    164178, 49808, 31025, 244293, 14287, 130258, 161966, 72267, 153116, 128889, 304398, 45518,
    83349, 304445, 304779, 236666, 50923, 40297, 278196, 255761, 53105, 15391, 212765, 152624,
    131143, 132226, 163250, 55273, 36757, 29135, 31747, 55427, 206148, 123443, 229092, 160799,
    12170, 177386, 208210, 3804, 130355, 239768, 81824, 373835, 288104, 163113, 30875, 28895,
    209553, 110052, 228217, 167351, 36367, 12575, 239647, 151376, 310739, 117476, 73208, 31154,
    176073, 282526, 393647, 14399, 14407, 153151, 50672, 322612, 389399, 137153, 16566, 101445,
    16623, 35725, 65388, 176140, 40235, 48628, 16716, 40243, 140749, 143981, 102179, 152458,
    55045, 50937, 31465, 28639, 3345, 261707, 167540, 273505, 131171, 56076, 344085, 206731,
    53179, 35769, 273575, 17402, 117233, 82756, 17536, 3567, 4952, 17567, 85399, 36820, 282603,
    161032, 30520, 346798, 17690, 153068, 16351, 337917, 190590, 43353, 394284, 18255, 36907,
    391191, 18325, 365588, 343481, 274042, 418714, 288558, 251042, 372610, 197884, 267976, 392738,
    357249, 182559, 398773, 235024, 394399, 358073, 218966, 401166, 344800, 98840, 20281, 210821,
    424306, 20294, 247408, 416388, 313496, 20380, 230865, 176202, 119035, 20704, 162457, 74929,
    153903, 430370, 88129, 296483, 245264, 327953, 269194, 88722, 180068, 374964, 178497, 154538,
    289127, 21897, 275420, 177690, 231645, 51472, 208352, 203162, 58985, 419662, 59060, 89472,
    176441, 89570, 186514, 53283, 389314, 176597, 45066, 141451, 249333, 232683, 92056, 169100,
    121970, 51969, 134620, 25036, 382424, 175003, 25075, 25151, 241869, 279740, 392532, 403908,
    235932, 388856, 258038, 290674, 239045, 239081, 392561, 157221, 279813, 368258, 106843,
    386020, 333480, 52330, 314724, 138539, 52401, 333533, 52435, 388156, 122686, 239333, 416218,
    391149, 217349, 233483, 176805]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [15, 102995, 34411, 69636, 193334, 63083, 94449, 93973, 104090, 293755, 525, 94295, 39290,
    100690, 94446, 10416, 317536, 252754, 381636, 976, 123084, 193346, 64158, 259173, 150374,
    103077, 38902, 291495, 79496, 35415, 43686, 35979, 44069, 109997, 293880, 303704, 37975,
    220404, 189658, 80679, 177011, 67356, 13743, 346241, 176024, 39714, 179556, 97106, 39130,
    52888, 124916, 11699, 39638, 39658, 147435, 103399, 127030, 128775, 55627, 101994, 130916,
    31356, 152578, 177452, 177468, 190539, 14666, 137597, 388276, 313144, 199988, 111965, 226983,
    182208, 6222, 201938, 331886, 274531, 6845, 191633, 255477, 255190, 177123, 176414, 364242,
    51497, 75815, 110906]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, 8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [15, 32, 298909, 66769, 34411, 166782, 108343, 157768, 112095, 93973, 193334, 11281, 9993,
    79421, 252754, 42588, 1646, 34442, 27791, 104090, 150374, 150364, 11072, 322462, 63083, 27014,
    176819, 79496, 95197, 44069, 28560, 271377, 189595, 300578, 39714, 48503, 299000, 35219,
    150873, 158263, 44097, 104586, 220404, 176864, 177032, 31180, 179556, 5596, 4915, 117918,
    335228, 201938, 331886, 145444, 316285, 6847, 191633, 154053, 387519]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, 8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [32, 298909, 53385, 9970, 66769, 34411, 157768, 127373, 26956, 100690, 166782, 38756, 124420,
    106996, 63115, 108343, 147106, 9993, 27791, 299000, 193334, 112095, 12205, 289947, 69001,
    28457, 222462, 79421, 94606, 266637, 271377, 10254, 26997, 10518, 35415, 35219, 293880, 26822,
    169464, 35823, 34731, 95197, 101021, 28560, 199784, 299134, 53895, 44097, 187047, 322462,
    13196, 255314, 27014, 163050, 12133, 37879, 279588, 158263, 95399, 11261, 280395, 208818,
    49657, 11093, 193511, 236421, 176864, 50465, 371277, 140271, 170296, 51036, 206061, 143560,
    16268, 30565, 56248, 51260, 138865, 69478, 77713]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, 8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [15, 26698, 127373, 63115, 69636, 108343, 9993, 34387, 93973, 100690, 496, 106996, 121, 52620,
    129694, 94295, 42588, 34442, 34959, 169464, 79421, 94449, 291495, 299134, 303704, 11264,
    42969, 115794, 115387, 1593, 199784, 187047, 34960, 79838, 11281, 206276, 35823, 35415, 39130,
    39638, 37975, 11072, 49657, 147435, 300271, 10985, 193511, 36111, 176024, 26997, 27791, 10416,
    180202, 35219, 35979, 12000, 52879, 52880, 11494, 11699, 105251, 39658, 11093, 220404, 2373,
    127030, 136663, 177011, 244036, 97886, 250473, 130916, 31356, 206061, 320125, 40407, 190539,
    14666, 199988, 273876, 6222, 19254, 223953, 191633, 173193]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, 8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [15, 26656, 43541, 9952, 43573, 26698, 26649, 37548, 69617, 34326, 93973, 260648, 69636, 34378,
    34646, 10076, 109175, 94295, 34959, 269598, 292, 43631, 123084, 79041, 34485, 10416, 94446,
    193346, 103077, 44616, 10413, 10485, 69919, 403, 42686, 94367, 38902, 38937, 42934, 49877,
    272161, 43760, 42626, 39290, 109262, 27426, 43856, 381636, 198631, 27822, 300271, 39277,
    10918, 11670, 39884, 369107, 49475, 287351, 94947, 193445, 34809, 10992, 54053, 79838, 136384,
    150523, 39578, 260781, 205613, 27331, 28533, 45382, 28607, 12261, 54010, 163069, 311031,
    243163, 35823, 175759, 35415, 35910, 61786, 11699, 105251, 303704, 147435, 10598, 259173,
    79243, 44006, 39130, 35979, 28403, 266644, 12068, 28419, 259156, 208523, 180202, 37815,
    160799, 261047, 291508, 63278, 52888, 11030, 124916, 11494, 37975, 28723, 268139, 11324,
    80193, 40569, 206276, 150807, 52879, 11829, 44069, 293880, 112571, 39638, 158945, 13509,
    314955, 142132, 177011, 158989, 13594, 344034, 293502, 12810, 67098, 346241, 151290, 177369,
    2129, 180382, 268315, 40393, 41231, 123443, 159554, 223518, 369524, 35855, 35894, 1500, 1288,
    39525, 43686, 35130, 185754, 80332, 269940, 13433, 220404, 36111, 127030, 355281, 62194,
    111902, 206376, 13685, 294187, 206408, 176024, 321406, 101768, 82926, 338075, 46828, 71842,
    65309, 14061, 244226, 14399, 389399, 5372, 294781, 140749, 105017, 250473, 130916, 252881,
    55887, 73874, 53145, 152578, 143489, 131171, 56076, 36757, 40407, 29135, 177452, 31747, 97106,
    137597, 17536, 4952, 39816, 282603, 73965, 39834, 388276, 56248, 16351, 313144, 199988, 49635,
    79637, 39658, 209012, 13577, 67356, 128775, 13743, 314980, 402247, 43046, 322237, 166309,
    67395, 115030, 104905, 50501, 129178, 371537, 300417, 117476, 128889, 176073, 244036, 159262,
    65388, 42823, 304779, 243846, 236666, 222935, 50923, 164636, 109867, 53105, 125972, 15391,
    31356, 15430, 181471, 126009, 31465, 85716, 55896, 4750, 167540, 144176, 132189, 309166,
    96972, 163250, 17369, 177468, 17402, 190539, 176972, 98331, 30406, 36820, 29194, 30520, 16268,
    17721, 30616, 262417, 41367, 41389, 389573, 273876, 171381, 177533, 426584, 368850, 291393,
    352120, 18518, 389789, 126491, 226983, 244539, 274042, 418714, 319613, 288558, 424000, 182208,
    6222, 290429, 267976, 209880, 392738, 32226, 114135, 357249, 398769, 87335, 401166, 305800,
    202539, 230765, 20281, 210821, 106238, 325937, 119035, 162457, 396142, 178027, 179146, 300983,
    191633, 245264, 245290, 172470, 373774, 177661, 51370, 417527, 326452, 21401, 21424, 177123,
    327953, 41731, 176414, 275364, 178497, 51430, 275420, 172904, 177690, 22091, 203166, 183670,
    177718, 187909, 33296, 22515, 8184, 76046, 186514, 59372, 178634, 23001, 424453, 353096,
    399143, 53236, 393207, 176506, 60075, 177799, 23909, 53278, 203982, 204100, 184820, 166714,
    317010, 350343, 384248]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [93943, 102995, 34387, 160674, 48459, 220081, 146, 107811, 525, 208660, 43851, 100782, 34591,
    10435, 253593, 43913, 69331, 195234, 140013, 53602, 112103, 27408, 177929, 44547, 270744,
    279266, 301774, 109989, 101622, 107007, 94161, 136383, 287325, 260797, 129995, 208241, 114898,
    43962, 49403, 288024, 127756, 40069, 26891, 109189, 128625, 42650, 43948, 299134, 107903,
    222564, 80130, 2329, 206355, 351906, 41055, 85085, 244112, 27157, 266449, 35881, 1767, 140100,
    36045, 301778, 112255, 123276, 126078, 177952, 95746, 71303, 29647, 187428, 96470, 44192,
    130781, 288194, 377899, 43242, 82683, 55216, 105151, 83840, 290101, 369276, 14666, 325258,
    85517, 262407, 152082, 5259, 148812, 86828, 368386, 417959, 178732]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, 8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [111277, 93943, 102995, 27036, 66917, 220081, 48459, 146, 27180, 42838, 43851, 64464, 104090,
    94449, 140013, 199633, 175781, 69331, 49109, 64158, 114908, 35161, 525, 39363, 101622, 158152,
    112176, 127756, 109189, 136383, 287325, 95225, 109989, 140334, 41055, 63083, 376001, 11125,
    270039, 129995, 36045, 301778, 266677, 96278, 28895, 125262, 127082, 170312, 137180, 40278,
    368566, 41146, 163241, 273505, 105151, 290101, 55427, 376148, 337809, 32792, 32873, 419662,
    51518, 89570]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, 8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [111277, 34387, 27036, 220081, 66917, 108343, 48459, 144, 100690, 121, 100782, 27180, 496,
    42838, 69339, 53602, 253593, 11281, 79298, 175781, 9993, 39363, 376001, 158152, 187047, 34960,
    11264, 35161, 42546, 27791, 94449, 136383, 287325, 28486, 12282, 128625, 101622, 299134,
    11072, 222564, 150567, 2329, 41055, 94161, 150273, 70014, 71517, 270039, 28675, 199784, 36045,
    49657, 140200, 13660, 28893, 45514, 170312, 40278, 40301, 179533, 15456, 163241, 69042, 55216,
    28639, 5596, 55427, 190590, 18178, 43353, 177887, 391191, 18325, 251042, 331836, 351167,
    223953, 313496, 88129, 176291, 21004, 32792, 289127, 173380]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, 8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [93943, 34387, 160674, 220081, 146, 199377, 496, 100690, 43851, 10435, 100782, 94449, 27180,
    195234, 94161, 53602, 253593, 125521, 11281, 42546, 44547, 43962, 177929, 10355, 266449,
    311041, 39363, 260797, 279266, 208241, 49657, 158152, 34960, 11264, 199357, 49403, 288024,
    127756, 209709, 26895, 136383, 28486, 128625, 42650, 1767, 150972, 140100, 43948, 299134,
    187047, 107895, 222564, 42787, 2329, 35321, 12895, 40069, 40297, 85085, 85536, 100807, 115777,
    11125, 71517, 261035, 36045, 376030, 301778, 266677, 140200, 180551, 2608, 13764, 253907,
    126078, 125262, 95746, 71303, 65005, 82159, 140635, 288194, 188363, 40278, 116946, 43242,
    368566, 82683, 55216, 35769, 14666, 47151, 252986, 262407, 5259, 190590, 331836, 86828,
    357966, 259594, 245333, 176291, 32792, 281518, 398898, 419662, 23612, 297366, 9548]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, 8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,8,7) (1,0,1) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,8,5) (1,0,1) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,8,5) (1,0,1) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,8,7) (1,0,1) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,8,3) (1,0,1) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,8,1) (1,0,1) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,8,1) (1,0,1) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,8,3) (1,0,1) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,8,3) (1,0,1) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,8,1) (1,0,1) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,8,1) (1,0,1) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,8,3) (1,0,1) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,8,7) (1,0,1) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,8,5) (1,0,1) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,8,5) (1,0,1) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,8,7) (1,0,1) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,8,-1) (1,0,1) R11.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,8,-3) (1,0,1) R11.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,8,-3) (1,0,1) R11.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,8,-1) (1,0,1) R11.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,4,-1) (1,0,1) R11.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,8,-5) (1,0,1) R11.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,8,-7) (1,0,1) R11.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,8,-7) (1,0,1) R11.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,8,-5) (1,0,1) R11.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,4,-3) (1,0,1) R11.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,8,-5) (1,0,1) R11.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,8,-7) (1,0,1) R11.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,8,-7) (1,0,1) R11.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,8,-5) (1,0,1) R11.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,4,-3) (1,0,1) R11.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,8,-1) (1,0,1) R11.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,8,-3) (1,0,1) R11.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,8,-3) (1,0,1) R11.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,8,-1) (1,0,1) R11.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,4,-1) (1,0,1) R11.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,8,-1) (1,0,1) R11.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,8,-3) (1,0,1) R11.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,8,-3) (1,0,1) R11.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,8,-1) (1,0,1) R11.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,4,-1) (1,0,1) R11.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,8,-5) (1,0,1) R11.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,8,-7) (1,0,1) R11.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,8,-7) (1,0,1) R11.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,8,-5) (1,0,1) R11.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,4,-3) (1,0,1) R11.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,8,-5) (1,0,1) R11.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,8,-7) (1,0,1) R11.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,8,-7) (1,0,1) R11.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,8,-5) (1,0,1) R11.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,4,-3) (1,0,1) R11.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,8,-1) (1,0,1) R11.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,8,-3) (1,0,1) R11.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,8,-3) (1,0,1) R11.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,8,-1) (1,0,1) R11.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,4,-1) (1,0,1) R11.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,8,7) (1,0,1) R11.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,8,5) (1,0,1) R11.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,8,5) (1,0,1) R11.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,8,7) (1,0,1) R11.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,4,3) (1,0,1) R11.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,8,3) (1,0,1) R11.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,8,1) (1,0,1) R11.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,8,1) (1,0,1) R11.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,8,3) (1,0,1) R11.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,4,1) (1,0,1) R11.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,8,3) (1,0,1) R11.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,8,1) (1,0,1) R11.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,8,1) (1,0,1) R11.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,8,3) (1,0,1) R11.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,4,1) (1,0,1) R11.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,8,7) (1,0,1) R11.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,8,5) (1,0,1) R11.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,8,5) (1,0,1) R11.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,8,7) (1,0,1) R11.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,4,3) (1,0,1) R11.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (5,3,3) (0,1,0) (1,0,1) R11.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (5,3,3) (0,1,0) (1,0,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo8.R11.PosY

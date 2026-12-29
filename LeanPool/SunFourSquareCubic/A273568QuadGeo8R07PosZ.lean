/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R07Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R07.PosZ
/-- Packed bitset 0 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask0 : Nat := sunMask% [
  "99bf55g12/bbbf7fbbbf7fffffffbfbf7799ff55f9bf55ddfff5ddff57fdff5g12/5ffbf55fdff759dffd7",
  "9bbffdfbbfdddfff55dfbf5599ff57fbbff799ff5f8a2f019b3ff1ffffffaa2f23aaaf3bffffffef2f279b",
  "ff11ca2f01ce6f45df7f57ff7f55ffffffef6f55fb2f0fceeffd8eff81fffffffa2f05cf6f45ff3f4fffff",
  "ffea2f239aff0f993f11dd7ff5ffffffbfffbbaa3f3bffffffaa2f6399ff91ea2f23cc6f45fc6f47g12/cc",
  "6f45ff2f81cc6f65ccffc5ee6ffffaff07af2f23af3f63fffffffb3f339c2f2fb8ff11f93ff1ffffffbaaf",
  "bbba6ffbffffffba2f3bfffffff93f11fc6f55fcef5ffd7ff5fffffffc7f55f92f11fe6f77bcffbfbb2ff5",
  "fa2f15bf2f1fbfff71b97f11ff2f33b82f1fa82f01993ff3ffffffbb3f37aa2f3bffffffee6f6799ff19c8",
  "af8fccefcfff6ff7fdffdfffffffcc6f55f9af01ccef65ccffc58a2ff5fe6f55cfafc98f3ff1a87f01ee2f",
  "33983fff993fb1f93fffffffffbbffbfbb3ffbffffffbb3fb799ff9bd93fd1df7fddddffdffdfff5ffffff",
  "ddffd5fffffffd7ff5fffffffb3ff5fb3f95ffffff9f3ff1997fd3ff7ff7d93f9f88af11993ff1ffffffaa",
  "2f63ba2f3bffffffee6f6fddff57c82f01cc6f45fffffffd7f5dffffffdd6f45f9ff01cc7f65acff819e2f",
  "f5fa2f078f2f01ffff4188ef89g12/8a2ff5db3ff5g12/ab2f3fffffffaa3ff7dbff15efbf05ce6fc5de6f",
  "47ff7f75ffffffee6f45ffafffffffff8eff858a2ffdfa6f15cfff058f3f458a6f45ff7f7f9a2f0fab2ff3",
  "bb3ff3ffffffbb3ffbee6fffffffffee6ff7fbfff3ea2ff3ff7ff7ff6fffff7fffffffffee7ff7fb2ff3ee",
  "fff7ffffffea2ff7faafffaf2ff3af3ff3aa6ff3ef2ff3ba2ffffe6ff5fb3ff1ffffffaa2f23g18/bbff1f",
  "ea2ff1eeff45ff7f57ff7f57ffffffee7ff5fbff89ee6f65afff81fffffffa2f05bf3f11af3fc1aa6f25ff",
  "7f77ba2faf8f2f439f3ff1ffffffaf2f63g12/af2ff39fffd9cf6f45ff7f4fdf6f47ff7ff5ffffffdf7f55",
  "ff2f43cfff658fffcd8f2ff5ffff45af3f418f3f41af6f43ff3f639f2f4f9f3f11bf3ff3ffffffbb7f33fb",
  "3f3bffffffbb3ff3bbff3fffffffff7f77df7f57fd7f57ffffffdd7f75f93f11df7ff59dff999bbff5fb3f",
  "15df3f31df3fd199ff13fb3f339d3f1f883f99bb3fffffffffee6f6faa2fbbg12/99ff59c93ff9cc6ffddc",
  "7f6fff7f5dffffffdf7f5dff3ff9cc6ffdbfff998a2ffffe2f0d8f2f09cfff4fea6f2bea2f2bfc6f4fd9bf",
  "9b99fffbffffffaaafabaaafbbg12/ddff9bc8af8bccefcfdfefcffdg11/cefcff9ffabccffef8cff8bcee",
  "fffffffff8faf8bafbfeb88ff8bfbbfbg151/982f01993ff1ffffffbb3f33ab2f3bffffffbb3f3399ff11c",
  "9ff05cc6f65dc6f47fd7f55ffffffcc6f45fb2f23ceeffd8fffa98a2ff5fa2ff5ffffff8f3f41af6f01eaf",
  "f23f93f1fdf6f6ddf3ff9ffffffbf6f6bbf2g11/6f6fffffffdfff69ff6f6g19/df6f6dffff6ddf6f6d9ff",
  "fed9f3ffdff2f6ddf2f699f3f69ff6f6dff6f6bffef6g145/afefebff7ff3ffffffbf7f73g12/af7f63bff",
  "f7fef6f63ef6f67ffff67ffff77ffffffff7f77ff6f63ef6f67afffe3afefffff6ff7ef6f6fff7f67af6f6",
  "3ff6f63bf7f6f882f03993ff3ffffffaa2f27g12/ae2f2399ff9bc82f01cc6f45df6f4ffdffddffffffcc6",
  "f55f9af8fcd6f65ffffffaaaffffe6f458f2f038f3f41ffffffea2ff3f82f0f99fffff9fff1fffffffafff",
  "3aafffbffffffaafff3ddfff5ccfff1ccfff5dffff7fdfff5ffffffccfff5f9fff1ccfff58cfff18afffdf",
  "efff78ffff19ffff188fff5eafffb9dg148/993f11b9bff9ffffffff3f33fb3f3bffffffbb3fbb99ff31ff",
  "3f3bfd7f57dd7f57fd7f55ffffffdd7f5dff3f51fdff759dff95df7ffffb3f959f3f19ffffff997f11fb7f",
  "3399ff1ff82ff79f3ff1fffffffaafebbf2f3bffffffbfffa399fff1d86f0ddc6f45dc6f47ff7f57ffffff",
  "dc6f75f92f11dc7f65ddffd59b2ffdfe2f079f2f019f3f41986f01fb2f23982f2ffffffff93ff1ffffffba",
  "3fabaa3fbfffffffaa3fa399ff99c83f91df7ff5dc7fc7fd7fd7ffffffcc7fd5f93f91ee7fe7fdff838aff",
  "f5ffffffff3fb3cfffc5ffffffea3fa3ffffff8a3f019b3ff5fffffffa3fa3aa3f3bffffffaaffa3ffffff",
  "ca3f41ce7f45de7f47ff7f55ffffffce7f45fb3f01cf7ff58eff919b3ff5feff45af3f23bf3fef9b7f11ef",
  "3f239a3f0fffffffb93ff1ffffffaa2f33aaaffbffffffaf6f33f9ff11c82f1fcc6ff5df6f77fd7f55ffff",
  "ffdc6f5ff92f11cc6f758fff919a2ff5fa2f558f2f119f3ff199ff99ef2f3fbf2f1ffa2ffffb3g10/a2f2f",
  "fa2f3ffffffffa2ffffbff1ffffffffe6f4ffe6fffff7fdg14/b2f0ffe6f6fffff8ffe2ffffa2f0fff3f2f",
  "fffffffeef4ffa2f2ffb3f1f88efc9993ff1ffffffea2f63ab2f7fffffffaa2f6399ffd1cc7f65cc6f45dc",
  "6f4ffd7f57ffffffcc6f45ffffffcc6f7d8cffc19b3ff5feafc5ffffff8f3f41aa6f63fa6f63fa2f5f993f",
  "11bb3ff3ffffffbbbf3bg13/b3f3399ff15fb3f33ddffdffffffffd7f55ffffffddff55f9bf99dd7ff5fdf",
  "ff19b3ffffb3ff79f7f11ffffff99ff11fb3f33f93f5f"]

/-- Packed bitset 1 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask1 : Nat := sunMask% [
  "99bf55g12/bbbf7fbbbf7fffffffbfbf7799ff55d9bf55ddfff5ddff57fdff55fffffffdfff5ffbf55fdff",
  "759dffd59bbff5fbbfdddfff559fbf5599ff55fbbff799bf5f8a2f019b3ff1ffffffaa2f23aa2f3bffffff",
  "af2f239bff11ca2f01ce6f45df7f57ff7f55ffffffce6f45fb2f0fceeffd8eff81fffffffa2f05cf6f45ff",
  "3f4fffffffea2f239aff0f993f11dd7ff5ffffffbbffbbaa2f3bffffffaa2f2399ff11ea2f23cc6f45fc6f",
  "47g12/cc6f45ff2f01cc6f65ccffc5ee6ffffaff05af2f23af3f63fffffffb3f33982f0fb8ff11b93ff1ff",
  "ffffbaafbbba2ffbffffffba2f33fffffff93f11fc6f55fc6f5ffd7ff5fffffffc6f55f92f11fe6f77bcff",
  "9fba2ff5fa2f15bf2f1fbfff51b86f11ff2f33b82f1f882f01993ff1ffffffbb3f33aa2f3bffffffee6f67",
  "99ff11c8af8fccefcddf6ff7fdffdfffffffcc6f45f92f01cc6f65ccffc58a2ff5fe6f458faf898f3ff188",
  "6f01ea2f33982fff993f91f93fffffffffbbffbfbb3fbbffffffbb3fb399ff99d93f91dd7fd5dd7fdffdff",
  "d5ffffffdd7fd5fffffffd7ff5fffffffb3ff5fb3f95ffffff9f3fd1997f91ff7ff7993f9f882f01993ff1",
  "ffffffaa2f23aa2f3bffffffee6f6fddff55c82f01cc6f45fffffffd7f55ffffffcc6f45f9ff01cc6f658c",
  "ff818a2ff5fa2f058f2f01ffff4188ef89g12/8a2ff59b3ff5g12/aa2f3fffffffaa2ff79bff15cf2f05ce",
  "6f45de6f47ff7f55ffffffce6f45ffafffffffff8eff858a2ff5fa2f158fff058f3f458a6f05ff7f7f9a2f",
  "0faa2ff3bb3ff3ffffffbb3ff3ee6fffffffffee6ff7fbfff3ea2ff3ff7ff7fe6ff7ff7ff7ffffffee6ff7",
  "fb2ff3eefff7ffffffaa2ff7faafffaf2ff3af3ff3aa6ff3ef2ff3ba2fffee6ff5fb3ff1ffffffaa2f23g1",
  "8/bbff1fea2ff1eeff45ff7f57ff7f55ffffffee6ff5fbff89ee6f65afff81fffffffa2f05bf3f11af3f41",
  "aa6f01ff7f77ba2f0f8f2f419f3ff1ffffffaf2f63g12/af2ff39fffd9cf6f45ff6f4fdf6f47ff7ff5ffff",
  "ffdf7f55ff2f41cfff658fffc98f2ff5ffff458f2f418f3f418f6f41ff2f639f2f4f9f3f11bf3ff3ffffff",
  "bb3f33fb3f3bffffffbb3ff3bbff3fffffffff7f77df7f57fd7f55ffffffdd7f55f93f11dd7ff59dff999b",
  "3ff5fb3f159f3f119f3f5199ff11fb3f33993f1f882f09bb3fffffffffee6f6faa2f3bg12/99ff19c82ff9",
  "cc6ffddc6f4ffd7f5dffffffdd7f5dff3ff9cc6ffd9fff998a2ffffa2f0d8f2f09cf7f4daa6f2bea2f2bfc",
  "6f4f99bf9b99fffbffffffaaafabaaafbbg12/99ff9bc8af8bccefcfdfefcffdg11/cefcff9ff8bccefef8",
  "cff8bceefffffffff8faf8bafbfeb88ef8bfbbfbbg150/882f01993ff1ffffffbb3f33aa2f3bffffffbb3f",
  "3399ff11c8ff01cc6f45dc6f47fd7f55ffffffcc6f45fb2f23cceffd8fff898a2ff5fa2ff5ffffff8f3f41",
  "8f6f01eaff23f93f1fdf6f6d9f3ff9ffffffbf2f6bbf2g11/6f6fffffffdfff69ff6f6g19/df6f6dffff69",
  "df6f6d9fffe99f2ffdff2f6d9f2f699f3f69ff6f69ff2f6bff6f6g145/afefebff7ff3ffffffbf7f73g12/",
  "af6f63bfff7fef6f63ef6f67ffff67ffff77ffffffff7f77ff6f63ef6f67afffe3afefffff6ff7af6f6fff",
  "7f67af6f63ff6f63bf6f6f882f01993ff1ffffffaa2f23g12/aa2f2399ff99c82f01cc6f45df6f4ffdffdd",
  "ffffffcc6f45f9af8fcc6f65ffffff8aaffdfe6f458f2f018f3f41ffffffea2ff3f82f0f88fffff9fff1ff",
  "fffffafff3aafffbffffffaafff3ddfff5c8fff1ccfff5dffff7fdfff5ffffffccfff5f9fff1ccfff58cff",
  "f18afffdfafff78ffff18ffff188fff1eafffb99g148/993f1199bff9ffffffff3f33fb3f3bffffffbb3f3",
  "399ff11ff3f33fd7f55dd7f57fd7f55ffffffdd7f55ff3f11fdff759dff91df7ffffb3f159f3f11ffffff9",
  "97f11fb3f3399ff1ff82ff19f3ff1fffffffaafabbf2f3bffffffbfff2399fff1d82f01dc6f45dc6f47fd7",
  "f55ffffffdc6f45f92f01dc6f65ddffd59a2ff5fa2f059f2f019f3f41986f01fa2f23982f0ffffffff93ff",
  "1ffffffaa3fa3aa3fbfffffffaa3fa399ff91c83f81df7ff5dc7fc7fd7fd5ffffffcc7fc5f93f91ee7fe7f",
  "cff818afff5ffffffbf3fb3cfffc5ffffffea3fa3ffffff8a3f019b3ff1fffffffa3f23aa3f3bffffffaaf",
  "f23ffffffca3f01ce7f45de7f47ff7f55ffffffce7f45fb3f01cf7ff58eff819b3ff5fe7f45af3f23af3f6",
  "f9b7f11ef3f239a3f0fffffff993ff1ffffffaa2f33aaaffbffffffaf2f33f9ff11c82f1fcc6ff5dc6f57f",
  "d7f55ffffffcc6f5ff92f11cc6f758fff918a2ff5fa2f158f2f119f3ff199ff99ef2f3f9f2f1ffa2ffffb3",
  "g10/a2f2ffa2f3ffffffffa2ffffbff1ffffffffe6f4ffe6fffff7f5g14/b2f0ffe6f6fffff8ffa2ffffa2",
  "f0fff2f2ffffffffe6f4ffa2f2ffb3f1f88afc9993ff1ffffffaa2f63aa2f7fffffffaa2f6399ff51cc6f4",
  "5cc6f45dc6f4ffd7f55ffffffcc6f45ffffffcc6f658cffc19b3ff5fa2f45ffffff8f3f41aa6f63fa2f63f",
  "82f5f993f11bb3ff3ffffffbb3f33g13/b3f3399ff11fb3f33ddffdffffffffd7f55ffffffddff55f9bf99",
  "dd7f759dfff19b3ffffb3ff59f3f11ffffff99ff11fb3f33f93f1f"]

/-- Packed bitset 2 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask2 : Nat := sunMask% [
  "g50/bffffdfffffdg24/bf7g23/dfffff5g11/7fffbg179/7g23/6ffffcfffffc6g16/eefffffag10/cfff",
  "ffeg30/3g16/dg17/eeg23/bffffefffffeeg47/efffbfafffbg13/ag13/bf9dbfffffffffbf3ffffe7g23",
  "/afafdeffcfffeg15/ee6fffffefefffffffccffcfcfffffffefdfdfffff8fffffef7fafee3fbfffffffff",
  "bfbg13/bfffffff7g23/3fdg57/bf9fffffff9ffffffd7fffff7g159/dfbg17/6g27/defffffe6g16/eeff",
  "fffafffffffff9fffffdg11/dfffffbfffffdf6fffff7g17/bg16/e6g35/eg16/e7g22/effffffbfffff2g",
  "10/e6fffff2g64/eff6g41/eg17/5ffffffffeff6fffff7fffffffffbfffbfbfffffffffbfag29/efcffff",
  "fffffeg23/afffffffffag15/efffffdfefffffefefffffbfeg25/bf7g59/7f7fffbfbfffffff9dffbffff",
  "fffffbf1fdf7g17/3f7g11/bfbg17/eeg28/dcg46/dfffffffff8f9fff1fcfffffeeffefeeff3g11/bg13/",
  "aeafffeeeg23/efeg35/efffffff8fff8fceg10/9fff9fafffffccffefffbfbg175/eg33/6g19/efff7fff",
  "ffeg43/efff6g13/dg11/bf7g75/9g23/9g13/7g303/9dbg43/9fdfffdfdg25/bfbg23/dfffffff9g13/bg",
  "63/ddffffdg18/eg16/9fffffdg11/dg11/dcg166/bg43/3fbfffff5fddg24/bf7fffffff9fff9fdffffff",
  "fbf9f9fff1fffffffdd7f3fff7g37/7g23/efdcff5ffeg17/effffffff7fffffffdfffffdfffffffff7fdf",
  "ffdg17/6g25/befffffeg52/eeffffffbfbffffffffdff8g15/bfbfeg13/bfbfffffffffbfbg15/3ffffe7",
  "f7g21/7fcg27/7f6fffff2ffffffffeffdg15/3f3g43/bg36/eg26/7fffbf3fffffffbg13/bf7g13/dfffb",
  "fffbf3fffffffffbg23/6g35/6g23/ag23/bfffff3g11/efffff2g15/ddg44/effcffcffcg16/eeefeg13/",
  "cfffcg19/effffffeeg23/bg41/3fbg65/dg11/bfff3fbfffffff"]

/-- Packed bitset 3 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask3 : Nat := sunMask% [
  "g50/bg10/dg68/7fffbg179/7g34/ceg34/efffffeg30/3g16/dg17/eg24/bg10/eg54/bfffbg13/bg13/b",
  "f9g11/bf3fffff7g23/efffdfffcg27/efeg13/dfffffffefdfdfffff8fffffefffafff3fbg11/bg21/7g2",
  "3/bg59/bfbg21/7g179/6g34/eg66/efffff7g34/e6g76/effffffbfffff2g11/efffff2g67/eg41/eg26/",
  "eff6g31/bg31/efdfffffffffeg23/efffffffffbg15/efffffdfffffffefefffffffeg27/7g75/dg17/df",
  "7g17/7g13/bfbg17/eeg76/dfffffffff8f9fff1fefffffeeffefffff3g11/bg13/aebfffeeg62/effffff",
  "f8fff8fceg10/9fff9faffffffcffffffffbg209/eg29/eg43/efff6g25/bf7g99/bg13/7g779/bfbfffff",
  "ffddg26/7fffffff9fff9fdfffffffbf9f9fff1fffffffddff7fff7g37/7g25/dffffffeg26/7fffffffdf",
  "ffffdfffffffff7g23/6g25/beg98/bg17/bg32/eg26/dg35/eg11/dg131/7fffffffbg13/bf7g17/bfffb",
  "f3g33/eg59/eg64/dg53/cg38/cg26/eg134/dg15/7fffffffff"]

/-- Packed bitset 4 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask4 : Nat := sunMask% [
  "g50/bffffdg78/bg203/eg10/eg24/eg10/cfffffeg47/dg17/eeg23/bffffeg54/efffbfafffbg13/ag13",
  "/bf9g47/dfffcg19/efffffffefeg21/efdfffffff8g11/eg13/bg15/bg31/bg59/bf9fffffff9g173/dg1",
  "9/eg53/efffffefffffffff9fffffdg11/dfffffbg48/eeg52/eg23/effffffbg23/ag67/eg59/dg43/bfe",
  "g29/efeg33/efffffffffbg15/efffffdfeg41/bg77/bg13/bfbg21/bg15/bg17/eeg29/eg56/ag19/eeg1",
  "4/bg13/bfaffffeeg25/eg35/efffffff9fffffdeg10/9fffbfbg191/eg33/eg29/eg43/eg17/dg11/bg41",
  "9/9dg44/bfffffffdg51/dg21/bg63/ddffffdg35/9fffffdg11/dg223/bfbfffffffddg34/bfffffdffff",
  "fffbf9f9fff9g77/efddfffffeg17/eg16/dfffffdg11/dfffdg43/bffffffeg52/eeg17/dg18/bfbfeg48",
  "/eg26/eg29/efffffeg165/bg59/eg59/eg23/bfffffbg17/eg61/efffffeg19/efefeg37/eg73/bg93/"]

/-- Packed bitset 5 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask5 : Nat := sunMask% [
  "g50/bg61/dg17/7fffbg179/7g34/cg35/cfffffeg30/7g16/dg17/eeg23/bg59/efffbfafffbg13/ag13/",
  "bf9fbfffffffffbf3fffff7g27/dfffcg27/efefffffffcfffcfffffffffefdfdfffff8fffffefffafff7g",
  "11/bfbg13/bfffffff7g23/3g61/9fffffffbfffffff7fffff7g161/bg17/6g69/bg37/7g34/e6g76/efff",
  "fffbfffff2g11/6fffff2g67/eg41/eg17/7ffffffffeff6g31/bfbg29/efcg33/efffffffffag15/effff",
  "fdfefffffefeg33/bf7g75/9dffbfffffffffbf1fdf7g17/3g13/bfbg17/eeg28/dg47/dfffffffff8f9ff",
  "f5fffffffefffeg17/bg13/bfafffffeg23/efeg43/9fff8fdg11/9fff9fbg191/eg33/eg29/eg43/eg17/",
  "dg11/bf7g75/9g23/bg13/7g495/dfffffdg35/9fffffdg11/dg11/ddg210/3fbfffffffddg26/7fffffff",
  "9fff9fdfffffffbf9f9fff1fffffffdd7f3fff7g61/efdfffdffeg26/7fffffffdfffffdfffffffff7g49/",
  "beg77/dff8g15/bfbfeg13/bg34/eff7g23/cg35/6g11/dg131/7g21/bf7g17/bfffbg35/eg59/eg41/eg6",
  "7/efffffeg41/cg51/bg41/3fbg65/dg11/bg13/"]

/-- Packed bitset 6 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask6 : Nat := sunMask% [
  "fbbffdg13/bg30/bfdg11/7g21/bffdfffffdg13/bffddffffffffbf5dffff7g11/5g150/9g17/bfe3ffbf",
  "ffffffeeff7g14/6ff7fc6ff7g20/bff1fe7ff7fefffffefffffffff7ffffffff7ffbg13/cg11/9bff9g13",
  "/b7g11/7f7ffffffffb3f97ff7ff7fdff5g20/bff33ff7ff7ffffffbffff7ff3f15bf3fffbfff77g16/7ff",
  "fbfbb9fbffbffffffbf3ff7bf3fbbffffffff6fefffffffcfaf9fffefeg29/cfefefefcfffc79fffffff6f",
  "d7dfbfff8f3fffefffafffffffdfffffffffb9g12/bfffffff3g11/7ff7ffffffff3fd3g37/d7ff5g11/5f",
  "f3f97ffffffbf3ff3fdfff3g157/bfffffbbg16/b2fffffffffeefff7ffffffefbff7ff7g45/bafffffa6f",
  "f7ffffffeffff7eefff7g19/bbffbg13/e6fffffffffeeeg17/7ff7ff6g23/eff3eeg10/eafffffeefffff",
  "2ffffffff3efeff3fffffffeg52/effff7ffffe7fffff7g22/efffffffefffeg17/7fefffe7feff6ffffff",
  "ffeffefffbffbfffffdffffffbfbffbg28/dg11/dg21/bfdffffffdbffffdbffffdffffffbfffdfffffd9f",
  "ffffbg10/dg19/bb7ff3ff3f3g27/7ff7df7f57g19/dbf99fffff59fff999bfffffb3ff5df7fffdfffddg1",
  "9/bffb9bbg16/eeg22/dbg10/dcff6g24/9effffdbfffbb8afffffeff8d9fff1fefff6feeffeffffffffcf",
  "fffffbfbbg12/aabg27/cfffdg32/9ffbbfcffef9fff9bceg10/9fff9fafbfebfcg184/affffbg10/77g17",
  "/7ffff67g22/63eg11/dg10/7ffffffcfffcg24/ddffffbffffffbf7ffbff6g11/7fffffffffdffffbff6g",
  "35/effd9ffffd9ffffdff6ffdffffff9ffffbffeffdg758/3fbg21/7ffffffff7dd7f57g20/bf5ffdfff79",
  "fff97dfffffff3f979fff1fffffffddff7fffffffddff5g29/7g11/efffffffdfffdfffffe7dcff4g20/df",
  "f57fcfffddfffdfdffffdfeff77g11/7g12/ddff7g19/befffbffffbg30/7ffffc7g22/bfeeffe7ffff839",
  "ffff7g10/bg31/dffffdfffffffefffffeg22/cfffdfffffffdeg26/cfefffffcfffdddffffdg16/eg14/e",
  "ffcffffffffbbffbffffffafbg15/efeg46/9af99ecefff8fff9b9afffffaafddffffff9fbff9dfffb9g10",
  "/dffffffffbg11/bfffffb6g11/eg17/7fffff7g23/efffff7g17/7g34/bfff9fdg11/abffffbff7g21/7g",
  "10/c7g28/efffffeffc9fbffffffbfcdffffffff3f6bfeffebfffffffeff5ffffffdg32/7g11/7ff7g34/d",
  "dfffffdfffffdg14/7fdg12/dg10/df"]

/-- Packed bitset 7 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask7 : Nat := sunMask% [
  "ffbg47/bg13/7g21/bg25/dg17/7g182/e7g34/ceg23/bfffff7ffffefffffeg47/dg42/bg59/bfffbfbff",
  "fbg27/bf9fbfffffffffbf3fffff7g23/afbfffffeg29/cg23/dfdfbfff8f7fffefffag17/bg107/9g183/",
  "bg17/6g23/bg69/efffffeeg24/bg16/e6g76/eg12/ag11/eg10/eg92/efffffffefffeg19/effffffeff6",
  "ffffffffeffeg19/bg33/dg11/dg23/dfffffffbg17/bfffdg45/7g67/dfffffffdfffffdg11/df7g33/bg",
  "83/eg11/cefffffeff8f9fff1fefffffeeffeffffffffeffffffbfbg13/aebg75/9fff9fceg10/9fff9faf",
  "fffffcg262/dg59/bf7fffff6g69/bg23/bfffffffeg761/7g33/ddffdg21/bf5fffffff9fff9fdfffffff",
  "bf9f9fff1fffffffddff7g11/7g29/7g31/dcff5g23/5fffffffdfffffdffffffeff7g49/beg44/dg23/bf",
  "efffeg23/bg44/efffffeg26/dg35/cg11/dg38/effefffffffffbg77/bfbfefffffaffffffefffffebfff",
  "ffffffbfffffffffbg39/6g35/7g23/efffff7g58/dg12/bg40/cg38/cg11/cfffffffff7ffffeg11/eff7",
  "g89/dg29/dg25/"]

/-- Packed bitset 8 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask8 : Nat := sunMask% [
  "fbg50/dg11/7g47/dg17/7g11/dg206/dg107/bg23/bg11/dff7g20/bff7g23/5fbfffffbg21/7g19/bg95",
  "/dfffff9fffffeg11/dfffffffffbg86/dg20/9g278/eg16/effffffeg208/eg39/efffffffefffeg19/ef",
  "fffffeffeffffffffeffeg53/dg35/dfffffffbg17/bfffdg53/7g35/7g31/dfffdg13/dfffffdg71/dbg1",
  "0/dg29/eg11/cefffffeff8f9fff1fefffffeeffeffffffffeffffffffbg13/ag29/eg39/bfffffef9fff9",
  "fcg11/9fff9fag191/bg63/7g73/bg101/bg803/ddff5g23/5fffffff9fff9fdfffffffff9f9fff1ffffff",
  "fddff7fffffffddff5g29/7g29/efddff5g20/dff5fffffffdfffffdffffffeg28/ddg23/effffffffbg59",
  "/bfeeffefffffffdg15/bg44/efffffeg26/dg47/dg41/cg89/bfeeffffafffbffefffffeg10/bg48/bg14",
  "6/7g71/cg11/cg29/5g89/dg29/dg23/df"]

/-- Packed bitset 9 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask9 : Nat := sunMask% [
  "g52/dg11/7g47/dg17/7g218/c6g34/efffffeg47/dg106/bfffffbg27/bf9g11/bf7fffff7g31/eg29/cf",
  "ffffffcfffcfdfffffffefdfdfffff8fffffefffeg17/bg13/bfffffff7g23/7g61/9fffffffbg193/6g14",
  "2/e6g76/eg12/6g11/eg73/eg29/eg11/eg17/7ffffffffeff6g31/bg33/dg11/dg23/dfffffffbg17/bff",
  "fdg43/bf7g67/dfffffff9fffbg13/df7g31/bfbg18/eg76/ceffffffff8f9fff1fffffffefffeg17/bg13",
  "/ag77/9fff9fcg11/9fff9fag191/eg63/eg13/dg47/dg11/bf7g75/9g13/efffffffffbfffffffeg761/7",
  "g23/7fffffffffddffdg23/5fffffff9fff9fdfffffffff9f9fff1fffffffddff7g41/7g29/effeg26/5ff",
  "fffffdfffffdfffffffff7g49/bg81/8g17/bg44/efffffeg26/dg35/cg11/dg61/ag69/dfffffff8fffdg",
  "11/dg13/dfffbg39/eg59/eg107/7g11/7g37/cg11/dg17/eg63/7g67/dg25/"]

/-- Packed bitset 10 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask10 : Nat := sunMask% [
  "g19/bg44/7g24/dg19/bffdg11/7fffff7g11/5g150/bg17/bg37/dfff7g23/dg35/bg82/dg47/dg36/bg1",
  "2/bffff7g24/eg65/dfffff8fffffeg21/bbg101/5ffff9fffffffbffff3fffff3g197/7ffffffeffff7g4",
  "9/efffffeg10/effff7eefff7g209/7g11/7g22/efffffffefffeg19/effff7feff6ffffffffeffeg89/df",
  "ffffffbfffffbg11/bfffdfffffdg37/bbfff3g36/dg24/dfffdffffff9ffffb9bfffffbffffdg10/dg19/",
  "bffbg43/dbg10/deff6g35/bf8efffffeff8f9fff1fffffffeeffeffffffffcffffffffbg13/ag29/cg47/",
  "9fff9bcg11/9fff9faffffbg202/77g60/dg17/dfffdg37/bffffbg72/9ffffd9ffffdg12/bffffbfffffd",
  "g792/ddff57g22/5fffffff9fff97dg11/9fff1fffffffddff7fffffffddff5g29/7g11/eg17/efdcff5g2",
  "0/dff5fffffffdg28/7g12/ddff7g19/bffffbg40/e7g34/839ffff7g10/bg44/efffffeg35/eg26/cg11/",
  "dg41/cg19/ag69/ddffffff8fffdbfafffffeffdfffffff9ffffbdfffb9g10/dg20/bg129/bg94/cdg10/c",
  "g11/7bg16/5g54/7g34/dg12/dg16/dg23/df"]

/-- Packed bitset 11 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask11 : Nat := sunMask% [
  "ffff7g13/bfff7fffff7g23/7fddffffdg27/7fffffffdfffffdg15/7fffffffdg18/e6f6fff7g10/e6f6f",
  "ffff7fffffffffefefffffffff6f2ffeff7g27/efeffffffffeg12/eg35/7f3g21/7f7ffffffffeeffffdf",
  "fbfff6f6ffcfffffcffeg21/efeffffffffdffeffe6fffffff7g11/eg26/dg17/eeg11/eg16/eeg40/cfff",
  "fbfefffffefffbfefffbg13/eg13/af9f7fffffffffbf7fffff7g13/efffffbfffffffcfeg21/efefffffe",
  "fefffffffcfffefffffffffefffdfffff8fffffef7fffef6g11/7g15/bfffffff7fffffffffbfffbfffffb",
  "fff7fffff7g55/bfffffff9g41/bfff7fffff7g14/dffffffff7g35/7ffffffffdffffdfffffffff3fffff",
  "3fffffffdg23/df7g17/6f7g17/7fffff2fdfefffdfffeg15/6f6fffefffffffffdfffbf9g11/dfffff9ff",
  "f7fdfffffff7g11/7fffbf7g16/e6fffffffffeeeg63/eeefffffffffbf6fffbfffffee6fffef6g28/effe",
  "g23/7ffffffffeff7g29/eg11/eg17/7ffffffffeg24/7fffffffffbfef6g13/afeg11/6f6g11/eg17/7ff",
  "fef6fffffffefffffafffffffff6fffff7fefff6fefefffff7g11/7g15/bg27/7fffffffff7g43/bg11/3f",
  "ff7g17/7g10/effffbg17/eeg28/ccg26/7g29/3fffff7fffffffefffffeeg14/bfbg19/eg25/afffffffd",
  "g19/eg15/dfffffdfefffffffff9fefafbfffefdg163/6f2fdf7fffffffffbfff7g23/3fffff6fefefffdf",
  "ffeg17/6fffefeg13/cf6g15/8fffefffefffeg19/7fffffffffbf7f7g29/7fff7f7g23/7g13/dfffffff7",
  "fffffff7fff7f7fbfffffff7fffff7g155/efffff7g41/6fffff7g23/7g29/eg17/6fffff6g13/bfff7g29",
  "/efbfffffbfffefbfff6g29/eg47/7g16/dg28/bg17/ddffffdg35/dfffff9g11/dg11/ddg162/7f3ffdg1",
  "4/7g23/3fff7f3fffffffddg26/7g11/bfff7fffffffbf9fff3fffffffdd7fffff7g10/effff9g12/effeg",
  "17/bg11/2fdcfffffeffeg14/eff7fffff7fffffffdfffffdfffffffff3fdfffafffff6g37/bfffffeeg17",
  "/dffbfffffbg25/eeg20/afaeg14/bfefffeg20/e7f6fff7g10/effffee7f7fffffffeeg12/7f6feg23/ef",
  "7f6fffff6fffffffceffffdfffffffff6fff7f6fffffeg39/ef7g15/efffffff3fffefbfffeg29/ef7g21/",
  "ef7g32/eg23/eef7ffffffffeefffffffbg14/eg24/efeg11/effeffffffffafffff2ffffffffeeffffeeg",
  "11/efeg31/efefeg11/eg11/eg13/efefeg13/efffef9g17/cfffefffefffffeg13/bfbg11/bg21/bfffff",
  "bfffffbfddg41/dffff9g11/dg11/ddg16/"]

/-- Packed bitset 12 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask12 : Nat := sunMask% [
  "g55/dg185/eg107/eg24/eg10/dfffffeg47/dg17/eeg28/eeg53/efffffeg17/eg15/dg47/dfeg21/efff",
  "ffffefefffffffdg13/efffffffffcg11/eg123/bg143/bfffffbg31/dg19/eg37/eg15/efefffefffffff",
  "ffdg17/dg54/eeg76/eg12/eg17/eg28/eg144/eg43/eg21/eg25/efffffffeg135/bg55/eg30/eg56/bg1",
  "9/eeg36/eg69/dfffffdg11/dfffbg257/eg43/eg107/dg486/dg46/ddffffdg35/dfffffdg11/dg233/dd",
  "g50/bfffffbg86/effeg14/eg32/bfdfffbg50/eg52/eeg38/bfeg48/eg56/efffffeffffffffeg14/eg23",
  "6/eg24/eg16/eg29/eeg87/efeg21/dg17/cg77/dg42/dffffdg11/dg29/"]

/-- Packed bitset 13 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask13 : Nat := sunMask% [
  "g88/7g152/eg72/7g34/cg24/eg10/dfffffeg47/dg17/eeg29/eg53/efffffefffbg27/bf9g11/bf7ffff",
  "f7g27/dfeg29/efefffffffcfffefffffffffefffffffff8fffffef7g33/bfffffff7g23/7g61/bfffffff",
  "bg336/e6g76/eg12/eg10/e6g73/7g41/eg26/eg34/bg31/6feg11/eg21/efefffffffeg15/efffffffeff",
  "fffefeg33/bg37/7g43/bg11/3g37/bg18/eg28/dg57/bg13/eg21/bg21/eg69/dfffffdg15/bfbfffffdg",
  "249/eg73/bf7g35/7f7g37/dg15/7fffffffbg363/bg218/dg210/7fbfffffffddg26/7g11/bg11/bfffff",
  "bfffffffdd7g34/eg32/efdffffffeffeg23/7fffffffdg15/7g49/bffffffeg74/afeeg14/bfeg42/efff",
  "ffe7f7g21/7feg35/6g23/6g119/7g23/7g56/eeg34/eg24/eg16/eg23/eeg67/eg47/eg19/eg29/bg11/b",
  "g35/dg42/dffffdg23/ddg16/"]

/-- Packed bitset 14 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask14 : Nat := sunMask% [
  "g60/dg35/dfffffdg96/eg41/eg107/effeg21/efeg14/eeg19/eg26/dg18/eg28/eeg53/efffffeg17/eg",
  "13/efdg71/efffffffefefffffffdg23/cg11/efeg129/dg120/dffffdg67/eg29/efffffffeg15/efeg87",
  "/eg75/eeeg11/eg15/eg30/eg146/eg41/eg23/eg23/efffffffefffeg217/eeg76/eeg36/eg33/dg19/eg",
  "15/dfffffffeg13/ag225/eg29/efeg31/efffefffffffeg107/dg193/eg107/eg23/eg65/eg29/eg64/dg",
  "287/dg52/ddg56/bg26/effffdg12/effeg38/effeg14/eg38/afffffeg97/eg39/bfeg24/effeg19/eg29",
  "/eg27/efffffefffffffdeffffdg15/efffffeg75/eg29/eg58/eg59/eg24/efeg14/eg14/ag14/eeg11/e",
  "g75/efeg21/dg17/cg13/eg106/dffffdg41/"]

/-- Packed bitset 15 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask15 : Nat := sunMask% [
  "g96/dg66/eg32/bg44/eg48/7g23/7g16/dg17/cg24/eg10/dffffff6g46/dg17/eeg11/eg17/eg53/efff",
  "ffeg33/df7g11/7g19/efffffbg39/efefffffffcfffeg19/cg69/bg65/bg59/7g14/dg58/dfffffffff7f",
  "ffffbg33/7g17/6f7g17/7fffffafffefffffffeg35/bg23/7g21/7g22/e6g76/eeg11/eg46/eg26/7g11/",
  "7g41/eg51/7g41/6feg11/eg21/efefffffffefffffefffffffffefffffffefffeg21/7g53/7g43/bg11/3",
  "g85/eg57/3g57/eg25/bg43/dfffffffeg13/ag171/7f7g41/3fffffffffeg29/efeg13/cfeg15/cfffeg2",
  "7/7g11/7g35/7f7g37/dfffffff7g365/efbfffffbfffefbfff6g29/eg347/7ffffdg38/bfff7fbfffffff",
  "ddg38/bfff7g13/bg44/eg32/6ffffffffeffeg23/7fffffffdg15/3fffffefffff6g43/eg21/bg53/bfeg",
  "15/bfeg25/7f7fff7g10/effffee7fffffffffeg13/7g37/6fffffffceffffdfffffffff6fffffefffffeg",
  "75/eg29/ef7g23/7g56/eef7fffffffffefffffffbg14/eg24/efeg11/eg11/afffffag61/efffeg11/eg1",
  "1/eg35/efdg17/cfffeg59/bfffffbg50/dffffdg41/"]

/-- Packed bitset 16 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask16 : Nat := sunMask% [
  "ffff5g13/bg33/d5dffffdffff57g22/5fffffff9fffdg11/ddfffff7dfffdddfff5fffffff9fffffff7f9",
  "3ff7ff3fffffffe7ff7g14/efafffff93ff6f83g10/d7g20/6g10/efff3ffffffffefa7ff6fe7ff7fcg14/",
  "efffffffff9g37/dfff9ffffffff6ffdfcg24/eg10/cfffdfe6g11/6ffbfffffbg18/bfff99fdfffbg28/b",
  "bfffffffdfffdffffddffffdg20/dffdfffffffbfffbfbffffdffff9dffffffbffffdg12/bdffffbfff339",
  "f7ff3ffffffbf7ff7ef7f7g11/efbfff9fffffffffefcg29/cfffffffcfffc7ffffffffeff7ffffdb8f7ff",
  "3ef7f47ffffffbfffffbf7fb3g20/7g13/bfbfff9fff7fffffffffdg43/7ff5ffff95ffffffbf7ff3df7fd",
  "7g302/7ff3ff7ff3ffffffff7ffffe6fffffffffeg10/3g38/6g15/ee6g11/6ffffffff7ee6g10/effffff",
  "fff7fffff7fffffffefff7g22/7ffefff7ffff6ffffff7g22/eg11/e7g23/7feff6ffffffffeg15/3fffff",
  "fbf7ff7g12/efefffffffdfcf6fc7ff7fcfdfffc7g20/6fcfffffff8fffdf8f6ff7ffffefff7fc38fffc3e",
  "fefe7ffffff9fffff9f7ffdbf7fffffffffbf7ff7g32/7fffdffff7g30/9dfffb9g13/7ff9fffff5g12/9d",
  "ffffdfff9bbf7g16/e7g15/bfffd9ddfff9cf6ffdg26/7fffffffffbfffd9ce7fffffef9dffff99ffffffe",
  "e6g10/cffffdfff9bfffffbffffffag27/9bdfffdfcfefcg37/9fff9bcfeg11/ef8bafffebcfffcg157/9f",
  "7f1f9g17/ef6f7fffffffbfffbfbfff1g17/6g21/6feg13/8f6g15/8f7fcg27/7ff9ffffffbf7g17/efeff",
  "fffffdfffe9ff6f6g37/9fffed9f7ffdffef6dffffffbfff6fff6f7dg444/bg10/3g24/bffffbffffffdff",
  "ff7dfffffdffff7g19/dg10/dffff7bg10/7fffff3fffff3ddfff7ffffff9dg150/7f37fffffdg14/7f7g1",
  "1/bfffff37ff7fffffffffddff57g20/7f5fffffffdfff97df7fffffff95ffff9dffffffdd7f55ffffffdd",
  "fffffffff7bffff3fffffffeffffffff7fffffffbfffabbffff9dcffcddfff6dfeffeg20/dff5fffffffdf",
  "ffd5bfffffffff97ffffc59fff65g12/9dg22/bf7fffee7g15/bdff9fffffffdffffdfeffeg20/d7fdffff",
  "ffffdff8b8efffdffffffff7fbbefffedg18/df7fffff7g10/effffeeg14/efffffffce7fcg33/7f4fffff",
  "ffcfffdfdf7fffffff4fff7fefffffefff7f5ffffffffeg10/bdfff9ffffffag35/cfeffdg25/defdfffff",
  "ff8fffdbfeefffffefddffffff9ffff9ddffdfffffffbg24/efffffeeg11/eg47/eg16/eefffffeg16/eeg",
  "15/dfffd9ff7g27/affffbbfffd1ef7fefffffefdfff4g35/c1bf7fffffffcdffffff8f7f41efffeg13/9f",
  "ff9bff7fffffffffbg21/bfbdff5fff7ff3dfffdg38/dfff19f7ffffffff7ffff91ffffffddff5ffffffff",
  "dffff"]

/-- Packed bitset 17 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask17 : Nat := sunMask% [
  "g52/dg11/5g23/5g23/dg11/dfffff7g32/eg18/efefffffffffefag33/eg10/eg12/efbg87/6ffffcg35/",
  "cfffffeg47/dg94/bg17/bg27/bf9g11/bf7fffff7g13/eg15/efcg29/cfffffffcfffcfffffffffefffff",
  "ffff8f7fffefffeg17/bg21/7g23/7g61/9fffffffbf7fffdf7g328/e6g59/eg16/eg12/6g11/6g73/eg29",
  "/eg11/eg26/eff6g31/bg17/efeg11/efcfffffcfffffcg21/efcg13/afffffffffefffffdfefffcfefeg3",
  "3/bg37/7g39/ddg18/7g31/bfbg18/eg28/eg47/ceffffffff9fffffdfffffffeg21/bg13/ag33/dfffeg3",
  "9/dfff9fcg15/9fafffefcfffeg163/9g57/6g21/efeg13/dg17/cfffeg37/bf7g19/eg11/efff7g39/dff",
  "fefffffffffef7fffffffbfffefff6g785/7fffffffffddff7g23/5fffffffdfff9fdfffffffff9fffff9f",
  "ffffffdd7f7g32/effffffff7g23/efdfffeffeffeg23/5fffffffdg15/dfffffdg43/bfffffff7g37/eg3",
  "2/dff8faeg12/7fbfefffeg38/efffffeg26/cg35/4fffffffcfffdfdfffffffff4g11/eg37/ag69/dffff",
  "fffcfffdg11/dg13/dg42/eeg11/eg47/eg16/effffffeg16/eg68/eg47/cg11/dg11/efffffeg31/bg35/",
  "dg47/9g15/dfffffffdg17/"]

/-- Packed bitset 18 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask18 : Nat := sunMask% [
  "ffffdg13/bg45/57g30/9g15/ddg10/dddg11/dfffffffffbg14/e7g19/eg56/eg14/afffffffff7feg14/",
  "efffffffffbg50/6ffffdg39/dg14/6ffffffffbg25/dg56/dg42/dffffddg11/dg23/39ffffbffffffbf7",
  "ff7ff7g69/dffff7g11/7ffffff8ffff7eg21/b3g20/7g23/7fffffffffdg46/5ffff95g11/3fffff7g449",
  "/7g43/efff7g11/7g22/eg11/eg24/7feff7ffffffffeg92/dfffffffbfffffbg21/dbg36/bf7ff7g32/7f",
  "ffdffff7g30/9ffffb9g13/7ffffffff5g12/ddffffffff9g43/dg47/bfffffceffffffff9g13/eeg11/cf",
  "fffffff9g13/ag29/dg47/9fff9bcg17/afffebg168/9g57/eg23/eg13/cg17/cfffcg30/bffffffbg21/e",
  "fffffffdffffbff7g39/9ffffd9ffffdffff7dffffffbfffefffef7dg758/7g23/7g10/dff77g22/5g11/d",
  "7g25/dff7ffffffffdfffffffff7g22/7g11/efffffffdfffffffffeffeg23/dff5fffffffdfffdg12/7g1",
  "1/7g12/ddg22/bfffffff7g37/eg35/8b8eg12/7g46/efffffeg14/effffffffeg38/cg11/dg11/cg11/eg",
  "30/bffffffag35/eg30/defdfffffff8fffdbg10/dfffffff9ffffbdg43/eg11/eg47/eg61/d9g44/7g49/",
  "c9g10/cdffffffff7f6bg22/9bg12/bg31/7ff3g47/19g23/dg17/"]

/-- Packed bitset 19 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask19 : Nat := sunMask% [
  "g18/bg34/5g11/7g47/dfffff7fffffdg20/7fffff7g10/eg18/eg13/bg33/eg10/eg24/7g26/9g37/dfff",
  "9g13/eg24/eg10/dffffff6g20/bg18/bffffbfdg32/bbg11/dg46/bfbfffffffffbdffffffbffffdg18/b",
  "fffff9f7fffffffffbf7g19/efbfffbg41/eg11/eg19/8g23/bf7ffbg20/7g15/bfffbfff7fffffffffdg5",
  "1/bdffffffff7g311/7ff3fffff3g13/e6fffffffffeg10/3g38/eg15/eeeg11/effffffff7g23/7fffff7",
  "fffffffefff7g22/7ffffff7g34/eg11/e7g23/7g29/bg38/6fe7g10/e7g20/efeg13/afffffffffefffff",
  "f3efffe3g18/9f7g15/bg37/7ffffffff7g31/dfffbg17/dfffff5g18/dffffbg19/eg16/bffffbfffffbe",
  "g46/bceffffffffbg31/dffffbg41/bg56/eg11/effbafffebg162/9f7f7f9g39/7g17/7g21/efeg13/8f6",
  "g15/8f7feg27/7fffffffffbf7g17/efeg11/efff7f7g41/efff7g15/bfffeg451/bg10/3g24/bffffbg11",
  "/7g11/7g36/bg16/bfffff3g164/7f77g40/7fff7fffffffffddff77g22/7g12/7df7g44/7bffff7ffffff",
  "feg27/bffffefffff7ffeffeg23/7g24/7g11/7g36/bfffffeg17/bfffbg17/eg35/abag16/beffffdg20/",
  "7fffff7g10/effffeeg24/7g37/eg13/dfffffffff6g11/eg75/eg29/eg26/dg55/eeg11/eg47/eg57/dff",
  "ff9g30/affffbbffff9ffffefffffffdfffeg35/e9bg10/dffffff8fffebg18/9ffffbg12/bg21/bfbdfff",
  "ffffffbg43/dfff99g16/dg24/"]

/-- Packed bitset 20 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask20 : Nat := sunMask% [
  "g18/bg94/dffffffdffffdg22/bg14/eg18/efag56/eg14/bg11/eg24/bg50/eg40/dfffdffeg11/efffff",
  "fffbg23/dfdg41/dg35/dg21/dfffffdg11/dg22/bf9g11/bfffffeg15/eg59/eg19/8fffffeg454/bg19/",
  "eefffffffffeg65/efeg11/efffffffffefeg34/eg29/eg50/eg91/dg11/dg41/9g17/9g29/bg11/bg41/d",
  "g36/dg27/dg22/bbg19/eg22/ddfffbefeg45/cfffffffffbg13/efeg309/9g95/8feg15/8fffeg37/bg21",
  "/efffffffdg53/9g17/bfffefffeg746/dg48/ddg51/dg12/ddfffdg31/eg28/ddfffdfffffffeffeg36/d",
  "bg17/9ffffdg36/bfffffeg39/eg37/8ffffdg55/efffffeg14/efffffffdeg52/dg21/eg25/bg11/ag35/",
  "efeg47/effffffffdg12/dg42/eeg11/eg65/eg22/eg21/9g35/bg22/eg48/dg10/ebg22/bbg12/bg21/bg",
  "12/bg47/d9g23/dg17/"]

/-- Packed bitset 21 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask21 : Nat := sunMask% [
  "13f1919fff51ffffff3bf333f3f11153f1991bf1ffffffff1ff5ff3ff73333ff5157f55f57f111ffffff13",
  "f31913ff1113f1ff33f37bfbf91113f5191ff11153f119ffffff13f55913ff11bbff33ffffff11ffb19fff",
  "9911ff9111ff31ffffff11fff1g12/95ff1f51ff51fffffff1ff1f9fff9df3fff911ffd1f3ff3111ff111f",
  "ff1111ff31ffffff11ff59f3f3bbffff4ffffffff0f8f8f0f208faf8c8g13/6f7fffff6baf0fff8f5f11ff",
  "0ff09fffffff2f208f4f128f2f808f8f068fffffff2f23afff62af1f1f9fffffff2ff6b67f454edffc6fff",
  "fff64f46464f4f464f4c46ff464ffffff75f5f56ff66764fc4475f55ff5f545ffffff66f77efcf544fffff",
  "f64f444f6f444e4f454efff4465f444ffffff66f66e2ff41089ff02ffffff0ff46000f440ffffff04f460f",
  "fffff44fff4ffffa200fcf0fffffff3f733ffffff8cfc8808ff0012f42a00f440f2f4f051f5110ff40008f",
  "504ffffff13f55922f232g19/0f00f00f080f0f030ffffff20f0f02ff62200f80415f11ff2f001ffffff0f",
  "f08800f1000af00804f040f2f00122f2322ff222f1f111g156/46f4f6ccfff6ffffffc4f4f65cf4f644f4f",
  "455f5f5ffffff44f4f4efffff4ffcf455f7ff44f4f5ffffff4cf4ff44fff446ffffccfffcf6f4f444f4f44",
  "ffcf444f4f4g156/22f233aaff23ffffff22f6fb2ff223bafaabg13/2f2f32fff63f3fa2337fbff66f667f",
  "fffffa2fa2bf6ff6f66f66f2ff2e3f2f22326f2333ff33322f32fffffff2ef26ffbf99ff9ff9ffffffff9f",
  "9bffffffffbf9dffdfdfffffffff9f9ffffffbffff9fffdf99ff9f99ffffffff9fb9ffdf99ffbf99ff9f9d",
  "ffbf99ff9fddffff99ffbfbbffffffff9fbffffffff89fff0ffffff00f0f080f0f404f0f000f0f4ffffff0",
  "0f8f0fff6fa00f8f05ff5ff40f0f1ffffff02f0fc00f1f013f1fb20f0f0f2f0f000f5f04ff4f4g12/00f0f",
  "802f090g12/c4f46f00f0f280f08f88f8aaffffffc8f8f8ffffff06f8005ff55f40f001g12/0ff90013f01",
  "804f040faf88800f0100ff00060f080ffffff08f048fff01fffff40ffffff0ff020ffffff2ff090g12/4ff",
  "0f42ff622fff8885ff11ffff081ffffff0fff18fff1401ff9190ff841ffff000ff0f08ff0000ff000fffff",
  "f4ff848f2f010fcff40fffffff0f020f0f0f0f0f090f4f474fffffff0f0f0fff622f0f884fdf99ff2f22ff",
  "ffffff0f008f2f3f2f2f0f9f0f040f2f000f0ff10ffff4ff0f0f0fffffff0f04883f5108bff0ffffffff1f",
  "f3fa1f600f5f4c651f531g12/7ff777abfeba15f51g13/23f62affffff0ff40889fcccf7f420f5f4544ff4",
  "0f01f400ffffff01f44822f0188fff0affffff00f028c4f44c40f098c4f46effffff11f1f92ff62a00f808",
  "ffffff40f00g14/9f99912f0f810f048f6f40866f67e0ff00800f00cffffff22f148fbff1089ff80ffffff",
  "1ff13f8fff8809f08f2bf222g12/aff62209f8009df3ff4df445fffffffdfcce2bf7220bf00ffffffffbf0",
  "2019ff110ff40409f004ffffff09f84832f232aaff22ffffff33f33366f66622f2a22bf2f2ffffff22faf2",
  "2ff62223fa223ff37f62fff3g12/22f32232f62a22fa62f6f66622f2323ff63222f2e2fffffff2f26b9bfd",
  "9999ff99ffffff99f9b9ffffff99f99999f9b9ffffff9df9f9bfffbb99f9999df99g14/9fbbf99f99b9bf9",
  "fff9ffd9fbff9999f9999ff99f9ff9d9ffffffbbfbfbg145/3f551fbff73fffffff1f57ff1f553f5f5d5ff",
  "f575fffffff9f5f1ffff73f1fdf1f7f57ff5f555fffffff7f579f1ff51f3f559f5f551f3f551f9f559fff5",
  "51f5f555fffffff3f77b22f23688ff04g12/22f1051ff19700f024fffffff6f6ffffffff88ff0415f11f40",
  "f8c5ffffff0ff00c08f10503f08c01f054faf8fc00f2149ff11511f115ffffff08f04c56f4f4dcff45ffff",
  "fffcf4e4d4f444fcf4c456f464ffffff55f5fd7ff76654fc545ff55ff4f445ffffff5cf44c5ff54456f54c",
  "76ff66f6f44454f4545ff5f5g12/54f46c0fff1088ff00ffffff00f0204ff002ccfccca0f020ffffff00f0",
  "f02ff726f0f80055f5ff4ff0f1ffffff93f11910f50013f08884f042ffffff00f010ffffff00f000ffffff",
  "00f04842f0f0c8ff00ffffff40f32050f0f044f4c450f020ffffff40f0f0ffffff40fff0d5f19f40f001ff",
  "fffff0f48f40f1024ff00840f040f2ff0240f0f24ff00041f030ffffff41ff48a2f2ffaaff32ffffff80f0",
  "34ffffffa2f2bf82f034ffffffc6f6ffaff6b6a3fa3295f11fd1f115ffffff80f418c0f5128af898f0f078",
  "fef45680f1108ff0f080f010ffffff80f05802f0f2aafff2ffffff82f0f222f2f206f0f28afcfaffffff46",
  "f4ff6ff6f213fff317f3ff42f0f3ffffff02fffa02f9f213f1fb22f2f2f6f4f602f0f2fff5f34ff4f6ffff",
  "fff2f0fbfffc98ffff00fffffffff8a8fff000fffffffff1f0fffffffff4f4fffefffffefffff11ffff021",
  "g10/08fff30g10/26ffff0f0fffffffff222g15/44c12f1119aff01ffffffbaf8b932f00112ff8512f02ff",
  "fffff16f0f13ff62313f9111ff11f52f4f1ffffff12f1091ff10112f02932f66ffff0f132f019ffffff12f",
  "009fffffff6ff49"]

/-- Packed bitset 22 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask22 : Nat := sunMask% [
  "13f1119fff11ffffff33f333f3f11113f19113f1ffffffff1ff1ff3ff73313ff1157f55f53f111ffffff13",
  "f11913ff1113f1ff33f373f3f11113f1111ff11113f111ffffff13f15913ff11bbff33ffffff11ff319fff",
  "9911ff9111ff31ffffff11fff1g12/15ff1f51ff11fffffff1ff1f9fff99f3fff911ff51f3ff1111ff111f",
  "ff1111ff11ffffff11ff59f3f33bffff4ffffffff0f0f8f0f008f8f888g13/6f6fffff62af0fff8f5f11ff",
  "0ff09fffffff0f008f0f108f2f008f0f048fffffff2f23afff22af1f1f9fffffff2ff6b66f454ecff44fff",
  "fff64f46464f4f464f4c46ff464ffffff75f5f56ff66664fc4475f55ff4f445ffffff66f66ef4f544fffff",
  "f64f444f6f44464f4546fff4464f444ffffff66f66e0ff41088ff00ffffff0ff42000f400ffffff00f420f",
  "fffff44fff4ffff2200fcf0fffffff3f733ffffff88fc8800ff0002f40800f440f2f4f011f5110ff40000f",
  "400ffffff11f55922f232g19/0f00f00f080f0f020ffffff00f0f02ff62200f80015f11ff0f001ffffff0f",
  "f00800f10002f00800f040f2f00022f2322ff222f1f111g156/46f4f4ccfff4ffffff44f4f444f4f444f4f",
  "455f5f5ffffff44f4f4effefe4ffcf455f5ff44f4f5ffffff44f4ff44fff446ffffccfffcf6f4f444f4f44",
  "ff4f444f4f4g156/22f233aaff23ffffff22f2f32ff223aafaabg13/2f2f32fff23f2fa2337f3ff66f667f",
  "fffff22f22bf6ff6766f66f2ff263f2f22322f2333ff33322f22fffffff22f26ffbf99ff9ff9ffffffff9f",
  "9bffffffff9f99ffdfdfffffffff9f9ffffffbffff9fffdf99ff9f99ffffffff9f99ff9f99ffbf99ff9f9d",
  "ffbf99ff9f99ffff99ffbfbbffffffff9f9dfffffff88fff0ffffff00f0f000f0f000f0f000f0f0ffffff0",
  "0f0f0fff6f200f8f05ff5ff40f0f1ffffff00f0f800f1f013f1f900f0f0f2f0f000f0f04ff4f4g12/00f0f",
  "802f010g12/44f46f00f0f000f08f88f8a8ffffff88f8f8ffffff00f8005ff55f40f001g12/0ff10002f00",
  "800f040faf88800f0100ff00000f000ffffff00f048fff01fffff00ffffff0ff020ffffff0ff080g12/0ff",
  "0f02ff622fff8881ff11ffff001ffffff0fff08fff1001ff1190ff040ffff000ff0f00ff0000ff000fffff",
  "f0ff048f2f010f8ff00fffffff0f020f0f0f0f0f080f4f464fffffff0f0f0fff622f0f800fdf99ff2f22ff",
  "ffffff0f008f2f3f2f2f0f8f0f040f2f000f0ff10ffff4ff0f0f0fffffff0f04803f41089ff0ffffffff1f",
  "f3f01f400f5f4c411f531g12/7ff777abfeaa15f51g13/23f62affffff0ff40889fcc8f3f400f5f4540ff4",
  "0f01f400ffffff01f44802f0188fff08ffffff00f02844f44c00f08844f46cffffff11f1f92ff62a00f808",
  "ffffff40f00g14/9f99902f0f800f048f2f00866f67e0ff00800f008ffffff00f048fbff1089ff00ffffff",
  "1ff13f8fff8809f08f2bf222g12/2ff62209f8001df1ff4df445fffffffdfccc2bf3220bf00ffffffffbf0",
  "0019ff110ff00009f000ffffff09f04822f232aaff22ffffff33f33366f66622f2a222f2f2ffffff22f2f2",
  "2ff62222fa2237f33f62fff3g12/22f32222f22a22f262f6f66622f2322ff22222f222fffffff2f26b9bf9",
  "9999ff99ffffff99f9b9ffffff99f99999f9b9ffffff99f9f9bfffbb99f9999df99g14/9f99f99f9999bf9",
  "ff99ffd9fbff9999f9999ff99f9ff999ffffffbbfbfbg145/3f551fbff73fffffff1f57ff1f551f5f5d5ff",
  "f575fffffff1f5f1fff773f1fdf1f5f55ff5f555fffffff1f559f1ff51f3f559f1f551f3f551f1f551fff5",
  "51f5f555fffffff3f77b22f23688ff04g12/00f0041ff19500f024fffffff6f6ffffffff00ff0415f11f40",
  "f005ffffff0ff00c00f10402f00c00f044faf8fc00f0141ff11511f115ffffff00f04c56f4f4dcff44ffff",
  "fff4f46454f444f4f4c454f464ffffff55f5f57ff66654fc445ff55ff4f445ffffff54f44c5ff54456f44c",
  "76ff66f6f44454f4545ff5f5g12/54f44c0fff1088ff00ffffff00f0200ff000ccfccc00f020ffffff00f0",
  "f02ff622f0f80055f5ff4ff0f1ffffff11f11900f10002f00800f040ffffff00f010ffffff00f000ffffff",
  "00f04842f0f0c8ff00ffffff40f02040f0f044f4c440f020ffffff40f0f0ffffff40fff055f11f40f001ff",
  "fffff0f00f40f1004ff00840f040f2ff0040f0f04ff00040f000ffffff40ff48a2f2ffaaff32ffffff80f0",
  "30ffffffa2f2bf80f030ffffffc4f4ffaff632a2fa3295f11fd1f111ffffff80f01880f1108af898f0f050",
  "f6f45480f0108ff0f080f010ffffff80f05802f0f2aafff2ffffff02f0f222f2f202f0f28af8faffffff46",
  "f4ff2ff6f213fff317f1ff42f0f3ffffff02fffa02f1f213f1fb22f2f2f6f4f602f0f2fff1f34ff4f6ffff",
  "fff2f0fbfff898ffff00fffffffff8a8fff000fffffffff0f0fffffffff4f4fffefffffefffff11ffff001",
  "g10/08fff10g10/26ffff0f0fffffffff222g15/44c12f0119aff01ffffff9af8a912f00112ff8112f02ff",
  "fffff12f0f13ff62313f91117f11f52f0f1ffffff12f0091ff10112f00932f26ffff0f112f011ffffff12f",
  "001fffffff2ff49"]

/-- Packed bitset 23 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask23 : Nat := sunMask% [
  "f3ff93g17/3g35/7ffff75g19/3ff79f7fff5f7fffff7ffffffff9g11/73f7ff7dfffffff7ff5ff7fff7g3",
  "5/7g11/7g31/7g11/7g11/7g15/7f7g21/bg17/9fffffbg35/9g23/bg11/dg23/bg41/df7g10/7fff7ffff",
  "fff75fff57ffff77dff5g20/7ff7ffdfff5fffffff7fff7ffff5g11/77ffff7fffffff77ff7ffffff3g12/",
  "8ffffbg24/5g40/bg24/dfffff0fffffeg11/dg30/3ffbffffffff3fff3fffffff9g10/1bff9g26/1fff5f",
  "fff9fd5fff5f3ff9fbfffff3fffb3f5fff7g157/7fff7g12/e7ffff7eg27/7g42/e6fffffefffff6ffff6f",
  "ffff6ffff7f6g161/7fff7g12/66g29/7fff76ffff7fffff7g30/efffefeg11/7fff7ffffffff6g10/7eff",
  "efffffdg83/dg29/dfffffdg37/4cfff7feg10/7ffff7ffffffcdg10/5ffff7g24/6ffff7dfffffecfffff",
  "effff4fffffcg24/bff9g43/d9g10/1g29/2ffffff7ff9fccffffffff8f0fff1f2fffafe4ffeffffffffef",
  "fffffff9g18/9g24/dffffdg34/b9fffff99fff99g10/df9fffff9fff99dffffdg11/dg168/bffffbfffff",
  "f7fff73g12/7ffff7bffffbg22/7bffffffbg23/7fff5g23/7bg12/0ffff9ffff7fffffffeg17/6fffeg35",
  "/bbdffffddffffdffff7fffffff0fffa9ffffefffffff7fff6g37/6fff67g12/efffe7ffff77g24/7ffff7",
  "g18/7fffffefff6feg11/7fff6g601/bfffbg31/9dff15g22/5g11/9dd7g10/1fff1fffff95d5ff75fffff",
  "f5dff5df7fff7g19/6ff7g11/efffffff57fffd7fffe7dfff5dg22/5f7fffe5d6fffff7fffffeffeffffff",
  "f5ffff7g12/5fff7dg18/44fffd6fff3bffffffa6ff63g12/6ffff7fdff11g19/7ff3f36ffa3f7ff99ccff",
  "f7ffffff6fff3g44/efffdfag27/dfffffffbfffdg19/bffeg11/cdfffffdfaffcg11/cffffffdg10/cdg1",
  "62/e7fff323fffbffffffabg10/67g10/bbfff3g19/bfffbabfffbffffffe7fff7f7ffff6g33/dbg17/9ff",
  "ff7bg11/bg11/dg40/eg29/7bg16/4dffff9bg13/efffdf7fffbg10/eg17/efffff91g19/7ff8bffffa3f6",
  "ffa9f7g14/9ffffffff6ffedfffffff6ffdd"]

/-- Packed bitset 24 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask24 : Nat := sunMask% [
  "g89/df7fffdfffffff7g20/7ff7ff7ffffffff7ff7g329/7fffffff77fff77ffff77dff7g20/7ff7ffffff",
  "7fffffff7fff7g16/77g13/7ff7g19/ag101/3fffffeg42/bffbffffffff3fff7fffffffbg41/5fff5ffff",
  "fff7fff7f3ffbg18/7g174/eg34/7g43/7fffffefffff6ffffefffff6ffff7f6g209/7fff77ffff7fffff7",
  "g30/efffeg26/6g11/effeg163/eeg40/7g29/effff7ffffffeefffffeffff6g78/bg10/7g29/effffffff",
  "fbfeeffffffffaf6fff3f7g27/bg83/bfffffffbfffbg19/bg207/77g12/7ffff7g28/7fffffffbg23/7g4",
  "1/affffdg12/eg17/7g65/3ffffdg762/bfffbg32/dfff7g34/bff7g10/7fff3ffffffff5ff7ffffffffdf",
  "f7g41/effffffff7ffffffffe7ffff7dg28/eff7fffff7fffffeffeg12/7g16/7g19/eefffdffffbffffff",
  "fe6ff67g12/7ffff7ffff35g22/3ff6ffe7g11/7ffffff7fff3g44/efffffeg62/eg53/eg163/efffff7bg",
  "10/ebg64/e7fffff7ffff6g57/7g95/7g17/7g98/7fffff7g23/7g11/7ffff"]

/-- Packed bitset 25 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask25 : Nat := sunMask% [
  "f7g83/7fffff7fffdfffffff7g23/7fffdfffffff7ff7g168/dg160/7g13/7fffff7fff7g20/7ff7ffdfff",
  "5fffffff7fff7g16/77g12/77ff7g19/ag101/3fffffeg42/bffbffffffff3fff3fffffffbg14/bg26/1ff",
  "f5fffffff7fff7g16/b7f5fff7g157/7g16/eg78/7fffffefffff6ffffefffff6ffff7f6g161/7g63/7g30",
  "/efffeg26/6g11/effeg163/ecg28/eg11/7g53/7g78/bg10/7g29/bffffff7fffffdffffffffef7fff7f3",
  "g351/77g12/7g10/bg22/7g35/7g37/affffdg12/eg83/3ffffdg12/7g749/bfffbg32/dfffdg37/7g10/7",
  "fff3fffffb5f5ff7dffffff7dff7df7g38/eg17/efffff7dg31/7g11/effeg12/7g16/7g19/ecfffd6fff3",
  "fffffffe6ff63g12/7fffffffffb9g22/7fb6ffb7f7fffffffff7ffffff6fff3g44/efffffag39/dg19/bg",
  "21/dg35/dg162/efffff2ffffbffffffebg10/eg16/3g37/7fff7f7ffff6g57/7bg11/bg100/6dg85/7g11",
  "/6fffff7g23/6g11/6fffd"]

/-- Packed bitset 26 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask26 : Nat := sunMask% [
  "ffffd7g58/77g25/7fff5g16/dg14/7g11/7ff5ff7fff7g47/7g31/7g11/7g69/bg77/dg23/bg58/7fffff",
  "fff5fff7g10/5g20/7ff7ffffff7fffffff7fff7ffff5g11/77g13/7ff7ffffff7g12/bffffbg96/afffff",
  "eg42/7g11/3fff3fffffffbg14/dg26/5fff5ffffdff7fff5f3ff9g12/3f5fff7g445/7g47/7fff7g11/7g",
  "30/efffeg26/6g11/effefffffdg83/dg29/dfffffdg42/7g17/7g106/dg44/9g50/dfeeffffffff8fefff",
  "1ffffffff7g344/77g46/7g35/5g37/bffffbg77/dfffffdg12/bffffbg799/dff77g22/5g11/dff7g14/3",
  "ffffffff5ff7ffffffffdff5ff7fff7g22/7g11/effffffff7ffffffffefffff5g23/5g14/7fffffeffeg1",
  "2/7g16/7g20/7ffffeg12/7fff7g23/7g19/7fffff7fff7f7fffffffff7g10/bg44/efffffeg62/eg11/dg",
  "11/cg11/eg17/cg164/7fffff7g11/bg65/7fffff7g38/dg18/bg17/bg83/bg16/5fffffdg83/dffffff7f",
  "7fffdf7g14/9ffffffff7g11/7ffff"]

/-- Packed bitset 27 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask27 : Nat := sunMask% [
  "f7fff7g79/7ff7ff7fff5f7g29/7g11/7ff7ff7fff7g79/7g11/7g11/7g17/7g185/7g14/7ffffffffdfff",
  "f7fffffffff7g20/7ff7ffdfff5g28/77ffff7fffffff77ff7ffffff7g12/ag29/7g71/2fffffeg42/3ffb",
  "ffffffff3fff3fffffff9g10/3fffbg26/1fff5fffffff7fff5g12/bfffb7f7fff7g445/7g16/66g29/7g1",
  "5/7g30/efffefeg11/7fff7ffffffff6g10/7effeg163/ecfffffeg15/7g18/7ffff7g24/7g11/eeg10/7f",
  "ffffeg72/9g10/3g29/3ffffff7fffffeffffffffef7fff7f3g351/73g18/bffffbg22/7g35/7g23/7g13/",
  "2g17/eg57/bg17/7fffffff3fffbg13/7fff6g745/bfffbg31/bdfffdg48/7fff3fffffb5f7ff77g10/7ff",
  "7fff7g19/6g14/efffffff77ffff7fffefffff7dg24/7ffff7fffffff7fffffeg10/7ffff7g12/7fff7g19",
  "/64ffff6fff3fffffffe7ffe3g12/6ffffffdffb9g19/7ff7f37ffb3f7fffffffff7ffffff6fff3g44/eff",
  "fffag35/bg23/bg221/7fff7g13/bg11/7g11/bfff3g37/7fff7f7g63/bg112/7g30/bg55/7ffbfffffbbf",
  "7fffff7g14/bffffffff7g11/7ffff"]

/-- Packed bitset 28 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask28 : Nat := sunMask% [
  "f7fff5g21/bbff7fbg50/77ff3ffffffff7f7ff77f7g12/3ffffffff7f7ffffffff77f7fff7g28/75fff7f",
  "5g15/dg31/5g11/7fffffffff5f7fffff7fffffffff5f7g11/dfffdg21/bg37/bg16/eg16/7fdffffeffff",
  "ffdg10/7fffff6g37/75f7fff7fff7fdg17/dfffd7ff7fff7ff77g18/77f77ffdf7f7g15/7fff7f7ffffff",
  "77g12/77f7g20/affffeg15/7g13/dfffffeg24/eg14/7g17/7ff2ffff4eg16/dg25/2ffbf77fff7f6fff2",
  "fffffffbfffb6fff6e3fff3g11/afffffffafffbff6fff2efffefeeffeefffffffafbff2fff26f7ff77g16",
  "1/6g13/7f7f7fef7ff77g21/eg18/eg23/e6ffffeefffef6f7fff7g11/6f7g159/7g16/66ffffeg36/7ff7",
  "7ffffffeg11/eg11/eff7ef6ff7fff7f77ff7f77ffffffff6f7ffffffff6ef7g35/bg41/bg17/bg17/bg50",
  "/ecfffefefff7fdg16/edg10/7ffff7g18/7fffff7g11/6cg16/effffeg13/cfffeg36/effbffffffffebg",
  "22/efffeg13/3ffffff7f7ff77f7effbfffff7f77f3g17/7ff7g314/bffff3g11/1g16/7fbffffbg18/bff",
  "f7g18/dg16/7g23/7g13/2ffffffff7fffffbbfeg21/ef3fff3fffffffeffbag16/bbffff7ff7ff7effff7",
  "7fffffff3fffbffff7ffffffff6ff7g726/7eg18/affbbf3ffbg26/b9fffdffffffefffefffffff2ff7afb",
  "cfbbdf7f7ff75fffffffbfff2f73fbfffb5f7f777fffffffff7fff7fff6g19/6f7f7g28/eef7ff7g30/6f6",
  "f7eff7ff66feg15/7g13/7f7g20/65fff76ffff3ffffffe1f7f0ffffffedfffc2ff72ef9ffb9ffffffeg11",
  "/b3f77f35f7b0f7f7ffeff7e6fffffff3f73g19/eg10/cg13/6fffef2f3fff7g29/3fffdg19/bf7fff6f7f",
  "efff7fff6f7fcf3fffff2f3fffffffff7f7feg11/dg163/7f3f7ffffffb7fbfbfbg22/33fff3g36/77f7f6",
  "f7fffff7f7g31/dg15/bfefff7b3fffffffff3f4g11/cg21/bag11/2g16/76ffff7g13/7g15/7fcf7g16/b",
  "effff36f7g26/7ff7g27/7g11/6fffff6f7fffffffffef7fffffffff6g11/6ffff"]

/-- Packed bitset 29 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask29 : Nat := sunMask% [
  "f7g29/7g56/7g38/7g11/7fffff7g29/7fff7f7g59/7g11/7fffff7fffffffff7g191/7g34/7g19/7fff7f",
  "fdfff7g19/7ffffffff77g12/77g22/affffeg35/eg60/2ffff4g17/dg25/affbffffffff6fff2g18/bfff",
  "bg26/6fff2ffffeg19/3fffa6f7fff7g186/77g21/eg42/e6g11/6fffff7g11/6g161/7g63/7g18/eg11/e",
  "fffeg26/7g11/eg166/ecfffefefff7fdg16/eg11/7ffff7g18/7g95/eg12/bg47/7g17/7ff7f3g340/7g1",
  "1/3g18/bffffbg18/bfff7g59/7g13/ag15/bfeg21/eg35/bg25/3fffbg13/7g749/bfffbf7g29/bdfffdg",
  "18/3g30/bffbfffffb5f7ff77g13/7g27/7g28/eeffff7g32/6ffeffffffffeg15/7g36/edffff6ffff3ff",
  "ffffe1fff0g12/7ffffefdffb9g18/bfff7ff5ffb0f7g17/7ff3g50/ag39/dg49/ag27/dg175/7fffbfbg7",
  "1/7g57/efffffbg11/cg11/eg89/cg97/6g17/eg11/7g11/6ffff"]

/-- Packed bitset 30 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask30 : Nat := sunMask% [
  "g33/bg54/7g10/7g74/77fff7f7g59/7g11/7g15/7g39/bg54/eg16/7ffffffeg17/7g44/dfffff7fff7g1",
  "9/dfffffff7ffffff77g18/7ff77ffdf7f7g19/7ffffffff77g12/77f7g20/affffeg29/dfffffeg24/eg3",
  "5/2ffff4g17/dg25/6ffff77fff7f7fff2g12/6ffffebfffbg26/7fff3ffffeg19/2fffa6f7fff7g186/7g",
  "66/7g11/7fffff7g11/7f7g219/7ff77g18/eg14/7eg14/7ff7ffffffff7f7ffffffff6ef7g35/bg41/bg1",
  "7/bg68/eefffefefff7g18/eg11/7ffff7g18/7g95/eg11/ebg22/eg24/7f7fffffffffbg10/bg20/7g319",
  "/7g11/7g18/bffffbg18/bfff7g73/ag14/bffeg21/eg13/effbag16/bbffff7g11/7ffffffff3fffbffff",
  "7ffffffff6ff7g746/afffff3g29/b9fffdffffffefffefffffff2ff7afffffbffff7g15/effffbfffb5f7",
  "f777g41/7g28/eef7ff7g32/6ffeffffffffeg53/dffff6ffff3ffffffe1f7f0g12/2ff7affdffb9ffffff",
  "eg11/bff77ff5f7b1f7f7g15/7ff7g19/eg30/eg89/eg27/dg165/bffffffffb7fffbg24/33g47/7fffff7",
  "g49/bfefffffbfffffffff3fcg33/bbg34/7g31/cg57/7g39/6g17/eg11/7g11/6ffff"]

/-- Packed bitset 31 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask31 : Nat := sunMask% [
  "f7fff5g25/7g56/7ffffffff7g20/7ffffffff7g11/7fffff7g29/7fff7g61/7g11/7g15/7f7g75/bg102/",
  "7ffffff7fff7g19/dffff7ffffff7ff77g18/7fff7ffdfff7g28/77g12/77g22/affffeg35/eg60/2ffff6",
  "eg42/3ffff77fff7f7fff3fffffffbg10/3fffbg11/bg14/7fff3g24/3fffb7f7fff7g445/7g16/66g41/7",
  "fff7g34/eg17/7g19/6eg166/ecfffefefff7fdg16/edg10/7ffff7g18/7fffff7g29/effffeg54/eg12/b",
  "g22/eg17/3ffffff7g22/3g17/7g322/7g11/3g18/bffffbg18/bfff7g35/7g37/2g15/bfeg23/3fff3fff",
  "ffffefffag17/bg17/7fffffff3fffbg13/6g749/afffff3g29/b9fffdffffffefffefffffff3g39/b5f7f",
  "f77g13/7fff7g19/6fff7g28/eff7ff7g30/7ffffeffffffffeg15/7g36/65fff76ffff3ffffffe1fff0g1",
  "2/2ffffef9ffb9ffffffeg11/bfff7fb5ffb1f7g20/7g30/dg13/efffffag117/dg163/7fff7ffffffb7ff",
  "fbfbg22/3bfff3g43/7g39/dg17/efffffbg11/cg11/cg22/bg11/3g54/cg144/"]

/-- Packed bitset 32 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask32 : Nat := sunMask% [
  "f7fffdg25/7g56/7g29/7ffffffff7g11/7g34/77fff7f7g15/dg43/7g11/7g15/5f7g11/dfffdg162/7ff",
  "ffff7fff7g24/7fffffffff77g18/7fff7ffdfff7g19/7ffffffff77g12/77g22/affffeg35/eg60/2ffff",
  "6g43/7ffff77fff7f7fff2g12/6ffffe3fff3g11/bg11/bff7fff3ffffeg19/2fff26f7ff77g161/6g24/7",
  "g41/eg24/7g11/7fffff7g11/7g161/7g22/eg36/7ff77g43/7ff7ff7ff7g19/6eg166/eefffefefff7g18",
  "/eg11/7ffff7g18/7g95/eg11/ebg40/bffffff7g22/bg335/bffff3g11/1g16/7fbffffbg18/bfff7g73/",
  "2g17/eg23/3fff3fffffffefffag17/bg17/7fffffff3fffbg13/6g749/bfffff3g29/b9fffdffffffefff",
  "efffffff3g12/7g17/effffffffb5f7ff77g13/7fff6g23/7g28/eff7ff7g30/7ffffeffffffffeg52/77f",
  "ff77ffff3ffffffe7fff4g12/2ffffefdffb9ffffffeg11/bfff7fb5ffb1f7g17/7ff7g19/eg24/7fffff3",
  "fffff7g59/7g51/dg175/7fffbg24/bbfffbg43/7fffff7g33/dg17/efffff3g11/4g11/dg22/ag11/3g54",
  "/cg18/bfffff7g29/7g89/"]

/-- Packed bitset 33 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask33 : Nat := sunMask% [
  "ffff91bffff7g16/7f57ff99g12/1fffff3fff7377ff57g18/37ff5f37ff11f7g15/99fffff1ffff177g10",
  "/57ff5ff7ff15ffff77ffffff55fff7ffffff55ffb5ffffbfffffff5ffffdg31/5ff5fffff9df7fffdffff",
  "fff7ff35ffffff5fff1d77ff7fffffffddffdff7fffbg25/efff9g25/6g29/7fffff6fffdfffff9g17/bff",
  "fffdg13/7ff5dfdffdfffffff7ffffff7fffffdffdd7ffff7ffffff7dfffd7ffff77fff57g18/77ff7ffdf",
  "f75fffffff7fff5f7ff75g10/75g12/77ff7fffffbf8fff17ffffff8fffff6fff7fffffffbffff7ffffffd",
  "g35/bfffdfffff17ffffffeffff7fffff7dfffff0fff976fff57g13/7ffb3g19/7ffff55ffd5f7ffb3ffff",
  "ff3g11/1fff9g19/3ffffff5fff7ffffdff7fff1f7ffb9g10/b3f5ffd5g445/7fffffeff67ffffff26g29/",
  "6fffbfffffff7fff3g18/afffefffff7fffffefaffff3f7ff73bfffff3ffff366ff7fffffff6fff6g11/9g",
  "23/dg14/dffffffffbg26/dffdfffff9fffffdg11/bg11/9g14/dg10/8dg10/04fff7f6fffff4fff927fff",
  "7g17/b0cfff3g18/26ffff37fff5f7ffffaefffff7fff9cfffff4ffff5g12/05ffffffffdg20/efffff4ff",
  "dfafffefffffffddg10/06ff4g25/3ffffff7ffdfc6g10/9fffff2fff6f64ffdfffffff4dff4g152/dff57",
  "fffffff5fffff7fffff5ff91g13/7fff9ffff33f5ff9g20/dff9ff7fffbf7fffdf7fff1ffffb1g10/5ff5f",
  "ff5g18/8fff0g13/efff7fffffcf7fffbg13/7fff7fafffbg19/2fff2g11/ef8g17/4fff0g17/5fffff1ff",
  "fff0fffffff07fffff7ff7fffff9fe7g10/9dg10/67ff2g26/dff9fffffff9ffffff7ff7fefffff2fff2f6",
  "5ff5fffffff27ff6fffff1f8dff8g19/8dff8fafffag13/afff2f0dff0g20/dffdf3fff3fffffcg13/9fff",
  "ff0fff0fcg11/0dff4g438/9g13/5fffff7fffff5g17/dfff9fffffff7fffbg19/7fffff5fff9fffffdfff",
  "ffdf7fff9g13/5fffdfffffff7fffff7ff77ffff65g12/6fff7f3fffd7g24/acffeg19/6fff4g11/cfag10",
  "/dafffffffff5575ff55ffffff3dff5ff7fff7ffff67fffffffcfffff6ff7g11/efffffff55fffd7fff67d",
  "cff5g19/7cff5f7fff77ffffddf6fff7g12/5ffff5g12/55ff7fffff11g12/04fff76fff7ffcffcda7ffa3",
  "g12/2ffff7f4ff03g18/b7ff7f37ff33f7ffcf86fff3ffffffeg48/6ffff76ffffcefffff7g10/46g10/66",
  "g23/efffff7g11/7g10/cfffffcfffff57g10/67g10/aeffbfffffff8g11/aeffffeg17/afffbfafffbbg1",
  "8/afff9ffffffffeffdffefff9ffffff8g11/dcffddffffffadffdg12/7fffffff6fff7f6fffff7fffbg23",
  "/bfffffbg19/6fffff7fff3f7fffff6fff3f7fff7g25/7ffffffff99ffff27g29/bg11/dg40/3g18/9g11/",
  "3g16/5fffff9bdfff57ffffffbg18/7ffbfffffff57fffd3fff37g24/37ffdf3fff91f7fffdb7g10/bg11/",
  "57ff5ffffffff7ff7f"]

/-- Packed bitset 34 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask34 : Nat := sunMask% [
  "ffffdg59/57g19/7ff5ffffffff7g15/dg13/7g11/7ff5ff7fff7g13/7fff7g61/7g11/7g11/7fff7g131/",
  "dg23/bg67/dfffdg10/5g20/7ff7g14/7fff7f7ff77g10/77g13/7ff7g19/9g29/dg64/7dfffff8ffff7eg",
  "42/7g11/7fff7g18/dfffdg35/dff7fff5fffffdg11/3f7ffd5g445/7g16/e6g29/6g15/7g34/eg24/7f6f",
  "f7g11/eg89/dg35/dg37/b5fff7f7g10/b7fff7g18/dffff7g19/7g16/bg10/ddg10/5g12/d5ffffffffdg",
  "43/ddg10/ceg35/7ffdfceg10/9g12/7g11/dff6g317/7g59/7g35/5g17/5fffff7g13/9g29/dg53/9ffff",
  "fffff7fffffffbfffeg17/6g725/77g22/7g32/dg26/5g11/dg13/bg12/7ff57fffffffdff5ff7fff7g19/",
  "6ff7g11/efffffffd5fffdffffefdcff5g20/dff5g11/dff7g16/dffff5g12/d5ff7g19/d7ffffeg11/b7f",
  "ffbg12/effffffeffeg20/7g11/7ffcf86g59/efffffeg23/eg11/eg100/ag17/eg17/efffffeg27/dg11/",
  "dffefffdg18/deffddg10/dg20/7fff7f7g77/7fff7f7g38/ddg35/bg71/dg11/3g16/5fffffdg13/bg69/",
  "dffffffff7fffdb7g22/d7g11/7ffff"]

/-- Packed bitset 35 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask35 : Nat := sunMask% [
  "fffff5g42/3g36/7ff5f37ff11f7g16/bg12/7g10/77ff5ff7fff7g13/dg33/dg31/5ffffffffddf7fffdf",
  "ffffff7g14/ddf7g11/dffdg102/dg60/7ffffff7g10/7g12/dfffd7fffffffff7g20/7ff7ffdfff5g13/7",
  "ff7g11/77g12/77ff7g19/ag101/2ffff7eg42/7g11/7fff3g18/3fff9g26/5fff7ffffdg23/b7f7fff7g4",
  "45/7g16/66g29/6g15/7g34/effffffff7ff7g25/6fffeg89/dg35/dg37/e4fffff6g10/67fff7g18/6eff",
  "f7g19/7ffff7ffffff7g22/eg17/75g40/ag12/dg10/2eg28/3ffffff7g16/bfffff3ffffff7g10/6g329/",
  "7g17/7fffffbg27/7g35/5g17/dg19/2g17/eg23/7fff3g29/bg17/7fffffff3fff3g13/6fff6g59/effdf",
  "f5g20/dffdg35/4g17/6g452/5g29/dg41/5fff9fffffdfffffff7g29/7fffffffff7g18/eg35/bdg26/dg",
  "11/cg13/afffffffffd5f7ff77g10/7ff7fff7g19/6g22/77ffff7fffeffeff7g25/7fff77g24/7ffff7g1",
  "2/77ff7g19/65ffff6g11/a7ffa3g12/6ffffffdff9bg19/7ff7f77fff7f7ffdg13/eg48/6fffff6g23/eg",
  "11/eg29/7g35/7g179/7fff7g41/bg43/7g39/dg47/dg40/7g30/7g16/5g19/bg21/bg47/dfffff93fffff",
  "dg12/bg27/7f"]

/-- Packed bitset 36 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask36 : Nat := sunMask% [
  "g48/bg15/dg23/dg24/dffffffdffffdg58/bg83/dg54/dg61/efffdg23/bfffffdg17/dfdg27/dg13/dg1",
  "4/dg42/dfffffdg11/dg24/9g11/9fffffeg11/bg51/dg31/8fffffeg611/eeg29/eg50/eg131/dg11/dg1",
  "1/bg11/dg25/9g11/bdg11/dfffdbg23/ddg40/bg22/dg12/9dg35/dg16/ddg88/cdg155/dg23/dg21/bff",
  "fffffdg23/dffdg23/bg11/dg25/9g33/bg19/ag41/8g17/cfffeg37/9g29/9g15/eg37/9g17/bfffeg614",
  "/dg11/dg17/dfff9g47/dfffffdfffffdg17/dg23/dg48/bdg26/dg11/dg12/dg10/ddffffdg32/cfffffe",
  "g22/ddfffdffffeffeg38/ddg18/dffffdg12/ddg22/dfffffeg10/dbfffbbg12/efffffffffebg34/df8g",
  "60/efffffeffffcg17/ceg88/eg11/bg11/ag11/afffffeg17/efffffaffffbg22/dffffffffeffdg25/de",
  "ffdfffffffag24/eg45/bg83/dg107/dg11/bg162/"]

/-- Packed bitset 37 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask37 : Nat := sunMask% [
  "ffffffbg28/bg12/bfffffbffffbg30/bfffbbg227/bg71/bg17/bg168/bg11/ag101/afffffeg600/effe",
  "fffffffaeg29/efffbg11/bg34/effffffbfffffbg28/eg11/bg101/bg11/bg25/bg11/bg16/bbg23/bfff",
  "fbg24/bg89/ag23/bg29/bg47/eg184/bg17/bg41/bg11/bffffbg41/ag13/eg15/bg19/ag59/efffag29/",
  "bfffffffag17/eg11/bg11/eg33/bg25/afffag13/efffeg11/ag47/ag35/bfffffeg23/ag17/eg528/bg1",
  "7/bg54/efffffbg29/ag39/eg68/eg32/effeg106/eg11/afffag13/ag10/bg41/bg55/efffffeg22/eeg7",
  "0/eg17/eg23/ag11/bfffffeg17/efffbfaffffbg41/bg19/eg10/eg40/bg29/bg41/bg149/bg11/bg162/"]

/-- Packed bitset 38 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask38 : Nat := sunMask% [
  "77fff7bg18/3fffff3ffbg13/3fffffbfff33g15/bbbffffff33f77fbfffbbf7g11/bff73g12/77f77ffff",
  "fff77f77g31/77fff7f7g10/77g35/7g11/7g11/7ff77g10/7777ff7g34/bfeg11/bg23/ag33/7g50/7fff",
  "f7g12/7ff77777fff777f7f77ff7f7g12/7fffffffff77g18/77f77ffff7f7g13/7ff7g11/7777ff7fffff",
  "ff77f77fffffffag11/affffeg12/ag11/7g35/bg12/eg22/2ffff6fefff6g37/3ffff77f7f7f7ffb3ffff",
  "ff3bffff3ff7f337ff3g10/bbbffffffbff7bff7f3f3fff7g20/7ffb37f7f777g444/77ffffafffaffffff",
  "f26ffffaffffbg19/afffbfffffff3ff33g18/bfffbfffff7ffff7effffffff3f33g25/6ff76g11/bg20/b",
  "g17/bffffffffbg14/bfbbffffffffbfffffffbg15/bfbbg10/bbg37/e6fffef6fff7ffffff67fffefffff",
  "f66fffeffffff76fff6g18/7ffffff7fffff7g11/7g10/7ffff7g12/77ffff77g22/7g11/affbffffffffe",
  "ag40/bffbfff7f7g11/bffffffff3ffbg14/6ff7g151/effff7ffffffff7f32ff3fff7fbf7f3f7f7f7ffff",
  "fff3fffbfffffff7fffefffffffbfbaffffffffbffbff7f7f3f7g13/b33g10/6ff7fff6g31/7ff3fb3fff3",
  "f7f7f773f7b3g12/7ff777bbffbbg18/33f73g10/7fffffffff7g14/3g14/7f7ff6fffffffff3fffffff2f",
  "ffefefffef7fffbfeg11/3g11/7fff3g11/ag17/bg17/7fffffff3fffbf6g11/6fff6g11/ag20/bffbg23/",
  "26fbff3g29/b7ffffeffffffffbfff7g10/26fffffeg10/6fffffffbg11/37f33ff7fff7fffffffbf3f7ff",
  "ffff37fffb7ff73bfbff33g25/7f3f3f7f7fffffffff7fff7ffffff3fff37g13/7ff7g433/6g23/afffef3",
  "ff7g15/6g10/bbfffeg18/7ff7fffffffff7f7effffffffbfbg11/b7777f777g10/6ef7fff6g19/6fff7g1",
  "9/7fffffff767f6ff76fffffffeffeg10/77ffff777fff7eg24/7g13/7f76e6ffff6g12/67ff776fffe3ff",
  "ffffa3ffa2g12/2ffff6ffffbbffffffeffffbffffffb3ff7ff7fff7f7g33/effffff67ff6e7g17/76ffff",
  "72fffb77f7ff77f7ffffffffeafffbg19/bfffbfffffff3f7fff7f7fffff7fffffffff3fffbffffff6ffff",
  "f67g10/67g153/7g13/7f3f7fffffff7f7fbfbg19/7fbfbfffbg19/bg23/7f7f7g11/7g13/7fffffffffeg",
  "15/bbefffff3fffffffff3f6g34/eg11/3fffff7g18/bfffffffffbf6g15/76eg144/"]

/-- Packed bitset 39 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask39 : Nat := sunMask% [
  "f7fff7g19/bfffff3ffbg13/bfffffbfff3bg16/bfffffff3fff7ffffffff7g11/bg17/7ff7fffffff77g3",
  "4/77fff7g61/7g11/7g17/7g51/bg126/7ffffff7fff7g11/7g12/7fffffffff77g18/7fff7ffffff7g28/",
  "77ffff7fffffff77g22/affffeg60/bg35/2ffff6g43/3ffff77fff7f7fff3fffffffbg10/3fff3g19/bff",
  "ffff7fff3g28/37f7ff77g445/7g16/66g29/efffbfffffff7fff3g18/bg15/effffffff7ff7g25/6g36/b",
  "g17/bg112/e6fffef6fff7ffffffe7fffeg18/7efff6g18/7g12/7g82/eg12/bg40/bg29/bg335/bg33/7f",
  "bg23/bfff7g35/7g37/2g15/bfeg23/7fff3g11/ag17/bg17/7fffffff3fffbg13/6g749/afffff3g18/eg",
  "10/bbg22/7g40/7ffff77g13/7fff7g19/6fff7g28/effeff7eg28/77g29/7g13/7fffffffff7g12/67fff",
  "76ffff3ffffffa7fff2g12/2ffffeffffbbffffffeg11/bfff7ff7fff7f7g45/eg19/6fffff2g23/eg41/7",
  "g17/3g17/7g179/7fff7fffffff7fffbfbg23/bfffbg43/7g29/7g27/efffff3g11/eg34/eg11/3fffff7g",
  "48/eg144/"]

/-- Packed bitset 40 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask40 : Nat := sunMask% [
  "f7g23/7fffff7g26/7g25/7fff7ffffffff7g14/7g13/77g10/77g34/77fff7g61/7g11/7ff7g11/7ff7g5",
  "1/bg23/bg102/7ffffff7g10/7g17/7fffffffff77g18/7fff7ffffff7g28/77g12/77g10/eg11/effffeg",
  "73/eg22/6ffff6feg593/7ffffafffafffffff66ffffaffffbg19/efffbfffffff3ff33g18/bfffbg11/ef",
  "fffffff3ff3g25/6g167/eefffef6fff7g18/eeg10/76fff6g18/7g12/7g82/eg11/ebg40/bffffff7g22/",
  "3g335/bg11/7g21/7fbg23/bfff7g35/7g37/6fffffffffef7fffffeg23/7fff7g11/eg35/7fffffff7fff",
  "ff6g11/6g749/bfffff3g29/bbg22/7g24/bg15/77fff77g13/7fff7g19/6fff7g28/eff6ff7eg28/77fff",
  "feg48/7g12/7ffff77ffff3ffffffaffffeg12/2ffffeffffbbffffffeg11/bfff7ffffff7g42/eg24/7ff",
  "fff3fffff7g59/7g17/3g197/7fff7fffffff7fffbg25/bfffbg43/7g29/7g27/efffff3g11/eg34/eg11/",
  "3fffff7g48/eg144/"]

/-- Packed bitset 41 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask41 : Nat := sunMask% [
  "fffff7g42/7fffffffff77g28/7g37/7g11/7fff7g36/7g12/7g63/77g10/7fffff7g36/eg11/bg23/eg10",
  "2/7fff7fffffff7ffff77g27/77g22/7g23/7g11/77g12/7fff7fffffffeg11/eg29/7g71/2ffff6fffff6",
  "g594/afffefffffff6eg29/efffbg10/73g34/eg11/7g25/6fff6g11/bg65/bg35/bg11/bg37/eefffefef",
  "ff7ffffff6g23/7efff6g54/7ffff7g54/ag53/bg29/bg17/eg159/7g11/2g12/3g17/bg22/ag11/bfffff",
  "fbg16/bg11/6ffffff7g36/bg11/7g17/7fff7fbg27/7g35/7g29/3fffffff6fffeg11/bfeg11/bg11/7ff",
  "f7g11/ag17/bg17/7fffffff3fffbf6g11/6fff6g11/ag23/bg23/6fffff3g29/bfffffeg23/2g17/6g601",
  "/bfffff3g29/bffffeg34/eg23/777fff77g10/7g26/efff7g28/67feff7efffffffeffeg48/7g16/7g23/",
  "7f7g11/ag17/2fffffffffbfffffffeg15/7g73/7effff7eg22/eeg70/efffff7g11/6g172/7g11/bg23/b",
  "fffffbg47/7g11/7g40/bffffff3g11/eg34/eg11/3g24/bg11/eg16/7eg144/"]

/-- Packed bitset 42 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask42 : Nat := sunMask% [
  "g179/7g77/7g51/bg13/bg57/7g50/7ffff7g12/7fffff7fffff7ff7f77g28/7g27/7g31/77g11/7ff7fff",
  "fffffeg90/eg22/6g605/afffefffffff6effffag24/eg49/7eg10/3g26/6ff7g12/bg47/bg17/bg16/bg1",
  "7/bbg49/effffefffff7g30/7ffff6g126/eeg40/bg20/bg181/eg15/bag30/bg11/eg10/ag18/bg15/bbg",
  "55/bffffffff7fffff7g17/7ffbg38/7g41/7ff6g17/6g11/7fffffeg23/7g59/7fffff6g11/6g725/6g23",
  "/bfffff3ff7g26/bg38/7g25/77ff7f7g37/efff7g28/effefff6fffffffeffeg22/7eg40/7fe6g23/7g29",
  "/2fffffffffbfffffffeg65/7g29/7ffffbg18/effffbg59/bffffff6fffff7g11/6g154/7g15/bf7fffff",
  "ffff7fbg21/7fbfffffbg47/7g35/eg15/bfffffff3fffffffff3feg46/bg24/bg27/7feg144/"]

/-- Packed bitset 43 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask43 : Nat := sunMask% [
  "9ffaffffffffbdf8f9bdfcfdddfcfdfffffffdfcfdffffff9df8f9bffaff9ffdf9fdf9ffbffafbfdf8fbdd",
  "fag11/8f9ddf8f99ff8fdfffefb9df8fd9ffaf9g18/9fc8a98ef8f9aeefa9ceccedffffffefe8a9fee8a99",
  "fe8a9fefaaffff9e9ffd9fdaeeaebfef8abcfc8effffffffec8a99fd9b98fc8fdfeeaab8ecaa9cecced8fc",
  "fadffffff8ef8a99ce8a98cf9a9acece9ddfdfdg12/8ce8a9beeaabaeeaaf9df9f9fff9ffaeeaeb8ffcabe",
  "feaaffffffffdeae9afeaab8fe8adfdfbb98ce8a98ce8a9feffedffffff8ec8a99dcfa98cf8a9ffffffccc",
  "eedffffffadeaa99ee8e99dc8f9aeeaaf8cf9e9fdddfdaeeaeb8ccfabcfc8affffffffcc8af9dd9b98fc8a",
  "dfcc8af8ce8a99dd9b98ecfb9ffffffaefaaf9cc8ff8cf8afbceeafccffefffffffaff8af8fe8ag13/8cf9",
  "efffffffbfffff8cc8bfddc8affffffffcf8bfffffffcfcceffcd9afccf8afcfc8af8ecfag151/8ecaa9ff",
  "ffff8cfce9acecadeeeeefffffffafe8a9ace8a99cc8a9aefaaffcffe9fdd9fdaeeaeb9fd9bfefc8afffff",
  "fffdc8a9ccccfdcfccedffffff8cc8a98cf8a98ecff9ffffffffcff9fdcfa9fdffa9fdffb9fdcfedg13/de",
  "fadfddfa9ffefaffdffe9fddfbdffefeffdcfag15/efabfdcfa9ffcfadfddfa9fdcfa9fdffa9ffcfb9ffff",
  "fffec8fbddfcff8df8fbacecfbcccfffffffffadfdfbffe8fbfeeeffffffff8cf9fffdd9fffeeafb9fd9fb",
  "cdc8g11/cfb8cc8ff8fc8fffccfff8fc8fb8ce9fb8fdffbffffffcfc8a9fcc8a9aefaabacfca9ccfceg13/",
  "8ce8ab9ec8f9aeeaaf8cfdfbfdfbbdfeeeef8cccabcfc8affffffffccced8cc8a9cffffdfdd9b98ccafdae",
  "eaabdecfedg12/9fcce9fff8f9acece9g18/cceced9cc8e9eeefefcffdedfffbffaeeaeb9dd9fbcdc8efff",
  "fffffce8ff8cc8e9dfcceffcc8e98cc8e9aeeaeb8ecfe9g12/9ce9a9aefbabaceda9g12/ade9f9cdfdfd9c",
  "e9a9aeebffccfbeffdf9bdaeebeb9df9bbg13/ce9a9fdffb98fe9affce9a9fce9adcceded8eefa9ffffffd",
  "fd9bbdecab9aefbfbacecbbdcccfdffffffbde8b98ce8b99ccab9eeeabfffffffffddfdaefafb8cc8bbdfc",
  "8bffffffffeeafbccdcff8fc8bdffffff8dc8bf8fc8bd8fcff9ffffffcfc9a99fc8af9ff8a9ffffffefcce",
  "dffffffaff8ed8fe8e99fd9bfafebaf8ff9e9ffd9fdafeaebbfeaabcfcfafffffffffccfdffc8a9cffcfdf",
  "fc8e9affaab8fc8a9cfffedg150/9ffdb99fdcad8cfcb9aceda9g12/adeca99ceea9beeeabfeeeaf8cfdf9",
  "fdddbdaeeeefccccffcdccaffffffffccca98dcca98ffeadfcccfd8ccca98dcca98edfa9g13/ceca9dcfcf",
  "9fcefb9g13/decaddcecabdceca9feefaffeffebfdffbdffffffdceeabg13/cecabdcfce9dfecadfcecedd",
  "ceceddceca9defffdg296/c8b9ffc8b9fffbb9fffcf9ffeeg10/e8b9ffeab9ffc8b9ffeebffff9f9ffd9bd",
  "ffeefbffc8bbffc8bfffffffffeeffffe8bfffffffffd9f9ffc8bfffc8bdffcfb9g150/8ecaa99ccfafccf",
  "cedacfca9ccceedffffffadf8b9cceaf99cc8b9afeaaf8cf9fbfdddfdaeffeb9cc8abfdf8bffffffffce9a",
  "fcccced9fc8adfcc8a98cffa98ccca99fdfb9ffffffdff9bbfdd9b9fdf9b9ffffb9ddfdfdfffffffdf9b9g",
  "10/bbffffffddf9f9fdddbdfffbffddd9fbdfddfffffffffdd9b9dddfb9dfd9bdfdf9b9ddd9b9ddd9bdffd",
  "fbdffffff9ef8ad9cf8b9fcf8a9bcfea9fcfeedg12/9ff8a99cf8e9befaaf9cf9e9fdfdbdffffffdcf8abd",
  "dfcag10/bb9bcf8a99ff8bdfcfceddcffa99cf8a99fffb9ffffff9ff9b9bfeaabffffffbffdb9cfeceg13/",
  "9ff8a99ff8b9afefaf8ff9e9fff9ffafeaeb8fe8ffcfe9afffffffffe8a98fe8a9cfe8afffe8a9afe8a9af",
  "eeabafefa9ffffffdfddffddddfffdfdfffdffffdddg10/dffffdffdffddddg15/dddffffffffddddffddd",
  "dfffffffffdfdffddddffdfddfffdddfffffffffdddg20/9ce9a9fcf9a9bffdbdccfdedffffffafebabafe",
  "9a99ce9afaeebaf8cfde9fff9bfeeebebaeebbfcfe9bffffffffce9a9aeebab8fe9adfcededffffff9df9f",
  "bg12/eefaaffeeeefeffaabffffbbeeeeefffffffefeaabeeebaffefaafeefaafeefbfbfffbffeeefebeee",
  "aabefeaaffffffffeeaabefeaabeffeaffeeaabfffffffeeeabeeefabffffffcecfa9feeaab8ef8a9g18/a",
  "de8a98ce8a9bcc8a9fffaef8ff9f9fdd9bfafeaeb8cc8abcdc8affffffffcc8ad8ce8a98ff8adfcffa98fc",
  "8e98cf8a9fecfabffffff8ecfabfccfa9ccffedacffa9eccfedfffffffdefa98cefaf9ccfe9aeefaffffff",
  "9fddfbdbffffb8cffabg13/ccfa98ccfa98fcfadfcdfa98cffa99ddfbdg12/"]

/-- Packed bitset 44 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask44 : Nat := sunMask% [
  "9ff8ffffffff9df8f9bdfcf9ddfcfdfffffffdfcfdffffff9df8f9bffaff9df9f9fdf9fdbffafbfdf8fbdd",
  "f8g11/8f99df8f99ff8fdfffafb9df8f99df8f9g18/9ec8a98ef8f9aeefa9ceccedffffffafe8a9fee8a99",
  "fc8a9fefaaffef9e9ffd9bdaeeaebfef8abcfc8affffffffec8a99fd9b98fc8fdfeeaab8ec8a9cecced8fc",
  "fa9ffffff8ef8a99ce8a98cf9a9aceca9ddfdfdg12/8ce8a9beeaabaeeaaf9df9f9fdf9ffaeeaeb8cf8abe",
  "feaaffffffffce8a9afeaab8fe8adfdf9b98ce8a98ce8a9feffedffffff8ec8a99ccfa98cf8a9ffffffccc",
  "cedffffffade8a98ce8a99cc8f9aeeaaf8cf9e9fdddfdaeeaeb8ccfabcdc8affffffffcc8af9dd9b98fc8a",
  "dfcc8af8cc8a99dd9b98ecfb9ffffffaefaaf9cc8ff8cf8afacecafccffefffffffafe8af8fe8ag13/8cf9",
  "efffffffbfffff8cc8bfcdc8affffffffcf8bfffffffcfcceffcd9af8cf8af8fc8af8ecfag151/8ec8a9ff",
  "ffff8cf8a9aceca9eeeeefffffffade8a98ce8a99cc8a9aefaaffcffe9fdd9fdaeeaeb9dd9bbcfc8afffff",
  "fffcc8a9ccccfdcfccedffffff8cc8a98cf8a98ecff9ffffffffcff9fdcfa9fdffa9fdffb9fdcfedg13/de",
  "fa9fdcfa9ffefaffdffe9fddfbdffefeffdcfabg14/efabfdcfa9ffcfadfddfa9fdcfa9fdffa9ffcfb9fff",
  "ffffec8fbdcfcff8cf8fbacecfbcccfffffffffade9fbffe8fbfeeeffffffff8cf9fffdd9fffeeafb9dd9f",
  "bcdc8g11/8fb8cc8ff8fc8fffccfff8fc8fb8cc9fb8fdffbffffff8fc8a9fcc8a9aefaabacfca9ccfceg13",
  "/8ce8a99cc8f9aeeaaf8cf9f9fdd9bdeeeeef8cc8abcfc8affffffffccced8cc8a9cffffdfdd9b98cc8f9a",
  "eeaabcecfedg12/9fc8e9fcf8f9acece9g18/cceced9cc8e9eeefefcffdedfffbffaeeaeb9dd9fbcdc8eff",
  "ffffffcc8ff8cc8e9cfccedfcc8e98cc8e9aeeaeb8ecfe9g12/9ce9a9aefbabaceda9g12/ade9f9ccfdfd9",
  "ce9a9aeebff8cf9e9fdf9bdaeebeb9df9bbg13/ce9a9fdffb98fe9affce9a9fce9a9cceded8eefa9ffffff",
  "9fd9b99cc8b9aefbbbacecb9ccccfdffffffade8b98ce8b99cc8b9aeeabffffffffdddfdaefafb8cc8bbcf",
  "c8bffffffffeeafbccdcff8fc8bdffffff8cc8bf8fc8b98ecfb9ffffff8fc9a99fc8af8ff8a9ffffffcfcc",
  "edffffffaff8a98fe8a99fd9bfafebaf8ff9e9ffd9fdafeaebafeaabcfcfafffffffffccfdffc8a9cffcfd",
  "ffc8a9affaab8fc8a9cfffedg150/9fddb99fcca98cfcb9aceda9g12/adeca98ceca9beeeabfeeeaf8cfdf",
  "9fdddbdaeeeebccccffcdccaffffffffccca98ccca98ffcadfcccfd8ccca98ccca98edfa9g13/ceca9dcfc",
  "f9fcefb9g13/deca9dceca9dceca9feefaffeffebfdffbdffffffdcecabg13/ceca9dcfca9dfecadfceced",
  "dceceddceca9defffdg296/c8b9ffc8b9fff9b9fffcb9ffeeg10/e8b9ffe8b9ffc8b9ffeabffff9f9ffd9b",
  "dffeafbffc8bbffc8bfffffffffeaffffc8bfffffffffd9f9ffc8bfffc8b9ffcfb9g150/8ec8a99ccfa9cc",
  "fcedacfca9ccccedffffffade8b98ce8f99cc8b9aeeaaf8cf9f9fdddfdaeffeb8cc8abfdf8bffffffffcc9",
  "afcccced8fc8adfcc8a98cffa98cc8a99fdfb9ffffffdfd9b9fdd9b9ddf9b9ffffb9ddfdfdfffffffdf9b9",
  "g10/bbffffffddf9f9fdd9bdfffbffddd9fbdfddfffffffffdd9b9dddfb9dfd9bdfdf9b9ddd9b9ddd9b9ff",
  "dfb9ffffff9ef8a99cf8b9fcf8a9bcfca9fcfcedg12/9ff8a99cf8a9befaaf9cf9e9fdf9bdffffff9cf8ab",
  "ddf8affffffffdf9b99cf8a99ff8bdfcfced9cffa99cf8a99fffb9ffffff9ff9b9bfeaabffffffbffdb9cf",
  "ecedg12/8ff8a99fe8b9afefaf8ff9e9fff9fdafeaeb8fe8fbcfe9afffffffffe8a98fe8a98fe8afffe8a9",
  "8fe8a9afeaab8fefa9ffffffdfddffddddfffdfdfffdfdffdddg10/dfdffddfdffddddg15/dddffffffffd",
  "dddffddddfffffffffdfdffddddffdfddfffdddfffffffffdddg20/9ce9a9fcf9a9bdfdb9ccfdedffffffa",
  "febab8fe9a99ce9afaeebaf8cf9e9fdf9bdaeebebaeebbbcfe9bffffffffce9a9aeebab8fe9adfcededfff",
  "fff9df9b9g12/eefaabfeeeefeffaabffffbbeeeeefffffffefeaabeeebaffeeaabeeeaafeefbfbfffbffe",
  "eefebeeeaabefeaaffffffffeeaabeeeaabeffaaffeeaabfffffffeeaabeeefabffffff8ecfa9feeaab8cf",
  "8a9g18/ade8a98ce8a99cc8a9fefaaf8ff9f9fdd9bdaeeaeb8cc8abcdc8affffffffcc8a98cc8a98ff8adf",
  "cffa98fc8a98cf8a9fecfa9ffffff8ecfa99ccfa9ccffedacefa9cccfedfffffffdefa98cefaf9ccfa9aee",
  "faffffff9fddfbdbffffb8cffabg13/ccfa98ccfa98fcfadfcdfa98cffa99ddfb9g12/"]

/-- Packed bitset 45 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask45 : Nat := sunMask% [
  "g13/dg10/dg35/dg18/dfffffdg16/ddg52/eeffffeeefffefefffffffffefefffffffbfffefbg26/effff",
  "efeg10/eg10/efeg21/efeg10/effeffdfffffcffffffefeffdg17/dffafffefaffffffffdg24/eg13/eff",
  "fefffffeg11/efeg20/eeffffdg16/edefffffffffefefag20/dffeg14/cffefefeg13/efffffffefeffff",
  "fffffefefffffffffefeg13/efdfffffdfffeg23/efcfffag31/efefffffeg21/efefefffffffcg11/efeg",
  "154/eg10/ecffffeeffeg17/ag11/effffffffeg35/dffffccffffefffefffffffcg11/eeg12/eg13/efff",
  "ffffffeg19/efffffag11/eg15/efeg23/bfffeg51/efefffffefffffffffeg13/eg33/cfeg15/cfeg15/e",
  "fefffffffffeg18/dffffffffeffeffeg20/cg17/dg20/eg17/eg61/efefeg37/dfffeg19/cfeg15/cfeff",
  "fffefefffffffefffeg125/bg49/eeffffeg23/ceg40/dg23/eg23/eg15/efdfffffdg13/eg13/efdfffff",
  "ffffbfffffffdg19/efefdfeg17/eg195/dg33/bfffffafffffffdg19/efffffeg15/cfefbfeg11/cfefef",
  "ffffffeg23/dg29/dg415/eg11/efbfffffbfffefbg33/eg17/efbg182/eefeg19/cdefffffffffedffbfc",
  "cg16/dcg17/cefeffdg11/effefccg47/dg29/dg14/bfffffffddg17/dffffdg35/dg24/effefdffffffef",
  "feffeffeg19/dfffafffffeffffffffeffeg14/cffffddg34/dfffeg43/efeg19/bfffffbg25/efeg25/bf",
  "ffefffffffffeg36/dg10/ddg11/dffffdg36/dg17/dffffddg78/efffffffbfffefag11/eg21/eg13/eff",
  "fefbfffefeg47/efffffffffeg11/effffeffbg14/eg24/eg10/effefffffbfffffeg20/eeg11/efffffff",
  "ffdfffeg19/efefafcfffafffffafffffffdg17/efefefdfeg13/efdfffbg15/efefffffffffeg11/efeg1",
  "3/eeffeg14/defafeeffbfffefeg25/ecffeg14/cffffccefbfffefffffffffcfffeg19/"]

/-- Packed bitset 46 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask46 : Nat := sunMask% [
  "g163/eeg17/eg40/eg30/eg34/effeg38/dffeg39/eg17/eg19/eg26/dg18/eg11/efag38/cg30/eg23/eg",
  "13/eg35/efefffeg31/efffffffeg45/efeg154/eg16/eeffeg17/eg62/eg42/eg23/eg37/eg15/efeg27/",
  "eg59/efffffffffeg65/efeg27/eg30/effeg20/eg38/eg83/eg41/eg47/eg11/eg181/eg23/ceg88/eg15",
  "/eg21/eg13/efdg17/dg19/eg23/eg269/eg37/efffffffeg53/dg429/bg45/eg17/eg334/dg52/ddg17/d",
  "g65/effffdg35/dfffeg14/effeg14/cfffffdg244/dg36/dg102/eg47/eg203/eg33/efefffcg35/efeg5",
  "3/eg49/bg38/dg64/"]

/-- Packed bitset 47 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask47 : Nat := sunMask% [
  "g164/efffffeg11/eg11/efbg57/eg34/effeg38/dffeg39/eg13/efffefffffeg13/eg26/dg18/eg13/bg",
  "23/eg14/cffeg17/efffffffffefffffffffeg27/efdg33/efdfffag31/efefffffeg23/efffffffffcg26",
  "9/dg43/eg23/eg25/ag11/eg15/efeg27/eg59/efffffffffeg65/cfeg58/effeg20/eg38/eg81/efeg41/",
  "eg21/eg15/efefffffffefffffffefffeg181/eg23/ceg104/eg21/eg13/efdfffffffffbfffffffdg19/e",
  "feg21/eg229/bg13/dg25/eg15/cfeg15/cfffeg489/efbfffffbfffefbg33/eg352/dg52/ddg17/dg65/e",
  "ffffdg35/dfffffffffeffffffffeffeg14/cg44/eg43/eg21/bfffffbg25/eg107/dg36/dg17/dffffdg7",
  "9/eg11/efbg33/eg23/eg79/bg133/efffefdfffafffffefffffffdg17/efffeg17/eg23/eg59/bfffffbg",
  "32/dg17/dffffdg41/"]

/-- Packed bitset 48 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask48 : Nat := sunMask% [
  "g13/dg46/dg101/efefffefefffffffffeg47/eg23/efeg21/efeg10/effeffffffffeffffffefeffdg17/",
  "dffeg39/eg17/eg46/dg18/eg52/cg30/eg23/eg25/eg23/efefffeg31/efffffffeg21/eg23/efeg193/a",
  "g61/cg17/dg11/eg27/eg47/eg17/eg79/efefffffefffffffffeg47/cg17/cg29/eg18/dffffffffeffef",
  "feg20/cg38/eg79/eg65/eg17/eg203/eg65/dg23/eg39/efdfffffdg27/eg19/dg19/efefdfeg17/eg269",
  "/eg17/efffeg23/eg23/dg29/dg415/eg13/bg45/eg352/dg29/dg22/ddg17/dffffdg60/effefdffffffe",
  "ffeg25/dfffeg14/effeg14/cg221/dg10/ddg11/dffffdg36/dg22/dg105/eg21/eg203/efffffffffdg2",
  "9/cg35/efeg53/eg13/eg35/efeeg34/edffeg20/effffffeg33/"]

/-- Packed bitset 49 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask49 : Nat := sunMask% [
  "g85/dg76/efefffefefffffffffefffffffffbfffffbg55/eg39/eg15/efeffdg17/dffeg53/efffeg41/e",
  "ffffdg18/eg34/dffeg14/cffeg17/eg83/efffffag31/eg29/eg197/efffeg17/ag61/dg17/dg25/eg23/",
  "eg25/bg11/eg15/efeg23/bg55/efefffffefffffffffeg65/cg48/dg11/effeg20/eg38/eg79/efeg81/c",
  "feg145/bg49/efffffeg89/eg39/efffffffdg13/eg13/eg11/bfffffffdg19/efeg21/eg195/dg33/bfff",
  "ffbg49/cfefbfeg11/dg35/dg29/dg415/eg262/effeg19/cfefffffffffedfffffcg16/dcg17/dfffffdg",
  "11/eg53/dg29/dg22/ddg17/dg40/dg24/effefdg35/dfffeg14/effeg14/dg88/efeg19/bfffffbg115/d",
  "dg11/dffffdg36/dg17/dffffdg93/bg51/efbg80/effbg59/bg73/efffafcfffafffffbfffffffdg17/eg",
  "21/eg80/dffffffffbg32/dg17/dffffdfffbg13/dg23/"]

/-- Packed bitset 50 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask50 : Nat := sunMask% [
  "9ffaffffffffbff8f9bfffffdffdfdfffffffffcg13/9fffeffbffdfbg15/ag17/affffffffbff8fdfffef",
  "f9ff8fddffefdg20/dfff9ffbffafefbfcfceg10/eabfffffbfffffbg10/bg17/abfffdg11/daffbffbfff",
  "fdfffffeaff9fceffdfcg16/efae9g14/eeeg20/cffe9ffffffffeeg24/eg14/dfae9ffeafbfffaeffffbf",
  "bffeee9fceefdg12/9fffb99ddffbg12/ddfffdffffffbdfbb99ffff9fddff9ffffff9ff9fbg13/ddfbfff",
  "ddg10/dfbf9fd9f9dfd9bdffd9ff9df9f9g18/affeaf9fcdffbfffffbfeeafcg11/affeaf9fffag13/affd",
  "g14/cfcebfffddg11/eg20/cffcffefccg158/8ffebfffffff8ffcfdaffceg13/affcafeg21/ebg12/dfff",
  "bg16/eb9dffcfdcffcedfffffffffcf9dffdfdg158/d8fbfffdffbffafbacecffffefffffffffedfdfffff",
  "ffbfeefffffffff8df9g14/dfdffffdfdg11/efb8fcaff9ff8ffffcfff8ff8ffccedg16/d9f9fdd9fdfffa",
  "fffcfeeffcfcg15/cfffffedff9fffffffdfdg15/cdfefffddg11/eeg12/dffddfdfcdafdg26/cdfffffff",
  "faeeeeg19/ceffeffecfefffefffcffdeg21/ddfffffffffefaff8fc8ffdfdcefffc8ff8ee8efeeeg21/9f",
  "f9f9fffbfbbg17/bff9fdg18/dffbg35/bfbfffff9bffbfffffdfdfff9fdg18/dfd9bbfeebffaffbfbadfd",
  "bffecdffffffffbfeffb8efff9fddff9eg23/dfdbffffdg12/bfbcfdfffafd9bdg14/ddfdg12/cfd9abfff",
  "9ff9ff8bbffffffffddg11/8efefffefffffbfefffff8ff9ebg14/eaafffdg11/dfffffcg11/c8fbaffaeb",
  "cfccg158/9ffdbf9fdfff8ffcbg19/bffdbfbeffaffeffaffffeffeefdg14/dfdg21/8fccffaffefffffff",
  "f8fcfefdfccg29/dg23/dffdfffffffffbg25/dfffbg17/bfdffdffdffdfffffdg316/c8fbffcffbfffbf9",
  "ffffffffeg11/e8f9fffffbffcff9ffeffffff9fbg14/cfffffddg28/d9f9g168/cfcfffbfcffffffeffac",
  "fdffcfceffffffffaff8fffcfffffcffffefeefffcf9g14/dddffffdfdfffffffffcfbffcfccff9ff9ffff",
  "d9ffffffffcdccg17/9fbfdddfdfff9f9g19/df9f9g11/bffffffddfbfbg12/dddbffffddg10/dbffffdff",
  "ddfd9fdfff9f9ddd9f9fdfdfdg12/9effaf9ffffbffffbbbcffaffcg16/9fffa9fdffe9ffffffbeffebg12",
  "/ddffbg17/bdffffffbg11/ddffe9g36/bffdffcfecg18/afffffbbefefffbffbebg12/cfeag18/bb8ffff",
  "9cff8bfffeaf9ffffffefeeg14/dfdffffddg10/dffffdddg10/dffffdffffffddg27/ddg17/dffffdfdff",
  "fdfdg16/ddg21/9cedf9fffdb9bffdbfecfdfdffffffefefeffffffffeefafefefffaeffebg12/eeefbfff",
  "fdfffffffffeffebffeffbcffdedffedfdffffffddfdg21/eg14/bffefeg11/aabfeffag10/efffffbfbg3",
  "1/efaaffffafbfffeeffffafbfffffffefeg14/cfdfa9fffffbfffcb9g18/affca99fffa9ffdfaffffeff8",
  "ffdfbg12/cfdeeg16/eag11/adfffffd8fdce9g18/9fffbbfffffbdffffdbdffbg14/dffb9bdffbffddff9",
  "g24/ddffbg14/dfff99fdfff9fdfbdfffff9bffffbddfffdg12/"]

/-- Packed bitset 51 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask51 : Nat := sunMask% [
  "g53/dg71/dg44/eg11/eg13/bg69/eg26/9g37/dfff9g49/dfffdffeg14/bffeff9g23/9fdg32/bbg11/dg",
  "58/bg12/dg24/dg33/efdfffag31/efeg39/cg268/ddg22/9g167/bg20/efffffffffeg10/bg13/dg23/dg",
  "16/cfeg11/eg32/dfdfffdfffffffeg23/cfffffffffdfffffffdg17/eg20/eg18/dfffffdg60/cfffefff",
  "efefffffffdfffeg37/cfefffffffefffffffefffeg168/bg12/eg23/cefffbg54/cfffffffffbg36/bg34",
  "/efefffffffffbg27/efeg21/eg11/effbg270/cfeg15/cfefeg121/dg367/eg11/effdg295/dg17/dffff",
  "fdg16/dg48/dfffdg48/ddg17/dg39/dg66/dffffbffffeffffffffeffeg14/dg40/dfffeg43/efeg19/bf",
  "ffffbbg24/efeg21/eg16/bg103/dg17/dffffdg52/dg92/eg11/eg52/eg17/effbg53/eg11/eg67/efffa",
  "bdfffa9ffffefffffffdg17/efffeg17/eg11/afffffffcfffebg58/bg12/9g25/dg17/dfffddg16/9g24/"]

/-- Packed bitset 52 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask52 : Nat := sunMask% [
  "9g52/dg59/dffffffdffffdg56/efbfffffbfffffbg63/eg32/bg50/eg40/dfffdffeg14/bfffffbg18/9f",
  "ffb9ddg32/bbfffffdfdg10/9g41/9ffffdffffbdffffffddfffdg18/bfffbf9feg15/eg11/afffefbfffa",
  "g73/cg460/bg20/eg20/bg54/efeg11/efffbg42/eg23/efffffeg50/eg89/efffefffffeg47/eg19/eg25",
  "/bg29/bg23/dg64/dg18/dfffbbg19/eefffffffffbfeffbfffffffdfff9eg47/cfffffffffbdg318/9fff",
  "bf9g29/bfffbfffffeg55/8feg15/8fffeg71/bg49/dg623/bg36/efffffcg11/cg23/dg11/cg57/dg48/d",
  "dg51/dg30/9g18/eg22/bffffdfdffedffffffbeffebg35/dg18/ddfffdg42/efeg19/afffffbbg10/ebg3",
  "6/8ffffdg11/bg31/dg41/dg52/dg47/9ceffdg13/eg28/efefffbffffbg38/effffffffdffeg34/eg17/e",
  "g17/eg104/b9g30/afffabbffff9ffffefffffffdg51/bdffffff8fffebg18/9fffbbg34/bffdfffffdfff",
  "9g43/dfffd9g16/bg24/"]

/-- Packed bitset 53 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask53 : Nat := sunMask% [
  "g162/efeg25/bfffffbg95/e9g14/efeg77/efffeffbg17/9g25/dg21/dg11/dfffffdfffffdg96/dg15/e",
  "g13/efffafdfffag31/cfeg39/dg167/eg11/efffffefffeg17/afeg35/dg22/ddg22/9g167/bg11/befef",
  "ffffeg20/bg54/eg48/dfffdfffffffeffeg20/efffffffffdfffffffdg20/eg42/dg78/dg41/cfeg56/bg",
  "131/bffffffeffffbefffffffeg14/bg36/dg23/cg41/efffebffffffdfffbbg22/efefffffffffbffffff",
  "fdg19/efeg21/eg195/dfffbg29/bfffffag49/cfeg15/dg457/eg23/eg23/effdg26/eg225/efffffcfef",
  "ffffffffeffffffcg17/cg16/dg18/cg51/bfffffdfffffbg19/dfffbg18/ddg58/dg27/efdg35/dfffedf",
  "fffedfffffffeffeg13/dg22/dg66/efeg19/bfffffbbg53/bg60/ddg11/dffffdg35/dg18/dffffdg52/d",
  "ffffbg12/dg20/efbg51/eg79/affeffag50/effeffffffbg52/bg19/efffa9dfffa9ffffafffffffdg17/",
  "cg21/eg19/dffff9g30/dg24/dfffdffffbg31/dg18/dfffddg41/"]

/-- Packed bitset 54 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask54 : Nat := sunMask% [
  "g156/dfffffffefffdfdg11/eg47/dg35/cg22/efffbg14/eg76/dfffdffeffbg14/eff9g166/bfdg13/ef",
  "efcg11/efffafffffbg13/eg17/cfffbg37/cg167/efffbfffffffcffffdffffeg13/efffafeg21/eg13/d",
  "fffbg18/ddffffdg17/dg167/bg11/bfeefffffeg20/bg54/eg17/eg28/9fddffdfffffffcffeffdg17/ef",
  "ffffedffbfffffffdg20/efffdg34/ddg29/dg40/eg36/dg10/effffffcg16/eeg27/dffffdfffffbg42/d",
  "g64/dg20/dfbbffffffeffffbfdfffffecg11/effbfffffffdfffdg24/dg25/dg331/bfffdfffcfffbg35/",
  "ag49/cfcg15/cfcfeg61/dg35/dfffbg19/dg636/cffffdg18/efffffcg11/cg16/dg18/cg54/dffdfffff",
  "dg42/ddg36/dfffffdffdg40/eg37/dfffedffffedfffffffeffeg13/dg22/dg18/dfffedg170/dg10/dff",
  "ffdddg15/dffffffddg27/dg18/dffffdfdg45/dffffdffffb9g18/efffeg19/eg21/bg17/efffeffbg61/",
  "eg14/affeffag50/effeffffffbg38/dfag11/b9g22/abffffffffdfafffffffcg17/cg41/cfdfebg162/"]

/-- Packed bitset 55 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask55 : Nat := sunMask% [
  "g162/efefffefefffffffffefffffffeg27/efeg23/efffffffffefeg37/e9ffffffdfffe9eeffeffdfffd",
  "g12/edffa9ffffbfffffffdg11/eefffbg24/efffabeg16/9g20/cffffdg18/effdg11/dfeffffffdffdff",
  "fffffdg11/eefeffcdfefffdg10/dcfffffdfffffeg45/efffag19/efffefefefag31/eg29/eg219/ag23/",
  "eg36/dcg17/dffff9g20/effffffffdffffabffffffffeg26/dg10/efffffffffefefffefeg15/efffffff",
  "afffeg14/9g23/bg11/befefffffefffffffffefffffffeffbg29/bg24/efffffefeg35/dffffdfffdffff",
  "abfeffeffdg17/effabffdff9fffffffeg20/efffdg10/ddffdfedfeg18/dg36/eg54/eg10/dg12/effffe",
  "eg56/bbg59/bg28/bg39/dfffdg11/eeffffdfcffdg11/dg36/cecg16/eefffffffffeg39/e9dfffffdfff",
  "b9ffffffffeg13/efffffffffdfbfffffffdfffeg15/efefdfdg11/dffdffcg195/dfffbfefffeg21/efbf",
  "ffffbg19/efffefdfdg17/efffffcfafeg77/dg391/eff9fffffdfffffbffffffffeg17/efffffdff9g20/",
  "effbffcfffffdg11/eg191/cfefdg11/efffeg13/edffbffdefffffdfffffffffddg10/efffefdddg16/de",
  "g50/bfdfffdffffbbg19/dg22/ddg17/ddfffdg13/dffdffdfbbg12/dg24/effefddg34/dfffedfffffdff",
  "fffffeffeg13/dcffeg18/dg66/efeg19/bfffffb9g20/eg23/eg69/dddg10/dffffdfffffffdg27/ddfff",
  "fdfdg10/dffffdfdg50/dffffbdffffffdffffdffffffefffffffffbdffffbg21/efffffffffdg13/effde",
  "fefag38/effefffffffefffafffffffeg11/efffaffeffag14/eg10/efffebg19/effffefffabeg37/cg13",
  "/bg25/cfefa9ffdfb9ffffffdg11/efefebcfeg17/dg26/9g19/effefffffffdffffdfffffffddffdg10/e",
  "ffeefbg30/bdcffeg14/ccffddecfbfffefffffffffdffffdg18/"]

/-- Packed bitset 56 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask56 : Nat := sunMask% [
  "g162/efefffefefffffffffeg71/efeg37/eg17/effdg17/dffeg104/dg71/cg76/efffeg19/efffefffff",
  "eg31/eg29/eg219/ag61/cg17/dg39/eg47/eg17/eg23/bg55/efeg15/eg65/eg43/dffffdffffffffeffe",
  "ffeg20/eg38/efffdg75/eg65/dg17/eg147/bg185/eg35/eg39/efefffdg17/cg201/efffeg81/cfbfeg4",
  "93/eg59/dg203/dg33/edfffffdg16/ddg17/dg71/dg29/dg22/ddg22/dg19/dg15/dg24/effefdg39/eg1",
  "4/effeg103/efeg141/dddg10/dg41/dg314/bg39/cg57/dg17/efeg67/eg35/effeg35/dffeg20/ecfbg1",
  "3/dg23/"]

/-- Packed bitset 57 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask57 : Nat := sunMask% [
  "g162/efffffeg11/eg71/eg39/e9g11/9eeffeg37/dg41/effffbg17/9g25/dg21/dg11/dffffffffdffdf",
  "ffffffdg18/dfefffdg10/ddfffffdg51/efffag19/efffeg37/eg29/eg219/ag23/eg36/dcg17/dffff9g",
  "34/eg36/dg10/eg17/eg42/dg23/bg11/beg17/eg65/efffffeg37/dffffdfffdffffeffeffeg27/dffdg2",
  "8/efffdg38/dg36/eg83/eg57/bbg88/bg39/dg15/efffffffdg53/dg16/eg10/eg40/9dfffffdfffb9g34",
  "/bfffffffdg23/dg13/dffdffdg195/dfffffefffeg29/bg51/dfbfeg77/dg439/dg29/dfffffdg203/dfe",
  "fdg11/eg17/edfffffdg16/ddg17/ddg68/bfffffdffffbbg19/dg22/ddg17/ddfffdg19/dfbbg12/dg24/",
  "effefddg34/dffffdfffffdfffffffeffeg36/dg66/eg27/b9g114/dddg10/dffffdfffffffdg28/dg17/d",
  "g57/dffffbdg11/dg17/dffffbg53/bg53/ag23/ag56/effffffffbbg38/dg13/bg33/dfbfffffffdg17/e",
  "g46/9g19/effeg35/eg38/cffeg14/cfffddedfbg13/dffffdg18/"]

/-- Packed bitset 58 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask58 : Nat := sunMask% [
  "g162/efffffeg47/eg35/eg39/efffffffdfffffeeffeg20/dg16/dg12/eg28/efffbg44/dg53/dg14/eff",
  "eg17/dg58/efffag19/efffeg37/eg29/eg281/cg17/dg39/eg59/efffffeg79/eg17/eg65/efffffeg37/",
  "dffffdg11/effeffdg60/dg16/edg57/eg83/eg57/bg89/bg39/dg15/eeffffdfdg51/eeg17/eg10/eg51/",
  "bg81/dfffffdg199/bg87/dfbg759/dfefdg11/efffeg13/edffbffdg16/ddg10/efffeffdg101/dg22/dd",
  "g22/dg19/dfbg13/dg24/effefdg54/effeg103/eg143/dddg10/dg41/dffffdg12/dg62/bg128/effefff",
  "ffffefffafffffffeg11/efffeg35/eg20/effffeg43/dg13/bg43/dg17/eg19/dg49/eg20/dg14/eg38/d",
  "ffeg14/cdffffeffbg13/dg23/"]

/-- Packed bitset 59 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask59 : Nat := sunMask% [
  "g162/eg17/eg35/eg75/eg13/eeffeg37/dg12/eg28/efffeg193/efffag19/efffeg37/eg311/cg17/dg3",
  "9/eg59/efffffeg42/dg23/bg11/beg58/bg24/eg43/dffffdg11/effeffdg60/dg16/edfeg18/dg36/eg7",
  "8/effffeeg56/bbg59/bg28/bg39/dfffdg11/efffffffdffdg11/dg36/cfdg16/eg51/9g10/b9g80/dffd",
  "ffdg195/dg91/dfbg79/dg469/dfffffdg203/dfefdg11/efffeg13/effffffdg16/ddg10/efffefdfdg16",
  "/dg51/bg31/dg22/ddg18/dfffdg13/dffdffdfbbg12/dg27/efdg35/dffffdg13/effeg36/dg66/eg143/",
  "dddg10/dffffdg54/dg62/bdg18/eg10/dg36/dg16/deg53/efffafffffffeg11/efffag35/ebg19/effff",
  "efffebg38/dg13/bg43/dg11/efffebcg46/9g19/effefffffffdffffdg22/eg36/bdfffeg14/efffdfeff",
  "bg13/dffffdg18/"]

/-- Packed bitset 60 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask60 : Nat := sunMask% [
  "g156/eg23/eg35/eg76/9ffffffeffff9g55/efffbg19/dfffdeffffbg13/dfff9g166/bfddffffefffag1",
  "9/efffag19/ecffeg13/cfdfbffdg11/cg22/ddg170/bg12/dffffeg13/efffag23/eg12/bffffbg18/dcg",
  "17/dffffdg20/dg16/dfffffddfedg13/dfffdg13/dffeffdffffffffefffdfeg21/dfeg18/dg19/efffbg",
  "11/bfeffffeg22/bg25/efffbg24/eg43/dfbbfdfffdffffabfcffeffdffeg17/bbg13/dg20/afffdg19/e",
  "g14/dfffdg24/dg53/dg36/effffcfdg55/abffffeg54/bg28/bg39/dfbbdffffdeffffbfdffffffdffdg1",
  "1/bg26/dffffefffbdfdg16/effffffdg15/ddg26/b9dfffffdfffb9ffffffeg35/dg11/efffffffffbg15",
  "/dffdffdg20/bg166/bfffffffcffffffdffeg13/efffefffffbg14/dffffffdfffefffefffffffffdg15/",
  "cfdfag13/ddg41/dg22/ddg23/dg14/bg435/dg203/dfffdfffffcffffffdffffcfdfffffffffeffffffdg",
  "17/dg10/efffffdfdg16/dg50/bbfffffdffffb9ffffffdg15/bg19/ddfffffddg11/dg16/ddfffffdfbbg",
  "12/ddfff9g22/efdffffdfffffdg24/dffffdg13/effeg13/dg22/dg66/cg21/b9g12/dg16/beg22/dffff",
  "fbg42/dg12/dffffdddg15/dg24/ddfffffffffdg18/dffffdfdg45/dffffdffffa9ffffffefffedffffff",
  "efffffffffbdg12/eg16/befffbg18/defffabg48/efffabffffffefffefffffffefffafffffbg13/eg11/",
  "eeffebffffag14/effffefffabg37/edg13/a9g18/efffag19/cg11/efffebffdg16/cg27/9g19/edfaffd",
  "ffffdfffedfcffeg17/efffffbg20/ddffffffffbdfffag14/cfffddfdfbg13/ddfff9g18/"]

/-- Packed bitset 61 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask61 : Nat := sunMask% [
  "g216/eg144/eg28/eg221/efffag23/eg13/efdg224/dg22/ag23/eg36/ddg17/dffffdg82/eg11/efffff",
  "eg42/dg23/bg11/bg29/bg29/bg24/eg43/dffbfdfffdffffebfeffeffdg35/dg20/efffdg38/dg115/eff",
  "ffcfdg55/bbg59/bg28/bg39/dg23/dg51/dfdg23/dg44/bffffffdfffbbg42/dg37/dfffffdg195/dg33/",
  "bg55/dfdfbg13/dg65/dg475/dg203/dfffdfffffcg23/effffffdg17/dg10/efffffdfdg16/dg57/dffff",
  "fbg42/ddg18/dg17/dfffffdffbg17/bg22/efdg35/dffffdg13/effeg36/dg210/dddg15/dg35/dg18/df",
  "fffdfdg45/dffffdffffbdg11/dffffffefffffffffbdg58/bg61/eg11/efffafffffbg25/efffebg19/ef",
  "fffefffbbg38/dg13/ag19/efffag19/dg11/efffebffdg44/9g30/dffffdg28/bg30/bdg18/dfffddfdfb",
  "g13/dffffdg18/"]

/-- Packed bitset 62 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask62 : Nat := sunMask% [
  "g361/eg23/dg194/bg35/ag23/eg17/bg209/bg12/dffffeg17/ag23/eg12/bffffbg18/dg191/bg11/bg2",
  "9/bg25/efffbg68/dffbfdfffdffffebfcffeffdg21/bg34/efffdg19/eg134/eg63/bg128/dfbbg11/bfd",
  "ffffffdffdg11/bg107/bg92/dg193/bg35/efffffbg29/eg149/bg435/dg203/dg16/dffffffdg16/dg17",
  "/dg35/dg57/dfffff9g43/dg36/dffffffffbg17/bg22/eg12/dg29/dg13/effeg36/dg205/dfffffddg70",
  "/dg57/dg17/dg16/bg30/bffffbg23/abg76/afffffbg26/efffbffffag14/effffffffabg38/dg13/a9g2",
  "2/ag35/eg48/bg162/"]

/-- Packed bitset 63 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask63 : Nat := sunMask% [
  "g361/eg230/ag23/eg264/dg83/dg23/dg167/bg11/bg29/bg29/bg68/dffbfdfffdfffffffeffeffdffeg",
  "18/bg38/dg19/eg18/dg115/effffffdg55/bbg88/bg39/dg23/dffdg50/dg16/effffffdg44/bg11/dg80",
  "/dffdffdg845/dg203/dg40/dg36/dg16/dg57/dg68/dg17/dfffffdfbbg17/bg35/dg29/dg53/dg211/dd",
  "g70/dffffffdg50/dg16/eg72/dfffffbg52/ag11/eg11/ag35/ebg19/effffffffabg37/edg13/b9g58/e",
  "bffdg16/cg27/9g19/effeffdfffffffffdg22/eg36/bg19/efffdffffbg18/9g18/"]

/-- Packed bitset 64 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask64 : Nat := sunMask% [
  "g361/eg230/ag23/eg41/bg14/eg207/dg59/bg23/dg203/bg29/bg29/bg68/dg16/effefffffeg57/dg19",
  "/eg134/eg63/bg128/dffbfffffdfffffffdffffffdffdg11/bg26/dg11/dg68/bg92/dg26/bg230/dg17/",
  "dg76/dg62/bg435/dg203/dg23/dg16/dg36/dg16/dg57/dffffb9g22/bg26/ddg11/dg16/ddfffffffbbg",
  "17/bg29/dfffffdg29/dg53/dg205/dfffffddg40/dg29/dg57/dffffeg11/edg52/bg24/bg64/eg11/ag3",
  "2/efffbffffbg14/effffffffabg37/edg13/b9g22/ag35/ebffdg44/bg162/"]

/-- Packed bitset 65 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask65 : Nat := sunMask% [
  "575df51f11f5g12/513591555555ffffff1111f11199311133111151111f1f1f3f337bffb99ff1115f111f",
  "11f557dd5ff555f919359b99b915119f333373ffffff77555f6ffe66g12/4f080fdf11954f20047f22af4f",
  "00f45f8804ffffff5f51954f0f1f6f227ecfa88fff111fdf1f155f46fc4f4444ff5575efaaaecff01c5f02",
  "046f2fa6cf8f8c66eef60092f4ffffff0f8af6888eff009af86ef6ff64c6f400aaf040a2f0ffffff008fff",
  "22aff28faafff3b3ff55d7f544c6fc2fa3f2f193ff888bfa8c82f08282f026aff60f82fb57dd5599999fff",
  "ffff1f1f151119d11f11113f33bb55f5f519999f99bb991f5111111fff37f37f9fb99ff1113f1111f1ffff",
  "ff1f1911f11131999999555f55131313373f371113396f6f66000f24ffffff800f45001fff888f8cab2fae",
  "020ff440af04802f24666f66004f1f222f678faf9ff11f1ff11ff554ffce6f6f66ffffff9d9f9dffffff43",
  "0f24272f36g150/cffc4f8ff00fffffff8ff88c8ff8cf8ff021aff2aaeff6f2g12/8ff0218fff1faff2628",
  "ff88ffff11f9ff911fff6ccdfff44fff531ffffffcff4648ffa88ffffff8ff008g145/66ef66666f6fffff",
  "f626af66362f26662f27ff7ff6272f2ffffff6262ff7373f3eaefff6662f2fffffff373ff737fffffffff6",
  "f62f2f3f3ffeaeafa66f2f66263ff666ff7e362fbf75d5d800004ffffff000884000480fffffffaf2ea2a2",
  "2f2808c024c6f44f35111222fbf6f26628fa88ffb999f1f111f4446cc0f0400f11131889898040f0ffffff",
  "f776fe7050008f64f4fff408fffffffff180ff1008ff8f89fff33fff000fff0880ff02f4ff0400ff20ffff",
  "23a6ffffffff1111fff113ff44fcfff000ff1113ffa888ffc888ff20f0ff6ff2ff1800fffffff111915fff",
  "fff010804232ae2f108082b2aae634cf20f8800012af4014a0045ff5f232a72ffa88ffff91f1199f1554ec",
  "c2f488ff33bffa9a899456c44030a00afefae311919decccg13/888c8f988c89888c89aaaeeb8a8cf9888c",
  "8988fe8988cc89c8cfffffffff9fbd9fffffff9b9d99dfdfddffdecdf9fdb9a8ac898c8c898a9e8daeafaf",
  "899c894e4cf6f002f6ffffff8f8ff66000ff1113f32a2afe666ff62199f28232f3f040f344ffff2f22f2af",
  "fafff11fff1111f35446fe8f4ff2f111f38888fa0480f24202f2f62ff68988fa666efe444c44ffffff1008",
  "0f0001a00800f02a22ba1000f0829a00002242014200000f1ff323668fa88fffffff11111154c6fc0f0a80",
  "f999bd88fc8a8500001333b1262f26090189ceccec001824g12/00ffb42f22262a22ae2222f688f8ac18f3",
  "24204034025f3fffffff8fa8fff31f3fffffff5557fd0f002ff911358c88ec840424120e2c2faf264f042c",
  "6f6f6ff2362fffffff000c2f0004af2a262f2a26bf4444ff088c6f98aeaf40662f000ffff2366f8facafff",
  "fffff1153f4446ff0f042ff5557fc88caf24042f02163f26ffff01852f56fe4f10ff0g19/10f20fffffff1",
  "0f2ff10fa4f10f20f10ff0f11g10/9ffb9ff5f71f33f33f5fffcfffff4ff5f33f98fa8f14f60f12f2ff36f",
  "fff51f20fff4c54ff004fffffffff0804ff8080ffffffff72feff00f0ff8808ff2300ff4100ff0f1fff2f6",
  "fffa88fffff9fff1111ffc6dfff0800ff11b1ffffffff44fcff1351ff6f26ff0f08g144/767cf43232f6ff",
  "ffff7818f432bff2ffffff3a32fa3f14ff7f98f03032f03050f0309fff3232f3fffffff113ff3111f97456",
  "fcbf9af8f555f5ffffff3414f03212f2befffe311ff947cff52f22f6ffffff0008f41f82f04444f63fb3fb",
  "4010f800f8f40022f20840f2000fff2222f29ff9ffffffff111ff14446fe2f22f2f1f1f1b999f9f4c4f403",
  "06f8373ff70100f86e6f6fcfcffcffffff280f541f1fd10f1f402a2fea4c4ff408af40f82ff488cfc8090f",
  "5fffffff8fafcfff1f5f193f51fc4fce2f0f40f91f71aaffea0c1f504f4f442e2fe6190f49474c44g12/00",
  "08042002806c44f4ffffff888afc45dcc400aa002a62228a8f9f2222629fa89fff33bf1115114646cc0f02",
  "20f333f3aeaaee06f300f2f24026ff2701f4084f4c45g14/08050f2881ff98892f22abff50f13fbb330f2f",
  "110f4201efcf9f2f22638faf8ffff15fffffff5f5fdf0f0881ffffffcf8aa9ffffff0f02012f2f371f0019",
  "ffffff5191f7ffffff51fbf75191f35555f7fb33fb5111f35199fb5333ffffffff511fff7333ffdfbffff3",
  "37ffffffff5557ff5f11f3f1f1f3fbbbfb5d11f35313fb773ff75511fbefeeef88888dffffff889a8da888",
  "8d888989aaaaabf88cff8a888988aa89aaeefb9f8f9fbaaafb8faf9fff999fffffffcccecd8f8889fdb9f9",
  "c888c9ffffff8a8a89efefef8f8889fffffff32226fffffff11955fffffff14008fb22aff32ff0f58bf4f9",
  "aa88f95f11ff0f1ff332f2fff88ff1111ffffffff54ecfff0200f55575f9999ff50ff0f30640f72f26f102",
  "18465c4404f424ffffff151d15151f81445444bebeae0414f00f9c000c3e00cf5454043f1fef76668fbc8f",
  "f7373f171515ffffff4f744cfd9df98c9cfa0414f00f1f41263f36051408g144/"]

/-- Packed bitset 66 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask66 : Nat := sunMask% [
  "575d551f11f5g12/111191555555ffffff1111f11199111133111151111f1f1f3333739fb99ff1111f111f",
  "115557dd5f5555f1113199999915111f333333ffffff55555d6f6e66g12/4f080f5f11954f00046f22ae4f",
  "00f44f8804ffffff5f51154f0f1f6f2266cfa88fff111f5f1f154f46cc4f4444ff5575efaaae4ff0044f02",
  "046f2f26cf8f8c66eef60082f4ffffff0f8af4888aff0082f06ee6fe44c6f4008af000a2f0ffffff008fff",
  "22aff28faafff3b3ff55d7f544c6fc2fa2f2f193ff888af80482f00282f026aff60f82f8575d5599999dff",
  "ffff1f19151111911f11113b33bb5555f511991f99bb991f5111111fff3333739fb99ff1111f1111f1ffff",
  "ff1f1111f11131999999555555131311373f37111119666f66000f04ffffff000f04000fff888f8c2a2fae",
  "000ff4008f04002f04666f66000f1f222f668faf8ff11f1ff11ff544ffcc6f6f66ffffff999f9dffffff02",
  "0f04262f26g150/cffc4f8ff00fffffff8ff88c8ff08f8ff000aff2aaaff2f2g12/8ff0008fff1faff2628",
  "ff88ffff11f9ff111cff6cccfff44fff131ffffffcff4448ffa88ffffff8ff008g144/666ef66666f6ffff",
  "ff626af66262f26262f27f77ff6262f2ffffff6262ff7373f3eaefff6262f2fffbfff373ff7373ffffffff",
  "6f62f2f373ffeaeafa6662f26262ff666ff66362fa575d55000004ffffff000804000080fffffffaf2aa22",
  "22f2008800446644f15111222f3f2f22628fa88ff9999f1f111f4446cc0f0000f11131888888040f0fffff",
  "ff666f66010008f64c4fff000fffffffff080ff0008ff8f88ffb33bff000fff0880ff02f0ff0400ff00fff",
  "f2226ffffffff1111fff111ff446cfff000ff1113ff8888ffc888ff20f0ff6ff2ff1000fffffff111915ff",
  "ffff010804232aa2f108002b2aaa0108f00f8800012af001480045ff5f232a62ffa88ffff91f1119f1454e",
  "cc0f080ff33b3f898888454c44030a00afafae111919cecccdg12/888c8d888c89888c89aaaeab888cf988",
  "8c8988ae8988cc89888f9fffffff9fbd9fffffff999d99dddfddcfcccdf99db9888c898c8c898a8e89aeaf",
  "af898c89464cf6f000f6ffffff0f0ff60000ff1111f32a22fa6666f60088f20022f2f040f244ffff2f22f2",
  "afaafff11fff1111f34446fe0f0ff2f111f38888fa0400f20202f2f62ff68988fa666e66444444ffffff00",
  "080f0000800000f02a22aa0000f0008800002200004000000f1ff222628fa88fffffff1111114446cc0f00",
  "00f999b988f888040000131311262f26010008ceccec000024g12/00ffa42f22262a22ae2222f688f8ac00",
  "f224004024000f3fffffff8fa8aff11f3fffffff5557fd0f002ff111358888ac040024020224262f260f00",
  "2c666e6ff2262fffffff000c2f0004af22262f2a26af4444ff008c2f88aeaf00442f000f3ff2266f8facaf",
  "fffffff1153f4446ef0f042ff5557f888caf04042f02062f26ffff01042f56fe4f10ff0g19/10f20ffffff",
  "f10f2ff10fa0f10f20f10ff0f10g10/9ffb9ff1f31f33f33f5ff6cf5ff64ff1f33f98fa8f14f20f12f2ff3",
  "6ffff11f20fff4c44ff000fffffffff0804ff0080ffffffff22aaff00f0ff8800ff2200ff4000ff0f1fff2",
  "f6fffa88fff999fff1111ff46cfff0000ff1131ffffffff44f4ff1311ff2f26ff0f08g144/765cf43232f6",
  "ffffff3018f4323ff2ffffff3a32fa3f10ff3f98f03032f03050f0301fff3232f2fffffff111ff3111f174",
  "56fcbf98f8f555f5ffffff3410f03212f0bebffe311ff8464cf42f22f6ffffff0008f40f00f04444f43b33",
  "fb0000f000f8f00022f00040f0000fff2222f29fb9ffffffff111ff14446fc2f22f2f1f1f19999f9f444f4",
  "0202f0373ff70100f86e6f66cccfccffffff080f44191fd10f0f402a2fea4c4ff4088f40f82ff088cfc808",
  "0f5fffffff8fafcff91f5f191f51fc4fcc0f0f40f91f71aaafea0c0f404e4f442e2f66090f48464c44g12/",
  "0008040000804444f4ffffff8888f844cc44002200226222888f9f2222628fa88ff3333f1111114446cc0f",
  "0000f33333aaaaaa04f000f2f20026ff2601f0084f4c45g14/08050f0081ff88892f22abff00f13fbb330f",
  "2f010f40018f8f9f2f22638faf8ffff11fffffff5f57dd0f0001ffffff8f8889ffffff0f02012f2f270f00",
  "09ffffff5111f7ffffff51f9f75111f35555f77b33fb5111f35199f35133f3ffffff511fff7333f3dfb9ff",
  "f333ffffffff5557ff5f11f3f1f1f3fbbbfb5511f35313f3773ff75111fbeeeeef88888dffffff88888d88",
  "8889888889aaaaabf888f988888988aa89aaeaab8f8f9faaaaeb8faf8ff9999fffffffcccecd8f8889f999",
  "b9888889ffffff8a8a89eeefef898889fffffff32226fffffff11915fffffff10000fb22aaf10ff0f188f0",
  "f9aa88f15f11ff0f1ff32262ffa88ff1111ffffffff546cfff0000f55575f9999ff50ff0f30200f72f26f1",
  "0008465c4404f404ffffff151d15041f80445444aebeaa0414f00f9c000436004f5444041f1f6676668fbc",
  "8ff7373f151511ffffff4f5444fd9db98c9cf80414f0061600263f26051408g144/"]

/-- Packed bitset 67 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask67 : Nat := sunMask% [
  "575df51f11f5g12/513591555555ffffff1111f11199311133111151111f1f1f3f337bffb99ff1115f111f",
  "11f557dd5ff555f111359b99b915111f333373ffffff77555f6ffe66g12/4f080f5f11954f20047f22af4f",
  "00f45f8804ffffff5f51154f0f1f6f227ecfa88fff111f5f1f155f46fc4f4444ff5575efaaae4ff01c5f02",
  "046f2f26cf8f8c66eef60092f4ffffff0f8af6888eff0092f86ef6ff64c6f400aaf040a2f0ffffff008fff",
  "22aff28faafff3b3ff55d7f544c6fc2fa3f2f193ff888bfa0482f00282f026aff60f82fb575d5599999fff",
  "ffff1f1f151111d11f11113f33bb55f5f511991f99bb991f5111111fff37f37f9fb99ff1113f1111f1ffff",
  "ff1f1111f11131999999555f55131313373f371113396f6f66000f24ffffff000f45001fff888f8c2b2fae",
  "020ff440af04002f24666f66004f1f222f678faf9ff11f1ff11ff554ffce6f6f66ffffff9d9f9dffffff43",
  "0f24272f36g150/cffc4f8ff00fffffff8ff88c8ff8cf8ff021aff2aaeff6f2g12/8ff0218fff1faff2628",
  "ff88ffff11f9ff111fff6ccdfff44fff531ffffffcff4648ffa88ffffff8ff008g145/66ef66666f6fffff",
  "f626af66362f26662f27f77ff6272f2ffffff6262ff7373f3eaefff6662f2fffffff373ff737fffffffff6",
  "f62f2f3f3ffeaeafa66f2f66263ff666ff76362fbf75d55000004ffffff000804000480fffffffaf2ea222",
  "2f2008c02446f44f35111222f3f6f26628fa88ffb999f1f111f4446cc0f0400f11131889898040f0ffffff",
  "f776f67050008f64f4fff400fffffffff180ff1008ff8f89fff33fff000fff0880ff02f4ff0400ff20ffff",
  "2326ffffffff1111fff113ff44fcfff000ff1113ffa888ffc888ff20f0ff6ff2ff1000fffffff111915fff",
  "fff010804232ae2f108082b2aae634cf20f8800012af4014a0045ff5f232a72ffa88ffff91f1119f1554ec",
  "c2f480ff33bffa9a899456c44030a00afefae311919decccg13/888c8f988c89888c89aaaeeb8a8cf9888c",
  "8988fe8988cc89c8cfffffffff9fbd9fffffff9b9d99dfdfddffdecdf9fdb9a8ac898c8c898a9e8daeafaf",
  "899c89464cf6f002f6ffffff0f0ff66000ff1113f32a22fe666ff62199f20232f3f040f344ffff2f22f2af",
  "fafff11fff1111f35446fe0f4ff2f111f38888fa0400f24202f2f62ff68988fa666ef6444444ffffff1008",
  "0f0001a00000f02a22ba1000f0029a00002242014200000f1ff323668fa88fffffff1111115446fc0f0200",
  "f999bd88fc8a050000133331262f26010109ceccec001024g12/00ffb42f22262a22ae2222f688f8ac10f3",
  "24204034025f3fffffff8fa8fff31f3fffffff5557fd0f002ff111358c88ec04042412062c2f2f264f042c",
  "6f6f6ff2362fffffff000c2f0004af22262f2a26bf4444ff008c6f98aeaf40662f000ffff2366f8facafff",
  "fffff1153f4446ff0f042ff5557fc88caf24042f02163f26ffff01052f56fe4f10ff0g19/10f20fffffff1",
  "0f2ff10fa4f10f20f10ff0f11g10/9ffb9ff5f71f33f33f5fffcfffff4ff5f33f98fa8f14f60f12f2ff36f",
  "fff51f20fff4c54ff004fffffffff0804ff0080ffffffff72feff00f0ff8808ff2300ff4100ff0f1fff2f6",
  "fffa88fffff9fff1111ff46dfff0000ff1131ffffffff44fcff1351ff6f26ff0f08g144/767cf43232f6ff",
  "ffff7018f4323ff2ffffff3a32fa3f14ff7f98f03032f03050f0301fff3232f3fffffff113ff3111f97456",
  "fcbf9af8f555f5ffffff3414f03212f2befffe311ff9474ff52f22f6ffffff0008f41f02f04444f63f33fb",
  "4010f800f8f40022f20040f2000fff2222f29ff9ffffffff111ff14446fe2f22f2f1f1f1b999f9f444f403",
  "06f8373ff70100f86e6f6fcfcffcffffff280f541f1fd10f1f402a2fea4c4ff408af40f82ff488cfc8090f",
  "5fffffff8fafcfff1f5f193f51fc4fce2f0f40f91f71aaffea0c1f504f4f442e2f66190f49474c44g12/00",
  "08042002806444f4ffffff888afc45dc440022002262228a8f9f2222629fa89fff333f1115114646cc0f02",
  "20f333f3aeaaee06f300f2f24026ff2701f4084f4c45g14/08050f2081ff98892f22abff50f13fbb330f2f",
  "110f4201efcf9f2f22638faf8ffff15fffffff5f57df0f0001ffffffcf8aa9ffffff0f02012f2f371f0019",
  "ffffff5111f7ffffff51fbf75111f35555f7fb33fb5111f35199fb5333ffffffff511fff7333ffdfbffff3",
  "37ffffffff5557ff5f11f3f1f1f3fbbbfb5511f35313fb773ff75511fbefeeef88888dffffff889a8da888",
  "8d888989aaaaabf88cff8a888988aa89aaeefb9f8f9fbaaafb8faf9fff999fffffffcccecd8f8889fdb9f9",
  "c888c9ffffff8a8a89efefef8f8889fffffff32226fffffff11955fffffff14008fb22aff32ff0f58bf4f9",
  "aa88f15f11ff0f1ff332f2fff88ff1111ffffffff546cfff0200f55575f9999ff50ff0f30640f72f26f102",
  "18465c4404f424ffffff151d15151f81445444bebeae0414f00f9c000436004f5454043f1f6f76668fbc8f",
  "f7373f171515ffffff4f744cfd9df98c9cfa0414f00f1f41263f36051408g144/"]

/-- Packed bitset 68 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask68 : Nat := sunMask% [
  "dfddff9ffdfdg12/dffdfddfddfdffffff9fdff9bfddf9bffbbffffdg11/bfbfff9bfffdfff9fdff9ffdg1",
  "1/d9bdffffff9ff9g17/dffefffeg15/cfafdfddfddfefedffeaafffcffddffcbdffffffdff9ffffffffef",
  "eafffffaafffddffdfdfbdffcefdffdcfdffddfdffeaffdff8bddfcefdg13/efeg16/caffffffffeffef9g",
  "18/eeeeg14/eeeffbeffafffffffffddffdfccefdfffbfbfddffffdcbfbeccaf9fecefdffffffffeffbdfd",
  "dfd9dddbg11/bfddfdfddfddfdbffbbbddffff9dddffbffbbf9ffdfbffffffbffbg11/dff9dfdf9fffffff",
  "fd9f9fdd9bdfdd9ffdddffdg12/9dfbb9ffffff9dcfaffffffffcefefccdfffffffffafffaf9fcfffdcefe",
  "g20/effefcfffbffdfffffddffffcffeg14/dg10/efcg448/eeeg15/eeaffffefffffeffbfffffffefffbg",
  "25/eeafbg27/afbffffffffeafbfefafffeeg11/eafbfffffffeefeffffffffefaeg16/bfbaeeffffeeeeb",
  "fffffffffbffffffffefeeefeffaeg15/eeeffffefbfffffffffafbafefeg15/ebebffffffffcdag22/cbf",
  "fffffffccffffccdbfffefeffcfbg21/dddfffffbbffcefeffff8fffdfdffffccfffcc8affeeg10/df9bff",
  "fffff9fddfdffffffffc8g10/ddf9affaffefcfffffffffefeaffcffbfbffffffffebfbfffcffffffff9fd",
  "9fdffceffffdffffffbffffeffbcfecfdg12/bff9f9decg22/ccffdffffffbfeffb8ecff99ddff9aeg22/d",
  "g11/9ffff9ffffffffdffffdfffdffffff8dcff9ffdffdffffff8dfff9g145/efefffcddeffffffffcdfaf",
  "fcddedffdcf9ffffffffdffbffdfb9fefaeffdffeg10/beg18/bfddffdfffaf9fdd9bdfffffbfddfedffff",
  "fdfffffffdf9f9ceedef9eddag13/cdffffefeeefbfeebffeeffffefeefbeffafaeg19/cg22/dcfffdddff",
  "fddcff8ccfafdeceffffffffcfedag146/effef9cffag19/ddfeeffffffffcg10/befaaf9cffeg13/dffff",
  "ffdffffbffbbfffffeffffffffdfbfffdfaff9cfeafdefeffffffffddffag438/dg13/cfdfffffefdfdfcf",
  "ffffffbfefff9fcfcfdfefefffcfdfbfffffffefefffffdfffffffffdfff9fcfffffffeg11/dfbffffffff",
  "fefdfffffffdfcfdeeffefffdffdg12/dfdffdffdfedafffefeeg16/8cffeg13/dfffffffdg10/ddffffff",
  "ffdfddffdfffffffcdffdffdfffffffffbfffffcffceg14/cf8afecfeeg13/8cfffdddfdedaefaafaefbeb",
  "fffffffefaffdff9bfffffffddfdfdfffeedfffafbfffffffffeff8fffa9fffffdffffff8dfca9cfcdfdg1",
  "4/d9ffcfededffddedafefafffdfffbfffbbafefbfaffbebffffffafebebcffffffffdg16/dff9ffffffff",
  "cbfbffffffcfcfffffffff9ff9b9fffffffdddfffffffffdffffdddg15/dddfffdddg27/dg18/dffffffdd",
  "fffdfdffffffffddddffdfdfffffffffddfdffefffff9cffadg10/bffcffef8dffefefffefffffff9fffe9",
  "aeffefaffffbffffffbffffbffffbg14/effeffffff9fffffdfffffbffffffdefffdffffff8fffe9g10/ag",
  "10/9g11/ca9fffaaffffff9fffffffffeaffffffbfffffffffefbfffaaffffdg11/eeffffafbfffdfdfff9",
  "fffffffbfffefdfffffffffab9ffdfedffffbfffffffffddbfffffffcfdcedbffeafffdffdbfdcafeffeff",
  "cffdffffffffeffeefcffcffffffffbg20/dfdfffffb8fdefbg12/9ffdb9g144/"]

/-- Packed bitset 69 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask69 : Nat := sunMask% [
  "g48/bffff9g59/dffffff9g45/ag17/afffffffdfffbg67/dfffffdg118/dfffffbg11/bfffffbfffffdg1",
  "2/dffffdddg40/ddg57/dfffffdffffffddfffdg24/9g17/eg11/ag89/eg568/bg43/effeg26/efffbg46/",
  "eg18/bg73/effffffffeg26/dg11/eg23/effeffeg11/dg10/9g29/bg23/dg58/bfffffdg12/bfffffdg35",
  "/bg11/9dfff9eg58/dg17/dffffffcdg292/dfffff9g29/bfffbg17/efeg59/8fffefdg11/cg730/dg13/c",
  "g29/cfffdfffffffeg35/eg21/bg11/dg23/dg49/dg51/dfffffffdfffdg18/dg18/cffeffeg22/ddffede",
  "fffefaeffebg35/dfffffbg12/8ffffdg12/9dffffdffffdg18/eg11/afffafffffffbfffbbefffffffffe",
  "bg41/9g11/bffffffeg24/dg11/dg28/ddg89/dg10/beg14/bffeg10/eg17/efffffaffffbg41/bfffffdg",
  "12/deg10/ag70/bg41/bg41/dg46/ag60/dg11/bg162/"]

/-- Packed bitset 70 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask70 : Nat := sunMask% [
  "g309/bg13/bg41/bg27/bfbg17/bg168/bg29/ag89/eg600/effeffffffffeg29/efffbg46/effffffbg33",
  "/bg12/bg23/bg58/bg11/bg17/bbg16/bffffffffbg14/bg13/baffbg25/bfffffffffbfbg12/bffbg17/b",
  "ffffffffeg17/bffbg38/bg16/bbg35/bffffbg42/ag168/effaffefffffffffbg17/bffffeg16/beg18/b",
  "fffffffffbfbfffbbg37/beffag13/efffffffffefbg21/efaeg58/afffaffeg10/eg159/ag47/efffffeg",
  "29/bfffffeg23/ag470/eg29/eg11/efffbfffffffeg21/bfeg82/efffeg19/afffeg73/bg29/eeg28/aff",
  "fefaeffebfffffffefbg31/bg12/bg17/bg29/efffffffffefafffag13/afffffffffefffffffeg65/bg15",
  "6/eg14/bffeffffbg29/bg46/bg19/eg10/bg26/bg13/bg29/bg39/bfbg17/bg15/bg24/bg53/eg48/bg16",
  "2/"]

/-- Packed bitset 71 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask71 : Nat := sunMask% [
  "g164/efffffdffdffffffffeeffffdffdfffffdg27/eg16/cefdg21/effffcg16/efeg16/eag56/eg18/df",
  "ffdfffbfbg13/eeafbfeeeg164/bfcg15/eg11/afffag37/eg47/efcg448/eeeg16/eaffffeg16/efffbg5",
  "7/ag17/bffffeg34/efaeg20/efffffeeffbg28/eg15/eeeg21/eg29/cg34/cdffffeg11/cg23/ddg10/ee",
  "g22/eeg27/bffdfdfffffffff9g14/bffbg71/bg34/dg22/ccfffffffffbffffbaedff9bddff9g74/dffdg",
  "303/dffffdfbg25/bfeg66/dg14/afefefffeg740/dg13/cfdfffffefdg11/bfefff9fcfffdfffffffcfdg",
  "33/cg31/efdg20/dffdg49/dg36/dffffffffdg40/eg37/eefffdffffedffffffeeffeg16/dg19/dfffeg2",
  "5/dg163/ddg10/dfffffddg17/dffffddg46/dg30/dg21/bcffbdg10/bffcg22/bfffe9ffffffbg46/bg19",
  "/eg37/bg17/aag40/beg16/eeffffafbg21/eg16/dfefffffbg25/bffeafffdffdbfdfafffffffeg17/eff",
  "dg38/affefbg162/"]

/-- Packed bitset 72 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask72 : Nat := sunMask% [
  "g166/eg12/dffffeg12/dg47/dg11/dg33/eg17/ag13/9g18/effeg19/bg23/dfffbfbg12/effefbfffeg1",
  "65/dg11/cg16/efffag44/dg11/eg28/eg450/efeg31/bg37/efafbg27/efbg15/ag17/efffffffffeg11/",
  "efaeg16/bfbfffffffeffebfffffffffbg11/eeg22/eeg40/beg50/eg11/cfbg23/dfffffbbffefffffff9",
  "fffdg13/beg16/bbfffffffbffffdfffffffffag13/baffag14/effag17/bg14/bffbg17/bffffffffeffe",
  "g14/bffbfffeg47/dfff9bg35/bffff9g24/affffbg12/ag150/efffffdg11/cffaffcfdeffffffdg16/bd",
  "fffaeffdg13/bg25/dfffafdfdfbbdg17/dfffffffffbfffffdffbeffbg14/dg23/effefbfffeffeg47/dg",
  "10/bfffeffeg14/eg151/bfffbg47/efbcffeg25/bffbbfffffeffffffffdfbffffffffbffeeffefeg12/a",
  "g438/dg13/cfdfffffeg13/bfffffffcfcfdfffefffcfdfffffffffefeg15/dfff9fefffffffeg23/efdg1",
  "3/eg34/efffeg19/acffeg42/dfdfffdg24/bg26/bg32/affaefaefbeffffffffefag23/eeffffafbg12/b",
  "ffffbg12/affeeg37/bfffbg13/bfffbfbg77/bfffbffffffffdg17/dg23/dg59/dg41/cfffdg10/bffcff",
  "efbg17/bffff9ffffefbg16/bg29/bg19/eg10/bfffeg22/9g11/dfffffeag16/eag18/bg21/efffffafbg",
  "21/eg11/abffffffdffffbg10/dbg16/eag10/caffffeffeg11/effeeg36/dffffffeffeg164/"]

/-- Packed bitset 73 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask73 : Nat := sunMask% [
  "g162/7g16/7g12/7g58/7fffff7g12/7g17/7ffffe2g11/6ffbfeg11/bg12/2fffff6ff3fag12/effffag2",
  "7/bfbg23/effffffeffffb7ffff7g12/7ffff7ffffff7ff7f77ff7g32/7ff7g11/7g32/7ffff7g12/7ff7f",
  "fffffffeffffeffffffeag16/efffaefffffe7g24/affe7fffffffbffbffffffffeffeffffff7g23/6g594",
  "/aeffa7ffffff6afbaffaf7f3fffffffff3fbaffbfbfeffbbfffffffbfbbbg22/bfffffbffff7effff7f3f",
  "bf3b3g24/2ff3bbfeffffffffeg20/bffbffff3fffffffffag13/3affffffffaffeffffffffbf7fffffbff",
  "feffefffffbffbfbbg10/baffffffffefffffbf3bfffffff3ffff7ffffffebfffefbfbf3fffffb2ffbffff",
  "fffeffffff3ffbf63bfffaffffff6bfbf2g12/bffbg11/bfffbfbffffffff6ffff7g12/3bfbfbfeg27/bg1",
  "2/affffbeafffbbffffbg30/bffffbg17/bffffffbffffbeffffffeffffabg149/efffefffff7fffffffaf",
  "baffaf3effff7f3fff3bffffffffbffbbfffffffff7fefffffffbf3e6g17/bg13/bfbbg16/7f7fffffffbf",
  "fbbfffffffeffag14/afffffff7effbf7bfffffffeeffff3ff7ffaaf7bg20/bffbg10/7g11/7bfffffffaf",
  "ffaf7eg10/6ff7bg155/ag20/bffbg23/effeffag29/bfffffeg23/affefffffefffffbffbg11/eg11/aff",
  "fffeg23/bfffffag47/bg35/bg294/7fffff7fffffffbfffffffffbfffff7fff7fffffffbfefffffffff7f",
  "ef7fbfffffffef7f7g17/bfefffffff7f3g21/7fffffffffbfffb6efffffffffeg18/3fffef6fffefeffff",
  "eg12/abffeeg43/bg15/77ffff6ffffff3bg25/bf7fef3f3g15/bfefffffffffbe3fef3eafffffffef3eg2",
  "2/7effffbf3fffffbg11/bfff7f7fffffffff7fa6g21/bfffffefffffafafffag13/2fffbfafffafffffff",
  "6g33/bg19/7g11/3fffbg12/7ffffff7ffffffff7f7g24/7ff7g14/7ff7g11/7g11/7fffff7f7fff7f7fff",
  "fff7fffff7g11/7g12/eg11/affaffaffefbbffafbbffag17/afbag11/bfffbg28/bbg19/eg10/bffffbg1",
  "0/b7fffffffbfbf7fffffffff7effbffaffffffafffffffffbaafbffbbfffffffbf3f3g27/3b3fff7f7g11",
  "/2g13/bf3bafefffeeefff6g10/b7fffff3g10/aeg10/bfffffffeg27/bfffffbg10/7fffffffbffffffef",
  "fffafffffffeffffeff7feg144/"]

/-- Packed bitset 74 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask74 : Nat := sunMask% [
  "g179/7g12/7g64/7g12/7g38/bfeg11/bg41/bg71/7g12/7ffff7ffffff7ff7f77ff7g47/7g37/7g12/7ff",
  "7ffffffffeg11/eeg16/efffefffffff7g24/effeg11/bffffffffeffeg625/aeffefffffff6efffffffff",
  "bg19/efffbg11/bg33/7eg10/7g29/7g36/bg58/bg17/bbg10/bbg25/bg11/effffefffff7fffffb2ffbg2",
  "0/3ffffag11/bg12/bffbg17/bffffffff7ffff7g12/7g34/bg23/bbffffbg30/bffffbg24/bffffbeg11/",
  "eg168/effaffef7effff7f3g17/bg22/eg18/bg15/bbg16/7f7g19/effag14/effffffffeffff7bg13/7ff",
  "7ffbeffbg23/bg22/7ffffffffefffaffeg10/eff7g156/ag23/bg23/efffffbg29/bfffffeg23/ag41/bg",
  "35/bg378/7g23/bfffff7g13/efffffffff7g13/eg21/bfeg76/3fffffefffeg19/bffffeg59/77ffff7g3",
  "3/bf7fef3g30/e3fefffafffffffeg25/7eg28/7f7fffffffff7g38/afffag13/2fffffffffbfffffffeg6",
  "5/7g23/7ffffffff7g59/7g11/7g26/7g11/7g159/bg10/bf7fffffffff7efffffag17/aaffffbbg11/bg3",
  "3/7f7g11/3g15/7g24/b7fffff3g11/eg46/bg36/ag15/7g146/"]

/-- Packed bitset 75 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask75 : Nat := sunMask% [
  "g179/7g77/7g51/bg13/bg41/ag66/7ffff7g12/7ffff7ffffff7ff7f77g88/7g24/eg12/eg16/eg36/eg2",
  "3/eg628/afffefffffff6effeffffffbg19/efffbg11/bg33/7eg10/3g66/bg58/bg17/bbg37/3g11/efff",
  "fefffff7fffffbg24/3ffffag11/eg12/bg20/bg61/bg18/eefffbbffffbg30/bg202/eg16/affff7effff",
  "7fffff7g25/eg10/eg18/bg33/7f7g37/eg13/7ffffffffeefffffff7ffbeg49/7ffffffffeffffffeg170",
  "/ag23/bg23/efffffbg35/eg23/eg595/6g29/3fffff6g23/bg64/77ffff7g37/ef3f7g28/e3fefffaffff",
  "fffeffeg22/7eg12/bg30/7g53/7fffbfffffbg97/7g80/7g20/7fffff7g171/bg10/bf7fffffffff7g24/",
  "aaffffbbg11/bg35/7g11/7g23/eg16/b7fffffbg11/eg46/bg24/bg174/"]

/-- Packed bitset 76 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask76 : Nat := sunMask% [
  "g179/7g71/7g18/7g22/eg15/bfeg11/bg18/7ff7g19/bg27/bfbg23/eg11/bg163/eg16/efffag32/effe",
  "g20/effeg626/effe7fffffffffbeffff7f3fffffffff3fbfffffffefffbfffffffffbg35/7effff7f3fff",
  "ff7g27/3fbg49/eg13/bg29/bfffeffefffffbg16/bag16/bbfffffff3ffff7g23/baffbg14/7fffff3g11",
  "/7ffbf7g12/bffbg26/6g17/3ffbfbfeg27/bg19/efffbbg35/bg29/bffffbeg11/ag150/efffefffff7ff",
  "fffffeffaffeffeffff7f7g16/bg10/7g11/3e7g51/7f7g10/bffffffffeffag14/eg13/7fffffffffefff",
  "f3ff7ffbef7bg55/bfffaf7eg10/7ff7g156/ag47/effeffag35/eg23/affeg14/bg11/eg11/afffffeg29",
  "/ag83/bg294/7fffff7g23/7fff7fffffffffeg11/ef7fffffffffef7g21/efffffff7f3g21/7g13/bfeff",
  "fffffffeg18/3fffff6fffeg19/afffeg60/7fffff6g33/bf7fef7g30/effef3effffffffef3g23/7fffff",
  "bfbg17/bfff7f7fffffffff7fag22/bg11/bfbfffbg13/3fffbfbfffbg41/bg19/7g11/3fffbg55/7ff7g4",
  "1/7fffff7g20/7g11/7g27/bffeffefbg27/afbg16/bg28/bbg19/eg10/bffffbg21/bf7fffffffff7ffff",
  "ffag17/afffffbg10/3f3g27/bbbfffff7g11/2g15/3bbfffffefffff6g10/b7g16/ag11/bfffffffeg59/",
  "eg20/7g146/"]

/-- Packed bitset 77 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask77 : Nat := sunMask% [
  "g179/7g90/7g17/7ffffe2g14/bg13/bg12/bfffff7ff3g14/effffbg216/eg12/ag53/affeg11/bffffff",
  "ffeffeg629/eg11/effefff7g19/eg49/7eg107/bg28/bg18/bg28/bbfffffff3g12/bfffffbfffbfffffb",
  "g18/3ffbff3bg10/6bfff7g12/bffbg51/eg27/bg17/bfafffbbg35/bg42/effffbbg149/efffeg13/afba",
  "ffaffeffff7g15/bg13/7fffffffffbffe7g53/7fffffffbffbg26/afffffff7g15/efffffff7ffbaf7g35",
  "/7g27/eg10/7ff7g156/ag20/bffbg26/effag35/eg23/effefffffefffffbffbg23/afffffeg29/ag83/b",
  "g433/eg29/7g29/bbg63/77ffff7fffffffbg25/bfffef7g17/bg11/beffefbeg11/eg22/7g41/7fb7g21/",
  "bg11/bg19/7fffbfffffbg73/7g34/7g24/7ff7g14/7g26/7g13/7ffffff7fffff7g11/7g170/bf7ffffff",
  "fff7g13/eg16/bg12/7g35/7g11/6g15/bbffefffeeg15/b7g64/bg52/7g146/"]

/-- Packed bitset 78 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask78 : Nat := sunMask% [
  "g164/eeefffdffdfffffdffeeefffcefdg14/dfffffcfffffeefffffeeg16/efffffeedffdg12/effffeg1",
  "6/efefffffag10/eefffecefffdfbf9g20/bbg10/bffffeaffbffeeg15/ddffdfffbfbfd9g11/aafbfeaaf",
  "bffffffffeg155/ag16/dfffffd9fffffbfag17/bffeefeg15/affffdfffffd9ffffcg30/eg162/efffffc",
  "g11/cg11/df9fffefffffefbg27/efbfffcg11/df9fffefdfffffdg15/efffffffbfffffffffefbg145/ee",
  "eg16/eeffffeffffffbfbfffffffffbfbg19/eeffffeeafbg27/afbg15/affffebg10/eefbffddfdfc88ad",
  "fffffffcfceffcccedfffffffefafbfeabfbg14/d9bffeafffffaeebffbfefffddg18/effdfffdffffffff",
  "afeg15/ababffffffffceeg10/eefffeeeg14/eeeg15/cceaffeag17/dfffffbfbffeeffffffebffddg11/",
  "aeeg27/d9bdfffffffffcefffffffffd9f9ffebaffffeg11/bg16/eag16/d9fdffceedffffbg15/eeefffe",
  "eg11/bbbfecg16/dfffffccffdg14/affbg19/ecg11/bg14/9g26/afffffbg11/bfffffcg17/effffdefff",
  "fd9ffbffafffffeg11/bffffdcffffdffffffaffbfffffffdffffffbffbfddg26/bffag11/effffeeffffe",
  "eeeg15/efefffbbg10/bbg10/bbfffffeffffefffffbbffffaag10/bbg11/bbfffbfbfffffffffaffffffb",
  "bfffffffffabbfffddfffdddeg14/dg12/afefffeg13/bffdfdbfffdg17/dg10/ddffffffdefff9g11/afe",
  "fffeg11/efeg146/efeg27/dg11/cfag15/cfffffdg41/dg13/efffefeg11/ag11/aefffffffffefefffcf",
  "edfffffffffaffff8afdffffffffbbbfffcbffff9fffffafefffffeg15/cefffffffdff9fbdffffffffeef",
  "fffbbg10/bfag291/cffdfffafffffffffcfcffffcefffddfffffbbfbfc9af9fffffffffbfffcc9fffffff",
  "ffefafbfff9fffffffffd9ff9fcfeg28/aefbg13/eefefffcffdg14/dfffff9ffbfeefeg20/ccfeffddg11",
  "/efffffdg10/ddffffffff9fd9ffdffffffffbffbffeg11/bffbffefeg14/eeeg11/dfffffffffefefdg13",
  "/eeeeffefffffeefeffffdg15/eeeedfffeedg19/efeg11/eeg152/ddg10/dfffffddg17/dg22/dg29/ddg",
  "10/dg41/caeadg15/eedfdg11/dbg13/bffeeeffffafffffbffbffag16/eeefffffeabg19/eaefbfffffff",
  "faeebg32/ddfdfffaafffbg11/bfbfffdfbfff9fffffbffbfff9efffddg10/deeffffaabfffffdg14/befb",
  "ffffffffbabbfedfedfefeaffffffffdfdfffffffffdfdfffebeag15/bfbfffdcg11/eefffbdg10/bg16/d",
  "9ffdffffffffbefbfffffbffffffffbfbbg144/"]

/-- Packed bitset 79 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask79 : Nat := sunMask% [
  "g164/efffffdffdffffffffeeffffdffdg26/eefffffeg17/efffffffdg37/efeg16/eeg51/eg23/dfffff",
  "ffbg17/bg172/eg16/dg14/ag44/dg11/cg193/eg17/cg17/eg35/efbfffdg17/efdfffffdg181/eeeg16/",
  "eeffffeg18/bfbg25/eeafbg27/ag40/ddfdfec9fdfffffffefceffffcg17/bfbg15/9g13/bffffefffddg",
  "18/eg45/cg52/cg24/dg10/eeffffffeg76/ebg17/bg16/ebg22/eg47/dg16/dfffffdcffdg116/cg22/dg",
  "35/dg12/effbg19/ddg26/bg165/dffffdg29/eg19/bffdfdg41/deg759/cffdg13/cfdffffceg16/dffdg",
  "13/cfdfffffffffefffffffdg15/cg54/dffdg49/dg35/ddffffffff9g17/bg22/eg42/dg13/effeffffff",
  "ffeffeffffdg19/dg193/ddg10/dfffffddg17/dg52/dg53/ceffdg16/edg28/bffeg15/bg28/abg75/aag",
  "17/bg18/bfffbeg16/eeffffaabg37/edfeffeg31/eag22/dg11/eeffffdg43/bg162/"]

/-- Packed bitset 80 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask80 : Nat := sunMask% [
  "g164/efefffdffffffffdffeeefffcefdg51/efffffeffffdg12/effffeg18/eg16/eeg13/9g38/effbg20",
  "/dffdfffbfbg14/eafbffeeg10/eg187/ag44/dg11/cg479/eeeg22/effffffffbfffffffffbfbg25/efaf",
  "bg27/afbg15/affffeg11/eefbffdffdfeffedfffffffefdeffeg17/eeg18/dg10/efefffffffffddg25/d",
  "ffffffffeg17/efeg11/eg32/eg17/cffag29/bffeg11/dg14/eg28/dfdfffffffffeg13/bffebfffffeg1",
  "1/bg16/eag16/dbfdffdg23/eeffffeeg11/bfbfecg23/eg17/effbg47/bg26/eg53/dffbg25/dg15/bfff",
  "ffffdfffffffffbfddg26/bg19/eg26/eg16/bg11/bg17/bg36/bg28/bbfffddfffdfdeg14/dg12/eg22/d",
  "ffbg45/dg11/efefffeg11/efeg148/eg39/cfag15/cg47/dg13/efffefeg448/dffdg13/dfdffffdg14/b",
  "ffdff9g13/dfdg13/bg13/ddff9g49/efffffffffdg14/dfffffdfffffffeg20/cffeg32/ddffffffffdfd",
  "dffdg49/efeg21/efefdg13/effeffffffffeffeg22/eedfffeg23/eg11/eeg152/dg89/dg11/dg41/cffe",
  "dg16/eg29/bffeg15/bg29/bg19/eg14/ebg33/dfdfffeag17/bfffffbg12/bg21/efffffafbfffffdg15/",
  "eg11/afbfedffdfeffbffffffffdfdg11/dfffffeag68/dfffdfffffffffeg18/bbg144/"]

/-- Packed bitset 81 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask81 : Nat := sunMask% [
  "g170/dffdfffffdffffffffdffdg20/dg38/dg109/eg23/dg221/ddfffffffeg20/eg23/dg11/cg225/dg4",
  "1/bg23/dfffffdg215/bg11/bg29/bg68/dffffeffedfffffffeffeg63/dg19/eg98/eg35/eg81/9g110/d",
  "g16/dfffffdfffdg37/edg100/dfffffddffbg31/dg29/ddg26/bg226/bfffdg17/dg10/ddg767/dffdg13",
  "/dffffffdfffffdg10/ddffdg107/dg14/dfffffdg34/ddg28/ddffffffff9g17/bg65/dg13/effeffefff",
  "ffeffeg24/dg205/dfffffddg17/dg22/dg29/dg56/edg16/edg47/bg29/bg68/dg35/dffffffffbffffff",
  "ffdg11/dfffffffabg324/"]

/-- Packed bitset 82 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask82 : Nat := sunMask% [
  "g164/eeefffdffffffffdffeeefffdffdg20/efffffeeg23/eg10/dg17/eg18/efffffbg11/efffffeg29/",
  "bg47/bg23/ag243/dg11/dg211/cg11/dfdfffeg53/dfdg194/eeg16/eeffffeffffffffbfffffffffbfbg",
  "27/ag29/bfbg15/bffffebg16/dffffeffedfffffffefdeg14/eg25/dg22/dg26/dg40/eg52/eag29/bffe",
  "ffffffffbg59/efffffffffddf9ffebag16/bg16/eag52/eeg15/ecg16/dfffffceg41/cg95/eg11/dffbf",
  "feg28/dffffffeg22/ddg29/eg16/eg26/eg28/bfffffeg11/bg53/bbg15/ddfffdfdg15/dg38/bfffdg17",
  "/dg10/ddg11/dg180/eg123/efeg23/beg11/efffffeg10/affffdffdfffffffffbbffffbffffdfffffffe",
  "g21/eeg10/dfbdg15/bg304/dffdg13/dfdffffdg14/bffdff9g15/dg27/ddg38/bg13/eeffffffffdg14/",
  "dfffffdffffeffeg23/effddg28/ddffffffff9ffdffdg11/bffeg48/dg13/dg15/eeffffffffeefeg21/e",
  "ffdfffffdg21/eg165/dg59/dg29/dg53/dffedg15/eeg29/bffffeg43/bg21/efbg45/dfdg22/bfffffbg",
  "34/efffffbbbfffffdg15/efbg300/"]

/-- Packed bitset 83 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask83 : Nat := sunMask% [
  "g164/ceefffdfdfffffd5ffeeefffcefdg20/eg30/efdfffff7ffdg12/effffefefffffffffcfcdffeffef",
  "ffffcfffffffffafeff8efffffff9g14/aafeffbbg16/affbg20/dffdfffbfbg20/eefaffffffff8afbg16",
  "3/ag18/afaffefffffeag16/c4f9ffabfeffffffff93g10/cffcg27/7g448/e6eg16/7ff7fb66fffff7f3f",
  "fffffff77fbffffffff67fffffffffeeffffe76f3fffffffb77g17/7f3g15/effff67fffffffffbeefbffd",
  "ffdfeffc4fffffffecdcdfee7f7g13/ee7fefeeffefefffffffddffeefffffe7e7ffffffffddfffffffffe",
  "c7ccfff7f7fffff5g26/cdccfe7g35/bbfff8fbfffabbbffbbfdff8f38ffe3g16/b35ffffbbbffe7feffff",
  "19ffdg12/bfag14/bb3bg11/95fffffffbfea7fbeefbff7ffbffefafff5effffeabafbfbfffbff9fffffdf",
  "fb6af7g14/dbfdff5fddg20/eeeffb6ea2fffffffb5999fecg23/affbg14/8ff9faaffbfbg11/ecg38/dg1",
  "4/affbfbg11/99g23/9ff7fffffffb1ff3ffbfffff7ffffbbffbfb3ffff9fffffdffffff3ffbfffffff9ff",
  "fffd9ffffd5ffffffff3fd7ff7g11/3fbfff3ffffffffdffbfe7ffefdffd7fffffffefbafff1dafff17f5g",
  "15/bbffebaeffdf6fffcdfdfff33e7g15/dddfddffcg20/7af6ff77b7fffffffdb99fffddfffcffag14/af",
  "fffff37fffbbbfffef7fffaffbffffffff8f3bfff5g16/b1g10/d57g10/1g11/2faffeefefffffffffc5eg",
  "148/effffff8g22/7fffffffffaf2fffafffffeffcffcff8g28/bg12/dffdg13/eaffef6fffffffffbf28g",
  "11/cfffffffffcf8fffff8g15/dfffffefffffefafffffffffcfdfffefeg21/eg11/dg11/eg17/cf8g146/",
  "efcf4fefff6fffffffafdf4g15/ag11/efeg13/cg17/9f7fffffdfdfcf6fcfffbfdg19/bfff7fffffff9ff",
  "ffffdff5fffff7fffffffb1dfdff9g11/bffbff1ff9fbfffffff7fffdf5ffffbffffbf7fbg13/d9ffdffff",
  "fffff7f3g19/b77fbfffffffdddfdfe6ffffffffcfffffffa2ff6ff1fdbff1fdg15/effffe6fffffffdffd",
  "5fdg15/1fffffffddfd5fffffffd9fd1ff5ffffffff3ff3ff6ff6ffffffff2g22/a2ab6fa26g15/cfafdff",
  "fffffefa8ffaf2afffffbffa23eg14/d9d9dff66ccfffbb9ff3ff7fffffffffbbbfaf6f2fffffff9f48ag1",
  "51/dfff7g11/7fff7g15/dg12/77fffffffffdg18/7g11/77fffff5f7fdfff7ffffffff7fffff7g10/df5f",
  "ffffffffdffcdfffffffbff9dfaff8ffbffdg18/bffff8ffaffffffff9ffffffbg28/bbg19/affebg10/89",
  "g21/bf7fffffffff5fdfffeaffffffafffffffffaafffff9fffff9ffff3fbg21/efffff391fffff5g15/ef",
  "efffffffff2d8fefff6feffa6g10/b7g11/7ffffag11/bbfeffbg71/e7g10/bbg144/"]

/-- Packed bitset 84 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask84 : Nat := sunMask% [
  "g164/ceefffdfdfffffd5ffeeefffcefdg20/eg30/efdfffff7ffdg12/effffefe7ffffffffcfcdffeffef",
  "ffffcfffffffffafeff8efffffff9g14/aafeffbbg16/affbg20/dffdfffbfbg20/eefaffffffff8afbg16",
  "3/ag18/afaffefffffaag16/c4f9ffabfeffffffff93g10/cffcg27/7g448/e6eg16/7ff7fb66fffff7f3f",
  "fffffff77fbffffffff67fffffffffeeffffe76f3fffffffb77g17/7f3g15/effff67fffffffffbeefbffd",
  "ffdfeffc4fffffffecdc5fee7f7g13/ee7fefeeffefefffffff5dffeefffffe7e7ffffffffddfffffffffe",
  "c7ccfff7f7fffff5g26/cdccfe7g35/bbfff8bbfffabbbffb3fdff8f38ffe3g16/b35ffffbbbffe7feffff",
  "19ffd7g11/bfag14/bb3bg11/95fffffffbfea7fbeefbfb7ffbffefafff5effffeabafbfbfffbff9fffffd",
  "ffb6af7g14/dbfdff5fddg20/6eeffb6ea2fffffffb5999fecg23/affbg14/8ff9faaffbfbg11/ecg38/dg",
  "14/affbfbg11/99g23/9ff7fffffffb1ff3fbbfffff7ffffbbffbfb3ffff9fffffdffffff3ff3fffffff9f",
  "ffffd9ffffd5ffffffff3fd7ff7g11/3fb7ff3ffffffffdffbfe7ffefdffd7fffffffefbafff15afff17f5",
  "g15/bbffebaeffdf6fffcdfdfff33e7g15/dddfddffcg20/7af6ff77b7fffffffdb99fffddfffcffag14/a",
  "ffffff37fffbbbfffe77fffaffbffffffff8f3bfff5g16/b1g10/d57g10/1g11/2faffeefefffffffff45e",
  "g148/effffff8g22/7fffffffffaf2fffafffffeffcff8ff8g28/bg12/dffdg13/eaffaf6fffffffffbf28",
  "g11/cfffffffffcf8fffff8g15/dfffffefffffefafffffffffcfdfffefeg21/eg11/dg11/eg17/cf8g146",
  "/efcf4fefff6fffffffafdf4g15/ag11/efeg13/cg17/9f7fffffdfdfcf6fcfffbfdg19/bfff7fffffff9f",
  "fffffdff5fffff7fffffffb1df5ff9g11/bffbfb1ff9fbfffffff7fff9f5ffffbffffbf7f3g13/d9ffdfff",
  "7fffff7f3g19/b77fbfffffffdddfdfe6ffffffffcfffffffa2ff6ff1fd3ff1fdg15/effffe6fffffffdff",
  "d5fdg15/1fffffffddfd5fffffffd9fd1ff5ffffffff3ff3ff6ff6fffffffb2g22/a2ab6fa26g15/8fafdf",
  "ffffffafa8ffaf2afffffbffa23eg14/d9d9dff66ccfffbb9ff3ff7fffffffffbb3faf6f2fffffff9f48ag",
  "151/dfff7g11/7fff7f7g13/dg12/77fffffffffdg18/7g11/77fffff5f7fdfff7ffffffff7ff7ff7g10/d",
  "f5fffffffffdffcdfffffffbff9dfaff8ffbffdg18/bffff8ffaffffffff9ffbfffbg28/bbg19/affebg10",
  "/89g21/bf7fffffffff5fdfffeaffffffafffffffffaafffff9fffff9ffff3f3g21/efffff391fffff5g15",
  "/efefffffffff2d8fefff6feffa6g10/b7g11/7ffffag11/bbfeffbg71/e7g10/bbg144/"]

/-- Packed bitset 85 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask85 : Nat := sunMask% [
  "g164/efeg15/efefffeg83/eg20/eg15/bg13/bg14/effefffbg16/effbg27/bfbg20/effeg196/affffff",
  "ffeeg22/affeg20/effeg476/eg23/bfffffffffbg11/bg25/efffbg29/bg31/bfffbfffffffeffeefffff",
  "fffefeffeeg16/eeffefeeffeg133/efffffag13/bag28/bbffeffefffffbg17/eg14/bfbbg11/bg11/bg1",
  "2/bffefbg16/bg15/bebg17/bg28/efffffeffefffffffbfbbbfeeg23/effbg14/effbg74/eg16/bg149/e",
  "fffeg22/ag23/bffffbg17/beg65/bffffffffeffag14/ag11/bfffffefffffaffbg11/bg57/efeffeeg16",
  "9/ag32/efbfffaffffffffefffffag59/effeg11/bffbg11/efffffffffefafffffag21/efffffefag17/e",
  "g21/eg23/eg19/bg308/bg21/bfffffbg25/bfffbg29/bg37/eeffffffffeg38/eg77/effeg31/eeffffee",
  "g16/eg14/efffffeffffffffeefeg365/eg11/bfffffaffbg21/bffffag18/bg29/bg19/eg15/bg21/bg18",
  "/ag23/bg40/bbg24/efffffffffbfffefffefeffaeg10/bg17/ag11/bg89/bbg144/"]

/-- Packed bitset 86 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask86 : Nat := sunMask% [
  "g179/7g71/7g41/eg15/bg13/bg21/bg19/bg27/bfbg23/ag175/ag50/bffaffeg20/effeg626/effe6g10",
  "/effffff7g19/efffeg45/7effff7f7fffff7g93/7ag22/7fffffbffffffefffffbg17/eg16/3bg11/b7ff",
  "fffffbffbffbfffbfffffbg21/bffffffbffffffffbfff7g15/bg33/bffb3fffffffffbbbg29/bg17/bfbf",
  "ffbg73/bg165/efffff7fffffffffbbg10/7f7g27/7g13/7g53/7g10/bffffffffeg17/afffffff7g15/ag",
  "13/7g35/7g27/eg13/7g156/ag38/ag14/ag59/effeg14/bg11/eg11/afffffeg29/ag17/eg65/bg294/7f",
  "ffff7g35/bfffffffff7fffff7g41/7f3g23/bg125/7g11/7fffff7g33/bfffeg19/bg11/beffff3efffff",
  "fffeffeg28/bfbfffff7g17/3fffffffff7fbg155/7g15/7g29/7g41/7fffff7f7fffff7g49/bffbffaffe",
  "ffbg21/bffffag11/bffffffbg49/afffbg11/bg21/bf7fffffffff7g13/eg16/bfffffbg34/bbffffff7g",
  "27/bfffefffefefff6g10/b7g11/7g106/bg145/"]

/-- Packed bitset 87 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask87 : Nat := sunMask% [
  "g164/eeeg15/eeeg27/eg30/eg23/effffeg17/effefffffefffffffffeffffeefffffffbg21/bg16/eg53",
  "/eefbg196/eg32/affeg20/effeg476/eeeg22/effffffffbg11/bg25/efeg47/effffeg22/effeeffffff",
  "ffefeg45/eg73/eeg64/ag29/bffeffeg23/eg41/eg12/bffefag14/bfbg15/beag46/eefffbeefeg13/ee",
  "g23/effbg25/bg12/eg53/effffbg71/bg71/bg17/efffeg22/bg28/bfffffeg11/bg47/efeg28/bg14/bg",
  "11/bfbg24/bg226/eg41/bg77/efffefeg24/eg11/efffffag29/bg17/eg21/eg23/eg19/eg330/bfffffb",
  "g25/bg53/bfffbg13/eeffffffffeg17/bg98/effeg32/eefffeeeg45/eefeg52/eg12/eg299/eg17/affb",
  "g26/bg68/afffbg10/eg65/bg34/eg43/efefffefeffaeg28/ag247/"]

/-- Packed bitset 88 in the quad geo8r07pos z certificate. -/
noncomputable def certificateQuadGeo8R07PosZMask88 : Nat := sunMask% [
  "g179/7ffffffffeg23/eg412/eag17/efbffabfeg23/eg476/e7g17/7ff7ff77fffffff3g11/bffffffff7",
  "7g15/eg12/77g55/bfffffffeffeeg37/eeffefeg12/efffffffeg21/e7eg88/bfffffbg11/7ag22/7g12/",
  "eg23/eg29/b7fffffffbffbfffffffff7ffbg14/ebfbfbg17/b6ff7g20/7g23/effffbeff7g11/bffeg23/",
  "affbg14/effffbaffbfbg12/eg53/effffbg36/bg28/bfffbfb7g35/bg17/7g16/bfff7g11/bff7ffeg20/",
  "3fbfff37f7g15/bg11/7g10/3ff7g47/6fffff7g37/bffffff77g15/bg13/7ffff7g17/7g11/77g10/7g18",
  "7/bg22/7g11/bfffag14/bg62/eg26/eg11/bfffffag21/efffffefafffffffffefffffffeg21/eg23/eg1",
  "66/efffefefff7g11/7g29/eg33/7g11/7g27/bfff7g17/7fffff7g32/bffbfbfffffff7fffff7ffffbfff",
  "fbg18/bg38/bg31/b3ff7ff3fffff7g17/effffe6g29/7g23/3g14/7ffeff7g32/7ffffe6g31/effff7eff",
  "ffffffe6feg33/7g20/7g167/7g44/7g29/7g11/7g64/bffbfffffaffbg21/bffffag11/bg56/affebg11/",
  "bg33/7g30/bfffffbg74/efff6feffa6g10/b7g11/7g17/bg234/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R07PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R07PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R07PosZMask2
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R07PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo8R07PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo8R07PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo8R07PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo8R07PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo8R07PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo8R07PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo8R07PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo8R07PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo8R07PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo8R07PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo8R07PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo8R07PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo8R07PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo8R07PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo8R07PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo8R07PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo8R07PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo8R07PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo8R07PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo8R07PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo8R07PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo8R07PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo8R07PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo8R07PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo8R07PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo8R07PosZMask29
private noncomputable def m30 : Nat := certificateQuadGeo8R07PosZMask30
private noncomputable def m31 : Nat := certificateQuadGeo8R07PosZMask31
private noncomputable def m32 : Nat := certificateQuadGeo8R07PosZMask32
private noncomputable def m33 : Nat := certificateQuadGeo8R07PosZMask33
private noncomputable def m34 : Nat := certificateQuadGeo8R07PosZMask34
private noncomputable def m35 : Nat := certificateQuadGeo8R07PosZMask35
private noncomputable def m36 : Nat := certificateQuadGeo8R07PosZMask36
private noncomputable def m37 : Nat := certificateQuadGeo8R07PosZMask37
private noncomputable def m38 : Nat := certificateQuadGeo8R07PosZMask38
private noncomputable def m39 : Nat := certificateQuadGeo8R07PosZMask39
private noncomputable def m40 : Nat := certificateQuadGeo8R07PosZMask40
private noncomputable def m41 : Nat := certificateQuadGeo8R07PosZMask41
private noncomputable def m42 : Nat := certificateQuadGeo8R07PosZMask42
private noncomputable def m43 : Nat := certificateQuadGeo8R07PosZMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo8R07PosZMask44
private noncomputable def m44 : Nat := certificateQuadGeo8R07PosZMask45
private noncomputable def m45 : Nat := certificateQuadGeo8R07PosZMask46
private noncomputable def m46 : Nat := certificateQuadGeo8R07PosZMask47
private noncomputable def m47 : Nat := certificateQuadGeo8R07PosZMask48
private noncomputable def m48 : Nat := certificateQuadGeo8R07PosZMask49
private noncomputable def m49 : Nat := certificateQuadGeo8R07PosZMask50
private noncomputable def m50 : Nat := certificateQuadGeo8R07PosZMask51
private noncomputable def m51 : Nat := certificateQuadGeo8R07PosZMask52
private noncomputable def m52 : Nat := certificateQuadGeo8R07PosZMask53
private noncomputable def m53 : Nat := certificateQuadGeo8R07PosZMask54
private noncomputable def m54 : Nat := certificateQuadGeo8R07PosZMask55
private noncomputable def m55 : Nat := certificateQuadGeo8R07PosZMask56
private noncomputable def m56 : Nat := certificateQuadGeo8R07PosZMask57
private noncomputable def m57 : Nat := certificateQuadGeo8R07PosZMask58
private noncomputable def m58 : Nat := certificateQuadGeo8R07PosZMask59
private noncomputable def m59 : Nat := certificateQuadGeo8R07PosZMask60
private noncomputable def m60 : Nat := certificateQuadGeo8R07PosZMask61
private noncomputable def m61 : Nat := certificateQuadGeo8R07PosZMask62
private noncomputable def m62 : Nat := certificateQuadGeo8R07PosZMask63
private noncomputable def m63 : Nat := certificateQuadGeo8R07PosZMask64
private noncomputable def m64 : Nat := certificateQuadGeo8R07PosZMask65
private noncomputable def m64c0 : Nat := certificateQuadGeo8R07PosZMask66
private noncomputable def m64c450 : Nat := certificateQuadGeo8R07PosZMask67
private noncomputable def m65 : Nat := certificateQuadGeo8R07PosZMask68
private noncomputable def m66 : Nat := certificateQuadGeo8R07PosZMask69
private noncomputable def m67 : Nat := certificateQuadGeo8R07PosZMask70
private noncomputable def m68 : Nat := certificateQuadGeo8R07PosZMask71
private noncomputable def m69 : Nat := certificateQuadGeo8R07PosZMask72
private noncomputable def m70 : Nat := certificateQuadGeo8R07PosZMask73
private noncomputable def m71 : Nat := certificateQuadGeo8R07PosZMask74
private noncomputable def m72 : Nat := certificateQuadGeo8R07PosZMask75
private noncomputable def m73 : Nat := certificateQuadGeo8R07PosZMask76
private noncomputable def m74 : Nat := certificateQuadGeo8R07PosZMask77
private noncomputable def m75 : Nat := certificateQuadGeo8R07PosZMask78
private noncomputable def m76 : Nat := certificateQuadGeo8R07PosZMask79
private noncomputable def m77 : Nat := certificateQuadGeo8R07PosZMask80
private noncomputable def m78 : Nat := certificateQuadGeo8R07PosZMask81
private noncomputable def m79 : Nat := certificateQuadGeo8R07PosZMask82
private noncomputable def m80 : Nat := certificateQuadGeo8R07PosZMask83
private noncomputable def m80c0 : Nat := certificateQuadGeo8R07PosZMask84
private noncomputable def m81 : Nat := certificateQuadGeo8R07PosZMask85
private noncomputable def m82 : Nat := certificateQuadGeo8R07PosZMask86
private noncomputable def m83 : Nat := certificateQuadGeo8R07PosZMask87
private noncomputable def m84 : Nat := certificateQuadGeo8R07PosZMask88

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [93897, 103005, 93941, 100609, 315677, 67, 195201, 160684, 34414, 127250, 157771, 208480,
    205402, 27155, 27081, 100706, 61563, 284598, 129, 217456, 205414, 108336, 260659, 199197,
    169402, 515, 178913, 199368, 199387, 340515, 94184, 199439, 288, 37593, 10131, 34747, 391,
    161317, 198423, 69850, 26863, 27285, 68247, 10164, 34945, 139342, 208123, 79010, 79505,
    103264, 266368, 179227, 272330, 150317, 107232, 52582, 104522, 53483, 248569, 280780, 281599,
    186664, 199480, 68357, 35809, 193418, 205605, 104153, 52708, 229292, 123109, 136420, 266602,
    115805, 104555, 11290, 266849, 80538, 97304, 79810, 260983, 161369, 267641, 68329, 125652,
    80132, 222510, 220124, 12198, 150801, 95477, 10961, 94737, 266668, 317528, 94767, 79851,
    11887, 261007, 11923, 39324, 348596, 272047, 150843, 125787, 27458, 29252, 139359, 151001,
    112324, 49977, 64743, 147240, 64663, 136438, 266645, 95670, 35042, 35887, 70776, 299326,
    101209, 97337, 136414, 39539, 61724, 95654, 28406, 61815, 260870, 35948, 11506, 272173,
    189552, 163792, 180330, 28243, 198630, 150798, 46124, 107974, 95016, 229484, 54442, 200270,
    236595, 30742, 254466, 142995, 29326, 116123, 2493, 322492, 46286, 206291, 3894, 29492,
    271495, 266931, 321999, 71677, 28841, 67148, 177341, 270794, 299209, 185860, 38024, 113081,
    322313, 97596, 113098, 317775, 348684, 40897, 142361, 170838, 4202, 152510, 389554, 218330,
    150878, 149927, 2316, 303980, 188271, 96171, 299163, 200043, 54107, 294120, 208860, 392638,
    109492, 103555, 38008, 242001, 200926, 71554, 292185, 286205, 348634, 35499, 81201, 46166,
    311543, 218213, 95771, 316679, 48961, 2095, 294311, 2800, 96429, 46818, 239780, 279601,
    209150, 344286, 82169, 164455, 208906, 187108, 381003, 71982, 322502, 267055, 136752, 49795,
    175912, 116745, 206556, 348656, 266765, 303185, 97647, 259261, 211908, 161826, 72202, 13404,
    109784, 293482, 137082, 222882, 126100, 123384, 279355, 112772, 83322, 338119, 291370, 128693,
    131935, 66546, 50800, 72481, 153249, 112802, 262083, 233785, 142408, 98088, 4816, 319497,
    17181, 250531, 98130, 82732, 206702, 262168, 110287, 181699, 294371, 73976, 127893, 14709,
    2408, 269980, 28783, 284814, 266730, 109515, 176866, 185785, 12957, 321162, 97562, 261196,
    168536, 335523, 101861, 82403, 163552, 130187, 292507, 143132, 151385, 170211, 294517, 53029,
    273359, 31129, 217850, 113135, 284845, 290895, 170294, 117624, 294573, 229931, 309015, 268679,
    83400, 15201, 116513, 50793, 143970, 198618, 181423, 44298, 196205, 254704, 209255, 38414,
    85745, 229605, 188532, 237164, 270588, 147819, 67565, 148785, 290222, 206712, 85153, 164368,
    132376, 218129, 132427, 51117, 290833, 85267, 350386, 45570, 124997, 320685, 65250, 237198,
    171247, 62464, 41253, 126349, 380301, 153548, 137595, 228422, 261465, 67574, 54713, 46683,
    262237, 128950, 304653, 5641, 31968, 108111, 310308, 127689, 84314, 168966, 170626, 272686,
    348774, 266883, 200093, 151404, 2560, 123331, 288278, 169772, 40739, 40767, 82448, 116810,
    140651, 233866, 84466, 96765, 186401, 29929, 117589, 292484, 228241, 180896, 278116, 290067,
    73355, 16578, 293671, 337634, 4143, 317681, 65077, 299286, 262064, 105500, 159323, 84971,
    278019, 346555, 267088, 15602, 65635, 85784, 244275, 144255, 55383, 290245, 290038, 208532,
    325068, 117865, 291624, 132592, 144460, 30368, 317815, 113503, 267181, 4955, 236996, 223471,
    137639, 218485, 144555, 103859, 30564, 85507, 55562, 5149, 196251, 223516, 348748, 348761,
    74233, 97240, 171514, 242468, 380335]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [86349, 213086, 133091, 290327, 123995, 409460, 118432, 133104, 127148, 288532, 113870, 315159,
    271032, 57029, 369668, 348901, 149597, 309477, 38580, 348943, 267325, 242524, 267343, 376290,
    108530, 86975, 319660, 177627, 349002, 374155, 194544, 114084, 202185, 19585, 360228, 274462,
    237739, 118589, 394552, 230615, 274536, 334930, 244983, 305739, 320888, 19980, 408542, 118693,
    208590, 344802, 410113, 57529, 207123, 393913, 323299, 20344, 142555, 148358, 310839, 336078,
    432194, 428199, 416009, 87739, 282162, 110622, 338289, 36964, 377853, 20598, 32607, 20637,
    429870, 159616, 287073, 360553, 432938, 41634, 381031, 355761, 349104, 349132, 296255, 416046,
    296288, 87935, 278301, 227210, 166495, 245244, 293161, 197971, 176266, 74982, 128076, 416407,
    417092, 349146, 302778, 396952, 315854, 229178, 370821, 411384, 321493, 224701, 256731,
    119210, 251642, 179678, 110679, 188815, 162555, 349269, 186126, 407223, 380680, 325107,
    102687, 119876, 356106, 257151, 291913, 106385, 347141, 349308, 214898, 349322, 75786, 33282,
    211290, 363138, 299695, 324054, 225072, 283730, 203358, 59302, 364801, 197045, 330546, 108159,
    324117, 237894, 423762, 215213, 249929, 314021, 339155, 420936, 225254, 349391, 324282,
    220705, 371736, 349398, 414386, 90147, 106580, 108653, 315905, 257364, 399122, 419822, 242268,
    264402, 292919, 8688, 349471, 168079, 412637, 349488, 219487, 366302, 60047, 90736, 349571,
    9395, 360150, 23829, 260442, 423393, 60172, 264847, 349680, 368039, 397243, 62725, 339380,
    60233, 203956, 23977, 60359, 174444, 337338, 91325, 363867, 33749, 156505, 60547, 358887,
    349782, 350984, 24219, 196374, 349802, 24270, 42042, 349845, 165526, 349887, 349898, 401650,
    384293, 193303, 271220, 315440, 432305, 156720, 246523, 349908, 134250, 134346, 219682, 91875,
    278755, 415560, 160187, 276910, 349926, 378264, 301705, 24902, 156835, 349948, 399367, 234675,
    349962, 42249, 349977, 247595, 399422, 92260, 429505, 350015, 259960, 350025, 141578, 126789,
    350038, 372391, 350058, 397367, 350076, 359099, 350090, 234747, 92901, 106776, 162903, 277434,
    322177, 138492, 356608, 298371, 135395, 428388, 301528, 165795]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26, 66310, 9964, 93953, 45167, 69638, 34501, 34393, 38765, 43565, 45726, 10263, 266328, 279563,
    10409, 53425, 100800, 260732, 34640, 42544, 314900, 26931, 63597, 63977, 208511, 38879,
    266461, 69936, 260745, 124452, 68277, 10465, 108278, 63166, 127357, 271362, 233539, 27062,
    66919, 49238, 248200, 383, 125538, 260683, 260819, 139296, 79373, 94949, 220370, 69876, 52679,
    27261, 34608, 10627, 101007, 103166, 111529, 48895, 37635, 37582, 247074, 64031, 111331,
    95201, 103249, 260936, 79761, 52696, 142051, 61754, 129531, 101537, 44079, 104473, 271487,
    79247, 80085, 35845, 53833, 125699, 79619, 266550, 37973, 793, 45259, 70277, 269619, 3699,
    266589, 53791, 12237, 38971, 115868, 140108, 189539, 1823, 61792, 1690, 260889, 330904, 80189,
    105315, 36050, 196013, 1478, 34891, 35983, 199749, 35132, 79937, 43950, 1644, 199778, 40550,
    12045, 104107, 1714, 11094, 3737, 163761, 220349, 330338, 189312, 195677, 272119, 126052,
    255704, 160839, 62285, 340891, 319454, 270755, 82281, 200332, 73111, 262021, 362078, 97980,
    209292, 189369, 267118, 132384, 55367, 252918, 177446, 84108, 181619, 11124, 64871, 52856,
    28325, 124604, 266472, 70861, 104622, 95522, 53897, 49962, 150624, 95430, 205895, 268486,
    351025, 260095, 198344, 407889, 112404, 376056, 111571, 267705, 61870, 229404, 81810, 127514,
    72838, 45326, 254691, 308955, 261539, 3921, 112659, 43992, 319433, 81320, 280404, 151327,
    112434, 68664, 96402, 372194, 2115, 266981, 38280, 273309, 101389, 201666, 81416, 178006,
    272639, 143084, 35659, 167108, 29852, 66521, 101427, 142280, 243673, 164223, 273672, 83374,
    5380, 65088, 116955, 55073, 14552, 152584, 47006, 403208, 294896, 15715, 237169, 167606,
    17240, 53164, 36691, 241412, 261761, 149311, 61969, 178159, 262177, 181146, 344190, 152866,
    290099, 179412, 55400, 351021, 369268, 206102, 124768, 109063, 84153, 62010, 127672, 131485,
    131495, 131507, 56225, 273659, 354968, 74208, 118287, 427765, 113779, 213125, 373590, 432944,
    189381, 86948, 244891, 267351, 148213, 227995, 213745, 230779, 263496, 344850, 420517, 224643,
    349236, 389959, 119779, 207484, 58883, 319789, 345350, 382804, 429592, 214892, 203276, 297102,
    420546, 350316, 102823, 219517, 260449, 328885, 350325, 186574, 364951, 60523, 166712, 197428,
    284116, 42179, 325449, 265414, 375707, 66179]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [9938]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [34366, 48458, 103104, 109173, 10013, 157796, 104062, 241177, 37650, 94917, 34863, 157822,
    52625, 11558, 199410, 157994, 115625, 94541, 12098, 255575, 103098, 10335, 551, 175730,
    243572, 300295, 279377, 147105, 158223, 80908, 115958, 211971, 179507, 31559, 73949, 252743,
    193318, 260924, 35860, 45238, 96115, 101100, 115764, 169224, 80461, 270565, 170097, 149131,
    2461, 325010, 116163, 166028, 38256, 308962, 292369, 268669, 73389, 176146, 3158, 300131,
    113176, 294637, 143443, 17277, 65677, 226963, 55532, 229101, 16372, 5290, 350406, 295768,
    263180, 350521, 237814, 146116, 397954, 125020, 90883, 265054, 219770, 265832]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [7, 56, 109173, 45212, 10481, 112081, 64526, 10335, 66348, 157994, 157822, 124500, 94304, 69364,
    28123, 10662, 272186, 300295, 103027, 79697, 95109, 63287, 11836, 70544, 112474, 18115,
    113517, 229101, 124482, 94097, 35017, 104421, 70663, 35402, 28502, 45238, 96140, 35250,
    112205, 169513, 280974, 81015, 199823, 250618, 243972, 71598, 206330, 321281, 71805, 116908,
    3158, 73724, 50941, 294637, 17215, 164713, 132563, 250745, 228400, 171112, 97220, 112875,
    5290, 357989, 263170, 402052, 207033, 267516, 425546, 403391]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [34366, 48458, 10481, 103104, 109173, 64526, 104062, 124500, 157822, 277819, 10335, 66348,
    199410, 115625, 28123, 12098, 100953, 103027, 255575, 28502, 158223, 95109, 169224, 80908,
    115958, 102197, 124482, 193318, 10450, 96115, 158104, 96140, 115834, 28423, 270565, 170097,
    243707, 128654, 340639, 167034, 71805, 308962, 136677, 14157, 73389, 55752, 176146, 294637,
    186938, 309120, 144267, 187149, 65677, 255985, 132563, 226963, 73949, 112875, 5290, 378906,
    350406, 206972, 263170, 350521, 397954, 428608, 198111, 23851]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [34366, 166779, 93953, 34393, 48458, 34501, 10013, 43565, 38757, 43585, 66910, 94252, 10263,
    314900, 157822, 107003, 53425, 10409, 27062, 27261, 38879, 241177, 157796, 63166, 103071,
    208464, 260745, 52696, 10335, 266461, 69936, 68277, 63977, 199410, 272134, 127357, 260732,
    34786, 142051, 383, 104062, 193318, 147105, 10465, 94949, 34608, 220370, 79487, 259227,
    312139, 271362, 103104, 175730, 125548, 79373, 260819, 107077, 180296, 103162, 52625, 71037,
    270565, 64031, 107891, 150543, 79247, 39023, 115625, 247074, 129531, 189539, 1823, 61792,
    70861, 52642, 104473, 150404, 12098, 103307, 94917, 10627, 80087, 35845, 11124, 35860, 101007,
    125699, 169224, 103249, 68527, 104107, 260889, 243572, 290857, 260936, 142820, 3699, 53791,
    12237, 321880, 158104, 142807, 37973, 27953, 158955, 330904, 37718, 37777, 70277, 62285,
    40067, 37568, 42957, 104736, 266579, 35132, 95377, 101100, 11412, 95522, 40550, 49962, 150624,
    1724, 49654, 11094, 95430, 299138, 220761, 126968, 127514, 206365, 364385, 160839, 319454,
    143281, 248283, 211971, 96912, 68475, 269619, 158223, 64871, 233647, 115868, 96115, 266472,
    281634, 12045, 3737, 64944, 163775, 158153, 220458, 330338, 407889, 180470, 81810, 116163,
    128654, 115958, 35337, 271513, 200979, 12873, 96344, 43992, 112434, 322227, 308962, 255704,
    241231, 81389, 71887, 292369, 95889, 136738, 29852, 162084, 229122, 31118, 14344, 116853,
    31164, 278077, 73389, 153228, 176146, 3135, 188477, 116955, 105088, 322217, 209292, 370733,
    131262, 206102, 73949, 273659, 322825, 158044, 79619, 44065, 1644, 80423, 151037, 39622,
    49585, 81636, 205895, 268486, 149131, 209002, 2461, 112430, 170121, 148762, 45326, 292300,
    14777, 38256, 261344, 96402, 281488, 269673, 35659, 167108, 130458, 110062, 29821, 140145,
    14217, 72082, 13364, 299497, 96626, 290188, 109808, 124699, 237111, 16509, 117508, 143186,
    96713, 273043, 73318, 17899, 195321, 104988, 84578, 273674, 83374, 5380, 65424, 229084,
    179507, 143443, 102197, 96942, 320188, 189369, 152584, 266805, 83736, 337416, 3490, 309175,
    17240, 36691, 144267, 261775, 17277, 61969, 259722, 55330, 65677, 401985, 126334, 47050,
    290232, 230011, 226530, 142435, 226963, 97107, 261887, 85412, 110360, 16249, 200764, 30651,
    249604, 72764, 267208, 74208, 5290, 387584, 378906, 230532, 263018, 350406, 305492, 195565,
    267351, 213745, 255444, 230779, 350298, 32538, 358194, 325932, 283294, 41600, 167713, 43391,
    263579, 350575, 374782, 263603, 74930, 227275, 344850, 228609, 380517, 207484, 429592, 431502,
    328421, 320960, 387870, 22883, 377392, 392311, 179010, 90301, 37267, 102823, 184466, 192978,
    121197, 216009, 279467, 339558, 60523, 265054, 279472, 165592, 297871, 141424, 381291, 121808,
    350682, 43478, 366529, 299851, 314462, 42179, 249374, 390676, 350102, 291229, 289878, 290752]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20, 66310, 45167, 111818, 100800, 266328, 208649, 63597, 26931, 124452, 233539, 252743, 94832,
    52679, 37650, 108276, 94046, 292412, 198448, 140108, 94541, 34863, 79937, 35308, 139296,
    79595, 279581, 300295, 79761, 279377, 551, 79201, 38971, 42877, 199778, 111529, 142280,
    109024, 16372, 52856, 95108, 53804, 268136, 45259, 260095, 112594, 308955, 261539, 3921,
    112659, 247100, 38280, 178006, 29788, 101907, 3053, 3158, 111932, 14552, 385186, 267118,
    237169, 149311, 319359, 212415, 344190, 55367, 181619, 109063, 427765, 237283, 296007, 420517,
    224643, 397954, 58883, 420546, 238648, 219770, 325449, 234795, 329290, 265832]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26, 69612, 233539, 100800, 94257, 108717, 97, 252743, 66348, 277819, 94416, 45167, 37648,
    108276, 79919, 94046, 35308, 35177, 288022, 279377, 551, 277857, 38971, 34863, 163817, 42877,
    268138, 104400, 320631, 308955, 261539, 240774, 261491, 16372, 269859, 70683, 95108, 168449,
    279581, 53804, 12050, 70348, 180457, 112651, 158511, 299419, 222834, 128663, 3053, 255911,
    222981, 111932, 138815, 159310, 212415, 209358, 170564, 74080, 354969, 350895, 394531, 392906,
    224608, 420519, 110641, 420046, 203000, 291436, 59142, 248787, 184962, 238648, 78011, 43493]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 48139, 66310, 69638, 9964, 45167, 100800, 63597, 26931, 233539, 124452, 52679, 266328,
    66348, 49238, 277819, 108278, 140108, 109173, 42544, 79937, 298924, 79201, 79595, 28123,
    272119, 69876, 139296, 196013, 1478, 38971, 199778, 111529, 95201, 255575, 142280, 294896,
    181619, 10450, 28502, 79713, 52856, 34891, 199749, 53804, 45259, 272438, 267705, 2532, 243707,
    197630, 308955, 261539, 158511, 63346, 243673, 101907, 161939, 14552, 267118, 187149, 255985,
    109063, 62010, 127672, 356716, 295769, 148213, 251329, 420517, 224643, 420546, 325449, 78129]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [69612, 69638, 108717, 97, 268016, 109173, 266328, 94257, 298924, 66348, 53419, 27315, 45346,
    150378, 150342, 277819, 108276, 10607, 79919, 78912, 94046, 35177, 128541, 351830, 100747,
    70683, 28502, 95108, 2288, 42877, 112971, 30861, 193664, 261278, 329987, 140716, 302546, 3596,
    10450, 299019, 12050, 227854, 351039, 2532, 96264, 112651, 243707, 197630, 308955, 3921,
    299419, 177358, 158186, 127835, 136777, 143228, 190052, 233752, 222981, 111932, 209358,
    255985, 50312, 109063, 116591, 102342, 62061, 322941, 350895, 119016, 371156, 290460, 224612,
    420519, 291436, 420546, 203968, 219770, 325451, 270352]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26, 48139, 9974, 66310, 9964, 69638, 10409, 38765, 10481, 268012, 27243, 79102, 45726, 69720,
    63597, 266328, 64526, 260732, 103027, 48895, 266451, 124482, 298924, 10335, 64681, 271362,
    129743, 66348, 248200, 199533, 109173, 277819, 10676, 42544, 79132, 383, 26708, 52679, 123154,
    94097, 142051, 39292, 115368, 10627, 49238, 125538, 69364, 157822, 44555, 69876, 962, 95201,
    37635, 48230, 79024, 260819, 124500, 221041, 255575, 271487, 108299, 79373, 260936, 208511,
    124452, 79247, 266589, 95109, 63287, 142807, 376018, 148693, 104473, 52696, 10450, 254348,
    287238, 125699, 80454, 1690, 28423, 45259, 28502, 101007, 101537, 52856, 101568, 199749,
    140108, 96140, 28391, 28123, 266550, 36033, 37981, 71044, 96007, 17948, 61754, 70663, 269619,
    240987, 53833, 12237, 53886, 44079, 43950, 61792, 70621, 53748, 71013, 5300, 199778, 104107,
    11094, 49998, 205895, 130367, 209024, 13542, 2532, 372487, 71598, 272117, 68664, 200332,
    302534, 163412, 302613, 273672, 74402, 125889, 223030, 322780, 218366, 102203, 261669, 102211,
    309149, 315038, 200571, 190442, 235680, 319402, 113424, 261775, 149311, 84108, 171112, 188561,
    62010, 131507, 104421, 49862, 35402, 11124, 80549, 1478, 48601, 270038, 158034, 71070, 12019,
    80414, 281634, 151039, 115834, 208205, 1714, 3741, 158955, 107309, 42976, 81636, 2368, 351039,
    260095, 407889, 40610, 376056, 327170, 267705, 127729, 127514, 243707, 243972, 197630, 126052,
    206385, 117415, 54859, 107316, 81320, 48283, 200179, 281488, 46847, 176038, 201666, 166332,
    161904, 82233, 109525, 29737, 319454, 81416, 82317, 83010, 326890, 235485, 29788, 163173,
    35659, 235731, 272202, 140171, 254928, 81471, 261294, 290161, 81534, 103715, 322588, 129503,
    206598, 35388, 96791, 236670, 65088, 4156, 179491, 97937, 17954, 190129, 50909, 73724, 50941,
    209288, 152584, 295053, 280536, 85763, 267118, 195724, 47006, 132160, 18040, 152811, 164713,
    15829, 187149, 65685, 15893, 252918, 179412, 351021, 132563, 152919, 177482, 206095, 211179,
    304989, 124768, 273629, 73989, 127672, 131485, 200751, 340100, 350899, 249604, 354968, 112875,
    74249, 5290, 408294, 144860, 226991, 133261, 393752, 268909, 221680, 201980, 369709, 234183,
    133561, 357989, 295801, 267351, 402036, 227995, 402052, 354848, 315320, 207276, 422300,
    263496, 260598, 356079, 58883, 214737, 214892, 192380, 296871, 403391, 8078, 332809, 384000,
    428608, 369950, 420546, 47583, 114547, 90434, 343592, 364951, 60523, 402596, 166712, 197428,
    314319, 121756, 187404, 358921, 227574, 232751, 405369, 325449, 373687, 391074, 226021,
    299940, 232994, 350365, 106794, 291203, 34020, 93074, 165767, 425961]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7, 63941, 34320, 45167, 56, 63977, 34393, 45212, 100800, 277847, 108278, 10263, 69936, 66919,
    53425, 34608, 111529, 79059, 103249, 10662, 103166, 48901, 43565, 34640, 112081, 260708,
    38879, 68277, 139296, 115868, 35250, 70544, 94640, 330338, 78995, 115925, 97312, 28325,
    124604, 53804, 35132, 105315, 81015, 199836, 61856, 229404, 72838, 128654, 198186, 43992,
    97872, 189369, 17215, 16008, 326368, 212095, 181619, 273659, 189381, 86948, 247400, 207033,
    218976, 267516, 429592, 425546, 299665, 296898, 285568]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [37538, 45167, 166779, 34366, 34393, 63977, 314900, 93953, 103104, 53425, 100800, 94163, 27062,
    10263, 247074, 69936, 38879, 169493, 43565, 233539, 79059, 34608, 78995, 108278, 111529,
    80328, 66919, 27261, 139296, 109313, 34640, 68277, 103249, 103166, 115868, 169224, 39256,
    181619, 42957, 28325, 124604, 53804, 35132, 1644, 189539, 1823, 68527, 95522, 49962, 150624,
    260889, 163761, 270565, 62155, 81810, 128654, 43992, 319433, 62285, 270755, 272639, 143084,
    167108, 143114, 96912, 55073, 189369, 212095, 84153, 72707, 273659, 356716, 263170, 230779,
    429592, 33278, 420399]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [7, 63941, 34320, 45167, 58, 34393, 94252, 45212, 94163, 94493, 277847, 115507, 10344, 66919,
    79059, 10662, 94640, 78995, 80328, 34587, 10443, 97312, 198159, 69416, 177460, 71509, 115925,
    28325, 124604, 96115, 48901, 70544, 28561, 64389, 39156, 268494, 330338, 201553, 81015,
    210970, 299185, 61856, 140237, 2601, 68442, 282660, 84749, 189369, 17215, 260108, 97182,
    85540, 356716, 315804, 379528, 310371, 237603, 247400, 323206, 267516, 296898]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [63941, 58, 34366, 166779, 63977, 94252, 53425, 38879, 79059, 169493, 94163, 45878, 277847,
    43565, 10344, 48512, 210878, 109313, 79673, 39256, 126956, 79752, 10443, 310701, 80328,
    139296, 42957, 198159, 189539, 68527, 169224, 70599, 79654, 49655, 39156, 73511, 177460,
    71509, 282184, 40530, 115925, 233647, 124604, 96115, 35132, 79619, 1823, 299019, 39562,
    222178, 270565, 201553, 62155, 128654, 12806, 12873, 43992, 319433, 193593, 198520, 13263,
    29012, 244005, 160849, 12540, 151594, 16741, 127478, 153279, 189369, 85814, 326368, 260108,
    72707, 85540, 356716, 315804, 310371, 237603, 404225, 427102, 145804, 59200, 420399, 372305,
    292739]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [48139, 66310, 34366, 69638, 93953, 166779, 48458, 37538, 38765, 43565, 226449, 27013, 269859,
    266328, 69720, 53425, 94163, 63977, 38879, 298998, 208464, 298924, 103104, 64526, 100747,
    272134, 69936, 45346, 260728, 26708, 375, 193318, 52696, 10335, 124482, 34786, 338060, 66348,
    277819, 346684, 157822, 10465, 150342, 49238, 125548, 169493, 247074, 52679, 1823, 109173,
    322461, 136352, 42957, 129531, 222572, 150543, 279292, 126952, 255575, 142051, 189539, 28423,
    10450, 69876, 80087, 95109, 79619, 61792, 28123, 70621, 142807, 150404, 315594, 316025, 39256,
    28502, 101007, 3699, 125699, 199749, 140108, 68527, 70599, 270565, 37718, 220761, 210878,
    1644, 150902, 169224, 1724, 49998, 35847, 11124, 12237, 233647, 35132, 96140, 70861, 266550,
    12045, 64944, 376018, 112430, 62155, 197630, 272117, 340639, 158511, 36262, 109525, 269673,
    269685, 84578, 125889, 72707, 34891, 158044, 80414, 281634, 299019, 208205, 71037, 158917,
    70748, 40550, 49962, 205895, 126968, 243707, 128654, 243972, 292300, 193663, 193664, 12873,
    169169, 43992, 50474, 193593, 294460, 62285, 178799, 64184, 14088, 163173, 72082, 163412,
    101907, 127835, 17842, 167415, 14344, 239691, 329987, 123724, 50677, 143932, 360490, 248283,
    16664, 116943, 138815, 159332, 211129, 319359, 84108, 131532, 97220, 124815, 5290, 84328,
    79713, 101092, 12019, 199778, 95522, 53897, 227854, 37981, 220458, 81636, 351039, 40610, 2461,
    148762, 195677, 2532, 96264, 266945, 96293, 185815, 319433, 169631, 71322, 62256, 81389,
    159132, 166332, 128805, 299461, 29788, 148996, 167108, 29852, 14217, 243803, 350449, 129495,
    142314, 290188, 170761, 111881, 237111, 256092, 73318, 96791, 229084, 188477, 105088, 96942,
    322217, 14552, 209288, 295053, 4912, 144267, 149311, 61969, 15893, 290099, 252919, 177460,
    255985, 132621, 212417, 206102, 206134, 137619, 327287, 109063, 302546, 201495, 131507, 85540,
    322672, 356716, 249604, 74249, 18534, 226991, 114033, 263018, 305492, 404225, 427102, 295801,
    305558, 267351, 263170, 214050, 67732, 207276, 263496, 305982, 263579, 47391, 371156, 41648,
    323534, 379085, 401229, 331141, 344850, 348398, 119262, 418795, 417249, 214737, 431502, 75745,
    183779, 59200, 306787, 332809, 8371, 351253, 339076, 173420, 155196, 320960, 387870, 186210,
    99376, 351270, 420546, 47583, 420399, 155553, 187394, 100059, 91703, 284204, 409287, 162806,
    396286, 43478, 351360, 391508, 24985, 42179, 249374, 43489, 325451, 78129, 342769, 351408,
    350365, 258151, 233159, 334164, 351602, 359244]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [26, 34393, 9964, 10263, 10409, 43585, 314900, 63597, 27062, 124452, 94949, 199533, 10627,
    10013, 199410, 220370, 266461, 34608, 103249, 27261, 248200, 63166, 94374, 79595, 80454,
    104473, 243480, 139296, 79373, 260819, 115625, 111529, 100953, 115368, 196013, 266589, 5300,
    330904, 45259, 260936, 101648, 153228, 96912, 40912, 62010, 127672, 56225, 40514, 269619,
    240987, 254348, 1478, 79937, 1690, 150624, 104107, 11094, 163775, 235139, 272438, 81810,
    127514, 35337, 206365, 126052, 346251, 96344, 68664, 209121, 281488, 270755, 272639, 83010,
    14157, 302613, 83374, 5380, 179507, 143443, 189369, 167606, 55330, 187149, 65677, 226963,
    273659, 354968, 74208, 113779, 195504, 56595, 133261, 393752, 350406, 195565, 213745, 230779,
    146116, 32538, 119133, 420517, 228609, 316350, 349236, 327910, 339558, 60523, 429000, 358921]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [34393, 10013, 97, 94252, 103071, 107003, 502, 10263, 43585, 27062, 10409, 53419, 94257, 63166,
    78912, 157796, 199410, 266461, 94949, 66910, 128541, 108276, 104473, 109351, 27261, 292412,
    272415, 79487, 175730, 52625, 10627, 80454, 163775, 158153, 45927, 64031, 312113, 243480,
    138731, 260819, 115625, 35860, 44065, 79919, 52642, 96912, 150624, 27953, 158955, 330904,
    39066, 107077, 101648, 81810, 127514, 206365, 364385, 96344, 116853, 153228, 176146, 73951,
    64753, 254348, 64871, 1478, 115764, 49935, 198159, 42877, 39622, 12060, 260889, 115712, 11094,
    243572, 70277, 235139, 200850, 45326, 317641, 281488, 14157, 169213, 261278, 124713, 233752,
    56304, 140716, 143350, 280133, 5380, 222981, 179507, 143443, 105119, 48305, 3393, 83736,
    218106, 167606, 108856, 17277, 5603, 226963, 85412, 73989, 273659, 74208, 195504, 322941,
    391632, 195565, 350895, 213745, 355709, 358194, 119016, 408104, 43391, 74930, 228609, 316350,
    338829, 409072, 179010, 339558, 60523, 385119, 165592, 381291, 358921, 390676, 78309]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [9974, 58, 9964, 175719, 94252, 10376, 502, 63597, 44587, 248200, 277847, 115368, 10627, 10359,
    39292, 109313, 266451, 10443, 103027, 292412, 284640, 179235, 208511, 48916, 80454, 310701,
    39066, 49520, 48512, 79373, 70162, 260819, 12060, 52642, 104473, 217587, 94097, 266589, 40530,
    44079, 53748, 79654, 5300, 36033, 11094, 260936, 159093, 40028, 95808, 40719, 302613, 153228,
    190442, 218106, 62010, 260108, 127672, 196013, 254348, 1478, 115925, 49935, 198159, 115834,
    104107, 115712, 45259, 80328, 272438, 101648, 36134, 127514, 35556, 48283, 68664, 209121,
    255704, 29737, 178006, 35659, 108030, 169213, 235731, 235537, 97629, 116853, 31156, 153159,
    115046, 15163, 83284, 327205, 226639, 127627, 17948, 73511, 223030, 48305, 102211, 85763,
    152025, 167606, 131188, 85814, 73989, 354968, 315806, 133261, 201980, 145794, 402036, 229156,
    267517, 186822, 215079, 41898, 343592, 292739, 60523, 77294, 221853, 402198, 358921, 325437,
    106794, 298428, 222368]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [7, 9974, 157750, 34393, 9964, 175719, 103071, 94252, 107003, 10409, 10013, 26696, 10017,
    180161, 48831, 199410, 78912, 10359, 502, 53419, 26881, 103179, 39292, 10443, 196013, 48916,
    138731, 35860, 179235, 39066, 44587, 10376, 290976, 112544, 80454, 330896, 96344, 280938,
    127672, 27315, 724, 12216, 254344, 128726, 11490, 198159, 12060, 127393, 115712, 27953,
    223122, 36134, 354412, 81810, 317641, 272639, 124713, 153228, 127627, 143350, 143443, 218106,
    187149, 65677, 209356, 315806, 195565, 402036, 149905, 32538, 20796, 338831, 296869]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [69612, 166779, 34366, 34393, 160684, 10013, 97, 93953, 61563, 94252, 53419, 125510, 199368,
    340515, 27261, 35177, 78912, 260683, 63166, 104177, 34640, 103071, 27228, 34747, 198423,
    193318, 69998, 69936, 45346, 66348, 277819, 199410, 69860, 375, 103104, 10299, 70212, 260745,
    27315, 64151, 103370, 39108, 351830, 104361, 281599, 175730, 125548, 331592, 210937, 142109,
    235665, 298953, 70046, 302468, 39216, 293869, 129449, 94732, 70861, 103263, 260758, 249494,
    44663, 49906, 158044, 147223, 63315, 40550, 227854, 104736, 101073, 303120, 289977, 35433,
    267641, 45981, 220124, 150404, 291475, 228036, 176844, 45951, 101242, 35845, 35860, 123251,
    68527, 71037, 104153, 136352, 299326, 61815, 27953, 79810, 139362, 330904, 10961, 37718, 932,
    94883, 129531, 35042, 80571, 270036, 125787, 299019, 115712, 3737, 104492, 70683, 115868,
    163887, 100901, 150801, 290976, 150878, 115764, 150758, 62110, 79619, 96140, 266645, 310433,
    150902, 272173, 3750, 149032, 189605, 348774, 253738, 38008, 211755, 293498, 281654, 193664,
    280899, 81215, 81892, 81904, 12873, 12928, 40011, 50056, 270903, 317598, 208906, 187605,
    351856, 71887, 200270, 13256, 80865, 331079, 148976, 200774, 205895, 211600, 126968, 272552,
    290800, 130133, 2461, 112430, 140599, 28783, 2493, 112971, 220476, 322492, 108899, 180470,
    112651, 128654, 348634, 294423, 13635, 243587, 364385, 211786, 28841, 112686, 96344, 96379,
    339656, 36262, 50474, 12957, 54392, 299419, 236518, 178051, 200200, 290867, 67177, 82989,
    166281, 233653, 169213, 167110, 272202, 29821, 136752, 14217, 261278, 350449, 13364, 291591,
    330788, 338015, 217708, 229122, 163430, 111881, 247172, 186401, 303257, 340909, 17899, 16620,
    233752, 43155, 291364, 270175, 16664, 143350, 301907, 273392, 130777, 96912, 3135, 66546,
    130799, 153279, 17996, 189863, 117719, 54619, 310471, 153309, 200406, 334466, 107510, 339844,
    67257, 3221, 197649, 159403, 73875, 198251, 131262, 290833, 372509, 102292, 226963, 291712,
    3540, 209407, 110360, 16249, 322862, 322672, 72764, 97291, 170612, 44117, 104774, 147329,
    322512, 200850, 29492, 266959, 81810, 71554, 67148, 159050, 206457, 317641, 322227, 261344,
    151160, 311128, 50075, 338086, 81389, 267022, 201666, 64184, 113098, 71430, 261253, 36344,
    72082, 81534, 96626, 72202, 131658, 117508, 126100, 124713, 73318, 131785, 82537, 112759,
    16565, 151701, 284774, 118016, 197644, 229931, 55752, 279620, 140716, 125889, 5380, 97863,
    351916, 84665, 188477, 50888, 254704, 84751, 300514, 159332, 144007, 310251, 288310, 30055,
    15389, 14506, 339891, 48995, 151781, 188516, 117144, 153441, 290232, 137525, 240774, 205785,
    226703, 211183, 212442, 206795, 31823, 261871, 327347, 228422, 123899, 85412, 110340, 302546,
    126387, 14695, 55551, 248064, 237011, 17735, 84227, 131532, 102342, 147591, 208314, 350939,
    124815, 36067, 80953, 292300, 229643, 261555, 360413, 169192, 339641, 217799, 82169, 321363,
    272875, 158675, 290188, 96687, 273359, 300441, 254951, 256092, 217850, 84466, 222882, 299262,
    188462, 181662, 137123, 153180, 31258, 153228, 300476, 299537, 128939, 83456, 222981, 179507,
    73538, 65485, 389554, 140830, 36529, 351936, 130903, 343870, 322786, 3214, 164298, 170911,
    143392, 197493, 151808, 405265, 360530, 51109, 288128, 132482, 273233, 85294, 31742, 226530,
    303297, 217912, 35776, 30447, 256020, 3627, 144525, 41305, 17616, 295003, 84185, 362196,
    159585, 348748, 111412, 13867, 35583, 108928, 101414, 400919, 31214, 316551, 132659, 16216,
    144585, 317851, 290291]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [273822, 288369, 321460, 290937, 352070, 348864, 268782, 351146, 86265, 427715, 147987, 256125,
    378906, 144921, 322941, 315806, 352213, 149546, 352229, 309358, 18733, 423858, 244564, 141187,
    381709, 352271, 105943, 352284, 218767, 396459, 145244, 274221, 262805, 421624, 106090,
    317924, 209793, 344443, 290415, 381736, 148802, 350895, 87189, 118589, 202250, 274536, 303356,
    398757, 295981, 320888, 300010, 208575, 150013, 332114, 357580, 305821, 326911, 20282, 32452,
    146100, 352421, 352438, 256605, 355701, 202659, 67732, 421093, 32538, 224283, 87719, 367555,
    408104, 352538, 43391, 371156, 32633, 350575, 374782, 230883, 172208, 352572, 352588, 372772,
    292664, 164842, 74874, 346880, 352595, 167730, 74930, 163292, 293153, 41648, 414173, 128068,
    224612, 409563, 309770, 413981, 88078, 348398, 358281, 429408, 7038, 228626, 214332, 369809,
    341749, 352675, 403294, 278312, 278332, 275139, 119542, 7340, 7346, 352796, 7390, 321313,
    172559, 251818, 352828, 251885, 326477, 214567, 340458, 126688, 292676, 203000, 173015,
    275480, 289239, 291436, 58916, 411926, 309878, 293007, 343168, 219295, 364760, 411026, 404462,
    167909, 75786, 59142, 59200, 215065, 369907, 387178, 231815, 225138, 173333, 352912, 264323,
    197041, 178549, 324117, 401448, 22703, 331507, 332836, 173525, 389656, 382140, 173595, 353020,
    89905, 309906, 76327, 430907, 347352, 22883, 392311, 353036, 161680, 166900, 238186, 186986,
    406651, 359831, 238269, 372079, 51708, 391916, 240598, 392363, 192640, 257403, 173908, 284008,
    353110, 248140, 367961, 23394, 353187, 59703, 353210, 334523, 289379, 347515, 375725, 353226,
    246051, 360929, 264570, 375538, 380852, 353292, 203542, 240176, 353302, 174080, 339356,
    290543, 23921, 289624, 400738, 184647, 412292, 203968, 331244, 204031, 411130, 156294, 370225,
    91194, 66056, 353354, 388680, 197209, 187968, 321825, 48411, 287937, 33749, 276694, 339558,
    349802, 402651, 174579, 339588, 340790, 265095, 216238, 24460, 180144, 166747, 399323, 279472,
    284204, 91753, 278725, 377449, 125392, 246523, 290576, 100134, 160187, 174841, 354276, 280667,
    42179, 299889, 353478, 146431, 225889, 325437, 278823, 403099, 122049, 289753, 287667, 389430,
    398459, 391074, 430891, 405288, 392533, 228905, 350076, 353503, 78309, 207812, 92536, 432025,
    25388, 400840, 25411, 122260, 219971, 134880, 410638, 359012, 216806, 292121, 204617, 162851,
    249392, 185341, 253515, 399488, 402391, 370555, 353573, 175398, 34169, 343027, 141806, 148572,
    139786, 350761, 325545, 26042, 139795, 359253, 350780, 353619, 37424, 337085, 205028, 210634,
    401934, 211377, 412717, 353658, 157466, 185559, 372419, 330264, 136036, 277772, 353728,
    205285, 350837, 427661, 122983, 157570, 42510, 78684, 355181, 373496, 353779, 308800, 353802,
    353813, 142711]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [93897, 103005, 67, 195201, 108717, 26642, 43565, 157771, 38757, 34414, 48458, 199387, 269859,
    10409, 108336, 268016, 157796, 107003, 94184, 66910, 233539, 199197, 205414, 94257, 34945,
    150265, 94416, 242103, 243480, 38944, 10335, 34608, 52696, 69850, 34786, 157848, 128541,
    37568, 37648, 53425, 38879, 10131, 104062, 302, 100706, 108276, 142051, 129676, 94046, 53483,
    107232, 128613, 139342, 10559, 39023, 63614, 1823, 288009, 150378, 94949, 115625, 147240,
    64031, 109281, 12200, 150543, 11856, 70277, 136420, 259227, 107976, 43803, 94737, 54013,
    126952, 193418, 248569, 168449, 80423, 63977, 161387, 26708, 205605, 79373, 150843, 112324,
    42877, 64716, 11923, 11791, 68357, 280780, 97329, 279581, 101100, 2288, 95522, 12045, 161369,
    163775, 150930, 27849, 104400, 290857, 142820, 49900, 136414, 35132, 115940, 49585, 158153,
    158955, 107891, 80132, 64743, 299497, 302487, 277857, 299061, 3699, 158223, 95108, 11167,
    321880, 11412, 199768, 95670, 39622, 37777, 107077, 180457, 95788, 360302, 73104, 211908,
    329987, 255911, 30651, 354969, 44025, 80085, 150796, 95477, 136438, 1584, 158104, 1644,
    147425, 220458, 254893, 44829, 82845, 116163, 30861, 286205, 28796, 14777, 35499, 206365,
    222834, 2270, 4036, 95889, 158186, 136490, 116747, 81570, 82494, 269685, 130597, 31118, 31129,
    170236, 117589, 292484, 4120, 143289, 42817, 258466, 248283, 402658, 15215, 117682, 85218,
    290038, 208532, 271593, 46652, 46681, 39838, 127893, 139192, 116591, 117915, 3596, 218485,
    143699, 74080, 200764, 74112, 272091, 80538, 151037, 80439, 303702, 103541, 96165, 116056,
    223122, 116104, 170121, 148762, 247109, 200093, 45326, 200979, 353856, 200112, 13938, 96402,
    344286, 113057, 273309, 54442, 29748, 30934, 383515, 282116, 14157, 272820, 322502, 335533,
    266765, 303185, 142314, 131590, 108993, 84423, 294525, 153109, 14344, 239674, 233866, 116853,
    140661, 136777, 278077, 178269, 278083, 290895, 143247, 164538, 348684, 83400, 229084, 262064,
    111932, 159288, 116955, 262093, 126334, 290099, 117865, 132592, 171247, 212417, 41253, 126349,
    273263, 54713, 67592, 113503, 170564, 273273, 223516, 267208, 239944, 195504, 404065, 144886,
    118425, 353946, 145823, 394552, 32360, 255440, 350298, 191402, 191497, 338289, 278273, 283294,
    159634, 423227, 290460, 263603, 219149, 313563, 396952, 344850, 420519, 229178, 228609,
    411384, 343965, 380517, 404439, 343536, 214898, 360804, 429822, 120686, 103961, 120715,
    329849, 399122, 99503, 430335, 60233, 248787, 227541, 358887, 77399, 411166, 252208, 432305,
    43478, 314462, 349948, 234675, 429000, 278785, 358921, 174935, 235228, 410887, 93273, 337050,
    417390, 226163, 122845, 432348, 122941, 78624]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -1, 4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [26659, 9981, 66865, 127251, 314900, 10111, 199439, 127357, 260983, 34501, 208480, 100747,
    127370, 241177, 551, 208130, 79341, 157822, 169402, 186664, 260819, 150317, 10769, 136275,
    180296, 103162, 79487, 107111, 222518, 61724, 52642, 48270, 46257, 27285, 10607, 45953,
    100891, 53791, 12146, 28243, 11052, 150624, 268138, 39324, 39482, 330338, 407889, 109515,
    128663, 168942, 268367, 212415, 45570, 273659, 11124, 35887, 1610, 128728, 95377, 151001,
    1461, 37973, 247837, 180392, 200807, 331684, 2326, 14709, 269980, 209002, 266931, 344238,
    151411, 48961, 255723, 256061, 136738, 49795, 223660, 127835, 73229, 143228, 195321, 143947,
    96828, 176146, 181440, 380301, 97107, 320728, 50312, 322825, 171514, 213086, 392906, 285084,
    20418, 36964, 172285, 219210, 207484, 210222, 186959, 406515, 165592, 249374, 138256, 265496,
    277529, 429230, 386702]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, -1, 8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [9981, 66865, 127251, 157750, 123052, 241177, 10111, 94089, 127357, 94304, 34501, 127370, 48831,
    27013, 286011, 338060, 150344, 34418, 66383, 551, 298980, 208130, 115790, 10077, 128564,
    10769, 45282, 95308, 103162, 45953, 136275, 222518, 12251, 11052, 39569, 79264, 107111,
    100891, 161416, 112544, 1461, 150624, 210755, 48487, 331684, 407889, 151411, 255723, 128663,
    39790, 142275, 168938, 132409, 117153, 11124, 1610, 128728, 37973, 299102, 103145, 180296,
    200807, 2326, 220407, 193922, 130306, 330338, 269980, 151262, 344238, 2008, 280938, 256061,
    116408, 223660, 127835, 95940, 341094, 143228, 290067, 228259, 56306, 170043, 143947, 176146,
    268367, 181440, 117208, 380301, 97107, 320728, 132703, 322825, 392906, 245148, 303405, 179654,
    207484, 58882, 380730, 22978, 330238, 165592, 138256, 330858, 277529, 175534, 429230, 266186]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, -3, 8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [315677, 66865, 157750, 37538, 27081, 127250, 266328, 208480, 109173, 10077, 199439, 37593,
    260659, 127357, 48831, 208123, 104522, 150342, 112227, 169402, 123109, 27285, 100747, 186664,
    35887, 68329, 79487, 107111, 161416, 150624, 46257, 189697, 103162, 150317, 28243, 28581,
    52642, 70348, 331684, 330338, 2532, 109515, 399618, 132407, 15893, 380301, 11124, 97304,
    233647, 61724, 151001, 11506, 39324, 180392, 14709, 46286, 266931, 354412, 200926, 243707,
    198177, 54847, 197630, 158511, 48961, 280938, 256061, 49795, 127835, 109784, 341094, 143228,
    96779, 56304, 170043, 176146, 294579, 290245, 45570, 255985, 50312, 171514, 213086, 285084,
    360553, 320909, 221284, 316350, 385119, 165592, 350682, 377481, 219770, 258266, 111232]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, -1, 8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [9981, 66865, 127251, 157750, 37538, 208123, 10077, 199439, 48831, 100776, 27013, 10361, 112227,
    100747, 150344, 66383, 10849, 338060, 127370, 169402, 186664, 298980, 115790, 28243, 79487,
    107111, 127382, 222518, 11052, 11490, 267666, 39569, 161416, 80637, 45282, 112544, 49935,
    151001, 200807, 331684, 330338, 97572, 255723, 39790, 142275, 13332, 132409, 15893, 138731,
    210878, 100891, 233647, 1610, 128728, 158917, 28581, 103145, 180392, 220407, 193922, 130306,
    340040, 54847, 291637, 350472, 136738, 266776, 341094, 96779, 290067, 56306, 170043, 127627,
    143947, 268367, 294579, 181440, 159323, 126309, 180034, 126369, 171514, 267396, 339171, 22978,
    330238, 91729, 297972, 377481, 138256, 48763, 175534, 277698, 175590, 233500, 157620]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, -3, 8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [52540, 26593, 66865, 9981, 43564, 157771, 26642, 127251, 157750, 108717, 34414, 38765, 48458,
    49508, 10077, 48831, 269859, 123052, 268016, 107003, 233539, 34786, 66910, 34944, 42616,
    94416, 37648, 52696, 128541, 38944, 94168, 10335, 242103, 286011, 10361, 27013, 94257, 208656,
    10409, 66383, 42519, 142051, 69983, 94046, 68991, 226454, 108276, 100776, 10245, 64489, 53425,
    108336, 104062, 163046, 128613, 344, 10559, 28044, 80423, 288009, 267666, 160706, 79373,
    39023, 375979, 45282, 11412, 205631, 331044, 150344, 222518, 43803, 94737, 235423, 103145,
    317090, 375415, 293466, 95308, 193418, 12200, 42877, 147152, 35160, 157968, 11813, 112080,
    128564, 217510, 205605, 10849, 298980, 338060, 12251, 80637, 279581, 210755, 39569, 45996,
    11791, 127370, 49359, 280770, 95108, 97329, 1120, 11052, 39563, 64031, 199646, 11923, 163721,
    126952, 139063, 11234, 46081, 100891, 161416, 140109, 101100, 43745, 281641, 44654, 54013,
    117441, 129758, 79264, 63991, 115790, 150706, 49900, 1610, 49935, 268100, 160812, 39622,
    28581, 161369, 150934, 158955, 248005, 14956, 73104, 82519, 129703, 277857, 44025, 299061,
    128728, 96115, 70815, 28242, 199768, 44753, 158917, 12045, 49585, 158153, 28433, 11856,
    130279, 300311, 240426, 103345, 211714, 158186, 200312, 39790, 116408, 299497, 110087, 226851,
    258509, 81570, 82494, 31129, 170043, 138731, 272083, 80085, 3698, 11167, 321880, 158104,
    112544, 151037, 220458, 200807, 331684, 269989, 340040, 291637, 13938, 209126, 109699, 113057,
    52992, 291541, 82254, 383515, 282116, 14149, 95889, 272820, 241129, 136738, 116745, 142275,
    12566, 302622, 130562, 294525, 14344, 341094, 178269, 142344, 143247, 96779, 137201, 30007,
    17048, 49184, 83890, 290038, 271593, 180034, 46652, 252928, 211047, 218485, 50321, 200764,
    80538, 150796, 95477, 64871, 39392, 70826, 115885, 44094, 115940, 2288, 79952, 10959, 280384,
    12060, 229047, 180392, 103541, 193922, 96165, 130306, 196572, 223122, 170121, 151262, 209463,
    96400, 160839, 52837, 44841, 4036, 55689, 136705, 335533, 228105, 142314, 97673, 162084,
    84423, 239674, 117589, 278083, 83197, 261605, 107396, 339676, 84568, 258466, 56306, 111647,
    348680, 143947, 84611, 16698, 194164, 319377, 354428, 112793, 268367, 300500, 244048, 262093,
    72520, 346753, 113236, 65513, 152522, 130939, 201259, 290201, 54646, 144075, 249524, 316930,
    41151, 181062, 83867, 126326, 403221, 212417, 41253, 293548, 212095, 56204, 126369, 54713,
    46681, 170564, 63664, 139192, 131383, 244189, 143699, 74080, 30651, 152092, 178234, 223516,
    267208, 290259, 408461, 86079, 348884, 389458, 420469, 188609, 190963, 118425, 198870, 331365,
    389593, 87237, 288759, 394552, 255440, 267396, 234248, 373998, 191497, 426072, 283294, 291061,
    428021, 207500, 339171, 22978, 330238, 421379, 33428, 376781, 318553, 215596, 199107, 412604,
    371768, 378250, 246427, 77399, 252208, 43478, 423450, 185175, 92122, 377481, 429000, 278785,
    358921, 174935, 265361, 302273, 384335, 404697, 138256, 176630, 241864, 431418, 371819,
    134855, 291169, 204482, 252512, 135108, 381569, 92765, 269795, 42439, 93273, 384475, 233367,
    52504, 175534, 356668, 356685, 350827, 280069, 175590, 233500, 391181, 205308]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -3, 4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [93897, 157734, 67, 10111, 94089, 94304, 63964, 157796, 26812, 302, 243480, 1644, 38879, 37568,
    45953, 109281, 208130, 107976, 100706, 68357, 142820, 168449, 136414, 107077, 136420, 169956,
    170048, 34608, 716, 136242, 115625, 158223, 95356, 1823, 158942, 150624, 2326, 235725, 255723,
    67431, 128663, 168938, 179478, 26708, 43742, 103162, 35030, 11513, 95670, 95522, 1461, 37973,
    163775, 107891, 64743, 148762, 200979, 235482, 136490, 50594, 269685, 292486, 229084, 262064,
    267136, 132409, 290099, 179413, 16023, 380301, 320728, 113503, 132703, 39838, 117915, 126401,
    182476, 182481, 292655, 408072, 138162, 399122, 99503, 382306, 337263, 60233, 180137, 410887,
    122464, 432348]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, -5, 8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [157734, 10111, 157796, 94089, 69689, 115402, 63964, 37685, 112227, 243480, 26812, 48152, 37568,
    107798, 64073, 107976, 1823, 272186, 49407, 136420, 175719, 136414, 268048, 107077, 136490,
    170048, 53442, 293790, 34608, 115625, 142826, 72781, 242850, 199749, 193876, 11513, 158942,
    150624, 27757, 210722, 235725, 255723, 67431, 179478, 279638, 380301, 10184, 43742, 210878,
    136242, 35030, 95617, 123533, 95670, 1461, 49989, 107891, 361419, 269964, 354384, 147299,
    2543, 235703, 280938, 268542, 109727, 253975, 235482, 50594, 116477, 168938, 194117, 304413,
    165859, 162222, 166035, 73698, 107154, 159353, 36513, 282130, 132409, 290099, 85241, 255985,
    16023, 126401, 182476, 182481, 292655, 203582, 290574, 291162, 277078, 249702, 358972, 400037,
    410887, 122464, 122533, 389726]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, -7, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [93897, 157734, 37538, 10131, 199387, 26879, 243480, 157796, 63964, 112227, 180161, 38879,
    37568, 107798, 168449, 1823, 136420, 63977, 69689, 142820, 150543, 107077, 262064, 125491,
    53442, 34608, 12216, 136414, 199749, 124933, 255723, 136490, 15893, 273263, 175719, 26708,
    115625, 147240, 95617, 11490, 1644, 95670, 107891, 354384, 148762, 200979, 67431, 329987,
    165859, 229084, 132409, 290099, 16023, 39838, 423963, 399122, 99503, 60233, 410887, 267593,
    217239, 329534]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, -5, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [93897, 157734, 26879, 112227, 69689, 63964, 180161, 38879, 107798, 168449, 1822, 150624,
    272186, 175719, 79604, 52777, 136274, 142826, 199749, 124933, 64692, 150543, 61926, 262064,
    125491, 53442, 260824, 125569, 79925, 12216, 72781, 49970, 210722, 236366, 67431, 164237,
    162222, 132409, 15893, 380301, 10184, 280291, 210878, 35030, 1541, 112539, 95617, 11490,
    127414, 64389, 129791, 361419, 256040, 136961, 348734, 45448, 40669, 2543, 338230, 109727,
    235482, 116477, 329987, 165859, 166035, 240496, 282130, 179413, 255985, 273263, 39838, 17635,
    423963, 344304, 292655, 344841, 129040, 399122, 60233, 290574, 343839, 156606, 77927, 265982,
    351817, 122533, 389726]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, -7, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [93897, 66310, 103005, 67, 43565, 157750, 38765, 37538, 48458, 108336, 175719, 199387, 10409,
    107003, 502, 199197, 208123, 100747, 205414, 66383, 269859, 266328, 34786, 112227, 169402,
    208464, 53425, 27013, 48831, 10135, 128541, 10335, 38879, 100756, 10359, 199439, 305, 150303,
    298998, 10017, 186664, 107196, 142051, 107246, 63600, 104522, 259227, 103179, 129159, 187739,
    10849, 338060, 12198, 1724, 79356, 127382, 222301, 193418, 210878, 293168, 27362, 147240,
    28243, 1823, 151001, 94737, 136420, 63977, 168449, 44753, 272415, 229047, 280780, 11124,
    49935, 80423, 260911, 1051, 317550, 150543, 312113, 39569, 180267, 80087, 11490, 10959, 39066,
    136322, 196013, 101100, 1644, 12045, 138731, 103284, 136438, 95329, 150843, 123224, 43992,
    54713, 212713, 233647, 189539, 95670, 303700, 28581, 49585, 158153, 82859, 354412, 35499,
    354740, 68646, 117441, 282116, 158186, 299497, 110087, 266776, 269685, 124675, 14344, 170043,
    311618, 262064, 206818, 152092, 72742, 31968, 74249, 150796, 158201, 70815, 198159, 61724,
    169224, 293892, 151037, 158917, 28423, 130279, 148762, 201570, 243707, 116163, 54847, 200979,
    158511, 2270, 55678, 109525, 14088, 243652, 335533, 350472, 272851, 116745, 61926, 142275,
    244005, 301611, 326517, 81570, 130535, 143932, 402658, 348684, 15201, 354428, 50164, 229084,
    330376, 15893, 290038, 209358, 180035, 255985, 132592, 212417, 230025, 252928, 206102, 273263,
    206134, 63806, 262237, 218485, 137659, 5149, 330391, 112875, 97240, 49900, 70776, 101601,
    80439, 12060, 220458, 188271, 220407, 96165, 269989, 38192, 200085, 286205, 96293, 45326,
    28800, 271513, 206365, 97494, 67110, 169631, 270794, 211696, 294258, 247165, 113057, 116314,
    291553, 236595, 300611, 299461, 148996, 301796, 97647, 12559, 123668, 259261, 167407, 142314,
    127835, 142326, 31129, 170236, 43145, 117589, 329987, 142344, 96779, 244042, 42817, 56304,
    117682, 294579, 110167, 262083, 111666, 132407, 175849, 85814, 290099, 187528, 97033, 190274,
    153548, 16076, 56204, 186052, 50312, 39838, 123503, 356716, 223508, 267208, 327081, 171514,
    337430, 404065, 290325, 144886, 427882, 145823, 331106, 323270, 138162, 207272, 191497,
    263579, 360553, 47391, 352554, 269115, 74924, 357186, 291085, 323534, 197971, 221284, 396952,
    229178, 323668, 316350, 309816, 224783, 354064, 380680, 203041, 384683, 323969, 106385,
    431502, 33246, 214898, 401462, 360804, 366137, 382146, 424401, 22978, 347971, 330238, 90311,
    215453, 347994, 99503, 238281, 342099, 340550, 264969, 385119, 358887, 24219, 232459, 121663,
    246492, 91729, 91821, 168170, 134222, 43478, 257796, 428664, 423450, 301323, 185175, 377481,
    92162, 349977, 78017, 280237, 92260, 277113, 241864, 319176, 354186, 234872, 149835, 384475,
    26074, 380966, 226163, 277611, 217239, 122739, 205092, 277698, 329930, 122941, 104025, 354951]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -1, 4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [315677, 195201, 108717, 69638, 127250, 157771, 34414, 27081, 243480, 10077, 94184, 37593,
    100706, 34945, 108276, 302, 52696, 157796, 94046, 68329, 94257, 316025, 38944, 103264, 150317,
    302487, 161416, 126952, 66910, 187422, 79505, 150342, 115625, 109281, 35887, 28502, 158955,
    64031, 123109, 139342, 68357, 272330, 101007, 12237, 115940, 112324, 80211, 255911, 109173,
    205605, 101209, 95108, 107974, 39622, 161369, 150930, 52642, 80132, 104400, 70277, 46257,
    189697, 2532, 197630, 360490, 242103, 272091, 80538, 97304, 158223, 11167, 42877, 95522,
    11923, 14709, 46286, 266931, 14777, 266730, 97572, 96429, 281488, 54442, 4036, 14157, 40739,
    49795, 116853, 292484, 239691, 143247, 55724, 159323, 110287, 132427, 117865, 113503, 109063,
    354969, 118425, 394552, 255440, 283294, 20687, 431691, 228609, 210222, 275876, 432973, 349391,
    315934, 420781, 432305, 314462, 234675, 429000, 358921, 400244, 303599, 337050, 417390,
    242767, 111232, 233367]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -1, 8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [195201, 108717, 157734, 66865, 157771, 26642, 125491, 94184, 268016, 61676, 68991, 53442,
    34945, 108276, 100706, 94257, 10559, 180161, 10077, 109281, 37648, 52696, 26879, 375979,
    94046, 38944, 150344, 115625, 161416, 150265, 242103, 79203, 94949, 187422, 12216, 11052,
    54013, 126952, 139342, 26708, 298980, 45282, 11923, 384893, 66910, 268216, 299061, 1584,
    115940, 267670, 39563, 161361, 150934, 158955, 199646, 43803, 46257, 200807, 112616, 340040,
    3914, 95889, 39790, 82494, 262336, 131383, 200764, 272091, 80538, 3698, 11167, 321880, 279581,
    128728, 2288, 11412, 48916, 1653, 42877, 39622, 64031, 80132, 285716, 331684, 193922, 223122,
    209011, 180457, 291637, 97572, 4036, 55689, 14149, 266765, 348623, 13332, 73104, 341094,
    292484, 82519, 143247, 117672, 55724, 362078, 273091, 116943, 73520, 271593, 15965, 97095,
    126369, 46681, 30651, 32588, 338289, 283294, 159634, 227282, 207500, 363278, 339171, 176460,
    349948, 297972, 342714, 234675, 429000, 278785, 216686, 51999, 174982, 138256, 400244, 303599,
    417390, 233367, 175534, 175590, 235653, 157620]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -3, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 127250, 69638, 26696, 515, 94163, 93933, 69765, 37593, 125491, 180161, 109173, 100706,
    226449, 52696, 10443, 302, 53442, 187422, 68329, 180226, 279292, 129, 10067, 26708, 79505,
    103264, 104296, 150317, 291002, 26881, 199516, 140108, 27458, 139342, 272117, 12216, 28502,
    128726, 199749, 112324, 46259, 189697, 68630, 113521, 34945, 101209, 95109, 125699, 112544,
    28123, 48916, 267670, 80454, 189552, 161369, 80132, 289953, 79851, 223122, 2532, 46286,
    340042, 200926, 310879, 193663, 266730, 197630, 185766, 185785, 14864, 96429, 239691, 360490,
    338119, 116943, 124751, 110287, 16023, 317815, 132703, 327287, 109063, 16349, 389217, 393913,
    305982, 32588, 20796, 306135, 57849, 192305, 349289, 203358, 275876, 432973, 363278, 399099,
    339171, 60547, 399998, 184960]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -1, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [7, 48103, 61676, 10077, 37593, 34416, 109173, 48124, 26696, 180161, 69765, 93933, 291002,
    26881, 79203, 199516, 66910, 242103, 53442, 94257, 199579, 279598, 10437, 38944, 27710, 12216,
    28502, 299061, 161416, 199749, 1653, 64031, 46257, 198291, 200254, 169935, 177418, 1379,
    125699, 45282, 43950, 48916, 39563, 39622, 127393, 223122, 2532, 109699, 4036, 167415, 178269,
    14445, 281677, 273091, 363931, 326379, 132703, 46681, 30651, 124568, 41468, 323191, 254120,
    301100, 215152, 363278, 324231, 339171, 284157]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -3, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [48103, 26593, 48124, 157734, 93933, 26642, 157750, 38765, 37538, 10077, 49508, 48831, 34414,
    269859, 66910, 112227, 48458, 34786, 193331, 37648, 180161, 100699, 242103, 10017, 10131,
    115402, 61676, 208123, 34944, 66383, 94257, 38944, 128541, 94046, 53442, 38879, 10361, 42635,
    43790, 175719, 104325, 37860, 163046, 425, 80419, 125491, 127382, 115595, 124933, 142748,
    27013, 338060, 115458, 63991, 375979, 136274, 317090, 293466, 298980, 277857, 129159, 101092,
    160706, 128564, 107798, 12251, 1822, 48620, 39563, 64031, 46081, 161407, 12216, 11052, 11704,
    49935, 28581, 129703, 293790, 95170, 79203, 79356, 210878, 199516, 280780, 299061, 161416,
    168449, 199749, 11490, 1653, 217510, 331044, 27710, 103284, 80085, 115790, 95246, 140109,
    48916, 151037, 123224, 39622, 1724, 107044, 229047, 39066, 241192, 303725, 45282, 112539,
    160812, 267670, 12045, 28433, 117441, 247751, 13190, 158186, 138731, 35814, 44025, 39392,
    95617, 10959, 49654, 28729, 150934, 64389, 199646, 269989, 384893, 201057, 282116, 378074,
    272851, 39790, 12566, 73104, 82494, 170043, 262064, 177418, 326379, 150946, 11167, 279573,
    28370, 112544, 198159, 303700, 12060, 127393, 158153, 285718, 200807, 2327, 142207, 109699,
    113057, 2250, 239801, 4036, 243652, 148996, 116745, 61926, 142275, 348623, 13332, 226851,
    81570, 97699, 140703, 142344, 82519, 84568, 244042, 180914, 35718, 402658, 348680, 40868,
    354428, 162223, 363931, 316930, 278041, 15893, 290038, 252928, 126369, 370688, 261888, 337376,
    112874, 74249, 136322, 80538, 242850, 70815, 12321, 61724, 79952, 80437, 158917, 331684,
    223122, 54770, 272716, 12738, 36134, 320457, 140093, 2546, 286933, 205737, 96400, 308977,
    116314, 279305, 228105, 152199, 239661, 396473, 217723, 130597, 167415, 40788, 341094, 14445,
    45509, 329987, 96779, 83197, 107396, 290918, 304433, 273091, 40252, 116939, 117682, 372542,
    294579, 181448, 110167, 205956, 278002, 65228, 273426, 36513, 65513, 4426, 50952, 152522,
    65574, 17040, 181062, 97033, 190274, 282257, 255985, 293548, 273263, 61990, 56204, 31826,
    85388, 39838, 387144, 200683, 123503, 223508, 327081, 36876, 331730, 423963, 262542, 420469,
    393545, 171688, 5808, 230256, 41468, 148831, 323191, 133864, 146178, 388385, 146277, 398333,
    339171, 354572, 397143, 22978, 330238, 90311, 99503, 363348, 393211, 376781, 307141, 60235,
    91177, 290574, 114658, 174405, 378250, 385119, 340768, 121663, 307770, 384257, 246492, 91802,
    174786, 401740, 257796, 24847, 353464, 423450, 297972, 53300, 377481, 342714, 358921, 382406,
    216686, 51999, 138256, 241864, 247612, 326597, 358972, 204407, 25308, 52163, 375957, 254453,
    308273, 417386, 221030, 399544, 226163, 319262, 233367, 246982, 175534, 356668, 280069,
    175588, 235653, 354951, 61548, 424994, 157620]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -3, 4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [93897, 157771, 43565, 127251, 226454, 63964, 108276, 108717, 123052, 10409, 142051, 298996,
    268016, 53425, 26773, 10559, 10245, 64489, 150344, 11923, 63977, 208656, 193418, 222518, 1120,
    1644, 151001, 95670, 54013, 180267, 360398, 126952, 110087, 100747, 10335, 142826, 44654,
    11448, 148762, 211714, 95889, 162084, 30651, 12200, 150796, 321880, 128728, 115885, 2288,
    11412, 49585, 158955, 290857, 220458, 130279, 180392, 103541, 112616, 291553, 273309, 261219,
    55689, 351891, 335533, 301611, 178269, 143947, 319377, 50164, 279633, 229084, 85218, 126326,
    180035, 46681, 152092, 267208, 404065, 358089, 191497, 371768, 232235, 174642, 378582, 91729,
    43478, 428664, 185175, 278785, 176630, 400244, 333546, 26074, 380962, 217239, 122739, 277698,
    350819, 233500]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -5, 8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [93897, 157771, 43564, 26694, 127251, 280291, 226454, 108276, 63964, 10409, 123052, 26924,
    142051, 298996, 53425, 107883, 268016, 11923, 49144, 10437, 139343, 54013, 150344, 95449,
    268100, 281641, 248005, 110087, 10245, 64489, 208656, 142826, 1541, 72781, 129791, 44654,
    64692, 11448, 45448, 40669, 162084, 27070, 12200, 150796, 321880, 128728, 115885, 42877,
    49585, 158955, 210755, 11856, 220458, 180392, 2543, 138774, 261219, 55689, 211714, 351879,
    302622, 142314, 130563, 178269, 278083, 196617, 73395, 143947, 319377, 240496, 126326, 167619,
    85551, 30651, 267208, 188609, 36921, 288830, 191495, 129040, 264852, 378582, 300194, 91729,
    43478, 185175, 77927, 363528, 278785, 176630, 265982, 400244, 333546, 350819]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -7, 8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [100618, 93897, 66310, 43565, 26696, 123102, 280291, 10409, 94184, 34705, 298996, 100756, 54013,
    100747, 151001, 180267, 63977, 26773, 293811, 95449, 95670, 64489, 10335, 11124, 220458,
    130279, 148762, 45448, 40669, 270865, 211714, 247686, 335533, 30651, 5651, 142826, 43950,
    109994, 11438, 49962, 49585, 158955, 188271, 294273, 303667, 35590, 291553, 322561, 351891,
    299461, 244005, 67463, 43145, 102035, 72352, 196617, 72410, 56304, 167619, 152092, 68804,
    267208, 18454, 171514, 357865, 404065, 288830, 358089, 301100, 431859, 91729, 43478, 185175,
    52010]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -5, 8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [100618, 53382, 66310, 26696, 43564, 260650, 127251, 123102, 69675, 94184, 26924, 298996, 26773,
    226454, 44586, 129713, 123052, 49268, 303759, 272287, 142800, 80306, 180267, 70417, 280311,
    95449, 112335, 281641, 64692, 49144, 115455, 160773, 1541, 72781, 151001, 129791, 45448,
    40669, 270865, 152308, 72410, 5651, 293811, 150344, 142826, 150796, 320580, 108801, 70826,
    109994, 11438, 127414, 268055, 180392, 188271, 294273, 29339, 48324, 303667, 291553, 247686,
    72360, 196617, 244319, 319377, 73564, 73600, 130937, 144075, 132398, 132593, 167619, 85551,
    5162, 50398, 30651, 31969, 138889, 295366, 358089, 224291, 301100, 24613, 300194, 91729,
    185175, 371819, 204482, 381577, 415247]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -7, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [7, 103005, 9974, 48139, 66310, 9964, 69638, 195215, 10013, 43565, 127250, 157771, 26696, 61563,
    199395, 94252, 266328, 169439, 288, 161387, 157822, 161300, 94163, 175719, 42758, 27112,
    64681, 10344, 27013, 64526, 287, 49238, 52582, 161317, 48512, 44587, 10443, 79132, 277819,
    260728, 157824, 125529, 79456, 79505, 402489, 281614, 37736, 34805, 672, 161289, 169474,
    291002, 10728, 312810, 53662, 724, 199579, 322426, 125548, 205611, 210878, 962, 376018, 838,
    266515, 11923, 49131, 932, 100747, 272186, 243521, 158026, 267641, 68329, 236333, 27458,
    247837, 315594, 824, 80168, 249960, 210903, 266622, 208791, 71044, 64389, 196013, 95109,
    28423, 80511, 28123, 125787, 299019, 266550, 37981, 266602, 27953, 35017, 112519, 142807,
    79654, 71013, 80454, 272163, 44792, 104421, 140108, 48916, 36033, 49998, 150798, 71068,
    198159, 70621, 208205, 199778, 189552, 80549, 34891, 158034, 115813, 115885, 12019, 199768,
    96115, 101592, 62110, 196151, 201553, 116068, 294120, 180516, 130133, 267705, 36134, 69416,
    266945, 176856, 28839, 280435, 84375, 107316, 217732, 351073, 127503, 303980, 96171, 39889,
    188281, 96220, 127052, 288095, 299187, 2532, 130162, 140237, 200926, 284814, 193663, 266730,
    35337, 1992, 354740, 71280, 67148, 217774, 193570, 13849, 13918, 166817, 294258, 71322, 46847,
    166332, 158572, 199749, 269980, 239760, 62155, 261316, 96293, 243972, 235529, 222604, 200112,
    211774, 13698, 81949, 72923, 71768, 169631, 179453, 299209, 400380, 13002, 193593, 61898,
    116295, 198520, 2814, 40028, 50056, 67397, 200200, 180374, 242324, 178799, 128805, 81397,
    4080, 82257, 284878, 166351, 365435, 187795, 3223, 250678, 152568, 85720, 372519, 267181,
    109063, 260108, 117324, 117924, 223072, 338210, 55562, 153573, 74144, 102362, 178424, 61754,
    317749, 2366, 300316, 272461, 279334, 40011, 54392, 82056, 116314, 95792, 311128, 2235,
    290143, 13110, 96687, 127849, 293482, 31145, 220516, 340974, 137082, 126100, 143893, 123724,
    83284, 360490, 304322, 96791, 17948, 233772, 97937, 4200, 138811, 84714, 44298, 140759,
    292328, 15250, 218330, 162283, 31264, 248969, 30119, 84831, 197664, 126007, 325045, 31497,
    49184, 194241, 294637, 131034, 102203, 164311, 40353, 369582, 48305, 55238, 131041, 295053,
    105727, 3326, 140470, 170476, 151916, 15612, 200571, 256105, 152025, 131188, 187149, 132384,
    299583, 153434, 62406, 15984, 206780, 31742, 137551, 177482, 17479, 136890, 322248, 16076,
    17553, 127672, 53184, 103859, 132740, 131507, 85540, 346821, 5151, 166478, 97240, 96461,
    17842, 322740, 167415, 140651, 237111, 300441, 186712, 130693, 190042, 116866, 256064, 258522,
    128903, 109576, 195420, 48639, 300476, 280133, 136840, 195431, 294342, 299537, 299294, 222943,
    320670, 84700, 131935, 83464, 229084, 16741, 41076, 357837, 260278, 206027, 4653, 280510,
    236905, 108439, 209288, 168640, 382931, 30237, 56028, 235680, 162328, 190452, 3481, 15685,
    50240, 320121, 319402, 209342, 164713, 149311, 61969, 132376, 15829, 85814, 179412, 209356,
    290833, 85267, 190274, 171037, 212419, 132632, 30368, 147536, 304989, 17540, 40456, 327287,
    44352, 153593, 97220, 112875, 74249, 396764, 303316, 387598, 86329, 341298, 226991, 392280,
    190983, 191003, 357909, 133104, 237371, 315806, 288532, 133196, 378926, 282942, 18823, 86466,
    353927, 320492, 86502, 145201, 355497, 413048, 317132, 209783, 209822, 355551, 86765, 244797,
    237523, 57003, 67658, 351166, 379528, 6331, 106147, 32182, 267325, 114033, 429009, 320426,
    234183]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [305498, 357979, 432980, 114092, 19578, 427102, 295801, 295834, 110553, 421467, 337190, 213702,
    145804, 124036, 400178, 402036, 432382, 202319, 211244, 299606, 357559, 355664, 355685,
    244994, 118737, 87414, 305821, 230718, 221729, 283173, 213925, 210027, 138162, 57681, 115253,
    207203, 358168, 191460, 191479, 210068, 267775, 224296, 309682, 355713, 305982, 41600, 303663,
    381031, 306050, 355775, 416046, 187221, 355813, 355837, 355856, 306084, 164843, 230988,
    355887, 323534, 219225, 379085, 88351, 317414, 283399, 88368, 231177, 370862, 420510, 352796,
    338615, 427124, 7453, 424117, 336107, 51368, 417531, 410862, 390638, 355939, 322118, 318334,
    326477, 296620, 231342, 271340, 172653, 338707, 32927, 172660, 275285, 167880, 251991, 355994,
    234351, 432404, 395300, 407201, 21948, 363117, 260598, 119779, 231641, 119837, 323964, 58819,
    358551, 356106, 296740, 203061, 415768, 203151, 332751, 356117, 214789, 176431, 356128,
    421140, 416568, 75745, 33278, 316454, 306787, 365309, 8126, 231815, 391009, 188180, 165256,
    356224, 219404, 364076, 286054, 379566, 109105, 89716, 173420, 199059, 44991, 339100, 22768,
    89801, 388233, 286387, 245813, 399099, 412188, 380737, 76365, 299740, 392311, 90055, 184065,
    332932, 228752, 354732, 414386, 281222, 430728, 337834, 401527, 23005, 8560, 347994, 343255,
    59549, 420399, 372305, 343592, 409137, 326806, 337775, 76713, 280878, 240612, 65973, 356272,
    417650, 334517, 241107, 238429, 23442, 422029, 23488, 192843, 353263, 194971, 370061, 354271,
    356336, 360952, 356361, 234415, 37232, 333029, 267804, 176589, 394322, 115356, 314319, 333226,
    234573, 399998, 347764, 392429, 349879, 307870, 204396, 100059, 271222, 91703, 265129]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 1, 2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 1, 2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [93897, 26, 63941, 93941, 58, 37534, 48124, 67, 129, 37593, 216, 199368, 61585, 38765, 48895,
    10407, 10481, 301758, 69876, 205402, 515, 26863, 178913, 282333, 260659, 48831, 44727, 150317,
    277847, 63597, 10335, 94493, 269586, 375, 217456, 66348, 574, 193416, 66334, 103027, 94097,
    69364, 48230, 139342, 208123, 266451, 115507, 35809, 310701, 53690, 220124, 34945, 79024,
    148693, 104493, 124506, 243480, 163896, 44781, 208844, 39156, 45259, 287238, 53748, 28597,
    158205, 115925, 101209, 163792, 140322, 11506, 261007, 3870, 322492, 28502, 240979, 53833,
    64910, 5300, 39562, 130291, 260095, 299167, 330338, 348774, 116127, 228169, 46286, 2546,
    272117, 54859, 153249, 198729, 290038, 177460, 351021, 129515, 249604, 52696, 161490, 35402,
    35890, 71509, 125699, 53886, 63287, 151039, 115834, 95670, 49655, 222178, 254466, 142995,
    200043, 407889, 208860, 28783, 169872, 117383, 314972, 46776, 127729, 243707, 312945, 71598,
    179301, 2601, 81215, 198363, 255385, 206444, 166809, 292398, 159063, 46166, 311543, 96429,
    46818, 239780, 290867, 242415, 161904, 54442, 29737, 338119, 175924, 291370, 348684, 241332,
    268679, 236670, 179491, 66546, 170838, 351926, 84734, 73653, 170372, 55053, 262093, 346555,
    284908, 221113, 82728, 113424, 241412, 218129, 144323, 181566, 293547, 326368, 51167, 206818,
    267731, 153548, 164780, 158845, 236996, 73989, 304362, 62010, 14695, 152051, 159564, 356716,
    5290, 408294, 86301, 380335, 244466, 409460, 137898, 383570, 335789, 56712, 133209, 171674,
    113829, 331357, 315161, 65839, 114020, 369668, 237596, 19327, 201980, 369709, 234167, 319660,
    374155, 402052, 263256, 202432, 354848, 146072, 227892, 376385, 354437, 68862, 315320, 323380,
    207276, 392755, 20474, 396905, 404439, 325107, 214737, 430273, 392097, 296871, 395817, 324065,
    225072, 428951, 332809, 385252, 155474, 47554, 90434, 264402, 51684]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 3, 4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [34320, 160684, 199439, 78819, 52559, 10062, 94184, 106983, 199197, 260269, 42856, 340515,
    108336, 42544, 79891, 34587, 70211, 94640, 147143, 205414, 101051, 125652, 266668, 29252,
    97312, 95217, 28561, 39617, 104107, 53910, 158955, 79810, 104401, 405458, 206289, 35042,
    35887, 299326, 1478, 28325, 39539, 95417, 72788, 104473, 189625, 81015, 68416, 170150, 13542,
    127514, 81320, 82237, 229484, 65088, 389554, 218366, 41152, 319497, 140905, 270588, 267118,
    195724, 3420, 17207, 30280, 45570, 294379, 131485, 419876, 177582, 86341, 322927, 241027,
    142555, 263496, 102687, 58883, 267516, 59200, 384000]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 7, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [34414, 160684, 199439, 166779, 27243, 94184, 199197, 260269, 108336, 42544, 340515, 186664,
    79810, 270565, 205414, 293635, 169224, 11290, 147143, 266668, 222739, 68527, 39617, 104107,
    104473, 206291, 72481, 35042, 35860, 35887, 260946, 1478, 1290, 233647, 128726, 112544, 61792,
    70599, 95016, 95417, 64944, 37888, 39066, 45996, 81636, 40610, 81015, 127514, 82169, 82233,
    229484, 131872, 223030, 389554, 4816, 267118, 195724, 3420, 30280, 262168, 45570, 255985,
    294371, 86341, 326900, 224240, 230840, 196309, 263496, 102687, 59200, 384000]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 5, 8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [34320, 285429, 52559, 10062, 106983, 260269, 199197, 79151, 79326, 79890, 125658, 101051,
    100795, 34587, 34700, 70211, 94640, 104401, 293635, 186665, 193466, 1470, 104473, 69958,
    150843, 128726, 95217, 124524, 28561, 39617, 311091, 158955, 405458, 130151, 147362, 270989,
    78913, 35042, 299326, 158389, 260946, 1478, 1290, 233647, 293878, 95417, 105257, 95525, 44111,
    176844, 189629, 81015, 222739, 13564, 81117, 127514, 377561, 320650, 180607, 81321, 29707,
    41152, 319497, 181080, 267118, 195724, 3420, 17207, 255954, 66859, 45570, 62436, 117216,
    299302, 131485, 322927, 241027, 295695, 427791, 388363, 102687, 58883, 89227]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 7, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [199439, 285429, 180161, 166779, 310115, 94067, 292412, 94184, 79151, 95100, 79326, 100795,
    186665, 198335, 243539, 293635, 1494, 193466, 125658, 405458, 69958, 260946, 95217, 39617,
    79810, 270565, 45996, 51234, 78913, 158389, 199243, 1290, 233647, 128726, 112544, 70599,
    293878, 95417, 95525, 44111, 42742, 150597, 39066, 176844, 293211, 81015, 222739, 13564,
    81117, 127514, 320650, 294203, 81321, 29707, 131872, 53173, 55383, 97095, 117216, 210785,
    295075, 194356, 124815, 259101, 352154, 56655, 295695, 145529, 330450, 326900, 142555, 230840,
    102687, 389634, 59200]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 5, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [166779, 67, 38765, 37538, 269859, 34786, 180161, 48895, 199439, 139062, 64470, 100706, 37593,
    63599, 109173, 375, 69896, 515, 69876, 199197, 199387, 26881, 94067, 10376, 298998, 502,
    10359, 150303, 48231, 270733, 27315, 37813, 79143, 10335, 45773, 94184, 66348, 199225, 150317,
    68994, 37959, 94501, 138731, 39292, 104522, 10849, 338060, 319300, 208123, 266502, 260983,
    49407, 34945, 193416, 95100, 292412, 45878, 35860, 260946, 169568, 303842, 53690, 45943,
    129718, 28502, 310701, 148693, 180272, 293635, 49962, 28599, 161369, 42742, 35160, 37718,
    168425, 39066, 900, 45346, 150946, 101209, 233647, 70599, 64944, 270565, 243539, 45996, 70683,
    266849, 11124, 158201, 35890, 125699, 163792, 49585, 180267, 319321, 129531, 35948, 1290,
    161330, 169224, 5300, 151055, 1724, 81015, 2493, 35847, 115925, 299119, 112544, 61724, 11506,
    61775, 405458, 116127, 42994, 81121, 254691, 81904, 12923, 179428, 46166, 311551, 113081,
    109525, 15317, 291033, 311462, 294371, 105219, 194318, 17700, 194356, 12216, 150843, 195359,
    28390, 151001, 208245, 158917, 95538, 46259, 193913, 223122, 293211, 148762, 139395, 13564,
    243707, 310879, 196524, 353856, 81215, 197630, 272117, 177341, 159061, 209472, 255704, 2793,
    299423, 2943, 322313, 292371, 3032, 273359, 256092, 239691, 50677, 180900, 185965, 348684,
    55116, 255791, 115107, 4413, 346769, 250495, 5522, 118116, 200513, 322217, 67514, 221113,
    144255, 97095, 206818, 153548, 164780, 302546, 131553, 51234, 31946, 84260, 124815, 5290,
    139359, 128726, 35234, 28243, 49935, 130291, 126968, 200043, 208860, 322543, 103578, 292185,
    115959, 161539, 206436, 2717, 177264, 166809, 3998, 261344, 96429, 46818, 209150, 360462,
    343390, 300429, 208906, 181337, 169975, 179458, 153159, 123384, 131785, 355316, 97800, 293671,
    55736, 338119, 127627, 140387, 66546, 170838, 73601, 41023, 229518, 369149, 85683, 239882,
    190411, 161592, 132010, 313105, 30097, 175967, 194226, 17057, 84971, 14552, 51051, 17130,
    229605, 38063, 143462, 140482, 108083, 144192, 82728, 218106, 189931, 262168, 15861, 290099,
    290038, 177460, 255985, 201436, 39822, 304653, 123503, 356716, 199990, 165895, 62074, 392935,
    383537, 331357, 292588, 393558, 315161, 221626, 365703, 417056, 244741, 405505, 148099,
    171835, 287847, 206990, 230597, 351727, 64416, 330450, 19980, 149905, 20110, 354848, 356949,
    207127, 142534, 133882, 326922, 62596, 237825, 142555, 57717, 224240, 230840, 423694, 20474,
    283312, 20637, 263579, 360553, 47391, 371156, 278301, 227210, 346880, 415419, 245244, 41656,
    197971, 176266, 183159, 21048, 397486, 183184, 316413, 88552, 380583, 271831, 418823, 327959,
    405991, 256936, 380259, 231470, 378082, 270700, 89028, 347107, 325111, 58924, 214737, 430304,
    419654, 33246, 404462, 214898, 59133, 99238, 214916, 306691, 296869, 162627, 338975, 225072,
    59200, 427485, 403422, 332809, 385252, 178535, 391028, 155196, 354542, 378386, 423762, 430911,
    332912, 373012, 424401, 23037, 420546, 8588, 289292, 264412, 23203, 326816, 168079, 353187,
    402915, 393218, 417631, 179055, 114770]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [93897, 93941, 63941, 58, 160684, 301758, 108336, 48831, 63977, 53425, 282333, 61585, 37534,
    205414, 27081, 70104, 129, 205402, 277847, 260659, 27243, 35809, 103179, 69364, 199368,
    103264, 10225, 38879, 94097, 103027, 42957, 79810, 220124, 150404, 70162, 79891, 80011,
    284640, 340515, 139342, 71509, 52696, 27285, 456, 266451, 142051, 35887, 35132, 189539, 68527,
    28406, 39156, 147143, 179235, 242001, 273065, 72481, 153249, 243480, 35042, 150801, 254348,
    299326, 53886, 80365, 61793, 95654, 95016, 53748, 112324, 115834, 95670, 39617, 12060, 49655,
    45259, 79851, 261007, 81636, 14709, 2368, 312945, 71570, 286205, 179301, 54859, 43992, 48283,
    82169, 62256, 325264, 54416, 95808, 229484, 54442, 29737, 73318, 220553, 291370, 223030,
    309149, 30280, 55383, 326368, 267731, 73989, 354968, 327515, 56712, 171674, 113829, 237596,
    404225, 263256, 207276, 229156, 20598, 124203, 336289, 392097, 324079, 320960, 155553]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 3, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [93897, 93941, 34366, 58, 160684, 93953, 157750, 340515, 34528, 48458, 108336, 48831, 53425,
    193318, 63977, 205414, 64151, 346684, 260659, 69936, 157959, 103264, 103179, 150404, 10165,
    139342, 42957, 35809, 193466, 49721, 79810, 456, 199480, 80011, 10017, 27285, 142051, 35887,
    189539, 52696, 38879, 35050, 68527, 61793, 127393, 115712, 285475, 79851, 222301, 109492,
    13537, 218213, 237059, 108928, 95808, 169742, 55026, 72481, 299326, 290976, 101092, 95670,
    127414, 81636, 14709, 194008, 3870, 242001, 71554, 317641, 2270, 82169, 62256, 101414, 14344,
    292484, 73318, 153228, 291364, 222981, 389554, 144267, 55383, 132427, 290232, 380301, 206134,
    73976, 16249, 50349, 193858, 112903, 86462, 348935, 404225, 213720, 320888, 214050, 229156,
    32607, 187843, 20796, 336289, 351253, 387870, 173612, 155553, 51708, 60547, 24270, 77235,
    187394, 193303]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 1, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [93897, 93941, 63941, 58, 48124, 301758, 285429, 48831, 78913, 61585, 37534, 10017, 27254,
    70104, 260650, 129, 125121, 10165, 94120, 205402, 35809, 277847, 260659, 44727, 69364, 10225,
    303108, 220124, 94097, 193466, 49721, 100795, 199368, 69958, 103027, 79326, 115507, 70160,
    103179, 79810, 243480, 139342, 1494, 95217, 52696, 115939, 140326, 39562, 39617, 12060, 39156,
    104493, 45259, 217587, 13537, 81117, 127514, 2601, 29707, 304716, 273065, 66334, 71509, 11146,
    44683, 294047, 53886, 1761, 140016, 63287, 61793, 95016, 53748, 115834, 95670, 49655, 179235,
    261007, 194008, 314972, 312945, 54859, 294201, 35555, 81391, 325264, 29737, 187781, 222906,
    220553, 131872, 127644, 179491, 55053, 53173, 211183, 117216, 267731, 210785, 144493, 115181,
    137898, 171674, 113829, 295695, 87066, 285057, 57472, 138116, 323380, 296197, 385236, 338386,
    75001, 429593, 428951, 349344, 257295, 429822]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 3, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [93897, 63941, 58, 69650, 93933, 157750, 48815, 48458, 301758, 48124, 27254, 10165, 260650,
    10017, 48831, 456, 64151, 94204, 94097, 70104, 37534, 129, 125121, 38879, 150404, 205414,
    44727, 34528, 69958, 112298, 193466, 242103, 94120, 49721, 80011, 27854, 377566, 142051,
    103179, 189539, 100795, 61793, 39617, 12060, 13537, 81117, 14344, 273065, 113521, 1494,
    290976, 294047, 147223, 140016, 140326, 115834, 127393, 68398, 127414, 243619, 194008, 180569,
    226570, 223188, 294201, 317641, 312181, 325264, 95808, 162099, 142344, 83223, 131872, 127644,
    55815, 82741, 267731, 206134, 73980, 115181, 295075, 228113, 54742, 193858, 124569, 171674,
    133246, 295695, 87066, 404225, 213720, 138116, 148358, 296197, 229156, 74832, 179692, 419318,
    380661, 252179, 336289, 247495, 184216]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 1, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [93897, 63941, 58, 166779, 48124, 37534, 285429, 38757, 301758, 129, 310115, 180161, 205402,
    94120, 260659, 44727, 48831, 100795, 94067, 260650, 10407, 243480, 37593, 69364, 10165, 48895,
    515, 48230, 69876, 103179, 150317, 277847, 216, 298996, 199368, 186665, 45214, 94291, 193416,
    70160, 61585, 63599, 10335, 78913, 242103, 34587, 115507, 35809, 27315, 66348, 45186, 10359,
    94097, 79151, 79326, 220124, 27254, 79890, 198335, 42544, 35433, 319300, 112122, 199243,
    293878, 193466, 310701, 42742, 148693, 104493, 125658, 53690, 168425, 69958, 34945, 66320,
    79024, 293635, 1494, 163896, 124524, 105257, 44111, 210924, 45259, 217587, 243539, 287238,
    35994, 140326, 95417, 163792, 63287, 28179, 115939, 161330, 53748, 5300, 208844, 39156,
    124506, 35160, 299167, 268522, 81321, 35860, 61698, 115925, 150843, 128726, 53886, 95217,
    61741, 115834, 1470, 39617, 1807, 28597, 161361, 405458, 81015, 299328, 292460, 12688, 130151,
    127717, 127514, 2601, 81215, 127752, 272117, 54859, 180607, 46166, 46818, 2108, 81391, 284707,
    101386, 29707, 304716, 50677, 129189, 46920, 187781, 180900, 222906, 273065, 185965, 198729,
    17207, 66859, 241412, 351021, 299302, 51234, 158205, 49873, 71509, 28502, 11146, 53833,
    158389, 1290, 44683, 294047, 1761, 299119, 1779, 208245, 39562, 311091, 49655, 28141, 126968,
    268503, 222739, 253880, 117383, 116144, 314972, 46776, 13564, 205737, 127729, 81117, 243707,
    312945, 292300, 72848, 250055, 198363, 81904, 320650, 206444, 294201, 49753, 292398, 178934,
    81307, 16387, 169677, 242415, 300419, 236595, 82290, 273359, 111885, 14345, 123704, 169975,
    181370, 293671, 220553, 72414, 212307, 341006, 242382, 139471, 97963, 186417, 55053, 304351,
    17130, 144124, 41152, 151891, 140482, 312981, 259771, 152811, 290103, 181566, 62436, 293547,
    211183, 326368, 117216, 267731, 164780, 210785, 129515, 161620, 304362, 115181, 85498, 143687,
    17679, 46228, 295075, 50365, 249604, 30683, 194356, 199990, 74208, 301670, 56655, 300828,
    139201, 295411, 335789, 171674, 315161, 65839, 295695, 369709, 171750, 319660, 213554, 133602,
    295818, 312346, 295926, 206998, 263256, 219011, 326900, 323380, 172083, 20466, 383309, 270292,
    405876, 197307, 415419, 41656, 75001, 414169, 207319, 361481, 306493, 378082, 419242, 325107,
    296871, 389634, 296972, 332809, 349344, 76216, 409091, 429822, 430911, 243014, 120571, 392334,
    51684, 51703, 90541]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 52559, 67, 34320, 260269, 269586, 10062, 26863, 79102, 27208, 282333, 266451, 375, 574,
    34700, 103027, 150360, 52830, 70704, 11312, 1478, 101209, 11506, 260095, 3870, 147362, 327149,
    353856, 139342, 95670, 44781, 94640, 104401, 176844, 382686, 116127, 208860, 228169, 311543,
    96429, 239780, 179491, 153249, 170372, 255954, 221436, 113424, 83926, 206818, 153548, 270989,
    356716, 322927, 137898, 331357, 234167, 427791, 354848, 227892, 58883, 385252]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 7, 8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [93908, 67, 284593, 10062, 282333, 139844, 574, 208123, 35169, 103027, 994, 52696, 70797, 70704,
    11506, 139342, 101209, 112298, 49721, 158917, 44781, 179235, 45996, 116127, 2546, 327149,
    71598, 353856, 239691, 212674, 140016, 95670, 176844, 208860, 179301, 52975, 311543, 116275,
    35555, 244074, 170372, 38063, 143462, 270583, 221113, 356716, 213245, 330450, 354848, 263402,
    263579, 231470, 429593, 395393]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 5, 8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [26, 93908, 34320, 284593, 10062, 282333, 94047, 150360, 574, 79102, 27208, 103027, 994, 52830,
    139342, 70704, 35169, 70797, 199740, 211478, 354384, 294416, 327149, 61612, 1249, 1455, 63308,
    44781, 39867, 27854, 104401, 208860, 71598, 179301, 52975, 311543, 388290, 65131, 170372,
    270583, 152001, 83926, 62416, 206134, 29242, 44336, 18638, 427791, 295980, 227892, 263402,
    252052, 391330, 203201, 329812, 245940, 23217]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 7, 8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [93908, 34320, 69650, 10062, 284593, 79154, 125121, 10017, 94047, 139844, 35169, 168387, 994,
    52830, 27783, 70797, 11506, 199740, 70704, 140016, 112298, 39867, 211478, 2546, 294416,
    327149, 353856, 97535, 388290, 1455, 28110, 49721, 158917, 27854, 176844, 45996, 194008,
    13537, 52975, 131861, 244074, 170372, 38063, 143462, 270583, 226703, 206134, 97178, 29242,
    44336, 356716, 18638, 330450, 208575, 354848, 138116, 411018, 395393, 329812, 23217]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 5, 8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [93897, 93908, 63941, 56, 34320, 69650, 166779, 48124, 37534, 301758, 285429, 284593, 44727,
    94120, 515, 48831, 10017, 94067, 26881, 125121, 94184, 205414, 10407, 243480, 10165, 260650,
    69364, 45773, 38879, 298996, 103179, 150309, 109173, 100795, 45214, 10849, 129, 94291, 69876,
    70160, 180161, 69994, 79151, 70136, 242103, 34528, 115507, 27254, 42544, 139844, 35177, 27315,
    994, 48895, 94097, 79839, 27854, 10359, 48231, 310701, 243539, 260946, 112298, 193466, 11506,
    79890, 319300, 35160, 168425, 69958, 70797, 49721, 39562, 39156, 104493, 80306, 177871,
    293639, 1494, 140016, 158917, 1807, 49585, 161361, 35433, 176844, 81321, 35860, 158205,
    125699, 150843, 299119, 63287, 28110, 150970, 112544, 70722, 115834, 208245, 39617, 147343,
    292460, 188316, 243619, 180577, 81117, 127514, 243707, 353856, 320072, 54859, 206444, 2717,
    116275, 46818, 2108, 113081, 29707, 109525, 273065, 185965, 127644, 55053, 206818, 144493,
    113521, 111620, 17700, 295075, 194356, 115925, 44683, 294047, 147223, 1513, 195359, 140326,
    167021, 280365, 49655, 293211, 130367, 194008, 13537, 116144, 312945, 378050, 179383, 52975,
    13693, 71613, 37948, 223563, 81904, 272117, 294201, 12900, 209472, 16387, 169677, 312181,
    13058, 255632, 300419, 2943, 208910, 240995, 273355, 169975, 85626, 142344, 46920, 180900,
    220553, 72414, 131844, 55815, 244074, 113188, 38063, 143462, 151891, 270583, 140482, 312981,
    282583, 320090, 29108, 252928, 97095, 326368, 267731, 164770, 210785, 161620, 17679, 44336,
    131553, 51238, 31946, 356716, 301670, 258543, 18617, 148000, 393558, 315161, 330450, 208575,
    354848, 219011, 138116, 245080, 352464, 302707, 66685, 416390, 20474, 47391, 303379, 357612,
    176253, 74924, 75001, 414169, 419318, 306489, 419242, 380113, 231618, 374343, 429593, 296852,
    296869, 75839, 371701, 225072, 403422, 428951, 395393, 257295, 302395, 430911, 243014, 184216,
    23207]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 1, 4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [38765, 48815, 79154, 260659, 205402, 199439, 94047, 277847, 199368, 10335, 45186, 574, 193416,
    35809, 151055, 210924, 66348, 66320, 79024, 105257, 260983, 198335, 217587, 39066, 37593,
    124506, 180267, 139395, 377566, 311551, 222906, 34945, 71509, 28502, 163792, 53886, 70718,
    28179, 95417, 5300, 311091, 61775, 53690, 200043, 299328, 130151, 117383, 13564, 2601, 81215,
    166809, 292398, 46166, 123384, 339672, 180914, 41023, 66859, 290103, 302546, 249604, 124815,
    5290, 206998, 142555, 323380, 6796, 172083, 263579, 346880, 415419, 389634, 332809, 349344]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 3, 8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [267824, 93933, 37538, 154, 79154, 38765, 48815, 10268, 10335, 94204, 45346, 39066, 180267,
    94448, 66348, 193416, 151055, 260983, 34945, 112539, 49962, 143256, 83390, 41023, 71509,
    53690, 200043, 117383, 81215, 311551, 201057, 360444, 127281, 180914, 190125, 290099, 55480,
    207127, 263579, 415419, 110817, 120460, 59613]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 1, 8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [267824, 37538, 63084, 38757, 79154, 205402, 277847, 260659, 199368, 48815, 103073, 94047,
    45186, 10335, 66320, 293188, 39867, 199740, 37593, 124524, 1470, 211478, 360444, 143256,
    388290, 34945, 71509, 28179, 105257, 299328, 253880, 127717, 117383, 138774, 377566, 294416,
    2601, 81215, 97535, 14906, 54433, 293671, 180914, 83390, 109879, 17215, 66859, 290099, 206998,
    20820, 415419, 296406, 411018, 120460, 120571, 51684, 23217, 59613]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 3, 8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [267824, 93933, 37538, 154, 63084, 79154, 277847, 48815, 10268, 94047, 103073, 49268, 45346,
    112108, 66320, 151055, 260983, 266663, 189217, 94448, 293188, 290976, 112539, 199740, 143256,
    388290, 1455, 150876, 49962, 311091, 12088, 200043, 127717, 2601, 14906, 54433, 360444,
    218229, 127281, 180914, 167441, 83390, 190125, 17215, 190230, 239931, 296752, 120460, 59613]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 1, 8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [160684, 93933, 48458, 37538, 26696, 10017, 112227, 180161, 217460, 199405, 205414, 48831,
    10067, 266351, 160728, 208464, 26773, 169439, 34786, 34741, 10165, 69998, 103073, 115390,
    26881, 94468, 48231, 208123, 44555, 64151, 100756, 10359, 27315, 150303, 391, 94448, 38879,
    157880, 293790, 10443, 79010, 79151, 293639, 161300, 27013, 340525, 94184, 45773, 125121,
    66383, 161317, 317028, 12216, 123224, 49962, 127393, 270733, 320151, 150367, 175770, 298975,
    27351, 338060, 103179, 175755, 44005, 115595, 163046, 94538, 125538, 103374, 39108, 95447,
    160773, 293168, 187422, 169474, 109308, 35860, 158141, 267670, 270565, 809, 107140, 319338,
    79356, 49580, 1714, 68398, 112184, 111331, 39066, 180272, 49131, 269964, 228036, 220761,
    11448, 37999, 53612, 280780, 129159, 136322, 49906, 112544, 150902, 199210, 221078, 80132,
    375979, 101087, 80306, 355277, 260983, 80328, 79556, 222301, 196013, 48610, 28581, 43774,
    64031, 289953, 43964, 160706, 45282, 279598, 48916, 115712, 27953, 169568, 290976, 28390,
    161328, 312113, 95355, 95246, 80437, 303700, 94677, 229047, 1567, 377860, 80511, 95329,
    320580, 199749, 49585, 299326, 61793, 150946, 158044, 12321, 46124, 115868, 294047, 112539,
    1653, 151039, 217732, 299119, 29260, 147223, 127414, 294273, 357770, 208860, 205737, 115959,
    81904, 272117, 177960, 211696, 127557, 62256, 164089, 95852, 243302, 167407, 68509, 285718,
    193915, 205897, 200043, 243619, 392639, 189572, 194008, 3817, 40669, 13537, 303667, 140093,
    198177, 96293, 189143, 161539, 206436, 294201, 223223, 13867, 206457, 339656, 71782, 2047,
    322227, 237059, 261344, 164050, 113057, 2943, 169742, 71379, 337857, 321373, 44221, 164162,
    148996, 247694, 261294, 116408, 130498, 291591, 136600, 317657, 351087, 312868, 357754,
    223122, 116127, 2461, 226743, 1923, 36134, 354412, 292185, 45326, 310879, 346531, 28800,
    178831, 197596, 223563, 2717, 163922, 346732, 319433, 159073, 36262, 169631, 38256, 163594,
    321162, 312181, 377886, 112701, 71322, 46847, 217799, 82208, 72986, 166281, 240965, 282118,
    123331, 13232, 288280, 116747, 50126, 142275, 222264, 29883, 161939, 151383, 162099, 14344,
    116884, 218003, 42831, 170043, 362056, 97951, 139471, 372542, 259401, 83572, 186008, 4355,
    291033, 117031, 4667, 170461, 15581, 311184, 167217, 282583, 315049, 132621, 137558, 97095,
    228400, 271674, 206818, 16076, 41277, 322862, 85507, 131553, 212713, 5651, 124815, 405458,
    127052, 266730, 280899, 353856, 12900, 197273, 317641, 261576, 299209, 96400, 14864, 187432,
    247165, 239571, 201057, 108928, 329637, 300429, 322313, 292371, 71982, 116028, 80816, 95904,
    103735, 170761, 317838, 181337, 124698, 162121, 177080, 378845, 165859, 181371, 97789, 228259,
    244042, 312739, 319461, 16624, 185965, 149193, 258522, 5370, 176139, 317683, 83439, 40252,
    84667, 50793, 143970, 300131, 300485, 163569, 110167, 65192, 369149, 151720, 343856, 273154,
    30055, 147498, 3223, 113253, 180726, 15389, 197657, 164298, 295030, 126005, 260278, 105651,
    261640, 85699, 168626, 301952, 82675, 186932, 162290, 195328, 17130, 170476, 152647, 294863,
    288114, 108083, 221115, 82728, 98145, 344069, 18040, 138817, 319532, 319359, 273694, 187528,
    97033, 261795, 236948, 83964, 166455, 294658, 205771, 206780, 255985, 171098, 131304, 212442,
    14642, 16023, 273259, 164770, 132659, 31864, 4962, 139192, 256020, 137663, 74065, 200683,
    47179, 17733, 5645, 350481, 330391, 74249, 136543, 200112, 13698, 223598, 82257, 73145, 46870,
    167415, 159191, 179458, 220532, 16509]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [130667, 242359, 127860, 127281, 142344, 180914, 127627, 211971, 301907, 125891, 195427, 190125,
    3098, 299567, 55815, 50888, 363931, 218306, 311168, 194193, 310251, 31309, 179527, 381019,
    317709, 4469, 62310, 143392, 233917, 236891, 118116, 15564, 322217, 209288, 144126, 83691,
    4839, 143533, 162015, 85018, 144192, 194302, 5603, 110287, 56100, 143585, 209358, 15941,
    290847, 171087, 36787, 252928, 206134, 186052, 327347, 250573, 113521, 141020, 129372, 103859,
    138889, 178416, 80668, 315603, 150093, 96779, 284782, 270175, 3071, 143350, 196205, 84936,
    262132, 140866, 197717, 85153, 226703, 211183, 131340, 5162, 426324, 181772, 423068, 317864,
    290291, 295098, 334636, 295113, 85907, 327416, 396718, 362323, 421302, 391558, 392192, 113717,
    262565, 18454, 430605, 133057, 357865, 86231, 409967, 242468, 18534, 213004, 221232, 248701,
    400968, 357898, 357909, 409460, 133104, 302183, 258543, 392853, 237371, 315806, 56688, 148017,
    149550, 108492, 213219, 227026, 404114, 141187, 201769, 320492, 69279, 355474, 290383, 201800,
    221661, 86598, 182209, 251149, 369649, 230489, 244721, 220218, 19270, 19285, 309500, 262932,
    114033, 355597, 295718, 357530, 357952, 171835, 230573, 19464, 357989, 253060, 19513, 19557,
    202185, 248315, 137966, 6626, 267349, 191269, 206972, 351171, 110555, 249675, 344664, 374467,
    320502, 230597, 429981, 358019, 114180, 358060, 318047, 149905, 381812, 242879, 208590,
    390863, 20110, 138116, 356949, 358089, 87460, 221729, 142534, 326920, 142555, 118864, 296046,
    227134, 355709, 57633, 182692, 213966, 296094, 373998, 313489, 214032, 305957, 350559, 6796,
    274743, 198969, 267775, 241563, 146277, 371288, 426072, 87761, 87788, 224346, 424824, 283312,
    360553, 47391, 219115, 32633, 187221, 153794, 432995, 74832, 172288, 269115, 219210, 41648,
    379085, 88009, 75034, 57849, 408306, 358215, 418770, 172342, 349215, 110663, 316360, 318195,
    253241, 296511, 191841, 224783, 380564, 409696, 322256, 248632, 183159, 164961, 154298,
    414225, 183181, 397486, 359885, 21199, 360638, 110764, 7453, 197321, 358437, 306352, 296582,
    355943, 322118, 191985, 326477, 380622, 287710, 192029, 245491, 346985, 315993, 251991,
    162570, 396981, 263922, 358499, 220259, 338762, 255247, 7837, 235596, 166564, 183579, 114401,
    328136, 358521, 309858, 119779, 359809, 154680, 89091, 231628, 390088, 119876, 374343, 22103,
    110817, 336278, 22127, 58916, 384683, 385663, 214737, 208366, 367808, 403351, 349289, 89352,
    283688, 347157, 347180, 296869, 59142, 215002, 338975, 59248, 176443, 296972, 155095, 403422,
    173310, 391009, 22562, 89724, 155196, 410291, 301100, 215152, 330567, 352988, 89933, 297055,
    412188, 324231, 173612, 339171, 354572, 299740, 430911, 238062, 155461, 414935, 66735, 161680,
    358591, 316057, 428756, 358597, 330238, 99503, 351308, 173808, 342081, 247495, 23203, 76675,
    358634, 370968, 372327, 340733, 192648, 393211, 276136, 59652, 65979, 417654, 23332, 336498,
    23404, 343203, 23435, 231947, 358710, 353238, 375538, 37200, 47636, 221803, 354271, 76924,
    358729, 155861, 162710, 356374, 192906, 269292, 430024, 174132, 186273, 328708, 336649,
    219528, 412827, 417473, 369239, 386455, 189049, 156157, 207640, 260414, 156222, 60158, 290543,
    358851, 178674, 365198, 111081, 47706, 333140, 340293, 178714, 276628, 349730, 373806, 358864,
    229213, 339504, 267804, 9577, 358885, 350984, 232507, 77198, 427506, 121663, 284170, 329094,
    372097, 392429, 297786, 371011, 358896, 91633, 184983, 24593, 421491, 394063, 423551, 91729,
    238559, 187990, 225791, 356506, 24857, 91927, 376948, 423450, 301323, 297945]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1,
  0) c64c450 = m64c450 := by decide +kernel
private noncomputable def c64c900 : List Nat :=
  [53300, 377481, 302858, 371028, 319894, 368128, 42164, 258957, 382402, 302273, 297985, 433010,
    52010, 289773, 363582, 354595, 225986, 299940, 358949, 188038, 25378, 247622, 400840, 358981,
    314581, 185247, 404736, 359001, 359039, 391345, 185286, 359056, 216848, 92765, 269795, 141654,
    204702, 359097, 409594, 111785, 92881, 258134, 319968, 25707, 424737, 146755, 185503, 382866,
    289878, 334164, 308499, 351478, 416254, 320017, 366968, 301580, 157416, 298507, 356815,
    330990, 303573, 34171, 267593, 26074, 354373, 334445, 233323, 93331, 350218, 277611, 239311,
    205030, 279121, 319262, 93518, 63033, 148592, 247021, 175534, 63045, 239382, 356668, 372402,
    259059, 329546, 108260, 124395, 185639, 61513, 227744, 354949, 236038, 359337, 205316, 373534]
private theorem eq64c900 : m64c450 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1,
  1, 0) c64c900 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1, 0)
  ((c64c0 ++ c64c450) ++ c64c900) = m64 := (fastChain (fastChain eq64c0 eq64c450) eq64c900)
private noncomputable def c65 : List Nat :=
  [7, 48139, 66310, 9974, 103005, 63135, 157750, 93953, 43565, 38765, 10013, 166779, 193318,
    266328, 269859, 94252, 69860, 64470, 70212, 315976, 94163, 34416, 34528, 106964, 199197,
    272235, 456, 109173, 53442, 447, 260728, 502, 157822, 64526, 45346, 66348, 175719, 266539,
    53525, 161407, 94501, 177300, 125529, 298998, 103133, 291002, 115458, 199594, 291475, 138731,
    199516, 724, 104526, 10849, 10961, 37718, 150404, 139303, 68994, 136259, 63315, 49407, 282346,
    157959, 266444, 151001, 160802, 180267, 94204, 53662, 210878, 199579, 79505, 169224, 932,
    80351, 35847, 140108, 198159, 123251, 49721, 272173, 158917, 12060, 158201, 1429, 10959,
    64944, 150543, 180569, 70683, 168449, 80365, 28110, 49935, 12019, 293892, 11438, 71013, 12045,
    28423, 199553, 271513, 243587, 169169, 112519, 1265, 260946, 101092, 199778, 40550, 243692,
    66426, 54770, 81117, 340042, 280435, 35583, 384872, 2270, 109525, 195866, 273107, 248969,
    105690, 194241, 39838, 304665, 16349, 11124, 233647, 125699, 70599, 299019, 42984, 46259,
    46152, 255542, 148762, 81757, 81767, 299187, 2532, 243972, 35337, 187068, 12873, 82056, 64993,
    2250, 55656, 103648, 187605, 303161, 233653, 239691, 50677, 82539, 241066, 127644, 233772,
    179507, 365419, 144007, 55116, 310471, 365435, 200406, 15317, 321301, 372519, 218106, 132592,
    132703, 39822, 113540, 117324, 295003, 244189, 16216, 362196, 334926, 153575, 97220, 112903,
    79713, 96140, 61724, 107277, 293211, 147343, 266945, 72817, 229643, 193664, 81201, 185815,
    13664, 211774, 197630, 30871, 2759, 193593, 294258, 322339, 200200, 291553, 267022, 95808,
    64184, 293482, 140651, 256092, 218281, 153159, 153180, 123384, 281677, 83223, 355316, 360490,
    302626, 311618, 402658, 348684, 136840, 149200, 222981, 138815, 65485, 16818, 284878, 247133,
    54648, 243928, 4653, 325045, 198251, 200531, 55238, 51051, 131041, 4816, 411343, 179567,
    153329, 335417, 31581, 209342, 131188, 144282, 61969, 310284, 40420, 17295, 15893, 322377,
    136890, 55433, 206102, 201436, 281086, 163276, 3627, 132760, 102342, 193858, 356716, 327081,
    97240, 97291, 227001, 86462, 5761, 362567, 432749, 407002, 5886, 145201, 410830, 309420,
    274242, 19123, 405505, 148802, 218833, 380005, 295801, 351727, 213702, 213720, 150197, 320888,
    260321, 124082, 344802, 357580, 323270, 62596, 148358, 251497, 191460, 230840, 20395, 210068,
    413177, 419758, 177998, 32588, 229156, 263579, 371156, 269103, 270303, 357186, 291085, 197971,
    383892, 340585, 21214, 355064, 256894, 359381, 154475, 330486, 397644, 432404, 336137, 419318,
    21660, 378082, 183561, 363117, 378492, 347107, 231641, 336289, 58947, 293007, 343176, 364760,
    404462, 214898, 59200, 306787, 203358, 364801, 354542, 401460, 198019, 227434, 99368, 66719,
    176461, 429829, 23075, 420101, 394870, 76654, 342099, 243277, 326816, 353210, 334517, 240907,
    264540, 307141, 194929, 23461, 192856, 249188, 8986, 399998, 354905, 359469]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [93897, 69612, 34393, 195215, 127250, 157771, 69638, 67, 108336, 34366, 169402, 63977, 78912,
    515, 100706, 226449, 10335, 199410, 142051, 288, 49238, 28502, 279292, 103104, 175730, 189539,
    37593, 69936, 150317, 79810, 1051, 189552, 315594, 96344, 161387, 199387, 69876, 375, 193416,
    147240, 180470, 200926, 71554, 188477, 31742, 16249, 48512, 53944, 129531, 150798, 101209,
    163887, 68527, 28123, 125787, 80454, 266550, 272415, 150594, 220458, 148976, 81636, 127008,
    269980, 242003, 322543, 261316, 193663, 291637, 223184, 270794, 3998, 13002, 343390, 101414,
    237111, 73333, 143932, 153228, 96791, 218020, 4202, 65677, 327287, 109063, 44352, 84328,
    226991, 64416, 402036, 389217, 305982, 187843, 382087, 203041, 106385, 431502, 351253, 363278,
    399099, 51708]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [48103, 26593, 69612, 78912, 34393, 34366, 63977, 48124, 260650, 97, 226449, 53419, 169402,
    199410, 103071, 69936, 242103, 103104, 79810, 129703, 10335, 61676, 1051, 798, 27228, 123102,
    38944, 375, 331592, 139362, 104325, 193418, 28502, 299061, 150594, 425, 249494, 189539,
    125787, 44117, 229404, 320457, 338086, 169935, 188477, 16249, 27710, 1379, 39392, 1822, 68527,
    150758, 39563, 220458, 200774, 294161, 253738, 35590, 226802, 101414, 73333, 73408, 273091,
    130777, 112793, 124751, 262064, 84751, 177418, 15250, 5424, 36529, 190192, 326379, 84227,
    404065, 393545, 57292, 323191, 133864, 207203, 133991, 351253, 389656, 22810, 184216, 51708,
    353187, 203542, 240176, 284157, 216238]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [9964, 66867, 195215, 69650, 157771, 48815, 260650, 127250, 67, 48124, 63117, 69638, 154,
    301758, 27254, 37593, 288, 139062, 10335, 242103, 142051, 100706, 69958, 199225, 10268, 69876,
    109248, 39617, 161387, 94120, 10407, 34805, 28502, 310701, 208729, 303842, 239616, 79454,
    188156, 266622, 27854, 189501, 236431, 129718, 42723, 101209, 136438, 28123, 125787, 266550,
    142777, 798, 208791, 315594, 44117, 81636, 127008, 269980, 322543, 69416, 140237, 223184,
    313105, 30097, 344138, 295075, 193416, 150317, 150798, 1494, 140016, 195359, 68527, 80454,
    193530, 40636, 54247, 193663, 28610, 71231, 111412, 189165, 4080, 237111, 116866, 273065,
    4200, 162265, 15250, 85683, 132010, 17057, 50240, 152025, 348533, 65677, 290099, 55480,
    161620, 228113, 124569, 375405, 392280, 383101, 359724, 87066, 305982, 306006, 303379, 346880,
    327959, 58341, 179692, 58647, 203149, 184216, 356336]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [69612, 66867, 69650, 34393, 34366, 48124, 260654, 111818, 42614, 154, 10299, 68991, 293728,
    186648, 104325, 38944, 123102, 109248, 103104, 125491, 27653, 175730, 242103, 94120, 125510,
    199366, 10407, 94930, 166013, 150309, 208729, 798, 229033, 311060, 239616, 69876, 79604,
    28123, 39563, 45981, 150594, 229404, 35590, 249494, 1379, 1822, 112335, 150758, 1214, 142777,
    49144, 44117, 130133, 242003, 116202, 223184, 261153, 117432, 169933, 326379, 317731, 129718,
    53944, 42723, 150798, 61696, 97313, 28657, 28337, 1610, 95374, 63214, 272552, 236431, 46736,
    333730, 294161, 200850, 193530, 320457, 69416, 54247, 193663, 196525, 29555, 111412, 2748,
    360413, 101170, 2108, 189165, 226802, 50081, 262333, 226614, 341094, 73408, 348524, 124737,
    229948, 218020, 162265, 15250, 200422, 344138, 126292, 65677, 35763, 200655, 62490, 44336,
    295075, 131507, 50398, 375405, 226991, 392280, 235748, 427890, 415074, 133991, 305982, 306006,
    372772, 354046, 391496, 306373, 424889, 411468, 120460, 328624, 184216, 396198, 353187, 76837,
    203542, 424772, 284157, 216238]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [48103, 69612, 26593, 100618, 53382, 157750, 48124, 10013, 63135, 97, 93953, 260650, 38765,
    78912, 34366, 269859, 70212, 69860, 128564, 64508, 43600, 157822, 100671, 94326, 34705,
    103104, 100731, 27228, 26964, 10481, 78963, 53442, 10299, 126938, 123102, 298996, 34416,
    45346, 38944, 61676, 104325, 125510, 425, 169542, 175719, 315976, 94925, 127382, 291475,
    242103, 104265, 52737, 289977, 798, 150404, 125491, 199366, 138731, 199516, 107798, 166013,
    139903, 95170, 63991, 150594, 932, 136352, 210878, 64572, 293811, 37860, 217510, 27710, 46081,
    95617, 11704, 198159, 151001, 40550, 150551, 115458, 249494, 299061, 242860, 108801, 140109,
    101092, 161407, 35845, 1265, 103513, 49935, 112335, 63315, 272173, 28433, 2250, 67177, 293466,
    44025, 11124, 1610, 1822, 299023, 150758, 11438, 160802, 12045, 12060, 49144, 269989, 229404,
    320457, 35583, 103648, 117432, 218279, 181662, 39838, 362196, 50398, 124568, 70683, 80571,
    97313, 1379, 96140, 123251, 49723, 10959, 39563, 64389, 42984, 44117, 136961, 54770, 38192,
    69416, 360413, 339641, 267022, 177394, 226802, 233653, 169933, 158186, 239833, 50610, 163430,
    31214, 196601, 72360, 72410, 83481, 179507, 177418, 15250, 5424, 144007, 137326, 31742,
    132593, 326379, 370688, 16216, 102342, 337908, 42723, 158201, 61696, 80633, 168449, 1407,
    270036, 70815, 28370, 95374, 163887, 61724, 317749, 149115, 266684, 200774, 331684, 255542,
    46736, 147329, 112430, 294161, 200850, 189695, 272716, 3871, 236518, 384872, 317598, 151206,
    35590, 95808, 101414, 50081, 109544, 169213, 350472, 241129, 39790, 348623, 13332, 13364,
    217708, 81570, 72202, 294525, 40788, 341094, 186401, 236786, 153180, 102035, 82537, 83197,
    196617, 112759, 299278, 31258, 73408, 402658, 348524, 319379, 273091, 124751, 218020, 108425,
    294579, 181448, 162265, 54619, 278002, 284878, 36513, 4424, 316551, 339844, 117001, 46488,
    322022, 248046, 15893, 190274, 322377, 98310, 132636, 55433, 317731, 62490, 163276, 3627,
    131506, 304665, 51262, 228113, 123503, 68804, 327081, 112874, 112903, 327377, 423963, 414058,
    244533, 235748, 362567, 393545, 171688, 230256, 145059, 271733, 303358, 150197, 323191,
    357570, 133864, 429851, 133991, 359779, 191462, 419758, 227377, 22810, 120522, 99368, 76327,
    347342, 66719, 283949, 429829, 340259, 90311, 328624, 240905, 307141, 370105, 203542, 347590,
    400738, 60235, 293618, 106641, 207768, 264852, 193138, 333182, 321825, 340604, 284157, 216238,
    246492, 103984, 300192, 100175, 392487, 297972, 271237, 308198, 326481, 301439, 219971,
    298213, 359040, 204617, 92714, 141620, 205163, 205273, 375217, 175588, 122983, 413853, 157620]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [66310, 157734, 66910, 26642, 34393, 49508, 375, 63977, 100699, 103071, 129703, 180267, 193331,
    199410, 79203, 79505, 115455, 331592, 166779, 63166, 169402, 53419, 10409, 44586, 142109,
    35814, 293888, 125787, 100747, 79619, 68527, 79952, 139362, 104174, 148762, 226851, 14445,
    355316, 188477, 132703, 84225, 66348, 94732, 80538, 125699, 149032, 36067, 2327, 48324,
    253738, 45448, 180569, 109699, 338086, 291553, 64184, 4036, 247747, 142949, 299461, 228105,
    253542, 97699, 43145, 348684, 149200, 222981, 262064, 84751, 334466, 4677, 105690, 181062,
    380274, 126369, 244189, 16249, 351253, 363278, 22883, 51708, 264540, 192883, 339558, 249422,
    246982, 157466, 78713]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [9963, 66310, 157734, 26642, 34414, 34393, 49508, 375, 64489, 69675, 103071, 100699, 293728,
    43564, 129703, 303759, 180267, 331044, 115455, 331592, 281641, 69707, 43790, 44586, 94257,
    199410, 79203, 72781, 125787, 139362, 150643, 123052, 53419, 35814, 129531, 12302, 79619,
    39622, 129791, 142748, 317090, 226851, 97699, 14445, 152308, 85551, 84225, 63166, 66348,
    115790, 80538, 1541, 125699, 79952, 39025, 36067, 48324, 29492, 109699, 291553, 82989, 64184,
    4036, 247747, 142949, 228105, 101907, 82494, 170779, 247189, 188462, 244319, 222981, 255750,
    55871, 4677, 105690, 181062, 167619, 421467, 327697, 146178, 224291, 120460, 321007, 339196,
    22883, 173787, 155666, 192883, 371819, 25357, 249422, 292133, 157466]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [66310, 34393, 69650, 125529, 293728, 94120, 267994, 34528, 180267, 44586, 166779, 42614, 10407,
    100747, 199573, 79505, 331592, 229033, 311060, 221069, 109173, 123052, 142109, 615, 293888,
    132703, 66348, 724, 39306, 70817, 28110, 71013, 199778, 63214, 64944, 243692, 299187, 109525,
    40678, 226614, 355316, 222981, 126369, 45818, 12302, 260946, 125699, 1214, 28423, 199553,
    48324, 193530, 101170, 82056, 236540, 64184, 303165, 299461, 389010, 223655, 217982, 109799,
    53048, 348684, 249772, 149200, 147749, 248969, 230046, 4653, 105690, 281086, 39822, 44336,
    97240, 144585, 41421, 320888, 327697, 325085, 254120, 146178, 120460, 176461, 173787, 342077,
    184216, 342099, 359469, 302421, 249422, 298243, 122922]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [45156, 157734, 52703, 26642, 34414, 69650, 139343, 69675, 125529, 100699, 94132, 220096, 34528,
    303759, 293728, 94118, 267994, 103071, 142826, 44586, 34927, 123052, 63166, 53419, 49233,
    43790, 142109, 35814, 724, 27335, 79505, 615, 72781, 210951, 303860, 150643, 42614, 34661,
    63954, 39306, 1541, 71013, 129791, 28298, 250149, 152308, 355316, 126369, 85551, 69707,
    108359, 129531, 115790, 80538, 12302, 1214, 63214, 39025, 229033, 228322, 48324, 109699,
    151220, 247747, 142949, 259254, 310885, 284824, 97699, 109799, 244319, 107431, 249772, 4653,
    268391, 208964, 97240, 198802, 18863, 141298, 325085, 32368, 120460, 321007, 173787, 155785,
    307987, 409348, 326306, 298243, 122922, 229017]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [7, 267824, 66310, 9974, 103005, 34320, 48124, 63135, 48815, 69650, 10013, 260654, 166779,
    111818, 63117, 154, 266328, 42614, 10268, 44727, 10153, 109173, 27254, 100776, 107840, 157822,
    94252, 242103, 267994, 112108, 94120, 53442, 272235, 104080, 34801, 199366, 10849, 138731,
    208729, 189501, 235466, 125529, 79505, 228049, 125679, 188156, 319321, 79454, 70136, 112298,
    42742, 104493, 303843, 311060, 900, 932, 70797, 80168, 258395, 49407, 34927, 308862, 1407,
    49721, 293888, 311573, 298996, 129718, 53944, 70887, 321878, 195359, 150970, 115813, 160802,
    63214, 27854, 44587, 150309, 42723, 260946, 168449, 28110, 62110, 140108, 112335, 71013, 1704,
    1807, 260889, 28729, 28423, 79741, 193530, 239616, 61696, 35948, 1490, 28657, 140016, 123185,
    199778, 40550, 222178, 266606, 46152, 236431, 147343, 130133, 268522, 189695, 299187, 271513,
    107316, 81321, 13918, 109525, 248969, 313105, 338276, 309213, 308867, 80351, 150798, 1265,
    1089, 11438, 208245, 64389, 243692, 130279, 282407, 109619, 198652, 293211, 333730, 101698,
    12732, 69416, 81117, 116202, 378050, 35337, 28610, 226570, 113004, 209463, 54299, 303984,
    72873, 28922, 101170, 54366, 63346, 82056, 236540, 2108, 378813, 189165, 117432, 81416,
    116866, 82539, 83481, 124737, 15250, 144006, 310471, 190168, 30119, 372519, 344138, 108439,
    3326, 67539, 153329, 55981, 159480, 47011, 190452, 31581, 110256, 239906, 317731, 158389,
    95109, 95130, 71068, 35234, 46695, 12019, 79654, 1214, 46259, 44117, 196572, 188281, 126968,
    97391, 355295, 240484, 229643, 193663, 187068, 71231, 1992, 201016, 243643, 281499, 46818,
    115012, 64993, 151175, 294474, 290139, 35590, 13110, 95808, 166332, 178799, 303165, 233653,
    50081, 268587, 127849, 109799, 140651, 218229, 180900, 268647, 117644, 53048, 72410, 73408,
    348684, 195420, 55788, 136840, 72426, 108425, 195897, 85682, 166351, 322022, 151805, 325045,
    261655, 167516, 126292, 369582, 168640, 270583, 200571, 335417, 190230, 166399, 209661, 83743,
    300547, 41191, 50227, 17229, 268450, 15678, 15685, 152025, 320121, 189931, 4891, 209342,
    61969, 65677, 35763, 279415, 337900, 136890, 209701, 101499, 206102, 55480, 30436, 56519,
    357887, 226991, 392280, 18617, 320257, 5886, 427890, 421044, 359724, 247875, 201856, 357936,
    247356, 271034, 209876, 218872, 108531, 230548, 359999, 295801, 242540, 358075, 207118,
    354848, 357580, 372774, 303379, 21219, 306373, 32927, 419318, 260568, 306489, 21903, 340711,
    347107, 411468, 356106, 203149, 203201, 76118, 237866, 328420, 401460, 120460, 385773, 66719,
    430728, 176461, 429829, 184216, 396198, 342187, 59746, 8986, 345487, 347627, 259657, 33519,
    349620, 378232]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [48139, 9964, 43565, 195215, 56, 38765, 157771, 285429, 284593, 69638, 301758, 64526, 288,
    68994, 291475, 127250, 45346, 69958, 79154, 260728, 109248, 53662, 125787, 158917, 11101,
    310701, 94204, 291002, 42719, 115925, 838, 266515, 266663, 168425, 269980, 292460, 447,
    115507, 125699, 101092, 272163, 266546, 39617, 127008, 140237, 256105, 210878, 1610, 63287,
    198159, 193466, 80454, 36033, 12060, 71044, 64944, 266622, 208791, 116068, 180516, 38180,
    42994, 81215, 13665, 169677, 291553, 113081, 237111, 256064, 273065, 179507, 84831, 194226,
    194241, 17057, 382931, 151891, 50240, 29164, 137551, 322248, 362567, 171688, 145201, 405505,
    319679, 371156, 363117, 336289]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [48131, 43565, 93953, 38765, 34366, 104176, 64526, 52703, 94291, 199197, 269859, 129676, 45346,
    315976, 38944, 142777, 34587, 79604, 291473, 109445, 260728, 94930, 115458, 266539, 266663,
    150404, 125491, 447, 106964, 53662, 68995, 210878, 158917, 177300, 11207, 261153, 266444,
    125699, 279581, 108801, 95374, 101092, 272552, 242003, 320457, 72930, 365419, 326379, 97313,
    103513, 1379, 1610, 198159, 10959, 63315, 71037, 272173, 39563, 12045, 12060, 12258, 282733,
    193664, 196525, 81201, 111412, 151099, 2748, 291553, 169933, 226614, 348524, 179507, 194241,
    73912, 131041, 83798, 116528, 15893, 200655, 62490, 375405, 362567, 171688, 432749, 149594,
    213564, 19542, 269043, 371156, 20710, 391496, 88497, 321788, 179692, 333970, 318383, 423291,
    336289, 66688, 328624, 307141, 203542]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [93897, 93908, 48139, 9997, 43565, 9964, 69638, 301758, 56, 127250, 64526, 45346, 69958, 157771,
    288, 94291, 79154, 94097, 104176, 52703, 27724, 95665, 37534, 94047, 310701, 284593, 66320,
    168425, 45214, 112126, 293188, 115507, 115925, 269894, 188384, 266663, 388290, 285429, 125491,
    34587, 210878, 42719, 193466, 80454, 39617, 49655, 11101, 266622, 269980, 292460, 294136,
    140237, 243712, 187099, 255632, 113081, 54433, 302598, 237111, 294326, 83199, 131935, 382931,
    151891, 29164, 267731, 295411, 303375, 251415, 75001, 333970, 363117, 318383, 154831, 343176]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [48131, 9964, 9997, 34366, 285429, 284593, 64527, 104176, 43600, 94291, 37677, 52703, 95665,
    79154, 112126, 38944, 68995, 112155, 291473, 34587, 115488, 281592, 79604, 269892, 94047,
    38822, 447, 94930, 39306, 115458, 188384, 11101, 106964, 39617, 109445, 266531, 211515, 11207,
    52930, 157848, 45214, 125491, 66320, 10692, 27890, 103513, 39855, 279581, 71037, 272173,
    12050, 12258, 266663, 292460, 320457, 194226, 15708, 12302, 97313, 39534, 1389, 28179, 300569,
    198159, 193458, 163897, 63315, 71044, 12088, 187049, 294136, 29540, 196525, 282625, 151099,
    243712, 381623, 54433, 302598, 169933, 189351, 83199, 388290, 16675, 14478, 196217, 127128,
    73912, 151891, 190220, 301989, 83798, 116528, 15893, 29164, 137551, 200655, 62490, 213564,
    270674, 172205, 20710, 75001, 88497, 321788, 172728, 333970, 318383, 336289, 377700, 328624,
    353185]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80c0 : List Nat :=
  [267824, 100618, 53382, 48124, 63135, 69650, 48815, 260654, 93953, 166779, 34366, 94311, 154,
    43600, 42614, 252734, 52703, 125529, 447, 157822, 94120, 129676, 104176, 126938, 68247,
    106964, 267994, 125510, 242103, 10268, 94291, 100776, 64527, 34705, 94326, 53442, 38944,
    315976, 94437, 107840, 69720, 298996, 208, 44586, 272235, 34927, 78891, 409, 80603, 125491,
    94925, 109362, 272173, 45272, 166792, 123052, 79604, 52777, 348596, 235466, 108299, 199366,
    63991, 293869, 266531, 291473, 279853, 63712, 351559, 142109, 308886, 178763, 293839, 12050,
    104373, 248844, 311060, 210878, 94930, 266368, 37862, 12080, 208729, 109445, 42663, 79505,
    308862, 115458, 64572, 28110, 111855, 198159, 115809, 357210, 303843, 45818, 293466, 39306,
    266425, 46081, 242860, 70505, 10959, 11207, 49407, 308867, 42723, 12302, 103513, 1389, 124922,
    49721, 160802, 39563, 12045, 39025, 142777, 97313, 293888, 112335, 11438, 63315, 71013, 71037,
    63214, 266663, 272552, 242003, 340040, 261153, 243643, 2748, 338276, 348533, 615, 150798,
    1265, 69442, 1407, 321878, 279581, 28337, 128726, 180324, 140108, 70599, 1214, 104623, 222178,
    12258, 193513, 46152, 236431, 54770, 101698, 320457, 170715, 378050, 72930, 223234, 294303,
    81991, 2758, 35590, 81389, 95808, 109525, 226802, 294096, 226614, 83199, 83481, 124737,
    181448, 147749, 270583, 166399, 50227, 244275, 55408, 299061, 61696, 80571, 28657, 1610,
    108801, 70817, 95374, 123185, 46695, 101092, 61724, 80400, 260889, 28729, 28433, 64389,
    243692, 44117, 54189, 112430, 286901, 48324, 200850, 54798, 299187, 69416, 116202, 193663,
    196525, 35337, 28610, 12856, 282625, 101170, 54366, 63346, 82056, 294474, 290139, 151206,
    166332, 109544, 66449, 272808, 269612, 389010, 125242, 81549, 292507, 239833, 101938, 268587,
    168581, 217982, 248261, 109799, 218281, 196601, 82537, 355316, 212284, 167441, 73408, 96814,
    16675, 348524, 294783, 111932, 162265, 15250, 248969, 4424, 200422, 244088, 113268, 67539,
    17160, 153329, 159480, 151967, 31581, 15708, 162338, 4891, 105761, 65677, 83987, 244140,
    322377, 337900, 326379, 317731, 158205, 70815, 299023, 66426, 200774, 46736, 147329, 97391,
    357482, 294161, 136961, 169861, 193530, 185815, 71231, 45477, 67380, 81924, 54124, 151099,
    201016, 28922, 109681, 12957, 236518, 61898, 82959, 180030, 2250, 159132, 112458, 117432,
    303165, 169933, 250149, 142949, 350472, 286211, 13284, 50582, 36344, 217708, 127821, 233725,
    310885, 247189, 153180, 117625, 53048, 72360, 53067, 40213, 152382, 402658, 348684, 319379,
    116508, 72475, 229948, 108425, 255750, 116944, 18009, 278002, 67208, 85682, 117739, 36503,
    230046, 125916, 322022, 267073, 4519, 126292, 73912, 369560, 206671, 108439, 45566, 3327,
    267088, 300547, 132249, 148785, 301989, 83798, 139128, 178197, 15893, 85234, 241021, 35763,
    132482, 200615, 132593, 17479, 190556, 98310, 132636, 209701, 55480, 62490, 198802, 41421,
    390774, 56519, 5741, 235748, 362567, 171688, 320257, 247875, 106071, 247356, 287536, 251204,
    149594, 218872, 213564, 237671, 19542, 344570, 344598, 271733, 242540, 260321, 369775, 254120,
    357570, 245148, 291075, 301000, 224743, 293330, 391496, 388513, 88497, 21214, 306373, 424889,
    313773, 88747, 345160, 172728, 360252, 419318, 333970, 306521, 224879, 318383, 427424, 411468,
    418343, 356106, 336289, 22174, 120460, 409089, 66688, 430728, 176461, 173787, 429829, 359827,
    328624, 342069, 173824, 184216, 307141, 203542, 189009, 76979, 347590, 345487, 384701, 197140,
    379827]
private theorem eq80c0 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -3, 4) (1, 1, 0)
  c80c0 = m80c0 := by decide +kernel
private noncomputable def c80c450 : List Nat :=
  [432916, 289611, 38675, 260475, 293618, 106641, 179818, 396433, 401592, 91269, 427229, 321825,
    246492, 324519, 300192, 185080, 302421, 225761, 302432, 100175, 302460, 354276, 301439,
    359040, 298243, 366776, 287418, 258153, 290694, 93006, 395506]
private theorem eq80c450 : m80c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -3, 4) (1, 1,
  0) c80c450 = m80 := by decide +kernel
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -3, 4) (1, 1, 0)
  (c80c0 ++ c80c450) = m80 := (fastChain eq80c0 eq80c450)
private noncomputable def c81 : List Nat :=
  [48103, 7, 48131, 26593, 27254, 94132, 38765, 10013, 157750, 269859, 37677, 103104, 69675,
    138731, 151001, 109173, 70797, 61741, 40550, 1704, 107126, 303860, 161407, 1172, 210951,
    199778, 1021, 95617, 1807, 48841, 150404, 932, 178799, 239906, 217510, 95130, 96140, 158917,
    64944, 28423, 42984, 304166, 189165, 64184, 163430, 239691, 116866, 244319, 179507, 218020,
    365419, 5424, 144007, 137326, 30119, 190220, 61969, 206102, 295801, 114215, 325085, 237866,
    66719, 90237, 207768, 297560, 297626]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [69612, 48103, 26593, 97, 10013, 157750, 45156, 139343, 94132, 69675, 220096, 37677, 103112,
    425, 150594, 303759, 125196, 150551, 53419, 138731, 115488, 161407, 40550, 45298, 303860,
    34661, 217510, 107798, 188223, 210951, 64508, 63954, 272006, 1172, 196101, 95617, 151001,
    129791, 1021, 210765, 150404, 42984, 198558, 40678, 163430, 16558, 177418, 137326, 27228,
    70683, 44025, 11704, 1191, 28298, 932, 228322, 269989, 72202, 284824, 31214, 244319, 31258,
    43155, 273091, 179507, 54619, 5424, 144007, 268391, 30334, 179115, 206796, 239931, 145059,
    150197, 202484, 325085, 32368, 242982, 120522, 66719, 155785, 370105, 207768, 392487, 297972,
    409348, 314624]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [48103, 7, 48131, 34320, 66905, 27254, 63117, 10013, 284593, 157734, 44727, 94047, 37677, 69675,
    104080, 104203, 115488, 112155, 109173, 108740, 138731, 1172, 70797, 199778, 189501, 27155,
    188384, 40550, 48841, 45298, 27890, 63682, 210951, 48945, 95665, 163721, 136523, 292460,
    239906, 217510, 80351, 300569, 62110, 193458, 1704, 1807, 11101, 28423, 79583, 355295, 189165,
    54433, 116866, 244319, 43155, 179507, 30119, 325045, 194226, 190220, 116528, 179115, 299596,
    137722, 311253, 295801, 270674, 325085, 328420, 400733, 297112, 23526]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [48103, 26593, 157734, 27254, 93972, 45156, 43854, 94132, 139343, 69675, 94047, 108740, 34587,
    220096, 109173, 64508, 37677, 302467, 52625, 123075, 45837, 53419, 34661, 272129, 112155,
    188223, 1172, 48945, 107126, 125196, 34728, 11704, 95665, 235134, 142037, 217510, 27890,
    210951, 199778, 107257, 303759, 70683, 97305, 1191, 1693, 1704, 129791, 28298, 45298, 1021,
    210765, 303860, 150491, 142798, 112353, 124664, 320121, 206732, 239906, 272006, 39496, 28080,
    37885, 49606, 1807, 48841, 150404, 79583, 136523, 228322, 151220, 222048, 317615, 81594,
    161959, 189351, 112727, 16558, 43155, 211965, 273091, 179507, 190220, 83756, 116528, 30334,
    123828, 179115, 239931, 144690, 413748, 145059, 148157, 405847, 32368, 242982, 328420, 400733,
    257385, 23526, 155785, 384040, 430033, 221809, 392487, 252280, 297972, 156891, 78465, 314624]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,7,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,5,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,7,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,5,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,3,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,3,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,1,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,3,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,1,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,1,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,7,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,5,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,7,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,5,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,3,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,3,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,1,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,3,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,1,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,1,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,-1,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,-3,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,-1,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,-3,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-1,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,-5,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,-7,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,-5,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,-7,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-3,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-1,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-3,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-1,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-3,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-1,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-5,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-7,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-5,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-7,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-3,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,7,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,5,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,7,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,5,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,3,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,3,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,1,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,3,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,1,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,1,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,7,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,5,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,7,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,5,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,3,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,3,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,1,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,3,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,1,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,1,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-1,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-3,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-1,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-3,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-1,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-5,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-7,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-5,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-7,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-3,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-1,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-3,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-1,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-3,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-1,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-5,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-7,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-5,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-7,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-3,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (3,3,5) (0,0,1) (1,1,0) R07.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (3,3,5) (0,0,1) (1,1,0) R07.union 0 :=
  done0

end Sun273568.Quad.Geo8.R07.PosZ

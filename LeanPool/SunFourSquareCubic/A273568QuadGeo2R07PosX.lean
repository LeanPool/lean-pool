/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R07Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R07.PosX
/-- Packed bitset 0 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask0 : Nat := sunMask% [
  "bf9dff89bcbfc9bcbfabbeffa99cff89dcbf999dffc9bcbfe9fcbfaffdbff9fcffebbebfcfdcffefffff89",
  "9cbfffffff899cbffddcff8f8dff0004ff4124ffabfeffc545ff0004ff010cff88bcff40fcff0f25fff104",
  "fff084ff0084ff2405ff0404ff1555ffa41cffffa6ff4f044f600f4ff0244fffffff733f7f40044f400c4f",
  "c8acff42fcffcf076ff1044f48056f42045f64054f48044f55155fd00e4ff80c5f0f474f000e0fc8ae8fab",
  "afaf1f065f00f60f024e0f99bf9f40fe0f1f173ff1464f430f2f4f061f0f070f000f0f15173f880e0fff67",
  "7f2f16ffffffff6fa61fabaebf294e1f6c46df2c1e1fa8aebf6afe1f3fff3ff9065f79173f29061f2cf71f",
  "accf9f3d971fa80f9ff8061f2f34cf01040f4f240fabaeaf2b267f01240f000c0f8cac9f40fc4fff276ff1",
  "f44f51153f0f040f05058f0f044f15151f8f8c8ff81c1g109/8f8fef000faf402fafabafaf010fbf010fbf",
  "8c8faffaafbf44ffefff0feff32fff400faf402faf0c0faf2aafaf15bfff800feff00fbfcfcccf13ac0f43",
  "b4ffabaeaf838c1f13953f03ad4f9bfcffffffff0f852ff7845f43f4ff03940f8f8d8fffffff17951f8bfe",
  "0ff3f41ffff45f56f44f54f6fffffeef77fe7f54f44fffffffdcfcdf54fc4f5ff76ff5f44f54f46f54fc5f",
  "5ff56f54f45f55f55fdffd4ff4f4ff5f555f00041fc8ac9fabaebf45445f01f41f841c1fb9fd9f40fc1f8f",
  "8dbff1045f48043f00041f04079f00041f95959f911d3ff1041f8f8cdf01440f40a42febaeaf01041ff406",
  "0f041c0f8fac9f40fc0f0f052ff5846f4f242f00050f04150f00044f955f1f820c8ff23ebg109/0f044f08",
  "f6ff44240fabaeaf01241f080c0f040c2f88ac9f40fc0g13/44446f22262f04050f46544f15951f800c0ff",
  "c0c1f4f0f4f666f6f4f3f0febafbff10f1f400f0f402f0fffffff4fff0f5f0fffff0f4f400f2fd8af8ff62",
  "f6f404f1f551f1fc44ffff88f9f1f044f00040ff0240fabaeaf41041f02044f202c0f89ac9f44fc4f0f0f2",
  "ff10f4fffffff44455f048f0f00040f1f155ff00c0ff1151f8f044f82040fc0240fefaeafa1041f80040f8",
  "88c8ff8ac9fc0ff0f8f0d6ff1866fc1052f8c040ffffffff8ac8f97551f800c0ff80f1fcf444fd7555fd77",
  "55fffffffef667fe66f6fffffffcfecdfffffffcf456fff444ff7557fc6444fc6fd6fcf44cfffffffcf4c4",
  "ff6465f6f667f00040f40344fbbaeaf8f041f8a8c8f048c0fc8ac9f40fc2ffffffff11f5g13/8c8dcf1f0c",
  "0f555f5f802c0fffffff0f246f00248fffffffafaeff4d6f5f00348fffffff88ac9f40fc0f0ff5ffffffff",
  "f0242f98fc8f04a58f00340f95371ff02c0ff0241f1f54ff0054ffef76ffeffeff89dcfff155ff005cff88",
  "fcff76feff8f55fff555ff4055ff23f6ff0455ff0474ffbdddff805cfff154ffcf046fc424afc424ffffff",
  "ffc5f43fcf042fce8cafcdecbfe4fdfffffffff7266fd6042fc40c2fc4052fcff42fffffffcd8eeff6263f",
  "1f955f00040f48244fabaeaf51151f00040f111d1f88ec9f4ffc0f0f8d2ff5244f4f546f00042f04050f00",
  "0c0f1ff51fc5fc4ff0041f6ff66f55557f46f54fefffef55555f44444fffffffcfecdf46fd4f4f576ff545",
  "4f44446f4c444fffffff464f4f55555fc44c4ff6667f"]

/-- Packed bitset 1 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask1 : Nat := sunMask% [
  "9f9dff89bcbfc9bcbfabbeff899cff899cbf999dff89bcbfc9fcbf8ffdbff9bcffebbebfcfdcffefffff89",
  "9cbfffffff899cbffddcff8f8dff0004ff4124ffabfeff4545ff0004ff010cff88bcff40fcff0f25fff104",
  "fff004ff0004ff2405ff0004ff1515ffa01cffff26ff4f044f400f4ff0244fffffff733f7f40044f400c4f",
  "c8acff42fcff4f076ff1044f40056f42045f64054f40044f55155fd00e4ff0045f0f074f00060fc8ae8fab",
  "afaf1f061f00f60f020e0f99bf9f40fe0f1f173ff1064f430f2f0f061f0f070f000f0f15173f800e0fff67",
  "7f2f16ffffffff6f261fabaebf29061f6c465f281e1fa8aebf6afe1f3fff3ff9065f79173f29061f2cf71f",
  "a88f9f3d171fa80f1ff8061f0f344f01040f4f240fabaeaf23263f01240f000c0f88ac9f40fc0fff272ff1",
  "f44f51153f0f040f05050f0f040f15151f8f8c8ff0141g109/8f8fef000faf402fafabafaf010fbf010fbf",
  "888faffaafbf44ffefff0faff32fff400faf002faf040faf222faf153fbf800faff00fbfcfcccf13a40f43",
  "b4ffabaeaf03841f13953f03ad0f9bfcffffffff0f852ff3845f43f4ff03940f8f8d8fffffff17951f83fe",
  "0ff3f41ffff45f56f44f54f6fffffeef77f67f54f44fffffffdcfcdf54fc4f5ff76ff5f44f54f46f54f45f",
  "5ff56f54f45f55f55fdffd4ff4f4ff5f555f00041fc8ac9fabaebf45445f01f41f001c1f99fd9f40fc1f8f",
  "8dbff1045f40043f00041f04071f00041f15151f911d3ff1041f8f8cdf01040f40242fabaeaf01041ff006",
  "0f001c0f8fac9f40fc0f0f052ff1046f4f242f00050f04150f00040f151f1f820c0ff2363g109/0f044f00",
  "f6ff40240fabaeaf01241f00040f000c2f88ac9f40fc0g13/44446f22262f04050f46544f15151f800c0ff",
  "0041f4f0f4f666f6f4f3f0febafbff10f1f400f0f402f0fffffff4fff0f5f0fffff0f4f400f2fd8af8ff62",
  "f2f400f1f551f1fc44ffff88f9f1f044f00040ff0240fabaeaf01041f02040f002c0f89ac9f44fc4f0f0f2",
  "ff10f4fffffff44455f040f0f00040f1f151ff00c0ff1151f8f044f82040fc0240fabaeaf81041f80040f8",
  "00c0ff8ac9fc0ff0f8f052ff1066fc1052f80040ffffffff8ac8f97151f800c0ff00f1fcf444fd7555fd77",
  "55fffffffe7667fe66f6fffffffcfecdfffffffcf456ff7444ff7557fc6444fc6f56fcf444fffffffcf4c4",
  "ff6465f6f667f00040f40340fbbaeaf0f041f8a8c8f000c0f88ac9f40fc2ffffffff11f5g13/8c8d8f1f04",
  "0f555f5f802c0fffffff0f246f00240fffffffafaeff456f5f00340fffffff88ac9f40fc0f0ff5ffffffff",
  "f0242f98fc8f04250f00340f15371ff02c0ff0241f1f54ff0054ff6f76ffeffeff89dcfff155ff005cff88",
  "fcff72feff0f55fff555ff4055ff23f6ff0455ff0074ffbdddff805cfff154ffcf046fc4242fc424ffffff",
  "ffc5f43fcf042fce8cafcdacbfc4fdfffffffff7266fd6042fc4042fc4052fcff42fffffffcd8eaff6263f",
  "1f155f00040f40240fabaeaf11151f00040f111d1f88ac9f4ffc0f0f052ff1244f4f546f00042f04050f00",
  "040f1ff51fc5fc4ff0041f6ff66f55557f46f54fefffef55555f44444fffffffcfecdf46fd4f4f576ff545",
  "4f44446f44444fffffff464f4f55555fc44c4ff6667f"]

/-- Packed bitset 2 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask2 : Nat := sunMask% [
  "ffbfffffbdg10/bfffff9g18/dfffffdbffffdbg49/bg17/bfffffdffffffddfffffffffddfdfffffdg22/",
  "dffffdddg30/ef6eeg19/7ffcff4ffeffffddffffcfffffff7f7g14/e6f5f6cfdff4c4e6ffd5d5g13/2f6f",
  "ef3fbfffffffffbfbfaf3f3f7fffff7ffefe2fbfbfbffffebfff3f3g15/6f7fffafff6e6fffff3f7g33/bf",
  "ff3f7f3ffefefffefe7faeaeg32/3effffeeefffffbfbg339/efffffbg47/dg17/dfffffefbfffffffff9f",
  "9g19/dg15/effffe7g13/dcfcffdffeffffff7fffffff7ffdg14/5cfefffdfddg13/7fffffddccg14/7f6e",
  "fffffffffefeg11/eg21/e7g11/5fffffddg16/afffffcdg10/bfaffd4fdfff4fcfffffafffad9ffffdfff",
  "ffdbg14/e6ffffc1d8ffe6feffdff9g139/efffef6f6fffff7e6ffeffeg25/eeeeffff7f7f7f7f7feefeeg",
  "21/bfffffeg11/bfffffafbfffffefffffag11/bg21/efbg11/7fffbf7g19/afafffffffffefbfaf7f3fbf",
  "ff6fefffffbfafafbfefffffff3fbg19/afafafef6feg19/efffef8eg10/efffffbfffffffffcffffffffc",
  "ff9fcg27/8ffffffffdffeg43/eg53/efffffeg23/6ffeff6fecffffffffbfffafffffbffefeeffeff2fef",
  "ac9feffcbg25/acedcf7fee6ffdff5g13/3f3efffeg10/bfffffff7f5fff7cdfffffffdeecffdffdbffffd",
  "fffffffffeacffffffff5fad9fff7e7fff3fbg13/3ffeff8fdeg14/8ffeg38/eg11/2fffffff7fffffdg15",
  "/efeeefcdeeg14/edfe7fffec6fffffffcfecbg20/ecfffffcfffccddafdg29/7fbg11/bfbf7f3f3g13/ef",
  "eebfffffffffbfbfffffff6ffeffffffffeeffeg11/3g121/"]

/-- Packed bitset 3 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask3 : Nat := sunMask% [
  "ffffffffbg11/bfffffbg31/bg49/bg17/bfffffdg17/dg69/eg29/4fffffffdfffffcfffffff7f7g19/ef",
  "ffff5f6f6fffffdg13/afefefffbfffffffffbfbfafbfbg13/bfbfbfbfffffbfffbfbg15/efffffafffffe",
  "fffffbg35/bfff3f7f3g11/7fafag33/bfffffefefffffffbg339/efffffbg71/efbg47/eg19/dg41/5fff",
  "ffffffdg13/7g23/7f6g89/eg11/bfafffefffffffcfffffafffafbg11/bg15/6fffffbf8fff6fefffff9g",
  "237/eg11/bfffffafbfffffefffffbg11/bg21/eg13/7fffbf7g19/bfefffffffffefbfaf7f3fbfffffeff",
  "fffbfffafbfefffffffbfbg19/afafafef6feg25/bg11/eg15/cg11/9g29/8g11/eg133/7g15/bfffffbg1",
  "3/efffdfeg29/efffcfffffefffffdg13/3f3g15/bfffffff7f5g13/dfffffdfffbg27/bfffff7f7fff7g1",
  "5/3fffffbg17/8g61/7g21/efefffffeg15/efff7fffff6fffffffcg31/efffeg35/7g17/7f7f7g13/efeg",
  "49/7g121/"]

/-- Packed bitset 4 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask4 : Nat := sunMask% [
  "ffffffffbg11/bfffffbg31/bg49/bg17/bg60/dg136/af6fffffbfffffffffbfbfffbf3g10/eg36/6ffff",
  "faffffe7fffff3g35/bfffff7g10/eff7g37/bffffffeffffffbfbg339/efffffbg71/efbg73/dg35/dfff",
  "ffffffdg21/eg28/eg36/7g11/7g23/efffffeg16/defffff7g40/e6fffff7fdffe7ffffdffdg231/bffff",
  "feg11/bg19/bg11/bg21/eg13/7fffbf7g127/beg10/eg69/eg43/eg105/bg56/effcfffff6fffff7g13/b",
  "f7g15/bfffffff7fffff7g19/bg33/7f7fff3fbg13/bg23/8g41/eg11/afffffff7g21/efefefffeg15/ed",
  "ffffffff7g32/eg11/cffafdg31/bg11/bfffffbg31/bfffffffeg12/effeg133/"]

/-- Packed bitset 5 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask5 : Nat := sunMask% [
  "bf9fff9fbfffffffffbfffffffdfffffffbfbfffffdfbfbfffffffbfffbg13/dfdfffffffff9f9fbg15/df",
  "ff8fcfffffcfffffffffafffffcfefffafcfffafffffcfffffcg13/dfffffcfff8fcfffafffff9fdfffdfd",
  "g11/efff4f1f5f6f3g21/6fff5fffff7fcfafffcfffffdf3f7fff2fffff8fff4f4f5fefffdfff1f5f5f1f5",
  "fffffffff9fff8fdfdf8f9fffffffffafbfaf9fbfff8fff9fafffaf9fbf9fcfffaf9fbfbfffdfcfffffffc",
  "fdf9f8f9fcfcf9faf9f9fbg31/efffbfffffff6f6fffefff7fafafbg15/2f7fffbfffffefffbfffbfafefb",
  "f3fbf3fffffffff2fff6fffdf4fcfffffffffefffef6f6fff4f6f4fefffefffffffcfffffffef6fffffcg1",
  "3/cfcfcf6f6f6fdfdfdg121/ag17/afffafafffff2fffffafffafffffffefffeg19/7fffbfffffafafffaf",
  "3g17/efefff7fbfffffffffefffffefefff7fff3fffff7g15/ef3fffeg15/efefbg29/5fdg35/dffffffff",
  "fef5fff6fffff6fffffff5fffffdfffef5fff7fffff5g13/5f5fff6f2g11/bfff4f5fff4fffffeg11/efff",
  "ffefag21/cfffff4fffffdf9g11/0fff8f8fdf0g11/efbfafffafffff4f0fafff6f8fafdfcfffff0fff6ff",
  "f8fefffffff0f4fff8fdf8faf2f6f9fff1fffffffff3g219/4fff5f6fefffffffffefbfffff8fff4fcf4fe",
  "fffafffffffcfffafffffffff8f4fffffffdfffcfffffefffff3f5f9f1fffffffff8fff3fffff3f6ffffff",
  "fffafbfff6f3fff2f6fefbfffbfafafbfefffef2f2fafff2feg13/efafafef6fef3f3g11/3fff9f1f5f8f0",
  "fffffffffefbfafaf0fffaf4f2fafffafffff9fcfffbf8fff7fffaf6fff8fff8f4f0fffffffffaf8fff5g1",
  "1/0fffdfff5fdg17/efffffffff7fffffffeg11/dfff6fffffcfffffffcfff4fffffffdfffcg23/7f4g15/",
  "bfdfffffefffbfefffafcfff9fcfffag25/cfffcf5fff0f5fff5g13/6fefff6f7g15/4f6fff6f7ffffffff",
  "fcfefffcfffff4g13/efffdfffffcfefffcf7fdfff7g11/6fff1fdfff8fdg15/8fdfffffffffbfffff8g13",
  "/7fffffdfffffdfff2g11/2f7fffbfdg11/7fffcfcfffcfeg15/efffffefcf6fefffefcfefffeg15/6fffc",
  "fffffffffcfdg23/efffffffffdfcg15/dfbg15/9fffdfcfffefafafefffbfefffdfff9fdfffbfbg23/8ff",
  "f7fff7f5f5g15/df5g15/dfefdfdfffef5f7fffff4f4fffcfff5f4f4fffffff7fff6f5f5fdfffffffff6ff",
  "f"]

/-- Packed bitset 6 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask6 : Nat := sunMask% [
  "ffbfffffbg17/dg17/bg13/bg15/dg11/9fbg27/dfffffffffbfffffdg17/dfffffdg25/dg37/7g29/5fff",
  "ff7fdfffffcfffffff7f7g19/efffffffdg21/afffffff9fffffffffafbfaf9fbg13/bf9fbfbfdfffbfffb",
  "fbg15/dfbf9f9fefcf9fafff9g37/bg17/7fefbg23/bfffffefffbfffbfefefffffbf3fffffffff7g329/e",
  "fffffbg49/bg21/efbg67/dg41/dfffffffffdg13/7fffffffag11/bfff4f5g21/eg29/cfffffcfffffff9",
  "g11/7g23/bfafffafffffffcfffffeg33/6fffffdf9fffafefffff9fffffffff7g227/eg11/bfffff8ffff",
  "fff4fffffag11/bg35/bfff9f5g21/6fffffffffefbfff6f3fffffffefffffbfafbfbfefffffff3fbg19/e",
  "fafafefefefff3g17/7fffff4fffffffffefffffbf1fffffffeg11/9fffffbg15/8fffff4f8fffffffffef",
  "efff5g19/7g29/7fffffffeg33/4fffffffdfffeg41/bfdg17/cfff9fcg29/cfffcfdfffafffff7g13/7fe",
  "fffff7g15/7f6g41/eg11/eg11/7g11/7fff3fffffffdg15/8fdg41/dg23/dg11/7fffefefffffeg15/eff",
  "fffffff6fffffffcg25/cfffffffffcfdg35/cg15/dg17/dg13/bg11/dg43/7fff5g15/df5g21/dg19/cff",
  "fffff4g15/5fdfffffffff7fff"]

/-- Packed bitset 7 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask7 : Nat := sunMask% [
  "g26/dg15/dg29/dg13/dg29/dfffffffffefffffcg17/cg19/dfffffdg21/dfdg17/df5g35/7g15/7f7fff",
  "6fffffcg13/dfffdfdg21/dfdg13/efffffdfffffffffdfefffffdfffdg15/dfdfffffffcfffdfdfffdfef",
  "dfffffdg51/efff7feg19/6f7g19/efffff7fff7g31/efffff6f6g31/7g21/dfdfefffffdfdfdg139/efff",
  "ffeg11/eg35/7g37/eg21/efefffffff7g23/7fffeg49/dg37/dg11/5g17/dfffffdg15/dg15/7fffff7g1",
  "5/dg53/dg11/dg51/7fffff7g21/cg15/dg249/5g13/eg53/dfffdg13/5fff5g123/5fffff5fffffffffef",
  "ffffef7fffffff7feg17/dfff7fffef7fffffffdfff5g15/5g19/5g59/dg11/5g11/dg43/dg11/efffffcf",
  "ffdg31/dfffdg33/7g17/6g41/eg19/dfff7g39/cg47/6g11/eg25/dg31/7fffffffdg21/7fffdg47/dg15",
  "/dg17/dfffdg25/dg43/5g17/7g27/df7fffff6fffffffffdg19/5g15/"]

/-- Packed bitset 8 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask8 : Nat := sunMask% [
  "ffdfffdg19/dg15/dg43/dg29/cfffffffffefffffcfefffeg11/cfffffcg19/cfffffffffeg33/5g35/7f",
  "dfffffcfffffff7f7g27/dfffffdfdg17/dg13/efffffdfffffcfffdfffffffdfffdfcg27/dfcfffffeg45",
  "7/eg23/efffffff7g21/ef7g53/5fdg35/dg51/dg15/dfff6f6g15/4fffff5g17/eg29/cfffffeg19/7fff",
  "ffffffdg27/7fffff7fffffffdg29/dfdfdg11/5fffffffff7g223/5f6g11/eg11/4fff5g59/5g123/df5f",
  "cf4fffffffffefffffff6fffffff7g11/dfcfffffffff7fffffffffcfffffff5fffffffffefffff5g11/7f",
  "ffffff5fdg35/eg33/5g37/cg23/eg11/cfffdfcg29/cfffdg11/dg15/efffff7g15/7fefff7g37/eg11/e",
  "g11/7g11/7fffffffffdg17/cg85/efffcfeg15/efffffefff7fffffffcfffffeg19/cg45/dg17/dg17/df",
  "ffffcg65/dfdg33/dfffffdg27/dg15/dfdg13/"]

/-- Packed bitset 9 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask9 : Nat := sunMask% [
  "ffbfffffbg17/dfffffffbfffffffffbfbg11/bg27/dg17/dg111/4f9f5fff3g25/5fffff7fdfaffffffff",
  "fdf3f7g13/4f4fffffffdfff3f7fff3f7fffffffff9fff8fdg15/efffff9g11/afffff9fbfffffffffbg17",
  "/cfdfffbfffffefbfffffbg37/bfffffffff6fffefff7fafag23/bfffffffffbfffbfefffffffbf3ffffff",
  "fff2g327/efefffffbg15/efefffffffbg23/bg23/bg77/ef7g29/7g23/dfffffff3g15/5g31/bg27/5fff",
  "ffffbg11/bfffcf8g15/efbfafffffffff4f2fefff6fefag27/4f4g11/3f6fffffbfffffffff3g223/5g15",
  "/bfffffafffffcg19/ag35/3fff9f5fffffffffbg111/9f1fdfff1fffffffffefbfbfffffffff4fffag15/",
  "bf9g17/9f4g13/efff5g11/8fffffff5g29/7g23/7g29/eg41/bg11/bg11/dg35/dfffffag19/6fffffff7",
  "g15/4f6fffff7fffffffffdg11/5g13/efffdg11/cf7fffff7g11/6fff1fdfffffdg15/8fdfffffffffbg3",
  "1/dfff2g13/7fffffdg11/7g27/efffffffcf6fefffefcfeg23/cg11/dg23/eg11/dg15/dg17/9fffdffff",
  "fffffbg15/bfffffbg25/dfffffff7fff5g15/dfdg27/df7g11/cfffdf4f5g15/5fdfffffffff6fff"]

/-- Packed bitset 10 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask10 : Nat := sunMask% [
  "ffbffffdbg11/bffffddffffdffffffbffffdbffffdffffffffbg15/dg10/dg11/d9g117/cf5f4ff67g15/",
  "777ffff64f5ff6ef6fddefffceffffdf5f7ffffffffeefff564f5fecffcf5c4f6ff77f7g13/8fcffffc8ff",
  "fffffffafafff9fafffffffffaeffff9dbfffddffffbf9g15/dfcfffbf8fffaeafffffbfffff8fffffffff",
  "6f7g17/afbffffffffe6fffeeff7fafag23/3fff3fef3fbfffbfeeefffffbf3ffeafbg331/cfcffff7ag22",
  "/7ffffefafffdg13/9fffffffff4fffffdfdfffefcf9g17/bg11/dg37/dfffffdfffef5g11/5g15/ef5fff",
  "ffffffdg13/5fdf5ff50g11/afbf454ffff5ffffe6ff3ffdff9fccffbfdf9fbfffffff5e0fff5d5ffffd9f",
  "9f55ffbffd9f9ff51f3fffffffcf8fdff5g10/efafafc58fffff4f4fe6bf2fefaf9fccffff5fff3g13/544",
  "fffef9f8ffe2f6ff5ff1fff8g227/9f5fffeg11/afffff8ffffdcfcff7ff3g11/ag20/defcffffffff5ff3",
  "ff59f5ff5cg11/4feffeafffffffffefafaf651ffff66fefffbfbfadafbfecffef3f3fbg14/54fffac8faf",
  "ff4fefff1ffffc8g16/61fffffffffeg12/e5fcfaefffffebf9fffffafdg11/df1fff9f5g10/effeff75f9",
  "ff63fafffffffdfff5ff7g16/effffff7ff7fffffffeg15/7g13/dfffdffeffefefffeg21/7fffff1g13/b",
  "ffffffffeffefffffffffbf9ffcg29/cffcfff1f2ff77ffff73f2fffffff3f6ffff67fffffffffbfffff5f",
  "6ffff67fffffffff9fffbfffffbf1g12/e6fff9fff9fbfffff5f7ffff77f9ff6ff3fffffff1fdfffffdg15",
  "/8g11/bfffffdg23/cfdfff3fffffafffffff7fffffdg15/cfcf6fffeg15/e5ffffffef6fffffffcfefbg1",
  "9/decfffffffffecdfbg14/dcfefffffffbfffffffafffffffffafbfag11/efbfbfbfafefbfffffffffbfb",
  "fffffffefffffbeefafbg21/eg11/6ff75g15/d55g21/dfffefdf5f7ffffffffe4fffdccf4fffffffd6cff",
  "ffd5fdg13/"]

/-- Packed bitset 11 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask11 : Nat := sunMask% [
  "ffffffffbg11/bg37/bg265/afeffffeag15/bfag10/effffbfbg11/bg17/efffffbfffeeffffffbg35/bg",
  "10/eeffffeff7fafag33/bfffffeeffffffbfbg339/efffffbg73/bg79/7g53/7ffffffdeg15/5d6g10/eg",
  "28/5eeg15/dg48/dffffff7f7g39/7fffffffdfff7f7ffdff5g231/bfffffeg11/bfffffag13/3g11/bg21",
  "/efcg11/7fffbg23/efffffffffefffef7f7fffffffefffffffeg11/7g31/7feg26/eg10/eg24/eff9ffff",
  "fffdg33/eg43/eg91/bg13/bffffffffeffeg11/dg35/dfffff6g19/3f6fffff7fffffffffbfffffff7fff",
  "ff7g19/bf1g13/eg17/7fffff7f9g13/3g23/8g17/dg23/cg11/bfffffff7g21/efef6fffeg15/edffffff",
  "ef6fffffffcfefbg19/deeg10/dffbg33/bg11/bfag19/efefbfffffffffbfbfffffffeg45/7g51/7f7fff",
  "fffffeeffffeff6ffffffffeffffff7g15/"]

/-- Packed bitset 12 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask12 : Nat := sunMask% [
  "ffbfffffbg17/dg17/bg13/bg15/dg141/cfdfdg37/dfefffcfffffdg13/efffdfcfffefffdg25/8fdffff",
  "f9fffffffffefffff9fbg15/9fbfffdg23/dfdfffbfffffefbfffffbg37/bfffffffff6fffffff7fbfag23",
  "/3fffffffffbfffbfefffffffbf3g337/efefffffbg47/bfffffffff6g11/efefbg77/ef7g27/eg25/dfff",
  "ffff3g11/bfff5f7g29/bg23/bg11/bg15/df8g15/efafafff8fffff6f6fffff2fffafffcg23/dfcfffeff",
  "fafff3f6fffff3g231/df5g15/afffffafffffeg19/ag23/eg11/3fff9g33/efffffef7fffffffefffffbg",
  "11/efffffbg15/efffefefafff7fefff7g23/1fffffffffeg13/7g19/bfdg11/df7fff9fdg13/efff5g19/",
  "5g19/efffffffff7g23/7g51/7fffff1g13/bg21/bfdg35/cfff1f2fff7g15/3fffffff7fffffffffbffff",
  "f5f7fffff7g19/bf5g13/7fff9g13/7fffff7f9g13/1fdfffffdg15/8g41/dfffffbg19/dg39/efffffffe",
  "f6fffffffdfeg21/dfcfffffffffefdg35/bg33/bfeg11/bfffffffffefffffbfffffbg33/7g19/dfdg21/",
  "dfffffdf7g11/4fffdfcg17/5fdg13/"]

/-- Packed bitset 13 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask13 : Nat := sunMask% [
  "ffffffffbg11/bfffffdg17/bg13/bg159/7f7g29/5fffff7fdfffffcfffffff7f7g15/6f5fefffff7f6f7",
  "fff7f7g13/afffffffbfffffffffafbfffbfbg15/bfbg11/bg21/bfbfffefffffffbg37/bfffffffffefff",
  "ffff7fafag29/efffbfffffefefffffbfbg339/efffffbg71/efbg79/7g29/7fffffffffdg13/7g23/5f5g",
  "57/5fffffffdg35/bfafff8fffff4f4fffff2fffafdg11/7g15/6fffff9f8fff6f6fffff1g231/bfffffeg",
  "11/bfffffafffffdfcfffffbg11/bg35/7fff9g23/efffffffffefbfaf6f3fffff6fefffffbfafafbfefff",
  "ff3fffbg19/afafafff6fefff3g23/5fffffffffeg13/5g13/9fffffffdg19/5g13/efff5g19/7g19/efff",
  "ffffff7fffffffeg15/7g29/eg41/bg23/9g35/cfffff6g19/3f6fffff7fffffffffbfffffff6fffff7g19",
  "/bf1g13/eg15/7f7fffff7fbg13/3fffffffdg15/8g61/7fffffdg15/efefffffeg15/efffffffef6fffff",
  "ffcfeg23/cfffffffffefdg35/bg11/bg21/efeg11/bg55/6g21/7g29/7g11/efffffff6g15/7g15/"]

/-- Packed bitset 14 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask14 : Nat := sunMask% [
  "g20/bg17/bfffffbg13/bg265/ag23/bfbg10/effffbfbg33/bfffffeeffffffbg15/6f7g17/afbg14/eff",
  "7fbfag33/bfffbfeeffffffbfbg339/eg35/eg27/6g95/7g53/7fff7g21/7g13/7ffdffdfddg16/5g15/dg",
  "369/afffffag10/7ff7g11/bg20/defeffffffff7ff7ffdg18/6feg13/efffeg20/dg35/dg12/7g33/eg17",
  "/befffffeffbfffffbfdg30/effeg43/eg105/bg23/dffeg32/dfff7f6fff7g15/3g17/bfffff5f7g25/bf",
  "5g12/e7g25/9g13/3g23/8g17/dg89/eg17/dg23/deeg10/dg140/7g62/eg17/7g22/"]

/-- Packed bitset 15 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask15 : Nat := sunMask% [
  "ffc4ffcfc4cfefe66ffff44fcfcdffdff44fcff44fcfd44fcfcccffff55fefee6fffe76fcff5cfcfc44fcf",
  "ccefcfc44fcfccffcfc4ffffccef4f44ef6f666f4f546f4f45ffeff66fcff46fcf546fcfcfefff556f6f6e",
  "6fff446f6ff46f6f5f6fdfddff4f44efffeeefff65efffcc4fffffffeffeefffdccf6f6fffcff4ffcfff4f",
  "6f766fcfccefff676f6f66g14/4f444fffdddf4f44cfcfccdf4f5fcffff44fcff4cfeffe6feff44fcff5ff",
  "cffc4fcff45fdff55fcffecfffffffeff76fffff4fcff44fcff44fcffccfdff55feffccfcff44g111/444f",
  "4f44cf6f666f4f544f6f67ffcff4g14/cfcccfffe54f7f777fff446fcfffcf4f444fcfcccf4f44cfcfcccf",
  "6f666g111/ecef4f44ef6f6f6fcffcef5f75ffcff47fcffcef4f546fcfccefffc56f7f6e6fff577f4ff46f",
  "4f446fcfceef4ff46fcfccef4f446fffffff4f4fcfffffff4f5f4f5f6fffdfff5fffffffdfdg11/4f4f6f6",
  "f6fffffff4fffff4f4f4fcfcfcf4f5f4fcfcfcf4f4f5ffff44f4ff4cf6ff66ffffc4f4ff5ffdff55fcff45",
  "f4ff44fcffccffff54f6ff66ffff44f4ff4ffffffffdffddf4ff44fcffccf4ff54fff465f4f67df6ff67f6",
  "f767f4f47ffcff65ffffe5f4fd65fcfcedfff4f5fffffffffcedf4ff65f4f46dfefcedfcfcedfcfdfdfff4",
  "67fffffffdf46cf7f676f5f544g10/c4fdffc4fffffffdfccffff555f7f666fff555f7ff4ff5f445ffffff",
  "f7f454fdfcccf5f4f4fff6f4f4f44cf6f6f6f5f555g13/eff6cf4f544fffdddfff676fffffffff4c4f4ff4",
  "4f5f444fcfcfcfdfcccfdfdddf4f444fff7f5f7fffff7f7f7f7f5f7fff5fffffff5g15/dfffffdfdf7fff7",
  "fff5fdfffffff7f5fdfffdfdf7f7f5fffdfdf7f5f5fffff4f6fffcf6fff6f4g11/cfff4fcfffcf4fffcfcf",
  "ffdfffffff6fffffffffcfcfffcfcfff4fdfffdf6fff4fefffff4fff4ffff77f7f66efff777f4f5fff4fc5",
  "ffcff44fcff44f5f555fdfcccfff454f6f666g13/4fc64fcfffcf6f444fdfcccf4f4c5fff667fefeeffefe",
  "eff6f767f6ff7ffeff67feffeff6ff67fefeeffff677fff667fff667f6ff67fffffffefeeff6f66ffefeef",
  "f6f667fffcc4f4f4ecf6f6f6f4f5e4f4f4dffefff7fcffc6f6f7effcfdccfffcdcf6f6e6fff6e6f4ffc4f6",
  "ffe6fdffccf5f5d7fefeeeg10/4cfcffcdffff6ef4ffccf4ff5ffeff4cfeffccf4ff4cfcffccffff7ff7ff",
  "7ffffffdf4ff5cf4fffcfcffccfcfffcfcffcffdff4cfffe6ef4f54cfffffff5f564f4f45ffeffeeffff44",
  "fcf544fefcccfff45ff6ff6ffff444f5ff5ff4f44ffcfdccfff446fefeeef7f666ffff7ff4ff4ff6ff6ff5",
  "ffdffcff5ffffffffcff4fffff4ffcffefffff5ff6ff6fffff5ff4ff4ffffffffcfffff5ff4ffcffcff4ff",
  "4ffff656fcf45cfef676fffffffeff7ffeffdcfcff54fcf55cfcfcdcfff45cg10/55fdff74fffffffcffdc",
  "fffffffcfcdcfcf654fffcf4fcfc4ffefe66fffffffcfc7ffffffffcff44fdfd55fdfdddfffc54fefe66ff",
  "fc44fcff44fefe66fffeeefcfd46fcfeccfffc44fffcccfcfcfcfeffeefcffccfefeg15/cfdccfcfcdcfff",
  "ffffefeeefffcfcfdffddfcffdffeffeefdfdddfffffffcfeecf"]

/-- Packed bitset 16 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask16 : Nat := sunMask% [
  "11331ff113ff4d47ff084f3f2003fff0431f00031fa8ab9ff1239f600b1f080f9f000bff00031f999fdf00",
  "1f3f00933ff98fff11131g109/100314f31bff510b5e180f3654675ff22f3612031c98ab9cf10314500334",
  "3b23361003f6100314b9fbdff2333632337ffd8f9c989b9c8f9b9cfd9bffffffffcddfee8cfbdffc9b9cae",
  "fbaeddbf9dfd9b9dccdb8cfeffeeffffff8f9f8cbdfbdfaebbae8c9b8fff9f8c9e9bdc2a2b36fb33ffebaf",
  "aefaff26g12/2e2326afabfefb2326ffffff2b23263b33f73bb337bbbbbf2a33a76ab32ffbafae3a233754",
  "fbf4ffffff51fb06dc0f267a0b2ff80b44500b0cdfab8cf11b0c722f26f80b04g13/99b9f501b04501b0ff",
  "98f8c501b14c01314f113ffffffffea2f36c0038ff11315e22726cfabccf10304d0f304c8032dc003ffc00",
  "3f4d99f9fc01304e0131ff98f8dd0435f6fffbcf9f3ff61f38faaffaea0f3fff0fff428f3c4feffcff3f7a",
  "664f7c52af38feff7f430f384fdffff20f3a430f38ffbff8cf0f39422ab36f3b3ff7bb337faaf2fababeff",
  "3f33722a336aaafaef3af2663a326aaa32622a3f622a326bbbbbf22b326fffffffbafae32b336100394f11",
  "3ff511b86ffffff10fbaff0f394540384d8abfefb23e7580384180384f113f5100384999bbf3233aef013c",
  "ff98f8cfffffff57f55f73fff5f3f975d3f37d57f5ff53f157fff15fdbf9df73f15ffbfbf5d3ff555bffdf",
  "fffffddbf9f55ff95ddbf9ffdbf9d55bf15454775f1f7ff410727480f2700872ff8072500176789afedf98",
  "fafc8ffaf080725ffffff0c07259fffbfff172500173ff98fad3f0735591b55f993ff4f03460f0f66f9034",
  "fffffff2a2376eabbeefb23674827440803440803ff2af3e6d99fdf19f37519135ff99fcc380354644754f",
  "11bff652f06684f2764474ff88b8c600b8ce8ab8cf513356003046803047113f5610304f99b9f60130f601",
  "30ff98f8e7003145f5f55f333ff410306080ff6fffffff003f44447448fab8cf11304511315080304fffff",
  "fccffcf99fb9ff3f337001f0ffdcf8cf08b1481431cf353fff14b06884ff6c0430ff0f70488431488eb8cf",
  "16304d04304a8434488fbfc804ff49ffb9f80530488532ff9cffcffffffb2233ff337ffe32337aa2f27fff",
  "ffff22327a2232ffeefeff32b27e23327aaa327f667f7b22367bfbbbfe2b36fa2332ffbafafbaabbff4575",
  "4f5f7ff454746fc4f6644474ff4cf44ffffffccefccffffff44474c5d57554547f444cf44fddfdf4f57c45",
  "f575ffdcfcd544f5402231ff713ff43030f9a0f2fcafbcffeabaf46474f8aabcff3030f4203fffffffff24",
  "3ff83031f9b9f9f121f0f6677fffb8f8f1f0b9f23fb3ef15bff414b06084f27004b0ff44f0688fbfc99ffb",
  "df95f15404b05ffffff644ff410cb8cffffbf4f5fc4015b0ff9dfae106bf400431ff153ffffffff4d4f7e0",
  "04b0ff0f30c3f531d9aeb8cf1430c4243fc0acf0c99dbfd00f30cd9db9f20570c88fb8ffffffff1771d444",
  "7f5fddfff454767ffffff4447fffccfef444765ccefedf5476544476f4c5765cccffdffffffdddfff64576",
  "54f5ffffdcfef5447fd888b9cf99fffc98b8e888fae88ff8ff98b8c888b8c88af8ffb8b8ccf8b8c8c8b8c8",
  "88bfc889b8c9bfb9fffffffc89b8ff98f8c99db9d322376f333ff552356181f7690135ff89bdc100354f8a",
  "bfcff43d65513d5180f7ff003ff190354bbbbff121354f013dff98fdc3e2377"]

/-- Packed bitset 17 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask17 : Nat := sunMask% [
  "11131ff113ff4547ff080f3f0003fff0031f00031f88ab9ff1031f40031f080f1f0003ff00031f999b9f00",
  "1f3f00133ff98fff11131g109/100314f113ff510316180f3654475ff22f3610031498ab9cf10314500314",
  "3b23361003f610031499fb9ff2333632333ff98f9c989b9c8f9b9cfd9bffffffffcddfee8cfb9ffc9b9cae",
  "fbae9dbf9dfd9b9dcc9b8cfeffeeffffff8f9b8c9dfb9faebbae8c9b8fff9f8c9c9b9c2a2336fb33ffebaf",
  "aefaff26g12/2a2326afabfefb2326ffffff2b23263b33f73b3337bbbbbf2a33272a332ffbafae3a233750",
  "fbf4ffffff51fb06580f26500b0ff00b04500b04dfab8cf11b04722b26f80b04g12/d99b9f501b04501b0f",
  "f98f8c501b14c01314f113ffffffffea2f36c0030ff11315e22326cfab8cf10304d0f304c80325c003ffc0",
  "03f4d99b9fc01304c0131ff98f8dd0031f2fff94f1f3ff61f38fa8ffae20f3fff0fff420f384fcffcff3f3",
  "a664f7c528f38f6ff7f430f384fdffff20f3a430f38ff9ff8cf0f39422a336f3b3ff73b337faaf2fababaf",
  "f3f33722a336aaafaef3af2663a3262aa32622a3f622a326bbbbbf22b326fffffffbafae32b336100394f1",
  "13ff511386ffffff10f38ff0f39410038498abfef323a7500384180384f113f5100384999bbf3233a6f013",
  "8ff98f8cfffffff57f55f53fff5f3f175d3f37557f5ff53f155fff15ddbf9df53f15ffbfbf5d3ff5553ff5",
  "ffffffddbf9f55ff15ddbf9ffdbf9d553f15454775f1f7ff410727080f2700072ff0072500172789afadf9",
  "8fafc8ffaf080725ffffff0007259fffbfff172500173ff98fad1f0735191355f913ff4f03460f0f66f903",
  "4fffffff2a2376aabbeefb23674803440803440803ff2af366999bdf19f37519135ff99fcc180354644754",
  "f113ff610f06680f2764474ff88b8c600304e8ab8cf113156003046803047113f5610304f99b9f60130f60",
  "130ff98f8e7003145f5f55f113ff410306080ff6fffffff003f44447448fab8cf11304511315080304ffff",
  "ffccffcf99fb9ff3f337001f0ff98f8cf00314814314f153fff14306884ff680430ff0f30480431488eb8c",
  "f14304d0430488430488fbfc804ff499fb9f80530480532ff9cffcffffffb2233ff333ffe32337aa2f27ff",
  "fffff22327a22327feefeff32327e23327aa2327f667f7b22327bfbbbfa23327a2332ffbafafbaabbff457",
  "54f5f7ff454746fc4f6644474ff44744ffffffccefccffffff4447445d57554547f4444744fddfdf4f5744",
  "5f575ffdcfcd544f5402031ff313ff43030f1a0f2f8afb8ffaabaf46474f8aab8ff3030f4203fffffffff2",
  "03ff03031f9b9f9f121f0f6677fffb8f8f1f031f23fb36f15bff414b06084f27004b0ff04b0688fbfc99ff",
  "9df15b15404b05ffffff444ff4104b04bffbbf4f5f44015b0ff9dfae104bf400431ff153ffffffff4d4f7e",
  "00430ff0f30c1f531d98eb8cf1430c4043fc084f0c99dbfd00f30c99db9f00530c88fb8ffffffff1531d44",
  "47f5fddfff454767ffffff4447fffccfef444765ccefedf5476544476f4c5765cccffdffffffdddfff4457",
  "654f5ffffdcfef544775888b9cf99bffc98b8e888fae88ff8ff98b8c888b8c88ab8ff98b8ccf8b8c888b8c",
  "888bfc889b8c99fb9fffffff889b8ff98f8c999b9d322376f333ff510356181f7610135ff89bdc100354f8",
  "abfcff0356511355180f7ff003ff110354bbbbff101354f0135ff98fdc322377"]

/-- Packed bitset 18 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask18 : Nat := sunMask% [
  "ffbfbg14/bffffffdffff9ffbff99fbff9bbfffffbffff9fbffffffff9fbfffb9fbffffffffdg17/99bg11",
  "0/dfcg21/dffffffbafbf9b9bff99afbefffffedf9bbfffffffd98bff9f8ffeb9fbfffbbfbebbbg10/99bf",
  "e8f9ffcg17/e9ffbfffe9fffaefbfefdbffdfffffdfffffdg12/df9ffdbffbffaebffe9dbg11/9bfe2f3ff",
  "eg13/bffaeg12/ee7766fffffffffbaeg12/3b3bffbbffbfbbfbbfeeffef7fbf3ffffffffe67ff7ffffdg1",
  "4/bfbfff3bfff91f7fffffffdffbbdffffbdff3f37g19/99bbfff3f35d99fbffffffff1fbf7cfff7cg12/e",
  "feffecf23g14/dfabfdfffffcdff37fffffffcaf3ffc8affcf9bfffe8bfecg13/46g113/effeg20/bffff3",
  "ffbfe7eff6fbfffeffffffffbfb7ffffff6beffffffffefbg27/6ff7g41/effeffffef7f77f7ffffffff77",
  "ffffeffeffffffff7ffeg22/7g15/bfbfdf7ffff5ffffffff35fdffbdffffbfffbfbfffffff5dbg11/bfbf",
  "f7ffbfddbfbffffffff5bfff5f5f7g15/bfbf1f9fffff1f3fb51f7f9dbg27/9d9fffbfffbfff3f7f9d1f3g",
  "229/5fdf7dg12/abaffefffffff187ffc5f774dfeffcffffbg19/ddffeffffffff3ff37199g10/99ffebf4",
  "7bcg12/ebffffff53fff0ffeffb73b7fcfffcffffffffdfbdg13/8cfffbffbbfff5fe4bf5fbg31/abffbff",
  "ffffff6f7ffa2f7fffefffffffbaffff3g11/7ffbg11/e6ffeffbffbffffffffafbffffff7dg21/7fff4ff",
  "6g12/efffffffff77g10/7fffffffffdffffffffefffff7ffffffff6ffffff37g16/bfbffffbfffebfafff",
  "fffffbbbfffffbg21/bbfbfffffffff1f2fff7g15/2fff3g13/bbffbfcf5ffff64g19/bf5f5bffffffff6e",
  "7fff9adfbfffffffefdfff1b7fbffffffff26bff1fff3g19/8fdfffffffffbfff3dg10/aedfdfffffffff9",
  "fdfffafffacffffbfafff3effffbfffffffff7g27/efc7fffcefefc6c76fdffffdfffffdg12/cecg10/ddf",
  "ffefff75g13/6e7g112/6f7eg18/dfdfffffffffdccffcg11/e5f5ffdfffffffc4fffddcffdfffffff7dff",
  "cfd5g10/e6fff"]

/-- Packed bitset 19 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask19 : Nat := sunMask% [
  "ffffbg14/bg17/bffbffbg14/bffffffffbg256/affffdg18/bg11/aefffffffffdfffffdg24/bfffffaef",
  "ffffdg16/2g18/bffbg13/eeff7g26/bg10/bbffbfeeffffffffbg125/7g42/dfffffdffff7g20/9ffffff",
  "fffdg162/effff7fbg22/6bg92/ef7g57/7g17/bg17/37fdffbfffffbfffffbfffffff7g15/bfffffbffdf",
  "fbg341/7dg31/7ff7g11/bg35/37f9g20/bdg12/ebg17/bffb7fdg14/bg19/bfffbg43/ebg16/aafffffef",
  "fffffffag32/effeffbg20/7dg52/7g71/bg65/2g19/6g23/eg27/bg31/effffffbffbg13/3g23/ag15/7g",
  "91/eg22/dg19/eg11/dfffffffff5g130/7g32/eg29/eg21/dfdg16/"]

/-- Packed bitset 20 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask20 : Nat := sunMask% [
  "g26/dg11/dffffdg12/dg10/dg17/dg17/ddg145/bfbg10/efffffeffffbg19/bfffffffffbebg16/eaf9f",
  "fdg18/bffffffedfffaefffffdfffffffffdg24/bfffffaeg18/9fffafbffeg30/ee7g13/bg13/7b7fffff",
  "ffffbfffbfeeffff7fbfbffffffffeefff7g21/bffffffff95f7g17/bfff7f3g20/dffffffff3g14/bffff",
  "effffeg12/efeffeef2g17/effdfffffcg13/bg11/dbfffedbfedg13/46g142/3ffffe7effffffffefffff",
  "fffbff7ffffff7beg38/7ff7g49/ef7f7ff7ffffffff7g17/7g25/7g15/bfffff7g13/3ffdfffdffffbfff",
  "bfbffffffffdbg11/bfbff7ffbfffbfbffffffff5g328/7fff7g13/abag10/9ag19/bg35/3f3g12/bbffff",
  "ffffcg13/bffffff7ffff2fffffbfffffdfffcffffffffdfbg23/bfff5ffcff7fbg35/bffffffffeg11/ef",
  "fffffffag31/efffefffffbffffffffaffffffff7dg25/4ff6g12/eg10/7g20/dg14/7ffffffff6ffffff3",
  "g19/bffffffffeffag51/9fafff7g19/7g26/65g23/5g29/dg16/66fff3g23/bg15/3g11/ag29/bfbfff7g",
  "15/7g34/cefffe6cf6ffffffdfffffdg12/eecg15/efff7dg13/6eg137/dg27/7g34/cff7g10/e6fff"]

/-- Packed bitset 21 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask21 : Nat := sunMask% [
  "ffbg23/dffffbffbffbbfbffbbg11/bfbffffffffbffffffdg29/dg111/dfdg29/bfffffbfffdfafffffff",
  "ffdfbg11/afffdfdg11/bfffffbg11/9fff8fdffdg18/9ffffffeffffaefffffdfffdfffffdfffffdg12/d",
  "fdfffbfffffaebfff9dbg15/2f3g33/eeg29/b3fffffffffbfffbfeeffff7fbfbffffffffe6g111/dfff7g",
  "19/df3g15/dfbffdfffffdffff7g13/ddfffffdbffff9fffdg13/57g142/3ffbfe7fffffbg12/bffffffff",
  "f6bg39/7g52/ef7ffff7g52/7g15/bfbfff7ffff5ffffffff3ffdfffdffffbfffbfbfffffffdfbg11/bfbf",
  "f7ffbfddbfbffffffff5ffffdfdg17/bfbfdf9fffff1f3ff7bf7fdfbg27/dfdg11/3f7fdfffbg231/df7dg",
  "13/bag10/d8g19/bg20/dffeffffffff3ff37f99g10/9bffffffffdg12/ebffffff5ffff2ffeffbffbffdf",
  "ffdg10/bg14/ddfffffffbfff5fe5bf5g33/efffbffffffff6g11/effffffffag19/bg12/effeg14/affff",
  "ffff7dg25/6ff7g23/7g44/6ffffff7g19/bffffffffebfbg38/bffbfffffffff1fafff7g47/7g19/bfff7",
  "g10/e7ffffaffbg14/b7fbffffffff66fff1fff7g19/8fdfffffffffbfff7g13/dg17/ag31/7g27/efefff",
  "ffefefffffffdffffdg18/decg15/effff5g13/eeg135/dfdg27/5f7ffdffffffff5g20/dfd5g11/6fff"]

/-- Packed bitset 22 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask22 : Nat := sunMask% [
  "g324/affffcg17/ebg11/aefffffffffdfffffdg24/bfffffaefffeg18/affffeg30/eeg44/bfeeffff7ff",
  "fbg13/7ffffdg16/bg29/bdffff3g29/7g19/effffcg12/effffeeg22/dfffffcg13/eg11/dffffefffedg",
  "162/eg10/eg18/7bg92/ef7g34/eg22/7g35/3ffdffffffffbfffffbg23/bg11/bg341/7g47/bg35/3g24/",
  "cg13/bg17/bfffffcfffcg10/bg23/bg11/bg32/bg23/effffffffag31/e7ffeg23/7dg52/7g20/dg14/7g",
  "35/bg65/ag38/bffbg29/bg41/bg13/3g23/bg15/3g11/bg29/bfffff7eg55/7ff7ffffffdfffffdg12/ee",
  "g11/dffffffff7dg180/7g34/dg18/"]

/-- Packed bitset 23 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask23 : Nat := sunMask% [
  "7b33g14/7f7fff7f77ffffff3ffb3f3fffffffff7fff7bfb7f7b3ffffbbbfffbf7ffffbfffffbf3g145/3f",
  "ffbf7ff77g18/efff337fffb3f7ff377ffffff3ffbf7bffbfffff7be3ff77g13/afbbg20/aeg10/aeg34/b",
  "fbfffbffbffaebbg14/bebffffaag14/eg19/e3fafffffffff73b7fffffffbabeffbfbg10/bbfffe77ffff",
  "bfbg26/3fbf7ffffbf7b7fffff7b77f3ff3g13/73ff3g26/7fb3g13/7b7f77e6f7feg12/ee6ff6f777ffff",
  "7ff7ffffffffeffeff77fffffff7ee6g10/7f7ffffffffefffffff77fffffffff667ff7ffffeffffff6fff",
  "efafffaeeg11/bfffffffffeffffff7fffff7efffefffffff3ffff7ffffffbfffaeffffag14/bbb7ffffff",
  "f7bb33ffbafbfabbffffffb3ff3bf3ffefffeffff3ff3fb7ffeabfefbabfff3bfffbfbbffa6b33eg12/33b",
  "77f3333ffffffff733baefffffff2ffbffffffffebfafffffffff73ff7fffff7aa3e6fffffff333f7fffff",
  "fb633aeffffeg14/77f7fffffff7g12/7ff7fff7ff7ffff7fffffffff7f77ffffff7f7ff7g36/77ff77g11",
  "1/bg10/ebefafeg15/afefffffffeffffbffffffffefebefffebffbg11/bffbffbg11/bfefff666fffffff",
  "ffe72ff77a6fff666fffffaffffaaffffeefffffffff7fffff6e6ff7fbbffff73ff7ffbfffe6bfff7f3fff",
  "ffffff766ff77fff7fffffff6f2f273f3ff7ffffffffag11/efefff773fffffffff6f77g12/bffffffff73",
  "g15/bffffff7g12/26fffff6fff73fffff27g10/effff737ffffbffff776fffbg17/32effff2g25/eff3ff",
  "faffag10/bfffffffffeffeffffb3ffbfbbfeff36fffffffb3ffffbffbffeff76fbff72g14/6ff7effffff",
  "f7f777ffffffffe77fffef67fffffffeefeefffffff7ff7fffffffffeg19/effff77ffffffff6ff77f3g10",
  "/ebafffbfbfbfeaffffffffbfe66feffeffeg25/b337ffffffffbeffafff77ffffffffbf2ffff7ff7effff",
  "ffff6ff6fefff7ffffffff6ff7g53/eff7g10/66ff726e7g14/6f6ffe377f3ffffb2fff7f3fffffffff733",
  "g16/bff37fbfffffbfffff77g14/7777f6667ffffffff77677g15/efffee6f6fffffffff7ff777ffffeeff",
  "effeeg15/eeffef7f7g10/eeg124/76bff3a7fffb27ffffffbg10/efffff7fff77fbfffa6g15/bffbffbff",
  "bfeff7g10/e6fff"]

/-- Packed bitset 24 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask24 : Nat := sunMask% [
  "g238/bg24/effffbffffbg20/bffbfffffffebg20/bg32/aeg40/bffbffaeg24/eg14/eg19/effeg11/bg1",
  "1/eg20/effffffffbg26/bfbffffffbffbfffffffbfffbffbg269/bg60/eg17/efbeg15/effffeg21/bg12",
  "/eeg22/eg10/bg12/eeg18/bffffeg248/ebefag27/effffbg16/ebg20/bg11/bfefffffefffffffffefef",
  "ffffefffffefffffeg11/eg39/eg19/eg15/efffeg15/eg11/eg80/efffffeg10/bg17/bg36/effffbg32/",
  "bg13/bfffffffffeffeffffbbg11/eg13/bffbffefffffffffag143/bffeffffffffbffefffffeffeg93/e",
  "g71/eg21/efeg13/eg87/eg17/efffeeefeg26/eeg15/eeg18/eg136/eg35/eg27/eg14/efff"]

/-- Packed bitset 25 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask25 : Nat := sunMask% [
  "993ffff9g10/bfffbffd5ffffb5f3f991f3fbfbfbff9ffffff3f3f99fffff91fffdb3f3fbfbffff91f3g13",
  "/dd5g111/1f8f7cff1fffdfeffebfag11/bfbf1f1f3e9fafbeffffbddf3f353f2f77ff0ff61f1ff5bfffff",
  "ff3f363f3f7fffffffff9ffd8fdffdg12/efffef9ffffffc9fbdaeffbffdbfbffdffbddfffbdfeffefffff",
  "ff8f9fadbdffffaebfaf8f9faffffffffe9ffd6f2fffffffffebafbefffff6g12/6e7ff6afaffefbffbfff",
  "ffffabaffffb7ff7ffffffbfbfbf6e7ff76fbfbfffffff3a2fff77fffcffffff51ff2fffffb67a6ffff86f",
  "65f5ff2fdfffacffffffff7f37g19/ddfbf7fff26g12/d8fffdc5ff7ef55fffffffffefeff6c44fffff5ff",
  "7e67f66dfefecfdffeddfff77ceffffffdfffc47ff7dddfffedffedef7f7fffffffd44fffeffffeffffff6",
  "1ffafabffaea1fffff0fff728ffeg11/effffff72effeffffff631ffb7fdffffb8ffaeffffeffffffff0ff",
  "ff67ef7ff3bfff7bbf37ffefffefeffff3ff37ebbffeebaffeg10/37efeffefbfffff3ff37ffffbg19/73b",
  "ff7111ffff11fff513fffffffffbag16/dfaffefbffef5f7ff7188feff91ff7d45ff79f9fbf323fbeff1fe",
  "g14/57f7ff73g15/d5fffff57ff57fff37fdbffdffffbfffbfbf5f7ff5fdbffdffffffdfbfbf75ffb5dfbf",
  "bfffffff55fffd474f7df3ffff432ff7ffffff028fffff0f25821f678bafedfbg10/2a0f65ffffff0e1f6d",
  "9fffffff3f678g11/3f1ff5df9ffdffffffcfefeeafaffeg12/afbffeefbfeeg12/8f8fecffcfffafffefd",
  "f9fffbffffd9f9g11/8ffdg108/5fff7df3ffff49af26abaff6fffffff8aff5ffffff9faffcf9ffadfffff",
  "f18af64ffffffdcffeffdffbff3ff370fbf3ffffffff0aff5f1fffcf3fffff5ff26fbfffff1fffff3ff67f",
  "9ff36ffffecf9ffadffff3ff9ff64fffffff9fffdg16/2g13/bb3ffff33fffffffffebafaffffffff62f2f",
  "fffffffefffffbffafff3f3fbaaf6ffe6fffb63fffffffffeeff6fef7fefffffffbaaffff7ff7cf7fffff7",
  "ff77ffffe6fefffff6ff67fffffffeffecg10/7dfffffdfffff4feffedg10/efffff7g14/33ffff71fff63",
  "3fefffffbfdbfffffebfbfceffefcabfeffbffff5f3g16/33fbfffffff7f1faf7f7fffffffff5f1ffff7ff",
  "7ff7ffffffeg17/7g23/7f7ffffffffe6ffffeg12/7fffff7g10/66fff19df7ff9dfffffffff7fefff88cf",
  "fff9ff2dff5f3ffffffffbffafdf7ffffecf6ef9dffd29ff2ddfdfbf3cff6f8fffaffffffff97ffdc5cffd",
  "fdffffd7eff7ffffffe6effffccfefccdfefceeffdfdfffdffffffccdf65fecg15/ecfffddfdg10/6efffa",
  "9cffcf99fffebefeeffffffd9fffff99ffdaabfee89afeffbffefffbfffaeefeefffffc889fffbg23/99df",
  "fd776ffef77fff576ff67ffff7d55g17/effeffffff5f7ff55c4ffffd5fff7f7ff7ffffff76fff6ff5ffff",
  "fffff7e6ff7"]

/-- Packed bitset 26 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask26 : Nat := sunMask% [
  "9fbffff9g10/bffffffddfffffffbffbffffffbfbff9ffffffbfbg13/dg12/dg130/5f8f7fff3g31/7fdfa",
  "fffffffffdf3f7fffffffff0fff5f1g11/3f7f7f3f7fffffffff9fff8fdg15/efffff9ffffffeffffaefff",
  "ffdbffffdg22/cf9fffbfffffaebfffffbg15/6f3g33/eeffffbfafffffffbg14/b7fffffffffbfffbfeef",
  "fff7fbfbffffffffeefff7g21/bffffffff97f7ff7ff3fdfffbfffffffff7f7g20/ddfbfffff7g14/bffff",
  "dfff7g19/df7fffff7fffffffffdg15/7g13/df7g29/7g115/7ff3bg15/efeffff7ff3febfffffbg14/3ff",
  "ffffffbg35/3g11/7g17/eg26/ef7g30/6g29/7g16/d7fffff5g11/dg12/bg10/dbg11/bffffdffffdfbg1",
  "0/7ffff4f4f7ff3g16/02ffffff0f2fa6ff6f9baffffbg22/0e1f6fbfffffff3f6f9g237/7ff7g11/bag10",
  "/deg19/ag23/effffffff3ff3fffbg10/9bg118/33fffffffffefbfbffffffff63g10/efffffbffag15/7f",
  "ffb63g10/effefff7g10/abfffffff7ff7g17/efffff6ff6ffffffffeg14/7g29/eg26/7g14/bffffffffe",
  "ffbffffffffbfffffbg23/3ffbg11/ag26/7g24/7g34/e7ffffeg12/7fffff7g10/66fff1fff7fffdg15/8",
  "fcg13/3g11/afdg13/dfff2fffafffffbfbfff7fffffbfffffffff7g27/e6fffffccfefeeffefdffffffdg",
  "17/ecg34/6eg118/77g15/d5dg27/5f7g10/d5fff7f7g17/5g10/e6fff"]

/-- Packed bitset 27 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask27 : Nat := sunMask% [
  "bfbg15/bfffffffdffffbffbffb9fbg19/b9fffff9fffffbffffbfbffffd9fbg144/ebg28/effffbdffff3",
  "d3fff7fffffff3ffff5bfffffffff363fff7g13/affffdg18/bffffffedfffaefffffdfffffffffdfffffd",
  "g12/bf9ffdbdffffaebg17/9fffefbfffffffffebaffefffffeg12/ee7g13/bfffffffbbbffffb7fffffff",
  "ffbfffbfeeffff7fbfbffffffffeeg16/9ffffffffbffb7ffff97f7ff5ff3g17/3g20/ddfffffff37g13/9",
  "ffffeffffeg12/efeffeff5fffff5g11/effdfffffdg19/5fffffddfffedffefff7g10/44g115/7fffffff",
  "fbbfbg14/3ffbfeg10/eg10/3ffffffffbfffff7g29/3bfffff7g22/eg26/ef7ffff77fffffff7ffff77ff",
  "7fffffff67g25/7g26/7ffffffff7ffdfffdg12/7f7ffdfdg35/5g114/bg11/efefafag15/afbg21/bf9ff",
  "fffefffbfffffff9fffbfffffbfbg11/8g111/7fff7fffffffefffafag33/bg11/7g23/3f3g22/dg10/aef",
  "bfffffbfffff3ffeff9fffffffffcffffedffffbff9g11/9g20/bg35/affffffff6g11/effffffffafffff",
  "ffbfff7fffffffb7g10/efff6g23/7g20/efffff6ff6ffffffffefffeg10/7g29/efffff7g15/3g10/bbff",
  "fffffbg11/bg38/33g11/9fafff7g11/9fffffff7g27/7g59/7g10/66fff3g19/efffbfffffffff3fff7f3",
  "g11/ag11/7fffdfff3ffffdffffbfffff7g15/7g17/eg16/ccfffeedfeffffffdfffffdfffffffddffdfec",
  "g15/edg17/6eg136/ddg27/7ffffd7d7g26/eff7g10/e6fff"]

/-- Packed bitset 28 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask28 : Nat := sunMask% [
  "7ff77g19/6ff7ffffff7fffff7ffdg10/7g11/6dg11/dffffedff7g13/7fff7g126/effffbg11/bfbg10/c",
  "ffffbcfffbfffff3377g11/bffbffffff3e3fff7fffffffbffffeaffbfcg13/dfffeag11/aefffffdfffdf",
  "ffffdg24/bdfbffaeg21/eaffbfeffffffebfffeg18/eeffeg10/bbffffffffbfbae7bfbg11/bbfeeffef7",
  "fffbg26/9fbffffffbg11/7ff5g14/bffffff7fbfff7g15/bbff3ff3g13/7ffff7effbfcg12/ebfffeeff7",
  "g19/dfffffcfffbfffff3fff8fbfffffffffdffffedfffdg139/bg22/e7fffffffffefffffefffff7fbf7f",
  "67bg16/e3fffeg12/7ff7f6bffffeg11/eg22/eg11/ef7ffffffff7bg13/bfffbfbfffaeg22/7g14/dg20/",
  "3ffdg21/7fdg14/bg11/bfffffff7fff7g112/bg14/eg17/efffffffffeffffbeg13/effbg146/7fff7fff",
  "ffffefffefag33/bg11/2g23/3f3g20/7fcg11/efdfffeg10/bffcfffffefffeg13/ef3g17/bbffffffcff",
  "ffbg32/bg23/efffffffbag10/32g13/bffbffe7ff6fffff2fffffffbfffffffff7cfffffffdg13/7fffff",
  "f6g11/ecg31/dg14/7g12/6g13/bffffffffag11/bff7fffffeffeffffbg33/affag22/b7g14/bffbg29/b",
  "g41/3g13/2g17/efffff3g15/3g11/ag11/2g17/bfffff7g17/7g13/edffeg19/e6ff6ffffffdfffffdg12",
  "/ecg11/dffffe4ff6dg139/dg13/7fffffffffcg15/efffffffeg27/cg15/7ff"]

/-- Packed bitset 29 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask29 : Nat := sunMask% [
  "g324/bffffdg13/dfffeag11/aefffffffffdfffffdg24/bffbffaeg21/ebg11/eg23/eeg13/bg29/bbfee",
  "ffff7fffbg26/9fbffffffbg29/bg32/3g25/bfdg17/efff7g19/dfffffcfffbfffffffffag11/dffffedf",
  "ffdg139/bg22/eg10/eg19/bg39/eg17/eg34/ef7g34/eg22/7g14/dg20/3ffdg38/bg19/7g116/bg14/eg",
  "17/efffffffffefffffeg13/eg149/7fff7fffffffefffffag33/bg58/7fdg11/efdg23/efffeg33/bbg11",
  "/bg32/bg23/efffffffbag25/bffbffe7g26/7dfffffffdg13/7g18/ecg31/dg14/7g26/bffffffffbg28/",
  "bg33/ag25/b7g14/bffbg29/bg41/3g13/3g17/efffff3g15/3g11/ag29/bg38/dg22/e6ff7ffffffdffff",
  "fdg12/eeg11/dfffffffffdg163/cg15/eg35/dg18/"]

/-- Packed bitset 30 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask30 : Nat := sunMask% [
  "g43/dg23/dg17/dg147/effffbg13/bg10/cffffbdfffbfffffbbg13/bffbfffffffebg11/bfffffaffbfd",
  "g13/dffffag11/aefffffffffdfffffdg24/bdfbffaeg22/ag11/eg23/eeffeg23/eg19/eeg35/bfbfffff",
  "fbg58/bg26/effffdg13/bfffeg23/dfffffdg13/ag195/eg13/bfffefbg16/effffeg18/bg16/eg22/eg2",
  "3/bg19/bffffeg61/dg23/dg166/eg17/efffffffffeffffbg176/efffefag45/ag48/dg11/efffffeg10/",
  "bg54/effffbg32/bg23/efffffffbbg10/bag16/bffefffffffffag134/bffffffffbg11/bffffffffefff",
  "ffffbg33/eg130/ag17/efffffbg39/eg55/eg23/eeg29/eg16/eeg167/eg23/eg46/"]

/-- Packed bitset 31 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask31 : Nat := sunMask% [
  "g43/dg23/dg11/dfffffdg147/effffbg11/bfbg10/cffffbdfffbffffffff7g11/bffbffffffbe3fff7g1",
  "3/affffdg13/dffffag11/aefffffdfffdfffffdg24/bdfbffaeg22/ag11/ebfffeg18/eeffeg10/bbg13/",
  "7bfbg11/bbfeeffff7fffbg26/9fbffffffbg11/7g50/3ff3g19/effffeg12/effffefff7g19/dfffffdff",
  "fbfffffffffbfbfffffffffdffffedg143/bg33/eg19/bg40/bg16/eg36/7g29/bffffeg22/7g35/7ffdg2",
  "3/dg34/7g116/bg14/eg17/efffffffffeffffbg14/effbg146/7fff7fffffffefffffag33/bg35/3g22/7",
  "fcg11/efdg69/effffbg32/bg23/efffffffbbg31/efff6fffffbg17/7dfffffffdg13/7ffffff6g11/ecg",
  "31/dg14/7g26/bffffffffbg11/bffffffffeffeffffbg33/affag23/7g89/7g13/3g17/efffff3g15/3g1",
  "1/bg29/bfffff7g32/dg22/e6ff6ffffffdfffffdg12/eeg11/dffffecffeg216/eg18/"]

/-- Packed bitset 32 in the quad geo2r07pos x certificate. -/
noncomputable def certificateQuadGeo2R07PosXMask32 : Nat := sunMask% [
  "fff7g36/7g65/7g217/bffbg15/dfffeag11/aeg40/bffbffaeg21/ebg11/eg23/eeg46/eeffff7g32/bff",
  "ffffbg29/bg32/3g16/7ffff7fffbfdg21/7g19/dfffffdfffbg21/dfffffdg143/bg33/eg19/bg16/efff",
  "feg17/ebg16/eg22/eg13/7g29/bffffeg37/dg20/3ffdg23/dg14/bg19/7fff7g112/bg14/eg17/efffff",
  "ffffeg19/eg149/7fff7fffffffefffffag92/7fdg11/efdfffeg13/eg56/bg32/bg23/efffffffbbg28/b",
  "ffefffffffff3g134/bffffffffbg28/bg33/eg26/7g89/7g13/3g17/efffff3g15/3g11/bg29/bg23/7g1",
  "3/eg23/e6ff7g25/eeg17/7g143/dg13/7fffffffffeg67/7ff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R07PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R07PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R07PosXMask2
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R07PosXMask3
private noncomputable def m5 : Nat := (sunMask% ["g2592/"])
private noncomputable def m6 : Nat := certificateQuadGeo2R07PosXMask4
private noncomputable def m7 : Nat := certificateQuadGeo2R07PosXMask5
private noncomputable def m8 : Nat := certificateQuadGeo2R07PosXMask6
private noncomputable def m9 : Nat := certificateQuadGeo2R07PosXMask7
private noncomputable def m10 : Nat := certificateQuadGeo2R07PosXMask8
private noncomputable def m11 : Nat := certificateQuadGeo2R07PosXMask9
private noncomputable def m12 : Nat := (sunMask% ["g2592/"])
private noncomputable def m13 : Nat := certificateQuadGeo2R07PosXMask10
private noncomputable def m14 : Nat := certificateQuadGeo2R07PosXMask11
private noncomputable def m15 : Nat := certificateQuadGeo2R07PosXMask12
private noncomputable def m16 : Nat := certificateQuadGeo2R07PosXMask13
private noncomputable def m17 : Nat := certificateQuadGeo2R07PosXMask14
private noncomputable def m18 : Nat := (sunMask% ["g2592/"])
private noncomputable def m19 : Nat := certificateQuadGeo2R07PosXMask15
private noncomputable def m20 : Nat := (sunMask% ["g2592/"])
private noncomputable def m21 : Nat := (sunMask% ["g2592/"])
private noncomputable def m22 : Nat := (sunMask% ["g2592/"])
private noncomputable def m23 : Nat := (sunMask% ["g2592/"])
private noncomputable def m24 : Nat := certificateQuadGeo2R07PosXMask16
private noncomputable def m24c0 : Nat := certificateQuadGeo2R07PosXMask17
private noncomputable def m25 : Nat := certificateQuadGeo2R07PosXMask18
private noncomputable def m26 : Nat := certificateQuadGeo2R07PosXMask19
private noncomputable def m27 : Nat := certificateQuadGeo2R07PosXMask20
private noncomputable def m28 : Nat := certificateQuadGeo2R07PosXMask21
private noncomputable def m29 : Nat := certificateQuadGeo2R07PosXMask22
private noncomputable def m30 : Nat := certificateQuadGeo2R07PosXMask23
private noncomputable def m31 : Nat := (sunMask% ["g2592/"])
private noncomputable def m32 : Nat := (sunMask% ["g2592/"])
private noncomputable def m33 : Nat := (sunMask% ["g2592/"])
private noncomputable def m34 : Nat := certificateQuadGeo2R07PosXMask24
private noncomputable def m35 : Nat := certificateQuadGeo2R07PosXMask25
private noncomputable def m36 : Nat := certificateQuadGeo2R07PosXMask26
private noncomputable def m37 : Nat := (sunMask% ["g2592/"])
private noncomputable def m38 : Nat := (sunMask% ["g2592/"])
private noncomputable def m39 : Nat := certificateQuadGeo2R07PosXMask27
private noncomputable def m40 : Nat := certificateQuadGeo2R07PosXMask28
private noncomputable def m41 : Nat := certificateQuadGeo2R07PosXMask29
private noncomputable def m42 : Nat := certificateQuadGeo2R07PosXMask30
private noncomputable def m43 : Nat := certificateQuadGeo2R07PosXMask31
private noncomputable def m44 : Nat := certificateQuadGeo2R07PosXMask32

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 28379, 67, 29135, 39839, 22305, 95821, 163968, 22710, 155305, 6996, 225598, 63926, 196868,
    64016, 451, 42334, 145443, 63990, 25192, 41046, 17315, 141785, 64084, 208754, 172753, 692,
    203949, 164032, 134219, 184263, 43408, 81396, 158488, 189757, 1788, 50533, 45232, 91704,
    34179, 124912, 7589, 28088, 229761, 84340, 164060, 127345, 59901, 164025, 38590, 192263,
    174436, 28718, 119840, 164096, 7701, 120728, 164246, 28703, 147528, 65198, 60229, 231721,
    136066, 113048, 29173, 60215, 34572, 51233, 164230, 164115, 164154, 194715, 59741, 7801,
    81433, 66141, 40996, 60063, 19590, 117560, 195341, 230376, 126834, 164191, 18344, 207076,
    167220, 40288, 80773, 169394, 8255, 45143, 51149, 60262, 91859, 60189, 72753, 7206, 66028,
    26407, 214769, 108870, 85690, 164329, 164341, 61418, 115208, 51562, 164486, 23062, 96163,
    9312, 156622, 23197, 23253, 164281, 34688, 125189, 164406, 71245, 60414, 193462, 99347,
    100441, 70848, 107235, 142090, 164426, 163363, 25779, 107260, 92033, 150503, 112879, 206027,
    150543, 127852, 26027, 51801, 19792, 167943, 60483, 134505, 39906, 174668, 26601, 23443,
    54369, 79018, 211288, 66574, 32629, 35849, 67030, 34902, 2542, 85112, 87993, 159600, 70444,
    164851, 164879, 54151, 190280, 60605, 210993, 216284, 24463, 54540, 26922, 121622, 74102,
    232866, 127518, 81289, 35706, 135955, 61355, 164377, 2763, 51670, 209249, 218360, 77181,
    184894, 78845, 188795, 164442, 79922, 71185, 19708, 8884, 216894, 78930, 19785, 151529,
    183561, 35024, 225652, 102548, 47488, 136886, 96316, 71496, 164774, 2414, 106416, 66941,
    164620, 3842, 96845, 52273, 82406, 39088, 87944, 53024, 85037, 66577, 157363, 198919, 18705,
    53142, 65557, 53269, 164649, 164661, 99740, 203170, 118844, 195362, 121650, 129770, 53435,
    24800, 121687, 88292, 43883, 141315, 86308, 207088, 71163, 91881, 46401, 32081, 155371,
    156787, 180866, 2217, 164912, 19160, 79942, 18579, 52485, 41397, 102274, 26564, 32165, 165008,
    101207, 64250, 105957, 174050, 41467, 66954, 81948, 46253, 115564, 115569, 164803, 99050,
    182292, 165002, 43837, 3530, 229288, 88167, 106463, 114253, 184326, 142013, 61203, 108186,
    90739, 151142, 155402, 93208, 170522, 52775, 136654, 128810, 35544, 117900, 18665, 61925,
    64528, 60662, 23579, 115447, 248157, 264949, 165157, 62297, 231889, 82813, 4237, 103402,
    69719, 55015, 231365, 138808, 154831, 12584, 4400, 122432, 199057, 85250, 142615, 136410,
    165242, 55071, 130685, 4494, 160123, 169575, 69737, 165264, 230728, 224131, 69770, 55244,
    27146, 169586, 20560, 55292, 119698, 42814, 160588, 152482, 221553, 116318, 165391, 169618,
    231403, 245262, 130847, 142881, 55445, 103599, 254975, 13017, 203026, 152539, 243906, 13163,
    20739, 185799, 165450, 110161, 165471, 165472, 237656, 165497, 215163, 122674, 162479, 152684,
    165564, 137649, 128658, 74911, 85802, 202331, 30304, 194381, 39485, 106896, 146492, 13537,
    85349, 108290, 114774, 220482, 36739, 228941, 143395, 233414, 224539, 256858, 67320, 226671,
    110655, 77702, 55974, 56006, 227291, 48107, 21043, 261501, 165733, 199332, 258136, 156857,
    56071, 67368, 143662, 143719, 56179, 157197, 165791, 126192, 104018, 165813, 174097, 143799,
    56297, 98838, 191101, 143856, 217166, 252017, 196174, 232522, 165866, 165878, 93992, 5534,
    161074, 104091, 165893, 203114, 144002, 161124, 37158, 21431, 161176, 165942, 116932, 257581,
    176347, 203260, 210413, 62711, 165955, 215842, 166021, 166047, 153355, 179061, 123337]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [123446, 166057, 257776, 180405, 166069, 245582, 94181, 264478, 14590, 221748, 191314, 188266,
    148559, 5796, 264973, 196283, 236120, 240187, 148572, 72170, 56951, 166128, 132236, 37413,
    63116, 166179, 197655, 166214, 6288, 244894, 171969, 123765, 249719, 186497, 252786, 227816,
    191451, 170014, 174353, 144505, 249762, 166406, 113005, 249784, 250836, 210535, 139637,
    144597, 104890, 243965, 123980, 104908, 244084, 75931, 113820, 184394, 214356, 166447, 94882,
    144616, 153926, 219962, 49214, 63386, 180675, 180435, 132924, 263457, 220065, 97264, 254606,
    148859, 166585, 57854, 33335, 144869, 105239, 176154, 240932, 76260, 173521, 133462, 197691,
    76329, 262489, 208495, 254612, 158255, 37897, 166714, 111882, 16104, 95385, 148953, 203333,
    97416, 49953, 133554, 166764, 105511, 166777, 95493, 166800, 70214, 58286, 166817, 33456,
    58308, 172494, 206190, 163604, 168327, 89254, 251360, 21911, 224303, 106346, 264977, 58495,
    247726, 89349, 231016, 159402, 58545, 255418, 38240, 207300, 172557, 166957, 265003, 259480,
    24967, 187640, 255834, 89448, 38302, 192123, 38335, 22061, 242197, 167008, 145370, 174350,
    145417, 89638, 30818, 145434, 220327, 242231, 220348]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [63766, 50275, 118209, 22232, 22281, 63745, 167110, 41974, 22393, 6844, 102059, 167135, 167161,
    167136, 135885, 44327, 134048, 167184, 70580, 107649, 29390, 193, 59140, 126869, 27951, 91504,
    163987, 33606, 44182, 67973, 95836, 78207, 173947, 127135, 70664, 124858, 7079, 40237, 40777,
    124840, 33961, 120333, 85831, 120504, 214734, 17225, 7680, 197518, 77926, 50715, 59272, 29190,
    72387, 168364, 17062, 25382, 162769, 8163, 50489, 66009, 32067, 595, 51167, 73132, 25359,
    89742, 7113, 98973, 124997, 7939, 127417, 68431, 61292, 44842, 65963, 89693, 29905, 18410,
    108795, 72861, 22977, 23208, 189151, 1010, 65057, 59813, 78770, 95930, 108859, 175036, 154610,
    86041, 31515, 45104, 1187, 86465, 41244, 1390, 650, 119811, 159571, 167296, 33665, 40471,
    86284, 69422, 180242, 151595, 38564, 68084, 24122, 22839, 86204, 64272, 27972, 1237, 184454,
    125426, 60791, 60808, 190002, 140348, 70872, 42465, 137864, 167333, 178461, 174552, 193698,
    23529, 9533, 39133, 82429, 127954, 41592, 126931, 120834, 964, 28624, 70744, 45017, 193598,
    164201, 45096, 136734, 81461, 1318, 98164, 60334, 163693, 64192, 180119, 164302, 223831, 2788,
    160385, 162306, 206420, 19029, 175053, 134301, 51725, 121227, 107938, 130265, 2973, 136084,
    125124, 9768, 168988, 106624, 117857, 101190, 170674, 194231, 246363, 2369, 151225, 82352,
    9499, 53932, 213294, 52986, 105985, 88146, 100315, 164888, 200251, 35582, 60644, 108056,
    74090, 52369, 3601, 82092, 195444, 46380, 47699, 71048, 28618, 44948, 1214, 141745, 72443,
    184444, 69165, 8699, 121779, 157227, 78363, 119201, 71147, 60837, 1538, 227336, 155383, 35322,
    219138, 99238, 19177, 106725, 64450, 19853, 31582, 91450, 208803, 182397, 172818, 92320,
    160408, 25796, 46735, 61717, 224432, 3084, 190203, 52735, 179746, 28213, 93225, 178368,
    187449, 112526, 118538, 141947, 74300, 92479, 130316, 207427, 105978, 234529, 190334, 175899,
    117907, 156635, 113240, 65548, 170631, 73675, 102945, 62028, 32692, 138597, 47662, 67097,
    108082, 47677, 142347, 35923, 210955, 251148, 260707, 109939, 181209, 36177, 261949, 55323,
    4799, 142804, 126046, 237630, 55420, 55424, 247084, 110126, 171205, 202224, 167475, 88733,
    167500, 103637, 13448, 13470, 140630, 150315, 257507, 218839, 131365, 179330, 239734, 56165,
    165746, 245331, 255087, 167548, 97028, 21282, 14161, 169988, 169765, 169807, 202492, 5592,
    223123, 186321, 198679, 214580, 204913, 166113, 204943, 171860, 14956, 108484, 172009, 191470,
    167626, 15339, 263782, 15474, 70177, 238610, 168257, 210986, 15870, 95552, 219076, 166884,
    167670, 180517, 124656, 151493, 50243]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [6786]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [59096, 47, 59125, 22351, 6959, 167733, 245553, 22574, 164000, 127430, 44693, 167690, 66281,
    855, 16974, 100165, 102180, 168385, 50963, 84474, 59848, 8404, 84418, 73081, 169548, 168020,
    35300, 86521, 109270, 19451, 125386, 2640, 68813, 79718, 29486, 65180, 81440, 66695, 84641,
    120371, 225209, 45682, 34727, 134255, 217340, 107763, 92670, 3746, 211266, 142311, 66548,
    53983, 66244, 167900, 68197, 157395, 122242, 119418, 177052, 260190, 119258, 254904, 177293,
    131015, 62475, 210310, 169235, 256306, 201929, 187282]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [6786]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [59097, 25008, 97484, 44134, 22351, 197485, 59125, 34001, 217304, 70571, 17411, 212797, 127430,
    64957, 102180, 39997, 34476, 16974, 86133, 65008, 100165, 203008, 245553, 35369, 164000,
    76999, 1352, 22763, 120634, 59848, 65085, 175823, 109270, 30131, 11974, 19466, 125386, 23172,
    29486, 65335, 105872, 73081, 18456, 81750, 120371, 77212, 134255, 107763, 170378, 3756,
    211266, 10718, 43564, 102981, 141116, 122242, 119418, 20807, 217903, 214417, 135554, 223296,
    201929]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 59096, 63766, 50275, 22351, 44326, 91504, 17151, 217304, 167690, 44291, 27947, 22574,
    70580, 17290, 44182, 164000, 44217, 6959, 7079, 102059, 25147, 173947, 59488, 70664, 168385,
    17070, 134088, 7694, 50715, 95930, 40777, 44693, 8417, 170138, 71104, 44988, 650, 239186, 599,
    170041, 28013, 66007, 61282, 216242, 25359, 7937, 23172, 43509, 8404, 7776, 135906, 59868,
    98972, 7664, 60334, 18410, 65057, 59813, 33665, 100165, 68813, 50963, 964, 44970, 1214, 45096,
    141745, 24330, 18376, 170674, 53983, 35727, 76999, 79718, 70744, 25382, 65180, 141204, 169548,
    162965, 1946, 45306, 162306, 167904, 66717, 66346, 39023, 23529, 9529, 193621, 39133, 82429,
    157470, 145615, 167900, 93432, 65307, 66614, 93461, 22835, 1187, 33750, 27972, 25959, 115288,
    81691, 86409, 115326, 157227, 78363, 168016, 2838, 121227, 45682, 107938, 113600, 35322,
    19169, 134309, 168984, 102231, 41278, 69302, 2363, 3203, 52735, 26751, 3449, 52986, 53005,
    84751, 24442, 243621, 3587, 39978, 134402, 71713, 25901, 44948, 45220, 81461, 149936, 18456,
    189902, 121779, 60808, 71147, 120371, 149291, 121805, 81722, 60837, 2808, 28126, 45326, 1633,
    51725, 221348, 34727, 2965, 99415, 134255, 136107, 106551, 52165, 125146, 189278, 175762,
    9282, 173046, 208803, 8625, 73374, 92670, 109270, 65517, 194231, 201774, 80045, 211266,
    179746, 130276, 185150, 178372, 142311, 81261, 39178, 97690, 169075, 54247, 4051, 157395,
    74186, 242007, 28769, 62306, 260190, 210955, 159211, 261949, 190595, 23629, 27175, 181263,
    225813, 242933, 91133, 126046, 142916, 181309, 177293, 4868, 62510, 13503, 145896, 169194,
    128682, 257507, 47920, 249069, 255552, 158702, 55858, 218839, 219678, 226377, 237171, 21316,
    14161, 222219, 48418, 48586, 191247, 128250, 104210, 97725, 212654, 219830, 204951, 14912,
    173338, 173411, 172009, 168234, 243590, 98627, 169235, 206173, 246829, 105023, 117486, 191703,
    186850, 168257, 173863, 49673, 168313, 173590, 89283, 201929, 179423, 168339, 219076, 218900,
    231832, 50053, 167671, 133931, 219001, 50211, 151493, 50243]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [22281, 118209, 25064, 167136, 167161, 167135, 135885, 22393, 59140, 167733, 149829, 167184,
    33606, 193, 33961, 168364, 118228, 29186, 7570, 129354, 136254, 95836, 165, 51167, 59272,
    7113, 66281, 40237, 108795, 44894, 175026, 89742, 68084, 1132, 73081, 154610, 183579, 1010,
    64272, 69019, 899, 102180, 89693, 108859, 79581, 99337, 18568, 99437, 43959, 106725, 86521,
    138464, 246363, 169008, 19451, 127954, 125386, 47699, 38564, 86041, 68431, 86204, 34537,
    193598, 164201, 136734, 41244, 44842, 84474, 51414, 51229, 69422, 84641, 77212, 140348,
    160260, 170474, 46731, 113907, 174552, 3746, 66918, 112506, 151225, 183021, 102878, 105985,
    170754, 100315, 138593, 46380, 116075, 177052, 83448, 13448, 214580, 204913, 227177, 21684,
    238610, 226588, 238171, 166884]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [70273, 187298, 25064, 44129, 24044, 39799, 167161, 168890, 149829, 42004, 167741, 72639, 59368,
    33961, 17050, 25114, 140246, 27953, 100399, 24095, 28055, 22418, 7570, 128614, 117578, 39997,
    73081, 59424, 51118, 18266, 17894, 51231, 22920, 41145, 1132, 41352, 84418, 77212, 99337,
    174597, 86525, 26682, 46916, 129685, 35794, 154761, 160420, 29874, 10735, 68084, 25393, 899,
    45258, 45157, 119683, 100406, 84474, 65204, 213163, 23028, 61427, 170474, 53748, 26204,
    180910, 99672, 53985, 159826, 195435, 10443, 42397, 170560, 73463, 12069, 66632, 155919,
    46381, 83123, 126174, 126176, 240264, 143420, 168569, 223035, 235659, 99951, 246004, 100650,
    14446, 249319, 168704, 167026, 80655, 64918]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [70273, 187298, 118223, 44129, 22281, 167136, 24044, 42004, 135885, 22373, 149829, 167741,
    59140, 223582, 146629, 118228, 100399, 27953, 51167, 22393, 136254, 128614, 165, 59400, 40237,
    7570, 33636, 28055, 108795, 22920, 84474, 41352, 66281, 41145, 899, 100406, 84418, 174597,
    86525, 154761, 169008, 195435, 100315, 29890, 176758, 93105, 118265, 68084, 1010, 51118,
    164201, 45157, 96116, 51414, 69422, 84641, 51682, 45727, 170474, 203446, 178463, 174552,
    138464, 66458, 53748, 19407, 42727, 10308, 127954, 62046, 39273, 126931, 88684, 152831,
    140630, 143443, 223035, 168755, 119288, 161784, 16477, 264882, 166884, 252996, 136536]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [44129, 118209, 22281, 68781, 25064, 22393, 167161, 16909, 34001, 59140, 72639, 33961, 7113,
    59388, 212797, 22418, 8325, 59272, 29478, 25114, 108795, 59848, 117578, 59424, 60026, 17894,
    175026, 73081, 51229, 167259, 51118, 69019, 1132, 39997, 66041, 84418, 154610, 35361, 129685,
    169008, 127954, 102180, 45258, 100406, 66695, 99337, 91891, 219127, 18568, 99437, 99461,
    100798, 138464, 26682, 3746, 246363, 46955, 99672, 159826, 31515, 45105, 64272, 25452, 168821,
    8640, 41196, 77212, 91965, 3686, 134270, 193671, 160260, 127585, 113907, 66918, 105985,
    180910, 53985, 170754, 195435, 173199, 42397, 211311, 46381, 140586, 260412, 126176, 55649,
    143420, 21173, 14093, 43041, 224577, 99951, 67483, 171743, 214580, 194548, 56989, 205005,
    168636, 212095, 249319, 230305, 174333, 166884, 168704, 59074]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [6786]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [59096, 50275, 118209, 22351, 22393, 41974, 68781, 22281, 22232, 25064, 44326, 167161, 102059,
    34001, 25147, 134048, 16882, 44182, 22574, 217304, 59140, 33961, 27947, 70664, 120504, 6959,
    7079, 65008, 95836, 212797, 59272, 7113, 64047, 168364, 23172, 108795, 24567, 8162, 34239,
    59848, 183740, 7939, 44988, 22763, 32019, 41223, 23157, 650, 595, 124997, 105872, 8325, 25359,
    66009, 44842, 31832, 65057, 51167, 162939, 8417, 73081, 100165, 22835, 41244, 102180, 29486,
    168821, 200629, 170045, 43509, 34443, 51229, 1187, 7664, 59813, 167296, 170138, 175026,
    154610, 70744, 193598, 45096, 33665, 169548, 157227, 170674, 53983, 127954, 86041, 31515,
    64272, 136734, 69019, 184444, 120909, 77212, 99337, 162306, 91891, 66346, 19177, 224432,
    35369, 217446, 193621, 39133, 82437, 157470, 121559, 74090, 9574, 52369, 203196, 96203, 38713,
    1214, 1318, 98972, 125426, 18456, 69165, 81750, 160015, 66695, 78363, 60837, 160385, 216110,
    121227, 107938, 32100, 2973, 98254, 18568, 99437, 99461, 43959, 121913, 169478, 42633, 60499,
    41278, 172818, 25796, 32513, 47441, 113907, 109270, 194231, 3746, 52735, 246363, 182275,
    92888, 52978, 105978, 195575, 9533, 30146, 200237, 156635, 19466, 60644, 62028, 73453, 40174,
    39978, 125386, 46381, 216859, 76999, 44948, 65335, 184454, 2728, 41196, 8699, 218592, 121779,
    71147, 120371, 26430, 19005, 206420, 134485, 66307, 45682, 61476, 134255, 146555, 214382,
    219138, 134309, 98266, 61032, 51848, 183789, 73374, 11119, 115399, 211266, 179746, 66918,
    112506, 185150, 151225, 178372, 81261, 183021, 105985, 35872, 30170, 156813, 91021, 39178,
    170754, 10424, 35582, 159163, 243723, 157378, 99710, 26306, 43564, 35691, 74122, 3637, 3659,
    214860, 256768, 119418, 204219, 261949, 119258, 157727, 242933, 103567, 126046, 142916,
    181305, 165417, 20693, 110126, 152561, 171205, 74799, 247345, 13274, 167500, 24879, 62475,
    83448, 42845, 55649, 13503, 116420, 218839, 5259, 245331, 167548, 159320, 21282, 21316, 99951,
    169807, 169811, 244362, 237880, 5596, 67483, 217903, 171743, 198679, 214580, 166113, 148591,
    172009, 15339, 221851, 181786, 212095, 105069, 238610, 186850, 168257, 49673, 162654, 112074,
    85496, 168313, 178976, 201929, 179421, 219076, 166884, 58578, 220739, 150272, 173625, 156285,
    133931, 124656, 159560, 175541, 134037]
private theorem eq13 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (4, 1, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [59125, 97484, 63766, 63745, 38539, 167144, 127104, 72639, 17225, 17411, 167135, 70698, 78207,
    167184, 107649, 64957, 59388, 127417, 126869, 163987, 120333, 173947, 40237, 29186, 7680,
    91504, 33606, 68431, 39997, 50715, 78770, 108859, 40471, 120523, 45104, 29535, 89693, 18410,
    68440, 51371, 24122, 964, 22977, 217340, 100798, 212482, 117853, 35102, 195444, 120834, 28624,
    45017, 164201, 120763, 173988, 81461, 989, 61292, 120827, 175823, 119201, 180127, 180242,
    81722, 60866, 175053, 140348, 134301, 51725, 2996, 125124, 46735, 101190, 190203, 129685,
    187449, 183579, 41539, 164888, 170631, 108056, 32692, 3601, 151286, 41592, 67097, 134851,
    155933, 103500, 169867, 4799, 247084, 202224, 150315, 265022, 169765, 210573, 210986, 241750,
    238171, 133664, 256306, 172520, 174333, 84182]
private theorem eq14 : m13 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, 3, 7) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [47, 63764, 33619, 173947, 44161, 167184, 59488, 64957, 17894, 125019, 25114, 59388, 70580,
    91504, 60026, 39997, 31360, 59424, 18376, 91542, 28013, 25382, 100399, 59868, 117578, 44693,
    29535, 18410, 239186, 44508, 68440, 66041, 168385, 50963, 718, 84387, 162965, 193671, 32124,
    100798, 141389, 117853, 26751, 180906, 99672, 35102, 101254, 42397, 145615, 35727, 167259,
    7776, 1132, 60334, 134088, 207371, 64184, 91965, 1633, 51725, 3686, 46434, 35322, 134270,
    180933, 92204, 208803, 86461, 2363, 3203, 176868, 46955, 129685, 52995, 160477, 190334,
    194126, 82429, 101739, 97690, 151286, 65307, 108221, 28769, 260190, 23629, 217582, 169859,
    20636, 177349, 139037, 47920, 143420, 224577, 265030, 56878, 204951, 56989, 14912, 206173,
    15475, 246829, 256306, 174333, 84182, 59074]
private theorem eq15 : m13 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, 1, 5) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [47, 63766, 167135, 167144, 17225, 70698, 167690, 33606, 167184, 164000, 163987, 91504, 28013,
    59424, 126869, 70580, 59488, 173947, 29186, 50715, 44693, 7680, 59868, 18273, 108859, 29535,
    89693, 18410, 82429, 168385, 40237, 50963, 68431, 24122, 964, 7776, 28624, 164201, 65180,
    223831, 91965, 155383, 117853, 138464, 2363, 142311, 19451, 195444, 79718, 1010, 167251,
    71048, 25382, 45017, 32067, 1132, 61292, 84474, 69422, 180242, 81722, 218685, 140348, 51725,
    3686, 113600, 35322, 2996, 136084, 208803, 86461, 46731, 101190, 174552, 3203, 190203, 53005,
    23529, 183579, 190334, 24442, 47699, 260190, 155933, 23629, 4799, 177293, 257507, 47920,
    219678, 255087, 204951, 14912, 236302, 98627, 227177, 169235, 72229, 210573, 210986, 238171,
    256306, 172520]
private theorem eq16 : m13 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, 3, 5) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [25029, 97484, 59125, 63764, 16825, 6830, 100709, 72639, 127104, 167144, 17225, 167135, 59424,
    70698, 22502, 169958, 44161, 59388, 126869, 163987, 29186, 28013, 120333, 107649, 60026,
    31360, 223582, 150989, 59488, 95892, 173988, 29535, 81658, 68440, 78780, 168385, 24122, 964,
    45104, 1311, 45017, 100399, 34147, 44508, 66041, 175823, 69201, 60866, 217340, 100798, 212482,
    117853, 42397, 164910, 40332, 7776, 28624, 39997, 91542, 84387, 115338, 45306, 1633, 2996,
    180933, 164548, 92204, 24646, 84728, 3203, 66239, 160477, 99672, 101739, 41539, 164888, 82639,
    217582, 169867, 20636, 246439, 231413, 150315, 143420, 169765, 100250, 233730, 155631, 179634,
    210986, 238171, 223753, 256306, 145212, 84182]
private theorem eq17 : m13 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, 1, 7) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [6786]
private theorem eq18 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (2, -1, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [70273, 20, 47, 29135, 22373, 68974, 44146, 77913, 149829, 44178, 188, 217304, 42004, 91504,
    167741, 167688, 135885, 24044, 79690, 146629, 25194, 85831, 64024, 27953, 164000, 28055,
    17315, 59400, 44357, 170041, 220836, 84363, 81396, 70646, 722, 51233, 7570, 7694, 84828,
    167759, 128612, 231721, 69103, 198197, 176623, 84418, 59944, 40971, 25523, 164191, 22920,
    24330, 84474, 899, 18376, 7206, 34425, 59774, 1010, 964, 66281, 192263, 32072, 41352, 97876,
    41222, 65318, 119683, 61282, 90705, 59651, 174436, 118265, 164025, 7469, 44970, 96116, 50963,
    2682, 18344, 34572, 44988, 7996, 78885, 8255, 34537, 38636, 86465, 45157, 1318, 86506, 1416,
    38745, 149936, 115288, 87745, 119374, 9643, 102679, 195470, 176700, 42432, 29958, 1946,
    213272, 66717, 19037, 121227, 121845, 32100, 73233, 61032, 61070, 70883, 172842, 173779,
    31490, 119358, 176771, 42196, 2728, 78830, 203473, 61355, 115326, 117748, 125191, 167368,
    60393, 8714, 1934, 121183, 107243, 170285, 155383, 45682, 174597, 221348, 115208, 51562,
    176793, 61472, 23316, 39928, 46030, 19253, 184813, 32165, 225652, 96548, 109270, 170674,
    69302, 194231, 47488, 136886, 35794, 154761, 26751, 178372, 32579, 117880, 93278, 174054,
    42519, 3782, 174712, 46245, 74300, 19368, 10280, 176746, 172988, 68662, 64586, 71331, 169075,
    176758, 88292, 26985, 25959, 200887, 169410, 164404, 8496, 71147, 190062, 35265, 170474,
    136312, 151872, 183565, 102706, 138393, 102404, 54369, 11119, 46205, 65517, 107962, 46916,
    80045, 52735, 46931, 101205, 82345, 99595, 200962, 81932, 52842, 35047, 168003, 99050, 157356,
    175331, 130328, 66574, 168730, 167397, 52289, 53024, 118742, 85112, 200221, 243866, 87993,
    155886, 46334, 44067, 93058, 47686, 211339, 11799, 64184, 77009, 1527, 176812, 19223, 173046,
    182397, 150062, 35544, 53005, 42753, 165002, 24442, 97690, 229288, 146934, 145615, 82572,
    93432, 136370, 35706, 176924, 43883, 176992, 147475, 109694, 116075, 163804, 254857, 177030,
    177052, 74717, 103402, 148105, 155956, 235729, 152376, 255361, 82923, 227522, 229902, 130668,
    223621, 4494, 86869, 135079, 109954, 159211, 88603, 72566, 120459, 20560, 190595, 160642,
    177247, 126046, 207768, 157791, 88765, 151562, 242322, 152766, 177293, 171270, 177324, 136436,
    177349, 194381, 219624, 64713, 145896, 128674, 197863, 224491, 257507, 108321, 240495, 241593,
    64757, 252353, 202419, 226671, 237772, 131387, 72000, 36836, 178721, 110701, 171487, 177443,
    178738, 227681, 175660, 75223, 69938, 68296, 169446, 165746, 177477, 239521, 183407, 56222,
    233460, 5421, 37025, 224237, 158146, 135372, 110959, 56399, 168755, 56402, 131581, 221723,
    131755, 233541, 177542, 131768, 246004, 177552, 123337, 177578, 14446, 217901, 197889, 156921,
    48586, 5748, 162604, 173324, 240670, 159352, 205702, 173863, 172272, 140071, 238952, 249329,
    105239, 178036, 166594, 77837, 155028, 49713, 261777, 178076, 241499, 202756, 239829, 186993,
    124306, 174955, 111914, 41846, 85486, 198178, 173577, 105470, 97783, 16232, 33422, 76466,
    161875, 27832, 21819, 172494, 89272, 89283, 178197, 249844, 218900, 166875, 168718, 27870,
    167026, 240874, 97432, 22137, 85657, 175535, 252996, 136536]
private theorem eq19 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (2, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private noncomputable def c20 : List Nat := [6786]
private theorem eq20 : m19 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (4, 3, -1) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [6786]
private theorem eq21 : m19 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (4, 1, -3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [6786]
private theorem eq22 : m19 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (4, 3, -3) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [6786]
private theorem eq23 : m19 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (4, 1, -1) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24c0 : List Nat :=
  [68781, 16849, 33532, 16867, 77913, 22574, 95813, 72639, 25114, 27947, 16909, 167161, 79690,
    59488, 70664, 168385, 145443, 25151, 6959, 59424, 17143, 50383, 22688, 16892, 44326, 25064,
    167808, 59337, 40428, 44282, 81335, 164032, 134088, 158900, 50747, 72802, 28647, 71104, 7801,
    136281, 39997, 44508, 229761, 7507, 50496, 72459, 78571, 7759, 18895, 128624, 129259, 172767,
    81477, 79709, 173963, 175823, 29697, 172793, 70744, 22835, 25901, 90705, 17894, 119840, 32019,
    125019, 23172, 33750, 19590, 65335, 72797, 188756, 45088, 117578, 102163, 170155, 59741,
    66007, 29478, 7664, 134134, 28013, 60229, 176623, 216252, 91853, 28670, 17647, 66041, 59868,
    164230, 147528, 24341, 100165, 7776, 60262, 43515, 118253, 59931, 64107, 17948, 8091, 7206,
    65194, 8417, 170174, 73081, 80773, 84387, 137798, 1191, 1182, 17870, 828, 126834, 96203,
    81492, 52165, 39906, 141389, 207371, 168437, 121144, 66695, 121779, 60414, 45306, 10875,
    91891, 91965, 65398, 180809, 2838, 155371, 113332, 73503, 141366, 107260, 61476, 79922,
    134255, 193671, 188676, 180933, 23337, 92204, 160260, 19792, 219101, 174668, 213149, 208788,
    34829, 102707, 80911, 92320, 170387, 25959, 10845, 64184, 77954, 164283, 125189, 164404,
    180787, 127787, 160385, 134640, 99339, 173718, 163700, 1633, 9699, 19068, 172867, 130172,
    98254, 92153, 134270, 9207, 61006, 108035, 163106, 80874, 125606, 61032, 46646, 52500, 96163,
    121405, 136553, 81234, 136120, 150060, 129685, 54025, 61938, 10414, 20382, 114201, 54097,
    180842, 10489, 82073, 211311, 54280, 46366, 8640, 65388, 38744, 189215, 163693, 192276, 8699,
    64196, 71163, 77212, 100977, 66098, 31700, 125285, 18579, 100798, 96187, 46749, 66423, 167962,
    119896, 47351, 81785, 61585, 101171, 32513, 82313, 179746, 107777, 130276, 86728, 52773,
    26751, 178372, 26204, 109411, 18667, 61811, 39133, 243621, 35102, 170754, 82437, 101254,
    157456, 180993, 149470, 156635, 142013, 114438, 159163, 180912, 118826, 90133, 176266, 121599,
    47169, 26950, 170560, 3587, 74122, 10761, 206014, 39299, 46381, 108221, 126910, 160007,
    107938, 46434, 172908, 51801, 41397, 61056, 70374, 86652, 20050, 71474, 77311, 185300, 79737,
    11119, 80965, 115399, 66918, 26728, 136907, 73921, 106054, 53838, 96725, 47128, 96756, 82381,
    52858, 190104, 53932, 146996, 71579, 105978, 53983, 105985, 84751, 180910, 99672, 9529, 43986,
    3476, 103043, 30168, 173199, 122061, 42397, 107833, 19466, 60605, 99710, 93365, 176297,
    152120, 107385, 121637, 88024, 54247, 93432, 20438, 66632, 43883, 84785, 92382, 81822, 82257,
    66452, 142311, 119758, 108972, 42519, 92830, 72537, 31739, 3387, 141976, 93293, 179769, 96864,
    156813, 91021, 200237, 73632, 73659, 43564, 43858, 24800, 121687, 185432, 181018, 218690,
    142401, 170784, 12262, 170828, 257880, 228232, 205800, 152210, 181066, 77546, 118856, 74655,
    219315, 88473, 192695, 180048, 210955, 142552, 238925, 141448, 150099, 159903, 27146, 159211,
    242887, 181216, 258221, 181263, 146588, 215035, 157708, 181273, 116304, 83111, 181295, 150127,
    159907, 142934, 12967, 183863, 231413, 222758, 160700, 62394, 129050, 181341, 130904, 171216,
    247345, 251193, 83307, 110209, 181365, 143084, 143088, 110233, 4862, 137649, 128658, 126176,
    136028, 83471, 171289, 185934, 13470, 106896, 149514, 152842, 93477, 27342, 181392, 214300,
    20959, 229181, 226443, 55745, 181439, 114756, 181449, 181475, 197044, 240495, 36739, 193170,
    80168, 131264]
private theorem eq24c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1, 1)
  c24c0 = m24c0 := by decide +kernel
private noncomputable def c24c450 : List Nat :=
  [153069, 64757, 218839, 48069, 101287, 186126, 226377, 21162, 147122, 43120, 222193, 265044,
    162827, 181548, 181552, 143947, 99951, 202461, 140772, 165893, 56434, 256231, 65691, 14311,
    171590, 209003, 176042, 247953, 257581, 14350, 139358, 199448, 27454, 225189, 166003, 214555,
    32967, 21468, 77732, 237880, 48418, 100650, 221084, 179061, 244981, 171680, 123444, 180405,
    128209, 144163, 48565, 97088, 94181, 153513, 166097, 256946, 177788, 182699, 219828, 41645,
    255147, 168582, 112699, 161501, 56989, 14912, 75647, 173336, 223204, 63082, 173360, 104532,
    166179, 5992, 6070, 94499, 43180, 15081, 256673, 243170, 148689, 123698, 201228, 97195,
    104636, 211829, 144386, 237950, 171950, 114947, 15200, 205005, 181741, 108726, 244718, 168636,
    238552, 174361, 43272, 169850, 181811, 29082, 225368, 57315, 264594, 104890, 68543, 201607,
    154947, 94882, 161703, 181903, 94930, 75981, 219960, 212925, 200530, 219971, 248027, 216990,
    233730, 15475, 191588, 57579, 6633, 6650, 161715, 70177, 263457, 97278, 29341, 218032, 251690,
    49460, 33258, 181929, 70544, 172193, 83639, 101525, 88977, 49551, 77788, 87117, 154350, 57782,
    236161, 181942, 203299, 254640, 186850, 49673, 33335, 162654, 163045, 133337, 80638, 263519,
    158222, 238116, 181987, 215566, 215586, 263645, 161864, 230977, 150860, 264718, 39590, 197363,
    230282, 182064, 101912, 49953, 182089, 163904, 161893, 128523, 252957, 235803, 253969, 253659,
    215684, 230305, 166817, 16329, 166838, 133629, 112137, 168313, 223753, 173590, 168335, 145144,
    201929, 105589, 231006, 63612, 166957, 220227, 158324, 105651, 124527, 173625, 187159, 182204,
    89471, 38335, 182213, 214266, 124568, 91476, 158882, 85642, 219001, 64918, 50211, 187271,
    237424]
private theorem eq24c450 : m24c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1, 1)
  c24c450 = m24 := by decide +kernel
private theorem eq24 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1, 1) (c24c0
  ++ c24c450) = m24 := (fastChain eq24c0 eq24c450)
private noncomputable def c25 : List Nat :=
  [22281, 50275, 22350, 67, 100709, 6861, 63764, 22393, 16825, 44182, 44161, 33961, 6996, 22502,
    163968, 63986, 42334, 33619, 155305, 22305, 22710, 39839, 196868, 98116, 225598, 59388, 38539,
    28168, 78196, 7079, 107649, 212797, 7113, 217304, 120504, 44291, 253, 65793, 67995, 22418,
    44479, 40777, 30922, 85831, 34001, 43498, 1784, 119682, 1214, 208754, 69025, 65008, 38909,
    577, 162939, 134219, 95861, 170045, 80710, 102180, 60026, 31832, 68440, 33598, 45232, 150470,
    150989, 183740, 70721, 24136, 170138, 86041, 192263, 66141, 1132, 149929, 45143, 66028,
    141774, 189188, 8162, 188743, 175026, 25359, 44740, 72654, 72753, 167259, 40996, 173988,
    69019, 168821, 31360, 100399, 59848, 51149, 184637, 33665, 29173, 18307, 29535, 65057, 124997,
    65370, 154610, 7939, 157227, 99437, 32124, 39001, 19177, 23380, 121559, 164189, 164025, 18344,
    44988, 1318, 22763, 120728, 8822, 112848, 99461, 150941, 164548, 23371, 39023, 121923, 151167,
    158571, 3449, 200140, 198919, 164879, 54151, 23197, 29537, 18473, 125172, 115338, 73313,
    182367, 1538, 77181, 203860, 100441, 121227, 66346, 71185, 26027, 134309, 45942, 102274,
    78930, 60483, 127585, 26601, 19902, 217434, 19954, 155502, 194738, 117853, 47488, 3746,
    246363, 46955, 182275, 183021, 105957, 93259, 174712, 218643, 3935, 43837, 201907, 30146,
    34902, 204060, 90113, 198760, 184326, 182470, 99746, 35691, 82639, 19570, 98972, 1256, 59813,
    25620, 8255, 41196, 209249, 120371, 60837, 112470, 162306, 206420, 19042, 188795, 115208,
    18568, 194756, 24646, 73374, 46096, 134381, 137630, 205565, 164764, 3084, 109270, 84728,
    35369, 96316, 52735, 211266, 138497, 2369, 67007, 54453, 3345, 128972, 118538, 127881, 52273,
    66574, 160477, 61180, 32629, 194126, 3509, 39178, 10424, 101739, 159604, 182451, 164888,
    32322, 60662, 74090, 127941, 40174, 4051, 39978, 127504, 62096, 129799, 90739, 91385, 255441,
    248140, 152316, 264292, 62297, 242661, 119418, 140586, 260412, 225792, 42814, 217582, 169867,
    169618, 20636, 242929, 103599, 246439, 240404, 236779, 74911, 39485, 122842, 145896, 150315,
    13537, 85349, 182588, 80138, 176014, 183641, 14093, 93892, 232506, 167544, 169765, 204716,
    144002, 161124, 37158, 21421, 169807, 176345, 116945, 242086, 265030, 67483, 219719, 173822,
    198679, 14590, 264973, 56893, 194687, 148572, 204951, 213806, 111364, 48931, 37413, 233051,
    166302, 136222, 43238, 146123, 172009, 97204, 229685, 57210, 153783, 144597, 161674, 182812,
    201111, 63386, 225028, 105069, 238610, 218061, 168257, 105231, 76260, 234463, 83888, 182883,
    210646, 112027, 112074, 176184, 174333, 166884, 211126, 145370, 58992, 16738]
private theorem eq25 : m24 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (4, -1, 3) (0, 1, 1) c25 =
  m25 := by decide +kernel
private noncomputable def c26 : List Nat :=
  [44108, 59097, 42305, 64941, 6830, 27931, 22232, 118209, 25029, 97484, 59260, 102059, 59140,
    91757, 189694, 41244, 59272, 117560, 95892, 17579, 184444, 7589, 78780, 68135, 81261, 219231,
    127954, 33995, 60189, 40332, 59985, 136734, 72443, 31356, 91859, 113048, 68032, 69201, 51229,
    184454, 214382, 167943, 52632, 138418, 212482, 224432, 64250, 151225, 121033, 194785, 128874,
    35663, 121650, 216853, 165471, 85806, 116539, 214309, 212443, 148559, 21607, 33140, 29101,
    155631, 220064, 210986, 135653, 200573, 255834, 159560, 241156]
private theorem eq26 : m25 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -1, 7) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [27931, 59096, 25037, 42305, 367, 7053, 176243, 59235, 59368, 126893, 16942, 169468, 44217,
    17157, 41145, 1066, 17100, 34562, 45258, 60315, 41020, 43918, 124912, 17830, 31887, 59585,
    101962, 117560, 183214, 145615, 33995, 170063, 1311, 17579, 45201, 1237, 45068, 7701, 59708,
    81046, 233163, 19634, 60377, 64385, 51991, 158990, 18603, 184817, 149443, 219231, 102997,
    59972, 64271, 40332, 193598, 7591, 168965, 129513, 1897, 71120, 176695, 92230, 221348, 121280,
    198738, 34777, 46030, 87762, 46757, 33795, 129666, 35482, 66519, 66239, 52995, 24707, 175900,
    102968, 231221, 115871, 36334, 231403, 247079, 20710, 165471, 122764, 260924, 131133, 214309,
    21282, 122995, 245357, 123188, 186283, 225990, 248517, 111405, 100254, 15254, 183488, 243598,
    15339, 21607, 153926, 172214, 200573, 98906, 260443, 187092, 156285, 237043]
private theorem eq27 : m25 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -3, 5) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [59096, 118209, 64941, 102059, 59260, 59368, 59234, 59272, 91757, 17315, 239186, 595, 8325,
    176243, 1066, 78780, 230376, 129283, 117560, 167220, 59901, 119546, 45105, 1311, 145475, 7701,
    124912, 200629, 22995, 128839, 23443, 52986, 145615, 51335, 59985, 91859, 34562, 45258,
    184444, 8143, 718, 113048, 233163, 86358, 51991, 134485, 164442, 35322, 150543, 99373, 151529,
    2542, 88167, 164649, 195054, 127954, 140246, 60189, 45068, 44842, 65180, 34079, 7589, 84418,
    64385, 66307, 113830, 24589, 221348, 206027, 113327, 52485, 96272, 167943, 46030, 172818,
    86669, 224432, 96330, 64250, 81261, 66518, 52995, 85037, 61919, 121033, 60644, 23579, 121650,
    164910, 216853, 260190, 231403, 39426, 181305, 165396, 152561, 165471, 85806, 214309, 21173,
    62711, 148559, 194548, 148591, 112710, 57114, 137471, 15339, 166406, 144555, 37734, 153926,
    240744, 246829, 220065, 249319, 135653, 159560, 175541]
private theorem eq28 : m25 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -1, 5) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [44108, 59097, 42305, 6830, 27931, 22232, 97484, 25037, 176243, 59368, 16942, 7053, 189694,
    59272, 17157, 1066, 126893, 17100, 95892, 60315, 124912, 78780, 45015, 45258, 7701, 117562,
    119546, 40450, 1077, 41145, 34562, 41020, 101962, 81046, 233163, 176830, 219231, 102997,
    33995, 59972, 64271, 170063, 40332, 1311, 17579, 45201, 184444, 8143, 84418, 150289, 184454,
    129513, 1897, 60377, 71120, 64385, 167904, 1678, 34777, 46030, 184817, 33795, 52632, 212482,
    96330, 151225, 35482, 81261, 128874, 35663, 119064, 127954, 81097, 122373, 102968, 115871,
    62203, 247079, 20710, 260924, 212443, 196283, 111405, 21607, 33106, 200573]
private theorem eq29 : m25 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -3, 7) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [30839, 25037, 100709, 16825, 63764, 33961, 72377, 126893, 33558, 31892, 28497, 16942, 38517,
    184548, 44217, 359, 29580, 28168, 107649, 44351, 59234, 78196, 40777, 176243, 127410, 86142,
    63947, 17332, 17218, 44357, 70601, 17100, 22747, 59368, 41046, 40524, 41113, 127328, 22418,
    41020, 101962, 170045, 34001, 72751, 159750, 112931, 182929, 102101, 72827, 69025, 68440,
    120699, 211163, 1106, 179111, 7701, 124956, 22874, 169468, 167688, 225605, 31817, 164096,
    124912, 65153, 60203, 1066, 184259, 193227, 17794, 72847, 146798, 189636, 183231, 68408,
    34562, 30963, 22763, 210797, 31360, 18299, 29537, 79752, 30922, 60315, 72900, 28721, 44740,
    40553, 140246, 72753, 45105, 25393, 45258, 43498, 45068, 65057, 65370, 84418, 233163, 23234,
    164576, 7061, 64271, 41145, 1214, 25544, 1132, 206405, 51057, 17830, 59821, 64371, 64385,
    96272, 232887, 78740, 59972, 18232, 70322, 193598, 120850, 45201, 98972, 25452, 1140, 34335,
    115338, 42556, 71120, 38668, 120371, 85684, 1538, 99437, 32457, 46535, 23380, 101717, 32133,
    129551, 46955, 248994, 170063, 18307, 17579, 149929, 164211, 77009, 19634, 159449, 170431,
    1682, 176828, 99013, 19723, 134309, 78930, 34777, 18603, 60507, 152168, 121923, 105852,
    182393, 197454, 172821, 81640, 109096, 173789, 73835, 96647, 11205, 32563, 26762, 73940,
    183302, 233247, 107329, 11403, 10424, 142232, 11560, 221377, 108131, 175978, 127720, 158592,
    73463, 78383, 4051, 173217, 108090, 102997, 71713, 82625, 51483, 970, 91647, 45232, 184654,
    59649, 120886, 168965, 117707, 41196, 102334, 8714, 210908, 18570, 175056, 46468, 79942,
    142136, 45444, 53541, 24646, 23062, 87762, 68861, 184817, 46757, 151167, 100450, 232242,
    10959, 182415, 9434, 129988, 174531, 130001, 149418, 11004, 46874, 96588, 96317, 3756, 211274,
    92689, 2369, 129666, 102842, 182275, 154761, 66471, 73902, 32579, 11921, 90007, 86570, 159121,
    115586, 172963, 74317, 150560, 130207, 169520, 183333, 160477, 53019, 39942, 11465, 61919,
    88128, 175900, 39178, 195435, 243866, 167892, 90113, 121033, 182470, 61203, 74346, 78496,
    54221, 157492, 85772, 4073, 232866, 62081, 102968, 115871, 183087, 74586, 264292, 168492,
    262957, 232309, 36349, 83092, 169618, 55388, 20710, 222781, 184117, 126128, 185828, 122764,
    126174, 103687, 110290, 237708, 150315, 210296, 190839, 160043, 148590, 171830, 111405,
    233051, 163223, 41706, 208194, 161561, 43205, 183455, 166294, 176357, 211807, 136208, 15238,
    183488, 98894, 123947, 123980, 240744, 15471, 213003, 30665, 144811, 172214, 247218, 30675,
    158851, 158167, 67764, 49599, 57867, 155024, 240924, 172373, 200573, 33402, 172389, 144977,
    111824, 16119, 27807, 97773, 182883, 83932, 98906, 101598, 95592, 219076, 231023, 124464,
    140164, 133835, 172634, 192123, 105734, 158873, 85604, 222081, 84253, 265062, 208733, 264206]
private theorem eq30 : m24 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (4, -3, 1) (0, 1, 1) c30 =
  m30 := by decide +kernel
private noncomputable def c31 : List Nat := [6786]
private theorem eq31 : m30 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -5, 3) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [6786]
private theorem eq32 : m30 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -7, 1) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat := [6786]
private theorem eq33 : m30 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -5, 1) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [12, 30867, 25167, 27931, 29124, 178294, 42334, 95798, 78321, 44203, 7053, 63784, 70317, 6996,
    97983, 158467, 24044, 65016, 212797, 253, 33995, 59231, 63921, 59708, 170138, 155305, 67995,
    72666, 170072, 160018, 208754, 42024, 183740, 51149, 217304, 7462, 168821, 1273, 73107,
    222450, 107595, 151225, 19570, 86041, 192263, 65325, 69019, 114284, 174442, 60026, 32002,
    147877, 107712, 164548, 19169, 114494, 137630, 35413, 142377, 3329, 29271, 4004, 229288,
    106004, 204060, 164865, 10573, 159497, 121679, 244517, 68226, 43238, 200509, 124035, 177888,
    212711, 97294]
private theorem eq34 : m30 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -7, 3) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [59096, 22351, 6861, 63766, 33961, 16942, 22710, 59234, 31892, 22305, 155307, 44182, 42334,
    28497, 167688, 59368, 7079, 22747, 217304, 40777, 17100, 127328, 44291, 67995, 22418, 44217,
    45258, 45143, 208754, 72751, 25393, 1784, 34562, 7407, 134183, 7701, 69025, 42189, 1066,
    25269, 182929, 239186, 164096, 113048, 59774, 95891, 692, 31832, 8162, 22999, 44693, 169468,
    1132, 73107, 145475, 34079, 124912, 33665, 8255, 1214, 60300, 225605, 146666, 170138, 40553,
    64267, 45105, 98972, 18376, 100399, 117560, 183740, 24241, 44804, 167220, 8404, 24198, 189636,
    72753, 25909, 65057, 51149, 7939, 140246, 76999, 25544, 17830, 59813, 180193, 183214, 84418,
    25523, 18307, 38590, 192263, 44988, 45068, 65180, 25452, 233163, 77181, 128839, 172861, 99437,
    194215, 158990, 23380, 183791, 54151, 61254, 164025, 59649, 1140, 91704, 100406, 51991,
    100441, 8805, 221348, 164442, 35322, 19169, 134309, 168984, 232887, 125146, 60507, 101717,
    151529, 173046, 81640, 189995, 173789, 151167, 2389, 52986, 53985, 196978, 11481, 164879,
    210993, 260814, 71713, 66141, 51118, 18344, 45220, 96226, 141204, 81691, 86358, 19634, 51650,
    51670, 60808, 85684, 1527, 1538, 1946, 162306, 167904, 19042, 45326, 188795, 92230, 163363,
    170305, 18570, 136107, 46535, 79942, 32124, 99373, 102274, 109577, 189278, 152168, 26601,
    73374, 46757, 20009, 64465, 115681, 77284, 205565, 73835, 86547, 78104, 35361, 26676, 47474,
    3746, 52735, 142377, 182275, 164774, 2414, 160477, 85033, 88128, 90113, 61203, 18777, 195054,
    74090, 53282, 99740, 159497, 54221, 73463, 108186, 4051, 102968, 112449, 45232, 183772,
    218665, 9643, 120371, 168016, 66717, 51725, 142090, 115208, 77049, 175056, 155402, 170432,
    26045, 23062, 164592, 32165, 19284, 46096, 129925, 78054, 100450, 134381, 84901, 137630,
    164764, 10011, 46874, 224432, 65496, 69302, 96316, 211274, 101207, 52750, 66471, 134590,
    160420, 32579, 66519, 3449, 52995, 66574, 145689, 115640, 24442, 3509, 195435, 10424, 102911,
    109461, 18705, 60629, 109484, 10573, 74346, 138251, 78126, 81117, 39978, 232866, 127518,
    115871, 12284, 183087, 217566, 74586, 88411, 264949, 165193, 260171, 177052, 260190, 181077,
    55244, 231403, 39426, 195841, 20710, 13163, 171205, 183882, 199213, 190740, 165526, 158634,
    122764, 126174, 74911, 4909, 264376, 74938, 244275, 39485, 122842, 210296, 261256, 171313,
    64748, 137062, 224453, 173259, 139143, 131133, 116550, 201240, 214309, 56229, 196116, 43041,
    98838, 256021, 196174, 165866, 176329, 161124, 37158, 21421, 116889, 169807, 186283, 165955,
    30443, 161247, 242086, 247395, 219719, 48666, 14590, 5796, 225990, 264973, 194548, 56893,
    112710, 132236, 37413, 166214, 172009, 136229, 67642, 183488, 208286, 252786, 168234, 254457,
    243590, 15339, 200514, 237971, 57288, 221851, 166406, 250836, 144597, 123984, 189419, 182812,
    240744, 104939, 113723, 205120, 132924, 220065, 63415, 218061, 177947, 49599, 173863, 76260,
    33402, 98910, 226207, 95592, 179423, 219076, 168704, 187092, 237043, 192123, 173922, 182902,
    145370, 80655, 145417, 89638, 22166, 218585, 222604]
private theorem eq35 : m24 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (4, -1, 1) (0, 1, 1) c35 =
  m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [20, 22281, 50275, 100709, 22393, 44129, 67, 6996, 59260, 63990, 164000, 120504, 91504, 59388,
    225598, 196868, 34001, 70716, 59272, 28168, 212797, 39839, 173947, 102059, 230376, 8073,
    68440, 24136, 59901, 44948, 60026, 31360, 59848, 24567, 51335, 68813, 1318, 22763, 134219,
    170045, 124997, 175026, 99461, 150543, 158571, 159826, 163968, 183227, 164189, 80710, 86033,
    167259, 31515, 91859, 102180, 66028, 115338, 64385, 112848, 71185, 150941, 106551, 41278,
    117853, 46955, 193621, 43837, 2542, 71306, 88167, 54540, 99746, 12069, 60189, 69019, 43498,
    23197, 168821, 25460, 41196, 204028, 71147, 108031, 206420, 113828, 2973, 138367, 216894,
    78930, 198738, 60483, 127585, 47488, 170522, 136654, 81261, 52273, 61180, 32629, 66577, 34902,
    82429, 39178, 85112, 204060, 157378, 182342, 164661, 9574, 121650, 129799, 90739, 82625,
    264292, 140586, 260412, 217582, 103599, 246439, 236779, 14093, 210390, 204716, 224702, 116945,
    123212, 67483, 196283, 202599, 148572, 56951, 57210, 184394, 220478, 153926, 63386, 180435,
    6693, 57880, 174333, 260443, 166884, 150251, 124466, 16738]
private theorem eq36 : m35 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -1, 3) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [6786]
private theorem eq37 : m35 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -3, 1) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [6786]
private theorem eq38 : m35 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -1, 1) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [25037, 42305, 100709, 22393, 16825, 63910, 367, 22784, 6996, 63986, 40524, 126893, 107649,
    72379, 28168, 196868, 17157, 120504, 39839, 28051, 59388, 17218, 176243, 98116, 78196, 30922,
    34001, 86142, 163968, 225598, 7061, 68440, 70601, 43498, 212797, 72900, 134219, 95861, 141084,
    25359, 41020, 60026, 31360, 43918, 31982, 65370, 41145, 17579, 141796, 7356, 170045, 79752,
    81046, 60377, 38668, 46955, 78740, 183231, 59972, 170063, 68408, 69019, 45201, 149929, 23197,
    34335, 115338, 109210, 71120, 182367, 64385, 112848, 164548, 19723, 60483, 184817, 117853,
    3935, 121033, 173217, 86041, 167259, 70322, 120850, 168821, 174436, 22763, 22874, 31887,
    41196, 125172, 207088, 159449, 60837, 8714, 10849, 206420, 206445, 46420, 121227, 102382,
    176828, 46468, 150941, 19160, 121280, 201891, 198738, 24646, 18603, 164576, 217434, 19954,
    114494, 68398, 155502, 174531, 25867, 2369, 129666, 154761, 11205, 26762, 107329, 11403,
    200140, 43837, 175900, 34902, 39178, 229288, 159600, 152107, 92524, 102997, 82625, 231221,
    255441, 264292, 103599, 251913, 247079, 236779, 150315, 190839, 217811, 168569, 122949, 21282,
    176345, 123188, 116945, 256414, 123212, 215882, 135422, 202599, 148572, 171830, 111405,
    233051, 27552, 114086, 245068, 184134, 153926, 30665, 172214, 247226, 240924, 239570, 200573,
    21861, 174333, 166884, 124466, 16738, 246319]
private theorem eq39 : m35 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -3, 3) (0, 1, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [44108, 27931, 6861, 42305, 22350, 22393, 25037, 100709, 63764, 16825, 22784, 155305, 44182,
    6996, 38517, 16942, 22502, 158467, 126893, 7053, 163968, 59231, 176243, 98116, 63921, 31892,
    42334, 217304, 44351, 253, 78196, 28168, 59368, 68969, 65793, 33995, 41113, 59235, 30922,
    33961, 65016, 212797, 17157, 17100, 40524, 67995, 120504, 127328, 159750, 34001, 22418,
    102107, 170045, 44479, 208754, 101962, 69025, 135850, 42024, 124956, 147516, 31824, 68440,
    7061, 1066, 72900, 210797, 179111, 141774, 31360, 95861, 7701, 72847, 59708, 207352, 170138,
    97983, 41079, 156438, 25359, 140246, 7462, 124912, 65057, 51149, 207076, 8162, 29537, 233163,
    8255, 40450, 173988, 69019, 43498, 60315, 22763, 31887, 59972, 64271, 40332, 192263, 70322,
    1132, 45258, 1318, 23197, 73107, 33768, 41020, 60026, 7591, 84418, 99437, 198738, 117853,
    46955, 121559, 189636, 72753, 86041, 41145, 65325, 91647, 24520, 1237, 30963, 1256, 174436,
    1140, 34335, 65370, 91784, 40553, 114312, 1897, 115338, 109210, 85684, 64385, 170291, 176828,
    19169, 101717, 121422, 220549, 46757, 114494, 33795, 11147, 3756, 11161, 2369, 151225, 130207,
    121033, 182470, 108131, 93353, 60662, 159169, 108090, 102997, 59388, 19570, 170063, 18307,
    17579, 193598, 120850, 45201, 149929, 98972, 81650, 168821, 117707, 41196, 102334, 125172,
    159449, 71120, 182367, 167904, 170220, 112848, 18568, 66346, 68614, 38801, 8586, 107712,
    164548, 163737, 53541, 96272, 78930, 18603, 23380, 46030, 121923, 180823, 81640, 51903,
    184817, 26122, 155502, 52632, 137630, 73835, 174531, 164764, 11072, 109270, 3143, 96316,
    142377, 129666, 66471, 35482, 11205, 2414, 26762, 93259, 174712, 90007, 179542, 3329, 67007,
    128972, 172963, 164888, 32322, 74346, 229468, 152107, 159497, 127941, 81097, 122373, 170671,
    127504, 62081, 102968, 92524, 47681, 211328, 82625, 115871, 12251, 255441, 264292, 260171,
    247079, 20710, 122764, 260924, 150315, 169807, 176345, 123188, 171632, 166166, 166294, 214342,
    136222, 43238, 75790, 21607, 189419, 218061, 247226, 215473, 76260, 200573, 97375, 182883,
    158873, 50139, 84253, 16738]
private theorem eq40 : m24 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (4, -3, 3) (0, 1, 1) c40 =
  m40 := by decide +kernel
private noncomputable def c41 : List Nat :=
  [22281, 97484, 25167, 196868, 115027, 76892, 6830, 63986, 184444, 40777, 31230, 1784, 78780,
    198919, 44291, 172725, 60203, 95892, 1077, 45015, 31356, 119682, 44740, 158990, 39839, 6877,
    189694, 18344, 102180, 45143, 184426, 85675, 81422, 117562, 175026, 150289, 184454, 157227,
    38668, 8822, 45942, 205565, 96330, 169520, 113877, 53142, 128874, 203170, 70797, 258980,
    210296, 165955, 239464, 174790, 221780, 49379]
private theorem eq41 : m40 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -5, 7) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [12, 25167, 95798, 184548, 63976, 31817, 44217, 72666, 127410, 70928, 17179, 40777, 225605,
    141796, 22874, 78753, 68454, 32002, 44146, 17218, 167688, 113300, 184426, 85675, 81422,
    120685, 31230, 60203, 86052, 25393, 25544, 25452, 17830, 150289, 109049, 42556, 38668, 175056,
    32457, 155402, 9434, 47508, 35413, 102828, 128868, 258980, 132250, 183455, 200509, 124035]
private theorem eq42 : m40 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -7, 5) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [22281, 196868, 184548, 76892, 44217, 225605, 141796, 40777, 17218, 1784, 44291, 172725, 60203,
    1077, 34562, 119682, 17830, 24241, 44740, 138026, 175056, 32457, 158990, 232887, 3084, 39839,
    78740, 25544, 102180, 45143, 25452, 19634, 42556, 38668, 120371, 1527, 60837, 1538, 8822,
    45942, 2335, 19902, 9434, 205565, 96584, 169520, 113877, 221377, 74586, 210296, 214309, 37158,
    21421, 165955, 37413, 119662, 172214, 173863, 57867]
private theorem eq43 : m40 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -5, 5) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [22281, 97484, 25167, 95798, 115027, 7113, 184548, 63976, 76892, 44217, 6830, 72666, 59987,
    78780, 141796, 113300, 7873, 68454, 172725, 60203, 1077, 45015, 31356, 120685, 184454, 149882,
    175056, 32457, 74102, 39839, 31230, 95892, 102180, 119682, 184426, 85675, 81422, 117562,
    150289, 109049, 42556, 38668, 38982, 45942, 9434, 35413, 32579, 73990, 221377, 53142, 109486,
    128874, 174790, 221780, 181845, 15471, 172214, 30711]
private theorem eq44 : m40 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (8, -7, 7) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,7,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,5,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,7,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,5,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (3,3,5) (4,3,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,3,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,1,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,3,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,1,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (3,3,5) (4,1,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 17 23 dirs17 dirs23 (3,3,5) (4,3,1) (0,1,1) R07.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done14 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,3,7) (0,1,1) R07.union m13 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,1,5) (0,1,1) R07.union m13 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,3,5) (0,1,1) R07.union m13 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,1,7) (0,1,1) R07.union m13 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq17
    sp17
private theorem done13 : Certified 17 23 dirs17 dirs23 (3,3,5) (4,1,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done1 : Certified 17 23 dirs17 dirs23 (3,3,5) (2,1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done13
private theorem done18 : Certified 17 23 dirs17 dirs23 (3,3,5) (2,-1,-1) (0,1,1) R07.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done20 : Certified 17 23 dirs17 dirs23 (3,3,5) (4,3,-1) (0,1,1) R07.union m19 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (3,3,5) (4,1,-3) (0,1,1) R07.union m19 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 23 dirs17 dirs23 (3,3,5) (4,3,-3) (0,1,1) R07.union m19 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (3,3,5) (4,1,-1) (0,1,1) R07.union m19 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done19 : Certified 17 23 dirs17 dirs23 (3,3,5) (2,1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done21
    done22 done23
private theorem done26 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-1,7) (0,1,1) R07.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-3,5) (0,1,1) R07.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-1,5) (0,1,1) R07.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-3,7) (0,1,1) R07.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done25 : Certified 17 23 dirs17 dirs23 (3,3,5) (4,-1,3) (0,1,1) R07.union m24 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-5,3) (0,1,1) R07.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-7,1) (0,1,1) R07.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-5,1) (0,1,1) R07.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-7,3) (0,1,1) R07.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 23 dirs17 dirs23 (3,3,5) (4,-3,1) (0,1,1) R07.union m24 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-1,3) (0,1,1) R07.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-3,1) (0,1,1) R07.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-1,1) (0,1,1) R07.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-3,3) (0,1,1) R07.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 23 dirs17 dirs23 (3,3,5) (4,-1,1) (0,1,1) R07.union m24 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-5,7) (0,1,1) R07.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-7,5) (0,1,1) R07.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-5,5) (0,1,1) R07.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (3,3,5) (8,-7,7) (0,1,1) R07.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 23 dirs17 dirs23 (3,3,5) (4,-3,3) (0,1,1) R07.union m24 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done24 : Certified 17 23 dirs17 dirs23 (3,3,5) (2,-1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq24 done25 done30
    done35 done40
private theorem done0 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,0,0) (0,1,1) R07.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done24

theorem complete : Certified 17 23 dirs17 dirs23 (3,3,5) (1,0,0) (0,1,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo2.R07.PosX

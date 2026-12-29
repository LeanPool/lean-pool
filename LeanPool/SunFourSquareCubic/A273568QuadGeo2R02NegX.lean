/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R02Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R02.NegX
/-- Packed bitset 0 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask0 : Nat := sunMask% [
  "ffffff6ef6f7fafaabeef7e72e22afaa2ab3fafff32aa3a32aaff33b33b3ffffff7ff7ffbfbbfb2e22a7fa",
  "2aff3f33b32a6fa3g12/e6f6f7f2f2a3fffffff22fafaababba222a3a2a6b3b222f3a222a3a226a3f7f7f7",
  "ffaaabfffffff222ffa622a3b26fa3g13/6f6fff2f6bf2af7ef6626afb337bf6226af22a6ff2226fff7f7f",
  "f2226ff77f7ffffffffa226afff26fffe66ef236fag13/56f6f5f0f4813af7f33226afd88c991004819a8c",
  "a93004f11026819f9d9bdffddddfcc89fffffff626ff140481704f8g13/46f4f5f1f9f16ef7f7466cff80c",
  "0f302c0f102f0f110f0f51040f10040f35ff5f58fe8f91041f1f2f2ff0454ff084ff3g13/7f5f5f4f5c5ff",
  "ffff7664cfe44fd5efcfdd77d5dd6444f5f557d56444c775f5dfffdddd644cc5f666ff6444c56fcg15/46f",
  "4f5f3f19f2af3e3ffffff82ff9982f0a35ff1918af8f9ffffff13f1d357ffd59ff99902f0f1f2f6ff06f18",
  "122ffa3g12/57f5fdf9f9d93bf3ff133f9fffffff733bb3139191ffffff1111911511d355f5d59f9999151",
  "391f373ff1731d1515fd3g12/57f5f5f4f081eaf3e362f08ff130914474c753b9914475f5f83081f4f083f",
  "fffffcfb88d607081f2b2g134/77fff7ffffff3bfffff3bfff919f9f139f919f9f9f119ff1199f9111df93",
  "55ffd7bf9f99119f91f3bfff159f9515df93g12/47f7f7f4f5c77ef7e7cf65cfe667f74445c767c5c7eccf",
  "ff5f45c7444fe777f7f7cffdfffffffff667ff4c4fc766efe7g12/56f4f5f2f2a3baf3e31230ff903091ff",
  "ffff12b0c198a9f93222a31f20835ff7f59fa889142081f222ff542081106f83g12/77f4f5f1f1912bf3ef",
  "23f08fe544d521448363c18123f0f1f3c0812110837dffd5bf888921f48ff722ff250081g18/67f6f7f1f0",
  "813bf7f3ffffff818891ffffff9391914580f941c08127a2a377f7ff8f8889119f91f7a6ff45dfc5g18/47",
  "f5f5f0f081ffffff02208f81049100008122a2a3ffffff88f88931119f55ffd58f88f98888f9faaaff151f",
  "91f04f83g12/46fcf7f4f8872afff30338ff80f8d3444ccf02f8830008f3ffffff182983dffddfffffff64",
  "6ce7f23aff446ccf00ff83g12/46f4fdf2f6ab2af3ebffffff8010fb0058894292894454fd02188900108b",
  "57f5fd8f9d89041089ffffff0410f9007fabg12/cefcfff8f88baafbeb8ab88fa8a89988a889ffffff88a8",
  "f9ffffff8caf8bfdfdfdcfeccd88ab8bfaaaff8ca88988ef8bg12/c6fcf5f0f0a1aaf3e38264ff8860b180",
  "c0b182c2b1a044f18040a1f04ff3d5f5f58fc8ff84c0a1f2f2ff8f40a1f84fa3g13/7f5fdf1f5d1fff7f73",
  "335ffb115d13175d13395d3ffffff3115d37115d775f5d5bf9fd97195d1f337ff351fd5315ff3g12/66f6f",
  "ff2f2af2af3eb2a22afffffff6222a362a2a32222f7f222a322a2a377f7f7affaab2222a3f222ff37f3b3g",
  "18/47f4f5fbf2f32bf3f3dbf8ff81f0f10500f10380f163aff30100f10100f355f5f5ffffff0540f1fbaaf",
  "f0500ff0f6ff3g12/cffcfdffff81afffeb8fa88f8f0893ffffffff88814f4cf5df4cc52f2ab3fffddfff8",
  "a891f0881ff2bff8f08894f4fcfffffff"]

/-- Packed bitset 1 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask1 : Nat := sunMask% [
  "ffffff6ef6f7fafaab6ef7e72a22afaa22b3fafff32aa3a32a2ff33b33b3ffffff7ff7f7bfbbfb2a22a7fa",
  "22ff3f33b32a6fa3g12/e6f6f7f2f2a3fffffff22fafaababba222a3a2a6b3b222f3a222a3a226a3f7f7f7",
  "ffaaabfffffff222ffa622a3b26fa3g13/6f6fff2f6bf2af7ef2226afb337bf2226af22a6ff2226fff777f",
  "f2226ff77f7ffffffff2226afff26fff666ef236fag13/56f6f5f0f4813af7f33226af988c991004819a8c",
  "a93004f11026819f9d9bdffddd9f8c89fffffff226ff140481304f8g13/46f4f5f1f1f16ef7f74664ff804",
  "0f30240f102f0f110f0f51040f10040f35ff5f58fe8f91041f1f2f2ff0454ff004ff3g12/77f5f5f4f5c5f",
  "fffff7664cfe44fd5efcfdd77d5d56444f57557d56444c775f5dfffdddd6444c5f666ff6444c56f4g15/46",
  "f4f5f3f19f2af3e3ffffff82ff9102f0a31ff1918af8f9ffffff13f1d357ffd59ff99902f0f1f2f6ff06f1",
  "8122ffa3g12/57f5f5f9f9d93bf3f7133f9fffffff3333b3139191ffffff1111911111d355f5d59f999911",
  "1391f333ff1731d1115fd3g12/57f5f5f0f0816af3e362f08ff130914474c753b1914475f5f03081f0f083",
  "ffffffcfb88d603081f232g134/77fff7ffffff3bfffff3bfff919f9f139f911f9f9f119ff1119f91119f9",
  "355ffd7bf9f99119f91f3bfff159f9511df93g12/47f7f7f4f5c77ef7e74f65cfe667f74445c767c5c7ecc",
  "fff5f45c74447e777f7f7cffdfffffffff667ff444fc7666fe7g12/56f4f5f2f2a33af3e31230ff903091f",
  "fffff12b0c198a9f93222a31f20835ff7f59fa889102081f222ff142081106f83g12/77f4f5f1f1912bf3e",
  "f23f08fe544d521048323818123f0f1f3008121108375ffd5bf888921f48ff322ff250081g18/67f6f7f1f",
  "0813bf7f3ffffff818091ffffff1391910180f101808123a2a377f7f78f8889119f91f3a6ff45dfc5g18/4",
  "7f5f5f0f081ffffff02208f81049100008122a2a3ffffff88f88931119f55ffd58f88f98888f9faaaff151",
  "f91f04f83g12/46fcf7f0f8872afff30338ff80f8d3444cc702f8830008f3ffffff1029835ffdd7ffffff6",
  "46ce7f23aff446cc700ff83g12/46f4fdf2f6ab2af3ebffffff8010fb0010890292894454fd02108900108",
  "b57f5fd8f9d89001089ffffff0410f9007fabg12/cefcfff8f88baafbeb8ab88fa8a89988a889ffffff88a",
  "8f9ffffff88af8bfdfdfdcfeccd88ab8bfaaaff8ca88988ef8bg12/c6f4f5f0f0a1aaf3e38264ff8060b18",
  "040b182c2b1a044f18040a1f04ff3d5f5f58fc8ff8040a1f2f2ff8f40a1f04fa3g12/77f5f5f1f5d1fbf7f",
  "73335ffb115d13135d13395d3ffffff3115d33115d775f5d5bf9fd93115d1f337ff351fd5315ff3g12/66f",
  "6f7f2f2af2af3e32222afffffff2222a322a2a32222f7f222a32222a377f7f7affaab2222a3f222ff37f3b",
  "3g18/47f4f5f3f2f32bf3f39bf8ff81f0f10100f10380f1232ff30100f10100f355f5f5ffffff0100f1fba",
  "aff0500ff0f6ff3g12/cffcfdffff81afffeb8fa88f8f0893ffffffff88814f4cf55f4cc52f2ab3fffddff",
  "f8a891f0881ff2bff0f08814f4fc7ffffff"]

/-- Packed bitset 2 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask2 : Nat := sunMask% [
  "g17/bfffff7g32/7g26/7g41/3g25/bffbg14/3fffbg19/77fffffffbffffff3g44/7g16/7fffff37g16/3",
  "ffffff7g11/7fbg132/3fffff7g17/3fffff7fffffdff5fffff5ff3fffff5g11/9ffffffffdfffff7ff3g2",
  "3/7fffffff7fffffffff7fffffff7fffffffffdg13/dfffffffffdfffff5fffffff7g32/bffffff7g23/bf",
  "ffffdg11/bfffff5g28/bbg31/3g11/3g17/55ffff75ffffdg11/dfffff77ffff7g39/7ffffbfffffffff7",
  "fffffffb3fffffdfdfffffffffbg11/dfdfff1g169/3fffbffffbfffdffffdfffffbg12/dffdf1fffffbff",
  "fff5dfffffffbg42/7g29/7g25/dfffffffff7g31/7fffffffff7fffffff7g12/7g22/5fff5f77g14/7g23",
  "/3g10/bfffffffff7fffffffbbfffff9ffffffff7ff3fffff5fffffdffffffff7g38/3fffff7g11/7g11/b",
  "ffdff9ffdg17/dffdfffff1ffffffffdg32/3g20/7ff7fffff3g14/7g20/bffffffffdfffff7g26/7fffff",
  "ff3fffffffff7f7g23/bfff3g17/7f3fffff7fffffffff7g22/bbg28/bfffffffffdffffbfffbfffffdg19",
  "/ddfffffffbbg31/bg27/bg13/dfffdfffffffbfffbfbg15/bg29/7f7fffffffff7f7fff7g13/5g11/dfff",
  "dfffffff5fffdg49/3g17/7g17/7fffffdg11/3g11/ddg166/bg11/ddg34/dg66/dfffff5fffff7g11/dg1",
  "1/7fffffdg15/"]

/-- Packed bitset 3 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask3 : Nat := sunMask% [
  "g151/bffbg140/bg177/bg14/dffffffffbg17/bg17/bg59/dg13/dg173/bg11/bg17/dg23/dg56/bg17/b",
  "ffffffdg11/bg17/bg169/bg41/bg20/bg194/dg74/bg24/dg86/dg140/bg49/bg39/bg113/dg19/dfffff",
  "fffbbg169/dg11/dfffdfffffffdg53/bg41/dg11/bg11/dg167/bg47/dg66/dfffffdg51/"]

/-- Packed bitset 4 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask4 : Nat := sunMask% [
  "g17/bg133/bg17/7g39/3g85/bg153/7fffff7g17/7g14/dffffffff7fffff7g20/dffffffff7g23/7g17/",
  "7fffffff7fffffffffdg13/dg15/5fffffff7g63/bfffffdg17/5g29/bg43/3g17/5dffff77ffffdg23/7g",
  "39/7ffffbg18/3fffffdg11/bg17/3g169/bfffbg37/3g11/7g51/7g29/7g25/dg41/7g17/7g111/bfffff",
  "bffffffff7ff3g92/dfffffdg35/dg32/3g23/7fffff3g14/7g20/bffffffffdg80/bg58/bbg38/dffffff",
  "ffbfffffdg19/ddffffffffbg59/bg13/dfffdg11/bg17/bg61/dg11/dfffdfffffffdfffdg49/7g17/7g2",
  "3/dg11/3g11/ddg281/dfffffdfffff7g29/dg15/"]

/-- Packed bitset 5 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask5 : Nat := sunMask% [
  "g151/bffbg14/7g39/7g68/7g16/bffffff7g13/bg132/7fffff7g17/7g14/dffffffff7g17/dg17/7g23/",
  "7g17/7fffffff7fffffffffdg13/dg15/5fffffff7g149/3g11/3g17/dfffff77ffffdg11/dfffff77ffff",
  "7g39/7ffffbg24/dg11/bg17/3g169/3g41/bfffffbg14/bg72/7g25/dfffffffff7g31/7fffffffff7fff",
  "ffff7g35/7fff5f77g14/7g23/7g28/bg18/bfffff5g14/7g71/dfffffdg92/7g20/7g20/bg41/7fffffff",
  "3g11/7g27/3g17/7f3fffff7fffffffff7g71/bfffffdg19/dffffffffbbg31/bg27/bg13/dfffdfffffff",
  "bg21/bg29/7f7fffffffff7f7fff7g13/7g11/dfffdfffffffdfffdg49/3g17/7g17/7fffffdg11/3g11/d",
  "g282/dfffffdg29/7g21/"]

/-- Packed bitset 6 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask6 : Nat := sunMask% [
  "g151/bg17/bfffbg28/bffffffbg67/bg417/bg17/bg35/bg43/bg98/bg18/bg17/bg187/bg314/bg18/bf",
  "ffffbg11/bg59/bg29/bg107/bg121/bfffbg59/bg83/bg481/bg172/"]

/-- Packed bitset 7 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask7 : Nat := sunMask% [
  "g13/bfbfbffffff7f33ffff7ff7fbfffb7ffff77fbg15/7ff7ffffbbfb7f37ffffffff7fb3fffbg17/7fff",
  "ff3fbf3fffffff3ffbffffffff3bbfbf3bffff7ffffffbffffbbfbfffffffffbbbbg14/bbbbf3g19/7fffb",
  "f7ff7ff7ffff3fbfff7ffffb37fffbbg15/7b37ff7ff7g11/7g14/7bg16/d7fffff1ffff7bffff733fffff",
  "ffffd55ffffbbfff75ffffddbfffdfbfffdfffffdfdg15/77bg28/7fdf77ff7f7777ffffff7ffdfddff77f",
  "fffdffdffdfddff7755f75ff5f7fffffff755ffffffff77d5ffdg20/5fffdf5f5g17/7ffdffd7fffff7d75",
  "fffddfffffffff7df7ffffdffdff5dffffffff7ffff7g18/d7f7fffbf3ff7ff3g15/3fbbb7ffff3g12/5ff",
  "bf75ffff5dffbfbfff7ffffffff77fff3fbg16/d7fffffffffbffffff733fbffffffff33fbf73g10/dd9fb",
  "f571ff35dfff5ffbfbb751fffffffff77bff151g31/3f37ff3bfffffffdf7dffffbff35f75ffffffbffff1",
  "bbffffffffb9fd7ff7g141/7g17/3g10/dbffb9ffffffd9g10/d3fff3fffff7ffffb9f1g11/5fff5d5g16/",
  "d7f7ffffffff7ff7f7ffffffff77f7ffffff77fff7fddfffdfdfff777ff77ffff7dg18/dffff7g126/7fff",
  "ff1fdfdfffbfff3fbbfff7fffff5dbff3fff3ffffffffddfff31bb3fdffffff99bff3g37/7fffff3f1fff7",
  "f3g11/7g11/35fd5ffdfddbfffffbf7ff7ffdfdbb97fdfffffffff7fdg22/7f7fff7f7f7g15/7f7d757ff7",
  "7fff7g12/7757fffffff7dfdfffffdfffffffff77dff7f7g25/bfffffffffbfbg15/bg17/bfbbbg31/bg19",
  "/dfffbfffbg19/df9b9fffffffdddffffbfbffbf9fbfffdfdff9db9fd9dfffffffffdf9fdfbg19/dfff9f9",
  "fbfbfbfbfbffbfffffffddfffdffffffd9bdffffffffdfbfbbg13/9bg10/db9f9g18/d7fdg13/3f3ffffff",
  "f7f7d3f1b9f7fff7f9fdffddfdbff7fff7fff5f5dff9fff5f5g12/b1f9g17/7fffff9fff1fffff7f33ffff",
  "f7ff7fffffff3bff3g13/75ff7ffffffff9ff9f99g10/d9ffdf7g17/7f7fff3f3fffff3fbfbb3fffffffff",
  "3bffbf7fff3f7f7ffffbffffbbbfbfff7f7fffbfbf3b7fffffffff7f3f3g30/7ffff7fffffffff7f7d5fff",
  "dffffff77g10/77fff7g12/7555ffffffff7ff5ff5g17/dg19/bfffff7g11/bfff7f7fffdfddff7f3bbfff",
  "fdffff9bbf7f1g11/99ffdg11/"]

/-- Packed bitset 8 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask8 : Nat := sunMask% [
  "g13/bfbfbffffffff77fffffffffbfffbfffff7g33/7g11/3g51/3fbfbf3g49/bbff3g36/7g11/77fffbg1",
  "9/7g173/7f7ff7ffffff7g22/dfffff5ff7fffdf7fffffffff5g10/d5g27/df5g19/7g31/df7fffffffdg4",
  "3/bg33/bg17/7fffff5g25/bg35/37fbffffffff3fffff7g11/ddffff77ff7fdfff5fffffff7g17/9g31/3",
  "f7fff3bfffffffff7ffffffff3g15/1fbfffffffffdfdg203/3fffff7fffffdf9g49/7g10/77f7fffffff7",
  "fff7g17/7fffff7g19/dg137/1g11/3ffbfff7fffff7ffff3fff3g13/77ff3fdg11/3g43/7fffff7g28/df",
  "ffffdg12/7ffffdg17/dg53/7ffffffff7g14/7g29/dg30/bfffffffffbfbg35/bfbg31/bg23/bfffbg21/",
  "bg10/dg12/9fbfffdfdfffffffffdfffffffffdfdfffbg31/bg109/7f7fffffff7f7f7f7g15/dg15/dfffd",
  "fffdg17/dg23/9fffbfffff7fbfffffffff7fffffff3fff3g13/7fff7g13/9g11/ddg263/7g23/dfffff7g",
  "11/dg17/ddg14/"]

/-- Packed bitset 9 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask9 : Nat := sunMask% [
  "g13/bfbfbffffff7f73g38/7ff7g10/77ffffffff7ff3g39/bg17/bg49/bbbfbg25/7ff7g24/bg19/7ff7f",
  "f7g26/7g24/3g10/73g17/bffff7g41/7g41/7f7g21/dg13/55ff5ffdf7ffffffffddffffffff7fd5g62/7",
  "fffffffdfffffffff7g10/dg12/7ffff7g25/bfbg47/bg33/bg27/bffffff737g16/bg11/ddfffffffff5d",
  "fff5g23/7g39/bg19/bdfffffffffbffffbbbg11/dg163/3g22/d9g11/7fff3fffff7fffffdg18/dg61/df",
  "ffffdg15/dg18/dg137/7g11/3fbg34/7bg165/7g47/75g11/dfffffdg16/7g25/bfffffffffbfbg15/bg2",
  "1/bg91/ddg12/dfffffdfdfffffffdfdfffffffffdfdfdg25/9fffffbfffffbg22/ddg14/bg14/bg11/dff",
  "fdg35/7fbg23/9fffffdffbg12/dfffdfffdfdg12/b5f9g23/9fff9fffff7ff7g16/bg18/7ff7ffffffffd",
  "ffdf9dg10/ddffdg25/7f3fffffffbfbf3g19/bg15/bfbfff7f7fffffff7f7g203/dg38/"]

/-- Packed bitset 10 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask10 : Nat := sunMask% [
  "g13/bfbfbffffffff33g19/7ffbg18/7g10/37g10/bbg27/3fbfbg25/3bg11/bfffffbfbg27/bbbffbg19/",
  "7fffff7g27/bg19/7fffff7g11/7g157/7ff7g35/dffffffdf7ffffffffddg10/dg24/7fffff5g34/7g18/",
  "7g47/7fffbfbg47/bg33/bg27/bfffffff33g16/3g11/d9ffff7fff7fdfff5fffffff73g11/bffff9g37/b",
  "g16/bffbg15/bfbg199/9g11/7fff3fffff7fffffff9g17/dg59/ddfffffdg34/dg137/1g11/7g17/3fff7",
  "g13/73ff7fdg11/3g149/7f7g31/7g13/777fffffff7ffffffffdg42/bfffffffffbfbg36/bbg51/dfffbf",
  "ffbg31/ddfffffbffffff9fbfffdfdfffffffdbdfffffffffdf9g23/dfffffffffbfffffbg23/9g12/bfbg",
  "14/bbg12/9g23/dg13/7g23/7fdfffffdfffffffff7fffffdfffffffffdg15/dg23/9fffffffff7fbg17/b",
  "bg20/7g13/9g11/d9g257/bg17/bfffff7fffffdfffffbfbg15/1g11/9dg14/"]

/-- Packed bitset 11 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask11 : Nat := sunMask% [
  "g13/bfbfbffffff7f77fffffffffbfffbg24/7ff7g10/77ffffffff7ff3fffbg38/bffffffff3fbfffbg17",
  "/bg14/bg16/bbff3g28/7ff7ffff7g10/bf7fffbg17/bf7ff7g29/7g24/3g10/777g16/bg46/7g32/df77f",
  "f7f77f7g12/dg11/dfffffdffff77ff5ff5f7ffffffff55ffffffff7fd5g62/7ffdg14/7ff7ffffdfffff7",
  "fffffffff7g30/bf3fffff3g15/bfffbfffffbg15/bfffffff5fffbfbfff7g15/bg34/777fbffffffff3ff",
  "bffbg11/ddfffffffff5dfff5ffffbbg12/7ffffff9g31/7f77ff3bfffffffdffdfffffffbfff5g11/3fbf",
  "ffffffff9fdg163/7g15/dfffffff9g11/3fff3fffff7fffffdf5g11/dg88/dg18/dg137/1fdfffffffff7",
  "fbbg10/dbg16/dfff37bfffdfffffff9bg48/3fff7f3g23/b7ff7g25/bg66/dg25/7g17/dfffffffff7fdg",
  "30/bg11/bg15/bg19/bfbg55/bfffbg19/df9b9g19/bfbfbfffdfdfffffffdfdfffffffffdfdg37/bffffb",
  "fffffffddfffdfffffffdg41/dg53/bf9b9g13/dfdg17/9fffdg14/bff9g23/9fffbfffff7ff7g16/bfffb",
  "g17/7ffffffffdff9fdg11/ddg287/ddffff7g17/5g11/ddg14/"]

/-- Packed bitset 12 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask12 : Nat := sunMask% [
  "g15/bg10/33g19/7g32/77g10/b3fffffff3g19/7f3g27/3bfbfffffffffbbf3f73ffff7f7g16/33ffffff",
  "fffbfff3g21/7bfffffffff7fbffff7g23/7ffff77fffff7g16/77fffff7ffffffbg128/7fffdfff7f7f77",
  "ffffff7fffffffff7fff7fffffff7d7ffff5ff7fffdf5fffffff755fdf7f7ffffdffffffff7g19/5f5fdg1",
  "4/7ff7fffffff7ffffff7ff5g13/5f7g10/5dfdf777fff5d5g29/bbffff3g25/bg13/7f3f7f7fff7g13/7f",
  "7fff7ffbffbffbbg23/dfffffff33fbg14/3bfb7fffffffdbff9f53ff3f5fff5fffffff53ff9f37ffff7bf",
  "fff9fffbg27/3f7fff3bfff77f7ffffffffbfb3ff7ff5fffbfffff1fbg15/3bbfffbg147/bg35/ddff9f5d",
  "ffbf7g11/9fffdfbfffff7dfbffdffbg30/7ff77ffff77f7fffffff7fff7ffdffffffff7fffff7f7fff7g1",
  "9/dfffffffff7g21/7fffffffff777g15/7fff7fffffffff7f7ff75f7fff7fffffffff777fdf777g13/7g1",
  "9/5fffffbfffff7ffffff7ff7fffffff3ffb3fffff1f7fff5f53ff3fdfff5fffffff1ffbfff3ffffdbfbg1",
  "34/df3g16/7g11/bfb3fffffffdfbfffd3g16/dfbfbffbbfffd9fbffdffb3g19/7fbfffffffff3fbffffff",
  "f7g27/bf3g13/7fffff3fffff7fffffffff7g22/bg33/dffdff9bf9fdf9fbfffdfdffffffff9dbdfffffff",
  "dd9fffbffbbg27/bfffbg24/bffbfffffffdbffbfdfffdfffffffbbbfbffffffffbffffbfffbg29/7f7fff",
  "ffffff7fffffff7fff7ffdffff7fffff55ff7f5fffdffffffffddfdf7g11/dg23/dfffdfffff7f3fffffff",
  "ff7fffffff3bff3fffffff59ff3f5dff7g13/9fff9f7fffff59ffffbfff3g248/bfffff7g11/bfffff7fff",
  "ffdfffff3g17/1dbfff3fffff9dbg13/"]

/-- Packed bitset 13 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask13 : Nat := sunMask% [
  "g26/3g65/bg58/bbfbg14/73g23/3g263/7g29/dfffffdg29/dg58/7g23/dg23/7g149/37g16/7g11/dfff",
  "ff77ffffdg17/37ffff7g44/bg15/bfbfff7g221/dg28/bg14/bg50/7g47/dg156/7g13/bg15/7g23/7g16",
  "1/7g11/bg17/7g23/bfffffdg40/3g59/3fffff7g72/dg34/ddfffffffbg32/bg36/bg70/7g29/7g77/3g1",
  "7/7bg16/7g29/59g263/7g17/7fffffdg29/7fffffdfbg13/"]

/-- Packed bitset 14 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask14 : Nat := sunMask% [
  "g15/bg10/33g19/7g32/7g11/bbfffffff7g21/bg27/bbfbg14/73g23/3bfffffffffbg38/bg71/bg138/7",
  "ff7ffffff7fffffffff7fff7fffffff7d7ffffdffffffdf7ffffffffddfffff7ffffdg28/5f5fdg17/7fff",
  "ffff7ffffff7g16/df7g15/777ffffddg29/bg45/7fbg21/7f7ffffffbffbffbg32/33fbg14/3ffbffffff",
  "ffdbffff7fffffdfff5fffffff57ffff3ffffffbffff9fffbg34/bg15/bfbbg17/bg205/dfffff7fffbg13",
  "/dfffffbg11/dg36/77g15/7fff7ffdg20/7g19/dfffffffff7g146/7g13/b3g14/3ffbg20/7fffffbfbg1",
  "36/3g28/bff3g14/3g29/bffffffff3g19/7fbfffffffff3fbfffffff7g27/bfbg13/7fffffbg15/7g56/d",
  "g12/9fbfffdfdffffffffddfffffffffdf9fffbffbbg31/bg36/bffffdg29/bg33/7f7fffffffff7g25/7f",
  "ffffffffdfffffffffdg39/dfffdfffff7fbfffffffff7fffffff3bg16/7g17/dg11/d9g263/7g17/7ffff",
  "fdg23/5g12/dbg13/"]

/-- Packed bitset 15 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask15 : Nat := sunMask% [
  "g26/3g65/bg61/bg14/73ffff7g18/3g263/7g28/7dfffffdg29/dg28/5g53/5g24/dg148/37g19/bfffff",
  "fffdfffff57ffff5g17/3g50/bg17/bg188/bg47/7g17/bg14/bg74/7g23/dg156/7g13/bg15/3g23/7g18",
  "4/dfffffd7g23/bfffffbg28/7g11/3g53/7fffff3g113/dffffffffbg32/bg35/dbg70/7g35/77ffff7g1",
  "7/7g35/dg11/3g29/7bffff5g23/7fffffdbg263/7g23/dg37/bg13/"]

/-- Packed bitset 16 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask16 : Nat := sunMask% [
  "g15/bg10/37g19/7g33/7g10/bbfffffff3g49/bbfbfffffffffbffff73g23/3bfffffffffbfff3g32/7ff",
  "ffff7g23/7ffff77g22/77g12/bg136/7f7ff7ffffff7g22/d7ffffdff7fffff7fffffffff7fffff7ffffd",
  "ffffffff7g19/5f5g19/7fffffff7fffffffffdg13/df7g13/dfffffff7f7g61/bg23/7g28/bbg31/33fbg",
  "14/7g11/dbffff73ffffdg11/7fffff77ffff7bffff9g31/3f7fff3bg15/bfb3fffffdfffbfffff1fbg17/",
  "bg187/ddffffffffbg13/9fffffbg54/77f7fffffff7fff7g17/7g25/dfffffffff7g21/7fffffffff777g",
  "15/7fff7fffffffff7fffffdfffff7fffffffff7f7fdf77g14/7g38/7g13/b3fffff9ffffffff7ff3g20/7",
  "g144/3g16/7g11/bff3g14/7g16/dfffbffffffff9ffffdfff3g21/bfffffffffbfbg35/bfbg19/bg38/bg",
  "33/dffdff9bfffff9fbfffdfdg19/dd9fffbffbbg27/bfffbg27/bffffffffbffffdfffdfffffffbfffbg1",
  "3/bfffbg29/7f7fffffffff7g19/7g15/dfffffffffdfdg13/dg23/dfffffffff7fbfffffffff7fffffff3",
  "bff3g13/7fff7g13/9fff9fffffffd9ffffffff3g248/bfffff7g11/bg11/dg24/dffff3fffff9dg14/"]

/-- Packed bitset 17 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask17 : Nat := sunMask% [
  "g23/73ff7ffff7ffffbfff37ff7ffbbfffbbg23/7ff7f7ffffff3f73g51/3fbb7b3g10/bfffffbbfff7fff",
  "ffffffbg14/bffbbfb3g28/7bf7fffffffff7ffff73f7ff33f7ff73g10/33f7ff7g12/7g12/77ff337g24/",
  "5ff7bf7ff7ff7fffdddff15f5bf9bfdff31d5ff9dffffbfffffdffdffdg17/3dd5bf7f7g26/77ff7f75ffd",
  "ffdfd5f75ff5f75ff5fffffdffffddffff77f75ffdf7dffdfffff5ffffffff7f55g29/5f7ffffff7ff5fff",
  "dfff7ffffff7ff5fd7ffdfdg13/dfdfffffdfffffff7ffffff7g32/3ff7ff3f7ffffffdfffffbbfbff5ff3",
  "f1bbfbf9ffffff3bfbff5ffff59ffbf97ff7f7ffffff3ff3ffbbfffbg30/dfffbffffffffbfbbff7d5fdff",
  "ffffddddffffffff5df5f5fffbfbg12/7ff9ffd9g31/3f77ff1bffffdff5ff5f7dff9f1fff5fdfffffffff",
  "3f3ffffffdff9fdfffff7g157/7fffff5dffff3ffb1ffdffff9dffffddffffbfff3fffff7fffffdf5g11/d",
  "dg32/7fff7fffffffff777f7ddffff77f5f7fdffffdffdff777ff77fffffdffdg14/7f7g30/7ffffffff57",
  "f5ffd5f5g15/dfdffffffff7ff7ff5ff7ffdffdg20/d5g25/5fffffffff7f1bff777fffdf5fff3f3fbfff3",
  "fbffddfff373fbfdffffffd9g47/7f3fff7f7ffffffdfddf7ffffff9fddf97fd5f9dfdfffffffff7ff7ff9",
  "fdff9g14/dg30/3f3ffffff7ff7ffff57f71ff1f13ff7f3g12/7f77ff5ffff5fffffffffdffffffff7f5ff",
  "fff7g24/bffffffffbffbg15/bfbfbg13/bfbfbg30/bbfffbg23/bg13/dfdffb9f9bdffdbf9ffffffbfddg",
  "11/dfdbffffbfffdfffffffffdddffbbfffbg23/bfffbffdffdg20/bdf9f9ffffffbg30/dffff9dfffbg33",
  "/dfffdfffffffdfdg13/dfdfffffffffdfffdfffdfffdg17/dg25/7fffffffff7f7fff575ffbff5ff3fdg1",
  "5/7ff7ff7dg10/77f7ffffffffbddfffbg137/7bffffdfffffdff5f737ffff33fff7f3g10/3ff3f7g12/75",
  "f5f7ffffff3d71ff1g28/3ffffffbfffffffddg13/37fddffffddff3f7ff3g11/97g13/ddg14/"]

/-- Packed bitset 18 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask18 : Nat := sunMask% [
  "g151/bg17/bg32/bg56/bg17/bg417/bg29/bg23/bg43/bg98/bg18/bg205/bffbbg310/bg14/bfffbffff",
  "fbfffffffbg63/bg29/bfffffbg71/bg23/bfffffbg103/bg17/bg39/bg23/bg22/bffffffbg53/bg457/b",
  "g23/bg172/"]

/-- Packed bitset 19 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask19 : Nat := sunMask% [
  "g24/3ff7ffff7fffffffff7ff7ffffffffbg23/7ff7ffffffff3ff3g56/bbg17/bg13/bg14/bffbbfbbg28",
  "/7bf7g15/3f7ff33ffff7bg11/3f7ff7g12/7g16/3bg46/95ffbfbbfffffddfffbdg10/dfffffdg17/3g16",
  "0/7ffffff7ff7ff7ffdg15/dfffffffdg14/7g32/3fffffbg15/bfbfffff3fbg15/bg11/bfbfff7g11/3g3",
  "8/dfffbg10/bbff7f7fffffffffdg10/5df5fffffbg14/7ff9fff9g31/3f77ff1bfffffffdff5fffffbfbf",
  "ff5g11/3ffffffffdff9fdg163/7fffff7fffffffffdfffffff9dg14/7g11/df5g11/dg33/7fff7fffffff",
  "ff777f7ffffff77fff7fffffffffdfff7fff77g23/7g140/5fffffffff7f1bff777fffdf5fffff3fbfff7f",
  "fffddfff373g10/d9g49/3fff7f7g11/7ffffffbffffb7fd5g20/9fdff9g47/7g17/7dfffff7ffff7g14/7",
  "fff5g23/7g32/bffffffffbffbg15/bfbg15/bfbg61/bg18/b9f9bdfffbfbffffffbfddg11/dg11/dfffff",
  "ffffdfdg31/bfffbffdg24/dfdg39/dg43/dg11/dfdg13/dfdg17/dfffdg17/dg25/7g16/77ffffffff3g2",
  "0/7fffdg10/7ff7ffffffffbdg142/7fffffdffffffff7f7f7g25/7f7g12/75f5fffffffffdfdff5g59/7f",
  "ddg10/7g15/7g14/dg14/"]

/-- Packed bitset 20 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask20 : Nat := sunMask% [
  "g27/7fffffffffbfff3fff7g35/7g11/bg57/3g17/bfff7fffffffffbg17/bbffbg49/7fffbg17/bf7g33/",
  "bg47/7g11/7dg74/7fff7f7fffffffff7fffff7f7fff7g10/dfffff7ff7fffff7fffffffff7g10/d7g29/7",
  "f7g17/7fffffffff7fffffdg15/dfffffffdg79/bg23/5fffffbg23/bg34/bffffffffbfffff7f7fffffff",
  "ffddg10/df5g27/9g31/3f7fff3bg18/3fffdg11/3fbfffffffff9fdg163/7g15/7ffffffffdffffddffff",
  "bfff3fffff7fffffdf5g12/dg36/7g10/77f7g29/7fffffffffdg47/7fffffffff7f7fffff7g17/dg17/7g",
  "27/dg35/7ffbfff7g10/3fffbg13/37ffbfdg55/7f3fff7f7g11/7g11/bffddg17/7ffffdff9g14/dg30/3",
  "f3g14/7ff7fff3f3fff7f3g14/7g29/dg30/bg11/bg15/bg17/bfbfbg31/bfffbg23/bg21/bfffffffbfff",
  "fffffdg12/dfdg19/dddfffbfffbg27/bg29/dg111/dg15/dfffdfffdg17/dg25/7fffffffff7ffffff77g",
  "29/7fffdg11/7f7fffffffffddg172/bg29/dg11/dfdg64/ddffffdfffff7g29/ddg14/"]

/-- Packed bitset 21 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask21 : Nat := sunMask% [
  "g24/bg29/bg35/bg77/bbg13/bg14/bffbbfbbg70/bg35/bg47/bg17/bg284/bfffffbg41/bg11/bfbg15/",
  "bg51/bg37/bg17/bfffbg31/bfffffbbg46/bg177/bffbg310/bbg32/bfbg61/bg54/bg167/bffbg33/bfb",
  "g32/bffffbg42/bbg16/bg74/bg38/bg40/bg150/bg53/bg161/bg23/bffbg26/bffbffbg35/bg83/"]

/-- Packed bitset 22 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask22 : Nat := sunMask% [
  "ff042caf00262f0f24afc8ac3f00g16/08fdff2024afcfbdff202f2f20247f00a4af10fcffffff2f22262f",
  "0825af88acff88a88f88ae8f8faaffffff8f89f88f8fac8f88ffff88af8fa8acg12/8fa8a89f88a8afbfbf",
  "bffbfbafabaa9f99b98fa8a8ff11354f54660f1f20ffffffcf10f00f9f208f9ffaff582f2f7226ff9fb8ff",
  "10a2bf363f1f1020af1238ff33f36f3622ff38218f1020ff33b32f32226f7f67ffffff3fb3f3ffffffafbf",
  "ffff3a226ff666ffbfbaff32a2af32323f32222fbf3a3f33f3af32232f3a23ff3f62fff0f00f0af21f1ff1",
  "1f11f10f2ff0ff8ff08f98f8ff88f00ff0f4af8ff8ff04f60f20f0bf23f2af98f83ff3f32fb2f20f08f10f",
  "0ff8g110/226fffffff8fffef1f133fff66ff2f8f3fafafffff0a2f1f333faf8fbfff222f4f6f6f1f022ff",
  "fffffbfbbffef666f1f0a2f0f822g111/0f201f0f220f0f608f0ff0ff0ff00f8f20dfdffdff2f300f2f66b",
  "fcfb8ffff220f2f615f4ff42fff38ff3ff36f6f661f1f310f0f20ff4f204f0023ff0f22ffffffef00f04f8",
  "f24cf88f8ffffffff2024ef8fb8ffffff4f6c647f22227f1038ff3bf3ffffffcf88234f00f0ffffff0f203",
  "24f4f742ff232ff81f0ff8f30ffffffff083f4f2034g12/0f24301f00306f547c3f33f32f22320f48392f2",
  "232g110/44ffdfdfef5f4f6f7f446f5f4cff5fcf6fdfccffff5cffff646fffdfffffccff5f646fff4f7f7f",
  "547f7f77ff7fe6ef5fcd6f5f446fff6f662f2f226f6ff62f2faf2ffff32fafe2afaffaff2f222f2f26afaf",
  "baff2ff22faf633f2f22afbfbe3f3ff32f2f332f6fffffbf22ff082f2f22f22f2f220f0120cfccfc4f8f30",
  "9f88ffff88a8ffffffbf9fb9ff08224f20f0ffffff2f1f387f7ff72f222f9f88a91f1139ff046fcf88ef4f",
  "0fff4f006f4f00ff4fff6fcf8cffff48ef5f317fefafffff006f6f206f5f006fff98ff7f33ffffffff4f08",
  "6fcfcfefff11310f012aaf2f222f0020ff00f08fffaa8f8cf8ff08208fa8acff8ff8ff0f228ff0a01fff20",
  "2f3038bf33f32f26220f0921ff1020ff81342f1236ff0f366f4034ffffff2f8fb4aff8fcff19352f2234bf",
  "9fbdff4ff62f20343f00f4ff103d3f33f72ff236ff5d75fffffffff026cff8ae1fff6faff8ae0ff0f72fff",
  "268ffcfefffc261ff0a7afffbefff1371fff371ff02e2ff03e3ff7f7efff26ffffff4ff476ff222fff326f",
  "ffffff3f22ff2f23ffffffffafafffff2aaf3f337fffffffff222f2f222f3f232f2f323fffffff3f3f3fff",
  "2a2f2f222g111/01210ff123ffff210f01af2f23f30f8f318f89f9ff0f211f2925af8fb9ff8dab2f23a35f",
  "45756f557dff33f32f23a72f2b238f8da9ff4f202f6f2f0fcff00f4f200f4ff04fcf248fcff8ffff312f6f",
  "26afefbeff4f221f6f201f5f312f5f783f7ff3afffba4f4ff10f5f2ffff1f18ff0fag10/208ff0f0ffff20",
  "g10/62aff224afffb8fff022ffffff9ff028aff238bffbfbafffaa8ff821cff0f0"]

/-- Packed bitset 23 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask23 : Nat := sunMask% [
  "ff04242f00262f0f24afc8ac3f00g16/08f5ff2024afcfbdff202f2f20247f00242f10fcffffff2f22262f",
  "0825af88acff88a88f88ae8f8faaffffff8f89f88f8fac8f88ffff88af8fa8acg12/8fa8a89f88a8afbfbf",
  "bffbfbafabaa9f99b98fa8a8ff11354f54660f1f20ffffff0f10f00f9f208f9ffaff582f2f7226ff9fb8ff",
  "10223f363f1f10202f1238ff33f36f3622ff38210f1020ff33332f32226f7f67ffffff3f33f3ffffffafbf",
  "ffff3a226ff666ffbfbaff32222f32323f32222f3f3a3f33f32f32232f3a23ff3f62fff0f00f02f21f1ff1",
  "1f11f10f2ff0ff8ff08f98f8ff08f00ff0f4af8ff8ff04f60f20f03f23f2af98f83ff3f32f32f20f08f10f",
  "0ff0g110/226fffffff8fffef1f133fff66ff2f8f3fafafffff0a2f1f333faf8fbfff222f4f6f6f1f022ff",
  "fffffbfbbff6f666f1f0a2f0f022g111/0f201f0f220f0f600f0ff0ff0ff00f8f20dfdffdff2f300f2f66b",
  "fcfb8ffff220f2f615f4ff42fff38ff3ff36f6f661f1f310f0f20ff4f204f0023ff0f22ffffff6f00f04f8",
  "f24cf88f8ffffffff2024ef8fb8ffffff4f64647f22227f10387f33f3ffffff4f08234f00f0ffffff0f203",
  "24f4f742ff232ff01f0ff8f30ffffffff083f4f2034g12/0f24301f00306f547c3f33f32f22320f48312f2",
  "232g110/44ffdfdfef5f4f6f7f446f5f44ff5fcf6fdfccffff5cffff646fffdfffffccff5f646fff4f7f7f",
  "547f7f77ff7f666f5f4d6f5f446fff6f662f2f226f6ff62f2f2f2ffff32faf62afaffaff2f222f2f26afaf",
  "baff2ff22f2f633f2f22afbfbe3f3ff32f2f332f6fffff3f22ff002f2f22f22f2f220f0120cfccfc0f8f30",
  "9f88ffff88a8ffffffbf9fb9ff00224f20f0ffffff2f1f387f77f72f222f9f88a91f1131ff046fcf88ef4f",
  "0fff4f006f4f00ff4fff6fcf8cffff486f5f317fefafffff006f6f206f5f006fff98ff7f33ffffffff4f08",
  "6fcfcfefff11310f01222f2f222f0020ff00f08fffaa8f8cf8ff08208fa8acff8ff8ff0f220ff0201fff20",
  "2f30383f33f32f26220f0921ff1020ff01342f1236ff0f362f4034ffffff2f8f34aff8fcff19352f2234bf",
  "9fbdff4ff62f20343f00f4ff103d3f33f72ff236ff5d75fffffffff0268ff8ae1fff6faff8ae0ff0f72fff",
  "268ffcfefffc261ff027afffbefff1371fff371ff0262ff03e3ff7f76fff26ffffff4ff476ff222fff326f",
  "ffffff3f22ff2f23ffffffffafafffff2a2f3f337fffffffff222f2f222f3f232f2f323fffffff3f3f3fff",
  "2a2f2f222g111/01210ff123ffff210f012f2f23f30f8f318f89f9ff0f211f2125af8fb9ff8dab2f23235f",
  "45756f557dff33f32f23272f2b238f8da9ff4f202f6f2f0f4ff00f4f200f4ff04fcf248fcff8ffff312f6f",
  "26afefbeff4f221f6f201f5f312f5f783f7ff3afffba4f4ff10f5f2ffff1f18ff0f2g10/208ff0f0ffff20",
  "g10/62aff224afffb8fff022ffffff9ff020aff238bffbfbafffaa8ff821cff0f0"]

/-- Packed bitset 24 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask24 : Nat := sunMask% [
  "ffa4ffffffeeff3ff5ffefeeg20/bffdffafefffeg12/6e4ffa0e4ff74g10/32eg15/aafffffeefffafabg",
  "16/afffaaffffbaefffbabg16/eefffafabg14/bbbbffffbfffffffff93ffffffefff3fe3g14/9fadff9ff",
  "bff58efffffffff9fbfff10a3fff6ffffb0f1ff1fbfffffffff7fe7fff8afffffffffb3fffff7bbff7feg2",
  "1/bfffff3aeafff6efffbfbfff3aaafffefeffbabag14/32abg15/0fffffffaff1ff3g14/8fffff98faff9",
  "8fafff0g10/04fffff7f7ffa3f2ff99g11/7f2fff8g119/ag12/efffffbg11/bg10/aeg11/bffffaafffff",
  "effffaag16/6effffeag117/9ffffffffaffffffff7g11/9facffdfffff3ff8ff3fffffdfbfffffaag11/c",
  "ffffbfffffffff7feeg134/5ff5ffffbbffffffff9fbdffffffff39ffff39bg18/7ffb9b1ff5g18/dg226/",
  "efffffffaeff7fffffafafffffffffafeeffafffff3fe6ffffffffbfbfff2ffeffffefffefag141/dfffff",
  "ffefff4g19/eg11/efffffffffefffff4fefffffefffefefffdg29/bbfffff3baff2fa2ff6fe6g10/aeffa",
  "efaff3ae6ffaaafffffffff2fb2g10/b3ff3abfffffffff66e6ffffafffffffffcdfffffffeffcffeffeff",
  "effffffffcffcfffcfcffddffffeeg10/cffefffefcfffffffffcg11/efeg23/eg11/eg11/efffffefffff",
  "6g17/7g11/eg17/eg14/b2fffff2efffffffff2g17/afffff7eefff33g17/eefffa3affff3bfffffffff3f",
  "bffffaag117/97fffff5fffffff3g14/9fffff9ff9fffff3g14/9dfbfff7f7fff7f7ffdg11/b3f7fffbg10",
  "/eg17/efe6ffffffffdfeffffffcfffff5ff6fefffffffff4fe6ffffe4g23/eg15/dfffffag12/bg11/ag1",
  "6/abg10/eeg10/aafffffbg11/bffff8afffffff"]

/-- Packed bitset 25 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask25 : Nat := sunMask% [
  "ffbg41/bfffffbg18/7ffffb3f7ff77g10/bbg16/bg31/bfffaaffffbfffffbfbg17/efffafabg14/bbbbf",
  "fffbg10/bg59/ceg29/efffffefffffffffbg13/eg27/bfffffffefffbfbfffbfbg27/bfag16/5g28/cfff",
  "ffdcfeg20/55fffff7f7ffe7f6ffddg137/bg12/eg46/aafffffeffffbg18/efffffag117/bg29/9fbdffd",
  "fffffbffbg10/bfffffabg11/cffffbg168/dg35/7fffdf5g268/efffffffffaffeffafffffbg11/bfffff",
  "3ffeffffefffefag201/4fefffffefffefffffdg30/bg12/aeg16/beffeffaffffffffefafffffffffefba",
  "g10/bbfffbbfffffffffeeeeffffeg24/eg14/dffffffcfcffffffffeg11/cffefffffcfffffffffdg11/e",
  "feg35/eg11/efffffeg35/eg17/eg15/3g66/effff3affffbg18/ag117/bg35/9ff9fffffbg14/9dfbfff7",
  "f7fff7f7ffdg12/bg37/6g17/cg20/eff6fffff6g23/eg64/bg10/eeg10/abfffffbg11/bfffffafffffff"]

/-- Packed bitset 26 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask26 : Nat := sunMask% [
  "ffecg10/3g29/bfffffbg18/7f5fff0ffff77g10/bag17/eg35/eg34/eg35/9g11/bg17/bfffffdffbg32/",
  "b9ffff1g65/bfffffbg11/bg35/bg18/0g10/5g24/8feg32/e3ffffd9g137/bg41/bg29/bg235/eg137/df",
  "ffffbg11/dfffffffff9g29/dg250/eg17/ag11/bffeffffffffbg29/eg143/dg71/eg143/edg10/effeg1",
  "4/effcfffcfcfffdg25/dfffffffffeg11/efeg122/bag16/ag17/bg42/bg10/bg125/97g28/9fffff9ff9",
  "g27/7f7ffffffffdg11/bbg16/eg38/dffffffff7g20/7g144/"]

/-- Packed bitset 27 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask27 : Nat := sunMask% [
  "fffcfffffffeff3ffffffffeg20/bfffffbg18/6f4fff0ffff74g10/bag16/eefffffeg28/eeg29/effffe",
  "g68/dfffffbg27/eg29/ag10/bg41/bg11/bg35/bg18/4fffffffeff5g17/cfffffdcfeffdffeg21/7f7ff",
  "e7ffffddg13/efffeg119/ag71/bg23/eg148/bffeffdfffffbffeffbg188/bg11/dg39/9g250/eg17/ag1",
  "1/bffeffefffffbffeffffffffbg17/eg143/dg11/dg41/eg170/effdffeg14/effcfffcfcg27/efcfffff",
  "ffffcg11/efeg123/ag34/eg30/eg11/bg17/ag118/9ffffff5fffffffbg14/bfffff9ff9fffff3g21/7f7",
  "fff7ffffdg11/bbfffffbg125/ag89/affffffff"]

/-- Packed bitset 28 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask28 : Nat := sunMask% [
  "fff7g10/7ff7g32/eg18/6f6ffe6f7ff77g10/76g53/eg11/eg22/eg50/7g14/dffdffffffffddg10/dg12",
  "/6fffffff5ff5g11/7g18/7g10/7g36/6g17/efeg20/76g17/dg10/dg24/cfefffffffffdg22/effeffddg",
  "227/7g124/dg29/dffdg11/dg29/cg152/dg17/dffdfffffffffdfffffdg23/dfdffdg275/effeg38/eg14",
  "3/dg11/eg59/efffffdg149/cffeg14/dffdfffcfcffdfffffeeg17/efcfffffffffdg11/efeg189/eg148",
  "/d7g37/dg27/7f7fffff7ffdg12/7f7g53/cffffffff6g20/cg23/eg15/dg47/eg56/"]

/-- Packed bitset 29 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask29 : Nat := sunMask% [
  "ffe6ffffeffe7fbff7g26/bfffffb7ffeg14/7f57ff6fffff7fdffffff7fb7g16/9ef8effffeg24/ef9fff",
  "ff9dffffbg23/afffffbfffffffffefbg126/7f3fff7fffffff7g18/efbfffffbfff7fffffffbffbg11/3f",
  "fffff7ffffe7ff7ffffb6f37g14/5f46feffeffdffdg18/effdfeg17/cg14/e7ffffddfc7g11/6feg119/e",
  "g17/dg11/eg11/dg11/dg17/e7g17/7ffffdg122/8g11/9g23/dg17/8g11/9g11/afffffbfffffeg14/eff",
  "ag26/bfffffbg11/b7g22/afff7fb7fbffbfffffffffefeeg20/7fdff5g17/dg12/7g22/d7g11/7ffff77f",
  "fff77fdg120/4ffffffff7fffff7g20/dg11/7g17/7ffffffff7ff4ff7fffff7ff6ff7g16/67fefffffeff",
  "66g13/effffffffeffbfff7fbg23/efffffffff7ffff36fafff6feg15/6fe6ff7feff76feff7ffffffffeg",
  "50/efffff76fe6ffffeg11/9fffeffeffffffff6fbg15/efbfffffddff7ff7ffefbg12/7ff7ff6fffffeff",
  "7ff7ffffffff6fdeg118/edfe6ff6ffffeff6g14/effdfffdfcfffdfffff7fffffffdfffffffff7g11/eff",
  "ffffff6ff6feg122/befffffeg10/ag17/bfffffbg53/eeg118/95ff7ff7g22/bffdff9df9ff9fff7fbfff",
  "ff9g12/7f37fffff7fdffdfffff37fb7f77g13/eff9g11/9g14/efffefdg15/eg34/bfffffbefcg12/7f3e",
  "ff7feg11/3g27/7fffffffag23/bfffffbeffffafffeffffffff"]

/-- Packed bitset 30 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask30 : Nat := sunMask% [
  "ffe6ffffeffeffbff7g26/bfffffbg18/7f5fff6fffff7g10/b7g16/9eg34/dfffffbfffffbg23/afffffb",
  "g11/bg126/7fffff7fffffff7g20/bfffffbg11/bg36/ef7g15/5ffffeffeffdg24/dfeg32/e7ffffddg16",
  "/eg210/7g139/dg23/dg53/eg137/5g17/dg62/dg120/4g65/7g11/4g11/6g55/effbg47/bg125/dffffff",
  "eg34/ddg23/7g11/eg136/edg13/eg14/effdfffdfcfffdg35/eg11/efeg122/beg16/ag17/bfffffbg53/",
  "eeg118/97fffff7g22/bfffff9df9ffffffffbg18/7f3ffffffffdg11/b7g16/eg14/9g77/bffcg18/7feg",
  "83/afffeffffffff"]

/-- Packed bitset 31 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask31 : Nat := sunMask% [
  "fff7fffffffeg57/7fffff6fffff7fdffffff7ff7g19/bg30/eg53/eg128/7f3fff7g26/eg11/7g38/7fff",
  "ff6f77g14/5ff6ffffeg69/dfc7g460/bg75/7fbg12/effeg43/dg12/7g35/7g134/7g14/7g50/7g11/7ff",
  "7fffff7ff7ff7g28/eg23/eg72/6ff6ffffffff6ffff7g59/effffff6ff6g20/effeg38/7g26/6fffffeff",
  "7ff7ffffffff6g122/dff6ff6fffffffeg17/dfffdfcg27/7g11/effffffff6ff6feg129/eg89/eg119/7f",
  "f7g32/df9g27/7f3g11/dfffffbfff7f77g16/bg11/bg18/eg52/bfffffbg18/eff7g73/bfffffbeffffaf",
  "ffeffffffff"]

/-- Packed bitset 32 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask32 : Nat := sunMask% [
  "ffe7fffffffeffbg29/bfffffbg18/7fffff7fffff7g10/bg53/dfffffdg29/eg144/7f7fff7g28/bfffff",
  "bg47/bffbg15/5ffffeffeffdg24/dfeg32/e7ffffddg16/eg119/eg71/eg23/dg368/dg183/7g65/7g11/",
  "7g31/7g35/eg176/dg41/dg173/edfffff7fffffffeg14/effdfffdfcg27/7g25/eg122/bg35/bfffffbg5",
  "3/eg119/97fffff7g22/bfffff9df9ff9fffffbg18/7f3g17/bffbg17/eg14/bg14/eg56/bfffffbffcg18",
  "/7feg11/7g65/bfffffag12/"]

/-- Packed bitset 33 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask33 : Nat := sunMask% [
  "fff6fffffffefffff7g51/7f57ff6fffff7fdffffff7g20/efdg30/eg53/eg128/7f7fff7fffffff7g18/e",
  "g11/7g34/efff7fffff6f7g15/5f5fffffeg69/dfc7g206/7g17/7g373/dg12/7g23/7g11/7ffff7g129/6",
  "g14/7g32/7g17/7g11/7ff7ffffffffeg55/eg72/6ff6ff7ffff76ffff7g59/efffff76ff6g20/effeg38/",
  "7ff7g17/7ff7ff6fffffeg137/dff6ff6fffffff6g17/dfffdfcg27/7g11/effffffff6ff6feg129/eg209",
  "/5ff7g28/dfffdfdffffff7g20/7f77fffff7ffffdfffff7fff7f7g17/dg30/eg179/"]

/-- Packed bitset 34 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask34 : Nat := sunMask% [
  "ffcdffffc5f6ff8ffeffeffeg20/1fffffbff7ffcffdfffffffff5f4fff5ffff97g10/ag17/edfeffcdfef",
  "fcffeg17/cffcdffffcdg23/dfcffeg17/effefffffdffffffff9fffffddffffbg17/bff9ffdffbg14/bg1",
  "7/bfffff9g20/9fffffffff7f7fff7f7g41/7fffffeg51/5ffffcff6ffdg17/eff6ffddfeffcdg13/eg14/",
  "67ffffddg13/eff6g119/ag17/bg11/afffffafffff8g11/9g17/ag17/efffff8g122/eg11/9fffffeg11/",
  "bfffffdg17/8g11/9g23/efffffbg125/7fffffdg17/5g17/7g47/dg116/c5ffffdfffffdfffff6g17/cdf",
  "fff5fffff7g18/7ffff6fffffd5g10/efffffeg14/6g11/eff3g11/bff6fffffeffbg11/bg17/bg17/bg12",
  "5/dfffffedffffcg23/efffff4dffff7fffffeg24/dg16/7g119/a5f6fff7ffffaffeff6ff7ffffffffaff",
  "cfffdfcff3dffffbff7ffbg12/5f6ffffffff37g13/eg122/ag35/afffffag53/ag119/97f7fff5fffffff",
  "9ffag11/aff3ff8df9ff8ff3ffbff7g15/7f3ffffffffdg11/afffffaffbffffffffcg11/eff9ffeg11/ef",
  "fffffff9fffff3ff7fffffeg14/bff7g20/bff4ff5g17/eg11/6g11/2g11/3fffff7fffffag35/bfffff3f",
  "fffff"]

/-- Packed bitset 35 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask35 : Nat := sunMask% [
  "fffdfffffffeffbffeg26/bfffffbffffffffdfffffffff7fcfff5ffffb7g10/bg234/7fffff7f7g41/7g5",
  "7/5fffffff6ffdg17/eff7ffffffffdg14/eg14/e7ffffddg13/eg359/eg35/8g167/7g23/5g17/7g287/e",
  "ff3g23/bg11/bg17/bg143/dg11/dg29/5g11/eg161/a5fffff7ffffbffeff6ff7ffffffffeffdg14/bff7",
  "ffbg12/7f6ffffffff37g13/eg122/eg215/9ffffff5g25/7ffffffff9ff3fffff7g15/7f7g20/bg134/eg",
  "11/6g11/7g11/3g11/ag35/bg12/"]

/-- Packed bitset 36 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask36 : Nat := sunMask% [
  "fffdfffffffeffbg35/bg24/5fffff7g10/bg234/7fffff7g101/5ffffeffeffdg24/dfeg32/67ffffddg1",
  "6/6g119/eg17/bg11/ag41/ag17/efffffdg134/9g23/dg29/9g23/eg137/dg17/dg183/dg35/dg41/dg24",
  "4/dffffffdg34/5dg52/7g119/edfffff7ffffeffeg14/effdfffdfcff7dg23/7f7g23/eg164/eg53/eg11",
  "9/97fffff5g10/ag11/bfffff9df9ffcfffffbg18/7f3g20/afffffeg11/cg14/9ffeg11/effffffff9g29",
  "/bg23/bffcg20/eg11/7g71/bg12/"]

/-- Packed bitset 37 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask37 : Nat := sunMask% [
  "fffdfffff5feffdffeg26/7fffffbg29/97g10/bg158/bg75/7g107/5fffffff6ffdg17/eg11/eg35/ddg1",
  "6/eg119/bg17/bg11/eg59/efffffcg344/7fffffdg17/dg506/dffffffdg34/5dg172/b5fffff7fffffff",
  "eff6g11/effdg14/bg18/df7ffffffff37g13/eg164/eg53/eg119/9ffffff5g10/bg14/bffffffffdg24/",
  "7f7g38/dg17/eg11/eg17/7g47/4g20/eg11/7g71/bfffff7ffffff"]

/-- Packed bitset 38 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask38 : Nat := sunMask% [
  "fffdfffffffeffbg29/bfffffbffffffffdfffffffff7f5fff5fffff7g10/bg53/dfffffddg28/eg144/7f",
  "ffff7g49/eg51/5fffffffeffdg24/dfeg17/eg14/67ffffddg16/eg374/dg17/8g35/eg137/dg17/dg308",
  "/3g11/bffffffffeffbg173/dffffffdg34/5dg52/7g119/edg10/effeg14/effdfffdfcfffdg49/eg122/",
  "bg35/bfffffbg53/eg119/97fffff5g22/bfffff9df9g27/7f7ffffffffdg11/bg17/eg14/dg23/dffffff",
  "ff7g47/4g20/eg11/7g35/ag35/bg12/"]

/-- Packed bitset 39 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask39 : Nat := sunMask% [
  "ff66ffffffff7f7ff7g29/dff7fffeg14/7f57ff6fcff77fdffffff7f77ffefeffffffffcffdeg32/effeg",
  "31/dffeefdg20/dfffeg22/7g26/ddg22/77fffffdfdff5ffdfff7f7ff7g12/5f5fff7g10/7g21/eg11/7f",
  "f7g26/7ffffefff7ffff76ff6g14/4g10/5ff57f5df7g15/dfcffffff7ff7g16/77f5ff67feffddfdg14/c",
  "ffffffffcg201/7g11/7g112/cfffffffff7f5fffef5g11/cffdfffffdfffffd7g23/7feffc7ffffcff7ff",
  "f7f6ffeffffffeffffdg120/7fcff47ffff7ffffffffcffcfffffffffdff7g22/77fecfcg11/7ffeffe7fc",
  "fff7ffef6g111/cffffffff7fffff7g26/dg23/7g11/5fffff7fffffeff7ffffffffdffff6g29/effeffff",
  "feg32/6g11/7g23/4cffffffff7f6ff66f4ff6ffffffffdffdfffcg16/dg11/7g11/dffcff7ff77f6fffff",
  "cfff7ff5fdffccg14/6f7eg23/dff7ff7ffeg13/77ff7f66ffffdeg14/6fdfffeffffffffdg13/6fffcf6g",
  "11/eg36/7ffffc7ffdfcfff7f7ffffff6ffffffff4f4ffcdg13/eg14/dffdfffcfcg29/dfffffffffeg11/",
  "efeffdg120/eg16/eeg52/eg23/effffffeg112/55g17/dg10/dffdfffdfdfffffd7f7fffffdg11/77f77f",
  "7fff7f57fdff7ff77f77f77ffffffffdffff6g15/7f7g15/effffcffffffff7g20/d7f7ffd7f7ffeff7fff",
  "fffffe6fcfffeffffffff7g47/7g23/6g20/eg11/"]

/-- Packed bitset 40 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask40 : Nat := sunMask% [
  "fff7g13/7g51/7f7fff6fefff7g11/7g53/eg31/dfffffdg47/7g27/dg23/7fffffffdg33/7g89/6g17/dg",
  "35/dfeg35/efffdg227/7g169/dg29/cg17/eg137/5g17/dg41/dg281/eg75/dg13/7fffff7g11/dfffdg2",
  "87/dg13/eg17/dfffcfcg29/dfffffffffeg11/efeg339/5g37/dg27/7f7fffffffff7g13/7g53/cg29/dg",
  "23/eg87/eg32/"]

/-- Packed bitset 41 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask41 : Nat := sunMask% [
  "fff6g50/eg14/7f57ff6fcfff7fdffffff7g20/eg32/eg40/dg75/dg23/7fffffdfdfffffdfff7f7g21/7g",
  "32/eg11/7g38/7fffff6g17/4g35/dfcg39/dfdg225/7g199/eg17/eg132/7g10/7g11/dg12/7g23/7ffff",
  "cg11/7fffffeg348/7fffff6ffff7g65/77g20/dg41/dff7ff7ffeg14/7fffffeg143/dg31/dfffdfcg29/",
  "dg21/efeg339/5g31/dfffdfdffffff7g20/7f77fffff7ffffdfffff7fffff7g48/eg179/"]

/-- Packed bitset 42 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask42 : Nat := sunMask% [
  "ffe6g13/7g51/7f5fff6fcfff7g11/7g16/deg70/effdg74/ddg23/7fffffdfdffdg30/7g47/7g41/6g17/",
  "4g10/dg24/dfeg32/e7feffddg227/7g163/dg35/cg17/eg134/dff5g14/dffdg41/dg248/eg29/effeg38",
  "/eg50/7fffff7g86/dg71/efffffdg137/edg13/eg17/dfffdfcg29/dfffffffffeg11/efeg123/eg16/eg",
  "197/d7g28/dffdfffdfdg27/7f7ffffffffdg12/7f7g53/dg29/dg87/7g56/"]

/-- Packed bitset 43 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask43 : Nat := sunMask% [
  "g69/7f7fff6fefff7ffffffff7g16/eg36/eg38/efdg24/eg82/dg66/eg380/7g11/7g187/eg17/eg138/7",
  "ffff7g11/dg12/7g23/7ffffcg17/effffff7ffef7g414/7g71/eg47/eg26/cg50/7fffff7g26/cg37/dff",
  "fdfcg29/dg21/efeg357/dg13/dfffdfdffffff7g20/7f77ffffffff7g13/7fffffffffdg20/7g17/eg41/",
  "7g23/eg113/"]

/-- Packed bitset 44 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask44 : Nat := sunMask% [
  "f898c4ff14c2f818c8fe7fe6fa32ffff56c4fffffff81fe2ff9fc0f910c1fc10f0ff70c4ff9ff1f810c8ff",
  "fffff898cfff57d5fcdcfcf0a480ff44c4f232aaff2ff2f223f2ff0280ff00f0f2afaffa8f88f80080f40f",
  "8ff820ccff8f80f200afff0084f88988f04680feccfcfff89cfff888fcfcdcfffffffafffafffaa8f8fcf8",
  "g13/cf8f8fcfc88f8f8ccfff888f8f888f8f888fcffccfffa88fffffff3b2afff908ff4d0affabfeff2b3f",
  "fff938ff0d0fff89f8ff4ff9ffab2aff4b08ff8b0cfffd4cff4dfcff191dffb9f8ffffffffcddfff0c48ff",
  "f4480f45688fa6fe2f266f2ff4f80f8ccf8f04fc2ff4f8ff0f4a0f555d1f975d5ffe7a2f8cca8f267a2f8d",
  "ca8f8ce88ffccfcg109/2a0ffff44fffa188ffa2fefffffffff8f9ff200ffff0f8fffffffff0f8ff6208ff",
  "a28cfff808ffffffff300fffaafaff2428ffeeefff8ff89ff0f81f89f89fabfebf22ff3ff4fcff00ff1f11",
  "f83f00ff3f00f81f44fc5f82fd5ff8f81f40f89f0ff85faafeff14ff1fccffdf88f88ff9f99f89f88faafe",
  "afaaffaff8f88f8cffff88fbaf99ff9f8ffa8fc8f88fabfeeff8ff8f8cf9aff8f8ef8cfc8f8fff9fccffcf",
  "7ffb7fff1f1fff199fffff7f7f3f3fff3f5f5f3f1f5ff93f5ff91fdf191ffffd1fdf1d5fff3f3f5f199f5f",
  "191fdf9bbf5f793fdfdfdf3f2b2fff190f5f4dcfbfffaf3f3f2fff2b1f1f0f0f1ff9ff1fff0f1f090f5f09",
  "0fff2f6fff090f9f098f3ffb3fffffff1f290fdfcfcf888f8fff280fffffffe6fe6f6f2f2ff22a2f333f3f",
  "10fc2f88f88f00480fffffff82fc4ff8280f100f8f464c4f8f888f662a2fddffdf1c080ff0f81ff1088fb2",
  "fe2f322f2fffffffb00f0f11f82ff8f80fffffffd8888fd20c4fffffff11399f100f0fffffff3c282ffcef",
  "cf48f80ff0f80f09f98fe2fe3f77ff7ff0fc8ff0ff0f00f82f00f90f20ff0f51ff1f82fcfff8f8ff04f98f",
  "00f80f99f99f44fc4ffcffcg109/080c8fffffff110c8g15/2c0ff04f2ff0fc2f11fd1f888cff400c0f931",
  "d5fffffff001c8f888c8f888c8f062c1fcccfcf2b2a2ff22a2f232aafffffff2f2f2fff2a2f226f2f23fa2",
  "f2afa2fffffff622a2faffeefffffff222aaf222aafaaeaaf666e6feeefffa9080ff3180ff1088fa7fe3ff",
  "ffffff72f0fcf0f0fffffff81f80fa32a3fd10a0fa30f4fff088f81088fa32a2f89888f85280fffffff888",
  "8cffccecf9999fffafeefafffeff8a8cfcccfefffffff9df9dfffffffc888cf8afceff88acfa88ccff8f9c",
  "fac88cf8ca8cfcccfcf19195ff54c4f8988dff2fe6f2aff6fff285f300f4f00f86f00f84fffffff40084fa",
  "28c4ff80a4fef9ccf20084f9898cff428cffccfcg109/08af0ff00fff010fffa2ff2f222f6ff02f2f00ff8",
  "ff0ff2f44ff4f444f4fe8cf8fa22f6ff91f0f000f8f02ff0f888fef042f0fcccg119/898f4fcccfaffe2fa",
  "fffafffa80fff9f9f8ffc2f2ffbff4fcc4f4f880fffffffff888f1ff99f0f882fbf999f4fa80fefefe"]

/-- Packed bitset 45 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask45 : Nat := sunMask% [
  "f890c4ff10c2f810c8fe7fe6fa32ffff56c4fffffff81fe2ff1fc0f910c1fc10f0ff30c4ff9ff1f810c8ff",
  "fffff898cfff57d5fcdcfcf0a080ff44c4f232aaff2ff2f223f2ff0280ff00f0f22faffa8f88f00080f40f",
  "8ff820c4ff8f80f200afff0084f88988f04680feccfcfff89cfff888fcfcdcfffffffafffafffaa8f8f8f8",
  "g13/8f8f8fcf888f8f8ccfff888f8f888f8f888fcffccfffa88fffffff3b2afff908ff090affabfeff2b3f",
  "fff938ff090fff89f8ff0ff9ff2b2aff4b08ff8b0cfffd4cff4dfcff191dffb9f8ffffffffcddfff0c48ff",
  "f4480f05688fa6fe2f266f2ff4f80f8ccf8f04fc2ff4f8ff0f4a0f555d1f975d5ffe7a2f8cca8f267a2f8d",
  "ca8f8ce88ffccfcg109/2a0ffff44fff2108ffa2fefffffffff0f9ff200ffff0f8fffffffff0f8ff6208ff",
  "a20cfff808ffffffff300fffaafaff2428ffeeefff0ff81ff0f81f89f89fabfebf22ff3ff4fcff00ff1f11",
  "f83f00ff3f00f81f44fc5f82fd5ff8f81f00f89f0ff85faafeff14ff1fccffdf88f88ff9f99f89f88faafe",
  "afaaffaff8f88f88ffff88fbaf99ff9f8ffa8fc8f88fabfeeff8ff8f88f9aff8f8ef88fc8f8fff9fccffcf",
  "7ffb7fff1f1fff199fffff7f7f3f3fff3f5f5f3f1f5ff93f5ff91f5f191ffffd1fdf1d5fff3f3f5f199f5f",
  "191fdf9bbf5f793fdfdfdf3f2b2fff190f5f4dcfbfff2f3f3f2fff2b1f1f0f0f1ff9ff1fff0f1f090f5f09",
  "0fbf2f6fff090f1f098f3ffb3fffffff1f290fdfcfcf888f8fff280fffffffe6fe6f2f2f2ff22a2f333f3f",
  "10fc2f88f88f00080fffffff82fc4ff8280f100f8f464c4f8f888f262a2fddffdf18080ff0f81ff1088fb2",
  "fe2f322f2fffffff300f0f11f82ff0f80fffffffd8888f920c4fffffff11399f100f0fffffff34282ffcef",
  "cf08f80ff0f80f01f98fa2fe3f77ff7ff0fc0ff0ff0f00f82f00f90f20ff0f51ff1f82fcfff8f8ff00f98f",
  "00f80f99f99f44fc4ffcffcg109/080c0fffffff110c8g15/2c0ff00f2ff0fc2f11fd1f888cff400c0f931",
  "d5fffffff001c8f888c8f888c8f062c1fcccfcf2b2a2ff22a2f232aafffffff2f2f2fff2a2f222f2f23fa2",
  "f22fa2fffffff622a2faffe6fffffff222aaf222a2faaeaaf666e6feeefffa9080ff3180ff1088fa3fe3ff",
  "ffffff32f0f8f0f0fffffff81f80fa32a3fd10a0fa30f4fff080f81088fa32a2f89888f85280fffffff888",
  "8cffccecf9999fffafeefafffeff8a8cfcccfefffffff99f9dfffffffc888cf8afceff88acfa88ccff8f9c",
  "fa888cf8ca8cfcccfcf19195ff54c4f8988dff2fe6f22ff6fff285f300f4f00f86f00f84fffffff40084fa",
  "20c4ff80a4faf9ccf20084f9898cff4284ffccfcg109/082f0ff00fff010fffa2ff2f222f6ff02f2f00ff0",
  "ff0ff2f44ff4f444f4fe88f8fa22f6ff91f0f000f8f02ff0f888fef042f0fcccg119/890f4fcccfaffe2fa",
  "fffafffa80fff9f9f0ffc2f2ffbff4fcc4f4f880fffffffff888f1ff99f0f882fbf999f0fa80fefefe"]

/-- Packed bitset 46 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask46 : Nat := sunMask% [
  "fffffffff7f3g14/33g16/7ff7ffbg18/bg10/7g11/bbfffffff7g15/7g34/bfffff9fffff93fffd3ffffd",
  "37g16/11fffffffff9ffffffddg11/bg47/bfbfffffbg21/bg13/bg123/5f5fdfffdfffff7ff77ffff7g11",
  "/7ff7fffffffff7fffdfffdfd7df5ffffffffddfdfff7fffdddfdfdffffffdffdg117/dfffffdg47/9g33/",
  "bg21/9fffffdfffffffb3g28/dfffdfd7ffdfdbffdffffffff7ffffbffffffbffff9fff3fffffdg11/9g14",
  "/bg17/bffbg17/9g41/dfffffffff3g23/7g15/dfffffdg13/5g11/dfffff7fffffbfffdfffffffdg11/3f",
  "3fdfdfffbg13/7g21/9fbfdfdf9f9fffbf7fffffffffdfdfbg11/9fff7g15/3f1g11/7fff3g16/7ff7fd9f",
  "f9f99ff1ffffffff3ff7g11/dfd75fffdfff9fffff3ffdffdg119/3fdg12/7fffff7g11/7ff3fdfff5fbff",
  "f5fd3ffbfd3g16/b7ffffdbff9g11/dg121/dg19/7g10/3ff3fd1ff3fddffffd33fbg14/dffffd9bffffbf",
  "fbfdfff3ffdg12/bf7g13/bfbg34/7bfbg14/7ffffbg15/7g15/9f9fffffdfbg12/7g16/ddffdfffffffd3",
  "9ffff7dfdffffffff5dffff3ffffdfdfdfbfffbg15/dfffdfdfffffffffbg27/dg13/dbg24/9fdf9ffffff",
  "fdg35/7f7g14/dg11/77ffff7ff5fffffffffdfdff55fffffffdffffffffddg119/1fffdfdg10/37g22/5f",
  "f5fdd7f5ffbdf9ff77f7ffffffff5dfdff3g14/3g201/dfffffdg14/"]

/-- Packed bitset 47 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask47 : Nat := sunMask% [
  "g26/37g16/7g35/7g11/bbg71/3fffdfffffdg19/3g249/dg12/77g16/7g12/7fffdfffffffdg10/ddffff",
  "f7ffffdg256/bg29/dg11/dg17/bg257/bg65/bg113/dg186/bg29/bg136/dg30/7g10/ddffffd3g22/ddb",
  "ffffbg40/bg36/7bg21/bg84/b9fffffdg10/ddffffbffffdg41/bg144/7g456/dfffffdg14/"]

/-- Packed bitset 48 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask48 : Nat := sunMask% [
  "fffffffff7fbg14/37g16/7fffffbg18/bg10/7g11/bbg131/bg49/bg165/df7g14/77g16/7ff7g23/7fff",
  "fffffddg10/ddg137/dg118/7g53/7g38/bg32/bffbg17/bg161/7g53/bfffff7g86/dfffffdg185/7g35/",
  "3g29/bg167/7ff7ff5ff7ffffffff7g54/bf7g50/7ffbg51/9fbg38/dg11/39fffffdg10/5dg11/dg23/df",
  "ffffdg77/9g47/7f7g26/77fffffff7fffffffffdg143/1g16/b7g25/7ffffffffbdfbfff7f7g237/dg14/"]

/-- Packed bitset 49 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask49 : Nat := sunMask% [
  "fffffffff7g16/37g16/7g35/7g11/bbg347/5fffdg12/77g16/7g16/dfffffd7g11/ddg10/dg11/dg244/",
  "bg307/7fffdfdfffbg13/7g29/bg17/dg75/dfffff9dg34/dg12/dg173/bg29/bg136/dg30/7ffffdfffff",
  "fdffffd3g29/bg11/dg12/bg15/bg36/7g54/9fffffffffbg41/d39ffff7dg10/5dfffffffffdg25/dfffd",
  "g11/bg67/9g11/dg35/7g28/77ffff7g12/dg22/ddg119/1g16/37g40/77g239/dg14/"]

/-- Packed bitset 50 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask50 : Nat := sunMask% [
  "fffffffff7g16/33g16/7fffffbg18/bg10/7g11/bbg347/5g16/7g42/dg10/ddg10/dg186/bg70/3g53/7",
  "g11/bg59/bg288/7g17/7g16/7fffffdfffffdg191/7g29/3g29/bg167/7fffff5g11/7g72/bg34/7g17/7",
  "g36/dg40/dg11/b9fffffdg10/ddg11/dg23/dg83/9g47/7g16/dg11/7g18/dg143/7g16/b7g34/bffffff",
  "7g239/dg14/"]

/-- Packed bitset 51 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask51 : Nat := sunMask% [
  "fffdffff95faffdffefffffeff37fffff7fcffffffff3ffaffbffaffdff9fffffffffdfcffffffff95g10/",
  "bg134/ag17/afffffag65/ag117/5ffffddf6ffdffeffffffff67f2ffcff2ffffffffcffaff6ffffffffag",
  "11/7ffffffffcdg13/affeffag116/bg11/dfffffag11/cg11/8g11/9g35/efffffcg20/3fffffdfffffbf",
  "f6fffffcg14/bff6ffbfffffbfffffdg14/eg11/efffff5ff1g14/9g14/effbffffffffeffffffff9ffeff",
  "bffffffffcfffffeg29/eg17/7fff5f3fffffdfffffffff7f3fffff5g17/7fffff9fffff9fff5f7fffffff",
  "ffdg13/bfffffbfffffffff7fbfffff7fffffdfffffbfffffbfff7f1g17/3g15/7g31/dg230/bg11/2ffff",
  "f7g17/efffff6fffffbg23/6g11/bfffffeg119/dg11/dg29/5fffff7g47/7g11/b7f3ffb7fbg15/7f3fff",
  "7f3ffffffff3fffffbff3g11/bg14/37g10/bffbff7g11/95f3fff7f3ffdffeff7ff3g11/4g14/bff2ffbf",
  "fbfff5fffffdf6ffffffff15g13/ag14/ddffffddffffdfffffbg90/7f7fffff6g11/effeff7g14/6ffeff",
  "fffeg11/efffff6g26/6g119/9ff3fff5g10/bfffffb7f7fff7f3ffffffff9ffbfffff7fffffffffdf9fff",
  "7f7g20/bffffffff9g125/ag11/6fffffafffff2g11/ag11/efffffag29/bfffff2ffffff"]

/-- Packed bitset 52 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask52 : Nat := sunMask% [
  "fffffffff7fbg14/37fffff7g10/7ffbffbffbg38/bg134/eg17/efffffeg65/bg117/5fffffdf6g14/67f",
  "6g17/eg23/7ffffffffddg13/eg122/bg17/ag35/dg35/eg26/bfffffdffffffff7g23/7g50/1g32/bffff",
  "ffffeg11/eg11/cg159/7fffffff7g21/7f5g65/dg242/2fffff7g65/bg167/7fffff7g86/7fff7f7g29/b",
  "g44/bffffff7fffffffeff7g14/eg17/efffffffff5fffffdg10/5dg13/eg15/dfffffdg10/bg305/bffff",
  "ff5g10/bfffffb7g25/7fffffffffdf9fff7f7g29/bg222/"]

/-- Packed bitset 53 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask53 : Nat := sunMask% [
  "fffdfffff5fefffffeg26/7ffbffbffffffff9fffffffffdfcffffffffd7g10/bg158/bg65/bg117/5ffff",
  "fff6g23/7ffffffffeg14/eg20/ddg136/bg53/dg35/efffffdg20/7fffffdg29/bg11/bg41/1g225/7fff",
  "ffff7g21/7f5g506/dg41/7fffff7g167/b5fffff7fffffffeg17/dg14/bff7g15/df6g23/eg21/dg142/e",
  "g173/9ffffff5g25/bg11/bfffff7g15/7f7g29/bg125/eg35/bg11/eg35/bfffff3ffffff"]

/-- Packed bitset 54 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask54 : Nat := sunMask% [
  "fffdfffff7fbg14/37fffff7fdffffffff7ffbffbffbg26/ddg10/bg158/bg65/bg117/5fffffdf6fffffe",
  "ffffffff67f6fffff3g11/eg11/ag20/cdg13/afffffbg116/bg53/dg35/eg26/3g14/6g20/bff6fffffff",
  "fbg20/eg11/effffffff3g123/7g17/7g41/7g41/7fffffff7g21/7f5g65/dg248/7g23/6g29/6g11/bg16",
  "7/7fffff7g167/bffffff7fffffffeg35/efffffffff5fffffdg25/eg15/dfffffdg316/bffbfff5g16/b7",
  "g25/7fffffffffdf9fff7f7g29/9g125/bg35/ag11/efffffag29/bfffff7ffffff"]

/-- Packed bitset 55 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask55 : Nat := sunMask% [
  "fffdfffff5faffdffefffffeg20/7ffbffbffeffdff9fffffffffdfcffffffff9dg10/bg134/bg207/5fff",
  "ffff6ffdg17/cff6ffffffffdg35/ddg13/eg122/bg17/ag11/cg11/dg11/9g35/eg146/eg11/eg14/bfff",
  "fffffcfffffeg161/7g11/bg11/5g17/7g290/2g35/bg161/dg11/dg29/5g173/bffffff7fffffffeff7g1",
  "4/eg14/bffefffffffff5fffffdfeffffffff3dg13/eg14/ddfffffdffffdg311/9ffffff5g10/bg14/7ff",
  "ffffffdffbfffff7fffffffffdfbfff7f7g20/bg231/"]

/-- Packed bitset 56 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask56 : Nat := sunMask% [
  "f9f9ffffb7fbfffdffff7fffff37fffff7g10/7ffbff9ffbg15/bg11/dfffffffff9b9g125/bfffffbfeg1",
  "7/efffffeg23/ag39/bfbg115/dfdfffff5f6fdfffefffff6ff67f6fffff6ffffffff7ffeg13/dfffffd7f",
  "f7ffffffffcdfffffffffdddfefdffffffcg112/bbdffffcdfffffdffffag35/cg11/eg22/baffffffbfff",
  "feg11/6ffbfffffffbfffffbfff7g17/bff6g41/effffbfff3ffeffffdfffbff9ffffdfffeffffffffbfff",
  "fffffeg11/bff9ffbf9fffffffffbg25/9fffaf9fffbfdcg12/1fffffdg11/7g21/dfffffdg11/df1g11/d",
  "fffffffffdf9fffdfffffdfffffbfbfffffff6fdfdfffbfffefbfffefff7f7g19/9fffefdf9fffffbg11/d",
  "g15/9fbf7fdfdfff9f9fbg41/bfddffbf9dffbffffffffbg22/9f9fbfffffbffdg11/affbfffdfeg11/eg1",
  "7/eg17/afdedfeg25/bfbfbfffffeffffffff2g11/2fffff7g23/6g17/ag11/6g11/bg11/eg124/dg30/7f",
  "fffd5ff7fffffffdg18/7g10/ddffffdfff7fddffffbbfffff2bf6fffffefffffffbfff6fff7f6g29/afff",
  "ffeg19/bfffeg14/bffbfff9fbfffdfefbg15/eg13/ddffefffffffdf9ffff7dg10/5dfffffffffdfdfeg1",
  "5/dffffcdfffdffffffeffefbfffefffffeg14/dg16/dbg11/cg11/c9fefdfffffdfdg219/9bffbff15g10",
  "/3ffffbb7g22/7ff7fffffffffdfbff37f7g25/9fffbfdg123/bg11/7g11/7g11/bg11/7fffdfbg27/dfff",
  "ffff7ffffff"]

/-- Packed bitset 57 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask57 : Nat := sunMask% [
  "f9f9fffff7g16/37g16/7fffff9g18/bg11/dfffffffff9b9g125/bg213/dfffffff5fffdg12/77g16/7g1",
  "6/dfffffd7g11/ddg10/ddg10/dg227/7g16/bg108/bg90/9fffffdg39/dg13/dg11/dg11/bfffffffffdf",
  "ffffbfbfffffffffdfdg45/df9fffffbg11/dg27/9f9g45/ddffff9dg11/bg22/9f9g10/dg340/dg30/7g1",
  "6/dg41/ddg11/7bg15/bg65/bg18/bffffff9g40/dg10/df9ffff7dg10/5dfffffffffdg19/dffffddfffd",
  "g11/bg24/dg17/bg23/d9g11/dg220/bfffff55g58/37g33/dg175/dg29/dg14/"]

/-- Packed bitset 58 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask58 : Nat := sunMask% [
  "fffdfffff7fbg14/37g16/7ffbffbg30/dg10/bg134/eg17/efffffeg65/bg117/dfffffdf6fffffefffff",
  "fff67f6fffff6g11/eg32/cdg13/effffffffeg113/bdg52/dg35/ag11/eg14/bg35/bffeg41/effffffff",
  "3ffeg11/dg17/bg90/dg59/dg11/dg37/7g23/7g548/7g92/7fffff7g29/bg44/bffffffdfbfffffeg17/e",
  "g17/efffffffffdfffffdg11/dg13/eg15/dffffddg19/efffffeg56/effeg230/bffbfff5g16/b7g25/7f",
  "ffffffffdfbfff7f7g29/bg125/bg53/bg35/7ffffff"]

/-- Packed bitset 59 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask59 : Nat := sunMask% [
  "f9f9fffff7g16/37g16/7fffffbg18/bg11/dfffffffff9b9g125/bg95/bg117/dfffffffdg16/67g40/7g",
  "11/cdg10/ddfffdffffffeg112/bfdg64/eg22/baffffffbffffeg11/eg16/bg24/eg41/eg11/eg29/bg23",
  "/bg66/dg45/dg13/dg11/dfffffffffdfdfffdfffffdfffffbfbfffffffffdg49/9fffffbg27/9fffffdfd",
  "fff9f9g51/9dg11/bg22/9f9g22/eg59/edg27/bfbg237/dg30/7g58/dg12/eg16/bg65/bg18/bffffffdg",
  "53/9ffff7dg11/dfffffffffdfdg17/dffffcdfffdg11/bg66/d9fffdfffffffdg219/9bffffff5g58/37g",
  "33/dg220/"]

/-- Packed bitset 60 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask60 : Nat := sunMask% [
  "fffffffff7fbg14/37fffff7g10/7ffbffbg18/bg22/bbg131/bfeg17/efffffeg23/ag39/bfbg117/dfff",
  "ffdf6fffffeffffffff67f6g17/eg23/7ffffffffcdg11/dfeg122/bdg88/affffffbg19/bg38/6g41/eff",
  "ffffff3g32/bffffffffeg59/eg21/1g59/1g11/dg11/9g17/bfffffff7g21/7f7g33/bg11/dg268/7g23/",
  "7g41/bg167/7fffff5g50/7g15/bf6fffffeg11/7fffffeg29/afffffeg23/eg14/bffbfff9fbfffffeg17",
  "/eg14/dffefffffffff9fffffdg10/5dg11/dfeg15/dfffffdg13/efffffefffffeg14/dg41/dbg232/bff",
  "bfff5g16/b7g25/7fffffffffdfbfff7f7g29/bg207/dg14/"]

/-- Packed bitset 61 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask61 : Nat := sunMask% [
  "ffbffffff7f3fffbfbffffffff33fffff7f7ffffffff3ff3ffbff3ffbffbfffffffff3ffffbff3ff3bg10/",
  "bbg16/aceffffefefffaaaffffffffabfaff9abcffffffffbfafff8fa8ff9fb9ffcfeffffaecff8fe8g14/",
  "99b9ffffag10/8bffff8fefffcfcg11/afffbbdg23/8fffcaafffceg10/bbg11/ecfffaafffffffffbg23/",
  "bfffff9g11/bg11/bfffffbg11/dg17/bg18/5fffffdf6g14/6ff6ffcg14/6ffcg11/ddfffffff7ffe7f6f",
  "fddg10/dcfefffeg119/afffff7fffffaeg29/ag11/effffaafffffeffffbbg17/effff2ag18/bffffb9ff",
  "ffffff3fffff5g13/b7ffffffff9fbbg14/9fb1ff1fbfffffffffbg17/bfaffffffbg10/eefffffaff9fbc",
  "ffffffffbfbafffffdffffaaffffabffffffffbff8ffffbg137/bffffff7g11/bg10/bg11/bffffff1g10/",
  "bbfffff7ffffb1ffffbg243/affffffff6fffffcffffe7fffff7ff2ffcffffffff3fa6g11/dff3fffffffe",
  "fffafag15/bfbdg135/6ecg15/6fcffffffff7fe6ff5ff5ffefefff46eefffff5ffffffffdg18/7g11/bbf",
  "fffafafffaeefffffffffafafffabeg10/afffefaaffffffffefaag15/bbfffffffffeeeeffffeffffffff",
  "fbfbffff1faffffbafffffbffffffff7ffeg14/5ffcffbfbbff10bafff1fdffffffff19bg10/8bcg14/ede",
  "ffffcfefff9bfffffeefffffeffaabcg16/bdffffffffaaeeffffffffaaacffbbg10/e8acg16/bffffcf6g",
  "10/e6ffeff6fff2b5ffffffff7fa6ffcfbcffffffff40feffffe4ffc0a4fff9g10/dfbdfff2ag117/affff",
  "ff0fffff0g10/a2f6ffa2f6g11/2ffcff4ffffffff8cfafff6f6fff1f0ffddg10/8dfffff2g125/ag12/eg",
  "10/abg11/efffffbfffffeffffaag10/aafffffbg10/9bffffbafffffff"]

/-- Packed bitset 62 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask62 : Nat := sunMask% [
  "g15/bfbffffffff33fffffff7ffffffff7ff7ffbff3g15/7g10/3bg10/bbg203/bg143/df7g14/7g35/dff",
  "ffffff7ffffffffddg10/ddg131/7fffffbg109/9ffffffff3g53/3g11/bg59/bffbg17/bg161/7g41/bg1",
  "1/bfffff7g263/7g20/7g11/7ff7g14/3g168/7g17/7g10/7ff7fffff7ffffffff77fffffff7g51/bg11/b",
  "g37/bg51/dfffffffbg32/dffdffffffffd9fbfffdfdffffffff99g11/9fdg21/dfffff9g37/dg26/bbg11",
  "/9fdg35/7fffffffff7f7ffffffff7ff7ffdg11/5ffffffff5fffffffff9g13/dg129/7fffff7g10/b3g25",
  "/7ffffffffbffbfff7f7g237/dg14/"]

/-- Packed bitset 63 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask63 : Nat := sunMask% [
  "ffbg23/33g16/3ffbffbff7g15/3g10/3bg10/bbg131/ag19/bg39/eg11/bg17/ag119/5fffffff6g14/6f",
  "f6ffcg14/effeg12/dfffffff7ffffffffddg11/efefffeg119/ag95/ag127/bg11/efffffbffbffefffff",
  "fffbffeg11/afffffbg161/7g11/bg29/7g287/eg11/7ffbffeffffffffbffeg212/7g11/effffff6g47/b",
  "fffffbfbg15/bfbg35/bg15/bg28/bffffff3fffffffeg17/eg17/cffbffffff0fffff1fdffffffff19g11",
  "/afeg23/eg11/eg11/eg59/eg38/eg17/7g36/bg17/ag118/bffffff1g16/b3f7ffbff7g11/3fffff5ffff",
  "fffffdfbfff7f7ffffffffddg10/bffffffbg125/ag53/eg35/bffffffff"]

/-- Packed bitset 64 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask64 : Nat := sunMask% [
  "fffffffff7fbg14/33fffff7g10/3ffbffbffbg15/bg10/7g11/bbg131/afeg17/eg29/afffffffffeg25/",
  "eg129/df6g14/6ff6g17/6g23/7ffffffffddg11/efeg239/bfffffdffffffff7g53/dg38/bg23/effffff",
  "ffbffeg11/afffffbg161/7g53/bg350/bg156/6g10/7fffff7fffffeffffff7g53/bg17/bg37/bg51/3fb",
  "fffffeg17/eg17/cfffffffff0fffffdfdffffffff5dg11/afeg35/efffffefffffeg59/eg23/6g14/eff7",
  "g17/efffffefffffffff6fefffff4g153/0g16/b2g25/5fffffffffcfbfff6f7g153/eg23/eg29/eg44/"]

/-- Packed bitset 65 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask65 : Nat := sunMask% [
  "g17/bffffffff33g19/7ffbg18/7ffffbff3ff3g11/bbg23/effffffabffffffffaffbg14/bfefffbfafff",
  "ffffffefeffffeefffafebg14/bbbbffffbg16/cg53/caffffeg12/bg17/ag33/bg17/bg11/bfffffbg29/",
  "bg26/eg14/6ff6ffeg29/ddfffffff7ffe7f6ffddg11/eg138/eg46/aefffffeffffbbg17/efffffag33/3",
  "g29/9g17/9ffbff9g11/bg38/efffffafffffeffffffffbffag10/bfffffabffffffffbffcffffbg198/bf",
  "ffff7ffffb1ffffbg252/eg10/effffff7ffeffeffffffff7fe6g14/3fffffffefffefag183/7g17/57g16",
  "/dg38/effffeefffffffffafafffffeg10/eg15/efaag16/bfffffffffeeeeffffeg18/efffffeg17/eg26",
  "/dcfefffdfdfffffffffdg11/efeg23/effffbfffffeeg11/eg16/bg23/eeg16/aeg21/eg65/3bg17/bfff",
  "ffbg124/5g16/b3f7g17/3g14/9dfbfff7f7fff5f5ffddg143/eg42/bg10/eg11/aafffffbg11/bfffffaf",
  "ffffff"]

/-- Packed bitset 66 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask66 : Nat := sunMask% [
  "9171ffffffff1171f5806224006225816826ffffff02e0f48fe9afa8ecbff2672610602400e024d575ffff",
  "ffff1060f400efadffffff91d3ffffffff00c2f0ffffff11f33180c22fc0f2fc02c27f1fd22fa8cfffffff",
  "ff19d3b924c628f7f77fffffff11f33900cf2f8ffafc9353ffffffff0a41f10240a10240e38248e382f1f9",
  "2240e90f40afaaccbff2f2f31240a30fcff15755fffffffff240a12fcfa18ff8ffb3f3ffffffff2262faff",
  "ffff22622affffffa2f22e2a626a2fe22faaeebff3733b22ee2a32ef2a7f77ffffffff32622a22ef2baffa",
  "fa99f9ffffffff88d8f88fc8a889c8a889c8aaa8f8a8ffffff8ff8afa8ecbffaeaaf88c8a888c8aaddddff",
  "ffffffdcccefffffff8ff8f8df75g14/4cc5744c457dccc576ccf5fc4e45744f457fffddfffe6f764d4576",
  "4dd5745d557fffffff5c5f744ccff5cffdfcf373fffffffff153f1f75331ffffffff4222f2f22af2c260ff",
  "4f2ffaefbfff6a22f44220f8cae8fff77ffffffff26220f1ff31fffef8d151ffffffffc9cffa4040f05040",
  "f0c040f2e7f2ff4240ffefc8ffe8ccffffffff5040f140c0f05555ffffffff50f0f0f0cff9effafadd51ff",
  "ffffffc840ffcf402348c121c94423c8f02f5b51714f446fe8fcbffe622248f12f48c0247d5f7fffffff58",
  "4020ffffffdff8f89551ffffffff2666fa8cc8a8ffffff84403e84f0fc06406c8fc8afaeccbff6622a1440",
  "28f4c028f55dffffffff15402804cf298ff8f8d155g14/22622f00402088c8aa80f0284241600f402fffff",
  "fff262f22262f24cf464555f7fffffff544f640fcf21affafad9d9ffffffff5160f2414023ffffffc64466",
  "ffffff4242624f402feccdfff26222444f66d8c8aaddfdffffffff515f37ffffffdff9fag108/d555fffff",
  "fff1155fd2f402c11d13dc5466e89f02f4f406c1f402fabccbff3722e09402d1fc02g25/8ff8fed1ddffff",
  "ffff3bfff3f5d53111d531d9d533f3f5399bddf91fd53fbdddbff3f7ffffffff11dfb1ddddffffffff31df",
  "3199dfbb9ffdf9dddfffffffff444ff6644f66c44f66f6ff66cffffe46ff66ffffffecfffffe6f66444f66",
  "44cf6755df7fffffff545f6654cf67cffffe9bd9ffffffff8ec8f88ac8a88ac8a88ac9ea8fffa8aaeaee8f",
  "c8afffffffffeaaaffffff8ac9a8dfddffffffff9ac8a88ecfa98ff8f8b9d9ffffffffa8cffaecccecafcf",
  "ffa8ccaab8f8a8aacae8afeaafbbddbffeeefeb8d8a8fffffffdfdfffffffffccceca8cfa9affaf89559ff",
  "ffffff0c41f0044928044120a663a28cf9a82763620f412faccdfff76323fffffff6e766f7777fffffff14",
  "41200dff219ff9f89ff9ffffffff88f9f8dffdff89f9a888f9fa99f9a8cefdec8ff9efa8fdbfffffff8af9",
  "a888f9f8ddfdffffffffbff9b9c8ffa9fff9f8df55ffffffff1951f15f5d75fb7f73dd75779df1391b5f71",
  "1f553fffffffff777719533119d1315df57fffffff195131f9fff39ff9f99151ffffffff0450ff0440f180",
  "40f38040ff91f3f902c0f34f46ffb9ddfff262fb0444f100c0f1f555ffffffff10f1f520cff18ff8ffd575",
  "g14/444464cdceecc44466c4ff6cffffff6f667fecfcfff66666544c6454c47455557fffffffd4447c45cf",
  "75cffcfd9151ffffffffa262ffffffff82c0aff5446fffffff826f6fcff46fa8ccbff6666f8040ffc4c47f",
  "d55f7fffffff90442f88cfaf8ff9ff"]

/-- Packed bitset 67 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask67 : Nat := sunMask% [
  "9171ffffffff1171f5006224006225816026ffffff0260f48fe9afa8ecbff2632610602400e0245575ffff",
  "ffff1060f400ef25ffffff91d3ffffffff00c2f0ffffff11f33180c22f80f2f802c27f1fd22fa8cfffffff",
  "ff11d33120c220f7f77fffffff11f33100cf2f8ffaf89353ffffffff0241f10240a10240a38240a382f1f9",
  "2240e10f40afaaccbff2f2f31240a30fcff15755fffffffff240a12fcfa18ff8ffb373ffffffff2262faff",
  "ffff22622affffffa2f22a22626a2f622faaeebff3733b22622a32ef2a7f777fffffff32622a22ef2baffa",
  "fa99f9ffffffff88d8f88fc8a889c8a889c8aaa8f8a8ffffff8ff8afa8ecbffaeaaf88c8a888c8aaddddff",
  "ffffffdcccefffffff8ff8f8df75g14/4c45744c4575cc4576ccf57c4e45744f457fffddfffe67764d4576",
  "4dd5745d557fffffff5c5f744ccff5cffdfcf373fffffffff153f1f35331ffffffff4222f2f22af24260ff",
  "4f2ffaefbfff6222f04220f8caa8fff77ffffffff26220f1ff31fffaf8d151ffffffffc9cffa4040f05040",
  "f0c040f2e3f2ff4240ffefc8ffe8ccffffffff5040f140c0f05555ffffffff50f0f0f0cff1effafad951ff",
  "ffffff4840ff4f4023484121c94023c8f02f5b51714f402fe8fcbffa622248f12f48c0207d5f7fffffff58",
  "4020ffffffdff8f89551ffffffff2662fa8cc8a8ffffff84403a84f0f80640688fc8afaeccbff6622a1440",
  "28f4c028f5557fffffff15402804cf298ff8f89151g14/22622f00402088c8aa80f0280241600f402fffff",
  "fff262f22262f244f464555f7fffffff544f640fcf21affafad9d9ffffffff5160f2414023ffffffc64466",
  "ffffff4242624f402feccdfff26222444f66d8c8aaddfdffffffff515f33ffffffdff9fag108/d555fffff",
  "fff1151fd0f402c11513dc5466e81f02f0f406c1f402fabccbff3722e01402d1fc02g25/8ff8fe91d5ffff",
  "ffff33fff3f1d53111d53191d533f3f5399bddf91fd53fb9ddbff3f7ffffffff11d731ddddffffffff31df",
  "3199dfbb9ffdf9dddfffffffff444ff6444f66444f66f6ff66cffffe46ff66ffffffecfffff66f66444f66",
  "44cf67555f7fffffff545f6654cf67cffffe9bd9ffffffff8ac8f88ac8a88ac8a88ac9aa8fffa8aaeaea8f",
  "c8afffffffffeaaaffffff8ac9a8dfddffffffff9ac8a88acfa98ff8f8b9d9ffffffffa8cffaecccecafcf",
  "ffa8c8aab8f8a8aacae8afeaafbbddbffeeefeb8d8a8fffffffdfdfffffffffccceca8cfa9affaf89551ff",
  "ffffff0441f0044120044120a663228cf9a82763620f412faccdfff76323fffffff6e76677777fffffff14",
  "412005ff219ff9f89ff9ffffffff88f9f8dffdff89f9a888f9fa99f9a8cefdec8ff9afa8fdbfffffff8af9",
  "a888f9f8ddfdffffffffbff9b988ffa9fff9f8df55ffffffff1951f15f5575fb7333dd757799f1391b5f71",
  "1f513fffffffff777719533119d1315df57fffffff195131f9fff39ff9f99151ffffffff0050ff0040f100",
  "40f38040ff91f3f90240f34f46ffb9ddfff262f30040f100c0f1f555ffffffff10f1f120cff18ff8ffd575",
  "g14/444464cdceecc44466c4ff6cffffff6f667fecfcfff6666654446454c47455557fffffff54447445cf",
  "75cffcfd9151ffffffffa262ffffffff82402ff5446fffffff826f6fcff46fa8ccbff6666f8040ffc4c47f",
  "d55f7fffffff90402f88cfaf8ff9ff"]

/-- Packed bitset 68 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask68 : Nat := sunMask% [
  "g19/ef7f76e76efff6ef7ffffff7ff7ffffeg10/eeffffff7g10/77ffffffff7ff7f7eeeg39/efeefffefe",
  "g11/eg20/efeeg20/eeeg27/7ff7ffff77g11/7ff7g20/7ff7g11/7f7g15/7g23/7e66g21/7f7g10/effff",
  "ffeg15/eg16/7fffff76eg142/ef5fffcfff7dffdff5ff5fdfffdg14/ddfdfffdfdff7dg10/7efff7feg23",
  "/df7f7fff7f7ffffffffcffffefffffff7f7ffcg11/6ffffdfffffccffdg15/7f7g24/cg11/dcffffccdff",
  "ff7fffff7d5ffffffffedg10/5dd5fffcdcg14/7cf4fdf4g24/ecfffff7f77ff5ffcfecffdff4efdffdfdf",
  "ff5g11/6f7ffffffcfecfd7g41/7ff7g20/d5f5ff57f5fffffdfffffffff7f7fffffffffdfdfff5fdg14/5",
  "7g35/444fffccdfffdfdffffddf5ffccg17/7fffdfdfdf55g10/dfff5fffffdg19/d65f7f7fff7fffffff6",
  "67f7fffffff7d7f7ffcdffffddfff66ff7g13/dfdg13/7g134/75fffffffff5d5fff746fffdf4effff7g10",
  "/dcfff776ffffdfffffccg44/7ffffff7f7ff77ffffddd5ffffffffdfddfdffdffffffdfff7f7ffffffffd",
  "ddffdfdg11/dfffdg24/6ffff77ffff7cf4feffffff7dfffff5ffff7g14/7fff5fffffefcfffffdfffffff",
  "ff7ffff7g31/effffcfdeefceg31/effffffffeedg16/efeefceg22/eeeffffeffffefcffffdfdfffcfdff",
  "fffffdffffffffdg10/dddg21/cfcfdg24/4cf5f776ffff54f5efe6f7fffdfdff7ff7f7fff5ffedfdfff7g",
  "11/efffff7f7ffffffff7cf5e7fdfffdg18/cdg10/cdfdffccfdffffffffdg11/edfdffffffffdfffffccf",
  "dfffdg13/dfdccfffdg19/d77g15/d75fffdf5ff7fdfffffd5g11/7ffffdfffffffff7ff7fffffffffdg31",
  "/7fffff7f7f5d5fff5f5fff5f7fff7d5f7ffdffffdddfff7f7fffff5ffffddfdf5d7fffffffffdf5f5g30/",
  "77f7f7effeefdf75f7f7ffeg21/eeg14/7555fffffffffdf6ff67g22/ee6effffffffeefefff54cfffffff",
  "ff7fffffffcfffddcfff66efffdddffecfefff55g10/cfcffeeefffffffff"]

/-- Packed bitset 69 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask69 : Nat := sunMask% [
  "g19/effffeeg119/efeg32/effeg21/eeg174/eg15/eg24/eg142/eg65/eg53/eg95/eg47/efeg15/efeff",
  "feg49/eeg31/effeg298/eg10/eg193/eeg16/efffffeg176/efffeg142/effffffffeeg17/efeefeeg29/",
  "eg17/eg53/eg35/efffffeg155/eg23/eg250/eg38/eg29/effeg62/efffffeffffeeg11/eg17/eg14/"]

/-- Packed bitset 70 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask70 : Nat := sunMask% [
  "g23/7fffeffffeg17/eg29/77ffffffff7ff7f7efeg39/effffffffeg11/eg20/efeeg20/efeg27/7g44/7",
  "ff7g13/7g15/7g26/7g41/eg194/dffffffffdfdfffdg14/dffdfffffdff7g11/7ffff7g27/7f7fffff7g5",
  "3/dg15/7f7g24/eg53/7g23/7ff7g44/cfefffdfffeffffffdg24/cfeffd7g44/7g20/dffdfffffdfffffd",
  "g29/dg14/7g37/ccffffcdg10/dffdffccg25/dg17/7g27/7f7g14/eg11/dfffffcdffffddffff6ff7g15/",
  "dg13/7g135/7g16/cffffffceg15/dcffff76g10/ecg76/ddfdfffffffffdfffff7g10/dg50/77ffff7ffd",
  "fffffffffdg25/7fff5fffffefcfffffdg14/7g42/cg32/effffffffefdg18/eefeg35/efcffffffdfffff",
  "dg29/dg23/eg26/dffff7ffffffdg110/dffeg41/effdg20/eg26/7g17/dg10/dfffffddg11/7g14/7g52/",
  "7ffddfffffdg11/dffffdfffffddg11/dffffdffdffdg12/df7g30/7ffff7efffffdffdffffffeg37/7ff5",
  "g14/6g43/eg29/eg17/5g17/efffffffff"]

/-- Packed bitset 71 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask71 : Nat := sunMask% [
  "g19/ef7f76e76efffeeg16/eg18/7g11/7ffffffff7ff7g44/effefffefeg11/eg20/effeg50/7ff7ffff7",
  "7g11/7g23/7ff7g29/7g23/7ff7g21/7g12/effffffeg32/7g156/cg13/dfdfffdg15/dfdfffffdff7g11/",
  "7eg29/df7f7g49/dfffffffffdg15/7g38/dg12/7ffffffddfffffffffdg10/5df5ffffddg14/7ff7fff5g",
  "25/dfffff7f77ff5ffffecffdff4efdffdfdfff5g11/6f7ffffffcffcfdg163/7fffffddg11/dfffffdg26",
  "/df5g11/dg29/df5f7g13/eeg11/dfffffcfffffddfff66ff7g165/5fffffffff7f5ffffeefffdf4eg15/d",
  "cfff776g11/cg53/7ffffffffdddfffffffffdfddfdffdffffffdg14/dfdffffdg11/dg28/6ffff7ffffff",
  "ff7fffffffffdfffffdg19/7fff5fffffffdg15/7g47/eeg31/effffffffeg18/efeefeeg29/eg11/dfdff",
  "fcfdfffffffdg19/dfdg21/cfcg26/7ffff77effff56ffefeeg29/7g17/7g11/cg28/edg10/cffdffccg22",
  "/edfdffffffffdfffffcffdfffdg16/ecg23/df7g15/dfdg10/dg18/7g14/7g12/dg142/7ffffffffeefdf",
  "fdfff7ffeg22/eg14/75f5fffffffffdf6ff6g35/effeffffecg17/cfffffeffffeefffffdfffffeg17/cg",
  "14/"]

/-- Packed bitset 72 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask72 : Nat := sunMask% [
  "g28/efffeg17/eg47/eg39/eg41/eg25/eg579/eg23/eg67/eg15/efefffffffeg31/eg169/efffffeg17/",
  "eg71/eg17/eg17/eg197/efffffffeg199/efefeg109/eg41/eg21/eg259/eg41/eg275/eg115/eg29/eg3",
  "5/efffffffff"]

/-- Packed bitset 73 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask73 : Nat := sunMask% [
  "g14/7ff7ff6ef6g28/eg15/77e67fe6ffff77ffffffff7ff6f7efefeg43/cffeffffdfffdffeg14/dfffff",
  "ffceg14/dfffffffdfffcg22/7dg11/dfdfffdfffffffdg11/dg11/77f75fdff55f7g15/7fffffdg19/eff",
  "eg18/eg20/effffffffefeefe7feffe7f7g14/eefeg135/5fcff6ffffffcfcffecfffffffdfff7f7fffffd",
  "fffffffff6f6fff5fdff7g12/5ffff6efcfffdg22/dfffff7g11/efffffefffffdg21/7e4fffffcg15/7e6",
  "g11/cg122/4fffdf5fffffffffcfcfefdfffffffdffd5fffffeg11/4fffef5fcffc7f5fffffffff7fffeeg",
  "11/cg20/ddffffffffdfdfffdffdfdfffffffffdg14/df7dfdffd5fdfffdg16/dfffdffdfdg18/7ffeg10/",
  "cfeeg11/d7ffcg14/7feeff7ffffcg12/7fffe67fcfeffffefeg230/5ffdfffeg10/cfeefffcefffddfdff",
  "ffffffdcg10/ecefffe4g29/eg19/7ffdfffffffffdfdffffffdfdffddfdffffffffdg17/dfffdfdffffff",
  "fff7fffffffdg27/7f6ff7g30/eg11/6f7fff5feff7dg11/dfffe77fffefeg25/cefeffffffcfffeeg12/d",
  "ffcg20/dffffcdffdg14/efcffffffcfcg32/dffffffcfcfffffffffeg17/dfdg21/cfeffcg138/dg18/ed",
  "fffdfffffdeg22/dfdfffdg11/dffffffeffffdfdg14/5ffdg12/dg13/dffd5f75g16/77f5ffffff5ffdff",
  "ffffff5ff5f7ffffffdffdfdg18/dffdf7ffffffdfdfffdffffdfffdffdf7fffffddffffffffdf75f5ffdf",
  "f5ff57g13/7ffdfffdffdg20/7f6ffeffffffcfdfeecfffecffffffff7g15/5f6ffc5fcffc5f5fffffffff",
  "dffffe6fefffcffffdg32/eg18/eeffffcg14/dfdcffdfdfffffffffdfffefefefefdffdff"]

/-- Packed bitset 74 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask74 : Nat := sunMask% [
  "g14/7ff7fffef6g28/eg21/e6ffff77ffffffff7ff6f7efefeg43/effeg11/eg22/eeg26/eg23/dg17/dff",
  "fffffdg11/dg11/77g10/7g15/7g25/eg21/eg20/effffffffefeffffffffe7f7g15/efeg147/cfcffeeff",
  "fffffdfff7fffffffdfffffffff6f6fffdfdg15/7ffff6ffcg32/7g11/efffffefffffdg21/7g23/7f6g11",
  "/cg122/6g17/cfeg12/dg26/cffdg29/dg21/dffffffffdfdfffdffdfdfffffffffdg14/df7dfffff7ffff",
  "fdg16/dfffdffffdg32/cffeg11/dfffcg14/7feffffffffdg17/67fcg239/7ffffffeg10/cfeefffceg15",
  "/dcg10/efffffe4g62/dfdg11/ddfdg26/dg15/7fffffffdg27/7ffff7g42/6fffffffeg27/eg28/efffff",
  "fefffeeg36/dffffcg18/efcffffffefcg32/dffffffdfcfffffffffeg17/dg23/efeffcg138/dg19/dfff",
  "dg29/dfdg22/effffdfdg14/7g15/dg13/dfff5ff5g16/7fffffffff7ffdffffffffdffdg35/df7g17/dff",
  "fdg10/ddg11/dffffdff7ffdg14/7ffdffffffdg20/7ffffeffffffdfffffcfffecg24/dfffffdffffc7g1",
  "1/dffffe6fffffdffffdg32/eg47/dg17/efefffffff"]

/-- Packed bitset 75 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask75 : Nat := sunMask% [
  "g90/7fffffffffeg43/cg11/dg17/dg35/cg41/dg35/dffffddg23/dg41/eg35/7ffffeg156/dffffeg12/",
  "cg11/7g23/5g17/7ffffeffffffdg28/7g23/dg46/eg155/eg12/dg29/cg29/dg126/7g53/7ffffdg17/eg",
  "11/eg250/efffffeg145/dg11/7g71/eg23/dg21/efeg39/eg37/dffffcdg28/cg41/cg53/eg276/5g29/5",
  "g16/7g30/dffff7g17/dg35/7g17/7g30/7g15/efcffffdg30/5ffffd5g23/cg113/"]

/-- Packed bitset 76 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask76 : Nat := sunMask% [
  "g17/7g51/7f7ffe6ffff77ffffffff7ff6ffefefeg43/cffeffffdfffdffeg14/dfffffffeeg22/dfffeg4",
  "1/dfffffffdg11/dg12/7ffdfffffff7g63/eg40/e7g17/eg149/cffffeefffffffdfff7f7fffffdffffff",
  "fff7fffffdg17/7ffff6g29/dfffff7g23/dg23/5g21/7eg153/cfeg12/dg26/effcg16/eeg11/dg140/cf",
  "feg15/cg25/cg17/effcg257/efeeffffeg33/eg50/7g12/dfdffffffdfdg38/dfffffffff7fffffffdg27",
  "/7g47/7fffffdfeg21/7fffffeg35/efffeeg15/eg20/dffffcg18/effffffffefcg32/dffffffcfcfffff",
  "ffffeg19/dg21/efeffdg157/eg59/eg24/dg12/dg13/dfff5f75g26/7ffdg11/7f7ffffffdffdfdg18/df",
  "fdf7ffffffdfdffffffffdfffdg10/dg12/7f7fffff7ffd7g13/7fffffffffdg20/7ffffeffffffcfffefc",
  "fffecg24/5ffffddfffff7f5g14/e6fefffcg56/eg20/dffeg18/efefffefdffdff"]

/-- Packed bitset 77 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask77 : Nat := sunMask% [
  "g23/7g66/7ffff7ffffeg43/cg53/dg11/cg23/dg17/dg107/eg40/eg168/dffffecg35/dg17/5ffff6g29",
  "/dfffff7g23/dg46/e7g11/dg142/eg12/dg29/dg29/dg143/eg11/dg29/dg17/7g11/eg233/dg16/eefff",
  "feg97/dg59/7g40/7g76/efeg35/efffeeg36/dffffcg29/cg41/cg53/eg258/dg47/7g11/dg40/7g17/dg",
  "35/7g17/7g30/7g11/dfffffcffffdg30/dffffd7g11/dg11/cffffdg108/"]

/-- Packed bitset 78 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask78 : Nat := sunMask% [
  "fff7ffffffff7ff7f7ffffee7f66eg19/efeg11/67e67ff7f6efe6ffff77ffffffff7f76ffeg41/efffffe",
  "ffeg11/eg20/efeeeg19/eg11/d7f7ffffffff6ff7ff77f7efc764efdfdfffcfffffffddg10/cffff7f6ff",
  "5ff5ffdfdfffff55g10/4fef6g14/7ffffffff67f7feffffff777fffffffffefffefffffff6fe6ffefeeff",
  "ffffff6ffffef7efeeg12/7f66feg12/dffdffffffffdffdfffffffecfeffedfcfffeffcfeffffffcffcff",
  "ffecffffeeffcffdfeefeefeffddffffffffdfccg14/dg29/cfcffecffffcffdffd6f4fffffdfffff6ff66",
  "ffff6dfdff5g12/7f7ff6dg12/7g11/dfffdf7f7f7g11/efffffefffffdg15/ee6fdfff4fdfeecfff7g11/",
  "6f6f7g22/ddg10/577g17/ddfffffffffddfffffffff5df5f5dddg16/df5fff5g10/dg20/7f7fff7e5cfcf",
  "ffcffeeffffffd4f77fffffefffff6e6cfffffcfcee47g137/dffdg20/d7fdf5dddg11/ddffdfddfffffff",
  "ff7fff7fffff7ddfdf5ffdfffffffffdddff7dg14/dfffffffff5f5f7f7f7e7ffffffffcg11/dfffff4cff",
  "ffcdfff76ee7fdfff7ffffeffdfdfffffffffdfff7g133/5f5fdffffeff7f7fdffcffefdfceg15/ccffff7",
  "6fefdfdffffe4eg31/d7fdffffffff7ffff7f7fff7ffffffdddg11/ddfdfffffffdddfff7g10/dddffdfdd",
  "fffffffff7ffffffdg10/dg11/67g10/e76fefffffffcg25/6fef4fffffc7cfffffdfffffffff5f5fff57g",
  "10/dg11/dg10/ecfeefecffffecfffefffffffcfceg10/eeeeffffffefffeeg14/eeeecg24/dfffeffffff",
  "efeffffddffffdfcfcffdffdefeeg10/eefefdfdfcfffffffdfdfffffffffdfcfeeg11/d7g10/5dffff77f",
  "ffe57fff5effffecdfffcffffff4fffffedfffff7fff7fffffff7fffef7g10/ddfffeg15/dg20/effdfcef",
  "fffeffffecfffffdeffdfffdfdg11/dffedfdfcfdfdg14/edg13/5ffffffff7df5fd7ffff7ff7ff7fdg12/",
  "dfff7f55g10/7ff7fff7f5ffffff7dfdfffffffffddg28/7f7fff7f7f7f7f7f7ddffffddfffdfffdffdfd7",
  "fffdddffffffffdff5f5ddd5f5f5d5ffffffffddf5f7f7g10/d7g16/77ffe6cfffeccdffffcdffecffffff",
  "ffeg11/efee5dfff4d5cff4755fffffffffdd4ffe45g10/d7fdg20/cfeeeffdcg15/effcfffdfcfff7eeff",
  "fffdfff5defff55fffffffffddcfffeg11/"]

/-- Packed bitset 79 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask79 : Nat := sunMask% [
  "g24/7f66eg19/efeg15/7ff7ffefeeffff77ffffffff7ff7g44/effffffffeg11/eg22/eeg50/7ff7ffef6",
  "6eg34/6ff7g27/ef6g23/7g11/777g13/eg15/eg33/7g155/efeffffffffdffffff6fefffffdfffff6ff77",
  "fffffffdg15/7ffff7g33/7f7g47/5fffffdg15/7f7g141/7fffff7efffffffdffeefffffff4ff7g11/6ef",
  "ffffffcffefd7g162/7g45/7fffffdg13/dfff7g25/dfdg16/eg17/cfffffcdffffeg168/5fffffffff7f7",
  "ffffeffffdfceg15/ddffff76g10/ecg93/7g28/7g29/6g13/7fffffffffdg25/7fff5fffffcfcfffffdff",
  "fffffff7g41/cffeffefffffffffeg23/efffffffeg20/eefcg35/efeg10/dfdfdffffffefeeg17/dfdfff",
  "ffffdfdfffffffffdfcffeg41/efffffddfffdffffffcg42/dg40/effdffeg10/dg13/dfdg14/effdfffdg",
  "17/dg23/df7g49/7fffffdfffffffdfdfffffffffdg31/7fffff7fffff7fffffffffdfffdffffffffd7fff",
  "dddg11/5f5fffdfdf5d5fffffffffdf5f7g30/7ffff7cfffefefffffddffedg20/efeg13/755g10/dffff6",
  "g35/efefffffeg15/effcfffffcffffeefffffdfffffeffff5g15/eg11/"]

/-- Packed bitset 80 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask80 : Nat := sunMask% [
  "fff7ffffffff7ffff7fffffeg24/efeg15/7ff7feffe6ffff77ffffffff7ff6g50/effeg11/eg22/efeg34",
  "/7ffffffff7fffff7g13/dg23/dg12/7ffffdfffff7g15/7g14/7ffffffff6g23/eg17/eg11/effffeffff",
  "eeg15/6g152/effffeeg11/6fffffffdfffffffff6fffffffdg15/7ffff6g29/dfffff7g11/efffffeg29/",
  "4ffffeeg15/7f6g150/cfdfffdg11/4g17/cfffffdfdffc7g169/dg15/dffdg19/7dffdfdffdg275/effef",
  "ffeg34/eeg44/7ffff7fffff7g66/7g29/6g53/6fffffdfcfffffdg15/7g34/effffffcffffeg12/cfeeg2",
  "4/eeg15/eeeeg28/eg14/dffffffcfcffffffefeeg17/dfcfffffffffdg11/efeg123/dg26/eg20/dg17/d",
  "fffffdfffffdg29/dg13/dg33/5g29/dg67/dg14/dg12/7f7fffff7ffd7g13/7g30/7ffff6ffffffcfffff",
  "cffffcffffffffeg15/dffffcdfdfff7f5g14/e6g14/dg44/effeg23/eg20/eg11/"]

/-- Packed bitset 81 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask81 : Nat := sunMask% [
  "g12/7ffff7g48/7ff7fffff7ffff77ffffffff7f77g44/efffffeffeg11/eg22/eg45/6fffff7fffeg13/e",
  "g19/dffffff7ff7ff7g10/7g11/5fef6g23/77g22/eg11/6fffffeg11/efffffffffeg13/7f7g47/efffef",
  "fcffffffffdffcffffefffffffffdffdffffeeffffddg56/eg10/dffffff6f6fffffdfffff7ff76ffff7ff",
  "dffdg12/7f7ff7g93/7g170/cffeffffffffdg26/efdg186/dg16/7fffff7dffff5g18/dg240/7ffffffff",
  "efffffffffeffffffeg22/7g11/eeeg48/7fffff7g37/7g28/7g29/67g22/cg25/7fffffffffdfcfffffdg",
  "16/7g40/efffffeg55/eeefeg48/dfcfdffffffefeeg17/dfdfffffffdfdfffffffffdfcg27/dg16/effff",
  "fcdg10/cg42/dg46/eg20/dfffdg19/dfffdfdg15/dg23/dfffffffff7g38/7g16/dg11/ddg28/7g23/dff",
  "fdg27/7f7fff5f5f5d7fffffffffdf5f7g30/7ffff7ffffffefffffcdfffdffffffffeg27/755g11/dg63/",
  "effeg23/eg20/eg11/"]

/-- Packed bitset 82 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask82 : Nat := sunMask% [
  "g17/7fffffffffeg20/efeg18/7ffffe6ffff77ffffffff7ff7ffeg47/effeg11/eg22/eeg20/eg29/7fff",
  "ffdffdffffffffdfffffffddg10/dffffff7ff7g13/7g15/7g68/eg188/cfcfffefffffffdfff6fefffffd",
  "fffffffff6fffffdfdg15/7ffff7g35/7g23/dg17/7g11/dg15/7f7g149/dcfcfffcfffeffffffd4g17/cf",
  "ffffdfcffd7g166/dffdg44/dg17/7g29/7fffff7g27/dfffffdfffffff7g15/dg13/7g149/dffcffffffc",
  "eg15/dcffff77g10/e4g62/dfdg11/ddfdfffffffffdg16/dfffffdfffffffff7g79/7fff6fffffffcffff",
  "fdg51/cfeeffcg62/eefcg35/efefffffdffffffdfdffffffefeeg17/dg23/cg149/dfdeg10/dg33/dg76/",
  "dfff7ff5g10/7g15/7ffdg49/7g17/dfffdg10/ddg11/5ffffdff5ffd7g11/5f7g30/7ffff7cfffffdffff",
  "fcfffedg24/dfffffdfdffd7f5g15/6g43/eg15/eg25/dfffff5g15/eg11/"]

/-- Packed bitset 83 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask83 : Nat := sunMask% [
  "g23/7g10/eg15/efeg19/efefffff7fffffffff7ffff7ffefeg31/dg11/cfffffffdfffffdg17/dfffefcg",
  "15/dfffffffdfffcg23/5fffffdfdfffffffffdfffffffdg11/dfffffffff5f7fffffffff7f7g41/eg21/e",
  "g29/efefffffffff7f7g17/efffeg143/dfffffcg29/cfffffdfffff7g11/7ffff7g29/7fffff5g41/7g11",
  "/dg17/7g11/dg18/7ffff7ffffffeg59/7g31/6g14/dffefefffffefffffffffcg11/7g11/cffdff5g26/d",
  "g23/dffffffdfffffdfffffffdg21/5f5g29/dfffdffffdg26/dffdffcg17/cg17/effffffffdg17/7ffff",
  "fdg20/6ff7fffff7ffffffffeg11/dfffffcfffffdfffff7ff7ff4g26/7g134/7fff7g10/dffcfefffffeg",
  "15/dfffff7fff7f4fffffeg77/dg29/dg15/7fffffffdg26/77fffffcfefffffffeg27/7ff74fffffeg17/",
  "5ffff7ffffefeg35/efffeg15/cg21/cfeg19/efffcfffdffffdg23/dg26/efffffdg11/dg165/dg10/dg3",
  "6/cfffffcffffdg22/edfffffdg14/7g15/dfffffdfffffffdfffffdg11/7fffff5fffffffff7g11/dg31/",
  "7ffffffff5ffcfffffdg17/cfffffdg11/6fffffcff5ff5g14/7ffcffdg24/5ffff5cg11/cg29/7fffffdf",
  "fff57g11/dg11/dffffdg14/7g17/eg19/efffdg17/efffff5g17/efefffffff"]

/-- Packed bitset 84 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask84 : Nat := sunMask% [
  "g50/eg47/eg81/efeg603/eg91/eg17/efffffffeg33/eg173/eg107/eg17/eg197/efffffffeg33/eg165",
  "/eg113/eg41/efeg19/efffeg297/eg275/eg115/eg41/eg23/efffffffff"]

/-- Packed bitset 85 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask85 : Nat := sunMask% [
  "g74/efffff7fffffffff7fffffffefeg31/dg11/cg13/dg17/dfffffcg15/dfffffffdfffcg23/dfffffdf",
  "dfffffffffdfffffffdg11/dfffffffff7f7fffffffff7f7g41/eg21/eg29/eg11/7f7g17/eg147/dfffff",
  "cg29/cfffffdfffff7g11/7g34/7fffff7g83/dg142/eg15/dg23/efffff5g26/dg30/dfffffdfffffffdg",
  "21/df5g29/dfffdffffdg26/dg41/effffffffdg47/7fffff7g206/7g25/eg15/dg11/cfffffeg107/dg15",
  "/7fffffffdg33/cg41/eg33/efeg35/efffeg37/dg25/dg291/eg10/dg22/effffffdg14/7g15/dg13/dff",
  "fffdg17/5fffffffff7g11/dg40/7ffdg23/dfffffdg11/7fffffdg23/dg27/7fffffcg11/cg29/7fffffd",
  "ffffd7g11/dg11/dffffdg108/"]

/-- Packed bitset 86 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask86 : Nat := sunMask% [
  "g23/7g26/efeg21/efffff7fffffffff7ffff7ffeg83/eg51/7g47/7f7fffffffff7f7g41/eg53/effffff",
  "fff7f7g17/eg147/dfffffdg29/cg11/7g11/7ffff7g29/7fffff7g53/dg17/7g134/eg17/eg41/cffdg60",
  "/dfffffdg97/dfffffcg17/cg17/effffffffdg17/7g29/7fffff7g71/7g134/7g17/cfffffffeg15/dg11",
  "/cfffffeg77/dg29/dg15/7g41/efeg39/cg23/dg47/eg41/dg25/cg59/eg231/eg55/7g15/dg13/dfffff",
  "dg17/5fffffffff7g11/dg40/7ffdg23/dfffffdg17/dfffffdg14/7ffdg27/5ffff7cg47/dffffd7g11/d",
  "g31/7g17/eg47/5g17/efffffffff"]

/-- Packed bitset 87 in the quad geo2r02neg x certificate. -/
noncomputable def certificateQuadGeo2R02NegXMask87 : Nat := sunMask% [
  "g80/7fffffffff7fffffffefeg43/eg37/eg51/7g47/7g11/7f7g279/eg29/eg11/7g11/7g34/7fffff7g1",
  "14/eg59/7g51/eg45/7g93/7g109/eg56/7g212/7g19/efffffeg27/efffffeg165/eg41/eg33/eg37/eff",
  "feg355/eg55/7g63/7g52/7ffeg41/efffffeg23/eg27/7fffffeg11/eg29/7g149/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R02NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R02NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R02NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R02NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R02NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R02NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R02NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R02NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R02NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R02NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R02NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R02NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R02NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R02NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R02NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R02NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R02NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R02NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R02NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R02NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R02NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R02NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R02NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R02NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R02NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R02NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R02NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R02NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R02NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R02NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R02NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R02NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R02NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R02NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R02NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R02NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R02NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R02NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R02NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R02NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R02NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R02NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R02NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R02NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R02NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R02NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R02NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R02NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R02NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R02NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R02NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R02NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R02NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R02NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R02NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R02NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo2R02NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo2R02NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo2R02NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo2R02NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo2R02NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo2R02NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo2R02NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo2R02NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo2R02NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo2R02NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo2R02NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo2R02NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo2R02NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo2R02NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo2R02NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo2R02NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo2R02NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo2R02NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo2R02NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo2R02NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo2R02NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo2R02NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo2R02NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo2R02NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo2R02NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo2R02NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo2R02NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo2R02NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo2R02NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo2R02NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo2R02NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo2R02NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [22233, 169386, 24000, 64935, 33944, 50318, 22306, 107140, 97489, 86, 44169, 50501, 170026,
    137410, 63972, 22413, 68326, 50420, 17415, 17285, 179025, 59431, 178295, 65000, 22656, 225223,
    22699, 317, 78279, 65785, 86153, 22352, 188727, 25152, 81340, 44321, 16966, 7159, 44414,
    95949, 100172, 7625, 120789, 45251, 170067, 220843, 40485, 7510, 72388, 107931, 173986, 7485,
    81482, 72773, 164083, 40953, 34176, 65843, 34567, 141242, 51011, 120624, 41005, 183030, 18196,
    95972, 999, 22935, 84600, 31357, 184647, 98934, 63896, 72445, 7639, 7774, 91807, 59695,
    159428, 89701, 233197, 73041, 80826, 44747, 25636, 40558, 79600, 162781, 90692, 155115,
    170111, 28186, 176616, 189766, 8398, 68054, 68429, 84514, 125001, 91745, 32016, 51041, 59755,
    125066, 18111, 31936, 170129, 30956, 2677, 65055, 108590, 65894, 78752, 40320, 25914, 23209,
    233214, 66278, 7940, 1285, 121240, 138019, 127833, 61011, 183771, 137953, 87736, 193602,
    178308, 86408, 169421, 137977, 160362, 92143, 170284, 2039, 170298, 184971, 35327, 42600,
    184994, 121000, 170236, 164549, 19844, 60539, 121922, 175560, 213150, 8638, 201133, 8675,
    1870, 1450, 125450, 119976, 227403, 29936, 51498, 23292, 159016, 121197, 175928, 26468,
    154636, 170323, 45865, 99370, 117634, 203998, 154654, 170485, 125330, 170362, 170380, 53865,
    170534, 192622, 11456, 53083, 170611, 170559, 195361, 66637, 184861, 150923, 81717, 8527,
    193659, 170312, 25786, 225147, 80853, 140432, 170342, 32038, 174267, 87789, 81185, 86638,
    52625, 154698, 47435, 35749, 193249, 30051, 136550, 28220, 146975, 11281, 73928, 2440, 115557,
    233218, 233236, 127873, 46286, 92861, 97610, 86754, 43720, 130230, 157074, 24447, 113459,
    10388, 99684, 164854, 157478, 11587, 115662, 118847, 42063, 102637, 4066, 54314, 113961,
    39983, 92525, 164900, 170424, 164313, 91938, 113603, 173768, 46073, 170409, 86453, 26083,
    170725, 167957, 61574, 114487, 129987, 138446, 130010, 118488, 65518, 170677, 107953, 80038,
    84989, 170527, 53755, 69222, 172948, 20214, 41460, 33844, 121975, 90974, 52965, 26271, 98212,
    11365, 61838, 101855, 54051, 170757, 172994, 78875, 87452, 18746, 130122, 170636, 118821,
    122102, 89951, 118350, 122193, 74117, 170714, 102979, 141147, 32386, 118474, 3068, 134570,
    47469, 151226, 47539, 35530, 170592, 43695, 54279, 62088, 141439, 118375, 170959, 109730,
    170960, 181094, 85241, 12620, 171001, 142598, 171020, 12665, 171039, 109935, 114679, 209839,
    171040, 12764, 148167, 154844, 90263, 233256, 152468, 142724, 36262, 181266, 90367, 167447,
    71951, 83128, 233278, 122580, 171217, 36453, 181354, 171263, 122690, 162472, 233285, 83401,
    103641, 211063, 4910, 233304, 221138, 171306, 233314, 27255, 233340, 88872, 233346, 167506,
    233367, 173245, 171360, 179396, 233378, 116571, 47870, 110492, 93562, 189649, 21003, 114009,
    110513, 233406, 143380, 153020, 233415, 131343, 171423, 171452, 99810, 233426, 42881, 233448,
    158740, 210338, 48287, 48289, 171516, 168527, 143645, 177482, 114036, 233463, 158088, 211458,
    165790, 233486, 204568, 29316, 158973, 122950, 233501, 233515, 165929, 21428, 171605, 114062,
    68746, 37234, 233521, 233548, 104175, 171676, 123361, 171683, 217902, 80269, 171720, 171728,
    5759, 171772, 186386, 151647, 207272, 131902, 177665, 200462, 171781, 14803, 218862, 193966,
    188269, 5807, 117197, 233567, 177807, 156983, 171884, 151445, 175243, 171891, 233568, 148676,
    233591, 97188, 171929, 15136, 171945, 233604, 23758, 233631]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [171989, 63160, 172012, 137514, 104768, 210050, 233636, 94780, 15316, 111536, 233653, 205062,
    233675, 233690, 233704, 195293, 24934, 94851, 172037, 37692, 57332, 186625, 132764, 123983,
    123985, 30622, 113682, 132820, 233714, 172111, 172127, 124042, 76005, 43300, 136502, 233735,
    63379, 27636, 111679, 98652, 233758, 98671, 15546, 220050, 139881, 49263, 172150, 191678,
    172170, 132919, 166508, 233773, 49412, 233784, 141723, 218078, 15708, 30672, 85427, 88986,
    172239, 213996, 172266, 15800, 140903, 180448, 233792, 172431, 172432, 214198, 126614, 233818,
    233829, 97407, 89127, 166765, 233842, 233865, 233875, 149762, 97798, 137601, 58319, 133689,
    40368, 175000, 16411, 16420, 112200, 163593, 172527, 58536, 151786, 146377, 233890, 30776,
    146409, 158319, 154472, 38276, 233904, 22052, 38371, 167043, 145384, 50140, 172703, 22153,
    76774, 39761, 175538, 196824, 124798, 42293, 151502, 89657]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [31744, 59099, 167724, 30879, 6860, 63838, 50, 16818, 38514, 163662, 189684, 50368, 78193,
    31428, 102055, 95838, 31773, 25148, 44214, 302, 167732, 31215, 31270, 78320, 127415, 25260,
    80691, 102068, 68345, 40523, 77944, 447, 70708, 140279, 64950, 28393, 70637, 97838, 31816,
    59224, 69001, 96074, 72684, 50939, 22463, 151801, 31831, 187377, 72792, 100762, 25475, 34396,
    146642, 917, 24538, 50844, 168415, 64157, 33652, 23017, 64057, 91812, 79685, 18026, 173980,
    193585, 164135, 18917, 7995, 137772, 89727, 322, 65942, 8432, 167261, 167320, 7806, 1045,
    25402, 136257, 60264, 29529, 112376, 1346, 7228, 173692, 66719, 60994, 125128, 188673, 51578,
    200178, 76960, 174685, 134520, 92605, 233921, 119889, 167994, 77272, 82183, 11563, 100876,
    19499, 41219, 42235, 200697, 118268, 174480, 59644, 965, 192270, 17786, 45131, 120769, 125107,
    45189, 98160, 1278, 66019, 137837, 174443, 25706, 137810, 120802, 168453, 206416, 8760, 19043,
    65401, 121826, 175280, 172854, 71429, 147875, 155401, 174643, 19724, 73823, 45913, 206507,
    81591, 218377, 19793, 45993, 97587, 86322, 164505, 9277, 198359, 23427, 155848, 73551, 80024,
    52569, 198226, 29835, 20067, 112484, 147890, 206870, 102530, 117770, 66456, 114533, 82323,
    86729, 52764, 137436, 100523, 217383, 174089, 69343, 28155, 3966, 185185, 156626, 113236,
    108561, 175958, 53251, 60661, 88217, 18813, 74337, 77418, 171318, 32799, 67407, 210379, 67408,
    194141, 233942, 228535, 14719, 230542, 206919, 213781, 14868, 174794, 80578, 233966, 139632,
    233971, 173443, 67714, 188190, 29116, 99213, 213964, 221924, 233998, 57725, 174202, 63501,
    87130, 223448, 128575, 89403, 214254, 234009]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [3, 27934, 44125, 29131, 38500, 234025, 79706, 99324, 22683, 44448, 17152, 63741, 38559, 129334,
    18321, 175836, 65029, 70320, 168803, 200848, 155480, 99419, 108038, 146529, 9933, 20088,
    175210, 77392, 127180, 158119, 159685, 214512, 224908]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [63741, 17152, 17134, 27934, 167209, 22683, 167182, 34290, 99324, 50752, 100714, 91507, 7058,
    40926, 7861, 6984, 60086, 128752, 38559, 68847, 25203, 81225, 107587, 175055, 1978, 32086,
    2060, 99419, 108038, 42631, 146710, 179440, 30013, 40682, 192532, 47393, 26833, 158119,
    139465, 14703, 104410, 15007, 234043, 98739, 105621, 16630]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [17152, 29131, 27934, 38500, 44448, 234025, 99324, 50752, 100714, 22683, 167182, 91506, 6984,
    128752, 38559, 18321, 175836, 65029, 61509, 183536, 146529, 107678, 86059, 184580, 168803,
    96409, 175055, 99419, 108038, 189976, 81630, 87717, 79952, 30013, 40682, 9819, 9933, 20088,
    92615, 175210, 77392, 158119, 159685, 139288, 62685, 111276, 98739, 124418, 234057]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [30843, 3, 63741, 44125, 29358, 167182, 70320, 25203, 1144, 40926, 34290, 42028, 7861, 92111,
    20088, 60636, 137207, 104410]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [31744, 40415, 68, 6860, 63741, 59194, 95838, 64950, 31773, 30894, 127119, 77944, 28898, 17134,
    7023, 221325, 79685, 189684, 76860, 41055, 167182, 6984, 38559, 141097, 40523, 44381, 44474,
    40869, 172735, 102068, 372, 34290, 91568, 68345, 7317, 187719, 234078, 200696, 140279, 31816,
    31831, 170044, 70637, 71014, 59855, 38522, 40926, 151801, 174443, 31530, 128752, 118312,
    155316, 771, 102196, 31474, 8246, 17215, 17079, 167320, 978, 33708, 108836, 24277, 8231,
    24353, 167830, 34006, 25402, 112376, 7995, 192254, 25555, 137820, 137772, 8188, 188673, 24300,
    81651, 91673, 60086, 33678, 69126, 168453, 45313, 184696, 1310, 38589, 193585, 164204, 50735,
    168401, 188312, 19043, 121826, 172854, 81182, 1744, 125128, 45913, 164591, 109074, 155848,
    30013, 47080, 173125, 112426, 24155, 96123, 7228, 129375, 216097, 99406, 18519, 175294, 9149,
    34706, 155401, 209325, 8541, 25669, 42466, 218377, 19793, 138378, 47315, 40682, 87803, 115505,
    179471, 81225, 173062, 29253, 71475, 29835, 47393, 42483, 11305, 130293, 3868, 52944, 115614,
    107815, 9526, 69343, 173164, 114248, 82481, 93349, 100885, 11657, 64605, 34577, 45135, 25445,
    127153, 73769, 29957, 175055, 134239, 2060, 32101, 113349, 38828, 164533, 40041, 42618, 26573,
    98257, 164505, 121946, 61061, 82175, 192532, 77272, 77281, 147890, 102530, 115396, 117770,
    79826, 82318, 234082, 2382, 190088, 82323, 85006, 99580, 121454, 175308, 47140, 35065, 3847,
    71538, 154781, 52979, 10317, 61899, 11962, 173151, 173181, 35093, 82444, 100876, 10455,
    234103, 23580, 12039, 234125, 32704, 34930, 41574, 122188, 4060, 129775, 173222, 32741,
    100198, 71350, 113509, 171318, 173283, 48180, 234137, 194539, 175787, 234148, 201426, 234174,
    234184, 234200, 67407, 107435, 234219, 216507, 181644, 104181, 117043, 234232, 33003, 234255,
    139457, 104410, 150781, 234263, 75701, 94639, 182759, 170005, 217998, 205046, 166425, 173443,
    127086, 234274, 132836, 76074, 99213, 63501, 234043, 234301, 173557, 234314, 39605, 197384,
    191912, 27815, 172453, 21874, 200606, 234330, 234346, 220222, 234359, 105656, 16630, 205515,
    38336, 234379, 16714, 234392]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [167724, 30879, 50, 6909, 16818, 102055, 50368, 100714, 63838, 302, 44214, 44442, 17152, 28393,
    17172, 44364, 127415, 25260, 119003, 99324, 25706, 25203, 72684, 59228, 50488, 79468, 156577,
    107587, 72792, 50844, 150977, 91812, 23017, 185287, 59644, 7806, 136257, 29529, 1346, 120802,
    25475, 174240, 151017, 150548, 8890, 189976, 45530, 174058, 30088, 196952, 88181, 64057,
    38603, 965, 41142, 192270, 125107, 66019, 34350, 51181, 29545, 69140, 8760, 1978, 32086,
    174012, 92174, 45844, 60994, 19724, 81591, 84694, 82183, 206870, 52764, 72521, 120095, 53852,
    9485, 141969, 174089, 11439, 26833, 185185, 147977, 30183, 88203, 113236, 175958, 23560,
    99511, 234414, 210379, 223042, 111293, 206919, 234416, 234433, 29116, 57725, 174202, 234458,
    89325, 234057, 128575, 189533]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22216, 30879, 63800, 16818, 95822, 6909, 100714, 38489, 63933, 40431, 29385, 76893, 145444,
    173679, 44442, 163996, 169959, 150977, 217303, 17247, 99324, 17057, 68381, 34122, 86073,
    234478, 167776, 68066, 17031, 25260, 164190, 156577, 51462, 192215, 120835, 38603, 167260,
    25203, 24201, 173699, 86329, 164889, 50488, 360, 44929, 1078, 60314, 68009, 207061, 754,
    155776, 200855, 51220, 1978, 167929, 125620, 214807, 42267, 88181, 50449, 64991, 59375,
    189716, 18020, 7806, 50844, 173692, 91766, 201846, 73757, 101704, 45414, 225692, 168987,
    163744, 163734, 189976, 176668, 100449, 73592, 86554, 46214, 53852, 30088, 2458, 141969,
    173111, 67025, 30183, 234488, 34914, 60702, 73468, 234504, 173802, 202464, 116920, 153360,
    111239, 199649, 234514, 144634, 173881, 234458, 173897, 146525]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [167724, 22216, 27934, 50, 63800, 63838, 38489, 50368, 100714, 173679, 76893, 180707, 70618,
    44442, 40431, 44214, 217303, 99324, 17247, 360, 25260, 25706, 156577, 7385, 192215, 17031,
    173699, 59228, 44364, 1078, 24201, 101724, 61871, 1346, 25475, 91812, 200855, 151017, 23017,
    1978, 125620, 73592, 26150, 30090, 234542, 99511, 38704, 38603, 41142, 136257, 125107, 96054,
    754, 51462, 52441, 169563, 142099, 92174, 108038, 163734, 189976, 86554, 46214, 3275, 2458,
    196952, 141969, 67025, 30183, 88203, 23560, 109479, 205755, 234504, 173802, 210379, 223042,
    234548, 202464, 234568, 68522, 157067, 234589, 29116, 173881, 234458, 173897, 58398, 234057]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [30879, 50, 16818, 100714, 95822, 38489, 50368, 68973, 127127, 91507, 167209, 173679, 163996,
    7861, 28385, 63933, 167776, 150977, 59224, 68381, 84508, 167260, 77129, 25203, 234478, 29358,
    127415, 25260, 86073, 50912, 50488, 17031, 17786, 50844, 151017, 107587, 24201, 35261, 150548,
    50449, 59375, 965, 71044, 70751, 68009, 120802, 72792, 207061, 91812, 174240, 174277, 200855,
    29545, 51220, 170213, 66778, 168987, 81591, 88181, 322, 41219, 38704, 189716, 44929, 41142,
    136257, 34350, 91766, 69140, 8760, 174012, 2258, 168956, 160373, 173756, 176668, 188845,
    182305, 60574, 198226, 100449, 78081, 114555, 52764, 72521, 120095, 53852, 30088, 9485,
    127677, 74306, 234542, 174089, 26833, 30183, 108133, 34914, 99511, 10588, 82544, 54264,
    125405, 2632, 156829, 234504, 56278, 224632, 116920, 191226, 177730, 97143, 234416, 104712,
    199649, 172206, 205667, 136522, 234605, 146525]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [31744, 167724, 22216, 6860, 100714, 27934, 63838, 63800, 50, 16818, 95838, 31211, 64950,
    221325, 50368, 78193, 44214, 44442, 77944, 44364, 31773, 41055, 167182, 6984, 38559, 102068,
    44474, 68345, 79685, 38522, 163933, 156577, 50752, 175797, 7385, 141097, 28393, 234025, 99324,
    24340, 59228, 151801, 124872, 25402, 81651, 79468, 198286, 128752, 136257, 192254, 168415,
    70987, 64057, 173980, 72912, 917, 18917, 7995, 25475, 151017, 33654, 89727, 175856, 65942,
    8432, 1310, 125107, 168803, 174443, 137820, 137772, 188312, 41074, 23017, 107678, 118268,
    45189, 90708, 25706, 108836, 91812, 175836, 142099, 99419, 125128, 30013, 86671, 192270,
    45135, 27971, 98160, 1346, 7228, 66019, 175055, 176821, 71198, 108038, 45913, 46626, 45993,
    81614, 81630, 73551, 40682, 119889, 29253, 138580, 198894, 61093, 29835, 174058, 42483,
    164613, 196952, 234542, 96873, 69343, 11439, 54164, 100876, 175958, 41142, 120769, 25555,
    1278, 137837, 41027, 73769, 26422, 29957, 8760, 175280, 42457, 81182, 2980, 155401, 45844,
    81591, 218377, 127473, 189976, 84694, 198359, 77978, 115690, 147890, 47393, 174546, 114533,
    82323, 137436, 3275, 30090, 174711, 175308, 69589, 41489, 87905, 71538, 35537, 141969, 52979,
    10307, 61899, 142220, 82444, 30183, 30192, 113236, 10455, 53251, 19499, 74337, 11657, 32799,
    176009, 205755, 165741, 108352, 175787, 183640, 211499, 210379, 116787, 5478, 234219, 234614,
    223042, 169994, 234548, 139288, 62685, 233942, 14658, 139442, 139465, 234630, 14719, 211702,
    14868, 174803, 118149, 166147, 112709, 163230, 5967, 80578, 49018, 150819, 234647, 94679,
    234589, 132844, 220401, 29116, 99213, 57725, 174206, 111853, 234458, 87218, 146241, 173897,
    112168, 89325, 16466, 124475, 220222, 234057, 141059, 89403, 205515, 176234, 38336]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [30, 59099, 302, 78320, 31428, 29131, 29349, 31903, 163662, 140279, 31831, 25260, 112936, 98925,
    193585, 100383, 33626, 146652, 70637, 22463, 38603, 197527, 174480, 60994, 23155, 42235,
    200697, 84503, 184580, 7806, 34577, 29529, 193220, 51181, 8169, 71429, 176440, 189937, 163734,
    137477, 76960, 86729, 52764, 77392, 174089, 3966, 142203, 91010, 184328, 11563, 156626,
    182479, 60636, 35608, 77418, 227128, 6304, 233971, 98739, 200606, 223448]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [68, 29349, 189684, 78320, 76893, 33626, 70618, 28898, 31975, 30894, 140279, 31831, 85832,
    24277, 112936, 40431, 70637, 193585, 17247, 146652, 40869, 1078, 155316, 8231, 125620, 79952,
    63822, 95898, 60086, 8169, 51462, 92174, 32146, 25815, 81225, 73592, 38603, 184580, 60293,
    25445, 34350, 68020, 52441, 34706, 1698, 189937, 163734, 98257, 167936, 101724, 76960, 9819,
    121454, 107815, 125353, 61871, 173137, 11563, 156626, 134630, 143277, 175166, 173802, 227128,
    186376, 174850, 15007, 68522, 68934, 172024, 157067, 205046, 198621, 63501, 173557, 112069,
    145167, 200606, 176393, 156262, 189533, 202918]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [30, 59099, 302, 78320, 29370, 31430, 29131, 29349, 22717, 31889, 59615, 70618, 100383, 112936,
    98925, 33626, 146652, 40869, 162267, 200697, 174480, 141819, 8169, 52441, 60636, 76893, 23155,
    42235, 38603, 84503, 184580, 34639, 176440, 163734, 125620, 101724, 79952, 9819, 86729, 52764,
    107815, 125353, 3966, 159827, 182479, 35608, 134630, 175166, 227128, 176576, 171585, 191192,
    174850, 68934, 112069, 145167, 200606, 176393, 156262, 202918]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [302, 189684, 78320, 80691, 17134, 140279, 31831, 17172, 25260, 70708, 7806, 193585, 31816,
    146642, 38603, 174480, 25203, 72792, 118312, 50939, 50844, 197527, 168453, 60994, 51578,
    155848, 95898, 184580, 34577, 29529, 120802, 60086, 28691, 8231, 81225, 70637, 42235, 200697,
    1782, 25445, 193220, 174240, 1978, 71429, 1698, 147875, 176438, 19793, 9277, 76960, 92605,
    233921, 52569, 192532, 206870, 102530, 117770, 52764, 99580, 81925, 47107, 120095, 9485,
    127655, 174089, 159825, 147977, 88181, 184328, 11563, 156626, 234414, 216507, 191192, 111293,
    15007, 234416, 63501, 137377, 49941, 98739, 200606, 128575, 189533]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [31744, 30879, 6860, 16818, 50, 95838, 59194, 63741, 29358, 68973, 163662, 50368, 44214, 31215,
    77944, 167209, 17134, 167182, 68831, 79685, 189684, 127415, 302, 91507, 31270, 44381, 38559,
    17079, 40523, 7058, 25260, 172735, 7317, 34290, 97838, 79706, 28393, 59855, 70597, 59224, 447,
    40926, 7719, 150977, 102182, 137681, 72792, 155312, 151801, 7861, 134146, 50939, 31831, 86073,
    100762, 50912, 25475, 59375, 200697, 965, 167320, 125107, 771, 102198, 1045, 187377, 91766,
    8231, 31482, 70637, 18026, 65942, 68847, 84508, 129334, 7995, 60086, 151017, 800, 69140,
    44929, 70320, 193585, 60264, 45131, 1278, 50844, 174240, 137744, 29545, 121826, 24379, 8804,
    125128, 174685, 7099, 189716, 71044, 38589, 25402, 34577, 17786, 96123, 129375, 34350, 25203,
    164174, 107587, 69126, 19043, 185287, 121210, 179484, 198856, 60994, 179491, 179720, 60471,
    81591, 198212, 155848, 200228, 176267, 41219, 59644, 44959, 18917, 1144, 168401, 168453,
    206416, 2060, 107945, 2886, 174012, 176438, 192372, 121308, 45913, 42631, 19793, 173756,
    69460, 109074, 23427, 34827, 179440, 179471, 167994, 29835, 82183, 174058, 120095, 24681,
    164969, 29718, 11305, 11332, 175312, 158931, 147977, 88181, 108561, 100885, 54205, 121689,
    108206, 51097, 41142, 136257, 29529, 25445, 120802, 29959, 80798, 8760, 175280, 134239, 73500,
    174602, 79766, 35282, 77062, 147869, 1698, 38970, 66778, 155401, 138072, 218377, 73227,
    160373, 164505, 121946, 176668, 125655, 73551, 176844, 233921, 188845, 182305, 81225, 52569,
    198226, 172934, 192532, 129976, 206870, 102530, 115396, 117770, 114555, 2382, 82323, 52764,
    85006, 121446, 72521, 42685, 53852, 40097, 30088, 175308, 9485, 9493, 74286, 234657, 109400,
    35537, 99057, 146849, 141969, 82408, 172987, 66255, 135930, 174089, 26833, 113236, 234682,
    60661, 12039, 3569, 54264, 122188, 81095, 46333, 79077, 62071, 208841, 125405, 145529, 60712,
    46351, 100198, 127194, 156829, 48180, 160930, 234701, 69937, 103970, 67407, 56278, 175188,
    122987, 116879, 200411, 14271, 181644, 234712, 188696, 139457, 14703, 206919, 104371, 177730,
    104410, 174794, 97752, 234416, 104712, 94639, 233971, 127086, 153921, 132844, 128411, 97259,
    31137, 154151, 135606, 188190, 172206, 198620, 234735, 49517, 234750, 234754, 174934, 234458,
    173557, 136522, 197384, 191912, 23876, 95507, 21874, 89325, 105621, 128575, 234359, 133867,
    39720, 187156, 105706, 234009, 145339, 16714, 234781, 234392]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 30843, 167724, 59091, 31428, 227114, 112320, 31309, 44125, 102068, 64991, 70708, 24538,
    164135, 80689, 167261, 45189, 66019, 19716, 82175, 60636, 178842, 14719, 173443]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [22378, 64950, 31773, 68, 63933, 38500, 68381, 372, 28898, 50488, 7023, 30918, 102068, 127119,
    17057, 30894, 170044, 76860, 234478, 112320, 91568, 6984, 184696, 50735, 112376, 98140, 77133,
    33708, 207061, 24201, 150548, 175599, 38706, 167260, 46385, 70751, 164194, 45189, 978, 164137,
    68009, 68363, 164533, 101075, 34914, 28939, 24300, 24155, 98989, 81651, 160030, 7387, 137768,
    141279, 216097, 1727, 86518, 46641, 19260, 40682, 82175, 53712, 118540, 71538, 74306, 11439,
    169918, 54012, 35093, 136348, 60636, 93351, 188878, 82544, 2632, 171318, 175787, 143601,
    216507, 116920, 199649, 166440, 221865, 156148, 124165, 99213, 57725, 234786, 49921, 101913,
    16630, 175683]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [167724, 64950, 31773, 44364, 102055, 25148, 17172, 28898, 372, 102068, 28691, 128752, 141099,
    31309, 38514, 24538, 79468, 119003, 68345, 30894, 70708, 6984, 80691, 72684, 39883, 146805,
    200178, 184696, 192270, 66019, 164058, 7387, 91812, 939, 216097, 150548, 42235, 167261, 25555,
    45189, 50735, 112376, 98160, 81651, 25706, 137810, 33708, 108836, 101704, 65405, 61426,
    162953, 45844, 19724, 73823, 51578, 30013, 40682, 82175, 112480, 147890, 47393, 99580, 47107,
    164613, 196952, 87905, 11439, 169918, 175958, 171318, 234802, 175787, 169994, 216507, 173443,
    99213, 57725, 137377, 234820, 39605, 101913, 16630]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [3, 30843, 126889, 68381, 227114, 127119, 28898, 112320, 44342, 59239, 16902, 70704, 38706,
    176247, 64991, 167261, 24538, 52032, 80689, 96205, 28939, 44961, 18321, 24155, 164137, 68009,
    137827, 73115, 105829, 2258, 167929, 1727, 147737, 77312, 130017, 214602, 96781, 41552, 43870,
    178842, 111376, 234842, 199649, 156148]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [40, 6860, 39776, 25036, 22386, 118212, 28400, 59194, 31197, 31211, 127362, 50318, 17057, 265,
    17010, 63933, 44426, 24043, 67996, 50449, 17247, 169959, 164009, 29385, 163996, 97895, 85832,
    217303, 192215, 7058, 44414, 44364, 162, 44319, 25152, 64040, 25524, 17992, 65336, 66019,
    164079, 50685, 43485, 71027, 51462, 194730, 860, 59855, 234478, 59631, 28661, 65131, 84349,
    175256, 28014, 187374, 19582, 41144, 44961, 886, 7485, 25469, 17758, 28515, 29449, 163933,
    194036, 164172, 43532, 45200, 68009, 65041, 17365, 84825, 98171, 71014, 90692, 193453, 173982,
    108779, 187757, 711, 51220, 184696, 164262, 164137, 51240, 771, 120835, 164217, 137837,
    164083, 164204, 141752, 34563, 174443, 102196, 44686, 98158, 8432, 50957, 120859, 120890,
    45414, 98188, 136860, 164451, 96281, 164470, 155150, 40682, 51915, 18433, 77010, 8702, 34949,
    71389, 149874, 28745, 168023, 108022, 42565, 137843, 18527, 221355, 176786, 32422, 64424,
    45767, 32433, 150934, 120965, 182383, 164533, 197806, 163744, 73201, 91913, 53566, 109560,
    42252, 19846, 164591, 160415, 68858, 136762, 25807, 229804, 188573, 192525, 52633, 86680,
    53681, 101225, 2440, 73937, 81953, 2458, 54481, 170596, 164822, 187857, 101855, 163437, 35134,
    87982, 96904, 73700, 3556, 91039, 60732, 26341, 164901, 35730, 82617, 88033, 121724, 162966,
    61348, 155466, 121151, 115321, 164390, 42558, 164293, 164313, 1515, 164362, 8726, 164512,
    98192, 125534, 77062, 25786, 72494, 164549, 80865, 73227, 23391, 84676, 125620, 51579, 23427,
    87726, 87803, 178445, 29839, 138427, 46149, 164745, 170501, 129987, 138458, 164949, 165017,
    61663, 35354, 138480, 46214, 112499, 64243, 73874, 150072, 102444, 163395, 164799, 96683,
    174049, 41311, 3789, 96744, 174711, 68158, 74303, 107813, 10317, 29873, 157074, 173171,
    170615, 35101, 10388, 61986, 11664, 159500, 118847, 43557, 157400, 97962, 129777, 140385,
    165103, 9597, 126928, 134492, 45313, 2035, 73500, 189596, 34782, 9334, 79983, 52594, 82200,
    78081, 136633, 3154, 194238, 79826, 86704, 92727, 137436, 152062, 183797, 42267, 47080, 90966,
    136917, 73973, 127677, 164986, 234862, 98212, 165045, 77107, 29738, 44053, 93431, 23615,
    138292, 165077, 62080, 136375, 173013, 107945, 101044, 173125, 234870, 234882, 62148, 88344,
    12230, 165130, 176949, 54711, 74529, 234907, 165139, 234926, 4158, 62263, 160070, 64654,
    148043, 30287, 150394, 210153, 4303, 78152, 231357, 138763, 192724, 165205, 109843, 177087,
    234942, 165219, 234955, 165248, 69734, 165280, 165322, 88568, 69791, 122520, 165333, 165356,
    72575, 152468, 135108, 181266, 169623, 126037, 209676, 210007, 165546, 36604, 83433, 20817,
    165580, 13438, 62512, 165596, 106886, 195874, 217755, 145903, 5001, 146495, 234968, 93526,
    139144, 139194, 165651, 165680, 143314, 165724, 42872, 171499, 212573, 215991, 165749, 210354,
    56215, 143741, 233486, 122867, 98835, 234987, 165833, 165849, 155541, 56396, 181580, 216957,
    223172, 161363, 123493, 111168, 123534, 56613, 161383, 149520, 177644, 235003, 235013, 139508,
    151416, 94308, 178857, 48841, 166102, 166118, 5866, 235031, 148565, 63053, 63070, 166147,
    235047, 166211, 183978, 15007, 100356, 235061, 235085, 48967, 41693, 166252, 148710, 43204,
    166265, 166278, 235092, 75728, 146126, 235108, 166329, 166357, 166368, 57051, 221812, 94694,
    235127, 168225, 182759, 37607, 167614, 166390, 192982, 169841, 235136, 235153, 156420, 175416,
    57482, 205125, 37805, 186766, 49289]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [175435, 166508, 119171, 105093, 15617, 135586, 235169, 133035, 87011, 234735, 235192, 166566,
    33929, 215503, 196546, 166601, 226125, 166614, 191832, 135687, 166629, 140998, 205324, 161835,
    89052, 137372, 49789, 166656, 166725, 166739, 235204, 234301, 97762, 232185, 111996, 16258,
    235224, 21831, 221964, 235242, 58258, 166826, 95561, 85530, 235258, 205396, 219042, 166863,
    166878, 235275, 145354, 167027, 235293, 162186, 27896, 223869, 167043, 146525, 167065, 145384,
    58916, 50096, 220311, 234392, 124798, 235296, 167103]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [167724, 33944, 22233, 23980, 63800, 24000, 68, 63741, 6984, 107140, 317, 22585, 50488, 102068,
    22352, 28898, 167776, 145444, 76860, 77936, 30894, 59431, 189684, 40431, 24086, 64062, 79685,
    16966, 68326, 7023, 31237, 22306, 86011, 167830, 31806, 127119, 84600, 7995, 34290, 38489,
    7806, 7569, 157039, 187719, 168401, 38603, 44645, 176628, 18111, 200696, 25555, 167868, 79744,
    207245, 44747, 167260, 28639, 18323, 129375, 60086, 127442, 200855, 65904, 33678, 24300,
    18020, 60314, 119824, 233236, 118546, 24155, 125064, 84664, 151594, 35327, 80853, 43958,
    195393, 53842, 82391, 96846, 67025, 30930, 44929, 7625, 22935, 66130, 120789, 222535, 73288,
    164282, 149997, 129576, 3702, 1698, 71198, 167929, 8541, 42466, 168987, 26546, 160337, 115519,
    134359, 179471, 100449, 192551, 26677, 11225, 99580, 121454, 92462, 3298, 130293, 115614,
    30137, 11962, 2498, 173164, 82039, 38704, 95972, 38589, 91673, 34618, 1423, 18451, 79891,
    167878, 151124, 8709, 175280, 121197, 34706, 77034, 45962, 168037, 214807, 31575, 184781,
    125655, 18640, 20006, 190295, 77272, 112480, 147890, 80056, 109126, 96350, 168048, 53893,
    87923, 66549, 109425, 204160, 231892, 91084, 219310, 235319, 178534, 188379, 202175, 190496,
    12769, 4663, 168134, 177270, 235343, 157726, 55413, 171383, 107410, 42881, 234200, 169704,
    235357, 234504, 235366, 143865, 5508, 177711, 56933, 5995, 6134, 151445, 235387, 49129,
    163959, 72217, 235396, 234043, 128485, 16147, 235410, 235434, 173557, 179921, 112000, 112028,
    16420, 235442, 218912]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16818, 24054, 170026, 40768, 167182, 360, 44442, 70618, 50501, 70637, 95822, 221325, 95945,
    372, 115029, 40869, 141242, 50428, 17134, 44381, 22656, 188312, 59890, 31773, 7159, 66278,
    81388, 7359, 40953, 156577, 25207, 30909, 66778, 72624, 100172, 7228, 184861, 119960, 78364,
    45808, 87952, 65000, 76893, 18214, 34577, 65843, 25445, 41017, 18389, 201846, 125450, 162349,
    134239, 45865, 164564, 46590, 189976, 130010, 149413, 46870, 136550, 35770, 10063, 42483,
    81970, 168470, 52965, 53083, 103199, 54728, 54767, 42135, 85241, 36262, 27206, 93562, 56290,
    193966, 219813, 117170, 234263, 168201, 97174, 214706, 170005, 15708, 50001, 21874, 16411]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [16805, 22278, 33536, 59180, 16818, 44442, 50497, 70618, 126794, 24054, 40869, 486, 81, 95822,
    372, 51041, 167209, 156577, 44118, 149927, 167267, 184558, 24115, 112342, 7237, 7534, 34076,
    17479, 119668, 235469, 64329, 30909, 45008, 91855, 147499, 136057, 130170, 169507, 11399,
    17118, 70691, 18214, 1093, 60052, 23188, 50883, 78635, 25207, 211179, 201846, 223838, 19038,
    162349, 155390, 122269, 66772, 179490, 46031, 9303, 10996, 113420, 66497, 96871, 122320,
    119931, 39186, 54728, 36058, 142807, 88677, 217799, 93779, 208953, 57197, 235486, 72230,
    50001, 235488, 90568]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16805, 22278, 33536, 167182, 59180, 360, 100714, 221325, 44442, 70618, 126794, 40869, 372,
    44118, 167209, 32016, 44381, 156577, 164243, 66278, 28473, 76893, 18389, 180729, 33626, 23188,
    17479, 201846, 122269, 81561, 169507, 115744, 184558, 70691, 100172, 965, 1093, 168803,
    184861, 81717, 134239, 168841, 179490, 163734, 168992, 46031, 235514, 149413, 146676, 42483,
    182430, 66497, 96871, 182295, 11399, 10417, 163475, 142807, 217807, 116871, 205871, 56800,
    170005, 72230, 16250, 50001, 235488]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [70276, 16805, 22278, 33536, 16818, 24054, 115029, 95822, 6928, 50497, 50428, 167209, 91507,
    22656, 44118, 7534, 30952, 109309, 72624, 100172, 1093, 149927, 91855, 18389, 147499, 235469,
    84440, 78364, 149413, 70633, 18214, 50735, 78635, 25207, 64347, 134239, 35282, 46031, 235514,
    185020, 169507, 113420, 66497, 53083, 87952, 100306, 220639, 54728, 162992, 168527, 87043,
    178995, 235488, 90568]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16805, 23957, 40414, 28370, 22233, 23980, 33536, 97475, 42313, 22278, 44118, 81, 184558, 59180,
    44455, 76860, 486, 59431, 167183, 59381, 40431, 38489, 68980, 7099, 24054, 127126, 28898,
    97488, 24086, 25143, 40234, 17216, 167209, 101927, 22775, 145452, 187721, 118767, 68381,
    182937, 235522, 167267, 70691, 34076, 127446, 22483, 120489, 16966, 167164, 162927, 147499,
    78185, 28473, 119824, 136057, 65904, 18214, 23188, 157039, 106532, 124990, 79744, 167260,
    25207, 84636, 18020, 44822, 1093, 60052, 40306, 60314, 50883, 44645, 235469, 189816, 78899,
    91790, 87737, 40331, 30930, 45008, 38721, 78635, 7237, 7534, 151594, 235545, 201355, 68412,
    24115, 167327, 86197, 27971, 149927, 91855, 91677, 69403, 173956, 2690, 41095, 66683, 38763,
    223838, 84664, 19038, 66727, 140412, 8819, 45802, 179490, 18640, 170385, 32248, 99555, 92392,
    26116, 81225, 86645, 87814, 73422, 20150, 46182, 92462, 113420, 79035, 3298, 118546, 11407,
    93302, 70423, 28581, 26875, 101945, 24153, 1811, 129821, 164382, 167363, 127790, 81717, 9110,
    98231, 122269, 169062, 120413, 71198, 206030, 168985, 46031, 115519, 26106, 86629, 53625,
    188850, 146676, 20185, 41293, 81925, 121446, 200913, 10177, 167381, 74286, 167392, 2477,
    192620, 67025, 122320, 109425, 119931, 52338, 11500, 39186, 122157, 38862, 108189, 157498,
    78375, 122216, 145743, 10804, 77462, 109190, 122241, 85878, 78226, 54789, 90246, 167427,
    235555, 207640, 55413, 88677, 211054, 171306, 116376, 13485, 167513, 235570, 216364, 140718,
    143284, 217807, 217817, 235598, 167529, 235605, 159550, 5508, 14652, 235617, 27609, 68935,
    23771, 118404, 163959, 37637, 72230, 49438, 98701, 235634, 163087, 111875, 235434, 112028,
    231053, 114157, 208731, 192192]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [167724, 22585, 63800, 24000, 63741, 189684, 30894, 22352, 222618, 77936, 127119, 44442, 965,
    1196, 66130, 1259, 169889, 52032, 20006, 11962, 38603, 18323, 65956, 41017, 60086, 91766,
    34618, 149997, 175280, 168833, 175585, 79633, 127863, 173164, 187894, 163475, 12769, 157726,
    169704, 169733, 159468, 132068, 37887, 16147]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [44102, 22329, 22795, 6815, 17079, 44442, 70938, 22602, 167137, 39866, 101967, 120540, 221322,
    175844, 41017, 72799, 17497, 44251, 38603, 1196, 1259, 65956, 65875, 11694, 146460, 7624,
    45111, 84618, 91766, 107242, 168833, 52032, 112868, 52503, 23471, 115005, 77350, 160444,
    134835, 65589, 169704, 15703, 148974, 38358, 112228, 141182]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [167724, 16850, 22329, 24000, 63800, 6815, 70618, 59353, 126794, 30894, 149837, 22795, 44442,
    70938, 120540, 127119, 221322, 41017, 72799, 17497, 40869, 1186, 50663, 10417, 44251, 22916,
    965, 125159, 65962, 200855, 97931, 175280, 107242, 168833, 129443, 52503, 189606, 77350,
    173154, 2512, 187894, 11487, 169704, 169733, 118785, 235662]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [44102, 70276, 16894, 6835, 22329, 17079, 6815, 24000, 70938, 120540, 221322, 175844, 72799,
    91766, 50497, 95898, 65956, 73236, 61037, 146460, 125410, 45111, 1196, 84618, 149997, 175280,
    214605, 233236, 159036, 142265, 41591, 213083, 88499, 182548, 220797, 31161, 112228, 141182,
    192180, 230653]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [167724, 16805, 28378, 16850, 33536, 23980, 22233, 22278, 24000, 63800, 63741, 486, 59180,
    16966, 40869, 44118, 70618, 30894, 22306, 33626, 184558, 44442, 22795, 31309, 126794, 167209,
    97488, 222618, 64329, 51041, 70691, 127119, 44251, 157039, 60086, 76893, 28473, 106532,
    136057, 17497, 31806, 167267, 59431, 17118, 40431, 18020, 214733, 200855, 33678, 22483, 17216,
    167260, 66130, 81369, 17479, 965, 45008, 50663, 44747, 38704, 1186, 18323, 201846, 11399,
    7965, 30930, 44822, 24115, 192270, 112342, 125064, 60314, 175294, 155390, 8819, 3702, 46031,
    81561, 9303, 192549, 188850, 146676, 77350, 92462, 200913, 87923, 201355, 67025, 173164,
    10417, 101945, 1093, 50556, 24153, 27971, 90708, 91677, 41017, 34618, 1409, 79901, 52427,
    127790, 81717, 151588, 8709, 77188, 9110, 19038, 129576, 162349, 206443, 34706, 140412,
    168833, 122269, 150498, 179490, 129443, 73823, 168985, 19790, 97583, 184773, 170485, 98948,
    18640, 19266, 115505, 81225, 61621, 9905, 190295, 10996, 46182, 3298, 74286, 82391, 66497,
    92921, 96871, 11365, 122320, 54728, 54765, 225827, 167443, 235673, 23636, 235681, 216364,
    217807, 93779, 169685, 169704, 169733, 159550, 153239, 123051, 235662, 205871, 23771, 57120,
    235486, 72230, 156523, 205219, 15802, 16099, 50001, 38005, 95545, 105560, 58352, 235703,
    16420]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22216, 68772, 100714, 68, 22352, 360, 76860, 22585, 6984, 164243, 127442, 24086, 182937, 44645,
    221325, 317, 7569, 135917, 97931, 22413, 44214, 2677, 168803, 78635, 7995, 180729, 119824,
    108836, 118546, 200696, 100172, 22916, 50887, 163291, 86011, 8541, 129948, 172934, 149413,
    109425, 72217, 63501, 16250, 235442]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [68772, 6815, 7099, 97475, 76860, 22585, 145452, 28898, 44455, 59353, 38489, 164243, 127442,
    44214, 182937, 34076, 187721, 25143, 149927, 23196, 7534, 44645, 59613, 124990, 17696, 120489,
    29470, 78635, 81355, 119824, 84694, 118546, 18214, 22916, 91855, 7237, 65862, 1811, 29947,
    192475, 84664, 66727, 107242, 71198, 73804, 32248, 109425, 119931, 28581, 55413, 118785,
    230615, 111875, 146323, 235442]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [22216, 68772, 68, 6815, 27934, 63869, 50432, 115028, 360, 120489, 28898, 59613, 38489, 69053,
    44455, 59353, 182937, 180729, 69038, 137398, 22413, 167807, 135917, 168803, 100414, 81355,
    7534, 65862, 164243, 97931, 107242, 125486, 70996, 44214, 29470, 22916, 78635, 7237, 163291,
    29947, 66727, 129872, 8541, 164563, 98257, 84694, 9982, 109425, 41546, 152191, 20857, 118785,
    153719, 23867, 16250, 208557]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [68, 22352, 97475, 77936, 76860, 145452, 22585, 317, 24086, 44455, 38489, 28898, 182937, 164243,
    127446, 24054, 7023, 187721, 86197, 25207, 7534, 34076, 44645, 120489, 149927, 78635, 7237,
    7995, 65956, 81355, 147499, 119824, 163291, 118546, 11962, 200696, 18214, 68422, 60052, 91855,
    38721, 23188, 223838, 149997, 84664, 71198, 8541, 98257, 92392, 20006, 109425, 119931, 28581,
    207640, 157726, 55413, 88677, 171482, 167529, 235605, 5508, 163959, 72217, 235442]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [70276, 16805, 23980, 16818, 42313, 22278, 24000, 44118, 81, 184558, 77936, 24054, 168895, 7099,
    22585, 167209, 50497, 102068, 22352, 167154, 107654, 76860, 17118, 28898, 95822, 24086, 17079,
    189684, 91507, 210788, 235522, 68381, 50803, 84369, 78185, 119824, 157039, 22775, 22483,
    38489, 44822, 25578, 225223, 23188, 50883, 129375, 147499, 127446, 79744, 65904, 30952, 40529,
    18214, 167260, 1093, 1057, 173956, 167868, 168896, 78899, 91766, 207245, 17042, 45082, 91855,
    7237, 235469, 28639, 168804, 149927, 84618, 38721, 22986, 84440, 87737, 223838, 19038, 112388,
    70691, 95972, 200696, 95898, 25555, 78635, 25207, 18451, 78364, 200146, 149997, 84664, 66712,
    129576, 129858, 130170, 120413, 3702, 52152, 73236, 61037, 173756, 213239, 203996, 145659,
    53625, 192549, 77332, 73920, 121446, 127863, 66497, 11399, 93302, 70423, 187890, 100306, 3536,
    11694, 103003, 51334, 18192, 44929, 18323, 24153, 50735, 222535, 129821, 46404, 175280, 34706,
    155390, 169889, 169062, 70757, 101001, 105937, 9824, 185020, 115519, 179463, 20006, 20245,
    54443, 53842, 113420, 233236, 120101, 2477, 20291, 53984, 3928, 61899, 109425, 11962, 2498,
    39186, 122139, 53374, 142265, 169097, 208845, 10804, 205583, 79102, 71747, 54728, 235721,
    204160, 125892, 235730, 88493, 190514, 88499, 36058, 169136, 235759, 209655, 235774, 157726,
    142848, 118398, 142888, 55413, 88677, 233304, 171306, 116376, 103721, 217799, 36914, 171482,
    235598, 48318, 224632, 235366, 208953, 5508, 98701, 235785, 49834, 128485, 16147, 124267,
    159726, 112000, 235792, 112028, 168293, 235817, 178995, 235488, 90568, 21967, 114157, 235826,
    192192]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [44102, 167724, 22233, 33536, 30894, 50488, 68, 6928, 63741, 115029, 59431, 108767, 50428,
    146636, 40431, 60086, 18354, 122269, 18640, 134359, 23469, 77272, 112480, 81819, 108963,
    200913, 109309, 3298, 112517, 130293, 171383]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [44102, 22233, 33536, 68, 89673, 16894, 72624, 40234, 59503, 6835, 127126, 40431, 25143, 45008,
    162927, 44455, 45111, 27971, 60314, 182935, 136057, 109569, 200913, 146460, 68422, 167327,
    86197, 69403, 7534, 198554, 8709, 140412, 46031, 87812, 77274, 108963, 214605, 92462, 3298,
    167381, 41591, 147841, 112228, 230653]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [167724, 23957, 22233, 33536, 6984, 30894, 59431, 50488, 68, 108767, 127126, 486, 63741, 44455,
    40431, 45008, 68412, 60314, 162927, 136057, 60086, 167267, 68422, 24115, 86197, 66130, 27971,
    41017, 60325, 8709, 140412, 122269, 46031, 18640, 170385, 77272, 10996, 92462, 200913, 3298,
    169704]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [44102, 22378, 169386, 16894, 189642, 68, 30894, 89673, 63741, 50488, 40228, 59503, 393, 127126,
    50428, 6835, 108767, 137413, 95880, 170051, 68422, 18354, 182935, 162919, 136057, 23085,
    19911, 200913, 146460, 72624, 167327, 86197, 173986, 179184, 169421, 9672, 109569, 23469,
    87812, 77274, 19322, 108963, 214605, 9468, 10706, 41591, 27008, 171383, 202794, 112228, 97444]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [167724, 33944, 100714, 39776, 63800, 118212, 141097, 22306, 6868, 40499, 28886, 70618, 79685,
    44442, 221325, 65785, 38514, 180707, 17247, 44381, 169959, 40869, 360, 65000, 76893, 44364,
    41055, 44319, 40431, 17322, 167830, 85832, 33626, 217303, 44292, 99324, 8432, 120859, 50556,
    137820, 40903, 40953, 100153, 163291, 78616, 84514, 28014, 17479, 31831, 7510, 164243, 51041,
    28473, 34028, 51462, 201846, 65942, 173980, 965, 172814, 164137, 96054, 41017, 29449, 107931,
    163933, 51240, 151000, 155776, 41005, 120789, 90708, 156577, 957, 168803, 31806, 180745,
    59904, 41142, 81651, 180729, 78752, 168415, 24300, 7774, 7485, 164172, 44747, 38603, 24153,
    31357, 86011, 25555, 59691, 7228, 125064, 151686, 40544, 112342, 25524, 180761, 66019, 40024,
    164286, 119960, 198555, 19022, 198797, 34706, 121270, 150514, 120389, 108910, 1423, 103020,
    41095, 81665, 193086, 78397, 34949, 8484, 162326, 180849, 23292, 101704, 10854, 18519, 175294,
    61426, 24215, 52023, 78920, 138322, 142099, 80853, 45802, 121002, 38797, 149353, 73201,
    163734, 160351, 98257, 32046, 164583, 51579, 121930, 47315, 179463, 29253, 172934, 9929,
    179212, 77350, 41293, 3298, 108981, 175308, 69589, 3808, 130293, 234862, 125353, 30137,
    142220, 35101, 157461, 93328, 54164, 157381, 185048, 109479, 112413, 113665, 112426, 10545,
    180774, 64353, 81717, 60407, 45667, 137843, 164512, 212128, 169894, 184971, 61496, 45808,
    92174, 8541, 188673, 45901, 138062, 108038, 51815, 117634, 169006, 106626, 180947, 125620,
    213150, 158550, 189988, 23442, 115505, 178437, 81225, 115690, 52633, 29839, 112480, 164747,
    130010, 11090, 216071, 185133, 61729, 120020, 194238, 35770, 89931, 176284, 53755, 11259,
    71272, 46229, 106051, 185383, 41311, 174711, 3321, 180972, 170534, 3847, 52979, 29881, 61899,
    67025, 173181, 170615, 200209, 159827, 2546, 30183, 164872, 11572, 10497, 86773, 12025,
    234103, 118821, 106018, 176300, 42116, 81512, 60854, 81182, 189976, 173772, 61061, 174267,
    9824, 106769, 134570, 47469, 46214, 92682, 10063, 80056, 154740, 81873, 93238, 42483, 99580,
    121454, 130049, 35065, 71538, 35537, 164822, 39095, 71290, 173125, 82444, 54095, 222673,
    126914, 88203, 185255, 23572, 74337, 31088, 28607, 78785, 170493, 180816, 78081, 103102,
    12096, 82675, 27044, 220639, 181045, 165134, 182542, 235846, 54767, 181061, 170911, 152244,
    54846, 235871, 190418, 77566, 235319, 235874, 135051, 4303, 138763, 235889, 181094, 85241,
    82849, 204224, 154824, 181129, 177087, 122441, 190496, 235918, 198670, 165229, 181200, 165248,
    235924, 69734, 12769, 109965, 152468, 181235, 195800, 146592, 181276, 223664, 118017, 126045,
    182573, 126064, 183858, 148252, 20709, 110137, 235937, 83227, 171219, 62429, 235960, 83318,
    202289, 47746, 234968, 74978, 217786, 113535, 235980, 235570, 143277, 189287, 131146, 93536,
    107410, 235990, 160282, 159271, 5177, 182606, 110543, 36764, 118637, 236009, 236024, 236040,
    181507, 236056, 143470, 93697, 188596, 21019, 5281, 108352, 234137, 188125, 153178, 177482,
    169704, 169733, 143770, 42997, 43091, 107435, 116871, 236077, 181580, 235662, 181593, 62668,
    234610, 181609, 223042, 236091, 94051, 234548, 202464, 169788, 216507, 165929, 75277, 114054,
    144036, 181644, 181663, 183143, 186376, 149520, 111239, 204865, 236103, 14652, 151418, 62975,
    48800, 153471, 48833, 217928, 225102, 5807, 181670, 117170, 236119, 236141, 181683, 111334,
    166147, 14921, 171868, 235047, 236155, 15057, 100016, 48967]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [166267, 97174, 148724, 146126, 235108, 104659, 148780, 214706, 68522, 209806, 57134, 172012,
    63168, 157067, 181763, 170005, 6383, 192978, 126401, 181798, 111560, 225506, 24934, 37688,
    181861, 174381, 70087, 195005, 173443, 181914, 119108, 15464, 124062, 212279, 220409, 49471,
    154235, 141723, 133046, 49533, 63501, 33315, 235192, 236168, 181937, 124243, 182044, 173897,
    158303, 16250, 50001, 221964, 200776, 173610, 16420, 16443, 182140, 16466, 235502, 234057,
    158321, 228836, 236182, 192107, 76593, 38336, 91311]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [31744, 16801, 22216, 169386, 63757, 27934, 68, 63838, 29349, 137398, 50420, 95838, 188727,
    78547, 317, 22413, 50501, 102068, 22352, 29370, 63822, 6984, 44214, 170026, 64950, 167182,
    38559, 22699, 22656, 34176, 59514, 86153, 72773, 184171, 100383, 227117, 31975, 68020, 31773,
    22795, 192270, 79458, 158479, 141819, 72912, 7639, 25475, 137772, 108836, 91812, 80830,
    164190, 38565, 33745, 84600, 18917, 50752, 23209, 233214, 188312, 198203, 25636, 120522,
    118274, 24513, 50855, 151017, 22935, 917, 91807, 98160, 1346, 175836, 41074, 174013, 125286,
    84694, 79952, 44251, 28562, 18192, 100172, 45135, 27971, 174443, 52441, 45280, 10876, 8760,
    159016, 34639, 113603, 60955, 170236, 45865, 134282, 125128, 46044, 101724, 174665, 32142,
    32146, 170362, 114399, 86671, 198894, 211258, 228026, 41460, 90974, 183327, 213285, 180909,
    11456, 173137, 229110, 198916, 53251, 95972, 107678, 2677, 184647, 137837, 7995, 29957, 1965,
    184881, 35327, 68617, 167936, 19844, 81630, 87717, 45542, 40682, 152139, 26073, 92604, 60548,
    154698, 147890, 129987, 149413, 81834, 212515, 11281, 30090, 196952, 41489, 26800, 66232,
    107815, 98212, 192622, 101855, 142006, 11587, 9565, 82496, 234125, 11657, 110397, 118897,
    101772, 93524, 205755, 13863, 199314, 165741, 236195, 236209, 236235, 143718, 234200, 48340,
    157140, 183401, 139337, 183418, 236244, 233942, 234630, 150708, 75500, 211702, 216641, 101377,
    111449, 49018, 179616, 236258, 184363, 214330, 166303, 215383, 137236, 68934, 94679, 236283,
    236301, 233636, 94780, 225405, 132828, 234274, 132844, 198621, 174206, 213996, 180448, 21762,
    234458, 236318, 236326, 235711]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [30, 50, 16818, 31430, 59410, 24000, 16966, 22717, 22233, 81340, 78320, 97623, 22733, 77944,
    173678, 29131, 17415, 78193, 42235, 118268, 86078, 25706, 124959, 59615, 98925, 42457, 164613,
    26271, 35608, 107140, 164017, 84503, 25914, 72836, 71429, 154636, 45913, 20233, 3275, 53810,
    44024, 96873, 172994, 61968, 182479, 18746, 160914, 211568, 176576, 236340, 172527]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [40, 70289, 63741, 68772, 76860, 16966, 127119, 81340, 24000, 17415, 173678, 29470, 22233,
    192215, 167743, 22916, 64120, 66130, 124951, 98925, 97931, 33678, 164017, 86078, 45035, 60314,
    78635, 141201, 25469, 66727, 66308, 24581, 195393, 81561, 137896, 182326, 2458, 164613,
    122320, 173004, 111996]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [30, 63741, 68772, 24000, 22717, 31430, 107140, 78322, 97623, 29131, 173678, 192215, 50415,
    22916, 124959, 167743, 7471, 66130, 78635, 59615, 98925, 71429, 164613, 35608, 164017, 84503,
    86078, 84451, 34150, 66727, 195393, 164450, 137896, 20233, 3275, 182326, 2458, 175313, 172994,
    61968, 182479, 195077, 211568, 116905]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [30, 40, 63741, 68772, 16966, 81340, 24000, 63972, 22233, 97489, 127119, 124872, 17415, 77944,
    192215, 33678, 25706, 66308, 81561, 3275, 53865, 2458, 164613, 87905, 54481, 96873, 61871,
    54051, 10388, 173004, 172527]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [40, 16801, 16850, 28378, 68772, 22216, 63741, 27934, 68, 25036, 22233, 29470, 70312, 30894,
    50449, 63838, 127362, 16966, 59194, 162, 137398, 17010, 22483, 6921, 135858, 22413, 115028,
    193426, 28661, 69053, 59431, 70691, 44251, 31975, 33678, 29385, 176592, 84349, 98925, 71014,
    214733, 97931, 44214, 127119, 192215, 38704, 17497, 18111, 60086, 22795, 70996, 84600, 60314,
    135917, 59631, 22916, 44961, 167807, 771, 18020, 18314, 7995, 187374, 114399, 101945, 44822,
    192270, 31994, 45035, 66130, 164204, 98158, 66727, 156735, 122269, 19846, 32142, 206475,
    45542, 61621, 32488, 170501, 182326, 164613, 87923, 201355, 173137, 87982, 115744, 41546,
    7965, 33745, 45200, 65336, 137837, 78635, 25469, 18077, 73274, 79901, 189895, 52427, 182362,
    26423, 9110, 66308, 129872, 168833, 107937, 164698, 1698, 45765, 8870, 129443, 168985, 195393,
    52480, 80865, 19790, 217312, 66387, 86329, 84694, 101724, 81561, 184773, 137896, 40682,
    179885, 23471, 100449, 10996, 2458, 99055, 69606, 213285, 107813, 10317, 122320, 39183, 10417,
    91461, 122062, 12228, 204099, 103254, 236366, 142807, 235681, 216364, 236381, 192836, 165680,
    217807, 222971, 165749, 108387, 236395, 236402, 146509, 177707, 208155, 107488, 182761, 94780,
    220422, 235169, 205247, 166566, 87139, 23867, 49889, 111996, 38005, 105560, 235703]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [24000, 102068, 30859, 50420, 6984, 40776, 22585, 317, 167182, 167743, 31773, 170026, 59613,
    65131, 80830, 95838, 178295, 7357, 164017, 45135, 7569, 179944, 34150, 31261, 18323, 24513,
    27971, 91807, 22752, 71027, 25475, 182995, 68020, 147890, 3898, 164190, 100172, 86078, 72912,
    50855, 917, 168816, 26406, 164313, 42565, 125286, 170236, 45865, 102737, 20099, 149413,
    125724, 192622, 103199, 236429, 93562, 212204, 211702, 216641, 101377, 180448, 21762, 220189,
    89137]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [23980, 33536, 24000, 77895, 22278, 59353, 17140, 97488, 67996, 31261, 170026, 182937, 31773,
    64329, 167743, 63869, 65862, 187757, 59613, 184558, 167209, 81369, 50663, 98171, 18006,
    182995, 34150, 69038, 167267, 65131, 45490, 102710, 17118, 17216, 486, 45008, 24513, 27971,
    71027, 29947, 164313, 42565, 19038, 164563, 46031, 98948, 149413, 188850, 164998, 152191,
    20857, 93779, 210354, 153719, 133205, 208557]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [33536, 77895, 78547, 30859, 6984, 317, 40776, 167743, 170026, 63869, 31773, 65131, 80826,
    17118, 7357, 179944, 59613, 50415, 72920, 91807, 182937, 7569, 34150, 200676, 113190, 31261,
    486, 27971, 182995, 68020, 19038, 3898, 164190, 45008, 24513, 50855, 69038, 26406, 2760,
    97996, 225147, 170236, 174643, 164563, 45490, 46031, 102737, 20099, 149413, 109647, 236443,
    93562, 236459, 101377, 133205]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [23980, 33536, 24000, 22386, 102068, 67996, 76860, 6984, 317, 65131, 80826, 167182, 7569, 59613,
    22585, 265, 81369, 44645, 167267, 17118, 167209, 44929, 18323, 27971, 98171, 187757, 68020,
    65904, 3898, 200696, 100172, 45008, 141823, 71027, 164083, 164313, 149413, 109425, 72552,
    35134, 236429, 93562, 210354, 165833]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16801, 70289, 22246, 16858, 63741, 22216, 68772, 30859, 63757, 27934, 63838, 29349, 137398,
    70312, 167743, 6984, 29470, 127119, 24087, 31889, 192215, 31773, 38528, 78547, 95838, 173678,
    170026, 115028, 167182, 50415, 78322, 70996, 22413, 91503, 100383, 40776, 7357, 86231, 86153,
    59613, 59514, 97931, 44251, 179944, 80830, 31261, 22795, 30894, 29368, 25475, 124951, 227117,
    84349, 68020, 108836, 98925, 164190, 72912, 31975, 176592, 91812, 113190, 84600, 45135, 86168,
    38704, 192270, 33745, 66130, 141819, 175274, 168816, 7569, 65894, 151017, 167292, 198203,
    174013, 183219, 22916, 31994, 24513, 27971, 917, 34150, 52482, 87923, 26301, 164017, 84503,
    64120, 45035, 50855, 91807, 78635, 84451, 18077, 50752, 77010, 182362, 66308, 24581, 97996,
    182250, 222659, 147643, 182383, 125286, 170236, 46031, 84694, 137896, 206475, 114399, 86671,
    198894, 101115, 102737, 182326, 2458, 174067, 196952, 3898, 26816, 125724, 61771, 10317,
    209886, 52326, 61982, 101249, 122062, 7965, 137837, 26406, 25974, 79901, 66727, 225147, 68617,
    8870, 46555, 65446, 80865, 19790, 174665, 81630, 81561, 35023, 26073, 53572, 20008, 20099,
    170501, 149413, 10996, 81834, 147912, 82266, 11889, 101225, 98349, 184309, 90974, 164613,
    69606, 175313, 224162, 107815, 180909, 85025, 115744, 41546, 125789, 82470, 216281, 170559,
    61186, 10574, 82496, 121612, 175991, 79493, 145710, 99534, 79103, 181021, 115888, 204099,
    103199, 184529, 236366, 122520, 152501, 156839, 99810, 236459, 234200, 183401, 168870, 14122,
    199369, 139337, 236244, 37203, 75451, 212204, 216641, 101377, 236475, 132542, 183658, 223249,
    184374, 212013, 132828, 234274, 236493, 220422, 180448, 236318, 220189, 89137, 105560, 85530,
    235711, 178208, 95654, 169885]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [30, 31744, 31430, 29131, 22349, 38559, 77895, 68, 31922, 17304, 258, 30960, 50839, 233214,
    50501, 28562, 22752, 52441, 45280, 35608, 42106, 18312, 7471, 1346, 45865, 19844, 20233,
    26800, 169528, 182479, 9565, 122083, 32861, 43129, 227062, 211568, 116905, 216512, 184363,
    27584]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [40, 28378, 22349, 68, 25036, 77895, 127362, 63869, 135858, 16966, 136249, 22483, 17010, 31922,
    59431, 17304, 258, 25469, 50839, 214733, 50449, 18314, 167807, 61621, 70691, 45008, 44961,
    34543, 22754, 18111, 167267, 52427, 184495, 45490, 19844, 184773, 211262, 182404, 32490,
    142167, 209598, 87982, 235169, 133205, 166566, 111996]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30, 22349, 22483, 77895, 38559, 17010, 31922, 25074, 16949, 183703, 118674, 17304, 258, 30960,
    25469, 50839, 214733, 70691, 120835, 18312, 65843, 22752, 207355, 229110, 35608, 38588, 7471,
    1346, 233214, 168960, 61332, 184495, 45490, 184773, 10168, 96871, 87982, 90121, 185403,
    203169, 32870, 234511, 227062, 143982, 211568, 111996]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [40, 317, 25036, 68, 22233, 22656, 16966, 102068, 193426, 50420, 59431, 17010, 18312, 44961,
    65843, 60314, 61332, 87717, 147890, 192622, 120835, 7995, 25469, 22752, 233214, 33678, 79573,
    1698, 45865, 19844, 184773, 211262, 32488, 183327, 66549, 229040, 171463, 236235, 211702,
    39515, 166357, 235169, 28328, 111996]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [40, 6860, 63741, 22216, 25036, 68, 24000, 22233, 76860, 72624, 22585, 317, 81340, 22352,
    102068, 170026, 372, 40768, 6984, 50420, 16966, 127119, 192215, 22656, 167182, 34006, 17057,
    30894, 178295, 17134, 44321, 59194, 164083, 44414, 71014, 59431, 167260, 18323, 141242, 31773,
    66278, 7359, 44645, 31975, 709, 120835, 7569, 200855, 32016, 100172, 174443, 771, 23209,
    91812, 188312, 22935, 84600, 7639, 7995, 18111, 60086, 108836, 80826, 33678, 184696, 38704,
    66130, 68020, 26800, 3898, 164204, 137827, 18433, 222535, 51966, 8709, 170236, 52482, 170501,
    30090, 99055, 68182, 38589, 28639, 2677, 31994, 60314, 65041, 34618, 184861, 26406, 79891,
    51498, 164313, 168021, 149322, 35327, 45410, 225692, 45865, 101724, 32142, 192525, 82175,
    154698, 147890, 32488, 107953, 115725, 47080, 90974, 182326, 2458, 54481, 168470, 107815,
    11365, 101855, 61871, 173151, 18192, 18020, 7625, 18077, 115266, 216097, 175055, 127551,
    66308, 134239, 168841, 1698, 45767, 60955, 125568, 46590, 168987, 195393, 19844, 23401,
    109074, 40682, 79633, 149413, 137436, 109126, 96350, 33844, 141969, 201355, 192622, 11962,
    39183, 10388, 173004, 103199, 236429, 54931, 141441, 193150, 236497, 197037, 236515, 167447,
    236532, 93562, 165680, 99810, 42881, 236549, 236209, 236235, 177466, 234200, 157140, 137120,
    171555, 234255, 211702, 236567, 218862, 193966, 101377, 228600, 183958, 75616, 163230, 15007,
    226051, 236583, 43204, 166357, 233636, 15708, 174206, 236605, 180448, 173557, 233865, 111996,
    112028, 235258, 172527]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [31744, 16801, 27934, 68772, 169386, 95838, 64950, 97489, 63972, 50501, 22413, 77944, 22699,
    189684, 63838, 34150, 137772, 53865, 107140, 200696, 33745, 50855, 91807, 127153, 25475,
    175836, 151017, 125128, 109425, 95949, 164190, 45135, 27971, 184647, 66727, 51714, 138019,
    121946, 125655, 71475, 192532, 228026, 86571, 196952, 213285, 66232, 101772, 93524, 205755,
    210379, 41716, 235127, 94780, 89127]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [16805, 27934, 68772, 24086, 70312, 67996, 22386, 265, 17010, 127362, 135858, 50449, 167776,
    63838, 22413, 176628, 164009, 17365, 65131, 7806, 84349, 29385, 127153, 187757, 162, 72912,
    59631, 187374, 122269, 81561, 146676, 86571, 137398, 44251, 200696, 33745, 44961, 98171, 8702,
    182362, 8724, 66727, 51714, 167929, 80865, 184781, 125655, 23471, 114399, 65471, 61621, 42267,
    121462, 213285, 109425, 115744, 74529, 236366, 142807, 231908, 93524, 165749, 210354, 205871,
    39515, 234735, 235711]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [16801, 27934, 68772, 70312, 169386, 17010, 50501, 127362, 135858, 95838, 50449, 29470, 29349,
    64950, 167776, 28661, 22413, 17365, 63838, 91807, 97931, 137398, 45035, 24513, 98158, 115120,
    179944, 34150, 59631, 69053, 91625, 151017, 22916, 50855, 25475, 98925, 32146, 114399, 86571,
    44214, 44251, 164190, 33745, 141819, 72912, 45135, 27971, 168816, 183731, 187374, 193600,
    182362, 66727, 156735, 125286, 86329, 84694, 81561, 45542, 23471, 20099, 10996, 81834, 196952,
    213285, 122320, 103254, 152217, 236366, 101772, 93524, 165749, 205871, 216641, 236258, 94780,
    198621, 23867, 235711]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [169386, 95838, 28898, 24086, 145444, 67996, 17010, 127362, 50501, 95949, 64950, 265, 167776,
    70637, 97489, 50449, 34290, 68326, 77944, 164009, 189684, 167868, 65066, 38489, 64991, 7806,
    50685, 17365, 118312, 187719, 45135, 91625, 193602, 107140, 200696, 141752, 61348, 136860,
    167929, 125128, 192532, 29385, 163996, 164190, 34577, 1259, 25445, 25469, 127153, 187374,
    167878, 29936, 149997, 134492, 184994, 86329, 125655, 81185, 71475, 212414, 82318, 73874,
    92727, 42267, 97610, 115614, 109425, 157074, 74529, 236609, 150394, 141439, 236637, 234942,
    165322, 177270, 20906, 173283, 165749, 234504, 131902, 104430, 233567, 63053, 163959, 182759,
    94780, 184154, 235442]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [63741, 16818, 68, 6860, 30879, 72624, 115029, 28886, 59194, 68973, 29358, 28898, 50497, 78202,
    179025, 108767, 167209, 77936, 17134, 6928, 163996, 7023, 127119, 17285, 189684, 158479,
    91507, 22585, 172735, 63933, 68381, 102068, 168895, 44292, 50488, 30894, 31237, 167830, 64991,
    70633, 200696, 38589, 96123, 50571, 65041, 51011, 137681, 234478, 28515, 155312, 978, 164137,
    25914, 50685, 210788, 84369, 86011, 59695, 1259, 34290, 220843, 31860, 68009, 18192, 119198,
    95972, 167260, 28639, 70751, 50735, 164217, 91582, 170044, 129375, 77129, 164262, 149927,
    34567, 800, 156597, 771, 168896, 127442, 102198, 170129, 24201, 189716, 147558, 196910,
    236654, 29545, 107587, 59904, 178391, 34396, 31482, 86073, 28661, 176628, 42085, 105875,
    194730, 8333, 164194, 89701, 137768, 200855, 7940, 44929, 120791, 91790, 69126, 51220, 183220,
    173986, 91766, 207245, 7806, 31936, 193585, 64347, 227403, 115373, 170380, 176652, 222535,
    125450, 64353, 149884, 84664, 19043, 175280, 79766, 176794, 77062, 121260, 174012, 113349,
    80835, 66778, 105901, 18576, 168956, 45913, 129602, 34791, 23427, 102258, 45560, 174271,
    129490, 155466, 9672, 149997, 150923, 8758, 175578, 129858, 121240, 107937, 136614, 2258,
    184994, 127209, 155403, 26502, 42466, 164564, 61011, 46572, 109560, 173756, 23401, 158992,
    176668, 20006, 71475, 29835, 77332, 109309, 68158, 88181, 53289, 78375, 1811, 18433, 119540,
    108030, 91934, 2035, 167929, 170323, 19767, 80865, 102316, 173043, 23442, 176844, 112480,
    82231, 185371, 138446, 130010, 114417, 35387, 41429, 82318, 147783, 190088, 41468, 20245,
    40097, 175308, 3354, 29718, 11305, 81970, 176885, 26800, 175338, 52965, 172985, 85030, 175699,
    2498, 35093, 30183, 64554, 127705, 93351, 113664, 236665, 12039, 53309, 137938, 122139,
    188878, 82544, 118350, 100198, 113837, 35261, 73500, 70353, 172924, 8541, 42618, 145659, 9824,
    19911, 81185, 179463, 173062, 100449, 77274, 77281, 81819, 3068, 65518, 26677, 46913, 80038,
    112499, 174032, 2382, 102841, 185319, 73920, 85006, 121454, 168048, 120095, 42283, 234542,
    68881, 66255, 26833, 130230, 61899, 157074, 157478, 82481, 108133, 114211, 34914, 35643,
    151962, 10706, 213064, 138595, 2586, 119575, 129777, 60712, 108206, 118488, 136633, 79826,
    150059, 234082, 3812, 127655, 74306, 196962, 53151, 23580, 103073, 236676, 88344, 20524,
    236690, 54728, 20545, 12320, 85172, 197002, 204160, 109673, 62263, 42135, 64633, 236712,
    170959, 180055, 155947, 4355, 236497, 177103, 236724, 177104, 177126, 71831, 55149, 142624,
    177149, 223892, 177152, 236743, 177194, 165365, 177212, 36262, 168134, 160635, 177270, 142865,
    236758, 203025, 165408, 210926, 65632, 55503, 209371, 236770, 235960, 83279, 229949, 181354,
    236791, 165506, 36510, 143014, 236807, 129063, 160726, 183896, 157788, 223843, 122738, 88766,
    177301, 211063, 36632, 150181, 165576, 13408, 88833, 120185, 13438, 157803, 86967, 222146,
    27255, 116368, 36666, 116410, 88886, 139054, 47738, 103739, 27325, 168501, 27335, 171383,
    194957, 226572, 152940, 201172, 165680, 173283, 227284, 48180, 13943, 110714, 168527, 110727,
    110745, 93822, 69937, 13986, 14014, 235357, 147113, 56224, 56252, 234504, 171542, 122867,
    236818, 224632, 168183, 122987, 14162, 236836, 5508, 5535, 236412, 231979, 169788, 216507,
    171605, 114054, 204748, 30410, 62718, 200445, 236853, 236871, 72616, 236893, 161238, 194386,
    177532, 101802, 131773, 171676, 14445, 75424, 224800, 191220]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [123543, 236908, 131840, 149520, 150652, 131902, 177711, 236919, 146086, 14791, 177740, 151418,
    234263, 63053, 63070, 156983, 132255, 191364, 177834, 181725, 41672, 97143, 75688, 236942,
    173853, 199576, 129151, 236948, 173407, 222264, 94639, 144423, 31631, 199649, 63318, 41773,
    33117, 123983, 184010, 173436, 166440, 234274, 29098, 132844, 144634, 172127, 236490, 156112,
    220050, 139857, 154151, 175429, 132972, 213034, 49407, 218476, 177926, 76074, 88912, 133046,
    99196, 236969, 172254, 105145, 233173, 236984, 178016, 178047, 178054, 215576, 83799, 236999,
    95344, 24954, 67786, 235434, 173557, 105420, 191912, 89127, 101913, 16231, 33413, 68576,
    16258, 172489, 178159, 178179, 38101, 237016, 235442, 200592, 174326, 95619, 95642, 209092,
    38205, 105608, 150283, 30776, 63671, 85541, 237031, 39720, 237044, 173644, 173929, 159734,
    175683, 90832, 146525, 206261, 178282, 124790, 42289, 224002]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [70276, 64935, 33944, 169386, 22378, 24054, 22306, 22233, 86, 44169, 16902, 38500, 40503, 17118,
    50428, 22413, 68326, 24086, 127415, 17057, 22656, 68831, 30918, 22699, 97838, 164009, 38559,
    17079, 33603, 17322, 212456, 78279, 141242, 150977, 31270, 50706, 70605, 31831, 176247, 28385,
    428, 50614, 126815, 7317, 160030, 72388, 223569, 188781, 100762, 691, 59855, 50844, 40485,
    68429, 147499, 134146, 124964, 59239, 100173, 84508, 44961, 73115, 44747, 40558, 46385,
    120341, 168927, 233214, 28186, 95949, 38706, 19582, 167320, 18231, 18323, 1278, 235469,
    159428, 137744, 33678, 71044, 2677, 129334, 1285, 25203, 1148, 72792, 162781, 219108, 69140,
    78364, 3689, 134682, 89779, 179440, 78547, 79600, 7625, 59634, 70320, 64278, 45131, 7639,
    45251, 25445, 120802, 51238, 155115, 108590, 157244, 51658, 182363, 179439, 43631, 179484,
    151904, 60539, 164607, 19260, 155848, 92306, 41552, 71699, 28939, 79719, 25400, 60268, 1057,
    709, 87736, 81758, 169421, 109208, 120928, 96255, 168453, 206416, 159016, 23299, 8804, 184971,
    77034, 19793, 69460, 170493, 187422, 183240, 46226, 42685, 121975, 136128, 31019, 167380,
    190109, 46286, 92861, 101847, 170611, 85103, 121538, 122102, 54205, 195361, 102013, 82581,
    121689, 237057, 96205, 173982, 34577, 17786, 98989, 59829, 34618, 23257, 221330, 8685, 193602,
    1500, 73757, 102353, 45667, 187821, 34647, 134239, 175928, 35282, 105951, 86518, 19844,
    203996, 213150, 121946, 8610, 8638, 173768, 125655, 92588, 87779, 170725, 188845, 198226,
    114487, 102530, 117770, 53712, 107784, 114555, 82323, 69222, 20214, 72521, 2440, 53852, 24681,
    30088, 90974, 9485, 115557, 121477, 53893, 9493, 118540, 73973, 69606, 47157, 146849, 43720,
    84749, 10317, 135930, 3477, 174089, 183349, 169918, 54012, 87952, 35134, 122069, 200241,
    65545, 173215, 18728, 136348, 203730, 115662, 60647, 170636, 18813, 114239, 203209, 11661,
    86112, 39983, 134401, 79842, 117970, 169356, 114679, 237076, 227564, 4620, 129013, 237095,
    237106, 217611, 83130, 180591, 171155, 74837, 171263, 181379, 233304, 156389, 138987, 180326,
    152859, 20906, 237129, 108350, 36914, 42881, 179328, 171516, 69932, 103970, 56278, 237142,
    237166, 146026, 208952, 116879, 237174, 158153, 123091, 181644, 223074, 139353, 123359,
    153367, 226721, 162589, 197890, 171747, 56592, 171772, 15639, 172206, 85427, 234735, 237184,
    172432, 136522, 124345, 233829, 146250, 173913, 124540, 179699, 124663, 234392]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [30843, 3, 70573, 86153, 78178, 59431, 170026, 145476, 17006, 59375, 163662, 102084, 18026, 447,
    7159, 84601, 29474, 61332, 33637, 41219, 51097, 965, 41005, 24155, 125107, 7485, 137827, 7989,
    17649, 184861, 1450, 160013, 136775, 146949, 20226, 121961, 217396, 200228, 192630, 237204,
    237218, 209554, 237232, 233285]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [40, 95822, 38489, 85832, 64975, 50408, 68784, 170026, 167776, 22352, 189780, 87659, 31187,
    6921, 44426, 29474, 112957, 25576, 124899, 16966, 102084, 76860, 33643, 184264, 162739, 34481,
    179738, 24300, 44822, 120859, 72866, 44483, 72467, 79744, 180112, 168037, 170051, 84601,
    17994, 18354, 168804, 108779, 184647, 98140, 174443, 120705, 632, 65904, 189895, 119208,
    102672, 137842, 34706, 175913, 42252, 137885, 52541, 68858, 70375, 206870, 47080, 113420,
    200913, 79067, 112517, 149445, 11962, 82039, 10388, 2606, 217755, 169941, 143645, 56128,
    193937, 37017, 237257, 14526, 95331, 124282, 58398, 84098, 167043]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [50, 95822, 38489, 24000, 65785, 50368, 86153, 167776, 170026, 81340, 178295, 302, 22352, 59431,
    79685, 16966, 63896, 6984, 145476, 98932, 7510, 76860, 24300, 72445, 112376, 184647, 98140,
    632, 529, 233197, 79575, 180112, 18026, 999, 1045, 84600, 41005, 7485, 81482, 125066, 120705,
    180849, 68363, 101075, 170714, 41219, 184696, 29529, 102182, 108779, 137827, 44483, 43575,
    30956, 136775, 80798, 170213, 34706, 198856, 168037, 70375, 52625, 129976, 206870, 115396,
    35530, 164986, 109400, 82039, 99684, 164854, 10588, 54264, 42063, 35688, 222733, 128113,
    237232, 233285, 233340, 93754, 143645, 158021, 37017, 237257, 233515, 14526, 95331, 172453,
    58398, 167043, 154572]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [30843, 3, 40, 59099, 16880, 78178, 145476, 6921, 63833, 22352, 7159, 102084, 7487, 29474,
    33637, 84601, 120859, 120705, 119200, 82039, 35688, 209554, 83159, 217755]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [70276, 40, 23980, 33944, 22386, 22278, 44118, 25036, 22378, 169386, 24054, 40499, 95822, 265,
    38500, 137413, 17118, 17010, 50428, 85832, 38489, 97895, 24086, 76860, 17079, 22352, 68066,
    112957, 17057, 44426, 173956, 29449, 17365, 107025, 44493, 31197, 70605, 17469, 64040, 172768,
    424, 188781, 146636, 59634, 108779, 25576, 18086, 189780, 59829, 28675, 711, 8246, 34013,
    41144, 18323, 1057, 38721, 23188, 147499, 235469, 101687, 99006, 174276, 25524, 19582, 1078,
    17992, 25555, 98171, 73115, 167868, 22986, 31885, 30952, 95880, 51334, 18354, 45200, 120705,
    84440, 79744, 65904, 51915, 79859, 78364, 175913, 70431, 44822, 120859, 141752, 168804, 84618,
    78635, 25207, 1393, 26406, 169421, 42558, 200090, 227341, 156774, 34706, 34647, 169062, 31575,
    70375, 73559, 23469, 61574, 42267, 46226, 113420, 200913, 52309, 187857, 170611, 93302,
    237264, 146929, 73696, 2606, 38696, 173982, 129334, 24153, 174443, 178341, 117595, 178352,
    8685, 102672, 73757, 179439, 18501, 19038, 134492, 113903, 26573, 97582, 105937, 19844,
    203996, 23085, 9334, 87803, 81227, 86680, 82200, 129987, 106698, 80056, 114555, 87889, 108963,
    2440, 41311, 53842, 73937, 53893, 112517, 73973, 164986, 120101, 85010, 149445, 11962, 61986,
    216324, 118847, 129775, 86112, 165077, 208845, 109539, 103003, 205583, 237295, 82713, 12400,
    158609, 103371, 28778, 35975, 178534, 180225, 138763, 235730, 130667, 235774, 129021, 178602,
    201626, 157726, 118398, 83159, 233304, 237129, 139194, 178716, 114825, 36914, 160933, 212573,
    200394, 143733, 237304, 37017, 235366, 237257, 178771, 237323, 216957, 48502, 223172, 94130,
    119523, 166083, 83628, 87043, 146899, 148843, 205667, 133230, 235785, 95331, 235204, 178995,
    237341, 237351, 145358, 84098, 162186, 84188, 50096, 222601]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [30918, 22656, 40228, 33643, 68326, 59855, 80735, 68784, 212456, 102080, 66278, 1285, 179148,
    173946, 7732, 120835, 45131, 81388, 72792, 691, 50844, 179231, 51658, 137842, 179484, 19793,
    28562, 86176, 17786, 98989, 25445, 168927, 87659, 33678, 10317, 95945, 59790, 100173, 170051,
    34577, 7488, 219108, 8651, 34618, 81758, 168453, 128841, 45700, 109569, 29650, 188845, 138421,
    102530, 117770, 107784, 11889, 47080, 72521, 121975, 79067, 43695, 84749, 3477, 3929, 169918,
    87952, 96371, 54218, 195361, 102013, 122364, 235319, 237076, 137001, 237371, 179398, 169941,
    237377, 165833, 153367, 128233, 237398, 167043, 237420]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [44102, 59091, 30918, 40228, 167154, 16894, 6835, 81, 89673, 59381, 182935, 127362, 22775,
    136057, 29628, 162, 50449, 173944, 175011, 7732, 100173, 50883, 31853, 61037, 35688, 29385,
    17963, 120835, 170051, 86176, 167327, 81756, 8702, 129576, 164512, 128899, 112388, 213239,
    188573, 115519, 138427, 194598, 109293, 107784, 41591, 93054, 146460, 79102, 71802, 116465,
    179398, 135223, 107133, 166062, 222238, 189446, 222076, 97444, 237420, 237429]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [24000, 81, 22656, 40228, 29385, 162, 127362, 170026, 157039, 16966, 59855, 80735, 44364, 29628,
    24353, 192215, 95945, 1285, 50449, 173944, 169959, 1310, 72384, 168927, 164512, 112388,
    107654, 28562, 28014, 33678, 31853, 162966, 130170, 164639, 10317, 164844, 120835, 86176,
    34577, 1201, 64278, 119824, 34618, 8702, 108917, 46404, 42565, 129576, 128899, 45700, 61037,
    40682, 188573, 115519, 134359, 192549, 90966, 96371, 54218, 93054, 79102, 234882, 170892,
    165139, 235319, 71802, 165356, 138942, 116465, 179398, 135223, 42881, 165833, 208953, 107133,
    166062, 128233, 222238, 189446, 85362, 95561, 222076]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [44102, 59091, 30918, 40228, 16880, 6835, 81, 59383, 16902, 80735, 59855, 212456, 136057, 29628,
    1285, 22775, 162, 17159, 95945, 173944, 120835, 179231, 7732, 51658, 17963, 100173, 170051,
    86176, 66278, 167327, 98989, 25445, 7488, 170169, 31853, 81756, 8702, 108917, 45700, 156785,
    109569, 188845, 54346, 194598, 11027, 211268, 109293, 107784, 96371, 54218, 122364, 41591,
    35688, 148002, 146460, 237444, 138987, 237371, 179398, 194652, 222076]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [70276, 22247, 24000, 33944, 22233, 22306, 24054, 95822, 38489, 16966, 59431, 50428, 170026,
    68326, 178295, 265, 17057, 22656, 6984, 97895, 24086, 76860, 17079, 31197, 33603, 164009,
    68066, 50449, 78279, 167776, 22352, 141242, 112957, 98932, 7359, 113734, 150977, 100172,
    179148, 63896, 59855, 80735, 95945, 31806, 31831, 44418, 50614, 188781, 25555, 754, 189780,
    81388, 72388, 192254, 28186, 44747, 40544, 38559, 17031, 84508, 81482, 632, 168927, 24277,
    65904, 24353, 64062, 44414, 59634, 18323, 98140, 8246, 17992, 174443, 17640, 30952, 164293,
    184696, 108779, 18077, 108590, 60086, 33678, 19793, 61061, 24300, 1078, 7625, 184647, 125064,
    1285, 167868, 709, 169421, 78364, 201140, 18519, 179484, 175913, 77034, 8606, 134682, 60539,
    9334, 78081, 99580, 35730, 141752, 7639, 45251, 137827, 8685, 29929, 51498, 9681, 164313,
    73757, 19666, 168453, 34706, 221355, 168037, 19846, 39913, 91350, 164591, 40682, 115519,
    73559, 60574, 32488, 42267, 71528, 92861, 54481, 168470, 10292, 107813, 52979, 10317, 187857,
    61838, 101855, 149445, 53083, 170611, 164889, 73468, 42049, 74117, 208845, 237057, 34577,
    25445, 25207, 18389, 137953, 237469, 213160, 180849, 42565, 73769, 91938, 187821, 45313,
    35282, 26573, 105937, 31575, 125655, 183240, 45585, 87803, 81225, 52625, 82200, 192551,
    147890, 164745, 129987, 102530, 117770, 53712, 136550, 134570, 114555, 69222, 28220, 151226,
    20214, 47080, 2440, 79040, 90974, 127677, 164986, 74303, 53961, 11962, 87952, 82039, 170757,
    173004, 106458, 10455, 53166, 74062, 18728, 234488, 115662, 195041, 121646, 38696, 129775,
    169097, 39983, 62088, 165103, 32756, 176966, 74529, 54767, 141439, 220681, 85249, 114679,
    4663, 129013, 237106, 138942, 233296, 171306, 155277, 180326, 217755, 20906, 179398, 42881,
    234137, 143601, 171516, 160959, 69932, 193937, 14034, 211458, 37017, 171555, 165833, 37155,
    181644, 223074, 131746, 222210, 123359, 48502, 223172, 119523, 14526, 14540, 15639, 87011,
    205667, 95331, 37920, 214179, 234301, 172432, 158284, 237478, 237498, 112028, 89201, 58398,
    16411, 201633, 237515, 166979, 162140, 167043, 234392]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [64935, 22378, 169386, 22386, 64950, 31773, 38500, 44169, 173679, 22699, 127127, 22413, 65000,
    223569, 70597, 65785, 372, 7317, 428, 86153, 167320, 84600, 72445, 45131, 7510, 86, 212456,
    68831, 68429, 124964, 81340, 17215, 120802, 72792, 235469, 155115, 233197, 180112, 170409,
    40869, 59239, 999, 70320, 44961, 41005, 17786, 529, 50844, 162781, 18111, 78752, 219108,
    79744, 175857, 193602, 79891, 179439, 46641, 195361, 81322, 79600, 28939, 18020, 173982, 2677,
    64278, 59829, 233214, 137744, 87736, 1450, 86408, 102353, 159016, 175928, 203996, 170725,
    188845, 61574, 107784, 82323, 72521, 53852, 30088, 121975, 9485, 35530, 35065, 9526, 11365,
    135930, 174089, 183349, 173125, 99684, 136348, 10588, 203209, 118847, 122193, 2632, 142063,
    170714, 171039, 169356, 237076, 83130, 233285, 103970, 56278, 234219, 165929, 119289, 15708,
    172206, 213996, 173913, 233906, 154572]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [40, 23980, 22278, 22378, 25036, 44118, 31773, 38500, 22386, 127127, 29385, 24043, 127362,
    192215, 17010, 17118, 44319, 64040, 67996, 169959, 212456, 18354, 17365, 44493, 40431, 17215,
    44667, 424, 85832, 1310, 233197, 129576, 134359, 84618, 147499, 235469, 18111, 31885, 79744,
    164512, 29650, 61574, 53842, 35566, 164844, 142063, 18020, 120835, 173982, 59829, 73115,
    17758, 28014, 31530, 51915, 162966, 8702, 42558, 134492, 61037, 180483, 170501, 194238,
    108963, 113420, 3298, 53893, 43730, 118847, 77107, 91039, 169116, 234882, 82713, 165139,
    138668, 171318, 36914, 188461, 212573, 237304, 216957, 87043, 85362, 15708, 178995, 162186,
    58916, 50096]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [23980, 64935, 25036, 169386, 64950, 63913, 22386, 31773, 65789, 192215, 29385, 76893, 40768,
    127127, 17010, 65000, 17247, 7317, 44319, 169959, 64040, 79685, 86153, 18178, 68429, 7510,
    44474, 372, 212456, 17215, 18214, 17365, 28014, 40431, 120835, 38603, 84600, 45131, 233197,
    44667, 162349, 64605, 67996, 81340, 1310, 2677, 66130, 41005, 529, 18111, 194036, 78752,
    31530, 184861, 127551, 164512, 29650, 42483, 195361, 7159, 40869, 59239, 79600, 38704, 66278,
    72792, 69112, 187374, 233214, 73288, 164286, 79891, 8702, 8484, 134492, 175928, 218377, 42252,
    69503, 170501, 194238, 53852, 3298, 30088, 53893, 11365, 43730, 164844, 114248, 118847, 4060,
    112454, 170714, 72575, 233285, 233314, 122858, 36914, 188461, 212573, 165929, 85362, 15708,
    128564, 58916, 154572]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [40, 64935, 22378, 63913, 169386, 64975, 38500, 44118, 22386, 30918, 17118, 17010, 22452, 70605,
    68784, 85832, 212456, 68831, 64040, 124899, 45131, 18354, 184264, 428, 81340, 17365, 25576,
    155115, 72792, 7317, 50844, 31885, 79744, 164607, 66278, 25400, 17786, 84618, 98989, 59829,
    147499, 235469, 219108, 73298, 180112, 134492, 121218, 46226, 53852, 113420, 195361, 34013,
    120835, 44822, 173982, 44961, 120859, 64278, 73115, 162781, 137744, 170169, 87736, 162966,
    51658, 119208, 102672, 179439, 19038, 24670, 29650, 203996, 170725, 70375, 188845, 175605,
    107784, 72521, 30088, 121975, 9485, 53893, 169918, 85103, 118847, 77107, 102013, 2606, 86112,
    142063, 169116, 237076, 137001, 180591, 180597, 237129, 36914, 237304, 235362, 237257, 153367,
    216957, 128233, 87043, 237398, 162186]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [70276, 59091, 40, 64935, 33944, 44118, 22378, 169386, 44426, 16902, 22656, 38500, 137413,
    16880, 64975, 24054, 38489, 50408, 17118, 30918, 44448, 40503, 97838, 40228, 212456, 68831,
    33643, 22352, 112957, 33603, 50428, 176247, 102084, 80735, 95822, 70605, 31270, 95945, 179148,
    428, 27986, 184264, 155725, 691, 17159, 188781, 59855, 120341, 50844, 147499, 134146, 176616,
    173946, 38721, 29474, 72792, 711, 117657, 31885, 98992, 34013, 79744, 17057, 38706, 41144,
    18323, 1057, 7487, 1285, 101687, 30952, 81322, 25524, 19582, 84508, 59634, 46385, 66278,
    84601, 141752, 84618, 98989, 98140, 59829, 1148, 69112, 51658, 78364, 164293, 137842, 45700,
    179738, 3689, 46039, 179996, 52309, 3477, 3929, 85103, 173004, 121538, 96371, 38696, 109539,
    7732, 95880, 28939, 100173, 170051, 44822, 44961, 25400, 129334, 120859, 17786, 17994, 24153,
    18354, 25555, 168804, 120705, 73115, 178341, 120802, 25203, 8651, 8685, 189895, 169421,
    192475, 119208, 127531, 73757, 179439, 45619, 227341, 168453, 187821, 128841, 162346, 34647,
    179484, 184971, 113903, 19793, 19844, 109569, 8606, 69460, 203996, 134682, 137885, 60539,
    225631, 61075, 170739, 188845, 73559, 175605, 194598, 102530, 117770, 80056, 109293, 107784,
    114555, 87889, 52748, 84749, 135930, 90044, 169918, 11962, 82027, 170611, 10384, 54218, 2606,
    82581, 86112, 148002, 165077, 145529, 53469, 134401, 103003, 12400, 117970, 28778, 235774,
    169593, 232367, 229318, 91121, 180591, 83159, 127012, 74854, 138987, 217755, 237304, 44088,
    37017, 237142, 204602, 237522, 235362, 165833, 237257, 163558, 97024, 153367, 194652, 162589,
    37350, 166083, 15639, 87043, 28340, 58398, 237351]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [30843, 3, 22233, 63833, 86, 24086, 71044, 60268, 45131, 50614, 29192, 141242, 223569, 180263,
    9548, 35688, 12895, 237106]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [22452, 6835, 22278, 50368, 167732, 17469, 64040, 173956, 22386, 24086, 22467, 22698, 76860,
    189780, 17079, 7989, 24561, 84440, 134449, 127556, 180133, 51334, 86176, 28611, 1341, 98171,
    79859, 42558, 134492, 34706, 128899, 112388, 169889, 175913, 169062, 31575, 211268, 141410,
    20351, 9548, 163433, 201368, 237371, 177546, 216957, 168255, 76177, 84188, 222601]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [22233, 22452, 68326, 22278, 22413, 24086, 22467, 141242, 64040, 173956, 22386, 22699, 17322,
    50614, 223569, 76860, 189780, 33678, 17079, 18231, 45131, 10317, 155115, 79859, 42558, 96255,
    121182, 34706, 8804, 175913, 24670, 29650, 31575, 183240, 170725, 149445, 87952, 235319,
    129021, 237095, 237106, 237371, 171555, 226721, 14526, 168255]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [30843, 22278, 63833, 6835, 50368, 17469, 50706, 64040, 22467, 167732, 22452, 22233, 17079,
    1278, 7989, 24561, 84440, 71044, 98171, 18100, 79859, 42558, 51612, 211268, 141410, 180133,
    9548, 163433, 11704, 237544, 168255, 76177, 237556]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,7,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,5,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,7,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,5,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,3,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,3,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,1,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,3,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,1,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,1,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,7,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,5,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,7,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,5,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,3,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,3,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,1,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,3,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,1,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,1,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (1,0,3) (-2,1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-1,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-3,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-1,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-3,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,-1,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-5,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-7,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-5,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-7,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,-3,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-1,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-3,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-1,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-3,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,-1,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-5,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-7,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-5,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-7,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,-3,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (1,0,3) (-2,-1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,7,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,5,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,7,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,5,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,3,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,3,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,1,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,3,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,1,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,1,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,7,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,5,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,7,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,5,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,3,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,3,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,1,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,3,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,1,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,1,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (1,0,3) (-2,1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-1,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-3,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-1,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-3,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,-1,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-5,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-7,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-5,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-7,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,-3,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-1,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-3,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-1,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-3,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,-1,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-5,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-7,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-5,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (1,0,3) (-8,-7,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (1,0,3) (-4,-3,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (1,0,3) (-2,-1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,0,0) (0,1,1) R02.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,0,0) (0,1,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo2.R02.NegX

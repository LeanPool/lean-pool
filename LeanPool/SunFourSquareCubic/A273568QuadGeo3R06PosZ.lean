/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R06Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R06.PosZ
/-- Packed bitset 0 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask0 : Nat := sunMask% [
  "g108/b7ffb7f5ffdfffffffc4ffccffff95a6ffb6ffffffddff9dbfffbfe4ffedefffee86ff84g12/85ff8",
  "fb7fff7f6ff848ffff426322624102ffffffff41f0cg19/c9f8caebaaf04700c2f7f3e871024g13/4100f1",
  "5191544df46ffffff263ff626222fffffff26222eff2327262236ffffffeeefeffeaaee26222e2f6f2eb73",
  "337g12/37333ff7333726b22e2f6226ffffff24012fffffff040d2cfff12426a336ffffffdf9fbdaeafae4",
  "5232e2f6f6ec6f124g13/c012f1f113526b326ff65a426f3f6fdf9ffffffff8631fcff21f42623f6ffffff",
  "ccaffcaeafff4465fc2f6ffed621f4g12/4465ff1f31f715b1f5ffffff373377fd11ffffffff17115dff11",
  "553773f7ffffffdd9fddbfbbff15315d7f7f7f9711f5g12/55115ff73377ffffffff7155f6f66f3ff11fff",
  "ffff45f54cfff95d26f23effffffccff8eeefeee8ff89c6fffeef6ff2eg12/04f00f1df1bd04f08c0ff02c",
  "f632bfaf821ffffffff4021fff465fa62a3fffffffec8f9ffeefff84221fbf6f3f8eafdg19/9d33fffffff",
  "f8f621f2e322eg12/0c024cff8acc2ea336ffffffcc8f8cffffff0f204c6fffaececcccg12/0c000f3d119",
  "50cff044f70646e322g13/0d044fff004g13/cccfcffeaabf0f200ffffffffe888g13/8f000f1d1f1f4cc4",
  "4fffe40feebeafac8f8fffffff8cccafff8c8daeafffffffffccff9fafffaf9cac8dafefafff8f8dg12/ac",
  "8c8fff9ffdfcac8d8feccd26b23eg12/04053eff0f34g12/cc8fbcaeaabeffffffffef7e9e0036g12/1531",
  "3f9d9fbd0482ff0f6034bffbbffefefffffffffefeaefff89feefffeffffffccff8caefaae8ff88cefffee",
  "8ef9fdg12/8cfc8f9dfd9dffffffaff88c2f3f3e2c2f0g15/020c2f223eg12/aeaaae0ca00c2f6ffeg18/2",
  "f222f1d111dffffff0f604c373b3f744d4fffffff24880fffffff263fffffffffccaf8fafaaaf04280f2f6",
  "f2f86c80g13/04281f15191f04880f0f690f26b236248f1fffffff95931fff8217g12/eeafbeaeaafe15b3",
  "1f2fff7ec68a16g12/4fc75fffffff4c86160fe216273f2624016fffffff24f10fff05042623f6ffffffcc",
  "9f8caeabae04210f6f6f6e860984g12/44c54f3733370691040ff11426faf6242f8fffffff26aa2eff0c06",
  "g12/cfaf8eaefaae06b80eaf6f2eg18/04090f1519170ca8f68fe88ffffffff6100ffffffff4f00eff000f",
  "fe6676ffffffffafbefeabbef4644fff6f2ef61004g14/008ff51115f48104ff6004febafffc88ffffffff",
  "fc88fcff88fcfeaffefffffffc8ffcfeaafefca8fdg25/d88ffff99fdff88fcffe8fc26f3f62723fffffff",
  "f2623feff27ff262bf6ffffffefaffefeabfe2ea3febfefffa623f6g12/262bfff733f726b7f6afebfe363",
  "22624f00fffffff24000cff00042e2236ffffffec8f8ceeefef34200c2f6f2eb71115g12/26200fb59115f",
  "4c004ff600c76767635201ffffffff4001cfff014362236ffffffdf8f9cbebabe15201c3f7f3e96001g13/",
  "76223f17111736a2369f6f1437bf37g12/26ff2effffff2fa236ffffffefafaeaeaabea6aa2e2fef2ee6e6",
  "66g12/26a22fffffff2ee2262fe22637ff3f2ff00fffffff84400cffc80cg12/dddffdaeeaae8ce8ccaf6f",
  "2e86540cg12/27f22f1dff1d04c40c0f6c0cffffffa48f0fffffffa62f2eff0f04a6bff6fffffffc8f8cae",
  "afaec62f4caf7ffeaf8f8cg12/842f2f9f3f95ffffff8f6f8cg216/2672f63551bfffffff1551bdff42a42",
  "672b7ffffffcccfacaeeabe8ceaac2f6fae8740a4g12/266aaf1551b504c0a48fe8ad"]

/-- Packed bitset 1 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask1 : Nat := sunMask% [
  "g108/b7ffb7f5ffdfffffffc4ffccffff95a6ffb6ffffffddff9dbfffbfc4ffedefffee86ff84g12/85ff8",
  "fb7ffb7f4ff848ffff426322624102ffffffff41f0cg19/c9f8caebaaf04300c2f7f3e871024g13/4100f1",
  "5111544df46ffffff263ff626222fffffff26222eff2327262236ffffffeeefeffeaaae26222e2f6f2eb73",
  "337g12/37333ff7333726b2262f6226ffffff24012fffffff04012cfff124262336ffffffdd9fbdaeafae0",
  "5212e2f6f2e86f124g13/4012f1f113526b326ff612426f3f6fdf9ffffffff0431fcff21f42623f6ffffff",
  "ccaffcaeafff4465fc2f6ffe9621f4g12/4465ff1f31f715b1f5ffffff373377f511ffffffff15115dff11",
  "553733f7ffffffdd9fddbfbbff15315d3f7f7f9711f5g12/15115ff73377ffffffff7155f6f66f3ff11fff",
  "ffff45f54cfff11d26f23effffffccff8eeefeee8ff89c6fff6ef6ff2eg12/04f00f15f13d04f00c0ff02c",
  "f6323faf021ffffffff4021fff465fa6223fffffffcc8f9ffeefff84221fbf6f3f8e8f9g19/9513fffffff",
  "f8f621f2e3226g12/0c000cff888c2e2336ffffffcc8f8cffffff0f200c2fff2ececcccg12/0c000f1d111",
  "50cff040f70242e322g13/0d000fff000g13/cccfcffeaabf0d200ffffffffe888g13/0f000f1d1f1f4cc4",
  "4fff600faebeafac8f8fffffff8c8cafff8c8daeafbfffffffccff9fafffaf9cac8dafefafff8f8dg12/8c",
  "8c8fff9ffdfc8c8d8fec8d263236g12/04013eff0f34g12/cc8fbcaeaabeffffffff6f3e960036g12/1511",
  "3f9d9fbd0482ff0f6034bffbbffefefffffffffefaaefff89feefffeffffffccff8caefaae8ff88cefffee",
  "8ef9fdg12/8cf88f9df99dffffff8ff88c2f3f3e2c0f0g15/000c2f223eg12/aeaaae0c200c2f6ffeg18/2",
  "f222f1d111dffffff0f600c373b3f744d4fffffff04080fffffff263fffffffffcc8f8fafaaaf04280f2f6",
  "f2f86080g13/04081f15191f04880f0f690f26b236248f1fffffff15931fff8217g12/eeafbeaeaafe15b3",
  "1f2fff3e868216g12/4fc75fffffff0482160fe216273f2624012fffffff04f10fff01042623f6ffffffcc",
  "9f8caeabae04210f6f6f6e860104g12/44454f3733370491040f711426faf6240f0fffffff262a2eff0806",
  "g12/cf8f8eaefaae04380e2f6f2eg18/04090f1519170488f68fe88ffffffff4100ffffffff4f00eff000f",
  "f66676ffffffffafbefeabbef4644fff6f2ef61004g14/000ff51115f48104ff6004febafffc88ffffffff",
  "fc88fcff88fcfeaffefffffffc8ffcfeaafefca8fdg25/d88fffd99fdff88fcffe8fc26f3f62723fffffff",
  "f2623feff23ff2623f6ffffffefaffefeabfe2623febfefffa623f6g12/2623fff733f726b3f6afebfe363",
  "22624f00fffffff24000cff0004262236ffffffec8f8ceeefef34200c2f6f2eb71115g12/24000f351115f",
  "48004ff600476767635001ffffffff4001cfff014362236ffffffdf8f9cbebabe15201c3f7f3e96001g13/",
  "36223f15111736a2361f6f1437bf37g12/26ff2effffff2fa236ffffffefafaeaeaabe26a22e2fef2ee6e6",
  "66g12/26a22fffffff26a2262fe226377f3f2ff00fffffff04400cff400cg12/dddffdaeeaae8ce88c2f6f",
  "2e86500cg12/27f22f15ff1d04c00c0f600cffffffa40f0fffffffa62f2eff0f04a63ff6fffffffc8f8cae",
  "afae842f0caf7ffe8f8f8cg12/840f2f9f1f15ffffff8f6f04g216/2672f63551bfffffff1551bdff40a42",
  "672b7ffffffcccfacaeeabe8ceaac2f6fae8740a4g12/2662af1551b504c0a48fe8ad"]

/-- Packed bitset 2 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask2 : Nat := sunMask% [
  "g438/7f9fffffffffdffffdfffff7ffbff7g18/5g11/dffff5g18/5fdff5g32/bffdffb7f7ffb7g26/7fff",
  "fffff5f5g18/dfffffffbdfdg226/bfff9g11/9f9fffffffffbg21/dff7ffbfffffdfffdg19/dff7ffffff",
  "ff9g133/dfdffff7g41/ddg13/9ffdffffffffdfdddg13/bf9fffffffffdfdfffffbfffffbg21/9fbdfdg2",
  "6/9dg10/bfff9fffffbg20/dbffffff7g34/7ffff5g14/1ff5ffdffffdg16/bg17/bg43/dffffdg12/dfff",
  "ffdffffdg44/bg26/dg32/ddfdg12/bfffbf7fdg11/9d9g23/bfffffff9fbdg12/dg13/5ffdff5ffd7fdf9",
  "d9fffffffbfffbg13/dfffffffffbg17/bfffffff9fffffbg23/dg17/9g113/bfffff7g15/bfffff3g17/b",
  "fffffff3ffdffbg26/dff7ffd7ffffdffbffdg10/bg12/ddffff7g29/5ffffff3ffff5dg15/bffffff575f",
  "fffddfffdg110/bfffffbg47/bg29/bg29/7g13/ddfdffff7ffffff7g18/7ffdfd7fff7ffffdd5g22/77ff",
  "ddddfffdffffffff3fbg11/bffffff7f7ffb7g68/bfffffbfffbg41/bfffffffbfffffffffbg19/7g17/bf",
  "ffffbfffbf3ff7g12/bg41/bg22/7g14/1ffdg24/bg31/dg29/bg17/bg329/"]

/-- Packed bitset 3 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask3 : Nat := sunMask% [
  "g572/b7g26/7ffffffff7f5g18/dfffffffbg233/9g23/bg21/dg11/dg26/7ffffffffbg197/9g29/bg25/",
  "bg53/9dg10/bfffbg89/bffdg86/dg73/bg26/dg32/dffdg20/dg37/bfffffffffbdg26/dffdffdffd7g73",
  "/bg23/dg17/bg119/7g47/7ffdg29/dff7fff7ffffdfffffdg10/bg48/5ffffffbffff5g16/bffffff5g34",
  "4/3fbg145/bfffffffbfffffffffbg37/bg11/3g95/9ffdg56/dg377/"]

/-- Packed bitset 4 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask4 : Nat := sunMask% [
  "g572/b7g35/5f5g18/dfffffffbdg232/9g23/bg33/dg23/dg11/9g227/bg25/bg21/bfbg29/9dg10/bfff",
  "9g92/5g91/dg68/bg121/bfffffffffbg30/dfffffd7fffbfbg53/bg55/bg159/bg40/dfffffdfffffdffb",
  "ffdg71/dg23/5g128/bg47/bg167/3fbg23/bg69/bg51/bfffffffbg47/bg11/3ff7g77/7g14/9ffdg434/"]

/-- Packed bitset 5 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask5 : Nat := sunMask% [
  "g566/bg63/dfffffffbffdg230/9g23/bg21/dg11/dfffdg31/bg197/9g15/dg13/bg19/bfffffbg53/9dg",
  "10/bfffbg74/dg14/3ffdg86/dg23/dg49/bg26/dg32/ddg22/dg48/dg32/dffdg42/bg31/bg23/dg17/9g",
  "229/bg48/dffffffbffffdg16/bffffffd7fffffddg250/7ffffff7g21/dfdffff7ffffdd5g22/7g10/dg1",
  "0/bg20/7g124/bfffffffbg47/bg11/3g57/bg37/1ffdg56/dg47/bg329/"]

/-- Packed bitset 6 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask6 : Nat := sunMask% [
  "g560/bg69/dfffffffbg229/bfff9g11/9f9fffffffffbg21/dg11/dg35/9g227/bg25/bg21/bfbg29/9dg",
  "10/bfffbg26/dbg46/dg17/dg42/bg43/dffffdg18/dffffdg44/bg26/dg52/bf7g13/bd9g33/bdg29/dff",
  "7ffd7fffbd9g11/bg13/dg83/bg135/bg34/dg29/dg11/dfffffdg23/ddg34/dg11/dg23/d7fffffdg121/",
  "bg47/bg167/3fbg11/bg11/bg69/bfffffffffbg49/bg47/bfffffffffbf3g15/bg79/1ffdg24/bg31/dg4",
  "7/bg329/"]

/-- Packed bitset 7 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask7 : Nat := sunMask% [
  "g220/ag17/8cg22/8dffffff7fff3eg34/7dffff4fffffffffbfffffb73fffffffffefbfffffffffbg11/e",
  "feg51/b72ffff7g115/eg14/bffeffffffefaffeffffffcfaffeg42/dfffffdfbdfdg123/7ffffffffefff",
  "feffffff6ffffeg11/effffffeffffeg36/7ff7g10/bfbfafe73fffffffff8f9fffffffffag21/afaf3g31",
  "/dff7ffffffff8ff7g130/efeg21/efefffffff3ff77g27/efffffffff7fe7fffff7ffefffbfafcfbfffff",
  "ff8fcfafffffffafafffffffffefffdfffffffbfafag27/8dffffdfffffad8f9fffffafbffeg14/8dbeg20",
  "/8fbcg38/b5ffdfdffdg34/aeffffffeffffeg18/affffeg30/dffffdffffffafffffbfbffebfbfbg19/bf",
  "affeg18/bfafbeg26/ag15/dffdfcbfbfbf7fff7fffffffbfad8fffffffafbfffffffffefbfafffffff2fa",
  "f2g28/dff7ffd7f7fbd1f2ffdffffbfbeefefffffffffdg23/efafbeg38/cg15/bfffffbfffafbfcffffff",
  "fffbfff8fffffffbg11/dfdfccffffffbfefag27/cg11/df8cfffffcffffffeg11/afffaeg18/cfff8efff",
  "fffafffbg28/dffdffdffdffdff9ffdg12/7g10/dcg35/6g28/7ffffff7ffff50ffffdg110/affffebg11/",
  "effffeffffffffeffeffffffeffffeffffffafeffeg26/eg134/e3fag11/bffeffffffffbff6ffffffff8f",
  "fcg42/dfdfffffb7f69ffffcbfbfbg13/bfffeeffffffffbg11/bfbfffffffbfafag28/7ffffffff7fe7fe",
  "3ff7f6bfffbf2ff73fffffffafffag64/7ffdfff7fffffff0ffdg10/cfffffffffafafafffffffafbg11/9",
  "fag11/7g27/ag15/ag329/"]

/-- Packed bitset 8 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask8 : Nat := sunMask% [
  "g220/bg41/bdg47/dffffdg255/bg65/bdg228/bfffff3g21/bg57/dg11/9g167/bg59/bg25/bg21/bfbg2",
  "9/bg11/bfffbfffffbg45/bdg150/dffffdg44/bg23/bg51/bfffbf7fff7g35/bfffffffffbg30/dff7ffd",
  "7fffbfbg11/bg41/bg39/dg25/bfffdg77/dg11/df9g53/bg40/dfffffdfffffdffbffdg12/7g205/bffff",
  "fbg47/bg167/3fbg23/bg14/dg42/dg11/bfffffbfffbg27/bg13/bfffffffbfbg30/7g14/3ff7ffbfffbf",
  "3ff7bg76/7ffdg11/9ffdg434/"]

/-- Packed bitset 9 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask9 : Nat := sunMask% [
  "g220/eg95/4fffffffffbg29/bg67/2g147/bg14/eg50/bdg163/eg51/7g18/bg21/bg301/bg21/bg53/bg",
  "11/bfafffffffffbg41/9ffeg200/bg77/bg41/bg49/7fffff5fffffffffbg41/bffeg38/dg25/eg95/ag5",
  "4/eg39/dg11/dfffffdg89/7g17/dg157/eg200/bg11/9g65/bg29/bg54/7g11/7fffff7g12/bg76/7ffff",
  "ff7g10/dg434/"]

/-- Packed bitset 10 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask10 : Nat := sunMask% [
  "g334/7g11/bfffffffffbg65/bg445/bfffff3fffffffff9f9fffffffffbg57/dg11/9g167/bg59/bfdfff",
  "ffffff9fdg11/bg21/bfbg29/9dg10/bdff9fffffbg20/dbg64/dg42/bg67/dffffdg44/bg21/bfbg51/bf",
  "ffbf7fff7fffffffbfbd9g31/bfbg30/dff7ffd7fffbd9g11/bg13/dg67/dg15/bg13/dg13/9g63/dg11/d",
  "f9g25/bfffbg31/bg32/dfffffdfffffdffbffdg12/7g10/ddg71/7ffffddffffdg110/bfffffbg47/bg16",
  "7/bfbg11/bg11/bg57/dg11/bfffffbfffbg13/bg13/bg21/bfbg45/bfffffbfffbf3g11/bfffbg79/1ffd",
  "g20/bfffbg79/bg329/"]

/-- Packed bitset 11 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask11 : Nat := sunMask% [
  "g238/9dg23/dg47/dg20/bfbg11/bfffffffffbg65/bfbffff7g444/bg11/9g309/dfbg11/bfffffffffbg",
  "53/9dg10/bfbg29/bg24/dg39/5fffffffdg34/bg72/dg20/bg23/bg23/bg29/bg23/bg17/bdg34/bg30/d",
  "fffffd7g10/dg132/bg77/bg29/bg64/dg17/dg89/7ffffff7g10/dg334/bg11/bg11/bg11/dffdg44/dg1",
  "7/bg29/bg23/bg30/7g17/7g12/bg11/bg64/7ffffff7g10/dg434/"]

/-- Packed bitset 12 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask12 : Nat := sunMask% [
  "g108/bg27/dg55/9fffdfbfffffffff9f9fffffbffbbfffbbg40/bfbffffdffbfffff9f9ff7g15/dffffff",
  "ffdfdfdg15/3g11/bbbfff3bbfff3bg16/bffffffbffff7fbfff3g17/3g11/bbfffffbffffffff7f7bffff",
  "ffff5ffffdfff935fffbg18/bf5g11/dff9f5g14/d9ff5f5f3ffffbffff7dg22/3ffdff3ff5fffff7g24/b",
  "f7g21/5f7fff5f3fffffbffdffffffbffffffffbg10/bbg26/bfbg11/7f7fbfbbg14/df19dfff3bg11/9g1",
  "30/5fffff7fffff7g33/dfffdg21/7g11/7g114/bbg22/bdg23/bffffbg10/df9g13/bffbff9f5fffdfdfd",
  "g13/bg19/9ffdffbg15/bg11/bg25/9dffffbfffffbfffbfffffbffbg18/bg25/bg15/7ffff9g14/3ff9ff",
  "ffffbfffffff3ffbffbfffbg17/bg29/bf9g11/9ffffdg16/df9fffbg40/bbfffbbg14/bfbfffbfffffbg2",
  "5/bbffbfbfbfffffffbfffffbffbbf7f7fffffffff7f9bbg27/bfbfffffffbf7fffdfd95g19/5f593fffdf",
  "dfffffffbffbbg13/dffbffffffd7g24/dfffffbfff7ffffb37g12/dg17/9g248/91ffffff7g21/dffffff",
  "3ffff91g16/9dffffd7fffffddfffdg110/bfffffbffbg11/bg32/bffbffffffffbffbg14/bffbfffffbff",
  "ffffffbg11/7g11/7f5ffdff5d57ff7ff7g21/dffff7f7fffdd55g12/7ffddffffd7fffddddfffdg10/7g1",
  "2/bfffffff7ff7bg14/bg17/9f59g20/bffbffffffffbf7fffbfffbg13/7fffbg12/7g18/bfffffbg23/7g",
  "15/bfbg11/3ffbffffffffdf5fbdffd99g19/bfffbfffffffbfffbfbf5dbdg15/bg12/bf1ffdg24/bfffff",
  "97fffff7g18/dfffffbfffffbfff9g13/bfffffdg11/9g329/"]

/-- Packed bitset 13 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask13 : Nat := sunMask% [
  "g108/bg83/9fffffbfffffffff9fbg349/bfffffbg63/5fbfffffbffdffffffbffffffffbg10/bbg62/dfd",
  "dffffbg12/9g176/dfffdg148/bg64/dfdg13/bffbff9fdfffdfffdg13/bg19/9ffdg56/bfffffbfffffff",
  "ffbfffffbffbg18/bg41/7ffff9g14/3ff9ffffffbg79/dg23/dg49/bbg53/bffffbfbg13/bffbff7g13/b",
  "bg47/bg20/5ff9ffffdfffffffffbffbbg49/dfffffbffffffffbbg13/dg17/9g248/9fffffff7g21/dfff",
  "fff3ffff93g16/9fffffd7fffffddfffdg131/bg35/bg11/bg17/bfffffbg40/ddfffffff7g21/dffffff7",
  "fffdd55g22/7fffdddffffdg92/bg11/bfffffbfffbg17/bg31/bfffffbg41/bg11/3ffbg12/bfffd9g32/",
  "bfffbg22/bg14/1ffdg56/dg11/bfffbg13/bg17/9g329/"]

/-- Packed bitset 14 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask14 : Nat := sunMask% [
  "g108/bg83/9g15/9f9g133/bfbfffffbfffbg31/bg21/bg11/bg27/dffffdfffff7g24/5g11/dffff5g18/",
  "dfdg123/bg19/bg43/7g19/df9dffffbg12/dg176/dfffdg229/bg29/bg25/bg53/9dffffbfffffbfffbff",
  "fffbg21/bg41/7g19/3ffdg24/bg17/bg43/dffffdg18/dg49/bg59/bg15/bfffbf7g13/bfbg37/bffffff",
  "fff5g19/5ffd7fffffdg11/bg13/dg41/bg23/dg17/bg249/3g28/dffffff3ffffd5g29/ddfffdg110/bff",
  "fffbg47/bg29/bg160/7g60/bg11/bfffffbfffbg17/bg31/bg29/7g17/bg11/3g15/bg41/bg37/1ffdg24",
  "/bfffffbg25/dfffffbg41/bg329/"]

/-- Packed bitset 15 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask15 : Nat := sunMask% [
  "g108/bg27/dg55/9fffdfbfffffffff9fbg248/d75g24/dg11/dffdg17/dffff5f7fffffffff7dg22/3fff",
  "ffbg33/bf7g21/5f7fff7f3g24/bg10/bbg26/bfbg13/7fffbbg14/dffddg16/9g176/dfffdg148/bg53/b",
  "g10/dfdg13/bffbffbf5fffdfdg15/bg19/9ffdg18/bg11/bg31/bfffffffffbfffffbffbg18/bg25/bg20",
  "/9g14/7ffdffffffbg10/bg56/bg11/9g23/bg67/bg35/bfffffbg15/bffbg14/7fbg29/bg11/7fffdff9g",
  "28/dfffffffffbffbbg23/d7g24/dfffffbfff7ffffb3g13/dg17/9g248/9g29/dffffffbffff9bg16/9df",
  "fffdg11/dg110/bfffffbg14/bg32/bffbffffffffbffbg17/bfffffbffffffffbg23/7fffffffddd7ffff",
  "f7g21/dffffff7fffdd7g16/ddffffd7fffdddffffdg23/bg26/bg41/bffbffffffffbfffffbfffbg13/7f",
  "ffbg31/bfffffbg23/7g15/bfbg11/bffbg10/7fbfffd99g19/bfffbfffffffbfffbfbf5dbg16/bg12/bf1",
  "ffdg72/9g361/"]

/-- Packed bitset 16 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask16 : Nat := sunMask% [
  "g108/bg27/dg55/9fffdfbfffffffff9fbg62/dffffffff9fdg27/dfdfdg15/3g11/bfffff7fbfff3g35/7",
  "g17/3g11/bg27/dffffdffff37g24/5g11/dffdf5g14/ddff7f5f7fffffffff7dg130/bg47/bg15/df7ddf",
  "ff7g12/dg176/dfffdg229/bfffffbf7g41/dffdg56/ddg20/bg83/3ffdg14/3fffffbg53/9g11/9ffffdg",
  "18/bg71/bg31/bfffbfbg15/bfffff7f7g11/9g69/7f5fffffdfffffffffbg17/dg51/bg13/dg17/bg248/",
  "d1g28/dg12/3g16/ddg11/ddfffdg110/bfffffbg47/bg11/bg68/ddffffff7g21/dg11/d75g21/d7ffffd",
  "dffffdg68/9ffdg20/bg11/bfffffbg34/7g18/bg29/7g15/bfbg11/3g19/dd9g37/bf5dbg29/bf5ffdg56",
  "/dg11/bfffbg31/bg329/"]

/-- Packed bitset 17 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask17 : Nat := sunMask% [
  "g108/bg17/ddffffffffbfbfffbg31/dfffdg13/9dffdfbg11/9g11/b7ffbg43/77g10/d7fdg15/7fd5ff7",
  "g22/373f3fffffffbfbfffff7fb73f3f3g19/377g10/77ff7g12/373fffff3f77ffbfff3f7f37ffffff373",
  "fbfffffff9dfdfdffff37bfbfbg19/77bfffffffffd7fd75g14/1d7f9f1d75ffffffff7db5g108/bg17/df",
  "9dffff7ff7ff7ff7g18/b73fffffffffd7ddf5g12/df1d5ff73ff7ffffffff7d5g115/bfff3ffffffffdg1",
  "0/bfff3g19/b7g10/dfffdg19/9g11/9fff1g135/7g27/3f7g27/bg29/bg11/bfffffffffbfbfbg21/bfbg",
  "27/bd9ddfffbfffffbfbf9fffddbg18/dfdffffff77g36/dfff77g12/15fd7fbg11/1ffd35bg53/bg11/df",
  "fffdg12/9fffdf9dffddg10/dfffffff3f3fbg15/7fbf3f3fbg19/3fbg27/3f3fff3f3fffffffff5ffddfb",
  "fffff777f7fffffffbdbdffffffff3g23/777g13/7g13/55fd5f557d5fffbfff9f7d1fffffffbg12/dffff",
  "ffffbg59/dg11/bfbfffbfffffffbg11/bg11/bg53/dfdfdg11/bfbfff9g19/bfffffffffbg25/bg29/bdf",
  "ddf9dfddfffffff9ffdbg20/dfdffffff3g26/7g11/7ff5g16/ddff5ff55ffffbffffddfffffffffbg10/d",
  "9g11/bg23/bg35/9dg14/bfffff373g21/3f3ff7g18/3fbg10/7fff7g12/773ffff73ff7g12/bfffff37g1",
  "0/bdfdfdffffff3ffff7g18/77g13/df5g12/77fdfff5fdf5fffffffffdfdffffffbfbfbffffffffd9dfff",
  "fffffbfbg33/dfdddg19/9f9fdfffffff9fff9dbg17/bg13/bf3g19/b7bg10/7ff77g12/37bf7g11/bf3ff",
  "f37ffffff3g11/bfffffffff7g25/bg12/77f7g13/37ff7f3fff7fffffbf1f7d3ffffffff7bfffffffffbf",
  "bfffff7f3fbfbg22/77g11/dg16/77fff9f3fffffffffbfffbg247/3fffb7g18/bg11/d7fff5g12/bg10/d",
  "ffffff9fffbd"]

/-- Packed bitset 18 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask18 : Nat := sunMask% [
  "g303/dg28/bf3g17/bfffbg53/bg11/bg225/bg19/bg65/9dg17/dg120/3g55/dg35/9g167/bg59/bg11/b",
  "g13/bg21/bfbg29/9dg10/bfffbfffffbg28/7g36/dg20/dg14/bg76/dg68/bg21/bfbg29/bg15/dffdffb",
  "fffff7fff7fffffffbfbg49/7g19/7ffd7fffbg111/bg131/bfffffffffbg25/bg32/dfffffdffffffffbf",
  "fdg30/3g41/5g34/dg110/bfffffbg47/bg167/bfbg11/bg11/bg33/dfddg32/bfffffbg17/bg13/bg21/b",
  "fbg45/bg11/3g11/bg83/1ffdg20/bfffffffffbg73/bg329/"]

/-- Packed bitset 19 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask19 : Nat := sunMask% [
  "g270/7g32/dg114/7g535/dg11/dg167/7g139/ddg14/dg92/dg110/dffffdg42/7g23/7g35/7g11/5ffdg",
  "23/dg65/dff7ffd7g10/dg196/dg108/dg14/dffdg96/7g10/dg416/dfdfffffffffdffffdg102/7g95/7f",
  "ff7g10/dg356/7ffff7g59/dg11/d"]

/-- Packed bitset 20 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask20 : Nat := sunMask% [
  "g127/dg64/ddffdg13/dg60/7g62/7g44/7g11/7g17/7ffffffff7g11/7g19/ddfffdffff7g25/7g12/7g1",
  "8/df7fffdd7g10/dfdg192/dffd5ff7g14/5g518/dddg39/dffffffff77g55/5fd7g13/7fff7g85/dfffdg",
  "17/dg115/7fff7ffffffffdg50/7g56/dg332/7g41/7g16/ddg16/dg21/dg323/ddg172/7ff7g25/7g60/7",
  "g17/7g16/5ffdg393/7fff7g30/dffffd"]

/-- Packed bitset 21 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask21 : Nat := sunMask% [
  "g126/ddg65/dffdg13/dg90/7ff5ff7g178/7g31/5f7fffdd7g10/dfdg126/dffdg64/7d7ff77g13/5g211",
  "/dfff7g163/7g138/dddg39/dfdg63/5fd7g13/7ffff5g88/dg17/dg55/7g31/7fff7f7fffffffff5ffddg",
  "89/7g17/7g20/dg174/dfdg17/dg86/dfddffffdffffffffdffdg21/dfdg66/dg16/dg21/ddg71/ddg143/",
  "dg32/7g38/dg11/dfdg19/dfdg70/dfffffffffdg90/7ff7g124/dg58/7g28/77fffff7g333/dffffd"]

/-- Packed bitset 22 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask22 : Nat := sunMask% [
  "5fff7fdedfeffeffef1b7fbfffffff777f6fff5f6f9a9fefffffff133f3g14/bbfbf921f2ff21fffdedfff",
  "9f1f2f52ff2g110/af8429ff8ecbffffb12f848ffffff3bff62fff9519afac8ffffff1ff840g13/effc9b2",
  "ff7af2f84976fcfcg18/b8b88cfffffff03018ffffff333f22ff3a32b89ccaffffff303810g13/9bfafb33",
  "333f1109d7c5464301f0f30f0007ff4f4dcdcdcfefefe54745cffffff777f76ff5454dcdcfdffffffd4745",
  "4g13/dffddd654f4ff545ddfdcdcffffff55f454fcf44f9ff99fbbbbbff2326fffffff33bf2fff765f98b8",
  "cfffffff51351g14/9bfbf9fbf8ff0308f7474ef10302f10f00f18f480ffffffbabfaa51bc88fffffff77f",
  "e6ff148f989ccaffffff103780g13/8bf9993148fff15a9f454c4989c8e3ff4807ff6ff989cffbafffa113",
  "5f9ffffff333ffaff14f8989cf8ffffff9234fcg13/8bff99714f8fffffff4d4fc5454fe11f5f918f08498",
  "988cbafaae10300dffffff3f3f26g18/1f3f04g13/8bfcdd21084ffffff545644119f171ff00498f888989",
  "ffcbfbaba98b888ffffffbbffbbffdc889898c8ffffff98b888g13/8bf89dedcccf89889dfdccc98b88edc",
  "fccc18ff429898cebabafa54fc4effffffbbbfeaffd842g12/56fc46g13/8bfdf939a42f0984bffffff319",
  "942f1fd5318f490d89f8cbabeaa10f408ffffff333f26ff1500989cf8ffffff18f40g14/9bf99921620f01",
  "44fdcdccc90140611f51338ff08f8bfccbabaaa30300ag14/3800f8b8c8g25/8bff9fffffff03019747444",
  "fffffff8f8881df711dcfeccfafaaa10f208ffffff33ff2affffff98fffcffffff18f202g13/8ff8992f20",
  "3f0f60954f64410f20210f248ffffff98b8cebabaeag12/333fe2ff1fc0g12/10b5c0g14/bfdbb690c0f01",
  "0c9767fe610f8f254f4ccbffbfffefeefbabaaff2322fffffff333f2ffff26fbbbfffffffffbfbbag14/bb",
  "fbfb276fffa322f76776fffffff32f32fffffffb9f88cbffaeaf0f008ffffff33ff33fff010g12/70f110g",
  "18/bff222fff10b74ff4431f113f2f0003aff22bbfbaefaffaf36732affffff33ff6fff7322bafffafffff",
  "f32f3a3g13/affabff7f22f2733bff7ff63f732a3af322ffffffdcdfcebabaea9aba8afffffffbbfaaffff",
  "fff898caffffff98bf8g14/8bf8b9b999bf8988bffffffb8988b98f88af8f00fdcffcfbabaab32323bffff",
  "ff777ff7ff3203g12/123001g13/abf89923105f03309747f4f103103d8f88f18f00f9c988cbbffbb1c300",
  "8ffffff3b3f22ff1000b898c8ffffff183000g13/8bf89de5444ff30095e54461f100398f0085cf0489d99",
  "ddbebaee543048fffffff73f62ff104f9c98c8ffffff1f3040g13/cbfcd96f040f61f49d4d4449c98ca9df",
  "8c83ff2f2bffafebfbafa3f72faffffff3f3ff2ff32f2bfbffaffffff3f32f2g26/32fbff76f6ff32f27ff",
  "2f2d8fcf8989cffbfbefab8bcfafffffffbbffafffdf8989ef8ffffff98bcf8g13/efffb9a9cf8fabefbdf",
  "dcfc989dfe98fef818ff28989affbabaaf90b20efffffff3bf2aff9300g12/98ba8ag13/abf89fffffff2f",
  "22b54d6443092fa10f6009ff004ffffffbfbeea1ff119ffffffffbfeafff000bf99d9ffffff1fb00g15/bf",
  "899f1004ff10095f54441f1402fff0205cf4e59898fdbabaeb323aabffffff333fa3ff18a198d8edffffff",
  "5474e5g13/8bfa9d210a1f272ab5454e51010a398faa9g216/1aff02ffffffbabfaa933f18ffffff3f3f22",
  "ff1f009a9ffeffffff9abf88g13/abffdfa3f22f23f29f65f6cffffff12ff88"]

/-- Packed bitset 23 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask23 : Nat := sunMask% [
  "5fff7fdedfeffeffef133f3fffffff777f6fff5f6f9a9fefffffff133f3g14/bbfbf921f2ff21fffdedfff",
  "1f1f2f12ff2g110/af8429ff8ecbbfffb12f848ffffff33ff62fff9519afac8ffffff1ff840g13/affc9b2",
  "ff72f2f84956fcf4g18/b8b88cfffffff03018ffffff333f22ff3232b898caffffff303010g13/9bfafb33",
  "333f11019745464301f0f30f0005ff4f4dcdcdcfefefe54745cffffff777f76ff5454dcdcfdffffff54745",
  "4g13/dffddd654f4ff545ddfdcdcffffff55f454fcf44f9fb99fbbbbbff2322fffffff333f2fff765f98b8",
  "cfffffff11311g14/9bfbf9fbf8ff0300f54746f10302f10f00f18f480ffffffbabfaa113488ffffff777f",
  "e6ff148f989ccaffffff103780g13/8bf9993148fff15a9f454c4989c8a1ff4807ff6ff989cffbabffa113",
  "5f9ffffff333ffaff14f8989cf8ffffff1034f8g13/8bff99314f8fffffff454fc5454fe11f5f918f00498",
  "988cbabaae10300dffffff3f3f26g18/1f3f04g13/8bf8d921004ffffff545644111f171ff00498f888989",
  "ffcbfbaba98b888ffffffbbffbbff98889898c8ffffff98b888g13/8bf89dedcccf89889dfdccc98b88adc",
  "fccc18ff429898cebabafa54fc4effffffbbbfeaff9842g12/54fc46g13/8bfdf939a42f0984bffffff119",
  "942f1f95318f410989f8cbabeaa10f408ffffff333f22ff1500989cf8ffffff10f40g14/9bf99921620f01",
  "40bdcdccc10140211f51338ff00f8bf8cbabaaa30300ag14/3000f8b8c8g25/8bff9fffffff03019747444",
  "ffffffb8f88819f311dcfeccbafaaa10f208ffffff33ff22ffffff98fff8ffffff10f202g13/8ff8992f20",
  "3f0f20954f64410f20210f200ffffff98b8cebabaeag12/333fe2ff1fc0g12/1031c0g14/bfdb9210c0f01",
  "0c9767fe610f0f254f4c4bffbbffefeefbabaaff2322fffffff333f2ffff22fbbbbffffffffbfbbag14/bb",
  "fbfb232fff2322f76776fffffff32f32fffffffb9f88cbffaaa30f008ffffff33ff33fff010g12/30f110g",
  "18/bff222fff10b74ff4431f113f0f0003aff22bbfbaefafbaf32732affffff337f2fff7322bafffafffff",
  "f32f323g13/affabff7f22f2733bff77f63f732232f322ffffffdcdfcebabaaa98ba8affffffbbbfaaffff",
  "fff898caffffff98bf8g14/8bf8b9b999bf8988bffffff98988b98f88af8f00fdcffcfbabaab32323bffff",
  "ff777ff7ff3203g12/103001g13/8bf89923101f03309547f4f10310398f88f18f00f98988cbbffbb18300",
  "8ffffff3b3f22ff10009898c8ffffff183000g13/8bf89de5444ff30095c54461f100318f0001cf0409d99",
  "ddbebaea143048fffffff73f62ff104f9c98c8ffffff1f3040g13/cbfc996f040f41f495454449c98ca9df",
  "8c83ff2f2bffafebfbafa3f32faffffff3f3ff2ff32f2bfbffaffffff3f32f2g26/32fb7f76f6ff32f23ff",
  "2f298fcf8989cffbfbefa98bcfafffffffbbffafffdf8989ef8ffffff98bcf8g13/abffb9a9cf8fabefbdf",
  "dcfc989dfa98fef818ff20989affbabaaf10b20afffffff3bf22ff9300g12/98ba8ag13/8bf89fffffff2b",
  "22b54d6441092f210f2001ff000ffffffbfbaaa1ff119ffffffffbfaafff0009f99d9ffffff1f300g15/bf",
  "899f1000ff10095f54441f1002fff0205cf4e59898fdbabaab3232abffffff333fa3ff10a19898e9ffffff",
  "5474e5g13/8bfa99210a1f232ab5454e51010a398faa9g216/1aff02ffffffbabfaa133f18ffffff3f3f22",
  "ff1f009a9ffaffffff9abf88g13/abff9f23f22f23f29f65f64ffffff12ff00"]

/-- Packed bitset 24 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask24 : Nat := sunMask% [
  "g217/afdcbffffeefffffffaffcag23/ag10/62g25/2fdfff7fdg233/dg15/bbg11/bg10/9bg10/bbg40/d",
  "fdg124/bg22/3bffafffffffbbffaffffffffbffeg31/7fffff777feg16/affffffffdbfcfffffffff7f2g",
  "21/3f2g33/7fdfffff1g10/dcefffffeg22/bbg11/eg10/ebg27/dg11/d8efffffffbfffbffbfeeg19/bbf",
  "eag19/7g29/eg21/3fefff3feffaffffffffeffabfffffff73f37fffffffeg11/eff2g27/3g11/3f27ffff",
  "f3feffeefebffefffffffebfeag19/ebffag37/737g19/afdffdffeffeefffffff8ff8afffffffbffaefff",
  "ffffafffefffffffef72ag25/8f7fffdf7dffdf74efff7fffffffffabffeg20/3fe2g20/b7e2g31/77ff7f",
  "ffffffff5feg19/abg22/bbg11/bfag26/afffff77g34/cfddg11/bbg22/bbg27/dfffffffffdfdfbfffff",
  "bfaffe3fbffeffffffffeffaafffffffbff7ffffffffafffafffffff2ffa3g25/6fffffffff7fff72afff7",
  "f2fffffffeffeefffffffeffaag10/eeg11/efffffffebfbg26/c9dfffffffffdbdfbfffdfff8fdcffeffe",
  "g44/affag26/0f7fff7ffdg10/dg111/cfffaffbg23/3ff2ffffffff9ffeffffffffbffeg25/63ffff7fff",
  "7ff9dfeg115/efffffabg10/abffbfffffffbbg11/bffbfffffffbbg50/bfbg17/affeffffffff3bf2g20/",
  "abfag26/6f7fff7f7fff7f7fffff7ffffffdg17/9g34/73g28/7ffffffdffff50ffffdg331/3g16/dg11/a",
  "6fffffffafffefffffffaffaag25/ag21/a"]

/-- Packed bitset 25 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask25 : Nat := sunMask% [
  "g220/eg42/eg308/bg66/dg148/bg14/eg51/7feg16/bg89/1g18/eg35/eg52/8g18/eg20/bffeg71/7g10",
  "/bg89/ag54/eg71/eg23/eg58/dfffff5g18/eg20/bff6g292/eg42/eg52/aefffffeg11/eg35/eg39/dg1",
  "1/dfffffdffffffeg82/7ffffffdg10/dg145/6g11/eg200/bg107/bg54/7g11/7fffff7g89/7g17/dg434",
  "/"]

/-- Packed bitset 26 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask26 : Nat := sunMask% [
  "g220/cfffffeg36/eg37/6fffff7g495/eg51/7feg16/eg21/7feg57/7fffffff7g125/eg23/eg72/7ffff",
  "f7ffffeg89/67fffff7g23/eg23/eg61/dffdffeffeg12/eg10/eg56/df7dfffffeefff7fffffffffeg24/",
  "7feg164/77g34/eg89/eg17/efffeg23/eg37/eg15/efffffefffffffeffeffffffffefffeg10/eg12/eg3",
  "7/cfdg17/dfffcfdeffeffeg74/6f7fff7g13/dg111/cfffeg26/7g14/eg37/efffff7g125/efffffeg11/",
  "eg122/eg50/ef7fffff7fffff7fffff7ffffffdg535/"]

/-- Packed bitset 27 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask27 : Nat := sunMask% [
  "g220/eg53/6g621/7g23/7f6g33/7g19/eeg41/eg10/eg28/dg12/eeg172/eg41/eg12/eg17/eg23/eg59/",
  "eg11/eg11/eg33/7feg27/7fffff7dg10/7g34/7g25/eg33/7g12/5g60/eg33/7g127/e7g41/eg10/eg41/",
  "eefff7f6g11/eg11/eg23/eg39/dg17/dffffffeg53/eg28/7ffffffdg10/dg115/eg26/7ff7g11/eg11/e",
  "g35/7g286/eg28/7g17/7g89/7ffffffdg10/dg434/"]

/-- Packed bitset 28 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask28 : Nat := sunMask% [
  "g220/cfffffeg36/eg10/66g25/6fffff7g668/dg42/eg10/eg42/eg16/eg44/7g29/eg21/7fffff7g52/6",
  "g41/67fffff7g19/efffeg23/eg61/dffdffeffeffffffffefffeg31/ef76eg31/df7dffff76efff7fffff",
  "ffffeg49/7eg46/7g60/eg32/77g34/eg89/efff7g13/efffeg23/efffffff6fff7g25/6g13/7fefff7f6f",
  "ffffffeffeffffffffefffeg23/efffffffeg29/eg23/cfffffeffeg44/effeg26/4f7g129/efffeg41/eg",
  "11/eg25/efffff7g125/efffffeg11/eg107/eg35/effeg26/ef7fffff7fffff7fffff7ffffffdg52/77g2",
  "8/7ffffffdffff77g386/effeg26/eg22/"]

/-- Packed bitset 29 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask29 : Nat := sunMask% [
  "g221/6ffffeffffffff7fdg25/eg10/66g13/efffff7ff7ff6fffff7fdg339/dfff6g13/5g18/dfffffdff",
  "efffffff77g22/75g10/55ff7g50/ddfefffdfeffffffff7ffeg13/dffffff55fffffffff7ffffff77feg2",
  "29/effeffffffff6g14/efffffeg14/7g17/eg11/6g17/7g132/7g26/eg44/77f7g13/dfff7feffeffffff",
  "ff6f7feg10/eg22/766g22/7ffffffff5f7dff7f766f5f7fffffffffeg30/dg18/7eg17/dffff5ffffffff",
  "f77g10/4f5g12/eg47/eg20/77g10/77g10/7g43/dg18/77g21/77g14/7f777f6f7fffefff6g13/677feg1",
  "7/efffffefffffff7fff7g25/6g15/efff7f6fffffffeffeffffffffeg14/eg41/effffffffeg17/dfffff",
  "cfdfffeffeg47/eg17/effffffff4f7g17/dfffdg17/d77g18/dfffdg11/77f7g13/dffdfff577ffff7fff",
  "fdfdfff7777fffffffcfffeg32/ddfffffdfeg11/eg25/eg131/efffffeg11/eg83/efffffdfffffeg11/c",
  "f7g12/efffffcg17/eg14/eg11/ef7fffdf7dffff7fffff7fffffffeg15/5g17/dg17/77g17/cffff57fff",
  "f7ffff55dfff7f7ffffffeg343/7g38/eg26/eg17/effff"]

/-- Packed bitset 30 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask30 : Nat := sunMask% [
  "g221/6g41/eg31/7fffff6fffff7g493/dfeg32/55fffffffff7fffffff7feg256/eg50/eg177/eg83/eg1",
  "0/eg58/7dfffffeefff7g107/5g82/7g136/eg17/efffeg23/eg37/6g15/efff7f6g19/eg14/eg50/eg23/",
  "cfdg81/6f7g17/dg111/cfffeg41/eg37/eg131/eg17/eg122/eg50/ef7fffff7fffff7fffff7g83/7g11/",
  "5g446/"]

/-- Packed bitset 31 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask31 : Nat := sunMask% [
  "g221/6g13/7g27/eg31/7fffffefffffffdg491/dfeg25/dffffff5dfffffffff7fffffffffeg295/eg11/",
  "eg17/7g132/7g26/eg44/7ff7g17/7g15/7feg10/eg56/7f7dffffffff7f7g105/ef7g81/7g131/6fffffe",
  "g45/eg37/eg15/efff7f6g19/eg14/eg41/effffffffeg23/cg83/6f7g129/cfffeg319/dg17/df7g65/7f",
  "ffdffdffff7fffff7fffffffeg15/5g54/effff5g11/5g13/eg343/7g88/"]

/-- Packed bitset 32 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask32 : Nat := sunMask% [
  "g221/6ffffeffffffff7g27/eg10/66g19/7fffff6g513/eg31/7fffffffffeg232/eg44/7g29/eg150/7g",
  "26/eg61/dffffffffeg10/7feg33/76eg31/df7dffff76efff7g59/7eg22/7g23/7g60/eg20/77g10/77g1",
  "24/eg17/efffeg23/eg37/eg15/efff7f6g10/effffffffeg65/eg23/cffffffffeg47/eg26/4f7g129/cf",
  "ffeg41/eg11/eg25/eg131/eg17/eg109/7g36/eg28/7g11/7fffff7g23/7g35/77g22/7g11/7dfffff7g3",
  "50/7g38/eg26/eg22/"]

/-- Packed bitset 33 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask33 : Nat := sunMask% [
  "g221/6g13/7g27/eg31/7ff7ffeg495/eg49/7ffffff7ffeg262/eg32/eg11/6g17/7g132/7g26/eg45/7f",
  "7g17/7g15/7g69/7f7g95/7g21/cf7g81/7g11/7g116/7ff6fffffeg39/efffffeg37/eg15/efff7f6g19/",
  "eg14/eg50/eg23/cg74/effffffff4f7g40/77g18/dfffdg31/dfff577ffff7ffffffdg18/eg32/dg398/e",
  "g15/7g54/effff7g11/7dfff7f7ffffffeg343/7g65/eg22/"]

/-- Packed bitset 34 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask34 : Nat := sunMask% [
  "fffffffeg32/effeffefffffff77g23/7ff7ff6fffffeg10/76ff7g110/effcg13/deg23/effcfffffff7g",
  "24/7ff7ff6ff4ff6g131/eg10/defffcg14/dffdffdffdfffffff7f7f6g18/d757f7fff75ddfdffcffffff",
  "f7f754g108/dcffecg12/ddfffeg14/dfcffeffeeffffff7677g20/d757dfff57edf657d4fffffffff7d4g",
  "108/deffeg13/ddg58/d7f7ffffffffdg11/dff75fdcffccg12/dcfffdg14/dfedfcffccfffffffefffeg1",
  "8/dfdffdfcdfcdffdfdcfffffedcfffcfeg38/eg13/7g30/effeg11/efffff7ffeg41/eg11/eg29/eff6g1",
  "1/eff7ff77fcffecg13/cfffeg16/edfcffecg37/5f77ffcfffcfffffffcfffcddffddfeg10/ddfffdg19/",
  "cg10/7ef7feg22/dff6f74d55f75dfffffe55f75ffffffffeg30/dfdg13/7ff7g21/7dfdff457cffeg10/5",
  "4f7dffffffffeg11/eg59/77fffffff7f767f7ffffffff6ff7g20/cfffdg17/dg61/efffffeg17/efffeg1",
  "6/effefffefffffffeg29/67f7ffffffeffffee7ef776fffffffeg10/defffeg22/cefffffffeg22/dfdfd",
  "ffcdfcg11/efdcffdefcg17/eg20/dg14/eg22/dfffddf4f7cdfcffdfffffefdcffdfdcfffffeg10/ddg23",
  "/cdfffffffff7e77g22/57ffff77ff5f57ffffffffddf7fffeffeeg37/efffeffffff7ff7f6g19/7f777f6",
  "7f6ff6ff76g17/eg17/eg23/effffff7ffff6g33/7f6g12/dcfffcfeg11/cfffeg19/cdffcg30/dfdfffff",
  "ffffdfdffcffffffddfffcg19/eg20/eg14/eg29/6f7ef76f77fffffff7ef77g19/dg21/cg13/7ff7g20/d",
  "fff5ffff77f5f5f5fffffeffff77g20/eg23/cdfeg31/d75ffff67fefff7g10/eg220/dffffeg12/dffffd",
  "g16/cdfefffefffffffefffeg23/7feffeff6fffcffffffdffffd"]

/-- Packed bitset 35 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask35 : Nat := sunMask% [
  "g301/7fffff7g575/dg85/7g96/dg228/7g19/dg23/dg41/5f7fffdg73/7g29/7fffdf7dg10/7g107/7g93",
  "/77g34/dg173/7g19/7f7g85/dg109/7fffdffdg206/77ffff7fff7g313/7f7g17/7g89/7ffffffdg56/dd",
  "g41/7fffff7g339/"]

/-- Packed bitset 36 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask36 : Nat := sunMask% [
  "g220/cg74/7fffff6g137/eg51/eg27/7g17/7f6g429/7ffffffceg34/effffffeg53/efffffeg85/eg149",
  "/efffeg23/eg37/7f7g19/efdffdffeg47/efffeg22/dffffffffdf7dffffffeg13/eg30/dg40/7fffffeg",
  "19/7g82/7g46/eg89/eg17/efffeg23/efffffffeg29/eg15/efff7f6fffffffeg11/efffeg23/efffffff",
  "eg29/eg23/cg53/eg29/4f7g129/efffeg41/eg11/eg19/7f7f7feg131/efffffeg11/eg107/eg20/eg14/",
  "eg29/ef7fffff7g11/7g42/cg41/5ffff7g384/eg14/eg29/eg22/"]

/-- Packed bitset 37 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask37 : Nat := sunMask% [
  "g54/77g29/7g16/7fff7g194/7ffdg182/7f7g30/5fdffffdfffffffff7ddg127/dg66/77fffff7d7g10/d",
  "5g198/dg11/dfff5g163/7g141/7g17/77g19/dg65/5f77ffdfffdg11/dg88/dg17/dg55/7ff7g27/d5g15",
  "/5ff7dg89/7g17/7g20/dg190/7ff7f7g102/dfffdg88/7g39/dg37/7g28/77fffff7g68/7ff7g27/7ffff",
  "fffff7g66/7ffff7g33/7f7g205/7f7fffff7ffffffff7ff77g55/7ff7g29/7g18/7g86/77g260/dg71/df",
  "fffffdffffd"]

/-- Packed bitset 38 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask38 : Nat := sunMask% [
  "g54/7g30/7g16/77ff7g413/5fdg12/7f75g128/dg20/dg13/777g21/dfffffff77fffff7d7g10/d7g126/",
  "dg93/dg13/dg59/dfffffffffdfffffdfffffffdg59/7g270/dffdg49/7g27/dg63/dfdg13/7g30/dffdg1",
  "3/5ff7dg89/7g14/7ff7g211/7ff7f7g102/dfffdffdg76/dffffff5f7g14/dg167/7ffff7g102/7g309/d",
  "g41/dffff7g17/77g79/dfdffff77g345/"]

/-- Packed bitset 39 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask39 : Nat := sunMask% [
  "fffffffeg32/7g44/6fffffeffffffff6ff6ff7g150/dfffffdg11/5g19/7ff7ffffffdfffffdg123/efff",
  "efffffefffeg39/efeg16/ddfefefefff6fffffefcfffffff7f674g109/dfefdg10/eff5g18/56cffffeff",
  "fffffff57g22/756fffff7fdf5ffc5fffefffff6f7g38/5ffcffdg11/7ffcg13/efffdg13/5fffcff7ffef",
  "5fffdfffefefefeefffffeefff7g51/efffff6dff6g13/7ff77fff7fffffffcg11/efffeg17/eecfffefcf",
  "ffffffffeeeg16/edfffffcfffeg11/efefffffcfffffffefeeffffffff7g18/df7g14/7feg15/effdfffd",
  "ecff6g17/7g125/efffefeg19/eeffffefeg25/eg11/efffffeffeefffffffffefefdfffdfefeefffffeeg",
  "37/dfee6g13/efffdf7f657fffffff5f6c5ffff77g13/efefffeg44/eg17/dffff6fffcfeffffffeffffff",
  "ffcf6fffffffffeffefffffeff6g38/eg20/67g10/6ffeg11/7g10/eefffffeffffeg17/e7g41/67ffffff",
  "f6fff5f7ff77fefefffeg11/eg24/7ff6fffffeg25/eg11/efffffffffefffffefff7f6fffffffeffeffff",
  "ffffeg24/dg10/dffeg14/eg11/eg14/effdfffffcfefffffffffeffeg22/667g13/77fe5g13/effeffe77",
  "e5f4f7g12/effffefffdg19/7g16/d755ffdffdfffffffd7ff5g16/ddff5757fff7fffff7dfff7777fdf77",
  "ffffffdfffffffeg24/dffffffefdfffffffffeg21/6f6f5fefffdfefeg123/efefffeg11/efeg35/eg21/",
  "efefffefffffffefffffffffefeg131/7g17/64fffdg31/cffff64ffff7fffff7dfff7f7ffff67g344/7g1",
  "8/df6fffdg13/eg14/efffffeff6ff6fffff7g11/effff"]

/-- Packed bitset 40 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask40 : Nat := sunMask% [
  "fffffffeg77/6g14/6ff6g191/7ff7g140/eg51/eg16/dg10/7fffffffefffffff7f7f6g127/5g18/dg16/",
  "77g22/75g10/7fff7g268/effffffeg10/eeg16/eg24/efffffeg10/eg44/7g17/eg11/eg17/7g159/eg47",
  "/eg13/dfffffeffeg47/eeg13/effffffff5ffffffff5f7dfffff7g14/eg50/eg17/dg26/cf7g12/eg47/e",
  "g20/77g10/7g119/efffffeg45/eg37/efffffffffefffffefff7f6fffffffeffeffffffffeg38/eg26/eg",
  "17/dfffffcg56/eg17/effffffff4f7g166/dg46/efffffeg125/efffffeg11/eg83/eg133/7g18/cg35/c",
  "ffff75ffff7g10/7f7g350/7g20/eg17/eg14/eg11/eg22/"]

/-- Packed bitset 41 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask41 : Nat := sunMask% [
  "fffffffeg77/efffffeffffffff6ff6g191/7ff7g136/efffeg49/efeg27/6fffffffefffffff7f7f7g257",
  "/eg17/eg31/5fffeff7ffeg229/efeeffffffff7g53/efffffffeeff6g17/7g157/efeg46/eefffffffffe",
  "fffdfffffefeg47/efeg21/efffffffff5f6fffffff7g13/efeg48/eg17/dffff6g12/effffffffcf6g81/",
  "7g11/7g25/eg72/77fffffff6fff7f7ff7ffefefffeg36/7ff6g43/efffffffffeg11/efffffffeffeffff",
  "ffffeg38/eg14/eg11/eg23/cfeg35/6f7g16/eg14/effeffffffff4f7g17/eg23/7g17/7f7ffdg31/dfff",
  "5757fff7ffffffdffff777g91/efffffeg145/eg35/eg23/eg11/eg11/eg131/7g17/6ffffdg31/cffff6c",
  "ffff7fffff7dfff7f7ffff6g345/7g59/effeff6g17/effff"]

/-- Packed bitset 42 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask42 : Nat := sunMask% [
  "fffffffeg32/7g44/efffffeffffffff6ff6ff7g188/7ff7g192/eg23/efff7fffffffdfffffff7f77dg12",
  "7/5g18/dfcg14/77g22/757fffff7fdfdffd5fffffffff7f7g129/7g57/6fff7g13/7ff77g11/cg34/edff",
  "fffcg11/eg23/dg17/efffffcfffffffeg47/7g26/effeg17/7g131/eg71/efffeg11/efdfffdfeg51/6g3",
  "1/dfff5fffff7g13/eg77/cg17/cf7fffffffffeg11/6g59/67g10/eg107/efffdfffffffeg42/7ff7g63/",
  "7f7fffffffeg11/eg24/dg40/eg14/effdfffffcg37/767g37/ef7e5f5f7g12/eg28/7g17/77fffdg35/57",
  "dffff7fffff7dffff77g86/6f7fffefffffeg125/efffffeg11/eg59/eg157/7g17/74g41/cffff7g10/7f",
  "7ffff77g344/7g59/effeffeg22/"]

/-- Packed bitset 43 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask43 : Nat := sunMask% [
  "fffffffeg32/7g44/efffffeffffffff6ff6ff7g188/7ff7g136/efffffffffefffeg39/efeg16/dffffef",
  "efff6g15/7f77g128/7g18/57dg38/7f7fffff7fdffffd5fffffffff7g43/eg17/cg13/efffdg13/dfffcf",
  "ffffff5fffdg223/efeeffffffff7g18/df7g32/effdffffecff6g17/7g129/eg77/eg11/efffffffefeff",
  "fffffeg37/dfffeg17/df7f6g19/7g13/efefffeg44/eg22/6fffffeffffffeffffffffdf7g21/eg59/6g1",
  "1/eg25/eg11/eg60/77fffffffefff5f7fff7fefefffeg11/eg24/7ff6g31/eg11/efffffffffeg19/effe",
  "ffffffffeg35/dffeg14/eg11/eg14/effdfffffefefffffffffeffeg22/667g16/edg13/effeffef7e5f4",
  "f7g12/effffeg23/7g16/d777ffdg10/dg20/dffff7d7fff7fffff7dffff777fff77g14/eg43/eg27/efff",
  "ffefeg123/efffffeg11/efeg35/eg21/efefffefffffffeg11/eg131/7g17/6g36/effff6effff7fffff7",
  "g11/67g407/6g25/"]

/-- Packed bitset 44 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask44 : Nat := sunMask% [
  "77f66774f4447ff4c5fdfddd74f4f4ffffff74f444ffffff74f44475f577ffffff76f7f6f5ff4475ff4474",
  "f44f74f4c47ff44c7ff6767676765454645df544dcdcfc545444ffffff56d444fffffff45544777666ffff",
  "ff767776f4ff4454546754544674544455f65c5ff454ffffff57555f5ff55g19/5fd55fffffff77555fd75",
  "57fffffff77777ff75f5f57555f77777fffffff5fd55f5ff57fffffff565c445ffcffdedccc577cc4fffff",
  "f56dc44ffffff765c445f5c64ffffff767ff6f65f6656dc44fffffff65c44dfdccc5ffe5cf77f7fffffffd",
  "df54cdcfdfcd45d6cfffffff4d54cfffffff45fccdfd56cfffffff6ff7ef45f4cd4554ed45f4eff554cd7d",
  "74cdff55c767f765454555df65dfefcdc545454ffffff5fd475ffffff74f454555474ffffffff77f6f45f5",
  "45c545454545674545g10/454ffffff55755dfff777ddfddd557ff5g18/757555g12/77ff77f57f7555755",
  "55f75577775f557f57d5fff55f6f667fffffffff77ffffffff6f667fffffff6ff66fffffff6f666fff6e6g",
  "13/6ff66f6f6f6f7f777f6f666f7f66efff6f6f6f6f6dff6fcffffd4ffffffd4f6d6g19/4ffd4g13/7f7f7",
  "f4fffcfef6f6dfffd6f4fef6fffffffffed476ffff555ff57ffff6fedffd5cdff4ffffff54dff4g12/555f",
  "f4ffffff767ff6f55ff456fff4dcfffefcdffc55dffdfffff47676f6ffffff7ff6f6g30/7676f67776f6ff",
  "fffffefffef77ff6fefefffefefef676f777f6fe7ff7f7ffffff5c5464fffffffcdccc545444ffffff5ff4",
  "44ffffff7f54c4555464ffffff777777f55fd57e766e545446g12/7fff7677f777f5ff555ff55ffdfddd55",
  "ff55ffffff55fd5dffffff75f5f5d5ff75g13/5ff5555f55f55f55f7df5d5ffffff7ff755feffeedcfcccd",
  "ffcccfffcccdcfcccfffffffefcccfffffffcfdccddffeg14/cffccffffffdffddffcffccddffcefffcdc7",
  "677f6545f4f5ff544dcddcc54d544ffffff54f544ffffff745d445f5564fffffff6f77ef67ff6545d54545",
  "ff6745f44ffffff5ff55476f6675454655dff65dcdceddcdcedffffff54d465fffffff75c65g12/7f7777f",
  "f7f75545c655f5477745ff5f5df6dfff475f676ffd556f4ddf6f4dcdeffdc56f4ffffffd4d6f4fffffff4d",
  "ff4f556f4fffffffe7ff6fc5ff4f676f6df56fff656f6f5f7fddff6f4ffffff5ff5f75df557dddfdf55557",
  "7g18/755557555577ffffff777777f55f575555575f5557ffffff55d5ff7ff5d7ffffff55f4445ff644def",
  "fcc76f666ffffff5cf444ffffff74f4f457f474ffffff76fff6f4ff4476fe6654fc4676fc445ff44cdffcd",
  "cg13/dfeccfcdefcffdcccfffffffcdcccfffffffcdcccfddceefffffffefffefddffcfdddfdffdccefcdc",
  "ccffdccffffdfd76777fd4744f5dff4fddfddg13/54f56fffffff74744ff5746fffffff76777ff47f4f557",
  "57f54746f7f744f55f4cffff45f76f66f76766f7ff66ffefeff76766fffffff76f66fffffff76766f7f766",
  "fffffff77f77fff7f6f76766f76f66f767e6f77f66f7fffff767676545454ffffffdcdcdf545454ffffff5",
  "4d454ffffff7454f455d4f4ffffff76f776f45f545454745f54577454545dd45f5ff4fc767f67f5544f5ff",
  "645dcdccd5c544fffffff54d445fffffffcdccdg12/7f7777f45f675454455c544776767777f66fdff5f57",
  "f767e5454f45ffc54ddddddf45454ffffff5cd454ffffff745454dddcfdffffff767776f4ff5c54547c545",
  "4567454545dd45cdffddcg12/5df4c4dcdcccdcdcccffffff54dcf4fffffff555d55554e4ffffff7677f6f",
  "45fd45474cc54f4c6ffffff55d4cc5ffcdcffffff555f575fff46fcdfceg12/55df56ffffff745f46555f6",
  "effffff767f76f77ff7545f46767ff7747f4655df5f5fff5677ff7fd4df4f5fff4fdfdfcf5fdf4fffffffd",
  "cdf4fffffff75df7fdfff6fffffff76ff7ff4df4f54df4f54df4ff4df4f55df4f5fffff76f6f65cf4f4ddf",
  "cfcdcfcfc54f4f4ffffff54f4f4ffffff76f4f455f4f4ffffff76f7f6f4fff454f4f454f4f6fcfcfc7ff6f",
  "f5ff4f476f66655f4f4ddf46cdcfcec5cf464ffffff54f4e4ffffff74f47455f674fffffff6f776f5ff645",
  "cff64dcfcee74f46c55f46c5ff474"]

/-- Packed bitset 45 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask45 : Nat := sunMask% [
  "77f66774f4447ff445fdfddd74f4f4ffffff74f444ffffff74f44475f577ffffff76f7f6f5ff4475ff4474",
  "f44f74f4447ff44c7ff6767676765454645df544dcdcfc545444ffffff54d444fffffff45544777666ffff",
  "ff767776f4ff4454546754544674544455f65c5ff454ffffff57555f5ff55g19/5fd55fffffff77555f575",
  "57fffffff77777ff75f5f57555f77777fffffff57d55f5ff57fffffff565c445ffcffdedccc577c44fffff",
  "f56dc44ffffff765c445f5c64ffffff767ff6f65f66565c44fffffff65c44dfdccc5ffe54f77f7fffffffd",
  "df54cdcfdfcd4556cffffffd4d54cfffffff45f4cdf556cfffffff6f77ef45f4cd4554ed45f4eff554cd5d",
  "74cdff55c767f765454555df655fcfcdc545454ffffff5fd475ffffff74f454555474ffffffff7776f45f5",
  "454545454545674545g10/454ffffff5575557ff777ddfddd557ff5g18/757555g12/777777f57f7555755",
  "55f75577575f555f57d5fff55f6f667fffffffff77ffffffff6f667fffffff6ff66fffffff6f666fff666g",
  "13/6ff66f6f6f6f7f777f6f666f7f66efff6f6f6f6f6dff6f4fdffd4ffffffd4f6d6g19/4ffd4g13/7f7f7",
  "f4fff4f6f6f6dfffd6f4f6f6fffffffff6d4767fff555ff57ffff6fcdffd545ff4ffffff54dff4g12/555f",
  "f4ffffff767ff6f55ff454fff4dcfffefcdffc55dffdfffff47676f6ffffff7ff6f6g30/7676f67776f6ff",
  "fffffefffef77ff6fefefffefefe7676f777f6fe7ff7f7ffffff545464ffffffdcdccc545444ffffff5ff4",
  "44ffffff7f5444555464ffffff777777f55f55767666545446g12/7fff7677f777f5ff555ff55ffdfddd55",
  "ff55ffffff55f555ffffff75f5f555ff75g13/5ff5555f55f55f55775f555ffffff5ff755feffeedcfcccd",
  "ffcccfffcccdcfcccffffffdcfcccfffffffcfdccddffeg14/cffccffffffdffddffcffccddffcedffcdc7",
  "677f6545f4f5df544dcddcc545544ffffff54f544ffffff7455445f5564fffffff6f776f67ff6545554545",
  "ff6745f44ffffff5ff5547676675454655dff65dcdceddcdcedffffff54d465ffffff755465g12/7f7777f",
  "f7f755454655f5477745ff5f5df6dfff475f676ffd556f4ddf6f4dcdeffd456f4ffffffd4d6f4fffffff45",
  "ff4f556f4fffffff677f6f45ff4f676f6df56f7f456f6f5f7fddff6f4ffffff5ff5f75df557dddfdf55557",
  "7g18/755557555577ffffff777777f55f575555575f5557ffffff55d5ff5ff557ffffff55f4445ff644dcf",
  "fcc76f666ffffff54f444ffffff74f4f455f474ffffff76fff6f4ff4476f66654f44674f4445ff44cdffcd",
  "cg13/dfeccfcdefcffdcccfffffffcdcccfffffffcdcccfddceefffffffefffefddffcfdddfdffdccefcdc",
  "ccffdccffffdfd76777f54744f5dff4fddfddg13/54f56fffffff74744ff5746fffffff76777ff47f4f557",
  "57f54746f7f744f55f44ffff45f76766f76766f7ff66ffefeff76766fffffff76f66fffffff76766f7f766",
  "fffffff77777fff7f6f76766f76766f76766f77f66f7fffff767676545454ffffffdcdcdf545454ffffff5",
  "4d454ffffff7454f45554f4ffffff767776f45f545454745f545774545455d45f5ff4f4767f67f5544f5ff",
  "645dcdccd54544fffffff54d445fffffffcdccdg12/7f7777f45f6754544554544776767777f66f5ff5f57",
  "f76765454745ff454ddddddf45454ffffff54d454ffffff745454dddcfdffffff767776f4ff54545474545",
  "45674545455d45cdffddcg12/5df4c4dcdcccdcdcccffffff54d4f4ffffff7555d55554e4ffffff7677f6f",
  "45fd45474c454f4c6ffffff55d4cc5ff4d4ffffff555f575fff46dcdfceg12/55df56ffffff745f46555f6",
  "6ffffff767f76f77ff7545f46767ff7747f4655df5f5fff5677ff7f54df4f5fff4fdfdfcf5fdf4fffffff5",
  "4df4fffffff75df7f5fff6fffffff76ff7ff4df4f54df4f54df4ff4df4f55df4f5fffff76f6f654f4f4ddf",
  "cfcdcfcfc54f4f4ffffff54f4f4ffffff74f4f455f4f4ffffff76f7f6f4fff454f4f454f4f6fcfcfc77f6f",
  "f5ff4f476f66655f4f45df464dcfcec54f464ffffff54f464ffffff74f47455f674ffffff76f776f5ff645",
  "4ff64dcfcee74f46455f46c5ff474"]

/-- Packed bitset 46 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask46 : Nat := sunMask% [
  "g29/7g19/dff75fdg17/dff55ffffff7fff7g12/dg55/ddg49/dg15/7f7g57/7fffff7f5g19/dfdfdg13/7",
  "77f7g38/77f757ffdfdfffffff77ff7fffff7g14/dd7fffddfd7fff7g28/d7dg20/5ffdg13/7fffffffffd",
  "fffffff77fffff5d7g10/dg117/7g41/57f7dg19/dfffdffffffff7f7ff77fffffffffdfff5g182/7g32/d",
  "g159/7g41/7fffffffff7g31/dfddg127/5g23/7fff7ffffff77ff7g13/7fff7g30/dg23/dg19/dfffdg14",
  "4/777g40/75g23/7g22/ddffffffdg31/7g19/7fff7fdg15/7g19/7g10/dg248/ddg26/dfdg33/ddddg10/",
  "dg136/7g23/7g23/7g17/7g41/ddddg19/5dffffdfdfffffffff7ff77f5ff5fffffff7fff7ff5fd5fddddd",
  "fdffdfffffffff7ff7g13/7fff7g24/dg16/7ff5ff77g12/77ff7fffffffdg33/5g20/dff7g31/77ff7fff",
  "fffffdffdfffffdg27/ddddg19/55ffd7dfffdfffffff77ff7ff7fd5ffffff77fff7ffffffdffdddfffddf",
  "fffffff7ff7g38/7ff77fdg21/7fffffff7fff7f5ffdffdffdfffffdg269/75fdfffdfffffff7ff77ffff7",
  "5g19/dfdffdffdff"]

/-- Packed bitset 47 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask47 : Nat := sunMask% [
  "g292/dg19/dfdg144/d7dg62/7f7g198/dg28/dg215/dg159/7g41/7g41/dffdg155/7g28/7g78/dg188/7",
  "g47/dg38/7g72/dg248/dg29/dg35/dg11/dg244/dddg28/dg12/7fffff5g16/d7fffdddffffdg30/7g41/",
  "7ffffff7g12/7fff7g41/5g23/7g53/dg27/ddddg38/7g27/dffdddfffddg78/7g28/dg269/77fffffdg16",
  "/75g27/dff"]

/-- Packed bitset 48 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask48 : Nat := sunMask% [
  "g55/dg45/dg106/dg15/7f7g57/7g27/dfdfdg143/7g21/7g16/7g24/7d7g10/dg159/77g35/7ffff77g13",
  "/5g375/7g41/7g172/7g34/7g17/7fff7g223/7f7g40/77g86/7g19/7fffffdg15/7g279/dg29/dg47/dg2",
  "46/ddg19/7fffffdg11/7ff77g19/5ff5ffdffdfdg15/7g17/7g41/7g19/77ff7g97/7g12/dffdfffffdg2",
  "7/ddddg19/77fff7dg11/77g27/dffdddfffddg11/7g83/dg11/dg276/dg42/dffdff"]

/-- Packed bitset 49 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask49 : Nat := sunMask% [
  "g29/7g25/dg20/dg24/dg55/ddg125/7fffffffdg19/dfdg68/dg32/ddg41/dfdg20/dg42/dg224/dfffdg",
  "215/dg159/7g41/7g41/dfddg127/5g27/7g28/7g78/dg187/75g54/dg31/7g25/dg15/7g19/7g259/dg27",
  "/dfdg33/dg13/dg136/7g23/7g23/7g17/7g42/ddg20/5dffffdfdg12/77ffff7g14/7fd5ffddddffffdg3",
  "0/7g41/7fffff77g13/7g150/ddddg19/7ffff7dfffdfffffff77ff7ffffddg18/dffdddfffddg78/7g13/",
  "dffdffdffdfffffdg272/dfffdg16/75g19/dg10/"]

/-- Packed bitset 50 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask50 : Nat := sunMask% [
  "g29/7g25/dg45/dg55/ddg65/7f7g85/dfdfdg13/7f7f7g38/77fff7ffffdfffffff77ff7g20/dd7ffffff",
  "f7fff7g51/dg41/7d7g170/dg52/dfffdg215/dg159/7g41/7fffffffff7g31/dfddg127/5g56/7g30/dg2",
  "35/75g54/dg57/dg295/ddg28/dg47/dg246/ddg19/5fffffdg14/77g22/5ffdffdg109/dg54/dg56/dg27",
  "/ddddg19/7ffff7dfffdfffffff77ff7g24/dffdddfffddg11/7g38/7fffffdg41/dffdfffffdg276/dfff",
  "ffff7ff77g36/"]

/-- Packed bitset 51 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask51 : Nat := sunMask% [
  "g19/dfffdg24/75fdff77fff7fffffff7fff7fffffffdffddf5fd5f75fddfffffff7fff77ffffff7f7ffff",
  "fffffdddg28/d5dff7f7g11/7f7fffffffddddfffd5d5f7d5f7fffffff5ffdg10/7f7g44/77g10/7g10/df",
  "fddfffff7g25/7f7f7fffffffdfdffdg26/ddff7f7ff7fffffff77ff7ffffffdfddfdffffffff5d7ffffff",
  "f7fff7dg49/75g27/dddddff55f5fffdd7g10/d5dg116/7fffffffffddg28/757dg15/7g18/7d5ff77dfff",
  "fffff5fff5dg157/dg56/d7g156/7f7fff7g37/7fffffffff7g56/dg33/dddg39/dfffdg24/75fdfff7fff",
  "7g18/dffdfff5fd7g13/7fff75g88/dg17/ddffffff7f7g39/7f7fff7f7g29/7fff7f7fffffffff7g11/7f",
  "7f7fffffffddfffdg25/75dg26/ddddfdffff77g15/d75g19/dg29/dg64/7g11/dg29/775dg26/dfdddfff",
  "5d57g12/7ffdd7g127/dg29/dfdg27/dfdfdfffdg17/dfdffffffff7g10/dg29/57dfff77g10/77g10/dfd",
  "fff77fffff7dg20/7g42/77fff7f7g10/7g17/7ffff777fffffffff7g23/ddg28/75ffff77fff7fffffff7",
  "ff77ffffffdffdfdfffd5ffffd5fffffffdffdfdg19/ddffdg25/dddg27/ddfdg19/dffdg20/dddffdg25/",
  "55g19/77ffffffdddffdf55d57755d5fffffffdffdddg18/dddffdg25/d5fff7ffff7ffffffff7ff7fffff",
  "fddfddffdfff7g12/5ffdfdffffff7f7f7g37/755fff777g21/dfdfdff77ff77f7fdfffffffdfffdg265/7",
  "7fdg15/7ff77ffffffdffffdfffdfff7fdffffffffdffdfd"]

/-- Packed bitset 52 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask52 : Nat := sunMask% [
  "g19/dfffdg25/dg77/dg29/dg52/dg13/7f7g103/7f7f7g43/7g12/77ff7g22/7fffffff7fff7g51/5g35/",
  "7fffffdd7g10/dg118/7g40/57dg34/7f7ff77g13/5g215/dg159/7g41/7g142/dg29/5fdg33/7ff7g13/7",
  "fff7g159/7g35/7fffff7g21/7f7fffffffffddg29/77g54/dg21/dg29/dg293/dg85/dg21/dg29/dfdg62",
  "/7g42/7ffff7g30/7fffff7g34/dg30/7g21/7g30/dg24/dfffdg27/dg105/7g35/7ff7g37/dddg28/d5ff",
  "f7g13/7g36/dg12/7g38/77g34/77fffff7fdg280/dg15/7fff7g30/dffdff"]

/-- Packed bitset 53 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask53 : Nat := sunMask% [
  "g23/dg63/dg38/ddg65/dffdg13/dg93/7g213/5f5fffdd7g10/dddg126/ddg66/7d5ff77g13/5g215/dg1",
  "63/7g138/dddg39/dg65/5fd7g13/7ffffdg88/dg17/dg55/7g31/7fff7f7fffffffff7g93/7g17/7g20/d",
  "g323/dg67/dg17/dg21/dg35/7g29/77fffff7dg68/7g30/7fffff7g34/dg35/7g47/dffffdg19/dg82/dg",
  "90/7ff7g182/77g28/77fffff7g322/7g10/dffffd"]

/-- Packed bitset 54 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask54 : Nat := sunMask% [
  "g49/7ffff7g35/7fffdfffffff7fff7g20/ddg28/ddg65/7f7g103/7f7f7g39/dfff7g12/77g23/dd7ffff",
  "fff7fff7g51/dg42/d7g139/ddg29/dg52/dfffdg215/dg159/7g51/7g132/dg29/5g174/7g41/7g41/7g3",
  "3/ddg29/75g54/dg345/dg85/dg10/7g10/dg29/57g16/77g23/7g172/5ffff7g12/7ff77g22/5fffffffd",
  "g28/dg78/dffdg20/dddg28/5dg19/77g18/75dd5g10/ddg55/7g13/7ff7g44/7f7g38/77g41/7g13/dg28",
  "4/7ff77g21/dg14/"]

/-- Packed bitset 55 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask55 : Nat := sunMask% [
  "g23/dg24/77ffff77fff7fffffff7fff7g18/7g11/7fff77g18/dddg28/d5fffff7g11/7f7g20/ddffffff",
  "fffdffdg128/dfdffdg26/dfff7f7ff7ffffffff7g33/7g55/dg41/ddg11/d7dg156/777g16/7g24/7dfff",
  "fffffdfffddg157/dg56/dg157/7f7g51/7g136/dg83/dg107/dg56/7g35/7g64/77g267/7ffff7g127/dg",
  "29/dg55/dg21/dg29/5g17/77g23/7dg170/7fffff7ffff7g42/dffffdg23/dg25/dg52/dffdg164/7g13/",
  "7g88/77g41/7g301/77g36/"]

/-- Packed bitset 56 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask56 : Nat := sunMask% [
  "ffff77g19/6fff5g18/76ffe7fdg20/dg13/7fffdffffffcg15/ceffffffffeg29/dffdg23/cg14/cffdff",
  "ffeg16/7f7g47/7g15/5f5g19/dfdfdg14/65c6dg36/765fe57fffedfffffff7fff7ffffe7g13/6dc7g63/",
  "dfedg39/dg14/7f7ff7ffff55g11/e7f7f54g18/7fffd57ffffcg16/5cg12/7f5f5g20/dfdg39/dffdg166",
  "/efefffffcg37/7ffd5g17/7fffffeg38/7ff7g42/7g22/7g30/7f7ef6g43/67ff7fffffeg31/6fffffffe",
  "g15/cfcfcg13/edfdcg22/eg55/7ffff7f7ff77g36/75fffffdff7g18/7g37/efceg14/efcg21/cffeffdf",
  "feg37/dg33/eg26/77fe7ffffeeg17/6g14/7f7g16/ef7g16/eg26/75fe5g17/7ff7ff5g55/efefcg25/df",
  "ffcg17/cg13/eg251/efffeffffdg23/effdfdeg32/cffdg146/eg23/eg41/eg23/efffeg15/efeg18/767",
  "fff7g15/7fff7f7g16/e7ffffeffffffff7ffffffffccffffffffeffef7efeg21/effddg22/eg13/76g16/",
  "7fff7efcdcg15/6dc7dg19/cdfddfffdfdg10/7g19/74dc5g39/dddg20/7ffff7dg11/7ffffffdfdg38/5f",
  "fd7g37/7ffe7fdff6eg17/7g13/5fffffddfdg120/6fdfcf4g11/efffcfcg25/dg21/cg13/dfcg14/7ffe7",
  "6fffcfcg36/7ffff5fffffcfffffff7ff77ffff7g16/cfffffffeffffff"]

/-- Packed bitset 57 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask57 : Nat := sunMask% [
  "g29/5g23/7fdg20/dg24/dg55/dg41/dg92/dg19/dfdg58/77ff57ffffdfffffff7fff7fffff7g13/7dd7g",
  "63/dffdg39/dg174/dg429/7ff7g80/dfdg128/5g27/7g126/dg168/75g86/dg25/dfffdg292/dg26/dg35",
  "/dffdg278/77g19/7fffff7g17/7g37/7g27/ddg36/77g150/dddg20/7ffff7dg11/7ffffffffdg80/7fff",
  "7g23/7g13/5fffffdffdg276/5fffffdg10/77ffff7g31/"]

/-- Packed bitset 58 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask58 : Nat := sunMask% [
  "g29/7g18/7g27/dg13/7fffdffffffdg55/dg26/dg14/dg92/dg19/dfdfdg55/775fff7ffffdfffffff7ff",
  "f7fffff7g13/7dd7g63/dg42/dg387/7g21/7g193/77g40/7g42/dfddg126/75fffffdg21/7g187/77g41/",
  "7g64/75g23/7g62/dg25/dfffdg17/dg301/dfdg314/77ffff7g15/7g23/7g170/ddffffffdfdg10/7g19/",
  "75dd5g62/7ffff7g12/7g89/7fffffdg35/5fffffddfdg142/dfdg25/dg35/dfdg62/7g21/77ffff7g31/"]

/-- Packed bitset 59 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask59 : Nat := sunMask% [
  "g17/5fffffdfff5f7g18/7ff7ff7ff7f7ffffff7ff7f7g10/ddffffff7ff7d77g19/7f77fdfdf7fddg28/d",
  "57ffff77f7g10/77fffffffdddfffffffffddffffff77g15/7f7ffffdg62/dfdddg13/7fff7g15/7ffffff",
  "dffdfdffd57fdf5g20/dfff7f7ff7fffffff77g11/ddfffffffff7fff7g25/dfdfdg32/dg27/dddg11/55f",
  "dffff7g15/7f7g13/dfffdg19/7ff7ff7f77g20/dffddfffffff7ff5dg106/dg39/7g23/7g44/7g62/5g17",
  "/7f7f7g44/7ff7ffffffffdffdg30/7f7ff7ffffff7ffff7ffffffdffffdffffffffdfff7g59/7f77fffff",
  "7f7g35/77ff7g34/dfddg88/77fff7fffdffffdg23/75f7fff7fff7g18/ddfdfffffffffdg31/dfdffffff",
  "fffdfdg86/7g16/7f7g21/77fffff77fffffffff7g24/7g28/dffffddffffdfddg21/75g28/dfdg39/dfff",
  "dffdffffffffdg62/dg41/7777g18/7777g183/ddfffffdg52/dddg34/7ffffdffffddg28/75g16/777fff",
  "ffffffddfdg10/7d5f77g126/7g39/777fff77f7f7ffffff7ff77g21/777f7ff77g30/ddffddg50/dfddg4",
  "0/dfffddg28/5dg19/77ffffffdddffdfffffffdddddfff77g58/7ff7g11/7ff7g26/7ff7g16/7f7g38/77",
  "ffff77g11/7f7fffffffffdfdffffffff57fffffff7g126/7fdfdfdddffff57f5fdg18/77f7ff77g10/77f",
  "7f7ffffffddfdfdfffffffdfdfdg23/7fffffdg10/75g18/7g21/77g11/dg16/7fffffff"]

/-- Packed bitset 60 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask60 : Nat := sunMask% [
  "g17/dg30/7fffff7g35/7fffdg26/dfffffdg29/ddg40/ddg23/7f7ffffdg100/7ffffffdg34/dfff7g12/",
  "77g22/7g29/dfdfdg32/dg42/dg387/7g66/7g11/dffdg30/7g101/7f7g184/dg28/75g174/7g41/7g41/7",
  "g64/77g70/dfffdg325/ddg95/7ffffdfffffdg29/5g17/77g23/7g171/77ffff7g15/7g23/7g36/dg99/d",
  "fffddg28/5dg19/77g19/ddddg67/7g61/7g40/77g41/7g136/dfdfdfdg47/7fff7g19/dfdg62/7g21/77g",
  "36/"]

/-- Packed bitset 61 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask61 : Nat := sunMask% [
  "g17/5g30/7fffff7ffff7g11/7g10/dfffffff7ffff7g25/dfdfffddg28/d5g19/7ffffffffdddffffffff",
  "fddg93/dffdg44/dfdffdg32/7ff7fffffff77g11/dg14/7g25/dfdfdg32/dg27/dddg12/dfdg213/dg171",
  "/dg78/dffdg32/7ff7g23/dffffffffdg63/7f7g243/dg46/dg146/7g10/7g24/7g65/7g70/dfffdg325/d",
  "dg58/dfdg39/dfffffdg59/dfdg10/7ddg169/7fffff77g38/7g283/7g103/7g17/7g11/dfdg146/dfdffd",
  "dg28/7fffff77g11/7g11/dfdg43/dg52/77g11/dg24/"]

/-- Packed bitset 62 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask62 : Nat := sunMask% [
  "g17/dfffffffff5g20/7ff7ff7ff7ffffffff7ff7g12/dfffffff7ff7g27/dfdfffdg29/d7g19/7fffffff",
  "fdfdfffffffffdfffffff77g85/dfddg46/dffdfffffdg26/7ff7fffffff77g11/dg40/dfdfdg32/dg28/d",
  "dg14/dg36/dfffdg49/dffddg10/ddg146/7g68/7g62/dg17/7f7f7g56/dffdg30/7f7ff7ffffff7ffff7f",
  "fffffdffffdg12/7g59/7f77fffff7f7g35/77ff7g131/7ffffffffdg26/7fffffff7g18/dg46/dfffffff",
  "ffdfdg103/7f7g28/77fffffffff7g90/7g70/dfffdffdffffffffdg62/dg41/777g19/7f77g183/ddg58/",
  "dfdg39/dfffffdg59/dfdg182/7fffff77f7ffffffff7ff7g23/77f7ff77g277/7g11/7ff7g88/7g17/7g1",
  "3/dg146/dfdffddffff77f5g26/77g10/77f7ffffffffddfdg43/dg52/7g12/dg16/7fffffff"]

/-- Packed bitset 63 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask63 : Nat := sunMask% [
  "1511959d99dd1f1515dd999d951117ffffff151115ffffff75151f3733f71f1f1f15d195ffffff9d9dddf5",
  "115f1d111555395f1591151d111fddd99f1d111f5dd5df1d111fffffff1d11fffffffffd513f7f777f5f1f",
  "1f5d1f1fffffff9d9dfffd99df1d113ffd311f1df11ff739ff9f99ff1f1f7g19/17997fffffffff1f7ffff",
  "fff1f3fffbf99ffffffffdfddffff1b7f1f9bfffffffff79f7f555ff59dg10/551ff5151ff7ffffff351ff",
  "7fffffffd9fffbf7ff75f1ff5951fffffffff9d9ffdff1fff3f3ff7557ff737bfff55755dffffff5d555dg",
  "18/555ffdffffffffdddf77777f5f5fdd55555dffffffdddfdff55f5fdd55fdd575dff5d55dffffff9fd99",
  "f9f999fff99bf9f9f9fffffff9fd99g10/ddfffffff9f9f9f9f99g16/99ff9f999fdfb99fdfdddfffffffd",
  "fffdd1f3f35f735971f3517ffffff173795ffffff77351f3737ff1f3f1517b515ffffff9fbfdff7355fff3",
  "515d73d1717bf151551559d9fdd1d115f5511d5f551d7ffffff151155ffffff75795fbf337f1f1f5535115",
  "5ffffffff9dfdff115f1df155ffffff159155d5f555ffffffddf555d7f5d5f5f557g19/5f55fffffffdfff",
  "55d5f555ffffffddfdddf5f5dffffffff5f557ddfddd951315ffffff9d1315f51395951317ffffffd5133d",
  "fffffff5f3ffb733379f9f95951317ffffff9d9ffdf53b5f9f1315f73337ffffff5719f59ff9fd1f1ff75f",
  "19f51719f7ffffff3719f5ffffff7719ff37fbf73f1ff59f99fdffffffbf9ffdf719ff9f99f55f7dfff7f9",
  "f5f5d5ffffffff5dd55555d5d5g12/55d5d5ffffff75d55f77ff775fdf5555d555ffffffddddddfdd57fff",
  "ffff55f5f7f5d55515ff159d9dfd1d1715f5159515151fffffff151517fffffff5151f3737379f9ffd1517",
  "55ffffff9fbddff5155f1d1f15ffffff159ff51551959dd99fdf5395ffffff155197ffffff3773b7ffffff",
  "755f9f3773b7ff5fdd155395fffffffdddddff51df1d5ff55f7f97f5d1d55f5f5fdddddf5d55ff575fdf55",
  "775fffffff555f5ffffffff5f55f7f777f5f5f5f55f55g14/d5d5f7d557fffffff55f55f37333fbfbfbf3f",
  "373f77ffbfbf333fffffff37333ffffffff7333fff333f3f3f3g21/337f3f3f3f77bf3ff7f77fffffff9d9",
  "9fd9d99fddd99fdg25/d99ffffffffdf9ffdbffbffffffffbfbffffdddff9fd9fdddb9ffbfbbff351195ff",
  "fffffd1135551195f5111fffffff151115g12/3f33375f5f75bdb99dffffffddddddfd9fdg13/159115151",
  "1f5fdb9dd1d11557773f7351157ffffff1f1155fffffff5135f7777771f3f5f1531d5ffffff9d9dddf7377",
  "f1d1155753157159155g12/5f55755511b51513f7ffffff373337ffffff75113f3733371f1f7515313dfff",
  "fff9d9dfdf5337fffffff55313715913f1511559d99dd1d11f55511f7151157ffffff151155g12/37f3771",
  "f1f551511d5ffffff9d9ddff531ff1d115575f157f5d1555ff1159ddf9d3f7337ffffff155117ffffff35f",
  "115fffffff5591f3773371fdf95155115fffffffdddddf755ff9dd9ddddf99f35d11517f11d9dfddd1df11",
  "d5ff19d15f59g19/75ff1f77f77f1fff1d55f5ddffffff9dfdddfff15ffdf11d55f13f15f19d9df99d9df9",
  "9f9df99dfdf99d9df99fffffff9df99dfffffffdf99fbffbffffff9d9df99dffffffddfddffdffff9dfb9d",
  "ddf99f9df99f55111fffffff1d11ffd511df35111fffffff9d999ffffffff5191fb73f3f1f1f1f9d9b9fff",
  "ffff9d9ffff7337f9d131ff5311f15931g13/3f33377fb3b73f3337ffffffff3337ffffff7f3b3f3f3bf77",
  "f3ff77f77f7ffffffbfbfffff77ff3f3337fff337ffb3375511ff9d999f1d11df5519df1511bfffffff351",
  "19fffffff77319f3733bf5f1f9f351f9fffffff9f9ddff511df1d319f55319f37b3bf17ff17ddffdf5dffd",
  "7f7ff9f37ff17fffffff5ff17fffffff5ff1ff7ff371fff1715ff17ffffff9dffdff5ffff1fff1755ff171",
  "5ff173511ff9d99ff9d11ff5511ff1511ffffffff1511ffffffff7733ff3733ff1f1fff1511ffffffff9d9",
  "dfff511ff3f33fffdf9ff1591ff55df55ffffff1d9f1555bf95559f57g19/59f1f3fbf37dfdffd159f15ff",
  "ffff9d9fddf59f5f1d9f1d55ff579ddffd"]

/-- Packed bitset 64 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask64 : Nat := sunMask% [
  "1511159d999d1f1115dd999d151117ffffff151115ffffff75111f3733f71f1f1f151115ffffff9d9dddf5",
  "115f1d111555315f1591151d111f9d999f1d111f5d55df1d111fffffff1d11fffffffffd113f7f777f1f1f",
  "1f1d1f1fffffff9d9dfffd99df1d113ffd311f1df11ff7397f9f99ff1f1f7g19/17197fffffff7f1f7ffff",
  "fff1f3f7fbf99ffffffffdfddffff1b7f1f1bfffffffff79f7f555ff59dg10/551ff5151ff7ffffff351ff",
  "7fffffffd9fff3f3ff71f1ff5151fffffffff9d9ffdff1fff3f3ff7557ff737bff755755dffffff5d555dg",
  "18/555ffdffffffffdddf77777f5f5f5d55555dffffffdddfdff55f5f5d55fd55755ff5d55dffffff9f999",
  "f9f999fff99bf9f9f9fffffff9f999g10/ddfffffff9f9f9f9f99g16/99ff9f999fdfb99fdfdddfffffffd",
  "fffdd1f3f35f73597173517ffffff173715ffffff77351f3737ff1f3f15173515ffffff9fbfdff7355fff3",
  "51557351717bf151511559d9fdd1d115f5511d5f51157ffffff151155ffffff75315f3f337f1f1f5535115",
  "5ffffffff9dfdff115f1df155ffffff159155d5f555ffffffddf555d7f5d5f5f557g19/5f55fffffffdfff",
  "55d5f555ffffffddfdddf5f55ffffffff5f557ddfddd951315ffffff9d1315f51395951317ffffff951335",
  "fffffff5f3ffb733379f1f15951317ffffff9d9ffdf5335f9f1315f73337ffffff1719f59ff9fd1f1ff75f",
  "19f51719f7ffffff3719f5ffffff7719ff37fbf73f1ff59f99fdffffffbf9ffdf719ff1f19f55f7df7f7b9",
  "f5f5d5ffffffff5dd55555d5d5g12/55d555ffffff75d55f77f7775fdf5555d555ffffffddddddf5d57fff",
  "ffff55f5f7f5d55515ff159d9dfd1d1715f5159515151fffffff151517ffffff75151f3737379f9ffd1517",
  "55ffffff9fbddff5155f1d1f15ffffff159ff51551959dd99f1f5395ffffff155197ffffff3773b7ffffff",
  "755f9f3773b7ff5f95155395fffffffdddddff51df1d5ff55f7f97f5d1d55f5f5fdddddf5d55ff575fdf55",
  "775fffffff555f5ffffffff5f55f7f777f5f5f5f55f55g14/5555f7d557fffffff55f55f37333fbfbbbf3f",
  "333f77ffbf37333fffffff37333ffffffff7333fff333f3f3f3g20/7337f3f3f3f773f3ff7f77fffffff9d",
  "99fd9d99fddd99fdg25/d99ffffffff9f9ffdbfbbffffffffbfbffffdddff9f99fdddb9ffbfbbff351115f",
  "ffffffd1135551195f5111fffffff151115g12/3733375f5f75bdb99dffffffddddddfd9fdg13/15911515",
  "1175fdb9dd1d11557733f7351157ffffff1f1155fffffff5135f7777771f3f5f153155ffffff9d9dddf733",
  "7f1d1155753157159155g12/5f55755511b51513f7ffffff373337ffffff75113f3733371f1f35153135ff",
  "ffff9d9dfdf5337fffffff55313715913f1511559d99dd1d11f55511f7151157ffffff151155g12/37f377",
  "1f1f55151155ffffff9d9ddff531ff1d115575f157f591551ff1159ddf9d3f7337ffffff155117ffffff35",
  "f115fffffff5511f3773371f5f15155115fffffffdddddf755ff9dd9ddddf99f35d11517f11d9df99d1df1",
  "1d5ff19d15f11g19/75ff1f77f77f1fff1d55f55dffffff9dfdddfff15ffdf11d55f13f15f11d9df99d9df",
  "99f9df99dfdf99d9df99fffffff9df99dfffffffdf99fbffbffffff9d9df99dffffff9dfddffdffff9dfb9",
  "dddf99f9df99f15111fffffff1d11ff55119f35111fffffff9d999ffffffff5111f37333f1f1f1f9d9b9ff",
  "fffff9d9ffff7337f1d131ff5311f15931g13/3f33377f33b73f3337ffffffff3337ffffff7f333f3f33f7",
  "3f3ff77f7777ffffffbfbfffff77ff3f33377ff337ffb3371511ff9d999f1d119f55119f1511bfffffff35",
  "119fffffff77319f3733bf1f1f9f351f9fffffff9f9ddff511df1d319f55319f37b3bf17ff17ddffdf5dff",
  "57f7ff9737ff17fffffff5ff17fffffff5ff1ff7ff371fff1715ff17ffffff9dffdff5ffff1fff1755ff17",
  "15ff173511ff9d99ff1d11ff5511ff1511ffffffff1511ffffffff7733ff3733ff1f1fff1511ffffffff9d",
  "9dfff511ff3f33fffdf9ff1591ff55df55ffffff1d9f1555bf95159f17g19/59f1f37bf37dfdffd159f15f",
  "fffff9d9fddf59f5f1d9f1555ff579d9ffd"]

/-- Packed bitset 65 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask65 : Nat := sunMask% [
  "fdfffdffffff7ff7f5fdfffdg30/77fff7ffffff77f7f7g10/ddf5f7ff7dffd5ffffff7ff755g12/5df7ff",
  "dddg33/7f7fffffffff7f7f7fffffffdfdffffddfdf5df77fffffff5ff75g13/7g73/df7g132/dffffff5d",
  "f7fdg36/77g22/dffffff57f5fdff7fdfffffffff75dg120/dffff5g48/77f777g14/775ffff7d7ffffff5",
  "fff55g112/ddg12/dffffdg43/7f77fffffffdg27/dffdffddfffffffff7f7fddffdg31/77ff7fffffff77",
  "7f7ffffffdfdffdfd7fdffff7d5g24/7g41/7g54/dg10/ddf7f5g37/7g11/7f777g13/dd77g15/d755fdff",
  "fdfffffffdfffdfdfffdg61/dfffffdfffdg11/dfdffddffffffdff7f5g36/777fffffffff7777f7g14/57",
  "dg15/dfdg13/5df7ffdfdg33/7f7g10/7f7g15/d5fdg13/5ff7dg87/7f7g17/7g14/dfffdfdg65/dffffff",
  "fffdg27/7g86/7ff7f7g12/5ffff5g36/777ff7ffffff777ff7ffffffffdfdff7777f5df755ffffff5fd75",
  "5g12/7ffff5fddg33/777ff7ffffff77f77fffffffffdffdf577g14/7fdg15/5dffffdddg33/77g11/777f",
  "fffffffdfdfdff777fffff75g10/75g13/7ff7f7g36/7f7ff7ffffff7fff77g13/7f7g25/dffffff5ff7fd",
  "dffffdg30/7g11/7ff7ffffffffdffffdfffffffff7fdffffffdffffdfdg10/dffffdfdfffdg54/dffffff",
  "dffffddfffdffffffdg125/7ff7g38/7g11/7f77g16/77g17/7g14/ddf7g51/77fffffffffdfdfdff777ff",
  "dff7g11/7g219/dffddffffff5dfff5ddfffdg43/7ff77g13/7ff7ffdff7dffffffdfdffd"]

/-- Packed bitset 66 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask66 : Nat := sunMask% [
  "g54/77g29/7g16/7fff7g57/7g48/7g90/7g181/77g32/5fdffffdfffffffff75dg194/777ffff7d7g10/5",
  "5g214/dg163/7g180/dg65/dfffffdfffdg11/dg88/dg17/dg55/7g30/d7g15/5ff7dg89/7g17/7g20/dg1",
  "90/7ff7f7g102/dfffdg128/dg35/7g29/77g75/7g30/7g40/dg35/7g38/7fdffffffdffffdg19/dg70/dg",
  "11/dg167/7g32/7g17/7g87/77fffdg251/dffffdg71/dffffffdffffd"]

/-- Packed bitset 67 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask67 : Nat := sunMask% [
  "g12/7g41/7g30/7g34/7g41/7f7g139/7g132/dffffff5ff7fdg70/5fdffffdg10/ddg125/5g69/7fffff7",
  "d7g11/dg112/ddg103/dffddg13/dg58/dfdffdfdffdfffffdg25/7g41/7g178/dg77/dg11/dfdfffdffff",
  "ffdffffdg36/77g31/7g32/5ff7g38/7g30/dffdg13/dfffdg126/dg77/dg132/dg89/dfffdg13/7ffff5f",
  "dg34/77fff7g23/dfff7g32/dg42/7g24/dffff7g37/7g38/7f7g63/7ff7g38/7g54/dg10/dffffffdg70/",
  "dg11/dg167/7g32/7g35/7g62/dfdffff7f7g240/dfffffffdffffdg76/7dffffffdffffd"]

/-- Packed bitset 68 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask68 : Nat := sunMask% [
  "g12/7ffff5fffffdg30/77fff7g22/ddf7f7ff7ffff7g24/ddffffdddg35/7g21/dfdffffddfdffdg28/7g",
  "75/7g139/ddfffdg60/dffffff77f7ffff7fdg137/7g68/77dffff7f7g245/7fddffdg31/77ff7g23/dfdg",
  "215/ddg44/dg71/dg24/dffffdg146/7g29/7g107/7g34/dfffdg67/dg257/dg63/dg37/dfffffddg64/77",
  "g33/7g43/7g28/7f7g32/5g41/7g23/dffffdfffffffff7fdg240/7g41/7g32/7g100/dfdg253/dffffdg7",
  "7/dg12/"]

/-- Packed bitset 69 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask69 : Nat := sunMask% [
  "g12/7ffff7g36/7ffff7g60/dffffffdg65/dffdffdff7g101/7g139/7g41/77g29/7ff7g144/7g75/7dg1",
  "25/ddg103/dffddg11/7fdg58/dffffdfdffdffff7d7g233/dg11/dg77/dg24/dffff5g36/77g31/7g32/5",
  "g41/7g178/dg67/dg142/5ffff7g36/77fff7g20/dfdffff77f5df757g31/dg60/dffdg36/5ffffffdg58/",
  "dfdfdff7ffffffff5g69/7g28/7f7g25/dffffff5ffffdg36/7g23/dffffdg11/dg282/7g32/7g98/dfdfd",
  "g10/7g234/ddffffffdffffdg70/7ffffffdg12/"]

/-- Packed bitset 70 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask70 : Nat := sunMask% [
  "g12/7ffff7g82/7g19/7f5fdf7g19/dg21/7f5f5g33/7ffffdffdg61/dg27/7g127/dg11/5f7fddg42/7f7",
  "g22/7ff5fdffffdg10/ddg122/7ff5g20/77dg21/7g15/dffffffff7fffff7d5ffffffdffffdg112/ddg58",
  "/5dg17/dg13/7ff77ffffffddffddffffffdf5fddfd77g40/dg15/dfdffdfdffdffff7d7ff77f7g18/dfdf",
  "ff7g19/dg41/dffff7ffffdg233/ddfffdffffffdffff5g47/dg21/7ffffffff7ffff7g18/5g47/dfdg22/",
  "dffdg13/ddffdg15/7g23/7g21/7f7g62/dg67/dfffffffffdg50/7f77g78/7fffdg23/5g47/7fffffff7f",
  "ff7fddffdg13/5f7ff57d7g17/7777g20/5f7dg12/dfdffdfff77ffffffff7777fdddg15/5ffff77ff7g16",
  "/7777g18/5fff5g13/dfdfdff7f7ff5ff75f77f777fdffdfdfffdfffffffff7g22/dffdg19/5fdfdg17/df",
  "f7ffffddffdg138/dg23/dg23/dg29/dg138/7ff7g17/77g46/7ff7ff777g26/5fdf7f7g41/5fdg13/dfdf",
  "dff7f7ffffffff7ff7g224/dfffdfffffffdfdfdf7g43/dg25/7f5fff7f7fff7fdfdfff"]

/-- Packed bitset 71 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask71 : Nat := sunMask% [
  "g100/7g25/7g79/7g237/dffffdg70/5fdffffdg11/dg125/dg22/dg37/dffffffff7fffff7ddg124/ddg7",
  "7/dg13/7ff77g126/dfffff7g19/dg41/dg244/dfffdffffffdffffdg102/dg72/dffdg14/dg129/dg77/d",
  "g208/7fffffff7fff7ffdg16/dffffd7dg18/7777g36/dffffdfff77ffffffff7777g19/dfffff7g19/7f7",
  "g37/dfdfdff7ffff5fff5f7fff7g11/dg35/dg41/dfffffffddffdg358/7g17/7g47/7g40/7g64/7f7g240",
  "/dg83/7fffff7g13/"]

/-- Packed bitset 72 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask72 : Nat := sunMask% [
  "g304/7g189/7g25/7g165/77dg53/ddg184/7g32/7fff7g152/dg46/7g255/dg83/7g68/dg25/dg81/7g62",
  "/dg77/dg50/7ff7g82/dg23/5g47/7g57/7777g41/dfff77ffffffff7777g28/7g17/777g22/5g17/dffff",
  "7fffff7dffff777g46/dg21/dg19/dffffffffdffdg358/7g17/7g47/7fffff7g28/dfdfff7g41/5fdg22/",
  "7g298/dg25/7g19/"]

/-- Packed bitset 73 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask73 : Nat := sunMask% [
  "g12/7ffff7g108/7g19/dg59/7g97/7g139/7g72/7ff7g144/7g75/7ddg124/ddg91/7ff77fffffffdffdd",
  "ffffffdffffdfd7g57/dfdffdfdffdffff7d7g30/7g317/dffff5g69/7g32/5g75/dg57/7g86/dg67/dfff",
  "ffffffdg50/7f77g78/7g75/7g31/dfffff7d7g17/7777g36/dfdffdfff77ffffffff7777g19/5fffff7g1",
  "9/7f7g39/dfdg11/5f7fff7g92/7g367/7g17/77g46/7g40/7g57/dfdfdg245/dfffffffdfffff7g69/7ff",
  "fffff7fff7fffffff"]

/-- Packed bitset 74 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask74 : Nat := sunMask% [
  "g12/7ffff7g108/7g19/dg25/7g33/7g97/7g212/7ff7g144/7g20/77g53/7g186/7g18/dg13/7fff7g26/",
  "7g72/7f7g30/7g19/dg41/dfffffffffdg245/dffff5g69/7g32/5g49/dg25/dg81/7g62/dg77/dg50/7f7",
  "7g186/dfffff7d7g17/7777g20/7f7g13/dfdffdfff77ffffffff7777g19/5ffff77ff7g17/77g23/dg15/",
  "dfdffff7ffdff75f7ff777g46/dg21/dfdg17/dfffffffdg142/dg23/dg23/dg29/dg138/7ff7g17/7g47/",
  "7ff7g35/7f7g41/5fdg31/7g289/dg25/7f7fff7f7fff7fffffff"]

/-- Packed bitset 75 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask75 : Nat := sunMask% [
  "ffdfddffffff7ffdf5ffddfdg24/7fd7ff7ffff7ffffff7ff7f7ffffffffdfdfffffff7ffff7fffddg20/d",
  "fdfffdddg16/d5g10/5fffff7g11/7f7ffffffffdddfffffffffddd7ffdg22/5g65/dfddg28/dffdg13/dd",
  "ffdg32/7ff7fffffff77g10/ddg14/7fdg103/7g26/dg23/dg57/dg30/7g30/7f77g14/77fff7g20/75f5f",
  "fffdg11/ddfffffffdfdfffdfdfdg13/7ff7g26/7f77g20/df57g17/ddg45/7g15/7f777g25/dffdg12/dg",
  "11/7fddffdg12/d557g11/7fff77ff7fffffffff7f7ffffffdffffdffffffdfdg53/7fffffffff7f7fffff",
  "fff7g35/7g24/ddfdfdg20/ddddg71/dffffffdffffdfffdfdg12/dffdg38/dg16/dg24/dffff5g19/7f7f",
  "7ffffff7fffff77g10/7ff7g40/dfdfffffff5dfdffdfdg16/7g13/dff7g11/77f7g20/7g55/77g10/77g6",
  "9/dfdfdffddg70/dffffdfdg46/7f77g78/5ffff7g33/7ff7ffff7ffffff777ff7ffffffffdfdfffffff7f",
  "7777fffddg22/dfffdg59/dfdg15/dfdg13/dffffffddfffdddddg57/dfddg10/dddfdfddg44/7f77g15/7",
  "fffffffff7ff77g42/dffffff5dg34/7fffff77g10/77f7ffffffffddfffdfffffffff75dddg267/7g12/7",
  "ffff7ffffff7ff7f7g38/dg10/dg24/5fdfffffffff7g17/7g11/dfdg17/dg117/dfffffffffddfdffddg1",
  "6/d575ffffffff7f77ff77g10/7777ffffffffddddffffffff7f77g18/ddffffffdffffddffffdg46/77g1",
  "0/ddffffff5ffffdffffdfffffff"]

/-- Packed bitset 76 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask76 : Nat := sunMask% [
  "g12/7ffff5g30/7ff7ff7ffff7ffffff7ff7f7g10/dfffffff7ffff7g25/dfffffddg29/5g19/7ffffffff",
  "fdg10/ddg27/7g115/dffdg32/7ff7ffffffff7g26/7g105/7g139/7g30/7f77g14/77fff7g20/77g189/7",
  "f7g58/dffdg31/77ff7g11/7ffffffdffffdffffffffdg63/7f7g188/dg54/dg16/dg29/dg157/7g90/7g7",
  "0/dfffdg325/dg101/dffffddg74/dg169/7fffff7g11/7ff7g23/77dg282/7ffff7ffffff7ff7g88/7g17",
  "/7g11/dfdg146/dffffddg28/7ff7ff77g10/7ff7ffffffffdg46/dg52/77g11/dg24/"]

/-- Packed bitset 77 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask77 : Nat := sunMask% [
  "g12/7ffff7g30/7fffff7g35/7ffff7g25/dfffffdg30/7g40/dff7g25/dg100/dg13/dg36/7ff7g281/7g",
  "30/7f77g41/7g126/ddg45/7g61/dg11/7fdg31/7g26/dffffdffffffdg65/7f7g170/dg11/dg77/dg24/d",
  "ffffdg102/5dg40/7g174/dfffdg210/5ffff7g33/7ff7ffff7g20/dfdfffffff7ff777g31/dg100/ddfff",
  "ffdg62/dg11/dg69/7g56/dffffff5g35/7fffff7g23/dffffdg11/dg282/7ffff7g61/dg66/dfdg181/7f",
  "77ff7g23/dfdfffffffff7ff7g19/dffffffdffffdg77/dg12/"]

/-- Packed bitset 78 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask78 : Nat := sunMask% [
  "g12/7ffffdg30/7ff7ff7g11/7ff7g12/dfffffff7ffffffffddg20/dfdfffdfdg17/5g10/7g19/7ffffff",
  "ffdfdfffffffffdfdg26/7g65/dfddg45/ddffdg32/7ff7fffffff77g10/ddg16/dg154/dg57/dg30/7g30",
  "/7f77g14/7ffff7g20/7g52/7ff7g26/7f77g22/77g80/7f7f7g56/dffdg14/7g17/7ff7g11/7ffffffdff",
  "ffdg62/7fffffffff7f7ffffffff7g35/7g25/dfdfdg21/dddg87/dfdg12/dffdg38/dg46/dg105/dffffd",
  "g16/7g13/dg15/7g78/77g10/7g70/dfdfdffddg70/dffffdfdg243/dg59/dfdg39/dffffddfdg57/dfdg1",
  "1/ddffdfddg163/7fffff7g11/7ff7g308/7ffff7ffffff7ff7g88/7g17/7g13/dg17/dg133/ddg16/ddf5",
  "ffffffff7ff7ff77g10/77f7ffffffffddfdg43/dg52/7g12/dg24/"]

/-- Packed bitset 79 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask79 : Nat := sunMask% [
  "fff3bfffffff7fff7g37/bfffffffff3g25/3fff7ffffbg16/dfdf9ddfbf7g17/9f5g25/7g26/dff7fff3g",
  "11/3fffffbbffdf5f7g45/bg17/dg29/dffdg13/dg42/dg45/7ff7ffffffff7fff7g213/7fb7g75/7g16/5",
  "f5ffddffdfd5f7ffd3g16/d1f5dg14/bfffff3f5g26/dff55g16/ddg16/dg41/55g31/7ff77ffffff9f739",
  "5ffffff9d5fb5fd7fbg39/dfbg13/dfdfffffffff9ff3d7g30/7f3g15/bf3bg22/3g27/bg137/dfdfbdffb",
  "fbg35/bfff9g31/ddg20/dbffdf5fb5g40/bfff5ffdg14/dg27/dfdfdffddfff5dffff7fffdg39/dg45/bf",
  "f3bfffffff3fffbf7fffbg13/bff3g57/7g17/d9bfd9fdffdffbg69/9ffffffffbffffffff3f33g12/bg19",
  "/bf3f77g66/3ff3f7fdbfdf3f7f77ff77g14/9f73d7g40/dfffffff1df357g24/dfffff7dg19/777g22/77",
  "g12/dg29/bfbfffffffff9dfffdfdg18/bbg24/ddg16/dg10/bdffffbg11/33ffdffffbf7f7g19/bdfbg14",
  "/bfffbfffffbg25/9dg136/bg23/bg53/bg141/bf7ff7bg17/7g13/bfbg33/3fff7g15/33fffd9bdffd5ff",
  "fff3g43/dg13/dfdfdg10/3ffffbg117/7f13ffff9fffffffff7g19/33g16/bfffff3g27/7ff3g14/5fdf7",
  "fffffffdfdfbf7fbf9g39/dg27/5fffff7fff77ffffff"]

/-- Packed bitset 80 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask80 : Nat := sunMask% [
  "g12/7g51/7g25/7g30/dg24/dg25/7g26/dff7fff7g21/dg67/dg368/7g75/7g186/7g32/7ff77g18/ddff",
  "f5fd7g41/dg15/dfdfffffffffdff7d7g30/7f7g17/7g23/7g165/dffffdg77/dg24/dffff5g47/dg54/5d",
  "ffff7g43/dg165/dffffdg72/dg55/7f77g78/7ffff7ff77g60/dfffffff5df757g24/dffffffdg58/dg41",
  "/ddfffffdg62/dg11/dg463/7ff7g99/dg50/dg15/dfdg151/7g19/77g50/7ff7g26/dfffff7g71/5fffff",
  "7fff77ffffff"]

/-- Packed bitset 81 in the quad geo3r06pos z certificate. -/
noncomputable def certificateQuadGeo3R06PosZMask81 : Nat := sunMask% [
  "g12/7g77/7g31/dfff7g19/5g25/7g33/7g241/7g213/7ff7g75/7g186/7g32/7fff7g18/df5ffdfd7g41/",
  "dg15/dfdfffffffffdff7d7g30/7f7g17/7g297/dffff5g102/5g49/dg142/7g24/dffdg130/77g186/dff",
  "fff7dg19/777g22/7g13/dg41/dffffdg46/dg17/dg11/dg27/7f7g20/dg52/ddg358/7g21/7g49/7fff7g",
  "27/5fffff7g43/dg15/dfdg253/dfdg47/dg27/5fffff7fff7fffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R06PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R06PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R06PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R06PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R06PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R06PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R06PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R06PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R06PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R06PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R06PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R06PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R06PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R06PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R06PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R06PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R06PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R06PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R06PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R06PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R06PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R06PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R06PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R06PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R06PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R06PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R06PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R06PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R06PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R06PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R06PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R06PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R06PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R06PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R06PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R06PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R06PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R06PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R06PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R06PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R06PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R06PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R06PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R06PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R06PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R06PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R06PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R06PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R06PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R06PosZMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R06PosZMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R06PosZMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R06PosZMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R06PosZMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R06PosZMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R06PosZMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R06PosZMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R06PosZMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R06PosZMask58
private noncomputable def m57 : Nat := (sunMask% ["g3240/"])
private noncomputable def m58 : Nat := (sunMask% ["g3240/"])
private noncomputable def m59 : Nat := certificateQuadGeo3R06PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo3R06PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo3R06PosZMask61
private noncomputable def m62 : Nat := (sunMask% ["g3240/"])
private noncomputable def m63 : Nat := certificateQuadGeo3R06PosZMask62
private noncomputable def m64 : Nat := certificateQuadGeo3R06PosZMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo3R06PosZMask64
private noncomputable def m65 : Nat := certificateQuadGeo3R06PosZMask65
private noncomputable def m66 : Nat := certificateQuadGeo3R06PosZMask66
private noncomputable def m67 : Nat := certificateQuadGeo3R06PosZMask67
private noncomputable def m68 : Nat := certificateQuadGeo3R06PosZMask68
private noncomputable def m69 : Nat := certificateQuadGeo3R06PosZMask69
private noncomputable def m70 : Nat := certificateQuadGeo3R06PosZMask70
private noncomputable def m71 : Nat := certificateQuadGeo3R06PosZMask71
private noncomputable def m72 : Nat := certificateQuadGeo3R06PosZMask72
private noncomputable def m73 : Nat := certificateQuadGeo3R06PosZMask73
private noncomputable def m74 : Nat := certificateQuadGeo3R06PosZMask74
private noncomputable def m75 : Nat := certificateQuadGeo3R06PosZMask75
private noncomputable def m76 : Nat := certificateQuadGeo3R06PosZMask76
private noncomputable def m77 : Nat := certificateQuadGeo3R06PosZMask77
private noncomputable def m78 : Nat := certificateQuadGeo3R06PosZMask78
private noncomputable def m79 : Nat := (sunMask% ["g3240/"])
private noncomputable def m80 : Nat := certificateQuadGeo3R06PosZMask79
private noncomputable def m81 : Nat := certificateQuadGeo3R06PosZMask80
private noncomputable def m82 : Nat := certificateQuadGeo3R06PosZMask81
private noncomputable def m83 : Nat := (sunMask% ["g3240/"])
private noncomputable def m84 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [28276, 31657, 25243, 58933, 20146, 49438, 8146, 58953, 198457, 47153, 80359, 25366, 75797,
    203147, 51604, 115777, 357, 230852, 51638, 8238, 272305, 192681, 25472, 20639, 70070, 51768,
    32872, 59092, 79217, 150910, 20258, 79667, 25448, 59143, 48495, 240404, 8519, 109873, 415,
    8454, 50758, 228192, 20877, 70149, 115960, 223810, 157548, 49961, 173654, 33508, 25928,
    154546, 100272, 165708, 32792, 223016, 36440, 32773, 294989, 241814, 70393, 151147, 35259,
    70762, 245991, 116242, 116801, 154821, 192754, 999, 39675, 1039, 76005, 110394, 70435, 52611,
    116069, 1896, 107556, 76945, 154775, 104592, 203498, 119783, 21259, 151202, 1495, 1368, 9402,
    145073, 204123, 9847, 974, 52563, 94182, 52424, 20881, 9724, 76991, 122298, 198699, 52918,
    287532, 9330, 193263, 84883, 52535, 60196, 287163, 102634, 52471, 9749, 181592, 70506, 31806,
    52439, 26115, 276677, 207961, 178969, 9474, 74754, 48417, 110141, 165799, 241833, 116161,
    109357, 241328, 154584, 138469, 93562, 248267, 54266, 51198, 244588, 120501, 194212, 49596,
    156848, 91229, 60878, 147429, 171884, 268530, 10891, 224283, 22265, 13003, 151912, 136292,
    257722, 146825, 11717, 224246, 141334, 185746, 189880, 71806, 131172, 39990, 107620, 259516,
    53193, 144475, 141387, 223913, 95527, 29566, 239421, 71324, 74781, 145800, 2346, 208153,
    251891, 54517, 38983, 232060, 146907, 46088, 241386, 53628, 107596, 248302, 173887, 228897,
    117077, 189823, 158382, 55389, 83209, 131673, 302878, 146426, 179153, 155305, 5051, 223415,
    269375, 306287, 123477, 63577, 63001, 198938, 4832, 138531, 11740, 138261, 75365, 157801,
    145855, 208073, 244449, 61491, 122355, 54510, 166660, 237612, 138549, 32031, 12044, 180963,
    303769, 86481, 94242, 237724, 29866, 37506, 199250, 122466, 86990, 181035, 111643, 54068,
    29891, 105241, 4962, 97372, 2851, 144691, 111845, 283239, 97631, 83327, 54105, 37104, 12777,
    265574, 49098, 129618, 4555, 13675, 182247, 13730, 100350, 80838, 28982, 30127, 122104,
    166209, 47449, 146126, 151266, 110814, 246356, 120541, 204782, 199808, 111010, 55906, 237786,
    54869, 211370, 97202, 112312, 294999, 212542, 104779, 122451, 111523, 217180, 54043, 179128,
    117258, 194306, 54091, 77641, 13424, 22643, 137275, 205807, 111695, 131974, 136832, 281644,
    175373, 175718, 77333, 221789, 175800, 211936, 83821, 152503, 62786, 62818, 232286, 235558,
    154174, 104899, 96808, 62852, 208378, 104953, 4485, 72363, 63987, 73058, 63663, 138859, 22935,
    208421, 122051, 135389, 55732, 37352, 219635, 32038, 296911, 29812, 107822, 27882, 111056,
    4015, 219114, 40738, 50123, 237701, 135485, 260792, 96694, 168866, 235587, 27630, 93260,
    199740, 130619, 118392, 64029, 271096, 81260, 206190, 240600, 108092, 272461, 256678, 223133,
    237915, 200035, 273514, 105717, 246412, 214746, 176031, 316527, 91837, 303831, 281692, 205219,
    78318, 30853, 290842, 261855, 14533, 306711, 159355, 306798, 81340, 317063, 237195, 249544,
    159481, 200323, 276593, 275890, 147886, 132647, 145051, 65100, 5507, 317090, 290375, 314758,
    318166, 296528, 322901, 5610, 194628, 139523, 323517, 98485, 106181, 328362, 314414, 42416,
    307822, 65507, 300650, 291002, 274023, 242557, 209104, 98680, 155512, 312497, 272546, 222594,
    326288, 15075, 188643, 318905, 65891, 302010, 15211, 322315, 290410, 238167, 133163, 293262,
    231056, 242601, 215052, 15441, 212394, 170336, 73567, 273594, 56308, 261167, 121558, 226149,
    197765, 174300, 323330, 324768, 277314, 299717, 128536, 281479, 200964]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [137652, 66755, 246790, 140196, 265718, 318221, 312280, 311808, 272739, 295661, 201120, 293356,
    196676, 233555, 43536, 320542, 140374, 148824, 308174, 187158, 160570, 126197, 245841, 223036,
    326711, 276929, 148936, 318249, 328383, 274171, 130151, 32651, 196728, 189462, 280244, 275142,
    288860, 133835, 160975, 134064, 89240, 301182, 299699, 223861, 229025, 226780, 16791, 270181,
    233876, 279799, 311144, 301827, 211583, 307701, 295168, 140807, 283066, 187503, 297220, 7462,
    260879, 47841, 215525, 272988, 201651, 190177, 282128, 123333, 149313, 89797, 7585, 217830,
    17010, 142066, 44291, 44316, 74029, 322139, 44439, 264689, 252338, 286942, 57888, 68407,
    161872, 144952, 7959, 294411, 301625, 157333, 295477, 305129, 135769, 90315, 298795, 300051,
    271158, 178058, 243547, 308063, 285932, 90568, 312797, 58402, 127385, 299566, 162322, 68903,
    185297, 296641, 193141, 257270, 270814, 69067, 78902, 149974, 288759, 247693, 297486, 222911,
    318573, 305065, 299599, 311550, 265044, 212921, 196133, 323588, 99668, 275636, 45248, 310551,
    244365, 162730, 299642, 180113, 121388, 320705, 273699, 256259, 265131, 156160, 245392,
    150182, 196230, 312844, 19446, 263051, 273350, 234676, 270949, 210945, 204076, 31620, 228021,
    19829, 251839, 91043, 288231, 45600, 69820, 157479]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [36316, 39, 32211, 27246, 94356, 20214, 69949, 69967, 69922, 27270, 51561, 173472, 47081, 8197,
    92362, 36322, 51661, 109760, 70138, 28489, 129777, 51683, 198470, 8169, 25469, 31732, 203175,
    192662, 100210, 75918, 120421, 224079, 25378, 8853, 51749, 457, 70285, 203227, 51824, 240925,
    33484, 33267, 79239, 25816, 9647, 149, 444, 33522, 94598, 28446, 214112, 8786, 52054, 47213,
    79601, 94505, 70903, 71099, 154627, 211228, 77116, 36561, 80259, 118220, 71081, 130388,
    229253, 9872, 107456, 9307, 163326, 47410, 205981, 10986, 205004, 53418, 231473, 100766,
    56053, 38772, 31713, 230675, 76134, 228312, 28806, 138278, 206030, 208024, 158164, 203427,
    61406, 181685, 94553, 285100, 306452, 3726, 228977, 33849, 72814, 147039, 122154, 121830,
    246330, 22908, 87139, 9206, 224139, 95248, 198655, 144452, 84869, 145423, 145457, 70689,
    76974, 165691, 9605, 36195, 141273, 285291, 198047, 1787, 1798, 71133, 229090, 214081, 61466,
    151478, 86839, 40164, 261508, 116467, 77526, 104588, 30147, 30195, 123167, 40544, 62016,
    105034, 224589, 86033, 101788, 100929, 194266, 117161, 163928, 102973, 124919, 26798, 105167,
    78103, 62384, 257180, 168497, 199304, 83225, 50242, 204905, 208235, 77745, 49849, 287543,
    232329, 199412, 172648, 165556, 141707, 228360, 228565, 194961, 229845, 289339, 238415,
    259896, 133647, 201485, 238568, 67741, 287923, 218894, 205577, 241491, 210328, 164984, 318106,
    243498, 290628, 162155, 215917, 326599, 156107, 281298, 316499, 115609]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [92303, 35165, 32249, 228164, 27251, 39523, 184033, 52845, 31667, 102563, 231949, 118196, 39233,
    166084, 137788, 59791, 77932, 152668, 62957, 91145, 49544, 39227, 20704, 52028, 138211, 76108,
    75997, 130485, 21327, 21589, 2027, 294002, 2175, 188298, 248098, 166714, 155038, 111079,
    130591, 122641, 155370, 12818, 250321, 27973, 258108, 278480, 128586, 121032, 16259, 300366,
    135663, 198353, 311220, 101938]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [92303, 35165, 32249, 228164, 27251, 277661, 165454, 25277, 109814, 130960, 86816, 31667,
    102563, 143059, 47148, 45751, 166084, 59791, 77932, 60947, 20170, 91145, 224153, 196326,
    77834, 21327, 21589, 2027, 248098, 48676, 152668, 62957, 278480, 315879, 198353, 157350,
    311220, 35413]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [92303, 203132, 32229, 32249, 228164, 59034, 39523, 52845, 110488, 231900, 748, 50030, 92804,
    137056, 231949, 59791, 62957, 323972, 102557, 39227, 36390, 52028, 138211, 76108, 75997,
    85375, 107486, 21589, 60945, 248287, 188298, 37297, 116923, 107806, 130591, 62620, 155370,
    12818, 250321, 269661, 258108, 278480, 128586, 121032, 16259, 135663, 198353, 156026, 101938]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [35165, 32251, 203132, 277661, 25277, 109814, 27251, 27284, 28300, 130960, 31667, 102563, 92804,
    196326, 77834, 143057, 158194, 45751, 118196, 60945, 156922, 152668, 91145, 36390, 21589,
    2027, 294002, 52998, 3577, 62620, 155370, 62957, 278480, 128586, 198353]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 79152, 27251, 32211, 25277, 47081, 35165, 20214, 27246, 20139, 32251, 69922, 165454, 28489,
    51661, 277661, 109760, 8197, 69939, 8169, 198470, 25469, 27467, 104147, 76716, 109814, 206544,
    120421, 100210, 47213, 75918, 45751, 25816, 70264, 102563, 51749, 198539, 82769, 214112,
    231191, 673, 80415, 118554, 33484, 94503, 149, 130960, 240925, 74719, 8786, 84869, 922, 84902,
    198655, 94598, 145457, 156840, 145429, 181, 77368, 26111, 21021, 45736, 20427, 145490, 60056,
    196326, 77834, 229253, 143057, 79601, 9206, 163326, 71081, 71099, 1557, 119832, 72468, 211228,
    53418, 52998, 76271, 77526, 231473, 86033, 163885, 199414, 80259, 249176, 118220, 60375,
    82969, 9605, 143615, 131346, 131271, 157735, 217233, 232017, 116467, 3577, 229339, 103120,
    117093, 83678, 263803, 40266, 37603, 163972, 231019, 138457, 175592, 37816, 217686, 54187,
    41822, 41606, 165558, 141705, 55723, 75020, 47630, 33201, 165691, 206713, 91529, 240202,
    60571, 4829, 181917, 189054, 141273, 2027, 151437, 138331, 72618, 71133, 51347, 2381, 40164,
    2444, 30147, 30195, 26665, 116178, 278023, 54712, 23400, 138631, 2513, 63795, 101788, 72806,
    163928, 102973, 3927, 105167, 48676, 248381, 26849, 199304, 152269, 55466, 232305, 208235,
    141684, 152668, 119278, 91752, 83383, 261692, 268779, 237874, 320889, 214670, 109621, 87725,
    139389, 87775, 33037, 293079, 299293, 282622, 323007, 141862, 303880, 317507, 327770, 5708,
    299353, 65353, 152915, 235248, 81428, 323837, 133168, 300688, 225967, 242894, 125950, 194961,
    189435, 238451, 140398, 143376, 57327, 205577, 325008, 189615, 123355, 177706, 198353, 84637,
    27113, 84675, 318766, 217849, 202280, 306139, 307323, 290628, 295497, 150042, 123553, 115609,
    228862]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [36316, 92303, 92362, 70138, 25378, 51561, 51441, 20170, 28446, 203175, 45767, 51824, 154627,
    74594, 33267, 47148, 171832, 36561, 224153, 82915, 257322, 60947, 224139, 76974, 9872, 205981,
    285291, 86816, 181685, 62016, 62957, 27270, 91145, 92464, 95248, 9327, 70689, 895, 21589,
    248098, 105034, 175469, 147035, 152317, 269324, 228360, 157350, 311220, 281298]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [204287, 92303, 8103, 69898, 70001, 81894, 76643, 8735, 82183, 51441, 82801, 224153, 20170,
    115916, 91145, 85125, 36517, 82915, 47125, 91164, 74594, 47148, 224139, 230398, 166491, 10417,
    92403, 9327, 70689, 76974, 110188, 60947, 77233, 110827, 271271, 175469, 299014, 257759,
    152317, 4304, 140913, 130749, 311220]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [36316, 28300, 203132, 70138, 69967, 92362, 20206, 28446, 203175, 33267, 79239, 203225, 45767,
    36561, 224139, 76974, 154627, 47125, 74594, 9872, 205981, 285291, 60945, 181685, 110827,
    104588, 95248, 21434, 206030, 208024, 166653, 40544, 62016, 2669, 152317, 204905, 2883,
    228360, 67741, 265904]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [36316, 204287, 154047, 70138, 58978, 92362, 76643, 8735, 115916, 20170, 203225, 79356, 20206,
    171832, 47148, 457, 204558, 224139, 39524, 21293, 166491, 80726, 47125, 91164, 95248, 224153,
    92403, 70689, 120641, 9832, 285291, 175469, 254079, 280955, 167069, 130749]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [36316, 39, 203132, 94356, 28300, 69922, 20214, 32229, 27270, 109760, 70138, 8169, 51661, 31732,
    51683, 92362, 102557, 150791, 203175, 192662, 59034, 45751, 120421, 203225, 123588, 100210,
    79239, 444, 36390, 104147, 530, 38761, 85301, 8309, 457, 8853, 222334, 149, 33267, 79601,
    52415, 84802, 79634, 294340, 8970, 28446, 8416, 33484, 50030, 257652, 240925, 204598, 51749,
    36561, 94598, 217205, 137056, 229253, 77116, 123140, 249176, 92804, 71081, 85525, 1695,
    120670, 52845, 85375, 95270, 36195, 243901, 137048, 261562, 80415, 107456, 9307, 163326,
    232073, 71099, 131119, 52301, 205981, 10986, 30043, 137307, 10422, 56053, 269324, 198641,
    144452, 230675, 52881, 70689, 76974, 52822, 21434, 308130, 196988, 27758, 10935, 21749,
    138278, 158164, 118348, 166169, 53418, 156922, 61354, 61961, 212121, 174891, 259528, 118274,
    29007, 40164, 231473, 54617, 306452, 72075, 138652, 219377, 204829, 252714, 109539, 107806,
    228977, 3734, 194266, 26798, 55137, 182191, 62620, 240463, 199358, 122641, 121830, 12818,
    49849, 199412, 323972, 112059, 95248, 59687, 28878, 109969, 1658, 241870, 285291, 208024,
    198043, 199064, 11171, 104588, 276504, 116301, 197090, 29659, 136784, 105034, 217548, 112244,
    184596, 123195, 32059, 55938, 12152, 72814, 124742, 102973, 112329, 216438, 230498, 263464,
    143160, 36171, 199268, 55297, 175534, 40752, 199306, 56028, 104814, 30520, 279458, 135458,
    26881, 205931, 232480, 12454, 199336, 55448, 141666, 155370, 77745, 232329, 4595, 224687,
    75569, 63670, 165556, 310729, 318943, 88348, 6163, 121032, 201485, 16259, 7046, 233722,
    211510, 67741, 38166, 265904, 73889, 235490, 266243, 315029, 317680, 183956, 264570, 284001,
    7602, 198353, 179911, 318052, 57881, 79788, 76579, 141025, 273210, 295127, 17879, 243498,
    211714, 18580, 202568, 18594, 322623, 241164, 180048, 27168, 322329, 268296, 210780, 267890,
    156276, 273404]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [27246, 32249, 69967, 51561, 47081, 25332, 231900, 39256, 231949, 28489, 70903, 47410, 75918,
    51824, 9872, 198470, 94505, 214173, 203288, 48799, 214112, 748, 118220, 9605, 239400, 290794,
    285100, 100929, 48376, 91159, 47213, 1112, 38772, 228312, 52515, 165691, 107486, 76212,
    205004, 203427, 229090, 214081, 259149, 152180, 116923, 110996, 224589, 86033, 77618, 204905,
    4248, 208235, 87139, 317888, 250321, 66340, 269661, 229845, 258108, 238415, 238568, 218894,
    205605, 50550, 257158, 255275, 164984, 211755]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [32211, 27246, 35165, 47081, 129779, 20206, 173472, 69967, 109814, 39319, 28489, 75918, 51824,
    196326, 198470, 70285, 224079, 70903, 47410, 9872, 211228, 214112, 70239, 94505, 120352,
    33542, 9206, 47213, 80259, 31919, 76134, 29109, 165691, 9605, 141273, 2027, 203427, 169256,
    285100, 110827, 86033, 219691, 204905, 122154, 208235, 147390, 50310, 130894, 152668, 194961,
    32639, 218894, 164984, 33149, 290628, 162919]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [51561, 69967, 25332, 28425, 231900, 76648, 35139, 75845, 203332, 47410, 198504, 33542, 51824,
    8815, 214173, 131007, 228312, 9601, 206355, 21102, 181, 198526, 224152, 60022, 239400, 122386,
    290794, 285090, 116923, 100929, 83331, 91159, 1112, 39791, 52515, 52897, 123841, 26381, 76212,
    203427, 259149, 11255, 152180, 163838, 110996, 117102, 117161, 63285, 77618, 4957, 122154,
    4249, 54114, 87139, 66340, 220278, 269661, 212720, 205605, 257158, 255275, 84577, 281195,
    68172, 258481, 303313, 292407, 211755]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [32211, 25277, 47081, 20206, 109814, 198470, 322, 27381, 231900, 20357, 198526, 33542, 8735,
    8815, 39319, 75918, 228312, 211228, 120352, 29109, 50846, 26167, 29217, 85942, 74719, 59262,
    70239, 9206, 145371, 39791, 76134, 52897, 165691, 123841, 26381, 9605, 141273, 2027, 76212,
    72618, 290794, 285100, 240250, 110996, 172085, 32065, 3904, 212166, 219691, 4249, 147390,
    54114, 50310, 152668, 317888, 220278, 269661, 32639, 84577, 187683, 68172, 312039, 258481,
    303313, 260996]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [36316, 32211, 203132, 28300, 165454, 25277, 109760, 58978, 198470, 20214, 173472, 92362,
    123588, 47081, 129779, 27270, 20206, 70138, 322, 47125, 27467, 70407, 109814, 130960, 530,
    20357, 45751, 75918, 39319, 82769, 203225, 8735, 33542, 70239, 33484, 28446, 45710, 237444,
    8416, 25816, 457, 214112, 93071, 143057, 59262, 80259, 145429, 311441, 146025, 144616, 211228,
    31896, 36495, 60227, 26137, 206030, 156922, 217489, 232077, 28878, 165691, 60056, 196326,
    277671, 229253, 27758, 60945, 197084, 91430, 116301, 158476, 175593, 95248, 94598, 76134,
    128318, 104208, 110246, 198043, 152042, 206778, 116467, 30147, 33725, 30195, 194105, 306452,
    175461, 263803, 2669, 37603, 2883, 240463, 86611, 121807, 217686, 199414, 74719, 59165, 9206,
    45807, 9508, 163326, 74820, 102832, 8944, 52822, 1557, 21434, 120641, 204650, 9605, 141273,
    2027, 158164, 191070, 72618, 305204, 51347, 156762, 3494, 276716, 11171, 23088, 2444, 166653,
    281629, 63735, 229339, 158518, 169343, 224589, 97143, 204829, 252714, 158359, 194266, 117161,
    3849, 77560, 124919, 40266, 212166, 219691, 207342, 121766, 124973, 120612, 173525, 266451,
    55448, 122218, 147390, 50310, 152668, 300688, 209376, 170383, 300733, 245013, 42819, 298411,
    125950, 308770, 32639, 264323, 280955, 263518, 121017, 295118, 89226, 7177, 38166, 265905,
    89288, 218894, 209987, 260096, 241491, 7657, 190916, 198353, 324576, 258481, 174563, 84675,
    292388, 127236, 17879, 8067, 33149, 260996, 231668, 290628, 165143, 183186, 162279, 326599,
    18594, 279020, 284530, 19004, 221377, 268296, 45271, 81836, 174806, 162919, 273733]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39, 32251, 27246, 51661, 277661, 35165, 8197, 28489, 203175, 69922, 25469, 8169, 149, 104147,
    59034, 8815, 94356, 240925, 79634, 51749, 100210, 79239, 444, 261562, 80415, 36561, 76974,
    241870, 205981, 10935, 120421, 33267, 92464, 144452, 217201, 156840, 9872, 285291, 21749,
    137307, 47213, 9307, 120352, 249176, 71081, 85525, 154627, 9832, 10986, 40045, 53418, 71133,
    181685, 29005, 77534, 104588, 248144, 62016, 138652, 33849, 182191, 152654, 269324, 228360,
    194895, 194961, 315879, 217778, 67741, 123355, 243498, 18580, 115609]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [81880, 39, 79152, 27246, 32251, 51661, 28489, 277661, 35165, 69939, 76643, 27251, 240925,
    51749, 8169, 149, 104147, 92464, 10935, 25469, 92403, 77834, 53418, 129971, 246305, 80415,
    21293, 277689, 248144, 40545, 116178, 254079, 208235, 323837, 194961]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [81880, 27246, 59013, 35165, 8120, 32229, 59034, 51749, 203334, 50030, 79634, 100210, 8815,
    248229, 205981, 94356, 104147, 92464, 36561, 120352, 145371, 8309, 79618, 144452, 285291,
    10935, 21749, 80415, 240925, 85525, 197208, 26381, 241870, 33625, 196988, 80547, 151070,
    104588, 35708, 123140, 47406, 52415, 59687, 217205, 29109, 244420, 145338, 10986, 137307,
    131437, 62016, 169604, 112244, 239473, 219377, 144113, 206149, 97549, 71581, 116696, 269324,
    281899, 285500, 16259, 211510, 18580, 150393]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [81880, 79152, 51566, 76643, 8120, 277661, 27251, 49932, 59034, 8815, 51749, 25918, 206544,
    240925, 203334, 1669, 120352, 85525, 205981, 21749, 104588, 217205, 26381, 246305, 120421,
    123140, 47406, 59687, 75072, 36188, 33625, 118687, 39729, 151070, 26175, 131437, 172085,
    169604, 239473, 144113, 206149, 117383, 151682, 175404, 46452, 71581, 156522, 269324, 88160,
    281899, 6079, 112967, 125892, 194961, 320513, 293722, 213323]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [79152, 25277, 47073, 27251, 69898, 217014, 8154, 58957, 25469, 75797, 51568, 8197, 51599,
    115777, 25582, 76643, 91121, 79174, 181, 206544, 28446, 277661, 203188, 28423, 254, 115916,
    49932, 47125, 130960, 206326, 203162, 81948, 118607, 198539, 8471, 31888, 82271, 120421,
    228206, 70407, 25918, 457, 8452, 82769, 168652, 25848, 8749, 8634, 121708, 28704, 39358,
    85252, 154522, 165708, 32792, 190988, 123612, 198641, 294989, 204558, 70393, 1395, 26323,
    192762, 21359, 151781, 21434, 120641, 45807, 70762, 80259, 108887, 96034, 1057, 21259, 59579,
    145457, 171948, 104208, 1557, 39524, 109967, 45938, 847, 47354, 52611, 36495, 100604, 144998,
    76991, 165691, 71038, 128978, 9605, 70611, 27580, 163306, 203288, 9847, 145429, 92403, 9102,
    60227, 27410, 9832, 33994, 9863, 243883, 91199, 184944, 50911, 168738, 194188, 85425, 208102,
    110141, 253258, 277669, 165466, 116161, 93071, 166491, 276365, 276677, 26137, 217149, 178969,
    118687, 130388, 36188, 143057, 122401, 2274, 51347, 37282, 121462, 217272, 20912, 265518,
    144984, 189969, 208073, 3494, 2436, 173962, 116467, 251891, 53576, 232060, 30147, 248144,
    26637, 107586, 131437, 40545, 91529, 214184, 143615, 266630, 10073, 142876, 3218, 208141,
    217233, 224283, 198047, 197555, 151912, 204460, 11010, 172200, 11079, 257720, 52998, 61317,
    72618, 61950, 235030, 146892, 54510, 122368, 71904, 281629, 120520, 123635, 124083, 54605,
    34102, 62093, 166739, 235042, 12021, 296911, 86033, 299014, 131879, 248381, 259081, 256061,
    112429, 130001, 283239, 121799, 49069, 93537, 83147, 91229, 151237, 169227, 74913, 60941,
    165831, 4832, 39990, 221688, 218546, 166660, 168475, 108616, 116968, 157963, 135451, 175469,
    72747, 212997, 163642, 242152, 172546, 103290, 47786, 40266, 3894, 54003, 151603, 175789,
    152282, 13424, 4155, 50993, 62551, 235752, 221789, 32558, 147650, 219517, 120612, 199690,
    12627, 83827, 97599, 156522, 246305, 269375, 12983, 83383, 3094, 49991, 75198, 3164, 173509,
    167286, 185718, 172170, 75213, 83024, 21865, 157934, 63743, 129971, 219463, 54712, 95374,
    212612, 30302, 245129, 193825, 199233, 181010, 34202, 91631, 3811, 34246, 72092, 263803,
    221643, 263464, 224995, 83708, 22610, 48986, 152269, 54068, 54091, 22643, 168402, 152426,
    147178, 158678, 111716, 244032, 80002, 13985, 83821, 87043, 197601, 193747, 139055, 152603,
    12698, 154423, 105424, 294137, 179195, 29935, 12777, 158476, 141684, 104953, 120843, 217686,
    41822, 139082, 165558, 164026, 75020, 13107, 36993, 182150, 166768, 120746, 199282, 56007,
    40770, 219476, 194350, 132075, 108012, 223415, 124819, 163772, 120825, 147708, 51070, 37816,
    71638, 54187, 5162, 37160, 296920, 268779, 235769, 296965, 286431, 141795, 296507, 274300,
    322756, 164182, 174049, 218776, 30789, 64463, 5231, 208818, 87787, 14343, 159204, 327169,
    328385, 261824, 33039, 125276, 293079, 14533, 14545, 306709, 14568, 219899, 293104, 306798,
    98199, 238036, 293146, 152773, 237182, 248922, 186421, 98225, 159441, 322292, 290975, 106262,
    325242, 14932, 106284, 244911, 148221, 246531, 91905, 223217, 184877, 322061, 323837, 122672,
    160198, 212663, 245201, 205360, 197573, 310728, 220207, 66258, 205401, 267074, 197264, 209376,
    56308, 164555, 248963, 66405, 301147, 300733, 229800, 193292, 192010, 209417, 324755, 112967,
    209430, 300767, 170394, 299717, 43093, 280790, 298755, 259838, 194961, 204398, 274798, 56685,
    233497, 293334, 242903, 241753, 6655, 300811, 310499, 275779, 308174, 155634]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [323857, 245841, 195184, 94059, 286167, 245268, 148936, 262303, 226383, 6915, 240964, 117588,
    6974, 43870, 278526, 122824, 293406, 328405, 136145, 140592, 24568, 177416, 299435, 288815,
    182698, 197375, 123267, 73774, 161070, 170772, 321265, 318482, 134017, 73817, 216705, 76475,
    252962, 231776, 308262, 89224, 265921, 299442, 213217, 209963, 161478, 272039, 226887, 95087,
    95097, 226904, 278695, 289538, 257251, 7462, 47855, 190177, 213032, 183957, 177482, 210092,
    255245, 134347, 47887, 39059, 24582, 7657, 264636, 220888, 287254, 201817, 24691, 195739,
    238924, 44472, 201934, 236025, 221010, 68285, 297323, 149634, 261043, 327091, 44658, 307775,
    260294, 263571, 136566, 76532, 206939, 74082, 279922, 46815, 156026, 149914, 251349, 217849,
    292388, 127244, 190668, 279451, 267707, 127268, 251385, 106596, 58096, 252056, 306137, 312332,
    231668, 307323, 128795, 290628, 74150, 179980, 299534, 271158, 318353, 293761, 320782, 162279,
    178120, 162340, 183274, 69018, 296641, 121292, 270799, 150046, 321995, 322798, 247648, 288768,
    216800, 74244, 178365, 108424, 299621, 275618, 45248, 227748, 115511, 267890, 316798, 81836,
    204051, 19488, 210887, 309075, 178696, 171678, 69624, 180222, 121394, 228021, 216193, 270979,
    150631, 239341, 273871, 45621, 69820, 325151]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [204287, 28276, 25243, 20139, 31657, 58941, 8169, 51566, 81894, 32211, 69939, 20170, 198470,
    51661, 28489, 192681, 123588, 47153, 32251, 35165, 165454, 198457, 51443, 36459, 70264, 75918,
    230852, 109873, 82746, 224153, 109814, 74719, 91164, 76716, 20427, 51153, 70149, 79667,
    237444, 8735, 168693, 8551, 193240, 92370, 9327, 70001, 59092, 174825, 45751, 154570, 70689,
    230398, 36706, 32775, 116069, 128318, 110188, 20881, 272305, 118220, 21175, 85497, 102563,
    47148, 70465, 83018, 221598, 118316, 96018, 120501, 85125, 9206, 163326, 21293, 22163, 76945,
    75932, 131271, 189054, 40021, 23088, 151570, 172312, 248302, 117077, 119225, 48190, 151135,
    77368, 39675, 70876, 145073, 60301, 151333, 4829, 10891, 120458, 95527, 54463, 76271, 54517,
    229339, 232224, 2513, 80726, 111523, 122466, 122132, 37603, 63485, 124972, 63939, 232286,
    235558, 235587, 154174, 102174, 93260, 246019, 96808, 184541, 76134, 28901, 52563, 206713,
    185754, 263712, 156856, 61241, 248267, 2027, 304509, 13003, 310458, 222386, 71133, 239421,
    86227, 77526, 3577, 155241, 33725, 30195, 173865, 163523, 117093, 185902, 218488, 37483,
    30441, 62284, 3927, 105167, 166581, 78128, 83209, 77641, 56028, 257759, 253388, 281644,
    163727, 248746, 32981, 86611, 211936, 72294, 112604, 61800, 83327, 132195, 237127, 269165,
    254162, 109621, 324217, 87725, 194119, 14436, 242557, 252854, 148331, 56477, 265714, 318211,
    272739, 272764, 43536, 43589, 130141, 260582, 281350, 262345, 260061, 262381, 85074, 123304,
    255079, 247132, 318638, 244171, 57067, 279801, 140791, 205577, 57385, 187503, 44291, 195656,
    24662, 258429, 24730, 198353, 256388, 262624, 304851, 103819, 74214, 193141, 211782, 255814,
    312084, 281332, 212921, 239239, 127924]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [39, 8103, 92303, 20146, 149, 27246, 203147, 231191, 154047, 27461, 36517, 47213, 69922, 32872,
    8253, 79601, 82801, 224139, 79217, 45736, 25816, 59130, 82915, 26115, 84902, 218245, 94503,
    198699, 84869, 156840, 28614, 60885, 166195, 13023, 241003, 278023, 290521, 80900, 303769,
    158382, 257013, 278217, 130640]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [81880, 8103, 58978, 322, 118938, 20221, 27461, 69922, 51638, 33439, 108564, 25567, 91371,
    76731, 45736, 59130, 188284, 224139, 47213, 198709, 128242, 241003, 82915, 28614, 77156,
    144441, 204705, 207380, 30180, 128259, 13577, 20206, 8253, 8900, 94503, 100404, 84869, 20903,
    130346, 230993, 290521, 303769, 206131, 199314, 83304, 41516, 73390, 130640, 113098]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [81880, 39, 82183, 322, 92362, 58978, 203147, 231191, 32872, 69922, 59165, 32888, 27270, 188284,
    20877, 45736, 241814, 104592, 82915, 71081, 26115, 83678, 79217, 25816, 47213, 100404, 198699,
    84869, 154821, 287532, 128259, 303769, 78103, 186217, 278217, 316035]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [81880, 8120, 38696, 322, 71, 58978, 27270, 51638, 33439, 76731, 31759, 59165, 25567, 198709,
    82915, 28614, 91371, 79217, 59130, 77156, 144441, 204705, 166195, 119848, 240997, 128259,
    100404, 116242, 240137, 207380, 11716, 224326, 146924, 83565, 290521, 62123, 63257, 41516,
    98009, 252148]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [81880, 204287, 20139, 81894, 35168, 51566, 71, 32249, 20170, 20221, 20206, 35508, 58941, 47153,
    58978, 45690, 28489, 123588, 322, 51661, 85093, 35531, 165454, 35165, 198457, 92320, 33439,
    184430, 82746, 109814, 109873, 32439, 118938, 153985, 51153, 20877, 82793, 59155, 108564,
    193240, 174825, 31759, 91164, 76731, 138231, 70001, 95128, 198426, 128318, 51638, 237444,
    171806, 154570, 224153, 85125, 9325, 79343, 22163, 91371, 172312, 94168, 77368, 39675, 198709,
    21293, 70465, 77156, 241332, 70116, 9206, 60003, 116778, 144441, 40021, 75238, 152130, 79384,
    151570, 145889, 178976, 102597, 47723, 47630, 1340, 191006, 197014, 85693, 144072, 204705,
    119006, 224326, 146924, 10592, 123435, 194098, 204806, 32949, 185894, 34269, 206135, 107952,
    128450, 13534, 46440, 82331, 100404, 32775, 163326, 82915, 45920, 84869, 70689, 92487, 116069,
    28614, 145073, 224219, 52563, 206713, 91402, 77413, 263712, 151840, 40463, 86146, 221662,
    10891, 189054, 2027, 13003, 119848, 154887, 207380, 11716, 38983, 33725, 128259, 53075, 86302,
    83565, 22506, 117077, 240821, 2653, 131826, 218488, 30441, 62284, 21958, 3927, 124415, 245480,
    83717, 244756, 254079, 56028, 22669, 199314, 97401, 172581, 86611, 283549, 21631, 23645,
    41788, 48176, 232272, 184531, 41516, 97771, 98009, 169723, 87725, 310678, 304972, 23964,
    169986, 300745, 311023, 113098, 320515, 318619, 294194, 43536, 314867, 130141, 106620, 308407,
    221151, 282321, 193141, 50673, 243699, 192505, 210860]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [8103, 8169, 69949, 28304, 25243, 192681, 198470, 31657, 75918, 59092, 30180, 49451, 20427,
    120507, 74719, 45736, 21232, 80279, 241944, 241003, 69922, 8253, 47213, 77047, 221598, 96018,
    130346, 230993, 30195, 78128, 13577, 61800, 109621, 73390, 130640, 133441, 251444, 248543]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [8103, 8169, 69949, 28304, 25243, 104603, 166037, 38889, 49451, 20427, 145344, 271065, 36357,
    21232, 80279, 52232, 241944, 13577, 61800, 8253, 29084, 32323, 207908, 8872, 110283, 198632,
    168281, 77047, 288241, 301031, 271202, 130346, 206738, 120490, 230993, 30195, 199543, 216438,
    12367, 62682, 266757, 199666, 109621, 301094, 125239, 130640, 42794, 294776, 251444, 90625,
    123397, 243787, 185490, 202988]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [8169, 69939, 38696, 192681, 31657, 75918, 25243, 219200, 8120, 59092, 49451, 20427, 206336,
    221598, 96018, 120501, 82010, 74719, 145344, 240997, 224338, 61800, 8253, 20654, 4829, 120490,
    230993, 30195, 248302, 163608, 199666, 13577, 109621, 251444, 185490]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [8103, 38696, 35857, 69949, 28304, 45714, 104603, 38889, 118300, 70328, 185608, 59814, 206336,
    271065, 52180, 80279, 13577, 96832, 74617, 32323, 20654, 8872, 110283, 198632, 168281, 35895,
    26390, 271202, 156725, 55747, 240997, 230993, 232135, 199543, 163608, 3638, 62682, 199666,
    109621, 125239, 272546, 42794, 294776, 251444, 247465, 123397, 243787, 185490, 202988]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [81880, 20139, 38696, 8120, 198470, 31657, 123588, 92362, 165454, 51566, 35508, 58978, 109760,
    58941, 85099, 20206, 27270, 322, 70138, 79217, 51443, 415, 59092, 75918, 198554, 74719,
    217489, 109814, 108767, 70149, 59165, 231191, 59262, 20759, 193240, 51638, 51814, 214112,
    91164, 115892, 20877, 237444, 52439, 120501, 33542, 39675, 20881, 60453, 121485, 136764,
    172312, 240412, 1495, 287163, 109357, 224326, 224338, 20357, 27401, 52822, 70465, 137926,
    221598, 52563, 118316, 48431, 237513, 276504, 240997, 45870, 175800, 124973, 100404, 94598,
    47630, 128318, 107556, 95198, 95506, 29474, 10891, 141273, 2027, 13003, 38979, 229339, 108919,
    62123, 303761, 111523, 63257, 122157, 107952, 48190, 154174, 306287, 208235, 45751, 203225,
    9206, 999, 59824, 163326, 223828, 20836, 151072, 76945, 28878, 116242, 154821, 145073, 20930,
    137152, 155094, 185754, 72468, 156856, 60878, 168920, 157723, 248267, 84930, 240137, 53193,
    33725, 30195, 10592, 232382, 163838, 30335, 119209, 213362, 2639, 2653, 131834, 249885, 55100,
    122466, 124415, 55182, 214451, 205807, 37603, 141646, 193511, 97401, 91686, 62706, 175404,
    263166, 61800, 37104, 175593, 95377, 73035, 64029, 97771, 320448, 109621, 87661, 252149,
    231038, 327500, 246402, 310678, 320827, 64628, 87829, 237204, 176427, 209104, 98672, 148331,
    204235, 225785, 154240, 98799, 306856, 88229, 66124, 170383, 261167, 141946, 6079, 306986,
    311023, 286250, 297080, 311808, 43536, 327903, 263518, 164689, 196728, 316035, 310513, 127385,
    171483, 211782, 90682, 276243, 78871, 136939, 281332, 99668, 45271, 298566, 178605, 174806]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [36316, 204287, 28276, 81894, 69939, 51661, 28489, 192681, 8169, 32251, 203147, 25243, 174825,
    51153, 35165, 70001, 36459, 8900, 190607, 198457, 198699, 96018, 151570, 137275, 111845, 8551,
    71081, 80557, 136292, 310458, 11717, 78103, 86611, 193141, 212921]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [204287, 69939, 81894, 28489, 192681, 8169, 47153, 51661, 33439, 20170, 198457, 35165, 70001,
    36459, 45714, 184919, 35168, 174825, 193978, 51153, 82746, 31759, 95128, 41634, 8551, 198709,
    28614, 144441, 21030, 190607, 109873, 76731, 8900, 45920, 1669, 110188, 77156, 128259, 237521,
    157859, 224153, 60003, 123140, 70876, 21293, 183665, 287532, 91371, 206713, 22985, 204705,
    189054, 119848, 136292, 207380, 241929, 152130, 151570, 53848, 34269, 86999, 213606, 83304,
    41516, 132195, 98009, 14250, 267152, 294194, 130141, 180007, 193141, 248543]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [36316, 28276, 20214, 203147, 28300, 192681, 25243, 51768, 45714, 184919, 51153, 50758, 230852,
    174825, 47406, 217201, 123140, 183665, 144441, 119848, 237521, 1669, 33625, 111845, 109873,
    120352, 203334, 39860, 1695, 165799, 26381, 110070, 110085, 154584, 146825, 80631, 299151,
    163621, 83632, 144113, 206149, 206657, 83304, 55448, 55514, 117440, 13730, 112713, 186643,
    297058, 165143, 308063, 284707, 193141, 156101, 328416, 275860]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [36316, 81894, 25761, 8169, 28300, 35857, 45714, 51153, 59814, 47406, 193978, 82746, 641,
    184919, 144441, 35168, 36459, 8900, 9939, 123140, 198709, 20401, 9034, 45920, 128259, 237521,
    190607, 8551, 174825, 183665, 143736, 26381, 21030, 277691, 110070, 102620, 33625, 119848,
    77960, 120352, 203334, 52375, 1669, 1695, 52897, 81952, 231282, 146825, 207380, 152130,
    157859, 163621, 124320, 83632, 100869, 144113, 206149, 169644, 83304, 97689, 112713, 267152,
    126429, 284707, 90648, 243787, 180190]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [81880, 204287, 38696, 35168, 8120, 20170, 51566, 35857, 20206, 123588, 322, 35165, 28489,
    92320, 35531, 58986, 74617, 217039, 33439, 45714, 184430, 74719, 109873, 59165, 109760, 82746,
    31759, 95128, 20654, 36459, 198554, 621, 231921, 20401, 20877, 153985, 168678, 70001, 76731,
    85125, 52375, 52074, 193978, 20784, 110306, 51638, 115892, 193240, 59814, 123776, 174825,
    9710, 51153, 198709, 128318, 1669, 70465, 52180, 94168, 120352, 70876, 206336, 59687, 21293,
    183665, 257622, 70926, 35895, 38889, 224219, 116153, 26412, 41634, 70116, 8551, 9206, 60003,
    27405, 39687, 22163, 144441, 118617, 218254, 271507, 152130, 157859, 145889, 83304, 32773,
    45920, 47723, 84869, 27733, 28878, 116242, 28614, 143736, 137926, 213098, 61165, 167154,
    46013, 263712, 22983, 29491, 198828, 175258, 40021, 248253, 119006, 237521, 190607, 10592,
    151570, 224338, 185096, 152173, 108919, 163608, 112230, 62179, 53848, 119209, 213362, 100869,
    12107, 3638, 32949, 224638, 131826, 21958, 122629, 86999, 107952, 13534, 62682, 266757,
    283549, 48176, 96832, 48707, 100404, 1695, 77122, 52822, 145653, 21030, 157723, 190572,
    197084, 119848, 151994, 193683, 237513, 38979, 146924, 128259, 75434, 122533, 246378, 11340,
    13092, 100771, 86412, 53726, 124320, 117056, 83624, 185894, 158302, 172099, 278138, 34307,
    91676, 30441, 192876, 2714, 217180, 117197, 155038, 41395, 55184, 189062, 111604, 241973,
    199304, 13414, 56018, 199314, 82036, 172581, 266746, 199666, 175404, 23645, 232272, 213621,
    12727, 33963, 185982, 218618, 109621, 98009, 252148, 231038, 14277, 240618, 166859, 181121,
    313956, 64818, 276592, 258901, 309485, 228456, 320255, 191808, 65547, 283605, 276322, 233151,
    98799, 278308, 279540, 212199, 133192, 172925, 66124, 319096, 212394, 265690, 267152, 238284,
    306986, 294194, 143328, 246904, 241531, 324168, 316359, 121389, 243787, 192505, 202988,
    127886, 99842, 180190]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [20139, 81894, 8169, 58941, 85099, 27270, 35508, 71, 75918, 108767, 51661, 109814, 108564,
    221598, 165454, 82793, 32439, 116778, 79343, 77156, 172312, 237444, 20759, 123140, 9325,
    59262, 224153, 39675, 163326, 21367, 47630, 52897, 145073, 52563, 72428, 144072, 166195,
    33725, 30195, 123435, 83565, 194098, 117077, 214451, 91686, 86611, 263166, 259318, 61800,
    310678, 23964, 225785, 43536, 327903, 193141, 78871]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [81894, 69949, 71, 20221, 58941, 70032, 70328, 190556, 271065, 51661, 116778, 79343, 109814,
    108564, 77156, 165454, 9325, 777, 9724, 224503, 237444, 185608, 77368, 145073, 75138, 144072,
    152124, 240821, 75036, 25823, 178976, 224153, 33292, 46187, 1340, 26390, 52563, 91402, 77413,
    3193, 204656, 55747, 79384, 21920, 123435, 83565, 224476, 117077, 208570, 179024, 97401,
    86611, 82331, 310678, 317041, 321310, 197134, 200371, 23964, 264243, 294776, 308407, 247465,
    50673, 307636, 123397, 279024, 210860]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [20139, 31657, 58941, 27270, 75918, 165454, 70138, 92305, 217489, 70328, 70054, 59262, 231191,
    108767, 184919, 109814, 1340, 172312, 123140, 52897, 9382, 135950, 80639, 221733, 45751,
    33542, 20759, 9939, 163326, 203351, 47630, 29109, 145077, 33625, 52563, 228277, 75138, 185746,
    144072, 3394, 33725, 30195, 21920, 224477, 182165, 224660, 55182, 214451, 206657, 179024,
    91686, 62666, 263166, 61800, 139141, 236811, 35752, 87829, 314511, 274581, 154240, 247465,
    289726, 78871, 307636]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [20221, 71, 70032, 20637, 70328, 203148, 219, 20497, 47392, 116778, 51740, 59262, 108564,
    184919, 777, 246007, 1340, 145077, 110155, 27478, 272305, 70054, 47212, 71214, 145962, 75138,
    144074, 55747, 152124, 240821, 47691, 25823, 33292, 46187, 203351, 29109, 33625, 228277, 3193,
    211327, 204656, 21920, 123435, 194098, 224477, 2518, 2653, 155009, 280489, 208570, 121766,
    179024, 62666, 82331, 164035, 139141, 35752, 125172, 317041, 321310, 200371, 87829, 274581,
    108335, 264243, 247465, 289726, 279024]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [81880, 25277, 28300, 8120, 69898, 217014, 59013, 203147, 198470, 79174, 192673, 198506, 51768,
    79219, 109814, 76716, 92305, 20466, 20639, 217039, 206545, 207899, 203166, 20543, 217489,
    141212, 94442, 91175, 115931, 240404, 36636, 70054, 51922, 100272, 244415, 150844, 59262,
    8815, 59464, 193242, 153987, 85197, 175183, 231929, 163136, 95874, 198554, 217058, 237445,
    70176, 25816, 203225, 33542, 115892, 100604, 29109, 123140, 59824, 60368, 230399, 95997,
    171948, 8432, 32775, 1112, 60022, 94598, 85525, 228312, 59640, 28694, 28638, 196988, 137048,
    21418, 9330, 77034, 77148, 84883, 204650, 52535, 221547, 26115, 277671, 33625, 205981, 59853,
    48417, 21102, 8454, 217201, 27590, 85630, 52301, 241833, 9800, 25440, 48495, 9508, 198803,
    145688, 197208, 60453, 194205, 198641, 52920, 1896, 28878, 52822, 1557, 120641, 26381, 245991,
    52415, 59687, 116809, 77122, 1495, 1187, 75072, 102408, 168823, 52897, 54266, 2072, 131437,
    38997, 245429, 10986, 2055, 110571, 157773, 116861, 154684, 33725, 30195, 10594, 35708,
    237602, 46101, 54617, 163523, 1695, 1368, 279293, 60726, 61882, 39958, 199146, 60941, 75213,
    21749, 110470, 198043, 118587, 221688, 60987, 211327, 104588, 146901, 180277, 206784, 204184,
    95270, 77397, 60747, 75198, 167286, 29469, 217224, 84930, 175262, 10096, 100642, 11669,
    198438, 224443, 265381, 185786, 216421, 124659, 163457, 231307, 30359, 80689, 248312, 230498,
    3904, 49627, 302793, 199282, 13371, 62706, 83811, 34357, 283239, 175396, 158112, 169135,
    168866, 147286, 112522, 122199, 83327, 224264, 214184, 72386, 143611, 10294, 71257, 138491,
    137216, 145763, 26156, 163838, 26746, 71994, 61611, 136993, 110996, 172085, 129433, 29747,
    245129, 120730, 72038, 2479, 144641, 119184, 41291, 61618, 217548, 97143, 86923, 48887, 3679,
    199643, 55938, 240820, 3853, 72799, 124742, 86559, 30428, 138943, 163928, 112329, 124919,
    144113, 2714, 263464, 224662, 63285, 183737, 206149, 280489, 214486, 51375, 111056, 219114,
    103404, 55389, 158608, 179310, 131677, 175789, 131693, 79438, 205799, 72877, 294579, 213706,
    299859, 30552, 22789, 147650, 111845, 169119, 121807, 154134, 96682, 266450, 80027, 152547,
    48176, 71581, 305076, 172125, 13570, 256298, 265288, 74991, 141653, 13584, 76065, 141666,
    206700, 218258, 323972, 37160, 185697, 71735, 112102, 23451, 2492, 169604, 230492, 303769,
    41658, 199592, 204829, 3704, 102418, 76281, 13320, 199091, 49020, 236163, 302878, 97413,
    138778, 225063, 240463, 26961, 97597, 232272, 86690, 219701, 105386, 185523, 249610, 152597,
    87085, 12725, 188382, 185982, 116696, 232309, 120813, 4485, 224980, 287551, 152668, 63670,
    208421, 199414, 199434, 165556, 188409, 320749, 304323, 14102, 83996, 256648, 325152, 237874,
    280520, 14176, 320448, 279325, 186228, 216490, 273514, 328131, 219818, 312388, 246402, 245654,
    49143, 249985, 105790, 87718, 316527, 257799, 186331, 281696, 132374, 64892, 261931, 5418,
    206843, 166933, 176207, 254296, 283605, 14960, 304972, 308606, 169918, 254449, 257961, 155512,
    301302, 87911, 179549, 326288, 200653, 322061, 321574, 56153, 112771, 112812, 66124, 88248,
    190810, 15414, 328433, 310485, 285226, 246704, 240862, 194862, 240705, 278349, 294902, 113006,
    220265, 88470, 194869, 165956, 170394, 297857, 264244, 279636, 66516, 113061, 298131, 291083,
    284918, 274777, 125892, 125911, 6390, 317164, 200964, 226297, 6655, 302390, 291102, 36273,
    209571, 229902, 189439, 311822, 260645, 288669, 314369, 197294, 233587, 179706]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [266323, 187171, 88673, 143328, 327903, 317405, 276929, 311116, 297139, 324311, 295358, 226383,
    308203, 274171, 264517, 252909, 121017, 32651, 155768, 190891, 284423, 144901, 137858, 58088,
    298795, 192369, 231668, 313886, 162005, 213245, 128782, 195942, 294799, 297399, 31434, 197865,
    99078, 320669, 179961, 173308, 251426, 179980, 298279, 162230, 272070, 68841, 31518, 18473,
    324024, 189111, 271883, 99338, 18594, 318389, 171565, 193141, 156101, 211782, 99401, 90682,
    58566, 292831, 181635, 78871, 149974, 239109, 221276, 121318, 196073, 222112, 322798, 117994,
    162581, 275860, 107036, 322329, 221377, 268296, 239195, 45271, 19245, 115532, 288828, 49379,
    99799, 327354, 305926, 156160, 248078, 150200, 294463, 213907, 19488, 19535, 296469, 99824,
    74333, 309885, 303475, 309090, 90967, 19648, 306211, 313295, 273360, 188919, 310434, 31620,
    156276, 228057, 150622, 156324, 58800, 128142, 295141, 308127, 211112, 20026, 228139, 327456]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [36316, 203132, 28276, 25243, 58941, 25332, 123588, 58992, 109760, 20206, 94356, 32229, 92362,
    8169, 70220, 8154, 20214, 58953, 100210, 32872, 192662, 59034, 25472, 8309, 102557, 51778,
    27270, 544, 142811, 288618, 25928, 206574, 107456, 457, 51638, 198526, 39368, 70138, 228192,
    79239, 241814, 109873, 75845, 190988, 70149, 198699, 151228, 228277, 131007, 189842, 21507,
    29099, 52354, 203332, 77809, 85375, 165799, 123841, 241870, 21581, 27758, 8416, 77116, 82269,
    192754, 85550, 60196, 240481, 259516, 92388, 224152, 1039, 213353, 163326, 145371, 52845,
    116048, 211203, 130485, 110216, 145338, 109357, 22265, 60945, 26179, 194406, 310022, 46088,
    37338, 85942, 240250, 20877, 104592, 50030, 116237, 208102, 154359, 151202, 8970, 116242,
    9013, 60227, 277427, 27786, 118348, 38983, 53595, 108846, 154399, 96987, 37352, 179153,
    266303, 76314, 97530, 174952, 62832, 246305, 47392, 222679, 109969, 10935, 128325, 244588,
    72591, 166169, 281629, 276504, 120501, 107596, 288797, 32031, 136784, 169343, 12044, 93662,
    83655, 97202, 219377, 252714, 122451, 199250, 63311, 182288, 40752, 131523, 279458, 147139,
    61711, 4976, 4249, 72965, 120768, 199358, 97549, 62786, 237021, 96765, 232184, 174013, 49098,
    56053, 55661, 122660, 112059, 218335, 308719, 192029, 298756, 66755, 259905, 288687, 160570,
    309324, 88725, 317950, 320188, 223050, 284661, 31153, 82600, 240965, 161992, 134827, 219062,
    308063, 90568, 31500, 305829, 309368, 244322, 312844, 81836, 317327, 180162, 258662, 150403,
    190466, 228021, 273404]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [39, 184047, 25366, 228186, 198457, 150910, 76648, 35139, 48376, 444, 240925, 71081, 52881,
    207960, 276056, 306263, 10188, 357, 33267, 27372, 999, 145636, 102357, 145397, 285291, 11690,
    146763, 10642, 10680, 55906, 271292, 13821, 276368, 2695, 55137, 131937, 51021, 40876, 83331,
    269375, 37104, 88348, 119367, 186902, 120926]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [31657, 25366, 228186, 150910, 92991, 222334, 293026, 137989, 32691, 248229, 120352, 444, 10392,
    10642, 230852, 28342, 20357, 999, 39524, 52424, 253258, 80547, 29217, 357, 39675, 244420,
    26137, 241328, 285291, 55906, 276368, 175800, 46452, 269375, 37104, 12777, 121830, 54114,
    271330, 281899, 119367, 186898, 120926, 27168]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [74515, 228186, 32691, 76648, 76683, 35866, 48376, 95147, 240470, 1047, 10642, 39524, 207960,
    80547, 95287, 146073, 217273, 306263, 10188, 27824, 48034, 102357, 145397, 218206, 26137,
    146763, 61915, 29622, 10680, 55906, 271292, 185197, 287114, 2695, 3995, 131937, 40876, 173531,
    46452, 29908, 83331, 287766, 88348, 42702, 291046, 119367, 186902, 240747, 120926, 39045,
    292657, 135008]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [31657, 74515, 32691, 47131, 48376, 92991, 137989, 75918, 120352, 51755, 20357, 248229, 1047,
    52510, 120275, 39524, 52424, 122321, 253262, 207960, 95287, 146073, 175800, 260542, 26137,
    146763, 208037, 29622, 172291, 10680, 2695, 3995, 40876, 308738, 186902, 120926, 245270,
    272196, 19775]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [36316, 203132, 25243, 27251, 31657, 58941, 123588, 25761, 58978, 165454, 109760, 20206, 92362,
    32691, 277653, 32229, 92991, 8154, 58953, 59034, 8309, 32872, 20214, 248229, 79634, 47131,
    322, 25928, 70138, 75918, 51638, 20357, 27270, 415, 8416, 45751, 203334, 116048, 253258,
    311441, 221710, 109873, 457, 50758, 192754, 163326, 74820, 52439, 93071, 39729, 154584, 46088,
    10220, 59165, 120352, 151072, 1669, 110216, 60227, 110246, 241870, 109357, 38983, 281629,
    166675, 107596, 196931, 20877, 47406, 70754, 1646, 76945, 9013, 26137, 60945, 197084, 40045,
    257720, 53628, 29622, 240250, 180963, 175800, 260542, 124973, 116242, 144443, 2027, 11717,
    276504, 120501, 194446, 131637, 83632, 239473, 97202, 252714, 122451, 103309, 208556, 46147,
    23488, 27882, 37603, 236189, 5051, 117397, 120782, 169644, 156715, 40960, 248393, 306287,
    158476, 122218, 104955, 207202, 63643, 63985, 182249, 122051, 88160, 283669, 88229, 273594,
    170383, 300733, 141946, 94317, 298411, 43165, 43212, 207038, 326409, 292048, 252893, 223050,
    309922, 82600, 161992, 90568, 213323, 284161, 45224, 49333, 275618, 81836, 190466, 294333,
    273733]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [28276, 58992, 192662, 94356, 59092, 70220, 28342, 70070, 150910, 206574, 102557, 230852, 70407,
    75845, 51824, 241814, 39368, 198699, 59143, 228277, 75251, 74719, 8519, 107456, 198526, 444,
    52354, 144452, 137989, 21044, 285291, 72591, 194406, 85745, 137307, 246305, 37104, 228192,
    82269, 29099, 9206, 145371, 76974, 130485, 123841, 60196, 145338, 52563, 141273, 244588,
    259516, 27786, 83655, 173525, 147240, 97549, 174952, 62832, 269375, 62854, 56053, 285500,
    317950, 211510, 308063, 244322, 320705, 263051, 273404]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [47081, 28276, 79152, 76643, 59092, 51566, 94356, 28342, 51730, 59143, 49932, 230853, 70407,
    198699, 31888, 241814, 137989, 27410, 102634, 8519, 25918, 39860, 94182, 74754, 141273, 75251,
    120612, 37104, 228192, 70149, 198526, 9206, 80259, 165708, 178969, 244588, 259516, 224246,
    63743, 229339, 194105, 137315, 144513, 72747, 206657, 246305, 269375, 62852, 209376, 56308,
    298755, 321791, 308063, 178365, 99668, 45248]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [74515, 28276, 192662, 51778, 70220, 51755, 94356, 48376, 51730, 206574, 39368, 102557, 241814,
    75845, 51824, 36642, 122321, 27408, 198526, 20439, 222679, 240807, 137989, 178973, 95287,
    259516, 72591, 10680, 228192, 82269, 29099, 92388, 145397, 218177, 130485, 123841, 60196,
    145338, 228277, 244588, 194406, 100809, 72704, 137315, 144513, 2695, 192885, 40876, 86612,
    155327, 174952, 145889, 246305, 56053, 120926, 317950, 307076, 284661, 308063, 178379, 244322,
    19775]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [74515, 28276, 35857, 76643, 20561, 51730, 51755, 20401, 49932, 25918, 115916, 75845, 51824,
    70407, 20497, 50914, 27408, 102628, 95287, 74719, 92351, 198526, 108564, 184919, 48454, 91327,
    39860, 9167, 137989, 50196, 75249, 72591, 104645, 10680, 228206, 31888, 145397, 240807,
    180622, 123841, 60196, 27478, 228277, 184944, 92830, 141273, 224428, 94211, 172291, 26771,
    100809, 144513, 83624, 40878, 193499, 145889, 246305, 56053, 259659, 307084, 178379, 244322,
    45305, 193223]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [28272, 25243, 74515, 58933, 25259, 203132, 25332, 32229, 76683, 8169, 58953, 94356, 59034,
    92354, 27270, 70220, 255, 84, 28383, 51778, 8263, 51755, 32872, 48376, 102557, 8309, 28666,
    74686, 75918, 142811, 123741, 8564, 217558, 288618, 8416, 95901, 222348, 241814, 25928,
    122321, 9013, 25650, 198526, 36448, 108767, 59284, 240470, 39368, 151228, 74717, 82269,
    120275, 116136, 52510, 36390, 1047, 102357, 163175, 203332, 85375, 52343, 22180, 123841,
    95921, 178973, 20802, 457, 51824, 52845, 154359, 70942, 116048, 151200, 52759, 211203, 76974,
    253262, 207326, 120665, 85942, 75845, 224152, 52375, 77809, 109969, 217122, 60147, 104519,
    130485, 95210, 240481, 22265, 194406, 240250, 39524, 1039, 116237, 145397, 1646, 52513,
    151072, 21434, 52439, 110216, 213551, 36589, 228277, 146763, 26179, 72591, 146073, 27786,
    208037, 110426, 172289, 120103, 13068, 155327, 62832, 1012, 47392, 35259, 92804, 222687, 1669,
    36642, 107556, 221570, 46224, 33652, 60196, 173509, 189880, 128325, 60945, 118348, 217273,
    27824, 54558, 29622, 107586, 288797, 96987, 13108, 138417, 12044, 30302, 116649, 248830,
    40753, 269057, 4976, 237701, 260542, 248752, 11556, 29099, 95248, 48468, 8970, 240815, 151781,
    39509, 95956, 77155, 145338, 77432, 92751, 163802, 244588, 75286, 61915, 257430, 120501,
    49608, 306263, 10680, 154399, 41266, 136784, 204782, 37354, 254026, 214350, 93662, 131637,
    32945, 3683, 86501, 13844, 62259, 77560, 102965, 96491, 40251, 199250, 3894, 86990, 77585,
    3995, 182288, 97352, 13396, 83225, 13424, 279459, 131937, 61650, 147149, 96611, 4249, 40876,
    72965, 111788, 266746, 86612, 266757, 260792, 248393, 173531, 246388, 211956, 241985, 96765,
    232184, 49648, 56053, 63643, 208625, 55661, 317840, 278205, 103563, 323789, 320898, 101834,
    105793, 188557, 169823, 164233, 293172, 184679, 198145, 42496, 200623, 15074, 218335, 287766,
    242677, 308738, 231419, 125866, 240747, 50410, 295727, 120926, 215279, 321245, 312958, 295796,
    88725, 317950, 295373, 18033, 196757, 90373, 101900, 219062, 212844, 319290, 171437, 90569,
    31500, 309368, 326883, 101350, 300394, 244322, 35023, 311285, 101495, 239867, 258662, 214023,
    150403, 115586, 228017, 19900, 100196, 203106, 75760]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [36316, 20206, 35866, 123588, 76648, 109760, 8154, 100210, 228192, 206574, 70138, 70149, 20214,
    102380, 190988, 213353, 189842, 10188, 79327, 79239, 52354, 208102, 32400, 60227, 271292,
    13868, 12152, 72894, 93771, 46452, 62786, 237021, 29908, 94317, 192029, 259905, 223050,
    135008, 190466, 273404]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [36316, 20206, 123588, 109760, 32691, 76648, 51730, 92991, 52424, 70138, 47131, 228192, 35231,
    20214, 20357, 120352, 10188, 214113, 20497, 190988, 104592, 52354, 3094, 46181, 144443, 60227,
    194212, 93071, 75279, 62786, 29908, 308719, 94317, 223050]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [8093]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [8093]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [36316, 25243, 74515, 31657, 25259, 25761, 123588, 109760, 58978, 165454, 32229, 32691, 168022,
    92991, 211143, 51755, 58953, 48376, 8309, 32872, 47131, 255, 51730, 75918, 115916, 20561,
    74686, 79634, 28383, 248229, 70138, 206988, 322, 211203, 31888, 20497, 228206, 35231, 52424,
    8564, 52510, 75845, 20439, 52239, 120490, 10220, 85942, 92351, 120352, 203334, 74820, 116048,
    52759, 52343, 59937, 311441, 221710, 172291, 116912, 214113, 59155, 198526, 8471, 36448,
    51824, 180622, 168117, 93071, 109357, 104645, 166675, 171910, 74717, 33292, 47392, 52375,
    39860, 151072, 9167, 1669, 130485, 211910, 52439, 276679, 116175, 36530, 74838, 178973, 50196,
    196931, 39524, 46181, 91327, 70813, 145397, 8970, 1646, 52513, 25969, 122321, 9013, 60196,
    26137, 217149, 72591, 111246, 124627, 29622, 10680, 123970, 95374, 144513, 217180, 4131,
    112046, 154359, 183665, 91497, 116364, 144443, 123841, 27478, 27786, 199160, 198059, 54639,
    147551, 154399, 86344, 216341, 26771, 100809, 138417, 182116, 72704, 131637, 83624, 37458,
    117181, 224643, 276751, 86990, 248830, 208556, 93730, 87277, 77585, 27882, 97352, 40753,
    62568, 236189, 82641, 308154, 117397, 40956, 246141, 260542, 266757, 11492, 260792, 248393,
    173531, 145889, 232184, 241265, 158476, 192902, 122641, 147708, 207202, 87119, 102184, 56053,
    63641, 83931, 146681, 146697, 182249, 313866, 186643, 279582, 88229, 303695, 308719, 94317,
    43170, 325249, 141991, 32173, 317950, 223050, 309922, 307084, 282068, 250903, 17989, 212844,
    167757, 270624, 171429, 285927, 183173, 293770, 127449, 323696, 18808, 45085, 263003, 202765,
    162620, 210738, 178383, 107014, 244322, 101495, 45239, 45305, 192507, 19454, 253226, 228017,
    45493, 150731, 298902]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [28272, 27251, 203132, 92362, 70220, 20206, 59034, 241814, 25928, 51638, 102557, 49932, 39368,
    94356, 20357, 36642, 27270, 457, 50758, 70942, 91199, 154584, 53628, 175800, 25582, 25650,
    222679, 218177, 116242, 60227, 145338, 180812, 60945, 244588, 217273, 46088, 269309, 192885,
    96544, 49648, 138888, 320877, 295727, 120926, 254920, 101900]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [27251, 203132, 76643, 35857, 92362, 253515, 20206, 49932, 25928, 108564, 51155, 51876, 8416,
    50758, 20401, 20877, 109832, 20357, 457, 184919, 52476, 48454, 85633, 53628, 23196, 27270,
    48468, 75062, 218177, 143736, 168758, 102620, 91199, 180812, 36668, 75249, 118325, 219476,
    259628, 193499, 175800, 259659, 325455, 318028, 126014, 120926, 148528, 326409, 126407,
    101900, 99230, 213323, 69757]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [8093]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [35857, 76643, 253515, 49932, 70071, 51155, 70264, 51876, 108564, 131047, 213551, 8416, 109832,
    116136, 91355, 23238, 20357, 184919, 47212, 21359, 48454, 48468, 70942, 60436, 165466, 91199,
    85633, 217273, 108887, 75062, 218177, 143740, 144333, 102620, 9489, 244589, 75249, 118325,
    23107, 144210, 192885, 55137, 40715, 219476, 259628, 40833, 168178, 72965, 175800, 259659,
    325455, 320877, 318028, 126014, 295725, 120926, 325502, 129216, 103753, 223334, 99230, 230629,
    251619, 35073]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [36316, 31657, 28300, 8120, 20146, 49438, 165454, 25761, 76643, 8238, 277653, 51730, 49932,
    47131, 75918, 70264, 143018, 27381, 150791, 28423, 230853, 32691, 20262, 141208, 51922, 92351,
    423, 20357, 31888, 115923, 109832, 94442, 198526, 85252, 20663, 59464, 33542, 184919, 150844,
    33474, 31817, 8859, 121988, 85309, 74727, 142186, 530, 36506, 51876, 214113, 91164, 59165,
    59262, 8416, 1368, 52897, 151124, 120352, 9508, 84903, 123833, 1896, 8564, 33292, 198655,
    71214, 1340, 198684, 128318, 183665, 143736, 26412, 116038, 9822, 50914, 144441, 80809, 26381,
    27478, 277669, 296834, 33994, 205896, 243883, 91199, 29123, 166491, 20930, 48431, 228206,
    75062, 52510, 1669, 217149, 118617, 36668, 81940, 8471, 59824, 91355, 116364, 33577, 102620,
    311441, 32773, 171948, 9100, 76945, 28878, 154821, 52822, 33625, 21359, 52375, 1695, 36495,
    151789, 1658, 39860, 85355, 116316, 120639, 29109, 85793, 146825, 174849, 37282, 10220,
    141273, 2027, 221690, 77960, 158170, 85777, 248253, 138331, 152130, 108847, 166675, 10680,
    208169, 26713, 59687, 100604, 224428, 85633, 50196, 197553, 119848, 246057, 244814, 61074,
    280334, 157801, 47449, 248594, 38979, 94211, 111246, 237521, 237612, 172291, 11255, 70926,
    230721, 79874, 222705, 30099, 28982, 156762, 261644, 118278, 129865, 110814, 29034, 21908,
    253985, 109582, 196931, 137315, 37020, 34277, 93503, 2714, 224660, 158387, 87277, 27882,
    203603, 145025, 63915, 131733, 74977, 55440, 269375, 257284, 122218, 104955, 22103, 54143,
    54222, 112690, 5162, 83383, 50954, 95523, 77228, 71324, 26205, 304942, 10115, 182084, 137096,
    152107, 63743, 100809, 100683, 29738, 23451, 141548, 30335, 54883, 41306, 83624, 184855,
    314197, 197220, 182051, 199615, 97223, 199623, 158302, 54983, 249885, 100928, 185923, 278138,
    62284, 230712, 102983, 155009, 144113, 244029, 230498, 3918, 217180, 117197, 124415, 206149,
    143846, 259081, 214372, 263436, 4957, 37070, 107895, 40770, 219476, 121529, 55430, 105241,
    256057, 278146, 131522, 121766, 236163, 206657, 236189, 193499, 179024, 117397, 61730, 237566,
    175373, 266746, 34359, 26961, 128469, 139028, 199722, 112648, 96832, 199740, 246305, 206679,
    306279, 241265, 49098, 49106, 73034, 112659, 51086, 175769, 62954, 146624, 4683, 199412,
    112713, 259164, 4738, 47759, 288981, 63096, 61611, 34102, 205087, 108919, 144210, 37377,
    175469, 83632, 117128, 116632, 172524, 119209, 213692, 100882, 204845, 80714, 208556, 246267,
    63374, 299859, 32977, 253561, 13985, 169644, 40960, 21623, 197601, 48190, 232272, 86690,
    151757, 61800, 185982, 141653, 259659, 112002, 63641, 63985, 216370, 224673, 232342, 63670,
    63697, 182249, 199434, 165556, 88160, 88229, 172925, 66124, 298040, 276808, 246664, 66371,
    170383, 34649, 285467, 303135, 37954, 130638, 139966, 94317, 42783, 120877, 192998, 238225,
    306986, 81490, 278428, 94911, 160483, 125881, 280814, 15709, 125950, 308770, 194961, 320513,
    274798, 66600, 325249, 27079, 316475, 32639, 15761, 282994, 176932, 246790, 126014, 32173,
    250529, 323958, 311808, 275779, 212684, 260645, 140258, 179673, 307510, 277518, 24391, 264367,
    275977, 167597, 239646, 187149, 148824, 66954, 6872, 143328, 195184, 252893, 201324, 309922,
    120983, 133750, 88816, 179716, 282070, 126273, 316259, 226404, 292779, 43838, 6950, 117588,
    238508, 133815, 170649, 280244, 325047, 160852, 149089, 149113, 325108, 266363, 306055,
    265828, 273643, 88991, 67402, 308239, 113738, 89226, 89298, 216960, 328462]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [7295, 7301, 240543, 184326, 205582, 226887, 325171, 238852, 317710, 272995, 307985, 167650,
    275464, 283987, 273047, 126892, 220843, 268526, 222824, 126937, 300044, 313732, 190916,
    302249, 177600, 177636, 81660, 24730, 221010, 180891, 243234, 323373, 141025, 68468, 210328,
    90230, 134726, 294933, 17823, 31374, 190668, 322206, 161945, 44873, 127268, 135769, 192369,
    304855, 231670, 267737, 210421, 18171, 241510, 174630, 300150, 223796, 259190, 99230, 127449,
    239013, 278989, 99262, 162322, 99264, 258577, 99344, 18545, 211744, 171520, 162437, 95787,
    38547, 248494, 313181, 47934, 323704, 328416, 202639, 45085, 288759, 78942, 230629, 263003,
    153686, 239798, 288768, 287485, 178379, 252376, 268296, 252412, 202850, 323614, 135090,
    308453, 123041, 204051, 162796, 178605, 210865, 69530, 165347, 282511, 51394, 248555, 248091,
    315365, 156276, 162919, 162969, 288231, 270979, 69747, 35073, 19913, 234831, 298902, 45621,
    128168, 128187]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [81880, 38696, 25243, 27251, 25277, 47081, 109760, 59013, 92362, 198470, 123588, 27270, 58978,
    207899, 192673, 35857, 211143, 8146, 58957, 45714, 20401, 115916, 51566, 641, 193978, 79219,
    70138, 121708, 322, 109814, 28446, 217489, 20206, 70407, 115892, 74719, 47406, 85572, 60453,
    74754, 29622, 20877, 120421, 25918, 9206, 70762, 151072, 52439, 110085, 36188, 93071, 204460,
    2072, 203225, 123140, 74820, 217201, 21030, 26137, 38796, 287163, 95198, 53193, 198047,
    110571, 257720, 224443, 457, 192762, 203334, 48454, 1557, 39509, 109357, 221710, 172200, 3394,
    276504, 241929, 240997, 107596, 72747, 158476, 192902, 175593, 21434, 205971, 143057, 197084,
    30195, 40545, 229339, 136993, 166739, 129433, 223686, 169604, 163621, 144513, 213362, 34202,
    221643, 55129, 13320, 199282, 55419, 224804, 229606, 175800, 62706, 83811, 121807, 147242,
    97597, 152597, 87075, 179195, 116696, 111997, 101027, 224980, 283669, 186643, 221932, 56193,
    273594, 193292, 233548, 126329, 164689, 196728, 187274, 90397, 58340, 183186, 68841, 127385,
    24840, 297833, 276243, 106902, 275860, 284161, 221377, 275618, 45271, 282460, 228057, 19994,
    20026]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [58941, 79152, 28276, 203147, 130960, 20214, 35168, 185598, 198506, 118607, 51768, 206545, 415,
    92403, 240404, 204558, 27410, 59937, 102634, 82271, 50758, 75072, 71038, 253258, 104651,
    33725, 120612, 37104, 70054, 8452, 82769, 39675, 163326, 32792, 110141, 265518, 217272,
    120520, 172085, 180963, 131637, 231307, 205807, 37603, 122157, 244032, 111845, 283239, 242601,
    209376, 56308, 112967, 318087, 69067, 99668, 45248]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [79156, 32660, 184430, 35168, 185598, 236040, 130960, 254, 206326, 190758, 74617, 206544, 415,
    20497, 108564, 204558, 8828, 92403, 118607, 123841, 104651, 95128, 70054, 70116, 82271, 45751,
    47322, 45920, 59937, 228864, 128259, 157859, 23255, 217294, 278005, 111845, 120612, 8521,
    8452, 102339, 9939, 163326, 28614, 165691, 228277, 184944, 288241, 231282, 217272, 120520,
    33725, 123970, 188463, 244046, 283239, 145889, 207212, 95377, 97689, 5148, 152740, 313866,
    66405, 112967, 246904, 6915, 90648, 180190, 319702]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [25259, 79152, 32229, 203147, 8613, 51155, 198506, 8309, 51768, 50758, 32872, 20497, 108564,
    415, 75845, 21418, 27408, 102628, 45855, 70054, 91175, 45751, 51824, 8815, 154359, 1646,
    240815, 75072, 59937, 75249, 154684, 206784, 104645, 23255, 240404, 8454, 91327, 25969,
    123841, 60196, 168758, 228277, 184944, 74838, 21102, 118587, 60987, 33725, 204184, 54854,
    29747, 131637, 217548, 117291, 72877, 111845, 145889, 185523, 56053, 112771, 313866, 186749,
    277775, 198392]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [25259, 79156, 184430, 20458, 236040, 51155, 35168, 75036, 198506, 190758, 8828, 74617, 204558,
    20497, 108564, 96202, 70965, 102628, 70054, 35231, 1263, 91327, 110137, 59937, 154684, 120520,
    45855, 23255, 8521, 8452, 102339, 145376, 48469, 25969, 123841, 228277, 184944, 288241,
    231282, 217272, 217294, 54856, 131637, 231307, 40625, 55167, 72877, 41444, 111845, 145889,
    208224, 93815, 56053, 5148, 112771, 313866, 112967, 265319, 310758, 127857, 198384, 319702]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [81880, 38696, 79156, 27251, 47081, 70032, 109760, 32660, 123588, 27270, 35168, 35857, 58986,
    35165, 236040, 8146, 51566, 58957, 82746, 115916, 184430, 45714, 203188, 20401, 74617, 20458,
    20206, 104436, 145211, 121708, 190758, 8882, 70116, 20877, 28446, 70054, 8828, 322, 31759,
    8452, 204558, 120421, 20497, 36440, 82769, 92403, 143752, 246007, 123841, 21307, 168394,
    102339, 47322, 47392, 163269, 35895, 21030, 137926, 118265, 228277, 118687, 94168, 8521,
    115892, 70762, 59909, 184944, 47638, 120520, 9206, 9939, 47212, 108887, 10061, 145376, 85387,
    38889, 85572, 26137, 38796, 288241, 231282, 204460, 151982, 207090, 135950, 3394, 26637,
    240997, 212587, 217294, 457, 59814, 39524, 91305, 31806, 47354, 110306, 9167, 21434, 39505,
    287163, 198047, 259539, 2054, 95735, 85931, 185096, 123970, 12021, 138723, 108012, 111845,
    146615, 29954, 30610, 5148, 152740, 203332, 1263, 145653, 143057, 53193, 197084, 257720,
    168169, 166529, 217272, 190607, 152173, 23255, 26747, 246378, 224477, 71531, 63748, 256631,
    251905, 223684, 112230, 188463, 258870, 213362, 100869, 34202, 221643, 47786, 111604, 78151,
    62404, 62551, 193511, 235752, 82036, 40956, 224921, 147650, 222985, 145889, 184608, 48707,
    97689, 139082, 27001, 261385, 313866, 193292, 112967, 311000, 133292, 42853, 233548, 279203,
    195134, 245845, 246904, 196728, 122824, 286334, 276967, 318266, 275211, 187274, 115221,
    325869, 69056, 321995, 184311, 35463, 245393, 127857, 282460, 19477, 279079, 121394, 213336,
    217441, 319702, 19986, 20008]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [25277, 25582, 141186, 206326, 211143, 168678, 74634, 59937, 207899, 641, 123140, 95128, 77946,
    229564, 206544, 185598, 217489, 45807, 104592, 27580, 277691, 74754, 221733, 91121, 80259,
    130388, 109357, 81952, 128259, 48644, 147178, 62666, 13534, 221789, 283239, 120612, 158476,
    117440, 279540, 310758, 284707, 282351, 162522, 227786]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [204287, 166039, 25582, 141186, 25469, 206326, 203148, 219, 75036, 95128, 174825, 21293, 27733,
    276364, 94495, 213480, 228412, 91121, 76731, 70168, 45807, 70768, 142673, 25969, 77946,
    154684, 47762, 23107, 128259, 11909, 180457, 54856, 91464, 13833, 122629, 48644, 55167,
    147178, 283239, 47691, 120612, 310758, 282351, 162526, 324168]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [25277, 25259, 207899, 79219, 75036, 211143, 59937, 109814, 123140, 51155, 217489, 641, 1023,
    27590, 142843, 104592, 27580, 70965, 276364, 74758, 45855, 128285, 158476, 192902, 109357,
    60987, 221710, 154684, 23107, 191249, 54856, 55167, 263683, 265319, 267280, 310758, 325194,
    162526, 45614]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [25259, 141186, 207899, 203148, 74579, 32226, 75036, 36547, 198030, 1023, 77946, 104592, 277691,
    276364, 244589, 94495, 213480, 276484, 45855, 128285, 26026, 142673, 25969, 46214, 109357,
    221710, 154684, 23107, 228339, 11909, 54856, 91464, 100857, 97234, 55167, 263683, 147178,
    47691, 95379, 117440, 249712, 229012, 310758, 305793, 171462, 95118, 282351, 162526, 69027,
    288942, 324168, 211845]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [81880, 27251, 25259, 25277, 74515, 59013, 109760, 123588, 92362, 198470, 35857, 207899, 92702,
    92991, 211143, 51155, 58957, 75036, 20401, 115916, 79219, 70071, 198506, 109814, 32872, 8613,
    207926, 193978, 8263, 641, 322, 59352, 70138, 85387, 240404, 75845, 8454, 20439, 27580, 8432,
    27590, 20497, 35231, 137783, 294002, 2072, 135950, 91175, 123140, 47406, 21391, 9135, 151072,
    85572, 137989, 60453, 60987, 55748, 29622, 70054, 237445, 203227, 108564, 48495, 104148,
    52439, 26137, 74838, 288945, 75249, 110571, 222222, 45753, 1112, 203332, 52415, 74820, 217201,
    154359, 75072, 180622, 110137, 156698, 276679, 116175, 93071, 288241, 175198, 224443, 206784,
    104592, 46181, 48454, 145397, 110306, 52513, 240815, 91497, 25969, 70965, 39509, 241833,
    184944, 109357, 110470, 131195, 221710, 27786, 154684, 23255, 131637, 263464, 40715, 131974,
    183766, 85525, 70813, 9167, 145688, 205971, 228277, 21102, 261575, 118327, 95735, 10236,
    30211, 123970, 36956, 136993, 229573, 124882, 129433, 144513, 217548, 208298, 4923, 124377,
    48135, 3894, 48934, 224762, 302793, 13320, 232460, 111605, 138677, 199282, 259628, 40833,
    117291, 72877, 279296, 41444, 282773, 40956, 22789, 175800, 260542, 266757, 111868, 260792,
    147242, 87063, 97597, 271917, 136141, 146499, 145889, 87085, 232184, 224969, 192902, 122641,
    147708, 95379, 111997, 87120, 56053, 112775, 313866, 218878, 303695, 325455, 186749, 229807,
    235345, 226146, 278349, 317156, 318028, 176809, 276184, 276874, 226297, 209571, 160513,
    148633, 260552, 272772, 266545, 245845, 285553, 177315, 295358, 201475, 278518, 135602, 68841,
    243690, 239109, 196073, 271391, 213323, 244322, 313206, 221377, 101495, 35463, 74367, 198392,
    128128, 319702, 19994, 20026]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [25243, 38696, 203147, 32229, 58978, 627, 27270, 51768, 121708, 51824, 51755, 70176, 115892,
    25918, 8309, 217489, 20877, 36636, 457, 8815, 50904, 1646, 172200, 156936, 180277, 20206,
    48469, 218176, 85630, 52535, 222632, 197208, 9800, 196988, 92830, 104645, 54625, 86344, 29747,
    111056, 185523, 158476, 186643, 294902, 195048, 308201, 310758, 92660, 90397, 18808, 121318,
    45239, 313279]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [79156, 25243, 38696, 58986, 236040, 27270, 45714, 204558, 121708, 74617, 28446, 51768, 8828,
    35168, 217489, 96202, 20206, 20877, 25918, 48566, 52535, 36188, 172200, 158476, 25366, 50810,
    1263, 48469, 21434, 222632, 287163, 231282, 244589, 204460, 240997, 217272, 40625, 37572,
    50297, 97564, 138820, 195048, 310758, 103751, 99052, 173321]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [32229, 203147, 627, 51768, 255, 76716, 51755, 70176, 51824, 213551, 131047, 36636, 115892,
    1468, 198803, 131214, 217489, 8815, 224152, 245991, 1646, 218176, 48566, 52535, 9456, 9474,
    244589, 180277, 1039, 48469, 85630, 197208, 203237, 196988, 27497, 146763, 217273, 104645,
    54625, 86344, 216341, 163562, 251905, 40625, 122629, 111056, 4131, 138778, 185523, 158476,
    27051, 294902, 36273, 295725, 325502, 264517, 310758, 103753, 223334, 173321, 18808, 121318,
    45239, 188228]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [8089]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [79156, 27251, 25259, 47073, 74515, 38696, 70032, 35857, 74579, 35165, 58957, 35172, 45714,
    58986, 20206, 236040, 70071, 33408, 8263, 20458, 28383, 51155, 115916, 75036, 74617, 20401,
    20818, 207926, 109814, 145203, 8393, 8432, 189198, 8882, 115892, 52009, 204558, 121708, 85160,
    70965, 39509, 70054, 50810, 104148, 39319, 198030, 8828, 48336, 143752, 8521, 45753, 142843,
    1468, 27590, 20654, 1023, 142673, 59487, 47392, 35895, 9135, 76752, 110137, 229237, 228277,
    20877, 51866, 108564, 47348, 21391, 85387, 38889, 9167, 48566, 85572, 28614, 229206, 74758,
    135950, 257629, 20497, 47212, 52415, 163269, 145653, 59909, 294282, 121643, 30031, 288241,
    59970, 3394, 26637, 217294, 104592, 108887, 91305, 46181, 48454, 74820, 25969, 116242, 123841,
    116121, 131047, 93071, 38796, 60981, 135423, 23107, 212587, 23255, 128285, 123970, 191249,
    41266, 208216, 93815, 152740, 1040, 203332, 26323, 206340, 1263, 96202, 217201, 104208,
    184484, 142666, 279984, 184944, 244589, 53222, 221710, 276484, 257722, 168169, 166209, 146892,
    166529, 240997, 185096, 63748, 11397, 36993, 124397, 48934, 111605, 138723, 50112, 235752,
    282773, 175718, 192910, 63716, 317844, 102339, 100404, 91319, 110306, 218176, 116801, 9009,
    249760, 9883, 231282, 143057, 110604, 94495, 154684, 110426, 95735, 213671, 185356, 219538,
    217272, 228339, 38830, 199022, 11909, 246379, 86378, 72699, 224477, 71529, 251905, 54856,
    53768, 258870, 144513, 266091, 228981, 82027, 241729, 103264, 30433, 12227, 55100, 40243,
    47786, 3894, 86990, 232460, 138677, 263683, 62404, 54068, 214496, 22669, 218130, 158678,
    82036, 108002, 83286, 40956, 104885, 222985, 138820, 145889, 87075, 11556, 141666, 208224,
    122641, 147708, 95379, 111997, 194389, 49120, 2992, 261385, 313866, 73507, 303695, 242647,
    309841, 193293, 311000, 133292, 221995, 137630, 301154, 206449, 304385, 195048, 120933,
    260552, 195134, 328466, 266553, 321850, 245845, 313304, 121856, 295370, 286452, 286334,
    126463, 275211, 7266, 260085, 296329, 277127, 135693, 273024, 314121, 238883, 134493, 240794,
    122943, 216743, 58053, 24804, 267706, 310758, 103751, 171335, 312697, 328486, 68788, 325194,
    312707, 264946, 69027, 46866, 184311, 288942, 227793, 217441, 319702, 203113]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [81880, 27270, 109760, 123588, 207899, 203148, 198506, 211143, 27580, 322, 79219, 8452, 20439,
    51566, 217489, 123140, 213480, 237445, 75845, 36440, 39524, 47322, 100350, 52513, 52439,
    20912, 205971, 287163, 104231, 139082, 249712, 68841, 35463, 19994]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [81880, 27270, 32226, 109760, 123588, 203148, 8146, 82746, 8452, 190758, 322, 82769, 51566,
    70088, 36440, 10061, 168394, 213480, 31759, 95831, 47322, 31806, 287163, 59956, 234950, 91464,
    237736, 91676, 77347, 117440, 139082, 27001, 249712, 229012, 246904, 187274, 115221, 68841,
    325869, 19986]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [8089]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [8089]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,7,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,5,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,7,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,5,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,3,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,3,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,1,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,3,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,1,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,1,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,7,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,5,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,7,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,5,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,3,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,3,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,1,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,3,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,1,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,1,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-1,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-3,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-1,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-3,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-1,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-5,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-7,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-5,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-7,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-3,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-1,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-3,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-1,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-3,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-1,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-5,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-7,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-5,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-7,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-3,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,7,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,5,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,7,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,5,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,3,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,3,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,1,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,3,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,1,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,1,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (3,0,1) (-5,7,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (3,0,1) (-5,5,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (3,0,1) (-7,7,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (3,0,1) (-7,5,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,3,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (3,0,1) (-5,3,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (3,0,1) (-5,1,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (3,0,1) (-7,3,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (3,0,1) (-7,1,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,1,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-1,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-3,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-1,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-3,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-1,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-5,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-7,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-5,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-7,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-3,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (3,0,1) (-5,-1,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (3,0,1) (-5,-3,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (3,0,1) (-7,-1,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (3,0,1) (-7,-3,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-1,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (3,0,1) (-5,-5,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (3,0,1) (-5,-7,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (3,0,1) (-7,-5,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (3,0,1) (-7,-7,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-3,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (3,0,1) (0,0,1) (1,1,0) R06.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (3,0,1) (0,0,1) (1,1,0) R06.union 0 :=
  done0

end Sun273568.Quad.Geo3.R06.PosZ

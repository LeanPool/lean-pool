/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R11Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R11.PosX
/-- Packed bitset 0 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask0 : Nat := sunMask% [
  "fcecfc60f404fffffff02414d1g10/adbcdc23262611fc25f024f504340504242c00240c04240620271611",
  "3f1fffffff00f60476e667042404346507aaaebf5d777f813404ccecfd202420182520006f20b377f7ffff",
  "ff253670676e7611f5f12024600474610024a02024a40f243f20253011af34ffffff0f2421546464062f20",
  "bcadabafaeaf1bg10/acae982736bf1624520624109575f5ffffff2e36776f66771ff410bcacd806341104",
  "2e1145a4141537130425309daf98ffffff042410ffffff242610a465f3bdfd991d3fbf0524108dae8821b6",
  "0039be0201a60091f7fdffffff25b6112fa6a211f60f2fa640ffffff01a610f1f7118dae8a01a71011ef02",
  "ffffff01a6f055e64425a60067e767ebafaa5dff7f01a600bdbf99246401302401202401b1f5fdffffff2c",
  "365fffffffb9fc89317551203405322c2120e411adac8b602511f12f01ffffff602401f666777465fde465",
  "77acec8939373f6124438daf98a1f400d5ef44a1a40abff7f7ffffffb5f511abaeaa9ff6f0afa56083b401",
  "91f53581ae0f8dac8aa3a73ff1af00ffffff81a41fd5e44495a500a5a501f9ac8899f73fa7a622defccc34",
  "6c00106c00106c0fb3fff7ffffff767e76336e2211fe40b8ecc8107c011f7f11106c01f46c02ffffff116f",
  "f0ffffff106c00f46c4c146d00346d11b8ec88197fbf95ed40afaeaa2f26a23f26a2afaeaabff7f7ffffff",
  "2f3fb22f26ae3ff6a6afaeef2f3fa32f26a26f26b6bf37b32f27bfff2fa2g12/7f77f7afaeae3f3ff3afae",
  "aa3f37bf6f26a29fac88393c007c6c44182cf1997ff5ffffff3c3c103b2e221ffc00b8acc85c7cf518ecf0",
  "193f35fc3c06582d10f96f0fffffff1c2cc0dceccc1c2f003d3f11b8fc89fd7f7f3bfe22fcecccfcececf6",
  "644cfffffff575fdfffffff5f55ff7777ffff44cfd755df474fdf6646df4644cfcecfef4f55cf56f6cffff",
  "fffcecccf464ecf4644cf4f54dfcecccfd7f7ff5644c8cac88f13531982400913539f1fdf5ffffffac3410",
  "e326a6d1f410a42c48843427f02f028f2410f46446802710g12/84240fd464548c2420acaf8faaec889937",
  "3ff12400eeeeee2026f2102402f824009175f5ffffffa4341123ff2211f440202440007c218ffcf8002c00",
  "26262f002510332f22g12/546644ffffff26272fa8ac8819373f89acf8ccae88a824041f24002824f09975",
  "f5ffffffacfcf82b2623ffffff2f2662087401f824010ff4402ca4822825741b2f01ffffff1935955e646c",
  "1f3515ac2501a8ac881fbf3f892400eeeeee646644f46e44746f44ff7ff5ffffff64f65467666655f65564",
  "6664e6766746664444664f447646466f54756f44fffffffff64454674444664f646765ffffff5d777f45ee",
  "458cac88ffffff98ac8fffffff9175f5ffffff6474f423662255f4446464f400340100a400f8af8f042402",
  "00a714112f02ffffff8f240054ff4404644f2c2511eeeeee19373f0124408cec88a8ec8cb66e2288ec98g1",
  "2/247c10676eee11fcf0f06c40007e01ffffff006c0f157d13086d50316f22ffffff006c00546c4f046d00",
  "f66df1a8ec88ffffff01fc04ffffff2266f232ee32ff6f22b377f7ffffff26763623762237f62222676262",
  "f6232266f26266222666266e6776336f33ffffff27f622766666266622266f23eeeeeefff73f2fe6228cae",
  "8820b60010af2000a600g12/6fb61f23a6f215f64431b75180b60300a6f0ffffff0fa60200e71011af0fff",
  "ffff88ae8976e6ee8caea824a701a8ae88ffffff6de6448cacccfffffff0240f0f340fb777f7ffffff26f4",
  "1f6f666633f6a7f825f4003405fffffff22404042406402554512f24ffffff88ac8c55f55d64240f243505",
  "ececcc1bf73f012414efeefeff66667f66666f666ffff7f7ffffff6f76776f6666fff666ff66666f76676f",
  "666e6f6666efeeee6fe7f67f6f76ffffff6f6666ffffff6f66e6ffffffefeeee7f77ffffffffaeaeaa2624",
  "f010242188aca8d17ff5ffffff243530333fb313f4242024600234234f2420ffffff8f342f002530556f7c",
  "fffffff025f0f66666ffffff642ff1a8acaa7d777f0f24f0dcecdc746c5f5c7454546455d575f5fffffff4",
  "74547f66f6dffcdc74645454f455566f54fcecdc546456556554d56f54ffffff546454546454546454746f",
  "d5fcecdc5df77f556454feeeeef6666efffffff66666f777g21/7f667feeeeef67e6ff66666f666e6ff666",
  "6f66776ff6f66fffffff666f6f66666ff6666f66777feeeefff7f7ff76666g144/afaeab23262333262323",
  "2623b37ff7ffffff27f63b2326233bf623232663333623afaeab63f623272623232f33fbafabffffff2326",
  "33f7666f27a6f32f2723abaeab3b373fa32723g144/8cecdc22249450f414ffffff9f75f5ffffff263c147",
  "7667611f5152025f62f363700af14446f5404245644655f11ff14ffffff0064545464542f2636acad9da8a",
  "c9c9f373f1137158caca9f46465117531002623f975f5ffffffacbcb923262311ff212024632236f322f62",
  "300fc2104346ff46575113f31g12/77666744242964a521a8aeabf9373f032f21ffafaa31751f55644681f",
  "4029975f7ffffffb53513233f2255f4462f2446f134f311642301240225248389bf9a113f0afffffff1240",
  "277e666072602272f23a9ae8a1f373f0124f29cecc870644010244f1f2440f175f5ffffff74f454776e661",
  "1f5c034245898fdc9102440112654f424621f255f332f62ffffff182f4054f5441537f13d3551fffccc993",
  "77f332662"]

/-- Packed bitset 1 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask1 : Nat := sunMask% [
  "ccecfc20f404fffffff02404917fffffffffacbc9c23262611f404f024f400340500240400240404240600",
  "2514113f1fffffff00f404766666042404242505aaaeae5d777f012404ccecec202420102420002f20b377",
  "f7ffffff24343067666611f5f12024600034210024200024200f242f002530112f20ffffff0f2420546464",
  "042f20acada9aaaeaf1937ffffffff8cac9826263f1424100424109575f5ffffff26363267667615f410ac",
  "acd80434110424100424101535130425109daf98ffffff042410ffffff0424102425f1bdbd991d373f0524",
  "108dae8821a60011a60001a60091f7f5ffffff25b61023a62211f60f2fa640ffffff01a600f1b7118dae8a",
  "01a71011af00ffffff01a6f055e64405a60067e767abaeaa5df77f01a600bdbd99202401302401202401b1",
  "75f5ffffff24341fffffffb9fc89313551203401202401202401acac8b202511312f01ffffff2024017666",
  "676464f5646545a8ac8939373f2124018dac88a1a400d5ef4481a400b3f7f7ffffffb5b511abaeaa9ff4f0",
  "afa44081b40191b51181a40f8dac8aa3a73f91af00ffffff81a40fd5e44485a400a5a501a9ac8899b73fa3",
  "a622dceccc306c00106c00106c0fb37ff7ffffff767e76336e2211fc00b8ecc8107c011f7d11106c00f46c",
  "02ffffff116ff0ffffff106c00546c44146c00346d01b8ec88197f3f116c00afaeaa2f26a23f26a2afaeaa",
  "bf77f7ffffff2f3fb22f26a23ff6a2afaeef2f3fa32f26a22f26a23f37b32f27bf3f2fa2g12/7f77f7afae",
  "aa3f37b3afaeaa3f37bf2f26a29cac88382c005c6c44182cf0997df5ffffff3c3c103b2e2219fc00b8acc8",
  "5c7cf5182cf0193d11fc2c02182d10f92f0fffffff182c00dceccc1c2f003d3d11b8ac885d7f7f3bfe22fc",
  "ecccfcecccf4644cfffffff575fdfffffff5755df7777ff5f44cf5755df474fdf4644cf4644cfcecfef465",
  "5cf56f4cfffffffcecccf4644cf4644cf4654dfcecccfd777ff5644c8cac88b135119024009135119175f5",
  "ffffffa43410a3262291f400a02440803401f02f008f2400c46446802510g12/80240fd46444842400acad",
  "8fa8ac8899373ff12400eeeeee2024f0102400f024009175f5ffffff24341023ff2211f400202440003401",
  "8facf800240026262f002510332f22g12/546444ffffff26272fa8ac8819373f89acf88cac882824001f24",
  "000824f09975f5ffffffacbcf82b2622ffffff2a2662083401f824000ff4000c2402082510192f00ffffff",
  "1935115c64441d35112c2501a8ac8819373f092400eeeeee646644546644446644d577f5ffffff64765467",
  "666655f64464664466766744664444664f446646446754556f44ffffffff664454664444664f646745ffff",
  "ff5d777f4566448cac88ffffff98ac8fffffff9175f5ffffff6474f423262255f4446464f4003401002400",
  "f8af8f042402002510112f00ffffff0f2400546f4404240f242501eeeeee19373f0124008cec88a8ec8832",
  "6e2288ec88g12/247c10676e6611fcf0f06c40007c01ffffff006c0f157d13006d10116f00ffffff006c00",
  "546c4f046c00f46df1a8ec88ffffff016c00ffffff2266f2326622ff6622b377f7ffffff26763223662233",
  "f6222266622276232266f2226622266622666776336f22ffffff226622766666266622266723eeeeee3b77",
  "3f2366228cae8820a60010a60000a600g12/2fb61f23a6f211f60031b75100b60100a6f0ffffff0fa60200",
  "a71011af0fffffff88ae8876e6668cae8824a701a8ae88ffffff45e6448cac8cfffffff0240f0f240fb377",
  "f7ffffff24341f67666633f626f024f4003405fffffff02404042406002514112f04ffffff88ac8c557555",
  "04240f242505ececcc19373f012404efeeee6f66667f66666f666fff77f7ffffff6f76766f66667ff6666f",
  "66666f76676f66666f6666efeeee6f67767f6f66ffffff6f6666ffffff6f6666ffffffefeeee7f777fffff",
  "ffaeaeaa2024f010242088aca8917ff5ffffff24343033373311f4202024600034210f2420ffffff0f242f",
  "002530556f64fffffff024f0766666ffffff242ff1a8aca85d777f0f24f0dcecdc74645f546454546454d5",
  "75f5ffffff747454776676ddfcdc746454547455546f54dcecdc546456546554556f54ffffff5464545464",
  "54546454746f55fcecdc5d777f556454feeeeef66666fffffff66666f777f7g19/7f666feeeeef67667f66",
  "666f66666f66666f66776f76f66fffffff666f6f66666f66666f66767feeeeeff777ff76666g144/afaeab",
  "232623332623232623b377f7ffffff27363323262333f623232663233623abaeab23f623272623232733bb",
  "afabffffff2326237766672726f3272723abaeab3b373f232623g144/8cac9c20241410f414ffffff9f75f",
  "5ffffff24341467667611f5152024f42f3637002f14446f5404241644655f11ff14ffffff0024145464542",
  "62636acad9da8ac9c19373f1135158caca96464651135310024219175f5ffffffacbcb923262311ff21202",
  "4612236f322f62300f42104242ff46575113f31g12/766667042421242521a8aca9f9373f012f21afaeaa3",
  "1351f55644601f4029175f7ffffff353513232f2255f4462f2442f134f301240201240205240289ad9a112",
  "f02fffffff12402776666052402272723a9ac8a19373f0124f29cacc830244010244f1f24409175f5fffff",
  "f74745477666611f44030244098bcc9102440102440f424421f255f332f62ffffff102f405464441535f13",
  "53551fceccc19377f332662"]

/-- Packed bitset 2 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask2 : Nat := sunMask% [
  "fcecfc20f404fffffff0241491g10/adbcdc23262611f425f024f504340504242400240404240620271611",
  "3f1fffffff00f604766667042404346507aaaebf5d777f013404ccecfd202420102520006f20b377f7ffff",
  "ff25367067667611f5f12024600474610024202024240f243f202530112f34ffffff0f2421546464062f20",
  "bcadabafaeaf1bg10/acae9827363f1624520624109575f5ffffff2636776766771ff410bcacd806341104",
  "26114524141537130425309daf98ffffff042410ffffff2426102465f3bdfd991d3f3f0524108dae8821b6",
  "0031b60201a60091f7f5ffffff25b6112fa62211f60f2fa640ffffff01a610f1f7118dae8a01a71011ef02",
  "ffffff01a6f055e64425a60067e767ebafaa5df77f01a600bdbf99246401302401202401b1f5f5ffffff24",
  "365fffffffb9fc89317551203405322421206411adac8b602511f12f01ffffff6024017666777465f56465",
  "77acec8939373f6124438daf98a1f400d5ef44a1a402bff7f7ffffffb5f511abaeaa9ff6f0afa56083b401",
  "91f53581a60f8dac8aa3a73ff1af00ffffff81a41fd5e44495a500a5a501f9ac8899f73fa7a622defccc34",
  "6c00106c00106c0fb37ff7ffffff767e76336e2211fe40b8ecc8107c011f7f11106c01f46c02ffffff116f",
  "f0ffffff106c00f46c44146d00346d11b8ec88197f3f156d40afaeaa2f26a23f26a2afaeaabf77f7ffffff",
  "2f3fb22f26a63ff6a6afaeef2f3fa32f26a26f26b63f37b32f27bfff2fa2g12/7f77f7afaeae3f37f3afae",
  "aa3f37bf6f26a29fac88393c007c6c44182cf1997ff5ffffff3c3c103b2e221ffc00b8acc85c7cf5186cf0",
  "193f35fc3c06582d10f96f0fffffff1c2c40dceccc1c2f003d3f11b8fc89fd7f7f3bfe22fcecccfcececf6",
  "644cfffffff575fdfffffff5755ff7777ffff44cf5755df474fdf6646df4644cfcecfef4f55cf56f6cffff",
  "fffcecccf4646cf4644cf4f54dfcecccfd777ff5644c8cac88f13531902400913531b1f5f5ffffffa43410",
  "e32626d1f410a42440843427f02f028f2410f46446802710g12/84240fd46454842420acaf8faaec889937",
  "3ff12400eeeeee2026f2102402f024009175f5ffffff24341123ff2211f4402024400074218ffcf8002400",
  "26262f002510332f22g12/546644ffffff26272fa8ac8819373f89acf88cae882824041f24002824f09975",
  "f5ffffffacfcf82b2623ffffff2f2662087401f824010ff4402c24022825741b2f01ffffff1935155e6464",
  "1f35152c2501a8ac881f3f3f092400eeeeee646644f46644746f44ff7ff5ffffff64765467666655f65564",
  "666466766746664444664f447646466754756f44fffffffff64454674444664f646765ffffff5d777f4566",
  "458cac88ffffff98ac8fffffff9175f5ffffff6474f423662255f4446464f4003401002400f8af8f042402",
  "002714112f02ffffff0f240054ff4404644f242511eeeeee19373f0124408cec88a8ec8c366e2288ec98g1",
  "2/247c10676e6611fcf0f06c40007e01ffffff006c0f157d13006d50316f22ffffff006c00546c4f046d00",
  "f66df1a8ec88ffffff01fc04ffffff2266f2326632ff6f22b377f7ffffff26763623762237f62222676262",
  "76232266f2626622266626666776336f33ffffff27f622766666266622266723eeeeeefff73f2f66228cae",
  "8820b60010af2000a600g12/2fb61f23a6f215f64431b75100b60300a6f0ffffff0fa60200e71011af0fff",
  "ffff88ae8976e6668caea824a701a8ae88ffffff65e6448cacccfffffff0240f0f340fb777f7ffffff26f4",
  "1f67666633f627f025f4003405fffffff22404042406402554512f24ffffff88ac8c55f55564240f243505",
  "ececcc1bf73f012414efeefeff66667f66666f666ffff7f7ffffff6f76776f6666fff666ff66666f76676f",
  "66666f6666efeeee6f67767f6f76ffffff6f6666ffffff6f6666ffffffefeeee7f77ffffffffaeaeaa2624",
  "f010242188aca8917ff5ffffff243530333f3313f4242024600234234f2420ffffff0f342f002530556f74",
  "fffffff025f0766666ffffff642ff1a8acaa7d777f0f24f0dcecdc74645f547454546455d575f5ffffff74",
  "74547766f6dffcdc74645454f455566f54fcecdc546456556554556f54ffffff546454546454546454746f",
  "55fcecdc5d777f556454feeeeef66666fffffff66666f777g21/7f667feeeeef67667f66666f66666ff666",
  "6f66776ff6f66fffffff666f6f66666ff6666f66777feeeefff7f7ff76666g144/afaeab23262333262323",
  "2623b377f7ffffff27f63323262333f623232663333623afaeab63f623272623232f33fbafabffffff2326",
  "3377666f2726f3272723abaeab3b373f232723g144/8cecdc22241410f414ffffff9f75f5ffffff2634147",
  "7667611f5152025f62f3637002f14446f5404245644655f11ff14ffffff0064545464542f2636acad9da8a",
  "c9c1f373f1137158caca9f46465117531002623f175f5ffffffacbcb923262311ff212024632236f322f62",
  "300f42104346ff46575113f31g12/776667442421642521a8aeabf9373f032f21ffafaa31751f55644601f",
  "4029175f7ffffff353513233f2255f4462f2446f134f311642301240225240389bf9a113f02fffffff1240",
  "2776666072602272f23a9ae8a1f373f0124f29cecc830644010244f1f2440f175f5ffffff74f4547766661",
  "1f54034245098fdc9102440112654f424621f255f332f62ffffff102f4054f5441537f1353551fffccc193",
  "77f332662"]

/-- Packed bitset 3 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask3 : Nat := sunMask% [
  "fffffffff7g10/bfbdg14/bg36/7bdfff7g24/bdffffffbfbfffff77ffffbfffff77ffff3fbffffdfffdfd",
  "fffff5fdffffbdff77g10/77g16/7g11/7fbdg33/dbdffffffff7ffffffdg173/7dfffffdfffffffdff7ff",
  "ffffffbff7bg13/bff7ffffffffdfffdffff79g27/bfffffffffbfbffffff7g164/8faf9ff9fc9fdfffdfb",
  "fffbbbg11/bfffbbg24/9fffbdfbbfbg37/9daff9fdfdfdfffffffdg17/dfdg11/dg16/7g29/7ff9fbfffb",
  "fd7g35/7ffbfd7ffdfffffffb7ffffffffbffbebfffffffbffefbffffffbg29/eg19/bg39/afbg17/bffff",
  "fbfbfffffffb9fc9g13/bg11/bfbfbg25/dffdfdf9ffbdg25/dffddffffff9faff9fdffddf8fcf9fdfffff",
  "bfffbfffffffcfdfffffdfdfffffffffdg41/dfffffffffeg48/edfdfdfffffdefdg152/cffffdfffdfffb",
  "ff9ff7g28/e6g21/ee6g46/8aff9fffffffbag149/eefffff7dfffffddfffffdg32/66g17/7dfff76g24/d",
  "dffffffffeffffffffdffffffff7fffffefff8ffc9fffffffdffcg38/eef6g20/eff6g23/d9fffffffag20",
  "/7fffbfffbbfefffa8fe9fbfffffbffdbg13/bfffbg14/a6eg15/c7ddffd7g41/7dg29/efffffeffffffbb",
  "fff7g12/bg15/67g10/7ffbffffffff66g24/bfffffffff7ffbffffffffeeg12/bbg38/b7g14/bff7fffff",
  "fffafb7fbffffffcfe6g21/dbffdffffff8ceff9fdfffdfdfefffffffffdffff9facg17/dg14/bfffbg14/",
  "bg19/dffce6eg21/dfddfffffffff2fffff7ffffdeefffbffffff7g147/bfeefffff4fffff7ffbfbffbdg1",
  "4/7g14/eae6g10/bfffffffffdg25/bg16/dfffdf9acg14/dfffffffffdfdffdfffffdg16/7g37/dg27/7d",
  "ffffffffdf7fffff7fdffffdg10/7fdg291/bffffbf7fffff7fbffb7g17/7fbg29/bg32/bg14/bfff7fffb",
  "g11/bbg153/bbfd9fffffdfffffff9g13/bg15/aaefffffffff8fbf9ffdffdg26/9fddfffffffag12/8acf",
  "fffbffff9bf9f8facfffcffff9ffdf99fbffbfffdg38/bffffbf8fdf9ccfeg32/ddbff9fffdfffffffff9f",
  "ffffffffbg288/"]

/-- Packed bitset 4 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask4 : Nat := sunMask% [
  "g20/bg17/bg37/bg29/bg21/bg11/3fbffffdg11/5fdfffffdg47/dg33/dg17/dg173/7ffffffdfffffffd",
  "g14/7g26/dfffdffff7dg37/bffffffff7g166/af9ffbffffffffdffffffbg46/bdfbbg40/deffffdfffdg",
  "25/dg30/7g29/7ffbfbfffbg38/7fffff7g10/bfffffffffbffbebfffffffbffefbffffffbg49/bg39/bg2",
  "5/bfbfffffffbffeg26/bfffbg25/dffdffffffbdg28/dfffffffdg14/cf9g11/bfffffffdfffffffdfdg5",
  "1/dg58/edfdfdfffffdefdg152/dg12/bff9g32/7g21/ee6g46/8aff9fffffffbag156/7g13/dg51/7dg48",
  "/dg14/efff8ffc9fffffffdffcg38/eef6g23/7g23/d9fffffffbg31/effffdfeg30/bg14/a7g16/c7ddff",
  "d7g41/7dg35/eg24/bg27/7ffbg34/bfffffffff7g65/b7g14/bff7ffffffffafb7fbffffffcff7g32/bfe",
  "ffffffffdfffeg14/dfeg18/dg53/dffdf7g22/dfddfffffffff6g10/deg159/bffefffff6ffffffffbfbf",
  "fbg31/bf7g10/bg35/bg22/bfeg14/dg11/dg25/7g65/7fffffffffdf7fffff7fdg15/7fdg296/bf7fffff",
  "7fbfff7g17/7fbg81/7fffbg11/bg154/bbg16/9g29/bag10/8ffffffdg29/9g10/bg12/8fcfffffffff9f",
  "fff8faffffdffff9fffff9g47/bffffff8ffffcdg34/ddg17/9g298/"]

/-- Packed bitset 5 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask5 : Nat := sunMask% [
  "fffffffff7g13/dg14/bg36/7bg29/bg15/77ffffbffffff7ffff3fbffffdg11/5fdfffffdff7g11/77g28",
  "/7ffdg34/bfffffffff7ffffffdg188/dg11/bff7g35/7dg27/bg11/bffffff7g166/af9g11/dg53/bdg43",
  "/daffffdfffdg27/dg11/dg16/7g29/7ffbg49/d7g10/bg12/bebfffffffbffefbffffffbg29/eg19/bg39",
  "/efbg23/bfbfffffffbffcg26/bfffbg35/bdg51/cf9g11/bfffffffefdfffffdfdg51/dfffffffffeg48/",
  "edfdfdfffffdefdg152/eg15/dff7g28/eeg21/ee6g46/8aff9fffffffbag149/eefffff7ffffffddfffff",
  "dg32/e6g17/7dffffeg34/effffffffdg14/efff8ffc9fffffffdffcg38/eef6g20/effeg24/bfffffffeg",
  "20/7ffffffffbfefffaafeg30/bg14/aeeg21/d7g72/efffffeg24/bg15/eg11/7ffbffffffff6eg24/bff",
  "fffffff7g11/eeg12/bbg54/bff7g20/cfeeg32/cceffffffffdfdfeg14/dffcg17/dg53/dffcf6g35/6g1",
  "0/deeg10/7g147/bfeefffff6fffff7g39/af6g10/bg35/bg22/bag15/dg37/7g37/dg27/7fffffffffdf7",
  "fffff7fdg15/7g298/bf7fffff7fffff7g17/7fbg29/bg51/7fffbg166/bffdg14/9g30/eg10/8ffffffdg",
  "29/bg10/eg12/8fcg14/8faffffeg10/dg47/bffffff8ffffeg36/dbg16/9g298/"]

/-- Packed bitset 6 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask6 : Nat := sunMask% [
  "g38/bg37/bg45/77ffffbffffff7ffff3fbffffdg11/dfdfffffdg47/dg34/bg16/dg180/dfffffffdg11/",
  "bfffbg25/dfffdffff7dg39/bffffff7g168/9ffbffffffffdg23/bbg28/bdg43/dfffffdfffdg56/7g29/",
  "7ffbffffffff7g35/7fffff7g10/bg12/bebfffffffbffefbffffffbg49/bg39/efbg23/bfbfffffffbbfe",
  "g14/bg11/bfbg30/dfdf9ffbdg25/dffdfffffffffbg10/9fcf9fdfffffbfffbg15/dfdg61/eg48/edfdfd",
  "fffffdefdg168/dg54/eeeg46/8aff9fffffffbag170/dg33/6g17/7dffffeg43/dg14/eg15/dffcg38/ee",
  "f6g20/eff6g24/9g28/7fffbfffbbfefffabfeg30/bg14/ag17/e7fffff7g72/efffffeg24/bg16/7g10/7",
  "g37/bfffffffff7g12/eg12/bbg38/b7g14/bff7g20/cfe6g32/efeffffffffdfffeg16/eeg74/ef6g35/6",
  "g11/eeg158/bffefffffeg45/bf7g10/bg35/bg39/dg14/dfffffdg16/7g75/df7fffff7fdffffdg10/7g2",
  "98/bfffffff7fffff7g17/7fbg29/bg222/bg17/9g30/eg10/9ffffffdg29/9g10/eg12/8fcfffffffff9g",
  "22/dg47/bffffff8ffffcdg35/dg17/9g298/"]

/-- Packed bitset 7 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask7 : Nat := sunMask% [
  "g23/dg14/bg37/bg29/bg21/bg11/bfbffffdg11/5fdffffffff7g11/77g31/dg51/dg173/7g14/dg14/7g",
  "17/7g17/7dg46/7g164/9faf9ffffdffdfffdfbffffbbg41/9fffbdffbfbg37/ddeffffdfdfffffffffdg1",
  "9/dg28/7g29/7ffbfbfffbg43/dfffdfffffffbfffffffffbffbebfffffffbffefbffffffbg29/eg85/bfb",
  "fffffffbg29/bfffbg35/bdg36/dfffffffffddfffff9g11/bfffffffefdfffffdfdg51/dg58/edfdfdfff",
  "ffdefdg157/dfffdffffff9ff7g28/e6g21/ee6g58/bag149/effffff7ffffffddfffffdg51/7ffff7g35/",
  "effffffffdg14/efff8ffc9fffffffdffcg38/eefeg48/bg39/effffefeg30/bg14/a6eg21/d7g41/7dg35",
  "/eg24/bg15/eg11/7ffbffffffff6g25/bg94/7ffffffffeff7ffffffffcg35/dceffffffffdfdfeg35/dg",
  "53/dffdf7g35/eg10/deg161/eefffff6g45/ef6g70/eeg90/dg27/7fffffffffdfffffff7fdg15/7g293/",
  "bffffbf7fffff7g23/7fbg62/bg18/7fffbg12/bg153/bg17/9g29/bag10/8ffffffdg29/bg40/8faffffe",
  "ffff9fffff9g47/bffffff9ffffeg36/dg17/9g298/"]

/-- Packed bitset 8 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask8 : Nat := sunMask% [
  "ffffffefffeg11/bdg12/bffffd2fffae3fffadffffff6fffafffffff3fffafefffeebffffe3fffbg11/ac",
  "7fffefffffed3fffbfffffff7fffffffffbg11/befffffdffffacf7g11/5fffdf7fffef5fffdfeffeefdff",
  "eff5fffcg13/6fffcf5ffbcg10/bdf4ffecfefffefdffbg19/afff9fffffbfdfffdfffffffb7g10/bfffff",
  "6fffffffff98fefffacfffdfffff99ffff9c55ffdfc6ffff9dff9fffffff56ffbcfffffffcfff8b5fffbfd",
  "fff99dffffffff9bffffafafff88bffffb4fffec9g11/3fff992fffaaffffff2fffeaffffff6ffffeffff9",
  "9dg11/9fff8affffff5fffff5ffffdffff987g11/7fffffffff9fbfff9fafff8fffffd963ffadb9g10/3df",
  "fdfffffffb9fff933fffb6affffffffa9ffff99efffcffafffbffff89g13/6fffffffffdfdfffffcfff97d",
  "fffffbfffbffff9fefffecdfffddebffbbbg11/bdff99ffffeeffffffafffeaffffff99ffbf99ff8fddffd",
  "fbbg17/bffbffdffccfdff8fbdffb9ffffff99ffffffffbbg10/89fffff9f3fffff7g11/7fffff3ffbff9f",
  "fc8fbg14/99f6ffeff4ffceg19/2ffaef4ffccfcff88f5ff99fffffcf9fffffdffdfbfffbfbfffbbbffffb",
  "ffffaabg11/7fffbf7fffeeffffaebfffefffffafffffff7ffffeffffffbg23/7fffffffffae3ffffbffff",
  "fag10/bfffffffbffff8ffffdddffffd99g10/bdff9dbfffaaffffffbbfffbddffff99fff899fffdfcffce",
  "g18/deffddffffeefeffaebdff99fffff9fdfffffbffbbffffcfffffecfffffdg19/5ffdff7g17/dfffff7",
  "ffeffffffffdfffefffffcffffecg10/ccf7ffeefdffddf7fffdfdfffdfdfffffdffdg149/efeffffaffff",
  "fbffffabg16/bb6bffaa73ffea62fffa6affafeffffbe6ffee66ffefffffff73ffaag12/76ffeeffffff77",
  "ffbffafffafbfffffbg154/effffcffffddfffffcg12/7ffffd6ffffe5ffffd7fffffefffff4fffdc4fffd",
  "f4fffdecffffc7fffdcg10/dcdfffdcffffdf7ffffdffffff5fffffffffdfcfffcfffffffdg11/dg11/77f",
  "ffd67ffee57ffcc66fffeffffff6effeefeffdf46ffcfc6fffc57ffceg10/dcd6ffccfeffcfffffddfffff",
  "eg10/df9fffffbfff9dffffffdbffbdg12/7fff9d7g12/3ffff5fffdfffffffb9ff9ff5ffdf9ffffd31ffb",
  "fffffff73ffbffdg21/dfffffff9ff9g12/bfffffbffffabf3g11/7ffbffbffabf7ffabf2ffebfaffaff2f",
  "ffbf2ffabf7fffffefffff3ffbg11/aff6ffeffeffaff7ffbg17/bbffffbfffffff9ffff957fffdg18/bff",
  "fff15fffd3ffffbf9ffbf9dfff9ffffff5ffffff3fffbg12/dbffbdf7fffffdffb9f7ffb9f9g16/cfffcg1",
  "1/dffffffff7g10/77ffdfefffef77ffeffeffff4fffcffffffff6ffcf44ffcfdfffff55ffefffffffdeff",
  "cf55ffdfffffcf75ffdffcffff5ffffffdffdg11/efffffff6fffeg13/7g10/effffeeffffee6fffef6fff",
  "eeffffeeffffffeffffefffffeffffff7fffeg11/eeg12/7g11/ag10/abffffbebfffaf3g10/37fffb33ff",
  "fb33fffe22fffafbffff6ffffaffffffeffffff2fffa77fffeg13/efffeffffff77fffbfafffa7g10/bdff",
  "fdg11/df57g17/5ffdf7fffffdfffdfffffff7cffdf56ffdffcffdf74ffdfdfffffd7ffdfffffff56ffff5",
  "4ffdffcffff75ffdfffffff7dg20/eefffffff7fffef7g26/effffffffeffefffffeef6ffeeffffeef6fff",
  "effffeefffffff6fffeffffeffffffef7g172/ag11/63ffffb7g10/37fffb23fffb7bfffb27fffbfbffffa",
  "ffffb63fffbffffffa7fffbfbfffbffffff73fffff7g10/3ffffbfbfffbg11/bg144/afffdfbfff9ddfffd",
  "fffffff9g15/ddfffffe9fff9dbffffeffffbfcfff9ccfffddcfffdecg17/dfffdcffffdcffffbeg11/c9f",
  "ffffffffdfffffafffffedfffffbfbffabf9g20/abfffffffaffebfafffffaffbbfaffa9fdffeffffffdf9",
  "ffb9g16/effdffb9ffffbbfcfffbf9fffffbfffbg288/"]

/-- Packed bitset 9 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask9 : Nat := sunMask% [
  "ffffffeg16/dg18/afffffbfffbg19/bfffbfffffeeg22/aeg11/dg22/bg11/bffffffdffffecg34/eefff",
  "ffffdfffdg19/dfffdg10/bffcfffffeg176/bg13/dfffffdg11/bfffbfffffbfffffffbg21/9g13/dfffd",
  "g197/9fffffffdfffdfefffffbg11/bfffbbg24/99ffbf99g41/dfffffdfffdfffffffdg59/bfffbg17/9f",
  "ffffffdg23/bfffffffffdfffffffdfffdfffffdfbg10/bfffbfffffffbffffbffffffbg21/efffffbfbff",
  "feg72/ag10/bfffffffbg17/bg11/bfffbg25/99ffff99fffdg25/eg17/dffddfffff9fdfffffbfffbffff",
  "cg12/dg61/dfffeg11/dg17/eg13/dfffdfdfffffdffdg162/bffffeg32/efffeg18/eeffeg44/afffafff",
  "ffffbg164/ddfffffcg52/dfffffdg24/efffffcg11/dg18/cfffcfffffffdg41/eefffeg18/efffeg24/e",
  "g34/dfbfffffbfff9g12/dg16/bg14/bg23/dffdffffffffdg39/dfffffffdffdg23/eg17/bfffffag12/b",
  "g11/bg34/ag35/bbffffbfffffffbffffbg30/bfffffbffffbg18/dg27/bffffffffdfff9fffffdfdg16/c",
  "fffeg37/efffeffffffffeg20/dfccg10/ddg14/efddg17/cg11/dffdg145/ag11/bffffbfffffeg18/bbf",
  "fffbbffffaag15/bffffffeg30/efffeg13/afffeg28/dg59/dg13/dfffdg13/dg15/dg348/bfbfffffbff",
  "fbg17/bg71/bg148/dfbfff9fdfffdfffffff9g41/dfff9fdfffdg65/dg18/bg49/bfffbfbfff9g37/dfff",
  "9g11/bf9fffffbfffbg288/"]

/-- Packed bitset 10 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask10 : Nat := sunMask% [
  "ffffffeffcefffffffffedfcg12/bfbefeafeeffbffeag13/bfbdfdbfbcafefeeeeg22/bcffffffffecfff",
  "ffdffffaeffffffffbfbfbfffecfffafcafffededfeeffcg14/befeffeeg11/eeffffffff9bdfdffffffff",
  "eeg24/bdfffffffebffffffdg164/9faeafffffffffbecfcfffefdg11/bfbebfafaeag10/eeg11/dfffff9",
  "fffaecg21/ag11/beg20/bfbfbg145/cfff9fabfecfdfffcdeffffebg11/bfffbbfffeefdffefeg10/efb9",
  "ffbdddfecg38/dfffffdffddfffff9ffffffbfffbbffffffbffdg14/bg23/b9fffbbbg10/bffffbfffffff",
  "dfffbg31/dfdfffdg11/9fffffdffffffbeaaffffffbfbeebffffffbg16/ebfffaffffeefbfffefffffaff",
  "fffffffbefeffbg35/beg10/befaffffffffbfbfffffffbbfcg14/bffffdffffffbebfbebbbfbfffffffba",
  "g10/b9fdfdb9bffdg25/dffccffffffffbffffdffddfffcf9fdfffffbfffbfffffffefdfffffffdg53/dff",
  "fffffcfffeg19/defccffffffffeffffdfdfdffedfcfdfffffdffdg152/affffffeffffeeffcg13/ebffbf",
  "ffffffbfffffeg22/eeeg47/aff8ffbffffbbfffefaeag10/eefeeeg15/aeffffaffeafffffffaffefffff",
  "ffffbffbfffffffeeaeeg45/eeffffbffffbbfbg10/effffefddfffffcg15/efeffeeffdffeddg21/edfdf",
  "fedg24/cffffffffeefffffffdg12/dg17/dfecg20/effffeffffefffffffeefefffbffbffffffffbbf8fc",
  "ebecbg20/af88fffffffeeeg20/9bffdbbfefaaaafeafffefebg21/ebaefeeeffffefefafeefffffefffff",
  "ffaafeaffffffbg47/affffffbbffbffffffffefeffffeefbffefeg17/bfefffaffffeeffeffeg12/beefe",
  "abfeeeeg23/affffffffefeg10/eeg12/bbfffeaffefeffbfeffffffffdg14/bebfbfaeff9fffefbffffff",
  "fffag13/dfaefeg19/dafa9fffffffcaefffffffdffeeg14/afaeeeg12/efffeg13/befebfeffeefbbfeaf",
  "faffffffffag10/eaeeeaeeeg20/efeeffffffffag11/eefefbffffbbbg147/bfbefabefeffbfbffbeefff",
  "eg12/aefffebfffffbbffffeafefffbffffffbffbffffffefbg23/bffag20/bffaffffffbffffbdfffdg10",
  "/dfdfffdffdffdg20/dffdddg22/dddfffdg23/dg10/dffffffddfffdffffffffdfffffffeefefefeeffff",
  "ffffeeffeg27/eeg20/efffeffffeeg32/eg176/bfbfffffffffbg23/bfffffffbfffbfffffffbffffffff",
  "fbfffffbg29/bg35/bg146/ecdfbffd9fdfffdfffffff9g11/eefefffffeffbbffbfeeffffffffbfbfbf9f",
  "ccffdfdfbfdg20/9efdfffffffffaeg10/acffffbfff99bfdg16/df9defffffffdfdg12/afeeff9ffffdff",
  "fffffbffffbbfffbf8fcf9cdbeg33/dacg11/efbf9bfff9bfffbg288/"]

/-- Packed bitset 11 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask11 : Nat := sunMask% [
  "g36/bfbfffbg85/bg18/dffffffbffffdfdfffffdg47/dg34/bdg15/dg180/dfdfffffdg11/bfffbg29/df",
  "ffffdfffeg23/bg11/bg175/9ffbffffffffdg23/bbg28/bdfdfeg39/dfffffdfffdg42/bg24/dfffbbg24",
  "/dg53/9g12/bebfffffffbffefbffffffbg26/eg22/befeg38/bg12/efag18/bbg16/bffffdffffffbfbff",
  "fbfbfbffffffffag13/dfdf9bffdg25/dffddffffffffbffffdffddfffcfbfdg17/efffffffffdg61/efff",
  "eg44/edfefdg161/eg15/dg14/bffbg13/eg22/eeeg47/affag179/dg27/eddg21/edffffeg34/efffffff",
  "fdg30/dffcg38/eefeg20/effeg24/9g41/bfaaffbg29/bfefeffffffefffag19/eg83/eg24/bfffffbg28",
  "/eg30/bg22/eg52/bfffffafffffffffbg23/dffefeg20/bffdfffffffeag12/eg16/aeg36/bfeffffffff",
  "ebffbg19/efeg38/ag12/efefbg154/bffefffefffffffffbg36/eafeg20/eg211/eefffeg65/efffeffff",
  "feg32/eg178/bg33/bg11/bg17/bg222/bg17/9g29/eg11/bffffffdg29/9g25/cg29/df9dffffffffdg14",
  "/efeg28/8fcf9cdfeg33/dag16/9g298/"]

/-- Packed bitset 12 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask12 : Nat := sunMask% [
  "ffffffeffdg12/bdg14/bg17/eeg14/9fbdbfffeffeg18/effeafffeeffcfaffcffedefffaeg10/bebeffe",
  "cffffaefffdfdfdffffadg14/bg16/eeeeefffffffdadfcfdbdbg14/deffcffffffffbeaffceefffeaffef",
  "dedeg169/bfbfffbg11/9g11/bg17/bfffdg14/dffdfddg10/9dffdg20/dbg16/dg156/af9ffffdffdfffd",
  "fbfffaabg11/bfffbbg24/9dfdbf9dbfbfcdg28/ddfdfdddafffedfdedfffffffdffbg15/edfffdfdfdfff",
  "cg34/ecfag11/9fffffbffeffeg19/afffefcecfcfffffffdedfdf9ecfcfbffffffedfaffbeaffffeffbff",
  "ffbbffeaabg11/bfbfbg13/afffeg17/bg37/efbg25/bfffff9fbffffffdffddg18/bfffbbg24/bbeffa9d",
  "ffbdg11/efbefeffffffffeffefffeffedceffafdffddfafff9fdfffffbffbaffedcfffedfffffdfdg39/d",
  "g10/edeffffffffdfffefffffcffeffeg13/dfffcg10/efffedccfdfffffdeddeffeeffffffffdffdfdfff",
  "ffffffdg26/eeecfeg12/dffffdfceg21/eefefffceffcffffffecfffffeecfcffffffffeffeffffffefee",
  "ffd9ffdbfffc88g30/eaeddaffffffdffdf8ffffffeeefffdffffdg23/efffffffeffeg14/baeg148/eeff",
  "efefffffffddfffffcg30/efeefeffffffeeefdcffffdfeffffeffffffffeffefffffffffefefefffcefef",
  "fffffffdg14/eedffffc8fffffffdffdg11/dg26/eefeg20/eg11/dg11/effeafffffffcfffffeffddg16/",
  "effffeeffafecffffffffbffc9cg16/bg14/beceg20/dfffffffffcf9fffeg10/bffdecffefefffffedfdf",
  "feffcfffffffdfeg10/eefffbffffffffag17/bg14/beffbffffffffeffbg19/befbbg10/afffeeffffeff",
  "fffefeg16/ebbffffcfffffffddfffdg40/dfffffffcceffcffffffcfeffefffffeffefeg14/eeefecceff",
  "cffefcdfdfeccfffffffffedefffdcffffffffdffdffffdcg32/efdg17/ddfceefffdfffffddg10/eeffef",
  "fdffffedefffecffeffdedcffffffffdfddg10/eg48/eeffffffefffeg21/effeffffffeffeefffffffefe",
  "ffeffffffffeeeg15/eeeffffcffddfdfffffeeedg29/eeeceeffffffffefecffffffcg10/cddeffcfffff",
  "ffefffefeeffeffffffedeffdfceceeg28/dfffffdg47/dfffffdfffffffdfffffdfffdg19/dfffffffffd",
  "fffffdg11/dg291/bfffffbffffbfffffffffbg16/bbg13/bfffbg10/bbg19/bbfbbffffffffbg22/bfffb",
  "fbbfffffbfbg147/efdfbfacffd9ffdfffffff9ffdg26/baedffffffff8faf9fddffdfffffffdffffff9ff",
  "bfffffffebfffffceeg22/bfbfffbf9fffacffffecff99fdfb9ffefbfffdg27/bfdfbffffffaafffbfdfdf",
  "9eefffffffffdddfffdg14/effffdbff9eeefffffaefbf9fffffbfffbg288/"]

/-- Packed bitset 13 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask13 : Nat := sunMask% [
  "g22/bdg14/bg37/bg29/bg12/dffffffffbg11/bfbffffdg105/dg11/dfdg188/9g29/bg24/dg10/bfffdg",
  "38/dg156/afdffffdffffffffbfffbbbg11/bfffbbg24/9ffdbfffbfbfcg30/dfdfdddfffffdfdffffffff",
  "fdffbg16/dg11/dg35/eg13/bfffffbg25/bg17/dfffdfffffffbfffffffffbffbeeg19/bg29/efffeg55/",
  "eg27/bfffffffbg29/bfffbg25/bfefffffffbdg36/dfffffffffddfffff9g11/bffefcffffdg58/edeg21",
  "/eg35/edfdfdfffffdefdg168/9g31/eeg21/eeeg58/bag149/eg20/dg44/eg44/dg11/dg14/effffffccg",
  "49/eefeg20/eg27/bfffffffeffffffffddg21/efffeffcg11/dbg32/befeg20/dg31/cg11/dg29/eg30/b",
  "g15/eg11/effbg20/efbbg10/bg105/efffffffffcg13/eg16/efeffccfffdfffffdfffffdg67/eg22/cee",
  "g33/eg12/deg13/dg10/eg48/efffffffefffeg43/eg13/eeg16/efeffffcg14/dg43/efefffffffdg13/e",
  "ffdg13/eg15/dffecg90/dg17/dg19/dfffffffffdg601/bffcg14/9g29/baefffffffff8faf9g32/bffff",
  "fefeg22/bfffffbf9fffag15/9g47/bffffffdfffffeg35/dg17/9g298/"]

/-- Packed bitset 14 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask14 : Nat := sunMask% [
  "9fff19ffff511fff91ffff7f1fff911fffff1ffff1ffffffdfff771fff117fff559fff1fffffff3fff113f",
  "ff3f1fff511fffff1ffff7ffff7f5fff57dfff551fff1f1fff153fff33f1fff1f3ff73f5ff55f1ff7ff1ff",
  "31f1fffffbff33fffff7f1ff13f5ff11f5fff5fffffff9fff1f1ff11f7ff33fbff77f1fffffffff7g10/13",
  "f1ff1ff9ff91f1ff19f1ff19ffffff51ff5333ff73f1ffff33ff3331ffff11ff175ffff715ff5f11ff1bff",
  "ffff91ff1ff9fff311ff1bffffff11ff5333fffff3fff7ffff7ff3fff311ff1319ff1f11ff1f13ff1bdfff",
  "fdfffff5ffffff5fffff5ffffd5g16/77ffff75ffff77fffffdg11/5ffff55ffff55ffff55fffff5g17/5f",
  "fff55ffff55ffff55fffff91fff15fff5f51ffd15fff7f11fff155ffff11ff51fffff711ff5311ffd1ffff",
  "ff9fff5f19fff111ffd1ffffff31fff315ffff1ffffff3ff7f13ff5311ff71ffffff55ff5555ff57d9ff99",
  "51ff59f1ff1151ff7f9fff1191ffff11ff113ffff311ff1311ff1131ff11ffffff19fff111ff111dff1155",
  "ff5511ffff13fff7f1ff5fffffff11fff119ff1111ff1f37ff33f3ff3ffffffff3fffff3fffff3ff3ff3ff",
  "fff3ff3ffffffff3ff3ff3ff3ff3ff3ffffffffbfffff3ff7ff7fffff7ff7ff3fffff3ffffffff7fffff3f",
  "fffffffbffbff3ffbfffffff91ff1951fff133ff3bd9ffff99ff1191fffff1ff511ffff3fbffbb11ff3333",
  "ff1999ff9f59fff51fff1915ff1171ff51f1ffff13fff7f1ff5f13ff9333ff333bff7355ff55f9ff9991ff",
  "11ffffff75ff5551ff7f11fff111ffff11ff1f1ffff333ff3311ff11b1ff1191ff1fffffff11ff1115ff11",
  "11ff5119ffff13fff7f5ff5f13ff9311ff119bff99f9ff111fff11d5ff5751ff599fff9951ff7f33ff331f",
  "ffff55ff551ffff317ff13f1ff9131ff1193ff3f99fff911ff5555ff91dfffdd19ffff9bfffff1ff5f13ff",
  "1f1fff1319ff9199ff1155ffd591fff5ffffff51fff5f3ffff15fff59fffff31fff51ffff715fff711fffd",
  "31fff5b3ffff19fff515fff5f5fff555fff55fffff33fffff1ffffdfffff31fff519ffff11fff511fff5ff",
  "ff117fff597fff117fff7f3fff193fffff7fff11bffffb3fff533fff113fff13ffffff3fffffffff113fff",
  "1f3fff513fffff3ffff7ffffdf3ffff3ffff11ffffdd7fff333fff5191fffffbffff11ff3f55ffff11ff3f",
  "f3ffff15ff3f1fffff33ff3f31ff3f3fff3f91ff3f5dffff11ffbf15ff3f31ff7ff9ffff5ffffff1ff7fff",
  "ffff15ff3f19ff3f31ff3f13ff3f91ff11d9ffd995fff1f1ff7fffffff11g10/3ffff3ffffff11ff1131ff",
  "1391ff1f59fff911ff1115ff1f19ff7133ffff13fffff1ff5f1fff5311ff31f9fff131ff1111ff11ffffbb",
  "f5ff5ff5ff13f5ff7ff7ff55f5ffffffff11fffffbf5ff13ffff11f5fff1f5g11/5ff11f5ff51f5ff53f5f",
  "ffff7fff7fdffdff7ff93f7ff11ffff11f5ff91f7ff11g144/9fff1ff1ff5311ff1151ffff15ff1155ffff",
  "11ff151ffff391ff1711ff1131fff193ff9f19fff111ff1115ff51ffffff11ffff1ffff7f5ff5f9bff9bff",
  "ffff19ff11ffffff39ff1g145/b3ff1153fff1ffffff53ffff13ff1113ffff9bff991ffff333ff3333fff1",
  "33fff1ffffff1bffff17ff995fff1113ff5113ffff13fff7f3ff5f53ff1313ff5f3bff339bff99f3ff11ff",
  "fff15fffd11fff915fff7f9fff995g11/5ffffb1fff131fff113fff119fff1ffffff13fff111fff135fff7",
  "51fffff9ffff7ffff5ffffff31fff113fff33dfff9b1fff11d5ff5553ff515fff1151ff7fd9ff9951ffff5",
  "1fff35ffff351ff1371ff99f3ff11d1g10/55ff1f55ff1f55ff5551ffff53fffff1ff5f53ff1fd9ff995df",
  "f1151ff11fffffff5ff55f5ff55f5ff55f5g11/7g15/7ffff57fdffddfffffff5ff7ffffff5fdff55f5ff5",
  "5f7ff55f5fffff7fff7f5ff5ff7fff7f5ff5ffdff57f5ff55f5ff55f5ff55ffff5ff1ff11f9ff7ffbffd9f",
  "1fffff1ff11fffff3f3ff37f5ff11f1ff51ffff1ff9fff1f1ff11f5ff11f1ff51f3fffff3fff7f3ffdff3f",
  "f1bg10/1ff9ff99f1ff19f5ff5575ff55f5ff5575ff7ff5ff5775ffff75ff557ffff7ffffff7fff5f75fff",
  "5f5ff5f7dfff575ff5775ff5575ff5575fffff7fff7f5ffff77ffd777ff7fffff5575ff5575ff55bfff737",
  "fff7f3fff337fff7f3fff333fffff3ffff33ffff37fff33bfff333fff33ffff3f3ffff7bfffbbg10/737ff",
  "fff3fffffffff7f3fff33ffffff3fff33ffffff3fff33ffff3377ff7b37ff337fff7f37ff3337ffff77fff",
  "73fffff37ff3337ff7337ff33b7ff3f3ffff3f7fff337ff3fffffff37ffff37fff7f7ff7f37ff3337ff333",
  "fff333fff733fff33f9ff11ffffff19ff3159ff7f3bfff319ffff19ff559ffffb79ff1319ff1139ff11bbf",
  "f3f1dfff119ff135dffd519ff51b9ffff1bfff7f9ff7f1bff9f19ff3919ff5959fff119ff5191ff93d1fff",
  "991ff13d1ff7f93ff1f9dffff91ff959ffff791ff1391ff51b3ff3bb1ff1fddfff591ff1195ff1197ff519",
  "1ffff93fff7f9ffdfffffff91ff339fff11d5ff5f91ff15d9ff1959ff5919ff9959ff7f5fff1f5dffff3bf",
  "f3bbffffb99ff5b9fffbbf9fff999ff1f19ffff19ff191dff19fdff5d3dffff9bfffffbff5f1bff5bfbfff",
  "9f9ff1919ff1999ff199fff91d1ffd399ff91d9ffff91ff91b5ffffdfff9fdffff3bfffb391ff91b1ff919",
  "1ffff99fff1f9ffdd9fff9f99ffd3b3ffff93fff7fdffdf93ff93d5ffd59bff91f3fff191ff99"]

/-- Packed bitset 15 in the quad geo8r11pos x certificate. -/
noncomputable def certificateQuadGeo8R11PosXMask15 : Nat := sunMask% [
  "9fff11ffff511fff11ffff7f1fff111fffff1ffff1ffffff5fff571fff117fff559fff1fffffff1fff113f",
  "ff3f1fff511fffff1ffff7ffff7f5fff575fff551fff1f1fff113fff33f1fff1f3ff73f5ff55f1ff7ff1ff",
  "11f1fffff3ff33fffff7f1ff13f1ff11f5fff5fffffff9fff1f1ff11f7ff33f3ff73f1fffffffff7g10/13",
  "f1ff1ff9ff11f1ff11f1ff11ffffff51ff5333ff33f1ffff33ff3311ffff11ff135ffff711ff1f11ff13ff",
  "ffff91ff1ff9fff311ff13ffffff11ff5333fffff3fff7ffff7ff3fff311ff1319ff1f11ff1311ff13dfff",
  "fdfffff5fffff75fffff5ffff55g16/77ffff75ffff77fffffdg11/5ffff55ffff55ffff55fffff5ffff7g",
  "12/5ffff55ffff55ffff55fffff91fff15fff5f11ff515fff7f11ff5155ffff11ff51fffff311ff5311ff5",
  "1ffffff9fff5f19fff111ff51ffffff11fff311ffff1ffffff3ff7f13ff5311ff71ffffff55ff5555ff579",
  "9ff9951ff51f1ff1151ff7f1fff1111ffff11ff113ffff311ff1311ff1131ff11ffffff19fff111ff1115f",
  "f1155ff5511ffff13fff7f1ff5fffffff11fff119ff1111ff1f33ff33f3ff3ffffffff3fffff3ff7ff3ff3",
  "ff3fffff3ff3ffffffff3ff3ff3ff3ff3ff3ffffffffbfffff3ff3ff7fffff7ff7ff3fffff3ffffffff7ff",
  "fff3ffffffffbffbff3ff3fffff3f91ff1151fff133ff33d9ffff11ff1111fffff1ff111ffff3fbffbb11f",
  "f1331ff1199ff9f19fff11fff1115ff1111ff51f1ffff13fff7f1ff5f13ff1333ff333bff3355ff55f9ff9",
  "991ff11ffffff55ff5551ff7f11fff111ffff11ff1f1ffff333ff3311ff1131ff1191ff1fffffff11ff111",
  "5ff1111ff5111ffff13fff7f5ff5f13ff1311ff1199ff99f1ff111fff11d5ff5751ff519fff9951ff7f33f",
  "f331fffff55ff551ffff311ff13f1ff1131ff1191ff3f99fff911ff1115ff11dfffdd11ffff9bfffff1ff5",
  "f13ff1f1fff1319ff1111ff1155ff5591fff5ffffff11fff5f3ffff11fff59fffff11fff51ffff711fff71",
  "1fff531fff5b3ffff19fff511fff5f5fff555fff55fffff33fffff1ffffdfffff11fff519ffff11fff511f",
  "ff5ffff117fff513fff117fff7f3fff113fffff3fff11bffffb3fff133fff113fff13ffffff3fffffffff1",
  "13fff1f3fff513fffff3ffff7ffffdf3ffff3ffff11ffffdd3fff333fff1191fffffbffff11ff3f55ffff1",
  "1ff3ff3ffff11ff3f1fffff33ff3f11ff3f3fff3f91ff3f5dffff11ff3f15ff3f11ff7ff9ffff5ffffff1f",
  "f7fffffff11ff3f19ff3f11ff3f11ff3f91ff11d9ffd911fff1f1ff7fffffff11g10/1ffff3ffffff11ff1",
  "131ff1391ff1f19fff111ff1115ff1f11ff7133ffff13fff7f1ff5f1fff1311ff31f9fff111ff1111ff11f",
  "fffbbf5ff5ff5ff13f5ff7ff5ff55f5ffffffff11fffffbf5ff13ffff11f5fff1f5g11/5ff11f5ff11f5ff",
  "53f5fffff7fff7fdffdff7ff13f5ff11ffff11f5ff11f5ff11g144/9fff1ff1ff5311ff1151ff7f11ff115",
  "5ffff11ff111ffff311ff1311ff1131fff191ff1f19fff111ff1115ff11ffffff11ffff1ffff7f1ff5f9bf",
  "f9bffffff19ff11ffffff11ff1g145/93ff1153fff1ffffff53ff7f13ff1113ffff9bff991ffff333ff331",
  "3fff133fff1ffffff1bffff13ff111fff1113ff5113ffff13fff7f3ff5f13ff1313ff1f3bff339bff99f3f",
  "f11fffff15fff511fff115fff7f9fff995g11/1ffff31fff131fff113fff119fff1ffffff11fff111fff13",
  "5fff751fffff1ffff7ffff5ffffff31fff113fff339fff9b1fff11d5ff5551ff515fff1151ff7fd9ff9951",
  "ffff51fff35ffff351ff1351ff11f1ff11d1g10/51ff1f55ff1f55ff5551ffff53fff7f1ff5f53ff1fd9ff",
  "9959ff1151ff11fffffff5ff55f5ff55f5ff55f5g11/7g15/7ffff57fdffddfffffff5ff7ffdfff5f5ff55",
  "f5ff55f5ff55f5fffff7fff7f5ff5ff7fff7f5ff5ffdff57f5ff55f5ff55f5ff55ffff5ff1ff11f1ff7ff9",
  "ff99f1fffff1ff11fffff3f3ff33f1ff11f1ff11ffff1ff9fff1f1ff11f5ff11f1ff51f3fffff3fff7f1ff",
  "5ff3ff13g10/1ff9ff99f1ff11f5ff5575ff55f5ff5575ff7f75ff5775ffff75ff557ffff7ffffff7fff5f",
  "75ff75f5ff5f7dfff575ff5775ff5575ff5575fffff7fff7f5ffff77ff5777ff7f7fff5575ff5575ff55bf",
  "ff337fff7f3fff337fff7f3fff333fffff3ffff33ffff33fff333fff333fff33bfff3f3ffff3bfffbbg10/",
  "737fffff3fffffffff7f3fff33ffffff3fff33ffffff3fff33f7ff3377ff7337ff337fff7f37ff3337ffff",
  "77fff73fffff37ff3337ff3337ff33b7ff3f3ffff3f7fff337ff33ffffff37ffff37fff7f7ff7f37ff3337",
  "ff333fff3337ff333fff33f9ff11ffffff19ff1159ff7f3bfff319ffff19ff119ffffb19ff1319ff1139ff",
  "11bbff3f19fff119ff135dff5519ff5199ffff1bfff7f9ff7f1bff1f19ff3119ff1119fff119ff1191ff13",
  "d1fff191ff13d1ff7f91ff1f99ffff91ff119ffff391ff1391ff11b3ff3391ff1fddfff591ff1195ff1191",
  "ff5191ffff93fff7f9ffdfffffff91ff339fff11d5ff5f91ff1199ff1959ff5919ff1959ff7f1fff1f5dff",
  "ff3bff3b9ffffb19ff1b9fffbbf9fff999ff1f19ffff19ff191dff19fdff5d19ffff1bfffff9ff5f1bff1b",
  "f9fff9f9ff1919ff1919ff199fff91d1ffd391ff91d1ffff91ff9191ffff9fff9f9ffff3bfffb391ff91b1",
  "ff9191ffff99fff1f9ff999fff9f91ffd3b3ffff93fff7f9ffdf93ff93d5ffd599ff91f1fff191ff91"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R11PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R11PosXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R11PosXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R11PosXMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R11PosXMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R11PosXMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R11PosXMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R11PosXMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R11PosXMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R11PosXMask9
private noncomputable def m9 : Nat := (sunMask% ["g4320/"])
private noncomputable def m10 : Nat := (sunMask% ["g4320/"])
private noncomputable def m11 : Nat := (sunMask% ["g4320/"])
private noncomputable def m12 : Nat := certificateQuadGeo8R11PosXMask10
private noncomputable def m13 : Nat := certificateQuadGeo8R11PosXMask11
private noncomputable def m14 : Nat := (sunMask% ["g4320/"])
private noncomputable def m15 : Nat := (sunMask% ["g4320/"])
private noncomputable def m16 : Nat := (sunMask% ["g4320/"])
private noncomputable def m17 : Nat := certificateQuadGeo8R11PosXMask12
private noncomputable def m18 : Nat := certificateQuadGeo8R11PosXMask13
private noncomputable def m19 : Nat := (sunMask% ["g4320/"])
private noncomputable def m20 : Nat := (sunMask% ["g4320/"])
private noncomputable def m21 : Nat := (sunMask% ["g4320/"])
private noncomputable def m22 : Nat := certificateQuadGeo8R11PosXMask14
private noncomputable def m22c0 : Nat := certificateQuadGeo8R11PosXMask15
private noncomputable def m23 : Nat := (sunMask% ["g4320/"])
private noncomputable def m24 : Nat := (sunMask% ["g4320/"])
private noncomputable def m25 : Nat := (sunMask% ["g4320/"])
private noncomputable def m26 : Nat := (sunMask% ["g4320/"])
private noncomputable def m27 : Nat := (sunMask% ["g4320/"])
private noncomputable def m28 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [52553, 195211, 93943, 43541, 34372, 78790, 63095, 78805, 78876, 314910, 78835, 34625, 78940,
    332, 78944, 103092, 104056, 42530, 10222, 10238, 78902, 52698, 79087, 541, 78975, 69789,
    79039, 69873, 79120, 782, 45918, 79299, 42701, 79216, 180206, 79187, 189441, 79324, 79347,
    37797, 79367, 125191, 79253, 79269, 727, 195217, 49386, 243560, 79465, 79388, 104280, 100862,
    300183, 79526, 79418, 42769, 27427, 676, 34843, 44006, 79785, 10993, 79923, 64584, 44749,
    80581, 70502, 12326, 300276, 123204, 79983, 1703, 80345, 1560, 80101, 37915, 35274, 1735,
    35246, 80380, 80470, 80271, 280968, 107905, 79856, 52658, 53863, 79753, 39474, 340878, 70240,
    11644, 43764, 412984, 79834, 1062, 165973, 150477, 43962, 80154, 217591, 79855, 150484,
    236148, 375421, 39435, 52915, 79769, 115736, 79814, 299048, 79738, 10940, 61742, 79993,
    199633, 103240, 35431, 80015, 80026, 198326, 299140, 80563, 70721, 344024, 11338, 80522,
    150632, 80480, 39858, 95313, 35833, 80550, 115812, 80451, 49995, 267661, 35901, 80431, 80447,
    220404, 189316, 81017, 228331, 325018, 80778, 82342, 13214, 167336, 82409, 65342, 81459,
    152171, 81475, 80821, 140621, 80844, 228097, 13372, 80890, 244027, 73156, 148980, 80916,
    116622, 81689, 54763, 247857, 29437, 81711, 80675, 210971, 81065, 116140, 81092, 81110, 80799,
    80803, 71132, 71580, 81198, 81231, 81914, 67134, 50035, 268264, 95581, 82026, 82956, 68680,
    55661, 71404, 112717, 14942, 163137, 4082, 13233, 82394, 82416, 83040, 268563, 355371, 48358,
    81497, 254980, 31010, 97633, 80867, 81554, 105368, 138744, 81663, 114941, 46762, 123309,
    354414, 43022, 81162, 46315, 2568, 81174, 364376, 12825, 52929, 81882, 13745, 71654, 222806,
    346241, 54131, 68605, 84367, 84377, 151453, 103639, 81322, 164024, 161870, 187100, 167069,
    82911, 404027, 82005, 39978, 82924, 280114, 82943, 237057, 4004, 13028, 14004, 82159, 14899,
    200248, 82171, 82179, 343400, 82201, 84394, 95812, 71386, 82988, 82287, 83020, 14171, 168542,
    96516, 341080, 261405, 81519, 81530, 82460, 73130, 81589, 44868, 131634, 84453, 261914, 16503,
    73270, 167438, 294530, 165864, 131745, 170795, 83275, 239705, 82595, 118041, 83418, 84668,
    84684, 96916, 97976, 82633, 73616, 241351, 259270, 83887, 83900, 85263, 378132, 140962,
    253565, 319361, 84147, 67615, 82796, 31914, 131473, 248241, 206210, 242843, 81638, 325691,
    85605, 54791, 82825, 81753, 200068, 252769, 82857, 81808, 81136, 29698, 229474, 82307, 236619,
    53031, 243812, 97691, 83093, 84476, 84490, 72289, 84502, 72331, 188458, 84515, 83158, 82524,
    290920, 356839, 170808, 270146, 31250, 82581, 83306, 300116, 404046, 84592, 83360, 73450,
    3089, 300344, 131927, 229086, 55828, 82611, 180980, 181417, 83513, 82661, 83542, 205954,
    84812, 4391, 270209, 105592, 229547, 310504, 73789, 312202, 194247, 83637, 137447, 83685,
    189884, 259753, 83706, 82703, 252902, 190453, 3507, 83808, 144286, 83824, 325199, 83936,
    304958, 143607, 40435, 85292, 15979, 83983, 123835, 397860, 294679, 84005, 65279, 239917,
    30397, 82767, 236977, 16115, 181617, 260099, 16203, 48589, 74053, 85482, 85493, 47170, 84181,
    35805, 84208, 85536, 181209, 201537, 117342, 208994, 81728, 84421, 217975, 95588, 40805,
    147660, 83107, 84570, 151687, 84586, 126136, 180952, 84613, 128689, 198622, 126199, 85669,
    84726, 311175, 166349, 117736, 187801, 84847, 74547, 190189, 84880, 83625, 261633, 41117]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [49194, 85706, 171191, 85743, 4729, 83651, 218367, 105709, 351659, 38419, 96946, 105128, 268696,
    147809, 288125, 68767, 85034, 162363, 55308, 178372, 85161, 85178, 281620, 55345, 244114,
    83933, 31752, 310292, 85305, 85318, 85328, 85369, 84064, 17522, 67319, 62510, 85420, 17598,
    84170, 218487, 137656, 47158, 84203, 84250, 43335, 153618, 116607, 84300, 112900, 84330,
    96658, 322750, 290900, 83318, 84716, 72496, 140802, 15271, 84773, 126237, 65224, 185996,
    36504, 260289, 190404, 105048, 14487, 367388, 31470, 372513, 82684, 84975, 29070, 85017,
    85786, 82710, 83760, 85050, 85059, 30272, 85093, 152023, 85119, 50282, 55319, 83840, 85235,
    144407, 3609, 141069, 85577, 5294, 85886, 415891, 85920, 85967, 147933, 85990, 177508, 288385,
    171365, 352043, 300726, 86026, 86042, 300762, 32056, 368923, 390743, 86062, 404059, 86080,
    32093, 86112, 190768, 405768, 383192, 196768, 378875, 292562, 390801, 86220, 86287, 213006,
    391618, 86294, 197802, 237246, 86339, 329966, 237253, 419721, 182037, 18596, 237305, 127142,
    182052, 105844, 404084, 300804, 327541, 255019, 86442, 86463, 118497, 432035, 274152, 248296,
    145101, 404142, 410679, 145115, 182173, 182182, 206875, 86499, 86515, 106017, 270455, 427364,
    86576, 86607, 413054, 315239, 86633, 86704, 242973, 86803, 414082, 171771, 86918, 263038,
    315277, 86956, 86965, 305521, 87075, 270677, 87109, 87129, 87151, 87161, 267380, 249677,
    126527, 145832, 202281, 87253, 87289, 333856, 87372, 87379, 87413, 251385, 62593, 127950,
    260183, 224187, 296075, 210034, 57723, 332231, 194657, 242570, 74596, 318065, 87760, 87797,
    327804, 227179, 87814, 221264, 368956, 291070, 320898, 330846, 87871, 346869, 87887, 420287,
    87891, 419437, 390888, 411357, 224557, 87973, 263683, 172331, 88016, 432273, 88044, 88053,
    88095, 88102, 172365, 274978, 102612, 88134, 88153, 296466, 88170, 214385, 119198, 119206,
    427419, 358348, 275027, 88195, 119271, 253230, 253240, 422898, 430616, 404356, 129554, 88272,
    88333, 313677, 75305, 75321, 88374, 21057, 183205, 88389, 88409, 7328, 352798, 88435, 88454,
    360610, 7415, 88505, 88520, 75530, 88547, 338667, 345091, 165043, 178495, 346504, 196936,
    251949, 361722, 404408, 88954, 58738, 110769, 88998, 89045, 404417, 214670, 89103, 271865,
    154718, 289243, 345331, 403319, 372959, 186135, 343540, 267506, 165127, 411928, 403332,
    343889, 89215, 89226, 264165, 89276, 306651, 89308, 165230, 124230, 155019, 89398, 306750,
    89417, 89471, 89491, 395818, 89504, 89529, 283702, 340210, 89590, 275896, 354500, 108132,
    89619, 339054, 357044, 89690, 89734, 89744, 89760, 332842, 275953, 348465, 89813, 89836,
    411523, 324212, 89852, 419785, 128206, 198040, 22820, 155307, 129280, 89951, 89952, 89974,
    365325, 380740, 76364, 76371, 228754, 22903, 90163, 8411, 264365, 90195, 90213, 90230, 90259,
    90281, 90293, 348273, 23133, 388593, 120780, 243052, 342094, 76608, 90432, 51698, 292923,
    348312, 90485, 90538, 90591, 194926, 366317, 90646, 90675, 174150, 37277, 90709, 37281,
    195085, 184436, 249940, 176983, 90825, 307384, 90860, 23723, 221006, 433255, 328776, 368029,
    264723, 222171, 68062, 339319, 403575, 91020, 91037, 91055, 361084, 342353, 312548, 91094,
    91130, 91146, 178694, 289636, 91200, 102877, 396632, 377425, 246338, 307515, 91260, 210443,
    361164, 264926, 278692, 246377, 216084, 392893, 225560, 250085, 249242, 169078, 265015,
    349790, 364051, 91461, 77157, 197446, 267568, 91497, 45041, 77173, 404589, 91516, 121659,
    102893, 403004]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [259540, 91610, 42088, 91632, 9864, 307863, 91683, 91699, 257734, 91770, 281963, 379693, 363448,
    379703, 349910, 187987, 356507, 417355, 91881, 385912, 91903, 77731, 307979, 91957, 47857,
    91993, 92010, 92044, 92051, 92083, 431624, 404667, 92227, 129297, 92249, 221883, 404702,
    412417, 394266, 238717, 371457, 403097, 150219, 336905, 324644, 129633, 78185, 92399, 92410,
    92421, 122148, 227640, 92537, 156939, 325640, 260512, 432021, 33876, 142592, 25478, 255311,
    92592, 279760, 386504, 78408, 78422, 345883, 324743, 92674, 92693, 92758, 92771, 92812, 92819,
    249439, 111150, 359101, 292786, 383377, 52264, 216973, 401787, 169120, 92905, 92924, 366869,
    432438, 162934, 284456, 279838, 175278, 404766, 25752, 412465, 420854, 108238, 392027, 93061,
    350870, 269575, 93141, 93158, 93177, 93200, 93241, 427954, 319199, 176798, 122677, 93337,
    93385, 100388, 239288, 404808, 248186, 93445, 217219, 404817, 266055, 100439, 93548, 93558,
    374583, 93579, 404844, 386036, 150229, 387081, 93603, 93637, 169384, 387265, 239383, 93686,
    93706, 372154, 26245, 235627, 141959, 149883, 93772, 124353, 106932, 354939, 371122, 93820,
    404871, 93883]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [26619, 53385, 100613, 315671, 102995, 298909, 100649, 63083, 83, 66769, 43575, 93973, 93930,
    9992, 69636, 34326, 69617, 34387, 43609, 43851, 94240, 205394, 205422, 69676, 48217, 48459,
    285428, 94230, 94076, 169410, 108737, 275, 34674, 94288, 27229, 34751, 123074, 94060, 38937,
    34423, 100693, 94095, 268013, 503, 94154, 340020, 66891, 100841, 293739, 104185, 38926,
    100656, 27246, 34796, 109191, 112101, 125475, 208465, 270382, 104076, 48158, 26716, 299000,
    104090, 37815, 39497, 277816, 34775, 94006, 70009, 269883, 43877, 125521, 46035, 316927,
    322193, 196125, 52879, 93996, 42846, 49312, 34959, 42686, 353, 236080, 111838, 45732, 94406,
    104124, 259173, 311031, 66974, 94933, 70042, 103272, 70123, 195838, 95365, 196135, 95436,
    44026, 95481, 11083, 266600, 104165, 233595, 282292, 69942, 97322, 96097, 53872, 210946,
    303704, 104099, 95064, 101112, 35187, 39525, 101065, 95624, 95142, 12027, 37975, 158945,
    109450, 109416, 94828, 104393, 312126, 310167, 94325, 395, 68479, 104748, 28052, 39130,
    101201, 101590, 70832, 49620, 49634, 281640, 101622, 49969, 70637, 101646, 101743, 95837,
    70591, 64755, 70657, 150731, 101580, 196094, 150972, 1646, 105251, 39885, 44097, 112377,
    104415, 80219, 101037, 48857, 357748, 96246, 128767, 180815, 113013, 104681, 151119, 206477,
    236539, 2231, 43069, 107933, 181707, 97285, 54062, 45225, 1624, 151060, 101018, 43750, 198636,
    27959, 96163, 104633, 314955, 136641, 195660, 104662, 294187, 49685, 71303, 104905, 151188,
    178014, 40111, 130221, 96736, 351906, 383534, 159371, 65560, 64224, 151843, 180748, 304881,
    190217, 105754, 85132, 110300, 190483, 188380, 109927, 227979, 137669, 262281, 127693, 84306,
    208978, 12189, 11122, 95227, 101609, 71039, 187040, 180236, 11910, 105292, 46782, 104805,
    200097, 104819, 103605, 101152, 163106, 101792, 359707, 176946, 180831, 194103, 54465, 28981,
    14987, 104947, 180847, 73168, 212194, 194132, 17912, 137170, 110140, 102060, 169984, 73362,
    244254, 147736, 72438, 278177, 107485, 116976, 83554, 40332, 48653, 67218, 170876, 84819,
    229557, 67294, 105676, 250489, 118117, 198241, 113365, 48942, 84981, 177947, 181491, 105100,
    132123, 161015, 335649, 322366, 137519, 309184, 206718, 395571, 405085, 102256, 176972,
    105804, 29202, 159554, 168686, 153645, 97251, 106086, 254736, 399665, 106099, 271026, 408499,
    106129, 108532, 271725, 414099, 102457, 333844, 106182, 106195, 6737, 359780, 191526, 428193,
    87727, 416011, 412896, 102581, 74708, 351761, 302776, 106277, 338536, 163493, 186089, 21177,
    114371, 88608, 289167, 334007, 119737, 407904, 323943, 110906, 306831, 106447, 231879, 106474,
    108151, 243018, 76670, 99599, 23323, 284010, 411965, 334126, 291975, 405175, 187677, 246232,
    307441, 99973, 349867, 60690, 359493, 187025, 33816, 319944, 279744, 333368, 135133, 122405,
    258147, 185387, 48022, 279822, 315558, 106854]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [107007, 525, 66335, 545, 94399, 205, 27281, 107091, 157869, 106975, 140013, 107811, 270744,
    45366, 38846, 10092, 311041, 39363, 70168, 10678, 111555, 79057, 45897, 79243, 104137, 220135,
    1767, 44069, 54101, 111575, 311009, 242099, 35417, 129995, 109989, 12267, 301778, 112176,
    43814, 288024, 178089, 28895, 185789, 107355, 79111, 45349, 44661, 80617, 80632, 196098,
    12000, 205851, 49967, 39658, 253601, 107123, 189128, 27462, 49413, 107142, 45271, 11812,
    344034, 72935, 95765, 81420, 217959, 13230, 163169, 54956, 38399, 244293, 193717, 279639,
    255331, 201310, 15539, 189361, 162012, 309169, 218434, 181526, 351019, 47119, 346801, 153029,
    168952, 249612, 182208, 392738, 230649, 171995, 21464, 411478, 90630, 174532, 134962, 107756]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [78816, 44722, 107007, 525, 66335, 545, 94399, 205, 157869, 106975, 11479, 107109, 27281,
    107091, 48869, 10651, 101077, 125767, 157918, 94576, 104137, 220135, 116237, 107215, 49874,
    1648, 43814, 189128, 288024, 107142, 178089, 13678, 253907, 200209, 71356, 107355, 110281,
    316727, 79111, 45349, 80496, 44657, 49967, 1746, 253601, 107123, 49413, 45271, 250631, 200145,
    72935, 164015, 96381, 211549, 95765, 97567, 151347, 14117, 13230, 54956, 159224, 107423,
    386717, 3114, 190160, 201310, 162012, 108450, 85150, 98192, 218434, 40407, 171067, 109958,
    69432, 107561, 50389, 249612, 84256, 3694, 107599, 241533, 230649, 171995, 254448, 298350]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [44722, 107007, 525, 26941, 545, 198416, 11479, 94399, 205, 94382, 107091, 157869, 107109,
    260909, 66917, 27281, 106975, 140013, 270744, 94844, 70168, 10542, 125767, 49594, 79170,
    45897, 1767, 10092, 94576, 220135, 111575, 178089, 311009, 109989, 12267, 112176, 43814,
    108885, 28895, 108841, 200209, 107215, 71356, 316727, 61560, 45349, 35866, 49874, 80617,
    196098, 39658, 253601, 114898, 107123, 189128, 49413, 108908, 344034, 200145, 72935, 211549,
    95765, 101769, 97563, 187428, 272471, 164059, 175882, 217959, 13230, 136997, 108972, 54956,
    46848, 244293, 107423, 3114, 190160, 151772, 181684, 189361, 162012, 85150, 218434, 181526,
    171065, 47119, 109958, 69432, 105205, 153029, 50389, 84256, 3694, 107599, 182208, 182506,
    230649, 171995, 120795, 292904, 211339, 134962, 366631]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [78816, 107007, 525, 69807, 66335, 129138, 107109, 94399, 205, 38812, 27281, 106975, 11479,
    35855, 150263, 107091, 157869, 107811, 45366, 63150, 10678, 109312, 64168, 101077, 94272,
    79243, 44069, 38846, 157918, 104137, 54101, 107355, 242099, 35417, 129995, 301778, 288024,
    103303, 13678, 116237, 253907, 280459, 185789, 110281, 100826, 79113, 80632, 12000, 72792,
    1648, 205851, 63616, 253601, 107123, 107142, 45271, 14808, 72935, 104870, 46341, 54329,
    164015, 96377, 13899, 95765, 151347, 268334, 81420, 217959, 13230, 220802, 125246, 54956,
    160951, 244293, 159224, 386717, 201310, 15539, 110246, 108460, 235694, 85150, 98192, 40407,
    351019, 109958, 317819, 69432, 346801, 107561, 168952, 249612, 84256, 392738, 241533, 230649,
    171995, 207304, 287750, 291749, 258821, 149769, 107756]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [93900, 69614, 26619, 53385, 83, 66769, 93930, 9992, 48158, 26716, 94076, 169410, 43780, 94170,
    124472, 94042, 94095, 268013, 94240, 205394, 94102, 208120, 69375, 196413, 277816, 34775,
    94006, 70009, 285428, 94230, 94399, 205, 93996, 42846, 94133, 27031, 94115, 209, 94154,
    340020, 109293, 160703, 94325, 395, 95066, 101112, 125475, 208465, 94639, 1001, 279256, 94730,
    269883, 70042, 103272, 43877, 217496, 49338, 208160, 193362, 186662, 79591, 10773, 293812,
    150434, 94828, 94672, 312126, 45732, 94406, 94933, 52770, 70123, 94560, 94801, 95203, 80219,
    48857, 95110, 95196, 61806, 28708, 95125, 95365, 196135, 68519, 95338, 44048, 71061, 11991,
    35979, 95624, 95142, 43927, 39545, 95381, 61720, 268466, 195838, 140312, 95642, 95436, 196001,
    95481, 95493, 97333, 169591, 188387, 39639, 11083, 250218, 198536, 132461, 36835, 95225, 1512,
    96138, 101611, 95705, 376052, 103563, 112934, 250631, 261520, 113015, 123599, 253907, 50525,
    200209, 2229, 107938, 14117, 103780, 320690, 282526, 66556, 113168, 117702, 65672, 65691,
    96048, 181725, 279408, 16222, 44339, 206178, 98422, 117349, 28066, 11122, 49874, 1648, 95664,
    187040, 357748, 96163, 189635, 96202, 189672, 1917, 96246, 136641, 96259, 72820, 95712,
    179355, 151421, 294219, 71797, 161906, 109526, 96495, 185913, 201681, 109740, 371270, 36324,
    130194, 73168, 411231, 159224, 72386, 95989, 73424, 244263, 3114, 162253, 83554, 30328,
    181707, 190483, 96047, 96998, 97024, 118143, 30358, 132497, 190309, 98284, 47097, 111694,
    97097, 97109, 158843, 248027, 41280, 158363, 17618, 113543, 18175, 5112, 252977, 74094, 30600,
    127693, 357489, 97270, 97285, 70694, 169236, 95686, 103521, 116069, 223141, 239607, 299175,
    243621, 248903, 139380, 97459, 96300, 223560, 164015, 96381, 211549, 97567, 96458, 40094,
    107360, 312862, 153099, 116741, 39785, 13303, 292466, 82492, 180833, 131572, 164494, 217828,
    31141, 302324, 273384, 83126, 84543, 405419, 17914, 143255, 107423, 29982, 147701, 386717,
    96793, 74384, 143949, 147736, 65124, 96890, 97942, 382700, 162231, 107475, 73654, 137274,
    85150, 319411, 98192, 222687, 96031, 175840, 56139, 327314, 62443, 132606, 218479, 98309,
    404900, 302683, 84129, 98378, 85456, 147573, 273269, 85564, 350913, 74126, 315069, 84256,
    3694, 170609, 190641, 221506, 250825, 212904, 196731, 41422, 357712, 282846, 351685, 288464,
    218667, 98608, 337998, 98661, 252998, 56720, 227047, 248995, 320277, 118618, 230649, 305758,
    411243, 114202, 211247, 251464, 32477, 305916, 392297, 171995, 182792, 315831, 172222, 98943,
    74888, 302776, 88074, 429423, 154174, 106293, 340430, 224797, 406485, 341805, 99062, 99077,
    99113, 186491, 99178, 395373, 89334, 99247, 110859, 192418, 335038, 99279, 8342, 114459,
    377707, 120348, 194879, 275932, 76312, 243018, 371741, 66710, 99520, 76561, 60184, 404989,
    99788, 384736, 297565, 121385, 99823, 156372, 184888, 99961, 329083, 24452, 350663, 77471,
    334427, 148576, 408353, 210577, 246935, 279111, 377223, 383329, 242772, 100428, 61398, 266126,
    100469, 100483, 106869, 111253, 100515, 211411, 398258, 359689]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [100613, 315671, 43575, 93973, 100649, 63083, 100826, 61560, 100693, 503, 205422, 69676, 78816,
    44722, 94316, 208494, 128487, 100789, 112234, 310120, 27246, 34796, 282292, 69942, 49312,
    42686, 109191, 112101, 34959, 353, 48217, 48459, 38926, 100656, 101580, 101077, 125767, 1646,
    12297, 112571, 43856, 109262, 80496, 53872, 101065, 210946, 12027, 1746, 104748, 39130, 44032,
    97322, 101203, 96097, 101561, 196094, 101590, 150972, 49620, 151003, 80594, 281640, 303704,
    104099, 49969, 101646, 104414, 101036, 180815, 166024, 223157, 112998, 103605, 39714, 13899,
    101168, 101769, 359707, 67175, 266996, 101398, 107933, 109804, 101973, 212727, 102158, 405275,
    66629, 70591, 28052, 45225, 1624, 70832, 49634, 101018, 101622, 39885, 27959, 260081, 2385,
    101699, 101139, 180467, 101743, 13678, 55627, 248889, 71356, 95837, 240993, 101964, 110140,
    102060, 73362, 244254, 293266, 395571, 405085, 188380, 178202, 102256, 176972, 47131, 140986,
    152980, 159554, 103861, 334916, 168686, 153645, 97251, 84306, 333844, 303342, 106182, 359780,
    6876, 191526, 102581, 429995, 306252, 163493, 334007, 407904, 41806, 306831, 108151, 306914,
    102757, 23323, 307441, 246444, 60690, 359493]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [9944]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9946]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9944]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 100649, 66769, 69636, 93930, 43575, 93975, 9992, 69617, 61560, 94133, 44722, 285428,
    112095, 27246, 66917, 48459, 69676, 198416, 104185, 293739, 94240, 34481, 205422, 100693,
    268013, 503, 34547, 94076, 94170, 34423, 107007, 26941, 108730, 48158, 94399, 340020, 128487,
    26716, 109191, 79170, 94288, 94154, 45349, 112103, 66891, 38926, 100656, 282292, 128539,
    94844, 69942, 277816, 129700, 34775, 395, 94497, 42846, 243163, 260909, 94115, 369523, 311031,
    79449, 95436, 111299, 303828, 94856, 220135, 282305, 37815, 43877, 196125, 95365, 61806, 993,
    150644, 49312, 269883, 52879, 49594, 819, 101114, 64516, 10835, 11479, 101065, 95624, 112319,
    43814, 150434, 52778, 70123, 101580, 115719, 112377, 94631, 124498, 95203, 94828, 97322,
    125767, 169591, 268466, 188387, 101646, 1746, 109416, 189128, 95064, 40569, 112175, 108737,
    150374, 210946, 104099, 109450, 112176, 80219, 312126, 101036, 220473, 70042, 96097, 112540,
    101622, 49967, 39885, 1240, 49413, 112406, 365079, 72970, 95837, 45225, 97306, 196001, 39130,
    39525, 140100, 96138, 1646, 44097, 63211, 12267, 27959, 107123, 311079, 96246, 72820, 222628,
    236539, 71315, 200209, 107215, 2229, 198536, 109526, 73168, 278093, 117702, 29243, 66629,
    97285, 70694, 35187, 11122, 95481, 150972, 49620, 49634, 112571, 49969, 108885, 189602,
    116069, 112624, 101699, 136641, 180467, 113013, 112661, 72935, 39714, 211549, 95750, 101792,
    209518, 71356, 266996, 101385, 235717, 113082, 180831, 194103, 159224, 170277, 35725, 196180,
    72451, 102158, 278177, 107475, 379428, 64224, 179592, 38450, 85132, 186598, 218434, 405085,
    188380, 227979, 294661, 47131, 164736, 159554, 181226, 50389, 316727, 67622, 70657, 28066,
    129966, 95225, 39545, 101018, 43750, 198636, 42876, 39658, 112608, 63741, 254673, 189672,
    54232, 104819, 177956, 14863, 101769, 71303, 112442, 97567, 322337, 2193, 2258, 359707,
    199259, 180833, 117501, 365502, 101964, 105404, 166838, 53049, 112767, 386717, 169984, 73362,
    244254, 96793, 96890, 72438, 3114, 181395, 50810, 162233, 167487, 126215, 137292, 73706,
    383534, 48653, 72546, 84819, 181684, 113279, 335617, 127133, 140850, 108049, 105676, 118119,
    113365, 55213, 280523, 181491, 211120, 137464, 132121, 190217, 56052, 218118, 152744, 309169,
    229809, 85150, 190483, 102256, 109927, 102291, 190309, 98280, 117867, 244148, 304609, 294712,
    337901, 111694, 109958, 113498, 388276, 248065, 179964, 16284, 74106, 5182, 168686, 206862,
    84256, 3694, 153645, 74240, 97251, 208978, 113622, 392062, 113817, 110416, 144967, 327560,
    105865, 305274, 107599, 18923, 355464, 86543, 113919, 106068, 106086, 133395, 243221, 399665,
    290429, 311473, 106129, 405531, 19339, 133526, 368402, 108532, 241494, 263065, 263092, 188725,
    230649, 114176, 114255, 335236, 305916, 392297, 359780, 6775, 172035, 182792, 207257, 421949,
    391297, 389503, 98890, 191526, 428193, 416011, 271167, 74649, 331503, 357610, 387756, 106277,
    340430, 406485, 88357, 253374, 114371, 32920, 306520, 400471, 99062, 407904, 257125, 275526,
    114458, 314039, 306914, 412176, 420942, 363282, 243018, 242244, 66710, 99520, 314139, 23323,
    307076, 284004, 203612, 163546, 23700, 369238, 264707, 162766, 346607, 377752, 246184, 165382,
    210838, 232326, 184800, 204196, 99973, 336820, 359493, 405448, 77493]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [298909, 9952, 83, 94230, 43851, 34411, 34751, 125517, 43609, 205394, 34674, 63589, 107091,
    27229, 94095, 275, 545, 63083, 114944, 311009, 123074, 94060, 106975, 100871, 158945, 299000,
    34959, 54103, 68242, 211448, 103272, 70832, 46035, 104090, 79057, 101201, 247821, 39326,
    101743, 169736, 100841, 44026, 1767, 28675, 196135, 95642, 150567, 160870, 28895, 115030,
    104905, 199883, 161906, 353, 28052, 195838, 80617, 53872, 196094, 61720, 162041, 293880,
    303704, 70637, 11083, 147435, 114908, 115847, 180236, 48857, 193516, 96163, 140592, 280882,
    103605, 101152, 108841, 367337, 175882, 151188, 176956, 178845, 164451, 107933, 54465, 96736,
    194132, 15125, 107423, 110140, 102060, 351906, 279639, 65560, 48942, 177947, 105754, 412514,
    181526, 17486, 383028, 334916, 5121, 127693, 228142, 182208, 237555, 145377, 392745, 133614,
    333844, 106182, 106195, 383729, 389410, 191475, 87727, 302776, 224797, 192003, 58763, 106447,
    292904, 115333, 321096, 346431, 187025, 43461]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9946]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat := [9946]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9946]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 63083, 83, 34326, 9992, 93973, 43573, 93930, 34387, 100826, 27031, 78816, 94230, 161245,
    34796, 150263, 48217, 205422, 129138, 293739, 104185, 205394, 69676, 109171, 94095, 503,
    100693, 169410, 10413, 43780, 38937, 525, 69807, 63956, 26716, 205, 94154, 100789, 48158,
    112101, 34674, 94272, 340020, 79113, 109189, 100841, 38926, 100656, 69942, 69961, 63150,
    282292, 94006, 42934, 70009, 94325, 109363, 93996, 39097, 35855, 209, 259173, 136257, 287351,
    195838, 293197, 109482, 103190, 104137, 104271, 269883, 39497, 95196, 52879, 196135, 94639,
    103206, 42686, 43877, 64168, 196125, 95064, 108769, 38902, 247729, 107109, 35965, 95142,
    12027, 94672, 288024, 94933, 94568, 150731, 43913, 1646, 1001, 317536, 94801, 312126, 104748,
    196001, 80496, 97333, 44048, 101077, 303704, 109450, 52829, 107142, 208523, 101112, 275,
    94696, 96097, 53872, 301778, 109416, 94828, 104414, 48857, 316107, 103272, 70591, 28052,
    97306, 44657, 61790, 104099, 45271, 209028, 101743, 50440, 40041, 64755, 35417, 45225, 101001,
    43686, 1512, 101580, 188387, 281640, 37975, 27959, 1240, 253601, 101125, 357748, 72820,
    250218, 113013, 116237, 253907, 104681, 177265, 95782, 109526, 103780, 97871, 83554, 405275,
    181707, 294661, 12297, 101201, 196094, 101590, 70832, 11083, 169236, 187040, 158945, 103303,
    96163, 2385, 208210, 248903, 127728, 104805, 200097, 123320, 112998, 310187, 377319, 71212,
    13678, 177956, 163106, 164015, 101168, 95765, 291527, 2231, 240993, 104947, 180833, 50630,
    109804, 131681, 50735, 102102, 4135, 3114, 262112, 383534, 107162, 180738, 110281, 40407,
    310904, 29140, 176972, 200670, 103861, 29243, 137669, 5272, 249612, 97251, 84306, 54062,
    43890, 80632, 35979, 1624, 151060, 101609, 105251, 95664, 95532, 308922, 2418, 109647, 109651,
    96202, 103593, 71216, 103605, 81923, 46803, 96381, 13899, 49685, 402520, 95750, 40013, 54465,
    97669, 272904, 111390, 31141, 237109, 127080, 277969, 159224, 194132, 273384, 405419, 107423,
    137170, 110140, 102060, 357803, 131853, 162180, 293266, 111934, 97999, 164636, 107485, 117754,
    105030, 273124, 255331, 151715, 159371, 255946, 250489, 15535, 163241, 311634, 198241, 48942,
    84981, 177947, 96928, 105107, 105715, 45567, 218397, 110246, 335649, 198160, 137519, 85132,
    85150, 98192, 395571, 110300, 15860, 109888, 46638, 405085, 102256, 109936, 405714, 55394,
    132559, 51146, 117892, 41280, 69432, 109974, 102323, 109615, 68778, 158363, 17622, 68789,
    363981, 168686, 262281, 84256, 127693, 305124, 110390, 375303, 287273, 18334, 383063, 86400,
    18776, 230358, 312292, 145195, 110468, 106048, 106086, 106099, 409481, 110489, 237555, 408499,
    285039, 182279, 258641, 108532, 86982, 6509, 133565, 110522, 110537, 241533, 414099, 102457,
    271757, 398743, 373967, 98739, 350952, 333844, 398305, 118618, 251325, 106182, 244981, 305758,
    411243, 118662, 20301, 383824, 171995, 172135, 102581, 306026, 74714, 110629, 172222, 74888,
    102598, 341708, 302776, 388478, 251612, 306252, 110677, 106292, 110694, 381972, 251741,
    355888, 346561, 110726, 183240, 251798, 405554, 192004, 186794, 334007, 88983, 323943, 323958,
    292342, 338916, 347186, 231748, 231879, 377707, 120348, 186238, 162660, 107669, 114583, 99648,
    336614, 411965, 91003, 257684, 340791, 24452, 60690, 100042, 374373]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [102995, 160674, 66769, 285428, 43609, 48809, 27229, 111551, 43851, 94240, 94288, 208651, 27281,
    34751, 268013, 108737, 66335, 100649, 292402, 242099, 123084, 94060, 157869, 259221, 35187,
    104090, 353, 111573, 126928, 70042, 277846, 49634, 125521, 299000, 111555, 49969, 112255,
    279280, 163978, 95837, 66891, 140312, 142177, 95365, 44069, 266600, 166232, 112053, 95712,
    250649, 294187, 13764, 185789, 34959, 68479, 80089, 95481, 40538, 97322, 95338, 158235,
    150972, 210946, 101622, 205851, 95436, 63616, 111333, 80219, 11906, 12638, 136641, 12782,
    180815, 104819, 12799, 304193, 101166, 14808, 104662, 221499, 280459, 359707, 176946, 280928,
    96736, 193717, 386717, 73362, 244254, 301895, 351906, 72438, 130880, 65560, 105676, 113365,
    105754, 111664, 190483, 178202, 17315, 153482, 103840, 168952, 113900, 182219, 415955, 311473,
    392738, 271725, 344689, 245072, 6737, 133955, 359780, 191526, 287750, 38646, 367755, 289167,
    231559, 162637, 194879, 243018, 163549, 187677, 193305]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9944]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [9944]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [9944]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [49205, 93890, 69600, 127255, 26629, 69731, 78936, 260712, 27249, 10218, 78922, 268028, 303694,
    69999, 27093, 69750, 199188, 45207, 10397, 103086, 69772, 26962, 340524, 79120, 34603, 48144,
    782, 69861, 26706, 128539, 69961, 10436, 34775, 70218, 70009, 27784, 124458, 157956, 70163,
    79483, 70188, 94482, 260805, 10685, 42714, 70042, 103272, 322438, 10801, 70195, 94516, 34906,
    160738, 49413, 100928, 45271, 196040, 125179, 109433, 70233, 148971, 11240, 186662, 293812,
    70154, 279874, 199488, 107083, 70281, 70356, 70374, 403195, 70485, 12189, 11665, 61811, 71039,
    70591, 161513, 63707, 39885, 35026, 70771, 70874, 70810, 101096, 112552, 222177, 70652, 35886,
    70940, 70988, 205870, 70517, 158119, 112520, 70502, 300276, 28138, 70656, 35857, 95354, 35094,
    70537, 206235, 29284, 136616, 72787, 105250, 30718, 70620, 1374, 70832, 142182, 49634, 28676,
    205692, 71132, 71536, 72832, 72890, 97520, 72933, 81310, 2076, 321282, 95767, 2772, 13134,
    14942, 236594, 74332, 71958, 72010, 72032, 140336, 160850, 223640, 211896, 117470, 304290,
    1569, 71043, 71148, 39934, 71183, 127519, 209462, 71216, 71237, 117395, 71654, 71679, 71283,
    71695, 69471, 294219, 71737, 96381, 71791, 199851, 71797, 13917, 255901, 97567, 109709,
    270909, 50481, 13028, 303137, 46359, 2258, 241316, 239805, 128818, 71932, 226829, 16446,
    329620, 73039, 151501, 292317, 96516, 72064, 50130, 73110, 72140, 73130, 72191, 239853, 71491,
    72217, 72252, 84405, 96658, 73203, 109780, 73270, 73280, 131685, 110102, 72293, 177076,
    406668, 73317, 83174, 15125, 262010, 72377, 72390, 153185, 301895, 73379, 170039, 176116,
    128904, 273675, 73428, 74438, 125278, 96916, 83474, 72455, 124740, 82615, 131953, 73542,
    250462, 41003, 55079, 72496, 187820, 326876, 47052, 31710, 211166, 132497, 181725, 209370,
    46640, 97065, 209680, 84064, 291722, 254671, 206143, 148707, 149332, 186061, 123889, 62510,
    124778, 73939, 129518, 29185, 30465, 233828, 116583, 218174, 74044, 18161, 44339, 97184,
    228114, 350898, 72736, 74188, 72800, 364376, 300375, 71194, 2598, 1999, 28840, 67132, 186381,
    177265, 311550, 311500, 71315, 82958, 322714, 187759, 44833, 71386, 72981, 167000, 13140,
    50542, 140253, 247693, 294087, 73071, 301837, 72089, 139423, 73103, 131572, 72226, 73199,
    72256, 228232, 104971, 280471, 346740, 360478, 127446, 292487, 44711, 31202, 159246, 278119,
    29982, 240581, 74384, 127628, 83424, 74421, 73461, 53092, 72476, 74490, 105488, 73654, 131977,
    73669, 73686, 73725, 164258, 395571, 405273, 85196, 46638, 273551, 282128, 229849, 175848,
    152876, 83900, 85263, 123835, 63791, 126040, 261831, 144407, 240444, 211036, 304962, 72668,
    270818, 109058, 96089, 3609, 74053, 97169, 74070, 131473, 179127, 74126, 247218, 206210,
    153645, 74240, 223521, 167646, 66631, 143730, 81198, 72851, 71597, 159010, 13799, 74297,
    221150, 241221, 217787, 72956, 39728, 71404, 73005, 200257, 71983, 272648, 303634, 71436,
    72058, 72122, 73072, 67486, 29880, 36413, 116471, 73232, 131634, 73260, 74469, 170354, 73616,
    300526, 103801, 116531, 85207, 51103, 97032, 118143, 200654, 72672, 252977, 74094, 74133,
    166471, 62093, 74261, 74592, 74618, 74649, 412898, 390875, 159646, 368958, 429580, 176221,
    372758, 161046, 74812, 355822, 153787, 338360, 371991, 74863, 312430, 74886, 74902, 87973,
    74915, 74928, 74953, 74998, 420683, 75065, 88030, 432273, 196349, 313592, 318189, 349185,
    403281, 119198, 403300, 75194]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [256744, 253240, 161660, 422884, 75238, 263970, 382075, 341805, 433209, 47494, 88983, 334022,
    257037, 119762, 47505, 197347, 99113, 387393, 119898, 403319, 186135, 271872, 415769, 192288,
    219290, 341873, 89276, 411038, 75701, 264199, 120018, 403390, 203278, 173238, 264245, 8017,
    75849, 75865, 120166, 374034, 59218, 75919, 75941, 364333, 59294, 75996, 76006, 76029, 89618,
    347273, 76084, 243262, 76166, 332842, 76198, 424376, 128186, 76211, 89852, 120543, 76259,
    76303, 99386, 429819, 76329, 76364, 76371, 66712, 351288, 8411, 106556, 430727, 106584,
    387873, 336365, 401534, 168866, 76480, 76501, 76518, 372057, 90339, 120808, 128296, 76592,
    76608, 430434, 76668, 76693, 281796, 90542, 114583, 342352, 364923, 312574, 343823, 289628,
    361860, 378015, 339431, 227472, 227488, 184701, 260468, 207753, 393355, 382340, 264855,
    382355, 361136, 430348, 187980, 165447, 264885, 225548, 396642, 329064, 77123, 349790, 174603,
    77157, 51794, 419352, 77173, 77199, 403649, 329083, 77260, 77299, 121732, 77327, 414603,
    77424, 77449, 77471, 100052, 77493, 379988, 289707, 134103, 216347, 77567, 77574, 259355,
    77587, 315449, 77609, 138936, 420181, 407352, 77674, 297902, 77685, 225770, 219709, 111105,
    77712, 77731, 409311, 403703, 307986, 92010, 324595, 225837, 77845, 225853, 169343, 77859,
    77872, 409723, 77923, 234673, 77983, 77984, 431624, 78009, 318913, 403767, 78047, 403789,
    336882, 326833, 399413, 408015, 379331, 125090, 371457, 403837, 403848, 78138, 78152, 78172,
    398455, 314541, 342797, 219844, 403899, 247610, 374487, 78230, 78249, 78261, 78281, 319931,
    386969, 342972, 271972, 217106, 217127, 146869, 388886, 42455, 52422, 204789, 258285, 290773,
    217246, 210633, 337958, 252678, 146932, 205076, 78534, 138667, 78550, 386048, 233428, 363780,
    78607, 124375, 78613, 429652, 423495, 373479, 185684, 78678, 205296, 240405, 363854]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat := [9944]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9944]
private theorem eq24 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (4, -3, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [9944]
private theorem eq25 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (4, -1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [9944]
private theorem eq26 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (4, -3, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9946]
private theorem eq27 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [9944]
private theorem eq28 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (2, -1, 1) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 24 30 m28 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,7,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,5,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,7,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,5,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (5,3,3) (4,3,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,3,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,1,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,3,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,1,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (5,3,3) (4,1,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,7,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,5,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,7,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,5,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (5,3,3) (4,3,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,3,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,1,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,3,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (5,3,3) (8,1,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (5,3,3) (4,1,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (5,3,3) (2,1,1) (0,1,1) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done23 : Certified 23 29 dirs23 dirs29 (5,3,3) (4,-1,-1) (0,1,1) R11.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (5,3,3) (4,-3,-3) (0,1,1) R11.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (5,3,3) (4,-1,-3) (0,1,1) R11.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (5,3,3) (4,-3,-1) (0,1,1) R11.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done22 : Certified 23 29 dirs23 dirs29 (5,3,3) (2,-1,-1) (0,1,1) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done27 : Certified 23 29 dirs23 dirs29 (5,3,3) (2,1,-1) (0,1,1) R11.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 23 29 dirs23 dirs29 (5,3,3) (2,-1,1) (0,1,1) R11.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done0 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,0,0) (0,1,1) R11.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done27 done28

theorem complete : Certified 23 29 dirs23 dirs29 (5,3,3) (1,0,0) (0,1,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo8.R11.PosX

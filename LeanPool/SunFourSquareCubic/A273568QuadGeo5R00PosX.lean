/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R00Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R00.PosX
/-- Packed bitset 0 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask0 : Nat := sunMask% [
  "8ff89f8fc88f9ff89fafc8efffffffdfe8bfffffffafeeaf8fcf8fafc89f8fd8ff8fcfcfaff88f8fc88fff",
  "ffff9ffbffcfdccfcfedcf8fc88fffffff9f9fff9f99ffffffffbfbbffffffffdf99g14/bf9fffbf99ffbf",
  "99ff9f9fff9f99ffdf9dff9f99ff9fb9ffdfddffdfffff9fd9ff9f9dffffffff8fff8f8fff9f8fffef9fff",
  "9fdfff8fffffff8fffcfcfff9fefffdf8fff8fafffcf8fff8f8fff9f8g11/cfffcfcfffcf8fff8fafffaf8",
  "f9f8fcf8fcfcfcfdf8f8fef9f9f9g13/afafaf9f8fafefff9fffffffcfcfcf8fff8f8f8f8f9f9fff9fbfdf",
  "cfcfcfdfefcfefefffffffff8ffc8f8fff8ffffcdf8ffcef9ffd9fdffd9fffffff8ffc9fafffafbffebf8f",
  "fc8f8fffcf9ffc8f8ffc8f8ffcfffffddfcffccfcffccf8ffc8f8ffc8fcf988fcff8ffcfc89fcf88efdf99",
  "9fdf898fffffffff9c8fcf8f8feff89g13/cfa8ffefaeafcfccffdfffdfffcccfcfeccfcfa88fcf8a8faf9",
  "a8fefcecfefca9faf8fefbf9f9ffffa9fffffffaffe8fefdfefff8a9faf8a8fff9fdfaf8a8faf9affbffbf",
  "fbfbfdfffdfdfefeecfffffffef8a8fcff8cfcf888fffcadfcf88ffffffffdf888fffffffcfccdfef8f8fe",
  "ff89fcf888fcf8fcfcf888fcf888fef88ffffbbffdfccffffeccfff89ffcf88fffffeeffffeefdffedfdff",
  "eefdfffdffffeefffffffdffecg10/edffffecfffffcfdffecfdffecfdfffffdfffdfdfffcfdffecfdffec",
  "fdffecf8f98afafaaff8fdcbfcfccff9f999fdf898fffffffdfccdf8f8f8fafafbfcfcfcfafffefafbaaf9",
  "f999f8f88ffbfb9dfcfcccfcffcffffffff8f88ff8ff8ffaf888fcfccdfcf88efdfdddfdfccdg13/8f8f8f",
  "bf889fafaaaf8f8fdfdf999fffffffdf8cff9ff9dfcfccdfcfeecf8f8c8f9f999fff998f8f888f8fca9fff",
  "ffff9f999fdf88cfffffff8f8cff8f8f8fff88ff8f988f8f8fef8f8c8f8fa88f8fc8ffdff9dfffffffdfec",
  "cf8ff88fff98cg121/9f9fbfdfb99f9fdbbf9ffdff9f999fdf99dfffffff9f9d9f9f9f9fffdddf9f9b9f9f",
  "9fdf9f999fffffff9f99ffffffffdfdfdg13/9ff99f8f9fff8f89ff9fdbff8f88ff9f99ffdf8fffffffff8",
  "f8cff8g11/8fa8ff8f8fffcf88ff8fa8ffffffff9fb9ffcfccffcffcff9ff8ff8f88ffffffffaf88cfcfc8",
  "9fdf9fffffffffdfcccfffffff8fce9f8faf8fafc89f8f888f8f8fcf8fa88f8ffaaf8f88ffffb9ffffffff",
  "cfefcf9f999fafaabfffdcff8f8a9f8fccdf8f89ffff999fff88bg13/8faf9fbf9d9f8ff89f8f9fff8f889",
  "f9f999f8ff8ff9fb9dfcfccdfcfecdf8ff8ff8f889f8fdaffefcedf8fca9f9f8affdfdfdfdf9f9fffffffc",
  "fcedf9faf9fef8e9faf8b9fafefffaf8a9fcf8a9fcf8aff9fbfdfcfcfdfffffff8f8a9faf8a9f9f9d9f8fa",
  "88fafeabf9f99ff9ff99fffcccfffffff8f8cff8f8f8faf889fcfcccg13/8f888f8f8cff9fb9dg13/8f888",
  "f8f8fcfbfbfffafaaffafeaffafaaffbfbfffffaaffffffffefeeffefefffafaaffefeeffafafffefabffa",
  "faeffbfbfffbfbbffefeeffffeeffafaaffbfbfffeffeefafaaag13/bfbbffffaeafffffffbfaeafafafaf",
  "afbabfbfaaafafefefafaaafaffaafafaaffbfbbffffffffefeeefafeaefffbbbg121/8fdcaf9fdd9f9fcc",
  "bfffccef9ffd9ffffccfffffff8fcf8f8fcf9fafee9fffffff8fefcf8fcc8fafeeafafeeff9fffdfcffccf",
  "effeef8fcf8fffffff8fb88fafaeaf8fc8ff8f88ffbf999fdf9f9g13/afafafaf8f9f9f9f9f8f8fcf8f88c",
  "f8f888fffffff9fb9dfcfcccfdffddfffeccf8f88ff"]

/-- Packed bitset 1 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask1 : Nat := sunMask% [
  "8ff89f8fc88f9ff89fafc8efffffffdfe8bfffffffafeeaf8fcf8fafc89f8fd8ff8fcfcfaff88f8fc88fff",
  "ffff9ffbffcfdccfcfedcf8fc88fffffff9f9fff9f99ffffffffbfbbffffffffdf99g14/bf9fffbf99ffbf",
  "99ff9f9fff9f99ffdf9dff9f99ff9fb9ffdfddffdfffff9fd9ff9f9dffffffff8fff8f8fff9f8fffef9fff",
  "9fdfff8fffffff8fffcfcfff9fefffdf8fff8fafffcf8fff8f8fff9f8g11/cfffcfcfffcf8fff8fafffaf8",
  "f9f8f8f8fcfcfcfdf8f8fef9f9f9g13/afafaf9f8fafefff9fffffffcfcfcf8fff8f8f8f8f9f9fff9fbfdf",
  "cfcfcfdfefcfefefffffffff8ffc8f8fff8ffffcdf8ffcef9ffd9fdffd9fffffff8ffc9fafffafbffebf8f",
  "fc8f8fffcf9ffc8f8ffc8f8ffcfffffddfcffccfcffccf8ffc8f8ffc8fcf988fcff8ffcfc89fcf88efdf99",
  "9fdf898fffffffff9c8fcf8f8feff89g13/cfa8ffefaeafcfccffdfffdfffcccfcfeccfcfa88fcf8a8faf9",
  "a8fefcecfafca9faf8fefbf9f9ffffa9fffffffaffe8fefdfefff8a9faf8a8fff9fdfaf8a8faf9affbffbf",
  "fbfbfdfffdfdfefeecfffffffef8a8fcff8cfcf888fffcadfcf88ffffffffdf888fffffffcfccdfef8f8fe",
  "ff89fcf888fcf8fcfcf888fcf888fef88ffffbbffdfccffffeccfff89ffcf88fffffeeffffeefdffedfdff",
  "eefdfffdffffeefffffffdffecg10/edffffecfffffcfdffecfdffecfdfffffdfffdfdfffcfdffecfdffec",
  "fdffecf8f98afafaaff8fdcbfcfccff9f999fdf898fffffffdfccdf8f8f8fafafbfcfcfcfafffefafbaaf9",
  "f999f8f88ffbfb9dfcfcccfcffcffffffff8f88ff8ff8ffaf888fcfccdfcf88efdfdddfdfccdg13/8f8f8f",
  "bf889fafaaaf8f8fdfdf999fffffffdf8cff9ff9dfcfccdfcfeecf8f8c8f9f999fff998f8f888f8fca9fff",
  "ffff9f999fdf88cfffffff8f8cff8f8f8fff88ff8f988f8f8fef8f8c8f8fa88f8fc8ffdff9dfffffffdfec",
  "cf8ff88fff98cg121/9f9fbf9fb99f9fdbbf9ffdff9f999fdf99dfffffff9f9d9f9f9f9fffdddf9f9b9f9f",
  "9fdf9f999fffffff9f99ffffffffdfdfdg13/9ff99f8f9fff8f89ff9fdbff8f88ff9f99ffdf8fffffffff8",
  "f8cff8g11/8fa8ff8f8fffcf88ff8fa8ffffffff9fb9ffcfccffcffcff9ff8ff8f88ffffffffaf88cf8fc8",
  "9fdf9fffffffffdfcccfffffff8fce9f8faf8fafc89f8f888f8f8fcf8fa88f8ffaaf8f88ffffb9ffffffff",
  "cfefcf9f999fafaabfffdcff8f8a9f8fccdf8f89ffff999fff88bg13/8faf9fbf9d9f8ff89f8f9fff8f889",
  "f9f999f8ff8ff9fb9dfcfccdfcfecdf8ff8ff8f889f8fdaffefcedf8fca9f9f8affdfdfdfdf9f9fffffffc",
  "fcedf9faf9fef8e9faf8b9fafefffaf8a9fcf8a9fcf8aff9fbfdfcfcfdfffffff8f8a9faf8a9f9f9d9f8fa",
  "88fafeabf9f99ff9ff99fffcccfffffff8f8cff8f8f8faf889fcfcccg13/8f888f8f8cff9fb9dg13/8f888",
  "f8f8fcfbfbfffafaaffafeaffafaaffbfbfffffaaffffffffefeeffefefffafaaffefeeffafafffefabffa",
  "faeffbfbfffbfbbffefeeffffeeffafaaffbfbfffeffeefafaaag13/bfbbffffaeafffffffbfaeafafafaf",
  "afbabfbfaaafafefefafaaafaffaafafaaffbfbbffffffffefeeefafeaefffbbbg121/8fdcaf9fdd9f9fcc",
  "bfffccef9ffd9ffffccfffffff8fcf8f8fcf9fafee9fffffff8fefcf8fcc8fafeeafafeeff9fffdfcffccf",
  "effeef8fcf8fffffff8fb88fafaeaf8fc8ff8f88ffbf999fdf9f9g13/afafafaf8f9f9f9f9f8f8fcf8f88c",
  "f8f888fffffff9fb9dfcfcccfdffddfffeccf8f88ff"]

/-- Packed bitset 2 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask2 : Nat := sunMask% [
  "f4456ff4c5fdffcdfcfff775f44e64f7cf64fffffff55d7fff6666fffffff645f5f777f7f676e6f5446dfe",
  "66e6fff77ff44565ff64e4fe4464ffffff02092f0f88a86f4c6c33fb39ffffff028f28fffffff3f9794f4c",
  "6effffff666f6f46fc6d223a2a03082d622a2adf1f39ab89e92628f9020868ffffff040125ffffff1f593f",
  "55f77d240f244ccf74fffffff519754f00f6ffffff9511f5f6006d36f22627ff6f64042455153d2eaf6724",
  "2024064064g12/898cea8f8cea99fffba98eef9a8feaffffff9b9dfb8f8ceaffffff888ceb8adfebfafeea",
  "cdfcefe88cefd99dfba8fdebffffffaaacefffffff9999b9f888a88f8ce8fffbb9a89ae8888fa8ffffff99",
  "9ff98fc8aaffffff88a8ab8a8afdaebaaa8f88a9e8a8a8f99ff9a8a9f9fde8bf9bd9f9ffffff4447648888",
  "a8cfccec11f37538f2200f8f20g12/0f0022ffffff8888ad020061223f334100296000205311f9202561ff",
  "fffff32060fffffff00122000fa38f88f815ff33200320048f30ffffff111b751f0ffeffffff9999b91315",
  "f122323201086964466f5d55fdf08161aca8a8060460fffffff677667455e4ffffffddfffd6446f444cf64",
  "ffffff555d756ffe76ffffff4f546ff64665ffffff47c47d676f6655dd7d645565646464g13/44574445ce",
  "5ffeeef55f777ff56e4f6ef66ffffff5fdf75g12/4444f5ffffff667666fd546decdfec55557d654565647",
  "d64464464ffffff32ab220f88f08f88a815fbb1208a30g12/11d9750f88f2ffffff00882fffffff22ba224",
  "5cc6d6089245199f9f4cd6535b935138c60ffffff5003204120a0ff082851f73ff11331408f24fffffff11",
  "9714f0022ffffff6f22234a006f623232414029684120ffffffe889e9662222424060ffffff4c4ff04a60a",
  "0cf4828ffffffe8caa85ddf75ffffff7b7bf34f4222ffffff4a54214a4061ffffff4948af6842205971396",
  "8416f6df0205af260ffffff8af1ffbbf3ff8ff8fff9f3ffa8f2ff8cg10/99f9ffeff6ffffffff99f1ff9bf",
  "1ffaaf2ff8df0ffe8f6ffd9f1ffa8f3ffaff0ff9bf5ffffffff9511b19511b1ff5dfd55f7f53513bf55dff",
  "7ffffff1d19f31f11bfffffff1511f11711f5b733f31511b9f511b5d511b97df1f13539b1d7fff5ffffff0",
  "8cf604cc6ef0ffb2a15f331ecceec04cfa4ffffff13df710fd226ffffff80c22122e26362f22289caa960e",
  "220f9d33924c36364e6648afae8ffffff11113f8040a20ff828f1f33f22f26022aff2ffffff999bf9ffa02",
  "fffffff444c6f1200612232a2450029f88faa51153f2ff161242032426060ffffff1801301800e01f99399",
  "9f3317ec6643aaf22g24/1f00211a00613e32261f1139780060fb333b3ff1613c20201af0f0ffffff03f5f",
  "123f6a24ffc6c11f73fa9feac01ff20ffffff15fdf1g12/23f6236ff77323f62241fc29ffffffd9fdb92ff",
  "5e325f52023f6e2ffffff531131ffffff5f193951f331791ff1559f35fffffff319715f1733g12/5311717",
  "3b333511bfbffd9b9ffffff791171753131531171ffffff6223fa0201fc4f4cfcfffffd2242f0228ff8fff",
  "ffff359f18f04f2ffffff0201f1020ff13333ff0300ffea8fff5311f923f3f32620f046f4f4ffffff8f013",
  "4c340b0cffcfc93f331e64ff4838f32ffffff9319719f0f32ffffff820231820075a23232f30039ef0f30d",
  "f11bbe20171a62030a2237fffffffc465648033a0ffffff93f731f0222082af24ffffff913b718f2032fff",
  "fffcceced8a2065fe7666ab2929ef2028f13139ffffffa4f020822860ffffff644ff44444ffcfccfc55f7f",
  "57f57f5g12/555df5dfddfffffffff554f5f644f56676f74544ff7444f45555ff6f45f56466f6g132/"]

/-- Packed bitset 3 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask3 : Nat := sunMask% [
  "f4456ff445f5ff4dfcfff775f44664f4cf64fffffff55d7fff6666fffffff445f5f777f7f67666f5446df6",
  "6666f7f77ff44565ff6464f64464ffffff02092f0f08a84f4c6c13fb39ffffff028f28fffffff3f9794f4c",
  "6effffff666f6f46fc6d223a2a030829622a2a5f1f39aa89e92628f9020868ffffff040125ffffff1f193f",
  "55f775240f2444cf74fffffff519750f00f6ffffff1511f5f6006526f22627ff2f64002455113d262f6724",
  "2024060064g12/888cea8f8cea99fffba88eef888feaffffff999dfb8f8ceaffffff888ceb8a9febfafeea",
  "cdfcefe88cefd99dfba8fdebffffff8a8cefffffff9999b9f888a88f88a8fffbb9a89aa8888fa8ffffff99",
  "9ff98f88aaffffff8888a98a88f9aabaaa8f88a9e888a8f99ff9a889f9fca8bf9b99f9ffffff4445648888",
  "a8cfccec11f33120f2200f8f20g12/0f0022ffffff8888a9020061223f330100296000205111f9200161ff",
  "fffff20060fffffff00120000fa18f88f811ff31200320008f30ffffff1119710f0ff2ffffff9999b91311",
  "7122323201002964446f55557df00161aca8a8020060fffffff677664455e4ffffffddfffd6446f444cf64",
  "ffffff555d756ff676ffffff4f546ff64465ffffff45447d666f6655557d645565646464g13/445744454e",
  "5efeeef55f7756f5664f6ef66ffffff5f5d75g12/4444f5ffffff667666f5546decdfec55557d644565647",
  "564464464ffffff22ab220f88f08f88a811fb31208a30g12/1199710f88f2ffffff00882fffffff22ba224",
  "5cc6d6089205199f9f4cd6535b931038860ffffff4001204000a0ff082851f33f711331408f20fffffff11",
  "9714f0022ffffff6f222342006f623232410029600120ffffffe889e9662222420060ffffff484ff04840a",
  "04f4828ffffffe8caa85ddf75ffffff7b7b734f4022ffffff4850214a4061ffffff49402f6840205951396",
  "8416f6cf0204af060ffffff88f1ffbbf3ff8ff8fff9f3ffa8f2ff88g10/99f9ffeff6ffffffff99f1ff9bf",
  "1ffaaf2ff89f0ffe8f0ffd9f1ffa8f1ffaff0ff9bf1ffffffff1511b11511b1ff5dfd55f7f53513bf55dff",
  "5ffffff1519f11f11bfffffff1511f11711f13733b31511b97511b15511b935f1f13531b157fff5ffffff0",
  "0cf2044c6ef0ffb2811f331ecceec00cf20ffffff11db710fd222ffffff00c22122e26322f22289caa960c",
  "220f1d33920c36164e6648afae8ffffff11113f0000a00ff828f1f33f20f22022aff2ffffff9999f9ff002",
  "fffffff44446f020061223222010029f88fa851113f2ff161242030020060ffffff1801301800a01f19391",
  "9f3317c46643aaf22g24/1f00211a00613a32221f11397800207b333b3ff1613c20201af0f0ffffff01f5f",
  "123f6a24ffc6c11f73fa9fea801ff20ffffff11fdf1g12/23f6232ff77323f62201f429ffffffd9fdb92ff",
  "56125f52023f662ffffff511131ffffff5f193951f3317113f1519f31fffffff119715f1133g12/5311717",
  "333335111f9ff99b9ffffff711171753131531171ffffff2223f20201f04f4cfcfffffd2202f0028ff0fff",
  "ffff319f10f00f2ffffff0201f1020ff13333ff0300ffea8fff5311f922f3f32620f046f4f4ffffff8f013",
  "08200b0cffcfc93f331e64ff4828f30ffffff9319718f0f32ffffff820031820071a23232f30039ef0f30d",
  "f1139a20171a62030a2237fffffffc465648031a0ffffff91f331f0222080af20ffffff9139718f2032fff",
  "fffcceced822061f67666812129ef2020f13139ffffffa4f020822060ffffff444ff44444ffcfccfc55f7f",
  "57f57f5g12/555df5dfddfffffffff454f5f644f56676f74544fd6444f45555ff6f45f56464f4g132/"]

/-- Packed bitset 4 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask4 : Nat := sunMask% [
  "ff6dfff5dffdfffdfdg13/7effefffffff55dffff67fefffffff775fdf777fff677fffdddfdfe67fefffff",
  "ff5ffffffedffffeffeffffff8b9fffcfddfceffdfcbbfbfdffffff8b9ffcfffffffffdfdcfdffeffffffe",
  "effffdffffdffffffdffdfdeabbfedf9fffbb9fffefbdfdeefffeffffffff95g15/dfffdffffffffdffdff",
  "fffff79dfdff9bfffffffff5b1fff7f3fdf7f7fffffffff59ffdf5f5ffffbffffdfdfdg18/cfefffag17/9",
  "bdfffffffff9bdfff8fdg16/adffffag11/ddfffdbdfffbbg10/eeefffffffff999dfffccfff8ffdg26/dd",
  "dfff8fcfffffffffc8afffaaafffbebfff9f9dffe9adfff99g10/deg15/5f5fffffffffdfffffdg11/5fdg",
  "15/5f5g17/5fff7f7fffdfffff7f5fff5f5g28/90fff544fff9fffff75g10/9d8fffffffff11ffff1f1fff",
  "ffffffdfbfff131ffffabfff99ffff744fffdd5ffff7bfffbcbffff66g12/7ff7ff5fcffffffdffffdffff",
  "ff5g11/5ffdfd7ffffeffffff5ffffffff7ffffffffdffffd7ffffe7fffff7g29/cedffdffffff55f7ffff",
  "fffff7g28/45f5fdffffff6677fffdddfdecdffc5555fd757fffeeffff667ffeffffffbbg10/affdfcbdff",
  "fdg19/dfffdbffbfeffffffecfdffffffffaafffffdfffdecfdfcg12/bdfdfdg12/5767ff4fe5fcfffdfcf",
  "7g10/4feffcg14/67feffffff7f6fff4ef7fffeffffdffffd6e7ffcg14/efff666ffeffffffcd4fffffedf",
  "dfffdfdg12/5ddffdg12/6g11/4e7dfd4f4ffdffffffddfdff6ccfff5d7dfd7d5fffffffff7eg10/9ff9ff",
  "ffffff8ffdfffbfbffffffff8dg11/dfdffeg11/d9f9ff9bfbfffaffffbffbffe8ffffdff9fffdffffaffd",
  "g15/55dg19/dfffffffddg10/d9dg15/531fdff9bfdff37fffffffff591fdfffffffdfffffdbdfdg12/29c",
  "fff6cc7ff2fffff35f3ffffffff27dfffffffff33dfff6fdfffffffffecebff22e3ff6af7ffb9dbff68f3f",
  "ff9f3ff35dfffeceffffeg11/115fff445fffffdfdf1f7fffffffff3ag10/99ffdffa7g15/317fdfebffff",
  "d9ffdf88fffff15fffffffffcafffff6g15/dccdfc9ffffdbbfbffffffffbbag29/a9fd9e8bfdffffff9f9",
  "9fff88ffefbbbffbfffffbdadfcg12/2ff7ff6fffff6ffdff1ff7ffffffff0ffffdffffff1ffdfdg12/6ff",
  "7ffeff7ff6fffffdffffdg12/3fffffbffffd6g11/5317ffffffff5fffff53fffdffffff55dg10/31ffd5f",
  "57g14/57d7fffff7ffd99fffffdffdg31/73fff4645fcg18/2b8ffcfffffff75dfd8f07ffffffffd33ffd0",
  "e2ffd7377ff9b9ffffa8fff5311fdb3ffffbfbdff66g12/41fff74dfffffdfef7f7g10/8ffefffffff31ff",
  "fff4g10/aaffff203fffffffffbg12/11fff31fffffedfef66fffffffffc567ffd577fdffffffb3f7fffff",
  "fff9faffcffffff99bffdef67feffffffcceffd9a23fdfeffffbbbffdff23fcf133fdffffffaefffcf6fff",
  "effffff65dfff6f45g13/dg19/dddfdg13/57ffdfffffdf677ffffddffffffff755fff7fdffffcfffeg132",
  "/"]

/-- Packed bitset 5 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask5 : Nat := sunMask% [
  "fffffff7dffdfffdfdg26/7fffff6g11/77fdffffffff7ffffffdfdfff7g16/edffffeffeg14/dffceffdf",
  "cg12/bbbg12/dfdeg11/eg20/dfdfbfbffff9g11/bdffeffffeg49/7bg17/b3fff7fffff7f7g15/7f7g34/",
  "eg22/bg11/bg23/bg23/bg18/eg141/dg55/5fff7f7fffdg11/5f5g33/77ffff9g17/bg11/11ffff5g11/d",
  "fffff13fffffbffff99ffff77ffffdg12/dg268/affdfcg25/dg17/dfdffffffffaffffffdfffdfffdg38/",
  "7feffffffffeg12/7ffffeg24/7f7fff7g17/7g23/7ffffeg21/dg14/7g17/6g11/4fffffcffffdffffffd",
  "ffdff7fffff5ffdfdg12/7g54/dfdffeg11/d9f9ff9ffffffbffffbffbfffbg19/dg140/6fffffeg17/27g",
  "10/33dfff6fdfffffffffedfbff23effffbf7ffb9dbff7bf3fff9f7fffffffffdeg30/dfdg13/bg11/9fff",
  "dg19/bfffdfffffffdfffdfffffffffdfffffffffdg22/dfeffdg18/bbag32/dg25/bbg10/dedfdg59/dg3",
  "5/dg48/dg31/7fffff7g15/d7fffffff7g50/676ffeg18/afaffeffffffff7fffef6g11/3fff2fafffffff",
  "ffbbbg10/3g12/bfff67g18/cg23/affefffffff3g23/7g11/bg12/97g10/edffffeg20/dg18/bfbffffff",
  "fff9fbffdg12/cffffddf7fffffffffbffffdffffffff3ffdg11/cfffffeg12/6f4g52/d7ffdg14/ddffff",
  "fffffdg11/dg136/"]

/-- Packed bitset 6 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask6 : Nat := sunMask% [
  "fffffff7g35/5dg22/7g11/dg24/efffffeg17/dfffeffdg14/cfdg27/eeffffdg14/dffffbbffdfbg11/b",
  "dffeg54/7bg17/b3fff7fffff7f7g10/bffffff7g34/efffag17/dg11/9bg23/ag22/dbg16/eeeg141/dff",
  "fffdg11/5fdg35/dfff7g11/7fdfff5g36/6efffbg18/defffffffff31g18/bfff33bffffabfffbdffff7f",
  "fffffdg11/cbffff6eg377/e7g22/eg71/efffffeg17/eg21/5ddg27/6effffffcg10/dfdffffdg21/7eg1",
  "61/ddg11/9g16/df7ffffdfffffb7fffffffff793g39/ecfffaffffff5f7g20/33dg15/ecebff22effffff",
  "fffb9fbfffffffff9f3fffffffffceffffeg19/dfffffdfffbg23/bg23/bg25/dg33/eg10/bbfbg46/bg17",
  "/bg16/dfdg35/7g110/5fffff5g11/5g12/bbg21/57fffffff7g51/6eg21/6feg10/7g22/2eafff73ffffb",
  "bbg10/bbbg10/bfff77g18/cdfffffdg16/dg10/bg24/dg23/bbg11/dffffeg16/7g10/b3g10/dg12/dg16",
  "/ddffff9bg10/bbffffffbffff9bg16/7g19/5g51/dg28/7dg11/eg136/"]

/-- Packed bitset 7 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask7 : Nat := sunMask% [
  "g126/efafaaefedecg12/abafaafffffffbf9f9g12/eg11/effbafbba9edffffffffbfbfffffffeff9ffef",
  "effeg21/dbg17/7ffffffff7bb7g14/df3fdf7fffdg21/53dg41/bg16/eaffffffffddfbffdg41/dffbg14",
  "/eg17/8faf8f8ff8g12/afafaaffffffdfdffd9fdfbfffffffbffffbffafffefffeg49/dfcfefdfefeg15/",
  "af2g13/1fff3g15/8fff7fbfbfff8befffffffdf97g16/eg15/53ffafbg17/b7ff3fffffff11ffff1g11/9",
  "fffff13fffffbff3g13/dg11/bdffef7g257/cfdff88fddb8g24/99dbg14/99fbg17/dfdg18/bffbg20/7f",
  "efeg20/7ff76fffffff7fff7fffff7ffffff7ff7f77feg11/efeg22/76e7fef7eg169/dfdg15/9fbffdfff",
  "ffabfffffdg11/dg10/aff9g144/efffffeeg12/b7eff6ffffff33dff17g11/b9ffff33effbf3ffafb9cfe",
  "9fffffff9df39fffffff5ffecg19/3ffaffffdbcg13/3fff7fffffff9fffdffffbg14/3fff5g11/dffffff",
  "fff5g13/eg18/5feffdg18/bbafaag36/3fbb2g14/bbfbbffffff7ffd6c7ffffeg16/eag23/2g11/5g15/7",
  "fbg10/6fffffe9g11/9g10/6ffffffeg20/ddg30/777fff77g18/77f77g49/6baffeg18/abaffag12/bfff",
  "f3ffffff2ffff323aff333bfffbbag10/3fffbffffff37fffb6g17/cfcffcg18/afaf32fffffff3bb73g18",
  "/c7dff5fffffffb8ff9ffffffffb7bbffffffe7fd7defef7g37/afaf26ffffff9fbff1g12/cffffdcfeff7",
  "ffffeg17/39ffffffafffe8ffff7eg12/efcfffefcdfcg43/dfffdffdg11/cdfffffffffdfdfffffffffdg",
  "136/"]

/-- Packed bitset 8 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask8 : Nat := sunMask% [
  "g128/affeeffdfcg12/abafeefffffffbf9fdg12/eg19/ededffffffffbg12/dffefeg52/7bbg17/3fff7g",
  "25/7g71/dg82/afff8g29/dfdg15/bfffffffafffeg59/dg21/7g33/dfff7fffffffdfffffffffdfd7g32/",
  "73ffffbg17/b7ff3fffffff11g16/9g12/bff3g13/dg15/ef7g257/effffeaffdfcg24/b9fbg14/b9fbg19",
  "/dg42/7feg51/7fffff7g15/eg22/76e7fef7eg169/dfdg15/9fbffdfffffabg17/dg13/dg151/eg12/b7f",
  "ff6ffffff33fff5g12/b9ffff33ffffffffbfb9fffdfffffff9ff3dfffffff7fffeg19/3fffffffdfdg13/",
  "3fff7fffffff9fffdg19/bfffdg21/5g32/7feg21/bbafag39/bf2g14/bbfbg10/dff7ffffeg53/5g15/7g",
  "12/6fffffedg22/6g60/7g27/77g49/6bg22/afaffeg24/bfffff2faff733bfffbbbg10/bg11/7ffff6g41",
  "/bfffbefffffff3fb77g19/7fff7fffffffbg13/7bffffffff7fd7fffff7g37/bfbf37ffffff9fbffdg12/",
  "cffffdcfeff7ffffeg18/dg10/eeffff7eg12/efeg52/dfffdffdg11/cdfffffffffdg148/"]

/-- Packed bitset 9 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask9 : Nat := sunMask% [
  "g128/afaefffdecg14/afaefffffffffdfdg32/ededg10/bg10/dffffeg53/bg203/afaf8g17/afafaefff",
  "fffdfdffddfdfbfffffffbg11/efffeg55/dg19/bfbg17/bg15/9fffffbfbfff9fffffffffdf9g37/eg31/",
  "dg17/dg29/dg15/eg259/effffe8ffdfcg24/99dg15/99g21/dg44/efeg57/eg11/efeg23/efffeffeg169",
  "/dfdg15/9ffffdfffffabfffffdg11/dg13/dg144/efffffeeg12/bffffeffffffbbfffdg12/b9ffffbbff",
  "ffffffbfb9fffdfffffff9ffbg11/eg23/affffdfeg13/bg11/bfffdffffbg14/bfffdg21/dg60/eeg38/b",
  "fag28/deffffffeg53/dg35/dg162/efag21/abg28/bfffffabffffbbbfffbbbg10/bg16/eg22/eg18/bff",
  "fbeg30/dg27/bg10/dg46/bfffffffff9fbffdg12/cffffdcfefffffffeg18/dg10/eg19/efeg52/dfffdf",
  "fdg11/cdfffffffffdg148/"]

/-- Packed bitset 10 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask10 : Nat := sunMask% [
  "g128/afeaeffdecg12/abafeefffffffbf9f9g12/eg11/efffffbba9edg18/eff9ffefeg43/7ffffffff7b",
  "bg17/3fff7g25/73g153/8faf8g29/dfdg15/bg11/efffeg55/dg21/7g33/dfff7fffffffdfffffffffdfd",
  "7g32/57ffeg19/b7ff3fffffff11g16/bfffff13fffffbff3g13/dg12/dffef7g257/cffff88ffdf8g24/9",
  "9dbg14/99g21/dg18/bffbg20/7fefeg49/7ff7f7g16/eg22/76f7fef7eg169/dfdg15/9ffffdfffffabg1",
  "7/dg10/aff9g151/eg12/b7fff6ffffff33fff1g12/b9ffff33fffbffffffb9fff9fffffff9fff9fffffff",
  "5g23/bffbffffdg15/bg11/bfffdg19/bfffdg21/dg32/5ffffdg18/bbbfag39/bb2g14/bbfbbffffff7ff",
  "dff7ffffeg16/eag23/6g11/5g34/e9g11/9g10/6g60/7g24/77ff7g49/6bag21/affffeg24/bffff323ef",
  "f333bfffbbbg10/bg10/37ffff7g17/eg23/afffbffffffff3fb73g31/bfffbfffffffff7bbffffffe7fd7",
  "fefff7g42/7ffffff9fbff9g12/cffffddffff7ffffeg18/dffffffafffefffff7eg12/efcg52/dfffdffd",
  "g11/cdfffffffffdg11/dg136/"]

/-- Packed bitset 11 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask11 : Nat := sunMask% [
  "g128/afaeffedfcg13/bafaefffffffbfdfdg33/dfdg10/bg15/effeg21/dg28/bg26/dg21/dg154/afaf8",
  "f8g15/afafaeffffffdfdffddfffbfffffffbg11/efffeg55/dg35/dg19/dg11/dfffffffffdfdg398/eff",
  "fdfcg25/9g17/9g19/dfdg44/eg59/eg11/efeg30/eg169/dfdg15/9ffffdfffffabfffffdg11/dg158/ef",
  "fffffeg12/bffffeffffffbbfffdg12/b9ffffbbffffffffafb9fffdfffffff9ffbg32/bffaffffdfcg13/",
  "bg11/9fffdffffbg14/bfffdg21/dg34/eg21/bbaffeg36/bfbg16/bbg20/eg53/dg35/dg50/dg111/eg23",
  "/abg28/bfffffabg11/beg27/eg22/eg18/bfffbefffffffbg35/bg14/bg67/9fbffdg12/cffffdcfeffff",
  "fffeg17/bdg17/eg12/efefffefcdfcg43/dfffdffdg11/cdfffffffffdg148/"]

/-- Packed bitset 12 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask12 : Nat := sunMask% [
  "g128/8bfdeffdfcbbfbffffffff8b8ffefffffffbf9fdg12/eg11/abbffeafa9fdffffffdf9fffffffffef",
  "a9ffefeffeg27/7fffffffffeeff6fffffff7bbf7g15/3f7f6effffefbg15/7f7g10/bg27/8ffdeeg12/9b",
  "dfffffffff9bddg20/8adfffffffffedffefffffffd9dg15/eeg136/decfffdfffeff5ff7fffffff5fcf6g",
  "31/d64fff767fff7f47efffffff5757g16/eg15/56fff79ffdfddg11/14ff35ffffff11ff75g12/b9ffbd1",
  "3fff5faffbf3dff6dffffffddfdfdffffffbcffef76ff7g253/cff9fd8ffdbcfdfbfdg18/dddffdg12/a9e",
  "fffffffffaffbbeedcffdg26/effeg12/7fa3g20/76ff66fffffffffbf7g12/7f63277eff6ffebbbe7f776",
  "g20/ebbee7e6f7eg133/bfbfffffdfff9fbffffffff9g11/99f9g20/9ffffffaffffeg12/dg10/aff9g33/",
  "7f7g20/bfbg15/bf73fff7fffff73ffffff3g20/bffffff7g16/6ecfffeffffef5f7f5ffffff26fff4ffff",
  "ff33dff5g12/a8efff22efffffffffa9dffdfffffff9f7fdffffffeceffefeg17/bfdfffffdedffffbffff",
  "ffffbg11/bfffdg16/effbffedfffffffffdedfffffffffdbg31/5e7df5ffffff9ffb75ffffff3abfag25/",
  "5f7f65fffffffe3b27g13/bbbbffffffffcfdfe7efffeg15/7g11/73g12/6g11/5g22/77fff726ffff6dg1",
  "0/bdg10/effffffeg18/5ffd3f53fb3fffffffffbf3fffffffff197dg18/d3df7d73f33f7b3bg26/77777g",
  "13/6a2bg20/2eaffefffffff77g15/bb7ff7222ff7333bff3b3g10/33bffffffffbefffe77g16/ef4df7ff",
  "ffffb3f337ffffffaf8fbfffffffb3fb77g24/b3f337fb097fffffffff13bfffffffeffdffe7677g14/33f",
  "f5fffffff3ff7fffffff83af24ffffff91bffdg12/cdefeddb3f77ffff66abff6ffffffff57ffdffffffad",
  "ffeef7ff7eg12/6755fffffffffdfffdg37/d77f5ff5ff7ffffff6d45fffffffffdg11/cg136/"]

/-- Packed bitset 13 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask13 : Nat := sunMask% [
  "g128/ebffeffffebbfbffffffffefeg12/bg32/bffbg22/eg58/7fbg17/bfff7g23/7g40/bg29/bbg23/bg",
  "23/bg17/eg198/7fff7f7g15/7g36/6ffffbg17/76g10/33g17/bffff33fffffaffffbg24/efffff6g262/",
  "affffeg42/ebefffffffffag55/eg21/76g28/7fefff7efffffeg35/eeffeg309/7fffffffff77g57/efff",
  "fef7f7g20/33g16/ebefff22efffffffffbbg11/bf7fffffffffeeffffeg17/bg35/bg23/bg59/eg10/bff",
  "bfffffffffeg75/eg33/7g110/7fffff7g25/7g22/3fffffff7g172/6g34/bfbg27/bg18/7bg16/6g16/37",
  "g10/3g47/bg10/bbg11/77g16/7g18/77g52/7g177/"]

/-- Packed bitset 14 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask14 : Nat := sunMask% [
  "g128/efffeffffebbfbffffffffeg12/bfbg14/eg17/bffbg20/effbffefeg30/7g21/7fbg17/3fff7g25/",
  "7g282/eg15/ef6g37/7g20/7g16/eg15/77ffffbg18/7ff7fffffff33g16/bfffff33fffffbffbg29/ef77",
  "g256/efffffaffffeg42/abg51/eg14/eg51/7ff7f7ffff6g37/7fff7g229/eg143/6fffffeffffef7fff7",
  "ffffffe7fff7ffffff33g16/bbffff23g10/bbg11/bg35/bg35/bg23/bg58/7g11/bffbg12/eg25/7ffff7",
  "fffffffffbg15/bffbg18/eg27/77g12/7g11/7g22/7g23/bg11/eg32/3ff3g23/7g25/73ff3ffbg46/6be",
  "g21/efeg27/bffff723efff73ffffbbg11/bg10/bfffff7g17/efefffffffffb3ff3fffffffeg12/3fb7g2",
  "6/3f33ffbg13/7bfffffffefffffefef7g41/77ffffffbg27/77g40/7g13/eg233/"]

/-- Packed bitset 15 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask15 : Nat := sunMask% [
  "g128/ebffeffffebffbffffffffeg14/bg32/bffbg20/efeg58/7fbg17/bfff7fffffffbg15/7g70/bg23/",
  "ag245/7f7g18/7g33/7ffffbg18/7g10/33g16/bbffff33fffffbg28/bfffff77g262/affffeg42/ag11/e",
  "ffbfeg32/effeg37/7g28/7ff3g11/bfe7ff7g26/7g318/7fffff77ffffffbg27/7g22/effffef7g22/33g",
  "16/bbffff23g10/bbg11/bg10/eg60/bg23/bg159/eg21/7g65/7feg60/7g25/7bg21/3fffff3g34/7777g",
  "136/6g21/eg42/3f3ffff7g11/7fffffffffeffffff767g15/7g11/3g23/3g47/77g16/7g17/777g68/7f7",
  "7g158/"]

/-- Packed bitset 16 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask16 : Nat := sunMask% [
  "g128/affdeffdfcbbfbffffffffabaffefffffffbfdfdg12/eg20/dfdffffffffbfffffffffeffdffefeg5",
  "2/7bg18/3fff7g23/7f7g71/dg206/dg19/eg35/cfff7f7g15/5f57g16/eg15/57ffffbfffffdg11/b7g10",
  "/11g16/bfffff13fffffbg16/dg11/bdffff77g262/8ffdfcg24/dddg15/a9g10/affbfffffffdg42/7feg",
  "21/77fffeg24/7fffff7g40/e7feffeg145/9fbffffffffbg12/dfdg20/dffffffbg17/dg10/affdg140/6",
  "fffffeffffef5fffdffffff27fffeffffff33fffdg12/a9ffff23g10/b9fffdfffffff9fffdfffffffdfff",
  "eg19/bfffffffdfdg13/bg11/bfffdg19/bfffdg11/dfffffffffdg32/dffffdffffffbffbffffffffbbbg",
  "27/dffffdg25/bbg12/dfeg33/7g25/dg35/dg48/dffffff7g24/5ffdg18/d7dffdfff7g50/6b2g21/afaf",
  "feffffffff7g15/bfffff2fafff333fffbbbg10/3g10/bfffff7g19/cg10/3f3g10/ag10/3g35/bbg11/97",
  "g11/dffffeg20/dg30/9fbffdg12/cffffddfbfffffffffbg13/7ffdffffffaffffefffffeg12/efdg14/d",
  "g37/dfffdffdg11/ddfffffffffdg11/dg136/"]

/-- Packed bitset 17 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask17 : Nat := sunMask% [
  "fffffff7ffffffddfdg13/7fff7g10/7g16/5fdfffffff77ffffddffdfff7g16/75g28/ddfdg13/bbg10/3",
  "f9fdff5f7g20/77fffffddfdffffffff1f7dfbbfffff7dfff7ff7g50/73bffdfdfffffffffbff3fff7fffd",
  "f7f7g15/d35ffffbg66/dg39/dfdfffffffffdg34/9f9ffdg12/bfbfbfffffffdddfff9fdfbfffffffbfff",
  "ff9fbffdffffff9f9fbdfdfdfffffffffdfffffdffffbg23/dfdg15/7fff77g12/5fff77ffffffdfffffff",
  "5ff77f7f7fdfdfffffffff5f57ff7f7f7fffffffff7f77g12/77ffff9g17/bfffbfffffff11ff7f1g11/9g",
  "11/33ff7ff9fffff5ff7fdg12/dffffffff7g15/7ff7g18/7fff7fffffffdffd75ffff77g14/7f77ffffff",
  "dfddfd7fff7fdfddfdff7f7fff7777g147/dfdg25/1ff7g14/9f9fffffffff3fb3ffffdfdf5fdfffffdfdg",
  "10/7ffbg16/77fff7g41/7ffffff7fffff7fffff7ff77fffffff7ff77g19/77ff77g18/dffdg14/7fff77f",
  "ffffffbfbf77fffb7ffffff5ffdfffbg10/dbf9bf7ffb7f5bfd3f7bff7fffffff7ffff7g49/dfdg15/9f9f",
  "fdbfffffbfbffddfffffdfffff9fffffdfffffffdg140/7fffffdg17/37g10/9bdfff1fdfffffffff99f3f",
  "f73ff7f73f33f99dbbf75f37ff9f73fbddffff5f7ffbbfbg15/77ff7fffdfdg13/3bg10/9bbfdffff3g14/",
  "37f75fffffffdfffdfffffff535ffffff7ff57f77ff7b7g19/9ffdg47/dfdffffffbfbfbg15/bfbfffffff",
  "fdfdfdbg22/7g19/bg11/5fff5g13/bffffffff7ff7ff7ff9fffdfffffffbg11/5f577f3fff7g18/dg21/7",
  "7g14/7f77g12/df7ffffff77g10/dg12/7g25/77g22/bbg12/7ff7ff7ff7ffffff3fffff3ffff7fffffffb",
  "g11/3g11/77ff777fff7g17/7g19/bffbffffffff3fb77g13/bf3fff7fff7fffffffbffbfffff7ffff7bff",
  "3ff7ff7f777fffb7g15/7g33/9fbffdg12/dffffd9f3f77ffffffbfffbdffff7fff3f3dg11/dffbf77g12/",
  "7f7fffffddfdg32/dg10/df5fdffdffd7f77ffffddffffffff7d57ff7fdffffdf7g134/"]

/-- Packed bitset 18 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask18 : Nat := sunMask% [
  "g14/dffdg13/7g33/dg71/dg13/bbg10/bfbfdg47/dg68/bbg17/bfffffffdg180/9f9g15/bfbfbfffffff",
  "dfdfff9fffbfffffffbfffffffbffdg60/dg21/7g13/5fff7g15/5fffff7f7g13/dfdg404/dg25/9g17/9f",
  "bg63/7g58/7g42/7ff7g41/7ffffffffbfbffffffbg41/7g68/dg17/9fbffdbfffffbfbg15/dg178/b7g10",
  "/bbdfff7g12/9ffff73fffff3ffbg14/dff7g32/7fffffffffdg13/3g11/9fffdffff3g14/3fff5g19/df7",
  "g18/7g170/5fff5g13/bg11/7ff7g32/7g44/7g17/77g21/77g73/bbg12/7fffff7ff7ffffff3fffff3fff",
  "f7g36/7g45/bffffffff3fb77g19/7fff7g40/7g49/9fbffdg17/ddffff7g22/7dg16/7g24/dg43/dfffdf",
  "ffffdg19/dg148/"]

/-- Packed bitset 19 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask19 : Nat := sunMask% [
  "4f08fff7119f10f4ff00ff8f5555df100fbf1f11ff20f0af2222af8f888f2223af931fff0860ff31f59f00",
  "4f8fb22bg10/a8cf4f44cfc8e8ffcf89fffa88ff88fcffaafbffffffffa88fffbf9fff88f9ffaaaaff8ffa",
  "ffeabaffcecfffffffff9fb9ff8c89ff98a9fffffffff88fffddddffc8c8ffff28fff2f8bffffffff8f9ef",
  "f46cefff3fbfff39bff1f9fff22aafff6ceff32baff22feff139bffffffff42caff0f9affffffff8a8effc",
  "fceff26aafcf28ffff44ff88f4ff88f1g14/9f11ffaaf2ffbaf2ff8f00ffaa22ffce4g16/dd5ff9a21ffff",
  "fffff888ffec44ffc8c2g122/4f54fff67cefccfcffc4f7ef4d54ef465fef5f55ff55f5ff667fffff54ef6",
  "e76effe5fff6474ef55f5ff4456ef5f75eg13/4475eff45cffff08fff64ccf80fc9f00ff8f444ccf000f8f",
  "1f1f9f01f88f667effff488faaafaf131fdff8a88f1519df00fa8f98a98ffffffff888cf44cccff44ccf5f",
  "f1fff2818f5cf6df14f18f54c4ff90cfafff91bf10f0ff36a3af1f848ff2a2af3abfef32a6af11939f1088",
  "fff0a19ffffffff888cfffffffd2c4afdfa8fffa88ff18f4ff18f1ff5c44ff180fff5f55g14/1f10ffba22",
  "ff1a0fff9820ff1951ff988fff1c2g10/999ffdc44ffffc8ffef8cffffffff8cfc9fccfdcfcccecfaaafaf",
  "bf9d9f88f88faaaaaf9fff8faaafafaa8fef88b88f999bff88888fbaabag13/cccccfc8c98f4f11g14/40f",
  "18fffffff444fcf5f179ff4f5cff223afff018f6f23af42ffcf40218f7333bf400f8fd0218ffffffff889c",
  "feccdcfc141ff4f56fff664dff6f6dfcffddf4444df555fdfdf55df64f4ff66f6ff4f46ff6e66ff474fdff",
  "fffff5d75dfccccdg14/eeeff4446dfc44fdg121/5f5ffff3d19f66f6ff08f58f4c44dfc98f8f1f519f08f",
  "08fffffff0f008f6666ef028fcf00208f11f1ff91919g19/44f4cfc0408fefcffff2408f21f49fa0f18fec",
  "cccfffffff7f559f22f09f226faf6f408fabeaef224fcfa8e88fb9d9bfa8c88f30618ffffffff8c8cf64f4",
  "efe040afcf8cfffa8cbfcefcff8affafceccef8a8fafff9dbf8afcafaaaeafcf8cafffffff9b9fff8eacaf",
  "9b9dbf8a8cbf9aadeffffffffa8cefdffdffcaccaffffffffa8a8f99fd9f88f9cfcecccf8a8f9f9fb99f8a",
  "fd8faaaaaf8f988feaeaaf8aafdfffffff9f999fffffff98a98ffffffff888dfffffffc8c8cf4f04ffff44",
  "df2fffbf0ff59f4f44df0f0f9f5f55ff0ffcff2f26bf4f249f3f26bf4f0fdf2f24bf1f159f2f149f1f259f",
  "ffffffff8ddf6f44dfff559f4f22fff2228f42f69f4ff38ff4e6cf402f8f5f339fc0f28f6a26af4f628f66",
  "ffaf422feff022ff513b9ffffffff2ffaffffffff8aacf4466cfffffff4f22fff201ff0ff4dfccfdcf4444",
  "cf040fff1ff1dff0f0cfa262ef0f02efa22fef060fcf1171ff1111dfffffff5021cffffffffc88cf55f5df",
  "c840cf4f48fffe4ccf08fc9fffffff4c4ccf4cffcf1f19df08f88f6e6eef1f19dfbaafaf0affcf18f98f1d",
  "399fffffff192b8fffffffff88cf6e6eefca6fcf5f55fff3119f51f59f13f19f7777ff999f9f1f119ffdff",
  "df3333bfdffddf3373ff13ffdf5135bf3191ff11159f11319ffffffffbf9df77ffffd9d99fefcdfff655ff",
  "ffffffecfdff7f55ff64ffff7f55ffe4f5ff6e67ff7f45ff667fff6f6fffffffff7555ff6445ff746dffff",
  "fffffeefff64f5ffe4c5ff4f64fff7f0bfffffff09f1af6f64ef113fbg13/2622af0f28ef3222bf422feff",
  "028af9131bf8ff0af1021affffffff8a8ff4464efc060bf"]

/-- Packed bitset 20 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask20 : Nat := sunMask% [
  "4f00fff3119f10f4ff00ff8f5555df100fbf1f11ff00f0af2222af8f888f2223af131fff0020ff11f19f00",
  "0f8f3223g10/a8cf4f44cfc8e8ffcf89fffa88ff88fcffaafbffffffff888fff9f9fff88f9ffaaaaff8ffa",
  "ffaabaffcecfffffffff9fb9ff8889ff98a9fffffffff88fffddddffc8c8ffff28fff2f8bffffffff8f9af",
  "f46cefff3fbfff39bff1f9fff22aafff6ceff32baff22feff139bffffffff028aff0f9affffffff8a8effc",
  "fceff26aafcf20ffff44ff88f4ff88f1g14/9f11ffaaf2ffbaf2ff8f00ffaa22ffce4g16/d55ff9821ffff",
  "fffff888ffcc44ffc842g122/4f54fff674efccfcff44f7ef4554ef445fef5f55ff55f5ff667fffff54ef6",
  "676eff65fff4474ef55f5ff4456ef5f75eg13/4475eff454ffff08fff64ccf00fc9f00ff8f444ccf000f8f",
  "1f1f9f01f88f667effff088faaafaf131fdff8a88f11199f00fa8f98a98ffffffff888cf444ccff44ccf5f",
  "f1fff2818f54f6df10f18f54c4ff108fafff91bf10f0ff32a3af1f808f32a2af32bfef32a2af11939f1080",
  "fff0a19ffffffff888cfffffffd2c0afdfa8fffa88ff18f4ff18f1ff5c44ff180fff5f55g14/1f10ff3a22",
  "ff1a0fff1820ff1911ff988fff182g10/999ff5c44ffffc8ffcf88ffffffff88fc9fccfdcfcccecfaaafaf",
  "9f999f88f88faaaaaf9fff8faaafaf8a8fef88b88f999bff88888fbaabag13/cccccfc8c98f4f11g14/40f",
  "18fffffff444fcf5f139ff4f5cff223afff018f6f23af42ffcf40218f7333bf400f8f50218ffffffff889c",
  "fcccdcfc141ff4f56fff664dff4f6dfcffddf4444df555fdf5f55df44f4ff66f6ff4f46ff6666ff474fdff",
  "fffff5575dfccccdg14/eeeff4446dfc44fdg121/5f5ffff3119f66f6ff00f18f4444df898f8f1f119f00f",
  "08fffffff0f008f6666ef020fcf00208f11f1ff11119g19/44f4cfc0408fefcffff2408f21f49f20f18fec",
  "cccfffffff3f519f20f09f226faf2f408fabeaaf224fcfa8e88fb9d9bfa8c88f30618ffffffff8c8cf64f4",
  "efe040afcf8cfffa8cbfcefcff8affafceccef8a8fafff9dbf8afcafaaaeaf8f8cafffffff9b9fff8aacaf",
  "9b9dbf8a8cbf9aadaffffffffa8cefdffdffcaccaffffffffa8a8f99fd9f88f98fcccccf888f9f9fb99f88",
  "f98faaaaaf8f988faaaaaf8aafdfffffff9f999fffffff98a98ffffffff888dfffffffc8c88f4f04ffff44",
  "df2fffbf0ff59f4f44df0f0f9f5f55ff0ff4ff2f26bf0f249f3f26bf0f0fdf0f24bf1f159f0f149f1f259f",
  "ffffffff8ddf4f44dfdf559f4f22fff2228f40f69f4ff38ff466cf402f8f5f339f40f28f6222af4f228f62",
  "ffaf422feff022ff51339ffffffff2ffaffffffff8aacf4466cfffffff4f22fff201ff0ff4dfccfdcf4444",
  "cf000fff1ff1dff0f0cf2222ef0f02ef222fef020fcf1131ff1111dfffffff1021cffffffff888cf55f5df",
  "c040cf4f08fffe4ccf08fc9fffffff4c4ccf4cffcf1f199f08f88f6e6eef1f199fbaafaf0affcf18f98f19",
  "399fffffff192b8fffffffff88cf6e6eefca6f8f5f55fff3119f11f59f11f19f7777ff999f9f1f119fddff",
  "df3333bfdffddf3333bf13ffdf1131bf1111ff11119f11319ffffffffbf9df77f7ffd9d99fefcdfff655ff",
  "ffffffecfdff7f55ff64ffff7f55ff64f5ff6667ff7f45ff667fff6f6fffffffff7555ff6445ff7465ffff",
  "fffffeefff64f5ffe445ff4f64fff3f0bfffffff01f1af4f64ef113fbg13/2222af0f20af3222bf022feff",
  "020af1131bf0ff0af1021affffffff8a8ff4464efc060bf"]

/-- Packed bitset 21 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask21 : Nat := sunMask% [
  "7ffffff7f7ff76feff77g22/7ff7g14/7777fff77fff6ff6ff7ff7ffeg19/eeff7f66g11/bffffeaffeffe",
  "fffffbffffffffeg14/bg20/efefffffffffbffbffafebffffebg10/efffffffffefeg24/bg21/3fbg15/3",
  "fbfff6effffffbg10/eefff2g11/aeefffefeg16/efffeffefffbfbg20/bbfbg14/bbfbffeg23/bbg22/ef",
  "eg123/7f7ffffefefffefefff7g11/6g10/77g23/e7fff7ffeff7ffffffffeff7g18/effffff7fffff7fff",
  "f67effbefeff73g11/6efffffffff33g16/bbffff337fffffffff3ffffffffefffeeg10/afeff76eeffff6",
  "g126/bffffebff3ffeg16/eg27/bf62ffffffffbff2ffff7bffffffff3f7g12/bffff66g20/ag47/abefff",
  "abefffaffbffbbfbffefefffbbebg16/efffffeg21/77g10/e6g13/7g14/7fe3ff66fffffffbff7ff7ffef",
  "eg33/7ffffff77ffff7g28/7g19/7ffff77fffffffff7f7g27/77g130/7f7fffffffff77g28/bffbg15/7f",
  "7ff37ffffbfffff7ffbffbg23/7ff7ffff7g15/affefff7f7g20/33f7g14/bbeeff226g15/affeff32e7ff",
  "fffffffeeeff76f6ffeg12/afeffeffefffbg10/eeg10/bbg22/bbg22/bg36/efeg20/eeg28/eg42/eg16/",
  "7ff7fffff6g20/eg11/3g23/6ffffffff7ff3ff7ffaffeffbg17/7ffeffffffff7f73ffffffff73ffff7g2",
  "4/bf3g20/73fffffff7g27/bfbff7777g128/7f7bffff6g21/eg11/3bfbg26/7ffbff7g11/3f6bg11/eff7",
  "e6effff7g10/3g11/3g41/77g15/bbffffbfffffb37g10/bfffff7g17/777g50/677fff6f7g17/effffe6g",
  "10/eefffffffffefeg123/"]

/-- Packed bitset 22 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask22 : Nat := sunMask% [
  "g12/7fffff7g23/7g17/7fffffff7fff6g35/7f6g17/eaffeffeg50/efeg15/effbffffebg20/efeg24/bg",
  "23/bg17/bffffeg17/eeg23/eg16/efffeffefffffbg20/bffbg14/bffbffeg23/bg158/eg58/7fff7g14/",
  "eff7g37/7effbfffff7g13/efffffffff3g17/bfffffff7g18/effffeg15/7ffeffff6g131/efff3g47/bf",
  "62g11/7g14/3f7g17/66g20/bg77/bffbg154/7g53/7fffff7g39/7g176/bg17/7g68/bffffffff7g23/7g",
  "16/eeff7f7g15/effeffffe7g14/7ff6ffeg14/effeffeg26/bg47/bg89/eg68/6g32/3g23/6ffffffff7f",
  "fffffffeffeffbg17/7g29/7g26/3g20/7g41/7f77g338/bg89/7f7fff7f7g171/"]

/-- Packed bitset 23 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask23 : Nat := sunMask% [
  "g128/ebffeffeg14/eg14/bg20/eg11/bffbg22/eg58/7fbg15/7fbfff6effffffbg15/7g43/eg26/bg23/",
  "eg23/bg23/eg132/efefffffefff7g11/6g35/e7fff7ffeg14/7g36/6feffbffeg15/6g10/33g16/bbffff",
  "33g10/3g24/affff76feg137/bg53/ag11/ag35/6g20/ag47/bfefffffffffeffbg34/efffffeg34/6g28/",
  "7fe3fff6fffffffbff7ff7g320/bg18/7ffff37g10/7ffbg26/7fffffff7g15/effffff7f7g20/33g17/bf",
  "eff22g23/3f7fffffffffefefffffeffeg17/effeg14/eg11/bbg22/bbg22/bg36/efeg21/eg71/eg25/6g",
  "20/eg11/bg23/effffffff7g35/eg26/7g26/bg21/3g35/bffff7777g136/6g21/eg41/7ffbg14/3f7bg11",
  "/eff7f6fffff7g10/7g11/3g71/77g10/bfffff7g17/777g51/77fff6f7g23/7g23/eg123/"]

/-- Packed bitset 24 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask24 : Nat := sunMask% [
  "g68/7g41/7g17/ebffeffeg29/bg20/eg14/bg32/efeg24/bg21/3fbg15/3fbfff6g23/3g17/efeg20/eff",
  "efffffbg23/bg15/bfbffeg47/eg132/efefffffefff7g11/6g11/7g23/eg41/eg17/6fefffffeff73g11/",
  "6g10/73g17/bfffff7g40/76feg137/bg52/7ag16/7g24/bffff76g87/bfbfffffffffbg59/6g28/7ff3ff",
  "e6g13/7g323/bg15/7fffff7g48/7g24/7g40/eeff7f7g24/7g14/7ff6ffeg17/effeg111/eg23/eg28/eg",
  "68/6g56/effffffff7fffff7g56/7g24/bf3g20/73g37/bff77f7g255/bg53/7g47/7g70/7f7fff7f7g171",
  "/"]

/-- Packed bitset 25 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask25 : Nat := sunMask% [
  "fffffff7g53/77ffff77g41/7g17/eaffeffeg14/eg35/eg11/bffbfffffbg16/efffffffffefeg46/7fbg",
  "15/7fbfff6eg34/eeefffefeg20/eg29/bg17/bbffffeg23/bbg155/efefffffefff7g11/6g35/e7fff7ff",
  "eg14/7g36/67effbffeff77g11/6efffffffff33g16/bbffff337fffffffffbg24/efefff6feffffeg131/",
  "ebfffffeg16/eg29/62g11/eg16/7g17/66g20/bg47/bg11/bg77/eeg28/7fffff66g60/7g53/7fffff7g3",
  "9/7g176/bg15/7f7g17/bg34/7g15/bffffff7f7g20/33g16/bfeeff22eg22/bf7fffffffffeeefff6f6ff",
  "eg12/bfefffffefffbg23/bg23/bg59/efeg21/eg71/eg25/6g20/eg11/3g23/effffffff7g14/bg17/7g2",
  "3/7fffff7g24/bfbg20/73fffffff7g32/7777g136/6g34/bfbg46/7bg11/effff6g16/3g70/bbg11/bg17",
  "/7g17/777g50/777fff7f7g23/7g147/"]

/-- Packed bitset 26 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask26 : Nat := sunMask% [
  "g12/7fffff7fffbg19/7fffbg11/ef6feg21/eeffeg15/efef7feg16/eeaffeefeg26/eeg13/afffffbg17",
  "/bffeffbffffebg10/efffffffffefeg10/afeg11/bfff6eeg29/eeff3fbfff7g18/eeaffbfbefffffffff",
  "ebefffffeff7g12/efffeffefffffbg20/effag14/ebeg29/eg11/ebffffeeffeeeg130/e7efffffffff7f",
  "7ffff77fff7g10/77f7g11/6ff6f77ffff7g16/efeff7f77eg20/6g11/efeffe6ffff73g11/7g10/63feg1",
  "1/effebfffff7g11/7ffffeafeg20/7ffefff6g17/eg11/eg17/eg41/eg29/eg16/7ff7g10/76g26/7ffbf",
  "ffffag16/7g24/bffff76g87/bfbfffffffffbfbg44/73ffbffffffff7g26/ef7ff3af73g11/7f7fffaffa",
  "g26/7f7g10/7ffff7f7fffffffff7f7g14/77g18/77fff77g39/7fffffff7g136/6f6fffbffbfff77g17/6",
  "bg10/efff7f7eff3g20/bg26/6e7g23/7fffffeg17/6g11/6ffffeeff7f7g15/effeffffe7g10/efff7ff6",
  "fffff7g14/eefeffffffbffefeg14/eefebfffffffeffeeg23/bfffffbfffffeg11/eg20/effeg14/eg16/",
  "eeg10/effeefefffeg64/6g17/eg14/6ffeffffffff6g11/7g14/7ffeffeff7g17/7ffffffff7g29/7fff7",
  "g11/bf3g11/bff77ffff737g39/7f77g260/7fffff7ff3ffff77g32/77f3g21/bffbffbg13/bff7g37/7g1",
  "8/7ffffffff7ff7ff7f7fff7f7g39/7ffffffff7g11/2ffffffff7bf3bfff7efff7g25/eef77f3bffbg11/",
  "373bfffffff7f67efffffffffebffff66efffffff"]

/-- Packed bitset 27 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask27 : Nat := sunMask% [
  "g18/7fffbg19/7fffbg13/7g47/7g19/eag53/bg17/bffeffbfffffbg33/efeg11/bg39/7fbfff7g19/eaf",
  "fffbeg46/bg23/bg201/e7efffffffff7f7fffffffff7g11/7f7g41/eg39/efefffeffff77g11/7g10/77g",
  "23/7g19/eg20/7ffeg143/7g47/ag16/7g24/bffff76g89/bg69/7g28/7ff3af77g13/7ffffffag39/7fff",
  "f7f7g26/77g18/7ffff77g39/7g192/7fffff7g73/7g40/eeff7f7g15/effeffffe7g14/7ff6g20/eefeff",
  "ffffbg23/bg35/bg44/eg52/efffeg64/6g71/7ffeffeg98/77g40/7f77g266/7g41/77g26/bg19/7g71/7",
  "f7fff7f7g60/2ffffffff7ff3bffffffff7g31/bg16/73bfffffff7f67eg10/bffff66ffffffff"]

/-- Packed bitset 28 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask28 : Nat := sunMask% [
  "g12/7fffff7g41/7g43/efff7feg17/eag53/bg20/effbffffebg10/efffffffffefeg89/eg17/eg23/eg1",
  "2/bg23/bg68/efeg132/eg77/eff7g38/effffffff7g68/eg20/7ffeg140/7g50/ag41/bffff76g310/7ff",
  "fff7g39/7g194/7g77/7g23/7g16/eeff7f7g15/effeffffe7g10/efff7ff6g257/eg56/7g17/effeff7g1",
  "7/7g56/3g14/7fffff7g41/7f77g266/7ff7g38/7ff7g41/bff7g71/7f7fff7f7g60/affffffff7ff3g68/",
  "7f67g10/ebffff66ffffffff"]

/-- Packed bitset 29 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask29 : Nat := sunMask% [
  "6fefffffffff7fffff7g11/7fefffffffff6fffff6fefffffffff7fffffffdfff6fefffffffff6feg17/ef",
  "ff6fcfffefefffef8fffff8affeffcg16/8g15/ag11/effeffefcfffffffffbfb9ffef89ffbfb9g10/afff",
  "fffdffefcfffffbdfffff8g11/9g23/dffffbg12/bg10/bg11/acfffff9g10/ecfffffcfffffbg10/efffe",
  "fffffeg23/afffffbg17/efcg17/dfffbg13/efffefeg129/6fdefffffeffeffeffeg11/7fdg15/eg14/ef",
  "fffdfff6g11/6fdeff7g17/eg13/98ffffccffaffcff6g13/cfffffffffaffeff6g11/efafff3f9fffffaf",
  "ffbfffff7ffbfffffdg10/bcfffffcffffcdff7ff7fffff5ff7ff6fffffdg20/7ff4ff7g14/6ff7g17/7ff",
  "efffffdg11/eg11/dffffecffffcfff3ff4ff7ff1ffffffff7feg29/e2g10/e7ffffd9ffffdfff3g14/dff",
  "ffc4ffffc9ffffddffffffffbffdfffffdg23/dffbfbg21/bfffffbf9fffffddffbfbbg22/d9ffffd7g14/",
  "eg13/cg17/efffffffffefffffeg19/cg17/efffefcdffffd5ff6fdffffffcfffffeffeffdffffffff7fdg",
  "12/dff6g11/6ffeff6fdg12/dffefdcg20/7ffeffffdg125/dg12/7fffff5g10/9g12/dg17/7ffff9fffff",
  "b7g10/91g29/1ffefcfffffffffbffdffeff1g20/2ff4ff2fefffffffffefeaff2fcfffafffffbff9ffefc",
  "8fffff1g10/ecff7ff4ffefe5ffff9dffff8cffeffcg26/afffffffag15/bf9fffafafffff9dffef8fffff",
  "fdg10/affffffdg16/9ag11/9g10/bg30/affbfbfffffffffbf99ffffffffbfb9g10/bcg10/d9ff6ff6fff",
  "ff6ff2fffff7ff7ffffffff7g11/2ffeg20/6fffff2ff7ffffffff6ff6ff3g17/6ffffffff7ff7fb7fffff",
  "fff7ff7ff7ffbffffffff7fbg12/7ff7fbg15/7g13/bg27/7ff7ffffffff7fb3ffff81ff6ffcffeffdffff",
  "ffff7fcg12/4ffafeg15/2f8fff7ff7ffbf9fffffffff7fb1g10/bdff7ffdffefc1ffffeaffffeffffffeg",
  "29/effffeg11/ag29/bbg11/effffeeg11/5ffffb3g11/7g10/bg15/bfbg12/7ffbg11/bfbfffffb5ffbfb",
  "g12/dg11/9ffefcdffffd5g11/dg20/effdg14/efffff7g17/6fc5ff7g20/dffefd5ff6fe4fffff6ffffff",
  "ff6ff5ffffffff7g17/6fefffffffff7fffffefeg12/dfffff4ff7ff5g11/dffffe4ffefe5ff"]

/-- Packed bitset 30 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask30 : Nat := sunMask% [
  "eg119/ef9fffff8ag22/cg30/effffdg15/efcbffbfbbg10/efffffffffefcg131/efffefffffeg23/ag25",
  "/dg17/dfffbg13/efffffeg129/efdefffffeg22/dg30/effffffffeg11/efdeg34/9affffceffefffffeg",
  "23/affeg16/afffff9g18/bg17/eg10/dg48/eg17/eg23/eg17/eg17/effffffffbg50/ag26/bg20/effff",
  "fbg244/dg29/dg53/dg155/dg29/dg35/9g17/9bg29/bffefdfffffffffbfffffeffbg23/eg16/eaffbfdf",
  "ffag20/bg10/eefffffeg16/8effeg29/eg25/dg15/ef8g17/eg23/9ag53/affbfbg23/bg12/eg10/dbffe",
  "ffefffffeffag29/effeg26/ag11/effeffbg31/bg126/bg56/bfbg23/bbg29/effffeg36/eg16/ag29/bb",
  "g11/effffeeg128/efdfffffdg33/eg41/eg38/efffffeg100/eeffffefff"]

/-- Packed bitset 31 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask31 : Nat := sunMask% [
  "g104/efffffeg11/bfffff8bffeffdg16/cg27/efffffeg11/bfb9ffefabffbfbg11/afffffffffefeffff",
  "fbg60/bg22/aeg16/eefffffeg16/efffeg29/bg23/efdg17/dfffbg19/eg129/7g14/eg14/7fdg30/efff",
  "fdfff7g13/deff7g31/bdffffccffbffcff7g13/cfffffffffbg19/bfff3f9fffffffffbg14/dg10/bcfff",
  "ffeg131/dffffefff3ffeff7ff3g10/eg29/e2g11/7ffffd9ffffdfff3g14/dffffe6g160/cg33/eg19/cg",
  "17/efffffefffffffff7g29/7fdg27/7fffffffdg12/dffffdg21/7g163/dg12/dg17/7ffff9ffffff7g10",
  "/91g44/bffffffff7g20/3g17/efeeff2fefffeg20/7g10/eeff7ff6ffeffffffffdfffffcfffffcg65/dg",
  "11/dg34/dag11/bg41/effffbfffffffffbf99g22/bdg14/7ff7fffff6ffffffff7ff7ffffffff7g11/3g2",
  "3/efffff2g17/bg17/7g11/7fb7ffffffff7fffff7ffbg44/7g41/7ff7g131/bffffeffffffeg76/bbg11/",
  "effffeg17/bg69/bfffffffbfffffbg36/5g56/7g19/e5ff7g149/"]

/-- Packed bitset 32 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask32 : Nat := sunMask% [
  "7g11/7fffff7g41/7g11/7g31/efff7feg17/eaffeg47/effeg20/efebfffffbg10/efffffffffefeg89/e",
  "g17/eg23/eg33/bg47/bg19/eg138/eg62/7g14/eff7g37/eeffbfffff7g13/efffffffffbg23/7g38/eff",
  "fffeffffeg90/eg17/eg22/efff3fffff7ff7g40/e2g11/7g14/3g19/e6g20/bg59/bg17/bffbg146/7g59",
  "/7g47/7g194/7g11/7g41/7g14/bffffffff7g23/7g16/eeff3fffffag11/effefffff7g10/eeff7ff6ffe",
  "ff7g11/effeg29/bg23/bg62/eg53/eg56/7ff7fffff6g32/bg23/7ffffffff7ffffffffeff6ff3g17/7ff",
  "ffffff7ff7ff7g41/7g62/7ff7g136/eg96/effffeeg29/7g41/7g23/7ffbg89/efffff7g19/e7g26/eff7",
  "g11/6ffffffff7ff7g38/7g29/7ff7g16/e6ffffffff"]

/-- Packed bitset 33 in the quad geo5r00pos x certificate. -/
noncomputable def certificateQuadGeo5R00PosXMask33 : Nat := sunMask% [
  "efeg29/eg15/efeg21/eg31/efffffefffffffffef9fffffdg23/9g15/eg11/efffffeg17/efbbffbfbg11",
  "/bfffffffffeg68/bg64/efffefffffeg23/bfffffbg19/dg17/dfffbg19/eg131/deg28/dg30/effffdg1",
  "7/deg34/9affffceffafffffeg23/bg19/bfffff9fffffbg29/beg77/eg23/eg17/eg26/bg50/ag26/bg20",
  "/eg160/eg17/efffffffffefffffeg37/eg24/eg38/eg11/eg23/effeg23/eg130/dg29/9g35/9fffffbg1",
  "1/9bg32/efcfffffffffbfffffeffbg26/ag11/efeaffafefffeg20/bg10/eefffffeffefefffffbfffffc",
  "eg58/9fffffbg11/8g17/ag23/deg11/bg10/bg30/affbfbg21/bfbg11/beg14/effefffffeffag53/efff",
  "ffeg17/bg31/bg18/bg100/bfffffefffffffffeg13/eg15/efeg15/afag23/bbg10/bg17/eeffffeg41/e",
  "g11/ag29/bbg11/effffeeg40/bg15/bfbg15/bg19/bg153/efeefffffeffffffffeg29/eg17/eg43/eeff",
  "ffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R00PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R00PosXMask1
private noncomputable def m2 : Nat := (sunMask% ["g2880/"])
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := (sunMask% ["g2880/"])
private noncomputable def m5 : Nat := (sunMask% ["g2880/"])
private noncomputable def m6 : Nat := certificateQuadGeo5R00PosXMask2
private noncomputable def m6c0 : Nat := certificateQuadGeo5R00PosXMask3
private noncomputable def m7 : Nat := certificateQuadGeo5R00PosXMask4
private noncomputable def m8 : Nat := (sunMask% ["g2880/"])
private noncomputable def m9 : Nat := certificateQuadGeo5R00PosXMask5
private noncomputable def m10 : Nat := certificateQuadGeo5R00PosXMask6
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := certificateQuadGeo5R00PosXMask7
private noncomputable def m13 : Nat := certificateQuadGeo5R00PosXMask8
private noncomputable def m14 : Nat := certificateQuadGeo5R00PosXMask9
private noncomputable def m15 : Nat := certificateQuadGeo5R00PosXMask10
private noncomputable def m16 : Nat := certificateQuadGeo5R00PosXMask11
private noncomputable def m17 : Nat := certificateQuadGeo5R00PosXMask12
private noncomputable def m18 : Nat := certificateQuadGeo5R00PosXMask13
private noncomputable def m19 : Nat := certificateQuadGeo5R00PosXMask14
private noncomputable def m20 : Nat := certificateQuadGeo5R00PosXMask15
private noncomputable def m21 : Nat := certificateQuadGeo5R00PosXMask16
private noncomputable def m22 : Nat := certificateQuadGeo5R00PosXMask17
private noncomputable def m23 : Nat := (sunMask% ["g2880/"])
private noncomputable def m24 : Nat := certificateQuadGeo5R00PosXMask18
private noncomputable def m25 : Nat := (sunMask% ["g2880/"])
private noncomputable def m26 : Nat := (sunMask% ["g2880/"])
private noncomputable def m27 : Nat := certificateQuadGeo5R00PosXMask19
private noncomputable def m27c0 : Nat := certificateQuadGeo5R00PosXMask20
private noncomputable def m28 : Nat := (sunMask% ["g2880/"])
private noncomputable def m29 : Nat := certificateQuadGeo5R00PosXMask21
private noncomputable def m30 : Nat := certificateQuadGeo5R00PosXMask22
private noncomputable def m31 : Nat := certificateQuadGeo5R00PosXMask23
private noncomputable def m32 : Nat := certificateQuadGeo5R00PosXMask24
private noncomputable def m33 : Nat := certificateQuadGeo5R00PosXMask25
private noncomputable def m34 : Nat := certificateQuadGeo5R00PosXMask26
private noncomputable def m35 : Nat := (sunMask% ["g2880/"])
private noncomputable def m36 : Nat := certificateQuadGeo5R00PosXMask27
private noncomputable def m37 : Nat := (sunMask% ["g2880/"])
private noncomputable def m38 : Nat := certificateQuadGeo5R00PosXMask28
private noncomputable def m39 : Nat := certificateQuadGeo5R00PosXMask29
private noncomputable def m40 : Nat := certificateQuadGeo5R00PosXMask30
private noncomputable def m41 : Nat := certificateQuadGeo5R00PosXMask31
private noncomputable def m42 : Nat := certificateQuadGeo5R00PosXMask32
private noncomputable def m43 : Nat := certificateQuadGeo5R00PosXMask33
private noncomputable def m44 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [9, 28, 45, 50, 68, 91, 104, 121, 134, 149, 173, 177, 196, 219, 238, 241, 260, 277, 298, 313,
    323, 343, 352, 371, 395, 413, 417, 437, 458, 464, 481, 504, 522, 531, 546, 560, 584, 598, 622,
    636, 652, 667, 679, 694, 705, 735, 736, 753, 776, 786, 814, 830, 836, 853, 869, 890, 899, 914,
    939, 957, 960, 977, 996, 1023, 1039, 1050, 1068, 1073, 1088, 1108, 1120, 1137, 1167, 1174,
    1195, 1212, 1223, 1236, 1263, 1277, 1293, 1306, 1313, 1334, 1351, 1375, 1379, 1392, 1422,
    1433, 1444, 1457, 1472, 1495, 1517, 1525, 1547, 1566, 1573, 1585, 1604, 1618, 1644, 1657,
    1679, 1694, 1702, 1715, 1742, 1744, 1775, 1777, 1798, 1812, 1833, 1849, 1864, 1881, 1892,
    1916, 1924, 1950, 1962, 1969, 1986, 2008, 2017, 2043, 2048, 2064, 2084, 2096, 2118, 2130,
    2158, 2164, 2188, 2201, 2221, 2225, 2255, 2256, 2284, 2297, 2313, 2329, 2340, 2366, 2376,
    2386, 2410, 2423, 2444, 2449, 2474, 2486, 2504, 2513, 2529, 2553, 2570, 2589, 2594, 2619,
    2638, 2643, 2670, 2682, 2691, 2715, 2722, 2749, 2763, 2772, 2793, 2811, 2826, 2835, 2861,
    2874, 2880, 2905, 2919, 2933, 2957, 2972, 2981, 2993, 3018, 3027, 3043, 3068, 3084, 3088,
    3112, 3133, 3149, 3164, 3178, 3192, 3213, 3228, 3244, 3258, 3277, 3282, 3310, 3317, 3334,
    3350, 3364, 3391, 3397, 3410, 3432, 3444, 3456, 3476, 3503, 3506, 3527, 3537, 3552, 3582,
    3587, 3614, 3622, 3635, 3654, 3671, 3684, 3709, 3727, 3743, 3755, 3760, 3778, 3796, 3820,
    3828, 3846, 3867, 3879, 3891, 3918, 3929, 3947, 3967, 3977, 3989, 4011, 4025, 4033, 4057,
    4066, 4087, 4109, 4119, 4139, 4152, 4169, 4188, 4204, 4220, 4231, 4245, 4269, 4280, 4303,
    4310, 4322, 4338, 4367, 4374, 4385, 4411, 4419, 4438, 4450, 4468, 4482, 4504, 4525, 4529,
    4557, 4561, 4588, 4602, 4616, 4625, 4646, 4665, 4687, 4696, 4715, 4733, 4747, 4764, 4775,
    4788, 4801, 4821, 4833, 4860, 4871, 4893, 4908, 4913, 4929, 4956, 4969, 4977, 4993, 5022,
    5024, 5055, 5058, 5072, 5095, 5115, 5125, 5151, 5160, 5178, 5186, 5206, 5220, 5245, 5260,
    5265, 5291, 5301, 5327, 5337, 5345, 5367, 5378, 5396, 5420, 5439, 5447, 5457, 5478, 5503,
    5517, 5528, 5548, 5566, 5580, 5584, 5607, 5624, 5637, 5655, 5671, 5695, 5699, 5725, 5735,
    5753, 5775, 5785, 5806, 5817, 5825, 5853, 5865, 5875, 5901, 5912, 5929, 5943, 5966, 5971,
    5989, 6011, 6022, 6039, 6053, 6067, 6082, 6109, 6120, 6136, 6159, 6167, 6191, 6206, 6220,
    6224, 6241, 6258, 6273, 6296, 6310, 6324, 6338, 6355, 6368, 6392, 6408, 6417, 6437, 6461,
    6465, 6483, 6497, 6522, 6536, 6556, 6560, 6580, 6599, 6621, 6630, 6645, 6668, 6686, 6699,
    6710, 6729, 6750, 6764, 6775, 6797, 6814, 6819, 6834, 6850, 6876, 6889, 6897, 6927, 6943,
    6956, 6970, 6980, 7005, 7012, 7036, 7053, 7061, 7075, 7103, 7112, 7124, 7140, 7155, 7177,
    7190]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat := [7202,7223,7236,7256]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [7270]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 24 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [7270]
private theorem eq3 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [7270]
private theorem eq4 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [7270]
private theorem eq5 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [7287, 7311, 54, 7317, 7337, 104, 7352, 7365, 7382, 7400, 238, 7415, 7439, 7441, 7465, 7473,
    7495, 7515, 7520, 196, 7537, 7555, 7572, 7597, 413, 7603, 7624, 7640, 7650, 7666, 7680, 1379,
    7706, 7720, 7732, 7751, 7760, 7789, 7795, 7822, 7829, 7844, 7865, 7874, 7894, 7914, 7925,
    7944, 7961, 636, 7978, 7988, 8011, 8024, 8039, 8049, 8066, 8089, 8098, 8124, 8137, 8152, 8162,
    8178, 8192, 8216, 8226, 8245, 8256, 8287, 8301, 8313, 8322, 8347, 8354, 560, 8378, 8389, 8402,
    8426, 8434, 1039, 8450, 8472, 8480, 8503, 8523, 8543, 8555, 8569, 8585, 8595, 8619, 8634,
    8653, 8670, 8687, 8703, 8719, 8724, 8738, 8759, 8779, 8785, 8806, 8816, 8843, 8860, 8864,
    8891, 8901, 8917, 8938, 8949, 8974, 1050, 8991, 9003, 9014, 9037, 9055, 9069, 9072, 9103,
    9107, 9125, 9140, 9152, 9171, 9192, 9206, 9230, 9237, 9258, 9265, 9288, 9299, 9312, 2078,
    9342, 9345, 9373, 9390, 9400, 9422, 9439, 9452, 9467, 1715, 9485, 9501, 9518, 9529, 9551,
    9559, 9572, 9597, 9604, 9624, 9640, 9658, 9678, 9681, 9710, 9721, 9734, 9757, 9770, 9786,
    9797, 9815, 9825, 9848, 9867, 9876, 9899, 9919, 9923, 9942, 9958, 9973, 9987, 10012, 10016,
    10044, 10055, 3133, 10070, 10080, 10107, 10118, 10135, 10155, 10171, 10185, 10205, 10220,
    10235, 10250, 10261, 10284, 10290, 10306, 10331, 10340, 10362, 10372, 2715, 10392, 10402,
    10428, 10440, 10460, 10464, 10485, 10498, 10521, 10529, 10558, 10567, 10580, 10595, 10611,
    2048, 10635, 10651, 10668, 10681, 10700, 10718, 2221, 10730, 10746, 10754, 10770, 10784,
    10804, 10818, 10839, 10862, 10878, 10885, 10900, 10919, 10930, 10954, 10964, 10978, 10994,
    11008, 11026, 11040, 11056, 11086, 11090, 11119, 11127, 11146, 11157, 11173, 11191, 11212,
    11224, 11246, 3377, 11261, 4109, 11268, 11294, 11306, 11316, 11332, 11345, 2745, 11374, 11383,
    11404, 11415, 11432, 11448, 11464, 11479, 11488, 11511, 11527, 11538, 11557, 11583, 11588,
    11609, 11620, 11644, 11657, 11678, 11686, 11700, 11713, 11741, 11751, 11772, 11791, 11801,
    11815, 11827, 11855, 11869, 11883, 11901, 11910, 11928, 11949, 11959, 11968, 11995, 12008,
    12025, 12043, 12053, 12077, 12088, 12110, 12126, 3282, 12139, 12150, 12167, 12180, 12200,
    2568, 12215, 12229, 12246, 12265, 3364, 12274, 12294, 12310, 12324, 4121, 12341, 12355, 12372,
    12393, 3537, 12406, 2691, 2720, 12430, 12447, 12458, 12473, 12490, 12501, 12521, 12537, 12549,
    12566, 12584, 12601, 12608, 12633, 12649, 12658, 12677, 12688, 12714, 12729, 12740, 12762,
    12770, 12785, 12810, 12821, 12843, 12849, 12875, 12887, 12906, 12925, 12935, 12948, 12974,
    12989, 12994, 13017, 3991, 13028, 13052, 13066, 2792, 13074, 13096, 13108, 13128, 13143,
    13164, 13176, 13185, 13215, 13219, 13232, 13261, 13267, 13290, 13304, 13318, 13332, 13352,
    13368, 13391, 13392, 13421, 4521, 13432, 13454, 13464, 13487, 13500, 13516, 13526, 13540,
    13566, 13581, 13595, 13609, 13621, 13647, 13653, 13675, 13680, 13707, 13724, 13729, 13756,
    13768, 13791, 13799, 13814, 13833, 13847, 4860, 13866, 13874, 13896, 13913, 13934, 13939,
    13965, 13977, 13987]
private theorem eq6c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (2, -1, -1) (0, 1, 1) c6c0
  = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [14013, 14029, 14041, 14053, 14077, 14095, 14100, 14123, 14136, 14147, 14168, 14186, 14194,
    14221, 14236, 14255, 14265, 14286, 14301, 14306, 14335, 14338, 14367, 14381, 14392, 14403,
    14421, 14433, 14459, 14471, 14480, 14502, 14524, 14539, 14551, 14569, 14583, 14596, 14614,
    14625, 14653, 14669, 14673, 14694, 14708, 14721, 14748, 14754, 14783, 14786, 14809, 14824,
    14832, 14863, 14865, 14890, 14909, 14921, 14931, 5580, 14952, 14973, 14981, 14997, 15010,
    15027, 5691, 15052, 15070, 15073, 15100, 15114, 15122, 15138, 5853, 15164, 15177, 15191,
    15215, 15222, 15238, 15258, 15273, 15291, 15311, 15313, 15331, 15351, 15372, 15378, 15404,
    15408, 15434, 15454, 15471, 15476, 15499, 15511, 15534, 15551, 15554, 15569, 15598, 15604,
    15621, 15635, 15663, 15670, 15683, 15710, 15723, 15729, 15754, 15762, 15790, 15801, 15814,
    15837, 15852, 15860, 15879, 15901, 15916, 15931, 15944, 15962, 15976, 15990, 16008, 16021,
    16040, 6392, 16053, 16074, 16090, 16110, 16123, 16136, 16146, 16160, 16182, 16201, 16218,
    16226, 16254, 16271, 16287, 16292, 16308, 16321, 16351, 16360, 16370, 16399, 16401, 16418,
    16433, 16454, 16478, 16482, 16505, 16523, 16534, 16557, 16569, 16584, 16605, 16622, 16633,
    16649, 16667, 16687, 16698, 16707, 16730, 16740, 16763, 16771, 16792, 16810, 16818, 16838,
    16858, 16868, 16895, 7036, 16908, 16913, 7075, 16931, 7155, 16952, 16961, 16978, 16995, 17008,
    17027, 17045, 17058, 17086, 17090, 17111, 17126, 17142, 17159, 17173, 17196, 17204, 17228,
    17245, 17248, 17269, 17280, 17296, 17318, 17341, 17354, 17375, 17384, 17397, 17422, 17431,
    17453, 17464, 17487, 17502, 17504, 17534, 17545, 17559, 17570, 17597, 17612, 17623, 17644,
    17654, 17671, 17687, 17708, 17712, 17742, 17752, 17775, 17782, 17807, 17819, 17829, 17849,
    17869, 17873, 17902, 17904, 17934, 17947, 17967, 17978, 17986, 18007, 18029, 18044, 18048,
    18076, 18082, 18102, 18113, 18142, 18152, 18167, 18189, 18206, 18208, 18238, 18250, 18256,
    18278, 18293, 18312]
private theorem eq6c450 : m6c0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [18320, 18336, 18365, 18371, 18389, 18414, 18430, 18446, 18451, 18470, 18484, 18502, 18520,
    18532, 18547, 18562, 18590, 18598, 18620, 18634, 18647, 18665, 18680, 18703, 18706, 18720,
    18737, 18765, 18774, 18788, 18803, 18831, 18844, 18856, 18875, 18892, 18905, 18927, 18943,
    18945, 18968, 18986, 19004, 19016, 19024, 19051, 19068, 464, 1375, 1109, 19076, 19094, 19115,
    19125, 19138, 19167, 19180, 19196, 19204, 19218, 19239, 19257, 19266, 19294, 19308, 19316,
    19334, 19356, 838, 343, 1137, 1212, 19368, 19386, 19402, 19417, 19431, 19444, 19465, 19485,
    19490, 19508, 19521, 19551, 19566, 19580, 19584, 19600, 19631, 19643, 19657, 19676, 19693,
    957, 19706, 19715, 19732, 19746, 19762, 19781, 19799, 19809, 1277, 19825, 19850, 19863, 19874,
    19901, 19912, 2188, 19926, 19943, 19954, 19980, 19984, 20014, 20031, 20032, 20055, 20065,
    20082, 20100, 20126, 20137, 20158, 2880, 20161, 20187, 20205, 20211, 20237, 20249, 20261,
    20274, 20296, 20317, 20327, 20351, 20360, 20374, 3027, 20386, 20412, 20423, 20442, 20456,
    20477, 20486, 20505, 1833, 20519, 20542, 2376, 20545, 20571, 20576, 20605, 20616, 20625,
    20641, 20659, 20678, 20690, 20704, 20727, 20742, 20760, 20775, 20795, 20815, 20829, 20838,
    20849, 4152, 3587, 20872, 20894, 20903, 3654, 20912, 20934, 20956, 20963, 20991, 21004, 21018,
    21036, 21047, 21060, 21076, 21103, 21119, 21120, 21146, 21157, 21170, 1128, 21196, 21212,
    21230, 21237, 2008, 21249, 21271, 21292, 21311, 21319, 21341, 21345, 21370, 21377, 21392,
    21419, 3244, 2386, 21428, 21440, 21470, 21482, 21492, 21509, 21535, 21541, 21553, 21581,
    21585, 21602, 21621, 21644, 3414, 21657, 21665, 21688, 21708, 21725, 21739, 21753, 21768,
    21786, 21797, 21822, 21827, 21854, 21856, 21880, 21891, 21915, 21921, 21938, 21962, 21972,
    21985, 22014, 22017, 22033, 22054, 22073, 22083, 22107, 22124, 22140, 22156, 22168, 22176,
    22201, 22217, 22232, 22246, 22267, 22279, 22299, 22304, 22330, 22336, 22363, 22381, 4765,
    22386, 22408, 4908, 22422, 22436, 22448, 22467, 22482, 22500, 22522, 22533, 4971, 22555,
    22569, 5058, 22580, 22606, 22611, 22634, 22644, 22668, 22676, 22693, 22719, 22723, 22743,
    22758, 22782, 22787, 22807, 22821, 22846, 22862, 22875, 22886, 22911, 5761, 22923, 22935,
    5865, 22959, 5929, 22974, 22976, 22992, 23009, 23024, 23049, 23071, 23072, 23092, 23112,
    23126, 23137, 23159, 23171, 23198, 23210, 23227, 23242, 23255, 23278, 23290, 23300, 23322,
    23333, 23354, 23360, 23389, 23403, 7069, 23408, 23435, 23441, 23456, 23481, 23501, 23513,
    23523, 23550, 23552, 23582, 23587, 23615, 23624, 23647, 23651, 23667, 23691, 23704, 23715,
    23742, 23748, 23762, 23789, 23793, 23814, 23837, 23854]
private theorem eq7 : m6 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [7270]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [23871, 23881, 23897, 23915, 23921, 23948, 23962, 23973, 23992, 24001, 24030, 176, 24044, 24057,
    260, 24066, 24083, 24104, 24120, 24142, 24151, 24168, 276, 24179, 24199, 24217, 24228, 24240,
    24268, 24277, 24293, 24311, 24323, 24337, 24363, 24374, 24396, 24409, 24417, 24434, 24450,
    24468, 24488, 24500, 24521, 24543, 24556, 24561, 24587, 1733, 24597, 24618, 24632, 24651,
    1392, 24664, 24685, 24700, 24710, 24720, 24739, 24759, 24768, 24785, 24802, 24818, 24835,
    24860, 24864, 24880, 24902, 24920, 24933, 24952, 24965, 24981, 25002, 25021, 25038, 25052,
    25056, 25085, 25088, 25118, 25120, 25146, 25156, 25173, 3228, 2340, 25197, 25202, 25220,
    25237, 25257, 25273, 25287, 25298, 25326, 25332, 25351, 25375, 25388, 25396, 25422, 25437,
    25449, 25465, 25486, 25494, 25512, 25529, 25537, 25558, 25583, 25586, 25609, 25623, 25637,
    25652, 25679, 25689, 25709, 25725, 25739, 25750, 25770, 25786, 25805, 25809, 25835, 25840,
    25864, 25887, 25894, 25914, 25931, 25944, 25961, 25971, 25999, 26006, 26016, 26033, 26048,
    26071, 26083, 26111, 26121]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [28, 23871, 26143, 26148, 23915, 23921, 91, 23948, 24044, 26169, 24104, 26186, 26194, 24001,
    260, 176, 24030, 24066, 26209, 26232, 24374, 24179, 26243, 24151, 24521, 652, 24323, 594,
    26270, 24217, 26281, 24417, 26288, 24450, 26304, 26334, 24168, 26338, 1088, 24632, 26365,
    26376, 26398, 26403, 24468, 26426, 26444, 26454, 24556, 24386, 26474, 26489, 24434, 26497,
    26524, 26539, 1962, 24965, 25038, 26551, 24587, 667, 26574, 26581, 26596, 25118, 26619, 24768,
    24785, 26633, 26640, 26658, 24864, 25512, 25583, 26687, 26697, 24994, 26717, 26729, 1433,
    24720, 2164, 26751, 1679, 25156, 25173, 26757, 26775, 26785, 26805, 26828, 26842, 25388,
    25404, 26857, 26879, 26891, 25437, 26907, 26923, 26935, 25465, 26953, 25586, 26974, 25623,
    26976, 26998, 25835, 5663, 27017, 5699, 27039, 25931, 27048, 27059, 27087, 27090, 27110,
    27127, 27148]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -1, -3) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [7270]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -3, -1) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [23871, 27154, 18336, 23938, 23897, 27178, 18389, 26159, 23973, 23881, 23915, 24030, 27199,
    18470, 18414, 23962, 18446, 27210, 18620, 19051, 260, 27224, 24083, 18532, 176, 24363, 24044,
    27241, 276, 18634, 18788, 18892, 24057, 24120, 27253, 18831, 18576, 24168, 27269, 24001,
    24142, 18706, 27285, 18765, 18720, 27304, 24933, 24521, 24952, 27317, 27332, 27358, 27373,
    24228, 24632, 27386, 27396, 27423, 19504, 24217, 19368, 27437, 24587, 27446, 19024, 24651,
    27464, 26243, 27479, 27497, 27508, 18737, 27523, 27549, 24561, 27559, 27574, 24434, 27584,
    1216, 27606, 27618, 19334, 19094, 25064, 24396, 1394, 24409, 24323, 27633, 27648, 27677,
    19125, 19657, 27691, 27698, 25085, 24240, 24417, 27726, 19356, 24337, 27734, 27756, 27760,
    19138, 27780, 27800, 27817, 19809, 921, 27836, 19402, 27844, 19316, 24664, 19465, 27859,
    27881, 27892, 27912, 20423, 25146, 27921, 21345, 25173, 27942, 24776, 20542, 19980, 25202,
    27957, 27969, 19984, 27997, 25257, 28000, 28026, 3414, 20161, 21146, 28038, 20261, 28048,
    25052, 28071, 838, 28084, 19781, 24739, 28102, 28125, 28130, 24759, 20519, 3244, 28147, 20014,
    28167, 25273, 28182, 28207, 28219, 28234, 21644, 20795, 21725, 24880, 28247, 21018, 21047,
    28262, 28274, 28297, 24556, 25038, 19386, 1109, 28316, 21237, 28328, 20317, 28342, 28356,
    28372, 25197, 21440, 28390, 28413, 28417, 20605, 25237, 28445, 28462, 28466, 28482, 28505,
    25287, 28527, 28534, 25326, 28549, 28574, 28587, 28601, 28616, 28630, 28652, 28669, 28678,
    21665, 25332, 28701, 21700, 25375, 28706, 28729, 28738, 20872, 28766, 24818, 24860, 28768,
    28795, 25437, 28808, 20963, 21972, 28827, 25449, 22006, 28845, 28863, 25537, 25558, 25609,
    22087, 28870, 22168, 25623, 28892, 24902, 28896, 28927, 22279, 28930, 25681, 28952, 25725,
    4504, 28969, 28991, 25750, 22533, 29005, 25770, 29022, 25786, 25805, 29026, 29041, 29067,
    29072, 22821, 25887, 29095, 22935, 29114, 25935, 29129, 29138, 29163, 23112, 29179, 29190,
    29202, 29228, 29237, 29250, 29276, 29289, 29299, 29321, 29343, 23395, 29345, 29362, 29385,
    29402, 29412, 29432, 29449, 29464, 29487, 29500, 29517, 29522, 23435, 26071, 26083, 29543,
    29554, 23789, 29573, 29593, 29611]
private theorem eq12 : m6 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (4, -3, -3) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [18365, 26143, 29618, 29643, 24151, 29651, 29678, 18562, 18520, 19167, 24066, 29691, 29705,
    29719, 29729, 19551, 29753, 19728, 29764, 29791, 24700, 19799, 18844, 29807, 19004, 19580,
    29817, 19257, 29829, 19417, 19115, 24468, 29852, 21249, 29871, 29874, 29892, 29911, 29927,
    18703, 29942, 29960, 29977, 24488, 19878, 19912, 19926, 20625, 29994, 30009, 30030, 21768,
    30047, 20934, 21004, 30055, 25652, 25709, 22336, 22381, 30065, 30089, 5503, 30102, 30122,
    30129, 30155, 30165, 23322, 26006, 30182, 30200, 30220, 30231, 23667, 23691, 23814]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [2, 18365, 30248, 30269, 29618, 29678, 29651, 30281, 30290, 18520, 30308, 24151, 24066, 29691,
    19728, 29791, 24700, 30329, 30336, 30354, 26445, 29807, 30375, 30391, 24468, 30410, 30429,
    26302, 19114, 30443, 30453, 30476, 30480, 30499, 30519, 29942, 29719, 30541, 29751, 30553,
    30575, 30588, 30602, 19878, 30613, 30009, 30635, 30650, 29927, 24920, 30663, 30089, 30686,
    30695, 30711, 5503, 30102, 30122, 30727, 30736, 30767, 30165, 30781]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26143, 30281, 29651, 29678, 18562, 18520, 323, 19167, 24066, 24374, 29691, 30791, 18844, 30801,
    29751, 19728, 29852, 24700, 30824, 30375, 30843, 26281, 26729, 959, 20296, 30860, 26288,
    19115, 24468, 25088, 21249, 30613, 1916, 29874, 29892, 30871, 30499, 30519, 29927, 29942,
    19417, 29960, 30575, 29977, 26596, 19878, 30891, 19926, 30903, 30925, 30009, 30476, 30935,
    30635, 20727, 30944, 30962, 3456, 20934, 30982, 30997, 25652, 22336, 30065, 30089, 31016,
    30711, 30102, 30122, 30727, 31032, 31045, 31058, 30736, 31078, 26006, 31095, 30200, 30220,
    30231, 31106, 23814]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [2, 31123, 18365, 31150, 29618, 30248, 29678, 29651, 18562, 31158, 30290, 31183, 30308, 29691,
    29705, 31199, 31211, 29791, 30336, 173, 24468, 18703, 24277, 19551, 30391, 30429, 31228,
    31234, 19799, 30453, 30499, 29729, 29942, 29753, 31254, 30575, 19878, 19912, 21535, 24802,
    30480, 30519, 29911, 30663, 31267, 30695, 5503, 30122, 30736, 31289, 30165, 31298, 31312]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [23871, 27154, 18336, 23948, 26143, 18365, 18389, 27178, 23921, 23915, 24030, 27199, 18430,
    18414, 24374, 18470, 31343, 260, 18634, 24044, 176, 18562, 24057, 24066, 18788, 18520, 24168,
    323, 18532, 18706, 24001, 29729, 29643, 18831, 18576, 24632, 24521, 30801, 24228, 395, 24217,
    1109, 27606, 27479, 26281, 24396, 31344, 29764, 26243, 19316, 27497, 31373, 19504, 921, 27373,
    27559, 24434, 31386, 24556, 31394, 24587, 24323, 31415, 26489, 19334, 31439, 28038, 1375,
    27618, 31450, 31460, 19094, 26426, 29977, 19125, 19643, 26497, 27859, 19138, 31477, 19809,
    24543, 26729, 31489, 19732, 25085, 19294, 27464, 24417, 19417, 31517, 19115, 31526, 31544,
    20031, 1277, 25038, 19715, 27844, 18905, 30860, 28071, 26288, 667, 19465, 31558, 19266, 21249,
    21440, 24597, 20100, 26658, 25052, 19402, 19356, 19657, 26596, 31577, 25088, 19878, 21345,
    25173, 30613, 24785, 2376, 27969, 27997, 29874, 28219, 25388, 20934, 24864, 30982, 31598,
    1394, 31615, 31624, 31636, 24739, 19926, 20442, 28125, 27942, 26757, 3244, 2423, 21428, 27957,
    28417, 20616, 31663, 25332, 31668, 20872, 31691, 31711, 31712, 31728, 31758, 31764, 25558,
    25583, 31790, 31803, 29927, 21120, 4292, 31821, 25637, 25652, 29960, 28084, 27780, 2289,
    31838, 26640, 31848, 25202, 1916, 31862, 21509, 26785, 28462, 25257, 28182, 28000, 28505,
    31887, 28527, 25326, 29892, 28579, 2553, 31899, 28616, 28652, 31914, 3414, 20727, 28701,
    31924, 31939, 30962, 3456, 26842, 20899, 21962, 20161, 31964, 25494, 25529, 30055, 21047,
    26974, 25609, 22087, 22156, 25623, 28262, 31979, 28930, 31997, 32012, 22336, 4765, 25739,
    30089, 32021, 31016, 32032, 32056, 25750, 26998, 32072, 32091, 22533, 4971, 32106, 32121,
    29022, 32129, 25786, 25805, 32158, 32169, 32183, 32195, 25835, 30102, 22821, 27017, 25887,
    22875, 22911, 32212, 25931, 23049, 23071, 25944, 32235, 31032, 32245, 32264, 32281, 32291,
    32308, 32331, 32347, 6552, 32358, 29237, 32376, 32386, 32407, 23242, 32431, 29299, 27090,
    32444, 26006, 32454, 23395, 32468, 32490, 32504, 29402, 31095, 32520, 32535, 32556, 30200,
    32566, 32584, 32594, 32622, 32628, 23441, 32653, 23481, 27110, 32670, 23582, 32684, 32690,
    23624, 26071, 23704, 23715, 32717, 29554, 32727, 32739, 23814, 27138, 23837]
private theorem eq17 : m6 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (4, -1, -3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [32754, 18320, 32777, 18371, 32788, 91, 18446, 26186, 18547, 26209, 26194, 18720, 18737, 18657,
    24151, 19016, 18598, 26365, 18620, 19051, 1351, 19180, 19196, 19984, 19551, 32800, 19631,
    26581, 32821, 26304, 32845, 20249, 26444, 32850, 32879, 21237, 32886, 26524, 32910, 21004,
    26687, 20207, 18680, 1128, 26454, 19825, 32912, 19746, 32929, 32945, 19004, 19580, 19490,
    32974, 32986, 26633, 33000, 20055, 20625, 33012, 33027, 33046, 33057, 20829, 21768, 21854,
    33086, 26857, 33099, 21972, 20187, 22140, 22205, 28927, 22299, 26976, 22467, 33106, 33134,
    33144, 23360, 23435, 33156]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [32754, 23881, 26159, 32788, 18547, 26186, 18446, 26209, 23973, 33172, 24142, 19051, 18620,
    30824, 27253, 27241, 29751, 24083, 32800, 27574, 30281, 18892, 29691, 18720, 27549, 19631,
    19984, 33187, 24120, 19537, 1216, 24240, 27756, 30871, 33211, 24933, 18737, 27224, 27423,
    30375, 33217, 27633, 33232, 27881, 33248, 33270, 27285, 24952, 33292, 27523, 27698, 27836,
    33302, 32926, 19024, 27726, 20327, 30903, 28130, 20605, 33027, 30925, 30009, 28207, 28549,
    28574, 33325, 20795, 30944, 33336, 25437, 28808, 28247, 28863, 21018, 25537, 33347, 28870,
    28896, 33375, 28969, 33379, 26976, 33401, 33408, 33425, 33454, 33463, 33486, 30182, 29517,
    33500, 23435, 30231, 29573, 31106]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [32754, 18320, 32777, 23881, 18371, 32788, 91, 26186, 18547, 26209, 26194, 27224, 33512, 18657,
    1351, 32800, 26454, 19537, 33521, 27574, 19196, 33539, 29691, 27332, 33559, 33572, 32945,
    33588, 33600, 32821, 18737, 27423, 30354, 33292, 27523, 27698, 26365, 33217, 32879, 33232,
    32845, 27881, 32886, 26633, 30944, 26687, 20241, 1962, 33626, 31176, 32912, 33632, 19746,
    19004, 24240, 33649, 32986, 33666, 3277, 33680, 33696, 32910, 30925, 33046, 20829, 33086,
    33336, 25422, 33724, 22205, 33740, 26976, 33408, 33749, 33454, 33769, 33788, 29573, 31106]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [18320, 23881, 18371, 23973, 24142, 18446, 23962, 24083, 18547, 24363, 24120, 27224, 18598,
    18620, 18657, 18892, 29691, 27332, 27253, 19051, 18720, 19368, 19551, 464, 19984, 18737,
    27285, 32926, 19746, 20296, 24240, 33588, 24468, 24268, 24700, 19799, 27423, 18765, 27698,
    19825, 19004, 19580, 19600, 27677, 21237, 19943, 20542, 30843, 20795, 24818, 25422, 21018,
    33375, 24933, 24952, 20249, 24401, 28316, 19024, 24337, 32879, 19781, 19912, 28130, 25237,
    20659, 30009, 25287, 21725, 21768, 28742, 25437, 28808, 25449, 22014, 21004, 28863, 25537,
    22054, 28870, 22201, 21146, 28927, 33802, 33817, 29095, 22886, 29129, 29163, 23112, 29190,
    23322, 29385, 23435, 23691, 33831]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [33843, 23871, 18365, 18338, 23897, 23973, 23915, 29618, 18446, 18451, 23962, 18414, 134, 18665,
    18486, 256, 18562, 23992, 27224, 18620, 276, 24363, 18959, 173, 176, 30824, 24057, 24933,
    24168, 31158, 24500, 18532, 24044, 29651, 30290, 27241, 24142, 24521, 18765, 19051, 29729,
    18892, 18774, 24083, 18875, 24199, 18703, 19024, 18720, 24417, 24952, 33871, 24396, 33872,
    24151, 24217, 33903, 29829, 18598, 24120, 27358, 24561, 19316, 33910, 32879, 33929, 1277,
    19676, 19368, 24277, 24228, 33936, 24240, 33967, 24488, 33974, 29705, 28038, 33999, 29719,
    31183, 34001, 19465, 24450, 24468, 838, 31211, 33291, 34018, 34035, 27691, 19068, 34055,
    34075, 29753, 21230, 34089, 34104, 24685, 19356, 27734, 29852, 31234, 27921, 27942, 24981,
    25021, 34118, 25052, 24618, 24651, 34129, 957, 24409, 27756, 19485, 19912, 28356, 1733, 34146,
    34166, 19799, 27800, 34186, 20542, 19984, 34205, 21482, 34218, 20014, 25220, 20625, 34239,
    29874, 29994, 20641, 20956, 34251, 21212, 20261, 19386, 1109, 25085, 24664, 20386, 21292,
    34258, 34276, 34302, 28125, 28130, 24784, 19980, 28390, 34315, 20605, 20032, 25237, 34333,
    28466, 20690, 21581, 25287, 28574, 28601, 3414, 20775, 24860, 34345, 34360, 25437, 20963,
    28827, 34371, 25465, 21018, 25537, 22140, 34399, 21146, 28297, 34401, 25002, 34420, 25056,
    34440, 34463, 21315, 20486, 21377, 24768, 34479, 3220, 25197, 25202, 21492, 34489, 28445,
    25273, 21535, 28207, 34500, 34523, 28527, 34532, 34558, 34566, 34578, 34600, 31663, 34614,
    28234, 34629, 21665, 25332, 28701, 20795, 21708, 21725, 34655, 34663, 21768, 25375, 28729,
    28742, 34680, 24818, 25389, 34690, 29911, 21985, 25449, 22014, 34711, 25609, 34724, 25623,
    28892, 34746, 34765, 21120, 34773, 34793, 34800, 34826, 25805, 29041, 5503, 29072, 22821,
    30122, 34845, 22875, 34851, 34872, 23013, 29163, 34892, 23092, 23112, 34905, 34915, 30155,
    34934, 34952, 34970, 34990, 35004, 35011, 23322, 25999, 35037, 35049, 31312, 35070, 29385,
    35077, 35089, 35119, 35132, 35148, 35161, 35172, 35195, 35207, 29500, 23435, 26016, 26033,
    35222, 35244, 23533, 35249, 26048, 26083, 35265, 23691, 26111, 35282, 35301, 23789, 29593,
    35317, 35333, 35358]
private theorem eq22 : m6 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (4, -3, -1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [7270]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [35370, 31123, 27154, 31150, 23938, 35380, 24030, 35398, 18470, 27253, 18634, 35423, 35433,
    35452, 24001, 27497, 27423, 31254, 18788, 27269, 27633, 19125, 35461, 18831, 35473, 24632,
    35495, 35518, 35530, 19809, 18576, 1216, 35540, 27574, 27677, 24759, 21440, 35567, 28274,
    27317, 19504, 35578, 35599, 35612, 35624, 35642, 20519, 35663, 28505, 31887, 30453, 35670,
    28706, 28808, 35686, 28247, 21047, 35698, 24902, 35721, 35732, 35758, 29114, 35769, 35784,
    35801, 29464, 35815, 29554, 35832, 35855, 29611]
private theorem eq24 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [7270]
private theorem eq25 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [7270]
private theorem eq26 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [28, 23948, 35871, 91, 23921, 18547, 35885, 35891, 35904, 18470, 35927, 18430, 260, 7473, 35947,
    7597, 18520, 35965, 35980, 26194, 26209, 7404, 18856, 18562, 18590, 18665, 24374, 18788,
    18634, 35996, 18706, 24151, 36004, 36016, 36046, 395, 7640, 652, 36057, 36078, 36095, 7789,
    24323, 36096, 36119, 19521, 24965, 36133, 19316, 36159, 36174, 522, 36191, 36193, 1375, 27479,
    560, 36210, 36231, 36248, 36264, 31624, 32821, 24980, 26365, 36283, 786, 36299, 19356, 26581,
    36304, 36325, 36342, 19825, 19564, 939, 36356, 33580, 19196, 705, 19584, 19125, 8480, 19643,
    26304, 25038, 27844, 36374, 19600, 36398, 8322, 8178, 1351, 36400, 36418, 27648, 26426, 8389,
    8806, 8543, 1962, 24543, 19551, 19746, 20249, 26338, 20261, 8738, 19706, 1306, 36445, 36455,
    24450, 24556, 19386, 36465, 34420, 1379, 19076, 19732, 21230, 7650, 26596, 1495, 36483, 9867,
    36503, 36522, 9923, 36532, 36550, 26633, 21392, 2340, 32845, 19863, 36566, 20327, 2064, 9876,
    36591, 36603, 2096, 36616, 20374, 36630, 36645, 9958, 36665, 36680, 20456, 21370, 36693,
    26524, 36714, 2444, 27959, 1916, 33000, 36725, 26775, 10261, 36745, 20616, 9797, 4121, 36756,
    2701, 3582, 3635, 36782, 20934, 36793, 22033, 26687, 36809, 36829, 28262, 3875, 11749, 36832,
    36855, 36871, 9373, 9390, 9919, 2164, 36893, 21292, 2284, 2289, 36908, 36923, 3192, 9597,
    3213, 33666, 36934, 36952, 2421, 10185, 31848, 9658, 36971, 36978, 37002, 37013, 31862, 9299,
    37028, 37044, 20625, 33012, 37056, 20100, 10290, 37077, 10885, 37088, 37115, 37124, 37136,
    37154, 37176, 37197, 37201, 37228, 37233, 4033, 37257, 20760, 20141, 37270, 3478, 21797,
    37285, 37303, 2720, 12426, 37325, 20903, 37339, 31711, 25404, 31712, 26857, 37351, 37374,
    37389, 37395, 37415, 3709, 37434, 37444, 37468, 3778, 37483, 21938, 21962, 11479, 37499,
    11569, 37507, 37532, 22205, 21147, 37543, 37552, 12770, 37575, 37594, 21170, 10605, 37609,
    37628, 3043, 1892, 37633, 9184, 37659, 21470, 9288, 20031, 20065, 20122, 37677, 3967, 37694,
    37711, 37723, 13017, 37742, 37750, 12235, 12265, 37760, 37781, 21753, 3456, 37807, 37813,
    37834, 37844, 3551, 37867, 11345, 11366, 37877, 20158, 12584, 37903, 31764, 12651, 37913,
    37926, 37937, 20211, 37959, 37983, 20571, 20659, 37988, 31655, 12989, 3334, 11212, 30935,
    20829, 38001, 3527, 20872, 38018, 22107, 38046, 38061, 38074, 38090, 38096, 38126, 38132,
    38149, 38161, 38183, 38200, 38216, 38231, 4529, 38248, 38263, 38281, 38294, 38305, 38327,
    13526, 38340, 38363, 38382, 13647, 38393, 38401, 38429, 13724, 13731, 38444, 38451, 4821,
    38474, 13843, 32056, 38492, 38496, 4908, 26998, 38521, 38536, 38554, 38566, 22500, 38577,
    38604, 38609, 38631, 38640, 38670, 38683, 38703, 38718, 38734, 5072, 38745, 38767, 38769,
    5151, 38792, 5220, 38801, 38827, 38846, 38863, 38879, 38884, 38911, 38912, 38942, 38954,
    38974, 38977, 38995, 39015, 39028, 5337, 39053, 14748, 25835, 14824, 39060, 30102, 22787,
    39083, 39093, 39109, 39129, 39149, 39159, 5624, 5637, 5655, 39181, 39184, 39203, 39229, 15025,
    5691, 39244, 33817, 5725, 22911, 5761, 27039, 39250, 39276, 39280, 15154, 39310, 39313, 39329,
    39344, 39367, 39384, 22974]
private theorem eq27c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (2, 1, -1) (0, 1, 1)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [23009, 39398, 15289, 39418, 39436, 15372, 15404, 39454, 39456, 5943, 39478, 39491, 15476,
    39513, 15499, 39520, 6022, 39539, 39566, 27059, 39579, 39597, 39609, 39624, 39632, 6159,
    39648, 39664, 39694, 39705, 15962, 39721, 39728, 39754, 39768, 39788, 32291, 39800, 39813,
    39838, 16201, 39845, 39864, 39880, 39899, 16271, 39907, 39922, 39944, 39957, 6699, 39976,
    39998, 40004, 23227, 40028, 40037, 40059, 40071, 40085, 40111, 40127, 40128, 40151, 23255,
    40161, 40185, 40202, 27087, 40219, 27090, 23300, 23322, 40229, 40253, 40259, 26006, 40279,
    40302, 40317, 40327, 40337, 40361, 40368, 16931, 40386, 40410, 40419, 7132, 40433, 40463,
    40478, 40481, 40497, 40512, 17341, 40532, 40544, 40562, 17422, 40586, 40601, 40615, 40626,
    40643, 23513, 40669, 40675, 40691, 23550, 40707, 40724, 32684, 40739, 40764, 40775, 40793,
    40808, 40827, 40837, 40855, 40874, 40888, 40903, 17978, 40915, 18029, 40934, 40945, 40965,
    40977, 40994, 41012, 41027, 18142, 41046, 41065, 41085, 23814, 41089, 41118, 18206, 41120,
    41146, 41164, 41181, 27148, 23837, 41185]
private theorem eq27c450 : m27c0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (2, 1, -1) (0, 1, 1)
  c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (2, 1, -1) (0, 1, 1) (c27c0
  ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat := [7270]
private theorem eq28 : m27 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (4, 3, -1) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 20 24 m28 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [32754, 18320, 32788, 26143, 7311, 18336, 32777, 7317, 24030, 54, 7354, 41212, 41220, 7365,
    41241, 41249, 41278, 7439, 7520, 41290, 33512, 41303, 196, 7555, 26186, 41319, 24521, 41328,
    30354, 7467, 32945, 27574, 41351, 31558, 8585, 32929, 8152, 31373, 19490, 8426, 32850, 26288,
    31526, 19485, 24001, 1394, 8864, 30801, 8226, 7706, 7914, 31615, 19094, 8653, 8595, 33292,
    26454, 8434, 26729, 41375, 19334, 32879, 19266, 41385, 24994, 26281, 33626, 24632, 921, 8974,
    41406, 25085, 19294, 31439, 41420, 2376, 21440, 41425, 41446, 899, 8402, 8192, 24386, 8024,
    1457, 1472, 33232, 41465, 32986, 20360, 24720, 9559, 20486, 32886, 41476, 9107, 3277, 10250,
    19809, 21509, 33696, 32910, 26785, 9848, 31668, 21822, 41497, 41506, 13066, 41525, 20161,
    41549, 41561, 11686, 41573, 41594, 41604, 26444, 41628, 41633, 41655, 9342, 9345, 21345,
    10135, 9572, 31838, 9140, 26640, 9681, 41665, 41693, 10878, 28701, 41700, 26805, 41724, 41740,
    2745, 26842, 33086, 41748, 3654, 20920, 33099, 33336, 26891, 41760, 41790, 12537, 28845,
    26953, 30055, 41799, 21047, 25583, 25586, 41816, 41828, 25609, 41845, 22217, 26697, 26539,
    41868, 41883, 41894, 41914, 41923, 41944, 41965, 22396, 41976, 13799, 32032, 13833, 25750,
    41995, 33106, 42013, 32091, 42029, 42040, 14265, 33408, 22606, 32347, 16160, 42051, 32358,
    42079, 33749, 42089, 42105, 42118, 16908, 32468, 42134, 42154, 32594, 42160, 42179, 23441,
    42204, 23582, 42223, 42236, 42246, 27135, 42257, 42276, 42294, 18152, 42308, 42332]
private theorem eq29 : m27 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (4, 1, -3) (0, 1, 1) c29 =
  m29 := by decide +kernel
private noncomputable def c30 : List Nat :=
  [45, 42344, 35371, 23871, 42361, 42380, 42388, 26232, 18680, 42411, 437, 8098, 42416, 19016,
    1064, 42432, 19004, 33217, 42451, 2118, 42475, 12731, 42489, 1128, 1433, 26474, 42508, 42521,
    1833, 42537, 42555, 42573, 42589, 42607, 21860, 42608, 42629, 42653, 42665, 42672, 42700,
    42719, 22246, 3891, 42725, 42738, 42764, 42778, 42792]
private theorem eq30 : m29 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, 3, -5) (0, 1, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [27199, 27154, 23871, 27178, 104, 372, 24057, 42808, 7513, 29691, 27332, 7680, 33521, 8785,
    42823, 19504, 33632, 7894, 8503, 31577, 9072, 9721, 42835, 28038, 27523, 8450, 31489, 19004,
    33217, 33649, 29960, 8759, 24434, 33600, 32974, 30613, 9757, 26658, 12729, 11741, 42855,
    33559, 1109, 33302, 26489, 42875, 21428, 10818, 25202, 33680, 42891, 12324, 21700, 30944,
    11432, 42905, 33724, 25558, 42919, 42929, 11678, 42949, 42719, 13516, 42969, 13675, 42733,
    42980, 32072, 14013, 25773, 33134, 32386, 42996, 43011, 32727, 31106]
private theorem eq31 : m29 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, 1, -7) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [43033, 42344, 27154, 23871, 42388, 43045, 27178, 42380, 26232, 7624, 104, 7513, 24057, 437,
    43056, 43080, 19016, 19853, 43096, 43119, 18680, 43121, 43150, 43158, 42823, 42475, 42808,
    31489, 33632, 42432, 29960, 33600, 2118, 42537, 43170, 43196, 42855, 27523, 1212, 957, 43205,
    26474, 33649, 35624, 42451, 30613, 42875, 43223, 43246, 42573, 12324, 30944, 42607, 42653,
    43253, 42672, 26879, 43274, 43280, 33726, 43297, 12729, 42489, 42733, 42980, 43321, 43332,
    43354, 43368, 43384, 43392, 43011, 43417, 42778, 31106, 42792]
private theorem eq32 : m29 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, 3, -7) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [23871, 24104, 18446, 104, 26232, 42380, 7513, 18598, 18680, 7624, 42808, 18532, 19016, 343,
    8137, 8098, 19508, 7894, 26376, 8785, 8711, 9072, 43196, 1064, 7680, 8450, 31489, 19004,
    26489, 8759, 32974, 2118, 9757, 21768, 43170, 12729, 42855, 1128, 1433, 19715, 26474, 29960,
    8555, 20317, 42875, 21428, 10818, 42537, 42891, 20055, 42573, 12324, 42629, 11432, 26879,
    33726, 43297, 12677, 22140, 13074, 42949, 22246, 13516, 43321, 32072, 14013, 43424, 43455,
    23354, 43457, 43474, 23742, 43496, 23793]
private theorem eq33 : m29 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, 1, -5) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 20 24 m33 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [32754, 26143, 43505, 32788, 43033, 32777, 23871, 42344, 54, 43523, 7365, 43538, 43564, 42380,
    7520, 41290, 41301, 43581, 43045, 43597, 26186, 33512, 43080, 26232, 43610, 43617, 323, 43640,
    43653, 42411, 7555, 7467, 18680, 24057, 41328, 43670, 43681, 43697, 43721, 43741, 27574,
    32929, 31558, 43119, 32945, 546, 43753, 43762, 43778, 18803, 43801, 8152, 19853, 43096, 43818,
    24001, 43835, 43848, 26288, 31526, 43861, 43879, 43898, 8426, 1075, 26454, 43904, 43930,
    26729, 957, 43949, 27377, 32850, 26376, 19266, 41594, 899, 1120, 43965, 1212, 33626, 43968,
    43987, 41406, 25085, 42508, 44009, 44027, 41633, 44046, 44060, 44073, 2376, 21440, 42537,
    44088, 33292, 8434, 44104, 33632, 19294, 30375, 44115, 1585, 9345, 32986, 2118, 44133, 44144,
    44174, 43223, 41429, 44191, 44197, 44217, 44233, 33696, 26785, 42475, 44240, 2570, 42573,
    44268, 21822, 21860, 33099, 44283, 43297, 44297, 43170, 41561, 41828, 44311, 44320, 42489,
    8402, 26444, 21212, 26474, 33232, 44340, 44354, 9559, 44370, 44391, 42875, 31838, 32910, 2508,
    44404, 44421, 44434, 44452, 44465, 44494, 2589, 44508, 44527, 44539, 44546, 44562, 4085,
    28701, 21688, 26805, 44580, 44600, 44610, 42589, 42607, 44625, 41724, 41506, 42608, 2749,
    42653, 42665, 41748, 44644, 42672, 44667, 44684, 44690, 44717, 25465, 44728, 43274, 33726,
    44736, 44765, 44768, 44799, 12731, 26539, 42719, 44800, 44824, 44843, 44851, 4434, 44871,
    44889, 44899, 44922, 44939, 44951, 44975, 44989, 42733, 41976, 44995, 45023, 45036, 45046,
    5024, 45056, 22606, 45085, 45101, 45104, 45129, 32264, 45138, 32281, 33430, 45152, 45179,
    45194, 45203, 45227, 43354, 43368, 45245, 45262, 43384, 42089, 42109, 45265, 45284, 42179,
    45308, 45316, 45328, 45352, 45361, 45385, 42764, 42204, 45393, 17902, 27135, 42276, 45411,
    42294, 42792, 42332]
private theorem eq34 : m27 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (4, 3, -3) (0, 1, 1) c34 =
  m34 := by decide +kernel
private noncomputable def c35 : List Nat := [7270]
private theorem eq35 : m34 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, 7, -5) (0, 1, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7311, 18336, 45429, 7280, 7354, 42388, 43196, 24521, 41241, 45450, 43121, 45459, 42823, 31489,
    1450, 31373, 33649, 19334, 45486, 41385, 8192, 921, 45497, 27373, 33600, 41420, 45515, 24030,
    29643, 30354, 8595, 8864, 24994, 24386, 27836, 45524, 41465, 45543, 34228, 10878, 28565,
    45559, 25351, 33086, 43253, 45575, 45585, 32347, 43332, 45614, 23582]
private theorem eq36 : m34 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, 5, -7) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [7270]
private theorem eq37 : m34 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, 7, -7) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [45, 18320, 7311, 18336, 7354, 35371, 45629, 42361, 354, 45635, 45655, 45664, 41249, 19490,
    45685, 41385, 8864, 921, 19334, 196, 8595, 1293, 24386, 8216, 45702, 1450, 41465, 41420,
    20360, 41693, 21509, 25351, 33086, 42700, 45715, 43332, 45730, 16308, 23582]
private theorem eq38 : m34 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, 5, -5) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 20 24 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [45, 18320, 45752, 26148, 7303, 18336, 50, 277, 343, 26232, 7555, 42380, 7415, 18446, 7520,
    45770, 18598, 18680, 7439, 18620, 18803, 7382, 104, 43680, 196, 636, 667, 8585, 437, 19004,
    19016, 464, 417, 41353, 45785, 173, 42432, 8098, 19180, 19465, 19490, 26288, 45792, 26334,
    32850, 8759, 8901, 19485, 45823, 8434, 19294, 19657, 1064, 7680, 26551, 26729, 1433, 43205,
    8226, 3027, 9422, 9559, 44562, 21860, 1128, 853, 8426, 26717, 1212, 8949, 8114, 1039, 957,
    26474, 8216, 24587, 8347, 1472, 1517, 19781, 2043, 1573, 20317, 41420, 20360, 9899, 2118,
    45837, 1679, 20486, 9140, 45852, 9825, 26785, 45857, 42573, 3410, 11268, 21688, 20815, 31925,
    28706, 21822, 3587, 42629, 26842, 20912, 20956, 45873, 45897, 44799, 22140, 12731, 22232,
    10580, 22246, 42855, 1277, 19676, 8192, 8974, 8024, 1457, 45916, 45929, 1618, 45937, 2158,
    20386, 9973, 9987, 10044, 3133, 20442, 1775, 9518, 45967, 9103, 9107, 1833, 2376, 45972,
    10220, 3277, 9681, 45996, 46003, 21440, 34315, 46016, 19809, 44088, 46041, 46059, 20082,
    21509, 46064, 20645, 20727, 46082, 21739, 21768, 3614, 46109, 46113, 46129, 46159, 44644,
    26879, 26891, 2933, 3846, 46174, 11686, 46179, 46203, 3891, 2947, 46220, 46234, 41944, 4733,
    43321, 4764, 22386, 13799, 46249, 46262, 4971, 14236, 5024, 5125, 5196, 46275, 14421, 5478,
    14973, 14981, 27017, 14997, 46301, 5699, 5865, 22959, 5929, 16308, 6764, 23198, 23210, 46317,
    23242, 32431, 46323, 46336, 7036, 16908, 7061, 46360, 46381, 46394, 46412, 46416, 46433,
    23441, 46458, 46470]
private theorem eq39 : m27 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (4, 1, -1) (0, 1, 1) c39 =
  m39 := by decide +kernel
private noncomputable def c40 : List Nat :=
  [9, 35382, 26143, 35371, 42361, 43523, 371, 26169, 41290, 352, 46492, 68, 46511, 45629, 41319,
    134, 1088, 622, 26186, 177, 313, 32945, 45635, 46519, 46539, 977, 960, 44115, 2905, 42489,
    899, 996, 1073, 1195, 1293, 43941, 46544, 42508, 1444, 46561, 44060, 46586, 46603, 2201, 2366,
    46623, 1924, 46627, 4152, 46654, 46664, 46683, 46692, 46710, 46732, 6461, 46742, 34952, 46752,
    7112, 7223]
private theorem eq40 : m39 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, 3, -1) (0, 1, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32777, 7317, 26143, 41249, 24030, 41212, 26169, 24001, 7624, 18414, 7354, 41290, 24521, 46778,
    46792, 24066, 8779, 41319, 18532, 7365, 26186, 1088, 7720, 26444, 8162, 32945, 31558, 25085,
    7914, 46803, 46820, 19094, 24632, 7706, 7894, 19334, 26574, 31526, 10718, 12332, 11432, 41604,
    899, 8864, 26454, 33626, 24386, 20296, 46844, 46850, 46865, 9342, 24720, 10730, 10746, 9485,
    10070, 25156, 41476, 24785, 10818, 10250, 32910, 41497, 41506, 41748, 25388, 13074, 26697,
    26539, 4292, 12785, 13516, 41883, 46692, 13833, 14265, 22606, 14809, 46882, 16160, 46896,
    7075, 23433, 23793]
private theorem eq41 : m39 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, 1, -3) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [32754, 32788, 32777, 26143, 41212, 7354, 45629, 43523, 35371, 42361, 43581, 354, 41290, 33512,
    27574, 7365, 46813, 43564, 41319, 32945, 31558, 24001, 43848, 25085, 45655, 19094, 41446, 899,
    1073, 43941, 27377, 19334, 31526, 33696, 41573, 41604, 8864, 46916, 24994, 33626, 1223, 24632,
    43904, 41628, 43930, 44340, 9342, 42521, 24722, 46623, 1924, 46932, 32910, 42475, 46958,
    46970, 41506, 41748, 33336, 46979, 42700, 26539, 42719, 42489, 45715, 41883, 44922, 41976,
    14265, 46732, 7112, 42294, 47002]
private theorem eq42 : m39 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, 3, -3) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [9, 35382, 35371, 7354, 26169, 371, 18451, 45629, 46792, 19204, 19094, 43564, 313, 18532, 1088,
    47022, 32945, 47030, 19218, 177, 19068, 46844, 8066, 899, 8162, 1195, 46820, 47045, 1986,
    9342, 30622, 47068, 2905, 18414, 985, 47076, 996, 8864, 1969, 1073, 1050, 19402, 1444, 20296,
    19308, 26574, 46865, 10718, 10730, 10746, 47093, 9572, 21377, 3228, 2366, 2386, 46623, 10818,
    1924, 12332, 25351, 4152, 11432, 47109, 20205, 21157, 2981, 46692, 22408, 47120, 13833, 47136,
    13872, 47160, 14335, 47180, 7075, 7112, 47191, 47210]
private theorem eq43 : m39 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (8, 1, -1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 20 24 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [7270]
private theorem eq44 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (2, -1, 1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 20 24 m44 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 23 dirs19 dirs23 (0,1,3) (4,3,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 23 dirs19 dirs23 (0,1,3) (4,1,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (0,1,3) (4,3,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (0,1,3) (4,1,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done1 : Certified 19 23 dirs19 dirs23 (0,1,3) (2,1,1) (0,1,1) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-1,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-3,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-1,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-3,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (0,1,3) (4,-1,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-5,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-7,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-5,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-7,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (0,1,3) (4,-3,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-1,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-3,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-1,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-3,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (0,1,3) (4,-1,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-5,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-7,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-5,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,-7,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 23 dirs19 dirs23 (0,1,3) (4,-3,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 19 23 dirs19 dirs23 (0,1,3) (2,-1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done28 : Certified 19 23 dirs19 dirs23 (0,1,3) (4,3,-1) (0,1,1) R00.union m27 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done30 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,3,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,1,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,3,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,1,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq33
    sp33
private theorem done29 : Certified 19 23 dirs19 dirs23 (0,1,3) (4,1,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,7,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,5,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,7,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,5,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done34 : Certified 19 23 dirs19 dirs23 (0,1,3) (4,3,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done40 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,3,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,1,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,3,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 23 dirs19 dirs23 (0,1,3) (8,1,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done39 : Certified 19 23 dirs19 dirs23 (0,1,3) (4,1,-1) (0,1,1) R00.union m27 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq39 done40 done41
    done42 done43
private theorem done27 : Certified 19 23 dirs19 dirs23 (0,1,3) (2,1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done34 done39
private theorem done44 : Certified 19 23 dirs19 dirs23 (0,1,3) (2,-1,1) (0,1,1) R00.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done0 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,0,0) (0,1,1) R00.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done44

theorem complete : Certified 19 23 dirs19 dirs23 (0,1,3) (1,0,0) (0,1,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo5.R00.PosX

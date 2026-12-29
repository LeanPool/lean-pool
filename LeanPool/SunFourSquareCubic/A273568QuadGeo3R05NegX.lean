/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R05Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R05.NegX
/-- Packed bitset 0 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask0 : Nat := sunMask% [
  "g216/8c81f18e9af1ef22f3dd5ff58c44f9dd44ff9f88ff8c0fff8df4f98df0f1ffffff8d00f59df0f3ddd",
  "ff1cc4cfdffaff3fc88f9cc8cf9f891118a1819882033d802f189f45198009f890f1fa81f1189009988f09",
  "1ffffff8f0055g12/89081f8880358a401f880199e8c91fa8181fa8229ff988fffe445fb82f9fbbf33fb80",
  "f1fbb22ffa8f0ffffffffb90f5fb8003fbbfb1ffffc5faaa2bfaaa89faf889fecc57fec7c5dfffffffd55f",
  "5ec4455fce5dded445fecff5ded44ddecf455ffffffedccfffd4477fdcc55ef4c55fdf575g12/c881918f1",
  "911982f1398f0f18804559800998b401f880f198900f98cf111g13/80033ffffff8808359880f1881099c8",
  "02f1fffffff91ff3f93ff399fff3999ff399fffbd91fff991ff3991ffbb9fff3fffffff91ff7991ff3999f",
  "f3b91fff9b9ffb991ffb9ffff3aea7b3ae3af7ae2233be22f3ffffffbe22bbbf333fae2f33af3ebbaeffb3",
  "ffffffbf2277beaaffbfaa33bf3f37fea233g12/9ff15fffffff99f95f9bf1ff9ff55f99f1df99ff5f9dff",
  "5f99ffdf99f15fffffff99f15f9ff17f99f95fd9f9df9df1fff9ff5f99f1dfa88b99a8fa11a82293ffffff",
  "b82651ba22bfedc67fa84f91a90299g12/bb13d5ffffffbbaa37a80a15fcc6f5a8421deec6d5c88517cc5c",
  "57882f179d00f388f453980f9ff9291f880f5389009beaf233ffffff890077f80033998c13880a1ffaa673",
  "f8001f8800938ccf118cd8998d6413be6af78c44599c4099g12/cd44fd8cf219g12/dd513bddcc75af6a3f",
  "8cc031ee6a3b8c42b1fbbf33fb3b33fb3f33fb3bf3fbbffbfb3fbfff7f7ffb3f33ff3bbbg19/b3b33fbfb3",
  "3fffffffbbb33fb3b3bfb3fb7aaa3738a3871882f539f94f188f4719800d9b9005fce4f5589f0f988f053f",
  "fffff8f005598007799a851cf6c5788c0f18800598f00f1f99f15f81f55f92f17f80ff5fcefddf92f9ff91",
  "f1ffc0f55f94f9df8ff15ffffffff0f5dfffffff98f5dfffffff88f3ff80f1ff80f95dfd555dffd55dffdd",
  "ffff7f7dff555ffd5dddfd55fffffffdff5fddff555ffffffdfd555ffffffdfdf55dfdd55ffffffdff57dd",
  "fd5d58ff1339ff931affebb9ff1f19ff4719ff2b98ff03f8fff319ff4f9aff033g15/0b39ff8b38ff8f5ff",
  "ffff8ff0398ff0f1aaafbf9c1ff588af179f0ff5880f75981f9fd93f1ffa6f37ffffff88ff15ffffffed4f",
  "55f88fffddcfd5991f15ffffff880f1fd84f95cddddfcd5c5fcd6457ffffffdd5557ddccdfdddcdfcd4f57",
  "cdccffcff457ffffffddcf57dd4477ddcc57cd4c57cfcf77cdff5fef66ffa9f13fccfcfd88f0379bf5f188",
  "fc71fffffff9f03f88ff3189f1f9cff675ffffff8ff8ffbef233bbfa3bffffff99f1318bf23988f0f18889",
  "9d991911982813f808f9882d51ba6abbc9081f8f2f118d399988f899ffffffc9ffd5ddcc779f88118a0815",
  "888931ccccdfffffffbaa3f3babbfbbb3373bbabfbba2673baaafffffffffa2f73bbaafbbaf273ffffffbb",
  "2277bbfa73bbaa73fafa77baa273fe66ffbafff388f11199f97ff8f01398f0f19ff4519ff0f989f99f88ff",
  "5189f099b8f411ffffff89f4f5fcff77d9f8f1ccff7599f13188f01988f0919991118898b988b4139a80f1",
  "898451b895998f809f888f99cdc6ddf8f411ffffffbbaa779aff3bf98811889815c88031ffffffaaaafb99",
  "9ff7881f11f92f13989ff98f0f51980f99890f1f8d2f11f90f9f88ff13ffffffafff77982f3f9b8f1f991f",
  "15aaff37880f19880f91afe3f3bb7bf3fa62f3ba63f7bb77f3baf2ffab62ffaa6ff3af62fbabf2f3ffffff",
  "ab62f7fa62f3bbfaf3abebf7afe2f7abeafbbff3f3ddd75ffc5e5fdd775fdc46ffcf465ffc46dfcd567fdc",
  "4f5fcd4fffccf65fffffffcf465fdc467fddcf5ffc4e7fdcde7ffd5f5fdccedfdff5f5ffffffcce4f7fc6f",
  "f5cc64f5fe66ffffffffce6fffcde4fdccf4f5ffffffcd6cfdff7ff7ddfdf5cf6dffffffffcc64fdcc74f7",
  "fffffffb3f3faa263fffffffaa2e7fba2ebfaff63faa2f3fef66ffeaf6g11/77fbaa6bfbbbf3ffffffffab",
  "6ffaa277faa26bf"]

/-- Packed bitset 1 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask1 : Nat := sunMask% [
  "g216/8c81f18c18f1ae22f3dd5ff58c04f1dc44ff8d88ff8c0fff8df0f98cf0f1ffffff8d00f59cf0f39d8",
  "ff1cc4cf5feaff3fc88f98c88f9f881118818118820139800f188f45198009f890f1f880f1189009988f01",
  "1ffffff8f0055g12/88081f88803188001f880091a8811fa8181fa8201fb888ffec445fb80f9fbbf33fa80",
  "f1fab22ffa8f0ffffffffa90f5fb8003fb9f81feffc5faaa23fa8889faf889fecc55fec5c55fffffffd55f",
  "5ec4455fc44dded445fecff55ed44ddecf455ffffffedccdffc4477fdcc55ef4c55fdd575g12/8881118f1",
  "811882f1398f0f188045198009989001f880f118900f988f011g13/80033ffffff8808158880f188001988",
  "00f1fffffff91ff3f93ff399fff3991ff399fffb991fff991ff3991ffb99fff3fffffff91ff7991ff3999f",
  "f3991fff999ff3991ffb9ffff3aea333ae3af3ae2233be22f3ffffffbe22bbbf333fae2f33af22bbaeff33",
  "ffffffaf2277beaafbbfaa33bf3b37fea233g12/9ff15fffffff99f15f99f1ff9ff55f99f1df99ff5f99ff",
  "5f99ffdf99f15fffffff99f15f9ff17f99f95f99f95f99f1fff9ff5f99f1dfa88b99a8fa11a82213ffffff",
  "a80651ba22bfed465fa80f11a90299g12/b91355ffffffbbaa33a80a15ecc6f5a80219ec46d5888113cc5c",
  "57882f139800f388f453980f9ff9001f880f1389009baaf233ffffff890057f80033998813880817faa233",
  "f8001f8800938ccf118cd8998c6013be62f38c44519c4099g12/cd44fd8cf011g12/9d5133ddcc55af6a3f",
  "8cc031ae623b8c4091fbbf33fb3b33fb3b33fb3bf3fbbffbfb3bbfff7f7ffb3f33fb3bbbg19/b3b33fbfb3",
  "3fffffffbbb33fb3b3bfb3bb3aaa373881851882f539f00f188f4519800d989005fcc4f5589f0f988f051f",
  "fffff8f0055980073998851cf4c558880718800598f00f1f99f15f81f15f82f17f80ff5fccfddf80f9ff91",
  "f1ff80f15f90f9df8ff15ffffffff0f55fffffff98f15fffffff88f3ff80f1ff80f95dfd555dffd55dffdd",
  "ffff7f7dfd555dfd5dddfd55fffffffdfd5fddff555ffffffdfd555ffffffdfdf55dfdd55ffffffdfd55dd",
  "fd5d58ff1319ff931affabb9ff1f18ff4719ff0b98ff03f8fff318ff0f98ff031g15/0339ff8318ff8f5ff",
  "ffff8ff0398ff0f1aaafbf881ff5882f179f0ff5880f55980f9f991f1ffa2f37ffffff88ff15ffffffcd4f",
  "55f88fffddcf55991f15ffffff880f1d880f95cdcddfcd5c5fcd6457ffffffdd5557ddccdfcdccdfcd4f57",
  "cdccffcdf457ffffffcd4f57dd4477ddcc57cd4c57cfcf77cdff5fef66f788f13fccfcfd88f03399f1f188",
  "f471fffffff9f03f88ff3189f0f9cff475ffffff8ff8ffbaf233bbfa33ffffff99f13188f03988f0b18889",
  "99991911882813f808f1880c51ba2abb89081f8f0f1189089988f899ffffff89ff55dc4c779f8811880815",
  "888831ccccdfffffffbaa3f3babafbbb3373baaafbba2673baaaffffffffba2f73bbaafbbaf273ffffffbb",
  "2277baf273bbaa73bafa77baa273fe667fbafff388f11199f91ff8f01398f0f18ff4519ff0f989f89f88ff",
  "1189f09988f011ffffff89f0f5dcff7799f8f1ccff5599f13188f01988f09199911188989988a0139880f1",
  "8884519880998f801f888f99cdc4ddf8f011ffffffaba27798ff33f98811888815888031ffffffaaaafb99",
  "9ff1881f11f82f13988ff98f0f51980f99890f1f880f11f90f9f88ff11ffffffafff77980f3f998f1f991f",
  "15aaff33880f19880f91afe3f3bb7bf3fa62f3ba62f3bb77f3baf2ffab62ffaa6ff3ab62fbaaf2f3ffffff",
  "ab62f7ba62f3bbfaf3aa6af7afe2f3aaeafbbbf3f3ddd75ffc5e5fdd775fdc46ffcf465fdc46dfcd465fcc",
  "4f5fcd4fffccf65fffffffcd465fdc467fddcf5ffc4e5fccc67fdd5f5fcccedfddf5f5ffffffcc64f7dc6f",
  "f5cc64f5fe66ffffffffcc6fffcd64fdccf4f5ffffffcd64f5ff7ff7ddfdf5cf6cffffffffcc64fdcc64f5",
  "ffffffbb3f3faa263fffffffaa267fba26bfabf63faa2f3fef66ffaaf6g11/77fba263fbbbf3ffffffffaa",
  "6ffaa263faa26bf"]

/-- Packed bitset 2 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask2 : Nat := sunMask% [
  "g231/bfffffffdg51/bg29/dg11/eg10/bbf9g23/9g10/bg12/dg14/ag13/bg33/dg13/bg27/dg29/bg119",
  "/eg35/dd9ffffffdg10/9g17/bg16/cg13/dffffffff7fffff7g11/dg11/dg29/5fffff7fffffdfffff7g1",
  "32/7g11/bfffffbfffff7g41/7fffff3fffffbg11/7g136/7fffff7g17/7fbg33/7g13/bg17/bg123/bffb",
  "ff3bfbg14/7ffffffffbg33/bfbg10/bfffbfbbg27/7fdfff7g11/7g29/7g25/dfffffdg20/6g11/efdfff",
  "ffffff1f9g27/5g11/9fdg11/bfffbf9fffff9g22/7fffffddfffffffffd5dg17/dg21/dfdffffffdg15/d",
  "ddg15/efbfff1f9fff6g47/3fffff9fbfffffdg11/9fffdf9ffffffff7fffffbfffff3ffdffdg11/3f9g17",
  "/dg27/3f9dg45/7g52/eeffff7g24/7g11/bfffff5f9fffdg11/5bffffffbg45/5b9g14/eg11/2afbfffbf",
  "bg16/bffffffbg27/effffbaffff7fbfffffbbffeg23/7g65/eeg11/7g29/efffff1fdg65/dfff5fdfffff",
  "dfffeg11/eg13/dffc4dfffffffffdfdg17/dfffffffffeg11/cdffffffddfff7fdfffffffffeg28/eg11/",
  "1fbg45/3fbfffffbfffefffffffbg231/eeg10/eeg40/efffff7g11/6g35/eeg10/eeg41/7fffffeg17/6g",
  "14/"]

/-- Packed bitset 3 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask3 : Nat := sunMask% [
  "g333/eg13/9g47/dg254/eg37/9g35/bg39/7fffff7g11/dg41/7fffff7fffffdfffff7g132/7g11/bg11/",
  "7g41/7fffff7fffffbg11/7g160/7fbg33/7g13/bg17/bg147/7g90/7fdg45/7g25/dfffffdg20/7g25/9g",
  "27/5g25/bfffff9fffff9g22/7g109/9fff7g47/3g13/dg11/9fffff9g88/9g46/7g175/9g134/7g116/dg",
  "65/dfffffdfffffdg154/bg47/bfffffbg11/bg285/efffff7g11/6g90/7fffffeg17/6g14/"]

/-- Packed bitset 4 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask4 : Nat := sunMask% [
  "g231/bfffffffdg51/bg41/eg13/9g23/9g23/dg14/eg47/dg13/bg27/dg149/eg37/9g17/9g17/bg16/eg",
  "460/7g23/7fbg33/7g13/bg17/bg132/bg14/7ffffffffbg81/7fdfff7g41/7g25/dfffffdg20/eg13/dg1",
  "1/9g27/5g13/dg11/bfffff9fffff9g22/7g18/dg17/dg66/bfffff9fffeg47/3fffffffbfffffdg11/9ff",
  "fff9ffffffff7g17/dg11/7f9g94/7g83/7g11/bfffff7f9g206/7g114/7fdg65/dfffffdfffffdg152/7f",
  "bg47/bfffffbg11/bg231/eg53/efffff7g60/eg41/7fffffeg32/"]

/-- Packed bitset 5 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask5 : Nat := sunMask% [
  "g239/dg93/eg10/bff9g23/9g23/dg62/dg41/dg29/bg119/eg35/df9ffffffdg10/9g17/bg16/eg22/7ff",
  "fff7g11/dg11/dg29/7fffff7g371/7g23/7fbg33/7g13/bg17/bg123/bfffff3g17/7g55/bfffbfbg28/7",
  "fdg15/7g61/dg34/dfffffffff1f9g27/5g25/bfffbfdfffff9g22/7g36/dg72/9fffeg47/7g13/dg11/9f",
  "ffff9g88/9dg45/7g83/7g17/7f9g23/bg45/7g28/3ffffffffbg51/eg12/bfffffffffeg23/7g78/7g37/",
  "dg65/dfffffdfffffdg140/eg11/bfbg45/bfbfffffbfffefffffffbg243/eg41/efffff7g59/eeg47/eg1",
  "7/6g14/"]

/-- Packed bitset 6 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask6 : Nat := sunMask% [
  "g231/bg59/bg29/dg11/eg11/bf9g23/9g10/bg12/dg14/eg61/bg177/eg36/d9g17/9g17/bg250/7g11/b",
  "fffffbfffff7g41/7fffff7g160/7g17/7fbg65/bg147/7ffffffffbg81/7fdfff7g41/7g25/dfffffdg20",
  "/eg25/9g27/7g25/bfffff9fffff9g22/7fffffdg11/5g49/dg15/dfdg17/bfff1f9g51/3g13/dg11/9fff",
  "dfbffffffff7g29/7f9g17/dg27/7g48/7g58/7g115/b9g134/7g108/efffffdfdg65/dfffdfdfffffdfff",
  "eg29/5g12/dg27/eg26/dfffffffffeg42/bg47/bfffffbg11/bg231/eeg52/eg17/6g36/eg53/7fffffeg",
  "32/"]

/-- Packed bitset 7 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask7 : Nat := sunMask% [
  "g223/eg10/ddfffdg19/cg10/ddg16/dff6ffddfffdfefefffffffffcfefdfcfefffff7f99f5ffbfffffff",
  "f76fdg12/bf7fffaf5ff9ffffffaff3g10/6ffdg12/9feeffcfcefdcf47ffff53fbeg35/bbffbfbbg10/ag",
  "12/b6fffffffffbbffbfffffffefefffafefffafefbg110/9f3dfff7f9ffffffffdf7g16/67bffc5g10/cf",
  "39g16/6bffffffffaeabff9eeffff53dffa72g326/aafbfbaeffbbg26/eeg27/b77ffffffffbbeabffafaf",
  "fffffffaaf2ffeee6ffeaffffee7g11/66g16/7fbg13/eaf3fffffffffbe7ffff72bfbbefbfbbffbffffff",
  "fff62ffaaefbfecffddccdfdfffffffffeeg50/df77ffddcefdffffffcfcfffee6effcc4ffffbfffffbfff",
  "bfffffffbg18/7g35/7bfffffffbfffffffbfffbfb7bfbfbffbfeef7ffceg13/7fdg14/66ffce5g23/47fd",
  "df7effddfefdffffffddfffdccfefdff46fffbffdffa5g10/b6g17/7f9ffedg10/affbfffffffff4g10/bd",
  "fdffffffffbcfbfff5fdffa4f9fdfffdfdg14/7g14/dg31/d7g12/dfdfffdfffffffdffffddfd7dfcff3ff",
  "dffffbfffffffff7f9g12/dff6ffcffffdffffffeffbg17/2ffdffbfbdffafdffffffcff2f9fff3fbaffff",
  "f9e5g28/b7f9ffb7fffffffff8fffdg19/dfdfff9g11/9bffdfdbdffffdffdg32/dffdffddg12/7dffffff",
  "fffefffff76fffdcedfffefdfffcffffdffdfff67ffe9f3fffcg10/dff7f9g19/8fffbffffffdff7g21/bf",
  "bfffffffff9ffffdbfbffd9fffb8ffbdd99ff9bfffffff9eef9g12/d96f9f8f7ff9ffffff99fb9ffffffff",
  "9fffddffeff9fca999bef9dd9dfb9cdcedg13/bffffbffffffbffffbg20/7ffbffffffbffbg10/67fffffe",
  "ffbfeafbfffafffffefbff76ffbffffba8fff9g13/9f6fdg12/bdffffbffff9ffffffbff7fffffffff9f7f",
  "dg13/efffdf9fff9fdf7f9aafeff99ffd9f8dfbbffffff9bf6f9g12/9fee9f99dff9fffffff8f79fffffff",
  "fbefff9fffbff9ca999bfb9dd9feb9ffffffbaeafbffffff8cff9fffffffbdg16/9f6fbffd7g10/dff9g13",
  "/9f7fbfffffff9fff9fefffbfccefffbf7f9g217/dff7fdg14/6g33/ccg11/defffff7ffffdfffdg12/cc6",
  "6fdcc76fffffffffb7fbg28/6ffaag25/7ffbffeffbfffbg13/aa67ffaa66bf"]

/-- Packed bitset 8 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask8 : Nat := sunMask% [
  "g239/dg51/6g35/7fbff5g11/77fdg23/9g20/6ffdg33/bfbg40/bg27/6g150/3ffff7fdg27/77bg17/9g1",
  "6/6bg21/dfdg334/bfbg75/ag46/77g16/7fbg34/7ffffffbg23/bfffffffffdfdg69/cg65/7g62/bg27/7",
  "fdg14/77g28/7g14/dg17/dg46/9g17/bfffffffff4g13/dg11/bfffffdfffff9g22/7g84/dg24/9g23/dg",
  "27/2fffffffbfffffdg11/9fffffbffffffff5g29/7fbg59/dg82/6ffffeeffffeg24/3g17/7fdg83/bg17",
  "6/6g11/eeg11/eg19/bg17/dg65/dfffff9fffff9g124/dg29/bg47/9fffffbg11/9g237/7g47/eg78/7g3",
  "5/eg32/"]

/-- Packed bitset 9 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask9 : Nat := sunMask% [
  "g332/5g11/76g22/5g12/3g10/6g18/effffceg233/3g34/67ffff5g12/3g17/6g10/eaffffeg342/bfbg3",
  "2/eg41/efbffffbg60/bg75/dfdg10/eg59/efdffffffffdg53/7g92/dg92/7g11/eg71/eg36/7g89/7g35",
  "/eg47/eg28/dg29/7fbfff7g35/dg67/dg16/7g10/effffff6ffffcedfffefffffcg18/bg17/7fdg33/7g2",
  "3/bg36/dfffffffffeg17/6fdfff7g35/dfdfffefffffdg38/bg20/7g23/6ffffffeffffeafbfffafffffe",
  "g37/dg47/dg17/dg23/bg15/6fbg15/eg17/7g23/bfbfffbfffffeg54/bg35/bg17/bg249/6g47/eg78/6g",
  "35/eg32/"]

/-- Packed bitset 10 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask10 : Nat := sunMask% [
  "g239/dg54/dg32/7ff9f5g11/77g14/bfffffag11/eg13/6g15/dg11/cff7fffffbg226/7g29/77g35/eg1",
  "7/effff57fffffbg331/bg76/bg46/7g16/7fbg27/efffff7bbfbfefbfbg17/bfffbfffffffcfdfdg67/dg",
  "11/cfffffef6g47/7g59/7ffbffffbfffffffeg14/7fdg14/66ffcg32/effdffefdg12/cffefdg14/5g59/",
  "4g29/dg15/dg14/7g60/dg19/dfffdffff7ffdg32/eg14/eg23/dfffffdg11/cg11/bfffff9f5g29/7fbg3",
  "7/dfdfff9g63/dg33/7effffeedfffeg13/dg10/3g14/dff7f9g30/dg47/dffffbbffbff9fff9g12/9g12/",
  "df6f9f8g32/eff9fdb9d9ffffddfffffcfcfdg75/6ffffffeffffeeg11/effff76g13/bg17/dg65/dg11/9",
  "g120/bfff9fffffffbg17/bf6fbg31/bfffbfffffffbfffffffffbfffefffbfff9g237/7g33/dg13/effff",
  "f7g21/dfeeg18/bg28/6ffag29/bffeffbfffbg16/7ffbfffbf"]

/-- Packed bitset 11 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask11 : Nat := sunMask% [
  "g327/7g16/77g46/eg17/eg11/dfffff73g42/bg38/bg137/9f3ffff7g10/dg18/77fffeg11/cg19/6g15/",
  "bffffffdffffa7g328/afbfbg73/bfffffag17/ef6fffeg18/66g16/7fbg14/ag12/eg10/befbg20/aefbg",
  "11/dg72/dg25/bg36/7g44/bg13/bfffbg27/7fdg14/7g29/d7fdfffefffdfefdfffffffdfffffdfffdfff",
  "ffffbffffff7g11/eg22/eg35/bg11/bg11/ag25/7g79/dfff7dffff3g71/2g29/bg10/5g28/b7f9ffbg53",
  "/bffdg75/effffff6ffffeeffffeg17/67fff9f3fffdg13/7fdg55/bfbfffffffff9g147/bg44/e7g10/ee",
  "fbfffffffffeg13/bfdfff9g13/df6fdg13/dg29/dfffdg17/dfdfffffdfff9fffefff9fff9fddg10/bf6f",
  "9g16/9g14/8g12/eg10/9dbb9fbfffff9ffbffffffffafafbg10/dg29/bg53/bg11/9g222/dg14/6g34/cg",
  "11/deg10/dfffdg13/dfffdff7g42/7fffbg25/7fffffeg27/beeff"]

/-- Packed bitset 12 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask12 : Nat := sunMask% [
  "g231/bfffffffdg51/3g13/dg20/bb7bff1f7fff7fffff3ff9ffffffff3ag13/9g20/6f7dg16/7g11/7fff",
  "fbf9ffef7fffffffff6bbfffffffffe77fff2ffffff33g27/6f7g22/6ffffaffffffbbg111/afbbff3f1g2",
  "1/dfffff733ffffffdg10/9g16/23fffffffffdffdfff6ffff3fbbfffbfbffffffff1fffff3g11/dg11/dg",
  "29/7g17/bg25/bg35/bg17/bg11/7g17/3fffff3g125/bbffff1fffff9bg10/7g18/9g23/dg16/5dg10/1f",
  "ffffffffef7fffffffff6fbffff7fffff77fff6fffff7bbg17/7g11/7fff677fffffffffef3g17/bffffff",
  "fffdfdfff6fdfffffffffefdfff5g41/7g23/6g11/bg11/bffbff3ffbffffffff3fffff7f7ffffffbg27/b",
  "bg17/3fff3f3bffffbg11/7fffbf5fffb7fdffff7ffff3f9ffb37g29/7g17/5ffff7ffffff59ffffffffbf",
  "3fff5f5fffaf1fffbfffffffdfffffffff1f1g17/3fffffffff5f7g23/3fff9f5fffff9fffff7g11/dffff",
  "7g10/dg25/5g41/7fffffddg10/7g12/dfff67g18/dg27/6g13/dg10/7dfffffdffffbfff1fffffbf1fff3",
  "fffffdf7fff9fffff3fbg29/7dg14/9ffdg10/3g23/7g10/7g30/7g16/7g12/7fffff7fffff7g10/3g11/b",
  "fffff7f9fffeg11/bfffffff9g45/7g13/9ffbbbfffff3fff7b3bff3ffbffffffff6effff3f3ffffffbg10",
  "/bg15/ee7g17/7fffeg23/7f7g15/eeg34/6f7ffffe7g11/7ffff6ffff7g12/bg19/dfffffffffbfffffbg",
  "49/dg11/dg122/df1fffffffffbfffffcf5fff8fffff1f1g17/1g15/2f3fffffffff9f1fffff3fff4fdfff",
  "ff9g220/7g10/efffff7g12/eg34/6fffff7g23/eg17/bf3g15/ee7g10/73g29/7fffaebg21/3f7fffffbf"]

/-- Packed bitset 13 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask13 : Nat := sunMask% [
  "g239/dg88/7fff3fffff7fffff3ff9ffffffffbeg34/7f7dg16/7g11/7fffffffffeg23/e7ffffeffffff7",
  "g28/eg24/6ffffag119/efffffbfbg21/dfffffffbg17/9g17/bg16/eg22/7fffff7g23/dg29/7g367/7ff",
  "fffffff7ffffff7fffff77fffffffff7fbg29/7g17/3g17/bg15/6g11/efffffdg41/7g23/6g29/3g11/bf",
  "ffff7f7g53/3fff3f3g27/b7fdg11/dfff7g72/7fffffffffeg43/3fffffffff5f7g23/3fffbf5fffff9g2",
  "2/7g36/5g41/7g30/dfffeg47/6g13/dg11/dfffffdg28/7g41/7g18/dg45/7g30/7g29/7fffff7g16/7g1",
  "7/7f9g69/7g34/3ffbg51/eg22/eg41/eeg54/7ffff6g37/dg65/dg11/dg124/bfffffffffbfffffef7fff",
  "8fffff3f1g33/3f3fffffffff9f1fffff3fffefdfffff9g231/eg53/efffff7g23/eg19/bg15/ee7g11/3g",
  "29/7ffffebg23/7fffffff"]

/-- Packed bitset 14 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask14 : Nat := sunMask% [
  "g239/dg51/bg37/bff1g11/7ff9ffffffff3bg34/6ffdg33/bfbg32/3ffffff7bg27/6g24/effffaffffff",
  "fbg117/3g23/dfffff73g35/eg10/dffdfffeffff3ffffffbg331/bffff9g60/dg16/ddg10/dg28/7g10/7",
  "fffff7bbg33/7g13/bg17/bfffffffffdg23/5g41/7g23/6g29/7g11/3fffff7g36/bg22/3ffbffffbg22/",
  "7fdfffffffff7fdfff7g76/dg49/bfffffffff5g25/bfff9fdfffff9g22/7g84/dg76/eg40/1g23/9fffff",
  "3fbg45/9g132/3g17/7f9g83/bfffbg16/7ffbg14/bg36/eg22/eg77/6ffffffeg17/effff7g32/dg65/dg",
  "11/dg124/9g21/bfffffbfbg33/3fbfffffffffbfdfffffbfffefdfffff9g237/7g47/efffff7g23/eg17/",
  "bfbg65/bg29/bf"]

/-- Packed bitset 15 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask15 : Nat := sunMask% [
  "g231/bfffffffdg51/bg34/bf7bff7g11/7ff9ffffffff3g35/7f7dg16/7g11/7g39/6ffffff7g28/6g24/",
  "6ffffag119/bffbffbfbg21/dfffffffbg17/9g16/ebg16/eg13/bg178/7g17/7fffff7g233/7g11/bffff",
  "7g10/6fffff7bbg29/7g15/ef3g17/bg17/dg15/5g41/7g23/6g11/bg29/3fffff7g36/bbg17/3fff3f3g2",
  "8/7fdfffffffff3f9fff3g70/bf3g11/3g41/3fffffffff5f7g23/bfff9f5fffff9g59/5g124/eg36/bg11",
  "/3g53/7g95/7g29/7fffff7g16/3g17/7f9g15/bg53/7g16/bbg16/7ffbg14/bg35/eeg22/eg41/eeg34/6",
  "ffffffe7g11/7ffff6ffff7g12/bg35/bg49/dg11/dg124/bg21/afffff3f9g17/1g15/3f3fffffffffbf3",
  "fffff3fffefdfffff9g237/7g47/efffff7g23/eg19/bg29/3g35/bg23/7fffffff"]

/-- Packed bitset 16 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask16 : Nat := sunMask% [
  "g239/dg51/3g37/bff5g11/7ff9g23/9g20/7ffdg76/bg27/eg29/eg127/9g28/7bg17/9g16/6bg16/eg11",
  "/bg10/5g29/dg29/7g384/7g16/7fbg33/77g12/bg17/bfffffffffdfdg63/7g23/6g26/bfffffbg14/7ff",
  "ffffffbg50/7fbbg27/7fdg15/7g61/dg44/5f9g17/bfffffffff5g25/bfffffdfffff9g22/7g36/dg72/d",
  "g51/6g13/dg11/dfffffdffffffff5g11/7g17/7fbg142/7g35/3g17/7f9g23/bg59/bfffbg13/bff7ffbg",
  "14/7fbffffffbg27/eg22/eg77/7g24/eg17/bg19/dg65/dg11/dg124/9g27/7fbg47/9fffffbg11/9g237",
  "/7g47/efffff7g23/eg48/7g35/eg22/7fffffffff"]

/-- Packed bitset 17 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask17 : Nat := sunMask% [
  "g225/ef7ff7ef7ff5ff5ffd6fdg21/4g23/6f7ffffffff6g11/dffdfffcfffff5f1fffcddffffffff57f5g",
  "23/9fffbffffffbfffffffff4ff5g14/6ffffffbbfffdfdffff5ddg26/dg13/bg27/5g25/bg24/dg11/dg2",
  "3/dg29/7g11/5fffff5g15/1f7ffddd7g15/7g11/59fffffffffc5ffffff9g16/6b7g17/7ffdf9ffffff7g",
  "219/1g11/bfffffbfffff5g47/7g17/dg17/bfbfffffffffefbfffffffff6fbg21/3g17/7g35/6fffffff7",
  "g11/7ff5df7fffdf3ffffffff7dbfffffffff5f9g24/7ffffffff7ffffffff3g10/93fffff1ffffddfffff",
  "7g10/d9g28/9g17/bg17/b3g11/1g11/7g17/bffffffff7ffffffff3fffbg48/bbfffff7fffffffffef7ff",
  "7ff7ffd7fdfff6fdffffffff7ffffffff7fff6g16/76f7fffff7g15/ef5fffffdg11/7ffffffff6ff7g22/",
  "bg17/bfffffffff6g25/bfffffbfffffb7fffffffffdg11/7f7fffddg10/5dg10/5ffffffdfffffffffdff",
  "dg17/5g11/dfff5d5fff3f3fffdf5fffffbfff1f1fffcf1fffffffffdfffffff5g27/3f7g11/5g11/9fff9",
  "f3ffffffff5fffffefffffdfffffdg11/7f9g17/9g27/7g13/9g34/7f7g20/eeg16/eff7fff6f7ffffffff",
  "6ffffffff7fffffffff7fffff1fffffffdfffbf7fff5fdfffdf1fffffffff5g11/9g24/b7g15/9bg12/5g1",
  "22/7g14/7g17/7g20/7g20/7fffff7g11/7fffbf1fffffffffaf3fff1f1g15/dfffffff1fff8g17/4f5g17",
  "/5fff9f1fffff9fff2fbfffff5ffddfdfffffffff5f5ffd7d5fffffffff5dffffffdffe6ffffffdfffffff",
  "ffeef7g17/7g15/eg10/dg11/dg19/bfffffffffdg43/bg11/bg220/df5ffffffffeef7ff7ff5g44/ecfdf",
  "ffff7g23/dfff5f7ffffffff7g18/eg11/7g10/eg18/7fffff6g29/eff"]

/-- Packed bitset 18 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask18 : Nat := sunMask% [
  "g225/effff7effff7g30/eg23/eg10/6g18/cfffffdfdfffeg13/dg23/9fffbg19/dg14/eg61/bg178/5ff",
  "fffff7g15/7g11/59fffffffffedg23/7b7g17/7g11/7g219/7g17/bfffff7g47/7g47/eg11/6g23/bg17/",
  "7g35/6g22/7g17/7dbg11/bg201/7ffffffff3g59/7g11/7ff7ff7fff7fdfff7g10/7g38/7g17/5fffffdg",
  "20/eg25/bg27/6g25/bfffffbfffffbg22/7f7g15/5g11/dg37/5g15/5f5g11/7g15/eg19/5g27/3f7g11/",
  "5g11/9fffdf3ffffffff7g29/7f9g45/7g71/eeg34/6ffffffff7g29/7g59/7g16/bg135/7g32/7g41/7ff",
  "fff7g17/dfffffffffef7fff5f1g15/dg11/8g17/5f5g17/5fff9f1fffff9fffefbg39/5dg27/eg36/eg42",
  "/bg53/bg11/bg222/dffffffffeef7fffff5g44/effdfffff7g29/7g27/eg41/7fffffeg29/eff"]

/-- Packed bitset 19 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask19 : Nat := sunMask% [
  "g236/7ffdg27/5g23/6g10/eg14/dfffcfffff5g16/57g29/bg16/eg17/effffffbbfffdffffff5g42/bg2",
  "7/dg150/1ffffffdg28/79fffffffffd5g23/6bg21/dfdg334/bg47/3g17/7g35/6g22/7g17/7fbfffffff",
  "ff7fbg60/9ffffdg65/bg17/bbg11/bg38/7g62/bg26/d7fdg14/7g12/7g17/7g25/dfffffdg74/eg60/7g",
  "17/7g11/5g16/dg32/dfff5dffffbg43/dg27/3g13/dg11/9fff9fbffffffff5g29/7f9g59/dg75/efffff",
  "f6g10/eg18/7fffff1g17/5fdg27/9g41/9g235/9g15/dfdg27/dg17/5fdg17/dfffdfbfffff9fffefbfff",
  "fffffdg12/dg17/7dg27/eg36/eg42/bg53/bg11/bg220/dfdg65/dg29/dg45/7g29/7fffffeg29/eff"]

/-- Packed bitset 20 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask20 : Nat := sunMask% [
  "g239/dg51/eg29/efffffff9g14/7ffdg23/9g20/6ffdg14/eg11/dg49/bg27/5g150/3ffffffdg28/79g1",
  "7/9g16/7bg250/3g17/bg53/7g35/bfbg63/7g35/6g22/7g17/7fbg65/bg147/7ffffffffbg81/7fdg14/7",
  "g29/77g25/dfffffdg46/bg27/6g25/bfffffbfffffbg22/7ffffffdg11/dg17/dg46/7ddg21/3f9g23/dg",
  "27/3g13/dg11/9fffffbffffffff5g29/7f9g17/dg41/dg82/7g10/eg24/3g17/7fdg15/7g244/7g44/9g1",
  "5/7fdg65/dfffff9fffff9g14/dg12/7fdffffdg10/7dg17/dfffffffffeg36/eg10/dg31/bg53/bg11/bg",
  "237/7g47/eg36/7g41/7g29/7fffffeg29/eff"]

/-- Packed bitset 21 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask21 : Nat := sunMask% [
  "g236/7g30/6g23/6g10/6g18/cfffffdfdfffddg12/dg23/9fffbg16/effdg14/eg13/dg33/dg13/bg27/d",
  "g116/7g11/7fffff7g15/7fffffdd7g27/79g10/5g23/7b7g17/7g11/7g353/bg21/3g17/7g35/6g22/5g1",
  "7/7fbfffffffff5f9g210/3g71/7ffffffffd7fdfffffdffffffff7g12/6g25/7g15/ef5fffffdg74/eg48",
  "/dg11/7g29/5g16/dffdg17/5g15/5f5fffffffffdf5g17/5g17/5g27/3f7g11/dg11/9fff9f3ffffffff5",
  "g11/dg17/7f9g45/7g71/eeg16/eff7fff6g10/6ffffffff7fffffffff7g13/dg17/5g47/7g185/7g41/7f",
  "ffff7g17/dg15/5f9g23/1fffcg17/5f5g17/5fffdf5fffff9fffefbffffffffddg11/dg17/7dg27/eeg35",
  "/eg10/dg11/dg73/bg11/bg222/dg17/5g47/dg35/7g39/7g29/7fffffeg29/eff"]

/-- Packed bitset 22 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask22 : Nat := sunMask% [
  "g18/808689eeeeeecfcdcc00c0c845c6cefefeee10c0f800f0ac74c6fc26e2af888fca80849801a088g24/",
  "eeeeee000a8affffffefefee086898010a8ffabaaa326aea000fac644efc276aaf88f8ca100c88082889g5",
  "64/e63ffacc8ff87ccffceeeffe444ff8d51fffeebffb744ff8cc8ffdf46ffcfeefffcc8ff84f8ff9440ff",
  "ag132/a7faaf22f28f6ef5cfeefddfaaf88f27f28feefeef3bf1ffaaf8bfeffeff2ff6afaaf88f22f0cff2",
  "f89g25/aabfaa004f884c4ffccecfcc444fccffffffaabfaa326fea000fac66fffcafffafffffff000f88f",
  "11f99g24/b3f3bfffffffccfccceeffee00f8cc01f2ceabfaae10f4fc00f0adffffff66f6ef8cf88cfffff",
  "f11f19g25/a2f2af22f2aaccfdccccfdcc00f28845f6ceeafaaaffffff00f0acfcfffc66ffafffffff1ff1",
  "9900f088g24/e222afffffff6e6feeeeefee7373bbffffffeabeae7e62ea6222af6666feff62efffffff62",
  "f2aa6666feg24/aaafaa008faa5d5ffddccfecffffff012fafeeffee104fea000fbc666ffeffffffa88fa8",
  "111ff9g30/abaaee0f628dcfeccedffdcc00608cf9ea8eeafaae1062ef4464ec64f6fca662af88ff8cffff",
  "ff30208eg24/e6f6ee5757dd4e44fcceedecffffffe746ceeefeeeffffff4644fcff46fe6666efffffff66",
  "66ef464fccg25/aaeea0006a8dccceececfecf046b80146fefbbfaa9fcee82226ae6c46fc266faf88ffa80",
  "504e8g32/aabfe447ff6f77fffeefff2f619f61429faababfff40ff6800bf64f6ff26e2bffcfa9f31009g3",
  "1/a22abaffffffccccdcdccddcc44fdc810abeaebabad44dfc8028fcec4efcaf6abf8f8898888898991999",
  "g25/677fff416f9ffccfdcccdfd2e72ffff02ffeffeff1642f98600fd644efd266fffafcff9ffffff1500f",
  "9g24/e667ee9b9b9b4e45eecfcdce024fcb030faebbbbbb5241ea02f3ee6647fe2663af8ac98a4201aa021",
  "18bg24/aaaaab2af2ab4cc4cdeccdcdffffff2bb2afabbaab18c0ed0884affcc6fdaee2aff888899991998",
  "88889g24/a222ea2222aa6e66eeffffffbbfbfb2332aeeabafa72f2ea2222ae6e66fea672afaaaaaa2222a",
  "f2a22aag24/e232ee40f2da6e76eeddddddd9d9d94312cefabaea50f0ec405fee6456fc6672efc89ac8401",
  "1d84210ccg24/e666eedddfdf4c44cececdcf4444cc474fceffffff5445ec4444ec6c47fce666efccccccc",
  "444cc4444fcg24/e22faa0016886c44cccccdcc4464cc2326aeaabeaa5444ec1f15bd644efcffffff8f8cc",
  "82004a8f0f488g24/a622aa2226aa4ef4ccccedcc0061882322aeaabaaa5464ecf131bdffffff26e2aff8a",
  "88a0f2f8804208cg25/622abf002f9fcccedfccdedf0f0a9f54feffbfbbbf444edf080adf466fdfe66affd",
  "ccedf000a9ff88f9g24/afaabe0f0f9c6f44dcdfdfdd0f409f2f22beafbabe3ff2fe0f08bcef66fc2f66bf",
  "bfaabeff889f0f009cg12/"]

/-- Packed bitset 23 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask23 : Nat := sunMask% [
  "g18/008289eeeeeecfcdcc00c08845c6cefefeee10c0f800f0ac74c6fc26e2af888f8a00809801a088g24/",
  "eeeeee000a8affffffefefee004898010a8ffabaaa326aea000fac644efc276aaf88f88a100888002889g5",
  "64/e63ffacc8ff85c4ffceeeffe444ff8551fffeebffb544ff8cc8ffdf46ffcfeefffcc8ff84f0ff9440ff",
  "ag132/a3f2af22f28f6ef5cfeefddfaaf88f23f28feefeef33f1ffaaf8bfeffeff2ff2afaaf88f22f08ff2",
  "f09g25/aabfaa000f884c4ffccccfcc444fccffffffaabfaa326fea000fac64fffcafffafffffff000f88f",
  "11f99g24/b3f3bfffffffccfccceeffee00f08c01f28eabfaae10f0fc00f0adffffff66f6ef88f88cfffff",
  "f11f19g25/a2f2af22f2aaccfdccccfdcc00f28845f6ceaafaaaffffff00f0acfcfffc26ffafffffff1ff1",
  "9900f088g24/e222afffffff6e6feeeeefee7373bbffffffeabaaa7262ea6222af6666feff62afffffff62",
  "f2aa6666feg24/aaafaa000faa5d5ffddccfecffffff012fafeeffee104fea000fbc666ffeffffff888fa8",
  "111ff9g30/abaaae0f228dcfeccedffdcc00608cf9aa8eaabaae1062ef4464ec64f6fc2662af88ff8cffff",
  "ff10208eg24/e6f6ee5757dd4e44fccecdecffffff4746ceeefeeeffffff4644fcff46fe6666efffffff66",
  "66ef464fccg25/aaeaa0006a8dccceecccfecf046b80106fefbbfaa9fcee82226ae6446fc266faf88ffa80",
  "104a8g32/aabf6447ff6f77fffeefff2f419f21029faababfff40ff2000bf64f6ff2662bfb8fa9f31009g3",
  "1/a22abaffffffccccdcdccddcc44fdc810abeaababad44dfc8028bce44efcaf6abf8f8898888898911999",
  "g25/677fff412f9ffccfdcccdfd2672ffff02ffeffeff1442f90400fd6446fd266fff8d8ff9ffffff1500f",
  "9g24/e667ee9b9b9b4e45eecfcdce024f8b030faebbbbbb1241ea02f3ae6647fe2663af8a898a0201aa021",
  "18bg24/aaaaab2af2ab4cc4cdcccdcdffffff2bb2afabbaab18c0e90880affcc6fd2ee2aff888891991998",
  "88889g24/a222aa2222aa6e66eeffffffbbfbfb2332aeaabafa32f2ea2222ae6666fe2672afaaaaaa2222a",
  "f2222aag24/e232ea40f2da6e76eeddddddd9d9d94112cefabaea50f0e8401fee6456fc6672efc89ac8401",
  "1d84010c8g24/e666eedddfdf4c44cecccdcf4444cc454fceffffff5445ec4444ec6447fc6666efcccccc4",
  "444cc4444fcg24/a22faa0016884c44cccccdcc4444cc2326aeaabeaa5444ec1f15bd6446fcffffff8f8c8",
  "80004a8f0f488g24/a222aa2222aa4cf4ccccedcc0061882322aeaabaaa5464ecf131bdffffff2662aff8a",
  "88a0f2f88002088g25/222abf002f9fcccedfccdedf0f0a9f54feffbfbbbf444edf000adf466fdf662affd",
  "ccedf000a9ff88f9g24/afaabe0f0f9c4f44dcdfdfdd0f409f2f22beafbabe3ff2fe0f00bc6f66fc2f62bf",
  "bfaabeff889f0f009cg12/"]

/-- Packed bitset 24 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask24 : Nat := sunMask% [
  "g20/effbg14/e6fffff6feffffffffd2fafffbfefff6feffebffffeffaffeefaffeeg34/6eg17/edfff4bc",
  "fffffffff6fefffdfefffdeffff6feffffecfffeeffffeecg897/6ffbg14/efeg15/6ffaff7fbffffffeff",
  "ffafffffffffeffeg75/6fffff3g12/efffffeg46/efeg15/6dffff6cg16/7fdfffffcffffeg16/eeg51/7",
  "fbg15/eaeaff6aafff7efeff6beg10/affff6eg58/6g17/5ffffffffeg11/eg44/eeg17/6ffffeag16/66f",
  "efff6feff63fffffffeffffffff6eg35/7fdg20/ceceg14/c6fcffd6feffe7efffffffffe6ffffcg35/6g1",
  "7/eeg16/ceffff66efff56ffff6fefffffefffe6g58/7fbfff5fbfffffffffdfffff7g83/efdfff4abefff",
  "fffff4ffcff6efdff5efdff7bbfffcaffffeef8ff5fdg34/7fdg21/bg11/3fdfff7g82/6fefff4faefffff",
  "fff43eafff3eeff57fefff7ffffcb8affeffaff5fbg34/efbg21/2afffffffffc2edffe6bfffd7fdffe3bf",
  "ffcafffff3fbffee8g33/77g22/76aefffffffff6eaff76eeff7efeff77ag10/6ffffeeeg34/6feg20/52c",
  "efffffffff2ecff5feeff7fffff73efffdac8fff3fdfffecg51/77ffff6fceffffffff67ecff67eeff77fc",
  "ffe7efffffffffeefeff6g251/7g35/ceedffc2adfffefdff7fffffdeedffffffffcg54/7ffffeabeg14/4",
  "abcfff7ffffefbfffebbefffag20/"]

/-- Packed bitset 25 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask25 : Nat := sunMask% [
  "g20/eg17/effffff7g23/7ffffebg16/eg36/eg17/eg16/7g11/deffff7g12/eg922/efeg196/efeg122/7",
  "g17/eeeeffffafffffffff7bg16/6eg142/eg23/eg20/eg17/eg45/7g22/eeeeg17/cffd7g16/e6g59/eg1",
  "7/effffffeg17/eg63/7fbfffffbg99/efdfff4efeffffffff6ffcffffffff5fffff7fffffceffffeeffff",
  "5fdg34/7fdg35/dg86/6fefff6faeg11/bffffeeff5g11/cfaeffeffaff5fbg34/efbg21/6afffffffffe2",
  "eg10/7fffff3ffffeafffff3fbffeeg34/77g22/77g11/eeafffffeg21/6fffffeg35/6feg22/dg10/6ecf",
  "fffeefffffffff3fffffaecfff3fdfffecg51/77ffffefceffffffff77ffffffeg21/efffff6g288/eedff",
  "ffaffffeg11/eedg68/efbeg17/cffffffffefffffefbeg24/"]

/-- Packed bitset 26 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask26 : Nat := sunMask% [
  "g56/dg96/bg1307/bfbg201/bg106/dfdg117/dg91/bfffffbg192/dg35/dg92/dg336/bg430/dffdg20/d",
  "ffdg69/bbg34/bbg25/"]

/-- Packed bitset 27 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask27 : Nat := sunMask% [
  "g20/eg18/6fffff6g10/defffffbg10/efffffefffffeeffffeeg35/eg17/effffffefffffffff6fefffff",
  "efffffffff6g11/eefffffeeg1239/7fbg15/eeeeff6bag27/6eg142/eg41/6ffeffffffffeffffffffeff",
  "ffffff6g60/eeeg14/e7feg20/e6ffffcg35/6g17/eeg16/ceffff67efffffffff6fffffffefffeg59/7fb",
  "fffffbg99/effffffefeffffffff6ffeff7g17/eeffffeefeff7g36/7fdg35/dg86/6fefffffeeffffffff",
  "43fafff3eeg14/cbfeffeffaff5fbg34/eg41/7g16/eefffff7ffffeeg59/eeeg39/eg41/6feg33/2eefff",
  "feeg15/eeefff3fffffeeg59/eeffffffff77fdff67feg20/effeff7g251/7g35/ceedffebafffffffff7f",
  "ffffdfedg70/beg14/6ffeffffffffefffffefbeg24/"]

/-- Packed bitset 28 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask28 : Nat := sunMask% [
  "g20/eg17/effffff6feg11/efffffefff6g16/effeffeeg34/6g18/effffebg10/6fffffdffffffeg11/ef",
  "fffeeffffeeg1258/efeeff7eeg22/affff6eg142/eeg17/6ffffeag16/76fefff6g13/efffffffffeg35/",
  "7fdg20/eeeeg14/d6fcg20/e6g59/eg23/6effffeg12/effff6g58/7fbfffffbg99/eg23/7g17/eeffffee",
  "ffff7g36/7fdg35/dg86/6fefff4feeg16/eeg14/efeeffeffeff5g36/eg23/6efffffffffefeffff7g16/",
  "eefffff7ffffeeeg57/77bg11/eeff76eg22/7fffffeeg34/6feg20/52cg11/eeff5feeg14/daeffff3fdf",
  "ffecg69/efeeg32/eg289/edfff6effffeg11/eedg63/7ffffeabeg14/defcfff7g11/bbeg24/"]

/-- Packed bitset 29 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask29 : Nat := sunMask% [
  "g19/7g16/73fbfbg18/bbfbg14/bbbffbffffffbbbfbbg30/57dfdg13/7g23/dddg15/ddfddfddfdddg576",
  "/dffffdg12/7g23/ddg17/dfffdfffffdf7g143/7g17/bffbg19/bbg16/bfffbf7fffffffffbg215/bg181",
  "/73bbg20/7ffffff7g105/dg54/7ffbg128/57ddg20/7ffffff7g35/7dg123/7ffbg21/9fdg15/dffff7dg",
  "84/bbg14/dfbfdfffffddffffbg32/7dg39/9fbg15/bg11/b7g52/73fffbg18/13fbg27/3bfbbg74/ddg15",
  "/bfdfbfffffdffffbbg138/57ffdg37/51dg21/5ffdddg144/57dfddg36/1f9dg16/bffbfffffff3ffbbg4",
  "8/73fbbbg19/1b9g17/ddf5fffddg38/dg16/3fbbg20/39bg15/dddfdg42/5fdffdg15/bg20/5fd9g14/bf",
  "bbbg25/"]

/-- Packed bitset 30 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask30 : Nat := sunMask% [
  "g80/bffbg105/ddg588/dg59/dfffffdg166/bg41/bg11/bg215/bg183/bg134/dg189/dg322/bg17/bg17",
  "6/bg52/bg76/dg17/dg156/dg66/dg404/bg17/ddfdg87/dg16/bbbg25/"]

/-- Packed bitset 31 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask31 : Nat := sunMask% [
  "g41/bg18/bbg17/bfffbg46/dg37/ddg16/dfffdg583/dg17/7g54/7g143/7g17/bg46/7g408/bbg28/7g2",
  "92/dffdg20/7g167/7g24/9fdg106/bg64/7g40/9fbg82/bg22/dg30/bbg78/dg170/dg42/bg22/dffdg14",
  "6/57ffdg121/73fffbg103/3g23/3bg63/5g41/5ffdg44/"]

/-- Packed bitset 32 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask32 : Nat := sunMask% [
  "g39/bg20/bbg17/bg46/7g17/7g629/dg17/7g54/7g143/7g17/bffbg19/bg23/7fffffffffbg215/bg182",
  "/3bbg27/7g160/7ffbg128/5g23/7g42/7g124/7g24/9g17/dg90/bg64/7g40/9fbg82/bg22/dffbg30/bg",
  "92/bg14/bg182/bg172/5fffdg39/bg28/3ffbg49/73ffbbg40/dg86/3bg16/dg46/dg20/bg20/dffbg44/"]

/-- Packed bitset 33 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask33 : Nat := sunMask% [
  "g19/7g17/7g90/dg39/ddg16/dg587/dffffdg12/7g24/dg27/df7g143/7g17/bg46/7g408/3g29/7g105/",
  "dg54/7g131/5fddg20/7g42/7dg123/7g24/9fdg122/dg10/dg37/7g40/9g17/bg89/dg110/dg170/dg42/",
  "bdg26/dg144/57ffddg59/bg61/3fffbg21/dg20/5ffffdg38/dg16/bg23/bdg105/5ffdg14/bg29/"]

/-- Packed bitset 34 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask34 : Nat := sunMask% [
  "g18/dff7ffffffffdfdfff3ff3ff7ff7ffffffff5fd7ffbffbffffffff7fffffbfbfffffbg39/7g17/3ffb",
  "bfbffbbfffffff7fffff3fbfffffffff7fffffbffbffbfbffbbfbfbg571/dffffdfffffdffffff7ffffdg1",
  "2/7ffffddg17/dfffff7ffffdg166/bf3fffbfffffff7fffffbg11/7fffffbfffbf7fffffffffbg163/7g5",
  "1/bg160/3bbg15/7ff7fb3g62/dfffffffdffddffffdg20/dg21/bfbfff9f9ff9g36/7ff7ffffffffdffff",
  "d7ff3fdfffbffffffff5g20/7ffdg89/5ff7g20/7g41/dg35/dfdfff7ff7ffffffff7fffffdfffffffdg57",
  "/3fffbf7fffbg37/3g65/bg19/bbg26/bfbg36/7fdffdffdg15/7ffffffffdfdffd9fbfffffffff7fffffb",
  "fdffdffffffbfbg45/dfdfff3g19/d7ff1ff3g16/dbg12/bg45/dg12/7bg16/7g11/7ffffbfffffdff9ffb",
  "fbg208/bg367/dffffffffdffdg20/dffdffbbg16/dffdffdffdg36/dffffdffdfffdffffd3ff3ffbffbbg",
  "13/5ffbg44/"]

/-- Packed bitset 35 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask35 : Nat := sunMask% [
  "g18/dg20/3fffff7ffffffffdfdfffbffbffffffff7fffffbfbg45/7g20/bffbffbg26/7ffffffffbffbfb",
  "g1035/7g212/bbbg18/7fbbg62/dg65/dfbff9g186/5ff7g20/7g79/dg91/bg43/3g65/bg86/7fdg21/7ff",
  "ffffffdffffd9g11/7fffffbg85/dffffff3g17/bg115/bg581/dg32/dffdffbbg16/dffdfffffdg36/dff",
  "ffdg18/bfffbg13/dg47/"]

/-- Packed bitset 36 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask36 : Nat := sunMask% [
  "g39/bg20/bffbg16/bg45/7g53/7g593/dg237/bg19/bg11/7fffffffffbf7fffffffffbg215/bg161/bg1",
  "9/7fbbg124/bg66/bg128/5g23/7g215/7g191/9fbfffffffff7fffffffdfffffffffbfbg75/1ffbg16/db",
  "g120/bg615/bbg16/dg45/dg20/bg20/dffbg44/"]

/-- Packed bitset 37 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask37 : Nat := sunMask% [
  "g18/dg13/dffffff3fffff7g14/bffbg14/bfbg99/7g833/bg17/bg11/7fffffbfffff7g173/7g212/7bg1",
  "9/7fb3g124/bg57/dg137/7ff7g20/7g109/dg105/7g65/bg125/9fbfffffffff7fffffbfdfffffffffbg7",
  "7/1ff7g17/bg58/dg53/dg623/bbg16/dg45/dg11/dg11/bfffbg13/dg47/"]

/-- Packed bitset 38 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask38 : Nat := sunMask% [
  "g39/bg23/bg16/bg66/bfffffbg16/bg18/bg10/bg1081/bg161/bbg20/bbg133/dg57/bfffffbg324/bg1",
  "23/bbg28/bg77/bg17/dffdg87/bg16/dbg12/bg723/bbg16/dffdg47/dg15/bfffffbbg16/bg44/"]

/-- Packed bitset 39 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask39 : Nat := sunMask% [
  "g19/5dffdg13/7fffff7g11/ddffdf5fdfff7g11/ddffffdfdfdfdfddg32/55g16/b7ffff37bfffbfbfff7",
  "7ffffddffff7g11/dfdg11/dg577/dg19/7g11/5fffdfdfffff7g11/dfffdfffffdf7g140/bff7ffbg14/b",
  "ffbff7ffbg14/bg17/bg11/7ffbg136/bbg20/bfffffffbfffbffbg26/dfdfffffffff9f99g182/37g28/7",
  "g71/7g33/dg55/bfffffbfbg15/77ffff7g11/bg13/bg34/5fddg20/7g16/75dg63/75fbg14/77ffff3fff",
  "ffbffbfffdg11/7g10/bg43/bbg21/7fbffbfbbfffffffff7ffff9fdfff7g11/dfbbffdfdg71/bffff7ffd",
  "ff7fffff7g12/dfffffdfdfffb9g32/5fffdg31/7fffdg31/5g108/dg70/dffffffddg21/dfdg147/5g24/",
  "7bfffbfbfffffffff15g17/dbfffffffdg357/bfff55g16/bffbffffffffbffbffddffdf3dg85/bffffbbf",
  "fffbbfffffffffddg17/bbg10/bbg13/"]

/-- Packed bitset 40 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask40 : Nat := sunMask% [
  "g20/dg16/7g17/ddg10/7g12/dg10/dfdg34/5g16/bfffffbfbg10/7ffffddffff7g11/dfdg1035/bg53/b",
  "fd9g182/37g28/7g71/7g97/bg82/dfddg37/7ddg190/7fbffbffbfffffffff7ffff9fffff7g11/dg122/d",
  "g36/dg67/5g179/dg205/bg16/5g17/dg388/bffbg14/dfffdfbg86/bffffbbg15/ddg17/bbg11/bg13/"]

/-- Packed bitset 41 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask41 : Nat := sunMask% [
  "g37/7g29/7g60/dg40/ddg18/dg589/dg37/dfffff7g15/dfffffdf7g161/bg259/dg195/3g29/7g105/dg",
  "149/dg37/7ddg64/dg148/9fdfff7g13/bfffdfdg109/dg109/7g401/1dg17/dbg370/dg16/bg23/bdg107",
  "/ddg17/bg26/"]

/-- Packed bitset 42 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask42 : Nat := sunMask% [
  "g20/dg35/dffffffdg16/dffffffdg40/dg41/dg18/dg1092/bg318/dg148/ddg38/ddg64/dg35/dg114/d",
  "g17/bbg192/dg218/ddg23/dg190/dg17/dbfffffffdg362/dg19/bg15/dffdffdg107/ddg17/bbg25/"]

/-- Packed bitset 43 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask43 : Nat := sunMask% [
  "g67/7g60/5g16/bg13/bffff7ffffddg16/dfdg621/dfffffdfffff7g11/dg11/7g421/dg195/77g28/7g7",
  "1/7g145/bg34/7ffdg37/75dg93/bg119/9fdfff7g11/dfbfffdg73/bg41/bg105/7g179/dg221/17g17/d",
  "g388/bg11/bfffffdfffdfbg108/ddg17/bg26/"]

/-- Packed bitset 44 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask44 : Nat := sunMask% [
  "1f0affff1fff0ff2ff4fefffffffff0f02ff1f22ff0f02ffffffff4f46ffaffaff0f0fff2fa2ffbfafffff",
  "42ff6ff6ff0f02ffcfceffff0200ff1f0f1ff2080f6240ffffff0f0308ff22040f0220ffffff0f03080f22",
  "081f1f352f2f22ff9b9f1f02f04ff20f6f2f6a9f9b9bffffff1f7f1f1ff3131f7351ffffff1f33191fb315",
  "3fb311ffffff1f3f591f33119fbfb93f3b33dfbf9d5f77f5ffffffff3b519fbf9f9f02008f1f0f0ff200ff",
  "6250ffffff1f0f0a1ff3f50f0f00ffffff0f020c0f22000f0f20afaaaaffffff5ff6f45ff31f4f02509f9b",
  "9bff666fff7f7ffffaag15/222affa22eff262affffffff2a2aff266aff2f2aff2a2affafaefffffffff22",
  "fff226affaaaa1f12241f1f0f1ff2003f6241ffffff1f02089faa8d1f0a08ffffff5f466c1f26001f0fa83",
  "f62229fdb9f1f02f05ff20f1f02409f8a8aff0380ff3f8ffff280g14/02daff63a6ff46c5g10/88ff66aff",
  "fffa1fff2a2ff8accff12f0fff29fff02c0ff8a8ag112/a3efffffefffaf6fff62g10/2a7fff666fff22ff",
  "ffff6fffaa6fff226fff226fff22efffaefffff36fff3fffff7ffffffa7f33f33f3fff3ff3f73f73ffffff",
  "ff3f33fb3fb3f77f77f7ffffffff33fbffbbfb3f3ff33ff7f3bfbbff7f77ff7ff3ff3f33f3bfbbfb9fca88",
  "0f1f0f8ffe88ff6a40ffffff1f93191fa24f4f0240ffffff0f02081f33110f0f202f222f8f8a8c5f46f54f",
  "f6ff0f035fafaaaa3f222eef7f6f2fffae6ff66affffff2f22fa3f333f6f6e6eg12/2f62fa2f2f2a6f66ee",
  "bfaaae3fa3ff6ff22f6f226aafabaf3ffb110fff0ffff200fff242ffffff0ff2081ff2040ff201ffffff8f",
  "fa882ff2a21fff312ff22f8ffafcffffff4ff20f0ff240efffaa5f02844f9f4f4ff6004f6644ffffff4f06",
  "0f5f22144f0200ffffffcfc64c4f220f4f0faf6f2222cf8accff17f1fff2ff4f0f40cfca8a1f0f0f8f9f8f",
  "8ffa88ff7650ffffff1ff3391f22040f024g19/0fff20afaaaacfcecc1f02f04ff20f0f1240ff8aaa5f1f0",
  "50f5f0fffff040f6f64ffffff1fff1dffffffff8f24ffffff0fff0c8f6f444f4f24ffffffafffcc1ffff44",
  "fff0f1f1f579f8f8f1f12080f1f4f4ff2282f6262g18/2f0200ffffff0f02484f66fc0f0f202f2222ff9b9",
  "d3f22ff4ff20fffffff9ffb9b5f464fdf5f5f4ff6cf4f7f4fffffff6f666fdfeecf4f46ffffffffcfcedf4",
  "f664fffffff6f666fcffecfdf46ffffffffcfcecfffcecf1f0f100f9fff5fff540fff50ffffff0f0f1f1f2",
  "f34ff0f90g12/0f2f11cf6f74ffffffcfcfde1f0ff0ffff1f1f0f50ff8fba1f1a804f5f4f0ff6000f62f0f",
  "fffff8f9a981f220c1f0a40ffffff0f06086f66f69f8fa82f22a2cfcecc1f02f04ff24f0f0244afaaea3f0",
  "328ffbfaf4ff76c0f7368ffffff2f232a1f232c0f032affffff4fcf6c0f27280f0f282f632a8f8baffffff",
  "f7ff33f1f03788f8baa1f02801fff8f4ff6c40f62c1ffffff0f428f1f2f844f66ccffffffff02881f32804",
  "f1fa26f66e69f8a8c1f0ff04ff2af4f42c0ff9a8e1f02008f1f0f0ff2008ff2c0ffffff8f020cg18/2f222",
  "a0f22105f5f312ff2328f8a9fff02f0fff2ff0f12c48f9a8a5f82005f9f1f4ff3105ff751ffffff6ff23a5",
  "fa2044fa240ffffff6fa22e4fe6f4ffffff6fa222ef8a8e5f82f0ffffff4f8240cf8a9ffff319ffff2ffff",
  "71dfff24afffffffff208fffa8cfffedcfffffffff28cfff228ffff39fff22afffa8cfff3f9fffa0ffff24",
  "8fffa8b5ff7f44f7f4fcffecc4fe7f5ffffff4f664d5f6644cfeeccffffffff775d6f664c4f6f646ff666f",
  "fffff5f66f45ff75fcfeeccdfffdf1f1b3f0f9f3ffff22f0fe26fffffff0f062f1f2a2fefbaafffffff8f0",
  "22f1f373f8f8fbfff2f3f8faaef1f42ff4fff2f0f0f6f8f8aag109/1f1b119f9f8f1ffa001f6f40ffffff1",
  "f0b08g18/9f8acc1f2a009f8faf3f2ea2ff9b8c5f0bf0ffffff5f4e5fbfbaaabf1f808f1f0f8ffff08fff4",
  "0ffffff8f2f089f2ff4af2f22g12/cf6fc48f1f6cafafaaafafac9ffff0dfff1f8fff40af8f8f"]

/-- Packed bitset 45 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask45 : Nat := sunMask% [
  "1f02ffff1fff0ff2ff4f6fffffffff0f02ff1f22ff0f02ffffffff4f46ffaffaff0f0fff2f22ffbfafffff",
  "02ff4ff6ff0f02ffcfceffff0200ff1f0f1ff2000f6240ffffff0f0308ff22040f0200ffffff0f03080f22",
  "001f1f312f2f22ff9b9f1f02f04ff20f2f2f629f9b9bffffff1f3f1f1ff3111f7351ffffff1f33191f3315",
  "1f3311ffffff1f3f191f33119fbfb93f33339fbf9d5f77f5ffffffff33519fbb9f1f02000f1f0f0ff200ff",
  "6250ffffff1f0f081ff3f50f0f00ffffff0f02080f22000f0f20afaaaaffffff5ff6f45ff31f0f02509f9b",
  "9bff666fff7f7ffffaag15/222aff222eff222affffffff222aff222aff2f2aff222affafaefffffffff22",
  "fff226affaaaa1f12001f1f0f1ff2001f6241ffffff1f02089faa8d1f0200ffffff5f464c1f22001f0f203",
  "f22229f9b9f1f02f05ff20f1f02409f8a8aff0380ff1f8ffff280g14/029aff23a6ff46c5g10/88ff228ff",
  "fffa1fff2a2ff8a8cff12f0fff29fff02c0ff8a8ag112/236fffffefffaf6fff62g10/2a7fff266fff22ff",
  "ffff6fff2a6fff226fff226fff22efffae7ffff36fff3fffff7ffffffa3f33f33f3fff3ff3f33f73ffffff",
  "ff3f33fb3f33f77f77f7ffffffff33fbffbbfb3f3ff33ff3f3bfbbff7f77ff7ff3ff3f33f3bfbbfb9f8a88",
  "0f1f0f8ffa88ff6240ffffff1f13191f220f0f0200ffffff0f02081f33110f0f202f222f8f8a8c5f46f54f",
  "f2ff0f035fafaaaa3f222a6f7f6f2fff2a2ff26affffff2f22fa3f333f6f666eg12/2f22fa2f2f2a6f666e",
  "bfaaae3f23ff6ff22f2f226aafabaf1ff3110fff0ffff200fff240ffffff0ff2081ff2040ff201ffffff8f",
  "fa882ff2221fff312ff22f8ffafcffffff4ff20f0ff240afffaa5f02004f1f0f4ff2004f6644ffffff4f02",
  "0f5f22144f0200ffffff4f464c4f220f4f0f2f6f2222cf8a8cff13f1fff2ff4f0f40cf8a8a1f0f0f8f9f8f",
  "8ffa88ff7250ffffff1ff3191f22040f020g19/0fff20afaaaacfcecc1f02f04ff20f0f1240ff8a8a1f1f0",
  "50f1f0fffff040f6f44ffffff1fff1dffffffff0f04ffffff0fff0c0f2f040f0f24ffffff8fff8c1ffff44",
  "fff0f1f1f579f8f8f1f12000f1f0f0ff2002f6262g18/0f0200ffffff0f02084f66f40f0f202f2222ff9b9",
  "d3f22ff4ff20fffffff9ffb9b5f464f5f5f5f4ff64f4f7f4fffffff6f666fdfeecf4f46ffffffffcfcedf4",
  "f664fffffff6f666fcffecf5f46ffffffffcfcecfffcecf1f0f100f1fff5fff540fff50ffffff0f0f1f1f2",
  "f14ff0f10g12/0f2f114f4f74ffffffcfcfde1f0ff0ffff1f1f0f50ff8f9a1f12004f5f4f0ff2000f62f0f",
  "fffff8f9a981f22041f0200ffffff0f02086f66f69f8fa82f2222cfcecc1f02f04ff20f0f0240afaaaa1f0",
  "328ff9faf4ff76c0f7368ffffff2f232a1f232c0f032affffff4f4f6c0f23280f0f282f232a8f8baffffff",
  "f7ff33f1f03788f8baa1f02801fff8f4ff6c40f62c1ffffff0f028f1f2f844f46c4ffffffff02881f32800",
  "f1fa26f66e69f8a8c1f0ff04ff28f0f02c0ff9a8a1f02000f1f0f0ff2000ff240ffffff0f0208g18/2f222",
  "a0f22101f1f312ff2328f8a9fff02f0fff2ff0f12408f9a8a5f82005f9f1f4ff3105ff351ffffff6ff23a5",
  "fa2044f8200ffffff6fa22a4fe6f4ffffff6fa222cf8a8e5f82f0ffffff4f8240cf8a9ffff319ffff0ffff",
  "319fff248fffffffff208fffa8cfffedcfffffffff208fff208ffff39fff22afffa8cfff3f9fff20ffff24",
  "8fffa8b5ff7f44f7f4fcffecc4f67f5ffffff4f664d5f6644cfeeccffffffff775d4f66444f6f646ff666f",
  "fffff5f66f45ff75fcfeeccdfffdf1f133f0f1f3ffff22f0f626fffffff0f022f1f222fafbaafffffff0f0",
  "22f1f333f8f8fbfff2f3f8f8aaf1f02ff4fff2f0f0f6f8f8aag109/1f1b119f9f8f1ffa001f6f40ffffff1",
  "f0b08g18/9f8a881f2a009f8faf3f2a22ff9b8c1f0bf0ffffff5f4e5fbfbaaa9f1f008f1f0f8ffff08fff4",
  "0ffffff8f0f089f2ff4af2f22g12/cf6f448f1f20afafaa8f8f8c9ffff0dfff1f8fff408f8f8f"]

/-- Packed bitset 46 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask46 : Nat := sunMask% [
  "g222/1fff5f5ffb1b9fff59ffffff5ff7ff3ff33g17/59g12/7g11/5ffffdg12/bfff9fffbf6baf5f6f5ff",
  "bfbff7779ffffff7f3ffb9g17/effefdffffff4fef6dg12/5ffffd5ff77fcff37dfffbfbfff7ffff7fffff",
  "fbg16/22ffffb3g17/ag10/6fffff7g18/6ffff2ffffffbg112/afebff3f9g21/5fffff77bg17/99g15/eg",
  "10/9ffdfff6ffff26c9fffffbg112/afefffffffffbf7fff7g13/7fff7g13/efffbfffffff7fff6g23/3g1",
  "24/bbbffff1fffff9bg14/dfffffffdg16/b19ffffffff7f7dg14/dffdfffffffffb7ffffbbbffe66fff7f",
  "6f7fffbffff77fffffffef62ff3f73bg25/7f7f7f7f7fffffffff3feg15/bffbbfffffff4fffffffffdg13",
  "/dff7ff5g29/5fffff7g17/5fffefeffeefffffffffbbef5f9f4f5fff1bg12/5f3effff3bg14/cffeddg33",
  "/effcf1f49ffff9g16/bdbfff759ffffff5ff3f9ffbbg26/cfff6fffeeffffffffdfffff6ff66fcff2f9ff",
  "ffffffbf3fcfdfdfffff3fff7f7dffffffdffffdg18/efff3fffffffdf5f7dg12/dffffdcfff9fdf9f5fff",
  "ff9fffff7f4fff5g43/4ffeddg51/66fff5f5fffffdfff7f7g35/dg15/eeg22/cfcfffffffffbf3f3fbfff",
  "7fff7f3fff7bffffff6f3fffff3f7g25/efff7g13/3fbfffffff3g19/4fff4f5fff1bg12/dffbfb1ff31g1",
  "3/0ffffbg12/7ffeffffffff5fffff4ff74fffffffbffbfbffa3g28/abfbffbbg19/dg33/7fffff7fffffb",
  "ffffbaff1g11/1f7g15/9fbg18/effffffff4fffff7feeg14/4fffffcfcg19/efffffffbff7fbffffffff2",
  "6g20/3fff7bffffff7f7f7ffffeg17/6ffff76efbffbbbffbaebg10/dfdfffd9g14/bbg17/ag26/df8ffdf",
  "fffffcf8ec9dffbdg115/7fff7g12/dffffffffeefdg22/7dg12/7ffeg13/d7ff77fffeeedg12/8g11/9g1",
  "7/9g17/8g11/eg17/9fffffdfffff9g131/7fffff7f7fffffffff7g23/dffedfffffffdfefef7f6g21/dfe",
  "edg13/8f9f1fdg17/cfffff9g29/df5g31/cfbfffbf"]

/-- Packed bitset 47 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask47 : Nat := sunMask% [
  "g222/5fffdf5ffb1fdfff7dg34/5dg24/5ffffdg16/9fffff7bbf5fff7ffbffff7f79ffffffff7g26/dg10",
  "/7dg12/5g11/dfff7ffffbfbg32/2g41/7g18/6ffff2g119/affbff3f9g21/dg25/99g15/eg10/dffdfff6",
  "ffff2ffbfffffbg114/efffffffffbf7g39/bg11/7g23/3g231/e77fffffff7fffbffff77fffffffff6g35",
  "/7f7g13/3feg15/bffbffffffffcg26/7g38/7g17/dfffffeg13/bbffffffff7g19/3g65/3f7g28/77dfff",
  "ffffff3f9g34/7g13/dg27/7fffdfdfffff3fff7f7g35/3g11/7dg17/dffffbfff9f5fffff9fffff7f5fff",
  "dg43/7fffdg52/77fff7fdfffffdfffff7g35/dg53/3f3fffff7fff7f3fff7g43/efff7g13/7g29/7fffff",
  "7g41/7g17/7ffeffffffff7fffffffff7g16/3g55/dg33/7g11/bffffbaff3g11/bf7g51/7feeg20/efeg4",
  "1/6eg34/7ffffffeg17/6ffff7g12/bg19/dg60/dffffdffffffefffffdg119/7g25/eg25/7g13/7g21/7f",
  "ffeg237/7fffff7f7g47/efff7f7g21/dfeg117/"]

/-- Packed bitset 48 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask48 : Nat := sunMask% [
  "g228/dfff1bdffffdffffffdg27/79g24/5ffffdg16/dg21/7ffdffffffff7g26/dg11/dg17/dffff7ffff",
  "f7dg254/7g26/9g26/9ffdffffffffe7fdg346/9bg14/dg24/b39g11/dg14/dffdfffffffffbg38/ef6g33",
  "/7f7g15/3g53/dg35/dg23/5fffefeffeeg23/3bg12/7f3g65/bffbg29/dfffffffffbfbg39/effffffffd",
  "g11/cffaf9g26/7g45/dg23/efffffdfbg137/7g77/dfeg23/7g13/6f3g51/7fffffffff3g67/5g17/7g11",
  "/dfffff4g50/bfbg23/dg39/7g26/5f7g51/7feeg14/5fffffcfcg41/2g21/3fff7bffffff7ffffffffeg1",
  "7/effff76g24/dfdffffdg33/bg26/dfdffdg11/bdfffdg132/dffffffffeffdg22/7dg12/7ffeg14/7fff",
  "ffffeeedg60/bg41/bg139/7g53/7g23/eg39/cg35/df5g31/efffffff"]

/-- Packed bitset 49 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask49 : Nat := sunMask% [
  "g228/dffb1fdfff5dffffffdg27/5dg24/5ffffdg16/dg33/7g26/dffffffffeffdg17/dffff7fffff7g25",
  "5/5g26/9g26/dffdffffffff6ffdg130/bf7g39/bg35/3g261/6g35/7g15/3g53/dg59/dfffffeg23/dg17",
  "/5f3g21/dfffddg33/effcf7f7dffffdg23/5dg11/bg48/dfffffffff7g33/7g14/dg30/dffffdg12/dfff",
  "fdcfffffdfbg133/dfffff7g35/dg16/eg48/7g13/6f3g51/7fffffffff3g25/dg41/1ffffbg12/7g17/dg",
  "49/affbg23/dg66/5f7g51/7feeg14/efffffcfcg41/6g21/7fff7g16/eg17/effff7g25/dfdfffddg60/d",
  "fdffdffffffefefffdfffdg132/dffffffffeffdg22/7dg12/7g25/effdg24/dg35/9g29/9fffffdfffff9",
  "g139/7g37/dfffffffffefffff7g23/eg39/dg35/df5g39/"]

/-- Packed bitset 50 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask50 : Nat := sunMask% [
  "g222/1fff5f5fff1bfffffdffffffdfffffbfffbg17/59g24/5ffffdg16/dfffffffff5f7f7fffffff77fd",
  "ffffff7f7fffdg17/effffdffffffcfef7dg12/5g11/cff77g231/3g23/5fffff77g19/9g15/eg10/9ffdf",
  "ffeffff26fbg120/efffffffffbf7g17/7g17/efffbg11/7g23/3g137/9bg22/dg29/7dg17/dg10/7g15/7",
  "f7f7fffbffff7g10/6fffff7bbg27/7f7fff7fffffffff3g29/cfffffffffdg13/dff7g56/dfffffeffeg2",
  "0/7ffffbg12/7f3fffff3bg58/3f7bg22/dffff7f9ffffff5ff3f9ffbbg30/7g25/dff3g16/dfdfffff3ff",
  "f7g37/3fffffffff5g25/bfff9f5fffffdfffffff5g111/5g47/dg15/eg23/efdg13/3fbfff7fff7f3g11/",
  "7f3fffff3g31/7g13/3fbfffffff7g19/4fff5f5fff5g13/dfffffdfffdg13/4g17/7ffeffffffff5fffff",
  "cfff7g72/dg39/7g14/5g13/7g15/dfbg33/7feeg14/dfffffcfcg41/eeg20/7fff7fffffffff7ffffffeg",
  "17/effff76g26/dffffdg60/dffffdffffffdffff9dg145/eg25/7g13/7g25/eg75/eg161/7fffff7f7fff",
  "ffffff7g23/dfffdfffffffdfefff7f7g21/dfeedg13/bfbf3g25/bg71/"]

/-- Packed bitset 51 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask51 : Nat := sunMask% [
  "g30/1f8ffffff2ff7fb6ffffffff5fffffbffbffffffff7fefffbfafffffc6fffffeff3ff2g26/effeffff",
  "ffff3f3ffffff23faf232fffffffff7f3b7f676fffffffef6ffffffbffbf26fb6fffaf6ffffbg28/ddg11/",
  "dg10/7g12/9fffbbdg16/9dfff7fdfffffffffbfbg242/effdffffff3f0ffcfffffd3f2ffeffffffff5fff",
  "3f3ffdffffffffefffbfdfffbf2ffc7fffff3g365/3ffffffffbff7ff7g11/3g14/7fffffbffbff7ff7g52",
  "/dffdffff4fefeeeeffffffdfdfdddf777dffffffef6effdfdfdddf4ffdffffffcg41/affffeffff3f6ffe",
  "6eg27/efebffefeffffff6ffeef6ffffeg27/eceffffffcffffdfff6cc6ff6eg11/dg31/4ffecf4ff6fcg2",
  "4/efeffeffffff7f3ffffff3bf6f66feg12/6f23ag31/effffbg27/edcffffff5ffffdffffff6f6eg29/ef",
  "eefeeff5f3bf9ffffffcffaf8g24/efeffeffffff5ffffdffffffffefffffffffdffffdcf6ffcg12/effff",
  "e5ffffdffffff5g53/effeeeg14/77feg18/7f6fff6g39/efffffffffeffffffeffff66g10/dfffff676ff",
  "fffffffefffffffefff46g38/effffeffffff3f2fffffff7fff6ffeg12/efbfbbg17/e3f2ffaffffbf3fff",
  "fbg46/7f3ffa7fffffff7fffff7g11/6ffefefffffebffefe6ffeffaffag38/3f2ffeffffffaf236efffff",
  "fdfdffd0f2768g12/8fcfefffffff7ffffffff7f9g36/2fefffffffffef6g11/57ff1f37ffffffff6f6eff",
  "9ffaffff8ffffffeff4g32/eceffffffff0g30/b3g10/efeffaaffff13f9fffefffff2fcg24/dfffddg15/",
  "efeefbaeefffffffffbbfcffffcg14/9a8edfdbffffffffdffbf9g137/dffffffff6ffdfffecefffefefff",
  "fffff775dff677cfffffffffefeffffffff6efcfffffffffefeg24/cfefefffffff0f8fffffff2fefbfaff",
  "fffff9fdf3fffbf3g13/8fafffffcfff7fffaf0g139/effdffffffff8ffdg20/dbfdffaba9ffffffff7fff",
  "ff9badff4bf9fffffffffeg26/cfffccffffff8f3ffdffffffafafbeg12/cfffecffffffefefffbfffacff",
  "fffcdfffdf9ffffcffffff"]

/-- Packed bitset 52 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask52 : Nat := sunMask% [
  "g238/ddg35/9fffffdg16/ddfff7g808/dffdffffcg13/dfdfdddffffdfffffffffeffdfdfddffefffffff",
  "ffeg41/afffffffffbg34/effbg17/eg33/dfffffffdffffdg54/4fffcf6ffefeg36/7f3ffffffbg20/eg3",
  "5/effffbg29/dg11/dg39/efeeg17/effaf8g36/5g29/cg17/efffff7g11/7g76/eg98/dfffffffeg17/eg",
  "55/7f3fffffff7g42/e3fbffaffffbg53/7g36/eg12/effeg49/eg18/dffffddffffdg12/dg11/7fffffff",
  "f7f9g62/dfffdg11/7f6g11/afffffffff6g43/0g42/effffeafffff3fbfffefffff2fcg24/dfffddg15/e",
  "g17/bbfcffffcg14/9e8efffbg11/bfbg137/dffffffff6ffdfffeeg15/7f7dfffffcfffffffffefeg21/e",
  "feg278/dbffffffefffffffff7fffffdfeg16/eg26/dfffdfffffff8f3g27/cfffefffffffffefffffffeg",
  "25/"]

/-- Packed bitset 53 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask53 : Nat := sunMask% [
  "g30/9f9g21/dfffffbg17/bfbg66/b3fbffb3g34/bffbfbfffffffbg367/bfbfffffffffbg17/bfbg15/bf",
  "dfffbg377/bg47/bg167/bfffffffff7fffff7g201/bffffff7g22/b3g66/dg12/dg50/bffbg11/dg36/df",
  "fffdg18/dffffdg111/7g89/7g10/dg91/7g43/bfffffffffbg53/7fbffbg92/bfbfffffffffbffbffffff",
  "ffdfdffd9fbffdg12/bfdg83/dfff9fb7g76/9g30/bg17/bffffbbfbg590/9ffdg20/dffdffbbfdg14/dff",
  "dfffbfbg36/dffffdffffff9fbffdg24/dffffdg35/dffffff"]

/-- Packed bitset 54 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask54 : Nat := sunMask% [
  "g138/bfbffffff33fbff37g11/7ffff7g17/bffbfbffbffffbg35/ddg11/dg23/9fffffdg16/ddg272/9ff",
  "fffffffbg35/bfdfffbfbg485/dffdg22/dddff7fdg14/dfddg54/bfffffffffbfffff7g83/dfffffffdff",
  "ffdfff7ddfff7g53/7fdg38/bg98/dg63/bfbg11/dg36/dg23/dg116/7g89/7g94/bfffffff7g43/bfbffb",
  "ffffbg53/7fbffbg92/bfbfffffffffbffbffffffffdffffddffffdg12/9g89/dg79/9g48/bfffffbg259/",
  "dg11/dg22/7dg344/9bbffffbg38/dffffdffffff9fbffdg24/dffffdg17/dg17/dffffff"]

/-- Packed bitset 55 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask55 : Nat := sunMask% [
  "g30/3fbffffff3ff7ff7ffffffff7fffffbffbffffffff7fffffbfbg1137/bg11/7g35/bg17/7g41/dffff",
  "dffffff7ff7g44/5fffdf7ffffdg36/7fbffffffbbg21/bbbg73/5ffffdffffff7g58/dg36/dg65/7g74/7",
  "g20/7fffff7g73/dffffff7g74/3fbg51/3fbfffffffbf7g53/bffbg38/bg53/7g14/3ffffffffdffffddg",
  "29/7g47/bg25/dg21/9ffbg14/7g43/9g30/bg17/bffff9bfbg291/7fdfff7g25/dg36/dg11/5f9fffffff",
  "bfffffbfffffffdfdfffffffbg13/dfbg13/bf7g175/dfffffbbbg15/dg45/dfffddffffff9fbffdffffff",
  "bfffbg13/dffffdg35/dffffff"]

/-- Packed bitset 56 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask56 : Nat := sunMask% [
  "g110/b222g15/777ffffffbfbffbg27/76fffffffffeffeffbbffffa2faefffafeffffag18/9ff313df775",
  "5ffffff9f3f39g20/3f59dfffddffffffff7ff7dfffdffff7g14/dfffdg17/75ff7f75ffffffff7f6eg23/",
  "dffff65ffdffcffeg14/effffffff4ff4g117/eeg18/dffffffffdffdg23/dffefeefffffeffefffffdfff",
  "ffeffefffecg11/dg436/bbbffffff9fff9bg12/9fdf39g18/9f3b19dfffd5fffff7ffffff9f9bbdffffff",
  "dffffffffbg10/eeffffffffbg17/af6ffag32/7g11/eefebfffffefffefefeeg23/7f7ffffdfffffffdg5",
  "9/dfffaffffefaffffffffabeg11/19g12/cf2f2g25/cf6f4g31/cfeff8ffffdg21/7f75g10/3bg35/6fff",
  "efecffffcffbbfbeffeafcf5af0ffffffff7g14/dff7ff7ffffffdffffdg24/cf6ff5g12/effffdffffffe",
  "fffffdg14/6fafffffffff7f9g38/7ffbff77fcfffffcg21/eag11/dfff766g10/7dfff7f5g11/eg23/dff",
  "f7f4g10/effffffcg15/dfffffffdfff2f3g11/77fffff7ffffffef2g45/effffeffaffeffffbg31/dff7f",
  "5g30/9ffffdfff7f6fffffcfffff6dfffcdffffffdffeg17/3fbfffffffff7fdg14/affag23/dfff7fcff7",
  "g11/ag18/7fbffffffffbbg14/df7g35/bfffdf7g11/6g21/cf4g13/66g15/7f7ffffffbf0f2g19/bf7f3b",
  "fffff7ffdff7fffeffffcafffff3fafffeffbf52f4ffffffffaaafffffffdffb9fdfffdg33/bbbfcg19/8e",
  "8ffffbffffffffefeaffdfffdg121/dffffddff7f5ffffffdf6f6dg20/7f7dff676cfffffffffef6g12/df",
  "ffffffeefcdg224/bbg10/bbfff7g13/eg21/bbdfffefcfffdfffff7fffff9f9g15/ceg12/ag13/dfffdff",
  "fffff8f2f6g25/cfffcfff5fffffefffefefefffffffdfffdg13/"]

/-- Packed bitset 57 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask57 : Nat := sunMask% [
  "g234/dfffddffffffdffffdg22/ddg46/dg33/7g26/dg14/eg26/dg792/ef6g35/7g69/dg59/dg33/ddg12",
  "/df7g63/cffffdffffdg24/dg51/eg52/7g14/dg60/dg67/7g71/7g37/dg16/eg30/dg31/ef7g93/dg35/d",
  "g35/dg76/dg66/df7g53/6g21/cg32/7g10/6g23/7g11/dffffffeg17/efffffffdg22/dfdfffdg73/efff",
  "ffdfffdg126/dfffffdffffffffeffdg23/dg15/eg25/dg280/dg15/7g63/df7g35/5g39/"]

/-- Packed bitset 58 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask58 : Nat := sunMask% [
  "g138/bfbffbg38/efffffbbffffbffbefffafeffffbg28/ddg35/9g22/dffff7g18/dg33/7ffeg38/eg14/",
  "eg11/6g146/dg41/efffffdg491/dg21/dfffdg19/dfdg57/af7ffag47/eg10/efeg33/dfffffffdg59/df",
  "ffeffffffeg36/df3g63/cffff9ffffdg24/dg11/bg39/efecffffffffbfbffffffcffaf4g41/dg42/eg17",
  "/dg67/7g73/dg35/dg16/effffffcg23/dg31/ef2g45/effffeffbffeffffbg106/eg46/bffeg23/dg20/a",
  "g101/eg21/eg41/bf0g42/effffebfffff3fffffefffffefcg24/dfffdg35/bg21/9f8g19/dfffdg141/6g",
  "23/7f7g16/efeg21/efeg278/bbg16/7fffff9fbg16/eg26/dfffdfffffff9f3g57/dfffdg13/"]

/-- Packed bitset 59 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask59 : Nat := sunMask% [
  "g198/efffffeg26/7ffdfffddffffffdg25/7fddg14/7g27/dfffdg35/eg24/dffffffffdfffffeg26/dg7",
  "92/eg92/7g14/dg59/dg33/ddg12/cg65/dffffdffffdg24/dg51/eg23/eg43/dg60/dg26/7fdg38/7g14/",
  "dg21/eg72/dg16/eg30/dg31/eg244/dg66/dg55/6g21/eg45/eg33/dffffffeg17/efffffeg20/dfffdfd",
  "fffdg73/efffffdfffdg143/eg40/eg23/eg282/dg15/7g24/eg38/dg59/dg17/"]

/-- Packed bitset 60 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask60 : Nat := sunMask% [
  "g238/ddg11/dg22/59g27/7g18/dg24/dffffffff7g26/dg14/eg26/dg686/dff9g18/9ffb19g39/bg38/a",
  "f7g105/dg59/dfffeffffeg38/df3g63/cffff9ffffdg24/dg11/bg39/eg11/bfbffffffcffaf9g36/dg59",
  "/efffffdg67/7g49/dg59/dg47/dg31/ef3g53/bfffffffbg67/bg38/eg46/affbg23/dffffffff7g30/7f",
  "bg80/6g21/cg41/bf2g21/bf7f3bg15/eg11/3fbfffefffff2fdg24/dfffdg34/bg29/bg11/bffdfffdg13",
  "2/dffffffff6ffdg20/7f7dg15/eg23/eg298/7g24/eg26/dfffdfffffff9f3g35/7g39/"]

/-- Packed bitset 61 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask61 : Nat := sunMask% [
  "ffffffffbg11/efffffffff3fb3ff7fe3ff7ff3ffffffff7fffffbfffff7fffff3febffbfaffffff3ff7g1",
  "43/3ffff9ffffff5ff7ffffffff3ff39fffffff3ffff99fffbfffffff3ffbfbdfffdd5ff7fdfffffffffbd",
  "bdfffdg333/bg23/3ffaff63ffff66g13/9g15/afaff8afcff92f8fffeffffc6fcfffefeg330/bg23/bf93",
  "f9dfefcg13/8f32f89fffbd8f4fecaffaff8f8b8fdfc6fdffffff8ffbdg13/ef7feg19/2f63ffff7bbf6f6",
  "eeg19/afefefff6effbfefff3g11/ef6fefefefefffffff6fffeg10/efeffffff4ff7fd5fffff4ff6cg19/",
  "dffffdffffffeffffcffffff4fffcfeffeeeefffeeffffff7fbfffffffff6f7ffeffffff7f3fffff7bbg13",
  "/effefeefffafffffff7f7bfbefffeefffffffffeffefafeaefeeeeffffffafbg12/7f9ffffff1ffbf9fff",
  "fff4f46g20/2ffffcafeafecffefcg12/8f52f8ffcefeffffff2f7fffffffff8f6ffeffffff9g13/8ffeff",
  "ffff2ffffecffffe4f4ffeffffffaffffe1fffff7fffff9f1fffdfcfffffffff6g35/effeceg12/cffffc4",
  "fefeeg10/df7fe6ff4g11/dfffdg31/6fe7ffdffedfcfcfffffffffeffeffefffefffffffffefffcfffcfd",
  "fe6ffffffffcfcecfffdfffffffff3fbfffffffffag11/2f1fffff7fbfff3fbg13/efffffeg17/3f9fffff",
  "ffdfbf5fdg13/ef7fefffffffcffefeffffff8f9bfadfeecf9f0aceffffff8f36f8effffe9f8fecaf6efac",
  "fcecc9f86f8cffecf8f9accefeeeeg18/5ff7f9ffffff6ff7fefffffffff3feffffff4ffffcdfffff4ffff",
  "f6ffffacffbffffffff7fffffdff7fadffffeffffff7fffbfffffff8feefbffffff0fcbff1f6f8f4f6ecef",
  "fffffff7afaffffee4f1fee6feefe9fca8e1f8ffa5fffbfcfefcaffdfdfffffffbf3fafffffffbffefafff",
  "fffbfabg20/3f32faffffffff7fffbffafaffaabfffa2fafffeffff32feffffeeg18/5ff7fdg12/5fe2ff6",
  "fb2ceffffff7fb3ffcffffcffffffffeffaffbbbf5f8af8ffffffdf93d9cfcedg11/eg10/6fafffffffff7",
  "f8fffbdfffffdefffffffff2fcffffeefffffdfffafafffaccfff3fdfffecffff7ddfffeg20/efeffdffff",
  "ff6f6fff5f66efcfeeceffffffff77fdefffecffffffeffefeffffff5fe6fc5fffffcfeeccdfffdfffffff",
  "6g11/6g11/6fffff7g17/eg11/eg11/eg11/6fffffeg127/bfafffffff7f6fffffffff5ffbg20/dfbaffdf",
  "ffafdfafff7f7fffffdfeg13/df4efffffeg10/3fbg19/af3fffbfffffafafag13/efffefbf1fffafefffb",
  "fafag13/afffcfefefef"]

/-- Packed bitset 62 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask62 : Nat := sunMask% [
  "g680/7fffff77g19/9g15/effffcffdffdefdfffeffffc6fdg363/bffffffcg30/dg10/affffefdfffffff",
  "ffbdg13/efffeg19/bffffffffbg34/eeffbfefff3g29/6fffeg19/5ff7g44/eg11/cfffcfeffeeg13/7g1",
  "1/7f7fffffffff7f7fffff7g62/bg27/7fdffffff5ffffdg30/effffffffeffcffefdg12/cffefdg26/7g4",
  "7/5g29/dg15/7g75/dg19/dfffdg31/7ff7ffdg17/effeg20/cfffcg13/cfffcg13/3g11/bg11/7f5fffff",
  "7fbg43/3fdg31/eg29/cg16/eg17/efffffecg11/cfffffcg25/5ff7f9g35/dg39/7ffdg11/7g29/9feg18",
  "/efbffffffcfffff7feeff9fdbff1fefffdfffffcfeg19/efffffffbffffbffffffbg23/3ffffbffffffff",
  "7fffbffaffffeafffffbfffffeffff76g26/7ffffdg30/7g29/7ffffdg11/9g137/dffffff7f7fffffeg20",
  "/dg24/7ffffdffffffffeffdg12/6g11/7g11/7g23/eg11/eg11/eg17/eg139/7g36/eg10/efffff7fffff",
  "dg17/ceg18/bg19/bg41/bfeg25/cfffffff"]

/-- Packed bitset 63 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask63 : Nat := sunMask% [
  "g36/7fe3fffff7ffffffff7fffffbg11/7fefffbfeffffff7g619/9g20/dffdfffff9g380/efeg13/bf7ff",
  "bbfffbg10/effbfffbfffeg96/effbg50/efeg12/5g53/5fffcg31/7f7ffeg14/7bbg16/efeffffag28/eg",
  "56/7f6g81/df6g23/efffffffff7fffffdffffeg17/effffff7g62/eeeg12/dffffcg18/7fefff7g53/dff",
  "eg24/efffffffffefffdfffeg63/7fbfff7fbg37/3g44/efeg14/efffbf6eg10/7ffeg14/6effffeefebfe",
  "efefffeg35/7fdg21/7ffffffffdffffddg29/7g53/3f6fff7f6eg11/bg14/7fffff9ffaffffcg42/efeg5",
  "1/effffeafffff3fbfffeg32/dffffdg21/eeeg12/dffffcg16/bfdfdg152/dg14/eeeffffffeffffffff7",
  "7fdffffeefffffffffeg10/eefeg254/6g36/effffffafffffffff7fffffdfeg67/bfefbg17/efffffffff",
  "efffffefeg25/"]

/-- Packed bitset 64 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask64 : Nat := sunMask% [
  "g239/dg35/9g22/ddfff7fdg377/eg23/9g17/eff9ffcfffffcffffffffcffcg362/dfffffffdg18/9g20/",
  "9f9fffdffdg48/ag47/bg59/5g59/4fffcfeffefeg24/7f7fffffffff7f3ffffffbg58/bffbg29/dffffff",
  "5ffbf9g39/efeeffeg14/cf5af8g26/7fffffffffdg47/effffe7g11/dfbg99/6g99/cg55/7f3g51/3fbg5",
  "1/affbfefffeeg36/eefffeffffefeeffeg49/eg23/dg30/7fffffdff7fbg42/dg20/bg14/7feeff9ffbff",
  "ffafff5fffffcfeg39/bfag21/3ffffbg15/effffaafffff3fefffeffff32feg24/dffffdg15/eg17/bg22",
  "/bbffdfdbfdffffffdf9ff9g137/dffffff7f6fffdffeeg18/dg15/efeffffff5ffffd7fffffffeefeg24/",
  "7g11/6fffff7g41/eg11/7fffffeg139/7g53/7fffffdfeg15/ceg38/af3g41/efffffefeg25/"]

/-- Packed bitset 65 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask65 : Nat := sunMask% [
  "g20/eg17/eg648/7g19/9g15/afbffdffdfff2f9fffeg344/bg33/eg19/bfffbg13/afffafffe7g26/eg59",
  "/effffffffeffbg35/efffeg10/efeg54/effffcffffffcfffdg51/7g25/bfffffffff7bfbg36/eg35/cf5",
  "g21/effffeffeffeeffffcg32/7g11/6g23/dg20/efffffeg11/eg66/effffeg12/cffffcfffffeg14/e6f",
  "fdg53/dffeffcg11/effeffefffeg13/cfffeg31/bg31/7fbfff7g39/bg31/7feg27/eecfff5ffeg11/eff",
  "fffeffdffeff6efeffceceffeffffffecg34/7f9g30/dffffddfffffeg10/bg40/bg25/9f6fcfcf7ffefff",
  "ffffffafbffffeeeg11/9fca8edfeffadfffbg19/bfffefffffffbffefag30/bffffag12/bffafaffeafff",
  "ff2fafffeg37/dg36/effffeg21/eg30/eg10/6fag33/6feffffeefffffffffafafffbeefff3fffffeeg36",
  "/dg12/dg10/efffffffff7ffefffeg19/dfeg257/6g36/eg16/7fffffdg35/7fbg31/ag17/efffefffffff",
  "bfefffbfffbg25/"]

/-- Packed bitset 66 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask66 : Nat := sunMask% [
  "fff1f0ff4000ffffffff4420f14f80fffffff04602f05080f05080f04004f04480f4f444f1f135ffd9f9f2",
  "4ff0f1400ff9d9d9f6f4c6fff1fff1c0fffffffff144fff04g10/2fefff262fff040fff040fffccffff44c",
  "fff0f0fffdfcfff66fffff42fffaeafff040fffff7f7ff66f6ffffffff4ce4ffcffcg14/c4c4ff44c4ff64",
  "c4ff64c6ffc4c4fff4c4fffcecff4ff4ffffffffccccff44c6fff5f8ff5008ffffffff566cff4f08g16/88",
  "ff40cbff623aff66fcff4f4cffff1cffc8aaff4ff9ff410fffc8c8ff400af1f7f1g13/15d31f15f51fffff",
  "ff15713f1f593f15591f55d11f15511f5d555f9fd9dfbfdb9fffffff3773ff9fdf9ffd513feffffffff5cf",
  "ffffff7ff66fefffcfffffff6ff46f6ffccffffc4f6ff44f6ff44f6ff44f6ff44feffecf6fff5ffff5ffff",
  "fcffffff7f8f1f0f94000fffffff15f3ff04f00ffffffff4603f040a0f1f0c0f0f000f04400fcccccf0f00",
  "4fffffff35ff1f36f2ff9d9d9f24003f5f5fff7555ffffffff55d7ff55f7ffffffff557ffff55dff555dff",
  "7777fffdddff57f5ff5f55ffdddfff75ffff777fffddddff5555ff1f1f0f14124fffffff9ccb8f14f00fff",
  "ffff54612f362a6f14080f1c080f16400f54644f1f08cf9dbf9f34ff0f1400ff9c8c8f14002g109/0fff0f",
  "5df11fffffff14f20ff4f00ffffffff4f42f8cf88f04f80f04f10f44f4cf44ff4f1ff15f8cfaff24ff0fff",
  "ffffeffccf04f02f8f9f8f1f0f0fffffff14420f8cf88ffffffff6703fffffff15f95f040f2fffffffcccc",
  "cf0ff04faeaaaf24ff0f1400fffc8ccf04102f0f1f0f9ca88fffffff14cf2f8ef88ffffffffc602f04080f",
  "15991f24002f15511f444f4f0f004f8c8a8f26ffff3623ffcccccf050f3f0f1f2f14180g13/24f84ffffff",
  "f44646f04082fffffff44000f266aff44444f0f004ffd9b9f24ff0f544fff9dfd9fffffffef7f6f544e4ff",
  "fffff555f5f4ffecfffffff66fc6fffffff444cff6e6e6f446cff666eef4f4c4fdccecf64ff4f55cfffcdc",
  "fcf644c6fbf3f3f362f2fffffffbeefaf26ffafffffff2f7f2faeafbf666f6f262fff266f2f666f6ffffff",
  "faeffafffffffb62ffffeafafaeafaf2f9f2f34028fffffff34421f26f00fffffff26622fa6aa2f260f0f2",
  "4000f244f0f64444f2f0fcfac8aaff4fffff711ffacac8f2f002f0f3f0f3f130g16/20fffffff0f626f0ff",
  "a0f1ffb1fff824f8f622fffffff2f224fcffaaf2fff0f1ff2ff9f8f8f1f173fffdfcf55084fffffff154a4",
  "f27fa6fffffff05786f2faa6f454c4f050c4f07484f456c4f0f084f8d8fcf75ff5fffffff8d8ccf15087f8",
  "f1f0f14000g13/04f00fffffff84f0af444c4f840a0fffffff04401f44f45f3f315f8c8f9ff4fffff400ff",
  "8c9c8f0412af0f9fff1f001fffffff1f425f3ff23fffffff0ff03fffffff0f0f1fff009f0f411fffffffaf",
  "627fafaebfffff1f1f00ffff8cdf1f003fffff4ff5f91ffffffffcfa8ff7fb1ffffffff4fc2ff4fa8ff4f8",
  "0ffefabff4f84ff4fc4ffff95ffcfa8ffcff0ff5f9fffcfd8ff4f82f2f3f2f1c108fffffff144a0f06f00f",
  "ffffff0460ff06080f8c989f1c002f6666ff4444cf9f88cfaeaaaf24ff2f1400ffccccef04022f2f7f2f37",
  "f2ffffffff36622faefaafffffff27e3fff77b3f266b2faeeaaf666a2f66f66f2f626fffffff37ff3f3662",
  "ffbfffbfaeeaaf1fff8f14008fffffff1f428f26f2afffffff0461aff4088f042f8f266aaf14508f6666ef",
  "2f14cf9c8a8f24ffcf1f00fffc9e8f2420af3f9f1f34800fffffff34c20f25f01fffffff37f13f64ce4f64",
  "fc5f24c02f26e2ff64c44fffffffec8e8fffffff3480ffac8f9f24802g109/0f9f5f1d1f5fffffff1c4f4f",
  "f4ff4fffffff04ef6f840f4f060f4fecdfcf175f5fff4f5f8f8fdf8ccfef2fff4f142fff8c8fcf0f0f6f8f",
  "1f0fdf108fffffff9f42ff8ff0ffffffff8ff02fffffff8f480fcf444faf62afcfcccf8f1a6fcfcacfbfff",
  "1f9ff0ffcf8f8f8ff02f9f9f8f1d111g13/1cf00fffffff1f602f9c8aaf1d080fffffff1c400f5e44cf9f8",
  "fcffd9a8fffffff3d00ffdcdccf3e2f3"]

/-- Packed bitset 67 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask67 : Nat := sunMask% [
  "fff1f0ff4000ffffffff4420f14f00fffffff04602f05080f05080f04000f04400f4f444f1f115ffd9b9f2",
  "4ff0f1400ff9d9d9f4f446fff1fff140fffffffff144fff04g10/2f6fff262fff040fff040fffccffff444",
  "fff0f0fffdfcfff26fffff40fffaeafff040fffff7f7ff66f6ffffffff44e4ffcffcg14/44c4ff44c4ff44",
  "c4ff44c4ff44c4fff4c4fffcecff4ff4ffffffffccccff44c6fff1f8ff5008ffffffff546cff4f08g16/88",
  "ff4089ff623aff44f8ff4f4cffff1cffc8aaff4ff9ff410fffc8c8ff400af1f5f1g13/15531f15f11fffff",
  "ff15713f1f591f15591f15511f15511f55555f9fd9df9fdb9fffffff3773ff9ddf9ff5513f6ffffffff54f",
  "ffffff7ff64fefffcfffffff6ff46f6ffc4ffffc4f6ff44f6ff44f6ff44f6ff44feffecf6fff5f7ff5ffff",
  "fcffffff7f0f1f0f14000fffffff15f3ff04f00ffffffff4603f04080f1f080f0f000f04400fcccccf0f00",
  "4fffffff35ff1f36f2ff9d9d9f04003f5f5fff5555ffffffff5557ff55f5ffffffff557ffff55dff555dff",
  "7777fffdddff55f5ff5f55ffdddfff75ffff777fffddddff5555ff1f1f0f14100fffffff9ccb8f14f00fff",
  "ffff14612f362a2f14080f14000f14400f54444f1f004f9d9f9f34ff0f1400ff9c8c8f14002g109/0fff0f",
  "15f11fffffff14f20ff4f00ffffffff4f02f8cf88f04f80f04f10f44f44f44ff4f1ff15f8cfaff24ff0fff",
  "ffffcffccf04f02f8f9f8f1f0f0fffffff14420f8cf88ffffffff4703fffffff15f91f040f0fffffffcccc",
  "cf0ff04faeaaaf24ff0f1400fffc8c8f04102f0f1f0f9c888fffffff144f0f8cf88ffffffff4602f04080f",
  "15191f04000f15511f444f4f0f004f8c8a8f24ffff3623ffcccccf050f3f0f1f0f14100g13/04f00ffffff",
  "f44646f04080fffffff04000f2662ff44444f0f004ffd9b9f24ff0f544fff9dfd9fffffff6f7f6f544c4ff",
  "fffff555f5f4ffc4fffffff44fc6fffffff444cff666e6f444cff666e6f4f4c4fdccecf64ff4f554fffcdc",
  "fcf444c6f3f3f3f362f2fffffffbeefaf26ff2fffffff2f7f2faeafbf666f6f262fff266f2f666f6ffffff",
  "faeffafffffff362ffffeafafaeafaf2f1f0f34000fffffff34421f24f00fffffff26622f262a2f240f0f2",
  "4000f244f0f64444f2f0f4fac8aaff4fffff511ffac8c8f2f002f0f1f0f1f130g16/20fffffff0f622f0ff",
  "a0f1ffb1fff020f0f420fffffff0f024f8ffaaf2fff0f1ff2ff9f8f8f1f133fff9fcf15084fffffff154a4",
  "f27fa6fffffff05786f2f2a6f454c4f05084f05484f454c4f0f084f8d8fcf75ff5fffffff8d8ccf15087f0",
  "f1f0f14000g13/04f00fffffff04f02f444c4f04080fffffff04401f44f45f1f115f8c8f9ff4fffff400ff",
  "8c9c8f04102f0f1fff1f001fffffff1f421f3ff23fffffff0ff03fffffff0f0f1fff001f0f411fffffff2f",
  "227fafaabfffff1f1f00ffff8c9f1f003fffff0ff5f91ffffffffcfa8ff5f91ffffffff4f82ff4f80ff4f8",
  "0ffefabff4f80ff4fc4ffff95ffcfa8ff4ff0ff5f9fffcfd8ff4f82f2f3f2f14100fffffff14420f04f00f",
  "ffffff0460ff04080f8c989f14000f6666ff44444f9f88cfaeaaaf24ff2f1400ffccccef04002f2f7f2f37",
  "f2ffffffff36622faefaafffffff2763fff77b3f266b2faeeaaf26622f66f66f2f626fffffff37ff3f3662",
  "ffbfffbfaeeaaf1fff8f14008fffffff1f428f26f2afffffff0461aff4088f040f8f2622af14508f6666ef",
  "0f10cf9c8a8f24ff8f1f00fffc9c8f0400af3f9f1f34800fffffff34c20f25f01fffffff35f13f64cc4f64",
  "fc5f24800f26e2ff64c44fffffffac8a8fffffff3480ffac8f9f24802g109/0f1f5f151f5fffffff144f4f",
  "f4ff4fffffff046f6f040f4f040f4fccdfcf155f5fff4f5f8f8fdf8c8fef2fff4f140fff8c8fcf0f0f6f8f",
  "1f0f9f100fffffff9f42ff8ff0ffffffff8ff02fffffff8f080fcf444faf622fcfcccf8f106f8f8a8fbfff",
  "1f9ff0ff8f8f8f8ff02f9f9f8f1d111g13/1cf00fffffff1f602f9c888f1d080fffffff1c400f5c444f9f8",
  "fcffd9a8fffffff1d00ffdcdccf3e2f3"]

/-- Packed bitset 68 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask68 : Nat := sunMask% [
  "g219/7ffff7g11/5dffffdg17/cfffff44g17/7fffff6g10/6g11/dffffff4fffff5f9fffcdeffffffff77",
  "fdg22/99fff3g16/eg17/6ffffff9bfffffdfff649af1fff3g13/55ff5f3dfd1fffffff9ff93ffff93f37g",
  "16/7g23/3ffbffdfff9fffffffefffffffffcfffffff7fff7fffffdfffffff7fff7fefffdg25/7fff6g11/",
  "5g19/cf3f6fffdd6fffffff9fffff3dfdfffffffff7797feefbff7f5dg20/2feb6fffffff37ff7f3ffbfff",
  "dfdffa5fb7g325/2g17/3fffffffffbg19/b7g16/7fffff3g11/3fffeg13/eeffeg20/ddffffdfdbffffff",
  "ff7f93fffffff35f9g15/eefffafff6fffffff66ff6fbg11/a4f9ffffff1ffdfddg11/bffffd9g14/df91f",
  "ffbg23/7b7g15/bbfffdfddffdff7f2fff3fffff7g31/2efbbg63/7f6ff6ef6fffffff557fdf7fffdfffff",
  "fff7ff7fffffffe46g15/7f7fff7f7f7g13/5fefffddffdfffffffff3f3ff6ff6g17/bfffffffff7f7ffff",
  "fbg20/eeg35/afaf3f9f2ffddfeffffffffd5fff3ffd1g13/aefbbf3e5g34/eg14/9faf192fafbfbfffdf5",
  "g17/5fffffffff7b7fefff5fbffbg20/bf3b7fffffffafff9fbffbffffff9fbf9f3ffffffff5cg10/ddg24",
  "/bfffdcdg33/7g11/dfffff7ffffffffeg31/d7fdff5ffd7ff64g16/effff7f7f7ffffffff6g10/ddfddff",
  "67fef5fdfffffdf5fffffffff5f7f7fff7fffffff5ffd7fffffff6f5g21/efff7g11/5f5fdg123/2fff2g1",
  "3/15ff1f3ffd1g13/0ffdffbdfdg14/7eg16/27ff2f3fffffddfdffffffff7fff7g34/bfffffb7ffeebg14",
  "/7eg16/77ff7ffffbfffffffffeebef1ffffffcdfffffffff9fdg15/1f7ffffeg22/7eefff2g11/2g17/af",
  "ag10/cddeffffffffddfffffffbfffffffbff9bffcg46/bf8bffbdffbfae89ag109/8g17/9g17/9fffff8g",
  "29/eg11/bfffff9g11/9fffff8f9f1g13/9fffffbg23/ag23/bf3g21/dfffdfffffag25/7g11/7f7fffbef",
  "fbf7g17/7f6fffbfefeg25/beefb"]

/-- Packed bitset 69 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask69 : Nat := sunMask% [
  "g267/4g17/7g16/6g18/4fffff5f9fffcdg35/99fffbg16/eg17/6ffffffbbfffffdffff4dff3fffbg19/3",
  "dff1fffffffbffb7ffffb3g43/3ffbffffff9fffffffeg27/dfffffff7fffffffffdg29/7g11/5g19/df3f",
  "fffffd7g13/7dg12/797ffffbffff7g24/b7g13/3ffffffdfdffbfff7g325/ag48/7g16/7g17/bg17/eg42",
  "/7fb7ffffffff5f9g24/7g13/bg125/3fffbfffff7g31/7fffbg68/7ef7g13/7fffdffffffff7ff7ffffff",
  "fff6g23/7f7g13/5fefffddg12/7fbff7ff7g17/bg11/7fffffbg68/ddg15/7g25/5g53/5f7fffbfbfffff",
  "7g17/5fffffffff7f7fffff5g28/b7g11/dffffbffffff9fff9f3ffffffff5g37/bg39/7g11/dg59/e6g16",
  "/effffff7g10/6g18/7fff5fffffffff5g13/7fff7fffffff5fff7g31/efff7g13/7g125/7g23/7g17/7g2",
  "3/7eg20/7f7g17/7g45/7fffeg15/7g21/7g15/efff5ffffffcdg27/df7g27/7eeg33/efeg10/dg31/bg50",
  "/bffbffbfffffeg353/7g11/7f7g27/7f7fffffeg27/bfeff"]

/-- Packed bitset 70 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask70 : Nat := sunMask% [
  "g370/9ffff7g41/9bfffffffff7ebg26/bffd1fffffffbffbfffff97fbg41/3ffbffffffbg153/7bfffffb",
  "ffff7g24/bg12/7ffffbg11/b7g373/bg23/bg11/3fffeg13/eeffeg40/bfffffffffdfdg15/eg22/bg11/",
  "acf9g29/d9g14/df95fffbg24/bg16/bbfffffffffdg160/ef6g21/7f7g15/5g55/7g65/bfeg28/d5g19/7",
  "f5g53/ddg40/7g33/bg11/eg17/bfdg48/bfffdfdg51/7g46/5ffd7fff4g16/effff7g12/eg17/67g31/7g",
  "19/6f5g37/5f7g167/3g23/7g17/2fffffbg56/bfffffb7fffebg14/7eg16/7g18/eebeg37/3f7g27/7eeg",
  "15/3g17/afag31/bfffffffbffbfffdg46/bfbbffbfffbffffdg152/dg59/dg53/ag23/bf3g31/eg39/7g2",
  "9/7g35/eff"]

/-- Packed bitset 71 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask71 : Nat := sunMask% [
  "g327/5g16/77g24/9ffff3g16/eg17/effffff9bfffffffff64dff1fff3g13/dfffdf3ffd1g10/bfffff93",
  "fbg41/3ffbffffffbfffffffeg17/7fffffffffdfffffff7fffffefffdg29/7g11/5g21/3f7g13/bfffff7",
  "g12/77bffeffbff7f7g21/afeb7g13/3g11/a7ff7g325/ag27/bg19/b7g34/bg17/eeg23/ddfffffffbfff",
  "fffff7f9ffffffff35f9g24/7g25/b5g26/bffffd9g46/b7g16/bg12/7f3g109/7f7g14/d7fdf7fffdffff",
  "ffff7g12/6g17/7fffff7f7g13/5g21/3g41/bg21/eg35/efbg20/d5fff7ffdg20/7f5g53/5d7fffbfbg23",
  "/5fffffffff7fffffff5g27/3g13/dg11/bfff9f3g46/bg57/7g46/7fff7ffeeg16/effffff7g10/eg17/6",
  "7fff5fdg17/5fff7fff7fffffff5g11/7f5g25/7g11/7f5fdg123/2fff3g13/bfffbf3fff3g13/2fffffbg",
  "17/7eg16/afff7f3g63/7fffeg15/7g37/efff3g17/bfdg17/7g27/7eeg15/bg17/afag39/bffbg50/bffb",
  "ffbfffffbff9g182/eg35/dfdf5g13/dg113/7g11/7f7fffbfffbf7g17/7f7fffbfeg27/beefb"]

/-- Packed bitset 72 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask72 : Nat := sunMask% [
  "g370/9ffff3g41/bbg10/6bg26/bdff1fffffffbffb3ffffb3fbg41/3ffbffffffbg35/dfffffff7ffffff",
  "fffdg41/5g64/bffff7g23/ebg12/7ffffbg12/7g373/bg35/bg17/eg44/b3g10/dg36/7fbg283/6g23/7g",
  "15/5g45/bg11/7fffffbg20/eg64/bg17/bffbbf3f5g34/eg14/bfaf7b7g39/7g12/bg20/bffbffffffffa",
  "fffffbffbffffffffbfdg48/bffffcdg98/7fff7fff6g16/eg17/eg18/7g31/7g19/6f5g37/5f7g149/bg1",
  "7/1ffdg20/7g17/bg62/bfffffb7fffebg14/7g37/ebg38/3f7g27/7eeg15/eg17/afag31/bfffffffbffb",
  "bg49/bfbbffbfffbfefeg147/bfffff9g41/bfffff9g11/9g53/bg23/bf3g71/7fffffffbg21/7fffffeg2",
  "9/eff"]

/-- Packed bitset 73 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask73 : Nat := sunMask% [
  "g20/4ff5g13/eeffffff7d5f5f5fffc54f4f776f6fef6g10/dffff6fffcfd64dffffffff6ffdg21/4g22/3",
  "fffff1f8fff76dfffddffff7fefffffffffdfcffffefffff6afffffffff54g259/bbffff9fffffbffffff7",
  "ffdfbdg16/b9ffffffff7fbfffffffffdfdg237/dg23/5ffff5fffff77g10/7g11/ddg10/77g37/bg16/eb",
  "ffff3fff5f0aff5f4eff5f5bffffefffffffffdfbfff7fffffdf4affffffff5g132/6faag14/efeafffffb",
  "faffbff66ffeg25/2effag13/26fag39/efabfffffff3ffbff6e6g10/efeffffffffeeefffffffff3d59ff",
  "ffffffacf8g24/2g19/bfbbbfffbbffeeeeefb77b7fee6fffffffffbfbbbfffffffbf2bffffffffag59/ee",
  "feeff77eg20/6fffff7f6g37/5g25/cffeff6efe6ffffffffefeffffffffdefeff6effeg13/6ffeg21/eg2",
  "0/efffbfffffeffff66ffff76f6fffeg13/effffffff62g34/5ffdg13/efeeffffffff7f5fff666eff654f",
  "cg37/effdg38/efeeffbffbff3ffbffffefffaf6ag14/effeffffffff3ffbffffffff3g47/bfbbff5f4eff",
  "c54e6f07486g13/8fafef7g18/7f9g39/efeafffffffff0g10/dff5ffefefffffffffccffffefffff519ff",
  "fffffff4fag24/7g13/effeffffffff5f4fffff6effefdddg16/effffffdf5f4cffffffff5ffdg132/7g19",
  "/7g11/5cff7f7fffff6efeg11/eff6effffdefeffffffffccg23/efeag16/bfff77b3fff6bfffefefff76a",
  "7ffefeg21/e6afffffffffefeg45/73fff4fefffef6fff175fff6e6fffffffff9cfffffeffffff8fffffff",
  "ff2g24/efeg14/bffbbffdffdfffffffecdeefaffag15/c9e8fffffffbdbfffffffffbdf9g132/4g13/afe",
  "fef9fbf5f0f8fffefdfcfffdf5g13/8fcfff7fffcfffafffffffff0g41/affaafffffff8f5bffcfcedfaff",
  "aefefefffffffffdffacfbfffbffffaffffffff9ffag40/ebfffdbbffff8bfffffffffdc9cfff7g10/d9bc",
  "ffffffffd29fffffffffefff"]

/-- Packed bitset 74 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask74 : Nat := sunMask% [
  "g472/bbffff9g17/bg17/bbffffffff7g596/bfffffffbffbg32/2fffag13/6efeg41/bg11/bg15/efefff",
  "fffffeg23/ecf8g24/ag19/bfbbbfffbbffffffffbffbfffeg10/bfbbbfffffffffefffffffffeg68/eg66",
  "/dg25/cg18/eg10/dg23/eg49/bg19/eg17/eg44/dg28/7f5fffffffffeg41/effdg50/3g11/ag17/eg11/",
  "7g11/7g47/bffbfffffeffffffffbffbg14/bfffff7g18/7f9g52/0g16/eg11/ceffffefffff5fdfffffff",
  "ff4fag24/7g25/7f5g30/effffffdf5fdcg144/7g46/eg14/eeg41/effeg16/bffff7b7fff6bg11/afffef",
  "eg33/efeg46/bg15/bfffff7f6g23/cfffffffff6g24/eg16/bffbbffdffdg13/affag15/e9e8ffffffffd",
  "g11/dfdg254/bfffbfffffff8f5fffffffffafffefffeg13/eg68/dbg19/efff7g11/bfeg20/efff"]

/-- Packed bitset 75 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask75 : Nat := sunMask% [
  "g20/dff5g31/ddff5g20/dffffffffdfdfdg57/bfffff9f9fffffffffdg17/dfdg615/dg29/dg77/dfdfff",
  "dfffffdfdg15/dfbfffffffffdg273/bg10/bg40/ddg11/bg171/7g68/7g25/dfffffffff7g93/bg10/7g7",
  "1/7g30/dg10/5dg87/bffbffbffbg98/bfbbffdfdfffddffff9fdbg14/dfbg77/9g10/dg17/dg11/dddg36",
  "/7g65/dfdg147/7g31/ddg204/bg15/97dg405/bffbffffffff9fdbffffffffbffbg41/bg46/bbffff9bff",
  "fffffffddbg16/bbfffffffffdfdg13/"]

/-- Packed bitset 76 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask76 : Nat := sunMask% [
  "g128/5g22/7fffff5fdfff77ffffddffff7g11/dfdg939/bffbff77g28/3fffbg13/7ffbg50/3ffbff7g50",
  "/bg171/7g22/7fffff7g65/dfffff7g23/dg23/7g49/bg16/7g65/dffdg25/7fdg10/ddfdg91/bg53/7g47",
  "/bffbff7ffffff5ffffbg23/7g73/9g10/dg17/dg11/d9dg62/5fdg37/df5fdfffffffff7g167/ddg34/dg",
  "60/7fbg15/7g31/bg58/bfffdg29/9dg22/7g243/dg13/bfffffbfbfff3f9fffffffdfffffdg13/bfdffff",
  "fffdg13/7g41/bffbbfffffff9fdbffdfffdfbffbg41/bg46/bg16/ddfdg15/bg26/"]

/-- Packed bitset 77 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask77 : Nat := sunMask% [
  "g20/5ff5g23/7fdfdfffd5ff7ff7g17/dffffffffdfdfddg377/bbffff9fffffbg11/bg17/bbg399/9fffd",
  "g23/dfbfffffffffdfdg142/7fbbg17/bfffffffbffbfff7g47/7fbg41/bg51/dfdg11/bg47/bbfffbbfff",
  "fffffb7fbg16/bbbg86/7g68/dg25/dfffffffff7g104/7g102/dg99/bfffffbg101/bffbffdfdfffddfff",
  "fbffbg14/9g79/9g28/dg11/dg38/7g27/dg37/dfdfddg144/7g31/ddg91/bfffffb7ffffbg116/bg407/b",
  "ffbffffffff9fdbffffffffbffbg17/bg23/bg81/d9fdffffffffdg15/"]

/-- Packed bitset 78 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask78 : Nat := sunMask% [
  "g111/dg15/75eg17/efff7fffff55dfff75ffffdfffff5defff7fffffdfcfff7ffffff5g126/dg16/56g24",
  "/9ffff5cfff66g10/cfcfffffffffc8afffefffff498fffefefff6aag38/5ff9ff5ff9ff37ffff55ff9f9f",
  "ffdf5dfdffffffffbffbbfffffff37fbffbfffbffdfdbg541/6fffeg13/3g18/efeffffffff27fbff26ffa",
  "g13/bffbffeffaff2fffafffffffeffeefeefeefcfdg34/7f9ffffffff1df9ff262fffffffffcceeff4ffa",
  "ffaefag15/eaeff8438ffdg17/bfefag19/8458ffd599ffffffff9ffbdfccffff8f2aef8d8f8fffffffb6a",
  "bffffffff8dffbf6g53/eefeafaffaffffffff2feeefffffbf2fffff76efffbfffbfffffffef7feg14/d7f",
  "dg25/456fff6e6feffffffffe6fffcfefefdfefffffffff5fffffefefefef6feg19/beffbg19/eeffff67e",
  "fffafafffefffefffefffffffffafffafffffffb6efffffbfffaeafaf7fdg16/d7fdg13/6f7effeefeff7f",
  "5fffffffffefffcf7d7dffffffffeffeeffeg10/eeeeefefccef4f7g33/8f6eff4ffeff9fffffff8effaff",
  "effffffff2f2effcffeff7fffff1fffffbfafff9f1g39/37f9ff2ffaff67fefff5feffbfffff6ffcff2fff",
  "ffadffff7g11/bffeffb7fcffdf5fcg31/defcff545cffddcg15/dcfcffff7ffffccfdffefffff4ccfffff",
  "eeff45eff5fdg17/7fdg13/cg11/4f1fffff5fdfeg11/eg15/bf5f9fffffffffdf3fbfffffeg14/dffbg14",
  "/6fcfff4fafff7f8fffffebffffeeffcfcfffffbfffcfaaffeffaff5fbfffefffff7fbbfef7feg13/beefa",
  "g13/aefeff8658ff8d9cff9c0eafeffeffce6cff9f8aefaeaaafaeffaf9688ffeeeeef8c9aag19/366feg1",
  "3/efebfff77bff6f6fffaeeeafeffaefeefeg14/3fffff36eaffbfffbfaeeaaf7fffdg13/1f6f8g13/8eed",
  "fffc7cff0dafff2e6eaffffeef6eeeff2f1eef9cae8f3fffdf1f8cffffbfbfafecag19/34eg15/37fbff75",
  "dfffffffff64deafaffaffffecfffffffffddfdfffffff3c88ffaeafbfb599bg109/6g17/7g17/6fffffef",
  "ffff6g23/efffffefffff6g17/efffffff5fdg13/dg29/cf5fffcfcfcfefffefcfefffdf1fffdfcfcg13/e",
  "fefefcfffafffdfcg31/7f6fffbcdfff3dg10/bfffcf7f7fffbfcfffffbfeg14/effffbe2ff"]

/-- Packed bitset 79 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask79 : Nat := sunMask% [
  "g344/77g24/9ffff7g16/eg12/abfffefffffebbfffffffff6abg650/6fffeg43/37g28/efffffafffag13",
  "/eeffeg38/7fbffffffff3ffbg15/effffefffffaefbg20/aefbg24/ag26/dg25/bffffffcffffffffefbf",
  "ffffffffdffbf7g81/bg13/bfffbfffffffefffeg14/dg28/dg18/eefffffffffdfefffffffff5g35/bg23",
  "/eeffff77g28/afffag19/afffaf7g19/7g15/7f7fffffffff7f7g54/dg40/7g35/3g29/bg39/37f9fffff",
  "bg50/bffffff7ffffffffeg31/dffdff5ffdffdg17/dcffffff7ffffceffffefffffdg11/67fff5g19/7fd",
  "g13/dg11/7f3g39/5fbg127/eg17/ag20/eg23/eg11/effafffffag17/ag21/eg18/bfffffbff7f7g39/7f",
  "fbg10/ebff7g17/9feg22/efdg20/7eefffafffff9dbfffbfffff1fefffffffffafeg39/7ffbff7g47/7ff",
  "bg11/9g110/6g35/7fffffefffff7g23/efffffeg23/efffffffffdg43/dg17/dfeg37/ag39/7ffffeg24/",
  "7fffffefffffbg22/eaff"]

/-- Packed bitset 80 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask80 : Nat := sunMask% [
  "g127/75eg21/7g12/7ffffdfffff7fefffffffffdfeg10/7g169/9g34/bbg11/9g680/3g18/efeg44/3fff",
  "ag73/7f6g71/efeg19/df7dg14/dfffdffeg10/dfffdfffffffffeg70/efeefbffag20/7fffff7feg82/eg",
  "10/dg47/beg44/efffefffffffffbfffeg44/d7fdg13/7f7efffefeg18/cg20/eg58/bf6fff7g13/efffbf",
  "feg17/eff7g60/7fbffbffbfffffffff7ffffbg23/7g60/efeg27/eg11/ceffffefffff5fdg34/7fdg33/7",
  "fdg31/5g145/eg16/efeffff7effffffffde6g10/e6g10/eeefffeffffdeeeg33/eefeg16/bfff77bg11/e",
  "fffffeeffeg23/eeeg32/5f6g22/dg10/7e6fffffffff7g11/9cg12/ag51/bffbg15/efeefbffag18/dfff",
  "ffffbfbg285/dfefdfffffefffeg11/efeg63/6ffffeg20/cfff7g11/bfeg24/"]

/-- Packed bitset 81 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask81 : Nat := sunMask% [
  "g129/eg17/eg196/7g25/9g21/cfdg10/bbfffefffff4f9g662/efffeg32/efeg38/effaffafffbg19/eg5",
  "3/af3g11/eeffeffeffeffag26/dg21/eg37/dfffdg13/cfffcffffffff7eg69/effeffaffag11/effffff",
  "ffbffffff6eg15/eg66/effffefffffdg47/beg22/eeg10/afffffefffeg13/afffeg45/7g43/dffd7dg40",
  "/7g35/6g17/bffffffeg11/efffffeg63/7f9ffbffbg14/bffffffffdffeg35/dfffeg31/defcffdffcg20",
  "/dcfcfffffffffceffffefffff4fcg14/dg19/7fdg33/7g33/dg21/eg32/6fcfff6feg17/eeffcfcffffff",
  "fffdfeeffeffeff5g18/7feg14/eefag22/eg10/3efffffefffe6effffbefffeaeaffeffafffeg33/bg20/",
  "bfff7g13/effefffeg25/bfeg19/dg13/9f6fag20/cfdffffffffaf7efffffeefffffffefffff9cae8fbff",
  "fdfbfecg53/bg20/effeg27/eg234/7fdg49/cfffffefffefdfefffffffffdfffdg63/6ffffeg24/7g11/b",
  "g26/"]

/-- Packed bitset 82 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask82 : Nat := sunMask% [
  "g370/9fffffeg17/eg10/9ag11/ag10/aag41/bfffff9g35/bbffffffff7fbg602/3g35/2fffag13/eefeg",
  "41/bffffffff3df9g15/efeffffffffeeg22/ac38g24/bg22/9ffffbg29/9f9fffffffffbbg98/6g71/cg2",
  "9/dg111/ag44/dg16/7f7fffffffff7f5g53/ddg40/7fffffffffbg29/effeffffffff7g11/bfdg48/bfff",
  "ffeg32/7g17/b7fdg44/5ffdffdfcg16/eg11/ccffffefffff5fefffffffff45eg50/7f5g39/5fdg142/ef",
  "feg25/cdfeg17/effffffffefffefeefffffefeg32/beffeg16/bfffffbff7f6g16/efeg14/7fffff3ffbf",
  "ffffffffeeeg20/bg24/dg22/7eefffffffff9dffff3fffffffcfffffffffafeg22/eg16/bffbfffdg35/d",
  "dfffffffffbdbbffffffffbf99g128/7g17/7g11/6g29/efffff7g17/eg53/cf5g17/eg11/efeg63/7g29/",
  "7g11/bfeg20/eaff"]

/-- Packed bitset 83 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask83 : Nat := sunMask% [
  "ffffffff4d44g26/7f77fffffffdfddfffffffff7ff6fffeefffffffffddfffefffcff4ccffffffffeffcg",
  "350/95f51fffffffb7733fff593f9f595fffffffbffbbfff77ffffffffbfffbffffffff7ffffbfffbg142/",
  "37fffffffff737ffffbffff7e6g10/36fffefffffbag17/eg10/22g117/effeg28/bfffffbffffbbg10/ee",
  "efffeffffffeffffbffffeffafffeeffffffbg140/7f7g12/bfffffffbg35/bfffcg14/efcg40/737g10/d",
  "5g14/efefffff6ffaffaffeeffcffdddffffffffac30fffffffffdfddg13/9ffd9g13/9d591f9fb95fffff",
  "ffbff3bg10/7ff9d9bdfbg18/dg11/6fcg15/7f9g16/7dg15/77ag11/afffffffffeffcg11/bg14/eeg15/",
  "dg23/cf6cg22/7ffffeeeffefffefdg11/eeeg10/67f6g14/7ffbfffffffff7f3fffffbfffffefffffffff",
  "7f2ffeg14/ag17/bfffbg10/dcfeg16/91g19/af4f4fffffffaf6f2g35/bfafe8g10/7g18/bg10/77fffff",
  "fffbffbffffffffaf63g14/effbffeg17/bg12/5fdg15/7fbg17/bffffccfffffffff7fag10/7fffffcg22",
  "/7fdg11/66g26/7f7ffdf7d5fdf0f4g10/7fffeffffffb7fffcaffffefffff5fcffffffffd432g10/4f5g1",
  "6/77g10/7ffffffffef4g27/effeffffffdfffceg158/b7f3ff9ffbg15/7f6fffff6fffffaffbffbafbeg4",
  "6/bffbffffffffb7f3ffff7b7fbf6b6ffffffff76a6ffef6g14/bg11/bffffffeeafffffffffddg27/bf7f",
  "ffffdg15/bf7fffff6g33/af2g10/ccfcg13/bdff9fffffffbfffbffddfdg13/ag18/e8f8ffffffffdffff",
  "bfffbfeceg229/cg25/bfffbfffffff8f4f6fffffffafffafffefffff3fffefefefbfffbg26/dffdg14/df",
  "fdfffffffff7ffffddfbfffffefffffffffefafff7fffffbfffff9f9g20/eaff"]

/-- Packed bitset 84 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask84 : Nat := sunMask% [
  "g469/bffbbffffbbfbffbg48/bg160/bffff7g17/eg36/bg374/bg35/bg62/bg27/eg192/7g111/ef6g23/",
  "7g71/7fffffffbg20/eg32/bg34/bbg19/bf7g49/bfaffbg40/7g12/bg50/bg50/bg99/7ffffff7fffff6g",
  "16/effffffbg10/eg19/bg50/ef7g201/bfffffbg41/bg50/bg11/bfffffbffffebg15/eg37/bg38/bf7g2",
  "9/6g33/ag33/bfffffffbfffbg55/bfffbfeg269/bf7g23/3g79/bg21/7g38/"]

/-- Packed bitset 85 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask85 : Nat := sunMask% [
  "g49/dfddg16/eg10/ddfffefffcfffddffffffffeffdg365/bbffff9g36/bffffffff7ffffffffbg165/7e",
  "g16/eg24/eg11/6g160/bg17/eg11/bg175/bfffffffbg35/bfffeg16/eg41/bg11/dg15/efeffffffffag",
  "12/dfdffffffffacf2g44/bfffbfffbg27/bfbg71/7g111/cf7cg29/effffffeg13/eg45/bfffffbg20/eg",
  "14/ag17/bg55/bf5g49/bfaff9g53/bg26/eg23/bg50/bffffdeg28/cg75/df0g16/eg11/deffffefffff5",
  "g11/efag50/ef4g27/effeffffffdfffdeg207/eg66/7f7fff6g16/efeg33/efeg70/eg33/eg41/bfffbff",
  "fffdg33/9f8g13/bfffbg259/bfffbfffffff9f5g33/bfffbg62/ddg23/7g11/9fdg20/efff"]

/-- Packed bitset 86 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask86 : Nat := sunMask% [
  "g472/bbffff93ffffbg39/7ffffffffbg154/bfffffbffff7g17/eg36/bg374/bg35/bfffeg14/eg43/bg1",
  "1/dg15/eg23/dfdffffffffacf9g44/9df91fffb9g51/dg48/7g55/bg55/cf7g103/bg53/bg55/bf5g49/b",
  "faff9g50/bg35/eg17/bg50/bffffcdg22/7g28/7fdg44/df7d5fdf4g16/eg17/efffff5fdfffffffff4fb",
  "g50/ef5g37/dfffdg165/dg42/eg61/bffff7b7fff6bg15/eg35/eg72/6g33/ag41/bfffbffdg47/dffffb",
  "fffbffdg256/bfffbfffffff9f5g23/7g101/7g34/efff"]

/-- Packed bitset 87 in the quad geo3r05neg x certificate. -/
noncomputable def certificateQuadGeo3R05NegXMask87 : Nat := sunMask% [
  "g85/eg17/eg354/7g10/bffbbfff7bbfbg19/7g27/bfffbg160/bffffffeg15/efffffbg30/bg351/7g22/",
  "bg35/bg62/bg27/eg35/eg137/7fbg16/7g30/bfffffffffeg70/eg105/bg20/eg32/bg34/bbg19/ag51/b",
  "fbffbg53/bg50/bg50/bg114/eg14/effffffbg10/eg17/eg52/eg327/eg14/eg35/eg40/bg31/6g33/eg2",
  "9/bfffbfffffffbfffbg55/bfffbfeg269/bg35/bg69/bg21/7g34/efff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R05NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R05NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R05NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R05NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R05NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R05NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R05NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R05NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R05NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R05NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R05NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R05NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R05NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R05NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R05NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R05NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R05NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R05NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R05NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R05NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R05NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R05NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R05NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R05NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R05NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R05NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R05NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R05NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R05NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R05NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R05NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R05NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R05NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R05NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R05NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R05NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R05NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R05NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R05NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R05NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R05NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R05NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R05NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R05NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R05NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R05NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R05NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R05NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R05NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R05NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R05NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R05NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R05NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R05NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R05NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R05NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R05NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R05NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R05NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R05NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R05NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R05NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R05NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R05NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R05NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R05NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R05NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R05NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R05NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R05NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R05NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R05NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R05NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R05NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R05NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R05NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R05NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R05NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R05NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R05NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R05NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R05NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R05NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R05NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R05NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R05NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R05NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R05NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [25269, 75791, 228145, 74537, 240043, 25468, 198450, 272307, 102545, 31682, 192624, 247, 118946,
    8333, 142192, 183650, 8389, 20512, 224047, 213926, 324, 35905, 95795, 8279, 145173, 95826,
    94171, 85130, 198512, 50745, 70456, 102649, 79847, 36370, 32729, 198528, 28507, 20652, 8558,
    31750, 20539, 141204, 79305, 163146, 59381, 85318, 28520, 240468, 188279, 211167, 79256,
    206982, 79585, 20694, 36408, 48390, 33467, 59428, 193437, 290292, 74793, 231910, 230879,
    47187, 204529, 157515, 85278, 240923, 109935, 245081, 197449, 48357, 240064, 731, 150937,
    9205, 120279, 205879, 47284, 166085, 48054, 83005, 257317, 144329, 60295, 228219, 9873,
    203262, 27564, 47425, 145411, 21152, 95266, 204572, 204578, 207992, 180762, 92412, 121694,
    180616, 32408, 217476, 110193, 77384, 70483, 28950, 9830, 131098, 85498, 1543, 203365, 45994,
    71016, 137060, 32458, 80208, 70510, 9942, 154779, 245993, 60020, 9512, 50022, 228249, 59925,
    76797, 178963, 52339, 240177, 39589, 1511, 145637, 198775, 198686, 21292, 156828, 52770,
    100426, 1640, 154825, 102743, 39672, 198714, 208108, 21134, 10897, 172181, 252755, 229483,
    116844, 54398, 130551, 229507, 54401, 77497, 259534, 37260, 21596, 50045, 146021, 206396,
    206735, 95739, 85854, 146111, 175429, 206514, 207405, 119129, 80568, 165818, 75172, 269254,
    92545, 242099, 206026, 208016, 3296, 77071, 158198, 123446, 223911, 241902, 110875, 236560,
    207389, 206056, 208050, 252722, 110717, 189317, 246233, 23058, 266616, 188307, 123924, 10508,
    48841, 124635, 232420, 221762, 47511, 40740, 119245, 37599, 13932, 40768, 4208, 96634, 193498,
    208319, 12462, 218717, 308146, 40917, 131144, 39905, 155098, 259491, 151382, 168368, 163476,
    22962, 145720, 151164, 22241, 183690, 204718, 171955, 171882, 10102, 3239, 217246, 131288,
    26148, 268533, 10892, 11711, 75275, 157899, 157906, 212125, 189721, 271897, 229264, 154057,
    26651, 246245, 102791, 175286, 245428, 10738, 239384, 123974, 289872, 240240, 55820, 23298,
    158222, 194438, 172068, 245127, 296902, 229592, 4886, 131860, 124357, 317470, 26784, 158376,
    40256, 63277, 83711, 12265, 124423, 212173, 248369, 191282, 4025, 138683, 256056, 237746,
    61642, 50252, 135470, 122159, 61693, 294581, 72895, 96619, 4307, 102121, 109472, 152459,
    61734, 30562, 137354, 235588, 108043, 146527, 145872, 37732, 248406, 97632, 265580, 138456,
    55594, 147397, 3002, 11608, 158846, 230961, 129186, 46279, 204437, 131384, 84938, 77895,
    39989, 196402, 80608, 241361, 104586, 10534, 146179, 37288, 131572, 151579, 41252, 146215,
    240232, 71961, 35318, 208270, 152167, 175306, 146949, 22480, 10793, 154391, 54657, 38837,
    274115, 116969, 93112, 172047, 29312, 13073, 91593, 85007, 158514, 119875, 188459, 131645,
    217538, 169370, 97199, 158077, 165856, 158363, 228993, 117199, 194087, 83207, 137277, 34341,
    109001, 143093, 175804, 120590, 47694, 136352, 120623, 296877, 147222, 73004, 266452, 35738,
    147257, 172622, 147666, 122197, 109503, 184620, 87099, 158457, 158464, 208368, 155374, 175585,
    11570, 77763, 72338, 55546, 211972, 292839, 72360, 120832, 79756, 5147, 55689, 36830, 116761,
    274204, 76194, 278019, 120717, 268556, 214314, 179263, 179271, 157943, 96417, 163448, 212145,
    194453, 97084, 107781, 71148, 158536, 117009, 136817, 163631, 93470, 72072, 224621, 3637,
    224629, 111507, 54995, 123192, 251927, 29808, 32055, 55950, 33834, 4915, 22591, 53984, 41399,
    93703, 179321, 158653, 72850, 112373, 232473, 204347, 147197, 12589, 49049]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [246147, 253460, 219703, 12743, 40376, 4451, 54115, 96869, 132029, 4666, 46521, 14057, 122666,
    245698, 42075, 109111, 208925, 325216, 14598, 248925, 165925, 176156, 98231, 159440, 98255,
    64967, 232797, 217338, 282907, 132597, 152879, 65065, 241052, 209007, 301010, 282613, 46552,
    291725, 232917, 268863, 222488, 289941, 42327, 291742, 139589, 205330, 109231, 164343, 282653,
    297752, 87846, 305974, 283275, 325241, 304949, 276324, 304985, 159755, 225769, 209121, 148274,
    325083, 209156, 91882, 87905, 233094, 264202, 186574, 292648, 159865, 248939, 93946, 94298,
    268612, 297017, 299131, 284372, 256986, 285415, 318187, 34569, 207216, 73465, 209238, 225835,
    209267, 233208, 280776, 323196, 143706, 144251, 268681, 266968, 284593, 172888, 292002,
    225891, 273905, 229666, 271328, 160268, 56238, 312911, 230554, 125724, 88372, 286231, 119342,
    112972, 281909, 306943, 179628, 298928, 238281, 113052, 92940, 93202, 298141, 140092, 321929,
    230781, 125888, 133420, 125927, 133426, 325255, 308790, 293317, 316202, 319529, 244156,
    209598, 193326, 189425, 201108, 192231, 318086, 294195, 177118, 254819, 264382, 286757, 43525,
    201215, 211490, 233582, 240357, 307030, 66893, 142977, 140366, 153139, 308161, 119389, 322019,
    173010, 187173, 170533, 308187, 195190, 292089, 160586, 94060, 277574, 220583, 160631, 282028,
    280120, 286436, 201398, 246900, 308205, 133785, 286448, 140514, 149061, 226431, 308209, 7085,
    271597, 317961, 144880, 136451, 277843, 226524, 160916, 272916, 317814, 188930, 195365,
    306364, 308254, 113831, 283309, 215390, 281408, 294672, 243035, 238706, 95038, 174493, 308270,
    126719, 304043, 89197, 16684, 7215, 229948, 252322, 161406, 57324, 184721, 230580, 297235,
    57510, 44068, 114297, 313329, 283920, 272999, 182999, 233980, 195623, 128676, 275393, 281164,
    201741, 211600, 264591, 39068, 114499, 243169, 307267, 325279, 252985, 287390, 140914, 7628,
    315081, 7755, 308324, 302487, 239746, 308344, 210192, 264736, 244263, 227009, 195839, 265186,
    17537, 227070, 223487, 74079, 309335, 229158, 303297, 258454, 171088, 280055, 308359, 284081,
    134692, 294229, 323371, 315640, 260936, 215721, 7936, 134741, 156034, 202196, 267606, 156079,
    142794, 325286, 305127, 308396, 44880, 324015, 192383, 305767, 162023, 118856, 308446, 117927,
    294789, 90367, 298550, 104362, 296385, 18134, 253737, 305814, 18225, 222852, 181368, 171425,
    101309, 162269, 90581, 270682, 18377, 127420, 162293, 34884, 180568, 18439, 316317, 99307,
    101348, 173331, 217882, 18696, 223347, 296650, 128851, 99382, 157398, 302506, 202682, 24874,
    80188, 18936, 247671, 227571, 222567, 196093, 115324, 218948, 311544, 19048, 69340, 24964,
    316452, 196169, 239231, 115506, 286482, 313258, 107117, 162745, 223370]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [38, 204280, 20120, 39162, 47080, 8122, 55, 49813, 78, 20204, 58945, 20163, 234886, 25380,
    123592, 203141, 118151, 228170, 59207, 206549, 79221, 8359, 172, 45726, 25779, 211137, 224074,
    82776, 231882, 70008, 51450, 143016, 59106, 31728, 297, 27435, 48378, 228180, 27335, 101,
    136948, 129782, 32658, 92352, 74713, 120427, 51899, 91177, 94450, 36508, 8623, 104449, 51569,
    131, 95872, 178930, 8898, 204553, 85136, 565, 60411, 110212, 237480, 189033, 279478, 180790,
    32706, 32320, 104475, 218645, 60198, 80808, 277492, 110106, 118304, 288254, 21219, 1025,
    35626, 52584, 8960, 9090, 84818, 143024, 228202, 76728, 249172, 154788, 92531, 151137, 310098,
    972, 217145, 104535, 51879, 217461, 155077, 101687, 145602, 116229, 47408, 102727, 21377,
    9155, 214395, 4393, 79200, 45922, 102363, 25689, 198805, 151224, 9143, 21562, 28864, 22190,
    102864, 124034, 285285, 40011, 138295, 172249, 287099, 156741, 172364, 224569, 217326, 82023,
    144121, 22635, 111642, 49003, 179032, 23609, 192689, 80387, 110276, 224136, 48726, 1114, 3090,
    21366, 52468, 30000, 39903, 96045, 9121, 1667, 204135, 122323, 28895, 52665, 168829, 151777,
    32472, 131354, 83399, 96213, 100483, 151889, 128327, 53173, 118585, 61300, 286541, 222208,
    3336, 168959, 129957, 53447, 169243, 261638, 163823, 2418, 34038, 212561, 26222, 54556, 10729,
    104663, 146261, 318447, 23253, 278007, 168856, 199018, 230262, 216404, 95328, 217311, 199527,
    93124, 54902, 112242, 96461, 199621, 144681, 124917, 192869, 263456, 40640, 290742, 83187,
    62459, 50999, 96567, 147122, 5022, 282772, 229617, 315252, 325296, 109640, 109363, 132427,
    324256, 64756, 5498, 296126, 299306, 325325, 108181, 42274, 299318, 233282, 303104, 240719,
    15708, 324915, 177029, 6751, 238446, 136477, 233836, 325328, 187527, 57485, 164876, 304818,
    311965, 221325, 69225, 196100, 216187, 268133, 19354]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [35870, 25436, 38703, 35105, 141152, 20322, 8108, 28302, 118190, 25820, 705, 52003, 60182,
    181828, 70122, 404, 116000, 45734, 45746, 468, 234971, 234985, 192608, 35586, 35121, 107442,
    49455, 266576, 50791, 82841, 21338, 104600, 47398, 9540, 198627, 21105, 32375, 219241, 144474,
    206749, 168296, 207423, 122639, 225000, 41768, 55360, 26844, 123677, 62570, 147182, 301850,
    111730, 257559, 255899, 288568, 276473, 302538, 167961]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [35870, 25436, 38703, 35105, 20216, 27274, 612, 237462, 705, 52003, 8606, 280352, 70126, 404,
    50791, 82841, 21338, 104600, 32375, 219241, 246383, 116621, 192608, 35586, 52358, 47398,
    247956, 9540, 52636, 85344, 27742, 168770, 131479, 11286, 224553, 119032, 169065, 3771,
    225000, 214460, 26844, 77662, 62570, 147182, 314065, 305539, 255899, 284982, 167961, 284216]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [28286, 35870, 38703, 32209, 20322, 25820, 20216, 280352, 181828, 107442, 35551, 404, 21338,
    219241, 21324, 248252, 121453, 234985, 123677, 192608, 247956, 9540, 85344, 100357, 110463,
    93583, 143064, 144474, 146131, 207423, 131479, 11286, 199544, 3771, 55360, 26844, 12445,
    204380, 285454, 311528, 315319, 7175, 284982, 302538, 167961, 284216]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [28284, 25436, 35105, 69907, 141152, 118190, 27274, 8606, 60182, 266576, 49469, 70126, 104600,
    32375, 74834, 197567, 259582, 234971, 122625, 35586, 52358, 47398, 168770, 168055, 50065,
    206749, 47757, 291325, 53466, 168296, 224553, 119032, 169065, 3754, 194335, 147182, 111730,
    65022, 186633, 325349, 295408, 187594, 255899, 284982, 288568, 284216]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [27252, 58934, 47072, 8114, 20120, 39162, 38703, 35105, 58945, 20163, 78, 20204, 20216, 27274,
    51450, 143016, 109822, 33228, 76673, 204111, 25602, 51948, 231882, 70008, 224074, 82776,
    75037, 115875, 195, 28433, 25913, 48487, 95893, 8695, 82880, 8734, 115974, 48344, 59417,
    247947, 8606, 280352, 39700, 118267, 75113, 29446, 74713, 120427, 95872, 178930, 705, 52003,
    256045, 275743, 8898, 85136, 110212, 26399, 279478, 142861, 204553, 571, 32706, 32320, 190979,
    9049, 138157, 667, 155077, 101687, 165701, 59575, 29111, 28745, 32375, 219241, 192689, 80387,
    145536, 39554, 91339, 237033, 79684, 129690, 46183, 1301, 28864, 22190, 104475, 218645, 59860,
    137139, 26102, 82961, 70122, 404, 59834, 9316, 102361, 25691, 70924, 84878, 28580, 52826,
    9409, 203283, 145947, 31977, 46247, 269237, 124917, 50999, 235579, 97568, 235553, 117429,
    78273, 23694, 52358, 80258, 247956, 82912, 9121, 1667, 32472, 131354, 10812, 50174, 110463,
    118585, 10358, 146805, 47757, 169243, 71332, 173847, 172364, 246383, 217326, 116621, 144681,
    155021, 131880, 105175, 13428, 62459, 268755, 22698, 63401, 120774, 248749, 271909, 96834,
    103526, 29939, 86791, 12960, 285172, 60717, 108911, 263715, 206604, 146734, 141473, 173818,
    218728, 96354, 242112, 285285, 196378, 222208, 2130, 11083, 110416, 287099, 2372, 2416, 50857,
    229520, 11202, 155249, 51203, 26218, 54552, 219557, 166692, 224336, 47479, 61574, 79394,
    208165, 11286, 10245, 10779, 119032, 53675, 53697, 111360, 208445, 112140, 12000, 229388,
    2499, 41298, 208499, 41330, 63186, 2686, 217171, 189831, 214460, 204699, 199277, 182302,
    131909, 50225, 23553, 40837, 78193, 77662, 34329, 146415, 13500, 281639, 12467, 105315,
    105338, 97476, 147215, 263154, 146509, 147294, 112499, 80039, 231012, 206810, 41121, 97664,
    22121, 23699, 26992, 164029, 325296, 246441, 293119, 132427, 14612, 232817, 5477, 296126,
    139453, 108189, 196499, 322470, 237208, 309473, 186518, 244917, 274068, 320303, 139638,
    240663, 24191, 189371, 172931, 233317, 75664, 269730, 312561, 325365, 194012, 238446, 113397,
    153204, 269927, 67241, 295045, 318528, 209819, 241204, 160935, 201541, 183920, 170931, 291159,
    220753, 226741, 205517, 89371, 16942, 305634, 164876, 317863, 223883, 302667, 149586, 161802,
    210249, 323013, 202055, 315126, 115029, 314145, 295541, 90632, 230140, 196100, 322262, 312235,
    309766, 74239, 230162, 19354, 308472]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [38, 204280, 35870, 25436, 32658, 92352, 192608, 35586, 234886, 25380, 172, 45726, 203141,
    118151, 27335, 101, 35551, 49469, 59106, 31728, 223022, 218108, 297, 27435, 51879, 217461,
    207905, 25411, 249174, 154788, 122323, 168829, 138295, 156741, 199527, 199621, 47398, 9540,
    79200, 45922, 145602, 3090, 35626, 47408, 30000, 52584, 46195, 71217, 21377, 9155, 120625,
    21439, 130487, 9609, 21324, 74834, 128327, 53173, 129957, 53447, 229556, 123434, 122582,
    34200, 144121, 122625, 225000, 26844, 49003, 123667, 62570, 147182, 279555, 314065, 271580,
    6751, 305539, 57038, 265933, 57485, 69225, 268135]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [38, 204280, 25255, 74549, 59101, 8383, 59036, 28494, 49934, 109788, 35551, 49469, 80412, 82798,
    20713, 59131, 243863, 953, 32254, 69964, 51647, 35533, 231934, 144172, 74599, 231893, 20804,
    107466, 29878, 236168, 51879, 217461, 52847, 21261, 35901, 151087, 21324, 74834, 223680, 2658,
    175479, 30465, 225045, 4255, 20609, 39343, 47339, 76105, 1353, 38891, 156659, 178945, 85692,
    190718, 229556, 123434, 104678, 55827, 91444, 26721, 34080, 222655, 87230, 119901, 122625,
    40673, 236088, 241975, 123667, 208323, 152437, 118794, 316781, 109363, 304563, 325325, 164520,
    314065, 271580, 305539, 57038, 57174, 69225, 268135]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [38, 35870, 192608, 32658, 32254, 203141, 31728, 25380, 109788, 101, 234886, 45726, 28477,
    82826, 28494, 80412, 231893, 82798, 59036, 172, 35551, 48038, 223014, 240082, 136948, 1114,
    10020, 74599, 231934, 110069, 51647, 25411, 144172, 218100, 142845, 249174, 46195, 49003,
    236168, 217024, 51879, 207905, 20609, 245616, 39343, 120625, 100382, 110019, 21324, 1941,
    128327, 104810, 199108, 225045, 232186, 73051, 12885, 96248, 9540, 79200, 47339, 47408, 54249,
    30000, 52584, 52847, 207305, 1353, 9155, 21439, 203389, 130487, 46004, 96344, 110432, 10943,
    228888, 53173, 86202, 3391, 121453, 30065, 110732, 189217, 119005, 29046, 229556, 123434,
    122582, 119901, 166227, 30465, 26844, 123667, 62570, 158400, 204921, 152437, 111717, 111969,
    169490, 269322, 132396, 299306, 301898, 159578, 164520, 271580, 148538, 275199, 267843,
    287478, 268135]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [204280, 25436, 35586, 92352, 69964, 118151, 59106, 234886, 49934, 27335, 172, 25380, 203231,
    253912, 59036, 74599, 82798, 80412, 28494, 45726, 49469, 108568, 218100, 59500, 129782,
    224136, 70742, 231893, 144172, 110347, 35533, 207905, 231934, 223014, 178991, 154788, 71217,
    144121, 29878, 28402, 217461, 25411, 20609, 171794, 39343, 21439, 33660, 118621, 74834,
    203511, 129957, 193336, 175479, 237560, 154116, 197611, 292565, 47398, 70890, 45922, 145602,
    77819, 3090, 35626, 76105, 21261, 21377, 38891, 183671, 120625, 203407, 9609, 33766, 46026,
    244579, 197567, 158174, 237507, 63050, 53447, 50946, 95533, 40184, 63085, 194243, 166548,
    229556, 123434, 222655, 34200, 122625, 225000, 203586, 80923, 259079, 241975, 266705, 4255,
    147182, 242092, 221791, 249832, 109640, 166248, 311672, 176254, 57038, 57174, 210040, 255613,
    247601, 122968, 69225]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38, 204280, 20120, 38703, 47080, 28286, 35870, 58945, 20163, 20204, 25380, 206549, 70008,
    234886, 59207, 20216, 45726, 203141, 25779, 82776, 35551, 109788, 33228, 31728, 148, 25411,
    51647, 120427, 33544, 231882, 195, 79221, 101, 59036, 172, 45746, 47145, 27335, 51450, 404,
    28477, 192608, 32658, 75037, 74713, 301, 612, 8623, 280352, 104457, 219241, 180790, 59106,
    85136, 102363, 110212, 163203, 139, 51899, 207905, 52003, 21554, 189033, 288254, 8960, 91489,
    218645, 136948, 129782, 70148, 192689, 204553, 80387, 27742, 21439, 21324, 59843, 1114, 9676,
    9540, 207305, 28895, 29107, 79684, 277492, 51879, 32706, 224136, 59834, 92531, 52584, 46195,
    52486, 52636, 85344, 9155, 84818, 278055, 3491, 1885, 116621, 62459, 96567, 49003, 123677,
    146415, 152437, 232265, 2888, 52358, 249174, 145536, 198805, 102841, 151224, 85582, 22190,
    168829, 28745, 203389, 130487, 102864, 216316, 138295, 222208, 2130, 287099, 290786, 156741,
    151527, 11210, 190733, 168856, 172364, 217326, 30406, 2682, 40640, 232244, 104810, 50999,
    63401, 5022, 81097, 97453, 120774, 247956, 82912, 29433, 21366, 70900, 47408, 30000, 25689,
    212091, 165701, 21683, 1897, 1667, 52826, 131354, 100479, 124193, 232081, 175209, 104185,
    285285, 110463, 40011, 128327, 53173, 144474, 196378, 120080, 110883, 121453, 169243, 116891,
    36859, 34038, 251894, 63085, 26222, 224336, 131479, 10245, 10266, 10729, 124085, 40236,
    171888, 123434, 216404, 199527, 12000, 111453, 229384, 54902, 180298, 97157, 3675, 131851,
    53856, 100937, 144681, 131909, 175508, 55992, 54049, 55360, 26844, 23553, 204921, 12445,
    105315, 175722, 298691, 240845, 5502, 296126, 301898, 237414, 196513, 232974, 236291, 204380,
    66097, 130330, 160306, 285454, 271580, 197967, 280960, 238446, 38003, 113397, 325391, 235908,
    7175, 220753, 325328, 44046, 187527, 57498, 185476, 255328, 134506, 302913, 244518, 322743,
    202467, 248477, 227403, 312711, 99359, 297448, 173413, 18712, 310847, 99534, 322262, 267843,
    287478, 267860, 279049, 284196, 167961, 284216, 218473, 268133, 19348]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [32209, 49813, 211137, 25820, 228170, 123592, 48378, 28302, 32320, 78, 45681, 109876, 70276,
    1353, 173473, 27435, 100231, 20825, 178930, 1025, 1269, 102727, 181828, 972, 199621, 76728,
    21338, 21219, 142845, 154788, 3090, 207726, 212514, 110106, 104535, 75437, 219612, 45734,
    110276, 224154, 116229, 35626, 52847, 9143, 85631, 122323, 151777, 100357, 156659, 279478,
    118585, 27762, 129957, 146131, 40128, 4853, 96313, 54556, 185095, 234985, 263456, 290742,
    197662, 199108, 97415, 282772, 229617, 64756, 299318, 177037, 6751, 311528, 284982, 69225,
    310372]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [39162, 27252, 207888, 211137, 28302, 82181, 28433, 82798, 240104, 27274, 78, 143016, 8606,
    240082, 1353, 9409, 20456, 74599, 109876, 107442, 115974, 48344, 8734, 279478, 203283, 70122,
    32320, 31891, 33593, 199621, 199108, 35269, 70924, 91339, 207726, 156659, 110019, 269237,
    75199, 118585, 173847, 259577, 96313, 54552, 10709, 185095, 175313, 219612, 41298, 62287,
    4969, 46403, 109215, 42239, 269730, 325365, 121876, 205517, 164876]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [27252, 49813, 207888, 25820, 109876, 123592, 48378, 32320, 28302, 70276, 240104, 1353, 27274,
    150799, 100231, 74599, 240082, 9409, 144386, 21219, 1025, 1269, 207726, 181828, 243872, 33593,
    972, 25595, 31891, 21338, 142845, 154788, 212514, 75437, 219612, 76728, 130981, 110276,
    224154, 52847, 45955, 70443, 183664, 85631, 50141, 1592, 151777, 100357, 110019, 91401,
    242112, 100653, 118585, 3362, 129957, 4853, 96313, 120467, 241943, 54552, 185095, 175313,
    142276, 234985, 124709, 263456, 77626, 4969, 199108, 97415, 109215, 23917, 316642, 128701,
    177712, 262845, 99225, 282340, 188091]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [39162, 35105, 8122, 27252, 49813, 207888, 211137, 224074, 78, 565, 217461, 178930, 8734, 8606,
    9409, 20456, 28433, 21219, 1025, 122323, 70122, 32320, 8898, 21338, 145602, 35626, 32375,
    279478, 206353, 199621, 27435, 143016, 142837, 3090, 39903, 204135, 104535, 192817, 138477,
    118585, 61300, 129957, 53447, 54556, 119032, 224569, 2509, 41298, 299318, 233282, 269730,
    6751, 164876, 317863, 69225, 74239, 310372]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [38, 204280, 39162, 35105, 8122, 28284, 25436, 20163, 58945, 78, 234886, 59207, 231882, 25380,
    206549, 27274, 172, 118151, 211137, 224074, 49469, 49934, 109822, 59106, 32694, 207905, 35533,
    74713, 36394, 70008, 28433, 8359, 27335, 28494, 45726, 116000, 70539, 101, 143016, 70126,
    203231, 35586, 92352, 115875, 120427, 27439, 237462, 8606, 104449, 8615, 32375, 237480, 31728,
    8898, 25689, 279478, 33665, 51577, 91177, 25411, 705, 151216, 60411, 118304, 21683, 9090,
    104475, 136948, 129782, 79670, 192689, 80387, 565, 52636, 120625, 74834, 206353, 224136,
    198702, 47398, 183671, 151777, 28749, 60198, 129690, 217461, 32320, 1114, 9316, 35626, 151137,
    74852, 71217, 21377, 27742, 168770, 143024, 118321, 128403, 190581, 246383, 144681, 192869,
    144121, 122625, 199277, 111595, 30506, 241975, 247956, 154788, 39554, 82252, 9143, 168347,
    21562, 28864, 122323, 29111, 203407, 9609, 124034, 285285, 50192, 138295, 85717, 110424,
    61342, 156741, 2418, 229520, 26687, 199018, 172364, 53736, 229384, 217326, 124917, 105175,
    40640, 40699, 23519, 13428, 5022, 175558, 237560, 52358, 80258, 52411, 145602, 1124, 3090,
    102361, 52468, 1065, 59575, 9121, 91489, 1611, 28580, 32472, 214259, 138477, 60831, 35303,
    3275, 197567, 118585, 11049, 163333, 3336, 3391, 71828, 172249, 129957, 53447, 287099, 47757,
    168296, 169266, 1853, 2372, 54556, 38999, 189950, 10674, 79394, 229556, 224553, 53675, 318447,
    184164, 216404, 123125, 272392, 29689, 290729, 112203, 54850, 54902, 199621, 63186, 83183,
    2682, 80923, 194335, 117272, 23553, 62459, 152406, 249802, 147182, 281639, 165747, 111730,
    105315, 315252, 325296, 166248, 191651, 236900, 5436, 152849, 65022, 310193, 166975, 186633,
    24191, 303118, 189392, 307549, 140070, 274814, 308803, 239972, 265716, 325401, 177029, 195016,
    133638, 57038, 243069, 266164, 134111, 311148, 295408, 57538, 164876, 34769, 317863, 202273,
    90383, 18153, 115178, 278903, 188021, 315917, 309725, 229050, 247601, 122968, 149994, 18871,
    255899, 184294, 284982, 31559, 69225, 196100, 320672, 308472]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [69907, 55, 25779, 118190, 123592, 228170, 228180, 8108, 32706, 20204, 51603, 91158, 59254,
    38891, 168015, 297, 80373, 85211, 95872, 21219, 116229, 35255, 60182, 310098, 199527, 228202,
    178991, 104600, 1025, 249172, 30000, 70796, 52416, 80808, 217145, 214446, 117075, 468, 60104,
    48726, 102727, 52584, 21261, 198805, 103085, 28895, 168829, 168055, 110212, 178945, 128327,
    27778, 155175, 50065, 169243, 61068, 157659, 26222, 71977, 234971, 193334, 290742, 83187,
    26853, 147122, 282772, 12492, 64756, 299318, 187535, 57485, 187594, 24842, 284216, 268135]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [20120, 58934, 20290, 25779, 8108, 224027, 195, 80412, 27350, 20216, 20204, 51450, 280352,
    59500, 38891, 203283, 346, 91158, 231893, 266576, 115974, 82880, 48344, 110212, 9409, 32706,
    404, 70177, 154667, 199527, 193336, 97323, 70796, 84878, 237033, 178945, 118621, 46247,
    181981, 248251, 146805, 169243, 157659, 26218, 71977, 197099, 182047, 111360, 75485, 214446,
    175489, 199355, 254253, 186381, 242602, 172931, 238446, 183920, 291159]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [20120, 38703, 47080, 58934, 55, 20290, 25779, 82776, 20204, 204553, 51879, 95872, 82880,
    280352, 203283, 195, 346, 21219, 1025, 168829, 32706, 404, 85136, 104600, 47408, 52584,
    110212, 219241, 59843, 199527, 297, 51450, 178983, 30000, 96045, 52665, 217145, 185699,
    100479, 128327, 53173, 169243, 261638, 26222, 11286, 53711, 111360, 82023, 64756, 238446,
    113397, 183920, 233836, 57485, 314145, 24842, 268135]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [58934, 55, 20288, 118190, 91158, 228170, 228180, 32706, 8108, 59254, 27352, 38891, 20216, 269,
    80373, 231893, 59500, 203283, 95472, 21219, 1025, 35255, 70796, 60182, 310098, 39632, 154667,
    20633, 70177, 178991, 104600, 249174, 52416, 214446, 117075, 228202, 143463, 60104, 48726,
    213633, 25961, 21261, 207310, 103085, 92719, 70826, 28895, 168055, 118621, 71771, 96354,
    100639, 128327, 155175, 169243, 199184, 157659, 241921, 237529, 26218, 71977, 182047, 234971,
    129431, 240822, 193336, 26853, 147122, 186072, 199355, 186381, 14687, 37964, 280942, 177231,
    253347, 310827, 313145, 289702]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [25255, 74549, 20096, 207118, 20120, 39162, 78, 69940, 20204, 32254, 51558, 69964, 136944,
    25373, 51569, 129778, 115823, 131, 25769, 51603, 45681, 51165, 118954, 115839, 20520, 20713,
    28474, 20652, 203224, 59131, 8558, 20509, 145139, 70018, 31676, 70122, 36370, 404, 198528,
    154011, 145273, 173460, 150918, 9512, 50022, 198686, 21292, 196923, 20777, 130374, 245800,
    20609, 115936, 231934, 135298, 144172, 39343, 144410, 217076, 692, 39450, 92412, 121694,
    79645, 145187, 96248, 70888, 35901, 151087, 207305, 183671, 26326, 80228, 165701, 59575,
    211211, 9113, 70924, 84878, 185675, 95957, 9727, 9565, 198625, 21107, 9243, 52697, 95981,
    93005, 755, 31923, 75967, 203247, 110125, 119837, 243863, 241237, 196323, 168767, 953, 1223,
    135313, 129101, 76808, 212305, 130998, 175199, 70660, 232070, 154624, 70850, 9470, 39772,
    82980, 83005, 9572, 9887, 110193, 70483, 163225, 163259, 166626, 224224, 144086, 131166,
    74916, 147436, 241783, 180640, 280453, 245541, 198110, 156955, 213635, 45953, 124132, 143043,
    124159, 208006, 219313, 185745, 155131, 92736, 151417, 91266, 151928, 204451, 53258, 157764,
    135937, 123943, 313914, 48122, 3425, 71416, 61973, 278122, 174920, 146867, 216278, 157736,
    85653, 1793, 279492, 33708, 128303, 207345, 116863, 53406, 206735, 48630, 75374, 2365, 206627,
    75387, 54479, 144508, 207405, 2449, 224336, 79394, 208165, 208270, 22480, 10779, 147040, 2739,
    259618, 22013, 249425, 146448, 271909, 199727, 146552, 208238, 21647, 86791, 152710, 77793,
    283526, 141459, 10836, 40461, 138294, 22332, 135396, 156740, 75358, 51350, 29605, 82291,
    35703, 241377, 199204, 199222, 100395, 116511, 288695, 245428, 11301, 261597, 123974, 157877,
    3902, 206430, 103358, 302792, 105175, 242164, 212177, 131909, 12334, 119260, 108876, 117308,
    120570, 63401, 152378, 105295, 184108, 281639, 12589, 128468, 11488, 12608, 169453, 80795,
    4451, 111206, 108654, 208398, 22083, 37785, 180276, 146197, 33718, 147511, 104671, 171916,
    152212, 53115, 23261, 212132, 23294, 191257, 166735, 199494, 213574, 100817, 104741, 105052,
    29756, 72061, 199572, 29799, 169396, 32078, 117154, 184031, 225000, 30465, 102443, 78123,
    2794, 50225, 4060, 166791, 62570, 4255, 185945, 4264, 4281, 39029, 12467, 168526, 259315,
    82322, 147222, 199696, 168882, 155356, 112635, 211931, 111953, 87073, 199774, 26285, 235612,
    72360, 175836, 152690, 63669, 116751, 30661, 5167, 169302, 230900, 11933, 80667, 112145,
    124640, 231299, 54985, 124674, 30387, 30506, 175508, 152406, 2888, 87057, 72291, 169151,
    63645, 311494, 289914, 83990, 175857, 300242, 269390, 64231, 257062, 225187, 105541, 141786,
    64367, 125160, 299679, 73208, 142948, 168220, 94752, 274329, 225341, 278260, 298013, 169764,
    73307, 300596, 191625, 249229, 132500, 64821, 313976, 259109, 290864, 98302, 219982, 206837,
    232837, 289926, 98427, 250127, 284342, 225639, 106167, 232951, 325418, 273799, 191762, 5740,
    159612, 191803, 297766, 273413, 188620, 42436, 65533, 308596, 299084, 15003, 200557, 164395,
    325436, 73348, 308615, 159865, 246583, 142423, 65854, 172825, 308628, 65862, 254575, 318902,
    73438, 240678, 46601, 200751, 310233, 73486, 144249, 170133, 284757, 112787, 218864, 250288,
    88253, 325441, 172931, 308689, 160237, 56238, 318940, 302025, 209360, 197271, 265671, 160340,
    197764, 267126, 181272, 180489, 274721, 172963, 56553, 213196, 272705, 308791, 258055, 283772,
    215159, 236376, 319529, 294186, 80089, 300822, 148549, 298200, 277710, 148653]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [250582, 201215, 28070, 187121, 272790, 325459, 220583, 92071, 67163, 280002, 173045, 264503,
    191072, 126216, 120985, 295379, 160785, 267290, 293398, 317965, 67321, 226538, 181620, 67371,
    266381, 133910, 89044, 281530, 67579, 255059, 228625, 308893, 119406, 270126, 283471, 308909,
    205517, 324703, 7283, 57324, 136041, 279817, 140762, 314462, 210002, 308923, 255175, 308932,
    117783, 285636, 155850, 261452, 293539, 28205, 270276, 201741, 119508, 177575, 50594, 189599,
    7755, 308325, 288014, 273077, 220953, 149494, 149523, 308977, 247332, 305732, 262635, 227080,
    309331, 279894, 46713, 280191, 258488, 174577, 215721, 129269, 266224, 134759, 149925, 276226,
    157370, 165017, 171179, 202613, 291253, 313465, 284130, 18936, 115324, 202827, 285771, 74263,
    288140, 286482, 313258, 45348, 247721, 210838, 227852, 284242, 25058, 25079, 309054, 171604,
    210892, 193966, 222582, 25130, 267958, 99979, 121620, 228044, 118080, 69685, 289852, 228050,
    69718, 91102, 228092, 217444, 217928]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [38, 204280, 27252, 58934, 47072, 8114, 58945, 20163, 38703, 35105, 20216, 27274, 59036, 28494,
    213926, 324, 94171, 50745, 74597, 231893, 8422, 35652, 594, 8672, 8898, 85136, 204553, 571,
    8606, 280352, 109822, 33228, 51450, 143016, 705, 52003, 155077, 101687, 104475, 218645, 52358,
    247956, 80222, 70496, 145536, 39554, 32907, 9409, 207973, 203283, 49934, 109788, 46183, 1301,
    100426, 1640, 192772, 189862, 218658, 1712, 85692, 190718, 72689, 158035, 80989, 167359,
    32706, 32320, 80258, 82912, 151382, 61890, 163476, 60512, 29156, 1990, 173496, 173818, 86138,
    218728, 77963, 229483, 37209, 77497, 26218, 54552, 219557, 47479, 229556, 123434, 169552,
    71503, 182126, 62178, 53825, 232144, 131880, 63320, 120740, 81042, 22698, 77706, 295226, 4336,
    59834, 9316, 27705, 91339, 128315, 237033, 10812, 50174, 100472, 138474, 60944, 13006, 252220,
    256614, 135870, 204172, 61410, 271246, 54420, 186012, 23171, 278065, 155276, 41252, 100334,
    35318, 175286, 10245, 239384, 53675, 208445, 107768, 179271, 234957, 138913, 62135, 208499,
    158058, 3637, 3727, 86931, 185893, 101823, 204699, 93703, 29878, 101732, 138681, 12413, 34329,
    232473, 236168, 13482, 102123, 231544, 237309, 158952, 237134, 98038, 236835, 301046, 236640,
    5319, 232728, 132470, 325474, 304534, 14643, 98341, 42182, 322900, 42288, 301668, 316109,
    135512, 305008, 269730, 264338, 129552, 24399, 309138, 183920, 217626, 255148, 135709, 217810,
    44947, 45004, 308085, 24874, 35394, 309223, 288125, 313202, 45196, 24964, 45243, 288149]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [8232, 81908, 35136, 82194, 85130, 70456, 118596, 59222, 31891, 70177, 145582, 33612, 247, 8389,
    20804, 107464, 294987, 47177, 47425, 145411, 263715, 141473, 171794, 245616, 1124, 208108,
    145637, 70902, 198775, 21134, 52847, 21261, 223911, 189317, 272392, 180298, 124403, 107858,
    108944, 96538, 111649, 138978, 205808, 240584, 22958, 31804, 175223, 279285, 72433, 280403,
    60493, 71758, 261631, 22220, 110598, 94480, 242018, 207389, 30104, 10434, 237584, 188307,
    306262, 180932, 54589, 10703, 199479, 34080, 100670, 23395, 175633, 185189, 87230, 230764,
    63777, 185907, 217171, 240270, 212173, 246121, 152316, 78193, 72895, 266683, 319612, 139186,
    125170, 87772, 42123, 303865, 271328, 295640, 43525, 252322, 190182, 272999, 50701, 99731]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [36313, 203135, 27233, 59017, 8219, 59091, 59113, 31739, 8369, 154532, 154022, 223597, 150863,
    51626, 32312, 118596, 59222, 25345, 58963, 60, 49822, 60964, 50006, 47350, 118164, 151990,
    77240, 136785, 101779, 107858, 48968, 158426, 205808, 43473, 254787, 316253, 306419, 190207,
    275361]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [79159, 25379, 49822, 60, 82194, 31739, 85130, 47130, 118596, 59091, 59113, 31891, 39457,
    212092, 185595, 240082, 8219, 223597, 47177, 198585, 48559, 102816, 263715, 165725, 40609,
    36331, 247, 107464, 245616, 39595, 198714, 35629, 224121, 52847, 118164, 72433, 189317, 10709,
    124403, 107858, 108944, 266683, 116228, 208109, 70683, 46195, 197460, 110019, 46004, 21710,
    50006, 172261, 30104, 237584, 116461, 10170, 204759, 53655, 34094, 23395, 180298, 87230,
    230764, 63777, 101779, 152333, 158400, 72895, 37625, 30771, 317037, 87772, 181120, 182426,
    148111, 260050, 252322, 50701]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [31653, 234881, 60, 49822, 35136, 59113, 70456, 115864, 59222, 31739, 8369, 70177, 189795, 1070,
    212489, 59500, 59017, 294987, 150863, 198599, 184093, 165490, 91231, 141473, 119183, 121,
    8389, 20804, 171794, 39672, 1513, 52591, 70683, 21261, 47350, 280403, 223911, 197099, 246121,
    111649, 138978, 205808, 102726, 21135, 224121, 71217, 222630, 118621, 33766, 108800, 204471,
    60964, 110598, 254033, 242018, 10216, 204757, 53653, 272392, 34080, 100670, 136785, 23395,
    87216, 63777, 97279, 203586, 212173, 152231, 30771, 139186, 317037, 196493, 274498, 98388,
    271328, 160416, 99731]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [36313, 8107, 28297, 203135, 27233, 27252, 58934, 154532, 154022, 47072, 8114, 123724, 32302,
    31653, 79159, 60, 49822, 25345, 58961, 236038, 184932, 51626, 32312, 8898, 85136, 293029,
    47275, 49934, 109788, 277748, 85174, 1404, 116782, 25565, 51827, 207703, 20393, 141193, 26311,
    59239, 745, 47350, 118164, 203335, 9221, 45816, 138218, 118181, 36629, 25815, 25447, 52359,
    198702, 247957, 9676, 27705, 128315, 52310, 21045, 221528, 80247, 74597, 231893, 39595, 1513,
    33247, 75053, 70683, 224121, 1466, 21400, 222630, 192772, 189862, 197460, 3296, 77963, 252722,
    37209, 23171, 278065, 158697, 146511, 77351, 23697, 91339, 237033, 52536, 130399, 110254,
    218538, 204625, 82684, 120521, 253995, 204759, 53653, 35980, 229556, 128338, 123434, 136325,
    72689, 34080, 182126, 12091, 158035, 87216, 232144, 103005, 4367, 260529, 63503, 97500,
    311605, 62849, 12803, 51058, 29963, 242637, 222765, 236008, 66373, 265458, 306016, 66570,
    204395, 141976, 325498, 43481, 133540, 309627, 226431, 266140, 122851, 118835, 235926, 114139,
    317736, 306427, 57622, 304062, 155884, 308948, 204405, 220902, 227009, 89982, 57961, 258794,
    99930, 273464, 79144]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [38, 204280, 58945, 20163, 223597, 150863, 204553, 571, 59036, 28494, 59113, 31739, 259541,
    122087, 94169, 50747, 100426, 1640, 26160, 61954, 266221, 129753, 280047, 313047]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [81895, 84745, 223597, 150863, 204553, 571, 20287, 221, 27440, 51746, 28731, 151173, 121706,
    109864, 259541, 122087, 59113, 31739, 47320, 21674, 70063, 31885, 50884, 28678, 71669, 102663,
    9934, 189853, 70652, 102639, 102642, 79852, 151098, 39752, 189337, 91291, 130017, 208347,
    208405, 13759, 174793, 325505, 155955, 270459]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [185595, 81895, 38703, 59091, 221, 27440, 51746, 223597, 204553, 28731, 122087, 109864, 100426,
    59036, 59113, 245616, 21674, 146622, 85107, 50884, 28678, 102663, 9934, 189853, 70652, 11148,
    70063, 118596, 94169, 141251, 206337, 181857, 61954, 80939, 152229, 62330, 249185, 164010,
    130017, 157015, 313047, 153495, 155955, 270459, 157466]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [212489, 84745, 35105, 8369, 20287, 27440, 51746, 150863, 571, 151173, 259541, 121706, 1640,
    28494, 31739, 171794, 47320, 112464, 189153, 50884, 28678, 71669, 9934, 70652, 102639, 53230,
    31885, 59222, 50747, 141251, 206337, 311443, 26160, 32533, 37627, 236964, 144575, 96900,
    54137, 13759, 129753, 174793, 28085, 325505, 153944]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [36315, 38, 27233, 38703, 58945, 20163, 58934, 60, 58961, 49822, 25345, 47072, 32302, 79159,
    154532, 8219, 121, 36331, 59113, 59091, 354, 28494, 185595, 94169, 51450, 109788, 36629,
    25447, 745, 85136, 47275, 32312, 118596, 231893, 204553, 25379, 245616, 8606, 211156, 59036,
    198585, 223597, 74597, 31697, 9676, 20290, 141193, 35652, 39281, 100426, 118164, 47248, 25815,
    705, 224121, 91339, 52536, 229243, 110019, 52174, 11148, 172261, 107464, 52359, 1513, 198714,
    75053, 70683, 212092, 33979, 204625, 82684, 3321, 184498, 37209, 102601, 208109, 46183, 52636,
    85344, 192772, 70598, 77963, 252220, 203551, 53351, 72604, 122087, 116463, 266617, 223067,
    26218, 278065, 96236, 186021, 47479, 158035, 274271, 276790, 49117, 11608, 70063, 39595,
    203335, 1404, 21366, 35629, 240804, 128315, 197460, 85820, 252722, 77240, 204759, 53655,
    35318, 229556, 71503, 191335, 163448, 169340, 72726, 40609, 101779, 232144, 29876, 80989,
    48968, 103005, 26844, 72847, 37627, 249925, 62849, 208369, 12803, 211972, 29963, 5103, 158490,
    235312, 317915, 309380, 177081, 43481, 193397, 241089, 226431, 319916, 319241, 309138, 89133,
    235926, 255148, 135709, 275361, 201682, 313047, 7679, 220902, 294229, 57961, 308085, 69179,
    18889, 58730, 198394, 100066, 276302, 268001, 268730, 25190, 273860, 319747, 79144]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [8114, 203185, 20216, 27274, 70036, 27252, 85130, 45771, 45726, 31891, 8898, 49934, 50745, 667,
    207973, 232330, 102816, 31955, 80222, 71393, 166214, 35856, 8422, 109876, 240082, 59834,
    33247, 145536, 52258, 240984, 54454, 23171, 123434, 26710, 208445, 180298, 62544, 246180,
    120836, 135512, 313639, 205652, 325525, 19950]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [81895, 203135, 28297, 8107, 184932, 203185, 8114, 154022, 8898, 109864, 27252, 51827, 92440,
    221528, 61954, 71393, 49934, 236038, 85107, 109876, 33247, 102663, 181857, 23171, 123434,
    105013, 179280, 266140, 114139, 273464, 256514]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [81895, 8107, 184932, 203185, 154022, 198473, 27274, 91177, 31891, 85130, 45771, 51827, 27252,
    45726, 102816, 207726, 181857, 71393, 85107, 109876, 118181, 240082, 247957, 33247, 83499,
    61954, 54454, 23171, 105013, 180298, 62544, 120836, 318094, 6817, 250911, 272910, 7215,
    114139, 281069, 243141, 205652, 325525, 239298]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [204280, 8107, 8114, 27252, 203135, 27274, 154022, 49934, 31739, 91177, 8898, 247957, 207973,
    182126, 234972, 179280, 135512, 114139, 304062, 204405]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [36313, 204280, 203135, 35105, 20163, 58945, 27252, 49822, 25345, 60, 58963, 8114, 123724,
    31653, 154022, 59017, 36331, 121, 31739, 8369, 198012, 59036, 212489, 50745, 49934, 143016,
    36629, 25447, 59239, 8898, 293029, 51626, 59222, 74597, 571, 234881, 171794, 79594, 280352,
    28494, 198599, 150863, 231893, 36559, 198702, 207888, 26311, 8422, 122003, 47350, 1640,
    219282, 118181, 52003, 70683, 237033, 218538, 136581, 118621, 103104, 53230, 204471, 20806,
    39595, 39672, 247957, 33247, 224121, 1070, 94473, 130399, 110254, 261136, 77963, 234939,
    144459, 21135, 1301, 27742, 168770, 168788, 189862, 259541, 254033, 77469, 158199, 37209,
    271246, 203581, 282837, 213134, 54552, 23171, 219557, 40222, 257687, 72689, 62721, 259676,
    151699, 248406, 31885, 1513, 9221, 116782, 52468, 52591, 27705, 9174, 222630, 3296, 151990,
    266642, 204757, 53653, 41252, 123434, 222420, 119183, 136785, 182126, 53825, 123194, 83685,
    91662, 40637, 152229, 13367, 236170, 158426, 167359, 147182, 4367, 260529, 63503, 47695,
    35738, 311605, 96705, 12680, 236008, 305008, 248447, 240737, 129753, 141976, 264338, 24399,
    254787, 43568, 308187, 309627, 170806, 235486, 322357, 211595, 306427, 149291, 89651, 227009,
    309198, 294107, 45243, 99685, 45259, 19464, 256844, 247811, 180184, 154488, 227920, 188230,
    285165, 99930, 309252]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [47072, 47615, 27274, 20216, 115782, 58934, 70456, 104133, 172, 70177, 85136, 109788, 94171,
    9049, 32907, 62756, 165490, 36737, 70496, 199443, 53284, 25426, 91158, 35652, 59500, 9316,
    75053, 39554, 93072, 2074, 80856, 278065, 229556, 112072, 272392, 208499, 208546, 266698,
    172622, 43161, 43286, 217626, 38635, 255964]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [84745, 27233, 8107, 28297, 236038, 47615, 47072, 154532, 121706, 85136, 58934, 25565, 52310,
    151002, 26160, 199443, 109788, 184932, 189153, 91158, 75053, 71669, 311443, 278065, 229556,
    72807, 224898, 66373, 89982, 258794, 247776]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [38, 47072, 28297, 58934, 27233, 20216, 154532, 59113, 109788, 51899, 85136, 52359, 32907,
    232144, 234990, 224898, 66373, 306016, 204395, 217626]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [84745, 28297, 236038, 47615, 154532, 35511, 20216, 51899, 70177, 70456, 104133, 25565, 58934,
    172, 165490, 70796, 311443, 199443, 189153, 91158, 25815, 59500, 52359, 75053, 26160, 80856,
    30121, 278065, 272392, 72807, 208546, 172618, 273905, 66373, 43286, 177167, 238459, 44076,
    153395, 270365, 161820, 38635, 197916]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [38, 47080, 27252, 38703, 58945, 27274, 32658, 25771, 136944, 59036, 51647, 28494, 45726,
    207888, 35551, 195, 8279, 217024, 115839, 109788, 31697, 51948, 32756, 35652, 51450, 141193,
    8333, 214117, 118596, 107466, 203224, 75037, 31891, 94169, 85130, 47145, 33544, 74599, 91177,
    241811, 85318, 245616, 129820, 48344, 48401, 204529, 247947, 275743, 82826, 192689, 240104,
    667, 223597, 705, 204553, 115974, 1301, 102816, 9298, 70683, 145536, 70443, 100418, 198686,
    207305, 47408, 46183, 46195, 9887, 166050, 121694, 52847, 28745, 31923, 10020, 27564, 1353,
    104475, 76157, 165690, 228247, 104165, 184945, 52258, 145637, 100382, 21366, 9155, 70483,
    47993, 48559, 82912, 1667, 9409, 240487, 38741, 110019, 29433, 154667, 273759, 39589, 9512,
    155077, 198775, 33623, 52411, 145947, 60680, 60717, 246203, 83100, 72433, 1712, 263715,
    198917, 204964, 190718, 77497, 156740, 71393, 53528, 206514, 157806, 116461, 223067, 96313,
    29046, 111265, 10703, 102072, 158214, 131354, 61200, 138474, 138499, 224224, 173818, 178992,
    80424, 131290, 146761, 53305, 189292, 22332, 120080, 229495, 61410, 144481, 30065, 212125,
    172261, 240984, 271897, 30104, 54420, 189317, 86232, 36859, 198110, 2449, 11210, 119005,
    54552, 249292, 172295, 199204, 224336, 47365, 229556, 146949, 217281, 212132, 23294, 11899,
    111360, 36952, 80883, 256628, 12000, 29340, 180298, 41298, 72072, 232144, 34296, 199114,
    12413, 37612, 236168, 50281, 77706, 63445, 73051, 120836, 37785, 26992, 199415, 172640,
    164029, 5141, 224716, 12956, 285172, 3078, 214244, 46004, 248783, 279285, 32496, 151897,
    10315, 10892, 104184, 110432, 21596, 216316, 94480, 281592, 3321, 203551, 207389, 274219,
    252722, 237584, 77240, 146144, 173957, 37260, 26222, 46095, 278065, 219557, 45903, 102800,
    230925, 205964, 112103, 142259, 29673, 13110, 138408, 229577, 97064, 212145, 97084, 199849,
    230764, 229281, 86931, 169398, 131851, 87242, 179116, 72787, 131860, 228993, 124357, 124395,
    2710, 53918, 144531, 131880, 93720, 101732, 47502, 223079, 131909, 107886, 81042, 13932,
    105232, 123667, 62570, 72895, 146415, 2888, 97453, 120774, 2915, 111969, 29939, 138456,
    122221, 147370, 46173, 54125, 276786, 41540, 169174, 269076, 167159, 39905, 50174, 60512,
    3239, 77893, 10943, 151928, 252220, 279492, 2130, 259577, 10518, 71961, 208165, 36921, 54657,
    94560, 53697, 31852, 26766, 71503, 208445, 232229, 163861, 211248, 117065, 232388, 155021,
    118355, 302796, 182302, 138681, 26844, 12392, 117308, 158400, 249813, 105295, 152437, 130581,
    207430, 12467, 46403, 111717, 61753, 231012, 55480, 12829, 41121, 97664, 246180, 78273,
    235094, 41609, 268306, 93583, 53295, 122083, 232037, 199788, 216404, 84976, 96392, 112239,
    83711, 107858, 116700, 101046, 135386, 142327, 319612, 218293, 216465, 208693, 35758, 208744,
    280527, 208773, 73159, 254154, 73182, 261786, 189748, 105684, 174972, 251937, 274287, 159056,
    41874, 91803, 300567, 34494, 159109, 98038, 325545, 236835, 301046, 87772, 216525, 109075,
    325559, 98082, 208910, 33032, 200235, 307897, 5288, 14567, 208925, 263891, 182426, 232782,
    14612, 64932, 325571, 64990, 287579, 51499, 65050, 65067, 139431, 176215, 296126, 323282,
    301898, 42182, 264075, 49155, 223162, 323006, 325586, 273799, 291476, 205330, 159646, 164341,
    42370, 276413, 225682, 5767, 320303, 139638, 109293, 159941, 236712, 285415, 302003, 98862,
    186593, 91978, 91989, 108372, 194748, 88233, 221923, 88253, 130042, 233317, 160306]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [233365, 197271, 56309, 289309, 245020, 196603, 305008, 319225, 317139, 42851, 209450, 238249,
    298746, 271580, 220346, 318006, 314523, 298133, 230771, 206453, 325492, 307514, 181549, 43525,
    193397, 167600, 113397, 320570, 272832, 16274, 16293, 250911, 155785, 67321, 241204, 213412,
    177395, 272916, 201541, 226581, 73757, 177435, 250998, 242978, 183848, 281530, 260050, 134011,
    94990, 228625, 95038, 230814, 325610, 304043, 57072, 136689, 217626, 270112, 229948, 312747,
    7239, 34714, 322382, 16795, 67844, 188699, 57255, 252322, 325617, 161410, 317678, 309655,
    296658, 219129, 260098, 16942, 57508, 323075, 190182, 285636, 155850, 317411, 135709, 325634,
    281074, 114375, 212772, 114446, 273010, 281164, 187597, 211600, 216724, 264591, 183025,
    114499, 34769, 268411, 264608, 7650, 313639, 201764, 267487, 80155, 284029, 74028, 235518,
    325649, 32177, 239744, 308342, 325673, 68232, 206300, 206932, 266021, 57817, 46752, 46772,
    252353, 315632, 68449, 7950, 76577, 168630, 301443, 273231, 31403, 227271, 278819, 187979,
    223342, 179929, 202352, 81697, 167714, 109530, 253737, 90473, 106762, 313663, 74207, 101309,
    218940, 248477, 31516, 243570, 18477, 103954, 309742, 295496, 99307, 312074, 180907, 58556,
    297448, 270736, 18728, 310847, 296650, 311259, 167894, 69119, 221251, 221291, 27165, 18889,
    101384, 321998, 90816, 316341, 265364, 18962, 247703, 265075, 27188, 108454, 245858, 239204,
    216149, 239231, 302941, 19287, 135091, 183346, 167947, 308461, 325691, 320712, 178552, 308472,
    162934, 285194, 325710, 38681, 51419, 100066, 325725, 325739, 101666, 20042, 240559, 273482,
    241604, 135287]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [28302, 25269, 75791, 28286, 20204, 25468, 20120, 198450, 35856, 8219, 203141, 148, 20216,
    129782, 192608, 101, 20322, 102545, 27335, 172, 48038, 82194, 206549, 27285, 33228, 142192,
    154331, 50760, 47130, 247, 20512, 144386, 45746, 109876, 404, 70276, 79243, 45771, 85278,
    36408, 75898, 74797, 31750, 59297, 240082, 280352, 39413, 8623, 249734, 213926, 85136, 224154,
    1114, 110069, 70063, 79305, 52584, 207726, 22190, 240407, 82776, 245081, 193971, 39672, 76962,
    163203, 52003, 283508, 59834, 70900, 21134, 183664, 60412, 110212, 59780, 142845, 9676, 21292,
    110333, 219241, 243872, 82684, 70148, 21350, 247956, 165701, 95266, 85617, 1375, 21439, 32729,
    52358, 208108, 35629, 52468, 45955, 52486, 1632, 118250, 118160, 156828, 28580, 776, 218645,
    71016, 180616, 9830, 180790, 85558, 76797, 80208, 166482, 10709, 184072, 121765, 49003, 51879,
    198714, 21562, 52770, 185685, 70574, 130487, 207992, 31955, 71258, 196378, 85854, 129413,
    124085, 199246, 204858, 124709, 276742, 4969, 50999, 268755, 204898, 232265, 61734, 232186,
    269320, 32706, 224136, 1511, 9218, 9540, 1126, 92531, 47284, 30000, 48054, 25691, 212514,
    75199, 102043, 163476, 124193, 232081, 175209, 33788, 100653, 2018, 172181, 143064, 286531,
    222208, 260764, 110883, 146805, 93440, 63044, 189217, 207405, 3491, 123924, 34038, 63085,
    219440, 185095, 131479, 120290, 22480, 289872, 240248, 175313, 71148, 188459, 217538, 62287,
    166231, 217171, 40673, 47511, 232244, 135470, 96634, 102121, 81097, 204347, 71181, 117429,
    155374, 22121, 87165, 4651, 245993, 52826, 155098, 91401, 168368, 96344, 204144, 95285,
    228888, 228380, 151950, 110875, 3362, 74934, 119129, 251894, 241943, 29604, 48841, 41252,
    10245, 158536, 296902, 11451, 163631, 41738, 185907, 186051, 22602, 103316, 93703, 48673,
    166578, 96538, 87327, 104810, 63401, 26937, 141660, 55442, 121826, 139077, 55673, 230961,
    218983, 32591, 132347, 307907, 246441, 254220, 254299, 237414, 196513, 310690, 204380, 282653,
    139619, 139680, 311773, 318187, 207216, 46609, 172888, 325752, 170164, 273905, 164520, 125766,
    248458, 323850, 274934, 238446, 296245, 295045, 209819, 129059, 170721, 317814, 135619,
    267406, 310002, 114139, 215517, 44046, 316642, 297235, 309163, 306064, 281088, 260129, 177651,
    177712, 308375, 259453, 262845, 227388, 99359, 173413, 99382, 196093, 211805, 322262, 267843,
    49310, 287478, 24964, 289760, 239859, 313258, 268133, 19354, 48281, 69685, 285896, 234792,
    276262, 69804, 302604, 212370]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [25234, 228145, 49813, 69934, 20161, 59207, 203173, 118946, 234886, 31728, 8389, 59106, 79847,
    100231, 198512, 301, 79221, 47264, 25920, 25595, 74713, 25820, 107442, 95795, 120427, 50745,
    130381, 95826, 249174, 102591, 189033, 33593, 40740, 35905, 84814, 92412, 1269, 212091,
    203365, 154801, 28895, 80533, 932, 277492, 54265, 278055, 71898, 219612, 30406, 119245, 4255,
    302873, 240923, 54249, 29107, 203389, 59931, 181828, 59843, 10812, 151382, 272220, 46026,
    175419, 72604, 230978, 168102, 129957, 291318, 290796, 29591, 171888, 239384, 168856, 116969,
    29312, 194453, 158514, 41695, 40260, 263456, 30465, 13517, 51048, 182243, 186663, 6030,
    298071, 67286, 43943, 325391, 89235, 291761, 187527, 256808, 308359, 190302, 90581, 99225,
    213513, 188091, 258649, 218956, 279049, 319036, 312161, 79126, 128218]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [20096, 25234, 207118, 8186, 32254, 39182, 31672, 104155, 32302, 324, 118946, 231895, 145143,
    8606, 78, 8389, 231934, 192624, 59075, 39235, 85238, 150918, 96248, 95795, 50775, 79684,
    31977, 196923, 94473, 154801, 100440, 54265, 72726, 82798, 109831, 50745, 70083, 8672, 1269,
    80533, 196323, 52206, 197003, 22380, 291318, 30189, 63611, 20456, 184090, 47339, 76137,
    151087, 100357, 9588, 9848, 10812, 33761, 269239, 151382, 248282, 196402, 230978, 206056,
    147511, 35703, 171902, 239384, 103212, 199572, 82315, 30465, 83234, 4255, 152378, 147387,
    63977, 81191, 41598, 155377, 148721, 295379, 231114, 313849, 142086, 167810, 320408, 322332,
    217444]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [20096, 25234, 207118, 8186, 49813, 32254, 228145, 59207, 39182, 188, 104155, 32302, 231895,
    145143, 8606, 31672, 301, 39235, 47264, 25920, 150918, 59075, 36640, 31728, 50775, 154801,
    54265, 248282, 102945, 30406, 33271, 82798, 27655, 1269, 76137, 100440, 80533, 196323, 181828,
    277492, 197003, 22380, 291318, 219612, 72726, 145160, 95826, 70083, 189192, 184090, 47339,
    151087, 102591, 129601, 932, 212504, 189033, 52206, 33761, 269239, 138295, 253963, 72604,
    230978, 206056, 290796, 171902, 239384, 116969, 199572, 30387, 76288, 82315, 4255, 51048,
    63611, 81191, 41598, 104306, 88894, 149171, 161254, 142086, 277182, 322332, 319036, 312161,
    217444]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [207118, 8186, 32254, 228145, 118946, 324, 31682, 8389, 79847, 234886, 59075, 301, 192624,
    198512, 8606, 82798, 47264, 25920, 279994, 31728, 74713, 70924, 47425, 95795, 203365, 79684,
    120427, 95826, 25411, 231910, 28895, 175286, 152167, 119901, 40740, 79756, 20456, 240923,
    249174, 54249, 91339, 21152, 100595, 932, 59954, 31977, 10508, 175306, 171902, 219612, 30406,
    2686, 11608, 35905, 28477, 96248, 9316, 47339, 166085, 59931, 203283, 10812, 269237, 151382,
    171882, 10102, 96354, 278055, 196402, 168102, 122511, 239384, 116969, 29312, 199572, 30465,
    232473, 211972, 71630, 174027, 313849, 275199, 183920, 235908, 185476, 202196, 130309, 99225,
    298622, 312711, 212884, 18936, 312161, 128218]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [207118, 58934, 79159, 25255, 20096, 51558, 20120, 35856, 32254, 69940, 39182, 8219, 198473,
    148, 8244, 36331, 28335, 203185, 188, 32302, 109800, 78, 82194, 33228, 118516, 59113, 185595,
    118954, 36394, 745, 79670, 144386, 70063, 20512, 47134, 45771, 109876, 231893, 79831, 392,
    45746, 145143, 8606, 240407, 59131, 39457, 240082, 52121, 174826, 82776, 144172, 85136, 35901,
    8558, 70924, 168363, 52279, 115936, 96248, 21107, 224121, 212092, 91339, 181842, 257317,
    208109, 35629, 9121, 95266, 185675, 82684, 39450, 26326, 92531, 22958, 118250, 118164, 76808,
    207320, 236107, 166214, 198714, 70888, 128315, 151087, 755, 110193, 116047, 31955, 175199,
    102863, 77963, 35318, 36370, 203335, 80258, 198625, 47339, 76137, 82982, 9447, 9848, 52206,
    31981, 33761, 208006, 219327, 179057, 75374, 175620, 53655, 62021, 55789, 11982, 124674,
    166231, 62544, 37625, 63546, 62849, 147387, 146622, 50322, 173772, 45953, 218191, 9574,
    163203, 151382, 21710, 60815, 131166, 138908, 22272, 116845, 72604, 54454, 301207, 174920,
    101772, 128262, 131589, 104232, 38827, 96236, 47479, 10709, 199494, 163448, 158039, 87230,
    100898, 55019, 3816, 12248, 206140, 155039, 63320, 2794, 236088, 61676, 32533, 21647, 211972,
    9243, 197460, 163259, 207360, 72413, 141337, 258741, 173496, 74916, 53153, 116826, 83499,
    286531, 94639, 61092, 257617, 30189, 147511, 100395, 72673, 26740, 34094, 13066, 94681,
    137941, 37370, 112174, 199572, 62178, 12085, 53844, 204858, 112305, 22602, 248828, 206430,
    103335, 225000, 30465, 50225, 103005, 51389, 108876, 120570, 83234, 232485, 287189, 37645,
    266683, 158457, 111206, 86778, 207209, 72306, 83879, 199382, 146655, 278185, 14159, 139274,
    223134, 325761, 317037, 5243, 278260, 298013, 312472, 186311, 250043, 269537, 280549, 280587,
    304534, 264057, 200407, 186508, 317108, 284342, 84200, 323518, 200429, 316589, 139680, 65862,
    254575, 160009, 160104, 200751, 46609, 321830, 231064, 235312, 306012, 267038, 135891, 181600,
    318094, 177062, 43481, 144878, 130160, 270032, 7215, 283471, 114139, 306064, 89541, 255148,
    255175, 308932, 281069, 164893, 38266, 183017, 89703, 315059, 210124, 50594, 273077, 201835,
    258488, 129277, 289616, 90260, 222879, 315407, 156127, 44947, 325525, 50701, 257365, 289760,
    234604, 115479, 128056, 325783, 58730, 267970, 135273, 315989, 47037, 276302, 119764, 268730,
    69804, 302604]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [28302, 25468, 20161, 20204, 198450, 39194, 101, 74569, 59007, 20216, 31750, 280352, 50745,
    52021, 51879, 81908, 213926, 32706, 74797, 224154, 59834, 9316, 116783, 207726, 70083, 142845,
    184090, 27657, 9218, 79684, 39764, 175240, 3425, 81097, 193971, 21350, 52358, 247956, 95988,
    9727, 218645, 80533, 60412, 142861, 11138, 185907, 96538, 147137, 41598, 404, 9540, 165701,
    81922, 222637, 80208, 21722, 175209, 54265, 172181, 196378, 10127, 157839, 151579, 10245,
    120290, 96981, 37423, 124709, 217171, 3936, 204699, 82315, 111603, 135470, 34329, 232186,
    318816, 186702, 76397, 50523, 205660, 251354, 99359, 99382]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [36315, 240044, 27233, 20161, 58961, 49822, 69964, 59007, 145135, 60, 25345, 32312, 36629,
    82262, 25379, 81947, 52021, 212305, 121, 25815, 135299, 59936, 3425, 154532, 211156, 145674,
    75053, 151193, 11148, 271451, 49117, 70122, 404, 20713, 193971, 9676, 27657, 84870, 207726,
    240804, 52536, 228886, 204451, 182117, 101779, 124709, 184195, 62582, 94717, 41598, 265671,
    240357, 267290, 215359, 279817, 306382, 243141, 205652, 251354, 162359, 150010]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [36315, 240044, 27233, 74569, 20161, 58961, 59007, 145135, 198450, 20216, 32312, 51879, 294986,
    52021, 154532, 25379, 81947, 211156, 116783, 79684, 59936, 80222, 39349, 193971, 145674,
    60412, 197003, 11148, 47450, 182174, 81097, 400, 9676, 27657, 165701, 207726, 240804, 52536,
    197212, 224203, 76797, 228886, 256614, 10127, 75358, 271451, 154749, 222419, 101779, 124709,
    232443, 93748, 135470, 94717, 72320, 87138, 55635, 76397, 94930, 243141, 205660, 251354,
    99351]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [36315, 27233, 25468, 20204, 58961, 49822, 69964, 39162, 145135, 20216, 51879, 52021, 9316,
    50745, 39772, 236045, 79684, 142861, 25379, 211156, 279994, 80222, 3425, 232330, 70122,
    231934, 145674, 217676, 52358, 247956, 9676, 50022, 76797, 11148, 204759, 234957, 81097,
    213926, 32320, 39343, 59834, 1513, 9218, 102601, 75053, 84878, 228886, 204451, 256614, 196378,
    275956, 313914, 206735, 75358, 116185, 124640, 3727, 185907, 11464, 120740, 96538, 50082,
    22013, 208238, 135512, 265671, 269730, 267290, 229956, 279817, 205652, 239730, 155898, 295540,
    135245, 183554]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [28302, 25234, 240044, 20096, 20161, 69940, 35856, 32254, 198450, 8186, 39182, 101, 8219, 20322,
    203141, 74569, 129782, 192608, 28333, 20216, 59007, 32302, 78, 188, 70263, 204100, 82194,
    31672, 185593, 31750, 224047, 70063, 95131, 231895, 45746, 59075, 144386, 51879, 75898,
    109876, 404, 50760, 39457, 74797, 47130, 8606, 280352, 206549, 27285, 109831, 51981, 130477,
    123609, 240082, 21107, 45771, 8672, 85136, 174826, 85617, 145143, 70083, 104155, 294986,
    224154, 94473, 193971, 257317, 116783, 26326, 165701, 48476, 76137, 183664, 154801, 1375,
    142845, 27657, 198627, 207726, 21439, 120646, 80533, 110212, 207964, 60020, 21350, 9540,
    35629, 22958, 224121, 95266, 28617, 60412, 82684, 85558, 76797, 184090, 1269, 70902, 173772,
    118164, 95988, 9727, 71016, 130489, 222637, 9588, 9848, 180790, 80208, 138908, 156955, 144202,
    38827, 81097, 247956, 9676, 92531, 118250, 52826, 70574, 102591, 197212, 212504, 36138, 31955,
    221593, 163203, 52206, 166482, 219327, 168448, 175209, 243976, 11138, 206078, 53655, 80654,
    11451, 204858, 72831, 222462, 232186, 63567, 9218, 198714, 1126, 60117, 45955, 151087, 196323,
    205901, 207360, 33761, 108800, 21722, 54265, 228380, 143064, 199457, 248282, 196378, 197003,
    72604, 110645, 10127, 157839, 21949, 111284, 26676, 10661, 219440, 72673, 254014, 53675,
    191257, 268551, 96981, 179270, 175451, 163450, 72726, 53844, 208534, 213586, 34310, 137261,
    49016, 135470, 34329, 96634, 152378, 32533, 138726, 165545, 236964, 40936, 107729, 117410,
    62849, 269320, 155377, 1511, 47339, 21134, 25691, 212514, 156659, 197460, 59931, 269239,
    204437, 71262, 82491, 95285, 228888, 22272, 11004, 129943, 199443, 110883, 146805, 93440,
    229507, 94639, 71898, 30189, 35703, 104232, 151579, 120290, 61149, 38837, 120717, 122582,
    94681, 219456, 141396, 124319, 229388, 141543, 119875, 158039, 87230, 142303, 4867, 63803,
    30387, 22602, 217171, 248828, 189829, 197643, 206431, 103335, 225000, 3936, 93703, 82315,
    105192, 93748, 40673, 121765, 268755, 108876, 83234, 147137, 63401, 4255, 79906, 37625,
    111672, 266683, 141660, 55442, 169490, 11597, 207209, 208398, 94717, 318816, 219755, 293074,
    280549, 276395, 98184, 254299, 104306, 322896, 186508, 196513, 204380, 272534, 311773, 160009,
    15432, 164520, 31083, 300715, 181600, 34643, 125766, 221954, 76397, 278419, 238648, 243068,
    283471, 161451, 259181, 309671, 44046, 306064, 44119, 50523, 281088, 210124, 205660, 223582,
    189614, 177651, 38309, 301431, 17673, 251354, 178007, 104362, 179939, 127475, 38497, 99382,
    325525, 267843, 287478, 289760, 322332, 245785, 282420]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [81883, 25269, 28286, 207118, 75791, 20120, 39165, 8244, 49813, 20205, 59207, 25468, 148, 8623,
    110069, 82776, 108752, 145160, 180616, 172, 52358, 96248, 1632, 36640, 218645, 157913, 51048,
    1114, 39672, 59834, 52468, 52584, 1592, 168072, 185685, 207992, 288254, 249776, 2018, 92762,
    168102, 124081, 22480, 219604, 100800, 186051, 232402, 137958, 81191, 230961, 254220, 5680,
    46609, 248458, 238446, 140312, 295045, 46876, 211805, 251637]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [25269, 207118, 58934, 198473, 148, 79159, 8244, 118516, 59113, 145160, 51867, 82776, 392,
    212092, 81947, 79831, 96248, 272328, 20872, 79670, 47306, 59375, 168363, 31944, 167243, 20512,
    33228, 50791, 28769, 82982, 189863, 85852, 62021, 222419, 34094, 158534, 100898, 36394,
    203335, 80258, 70888, 116228, 128315, 755, 145086, 224203, 102623, 59936, 31981, 10965, 61092,
    75374, 111263, 12248, 4281, 208369, 81189, 146655, 278185, 274390, 269537, 264057, 5680,
    200429, 46609, 235312, 223990, 43481, 133878, 281288]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [81883, 25269, 28286, 207118, 198473, 75791, 204289, 8244, 39165, 20120, 49813, 20205, 59113,
    79831, 108752, 272328, 172, 145160, 217460, 47306, 96248, 59936, 157913, 232478, 51048, 51867,
    9686, 52468, 232072, 212092, 52486, 36640, 168072, 207992, 218253, 249776, 2018, 10965, 92762,
    168102, 219604, 100800, 158534, 186051, 232402, 12248, 194335, 137958, 265582, 208368, 81189,
    98077, 250013, 274390, 254220, 317892, 248458, 56866, 281288]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [25269, 207118, 28286, 58934, 198473, 75791, 148, 8244, 25468, 20204, 20120, 59017, 59113,
    82776, 79831, 392, 96248, 145160, 142192, 20512, 33228, 1114, 52358, 59834, 218645, 31977,
    32706, 80258, 70888, 232072, 128315, 185685, 28769, 79684, 82982, 110333, 61092, 123924,
    62178, 186051, 30465, 204898, 4281, 269537, 46609, 321830, 248458, 140312, 305478, 201795,
    44708, 236777, 108472]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [207118, 58934, 39162, 20204, 25468, 51558, 20120, 32254, 8186, 20216, 78, 39194, 123587, 148,
    33228, 118946, 79243, 20512, 50745, 82194, 324, 31750, 8232, 247, 213926, 82798, 81908, 51879,
    231893, 70122, 240407, 32320, 236045, 404, 82776, 240082, 249734, 59575, 79305, 32706, 8606,
    280352, 196923, 9316, 70924, 84878, 192624, 20609, 145187, 181842, 279994, 59297, 181800,
    231934, 197449, 48357, 85136, 71016, 142861, 115936, 692, 70902, 35901, 145582, 218645,
    277688, 154624, 39764, 52275, 52003, 9121, 118160, 79684, 121642, 175199, 135298, 39343,
    247956, 208108, 21134, 45955, 95266, 243863, 294987, 217676, 59834, 165701, 953, 180790,
    76797, 80222, 59954, 214183, 31977, 229309, 144172, 96248, 91339, 151087, 100595, 71758,
    268755, 81097, 80258, 47339, 25691, 22958, 28580, 156835, 156659, 70496, 156452, 32472,
    198854, 10812, 165725, 172181, 22380, 3425, 266616, 174920, 123924, 124674, 12248, 236088,
    86791, 23699, 52358, 1632, 82982, 151382, 163476, 175240, 155131, 131166, 84938, 218728,
    230366, 95285, 207199, 206396, 275956, 71291, 61441, 281575, 40163, 257617, 166548, 35318,
    175286, 175306, 22480, 10779, 172407, 179271, 136817, 62178, 87230, 185907, 119901, 166227,
    189829, 214460, 204699, 12267, 120740, 96538, 232244, 34329, 112373, 147137, 295226, 102121,
    155306, 61734, 96869, 55546, 211972, 232330, 96886, 22121, 11608, 122666, 258741, 269237,
    110463, 261552, 53258, 196378, 146805, 122511, 10127, 71416, 207405, 30189, 35703, 47479,
    116185, 239384, 53675, 55827, 169552, 112140, 11982, 234957, 163448, 163631, 103212, 199572,
    208499, 129364, 3727, 2686, 3902, 217171, 225000, 204315, 105175, 30465, 108944, 211264,
    51389, 83207, 224837, 22684, 119260, 108876, 63401, 37645, 71181, 21647, 147387, 208398,
    26285, 97886, 325761, 271758, 278260, 132347, 169809, 14499, 232756, 5477, 179469, 303865,
    266871, 284342, 155435, 323518, 200429, 237414, 264157, 314347, 274068, 65854, 65862, 254575,
    302850, 46609, 172888, 66060, 112732, 231064, 172931, 308689, 305381, 323949, 186702, 273597,
    269730, 276440, 325793, 148549, 289991, 148721, 295379, 160839, 313849, 271597, 84467, 250938,
    305478, 160935, 275199, 309138, 283309, 183920, 229956, 324703, 306064, 255148, 311868,
    275393, 325820, 238873, 177575, 260165, 195671, 44708, 44772, 129277, 90260, 267630, 130309,
    99382, 156127, 248060, 50701, 18936, 239819, 46876, 49310, 320408, 24964, 115479, 313258,
    228044, 69685, 268003, 25190, 217444, 276345, 217928]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [28302, 75791, 35105, 25269, 35870, 69964, 192608, 48487, 79847, 198450, 48038, 82181, 101,
    45746, 109876, 143016, 25411, 95795, 35905, 95826, 145139, 8389, 198512, 211167, 47264, 70456,
    74797, 80387, 47425, 207726, 180616, 110069, 118267, 203283, 20928, 245081, 25920, 142845,
    243872, 21324, 206549, 102545, 142192, 120427, 1114, 79200, 35629, 128315, 130487, 71258,
    40673, 129782, 9218, 205879, 52468, 21152, 203365, 168041, 60412, 28950, 46279, 1941, 11138,
    188307, 51203, 10709, 185095, 71148, 40740, 232473, 96634, 232186, 193971, 39672, 9540, 92531,
    30000, 52584, 166085, 1466, 156828, 76962, 70574, 166482, 155098, 204437, 124193, 22962,
    228888, 77071, 85854, 229507, 173847, 3491, 129413, 96236, 208270, 240248, 175313, 172364,
    41738, 26784, 40256, 117199, 175479, 111603, 50999, 135470, 83234, 232265, 71630, 132396,
    98184, 293119, 287335, 98231, 292908, 159578, 139680, 240663, 164520, 92896, 272761, 275135,
    279817, 281088, 260129, 251354, 267843, 287478, 268135, 302604]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [74549, 8114, 217023, 79159, 25255, 20096, 35856, 69964, 35105, 8219, 59113, 36331, 109822,
    47130, 70063, 109876, 212092, 32302, 70018, 59131, 79831, 48379, 20713, 100440, 203283,
    145143, 9218, 145411, 755, 20163, 47177, 50022, 39554, 128315, 243872, 33761, 208006, 144386,
    70888, 21107, 26326, 35629, 93005, 9700, 110193, 197460, 138185, 82684, 76808, 236107, 61890,
    131266, 144086, 77963, 11138, 10709, 199494, 206140, 155039, 62544, 62849, 77793, 198625,
    1126, 92531, 218191, 21710, 74916, 22272, 13006, 286531, 135870, 75358, 75374, 173847, 128262,
    96236, 34094, 213572, 37370, 158039, 112305, 206430, 166578, 78123, 50225, 103005, 152347,
    83234, 138978, 167359, 86778, 14159, 141786, 5243, 64801, 64821, 98414, 317108, 65256, 159572,
    215064, 265671, 130160, 267290, 279817, 308932, 258488, 44947, 150031, 19950]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [28302, 79159, 25255, 20096, 25269, 35856, 198450, 39182, 101, 59113, 8219, 28335, 109800,
    48038, 32302, 102545, 392, 47130, 45771, 95795, 70063, 109876, 45746, 59131, 207726, 75898,
    145143, 74797, 85238, 224154, 100440, 82684, 144386, 48379, 245081, 193971, 9540, 118250,
    80533, 138185, 79200, 26326, 243872, 155098, 33761, 11138, 142192, 85175, 142845, 21350, 9218,
    70888, 1126, 92531, 35629, 70574, 197460, 9848, 31955, 52206, 1941, 77963, 3491, 10709, 71148,
    135470, 152347, 232186, 34402, 1114, 198627, 128315, 130487, 196323, 110333, 166482, 207360,
    75199, 175209, 3285, 206026, 22272, 286531, 75374, 241943, 128262, 147511, 96236, 185095,
    120290, 34094, 96981, 72726, 158039, 41738, 124709, 22602, 103335, 82315, 40673, 111603,
    62544, 83234, 169490, 139077, 318816, 98184, 98410, 139680, 160104, 200751, 321830, 272761,
    130160, 231114, 275135, 114139, 279817, 309163, 89703, 260129, 210124, 177651, 258488, 308375,
    251354, 44951, 267843, 287478, 135273, 302604]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [74549, 8114, 240043, 25255, 35105, 69964, 48487, 272307, 70008, 109822, 79847, 95795, 8695,
    47425, 59101, 59131, 20163, 74797, 571, 128315, 31676, 143016, 141204, 8672, 8898, 130374,
    102545, 9218, 180616, 118267, 129778, 8389, 20713, 26041, 79200, 1124, 205879, 93005, 9700,
    203283, 21324, 61890, 85692, 199494, 40673, 70456, 145139, 230879, 244791, 145411, 21292,
    110193, 28950, 76808, 130998, 206352, 46279, 60493, 22962, 141473, 144086, 10709, 199479,
    100670, 240270, 97279, 232473, 96634, 4255, 23694, 92412, 70890, 101687, 198625, 166085,
    39554, 21152, 237033, 183671, 175223, 280403, 21722, 146734, 74916, 206026, 206753, 75358,
    173847, 188307, 272392, 23359, 213572, 77566, 175479, 246121, 135470, 77673, 152378, 71630,
    235612, 77793, 139186, 158952, 141786, 125170, 293119, 316781, 109363, 287335, 64821, 98341,
    98414, 257213, 159572, 240663, 217591, 164520, 94822, 271328, 265671, 293398, 136041, 279817,
    272999, 258488]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [204280, 8122, 58934, 35105, 20163, 20216, 92352, 25769, 129778, 59036, 28494, 35533, 172,
    20290, 49469, 28433, 145173, 28402, 51165, 49934, 36559, 25602, 29098, 8422, 143016, 26311,
    224047, 51911, 59222, 20804, 28474, 115875, 36394, 70177, 50747, 70456, 70539, 231893, 51899,
    240468, 35569, 115974, 180607, 171794, 84814, 47187, 59417, 256045, 253912, 27350, 9049,
    80387, 150863, 571, 52003, 48344, 46183, 165490, 59820, 224121, 25961, 39554, 1632, 21292,
    183671, 145602, 1301, 71217, 83005, 110256, 92412, 21261, 29111, 93005, 70742, 203262, 38891,
    218645, 47743, 231976, 59925, 240487, 32915, 93072, 198775, 33660, 52468, 21377, 110193,
    79367, 80258, 184093, 9121, 203283, 104165, 93063, 118621, 52411, 33593, 94381, 1511, 50022,
    101687, 145637, 33685, 29433, 31977, 218250, 108911, 141305, 39966, 280403, 218658, 142522,
    40411, 141473, 85692, 229483, 138294, 199443, 218218, 254035, 77469, 206396, 77100, 157659,
    166548, 54563, 54589, 217998, 55812, 32472, 100738, 100472, 173505, 166626, 208118, 218728,
    221650, 171880, 95285, 60944, 75235, 244579, 11711, 204471, 2074, 157899, 110598, 256614,
    76230, 163333, 223911, 180640, 116863, 110424, 274219, 75358, 169266, 142903, 165522, 194243,
    26218, 247998, 23157, 199222, 241623, 146215, 79394, 222403, 171916, 152214, 123434, 272392,
    111360, 214314, 173994, 182126, 137317, 41298, 2570, 229281, 41350, 63186, 77566, 193336,
    101823, 121758, 29878, 239431, 120740, 223079, 172618, 80795, 292565, 155342, 147294, 34377,
    112499, 122203, 71586, 61778, 103526, 100714, 219528, 175223, 33766, 83421, 60498, 100491,
    206617, 217246, 3274, 146761, 3296, 151990, 242018, 266286, 11751, 54398, 50946, 85854, 61342,
    10434, 1834, 234939, 203581, 188307, 22445, 54556, 23171, 47479, 55789, 116914, 61151, 80654,
    172407, 100670, 138913, 80883, 213572, 296888, 105006, 11409, 290729, 245127, 296900, 119875,
    30325, 3585, 163638, 138648, 78055, 30342, 54995, 29822, 186059, 122625, 225000, 212173,
    199277, 30506, 23519, 13428, 151625, 12392, 22684, 22698, 242177, 152358, 13482, 63445,
    180988, 103020, 4336, 12462, 281639, 111778, 137354, 169421, 221791, 248749, 147197, 259676,
    219508, 111843, 283235, 86650, 22840, 182234, 10812, 218677, 259491, 61890, 268533, 39989,
    248251, 40084, 95533, 48122, 271246, 48630, 229520, 151579, 30235, 10779, 274115, 141515,
    11974, 53778, 2499, 199246, 53792, 53825, 208499, 143815, 53879, 12210, 2710, 103358, 203586,
    181031, 212177, 46151, 146356, 175489, 50225, 259079, 241975, 199307, 268755, 13953, 120574,
    13500, 102123, 147182, 124790, 105338, 246291, 147215, 263154, 266698, 197671, 235553, 154760,
    100508, 259537, 54359, 291325, 166221, 41294, 54902, 277298, 213366, 172573, 61693, 205808,
    281602, 259688, 105432, 64018, 271103, 143185, 64044, 85022, 252554, 300533, 285337, 318816,
    298487, 109019, 231544, 237309, 139186, 164097, 315237, 164112, 158952, 175872, 139286,
    200005, 221827, 109607, 41865, 125170, 92891, 221871, 208795, 105808, 208822, 188551, 159172,
    318841, 318128, 64561, 263876, 269514, 325296, 5292, 42073, 286597, 306713, 166248, 232728,
    280569, 323793, 218824, 137468, 191632, 259109, 196470, 159440, 311692, 132599, 257455,
    132608, 225504, 266821, 323286, 209007, 256881, 98388, 308582, 316081, 84204, 139564, 176345,
    322470, 310217, 152920, 237208, 309473, 87861, 42463, 132759, 109706, 304949, 132769, 245504,
    15023, 220152, 87927, 194710, 317903, 135512, 250302, 229666, 325829, 303689, 200852]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [73520, 305381, 271328, 309907, 306012, 181232, 112843, 220202, 214053, 34617, 56309, 78508,
    75664, 135548, 265221, 281859, 226119, 269640, 238220, 309996, 6202, 160416, 181272, 42921,
    172963, 92940, 122748, 309560, 321929, 284914, 280802, 56517, 120892, 43161, 200938, 287811,
    276862, 43313, 254693, 235396, 325855, 6511, 316196, 244158, 206258, 318603, 137670, 201110,
    295640, 196673, 300822, 298200, 295025, 24399, 177168, 113376, 264357, 206476, 177200, 264382,
    212694, 311535, 222010, 211490, 39043, 66893, 142977, 38003, 254935, 285547, 264450, 309604,
    153254, 187187, 160578, 94060, 286163, 226323, 276916, 292161, 155741, 67177, 226389, 38065,
    135618, 299429, 309138, 288363, 89089, 309633, 243003, 174440, 215412, 209896, 134052, 170901,
    57038, 174493, 126711, 247186, 16727, 121053, 308899, 284500, 89371, 233931, 311148, 136041,
    309657, 34739, 44119, 317734, 114340, 270207, 272999, 149291, 295842, 317863, 303668, 44514,
    305712, 68263, 270365, 320155, 262635, 161802, 188810, 129249, 258454, 202055, 324015, 238960,
    297407, 223342, 90383, 31438, 68684, 90432, 79544, 109530, 253737, 90473, 18194, 115178,
    251410, 270634, 309725, 181368, 181561, 218940, 165207, 202498, 222879, 325868, 295496, 99307,
    243640, 295693, 180907, 68989, 44925, 45062, 243706, 221291, 150048, 183320, 34940, 104009,
    115295, 282393, 196093, 294847, 305057, 211797, 300218, 244710, 322262, 162645, 275864,
    216125, 49341, 239187, 45259, 275654, 216149, 135074, 19340, 118043, 115562, 273772, 107161,
    174648, 286216, 309452, 69479, 25103, 268473, 227920, 46985, 204069, 188256, 253656, 94349,
    162886, 104104]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [8108, 25271, 228145, 28284, 78, 198450, 39162, 25468, 25436, 59017, 118149, 32694, 27274,
    136948, 35586, 27335, 141152, 272307, 101, 45726, 108568, 35136, 59207, 219207, 109822, 31682,
    93273, 59174, 115864, 118946, 8389, 95472, 116000, 91158, 70126, 59254, 115929, 104133,
    240064, 206982, 20472, 33471, 141204, 95871, 8606, 59500, 143479, 104449, 248628, 324, 8898,
    60104, 224136, 110347, 20539, 31885, 35626, 70796, 28864, 224074, 421, 240923, 48013, 198714,
    145692, 33665, 705, 74678, 9316, 1124, 208108, 207310, 189038, 279478, 70518, 178991, 198702,
    198686, 272323, 32375, 39634, 110254, 79670, 110356, 52358, 59577, 21152, 103085, 198657,
    120625, 28507, 247956, 21366, 52591, 21134, 213633, 74852, 100418, 27576, 47346, 52770, 52826,
    142214, 104475, 45994, 32408, 237480, 28950, 35668, 178963, 70496, 102764, 197099, 230470,
    37527, 144121, 217461, 39672, 151224, 156828, 1079, 271068, 36737, 9609, 180762, 26440, 21596,
    147495, 2372, 38999, 31852, 23416, 129431, 155021, 124917, 53936, 111595, 256056, 39012,
    199355, 154116, 249832, 32320, 1114, 39589, 203328, 47398, 3090, 102361, 47284, 70900, 151137,
    48054, 52416, 151382, 214257, 181981, 166617, 60831, 35303, 230366, 100639, 228888, 123446,
    118321, 237507, 3336, 206735, 3391, 130551, 120448, 53466, 1853, 173847, 276706, 163809, 2418,
    261506, 26224, 26242, 208270, 10738, 71977, 224553, 23306, 182047, 116969, 29312, 75485,
    55950, 40256, 232420, 40699, 138683, 179321, 266709, 78193, 175558, 208323, 40917, 248323,
    235579, 136352, 111877, 80039, 145891, 154779, 28580, 131144, 71771, 22972, 46026, 1762,
    11684, 95739, 71828, 63050, 85838, 229495, 53484, 246233, 199184, 237529, 35702, 124635,
    35318, 53675, 120717, 229569, 291656, 175633, 33834, 224649, 131860, 105175, 12347, 237672,
    13942, 232473, 285965, 117347, 83776, 240584, 237560, 32546, 111836, 244044, 136139, 131755,
    146527, 223433, 97601, 300485, 23793, 191651, 236900, 193552, 65022, 152879, 5483, 132670,
    274553, 152941, 174082, 316927, 304985, 24019, 148274, 93946, 322074, 225798, 139820, 66373,
    189392, 37964, 220227, 245021, 125740, 112947, 88372, 176813, 280942, 192185, 165970, 189425,
    256755, 180514, 292665, 290436, 268392, 7215, 57174, 297256, 89588, 164876, 302471, 302667,
    210249, 264865, 82387, 253347, 227310, 278903, 315917, 247601, 307360, 122968, 244301, 24874,
    284958, 18936, 69225, 196100, 311544, 239231, 19295, 308472, 323931, 315658, 25079, 35054,
    19602, 234712, 212464, 188244]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [92288, 75791, 55, 8156, 58947, 206549, 92699, 20512, 25380, 247, 59106, 31728, 102649, 80373,
    95826, 27439, 8359, 293038, 47970, 20633, 120427, 118190, 266576, 35905, 74713, 94171, 245795,
    198512, 154788, 71117, 60411, 154667, 193498, 95795, 129820, 121694, 35255, 1543, 1065, 91347,
    151777, 154599, 60198, 1094, 36840, 124603, 190581, 53736, 214446, 30465, 286375, 208319,
    245081, 77819, 28749, 203407, 228249, 60182, 206353, 50174, 163476, 168094, 96344, 4825,
    128327, 93572, 50206, 163493, 213134, 23072, 130772, 10684, 175286, 199018, 182273, 188459,
    217538, 251927, 165856, 246271, 135470, 147122, 4255, 284806, 111917, 164509, 283711, 307549,
    276182, 177029, 187173, 213948, 301372, 190149, 258277, 149748, 308037, 162023, 310827,
    214075, 313145, 18871, 18926, 35447, 223362, 178643, 309092, 197928]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [207118, 92288, 20096, 58984, 69964, 27324, 70022, 59269, 123724, 213926, 20512, 74597, 20505,
    280352, 20204, 247, 144172, 198481, 183650, 59537, 59528, 173460, 70890, 35905, 27509, 129690,
    145947, 20777, 33979, 91347, 9738, 124603, 222420, 80412, 94171, 35205, 211197, 594, 35255,
    154599, 135313, 20928, 224430, 93572, 231461, 271519, 203637, 346, 48552, 76105, 110011,
    35901, 168055, 131018, 191162, 46003, 46245, 50174, 163476, 206026, 175620, 80608, 23072,
    146197, 29605, 10684, 175286, 63742, 199494, 30465, 242164, 54032, 63381, 4255, 253557, 62743,
    11529, 168864, 246399, 113096, 89679, 173224, 308977, 292327, 321776, 284118, 196050, 222582]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [20096, 58984, 69964, 75791, 20512, 213926, 247, 142192, 102649, 25380, 198481, 27439, 183650,
    95826, 280352, 80412, 293038, 47970, 9784, 59106, 120427, 84878, 145411, 35905, 1543, 129690,
    74713, 207905, 198512, 59428, 151777, 239384, 10793, 222655, 193498, 147666, 346, 245081,
    154788, 77819, 237033, 95266, 25869, 1094, 287164, 145947, 241902, 240232, 10684, 53736,
    229388, 214446, 248406, 95795, 203231, 59834, 70890, 205879, 76105, 228249, 9409, 46247,
    50174, 163476, 131288, 26148, 242112, 197085, 190581, 80608, 130772, 175286, 199494, 188459,
    217538, 93703, 4255, 104864, 35738, 256949, 269730, 140070, 133638, 201398, 149047, 292327,
    255613, 310827, 300092, 188021, 183990, 313258, 178643, 197928]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [207118, 92288, 20096, 58984, 55, 69964, 75791, 206549, 27324, 25534, 59269, 123724, 74597,
    20505, 280352, 70022, 27439, 59537, 293038, 47970, 173460, 198481, 27586, 59106, 27509, 91347,
    124603, 175620, 224579, 53736, 59157, 80412, 96181, 35255, 110011, 154599, 9738, 60182, 60198,
    135313, 224430, 93572, 231461, 222420, 214446, 48330, 198512, 211197, 211178, 48552, 76105,
    35901, 71117, 104515, 60411, 36138, 1094, 20928, 46003, 46245, 206026, 50206, 156741, 116873,
    213134, 23072, 10684, 175286, 199494, 112145, 96402, 188459, 30465, 63381, 284806, 203637,
    11529, 168864, 302288, 179636, 113096, 259808, 277884, 127121, 196050, 18926, 178643, 222582]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [20096, 27252, 31653, 74549, 207118, 69940, 39162, 25436, 69964, 51558, 27324, 59017, 35511,
    32694, 76742, 121, 192669, 47615, 25534, 123724, 47962, 20204, 35136, 82742, 109822, 31739,
    212489, 20520, 33544, 59239, 70148, 95472, 31885, 118946, 115868, 104133, 91158, 74597,
    189001, 8486, 116000, 20509, 280352, 20713, 421, 189795, 59500, 555, 123608, 224074, 231934,
    8898, 151087, 20652, 84878, 181885, 29141, 135298, 70888, 198625, 70683, 1070, 237033, 283136,
    60295, 52591, 21135, 21152, 1667, 95957, 110254, 217076, 80228, 151137, 31804, 27576, 47350,
    21190, 130998, 10277, 53284, 39672, 96248, 27705, 35901, 95981, 110129, 36737, 70483, 212305,
    248669, 37209, 41252, 198528, 9221, 82912, 21105, 76105, 110011, 95717, 191162, 9572, 20928,
    145951, 46003, 124132, 143053, 145699, 248282, 33708, 204757, 45903, 169035, 124640, 232396,
    208546, 152231, 266709, 246276, 253557, 63503, 112464, 311404, 213633, 45950, 145453, 82980,
    33665, 163476, 108800, 265277, 40418, 147436, 80856, 297685, 313914, 274242, 259535, 213134,
    154942, 120488, 53627, 109578, 228345, 219557, 40222, 197097, 72693, 34080, 138570, 166745,
    97040, 199572, 123194, 146322, 80939, 147594, 206174, 143181, 4264, 295220, 118794, 249425,
    35738, 52697, 222630, 163225, 168159, 206704, 61163, 157687, 144086, 86138, 129697, 50054,
    246067, 261080, 30121, 163809, 276509, 271519, 146197, 40579, 11301, 199494, 169552, 136331,
    94586, 103171, 23416, 119190, 87216, 129364, 216359, 103240, 208647, 80716, 206430, 302792,
    54032, 232443, 280495, 103383, 246121, 237672, 141630, 72181, 108876, 62570, 4255, 103487,
    12467, 4367, 143095, 128468, 12596, 143495, 156716, 96697, 156801, 22040, 30771, 137365,
    290358, 132233, 269397, 141784, 64367, 194471, 175985, 218796, 281683, 172724, 132407, 200277,
    132494, 132500, 181158, 232778, 196460, 64879, 264039, 5571, 264089, 301668, 284847, 174082,
    42436, 65533, 106327, 200557, 316826, 24019, 273905, 325441, 66373, 250450, 51293, 209490,
    213196, 258055, 200985, 165970, 113287, 264338, 294186, 80089, 177167, 120931, 181304, 6795,
    313397, 272790, 92079, 73654, 282034, 140680, 134086, 235486, 317678, 7374, 95568, 260093,
    44076, 121076, 306427, 164930, 17436, 81697, 290221, 284958, 234434, 263001, 19009, 288125,
    38635, 45275, 99731, 107210, 312837, 19464, 247792, 256844, 298342, 180184, 35054, 19602,
    99915, 45447, 45471]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [8108, 198450, 58947, 78, 25468, 39192, 27335, 80363, 8205, 27274, 141204, 8606, 94171, 59655,
    217461, 8234, 324, 32320, 33471, 60104, 59834, 9316, 1405, 70796, 211197, 178991, 48552,
    96187, 203328, 129690, 9462, 21722, 204451, 40699, 48013, 110356, 52358, 247956, 180362,
    104475, 154599, 9565, 26399, 189038, 53216, 175633, 55267, 240584, 168864, 70126, 47398,
    59575, 85472, 197471, 70496, 175240, 35303, 110589, 124603, 130551, 2372, 281373, 26224,
    71961, 53675, 71533, 129431, 208523, 40256, 204699, 78193, 34329, 21970, 63381, 117405,
    154116, 34494, 43294, 288665, 261304, 195423, 119424, 315917, 311544]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [36313, 74542, 203135, 58947, 25347, 60, 32254, 166045, 8205, 49822, 58963, 51626, 25447, 59140,
    234881, 118537, 59655, 175199, 36331, 118181, 115937, 47646, 204451, 154022, 79594, 52680,
    33247, 218203, 53230, 191301, 151699, 70122, 404, 59131, 48013, 198702, 96187, 70916, 70796,
    9174, 218538, 63044, 3425, 136785, 129431, 232155, 142721, 182196, 283539, 168864, 265671,
    141965, 43286, 126060, 238459, 261304, 279817, 195623, 247332, 252181, 294868]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [36313, 203135, 198450, 78, 25347, 60, 32254, 20120, 166045, 27274, 217461, 59655, 59834, 94171,
    9470, 184943, 26399, 129690, 234881, 79594, 9784, 70496, 204451, 62756, 404, 144172, 52680,
    92398, 52358, 198702, 9512, 247956, 178963, 53230, 53653, 3727, 40699, 324, 32706, 20609,
    39595, 203328, 9316, 144459, 33247, 70924, 22332, 63044, 3425, 54420, 256534, 2372, 174920,
    207405, 23195, 234957, 175633, 124674, 2720, 2739, 136266, 77706, 240584, 146448, 229722,
    265671, 43286, 176764, 235380, 183920, 217626, 279817, 247332, 312234, 304223, 150400]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [36313, 74542, 203135, 80363, 58947, 25347, 8205, 166045, 25468, 27274, 51626, 217461, 47176,
    59655, 154022, 234881, 118537, 79594, 1405, 129690, 47646, 70496, 70423, 48013, 52680, 189038,
    53216, 75304, 231461, 142556, 40699, 70126, 198702, 96187, 70796, 59575, 9174, 224181, 218538,
    9982, 178963, 110589, 191301, 22332, 63044, 54420, 157871, 136785, 129431, 72721, 40256,
    232485, 11482, 283539, 40974, 72268, 73021, 43294, 238459, 261304, 195423, 222288, 315909]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [20096, 27252, 20120, 78, 198450, 69940, 39162, 69964, 58984, 27274, 20204, 39192, 228161,
    32694, 109822, 20512, 115929, 118946, 94171, 35136, 213926, 141204, 81910, 8389, 324, 80412,
    8234, 74597, 217461, 404, 421, 32706, 184943, 70122, 224074, 59500, 248628, 165701, 20539,
    32320, 8606, 280352, 20777, 59834, 70924, 84878, 183650, 79645, 39343, 283136, 9784, 95871,
    76778, 157515, 109935, 8898, 144172, 45994, 26399, 144410, 135298, 1124, 151087, 104475,
    33612, 60282, 70850, 9462, 29137, 705, 47346, 1667, 253252, 129690, 212305, 20609, 115936,
    52358, 208108, 21134, 213633, 21152, 953, 47177, 92398, 9316, 59575, 243863, 237480, 287164,
    178963, 70496, 145947, 219305, 1935, 231934, 70890, 35901, 237033, 25869, 22220, 155021,
    40699, 82912, 102361, 76105, 31804, 52826, 107565, 178945, 80222, 156452, 198854, 131354,
    50174, 91231, 224430, 204451, 158198, 123446, 313914, 130551, 124640, 147594, 118794, 271909,
    146509, 247956, 100418, 9572, 151382, 163476, 21722, 131384, 173818, 151417, 147436, 33788,
    118985, 61923, 179221, 155185, 229495, 207853, 206514, 256534, 276499, 29046, 41252, 240232,
    208165, 208270, 239384, 278019, 169552, 34080, 175633, 222655, 199849, 3637, 41399, 204699,
    55267, 63320, 131512, 138683, 256056, 266705, 40837, 77662, 34329, 96617, 77706, 175558,
    240584, 49051, 266452, 35738, 62756, 263476, 80039, 248406, 40376, 157687, 46247, 197085,
    110589, 53258, 206735, 47757, 136242, 71416, 2372, 173847, 271519, 29605, 219557, 23195,
    175286, 10245, 26721, 63742, 120717, 199494, 208445, 13066, 234957, 229388, 62178, 41330,
    232396, 3727, 123194, 193479, 53918, 3902, 206430, 105175, 280495, 119260, 78193, 62570,
    77673, 63401, 4255, 138978, 211298, 103487, 34341, 248323, 249425, 253557, 12608, 259315,
    253696, 141784, 300485, 281407, 281683, 219856, 14507, 246439, 42123, 246469, 132500, 196460,
    64879, 236900, 261935, 321305, 319817, 179469, 232906, 186518, 188620, 42436, 65533, 157072,
    24019, 93946, 256174, 308689, 229722, 305008, 306943, 269730, 298412, 242887, 56553, 24299,
    319881, 165970, 264338, 310062, 254819, 280102, 92079, 262266, 73654, 177340, 149047, 183920,
    89202, 134086, 205517, 324703, 16795, 38243, 119424, 134195, 257258, 44051, 117783, 295429,
    89679, 308977, 264805, 292327, 259252, 17556, 74079, 202017, 323013, 255613, 307360, 284118,
    24874, 263001, 18936, 19009, 311544, 268114, 244341, 99731, 319438, 313258, 25058, 25079,
    247809, 222582, 256939, 25130, 309252]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [8108, 228145, 38703, 25271, 25436, 32254, 35586, 25913, 102649, 25468, 108568, 224027, 27335,
    116000, 91158, 51450, 207905, 35905, 95795, 198512, 20509, 247, 95826, 79585, 293038, 85130,
    33471, 192689, 70796, 145411, 9409, 28950, 75113, 110347, 52206, 240923, 47970, 178991, 39634,
    74834, 59207, 272307, 31682, 74713, 224136, 45922, 52591, 27705, 9609, 26440, 208323, 136948,
    203328, 21366, 166085, 1543, 95266, 230391, 180616, 189038, 204437, 203511, 53216, 207389,
    155249, 71977, 197099, 55950, 93703, 232420, 193498, 154116, 48013, 47398, 198714, 3090,
    35626, 205879, 151137, 21400, 52770, 145692, 271068, 102764, 131144, 46279, 214257, 168368,
    10897, 21596, 118321, 146805, 147495, 63050, 110717, 40222, 22480, 23306, 182047, 291656,
    217326, 124917, 40256, 54032, 111595, 237746, 137277, 135470, 225045, 117405, 104864, 311672,
    176254, 139453, 316554, 147977, 139589, 314782, 174082, 244917, 265671, 256755, 180514,
    261304, 67534, 57174, 144043, 255581, 247601, 122968, 69225, 35054]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [25255, 47072, 25293, 31653, 74549, 207118, 25436, 32254, 38703, 59017, 31739, 121, 33228,
    115864, 91158, 31885, 1070, 123724, 31676, 20713, 189001, 228181, 59131, 9738, 9409, 20509,
    203328, 47425, 95981, 58945, 294987, 9512, 145536, 27705, 39634, 46003, 124132, 95472, 96248,
    198625, 80228, 52591, 31923, 85418, 222630, 20923, 110254, 70483, 130998, 10277, 60512,
    223392, 74916, 53216, 37209, 197099, 199572, 208546, 206174, 143181, 63503, 199727, 21105,
    70900, 151137, 145453, 108800, 144086, 22332, 33708, 146805, 204172, 274242, 163809, 186012,
    120488, 40222, 72693, 103171, 87216, 103240, 169398, 46137, 54032, 80989, 108944, 108876,
    4281, 83776, 12467, 4367, 12596, 137365, 175985, 278260, 182436, 181158, 280602, 311670,
    141859, 225639, 265671, 294186, 272790, 7270, 279817, 164930, 247332, 288125, 293841, 255964]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [25255, 47072, 74537, 74549, 38703, 32254, 25913, 102545, 231882, 33228, 102649, 35905, 95893,
    145411, 8383, 20713, 58945, 33471, 204553, 27705, 70018, 51450, 31750, 594, 85136, 245800,
    272307, 203328, 28950, 75113, 136944, 247, 59131, 223963, 45922, 70902, 166085, 31923, 85418,
    9409, 74834, 60512, 190718, 199572, 208323, 85130, 20509, 193437, 60117, 47425, 198686,
    180616, 70483, 76808, 59842, 130998, 204437, 168368, 261631, 263715, 74916, 197099, 185189,
    230764, 93703, 232420, 30465, 152316, 152333, 97568, 96248, 121694, 155077, 21105, 205879,
    145536, 91339, 207305, 95266, 279285, 72433, 175240, 206604, 144086, 11011, 22332, 146805,
    207389, 206056, 29340, 180298, 204813, 169398, 40256, 204315, 242164, 225045, 266683, 104864,
    82322, 199727, 319612, 301046, 87772, 278260, 5319, 182436, 276607, 311670, 139453, 304563,
    325325, 147977, 225639, 244917, 49685, 197271, 265671, 43525, 272790, 57174, 236744, 252322,
    279817, 305732]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [8108, 31653, 74549, 207118, 25271, 25436, 25468, 27324, 27335, 31739, 59017, 192669, 47962,
    108568, 123724, 272307, 8486, 115864, 104133, 35905, 91158, 31885, 116000, 20713, 70796,
    20472, 20509, 33471, 59528, 60104, 9738, 110254, 95472, 228181, 240923, 48013, 47398, 27576,
    154599, 20923, 45922, 80228, 39634, 46003, 131144, 53216, 31682, 277749, 178991, 110356,
    203328, 96248, 70900, 151137, 52591, 271068, 222630, 191162, 36737, 20928, 203511, 118321,
    37209, 197099, 55950, 40256, 46137, 154116, 61804, 224136, 21105, 27705, 272323, 9609, 135313,
    102764, 206704, 181981, 35303, 33708, 246055, 206056, 274242, 163809, 120488, 146197, 237529,
    26224, 40222, 71977, 222420, 72693, 129431, 291656, 87216, 208523, 208546, 54032, 237672,
    72181, 63381, 208323, 117405, 242092, 136139, 34494, 182436, 316554, 174082, 200557, 316826,
    66373, 265671, 209490, 176813, 192185, 256755, 313397, 272790, 292665, 261304, 140680, 144043,
    164930, 173224, 255581, 247601, 122968, 288125, 35054, 99915]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [8108, 92288, 74542, 207118, 58947, 51558, 25436, 69964, 25468, 58984, 27324, 27335, 59017,
    141152, 118149, 80363, 136948, 35586, 192669, 27274, 8205, 123724, 20204, 25534, 33445, 76682,
    35136, 70022, 212489, 141204, 8333, 31885, 74597, 49545, 116000, 198481, 95472, 217461, 20472,
    91158, 70126, 59174, 189795, 33471, 115864, 280352, 8606, 59207, 219207, 35205, 51955, 229199,
    174827, 59500, 198625, 104133, 594, 8898, 123608, 103075, 20505, 211197, 59269, 47176, 60104,
    33979, 48013, 60295, 1405, 80228, 110011, 59577, 116798, 207310, 91347, 198657, 178991, 96181,
    21105, 70796, 120625, 104216, 154599, 279478, 85406, 9942, 110356, 47398, 52591, 70683, 31804,
    21152, 116807, 110254, 189038, 35668, 178963, 48552, 1124, 35255, 45950, 47350, 180362, 9565,
    45994, 131018, 237480, 191162, 197471, 9607, 70496, 40418, 280453, 240424, 228345, 40699,
    52358, 198702, 151137, 27576, 28580, 271068, 71117, 212504, 36737, 9982, 36138, 33665, 216267,
    102764, 20928, 143053, 10290, 35303, 77434, 53216, 196396, 204757, 205964, 23416, 97117,
    224649, 54076, 154116, 146433, 39672, 203328, 244791, 70900, 213633, 35901, 31839, 135313,
    206704, 46003, 175240, 21710, 110589, 124603, 85838, 53466, 40499, 231461, 2372, 175620,
    213134, 61495, 281373, 190726, 310021, 75407, 154102, 40579, 26700, 26242, 10245, 53115,
    222420, 94586, 143620, 55904, 180996, 93461, 228425, 3636, 208523, 123192, 23466, 40256,
    204699, 232420, 242164, 80939, 117224, 123223, 62330, 259610, 152259, 78176, 78239, 63503,
    249832, 246399, 39589, 208108, 102361, 76105, 52416, 222630, 228249, 178945, 46245, 46279,
    26444, 3257, 10897, 129697, 36840, 63050, 229495, 239422, 274242, 154917, 71393, 1853, 173847,
    276706, 271519, 29605, 109578, 26224, 71961, 230927, 154391, 72693, 34080, 180449, 30273,
    62121, 112145, 163617, 34200, 216359, 97214, 297990, 138941, 2686, 30437, 228993, 37527,
    155021, 206430, 105175, 30465, 229420, 55267, 54032, 152231, 217958, 246121, 237672, 40839,
    123657, 78193, 141630, 72181, 108877, 62570, 21970, 232473, 63381, 242070, 11482, 208323,
    242092, 32544, 111836, 155315, 143495, 12608, 283539, 299820, 34494, 214729, 302288, 132466,
    132494, 191651, 65022, 190052, 316554, 264039, 257081, 274553, 316927, 106327, 325441, 265619,
    174277, 88297, 189392, 197966, 209490, 43294, 176813, 28000, 236352, 142011, 165970, 206453,
    288665, 180514, 126181, 245851, 261304, 290436, 133936, 195423, 113905, 75718, 205525, 57174,
    299445, 7374, 209985, 243418, 103805, 184143, 165141, 180568, 165265, 247601, 122968, 196050,
    284958, 109303, 168586, 311544, 38635]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [35097, 25271, 28284, 20096, 228145, 39162, 20127, 76742, 55, 79, 206549, 198450, 32694, 104449,
    110347, 224074, 25854, 48330, 28950, 45726, 247956, 70890, 100418, 27586, 104475, 229275,
    284806, 224136, 9316, 198714, 21366, 35626, 8954, 70826, 1079, 180762, 118304, 40386, 120448,
    85880, 130772, 38995, 208270, 229569, 118752, 214438, 112274, 189060, 11529, 146527, 167458,
    132670, 24019, 268392, 164876, 126842, 302667, 270855, 319438, 19295]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [25271, 20096, 27252, 35511, 32694, 31653, 76742, 82742, 31739, 48330, 224074, 20421, 8486,
    1070, 118537, 189001, 70890, 110326, 70148, 39226, 82760, 52061, 181885, 119782, 13449,
    118946, 109822, 82841, 77139, 192773, 9572, 21598, 169035, 97040, 72721, 87216, 33828, 33544,
    96250, 9221, 82912, 102726, 27705, 95981, 283216, 224181, 166525, 47646, 145951, 50054, 33708,
    136663, 108845, 78123, 147594, 47695, 11531, 156801, 194471, 132407, 167458, 64879, 33048,
    5571, 24019, 220248, 16488, 235486, 306427, 265030]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [25271, 20096, 28284, 27252, 35511, 228145, 32694, 76742, 198450, 78, 39162, 8219, 31739,
    224074, 189001, 8486, 70890, 48330, 31682, 118946, 109822, 224136, 247956, 9316, 104475,
    145947, 32320, 96250, 82912, 70666, 27705, 1079, 77139, 272323, 9572, 129690, 123446, 50054,
    169552, 229569, 53936, 78123, 4255, 5571, 24019, 15789, 280102, 237243, 268392, 140680,
    126842, 17556, 34950]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [35097, 25271, 28284, 20096, 35511, 228145, 51779, 76742, 20127, 39162, 55, 79, 31739, 189001,
    25854, 110326, 45726, 48330, 51878, 82760, 70890, 47646, 229275, 93696, 284806, 20421, 21366,
    70666, 222676, 74852, 1070, 27586, 8954, 180762, 60687, 40386, 136663, 120448, 85880, 130772,
    229569, 118752, 214438, 112274, 33828, 189060, 147594, 12445, 30560, 47694, 11531, 181087,
    166815, 33048, 132670, 268392, 136698, 277616, 265030]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R05.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,7,7) (0,1,1) R05.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,5,5) (0,1,1) R05.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,7,5) (0,1,1) R05.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,5,7) (0,1,1) R05.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,3,3) (0,1,1) R05.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,3,3) (0,1,1) R05.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,1,1) (0,1,1) R05.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,3,1) (0,1,1) R05.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,1,3) (0,1,1) R05.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,1,1) (0,1,1) R05.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,7,3) (0,1,1) R05.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,5,1) (0,1,1) R05.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,7,1) (0,1,1) R05.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,5,3) (0,1,1) R05.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,3,1) (0,1,1) R05.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,3,7) (0,1,1) R05.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,1,5) (0,1,1) R05.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,3,5) (0,1,1) R05.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,1,7) (0,1,1) R05.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,1,3) (0,1,1) R05.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (2,5,5) (-2,1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-1,-1) (0,1,1) R05.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-3,-3) (0,1,1) R05.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-1,-3) (0,1,1) R05.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-3,-1) (0,1,1) R05.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,-1,-1) (0,1,1) R05.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-5,-5) (0,1,1) R05.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-7,-7) (0,1,1) R05.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-5,-7) (0,1,1) R05.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-7,-5) (0,1,1) R05.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,-3,-3) (0,1,1) R05.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-1,-5) (0,1,1) R05.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-3,-7) (0,1,1) R05.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-1,-7) (0,1,1) R05.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-3,-5) (0,1,1) R05.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,-1,-3) (0,1,1) R05.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-5,-1) (0,1,1) R05.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-7,-3) (0,1,1) R05.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-5,-3) (0,1,1) R05.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-7,-1) (0,1,1) R05.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,-3,-1) (0,1,1) R05.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (2,5,5) (-2,-1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,7,-1) (0,1,1) R05.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,5,-3) (0,1,1) R05.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,7,-3) (0,1,1) R05.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,5,-1) (0,1,1) R05.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,3,-1) (0,1,1) R05.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,3,-5) (0,1,1) R05.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,1,-7) (0,1,1) R05.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,3,-7) (0,1,1) R05.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,1,-5) (0,1,1) R05.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,1,-3) (0,1,1) R05.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,7,-5) (0,1,1) R05.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,5,-7) (0,1,1) R05.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,7,-7) (0,1,1) R05.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,5,-5) (0,1,1) R05.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,3,-3) (0,1,1) R05.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,3,-1) (0,1,1) R05.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,1,-3) (0,1,1) R05.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,3,-3) (0,1,1) R05.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,1,-1) (0,1,1) R05.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,1,-1) (0,1,1) R05.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (2,5,5) (-2,1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-1,7) (0,1,1) R05.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-3,5) (0,1,1) R05.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-1,5) (0,1,1) R05.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-3,7) (0,1,1) R05.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,-1,3) (0,1,1) R05.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-5,3) (0,1,1) R05.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-7,1) (0,1,1) R05.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-5,1) (0,1,1) R05.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-7,3) (0,1,1) R05.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,-3,1) (0,1,1) R05.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-1,3) (0,1,1) R05.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-3,1) (0,1,1) R05.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-1,1) (0,1,1) R05.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-3,3) (0,1,1) R05.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,-1,1) (0,1,1) R05.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-5,7) (0,1,1) R05.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-7,5) (0,1,1) R05.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-5,5) (0,1,1) R05.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (2,5,5) (-8,-7,7) (0,1,1) R05.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (2,5,5) (-4,-3,3) (0,1,1) R05.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (2,5,5) (-2,-1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,0,0) (0,1,1) R05.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,0,0) (0,1,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo3.R05.NegX

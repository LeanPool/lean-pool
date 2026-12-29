/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R08Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R08.PosZ
/-- Packed bitset 0 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask0 : Nat := sunMask% [
  "999f1599bfff999f1f9f9f9f9d9f17ffffff999f15g12/dddf55999f1599ff5799ff55999ff5ffff55f9df",
  "3599ff9d9b9ffd999fb59fbf15dfdf55f99f17d99ff599df15ce6e45df77ffce474fce6645cee647ffffff",
  "cf4655g12/ce4645df5f55df5755de4f45ff46f5fff75fce4f75cef655ce46f5ee4fcfcf464dff564fffff",
  "ffce4665ee56f5g145/8ff31d9311f9c081f9e889998041fffffffb8f211g12/dd55559f1f1f9b1bf1b951",
  "1f9800f1fcf4f5bf63339af2919b01f19820959f2011bff273f90011df0031g150/880f8199f1ff88889f8",
  "af08f890083ffffff888091g12/cc44cd982f9199f1d1fb6ba39915f1ffffff8841a588f281fa80f1f8808",
  "5ffffff8f10c18c00c3cc4fe7cc45ff88001199319fcc444f8a00ffb81003ffffff8c0011g12/cfcccd980",
  "f01b9115bdf45659911f1ffffff8851f1e8f2019a00f1880087af2223cff24188a89dffffff8800019a000",
  "5bb3f1f8a000f8a40018f200fffffff8a11f1g12/ce44c59a0405fb11719a41018e04f1fef44fffffff8af",
  "2018a00f1ffffff8ff2018f10418af049fe54658a0001af2f23bf333faf2a2fffffffaf2223ffffffafafb",
  "bg12/ef6f67bf2623bf3b73bfebabbff7f3fff667ef6767aff223ef66f7afaaffaf2623af32e3af2a23ef2",
  "223ffffffb80001f9311fbb000faa0001e8000g25/ecf445bf0401f9b9d9f84501aa10f1fcf445a84123e8",
  "f601aa04f1b80085bf1111bf1041a80001f91971a8002f8f00019f311f9f191f9f0009g12/8f00f1g15/44",
  "fbf2623ff11519f4101df55ffffffff8ff1218ff2018f00f58f0f87ffffff8f30418f0403ff10218f0f01f",
  "fffffdf311ff82f0fca0181f80217ffffffc80211g12/cc4445d8050fd91151da4101c840f1fcfc45ca41f",
  "1c8f201cf8ff1fcf4c5cf0461cf9041f80f03cf0023d9999f8f101fbf73bf8f000fcf444f8f000g25/cff6",
  "4f9f14ffdf515f9f410f9f11ffffffff8f49ff9ff31f8f02ff8f048fcf000fcfd44f8f000fcf003f9f151f",
  "ea2b2399391f9f391fba2ba388898bg36/dd5d57dc4dcf8809f7fcfd67aa6b6388ff03ce4df78f09878f09",
  "03afbb6b8a0d03e80d27g151/86001fd775ff991fffa0001f90023fffffff91311g13/c446dff0401f9115",
  "1fa6323f950f1fff667ff6323fffa11fff0f1f80095ff0081ff1045fffffff8ff21ffffffef6667ff333fa",
  "f22ffaf2223afa2ffffffffaf2ab3g12/ef6667bf2623g12/af22f3fff667ff6323bff26faf36fbaf22e7e",
  "f6667af3263ffffffef6223bfb333g144/bf6223ff733faf622fffffffaf6f2bffffffaf6233g14/6667bf",
  "f623bf7373ffffffbf73f3fff7f7af6323aff223af62ffaf6af7af6233af7263af6223ff6f23af72238900",
  "01f93f1fffffff8b0f0589f083ffffff890f11g12/cd44459f84019ff1719941018940f1fdfccd89492189",
  "f2018b00f3cd4fc58f00018f1041ffffffc900218d000198f0ff99f1fff8f0ffaaf3f3ccf4f7ffffffa8f0",
  "g14/ccf4f599f4f5f9f1f198f1f99ff1f1fcf4f58cf5f188f2f38af2f1acfff58ff8f18ff0f188f4f1c8f0",
  "f199f1f1g288/df64ffdf755fcf65cfcfeccfdf755fffffffcff45g13/cf644fdf6f4fdf75dfffffffdf64",
  "fffff4dfcf656fcff64fcf64ffeff4cfcf644fdf765fcf644fcf646fcf644ffffffff9bf9f8fff8f9aaf89",
  "88afabffffff8fef99g12/dfffdd98af89ffffff98eff988aff9fcffddaaefab89ff898ebff9ffffffefaf",
  "abcfffcd88af89c9afa9ffffffab3223bb333faa322faa3fa3fe7e6fffffffaaffbbg18/ba3623bb7373ba",
  "7323ba32f3fef667af73f3aafa33bf33f3aab3a7bf3333af3263aa3623eaf223aa3f2388899999319f8800",
  "1ffa00f1880013ffffff880f31g12/cc4555bd04119915519a41918800f1fcf45d8841358ff2119a04f3ea",
  "22f78f01119f1ff188f899cf0131a8001ffa88f9fbb33ffa800fff8801fb9113ffffffff80f1g13/ec445f",
  "a8401fb9951fac101faa4f5fefe45fec565fffa8bfe80f1fa808fff92f9fffffffec445fa8021fbb3338f4",
  "1499f315fffffff8f0061g12/9f1153g12/df44459ff44f9f1f53fff767af00f1ffffff8ff9e98ffa419f1",
  "1f1af22e7ffffff8f10c5af226fff00738f04f18f01439b315f880fff9b9953g13/82853g12/ccdccfd804",
  "4399135398c14388f1f3fcf44fc841e7a8fafb8a88fb8810c78f0043g18/881047"]

/-- Packed bitset 1 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask1 : Nat := sunMask% [
  "999f1599bfff999f1f9f9f1f999f17ffffff999f15g12/dddf55999f1599ff5599ff15999ff5ffff55f9df",
  "3599ff9d9b9ff5999f959f9f15dfdf55f99f15d99ff5999f15ce4645df77ffce464fce4645ce4647ffffff",
  "cf4655g12/ce4645df5f55df5755de4745fe46f5fff75fce4775cef655ce46f5ce4fcfcf4645ff564fffff",
  "ffce4665ce46f5g145/8ff1199311f98001f9a889998001fffffff98f011g12/dd55559f1f1f9911f19951",
  "1f9800f1fcf4f5bf633398f2119a00f19800959f0011bff273f80011df0031g150/880f8199f1ff88889f8",
  "af08f880083ffffff880091g12/cc44c5980f9199f1d1fa63a39911f1ffffff8841a188f281fa00f1f8008",
  "5ffffff8f10c1880081cc4fe5cc45ff88001199311fcc444f8a00ff880003ffffff880011g12/cfcccd980",
  "f01991151dc45459911f1ffffff8841f188f2018a00f1880085af22238ff041888899ffffff8800018a000",
  "19b3f1f8a000f8a00018f000fffffff8a00f1g12/ce44459a0401fb11519a41018a00f1fef44fffffff8af",
  "2018a00f1ffffff8ff0018f10418af001fe44658a0001af2f23bf333faf222fffffffaf2223ffffffafafb",
  "bg12/ef6f67bf2623bf3373bfebabbff3f3fff667ef6767aff223ef66f7afaaffaf2223af3263af2223ef2",
  "223ffffffa80001f9311fa8000faa0001a8000g25/ecf445bf0401f999d9b84101a800f1fcf445a84121a8",
  "f201aa00f1a80085bf1111af1041a80001f91131a8000f8f00019f311f9f111f8f0001g12/8f00f1g15/44",
  "fbf2623ff11519f4101df55ffffffff8ff1218ff2018f00f18f0f85ffffff8f10418f0001ff00218f0f01f",
  "fffffdf311ff80f0fca0001f80013ffffffc80011g12/cc4445d8040fd91151d84101c800f1fcf445c841f",
  "1c8f201cf0ff1fcf4c5cf0001cf1041f80f01cf0021d9999f8f001fbf333f8f000fcf444f8f000g25/cff4",
  "4f9f04ff9f115f9f410f9f11ffffffff8f41ff9ff31f8f00ff8f008f8f000fcf544f8f000fcf003f9f111f",
  "aa2b2399391f9f191faa2b2388898bg36/dd5d57dc4d4f8809f3fcfd47aa6b2388fb03ce4df78f09878f09",
  "03af3b63880903c80923g151/80001fd755ff911fffa0001f80003fffffff91111g13/c4445ff0401f9115",
  "1fa6323f800f1fef667ff6323fff211fff0f1f80095ff0001ff1041fffffff8ff21ffffffef6667bf333fa",
  "f22ffaf2223af22ffffffffaf2233g12/ef6667bf2623g12/af22f3fff667ff6323aff22faf22f3af22a7e",
  "f6667af3263ffffffef2223bf3333g144/af6223bf733faf622fffffffaf6f23ffffffaf6233g14/6667bf",
  "f623bf7373ffffffbf73f3fff7f7af6323aff223af62ffaf62f7af6233af7263af6223ff6f23af62238900",
  "01f93f1fffffff8b0f0189f003ffffff890f11g12/cd44459f04019ff1519941018900f1fdfccd89412189",
  "f2018b00f1cd4fc58f00018f1041ffffffc9002189000188f0ff99f1fff8f0ffaaf2f3ccf4f7ffffff88f0",
  "g14/ccf4f598f4f1f9f1f198f1f19ff1f1fcf4f588f1f188f2f18af0f188fff58ff0f18ff0f188f0f1c8f0",
  "f199f1f1g288/cf64ffdf755fcf644fcfeccfdf755fffffffcff45g13/cf644fdf6f4fdf755fffffffcf64",
  "fffff45fcf656fcff64fcf64ffcff4cfcf644fcf745fcf644fcf646fcf644ffffffff9bf9f8fff8f8aaf89",
  "88af8bffffff8faf99g12/dfffdd98af89ffffff98eff988aff9fcffddaaefab88ff898aaff9ffffffafaf",
  "abcfffcd88af89c8afa9ffffffaa3223bb333faa322faa3f23fe766fffffffaaffbbg18/ba3623bb3373ba",
  "7323aa32f3fef667af73f3aaf233bb33f3aa33a7bf3333af3263aa3223eaf223aa3f2388889999311f8800",
  "1ffa00f1880013ffffff880f11g12/cc44559804119911519841118800f1fcf4558841318ff2118a00f1aa",
  "22b78f01119f1ff188f899cf013188001ffa88f9fbb11ffa800fff8001fb9113ffffffff80f1g13/ec445f",
  "a8401fb9151fac101fa80f1fef445fec565fffa89fa80f1fa808fff80f1fffffffec445fa8021fbb3338f0",
  "0419f315fffffff8f0041g12/9f1151g12/cf44459ff44f9f1f51fff7678f00f1ffffff8ff9e98ff2419f1",
  "1f1af22e7ffffff8f1041af226fff00718f00f18f004399315f880fff9b1153g13/80053g12/cccccf9804",
  "4399115398414388f0f3fcf44788416388fafb8a88fb8800c78f0043g18/880043"]

/-- Packed bitset 2 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask2 : Nat := sunMask% [
  "ff9fbg13/9g22/7g18/ddg11/bfff5fbbff7fffffffbffbfffffffdbffffbbffff9fffbffffffffd9fb7ff",
  "fff7ffffb5ffffffff7ffffff7ffff66fffffeg27/e66efff7g17/eg28/eg23/e66eg158/9b7ffdfffffdf",
  "9ffffddg12/7g17/7g15/9f7fffbbfffffffffbg11/dbffffdff7ffbff7fffff7g10/bg153/8e9fab9g11/",
  "8fffffcfeedfffffffdg39/bbffbffbg25/cceffffffffdffecdcd8eebfeefeg151/9afcaffbffffffffef",
  "ffffffdfecdfffffffdg18/eefeffaeg10/afd9bffeg33/9ffe9fdfdddfdefefbfefeef9b8f9fbfefabbf7",
  "7bg15/eeg28/efe7bf7ff3g10/bbg30/bfeeffbf6fffff7ff7fffee7ff67e7g13/dfdfffffdeffffffdfff",
  "ddg28/7effff7fdfffffffcfffdg39/7dffff7fffff7fdfffffffdf7ff8fbcfbbfbdbfffffff9f9ff9g12/",
  "dffdfdg21/efbg10/bbg12/efffefffffffdffdffff9fffffffffeffeefefdfabffbeaf9f9ffdffffffff3",
  "7ffffffcfcf1ff1g31/e77e7g13/bffd3fb7ff3ffffffee7g21/cff4fffff6e7fcffe3ff3ee3d99g147/ee",
  "ffffdd7g11/7ff7g49/cffffef7g11/6fffffffffdffff7dffff7ef6fdfefffffce4ff7ff7ff7g151/eefa",
  "fff77fffff7ffff26g16/77f7g13/e66efff66f7fffffffef7f7ff7g11/6fbg16/6ffff67bffffeg12/eg1",
  "5/3fffffffffbf66fbffeeg10/7g17/66fffff6g28/eg21/ef66ffef76g10/66fbbfb7fbg288/cfecffffb",
  "fbfffffffcfeffdcffcg13/dg14/efef9fecf9g24/ag11/dffdfbdfeffdffffffdffdfdffffffffbfbbfff",
  "fff9fffff9ff5ffffffffbff7f7g15/dg15/efff7bffef7g17/3ffffffeeg11/bfff3fcffffdffdffeff4f",
  "7ccf4f3fffff3g456/bfaffbfeg34/bbeffbfffffffafffffaaffbfffffffaefag12/bffffffefefffffff",
  "efefffeffbbfbbg150/8afdffbbfffffff5g25/7g13/ef7f7g13/bfdfdg25/bfff3faf6ffaff7ffffffffc",
  "ffcfdfffff7bbf6fffa8cfbfbfffffffdfffffefbffddg27/efeg17/dfbfaag10/eeg16/bccfffffeg15/a",
  "aefbffffff8fcfefdffdffffffff8f8ffbg12/dffdg17/eeffffdg14/efaffbffffffafffefffffffdffdf",
  "fbfbfffffffffeffeefefeeefffbffb8f8cg146/"]

/-- Packed bitset 3 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask3 : Nat := sunMask% [
  "ff9g15/9g41/dg41/dfffffbfffff9fffbfffffffff9fbg21/7ffffff7fffff6g33/e6fefff7g46/eg23/e",
  "f6g159/9b7ffffffffdg20/7g17/7g15/9f7g14/bg11/dfffffdff7fffff7fffff7g168/eg71/bg32/cceg",
  "12/cffd9eefffefeg151/bffeeg11/eg38/eefeffag11/bg40/bffefffffffffefffffefeffffeffffffff",
  "fbf77bg45/efffbf7g13/bg31/bfeeffbfffffff7ffffffeffff67eg14/dfdfffffdg41/7eg58/7dffff7g",
  "15/dfffffffcfffffdbg28/dg23/eg12/bg47/efffffaffffeeg25/cg36/eg20/dg46/eeg10/eg152/efff",
  "ffdd7g64/dg18/7g15/dfffffefffdfffffffffdg161/efffff77fffff7fffff6g16/77g15/e66efff6eg1",
  "1/7g16/6fbg28/eg12/eg15/bg29/7g17/e6g59/6fffffeg11/6g296/efeeffffbfbfffffffeg37/efefbf",
  "eeg26/bg923/bg50/7g15/bg29/bfffffff6g14/effeg11/effffeeg17/eg33/efeg33/eeg16/beeg21/bg",
  "12/cffffffdg29/dg23/dg41/dffffbg17/efffffbfffffcdg146/"]

/-- Packed bitset 4 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask4 : Nat := sunMask% [
  "ff9fbg13/9g54/bfffdfbbg10/bffbfffffffdbffffbbffffffffbg24/dg20/eefffffeg27/eeeeg21/eg5",
  "2/eg162/bg64/9fffffbbfffffffffbg12/bg10/bg19/bg155/9ffbg12/dg17/dg40/bg46/dg166/eeg21/",
  "efffffffffdg24/eg18/eg33/9ffeffdffddffffffffefffffbefffffffbbg21/eg30/efbffffbg11/bg30",
  "/bffeg41/dfffffdfffffffdg34/effffffdfffffffcg44/dg20/dg10/bfffbfffffff9ffff9g12/dffffd",
  "g23/bg24/efffeg29/eg13/dffffdg18/efbffbg49/bfffbfbfffbffffffeeg22/effeg16/bffbfbbg220/",
  "cg18/eg15/dfffffffefdg171/efag50/eefeffffefffffffffeg37/effffefbg33/bfffffffffbfeefbg3",
  "2/eg35/eg21/effeg16/effbffbffbg290/efffffbfbfffffffcfeffdeg16/dg14/efffdffff9g36/dffff",
  "bdfefffffffffdffffdffffffffbffbg12/9ffdffffffffbg20/dg43/bg19/bfffbfdffffdffffffffdg13",
  "/bg456/bfaffbfeg34/bffffbg13/aaffbfffffffeffag12/bffffffefefffffffeg166/dg71/dfdg33/ef",
  "feg30/baefbg15/efbg31/eg21/bfaag10/eeg16/bfffffffeg15/eeg11/cfeffffdg26/dg20/eeffffdg3",
  "0/efffffffdffdffbfbfffffffffefffefffffffffbffbcf8g147/"]

/-- Packed bitset 5 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask5 : Nat := sunMask% [
  "ff9g15/9g41/dg16/dg16/bfffffffdfffffbfffffbfffbfffffffff9fbg12/dffffffff7ffffff7ffff66",
  "g33/e66eg50/eg23/eg162/bg30/7g33/9f7g14/bg20/7g11/7g452/bffeg12/eg38/eefeg14/eg40/bffe",
  "fffffffffefefbfefffffbefffbfffffbf77g46/efe7bffff7g10/bbg30/bfeeffbfffffff7ff7fffef7ff",
  "6ff7g15/dfffffdg41/7effff7fffffffffcg43/7dffff7fffff7fffffffffdg14/bfffffffdffff9g12/d",
  "ffffdg23/bg24/efffeg25/efffefefffabffffffdffffdfffffffff7ffffffffcffff9g31/ef7eg14/bff",
  "dbg12/eeg22/cff6fffff7eg12/bg156/df7g11/7ff7g68/6g15/dffff7ffffdfffffffff5ff7fffff7g15",
  "2/efffff7ffffff7fffff6g33/eefeffff6f7fffffffef7f7g14/6g18/6fffff7bg33/bg11/66fbg32/66g",
  "59/6ffff7g11/6ffbffbg291/efefffffbfbfffffffefeg35/efefbg49/eg23/bfffffffffbfffff9ff5ff",
  "ffffffbff7f7g15/dg19/7g43/bfff3fdffffdffffffff5f7ddf7f3fffffbg726/cffdg11/dg25/7g15/7g",
  "17/dfdg29/7fff6ffeff7ffffffffeffefffffff7fffeffffeeg17/efbg31/efeg19/bg13/eeg16/beefff",
  "ffeg15/bfffbffffffffcffffffdg10/ag18/dg18/effffdg30/eg10/dffffbg13/efffefefffbffbff8g1",
  "47/"]

/-- Packed bitset 6 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask6 : Nat := sunMask% [
  "ffdfffbg11/9g37/dfffdfdfff9g10/dg14/dffdffffff9ffffdbfffff9fffbfffffffffdfbfffffffffdf",
  "fdfeeeffff77fffef7efff76f7fff6e7ffffffff7ff7g13/e66f7ff7ff7g11/7g14/7ff7fffffffff6f7fe",
  "6g184/9773ffdff5fdfdffffb77g11/75g15/575g14/9f71g13/bf7f3fffffff9ff7ff9f77ffdff7g170/8",
  "fffff9ffffffcfedf8fffffbfeeffffffffddffddg12/eececfffffff9fffdfffffbbg25/efef9fcceg15/",
  "cdecbg156/baeeffbf7fbffaf76faf76f3bfe63g25/ef66eg14/bf737fffffffeff7g25/aff6bfffffffee",
  "f6fbffffffee6f7fbfffffbf773ffffeg10/6623g26/efe7bf7fb7bf7f7fbfffbbg10/77ff6f6g10/6ffbf",
  "eeffbfffbfffffffffee33g13/efcfffdfdfffff4fffffcfffff6eg25/eff46fffffcfffffdffdf55fffff",
  "fffdffdg28/7dg10/5ffffffffecfe7fffecfffffdbffffddffffdf9g15/dg22/eeabffffdfffffbbg29/d",
  "ffeg17/eebbg11/dfffffffffdfff8ffffcfddf9fag28/eedddfdffdffdfdffffbdf9ffffffffcffddfbdf",
  "f9g13/cfcfdeffeg170/efffffdd7f7fffffffff7ff7g42/dfdfffdfffdffffffffcff77fe7ff7ffffffce",
  "fff7dffff7cfffdffffffffedff7g157/bfffffd777ffff5ffff54fdff67f7ffffffff7fd5g14/557fff4e",
  "85ff5fdffff777g11/7ff6f27fffffffff4fff854fdfff4g28/effffff7g10/76fbffeeg10/7g17/66g34/",
  "effbfffffffff6fbfffffffff6g314/bfeeffffffbfffffffefffffbffeg28/efefffeeffbg23/afefafff",
  "ffffaffeffffefffeffeg746/effeg21/effeg32/efeeg20/effffeg36/efeeffffffffeg10/bf7fbffcfc",
  "5ffffefdg12/df7f75g13/ef557ffffffdf5f5fbbf7b7fffffffcff5fa84f35ffffff9afff3fe66g14/cff",
  "cg10/5e5g22/efbfffffbg25/efefffbfffbfffffffbfffbfffffffefffffeeg16/beefffffefffffffffe",
  "eeg16/cdffff757g10/df9g15/5f7g15/ddfffffdg10/77g18/9fffffffff5f1ff77g16/e7g10/cdg146/"]

/-- Packed bitset 7 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask7 : Nat := sunMask% [
  "ffdg15/9g41/dg41/dg11/9fffbfffffffffdfbg21/7ffffff7fffff6fffff7g27/e67ffff7g46/eeg184/",
  "9f7ffffffffdffffffff7g11/7g17/7g15/9f7g14/bg11/dffffffff7ffdff7g246/bg32/cceg15/cdecg1",
  "57/bffeffff7fffffffeg39/efeg16/7g38/affeffffffffeffeg10/6fffbfffffbf77bg15/77g30/efbf7",
  "fbg11/bg33/eeffbg13/eeg17/dfffdfdfffffdg42/efffffdffffffffdg44/dg10/dfffffffffdfffffff",
  "cfffffdg53/eg98/cg57/dg32/cfeg176/efffffdd7g67/dg15/7g21/cfffdfffffffffdg166/d77fffff7",
  "fffff7g16/7fdg15/77ffffdg29/7g24/dg64/7g17/e6g59/6g316/eeffffffbfffffffeg37/efefffeeg2",
  "6/bfeg774/eg123/efeeg19/bf7ffffffeg22/7g16/ef7g15/bg16/bg12/bfffffee6g14/effeg10/7eg23",
  "/eg33/efeg15/bg18/eg16/beeg15/eeeg16/cfffff7dg29/7g24/dg10/7g29/dg22/eg11/cdg146/"]

/-- Packed bitset 8 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask8 : Nat := sunMask% [
  "ffdg15/9g37/dfffdfdfffdg10/dg24/bg11/dfffbfffffffffdfbfffffffffdffdg15/7eg10/7f7ffffff",
  "ff7ff7g14/77ffff7g14/7g17/7fffffffff7f7feg196/dffffffbf7g11/7dg17/dg14/9f79g13/bfffbff",
  "fffffbffffffff7ffdff7g210/ddg14/dfdg17/bbg25/efffffccg16/cffcbg156/bfeg15/affffbbff7bg",
  "27/efeg16/7b7g36/efffbg12/bffffffff6g150/dg11/dg41/defffffdfffffdffdffdg41/dg10/dfffff",
  "ffffdfffffffdg11/dg46/effbg11/bg32/eg20/bg11/dg311/7g42/dfdfffdfffdg12/7ff7ff7ffffffeg",
  "11/cfffdfffffffffdg160/bg38/d5g20/dffdffdfdg18/7fffff7g13/ddg56/bg14/7g17/eg35/effbfff",
  "ffffff7g11/7g338/bg41/bg23/bfffbg830/eg23/eg41/eg71/eg16/bbffbg13/bfffbffffffffafffbfe",
  "eg56/bfffffbg31/bfffbfffffffbg18/eg17/eg17/eg17/cdg35/7f7g15/ddfffffdg10/7g29/7f3fff7g",
  "28/cdg146/"]

/-- Packed bitset 9 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask9 : Nat := sunMask% [
  "ffdg15/9g58/dg24/dffffdbfffffbfffbfffffffffdfbg12/dffffffff7ffffff7ffff7g35/66ffff7g29",
  "/7g16/eg185/9fffffdg25/7g17/7g15/9f7g14/bg11/dfffff9fffffdg461/beeeffff7fffffffffbf77f",
  "3g32/efeg16/7f7g36/bff6fffffffffefefbffffffff6fffbfffffbf7g47/efe7bf7fb7g10/bbg36/bg13",
  "/eeg21/dfdfffffdg41/7efffffdffffffffdg43/7dg20/dfffffffcfffffdbg12/9g15/dg23/ebbg41/dg",
  "23/bg11/dg13/bffffcffff9g31/eg17/bffdg14/bg17/cfeffeffeg170/efffffdf7g11/7ff7g52/dg15/",
  "7fffffffffdffff7dffff7efffdfffffffffdg160/bffffff7ffffff5ffff76g16/7fd5g14/77ffff4e95f",
  "ffffffff7f7g14/6g18/cfffff5g46/76fbg14/7g17/66g34/eg24/6g324/bg47/eg31/ag925/7ffffdfdd",
  "ffffefdg14/7ff5g15/7g32/efeg14/7ffe6g14/effeg10/5eg23/efbg33/eg19/bg14/eg17/eefffffeg2",
  "8/cfffff7dg29/5f7g22/dg10/7g29/df7g20/eg11/cg147/"]

/-- Packed bitset 10 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask10 : Nat := sunMask% [
  "ffdg15/9g37/dfffdg16/dg24/9ffffdffffff9fffbfffffffffdfbg12/dg15/7efff7ff7fff7eg12/7g14",
  "/77ffff7ff7g11/7g27/7f7feg194/7g10/7g11/7dg17/5g14/bf79g13/bfff3fffffff9g11/dff7g458/b",
  "eeg15/af77f3ffe77g25/ef67eg14/bf737g36/aff7g13/bffffffeeef7g146/efdg11/5g38/eff56fffff",
  "cg10/75g40/7dg10/dffffffffeeff7fffedg11/dg46/effbg41/dffeg20/bg11/dg308/7ff7g48/dfffdg",
  "15/7fffffffffdg10/7efffdfffffffffdg160/bg13/7ffffd7fffff7g12/d5g15/77fffdfddg47/dfff7g",
  "46/7ffbffeg11/7g17/eg35/eg12/7fbfffffffff7g404/bg834/effeg94/dg25/dg13/efddg14/bffbg13",
  "/abefbffffffffbfffbfeeg29/dfdg24/bg41/bg26/eg17/eg35/cdg17/dg17/7f7g15/ddfffffdg10/77g",
  "28/5f1fff7g28/cdg146/"]

/-- Packed bitset 11 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask11 : Nat := sunMask% [
  "9bdf9f9ffffffdffffdfdfdfddffdfffffffbbffbg20/bffddfffffffbffddbbg11/bffbfffff9ddbffffb",
  "bffbfbfffbfdfdfddf9dffff9dffdfffffdg13/effffffeefffeeeg27/eeeeg14/eefeffffeg15/efeffff",
  "fffffeffeg20/eg167/cccg44/bg12/9fdffbbg10/bfeffffafefffbdffffcfcffbfeeg16/eg310/ddg11/",
  "dg33/bg17/bbg17/bfffbfffffffbg15/9g13/bfff99fce8fbfffffdecccfffffffdfefdfffffff9bdff9g",
  "13/eeeef9efc8ffffffffecdcdbeeeg32/9ffeffdffdd9dafeeffedffdfaefffffffbbbfffffffeg11/eef",
  "fffffffbfffbg15/efefbfffbbffffffffefebg22/afffffffbfeeffafeefffffffbeffeag22/dffffcdff",
  "ffffcdfccddg29/efffffcdfffffffccfeg20/cffddfffdg10/dddfffddfdfccffffddffffccfffffffffb",
  "fff9fffffffdfffcdg12/9ffff9g22/abg24/afffafffff8g11/bfffffffefffebefffaffffff9dffff9g1",
  "0/bfffffefeg45/effffffffbffebeafeffffffffeafffffafeaffffffbffffffeffeffffffebfaffbffff",
  "ffbfbfffffffcbfbfffbfefefffcfccdfcfccg26/effffffffcg26/afefffffff9fffffffbfcc9fffcd9fe",
  "fddffcfdcbfffdfffdfdfffffffefdffddg13/dfcddg45/edcfffeg11/efefffffffdfddffdfcdcfffcdcf",
  "ffffefdfcfeg158/aefabffffdfffddfffffefffdccg27/eefeffffceffffffffeefeffbfeg10/efbffffe",
  "dbfffffffffc9fffed8fffddcg31/efeeffefeeeg13/bfffbg13/efeeeffffeag16/eg10/efaffffeeffff",
  "ffbffffffefeeefafffefffffffffeffbfffffbg146/efabffffffffeeefffffffffeg13/bbg15/eefffff",
  "bbg26/efafffffeg15/efbfffffebffeeafffeffffffffbcfedbbffffbfffffffcfeffdcdg11/9ffb9g12/",
  "efefff9ffdb9fffffff9fdfdabg11/bfffff9ffbbdbfdfbdfefffffffff9ffdf9g11/9ddfff9bfffff9ffd",
  "fffdfdffffffffddfdffffffffbffdg33/9fdf9bg18/9fffbfbfffbfdfffddffdffbffdf9d9fdfffffff9d",
  "9fff9g454/ddeceg33/bffffbfffffff8efffaaefffffffffabefaffbffbbfffffbffffffefefafffffcfe",
  "aefag303/eefbfffffffffefffffeg19/bg32/effbffeeg10/effffffefbffffffffeefffffeg16/effbff",
  "fffbcfcfcbg30/9fdddbg21/ccg11/efefeeffffffffafffeffffeefdfddfbbfffefffffffcfddcfefeeef",
  "ffeffbcfcefbg144/"]

/-- Packed bitset 12 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask12 : Nat := sunMask% [
  "ffdg15/dg54/bfffdbbg11/bffbfffffbfdbffffbbffffbfffbg14/ddffdfffffdg20/eeffffeeg27/eeeg",
  "39/eg35/eg169/cg57/9fdffbbg10/bfeffffefffffbfffffffcffbfeeg16/eg375/bbg17/bfffbfffffff",
  "bg33/bfffeeg11/efffffffdfefdfffffffdfdg21/9eff8ffffffffefdffffeg33/9ffeffdffddffffffff",
  "edffffbeffffffffbg20/eeg28/efffbfffbbg11/bg22/bfffffffbfeeffffeg36/dfffffdfffffffdffcd",
  "dg29/efffffcdfffffffcg42/dfdg14/ddffffcg22/dffffdg12/dg27/abg24/afffag29/eg18/dg18/eg5",
  "4/bfffbeag10/eefffffag16/effeg19/bfbg157/dg14/dffddg46/dg32/dffdffffffdg190/eg33/eefef",
  "fffeeffffffffeg20/bg16/effffefbg40/effffeeg34/efeffffeag29/ag22/effffffefffffffffeffbf",
  "ffffbg290/efffffffbfffffffcfeffdeg16/dg14/efffdffff9g34/bbdffffbdfefffffffffdffffdg24/",
  "bffdg29/dg57/bfffffbfffbfdg13/dg13/bg461/dfcg34/bffffbg13/aefffffffffag16/bg16/dg309/e",
  "efbfffffffffefffffeg55/bffeg11/effffffffbg15/eg16/effffffffbffcfebg30/dfddg23/deg15/ef",
  "ffffffffbg11/dffdffbg11/dfddeg12/bffeg147/"]

/-- Packed bitset 13 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask13 : Nat := sunMask% [
  "ffdg10/dffffdg54/bfffdg13/bffbfffffffdbffffbbffffbfffbfdfdffffddg14/dg13/eg13/eg28/eeg",
  "15/eg35/eg191/cfcg57/9fdg14/bfeg10/bfffffcfcfffffeg607/bbg19/eeg28/efefbfffbbg11/bg30/",
  "bfeeffbg14/ebg22/dfffffdfffffffdfffddg29/efffffcdfffffffcg44/dg20/cg14/bfffffffdffffdg",
  "12/dffffdg22/abg24/efffag25/efffefefffafffffffdffffdg16/efeg54/bg16/eeg22/effeffffffeg",
  "14/bg154/dffdg65/dg32/dffdfffffddfffffffdg162/eeg18/eg33/eefeffffeeffffffffeg18/eg18/e",
  "g47/efffffeg34/eeeffffeag27/efag19/effeffefffeg307/dfffffffffbg13/cg16/dg18/9ffffdg36/",
  "dfffffdg35/bfffffbffdfffdfdfffffffffdfdg11/dg63/bfffbfdfffffffdfffffdfffdfdg880/eefbff",
  "fffffffefffffeg55/bg14/eg17/eefffffeg26/cfcffbg30/dffdg23/dcg25/afffefffffffdffdffbg11",
  "/efffefefeeefffffffcfeeg146/"]

/-- Packed bitset 14 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask14 : Nat := sunMask% [
  "fbdfdfdffffffdffffdfffdfddffdffffffffbg35/bfffdfbg11/bffbfffffffdbfffffbffffffffbfdfdf",
  "ddf9dffff9dffdg19/effffffefffffeeg27/eeeg23/eg15/eg35/eg167/cg59/dffffbbg10/bg12/bffff",
  "fffcffbg330/dg12/dg51/bbg17/bfffbg41/bg149/bg20/eeffffffffbfffbg15/efffbfffbbg34/bffff",
  "fffbfeeffffeg12/eg23/dffffddfffffffdfccddg29/efffffcdfffffffeg23/cffddfffdg10/dfdfffdd",
  "fdfeeg10/cg26/edg12/9ffffbg22/abg24/afffag29/ebg17/9g16/efeg45/effffffffbffffeafefffff",
  "fffeefffffaffag23/eg14/bg10/bfffbfefffffeffeffeffeg26/eg35/afffffffffbfffffffbffefffff",
  "fbfeffffffffeg20/dffddg13/dffddg79/dffddfffffdfffffffdg182/effffeeg27/eefeg14/eg37/eff",
  "ffeg39/effeffefeeeg17/bg13/efefefffffag29/ag21/efffffffefffffffffeffbg165/eeg23/bg16/e",
  "efffffbg29/ag23/bg10/eg16/effbg12/cfeffdedg11/9fff9g12/eg10/bfffffffdfffdebg11/bfffff9",
  "fffbdfffffdfeg28/dfff9fffffffffdfffdfdg20/bffdg33/9fff9g19/bfffffbfffbfdfffdffffffbfff",
  "fdg11/9f9fff9g455/dg36/bffffbg12/bfefffffffffag16/bg10/bfffffdfffeg305/eeg11/efffffeg5",
  "8/eeg10/eg41/eg11/dffbg30/dfddg23/deg15/eeffffffffbfffffffffefdfddfbbfffefffffffdfddef",
  "ffeeffffeffbffeefbg144/"]

/-- Packed bitset 15 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask15 : Nat := sunMask% [
  "ffdfdfdffffffdffffdfffffddffdffffffffbg35/bffddg13/bffbfffffffdbfffffbffbfffffffdfdfdd",
  "f9dg28/eg11/eeeg28/eeg15/eeg22/efeg201/cdg45/bg12/9g16/bfeffffffefffbfffffffcfffffeg32",
  "7/ddg11/dg33/bg36/bfffbg23/bg167/bg20/eeffffffffbfffbg15/efffbfffbbg11/bg22/bg25/effeg",
  "23/dffffddg42/efffffeffffffffccg22/cffddg16/dfffddfdffeg10/ceg13/bfffffffdg17/dffffbg2",
  "2/abg24/efffafffff8g11/bfffffffefffebeg16/dg10/bfffffefeg45/effffffffbffeg13/eafffffbf",
  "fbg13/effeffffffeg14/bfffffffdffffffbfffffffcffcffcfccg26/eg35/afefffffff9fffffffbfcc9",
  "fffffffefddffefdcffffffffdg11/dffdg14/dffddg47/dg25/dffdffdffddfffffdfffffffdg162/bg12",
  "/ddfffffefffdcg28/eefeg14/eefeg15/effffffedg10/cffffffcfffddg35/effeffeg18/bg13/efefef",
  "ffffag29/affffeg14/effeefefffeg331/cdg11/9fffdg12/eg36/bfffff9ffffdfffffdg41/bffdfffdf",
  "dfffffffffdfdg11/dg57/bfffbfbfffbfdg10/bffffffdfdg883/bfffffffffefffffeg19/bg32/effbg1",
  "4/effffffeg11/eg34/dfdbg30/9ffdfbg22/eg11/eg13/bfffefffffefdffffbbfffefffffffdfddcfffe",
  "effffffffdfeeg146/"]

/-- Packed bitset 16 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask16 : Nat := sunMask% [
  "ffdff5bffffff9ff9fdg17/bbg16/dfdfd5ddff57fffffff9ff55g13/bff3f99ff9d9bfffd99dffdbfff3f",
  "dfdfddf9ff17fffffffbfffdff7fffff7ffffef7cffe7ff7ffe6dg10/eddg14/46cfffffd5fffffffe4fc5",
  "g14/7ffffef6f5ff46f5fefffffff6ffff57cg164/9ffffdf7d3ffdfd5ffffffffd555ffffffff9ff9g13/",
  "df5d5f9fff1fffffffb9511g13/bf7f3f9ff79f9b5fff99f9ffdff1g602/bf6ff3bf7bfffffag10/667fff",
  "ffffafffbbg14/6f67bff733ffffffbffbbbg18/aff6a7ef66ffffffffafff7fbf73f3bf7b33g13/df4f5f",
  "ffd7ffff4fffef6f7g31/ef445fff5c5fffffffcf765g19/df6c5fef4g11/75ffff7f7fff5f5fffffffcfe",
  "g11/9bffff99fdffdg14/cffdg17/dcfffffa3g24/efffafcfff8ffff9f5cg11/cffbc1ffffbbffffffcff",
  "ffdffffffdffbfffaffffceg40/dcf5fffffffffbf9g14/eafffff9f7ffcg11/cff4fffff3g14/d9fbffcf",
  "5cffff7fffffff7fffffffcf4c5g25/cffe5ffffdffffffffdf4d5g13/efefffdfffdfcf7effefccffcffd",
  "ffcfdd5fff7ddg13/ef6bf39f797ffff91fff7ff7g48/df4dcg13/af6f6f9fff93cf4df79fc9f7aff90fbf",
  "fb6bdf7d13g157/8e1f1ffff7ff9f1fffef6f7fdc57g11/99g14/ddfdfff501fffffffae327g14/effffff",
  "e91fff4fff8f0f7fff4cfffd1cg27/7f3ffffeffef76g14/afffbg13/ef666ffff72g27/efafbff6efffff",
  "ffffe6ffeff66faf776g16/7g290/9ff1f5ffff3g13/cdg10/99ff9dg12/cff7f59ff515ffffffbffbag13",
  "/abff6fedf7c78bf1ffcdfff5fff1ffaff367g12/eff3ffbbf3ff9ff9fff9f9fffff7f7ddf5fffffffffdf",
  "dg50/bfffff9ffff39bf3f3bdfff7dff9ff9ff1f399f5f3g300/dff5ffffff7ffff5cfcffcffdff55fffff",
  "ffdffddg17/6fffffeg25/efff6fcff6dfeff4ffeff4ffcff64fdfff5g13/cff6g290/ccedffdf7ffffcf4",
  "5ffe54f7g30/ce455ffdff75fffffffffdddg14/7f7fdff7d7feeff7eee6f7cff55g19/ef4eg11/bbffffa",
  "fffffeg17/afbg15/effffffbbffffffffefabg14/effffffeafffffffffeafffffag23/bffcf4ffdff7d7",
  "fffffffeg17/9ffdfbg12/dfdddf9ff54g10/767g12/afffef8fffc19f75f1ag11/8f57c5ff777fffffffc",
  "fe7fd8fcfffdfff7ff8ffffdfdg16/9ffdg13/cedfcg13/98ff4g13/ea7fffa8ffff8affff8adfffcfff4g",
  "20/8dfff"]

/-- Packed bitset 17 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask17 : Nat := sunMask% [
  "ffdg13/bfdg45/77g10/75g16/3fffffffdfffffbfffffbfffbg11/7g12/dffffffff7ffffef7ffff7ffff",
  "ff6g28/66eg15/7g17/7g16/eg179/bffffff7ffffdfdg40/7g16/975g14/bf7g16/dfdfffffdg607/bbf7",
  "g17/6eg28/efe7bfffb7g11/bg36/bg15/b3g21/d7ffffdg41/76ffff7cffffffffdf77g40/7dg10/5ffff",
  "fffffcg13/dbg10/dg17/dg18/efffffabg28/ag35/bbg11/dg13/affffcg54/bg17/bg22/cff4g20/d9g1",
  "54/df7f7fffffffff7ff7g50/7fdg15/6f7fffffffdffff7dffff7efffdfffffffdf7ff7g157/bffffffff",
  "7ffff5fffff6ffffcdg12/ddg21/545fffffffff777g14/eg18/4fffff5dg33/7g11/76g34/666ffff72g2",
  "7/efag22/6g23/7g293/dffffffbg13/cg16/dg12/efffff9ffdfdg24/ag11/dffdffdg477/7fffffefcff",
  "eg14/dfffdg17/6fffffeg29/7g16/effcffedg19/cffeg293/dffff7ffffdf5dfffdeg34/677g33/7f7g1",
  "2/7ffe6ffeff7g22/4eg17/efffffeg55/bg14/eg17/eefffffeg28/cg36/dg24/cg29/eg10/dfbg32/eff",
  "dg144/"]

/-- Packed bitset 18 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask18 : Nat := sunMask% [
  "ffdfffbfffffffffbfdg37/dffddg16/dg24/dffffd9fdffdbfffbg11/bg15/7fffff7ffffef7efff7ffff",
  "ff6g28/76g16/7g17/7g16/eg184/df7d3ffffd5fffffffff555g11/dg15/5d5g13/bb551g13/bf7f3ffff",
  "fffdfffff9bfdffdff5g749/4fffffd7ffff4fffffeg35/465ffffcdfffffffff775g39/7dg10/5f5fffff",
  "ffefeg11/dbffffd9g22/dg24/abg28/ag10/dfdg23/bg11/dg290/7fffdf7f7ffffdffff7g53/7g17/7f7",
  "fffffffdfffffdffdf7effddfffffffdffdd7g157/bffffffff7ffff7fffff6ffffc7g12/ddg17/dffff8d",
  "g26/eg16/efefffff6g36/bg10/6g42/ag27/efag22/6g314/bg89/bg932/cdffffcg32/effddg49/efeef",
  "feg25/deg17/efffffeg43/bg26/eg17/eefffffeg28/4fffff7f7g28/dg17/ddfffffdg10/77g28/df1g3",
  "2/effdafefffffff7ffag40/efffeg13/bbff7g14/ag47/effff"]

/-- Packed bitset 19 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask19 : Nat := sunMask% [
  "g13/bg23/bg35/bg17/bffbg14/bg17/bg29/eg12/eeg28/eeg15/eeg22/efefffffffffeg179/bfffffff",
  "fbg29/bg19/bfffbffffffffbg16/bfffbfffffbfbbffffbbg615/bbg19/eeffffffffbfffbg15/efffbff",
  "fbbg11/bg21/ebg13/ag15/bg16/eg11/eg39/efeffffffeffffffffeffeg22/eeg38/efeg12/bfffffbg4",
  "7/abg24/efffafffffafffffffeg11/efffebg31/bffffeg42/eg11/bg16/eag22/effeg21/bg28/efeeg2",
  "6/eg35/efeg15/efeeffffffffeg39/bg59/eg13/afffefffffbfffffffbfffffafffffffffefffffbg158",
  "/bfffbg15/effffeg46/eefeg15/effffffefbfffffffafefffffeg36/bffffeffeffeg14/bg27/ag29/af",
  "fffeeg13/effeffafffeg344/bg53/bg10/bbg46/bffffffbg87/bbbfffbg12/bffffffbg320/efeffeg42",
  "/eg34/effffffffeffeffeffeg20/effeg444/bffffefffffeg19/bg34/ebg14/effffffeafffffffffeeg",
  "68/bffffbg18/bfffeg11/eg13/bfffefffffefbffffbbg11/bfffeg15/efffffeg10/ag23/bg16/eeg17/",
  "bffeg14/bfffffeg10/aaffffeg29/"]

/-- Packed bitset 20 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask20 : Nat := sunMask% [
  "ffffffbg29/bg57/bg13/bfffffbg42/efffffefffffffeg11/eg57/efefffffeg183/bffffffffbg26/bg",
  "22/bfffbfffffffbbfbg14/bfffbg13/bbfbfffffbg607/bbffbg16/eeffffffffag19/efffbfffbbfffff",
  "ffffbfbg21/effefeeffffffffafffffbfffffbffffbg15/eg11/efffefeg33/efeffffffeg34/eeg38/eg",
  "13/bbffffbbg47/abg28/afffffeg24/bg165/eg20/efeeg26/effeg32/efefffffffffeffeg40/ebffbff",
  "bfffffbg76/efefffffffefeffffffbffaffbefffffebfffffbg157/bfffbg13/efeffffeg14/bg50/efff",
  "fffefffffeg11/eefffffeg29/bg10/eg42/ag27/efaffffeeg16/eefffffeg899/efeffeg42/eg34/efff",
  "ffeffffffffeffeeg19/effeg443/bbffffafffffeg42/bbg11/bg14/effffffeeg10/bfffffbg67/bg52/",
  "efffffeg23/eg15/efffffeg10/ag23/bg16/eg17/bbg17/afffffeffffbfffffbbffffefffeg20/affff"]

/-- Packed bitset 21 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask21 : Nat := sunMask% [
  "b359f1b3595ff37911bbff31fffffffff915bb59f5b35991ff59f1b75f11b35fd1fffd5fb35911fffffff7",
  "5d55f75f55f7fdfdb35b19b35919b3fd11ffffffb3d91bfffffff35951e67ff6667f6ff65f4e665fe66fdf",
  "46f75f57665f47675ff6665ff6665f5f6f5fc7ff5f5f775f57ffffff66df5f665f4666fffe665f46f6ff66",
  "66ff46ffffff76df46ffffff665f46fbd9f9fac88ffac988fafafafaca88fac8bcfffffffbc888fecdfffe",
  "eeabfbdd99ffd99ffbdf99fffffffecedcfec988fefcccfacf88fffffffafa88fffffffac888fffffffaef",
  "eaaa41f02b490ffe44442e50202a4000fe40142af0806f46d4aa40f42f45012ac4813f511f3b511fffffff",
  "6f667efe41006ff44c2e4000aa4000eef000ffffff2bf000g12/a640f02b480ffac88822d02022726af348",
  "1f224000ffffff6644f4f755912244f5fffffff37333ffffff6ee454264f0066f46c224040a2f0f033f111",
  "ffffff2ec004ffffff324040a240f0a2480ff2480fffffffa2601ff24014a24000bf5195b241f0a64401ff",
  "ffffbff11fb35131ffffffef44d4a65100eeff4ca65000a24001a2f000fffffff2f008ffffffa244f4g144",
  "/af40f222482fffffff2f502232c030f2403433f5f133dfb16645f4efcea92254a1ffffff337131ffffff6",
  "6447f264f6866f4ff224f20a2f02f22f262ffffff62c020ffffff224062g144/e644f0a6486ff640482650",
  "686f4040fec8dffffffff740c02640f06ef445feccc93f51ff775555ffffffe64ef4f6ff4467f44c2f4fcf",
  "b6626236f240ffffff26f140ffffff2e484ffae9fcfef89ffbd999fad8b8fffffffac89cfecccefbc889fa",
  "c8f8ffffffffcc89ffd99ffbd999g13/ec988fffcccfbd999fac888faf8f8fffffffaf8fafffffffacae8g",
  "290/40ffff4a4fff40202f5060ffffffff5014ffffff2f4f8f6f40f5afcc89ffcc89ffd99f3f7191ffffff",
  "6f4454ff41007ffd5d2f4009af40006ff4f6ffffff6fc080ffffff6f4c44f2f8f0f6fc4ff3f000f2f120f2",
  "f000f3f117f6f544f3f0c0f6f4f4f6f401f2f6f1fffffff3f91ffffffff7f455f6f1f4fefcedf2f044f3f1",
  "11f2f000fffffff2f000g12/b3d7f122cf0ff2c600f2d620a2c700faee9effffff2bd78022d6f037f731aa",
  "ce993fd79g13/77d755ffffff66f64cabce88aecea8f6f64cffffff22e622g13/250f0f2480ffffffff2df",
  "20f2c100f2401cf24f00ff4084f7f5f5f64401f2448g10/11fffffffff4454fec988f6f44cf24000f66000",
  "f6f644g19/240f0f34ff223480ff341903f513f2fcf00f3401667f666f3c0802340f1a74401a344f13f531",
  "f335111ffffff67445427f500f7f44cffffffa344202fff08ffffff2fd840ffffff234840b26ffe626f2ff",
  "befaaffffff226f2af37f3fffffff636faa226ffa266ffbaaefab3f7f7ff77f7g13/266f2a6fff6effffff",
  "a66f2af2ff2fffffff22efaafffffff26f6bfeccfcaacacffeccccaadcaeaac98cfac89caacf8cabc88fae",
  "c8fcaecc8dfaccfdbfd99g13/eeccddaec98ceefccceac88caacfacaaf88cffffffbffb9dffffffaaefeg1",
  "46/3f1f9f3f91ff3f119fbf13ff3f119f7f95df3f119f3f199f7f1f9fffffff3f599fff17ff3f119ffffff",
  "f7f57df7ff19f7f55df7f1f9f3f33bf3f539fffffff7f55dfffffff3f15fa248ff22c8fff242ff3a5fff22",
  "41fff240ff6644ff2340fff644ff2664ff3245ff3f51ff3351ffffffff6f44ff6651ff66f4ff26f0ffaacc",
  "ff2ff0ffffffff33d1ffffffff2af0g147/af8f9fac88ffac8c9fadaf9fac889fac89dfac88dffcf89fecc",
  "fdfffffffacc89ffddffffd999fffffffeccddfec98ffffccdfec889fffffffaf889fffffffaef89ffffff",
  "fac8c9e2c0f062480ff24000735f31fffffff240147240006340806240f16644016246817f733f735111ff",
  "fffff644dff641026fff4c624000e25f00g12/62c02fffffff624f40a2e2f22aeafff2c01022d034g12/22",
  "d014ffffff22c4ff26c41323d4b13ff11f33f337ffffff66cc5427c110e6f45cf2c410e6c65622fff0g18/",
  "2fc258bf40f2ffea2fff68f6aff022bf5113ffffffefccceaf4082af51faaf4403bf5593bf5b1fbf5113ff",
  "ffffef4656af4102effcceaf62f2ff4202aff002ffffffefc446ffffffff40f2f644f4f24a1ffffffffad8",
  "b8faf898f25034f241f0ffc0d0fa40f0ffdd9ff266bffffffff75111fffffff6cf54f6f11ff6f45cf26411",
  "f24090g25/6c454a6c1f0f2484ff24440abd8f822626ff64ff42af040f344c02240f0a644612254c13f715",
  "f335551ffffff6645547e414066f46c226662af40f022f040ffffff22c040ffffff224fc0"]

/-- Packed bitset 22 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask22 : Nat := sunMask% [
  "b359f1b3591ff35911b3ff31fffffffff915b359f1b35991bf59f1b75d11b35d91fffd5fb35911fffffff7",
  "5d55f75f55f7fdfdb35911b35911b3f911ffffffb3d911fffffff35951e65ff6667f6ff65f46665f666f5f",
  "46f75f57665f47675ff6665ff6665f5f6f5fc7ff5f5f775f57ffffff665f5f665f4666fffe665f46f6ff46",
  "66ff46ffffff66df46ffffff665f46fbd9f9fac88ffac888fafafafac888fac89cfffffffbc888feccfffe",
  "eeabfbdd99ffd99ffbdf99fffffffeccdcfec988fefcccfacf88fffffffaf888fffffffac888fffffffaef",
  "eaaa40f02a480ffe44442a50202a4000fa40142af0006f44d42a40f02e44012a44813f511f3b511fffffff",
  "6f6676fe41006ff44c2a4000aa40002af000ffffff2af000g12/a240f022480ffac888225020226222f240",
  "1f224000ffffff6644f43755112244f1fffffff37333ffffff664454264f0066f44c224000a2f0f033f111",
  "ffffff22c000ffffff224040a240f0a2480ff2400fffffffa2401ff24014a24000bf5191a240f0a64401ff",
  "ffffbff11fb35111ffffffef4454a64100e6ff4ca24000a24001a2f000fffffff2f000ffffffa240f0g144",
  "/af40f022482fffffff2f5020224030f2403433f1f1335fb16644f4afcca92244a1ffffff335131ffffff6",
  "6447f264f2066f4ff224f20a2f02f22f222ffffff22c020ffffff224060g144/a640f026484ff640402650",
  "602f4040fec8dffffffff740c02640f066f445feccc93f51ff775555ffffff6644f4f6ff4466f44c2f4f4f",
  "a6626226f040ffffff26f040ffffff26404ffac8f8faf89ffbd999fad8b8fffffffac89cfeccccfbc889fa",
  "c8f8ffffffffcc89ffd99ffbd999g13/ec988fefcccfbd999fac888faf8f8fffffffaf8f8fffffffac8c8g",
  "290/40ffff480fff40002f5020ffffffff4014ffffff2f4f8f2f40f1afcc89ffcc89bfd99f3f5111ffffff",
  "6f4454ff41007ff55d2f4001af40006ff4f4ffffff2fc000ffffff6f4444f2f0f0f6fc4ff2f000f2f020f2",
  "f000f3f115f6f444f3f080f6f4f4f6f401f2f4f1fffffff3f11ffffffff6f455f6f1f0fefccdf2f000f3f1",
  "11f2f000fffffff2f000g12/b3d7f122ce0ff2c600f2d62022c600face9cffffff23c68022c6f037f711aa",
  "ce993fd71g13/77d755ffffff66f64caace88aace88f6f644ffffff22e622g13/240f0f2480ffffffff25f",
  "20f24000f24014f24f00ff4080f7f5f5f64401f2448g10/11fffffffff4454fec988f6f44cf24000f24000",
  "f6f444g19/240f0f34ff023480ff340103f513f2f4f00f3401467f666f340802340f12744012344f13f511",
  "f335111ffffff67445427f100f7f44cffffffa340002fff00ffffff2fc000ffffff234040a26ffa226f2ff",
  "aefaaffffff226f2af37f3fffffff236faa226ffa266ffbaaefab3f7f3ff77f7g13/266f2a6fff6effffff",
  "a26f2af2ff2fffffff22ef2afffffff26f6beeccfcaac88ffeccccaad8acaac88cfac89caacf8cabc88faa",
  "c8fcaecc8dfaccfdbfd99g13/eeccddaec98ceefcccaac88caacf8caaf88cffffffbff99dffffffaaefeg1",
  "46/3f1f9f3f91ff3f119f3f13ff3f119f3f11df3f119f3f199f3f1f9fffffff3f599fff11ff3f119ffffff",
  "f7f55df7ff19f7f55df3f1f9f3f33bf3f119fffffff7f55dfffffff3f15fa240ff2248fff240ff225fff22",
  "40fff240ff6644ff2340fff644ff2644ff2244ff3f51ff3351ffffffff6f44ff2641ff66f4ff22f0ffaac8",
  "ff2ff0ffffffff33d1ffffffff22f0g147/af8f9fac88ffac889fad8f9fac889fac89dfac889ffcf89fecc",
  "fdfffffffacc89ffddffffd999fffffffeccddfec98ffefccdfac889fffffffaf889fffffffacf89ffffff",
  "fac8c9e240f062480ff24000735f31fffffff240146240006340806240f16644016244817f733f735111ff",
  "fffff6445ff641006fff4c624000e24f00g12/62c00fffffff624f40a2e2f222eafff2c01022d030g12/22",
  "c010ffffff22c0ff26c41122c4913fd11f33f333ffffff66c45426c11066f45cf2c010e6c45422fff0g18/",
  "2fc050af40f2ff6a2fff40f2aff022bf5113ffffffefccceaf4082af40f2af4403bf5593bf511fbf5113ff",
  "ffffef4456af4102eff44eaf62f2ff4002aff002ffffffefc446ffffffff40f2f644f4f2481ffffffffad8",
  "b8faf898f24014f240f0ff4090f240f0ffdd9ff266bffffffff35111fffffff64f54f6f11ff6f45cf24011",
  "f24010g25/64454a240f0f2484ff24040aad8f822626ff64ff422f040f340c02240f02644412244c13f515",
  "f335151ffffff66445426414066f44c226262af40f022f040ffffff22c040ffffff224f40"]

/-- Packed bitset 23 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask23 : Nat := sunMask% [
  "ffd9g14/bffff9g32/dfffffdffdffffffbfd9f9g14/dffdfffdfdbffbfbffd9fdbffdbfffffffffd9bfff",
  "ffffffdffdf67g10/6ffeffeffffffffe7ffffffff7ff7g14/7fffff7ff7g11/7fffffff6fffff7fff7fef",
  "ffffffff7f6g37/9fffffffffeffeffefbfbffcbcbg25/eefefffff99ffdfdfffdfbbfffffffeffddfedfe",
  "dfefdcdfeg13/bg10/c989g27/d7g10/5ffffffff3bfbdg13/7ff55fffffff7fff7ffbf19g11/7fffff3f7",
  "ff7ffbff3fffff3fffff1g11/9bg170/af9efffffffbbe9ffffffffbbffd9g12/efddcfffffffbfffdffbf",
  "9b9g19/effedaefbfbfac9fdaffd9ffffffffef9cbg156/bf6bg14/3ffbf33feb37g26/efeg13/bbfb33ff",
  "fffff6ff7ffffffff6fffff2fffff2ffff3ffb7ffffffffefbfbffffff777f7g146/6fdfffffffff7fdfff",
  "6fdfdg30/6ffd4ffeffcdfffffffffd55g18/6ffdcdfffffff7fff77fff5fffffffeffdfdfffffffffd5ff",
  "fe9g11/9g46/effbfffffffff9f9g21/dfffffffbffe9fdg15/bfbg11/dg291/1g11/1ff2f71f5g32/dddf",
  "ffdf89ffdffffff5d5g10/75ff5b217ffdddefffffff71f5fff5g10/ddf9ffffffff5f7dg144/b3dg10/3f",
  "f7ff7dfffbfdff7g25/7ff7fbfdffd3fdfdg14/7fff7ffffff77ffddfbffffffdffdg32/7g20/bffebebff",
  "ffffff7g17/efeg29/7fffebabfff7effff3fbff67fffff77g22/7g15/bfbff3f73g32/efff67ef6ff73f7",
  "f7fbbf777fffffff7fff7f7f7fffff7fffffffff367f72g11/ag185/bffbbfffffffbg24/bffffbg23/bff",
  "bbffffffffbfbg20/bfffbg734/afbfffffffffbfbfffffffbg37/affabg10/bbfffffffefffffffbfbfff",
  "feffefbfbfbg17/efbg173/bffeffbfbbffbfbg24/efefffbffffbbfffffbffbg14/efeg17/ebg16/eg17/",
  "45g17/dfdfffdfbfffffffff7f3g15/ddfff6g12/77g17/7ffff5ddfff7f3ff67g28/d5ffa6cg15/bff9f9",
  "f3f3g11/b55g12/eeddef2a5fc13fff5fbfd55ffffffff7ff55fffffffeffedffffffff7bff3ff35g20/75",
  "fdd"]

/-- Packed bitset 24 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask24 : Nat := sunMask% [
  "ffddg14/bg37/dfffffdg12/dfdg17/dg21/dbfffffffffddg10/dffdfeg11/7ffeg11/e7ffffffff7ff7g",
  "14/7g20/7fffffff7fffff7fff7g11/7f6g194/7g10/7ffffffff7g17/7fff7g16/7bg11/7fffff7g10/7g",
  "11/7g183/bffefffffffffeg14/9g14/ddeg17/bbg25/efffbfaeg16/efdeg157/bg17/3ffff33fef3g27/",
  "efeg17/77g62/7f7g146/eg11/7fdfffffdg32/6ffd6ffeffeg11/7g32/7g16/effdg11/d7ffffdg11/dg4",
  "6/effbg11/bg32/eg32/dg306/7ffff7g38/dfffffdg19/77ff7ff7ffffffeg37/5f7g146/bg11/3ff7g12",
  "/7g25/7ff7fffdffdffdg16/7fff7g20/dg56/bffeg11/7g17/eg35/effbfffffffff7g11/7g338/bg41/b",
  "g23/bg834/effeg20/eg41/eg183/bfffffbg24/eg10/bg24/efeg17/eg17/eg17/cdg17/dg17/7f3g15/d",
  "g17/77g17/7g10/7f3g32/ddffafeg15/bffffbg30/eeffeffeffefffffffbg71/"]

/-- Packed bitset 25 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask25 : Nat := sunMask% [
  "g18/bffffbg48/bffdf9g17/dfffffdfffffffff9fffffdg11/dg15/7g11/6ffeg11/e7g61/7g15/7f6g47",
  "/efffffffbfbfffbfbg28/eg17/bg14/effedfefdedfeg25/dfdg28/7g10/7ffffffff7g17/7g21/bg17/7",
  "f7ff7fffff7g11/7g183/afbfffffffffbfbg13/9g15/dg18/bbg23/dfefbg12/bg187/3ffbf33ffb37g28",
  "/eg230/7g11/7fdfffffdg32/6ffdfffeg13/dg20/6ffdfffffffff7g19/dg11/dg17/9g59/9fbg65/dg30",
  "3/7g49/dfffffffffdfdg17/77ffdfdfffffffffdfffffdg24/7dg157/3ff7g12/7g28/7ffffffdg30/77f",
  "ffdfbg133/bfffff7fffff3g56/3ffbg36/7g50/3g202/bffbbg76/bg819/efffbg10/bbg15/bfbffffeff",
  "ffbfbfbg196/effbfbbffbfbg24/eg10/bffffffbffbg35/bg35/7g25/bfffffffff7f3g15/dg36/7ffff7",
  "fdfffff3g33/dffeg17/bff9fbfbfbg11/bfdg12/effffffeg10/bffdg21/efffdg15/bg25/d"]

/-- Packed bitset 26 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask26 : Nat := sunMask% [
  "ffddg14/bg37/dg18/dfdg14/dffdg14/dffdfffdbg10/dbfffffffffdffff67g10/6ffeg11/e7ffffffff",
  "7g17/7g20/7g13/7g15/7f6g193/d7g10/7ffffffffbbffdg16/d5g14/bf59g17/3fffffffbff7g11/5g18",
  "3/afdg10/efffffffffbbffdbg12/efddcg14/bfdb9g24/befffbfacdfdg15/ddbg445/6g11/7fdg38/eff",
  "d6ffeffcg11/5g41/dg10/dg11/d7fffedg11/dg49/bg11/bg32/effdg17/bg11/dg303/dffff7g54/ddg1",
  "5/7f77ffffffeffffffffdf7fffdg11/dg10/5f7g146/7g11/bff7fffdffffffff7g25/7ff7ffffffdg44/",
  "dffdg32/7g20/bffeg11/7g53/effbfffffffff7fbfffffffff7g404/bfffbg830/eg249/bg41/bg26/eg1",
  "7/eg35/45g17/dg17/7f3g15/ddg16/77g17/7g10/7f3fff7g28/ddffefeg15/bffffbg16/77g12/efffef",
  "eaffebffffffbff77g40/7g22/7fff"]

/-- Packed bitset 27 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask27 : Nat := sunMask% [
  "g18/bg46/dfffffffff9f9g17/dfffffdg11/dfffdg27/77g10/effeffeffffffffe7ffffffff7g17/7g50",
  "/7f6g47/eg13/bfbg26/efeg15/dfbbg13/edfedfefffdfeg55/d7g19/7g17/7g20/dbg17/7f7ff7g17/7g",
  "183/ef9ffffffffbfebg13/9g14/ddg18/bbg23/dbefbfbfecdfdg463/7g11/7fffff6g34/6ffdfffeg13/",
  "dg20/6g17/7g26/dg17/9g49/bfffffffff9f9g32/e9fdg29/dg303/5fffff3g34/ddfffffff9fffffffff",
  "dfdg14/5b61fffffdeffffffff9fdfff5g22/5f7dg145/7dg10/bff7ff7dffffffff7g28/7ffffffdg31/7",
  "fffdfbffffffdffdg32/7g23/eg11/7g53/ebeffff7effff3ffff6g30/7g15/bfbff3ffbg32/efff7feg11",
  "/bg36/36fffeg1098/ag14/bg23/eg202/bfffffbfbg32/effffffffbfffffffffbg34/ebg34/d7g25/bg1",
  "1/3g15/dg36/7ffff7fdfffff3g32/d5ffffdg18/9fbfbfbg11/bf5g19/bfffbfffffffffdg25/dfffffff",
  "f7bff7ff77g21/5ffd"]

/-- Packed bitset 28 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask28 : Nat := sunMask% [
  "g18/bg23/bff9b9fffffbg18/bff9b9g17/dfffffdfffffffff9f9fffdg11/bg14/e7g11/6ffefeeffff7f",
  "dfe6ffffffff5fefffdfffefdffeef5fffefffeg25/77g14/e6f6g30/dg16/efff9fefbfbffdbbfffdffdf",
  "fffffffddb9ffffffffefeg15/dfbbg13/ecffdfefdedfeefabg21/bfbg27/d7fffffffff7dfffffdff7ff",
  "dg14/3f7g18/dbg15/7dff7ff7g10/7ffffff7bg10/77g170/6fb6fffffffb7ebfff7f777e6ff62bffbbff",
  "ffffbafe76g13/bfffbbg12/affffbefffffa6f3ag11/bffffffff7f37bfffffff7g166/3ffbf373ebb2f7",
  "7b3fffffffbfffbbffeffeffefeg38/6ffffb2efa6f2g17/3fb7bfffffff7g148/e7g11/efdfff7fdg11/d",
  "g13/eeffffe6ffdfffeg13/dg20/6ffdfefffffff7fff6f7g10/7ffff7fffffffffdg15/bf9f9g13/bf9fd",
  "feedfeffe9f9g17/bfffffffff9f9g15/9fffffffcfffffffee9f9g15/bfbg11/dg303/de9fff9g11/bg12",
  "/bffffffdbfddffffffe9ffffffbff9b9g14/d9f9fffdfdbfffabfff9f8fffdg22/ddfdg145/7dg10/bff7",
  "9f7dfffb3dff1fbg12/dffdfbfffd3g10/9g30/77fffdbbffffffdffdg31/7f7g19/6fbefa7fbfbbff67ff",
  "6fffbaeffffffffefeffbffbg27/ebfffef7eef2e3fef66ff6g25/777g15/3f1ffffffff3fcfbfffd9bf67",
  "fff6ffcbbcefcffdefcf7fbbfffdffffffbfddbdg21/dfcfffffff34ff4ffff3g27/eg10/bfffbfffffffb",
  "ffbfffffbfffffffefefeeafeffaafffffafffabg24/eeeffbg13/eeffag12/bg449/efcg10/7f7ff3ffff",
  "f33c1fffbd1g10/cfffffcfffffffffbbg10/bfdg16/edbfff6f5fff6fffffeddg29/7g291/7e7g15/77ff",
  "bfffffff777g10/efeeg13/ag14/bbg13/663fbffffeef3f3fbf37ffbg13/3f3g10/7g162/bffeff3f3g18",
  "/afebfaaffffaffe7ffbffffbffffffbffbg20/efffffafe3f2ffebfffff7g11/7f7g13/7f7g15/efffefb",
  "fbbbfbfbbff2f3f2ffeffefbeffafffffffaffbg10/bbg16/7fff7f7fff2ffb3f2eff2g25/7f7ffefcg10/",
  "afdffaff9fff373ffffffffeef9ffffdfffffffffef77g14/bfddg20/eeffffa2f7g11/5g22/dfff"]

/-- Packed bitset 29 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask29 : Nat := sunMask% [
  "g18/bg23/bff9g26/bfffb9g17/dfffffdfffffffff9fffffdg27/7g11/6ffeffeffffffffe6g61/7g15/6",
  "f6g47/efffffefbfbfffbfffffffdfffffffffdb9g10/eg18/bg13/efffdfefdedg57/d7g16/dff7g38/db",
  "g19/7ff7g17/7g183/efbffffffffbg16/bbffbffffffffeg17/bfffbbg12/ag12/efbbg11/bg187/3ffbf",
  "37ffbb6ffff3g11/bbg10/eg47/bg182/7g13/dfff7fdg11/dg20/6ffdfffeg13/dg20/6ffdfefffffff7g",
  "31/dg17/9g17/bg11/9g29/9fbg23/eg41/dg321/bg12/bg10/dffffffe9ffffffbff9b9g15/bf9fffdfdf",
  "ffffbfff9fffffdg23/dfdg157/bff7ff7fffffffff7g24/7g10/dg30/77fffdfbg68/afffffbg10/bbg11",
  "/eg34/bfffff7effff3g35/7g35/bbg10/bg12/7g13/bg36/3g1103/eg14/bbg13/efbfbffffeefbfbfbfb",
  "g196/effbfbg18/eg17/bffffbffffffbffbg29/bfbfffbg35/7g19/efffffbfffffffff7f3fffffeg45/7",
  "fffff7fffffff3g33/7ffeg20/9fffbfbg11/bg14/eg20/dg21/eg46/"]

/-- Packed bitset 30 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask30 : Nat := sunMask% [
  "g18/bg23/bg29/bff9b9g23/dfffffffff9f9fffdg27/7g11/effeffeffffffffe6ffffffff7g17/7fffff",
  "ffeg26/7g15/6f6g47/efffffefbfbffdbffffdffdffffffffdff9ffffffffefeg15/dfbbg13/edffffefd",
  "fdfeg55/d7g10/dfffffdff7g17/3g20/dbg16/dfffff7g17/7g183/efbffffffffbfebffffffffeffffbb",
  "g11/bg17/bfffbbg25/efbg12/bg478/dg11/dg20/6ffdfffeg39/eg39/dg17/9g19/dfffffeffeff9g27/",
  "9f9g23/effffffffe9f9g333/deffff9g32/bfddfffffff9ffffffbfffbbg14/d9fffffffdfffffbfff9ff",
  "fffdg186/7ff7dfffffdff5g14/dg20/9g31/7fffdffffffffdffdg55/befaffbffbff77g22/bffbg27/ef",
  "ffffffeffffffff76g28/77g16/3f9g17/dbfffffffffefffffffffefef7fbbg10/bffdbg22/dfffffffff",
  "36g609/efcg10/7ffff7fffff77cdffffd5g10/eg29/dg22/6f5fffefffffeddg29/7g313/bg23/eg28/bb",
  "g13/effffffffeefbfffbfbfffbg189/bffeffbfbg18/efeg11/efffbffffbffffffbffbg29/bfbffebg35",
  "/7g19/effffbbffffbffffff2ffeffeg16/bg11/bg16/7fffff7fffffff3fffffag27/7ffffdg10/bfdfff",
  "ff9fffbfbg11/bffffdg11/77g17/dg27/3f7g11/7g22/dfff"]

/-- Packed bitset 31 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask31 : Nat := sunMask% [
  "g42/bg10/bg18/bffbbbg33/bfbg15/bg14/e7g14/efeeg18/7fffffffffeffffeef7fffefffeg41/e6f6g",
  "53/efbg34/eg19/bg14/eeg11/efeg22/bg30/7g19/7g17/3g21/bg15/7ffffff7g10/7ffffff7g183/6fb",
  "g15/7f77feffffbbg10/bg36/bg14/bbg24/bfffffff7g182/7g21/eg47/eff6f7g29/7g148/eg12/eg33/",
  "eeffffe6ffffffeg39/eg55/bfbg22/effeffeffbg17/bg11/bg23/efffffffeebfbg334/ebfffbg32/bg1",
  "7/bfffbbg15/bg12/abg196/7bf7g34/3g10/bg112/bff77g22/bffbg27/effffeffeffffffff66g28/77g",
  "16/bfbg20/effffeffeffeefefffefefffbbg47/beffeg32/eg10/bfffbg16/bg13/afeffaffffffbfffag",
  "26/eeg16/eeffag12/bg449/efeg10/7ffff7g14/7g10/efffffeg46/6f7fffffffffeg31/7g291/7eg16/",
  "7fffbfffffff77g11/effeg29/bg13/76fffffffeefffffbf37ffbg13/bg12/7g162/bffeg23/bffffbaff",
  "ffaffefffbffffbffffffbg29/efebfaffebg33/7f7g15/efffefffffffbffbff3fff2ffeffeg16/bg10/b",
  "bg16/7fffff7ffffffb3g31/7g17/bfffffffbg34/77g47/7g38/"]

/-- Packed bitset 32 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask32 : Nat := sunMask% [
  "ff59f1bf59fffff9ffbg14/d35g18/bf5f31fffffdfffffffff931g14/5f7ffffffdfffffdbfdffdbffd3g",
  "10/97bffffffff7b7fe67fff667f6ffeffcf667ff76fdf4ff77f77ef7g15/6f5f5fefffcffffffff75f77g",
  "12/77df5ffeffffff5ff7f7ffff6fff6g19/eefffffbf9f9fad9affaffdffffffffececdfeccfdg19/eeee",
  "g15/df99g13/ecdcffefefdfecff9fffffffffag11/9d9fffffffaefefbff1ff7f593ffffd5fffffffff55",
  "ffffddff3ffbg14/3f5d9g13/bf511g15/553ffff7df7f51ffbfd9fffff1g746/e6fff5f6fd6ff7f4ff66f",
  "6g32/6ef445feffcdfffffff7f755g13/6ff4ff7f7cd6g11/7ff75fffffff7ff555ffffff6fff6ffffffff",
  "ef9bffbf99ffff9fbfffffffafd9dfffdg24/abfffffffbf999g15/d8fffffcdfffffffbf9fdfffbg21/af",
  "feg292/1ffff4b6ffff13f2fd0g11/437g18/afdc8bfffffbffffffff77f7g14/450fffffdf2f44fbbfd9f",
  "f6ff4ffffffff7ff5d3ffffffff6f6ff3fbfdf7ff7ff3f7fffbf3f3fff77df3f757g19/7f751fbfffbffff",
  "fff3fb5g16/7fffffffdf3f3f5g10/dffffffff3f351g13/3d7f1f6cf6ffaf60ff6d6f3f7c74dfeee9g20/",
  "7f731faff99g31/6f6ddfbcef9ffdffdfff64g27/56fff3ff2ffffffff3ffffffefeff34e3ff37g22/bffa",
  "g10/73g15/cfaffff6effffffff7f7fffff66g20/3f7fff3ffff6ffdfff3f1g17/cff67feg14/eff6ffabg",
  "28/37f5fff7feffffffffb3ffffag462/bf1fff3f97ff3f91ffbf1fffffffff7ff5ff3f9g21/bff9g11/9g",
  "17/bfffffdff7f5fff3f3fffff53ffffffff7f55ffffffff7f77fe6ccfff6cffff7f6ff7edfff66c5fff6c",
  "4g27/eg35/6f6ffeefcffffddff6ff6ffffffff77f5ffffffff7ff7g290/e2f4ff7bdd3ffff4ff735g10/a",
  "dc9ffbfcg15/efeafeaff9ffffffff35dg15/6554fffffcff654g20/73g10/667f6fa2ffff2afffff3ff1f",
  "a2fff7g12/2ffff7g12/26ff1fabfffdffffffb3ff37g19/7ffdff2fff3f7fff72g23/6fff7g10/baffffa",
  "fffffafbg15/eg16/efabfffffbfffffffffbg16/efeffffeeg10/bfffffag22/eafff645fdf24f3ffffff",
  "ffafffffffdddf25d35f37dfbg14/dd9ffaffbffffffff7f777g13/6f51ffff7ddf37ff1fbg29/6e7ffbfd",
  "ffbf7dd7ff3f55fbbd9fbg13/bfbf1g14/777fffffddffffffb3f551g12/7f5fdff7fffd33f7fbbfd1f53f",
  "f15g25/"]

/-- Packed bitset 33 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask33 : Nat := sunMask% [
  "g18/bg40/dfffffdfffffffff9fdg23/dfffffdfffffdbffdbg10/9g15/77g10/effeff67ff7ffffeg27/7",
  "g17/7ff7g13/7fffffefffffffff7f7ffffffffeg184/d7fffffffff55ffffffffbffbg16/5ddg15/519g1",
  "5/7f3ffff7dffff1fffffbfffff1g747/7g11/7f5ffe6f7g32/eef545feffcdfffffffff755g19/7f7cdg1",
  "5/75g10/555g10/7g16/9g48/abg28/afffffeg10/9g335/9ffbffbg43/bffffffff7g17/7f2fffffdfeff",
  "ffffff9fffffdg11/df3ffffffff7f7g146/7g11/bf77ff7d7fff7d77g30/dffffddg31/7ffddfffffdfff",
  "ffdfff7g28/77g22/eg11/7g25/ag27/efaffff7eg16/76g22/7g1215/eg41/eg76/bg17/eeffdfag12/bf",
  "fbg23/dffafffbffffffag44/bfffffbfbg41/bg26/eg18/bfffffbg28/47g34/7ffbg15/ddg16/77g17/7",
  "fffffddfffff1g33/7g15/bfffffbfbfbg15/bf7g31/bf77g34/3fffff37g25/"]

/-- Packed bitset 34 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask34 : Nat := sunMask% [
  "g18/bg40/dfffffdfffffffff9b9g23/dg11/dbffdg11/9g15/7g11/effeffeffffffffdfffffffff7g17/",
  "5fdfffffcg27/dfdg12/7f7ffffffffeg38/eg12/cfeg27/eg17/dfbbg13/edfeffefffdffeg24/bf9g27/",
  "d7g10/5ffffffff3g17/7ffddg16/d9g16/d3ffff7dg16/7g761/7ff7ff7g32/6ff5fdfefffdg11/dg23/d",
  "eg11/7ff7g41/9g23/dg24/abfffffffff999g15/d8ffffffdfffffffff9fdg333/57ffff1g34/dddfffff",
  "fbg26/551fffffdfeffffffff9fffff5g11/7f3ffffffff7f7g146/7dg10/bff7ff7dffff7dffdg28/7dff",
  "ffd9g31/7ffddffffffffdffdg56/efefffffffff7g25/ag11/bg15/efaffff7eg10/7g29/7g15/3f1g20/",
  "67g16/efffffeg48/3ffffag474/3fb7ffffbg15/3fbg24/dg11/9g17/bfffffdffffffff3fbffffffbg20",
  "/7ff7g434/7f7g15/7g41/ag11/bg17/677ffffffeffff7g21/3g12/7g162/bfffffbfbg32/effffffffbg",
  "45/bfffffbg28/e7g34/7ffbg22/bg29/3g12/3g33/7ffffdg10/bfdfffff9fbg15/bf1g22/ddfffffffff",
  "dd9g23/dfff7fffffbf77ff57g25/"]

/-- Packed bitset 35 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask35 : Nat := sunMask% [
  "fffbffbffbg98/bfffffbg14/bg11/bg15/efffffeg44/eg32/eg41/efffffbfbfbfffbfffag11/eeffffe",
  "g24/eeg19/bg13/eefeffefeffffeg24/bfbfffffffag13/bbg25/bg35/bffbg18/bg10/bffbffbfffffbg",
  "761/effeefeg32/eefefffeffeg26/effefffffefeg35/eg14/bbffffbbg17/bg29/abg28/afffffeg10/b",
  "g323/bfffffbfffffbbg17/bg30/bg36/efefffbffbg19/bffffffffeffffbfbg57/bfffbfffffffbfbg29",
  "/bg21/bfbfbg13/bfffbfffffffafebffffeffffefffffefbg29/bbg31/efefffffefbfffffffffeg36/bg",
  "21/eg31/ag27/efaffffeeg16/eeg604/bfffffbfffbfbbg20/bfbg54/bg14/bfbffffffbg602/effffbff",
  "ffffbffbfeeg16/ag17/eeffffag12/bg33/bffffffag23/eg14/bbffffefffffeg34/effffffffbg26/ef",
  "effffeeg10/bfffffag36/bg23/bffffffbg22/bg75/eg147/"]

/-- Packed bitset 36 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask36 : Nat := sunMask% [
  "ffffffbffbffffffffbg35/bffffbg15/bfbg36/bg14/bfbg30/efffffeg29/efffffefffeg49/eg23/eg1",
  "4/beffag14/eg27/eg20/bg13/eefeffeffffffeg24/bfbfffffffeffeg10/bbg25/bffbg14/bfffbg13/b",
  "ffbg18/bg10/bg11/bg746/eeffffffffefffffffeeg34/effffffeffeg26/effefffffefeg39/eg10/bbf",
  "fbfbg15/affbg29/ag29/afffffeffffffffbfbfffffbg21/eg300/ebfffffbffaffbg32/bfffbbfffffbg",
  "36/efeffffffbg19/bg31/bfbfbfffffffbg29/bfffbfffffffbg53/bfbfbg22/effafffffeffffffffeff",
  "fffbg23/bffaffbg53/eg35/affffffffbg11/befbg26/bffag27/efafffffeg17/eg38/bfbg20/eg17/ef",
  "ffffabg28/bg18/bffffeg470/bfffbfbfffbfbg15/bfbg54/bg14/bfbffffffbg25/eeefffffeg15/efff",
  "fffeg65/eg16/eg317/eeg58/eg77/eg11/bffffffbffffaag34/efffbfeg11/bbg33/bffffffag23/eg14",
  "/bag10/bfbg32/efbffffffbg34/eg10/bfffffbg22/effffeefffffffbffffffffeg11/effbffffffbg16",
  "/bffeffbg26/effbg44/eeg147/"]

/-- Packed bitset 37 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask37 : Nat := sunMask% [
  "ffffffbffbffffffffbfffbg19/bffffffffbffbfffbbg12/bffbbbg33/bfbbg11/bffbfbg12/e7ffffff7",
  "f6ffeffefeeffef6ffff7f77f77ff7fff6f7ff7eeffffef7f7fefffeg25/ef7f7ff6ffffe6ff67f7ff777g",
  "11/77ff7fffffffeeffeg11/affafbfbfefbfbfbfbafffeg23/efbbg16/bbg13/eefeffeffffffefeg12/b",
  "fffffffffbfbfffffffeffeffff7ff3f7f7ffff777ffffff3ffff3ff77f73ffff37ffff7ffffff3fffb3g1",
  "6/bg15/7f3ffff7g10/7f3ffff7f3ffffff3ff773g18/efefffffffffeg13/6fffef6fffffffffeeg41/eg",
  "22/7ffff7g11/7g25/6fbffffffffa7fbbff7677faffffbbf7ff7befbfbbf7733g12/bffbbbg12/b6f32ff",
  "efffff6fb23ffffffb7f333fffffff7ff7bffffffe66ff7g432/effff7affbfffefbfb3ff3g25/beeffff6",
  "ff7fffefffbg25/eg22/3ff3f3g26/effffffbbffbfbbbg13/affbfffefffffeffbfffbg12/abfffffffbf",
  "bbbg15/bag14/bfbbbfbfbfbg19/effeg297/eb7ffff72bfff36g10/737g12/effbffbfffbbffffebfffff",
  "fbfffbbg15/3bfffff7fafefabfffbfffff7f7ffffff7ff3f3g22/6ffff763fef363f3f3e7fbf7f7f7fff7",
  "fffff7g13/afffbfffffffbg19/3fffeffeffff3eff3f373fbfffbfffffff3f3f3g13/7f7f7fffffffff73",
  "3f7f733f7ffb3ffffbg18/bfff73bffffbbg31/7f77fffffbg20/7f773g22/2g11/effbffaffbefbff76ff",
  "fff6g16/affag27/efaffeff6ffffffff77f3g26/66fffffefffaffbaffbfbffffffffafffefffefbfefff",
  "ffffefffabfbffefefbfabg32/bfffffeffffffffbffffffffbg27/efffefefeffbffabffffffabffabfff",
  "f3g13/aafffb2ffffbeaffabg25/eeg17/7f7g13/3bfffbg444/efefff6feffff7f7ff7f7fff67f7fffe67",
  "ff676fffff6ffffeffff6f67g39/6f7fffeg10/7ff7ffffffff77f7fffffffffef7g156/bfffffebffffff",
  "fffbabffefbfffeffffffffbg16/abfffffffffbbg15/efefffffffffefabfffffffffbbbg11/bffffffff",
  "efefe7e7ff6fefeffffffff7fffbfffffff667ff776fffff6fffeaffff6f77ffeg12/bfffbg13/667effff",
  "feff3e7ebf37ffbg12/73g10/6f6feg153/ebfffffbfffffbfbg14/efffffeffbfffbfbffeffbfffffbg38",
  "/ebfbfffbfffffbg22/effff7e7f7fffbbffffffffeffbffbfbbbf3f737f3ebf3ffeffbfbfbfbffffbffaf",
  "fbg28/33ffffffff3ef33g31/6e777g144/"]

/-- Packed bitset 38 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask38 : Nat := sunMask% [
  "g18/bg35/bg20/bfbg36/bg14/bg14/e7g11/effefeeffff7ffff7f7fff7ff7g15/ef7fffefffeg42/7f7f",
  "fff7g42/efffffefbfbfffbeg27/eg19/bbg13/eefeffeffffffeg24/bfbg28/7g19/3g17/3g21/bg15/7f",
  "3ffff7g10/7ffffff7g11/77g733/eg14/bff3ff3g32/6ff7fffefffbg48/3ff3g39/bfbg15/bffbg29/ab",
  "fffffffffbbbg15/bag16/bfffffbg335/bg32/bg10/bffffffbfffbbg15/bbfffffffbffffbfffbg191/7",
  "7ff7f7fff7g31/7g39/7f7g69/bffaffbffbff77g22/bffag27/efafffffeffffffff77g28/77g16/bfbg1",
  "8/bfeg17/efffffbbg47/bffffffffbg601/efeg12/7ff7fffff7ff7fffff7g63/ef7fffeg10/7ff7fffff",
  "fff7ff7g11/7g291/7g17/7g71/67fffffffeff7g23/3g12/7g162/bfffffbfbg32/effffffffbg38/ebfb",
  "fffbfffffbg27/7f7g15/efffffbfbbbfbffbff3fbfbg19/affbg28/73ffffffff3eff3g31/7f7g146/"]

/-- Packed bitset 39 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask39 : Nat := sunMask% [
  "ffffffbg35/bg29/bffbfbg33/bfbg15/bfbg12/e7ffffffffeffeffefeeg18/7fff7f7ff7eeffffef7fff",
  "efffeg42/7f7g44/effffffbfefbfbg32/eg20/bg13/eefefffffffffeg24/bfbg28/77g18/3fffff7ffff",
  "7ffffff3g21/bg15/7f3ffff7g10/7ffffff7g11/773g18/efefffffffffeg19/efffffffffeeg107/6fbg",
  "15/7f77feffffbbffff7fffffbbff7g32/b6ff2g10/bbg11/bffffffff7ff7bfffffff7fff7g432/efffff",
  "bffffffefbfbfff3g25/beeffff6ff7fffefffbg51/3g41/bg18/bfffefffffeffbg16/ag11/bbg15/bag1",
  "6/bfbfffbg330/ebfffbg32/bfffffffffefffffffbfffbbg15/bbg16/bg192/7ff7f7g35/7g41/7g27/7f",
  "77g47/bfff7g22/affag27/efag14/77g28/7g10/affffffbfbg20/efffffffefffabffffefefffbbg47/b",
  "g36/eg31/7g13/affffbfffffffag29/eeg17/7g15/3g449/efefffeg11/7g14/7g10/eg52/ef7g41/7g29",
  "1/7efffffefeffffffff7fffbfffffff77g44/bg13/76fffffffeffffffbf37ffbg13/bg12/7g155/effff",
  "ffbg22/effffffffbfffffbffeffffffffbg38/ebfbfffbfffffbg27/7f7g15/eg11/7f7b7fffffbffefff",
  "fffffbfffffffeg31/7bfffffffffefb3g31/7f7f7g144/"]

/-- Packed bitset 40 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask40 : Nat := sunMask% [
  "ffffffbffbg44/bffffbg15/bfbg36/bg11/bffbfbg12/e7g16/efffef6ffff7f77f77g18/ef7f7fefffeg",
  "32/7ffffffff77f7ffff7g11/77ff7fffffffeg15/eg14/bfbg28/eg20/bg13/eefefffffffffeg24/bfbf",
  "ffffffeffefffffff3f7f7fffff7g12/bff77f73ffffbg12/3ffff3g16/bg17/bffff7g17/7f7g30/efeg2",
  "3/eg58/eg22/7ffff7g11/7g588/effffffffbfffffbfffff3g32/6ffffffefffbg25/eg22/3ffff7g33/b",
  "fffbfbbg14/bffbg29/affffffffbffbbg16/ag14/bfbfffffbg24/eg298/b7fffff3ffff3g11/7f7g18/b",
  "fffbbfffffbffffffbfffbbg24/effffffffbfffff7f7ffffff7ffff3g22/6ffffffffef363fbf3f7fbf7f",
  "7f7g23/afffbfffffffbg26/effff7fff3f3g15/3f3f3g13/7f7g12/7ff7f77ff7g32/7g38/7f7g27/7f77",
  "g23/2g11/effbfffffbefbfff7g22/bffag27/efafffffeffffffff7g29/7efffffffffefffeffbfbg18/b",
  "feg17/efffbfabg32/bfffffeffffffffbffffffffbg601/efefffefefffffffff7fffff7ff7fffeg65/ef",
  "7g14/7ff7ffffffff7ff7g11/7g291/7ffff6g12/7g40/eg12/bg52/73g10/6f7g156/bg11/bg34/effbff",
  "fffbg38/effffffbfffffbg22/effff7efffffffbffffffffeffbffffbfbf7f737f7fbfbg16/bffeffbg29",
  "/bfffffffffef77g31/6e7g146/"]

/-- Packed bitset 41 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask41 : Nat := sunMask% [
  "ffffffbg35/bffffffffbg20/bffbfbg35/bbg14/bfbg12/e7g14/efefffff6ffff7f77f77ffffff6f7ff7",
  "efffffef7fffefffeg32/7ffffefff77f7ff7f7g11/77ff7fffffffeg15/effffffbfefbfbfffbg49/bg13",
  "/eefefffffffffeg24/bfbfffffffeffeffff7ff3f7f7fffff77ffffffbffffbff77f73g17/bg21/bg15/7",
  "f3ffff7g10/7ffffff7f7ffffff3ff773g18/efeg29/efffffffffeeg64/7g16/7g588/eg12/efffffff3g",
  "26/eeffff7ffffffeg52/3g46/bg16/bfffffffffeffbg16/affffffffbffbbg16/ag14/bfbbbfbfbg24/e",
  "g306/bfffbg32/bg17/bfffbbg33/bg17/bfbg22/efffffeffefbfffffbfffbg29/ag11/bg23/effefffff",
  "fffbfbfffbg11/bfbg30/7ff7f77ff7g71/7f77g26/7f77g45/efbfff6g22/affag27/efag15/7fbg26/6e",
  "fffffffffafffag23/bfeg11/abfbffefffffbbg32/bg14/bffffffffbg27/eg13/eg12/bffff7g14/efff",
  "bfffffffag29/eeg17/7g465/efefffeg11/7f7g10/e7fff6f6fffff6fffffffff6f6g42/7g14/7ff7g21/",
  "ef7g162/eg10/bg36/ag10/bbg17/eg22/bbg23/eff7ffff6feg10/7fffbg12/7f6fffffffffebffff7f7f",
  "ffeg12/bg18/eg11/effbf37ffbg12/7bg10/6f6g194/bfffbfbg11/bg39/bfbfffbfffffbg27/7e7f7fff",
  "fbffffffffeffbffffbfbf7f7b7ffebfbffeffbfffbfbfffffffeg31/7bfffffffffeff7g31/7f7f7g144/"]

/-- Packed bitset 42 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask42 : Nat := sunMask% [
  "fbda89fdf889f9f8f9ffdccdfddccdfdfafff9ff89fffffffbfaabf9d899f9ffc9ffdddff9ded9f9da89f9",
  "ff8ff9d8a9fffffff9f889f9d88dfbfaabf9d88dfddcedfffffffbfafbffdddfdfeccdcedcfdefcfcdcecc",
  "cdcefefdcfecedfffffffffeefceccddfeffcddfddddeececdcefecdffffcdcecccdfedcfddfddddcefccd",
  "ceecfdcececdcfcdedcecffddffffdfaf8a998ef8988f889cffccfcceccd8aeaf9ffffff98ef89fffbab88",
  "e89988ff99dffdfda8fae9ffffff89ff8988e889f9fb9988e88988e88df9f99998e889c8e8b9fceff9feee",
  "fffac88999ef8988d8cdg12/88caf989ea89dcefc9fafafb89c99988f989ffffffa8dac988ce898dffa988",
  "c889fad8899bf99988c8ad88c889ffffff99d9b98ccff9affafffedf8ff8e8fff8d8ffffcfcffeeeeff9ca",
  "ffffe88g14/8c89ff8fd8ffffffff8cfcffffffff9ff8ff8c88ff8d89ff8f88ffcdccff8c88ffcf88ff9c8",
  "bffccfffffeag147/bdf99ffffffdcdfcdffffffeeffeff8dfffffffffb8ffc9faffab88df9988ff89dfdf",
  "ddaadfc999df998fffa9f8dff9f9df8988dfa9cedfdd88ff8baaffab88fff98cdff98afff9g145/ac899dc",
  "fcdd89fcf9cfccddceccddaccff989f9999fefd9fefeff98c9b999f999dfddddf8cad98aca9989ff9f8fc8",
  "99f8dc9d88c89ff8c89dc8c89f88ca9d88d8b98fdffb99fbf9ffcccdfcecedccdccdcffccdcccccdfccffd",
  "ffffffdcefcffefeffccfeddccfdcfdfffddecceefecceedcffffdfcdccdfcdccdcccccffcffcdddddddfc",
  "ccfdeeeeffdddfffcceeffffffff98f98989f999cffdcdfdfdcd98fbf989f9ab98ff89fafbab8ff9998ff9",
  "89ffffffaefbeb99fb9989ff8b88f989f8f98ffcff89ccfdcdffffffa8f989aafbab9dfff9a8fbf9ffffff",
  "f8ffafaafaafeffcefffffff88faff89f8af98ffaffafaafffffffccfbafdffdffa8faef88fabfafffff88",
  "f8aff8ffaff8f9affffffff8f8affcf8afffffff8cffff99fbfffbd9bb9aea9baafbffefeeffccccfd89da",
  "f9b9e89998ef99fafabbcfcc99c8f999ffffffaacad988ca9d99ff9988c899f9db9998f8ff8cc89dffffff",
  "a8c8f98fccbd8dcff988eaf9ffd9899ff88f9fd889ffffffefddcd8fdaf98ff989ffffc9fffbbbcfdcddff",
  "ffffdfddfdafdecbaffaaf8fff898fd8c9ffd89d8fd8898fd88d8ff8c9fffaab8fdfa9cffffd8ffaf9g145",
  "/bfdd99ffcc988dcf9cfccedcccfed88cef989ecc99fffc9fafeebf8ccdd88fdd9dfdfddaacecdc8cef999",
  "ffdfafccc9f8dcd989ccc988fccfccecfdcccccd88fce98edff9cceefdffffffdfef89cffcf9cfecddffff",
  "ffdfeefbcfec8ddfef8ffffeabcfef99ffffafdfffddffffffcfee89ffffffdffc89fffc89dffdd9effc8d",
  "cfeccdefeeabcfeca9cfeffddfeef9g290/c8d999e8d989d9d9cfccddefeeffabcaff99e8d999efddfbfaf",
  "b89f8f9ffffffdfddfdadfad989cad9c9ffd999f8d9f9dcdb89c8f9cdccdff9d9f989c8d98fc8ff8fcff98",
  "9eaf9g145/ac88998ffad88d899cffcfdcfcccf88caf989e99fd8ef8bfefaeb89c89988f9f9dfdddda8dac",
  "9d8ca8dabffbb88c889ffffffcccccd88c88d88c8a988f98988cca9bffffbfffffffafbfff8f9fda8d9fdd",
  "fdffdccddfdf8dbff89f9fdb8g10/88d9fd88f9fddfddfdafdbfff8dbfd8ffffd89d9fdf9d9fd98d9fda9d",
  "9fda8f9fdffffff88dffdfcfffd99fbfdfaf88d98f899fcfccdcffccdccfdcd8ffafbffffff98ffc9fefee",
  "f88f8d988f989dffdddffffff88fa8f89ff89fffffff8fa99a8ff8988f89d88f889ddff99f8f8b98ffff9c",
  "cfefffffb99fffaabfffffffffdfdffeccfffeaf9g10/89fffabbffff99fff9a9fffdffffeae9ffea8bfff",
  "f89ffec89fff899ffe8c9ffe88fffe889ffffffffeaabffeff9ffeaf9g290/eaabfffaabeffaabefeeefef",
  "efffefeffbefeaebffefaffffaafefeag14/efefebffeeabffffabefeeeffffaabffffffefeabfefebabff",
  "fffffffbbbefeffbeffafbfbdf99faeaab98f8f9fffffffccfcd98caff99e88998efc9fafaab99d9d998f9",
  "99dffddfbccac998ca8bd9ff8f9ac8c9f8d88f98e98998f88d9fcf8998c88ddce8a9fccffbbaeafbfac88b",
  "d8ec8988d8c9cfccddeccccdffffffc9e889f9ff9bfafaab8cc8d9ffffffffdddda8fac988ca89ffffff99",
  "d9f9f8df8998cc8988c88d88d88b88f88b88d8a98ffff988eaf9"]

/-- Packed bitset 43 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask43 : Nat := sunMask% [
  "fbd889f9f889f9d8f9ffdccdfddccdf9dafff9ff89fffffffbfaabf9d899f9ff89ffddddf9dad9f9da89f9",
  "ff8ff9d889fffffff9f889f9d88dfbfaabf9d889fddcedfffffffbfafbffdddfdeeccdcedcfdcfcfcdcecc",
  "cdcefefdcfeccdfffffffefeefceccddfeffcddfddddeececdcefecdffffcdcecccdfedcfddfddddcefccd",
  "ceccfdcecccdcecdedcecffddffffdfaf88998ef8988f889cffccfcceccd88eaf9ffffff98ef89fffaab88",
  "e89988ff99dffdfda8fac9ffffff89ff8988e889f9f99988e88988e88df9f99988e88988e8b9fceff9feee",
  "fffac88998ef8988d889g12/88caf989e88998ef89fafafb88c89988f989ffffffa8cac988ca8989ff8988",
  "c889f8d88999d99988c88d88c889ffffff99d9b98ccff98ffafffacf8ff8e8fff8d8ffffcccffeeeeff8ca",
  "ffffe88g14/8c89ff8f98ffffffff8cfcffffffff9ff8ff8c88ff8d89ff8f88ffccccff8c88ff8f88ff8c8",
  "bffccfffffeag147/bdf99ffffffccdfcdffffffeeffeff8dfffffffff98ff89faffab88df9988ff89dfdf",
  "dda8dfc999df998fff89f8dff9f8df8988df89ccdfdd88df89aaffab88fff98cdff988fff9g145/ac899dc",
  "fcdd88d899cfccddccccdd88cff989e8999fef99fefeff88c89999f999dfddddf8cad988ca9989ff9f8fc8",
  "99f8d89988c89ff8c89d88c89f88c89988c8b98fcff999fbf9ffcccdfceccdccdccdcffccdcccccdfccffd",
  "ffffffdcefcdfefeffccfcddccfdcddfddddeccecdcccecdcffffdfccccdfcdccdcccccdfcffcdddddddfc",
  "ccfdeeeeffdddfffcceeffffffff98f98988f999cffdcdfcfdcd88fbf989f98998ff89fafbab8ff9998ff9",
  "89ffffffaafbeb99fb9989ff8988f989f8f98ff8ff89ccfdcdffffff88f989aafbab9dfff988fbf9ffffff",
  "f8ffafaafaafcffcefffffff88faff89f8af98ffaffafaafffffff88f9afdffdffa8faef88fabfabffff88",
  "f8aff8ffaff8f8affffffff8f8aff8f8afffffff8cffff99fbfffbd99998e899aafabfefeeffccccdd88ca",
  "f989e89998ef99fafabb8fc89988f999ffffffa8cad988ca9989ff9988c899f9d99988c8ff88c89dffffff",
  "88c8f98fc8b98ccff988eaf9ffd8899ff88f8fd889ffffffcfdccd8fdaf98ff889ffff89fffbbbcfdcddff",
  "ffffdfddfdafdac9affaaf8fff898fd889ffd8998fd8898fd88d8ff889fffaab8fdfa9cffffd8ffaf9g145",
  "/bddd99fecc988dcf9cfcccdcccfcd88cef989ecc99fefc9fafeebf8ccd988fdd9dfdfdda8cec988cef999",
  "ffdf8fccc9f8dcd988ccc988fccdccccfdcccccd88fce98ccff9cceefdffffffdfef89cffcf9cfecddffff",
  "ffcfeef9cfec89dfef8ffffeabcfec99ffffabdfffddffffffcfee89ffffffcfec89fffc89dffd99cffc8d",
  "cfeccdefeeabcfeca9cfeffdcfeef9g290/c8d999e8d989d8d9cfccddefeeff89caff89e8d999efd9fbfaf",
  "b89f8f9ffffffdfdddda9fad989cad989ffd989f8d9f9d8d989c8f9cdccdff9d9f989c8d98fc8f98dcff98",
  "9eaf9g145/ac88998ef8988d899cffcfdcfcccf88caf989e89f98ef89fafaab88c89988f9f9dfdddda8cac",
  "988ca89abffbb88c889ffffffcccccd88c88d88c88988f98988c8a9bffffbfffffffafbfff8f9fd88d9fdd",
  "fdffdccddfdf8dbfd89f9fd98g10/88d9fd88f9fddfddfdafdbfff8dbfd8ffffd88d9fdf9d9fd88d9fd88d",
  "9fd88f9fdffffff88dffdfcfffd99fbfdfaf88998f899fcfccdcffccdccfccd8ffaf9ffffff98ff89fefee",
  "f88f89988f989dffdddffffff88fa8f89ff89fffffff8f89988ff8988f89d88f88999ff99f8f8b98ffff9c",
  "cfefdfff999fffaabfffffffffdddffeccdffeaf9g10/89fffabbffff99fff989fffdffffeac9ffea89fff",
  "f89ffe889fff899ffe889ffe88fffe889ffffffffeaabffeff9ffeaf9g290/eaabfffaabeffaabefeeefef",
  "eeffefeffbefeaabffefaffffaafefeafbg12/efefebefeaabffffabefeeeffffaabffffffefeabfefebab",
  "fffffffffbbbefeffbeffafbfbdf99faeaab98d8f9fffffffccfcd98caff99e88998ef89fafaab99d99998",
  "f999dffdddb8cac998ca8999ff8f98c889f8d88f98c98998f88d9fcf8998c88998c8a9fccff9baeafbfac8",
  "8998e88988d889cfccddcccccdffffff89e889f9ff99fafaab88c899ffffffffdddda8fac988ca89ffffff",
  "99d9f9f8df8988c88988c88d88c88988f88988c8a98ffff988eaf9"]

/-- Packed bitset 44 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask44 : Nat := sunMask% [
  "ffdfddffff9ffdffffffffdffddfdffffffffbffbg32/9dfddf9fffdfffffffbffbffffffffbff9ffbffff",
  "ffffbfffdfddffdg27/eefeffffefffeeeeffffffffefeeg21/eg11/eeefffefeg15/efeffffffffeg17/e",
  "feffffeeg154/aefdfbfff9ffcdfcg19/ebee8g19/bfffafffffffb9ffdfbaeeefffffffafeeaffffe8fbb",
  "ffdfeffeffafefag15/cffffffeg291/bdfd9fffffffddfcg55/abdfe9b9g17/bfffbffffffefffffafffa",
  "faffffbffffffffdfffebfff9g147/dd9g20/eeffffffff8fff9d9feff9g12/bfffbfffffffffeed9ffffd",
  "dg16/9d9fffdfffeeffffffffefefff8ffcg16/ccfdfffdfdffdeffffffcdg19/deg19/effffffffeeefff",
  "fffeg14/cfeddfddddfffffffffdfdfffcdfdffeefffddffffceeg12/bdffffffcfffedg12/8ffffbg18/b",
  "fffag25/afffafffffafffffffeg15/ebg11/9fffff9g10/bffffeefeg23/bbg17/effefffffffabfeefaa",
  "feffffffffbafeeffaffafffffbg17/eg14/bfffffffdffbfffbfefffffeffeffcfccffffffffbfeeffdfe",
  "g19/bg17/dfffffffafefbfffff9f9fffffafeeffffffffefcdff8ffcffffdfffdg11/dffddfdg11/effdd",
  "fffffffcffd8g35/dfafffefffffffafffefffff9fdffdffafffefafffffffffef8g162/bfdfffffffffdd",
  "ffffffeeffdcg20/bg26/eeefffeeg10/eefffffeddfffffffbfeffffefffffcdcdg11/dg16/bdcffeffcf",
  "ecfdg14/eeafdfeg19/ag28/eafffffb9dffdffffffffcfefefefefebffffffffefffdffeg292/ddf9ffff",
  "fdfdffffdffdfdg12/99fff999g28/bdfff9b9fffdfffffffbfffff9fffbddddg32/ddfff9g146/cffbbff",
  "fbfffdeffdffdffdfccffffffff9ffdbfdffffbg12/bg11/bfdefbffeeffffffffbfeebfffffffdfddffff",
  "eeffdfcfbfffffffdfccfffffffbg154/cd9fff9fffffeg11/dg13/dffffdg16/eg13/bg22/dbfff9fffff",
  "ffcfff8fdfffddg11/dcg28/dffefdg18/9g16/bfffffffffefffffeg11/efffffff99ffffdbffeg17/eff",
  "ffffff9fffff9g293/bffffbffffeeffffeeg15/eefbffeg31/ebffeeefffffffffeefffffeag10/efffff",
  "fbg15/effffffffbfbdff9g30/99fd999bg16/bbffbg10/eebfdeecfffffffbffffffbffaf9ffd9bbffeef",
  "ffffffffcdcdffeefffdeffbfbeefbffcfcfdg11/cfefdg14/def8g31/adffcfacefcfffffffbffffffdg1",
  "0/beefefcfffcf8fffcf8g17/"]

/-- Packed bitset 45 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask45 : Nat := sunMask% [
  "ffdg10/dffffffffdffdffdg44/bdffdf9fffdfffffffbffbffffffffbfffffbffffffffbfffdfddffdg31",
  "3/bffcdg45/bfffbffffffff9ffffbaeeg18/bffbfffffffeffbfefbg15/dg298/bdffbfffffffddg59/df",
  "ffb9g17/bfffbg12/ag24/bfffbg149/bg20/eeg14/dfeffdg12/bfffbg12/dfffffdg16/bfdfffffffeeg",
  "10/efffbffcg23/dffffdeffffffcdg19/deg19/effffffffeg23/cffddffddg12/dfffcdfdfffefffffff",
  "ffdg14/bg11/edg40/ag25/afffafffffag23/ebg11/9g16/bfffffefeg54/bffffeafefffffffffafffff",
  "affag23/eg14/bfffffffdffbfffbfeg11/cfccg14/dfeg19/bg25/afefffffff9fffffffbfeeg11/dff9f",
  "fcg20/dffddg17/dg49/bg11/bfffefffffffdffdffbfffefbfffffffffef9g162/bg12/dffffffefffdcg",
  "73/dg10/eg10/cdcg29/bfeffeffefeeg22/eg19/ag29/ag21/efefffefefffffffffeg315/dffffdg18/d",
  "g30/dfffffbg11/bfffff9fffbdg36/dfff9g149/bbfffbffffeg61/bg12/bfefbg16/effffefbffffffff",
  "feefffffffbg317/dg23/dg16/bg27/efffffffbbg26/eg313/bg138/bg58/bg12/bffeeffffffffbfffff",
  "ffffafdffdfbbffeefffffffffcfefffeeffffeffbffeefbg144/"]

/-- Packed bitset 46 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask46 : Nat := sunMask% [
  "ffdfddfffffffdffffffffdffdffdffffffffbffbg32/bffddf9g11/bffbffffffffbfffffbg12/dfddffd",
  "g304/bffffffffbg29/bg19/bfffbffffffff9ffffbaefffffffffbfefbffffebffbfffffffeffbfefbg31",
  "4/bdfd9fffffffddfdg57/dffdb9g17/bfffbg12/bfffbg20/bg153/9g20/eeffffffff9fff9dg18/bfffb",
  "g12/dg22/9ddfffffffeeg14/8ffcg23/dfffffeffffffcg41/effffffffeeg22/cfeddffddg10/dfdfffc",
  "dfdffeefffffffffdg14/bg11/eg13/dg27/ag25/efffafffffafffffffeg15/ebg17/9g10/bfffffefeg4",
  "2/effeg11/efeefefffffffffeffffffffag23/eg22/dffbfffbfefffffeffeffcfccg36/bg25/afefffff",
  "ff9fdfffffafeeffffffffefcdff8ffcffffffffdg11/dffdffdg14/ddfffffffdffd9g35/dfbg11/bfffe",
  "fffffffdffdffffffefbfffffffffef9g162/bg11/ddffffffefffdcg47/efeg15/effffffedffffffffbf",
  "effffefffffcdeg29/bfeffeffeffeg18/bg23/ag29/ag19/efefefefefeg310/df9g12/dg18/9fff9g31/",
  "dfff9b9g11/bfffff9fffbdffdg32/ddfff9g438/9fffbfffffeg47/eg13/bg35/cfffcfdfffdg13/eg31/",
  "eg37/bfffffffffefffffeg19/bbfffffbg20/eg313/bg89/bg79/9ffd9bg18/bfffbg11/effffefffffff",
  "fbfffffffffafffffffbffeefffffffffcdcdffeeg10/eefbg144/"]

/-- Packed bitset 47 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask47 : Nat := sunMask% [
  "ffdfffffffdffdffffffffdffdffdg44/bdffffdg11/bffbffffffffbfffffbffffffffbfffdfdfffdg339",
  "/effeeg23/eg14/eeg27/effeffefefeg15/dg310/dffcg61/bdg28/efffffafffbg174/dg20/eefffffff",
  "fdfffdddfeffdg12/bfffbg10/efffffffdg18/9ffffffffeg10/efffbffdg180/edg12/cg27/ag25/afff",
  "ag13/eg15/ebg11/9g22/eg44/eg17/eg10/befffffeg26/eg22/dffffffffeg11/cfccg14/dfeg45/efef",
  "ffffffffdfffffefeeg11/dffdffdg20/dffddfdg15/dfffffffdffddg37/bg35/bfffffffffef9g174/dd",
  "ffffffeeffdcg48/eg17/efffffeg11/eg10/cdcg31/effefffffeg17/eefffeg19/ag28/eag19/efefeg1",
  "5/eg299/dffdfffffdfdfffffffffdg13/dfffdg31/dfff9g13/bfffffffffbfddg189/bffffffffeg59/e",
  "fbg12/bfeebg16/effffefbg18/bg317/dg23/dg16/bg27/effffffffbg26/eg421/bg86/bffbg10/efbfd",
  "eeffffffffbffffffbg10/bffeg10/cfffffeffffdeffbg150/"]

/-- Packed bitset 48 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask48 : Nat := sunMask% [
  "ffdg10/dffffffffdffddfdg11/bg32/9ffdffdg26/9ffbg12/dfdfffdg305/eg36/eg33/dfffffeeg30/e",
  "ffffeg331/cg55/afffe9bg22/bffffffefffffafffbg19/effffbg147/dd9g20/eeffffffff9fff9dg40/",
  "dg17/9f9fffdffffeg10/efff8ffdg169/dg10/eg13/cg23/bfffag25/bfffafffffafffffffeg15/ebg28",
  "/bfffffeg59/eg13/bfffefffffafffffbg40/dffbfffbfeg11/cfdcffffffffbffeg24/bg17/dfffffffa",
  "fffffffff9f9fffffaffeg10/ddff8ffdffffffffdg11/dffdffdg14/ddfffffffdffd9g35/dfafffeffff",
  "fffafffeg13/efffffafffffffffef8g164/dfffffffffddffffffeeffdcg47/efeg22/efffffffffbg12/",
  "cdeg29/bfcffeffdg20/eeg23/ag28/eag19/cfefeg19/dg296/df9fffffdfdfffffffdg14/b9fff9g30/b",
  "dfff9bdg11/bfffffffffbg37/dfff9g146/efffbfffbfffdeffdffdffdfccffffffff9fffbg19/bg11/bf",
  "dg15/bfffbg15/eeffdfdfbfffffffdffdg162/cf9fffbfffffeg11/dg35/eg13/bg22/dg16/efdffffdg1",
  "2/eg31/eg37/bfffffffffeg25/bbffffffffeg17/eg14/9g293/bffffbffffefffffeeg16/eg36/ebffee",
  "eg28/effffffbg24/bg36/99fd99g18/bbffbg11/effffeefffffffbfffffffffafffffffbffeg11/dcfff",
  "eg10/beefbffffcg13/dfffdg14/dffcg31/adffcfacefcg14/dg10/beefffcfffdf9fffcf8g17/"]

/-- Packed bitset 49 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask49 : Nat := sunMask% [
  "fffafbfffbfbfbfafbfffeeffffeg12/abfffffffbfaaffffefffbffebfffffffbfefbfffafffffffffbfe",
  "ag10/afbfbffaffffbfffbfbg15/bfafbffffffffefffeeffffefffffeeeeffeeffffefeeg11/effefefff",
  "feg11/eeefffefeg15/efefffffffffeffffeffefffeeg24/afbffefabffffabffffffffeefffffffbg20/",
  "eeg18/ebg16/bfffffffffeafbffeaaffffbbfffebebfffbbbffffffffeefffbfffbbfffbbg23/bbbffbbf",
  "ffffffbfbfbffffffbffbbbffffffbbfbffbfffbfffffffbfffbfffffbfbffbfbbbfbbfbffbbg329/eg37/",
  "efffffafffabffffffafffebbfffbg17/bbffffffefffffafffefaffffbbffffbffffffeffffbg145/bfaf",
  "bffffffeffefbefffffffeeffafeffbafffbbfffffffffeffffefffbbfbbbfffffffbfbfbg21/ebfafeaff",
  "fbeabfefffbfabebffbffbbbg14/eeffffefeffefefffffeeffffffffeeg22/efefffeffeffffffffeeeff",
  "feefeffffffffeffeffefeeffffefffeffeffffffffeeg16/eefffffffffbffbbbfbfbbbefffefffffffba",
  "fffbeg12/bfbabffffffaffbabg24/aaffaffeffafffffffeeg11/afbebg13/afbfbg15/affeg11/efffff",
  "ag14/bffffffffeffbg11/affaffaffffffffaffeg23/efffffbg17/bfffffbffffebbffffbffeffeffefe",
  "effafffffbfeabg10/abfeffefffffbbfffffffafeag14/afefffffffbfbffaffafeabfffffffffefffbff",
  "fbg16/bfbbffbaffffbg19/baffbag10/bbg19/afffefaffbafffffffafffefffffbfefffffeffbafaffbe",
  "ffffbebffffbbfffffffffbfbg145/bfffbffffeffafefbfffeefffeffffffffbfbfffbfffffffbfeeffee",
  "efffeg11/aeeeg15/effffefefbffeefbfafeeffffefffeefeg14/eeeg10/efafeffeg16/efffffeeag10/",
  "eag11/ag13/efeeeg10/eaffffeag10/eefeffeefefefeg310/bffbffffffbfbg14/bbffffbbfbffffffff",
  "fbfbg20/bffbffbg11/bbg10/bffbg11/bg23/bg147/aefffbfffaffafabfefffffefeeffeeefffabebbg1",
  "0/eefeffefffbfbffffffffaafaeffffbbfffffffaaefafffffffefeeffaaeaafbfffbfaafbeg169/bfffb",
  "fffffeg13/ag23/efffffafffeg13/bfffbg17/bfafffffafffffafffeg19/eg446/babfffefbfffeefffe",
  "fffffeffbffeaebfffffffffaafffeg17/efebffeeafffffffffefeffffeafffffffffeabffffbg23/bfbf",
  "fffffffebbffafffbg12/baefffbbeaabfffffffbfaafffffffbafbbbfffffffefeeffefaafffffffbaeee",
  "ffffeefffffffbafaafffffffbfebeg14/aeafbffefffffefbffaffeg20/befaffffffffbffafeeeg15/aa",
  "ffefaeefaffffffffbfffffeffefbfffffaaefafafffafaaffefbfffbffffffffaefff"]

/-- Packed bitset 50 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask50 : Nat := sunMask% [
  "g73/bg17/bffbg14/bffbg44/eg11/eeefffefffffffeg21/eg11/eeffffffeg15/efefffffffffeg12/eg",
  "166/bffffffffbg26/bg22/bfffbfffffffbbg16/bfffbfffffbfbfffffbbffbfbg377/bg40/bg12/bg10/",
  "bg167/bg20/eeffffffffag23/bfffbg12/bg22/bg13/eg11/bg19/eeg11/eg16/eg31/effffffffeeffff",
  "eg17/efeg22/eg16/eeg13/bfffffbg19/eg27/ag25/efffafffffafffffffeg15/ebg36/eg59/effeffff",
  "ffffeg26/eg36/bfffffffeffeffefeeffeg33/bfffffffbg17/afefffffffbfbfffffafeebfffffffffef",
  "ffbg53/eg39/efeg11/afffefffffbfffffffefffafafffffffffeg164/bfffbg15/effffeg47/efeg15/e",
  "ffffffefffffffffbfefffffeffffefeg29/bffffeg16/effffffeg24/ag16/eg12/affffeg14/effeefef",
  "efeg596/affffbffffffffebg19/bbg23/bg10/bg17/bfffbg13/bafeffbfffbg175/bfffbfffffeg13/ag",
  "33/eg37/bg11/afffeg19/eg447/bffffefffffeg10/effffffefbg34/ebffeeg10/efeffffeag10/ebg61",
  "/bfefffbffffbg18/bfffbg11/effffeffffffffbfffefffffefffffffbffeafffffffbfefeg15/eeffffe",
  "g10/eg58/bfffefeeg17/eg10/beffefafffefffffffbg17/"]

/-- Packed bitset 51 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask51 : Nat := sunMask% [
  "g13/bg50/effffffffbg20/bg14/bffbffffffffbg17/bg12/efffffffffeg11/efffffeffeg14/efeg42/",
  "eg14/effeg29/afbffffefffffeg10/eg28/eeg46/eafbfffffffffbffffffebfffbfbffffffffeg13/bg4",
  "9/bfffbfffffffbffbg14/bfffbfffffbffffbffbffbbfbffbg605/afbg20/eeffffffffbg19/efffbfffb",
  "bfffffffffbfbg22/bfefeeffffffffefffffbfffffbffbfbg14/eeffffffeffffefffffeg33/efefffeff",
  "eg26/effeffeffeffffeg33/eeg12/bbffffbbg47/ag29/afffffag24/bg15/bg293/bfbbffbeffffbg56/",
  "bg17/bfffffffffbfeffffffffbbfaffbffffffebfffffbg157/bfffbffffeffbfffffffeffffeg14/bg13",
  "/efeg41/efbffeefbfffffffffefffeffeg27/efag21/effffffeg24/ag29/affffeeg13/effeefefffeg5",
  "96/affffbffffffafabg14/effffbbfbg32/bffbg14/baffbg10/effbbfbbfbfffbfbag182/eg13/ag29/b",
  "fffeg37/afffffbfffffafffeg19/eg446/baffffefffffeg17/eg16/eg20/bg14/efeffffeag10/bbffff",
  "bg23/bg10/ebbg25/bffbfbg18/bfffbbg24/bfefeffffeeg19/bfffeg15/eeffffeg10/ag23/bg16/eg17",
  "/bbg17/bfffffeffffbfffffbbffffafffefffffffbg12/affff"]

/-- Packed bitset 52 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask52 : Nat := sunMask% [
  "g40/bg32/bg35/bg181/afbg11/bg59/bg27/afbfffbg10/effbfffbg10/eeg450/eg47/efffffffafffeb",
  "g23/bg12/afffffbffffbg12/effffbg147/afbg20/eeffffffffbfffbg34/bfbg22/bfaffafffffbg10/e",
  "fffbffbg174/bbffffeg12/beg27/ag29/afffffag24/bg33/bg20/ag38/bg14/bg32/bg17/bfffffbffff",
  "ffbffffbfffffeffeffeffbfffffbffag24/bfffffffag17/afffffffffbfbfffffbffbg14/bg32/bg19/b",
  "fffbbg37/afffafffffffafffefffffbg10/bffaffffffffbfbg183/eefffeg47/eeeg22/efffffffffbg1",
  "2/eg17/eeg34/effffffeeg23/ag28/eag19/efffeg602/aefffbfffbffffabfffffffffeeffffffffbbfb",
  "bg20/bg10/bafag14/bbffbg13/bbfbffbfffbg185/eg13/ag33/eg13/bg35/afffeg19/eg447/bffffefb",
  "fffeeg16/eeg35/ebffeeag11/eg48/bfffffffffbfffffffbg12/bbg28/bbffbg10/eeffffeefffffffbb",
  "ffffffffeg19/bffbg15/beafbffeg37/eg31/afffefafefag25/bfffffafffbfbfffffbg17/"]

/-- Packed bitset 53 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask53 : Nat := sunMask% [
  "fffffffffbfffffbg25/bfffffffbfbfffffffffbg19/bg27/bg11/bg17/bfbfbg18/eg11/efffffeffeg1",
  "1/eg29/eg17/eg17/effffeg24/afbg11/bg86/eafbfffffffffbffffeffbfffbfbffffffffeeg450/eg47",
  "/eg36/bg12/afffffeffffbfffffbg11/bg147/afbfffffffffeffefffffffeeffafeffbbffffbg58/bfaf",
  "eafffffbffffffffefefffbffbfbg169/bffbg14/bfffbg13/bffbbg10/ag29/ag30/bg309/bfbfffbffff",
  "fbg19/bfffbg38/effbbg17/bg10/bffeffbfffffffbfffffbg11/bg157/bfefffffeffffeg22/bfeg47/e",
  "ffffeeg11/effffeg17/eeg34/eg31/ag13/efefeg11/ag19/efffeg602/affffbffffffffabg10/efffff",
  "fffbbfbg11/eg29/bbfffffffbaffbg19/bfffbffag182/eg13/ag29/bfffeg17/bg17/bfeg11/afffeg19",
  "/eg446/bbffffefbfffeffffeg12/ag11/abg28/eag11/effffeag10/bfffffbg23/bfbfffffffffbbffbf",
  "ffbg12/bag17/bfebfffffffbafbbg16/aafffffffbafeeffffeeg19/bg18/bfbfbg144/"]

/-- Packed bitset 54 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask54 : Nat := sunMask% [
  "ffdffffffb9ffdfbffffffdffdffdg11/bg27/dfdff9dfdffddfdff9fffffbg13/bbffbfbffffffbfffdbd",
  "fffdg162/df99fffff9ffff9fffffffffdfdg30/bg11/effff9ffffff9ffff9g12/8ffffbffeffffffff9f",
  "fedffcffdg10/efffffcdfffdg28/effeeg23/efffffffecfeeffeefeffdg12/dfffffffffeeeeffefefef",
  "ffffffffddg315/dffcdg52/ddafffc9bdfffdg17/bffffffefffffafff9bbffffbg17/bg147/bfbffffff",
  "bffffbffffffffeeffffffffaffbbbg33/eg14/effeffffffffafffbffffag10/efffaffbg180/edfffdfd",
  "ffffffcfffeg19/bfffag13/dffffd9ffffbbfffa9g12/eg16/bg28/bfaffbag19/effbag20/eg10/affbe",
  "ffeg10/beffaffefffffffbg17/bg17/bfffffdffdfffdffeg10/dcdcfdfffffffffeg21/eg11/effddded",
  "eddfffffffcfdfffddffddffffffffeg10/ddfddffdfffffffffeg10/dffddf9ffff9fffffffffdddfffff",
  "fdff99bg27/dffffffdfafffef9ffff9fffffffff9fdfffeffeffaff8ffff9fffbfb8g164/dffffffff9dd",
  "ffffffcefcdcg39/dfdfdfeffecfdfffffdbffffaffccffffcffffffffabfeffdg25/eeg14/cffeffdffdg",
  "17/eeg23/afffffdg22/e8g19/cfefcg22/eg292/ddf9bdfffdfddffdfffdfdg12/bbfffbg26/dfffbdfff",
  "9bddffdfbfffbb9fdf9ffdffbffdg21/bff9g11/bg148/efeb9fffbfcfdabbdffdffcfccffffffff8ff9bg",
  "19/bfffffdffdffafdaebdfdfffffffffaffcabg12/afeaffcfdfafffffffcffdg15/bfbfff9f9g26/9df9",
  "g21/bffffffddffbfdbfffddbff9g13/dbffbfdbg20/9g12/bfbfffaffdf9bff9ffeg10/eg41/dfffddfff",
  "fff8effffbbfffbfffffffafff9fffffffbg10/dffffdg12/eeg27/dffeeg36/bfffffffffeefdg11/bfff",
  "efffffeg10/eag16/eg11/eafbg290/eeefffffbfeffeaffffeeg13/effeeg31/efffeffffeefffffffeff",
  "eeg13/effeffefefag32/bfbfffcfbf9fffffffddfffffffffddfccdg18/baffbfffffffffcac9deceefff",
  "ffffbbfddff8d9ff9ffbefbafaffdfff89ffc9ffffe9fffffffffbeafbfeffcfffffff9dffdfffffffeccf",
  "ffffffffcdffcg29/dfadffcf8cffcfffffffbffffffddfffffffffbeefff8fff9f9fffdf8fdg10/effff"]

/-- Packed bitset 55 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask55 : Nat := sunMask% [
  "ffdfffffffdffdffffffffdffdffdg44/bfffffdfffff9fffffbg26/bfffdfdfffdg339/effeeg23/eg14/",
  "efffffdg22/effeffefffeg326/dffcg59/efbdg28/efffffafffbg195/eeg47/eg26/bffffffffeg10/ef",
  "ffbg183/edg12/cfffeg19/bfffag29/ag13/eg16/bg30/efffeg44/eg14/effeg11/effaffeg59/eg10/d",
  "cdg34/eg17/efffdfffffffefffffdfffddg19/dffddg26/ddg17/dg10/ddg37/afffffbg14/dfdffffffe",
  "fffffag11/bg174/ddffffffeeffdcg48/eeffffffffbfffffffefffffefffffffffbg46/cffefffffdg17",
  "/eeg23/ag28/eag19/cfefeg315/dffdfffffdfdfffffffffdg53/bbffffffbfffbfbfffffffffbffdg21/",
  "bg175/defffffdffdfccffffffffdg38/efbg15/ebg16/effdfdfbfffffffdffdg162/df9fffdg67/bg22/",
  "dg18/dffffdg41/dffeg37/bfffffffffeg14/bg20/eg17/eg421/bg85/bbg14/ebffeg16/bg10/bg13/cf",
  "ffffeg51/efffeg35/efaeg28/bfffffeg29/"]

/-- Packed bitset 56 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask56 : Nat := sunMask% [
  "g10/bg62/bg35/bg183/bbg10/bg42/bg11/effffbg24/bffffbg18/eg53/effeeg23/eg17/eg25/effeff",
  "efffeg329/eg55/afffebbg22/bffffffefffffag28/bg149/bg21/effffffffeg38/eg26/bffffffffeg1",
  "4/ag183/eg13/efffeg23/ag29/ag13/eg16/bg34/ag19/efffeg31/afffeg17/ag76/eg11/eg41/eg79/b",
  "g60/ag29/efffffag10/bag182/eeg52/eeg22/efffffffffbg46/effeg23/eeg23/ag29/ag19/efffeg40",
  "4/bg201/bfffffffffebbfffffffffeg32/bg11/bffefbg15/ebg13/bffeffffffbg193/eg53/bg59/eg69",
  "/bg78/bg298/bffffeaffffeeg16/eeg40/eeg10/eg17/effffffbg42/bg21/eeg19/bbffbg10/eebfffee",
  "g25/bbfeg27/bfefbfeg34/efffeg31/afffefaeffeg25/beffffefffffbg23/"]

/-- Packed bitset 57 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask57 : Nat := sunMask% [
  "ffdfffffff9ffdffffffffdffdffdg39/dffffbfffffdfffff9fffffbg30/dfdg166/dffffffff9g14/dg3",
  "2/bg11/eg11/dg17/9g44/dg32/efffeg23/efffffffeefeeffefffffdg25/eg333/dffdg55/afffefbg29",
  "/efffffag483/edg12/cfffeg19/bfffag29/adg12/eg16/bg30/bg23/efffeg31/efffeg17/eg73/dcdg3",
  "4/eg17/efffdfffffffcfffffdfffddg19/dffdg27/ddffffff9g60/eg10/9fffffffffdfdffffffeffeff",
  "effff9fffffbg174/bddffffffcefeddg41/dfffeffeeffffffffbfffffffcdffffcffffffffeg47/dffff",
  "ffffdg42/ag29/8g19/cg319/dffdfffffdfdfffdfffffdg44/dfffbffffbbdfffdfbfffbf9fffdffdffbf",
  "fdg187/efffffffdfdffbfffdffffddffffffffcg29/dffdffefffebg16/bg13/efffffcfdg36/dg26/ddg",
  "23/bffffffddffbffffffdffff9g17/bg42/effdfffff9g86/afff9g18/dffffdg41/dg40/bg24/bg345/e",
  "efffffbfffffbg19/efffeg40/eg11/eg20/eg42/dg46/bag14/effeg14/dff8dfff9g19/dg46/eg10/eff",
  "feg31/afffefaeg34/eg29/"]

/-- Packed bitset 58 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask58 : Nat := sunMask% [
  "fffffffffbbffffbg24/bg44/bg37/bg170/bg53/bg11/eg29/ag545/efffefbg35/ag200/eg47/eg17/ef",
  "fffffffaffffffffbg198/eg13/efffeg23/ag24/bffffabg29/bg33/bag19/efffag31/efffeg17/ag28/",
  "bg17/bg15/eg11/eg35/eg11/eg17/eg47/eg21/bg22/bg37/eg10/bfffffffffbg11/bffeffffbfffbfbg",
  "183/eefeg47/effeeffffffffbffffffffeffffefffffffffbg98/ag29/ag19/eg354/bg47/bfffffbg49/",
  "bg150/efffffffeffbffffffffeg11/afffbg19/bg11/efffeg31/bffbffeg186/eg10/eg72/eg11/bg28/",
  "eeg31/eg36/bg10/eg13/bfffeg17/bg29/bfbg298/bfffffafffffeg13/efffeg40/eeg10/eeg19/eg44/",
  "bfbg22/eg19/baffbg10/eeffffeeffffffffbfffffffbg19/bg19/bfafbfeg34/efffeg31/efffefafffe",
  "g25/bfffffafffffbg18/effff"]

/-- Packed bitset 59 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask59 : Nat := sunMask% [
  "ffffbbfffbbffffbg17/bffffffbbfffffffbfbbffffffffbg23/bfffffffbfbfffffffffbfbfbfbfffffb",
  "fffffbbg14/bfbfbg147/afbbfffffeffffbeffeffffffffaffafbg15/bfbffffffbg11/eg29/affafbfff",
  "bfffffbfffffafbg15/eg155/bfffefaffffffeffffeeffbfafffffaag32/effeffffffffbg13/bfffffaa",
  "g10/eeffefbbg167/bg59/efffffffefffefbg16/bfffffbefffefffffffafffffaffffbg12/affffbg145",
  "/efabbffffffeffeffeffeffeffeffaefffbfffbbbg31/efeffefffbfffffffaffafffeffffaffabffffbf",
  "fffffffeefeg14/bffbfbg160/bbefffefffffefffffffefffeffffffffbffbbg10/ag17/bffbfffbfbffa",
  "bg25/bfffbg33/bafefffeg10/bffaffbag10/bg12/efffffffefffeg13/bffbag10/bag16/bg14/bffbff",
  "fbffbbbfffbffeg11/effffbbfffbbbfffbg19/affbffffffffeg16/bafffffffffbg19/afffbg12/bafff",
  "ffffbbg10/bfbg15/bfbfffbbbg30/efffffefffbffffffbeffbfbfffbg11/bffeffbfffffbbbg15/bfbg1",
  "56/effeffeffeefffffefeffeffebfeeffffffffbg11/bg10/effeeffffffffbffffeffeeffffeffeffeef",
  "fbffffeffeffeffeg14/effeg66/ag13/efffag11/ag19/efffeg322/bfffffbg15/bfbfffbfbfffffffff",
  "bfbg33/bfffffbfbg45/bfbg147/bffabbfffbfeffabfefffffeffeefabfafbabfbbg10/eg20/effeeg13/",
  "abfaabg13/bfbffbffbbg182/effefffffffeeffffag29/bfffag13/bfffbffbfffbfffffffeg11/bfffff",
  "fffefffffbbg12/eeg31/efffffafbg16/bg10/bbg10/efffffebffffffbg15/afbfffbg29/bfbg297/bbf",
  "fffeabfffeefeg11/effaeg10/abg19/efffeffffeaffffffbfffeeg19/effbag22/bg11/bbffefbfbffff",
  "fffeffefbafbfffffeeg10/ebfffffffbafbbffffffffefeeffffaafffffffbafaebfffag14/bfffefbafe",
  "bg13/bbfbfbfefbabffffffeffbebg18/efffeg10/bbbg18/efffefaffbafffffffbffbfbfefffbg12/aff",
  "bbfaeffbg14/efbfb"]

/-- Packed bitset 60 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask60 : Nat := sunMask% [
  "fffffbfffbfffffbg24/bbg63/bfbfbg13/bg167/affbfffffeg17/ag29/bg11/eg29/affafffffbg29/eg",
  "506/efffeg24/bg12/afffffbffffbg17/bg147/afbffffffeg14/effeffffbfffbbbg60/affafffffbg29",
  "/bfbg160/bbffffeg13/eg27/ag26/bffag30/bg33/bag19/afffag31/efffeg13/bfffag10/bbg16/bg17",
  "/bg161/bfbg17/bfffbbg37/efffbg28/bffeffffffffbfbg183/eefffffffeg41/effeeg13/effffffffe",
  "fffffffffbffffeg23/effeg66/ag29/ag19/eg348/bfffffbfbg51/bg49/bg147/bffffbfffbfeffabfff",
  "ffffeffeffbfffffabfbbg31/effeeg13/abfeag14/bfbg200/efffffag107/eg447/bffffefffffeeg13/",
  "effeeg31/efffeffffeag10/eeg19/eg38/bfffefffbg12/bafffffffeeg19/baffbg10/efffffeeffffff",
  "fbbg47/bfbfbfeg34/efffeg31/efffefafffafffffffbg23/afffffbg18/effff"]

/-- Packed bitset 61 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask61 : Nat := sunMask% [
  "fffffffffbfffffbg25/bfffffffbfbfffffffffbg47/bfffffffbfffffbg15/bfbfbg147/affbg11/effe",
  "ffffffffbg41/eg29/affag11/bg23/eg159/eg17/bg41/effeg29/eg185/bg59/efffffffefffeg24/bg1",
  "2/afffffeffffbg17/bg147/abbfffffffffeffeg11/affffbfffbfbg55/effffaffafffffbffffffffeeg",
  "182/bbg31/bffbg11/ag26/bffag30/bg309/bbg10/bfbg17/bfffbg32/efffffefffbfffffffeg20/bffe",
  "ffbfffffbfbg15/bfbg159/efffffeffffffffefffffeffefffffffffbg22/effeeg22/effeffeffffffff",
  "effeffeg17/effeg66/ag13/efffag11/ag19/efffeg322/bfffffbg15/bfffffbfbfffffffffbfbg39/bg",
  "49/bg150/bfbfffbffffbbfeg17/abfbg32/eg18/bffag19/bffbbg182/effeg13/ag29/bfffeg13/bfffb",
  "g14/eg11/bffffffffeffffffbg12/eeg445/bbffffeg23/ag11/bbg28/eag34/bg23/bg11/bbffefffbg1",
  "2/bafffffffeg11/ebfffffffbafbbffffffffefffffffbafffffffbbfffffffeg14/bfffffbg18/bfbfbg",
  "144/"]

/-- Packed bitset 62 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask62 : Nat := sunMask% [
  "g40/bbg43/bfffffffffbg11/bfbg181/affbg23/effeg26/bg11/eg29/bffafffffbg29/eg155/bfffefa",
  "g11/eeffffefffffeeg32/effeffffffffbg19/eeg16/bg236/efffefbg22/bg12/afffffbffffbg12/bff",
  "ffbg147/ag23/effeffffffffbg35/effffffbg22/abffffbg198/efffffefffffffefffeg23/ag24/bfbf",
  "fabg63/bag19/affbag31/efffeg17/ag28/bg14/bffbg15/eg11/eg35/eg11/eg17/eg47/eg21/bg21/bb",
  "bg30/efffffffffbffffffbfffffffffbg11/bffeffffffffbfbg177/efffffeefffffefeffefffbfeeg31",
  "/effeeffffffffbffffffffeffffefffffffffbffffeg23/eg69/ag17/bg11/ag19/eg326/bg27/bfbg45/",
  "bfffffbg49/bg150/ebbffffffffbbfffffffeg11/abfbbg31/efffeg17/abg216/eg72/eg11/bg15/bg12",
  "/eeg31/efffffeg30/bg10/eg35/bg29/bfbg304/afffffeg13/effeeg35/efffffbg10/eeg19/eg174/ef",
  "bg11/bg20/efffeg31/efffeffffbbg31/eg24/efbff"]

/-- Packed bitset 63 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask63 : Nat := sunMask% [
  "g85/bg23/bg29/bg151/affbg11/effeg38/bg41/bffafffffbfffffbg23/eg155/bfffefag17/efffffeg",
  "45/bg19/eeg17/bg227/eg13/bg35/ag176/ag11/effeffeffffffffeffffffffbg42/bfffffffag14/abf",
  "fffbg240/ag29/ag352/bg23/bg42/bg28/bffeffbfffffbg17/bg161/efffffeffffffffeffeffebfeg59",
  "/efffffeffffffffeffeg23/eg66/ag17/bg11/ag19/eg326/bg27/bfbg45/bg53/bfbg152/bfffffffffb",
  "feg17/abg56/ag257/bg32/eg11/bg28/eeg451/eg23/eg42/bg10/eg338/"]

/-- Packed bitset 64 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask64 : Nat := sunMask% [
  "f77777bf73f7b373fbb3733ff377b3b37b33f77fffb37ff3b37b3fbb7b33b37333ff7f3fb37373fffbbff7",
  "7777bf7f3ff7733bfff777fb7f33b373f7b37bffb37333fffffff373bb6f622fffffffefeaaf6f72277f73",
  "b76f7227efeaffffffff6f6a276f6b776f62a76fff2f6f6267efeaaffff7776f6f3f7f622fef6a27ff7337",
  "6f62ff7ffaff7f7337ffffff6f6f2f22f2632f736723f2632f72632262e7227a63666efff2eff7a26a632f",
  "6a73f2626362ff6f2666e3bffbfff7777766666f37737faf6263f373736263ff3a6ff3b37373f66f7b6266",
  "6f33f3333f73377777773f7f3fbbfbfb3f73f333fbfb77fff73b7bb33bfbb33f7337f37fff337b7fbffbff",
  "f77f7f33f73f3f73bbff7333f3733f3373373f7ff333733337ff3bffffff226fa76f6f2722ef2fb37f7722",
  "6fffaaefafa26fff326ff7666f67aa6f372f6ff7f26faf226f67afefaff77f77226f2fffffffef6f67ffff",
  "ff377f372ffff7bbffbf2e6f3g151/2ff22f2ff2672ff2233ff3376ff2e33ff22ffffafb3ffff3ffffff2f",
  "ff332ff2236fff2f2ff263g12/2ff72f2ff2fbbfff27ffff332ff2f76ffaf3bffbbbfffffffff22bg144/2",
  "2622b6f6e6f6f666f22722b2362eb26622bbffbfb3f6ffbffffff2a6abf22622b626f2f22626bffeeaff77",
  "7ff226f6f266f2baf62aff3f33f22622fa26afb33733b266f2bffffffe6666faf62272262232272a36666e",
  "7fffffffafaff326ff3226b232a6a37226223726faf626663afeaffffffff22662f666f2baf6223ffffff2",
  "27237226af3ffffff376f3b626a2bf7677fff632ff3733bfb732ff363abfbebabf76bfbf37ffbf36b2bfff",
  "ffff7632ffffffff36f6bffebaff77f7fffffaff76f2bfffffff3737bf363fff7ebfbfffffff7ff2bf3732",
  "bg288/6263332f63773373fb22f33f2263bf337333337bfbb26ff7236bf3aa7b33fa633366ff7f2f7373af",
  "ebbff77f7722677ff6633fef677ff373b32263f7226bf3337fb3f66f3f62633b26f2ff6f6e67ffffff3272",
  "63f273e32a62f3226afb726ff3227a63aa6a73226263666f6ff36363afeaefffffff23666fa6ea6befe6e7",
  "fbfbfbaafeff626af73373f3266f6b6e626bf26227ff7267f2623ff27227f26fa7ffeaaff26afff37ffffa",
  "faaffaeb37f26237f26f2ff37377ffeeeff777f7fffffff6f22fff6627fffffff66227f26af7fb7737ff6f",
  "3ff2662f3f6f2f2ff62fffffff33773faaeeaf2a662f2a6eff766fff666e6fbaeebf22662f62ef2ff2666f",
  "afeeaffffffff2662f26662ffffffff3773f62666f266eff7f773f266f2f62e6af2ff6af2fffaf2ff2ag13",
  "/3ff2af66feff32ffff22faef2afabf22f2affag10/affaaff7f7ff33feaf2fffaffffffffbf3bfaafaaf2",
  "2faffffffff26ffaf62f2afff623bff626fff622bfff22bffeaabffffffff6afbff6ffbffea2bff6abbff6",
  "32bff6f2fff6f6fffeaeffff7ffff66afffeaafff6e6fff77g10/6afbfff33bff6f2g151/2676f76f76f72",
  "a76ff6a76f7227ff7ffffff667eff3f7fff2f7ef7fafef76276f7f27fff2276f7fffffff777f72276ff2f7",
  "6ffaffefff77ff72a76f72ffef73377f72effff6276ff2a6f2f2f6a6f22622f22726f2f62ef776f6f33fbf",
  "ff26fff22fa2g13/626f2f22627fbffbbff7777f22662f26626faf722ff3733f3f733ff2eaff33773f266f",
  "3g151/337333ffffff2262a32272232263a322662ffffffffeefff277a232a6a37226223eaefef626263bf",
  "eabff777772266ff267fafaf6223f373ff226267226af3f3f33327ef2b62f66bg144/6262f36fe3776f66f",
  "773f373f2f2f3626273626afbf26ff3626a737a6a7f66627f636f7f6262ffefeafff777f7ffffff66627bf",
  "f6273f37373626677eafaf3fbfbfb667f7b66627b2663232f6f2722e2272272232262a722e22f226afbf26",
  "fff226a232a6a3f6666f7ffffff326273afeaafff7777ffffff27632bafe223f37373226237ffffff3b733",
  "36fef6f63622bffffffffeaaffbeeabfbfaebffeeeffffffffbeafffbeffbffebabfbefbbfbfbbbffefaff",
  "bfafbfffaag15/eaafffeaabfbfbbbfbeaaffbeffbfbfffbffffabfbeabb26662b2ff227f66f2326722f37",
  "62ab267223aeeafb3feff326ea233e6a33a6623367ff2f666677afeaaff7f77f26666fafeaabef6f67ffff",
  "ff2662ff26faf33f7f33266f3b66622bg144/"]

/-- Packed bitset 65 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask65 : Nat := sunMask% [
  "f77777bf73f7b373f3b3733fb373b3b37333f77fffb37ff3b37b3fbb7b33b37333ff7f3fb37373bffbbff7",
  "7777bf7f3fb7733bfff777f37f33b373f7b37bffb37333fffffff3733b6f622fffffffefeaaf6f72277f73",
  "b76f6227efeaffffffff6f6a276f6b376f62276fff2f6f6267efeaafff77776f6f3f6f622fef6227ff7337",
  "6f62f76ffaf77f7337ffffff6f6f2f22f2632f626722f2632f72632262e3226263666efff26ff3226a632f",
  "6a73f2626362ff6f226263bffbfff7777766666f37737faf6263f37373226377226ff3337373f66f7b6262",
  "6b3373333f73377777773f7f3fbbfbbb3f73f333fbfb77fff7337b333b7b333f7333f37fff33737fbffbff",
  "f7777733773f3f733bff7333f3733f3373373f7ff3337333377f3bffffff226f272f6f27226f27337f3722",
  "6fffaaefaf226fff326ff7666f672a6f372f6ff7f26f2f226f67afefaff77f77226f2fffffffef6f67ffff",
  "ff337f372ffff7bbffbf266f3g151/2ff22f2ff2272ff2233ff3332ff2a32ff22ffffafb3ffff3ffffff2f",
  "ff332ff2236fff2f2ff263g12/2ff72f2ff2fbafff23fff3332ff2f72ffaf3bffbbbfffffffff22bg144/2",
  "2622b6f666f6f666f22722b2262ab22622bbffbfb3f6ffbffffff2a6a3f22622b626f2f22626bffeaaff77",
  "7ff226f2f266f2baf622ff3f33f22622f226afb33733b266f2bffffff6666672f62272262232272236666e",
  "7fffffff2faff326ff3226b232a6a33226223626f2f226263afeaffffffff22662f266f2baf6223ffffff2",
  "26237226af3ffffff266f3b62622bf7677fff632ff3733bf3732ff363abfbebabf36bfbf37ffbf36b2bfff",
  "ffff3632bfffffff3636bffebaff77f7fffefaff76f2bfffffff3733bf363fff36bfbfffffff7ff2bf3632",
  "bg288/2263332f63373373f322733f2263bf337333337bfb326ff3226bf32a6b33f2633366ff7f2f6373af",
  "ebbff77f7722673ff6633bef6777f373332263f7226bf3337f33f66f3b62633b22f2f36f6667ffffff2272",
  "63f262e32262f3226afb326ff3226a632a6a73226263626f6ff26363afeaefffffff22666f26626bef6667",
  "fbfbfbaafaff226af3337373266f6b62626bf26227ff6227f2623ff27227f26fa7ffeaaff26afff37ffffa",
  "faaffa6b37f26237f26f2ff37377ffeeeff777f7fffffff6f22fff6227fffffff26227f26af7f37337ff6f",
  "3ff2622f2f6f2f2ff62fffffff33773faaeeaf22662f226eff766fff666e6faaeebf22662f626f2ff2666f",
  "afeeaffffffff2662f26662ffffffff3773f22662f226eff3f773f266f2f62662f2ff2af2fffaf2ff2ag13",
  "/2ff2af66feff32ffff22faaf2afabf22f2afeag10/affaaff7f7ff22f6af2fffaffffffff3f3bfaafaaf2",
  "2faffffffff26ffaf62f2afff623bff622fff622bfff22bffeaabffffffff6afbff6ffbff6a2bff6a3bff6",
  "32bff6f2fff6f6fffeaaffff7ffff662fffeaafff666fff777fffffffff6afbff733bff6f2g151/2276f76",
  "f76f72276ff2276f7227ff7ffffff667eff3f7fff2f7ef7fafef72276f7f27fff2276f7fffffff777f7227",
  "6ff2f76ffaffefff77ff72276f72f7ef73377f726ffff6276ff226f2f2f622f22622f22722f2f62af666f6",
  "f337bfff26fff22fa2g13/626f2f22627fbffbbff7777f22662f26622faf622ff3733f3f733ff26aff3373",
  "3f266f3g151/337333ffffff2262232272232262a322622ffffffffeefff226a232a6a33226223eaefaf22",
  "6263afeabff777772266ff266f2baf6223f373ff226227226af3f3f333266f2b62f22bg144/6262f36f627",
  "76f66f773f373f262f3626273626afb726ff3626a736a6a7f62627f626f7f6262ffefeafff77777ffffff6",
  "6627bff6273f3737362627762faf3fbfbfb666f7b62627b2262232f6f272262232272232262a322622f226",
  "afbf26fff226a232a6a3f6666f7ffffff226273afeaafff7777ffffff26632baf6223f37333226237fffff",
  "f3373336f6f6f62622bffffffffeaaffbeaabfbfaabffeeeffffffffbeafffbeffbfbebabfbefbbfbfbbbf",
  "fefaffbeafbfffaag15/eaafffeaabfbfbbbfbeaaffbeffbfbfbbbffffabfbeabb2662232ff227f66f2326",
  "722f2662a3266223aeeafb3f6ff3266a232e6a3326623366ff2f666677afeaaff7777f26662fafeaabef6f",
  "67ffffff2662f726faf33f7f33266f3b66622bg144/"]

/-- Packed bitset 66 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask66 : Nat := sunMask% [
  "ffffffbffbfffbfbffbg11/bffffbg12/bffbffbffbfbg13/bfffbfffbffffffffbg10/bfffffffbffffbb",
  "ffffbbffffbbfbfbfffffffbfbfbffeag11/effefffafffffffeffeffefeag11/affefebffeffbag10/bff",
  "effaafffffffefefbfffeeffffeafffffbbfefeag11/bg10/efaffafafbfffbeffbffefeffaebfeeeefeaf",
  "efbg18/efeeg19/bfffbffffffffeeeeefffffffefeafffbfffffbebfffaeffbfffbfbfffffffaefeffffb",
  "ffbffbbfffffffbfffbfffffffbffffbbffffbffffffbfffbbbffbfbbfffbfffffffbffbg14/bfffbfffff",
  "bbfffbfbfffbbfbffbffbffffbg26/efeffaffbffbfffffeeffffaeffffbeg10/effeffaefbg14/bg17/ae",
  "fag23/bg459/eafbfffffffffeeffffaabffeeefffeebbfffbfbg14/efbfffffeg10/bfbg20/efabffeag1",
  "0/efafffeffffffbfbg13/eeeffffffeffefeefeefeeg26/effefeefefffeffeg13/efeefffffffffeeeef",
  "feefefefeg17/eg15/eeefeg10/baffbfbbffffbbffffffffbffbbg13/bfbbbfffffffffbag16/bag11/af",
  "ffffabg13/bfbfffffffbg15/babg290/ebfbbfebfffffbffaffbbfffffffbfffbbbffbfbg12/affbbbfff",
  "ffbffffffbffbfbeffbbfffffffbfffffffffbfefeffffffbbfafebffffeffffffffbffffffefeffffefaf",
  "fffffeffffffffafaebfeffeffffffbg19/afafbfafffbfffffffbfbfffffaeg10/eeffffeebfffefffbfb",
  "fffffefffafffffbfbfbfffffffefaebfbffffffffeffafebffbfeafffefefffeebfffeefffffffffafeaf",
  "faffbffaffbg16/eeg14/efeafffeeg11/effffeg16/afeafffffffbfffafffffffbbg10/afeebfafeeg20",
  "/aaffag13/efeeaffffffffaeeaffeeeeffffffffbffbfefeeefaeeg16/bg19/bg17/efffffefffffffffa",
  "fafffffafffafbg17/efffffffffbfeg15/bfffffffafffbg17/ag437/affffffffeffaffbffag17/bg11/",
  "effeg20/bg17/affbffeffeg17/bffag167/bfbfbfffffffeffefaafaabffffffaafebg16/eefaafabfaaf",
  "fabfffffffbfbfffffbbfffffffeffefffeffafaffffbfbffffaffaefbbfffbfbfbfbffffffeafeebg145/",
  "efeg11/eg23/efffffffffefffffefeffeeg16/effeg15/efffffffeffffffffeffeffeeg16/eefefffeff",
  "ffbfffbffaffafaaffabfeffefaaffbfaffffbffffffbaffabaaffbfeg11/bbfffbefffag17/ebfffffbff",
  "ffffafffbg19/efffabfffffffffbaffffefffffaebg14/eeg11/babffefbbffffbbg11/bfffaag15/eeag",
  "10/bbfffebffffeffbfffffbffffffffeabbfffffffffbbfffffffaefaaffffffffefebbafeafbffffffbf",
  "faafbffbbfaefbbbg12/effaafffffffaeeeeffffeebg12/afefffaefffbg12/eeeaabg144/"]

/-- Packed bitset 67 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask67 : Nat := sunMask% [
  "fffffffffbfffbfbg57/bfffbg23/bfffffffbg11/bg17/bfbg20/efffefffffffefffffeg17/effffffff",
  "feg29/bg19/eg30/bfbfbffffeffbg11/eeefffeg24/eeg19/bg13/eefefffffffffeag23/bfbfffffffef",
  "ffffffbffbfffbg25/bffffbg18/bfffbfffffffbffbg14/bfffbfffffbffffbfbfffbfffffbg604/eafbf",
  "ffffffffeg10/eeffffefbffffffbg33/bfbg22/bfffeag12/bg10/bg17/effffffeffefefffefeeg32/ef",
  "efffeffeg26/effefffffeg52/bbffbfbbg14/bffbg29/ag29/afffffabg23/bg15/bg292/ebfbffebffff",
  "fbg14/bfffbg37/bffbg24/bfefeffffffbffeg16/bffffffffeg148/bffffffffeffafefffffeefffefff",
  "ffefbg20/efffffeg35/efebfffeeg11/eg36/ag21/effffffeg24/ag29/affffeeg16/eeg602/ag11/aff",
  "bffeg17/bg53/effbg23/bffag169/bfffffffffeffefeefeefffffffaeg23/efeffaeffeg32/effffag11",
  "/affaefbg17/eefeg291/effffbffffffaffbfeefffffeg10/ag17/eeffffeg12/bg33/bffffffag23/eg1",
  "4/baffffefffffeeg16/eg16/efffffffbbg11/bg21/eag10/bfffffbg23/bg11/bbg20/effbffffbfbg19",
  "/effbbg25/eefeffffeebg37/eeeg146/"]

/-- Packed bitset 68 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask68 : Nat := sunMask% [
  "ffffffbffbffffffffbg16/bg15/bffbffffbg30/bg23/bfffffbfffffbffbfbfffffffffbg20/efffeg31",
  "/efffffefffeg89/effbg11/eg30/eg34/effefffffffffeg24/bfbfffffffag10/bffbg25/bbffffbffff",
  "ffbfffffbffffbg34/bg10/bfbfffffffffbfffffffbg26/effffeg18/eg58/eg629/effffffffeffeffff",
  "eeffeg31/eefffffeffeg26/effefffffefeg35/eg14/bfffbfbbg14/bffbbg15/bg12/ag29/afffffeg16",
  "/bfffffffbg15/bg299/bfffffbffeffbg12/bbg22/bbfffffbg36/efeffffffbg19/bg13/effffffffeff",
  "ffffffafbebfefffffffffbg19/efffffafffbg28/efffffeffffffffbfbfffffffffbfffffbfbfbg22/ef",
  "fafffffbffag11/bg14/bffffffffbffaffbg74/bg14/affffffffbg12/efbg26/bffag29/afffffeg17/e",
  "g20/bg19/bg33/bfbfffffffffbg47/bg467/eg11/affbg20/bg56/bffeffeg17/bffag179/effefaefbg3",
  "3/efffffeffeg25/effffffeffffag14/beg19/eeg298/bffffffaffbfbeffbffeg22/bbfffffeffbg48/b",
  "ffffffbg38/bag10/beg28/bfbffefbfffffbbg34/eg10/bfffffbfffffffbg14/ebg12/bffffffffefbaf",
  "fffffffeffbbfffbfbfffffffffbffffffbffeffbg26/effeg26/efffbg13/eeg147/"]

/-- Packed bitset 69 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask69 : Nat := sunMask% [
  "fffffffffbfffffbg19/bg15/bg29/bg27/bg11/bg17/bfbg20/eg11/efffffefeeg11/eg26/effeffffff",
  "ffeffffffffeg17/eg22/effffafafbffffeg10/efffeeefffbfffbg68/eafffbfffffffbfffaeffbfffbf",
  "bfffffffeeg155/effffag12/effffbefffffeg55/bg23/bg459/eafbfffffffffeg10/eeffffeffbfffbf",
  "bg62/eag10/eg184/bffbg32/bffbbg10/ag29/ag30/bg309/bfbfffbfffffbg19/bfffbfbg36/effbg29/",
  "bffeffbg13/bg166/effbfefffffeffffefffffefffffeg10/bfeeg46/effffeeg11/effffeg18/eg34/eg",
  "31/ag13/efefeg11/ag19/efffefefeg598/bffffffffeffaffbg20/bg14/eg38/effbg23/bffag179/eff",
  "eg13/ag20/eefffffffaeffeg16/bg15/effffag14/aeg10/bffffffffeefeg443/baffffefffffeg16/ee",
  "g11/bag11/bg16/aeg16/eeg10/bffffebg13/bfffffffffag11/bbg20/effffefeeg11/aafffffffaefbb",
  "g13/effbefffffffaefeeffffeeg13/efefffaeg166/"]

/-- Packed bitset 70 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask70 : Nat := sunMask% [
  "g162/eg35/eg87/effafaffffffeg10/efffefefffffffbg20/eeg46/eag23/bfbfffffffeffeg153/efff",
  "fag17/eeffffbeg16/aefbg35/bg23/bg459/eag17/efffffeffffeffbfffbfbg14/eg47/eag10/eg184/b",
  "ffbg46/bag29/ag30/bg15/bbg298/bffffffffeg16/bfffbfbg15/bbbg51/bbg18/bg13/effffffffefff",
  "fffffefefffeg29/afffffag32/efffffeffffefffffbfffffefffefffffbfbfffffffffefag12/effafff",
  "ffffeg10/eeg15/affaffffffffaffbg52/effffeg18/eeg11/ag21/eg31/ag29/ag17/bfffefefffeg16/",
  "bg37/efffffeg17/efffeg55/eg21/ag449/affbg20/bg11/eg44/bg23/bffag179/effefeefeg32/aefaf",
  "feeffeg25/effffffeffefaffffbfffffffffaeg10/bfbffffffeefeeg302/affeffefffffefffffeg17/a",
  "ffabfaffbg48/bg34/bg39/eg12/babffefbfffffbg35/eg10/bbfffebg23/bbg11/bg20/efeffefeafbff",
  "fffffffbbffffbbfeeg28/eeffeffffeg16/efffeeg166/"]

/-- Packed bitset 71 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask71 : Nat := sunMask% [
  "ffffffbffbfffffffffbfffffbfffbg12/bffffbbffbffbffbfbg30/bg22/bbbfbffffffffbbfbfbffffff",
  "fbfbfbefff6g11/efeg10/7ff7f77g12/6f7fff6f7f77efffeg35/6fff7f77ffff7f7g11/7fff77ffffffe",
  "fffeff6ff7fff7f6g10/bfbf2f3fffbfffbg14/7f7fff6b7bg31/effefffffffff677g22/bfbf66ffbf27f",
  "6f7ff7773f7b7fffff77fffffffffbfbff77f33ffbfb7ffff7ffffbfbffbfbg34/bfff77ffff73f3ff7f3f",
  "fffbf7g12/7ffffbg12/efeffffaffaffbg11/aefffeb6ffffffff76effffea6fb7g42/ef6f77ffffff7ff",
  "f37g600/eeff7ffffb2ffaffabfbfbg17/bfffffff3aefbbb6eff7ffafbabg25/effaffeff6fafff7bffff",
  "ff3fff37g18/ebfb2bf7f7ffff6feff3ffbbg13/befbbf7fbfffffffbg15/bag29/afff7feffffffff373f",
  "bf3fbg15/7fffbfffbabg296/7b7ffffffbeffbg10/7733ffffffff7ffffffbfbfffbbbfffbfbg36/eff7f",
  "ffffbbf7ffff7ffffff7ffff3ffeg10/6ffffffff6ffffffffafbfbf2f3fffbf7f3f7fffffffff7ffff7ff",
  "ffffffaffebg28/effeffeffff7fffbfbfffbg11/3f3f3f7fffbfefbfbf7f7ffffff6ffafffffaffbff2ff",
  "ffffffbg14/affbfffff7ffaffbg32/7f77g14/7g11/bf77ffffffff3f72g11/affffffffbg12/efbfff6f",
  "ffff6g16/affag26/effafff7feffffffff37fbg26/2efffffffefafffag23/bfeg11/aafbffeafbbfaefb",
  "bg25/bfffbfffffeffffffffbfffffffbbg13/eeg12/ef7fff6f6g12/bfffffbffffffff6fffff6fffffff",
  "fbfffffbfffffbg28/eg15/7g19/7bff6g298/eff6fff7ffff3ff2g14/77f7ff3ffffff7ffffeg44/bff6f",
  "f6fff7f3g11/bg11/7ff77g154/7f7f7fffffff7ffe3fffbfbf7f3f3g14/effffffbfbfeebf7fefbebg25/",
  "efffffeffefffeff3f7f7fffffbf7fffffff7f3f3f7effff6f7eg145/77f7f76feg27/776fffffffff6e7f",
  "ff7e6fffeg37/7fffff67f7f777ff7g17/66ffff666fffffffff7ffffff3ff3fbeffbbf2fffff2ff3g13/3",
  "aff3b7aff3ffeg35/7ffffffff33f3ff7bg24/7fff2bfffffffffbafffffeffffbg16/effffffffbfffbbb",
  "ffefbffffbfbg34/efffeffffffbbffffbbg18/bffebfbf6e76fefffaffffffffefbbffffbfbff7733efeb",
  "fb7feffb7ffb3bffebbffeg28/eeffefffffffef6ff7g24/e6ffff66676g145/"]

/-- Packed bitset 72 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask72 : Nat := sunMask% [
  "g144/eg17/eg10/7ff7f77g12/6fffffef7f7fefffeg39/7f77ffff7f7g11/7fff7fffffffefffeff7ffff",
  "ff7f6g10/bfbf2f3g28/7g34/effefffffffff6g24/bfbfffffff67f6ffff7f73f7b7fffff77fffffffffb",
  "fbff77f37g17/bffffbg34/bffff7g12/3ffffbg32/efeffffeffeg19/eg11/6effffff7ff7g42/ef6f77f",
  "fffff7fff77g600/effffffffbeffeffebfffbg26/aefffb6ffffffeffebg25/effefffffefeg39/eg14/b",
  "ffbbg13/bffbbg28/ag29/afffffeffffffffbfbfffbfbg24/eg298/b7ffffffbeffbg11/7b3g22/bbffff",
  "fbg36/effffffffbff7ffff7ffffff7ffff3g13/7ffffffff6ffffffffafbfbf2f3fffbf7f3f7g23/afffb",
  "g28/effeffeffff7fffbfbfffbg11/3f3f3g13/7f7fffffffffeffffffffbff6ffffffffbg14/effffffff",
  "7ffeffbg32/7f7g15/7g13/77ffffffff7f76g11/affffffffbg12/efbfff6g22/bffag29/afffffeg11/b",
  "g26/7g14/ag23/bg13/bbfbffffffbfbg29/bfffbfffffeffffffffbffffffffbg27/efffffefeg18/bg23",
  "/bfffffbg34/eg36/bg313/3ff3g14/7ff7ffbg11/eg44/bff6ffeg17/bg458/7f7ff6feg27/776fffffff",
  "ff6effff7f6fffeg43/67fff7g28/6f6g157/eg89/eg53/affffffffefbbffffbfbff7733ffebfbfffffff",
  "ffbffffffbffeg29/effeg44/6e76g145/"]

/-- Packed bitset 73 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask73 : Nat := sunMask% [
  "g144/eg15/efeg10/7ff7f77g12/6f7fffef7ff7efffeg42/7ffff7f7g11/7fff7g14/7ffffffffeg10/bf",
  "bfef3fffffffbg14/7fffff7g34/effefffffffffeg24/bfbf77ffbfffffffff7f73f7f7fffff7g10/bfff",
  "f77f37g17/bg39/bffff7g10/7f3ffffbf7g12/7ffffbg12/efeffffag22/efefffffffff6efffffffff7g",
  "42/efeff7ffffff7ffff7g600/efffffffffeffeffebfffbg25/7aefbfb6g36/effefffffeg13/3ffff7g4",
  "0/bbg16/bbg11/bg16/ag29/afffffeffffffffbfbfbfbfbg19/bg304/7g10/bg11/733g66/effffffffbf",
  "ffffff7ffffff7ffff3g22/6ffffffffefbfbf6f3fffff7g27/afffbg28/effeffeffff7fffffffffbg11/",
  "3f3f3f7fffbfffffff7f7fffffffffefffffeffbff6ffffffffbg14/eg11/effbg32/7f77g29/7g23/ag21",
  "/efbfffffffff6g16/affag29/afffffefffffffff7fbg37/afffag23/bfeg11/abfbffefffffag39/efff",
  "fffffbffffffffbg33/efeg18/bg35/bg28/eg15/7g23/7g601/ebfffbfffffbfbg14/eg11/effffeffebg",
  "31/effefffeg12/bg171/7ffff6feg27/7f6fffffffffefffff7fffffeg48/77g22/7g254/eg44/7e7ffff",
  "ffaffffffffefbbffffbfbffffb3ffebfbffeffbfffbfbffeffffeg32/efffffffffeg183/"]

/-- Packed bitset 74 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask74 : Nat := sunMask% [
  "g148/6g13/eg10/7ffff77g12/7fffff6fff7g48/7ffff7f7g11/7fff77g10/eff6ff7fffff6g10/bfff2f",
  "7fffffffbg16/7g51/677g22/bfbfffffff67f6g153/effffaffeffbg17/beg10/efffffa6fbg59/3g618/",
  "bfffbg26/bffffb7g52/bg33/bg15/3ffbbg19/7g25/bag29/afffffeffffffff7fffff3fbg23/bbg298/b",
  "ffffffffeg14/7b3g22/bbg45/7fffffbbf7ffff7ffffff7ffff3g13/6ffffffff6ffffffffafbfff2f7ff",
  "fff7f7f7g14/7ffffffffag32/effeffeffff7fffffffffbg11/3f3f7fffffffefbg15/afffffbfffff2ff",
  "ffffffbg14/affbfffff7ffaffbg32/7f7g15/7g13/77ffffffff7f76g11/affffffffbg12/efbg26/effa",
  "g26/effafff7g13/bg26/3ffffffffefffffag47/bffeffbg35/eg17/bg33/efeg12/bfffffbffffffff6g",
  "20/bg34/eg36/bg308/7fffffffbg14/77ffffbg11/eg44/bff6ffefffff3g11/bg11/7g170/7ffe7fffbf",
  "bf7f7g27/efff7feffeg26/efffffeffeffffffbf7f7fffffbf7fffffff7f3f3fffffff6ffeg153/eg27/7",
  "f6fffffffff7effff7e6fffeg37/7fffff67fffff7ff7g23/6e6fffffffff7ffffff3ff7fbefffbf2fffff",
  "6ff3g13/3aff3b7aff3g47/3ff7ff7g25/7fff3g17/effffbg16/eg12/bbbffefbg41/efffeffffffbbfff",
  "fbg23/bg12/affffffffefbfffffffbfff73fefebfbfffffffffbbfffffbffeg28/eeffeg43/66676g145/"]

/-- Packed bitset 75 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask75 : Nat := sunMask% [
  "g144/eg15/efeg10/7ffff77g12/7fffffeffff7efffeg35/7ffffff7ffff7f7g11/7fff7g14/6g19/bfff",
  "ef7fffffffbg14/7ffffffbg33/effefffffffff7g24/bfbf77ffbf77f7g158/affeffbg28/7eg64/7fff3",
  "g614/bffbbfbfbg25/7bffffbg40/bg44/bfbbg14/bffbbg29/bg15/bag29/ag16/bfffbfbg19/bfffbbg2",
  "98/bg11/bg11/733g21/bfffffbg47/bbf7ffff7ffffff7ffff3g13/7g17/bfbfbf7f7fffff7g27/bfffbg",
  "39/7fffffffffbg11/3f3f3f7fffbg19/eg11/6ffffffffbg14/eg47/7f77g14/7g14/7ffffffff7f77g20",
  "/bg12/efbfffffffff6g16/affag29/ag15/7fbg26/3g10/bg27/bg13/bg11/beg28/bg27/bg33/eg20/bg",
  "35/bg28/eg15/7g23/7g601/ebfffbg22/eg11/ebfffefbebg31/eg19/bg170/7ffff7ffeg45/7f6fffeg3",
  "7/7fffff7ff7ff7fff7g23/7f7g163/eg133/eg12/efbfffffffbfffff3ffffff7feffb7ffbfbffebfffeg",
  "28/efffeg193/"]

/-- Packed bitset 76 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask76 : Nat := sunMask% [
  "g146/eeg11/effeffeg11/eefefeeg22/eeffeg11/effeefffffffeffffffffeefffefeg10/efffffeg16/",
  "efeffafaefbg14/effffffffbbfbfffeeefffffffffbffefbffbfffafag38/bfeaeffbfbfffbfbffbaefff",
  "fbfbg10/eeeg146/bffbfffeffffag17/aeffffaeg10/efffffbffbfffeg31/bg11/eg184/aaffffefffff",
  "bbg13/bffeeg19/bfffbfffffffeg32/eg12/bfbffaffeffafffffbbg10/aag146/aeag11/efffffeg10/e",
  "afffffbg15/bg24/eefffffffffefffffeffffffeafffbfbfffbeffffaeag177/bffbg32/bffag11/ag29/",
  "ag338/bfbbffffbfffbfbffeg12/bfbfffbfbg15/bfbbffbfbbfeg11/eg11/eg18/bfbbffbfbfffbfbffff",
  "ffbfffffffebfbbfffffffffeg21/afefffaeg16/bfffffaeg28/afffeffeffefefefefffffffbfffffeee",
  "fffbg11/eeeg12/efffbfefffffeg10/eeefffeefffffffffbffeffbfffffbeeffffeg36/eefffffffffee",
  "ffffeeg16/eeeg31/efeg19/efffffffefefafefefffffffffefefeg11/ag14/bffbfffefeg11/bfffffff",
  "fbffbffffeag28/efffefeg15/bffbffefeag16/eg12/bg14/bffbffffeaffffeg15/afeafffeag17/eg16",
  "/eeg11/beffffbg10/eg13/eg10/eeg27/eafffffbg308/bfffffffffbfeg13/efefbbg11/effeg13/efeg",
  "22/effag19/bfffbffaffffbbg173/efeefeffeg33/bfbbfeaeaag16/bg15/effefefefaffbfffffbfaefe",
  "aeafffbfbbfffffffeafeeg181/effeg20/effeffeg11/effeg17/eg17/effeffeg14/effeffffffffbfef",
  "fffafeeg13/baffefbfeefffffffffafeaffbffbffeeeg16/eeeg19/bfeeaffffffffbeebg20/bffbg14/b",
  "feag22/eg11/baffbffbffffbbfffeg12/aeg16/eeg10/bbfffebaffffffffbg11/bfabg10/afffeffbg13",
  "/aefbefeeeeg11/aafbffbbfaeeabg16/befffffffaefeeffffeeg13/bfeeffaefeffbfffbg10/bbg145/"]

/-- Packed bitset 77 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask77 : Nat := sunMask% [
  "g159/effeg14/effefeeg38/effeffffffffeffffffffeg17/eg22/effffafaffbg14/effffffffbbg72/e",
  "aeffbfffffffbfffaeg17/eeg154/effffag17/befffffeg16/bffbg35/bg11/eg185/bg49/bfffbg55/bf",
  "ffffeg168/afag11/eg23/bg15/bg41/efffffffafffbfbfffffffffeg179/bffbg32/bffag11/ag29/ag3",
  "38/bfbfffffbfffbfbg15/bfffffbfbg15/bfbbg19/eg32/bfffffbfffbg17/bfbg159/bfefffffeg10/ee",
  "ffffeefffffffffbffeffbfffffbg43/eefffffffffeeffffeg18/eg34/eg27/efffag13/efffeg11/ag21",
  "/efeg607/bfffffffffbfeg13/efffbbg11/effeg38/effbg19/bfffbffag179/efeeg38/bffffefffag32",
  "/effefffffeffbfffffffeeg19/eafeg185/eg20/eg17/effeg17/eg17/effeg17/effeg161/eg23/eg11/",
  "bag28/eeg16/eeg16/bg23/ag11/bfffeg17/effffefeeg11/eafbfffffeeg19/befffffffaefeeffffeeg",
  "13/bfefffaeg19/bg146/"]

/-- Packed bitset 78 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask78 : Nat := sunMask% [
  "g146/eeg14/eg14/eg65/effffeg12/eg22/efeffafag17/eg16/eeg64/eafffffffffbfffffbeffffffbg",
  "10/eeeg153/effffag17/eefffffeg16/bffbg518/afag17/eg17/bg15/bg35/efffffefffffffafffffff",
  "ffbfffffag179/bg50/ag29/ag346/bfffbffffeg18/bfbg15/bfbbffbg49/bbffffffffbg179/bfffffff",
  "eg10/eeg15/bffeg63/eeffffeg18/eeg33/eg27/efffag29/ag17/bfffefeg20/bfffffffeeg28/efffff",
  "eg15/bffbffeffag52/eag20/affag470/bg83/afffffbg178/effeg33/bfbbfeafbag32/effefeg12/bfa",
  "effefffffbfbffffffffeafeeg184/eg20/eg59/eg17/effeg15/ag17/effffbg12/affaffbffbffeg40/b",
  "g36/bffbg14/bg37/baffbffbffffbbg35/eg10/bbffffbg21/bfbbg37/efeeg11/bbffffbffeeg28/aeff",
  "effffeg14/bfefffaeg19/bbg145/"]

/-- Packed bitset 79 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask79 : Nat := sunMask% [
  "g162/eg17/eg29/eg80/aeg16/eg30/effffffffag43/afffbfbfffffbfffbg19/eg159/ag35/eg44/bg19",
  "6/bbg29/eg31/eg32/eg14/bffafffffbg17/bg147/efag11/efffffeg17/bg51/efffffefffffffafffbf",
  "bg189/bg38/eg11/ag29/ag340/bfffffbfffbfbg23/bg71/bfffffbfffbfbg14/ebfbg159/bfefffffeg1",
  "1/efffffeg12/eg64/eg23/eg66/ag29/ag631/bg11/eg17/bbg56/eg257/ag32/eg11/bffffffffeg19/e",
  "ag184/effeg26/eg32/eg38/effeg198/eg10/bg53/bg23/bg290/"]

/-- Packed bitset 80 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask80 : Nat := sunMask% [
  "g146/eg15/eg43/efffeg73/efeffffaeg16/eg30/effffbg47/ag15/bfffffffbg11/eg154/effffag17/",
  "eeffffeeg10/efffffbffbg232/bbg28/eg20/bfffbfffffffeg32/eg14/bffafffffbfffffbbg10/bbg14",
  "6/efag17/eg17/bg15/bg35/efffffefffffffag15/bfbg177/bg38/eg11/ag29/ag346/bfffbffffeg18/",
  "bg17/bfbbfffffbfeg44/bbffffbfffbfbffffffbfffffffeffbbg37/bg17/bfffffbg29/bg23/bg11/bg2",
  "6/efffbfffffffeg10/eeg18/effbg12/eg47/eg23/eeeg61/efefafffeg25/ag17/bg17/bffffffffbffb",
  "g34/efffefeg15/bffbfffffag52/eag20/afeag22/eg16/eeg17/bg36/eg28/bfffffbg308/bg11/eg13/",
  "efffbbg89/bg215/bffbfffefag32/effffffefbg10/eeffffffffbg10/eafeeg184/eg20/efffffeg32/e",
  "g38/effeg15/bg22/bffeg11/eeffbffbg43/bffeg11/eg21/bffbg14/bg38/efffffbffffbbg47/bfffff",
  "ag20/bfbbg289/"]

/-- Packed bitset 81 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask81 : Nat := sunMask% [
  "g147/eeg11/efeffefffffff7fffe77g12/7fff776fff77efffff6g21/77fffffffffe6ffffff7ffff7f7f",
  "feffffffff7fff7g11/effaffeg16/afffafefffffffbg21/bfffbfbg40/eefffffffffeeg12/bfbffffff",
  "faeeeg153/effffaef6ffbg11/eefffffefffffffff7e7ffffa6f3g27/7f7g25/7f7f3g458/2eg11/6ffff",
  "ffffbf3f7fffff7fbfffffbg13/b6g10/66g22/efffff6ffffff67fffffffff66g11/77g25/7fbffbbbbfb",
  "fbfff7f7g18/bfffbb3bfbbfffffff7g27/bf7ffffffff7f3g31/bfbbg14/3ff3bg21/bg23/b2g23/7ffff",
  "fag14/7f7fff3fbg23/bbg298/3fff7ffffeafbg17/bfbfffffff7fffffbfb3ffaf33fe7g17/7ff77g15/7",
  "fffff3bf76fff7ffffff73fff3g13/7ffff7f7ff7fffffffffbfff7f7ffff77f7bg11/b77b77bf7f7f3ff7",
  "g26/bffffff7ff7ffff7ffffffffbg11/3773f7fffffffffbfffffbffff76fff26ffffbfafff2ffffffeeg",
  "15/affbfffff7ffffffff66g18/7fffffffff7f77g14/66g11/777ffffffff7e66g20/bg12/eg16/77g10/",
  "e6faff6eg22/effag15/7fbg15/77fffffffff3ffbffffeffbg26/efffffeffffffffbffffffafebfbeffa",
  "g25/bfffffffffeg14/afeag20/bfeag10/bg11/afbfffffbffffffffeafbg14/7bfbfffbffffeg25/eg15",
  "/7g18/bfbg157/efef7fffef7g13/6g10/effeffffffff7ffef7fefef7fffffff6g19/7f7efffff6ff6ffe",
  "ffeg32/76f6ffffffffaf6fffffffffeg12/77fffbbg10/b2g16/eeeg16/77f7fffffffe6ff6fafff7ffff",
  "fffbg12/bg173/3ffa7fafafbf3f7g21/7fff7faeab7fae3ag20/7f7fffefffff6ffefffefbbf7f7fff3ea",
  "e7fffffff3f3f3fffffff2f6eg150/7ffeff7g13/ef6g11/effffffff7e7ff77e6fff6e67ffefeg20/7fff",
  "fff7e7fffff67f7ff77ff7f7ff7g18/eeefffffffff7ffff7f2ff6fbefffbf2fff7f6ff7fbg11/32ff3f7a",
  "ff3ffeg26/7g13/bfff3fffffff76ff7fffffff3bfff3ffffff73ff3g14/bffabfbfbg29/bbffbffbffbfb",
  "bg35/effffbbbfffbbffbfbag20/bfbbff6febf2ff6f7f76f2faefafffff6fbfff6f3efeafbffffffb7fbb",
  "3ff6a33eef77g25/aeffefeffeg14/3f6effffffff7ffff7ffffff77733g145/"]

/-- Packed bitset 82 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask82 : Nat := sunMask% [
  "g162/eg35/eg45/eg44/eg19/bfffag31/bg46/eg24/bfffffffffbg156/effffafffffbg18/eg10/effff",
  "faefbg59/bg458/eeg22/bg29/beg34/efffffeffffffeg11/eg40/bffbffbfbg30/bg41/bg44/bfbbg14/",
  "bffbg47/ag29/ag20/bfbg23/bbg298/bffffffffeg38/bbg52/bbg82/bg77/bg11/bg15/afffffbfffffa",
  "ffffffeg16/ag66/eg46/bg12/eg31/ag29/ag17/bg26/bffbg56/affbfffffag53/ag20/bffbg39/eg55/",
  "eg374/bg11/eg77/bg176/effefbg33/eebfffffbeg26/eg12/eg11/ebeg10/bg218/eg96/bffffbeg11/e",
  "g16/baffbffaffbg43/bg36/bffbg17/effffbg29/bbg10/bg36/eg10/bbffffbag22/bbg19/eefbg14/ef",
  "ebg11/bbfffebbg31/eeffeg21/eg24/bbg145/"]

/-- Packed bitset 83 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask83 : Nat := sunMask% [
  "g160/eg12/7ffff77g12/7fffffefffffefffff6g33/7ffffff7ffff7f7g11/7fff7g14/eg19/bfffeffff",
  "fffffbg21/bg71/bfbg169/affeffbg28/7effffffffbg55/7fff3g614/bffbffbfbg26/bg17/7g27/bg44",
  "/bfbbg14/3ffbbg45/bag29/ag16/7fff3fbg23/bbg298/bffffffffeg38/bbffffbffeg44/bbf7ffff7ff",
  "ffff7ffff3g13/7ffff7f7g16/7ffffff7ff7g12/bf7fffffffffbg29/bg23/bg11/37fff7g20/77fffaff",
  "fffbfffffeg23/ag17/eg31/77g29/7g10/77g20/bg12/eg31/ag26/effag15/7fbg26/3ffbfffffffbg41",
  "/bfffffffffbfbfffag25/bg24/bffbg48/bfffffbg29/bffffffffeg25/eg15/7g20/bg308/7g22/77g16",
  "/eg47/6ff7fffff7g194/7ffe7fffbfff7f7g28/ebfffffbeg46/7fffffbf7fffffff7f3f3fffffff7g153",
  "/7ffeg16/eg23/effffffefffefffffefeg29/7fffff7ff7ff7fff7g42/bfffffeg28/baffffffffbg80/b",
  "ffbg17/eg133/eg12/efffffffffbfffff3g17/bffefbg31/eeg196/"]

/-- Packed bitset 84 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask84 : Nat := sunMask% [
  "g177/eg32/eg32/eeg16/eg24/effag19/eg35/bfffffbg65/bg171/ag35/efffffbffbg518/ag53/bg35/",
  "efffffeg203/bg50/ag29/ag346/bffffffffeg36/bfbbfffffbfeg44/bbg14/bg52/bg17/bfffffbg29/b",
  "g23/bg11/bg26/efffbeffffffeg10/eeg15/bg18/eg47/eg25/eg33/eg29/efafffeg25/ag17/bg26/bff",
  "bg34/efffffeg15/bffbfffffag52/eag20/bffag22/eg16/eeg17/bfffffbffffeg25/eg34/bg308/bg11",
  "/eg17/bbg76/bg12/bg173/bfffffefeg33/bffbg32/eg14/bffffffffbfefffffffffbg11/affeg184/eg",
  "20/efffffeg71/eg18/afffffeg11/effffbg12/affbffbffbg43/bg36/bffbg14/bg37/bbg10/bbg35/eg",
  "11/bfffffag20/bffbg10/effffeg21/efeag11/bbffffbbfeg29/aeffeg21/eeg24/bg145/"]

/-- Packed bitset 85 in the quad geo8r08pos z certificate. -/
noncomputable def certificateQuadGeo8R08PosZMask85 : Nat := sunMask% [
  "g178/77g12/7fffffefffffefffff6g22/7g10/6ffffff7ffff7f7g11/7fff7g314/afffffbg29/efffffa",
  "ffbg55/7fff7g458/6g53/bg11/7g23/eg13/7fffffffff6g13/7g35/bg26/bfffffbbfbbfffffff7g27/b",
  "g10/7g33/bffbg14/3g50/2g29/ag16/7fff7g325/3fffffffffbg35/bfbbffff37feg22/7g21/3bf7efff",
  "7ffffff7bfff7g13/7ffff7f7g23/7ff7g12/bf7fffffffff3g29/bg35/37fff7g20/77fffb6ffffbfbg10",
  "/eg16/bg18/6g30/77g15/6g46/bg12/eg29/7fag26/effag15/7fbg26/3ffbg56/bffbfffffbg50/eg23/",
  "bffbg69/eg25/eg15/7g178/eg46/7ffffffeg11/6g19/7f7effffffff7g38/77g10/af6g22/77g67/6fbf",
  "ff7g194/3fff7fbg35/befbfffffeg20/7f7g18/bffff7fff7eff7fffffffff7f7fffffff3g153/7ffeff7",
  "g36/7e7ffffeefff6f7fffefeg20/7ffffffff7fffff7ff7ff7fff7f7g40/bg34/bafffffaffbg67/bg12/",
  "bffbg14/bg37/bg11/bg36/effffbbg11/eg20/bffbff6ffff2ffff7g23/7g12/bfffffffffbfffff7g25/",
  "aeg22/7g173/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R08PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R08PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R08PosZMask2
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R08PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo8R08PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo8R08PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo8R08PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo8R08PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo8R08PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo8R08PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo8R08PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo8R08PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo8R08PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo8R08PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo8R08PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo8R08PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo8R08PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo8R08PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo8R08PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo8R08PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo8R08PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo8R08PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo8R08PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo8R08PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo8R08PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo8R08PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo8R08PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo8R08PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo8R08PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo8R08PosZMask29
private noncomputable def m30 : Nat := (sunMask% ["g4320/"])
private noncomputable def m31 : Nat := certificateQuadGeo8R08PosZMask30
private noncomputable def m32 : Nat := certificateQuadGeo8R08PosZMask31
private noncomputable def m33 : Nat := certificateQuadGeo8R08PosZMask32
private noncomputable def m34 : Nat := certificateQuadGeo8R08PosZMask33
private noncomputable def m35 : Nat := certificateQuadGeo8R08PosZMask34
private noncomputable def m36 : Nat := certificateQuadGeo8R08PosZMask35
private noncomputable def m37 : Nat := certificateQuadGeo8R08PosZMask36
private noncomputable def m38 : Nat := certificateQuadGeo8R08PosZMask37
private noncomputable def m39 : Nat := certificateQuadGeo8R08PosZMask38
private noncomputable def m40 : Nat := certificateQuadGeo8R08PosZMask39
private noncomputable def m41 : Nat := certificateQuadGeo8R08PosZMask40
private noncomputable def m42 : Nat := certificateQuadGeo8R08PosZMask41
private noncomputable def m43 : Nat := certificateQuadGeo8R08PosZMask42
private noncomputable def m43c0 : Nat := certificateQuadGeo8R08PosZMask43
private noncomputable def m44 : Nat := certificateQuadGeo8R08PosZMask44
private noncomputable def m45 : Nat := certificateQuadGeo8R08PosZMask45
private noncomputable def m46 : Nat := certificateQuadGeo8R08PosZMask46
private noncomputable def m47 : Nat := certificateQuadGeo8R08PosZMask47
private noncomputable def m48 : Nat := certificateQuadGeo8R08PosZMask48
private noncomputable def m49 : Nat := certificateQuadGeo8R08PosZMask49
private noncomputable def m50 : Nat := certificateQuadGeo8R08PosZMask50
private noncomputable def m51 : Nat := certificateQuadGeo8R08PosZMask51
private noncomputable def m52 : Nat := certificateQuadGeo8R08PosZMask52
private noncomputable def m53 : Nat := certificateQuadGeo8R08PosZMask53
private noncomputable def m54 : Nat := certificateQuadGeo8R08PosZMask54
private noncomputable def m55 : Nat := certificateQuadGeo8R08PosZMask55
private noncomputable def m56 : Nat := certificateQuadGeo8R08PosZMask56
private noncomputable def m57 : Nat := certificateQuadGeo8R08PosZMask57
private noncomputable def m58 : Nat := certificateQuadGeo8R08PosZMask58
private noncomputable def m59 : Nat := certificateQuadGeo8R08PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo8R08PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo8R08PosZMask61
private noncomputable def m62 : Nat := certificateQuadGeo8R08PosZMask62
private noncomputable def m63 : Nat := certificateQuadGeo8R08PosZMask63
private noncomputable def m64 : Nat := certificateQuadGeo8R08PosZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo8R08PosZMask65
private noncomputable def m65 : Nat := certificateQuadGeo8R08PosZMask66
private noncomputable def m66 : Nat := certificateQuadGeo8R08PosZMask67
private noncomputable def m67 : Nat := certificateQuadGeo8R08PosZMask68
private noncomputable def m68 : Nat := certificateQuadGeo8R08PosZMask69
private noncomputable def m69 : Nat := certificateQuadGeo8R08PosZMask70
private noncomputable def m70 : Nat := certificateQuadGeo8R08PosZMask71
private noncomputable def m71 : Nat := certificateQuadGeo8R08PosZMask72
private noncomputable def m72 : Nat := certificateQuadGeo8R08PosZMask73
private noncomputable def m73 : Nat := certificateQuadGeo8R08PosZMask74
private noncomputable def m74 : Nat := certificateQuadGeo8R08PosZMask75
private noncomputable def m75 : Nat := certificateQuadGeo8R08PosZMask76
private noncomputable def m76 : Nat := certificateQuadGeo8R08PosZMask77
private noncomputable def m77 : Nat := certificateQuadGeo8R08PosZMask78
private noncomputable def m78 : Nat := certificateQuadGeo8R08PosZMask79
private noncomputable def m79 : Nat := certificateQuadGeo8R08PosZMask80
private noncomputable def m80 : Nat := certificateQuadGeo8R08PosZMask81
private noncomputable def m81 : Nat := certificateQuadGeo8R08PosZMask82
private noncomputable def m82 : Nat := certificateQuadGeo8R08PosZMask83
private noncomputable def m83 : Nat := certificateQuadGeo8R08PosZMask84
private noncomputable def m84 : Nat := certificateQuadGeo8R08PosZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [34326, 34387, 195201, 103005, 100609, 315677, 48217, 34414, 127250, 157771, 43573, 93973,
    109171, 100706, 69731, 198423, 103094, 10164, 61563, 129, 27253, 242099, 34747, 199197, 46035,
    178913, 37647, 68247, 391, 157943, 100693, 199368, 199387, 42934, 111555, 104324, 208123,
    107811, 128533, 66346, 148640, 139342, 94184, 128508, 247936, 79010, 34945, 66335, 79216,
    235665, 104124, 199480, 136246, 148677, 35809, 79513, 150317, 70136, 205499, 199467, 64663,
    64755, 35023, 29252, 123177, 266849, 11506, 27967, 303842, 189109, 61815, 125787, 53483,
    39184, 52854, 35130, 10961, 27458, 222510, 255577, 229284, 179227, 68479, 80089, 150801,
    43913, 70776, 97329, 71011, 272173, 11524, 249960, 258395, 108818, 79388, 270733, 317528,
    101114, 136420, 35042, 79810, 104555, 260983, 79855, 348596, 95557, 115805, 61648, 125652,
    300255, 94933, 112324, 63616, 186664, 52778, 147240, 53971, 35417, 97304, 104099, 161361,
    150798, 299326, 44069, 39638, 280970, 64743, 35238, 28370, 101592, 136414, 150843, 43686,
    115885, 12000, 150878, 79621, 12799, 104662, 81331, 268543, 285716, 254466, 130387, 271495,
    81136, 195660, 81162, 109515, 104842, 272721, 101321, 187100, 95771, 185860, 12957, 40009,
    294311, 46818, 255638, 200221, 223598, 241007, 187108, 149927, 105292, 180393, 96171, 180518,
    95709, 392638, 109492, 29465, 239628, 314964, 46780, 62163, 178240, 284814, 108387, 112998,
    81201, 113048, 196458, 101792, 40041, 101352, 82159, 255676, 200270, 81420, 82342, 381003,
    71982, 110048, 124664, 170725, 266765, 254976, 67459, 65347, 211908, 116799, 164575, 255919,
    162252, 152510, 262116, 105017, 255760, 170403, 105030, 107154, 248963, 255807, 241379,
    255946, 229591, 163241, 85743, 200513, 142408, 102195, 98088, 109884, 15600, 170496, 137519,
    30280, 206712, 262168, 170626, 80937, 299163, 2408, 200043, 109651, 104633, 54107, 116123,
    294120, 127050, 12703, 236748, 82825, 2493, 286205, 35499, 104681, 311543, 316679, 48961,
    201057, 168536, 243772, 150076, 243779, 175912, 116440, 259261, 103460, 400919, 242357,
    186401, 143216, 292484, 97743, 170789, 294573, 112772, 239705, 243354, 83400, 15201, 317681,
    83418, 40897, 130779, 153249, 196205, 112802, 159323, 73568, 40315, 140759, 244064, 110165,
    389554, 54619, 36495, 111648, 140830, 161592, 137408, 181014, 197670, 197690, 151805, 17046,
    5522, 158797, 166376, 63438, 38414, 45567, 188532, 198160, 85784, 144198, 132262, 148785,
    85153, 186598, 218129, 17315, 132427, 51117, 98284, 123817, 256003, 341051, 149338, 103841,
    262237, 5149, 16380, 153604, 123276, 29431, 255903, 256051, 272881, 36387, 104947, 226602,
    195401, 109784, 143183, 109804, 46888, 177059, 84466, 222882, 127082, 284845, 73355, 256070,
    339672, 196618, 16578, 170026, 337634, 229931, 309015, 125866, 268679, 181379, 143970, 278206,
    116976, 4413, 248047, 209237, 4555, 108063, 110211, 85745, 248655, 177973, 255846, 187622,
    63450, 67565, 206702, 17255, 162367, 109936, 117155, 55383, 208532, 14630, 164399, 83936,
    294959, 320685, 255987, 176972, 210800, 320720, 208950, 117232, 317815, 267181, 236996, 3579,
    162373, 186723, 38540, 73976, 109974, 256022, 144555, 117322, 137669, 35797, 294409, 304653,
    223508, 165895, 310308, 84300, 117349, 272686, 84515, 278143, 123749, 110191, 105754, 290222,
    45570, 291624, 126349, 113478, 4955, 237019, 200715, 84208, 295018, 97240, 86230, 118277,
    141171, 419882, 400405, 171581, 213086, 244480, 239964, 237305, 256159, 290327, 295401,
    191047, 313253, 113870, 315159, 256217, 242200, 105951, 311278]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [382951, 415863, 262789, 86576, 256287, 287550, 401067, 430098, 242963, 381736, 206952, 237555,
    139663, 271032, 433364, 369668, 106122, 38580, 248719, 145405, 267325, 376290, 256410, 108534,
    177627, 47260, 19585, 19660, 274462, 87178, 118589, 230615, 274536, 148224, 256495, 305739,
    373634, 106217, 320888, 114206, 344802, 344834, 146072, 251395, 256550, 283152, 256570, 20344,
    142555, 352436, 110604, 182692, 371891, 336078, 432192, 242570, 263500, 107626, 138192,
    428199, 87727, 87739, 141408, 355713, 47366, 20528, 282162, 110622, 338289, 36964, 41606,
    429870, 361450, 287073, 182871, 389040, 309743, 381031, 291749, 416046, 248364, 416407,
    315854, 431484, 411384, 154131, 256713, 256735, 110677, 194770, 119411, 154206, 251667,
    318273, 406485, 248632, 38646, 326385, 260196, 414225, 397486, 318295, 424605, 256816, 32804,
    249836, 256832, 390638, 365947, 321517, 88608, 426973, 405991, 168997, 108592, 44448, 256972,
    395300, 88818, 420074, 417227, 376554, 33032, 387838, 21933, 363117, 414307, 257020, 257094,
    380680, 124203, 227934, 186809, 245647, 173056, 89215, 119941, 106385, 275689, 75710, 59133,
    222142, 125045, 33282, 363138, 89504, 249993, 183844, 257193, 257219, 110895, 366051, 76070,
    242581, 330546, 377711, 128134, 257274, 102714, 324135, 354244, 360804, 237923, 424691,
    285166, 364994, 22885, 220705, 120668, 328580, 106580, 108653, 285852, 257364, 424401, 41907,
    238182, 353073, 120885, 211313, 358667, 165326, 188963, 399886, 380818, 59703, 410355, 345431,
    76780, 384024, 358712, 8882, 400855, 340274, 48379, 47632, 342244, 192823, 221803, 215603,
    232057, 412637, 366302, 234461, 379650, 162746, 276427, 369239, 257507, 297430, 257536,
    423393, 99749, 349664, 106627, 339380, 203956, 384099, 184655, 406254, 394433, 24063, 398413,
    417020, 257622, 312609, 373243, 358887, 257641, 9604, 257673, 370314, 249260, 232507, 427506,
    339602, 257721, 363420, 401650, 193303, 271220, 252214, 51824, 257734, 125078, 391982, 246521,
    284243, 257766, 249333, 219682, 188000, 415560, 302253, 92044, 238625, 257849, 326251, 257862,
    238700, 92260, 52006, 128416, 122063, 298037, 259960, 382448, 257923, 397367, 257974, 246697,
    257990, 238840, 122150, 52085, 403914, 156931, 258029, 390161, 25362, 146582, 25434, 258038,
    258048, 410638, 400094, 122294, 134933, 255311, 252494, 252511, 135034, 204574, 135108,
    258108, 292142, 422477, 395502, 430834, 204686, 249439, 61081, 359099, 258140, 234747, 258147,
    106776, 258186, 162903, 138441, 92949, 102934, 351446, 106854, 428388, 301532, 25870]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [53385, 93953, 43541, 52553, 93930, 83, 34378, 38765, 78790, 43565, 100649, 94240, 52696, 45726,
    106975, 43585, 217460, 266328, 10263, 111508, 269586, 104076, 66919, 260683, 78902, 63166,
    243480, 10465, 248200, 94406, 279563, 94230, 53425, 43609, 69676, 107007, 125475, 78940,
    34796, 100789, 10274, 109189, 10092, 69807, 275, 78982, 38937, 94060, 314900, 107091, 69950,
    124452, 79120, 94076, 80480, 317028, 217533, 94505, 101537, 100656, 127357, 103166, 94560,
    109450, 189134, 79856, 193416, 79253, 70162, 150374, 70591, 79937, 49971, 94828, 80152,
    104159, 109351, 79761, 79087, 37736, 271362, 316913, 11066, 266472, 95381, 71039, 39044,
    26708, 103249, 109274, 45366, 312139, 44032, 95196, 70502, 281634, 80026, 95201, 80271, 94672,
    69876, 94947, 220370, 43662, 125538, 104748, 44026, 40538, 70861, 104622, 104374, 286029,
    103307, 12237, 53872, 310433, 199778, 79983, 1001, 179066, 11910, 107142, 205665, 81810,
    43008, 79347, 11124, 240987, 254344, 80522, 95338, 271387, 322461, 80189, 236722, 325770,
    312945, 81190, 104271, 266388, 52677, 272091, 80345, 196013, 80581, 140318, 1504, 80380,
    95522, 167021, 52906, 1714, 49998, 112377, 45981, 198474, 107309, 12619, 101743, 30861, 49180,
    104860, 44128, 81296, 372194, 235485, 278029, 47006, 309175, 261761, 44741, 321880, 101580,
    43950, 80451, 44792, 260861, 80470, 105317, 36050, 30748, 81638, 325685, 104586, 243142,
    96215, 243621, 117383, 143053, 71570, 81949, 96344, 68654, 82911, 82005, 61874, 187759,
    163122, 2270, 340891, 319454, 208267, 170010, 55073, 212536, 109594, 105565, 369149, 187801,
    105628, 201282, 74547, 294622, 84981, 105699, 295053, 105715, 36643, 17240, 178175, 262177,
    110300, 131287, 206795, 105804, 69256, 102323, 3609, 131485, 131495, 84330, 97322, 101203,
    95365, 43750, 158955, 66422, 325018, 46762, 180490, 280404, 109689, 377886, 97583, 4030,
    82956, 29683, 104905, 162073, 335533, 29821, 169663, 54956, 244293, 81589, 180847, 268603,
    237109, 84453, 147668, 101964, 168610, 190052, 151707, 118024, 258464, 348075, 82595, 96791,
    84592, 279371, 73473, 82644, 292328, 73693, 170388, 260303, 255331, 175966, 187184, 83625,
    55156, 194226, 111615, 177281, 15539, 372519, 113365, 244337, 105107, 195702, 169291, 166415,
    282248, 241412, 56101, 55330, 178202, 126334, 55400, 351021, 125005, 123843, 190549, 294728,
    211179, 84064, 132657, 96069, 109063, 302546, 110360, 105827, 388286, 279437, 273659, 259625,
    267208, 166068, 97251, 182037, 313220, 401012, 182175, 105997, 268954, 106048, 106086, 258601,
    295634, 254736, 182302, 237621, 86956, 234183, 305492, 263065, 138008, 230578, 102478, 126527,
    288782, 141290, 106195, 148824, 213745, 404262, 87449, 408072, 6876, 354867, 167713, 189172,
    331121, 228592, 154124, 58046, 106256, 106309, 88272, 58122, 75269, 372023, 254810, 88357,
    387345, 364610, 178495, 183343, 255217, 378317, 21918, 7926, 99130, 411478, 349298, 389623,
    249850, 183791, 106447, 231854, 249889, 89649, 242983, 187929, 120309, 89703, 106474, 102693,
    89813, 389656, 173570, 108184, 240096, 120643, 106575, 276018, 90644, 260394, 102823, 23837,
    260453, 91007, 278641, 186574, 397772, 91375, 166712, 121657, 77229, 276847, 91683, 429179,
    246505, 100109, 221853, 91798, 366580, 325644, 413373, 92609, 302113, 235949, 324782, 122413,
    366869, 402473, 260041, 25836]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [9938]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [20, 10013, 48809, 34366, 94272, 104062, 199410, 66910, 551, 78944, 64149, 78805, 94154, 161387,
    44572, 111551, 34591, 252743, 48144, 108344, 277846, 94655, 100826, 80101, 136290, 37650,
    94006, 70052, 104353, 142820, 35855, 101001, 170097, 260163, 78876, 79269, 161490, 266606,
    211515, 388267, 12098, 127728, 73634, 273442, 3250, 49194, 82684, 218367, 17277, 79418, 80550,
    10940, 107976, 243572, 101125, 143011, 164015, 107331, 95782, 315007, 268669, 109583, 107475,
    83558, 137326, 294637, 247212, 105100, 385186, 31559, 83957, 109958, 137571, 260099, 396766,
    118297, 260228, 86400, 105865, 148066, 221259, 421603, 244621, 408746, 422262, 111084, 121197,
    400220, 412316, 260512, 60844, 400109, 107756, 157384]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [7, 56, 10407, 10133, 108344, 69364, 107023, 10481, 34591, 38883, 124482, 107173, 266546,
    161387, 43791, 107123, 10386, 161300, 331044, 64526, 180202, 248822, 220126, 108739, 45349,
    70663, 35250, 49967, 124500, 388267, 211073, 321281, 94097, 12250, 11045, 208205, 37981,
    222178, 3741, 108784, 268494, 198655, 166309, 167078, 96461, 102291, 96089, 150392, 79697,
    80617, 28106, 111845, 107976, 44085, 124619, 28423, 962, 49546, 127729, 243972, 163917,
    112732, 96007, 107475, 50941, 201308, 130989, 197707, 64224, 218366, 320189, 152611, 218392,
    312161, 186044, 139545, 113517, 40483, 85456, 97220, 249032, 182208, 106133, 141330, 287750,
    323448, 296677, 108118, 22341, 384002, 286407, 107653, 99662, 358833, 102855, 339467, 412935]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [26698, 48809, 34366, 104062, 78944, 199410, 107023, 79040, 124482, 34591, 78805, 161300,
    161387, 10481, 125497, 111551, 94154, 38883, 64526, 43791, 48144, 52726, 38812, 108344, 94006,
    180202, 35847, 28423, 124500, 128557, 220126, 277819, 70052, 142820, 53748, 136290, 259571,
    63222, 258444, 96461, 152811, 94095, 226449, 107173, 94097, 150392, 80617, 28106, 111845,
    107976, 158104, 37981, 12098, 170097, 163412, 73634, 218366, 85456, 310145, 186648, 248822,
    109989, 260163, 127729, 243972, 161868, 123333, 130211, 195317, 96007, 4141, 107475, 117697,
    17057, 85720, 294637, 247212, 385186, 73949, 260228, 182208, 58157, 259866, 22341, 106528,
    99662, 121197, 412316, 106711, 260512, 204445, 400109, 157384]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [93953, 166779, 52553, 34366, 63061, 93930, 43541, 48137, 83, 10013, 43565, 78790, 48809, 78944,
    104062, 161387, 157796, 243480, 157822, 44572, 260683, 63166, 52696, 43585, 125497, 53425,
    125475, 10465, 100826, 108344, 94230, 94406, 64149, 69998, 94095, 10263, 199410, 78902, 66910,
    100789, 38904, 38812, 107003, 275, 48144, 111551, 26787, 109189, 34796, 38937, 127357, 266472,
    123084, 314900, 79087, 94006, 70861, 115390, 69950, 42957, 95196, 158104, 95381, 94828,
    126952, 26708, 35855, 11124, 266606, 189134, 79856, 42700, 109274, 43885, 101001, 80522,
    80026, 128557, 80152, 42665, 104157, 103249, 80380, 80271, 103307, 79120, 287345, 37736,
    109363, 70052, 94597, 104748, 136290, 94672, 104271, 115523, 27427, 169497, 104353, 142820,
    12237, 101203, 321880, 243572, 259571, 250649, 79253, 125542, 271362, 123155, 80345, 40538,
    80581, 10940, 123187, 107976, 43950, 281634, 49585, 94655, 39044, 112430, 72082, 52625, 80480,
    44741, 1001, 1021, 2461, 243621, 97410, 69418, 81190, 49182, 96344, 101900, 96626, 259189,
    258464, 116955, 107475, 255331, 83736, 55330, 117863, 259221, 103372, 310433, 95142, 151037,
    95522, 167021, 143011, 243142, 46762, 266945, 310211, 253907, 82042, 104905, 2270, 116757,
    81589, 14325, 124699, 65372, 73389, 348075, 109583, 248283, 65148, 188477, 105513, 116963,
    254714, 40999, 82644, 187801, 84812, 137326, 16968, 105715, 17277, 110281, 110300, 126334,
    73949, 85412, 132760, 84328, 312139, 71037, 158955, 66422, 80963, 148723, 123285, 61871,
    325018, 127728, 364385, 71237, 68654, 49685, 95782, 2887, 2235, 189161, 255721, 340891,
    185913, 379774, 29821, 116747, 116769, 101925, 237109, 16509, 83093, 83107, 17899, 170010,
    110150, 299294, 18005, 73634, 259270, 105628, 175966, 132080, 55156, 4653, 4676, 84934,
    282248, 17240, 83900, 236948, 123843, 250707, 62472, 111692, 211179, 117212, 206795, 217912,
    109958, 137571, 132676, 97135, 69257, 110360, 244189, 84187, 285440, 56225, 249612, 267208,
    97206, 113791, 260228, 250981, 251017, 230358, 381709, 106048, 201942, 295634, 108509, 148136,
    408746, 182302, 374285, 305492, 126527, 381867, 87449, 118777, 255444, 172000, 57823, 118953,
    167713, 189172, 331121, 129235, 258725, 275027, 389959, 88272, 75269, 88357, 58240, 88505,
    191994, 365988, 418855, 210129, 254835, 259866, 259887, 259888, 411478, 231854, 89651, 389656,
    120448, 89852, 106528, 392311, 111084, 121197, 225533, 264916, 400220, 412316, 77173, 280834,
    100109, 91798, 413643, 276996, 282009, 225941, 259948, 254872, 259971, 232805, 285345, 302113,
    400109, 324782, 146712, 405631, 260041, 291229, 93061, 157384]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20, 53385, 38765, 78805, 94240, 100649, 43609, 252743, 551, 94046, 94272, 79039, 266328, 69961,
    124452, 316913, 11404, 340525, 43662, 52679, 109450, 37650, 260159, 94560, 49971, 104374,
    79769, 236722, 94154, 94060, 107091, 37797, 79269, 103166, 140318, 271387, 388267, 112592,
    111508, 78876, 79347, 68363, 656, 101537, 80101, 79937, 80461, 54013, 325770, 81530, 273442,
    49186, 189884, 178202, 108276, 79201, 104348, 97322, 101077, 11066, 79983, 49998, 260163,
    260217, 286909, 50035, 193570, 271552, 164015, 61874, 95884, 148996, 208267, 261278, 279371,
    292328, 369149, 201282, 111615, 177281, 15539, 372519, 244337, 295053, 385186, 261761, 56475,
    294728, 260099, 97251, 182037, 244621, 106086, 365703, 145645, 154124, 108561, 106256, 21056,
    178495, 378317, 276018, 91683, 60844, 160332, 373809, 398593, 122413, 366869, 107756, 25836]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26593, 97, 48170, 108717, 53385, 252743, 208468, 34646, 551, 78816, 78805, 79039, 375415,
    235151, 94272, 69961, 11404, 94046, 277819, 104570, 340525, 64025, 79769, 78876, 260159,
    43662, 45927, 236722, 268020, 108276, 79201, 79347, 331044, 68363, 103166, 53517, 656, 107109,
    12050, 124620, 54013, 116406, 81530, 73130, 82494, 247172, 195317, 37797, 79269, 125577,
    70683, 64170, 101077, 80451, 53716, 142934, 164015, 4030, 50075, 95884, 299217, 261278, 84453,
    40805, 229682, 151707, 304765, 96858, 36558, 201282, 53130, 49194, 178323, 178348, 131041,
    17146, 189884, 108091, 209358, 47132, 170564, 302546, 170612, 310802, 119206, 108561, 58487,
    390088, 292342, 120432, 345623, 400738, 388660, 402651, 121887, 160332, 366869]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26698, 53385, 38765, 100649, 78805, 94240, 10092, 107023, 78982, 34378, 43609, 266328, 124452,
    34915, 316927, 10537, 109351, 78876, 61603, 43662, 52677, 109450, 95201, 111508, 34591,
    260159, 277819, 79201, 94560, 79713, 140318, 124620, 61628, 211515, 79761, 325770, 178202,
    94060, 69876, 79347, 44026, 28110, 79937, 37981, 52906, 112377, 80470, 266622, 258444, 104870,
    61874, 96461, 208267, 81534, 4141, 201282, 194241, 226449, 103166, 310145, 101537, 97322,
    11066, 49998, 11910, 300304, 117383, 243972, 193570, 4030, 148996, 267036, 167415, 195317,
    65395, 279371, 96007, 292328, 117697, 73693, 369149, 111615, 372519, 244337, 295053, 17146,
    47132, 322248, 302546, 170602, 62061, 267231, 97251, 182037, 182175, 106086, 214117, 154124,
    372023, 21056, 178495, 378317, 249850, 102693, 276018, 387503, 91683, 429179, 106711, 204445,
    52173, 247805, 235949, 25836]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26593, 97, 26698, 48170, 108717, 208468, 100649, 38765, 34646, 37564, 78982, 126921, 235151,
    94046, 104570, 266328, 69961, 34915, 124620, 78876, 340525, 79769, 43609, 101077, 12050,
    45927, 111508, 108276, 260159, 53517, 656, 107246, 52677, 64170, 104597, 95664, 37981, 54013,
    116406, 195317, 302546, 277819, 28110, 79983, 49998, 53716, 325770, 95884, 109740, 13256,
    299217, 261278, 229682, 151707, 96007, 4141, 36556, 49186, 194241, 244339, 295053, 108091,
    103801, 47132, 143687, 62061, 170612, 251354, 21157, 380585, 378317, 249850, 120432, 276018,
    400738, 387503, 402651, 122079, 124303, 247805, 254449, 138383, 366869, 25836]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 43541, 48139, 26649, 26698, 93930, 34378, 78790, 38765, 69364, 94240, 27243, 100649, 45726,
    52696, 243480, 43609, 161387, 44725, 266328, 175718, 124482, 111508, 78902, 94230, 269586,
    10485, 226449, 124452, 161300, 109189, 44555, 64526, 94060, 112101, 34915, 107007, 43791,
    38883, 34591, 100656, 69942, 277819, 293751, 180202, 43718, 320564, 94560, 962, 109450,
    198474, 40569, 78982, 49971, 39040, 179066, 26708, 193416, 70162, 248822, 150374, 271362,
    12237, 136937, 266546, 376018, 61628, 124500, 95201, 45259, 220126, 69876, 94947, 125538,
    169474, 53748, 28423, 38937, 79253, 310145, 11124, 101537, 111845, 38988, 112377, 107903,
    70663, 80522, 142807, 28266, 44128, 40538, 112540, 28110, 44085, 37981, 49998, 187040, 325770,
    81190, 217774, 27722, 254344, 44032, 39525, 140318, 281634, 208205, 44792, 260861, 80470,
    199805, 376056, 123285, 127729, 211073, 312945, 250057, 104870, 107316, 96007, 188352, 56101,
    178202, 180761, 80345, 12307, 44026, 35187, 97322, 44048, 11066, 199778, 36033, 52906, 1714,
    158955, 136631, 81636, 116608, 243142, 270777, 243621, 2532, 243972, 163978, 12810, 113013,
    161868, 49685, 372194, 104905, 96461, 343390, 189165, 340974, 168610, 341111, 96791, 279371,
    74402, 107475, 73693, 197707, 294637, 295053, 209328, 178175, 262177, 36749, 179412, 186044,
    190549, 211179, 139545, 171112, 102323, 85456, 388286, 131485, 17719, 170602, 279437, 11148,
    240987, 43950, 39658, 71044, 66422, 107309, 80906, 12619, 325685, 266945, 180490, 197630,
    280404, 377886, 178954, 82948, 166311, 13066, 319454, 167306, 180847, 170742, 83056, 16466,
    169973, 44234, 105418, 294545, 258464, 243846, 273672, 255930, 82644, 292328, 418605, 83542,
    117697, 83572, 109594, 206638, 36556, 67237, 179542, 200439, 83625, 31450, 181061, 111615,
    85720, 372519, 113365, 178319, 244337, 218366, 105699, 320189, 168662, 17146, 83685, 169291,
    309149, 47006, 200571, 144176, 309175, 152811, 241412, 351021, 117859, 424243, 123843, 16084,
    69256, 96069, 109063, 188561, 113530, 171248, 85482, 16268, 249612, 166068, 178426, 118319,
    237232, 126483, 344307, 313220, 432045, 305274, 182175, 258579, 105997, 249032, 182208,
    244797, 432606, 19295, 182302, 305492, 133563, 254544, 241096, 57350, 148824, 309617, 182764,
    20466, 44428, 407122, 344850, 182992, 154124, 108561, 245264, 129560, 372869, 311808, 372023,
    254810, 21157, 387345, 296677, 283487, 259443, 315888, 176384, 254424, 365988, 418855, 166570,
    289136, 172858, 245599, 257002, 231586, 99130, 275581, 259888, 389623, 177718, 249850, 214916,
    183791, 249889, 366088, 339076, 221321, 385757, 299708, 173580, 243018, 358579, 184108,
    297143, 276018, 238269, 339467, 397772, 364951, 60523, 193260, 433379, 166712, 216171, 77229,
    187394, 100059, 429179]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [83, 56, 43565, 43585, 66919, 10386, 69676, 10274, 79120, 275, 10407, 10416, 127366, 100789,
    53425, 205384, 69807, 94076, 45349, 169411, 107173, 277847, 70502, 103249, 70591, 35250,
    286029, 112205, 30861, 260708, 150392, 12150, 11045, 104622, 95522, 1001, 136384, 322461,
    69416, 101743, 102291, 10263, 26787, 103166, 220370, 53535, 80480, 161490, 80617, 1504, 80451,
    39156, 11536, 80332, 94672, 205665, 14717, 268494, 268603, 362078, 147746, 74547, 177281,
    261761, 126334, 206795, 105827, 108739, 101203, 70790, 310433, 39545, 80380, 222178, 310701,
    80026, 108784, 105317, 116086, 151119, 68654, 321281, 82005, 13015, 4030, 186678, 29683,
    163122, 180857, 82595, 84627, 137272, 187801, 201308, 152611, 218392, 166415, 17240, 395571,
    312161, 113517, 40483, 45594, 164423, 273659, 97251, 118397, 133099, 268954, 425521, 106133,
    67679, 309588, 141290, 223969, 404262, 354867, 129235, 75254, 173318, 384002, 242983, 187929,
    102693, 120643, 336371, 90363, 174327, 102855, 91375, 174713, 91683]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [37538, 83, 52553, 48809, 43565, 34366, 166779, 43585, 66919, 10465, 10416, 93953, 125497,
    69676, 100789, 79120, 217533, 53425, 186648, 107169, 70502, 80332, 111551, 10274, 275, 61603,
    1001, 94828, 81810, 312139, 70591, 71039, 95538, 259571, 10263, 44608, 103249, 42957, 103166,
    109274, 80480, 35847, 80617, 80451, 95522, 80026, 322461, 63222, 282483, 101743, 110300,
    206795, 84328, 26787, 37736, 101203, 310433, 79937, 80380, 310701, 94672, 205665, 68654,
    54392, 4030, 29683, 2270, 82595, 4141, 73473, 259270, 187801, 194241, 282248, 17240, 47132,
    217912, 260228, 268954, 354867, 57823, 87814, 331121, 58046, 88357, 258844, 102693, 90363,
    91375, 412316, 91683]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [37548, 112081, 66919, 268002, 10416, 10443, 10386, 34677, 205384, 10274, 10407, 34566, 27293,
    27200, 277847, 39447, 169411, 107173, 100968, 1001, 79741, 11820, 44608, 39279, 53662, 94493,
    128631, 35894, 112205, 311431, 293806, 27942, 11045, 39156, 136384, 175789, 80332, 69416,
    53535, 161490, 35847, 1365, 80617, 12150, 28561, 11536, 310701, 54010, 205665, 108784, 824,
    14717, 268494, 335545, 252827, 176856, 169914, 346731, 55641, 82237, 268603, 362078, 84749,
    333745, 126334, 177460, 95003, 42650, 39545, 80380, 222178, 43814, 200797, 96203, 81015,
    140237, 126991, 50438, 185777, 169677, 13015, 198520, 4030, 169702, 29683, 46176, 367329,
    272637, 180857, 115080, 109576, 84627, 73538, 97999, 259270, 147746, 4306, 117739, 201308,
    194241, 152611, 218392, 56003, 132343, 395571, 312161, 113517, 40483, 45594, 51194, 164421,
    230188, 118397, 133099, 315806, 425521, 67679, 223969, 404262, 191320, 191349, 129235, 207390,
    173318, 328364, 155172, 204104, 60710, 174713]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [37548, 48809, 43565, 34366, 166779, 34485, 10416, 268002, 53425, 111551, 10405, 186648, 95664,
    1001, 259571, 39279, 311431, 150394, 70498, 80332, 107169, 61603, 53662, 277847, 136384,
    11820, 44608, 42957, 10849, 109274, 53535, 70591, 35894, 79713, 27942, 11536, 310701, 54010,
    63222, 272552, 69416, 211759, 26787, 293806, 35847, 95538, 322461, 824, 335545, 2546, 176856,
    405394, 82595, 4667, 333745, 126334, 177460, 37736, 95003, 44687, 101203, 35107, 11045,
    222178, 247861, 140237, 36220, 126991, 108841, 209121, 13015, 198520, 169702, 107935, 147643,
    248265, 179458, 129356, 348680, 73538, 117739, 137311, 201308, 194241, 168642, 189931, 17240,
    395571, 110300, 312161, 47132, 50312, 118397, 182065, 315806, 244618, 56817, 398733, 67679,
    191320, 129235, 346588, 58046, 251989, 245519, 245669, 404462, 155172, 155398, 342398, 204104,
    412316, 204388]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [93953, 37538, 26698, 166779, 34366, 48137, 38765, 34378, 43565, 48809, 100649, 107023, 52696,
    111508, 37564, 44725, 45346, 161387, 125497, 69720, 42764, 10465, 266328, 61603, 124482,
    125475, 79040, 107007, 53425, 45189, 34591, 100789, 226449, 111551, 275, 44608, 26708, 64526,
    109189, 26787, 34786, 78982, 79087, 277819, 260728, 34915, 70435, 70861, 43791, 42512, 280770,
    10537, 28110, 180202, 63222, 53662, 109274, 115434, 70591, 11124, 109363, 52677, 70498, 95664,
    28423, 42957, 111845, 259571, 126952, 235151, 10849, 310145, 80345, 12237, 28245, 281634,
    71037, 61628, 180282, 104157, 39256, 221069, 69876, 79324, 107246, 44687, 44085, 12045,
    376018, 49131, 37736, 248822, 129531, 196005, 44032, 79713, 140318, 124918, 95522, 49998,
    136290, 142771, 258444, 405394, 193416, 186648, 103372, 11148, 44741, 208205, 199778, 49585,
    322461, 112430, 282483, 44128, 72082, 128903, 10870, 64768, 321880, 95538, 37981, 272552,
    147266, 325770, 211755, 266945, 101743, 81949, 97536, 161868, 71338, 2270, 107935, 208267,
    400901, 96626, 124699, 340974, 248283, 4141, 55018, 107475, 82644, 255331, 36556, 144075,
    29186, 210878, 35855, 81636, 127020, 126968, 243142, 147329, 247861, 123285, 64847, 43008,
    243972, 272119, 104870, 217774, 43992, 54392, 64184, 14067, 115987, 148996, 29821, 163412,
    229122, 239676, 229682, 137203, 258464, 96791, 116899, 244265, 229703, 117697, 187801, 72571,
    31450, 194226, 194241, 372519, 295053, 17146, 181084, 152686, 110281, 252919, 111692, 16086,
    50312, 228428, 164796, 171248, 132760, 241427, 97220, 84328, 2461, 142837, 243621, 138778,
    193570, 68654, 109689, 189161, 14088, 66489, 62303, 335533, 244293, 14286, 164524, 31137,
    237109, 179458, 181662, 118024, 125889, 40849, 15225, 188477, 73538, 284878, 30119, 249524,
    132080, 244339, 131041, 301981, 17240, 110300, 83900, 177468, 47132, 217912, 109063, 302546,
    143687, 244189, 16268, 17719, 383038, 249612, 267208, 56562, 404065, 311723, 258579, 201942,
    244797, 148812, 114033, 335950, 305492, 150207, 148824, 389611, 325350, 419997, 214050,
    332244, 57823, 382778, 214117, 263579, 44428, 331121, 87891, 129235, 154124, 251632, 418795,
    119428, 383892, 187893, 258771, 88359, 21157, 367672, 380585, 258821, 178495, 258844, 251989,
    364987, 176384, 7633, 202933, 114401, 89067, 349295, 404462, 249850, 214916, 33264, 43440,
    416585, 249889, 339076, 385757, 245811, 173580, 76365, 173773, 276018, 173908, 280611, 276246,
    381131, 204104, 339514, 315934, 166714, 412316, 187394, 246505, 106711, 42181, 249374, 258956,
    78129, 258992, 232776, 78274, 92525, 92550, 247805, 391547, 25478, 254449, 146712, 239062,
    392570, 138995, 280738]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [52553, 63061, 93930, 83, 10013, 43541, 94240, 43585, 43609, 124452, 248200, 100826, 199410,
    314900, 48144, 243480, 260683, 78902, 64149, 10405, 169497, 163702, 80271, 10263, 27757,
    38937, 79120, 150374, 79937, 38988, 109450, 220126, 79864, 94230, 94060, 10376, 103249,
    125538, 169474, 316927, 266472, 211515, 94828, 259238, 94006, 79253, 70162, 94560, 40538,
    115836, 52906, 128557, 71570, 81190, 250649, 259189, 178202, 63166, 69950, 104348, 254344,
    198474, 94672, 311442, 143011, 69418, 372194, 160943, 40999, 83542, 105715, 94947, 271362,
    80480, 101537, 97322, 80581, 101203, 11066, 80380, 43750, 167021, 112377, 962, 1001, 80026,
    117383, 107316, 96344, 49685, 104905, 343390, 292328, 137324, 105628, 111615, 85720, 105699,
    282248, 62371, 241412, 123843, 211179, 117883, 110360, 170602, 56225, 279437, 182175, 249032,
    206990, 87449, 323448, 389082, 58240, 387345, 191994, 259888, 231854, 106528, 358579, 90363,
    121197, 264916, 91683, 284194, 100109, 91798, 276996, 363510, 122125, 204445, 92611, 325532,
    302113, 235949, 260041]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [52553, 63061, 97, 83, 78790, 10013, 126921, 43541, 48170, 124432, 78944, 42560, 208468, 100826,
    199410, 43585, 243480, 43609, 94095, 260683, 78902, 64149, 104570, 38812, 48144, 11494, 34646,
    10263, 101073, 266606, 94828, 38937, 103249, 169497, 316927, 64871, 80380, 14800, 94230,
    69950, 27427, 70683, 40538, 43948, 243572, 211515, 109351, 71570, 250649, 129703, 79120,
    94006, 70052, 39382, 310433, 35107, 94655, 45927, 69418, 109740, 40999, 84812, 83736, 66910,
    63166, 52625, 101203, 12050, 167021, 158955, 1001, 94672, 80918, 81906, 96344, 164050, 95782,
    299217, 136746, 104985, 299278, 65395, 109583, 116955, 291025, 113365, 105715, 108091, 108856,
    16015, 123843, 110360, 170612, 250981, 249036, 148136, 87449, 271095, 426072, 389959, 256894,
    380622, 254835, 259887, 120432, 110966, 400738, 121187, 264916, 402651, 24275, 413643, 276996,
    363510, 259989, 302113, 157384]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [48111, 15, 43541, 26649, 43609, 175719, 34646, 10405, 39290, 94230, 103249, 169474, 136384,
    11820, 293751, 38937, 94060, 10416, 248563, 11494, 310701, 236336, 243545, 271362, 40538,
    39382, 1089, 11066, 53748, 217748, 69416, 343390, 131202, 42729, 35894, 254344, 27942, 35107,
    11536, 66422, 299334, 335545, 140237, 377886, 164050, 104905, 14108, 248265, 169973, 82595,
    129356, 418605, 200439, 181057, 111615, 259753, 211179, 40474, 171112, 85456, 279437, 315806,
    244618, 249036, 67679, 206990, 87289, 309617, 155174, 243018, 358579, 401527, 297143, 187322,
    387218, 264916, 397772, 193260, 259535]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [48111, 7, 48450, 10013, 10017, 48821, 48170, 26649, 100826, 199410, 48144, 94006, 39290, 10405,
    64149, 932, 64485, 26881, 94700, 169474, 69971, 175719, 188387, 45923, 1089, 11494, 69418,
    343390, 111615, 110360, 272091, 42729, 112519, 254344, 260946, 28326, 101073, 167021, 185754,
    11536, 13445, 164050, 248265, 233752, 16652, 129356, 292328, 418605, 239717, 30143, 16015,
    40474, 72672, 132740, 237369, 315806, 5886, 244618, 365703, 206990, 410133, 20310, 271095,
    243018, 401535, 386854, 257417, 400738, 264916, 297684, 24275]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [166779, 63061, 34366, 126921, 66869, 48137, 78790, 10013, 83, 48170, 97, 93953, 100826, 61563,
    37647, 260683, 63166, 78880, 48821, 109171, 104177, 34747, 242099, 100693, 53419, 125497,
    198423, 38863, 94367, 111551, 178913, 64044, 26787, 69998, 10299, 126928, 34915, 277819,
    100833, 199410, 94006, 69860, 123084, 456, 70212, 42682, 64149, 375, 70046, 104300, 302468,
    189109, 331592, 79299, 111299, 42700, 66361, 42957, 63989, 94769, 64170, 44663, 70599, 70720,
    53759, 125787, 70861, 104597, 242282, 235665, 68479, 64755, 39108, 123155, 49906, 227854,
    45981, 279280, 125222, 148965, 236362, 125187, 70683, 35417, 104528, 95381, 61815, 71037,
    95557, 167021, 124620, 104570, 187731, 39596, 236296, 10537, 139362, 109328, 11644, 108378,
    43760, 45927, 259571, 280970, 235151, 150801, 180265, 360384, 228036, 271479, 52625, 103280,
    932, 34994, 94524, 80571, 48597, 115916, 299019, 272173, 95532, 299326, 101073, 28550, 39638,
    94655, 79810, 62110, 101018, 43948, 95142, 270036, 43686, 310433, 123187, 150878, 101609,
    95687, 112971, 81534, 331079, 205895, 40592, 127030, 112430, 81065, 139072, 101139, 29465,
    61871, 62173, 69418, 299419, 169738, 35600, 13256, 29821, 111427, 72082, 124965, 330788,
    101919, 96626, 138760, 149032, 250134, 126968, 2461, 239772, 140599, 220466, 29492, 211755,
    112651, 95712, 294423, 364385, 250649, 81892, 111412, 250252, 112686, 116259, 243718, 12957,
    169192, 40011, 54392, 248208, 95782, 151328, 101385, 267022, 43071, 82989, 64184, 14067,
    109740, 116757, 261278, 272875, 13364, 142294, 400919, 95948, 96700, 239676, 247172, 126100,
    102012, 17899, 102060, 233752, 16664, 250342, 97863, 229703, 117719, 54619, 113231, 153309,
    334466, 239717, 130903, 233917, 249520, 159403, 188516, 280510, 49194, 198251, 123285, 40655,
    149141, 123564, 103593, 250236, 250300, 13867, 96344, 339656, 360413, 127769, 270903, 200200,
    50075, 103347, 81389, 267004, 82179, 201666, 226810, 151469, 44211, 115987, 95884, 169213,
    40735, 123635, 201241, 117508, 84476, 299262, 188462, 242357, 143856, 82566, 242438, 16567,
    147701, 107449, 170026, 65395, 105427, 279620, 105007, 291364, 147738, 125889, 125269, 65148,
    248229, 124741, 66546, 82611, 188477, 73538, 250473, 140830, 144060, 180682, 149961, 343870,
    322786, 3214, 339844, 181004, 117047, 164644, 241379, 17046, 209255, 194281, 41153, 137456,
    177973, 28644, 189888, 148785, 83760, 137519, 110281, 244112, 117144, 206117, 139545, 123899,
    29203, 302546, 110360, 144525, 50341, 334926, 241445, 350939, 123507, 124809, 81783, 14741,
    229643, 96379, 151160, 127567, 74342, 53039, 254951, 131673, 222882, 186401, 181662, 31214,
    129195, 85637, 112759, 125878, 5380, 96858, 128939, 223034, 112802, 39795, 97999, 300514,
    140783, 310227, 144007, 316551, 197649, 250489, 178323, 170978, 178348, 193790, 17146, 344249,
    85786, 63450, 98130, 315115, 3490, 144236, 370733, 309175, 17240, 144267, 69084, 111664,
    29135, 153441, 290232, 38464, 290833, 164401, 372509, 303225, 31742, 64243, 226530, 123433,
    131312, 102307, 250556, 303297, 206795, 217912, 35790, 3540, 85412, 110340, 63486, 250591,
    14681, 3627, 14695, 16216, 285440, 322862, 17735, 362196, 116607, 97291, 170612, 44182,
    185926, 229682, 299537, 30055, 335639, 108091, 360530, 177468, 116547, 102292, 250707, 84019,
    69257, 194318, 82796, 123482, 317851, 273822, 111445, 288369, 321460, 110371, 41391, 250873,
    32066, 86058, 250902, 250921, 315806, 250981, 65808, 251017, 251024, 244564, 251045, 5832,
    230299]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [381709, 396459, 316602, 244675, 251139, 86671, 251152, 317924, 355523, 209793, 243221, 344443,
    417062, 256314, 201942, 251215, 251231, 237531, 323098, 399695, 381736, 323132, 148124,
    394465, 397845, 404200, 270630, 251258, 41488, 19439, 145568, 357979, 344539, 19546, 404225,
    209902, 300946, 267351, 310802, 118589, 124032, 274536, 19866, 150207, 251354, 244970, 320888,
    87331, 138099, 242032, 62591, 202541, 357570, 305821, 271065, 326920, 251445, 256574, 271095,
    431174, 251525, 67732, 224283, 38608, 134032, 57819, 87719, 390222, 110622, 36960, 416022,
    408108, 374782, 87889, 129235, 197963, 292664, 198307, 397948, 167730, 418175, 414173, 224612,
    409563, 323628, 349167, 413981, 88078, 348398, 7038, 423697, 228626, 369809, 306252, 403294,
    251632, 349236, 110679, 7197, 251651, 410158, 129560, 88272, 278312, 433398, 346346, 88359,
    88374, 191910, 251737, 183213, 318295, 251766, 7346, 7390, 321313, 381524, 110758, 251782,
    51351, 251798, 364603, 251885, 251898, 251925, 256894, 365954, 380622, 387785, 416104, 251989,
    419322, 365988, 423276, 330078, 192107, 363025, 21828, 21918, 330974, 289150, 7926, 414317,
    394805, 401448, 311878, 363251, 389656, 155306, 309906, 387870, 128208, 186210, 76327, 129052,
    225280, 392311, 120560, 381097, 238105, 110959, 347377, 76454, 240127, 173805, 303423, 359831,
    238269, 99550, 314129, 238306, 392363, 241673, 312097, 110966, 173908, 284008, 414855, 286762,
    334523, 69142, 120995, 347515, 413564, 76780, 360929, 380852, 241807, 76940, 417005, 59862,
    430743, 378767, 91094, 337266, 418500, 289624, 400738, 184647, 91119, 412292, 331236, 121187,
    166683, 207760, 388680, 156334, 342484, 257618, 331440, 401628, 340739, 339514, 339530,
    412316, 402651, 249260, 314342, 339588, 204333, 315626, 265095, 307811, 232546, 257721,
    363420, 265135, 301234, 238531, 284194, 252233, 249302, 356476, 138937, 246523, 252266, 24784,
    413960, 329183, 91993, 354276, 77825, 252292, 252314, 280667, 363510, 247595, 299889, 252325,
    325437, 278823, 122049, 259948, 398459, 124303, 405288, 42358, 207812, 92536, 92550, 252419,
    185241, 122260, 252441, 359012, 252464, 252511, 141628, 277262, 252565, 252576, 126837, 52230,
    146712, 135359, 322177, 239094, 298375, 138501, 330718, 135412, 277466, 106854, 93061, 428384,
    163342, 433414, 384815, 217060, 280738, 265925, 253515, 402391, 370555, 141806, 42461, 148576,
    93341, 370612, 377222, 242757, 337085, 252678, 242809, 211377, 138618, 138650, 185559, 277729,
    136036, 93772, 233462, 427661, 185639, 252707, 373496, 373534]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [43573, 34387, 34326, 108717, 195201, 26642, 26593, 103005, 157771, 48217, 48809, 34414, 43565,
    157796, 94406, 125475, 78944, 34646, 38812, 157848, 69731, 103094, 34796, 94133, 199197,
    100789, 161387, 109189, 100706, 78876, 66910, 104062, 34945, 94095, 10263, 42934, 66346,
    94046, 94230, 53425, 115388, 243480, 107003, 275, 26708, 157943, 199387, 10465, 52696, 340525,
    69961, 142172, 94184, 78816, 129703, 139342, 123177, 38902, 69950, 79513, 95196, 158104,
    97333, 94828, 126952, 48144, 39382, 80447, 95664, 53716, 70454, 103257, 70136, 280770, 44781,
    150930, 42665, 299138, 104157, 11404, 79769, 43877, 321880, 95203, 375415, 108276, 287345,
    656, 103372, 94597, 10587, 199768, 243572, 180282, 53517, 180213, 302487, 312139, 10811,
    80380, 1648, 37977, 158955, 104555, 94672, 266765, 115514, 53483, 277857, 63614, 103498,
    44741, 10940, 150843, 101590, 107976, 151037, 12050, 147425, 107040, 64743, 104842, 255638,
    94933, 11412, 49585, 177929, 54013, 71128, 39697, 81162, 82042, 46818, 40041, 113057, 150076,
    116406, 82494, 151628, 73379, 248283, 254708, 209643, 109615, 84250, 37736, 109281, 80345,
    97306, 43913, 136414, 79621, 243142, 189677, 97410, 221121, 81201, 13938, 186923, 2270,
    116747, 101925, 287387, 123705, 151707, 239705, 304765, 258466, 348075, 109583, 73424, 83400,
    159288, 116953, 116963, 40999, 107475, 30044, 243181, 273192, 84934, 152001, 241411, 83900,
    47132, 117881, 320720, 5149, 267208, 97206, 115523, 80089, 101203, 260173, 80918, 80963,
    254893, 44829, 62127, 148723, 392638, 266945, 71237, 253907, 101321, 294311, 96410, 239780,
    201057, 2235, 208910, 340891, 299217, 125734, 170725, 116769, 96668, 109804, 42817, 102122,
    294782, 110150, 299294, 117682, 270196, 74512, 66809, 130880, 137326, 105606, 200424, 102195,
    294875, 65617, 83721, 61969, 110300, 330376, 126334, 208532, 118149, 98284, 47097, 123843,
    223447, 126349, 228428, 67592, 132691, 40456, 186723, 38540, 131360, 322846, 117915, 237019,
    84187, 85536, 84328, 248719, 230532, 47260, 348980, 133592, 110577, 146072, 118793, 124112,
    6696, 255160, 87737, 118953, 338289, 119036, 129223, 214253, 248364, 313563, 254145, 255477,
    411384, 167788, 108561, 191821, 75305, 260069, 32726, 88736, 254835, 252153, 259866, 381566,
    120432, 120556, 173618, 90022, 299753, 108653, 353073, 53239, 380800, 399886, 417993, 121018,
    356308, 318606, 232057, 384103, 184740, 297581, 210461, 193184, 297699, 77399, 324535, 280834,
    350693, 413643, 188000, 134415, 51995, 227585, 122079, 156994, 377012, 33869, 135108, 381569,
    249425, 359099, 366869, 421232, 291229, 321749, 430054, 146875, 387284, 302926]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, -1, 4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [43541, 93973, 127250, 52553, 9981, 115375, 42560, 157822, 79039, 314900, 269857, 551, 260983,
    80271, 268020, 127357, 80152, 78902, 107811, 108818, 38937, 128557, 247837, 108344, 107111,
    150054, 79855, 96458, 94272, 79120, 260145, 260805, 103190, 79923, 94560, 100891, 169497,
    70052, 70776, 40538, 1001, 166018, 81190, 49182, 104658, 131041, 170496, 45953, 10769, 79341,
    35835, 44069, 11506, 71011, 79856, 2408, 109651, 142934, 112998, 49685, 4030, 128663, 84515,
    15080, 73355, 339672, 195317, 16578, 143970, 105513, 107162, 201282, 53130, 73910, 105715,
    105754, 212385, 261761, 109936, 84064, 149338, 132760, 123462, 305492, 251395, 254576, 389503,
    242570, 331121, 21416, 58487, 102714, 121887, 225941, 286590, 429230, 359868]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (7, -1, 8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [69600, 9981, 100649, 269857, 49508, 38765, 10077, 115375, 79039, 78902, 268020, 551, 37564,
    127357, 123056, 125589, 80152, 38937, 10863, 150054, 69378, 124474, 331044, 107111, 12251,
    128557, 299102, 96458, 103112, 34418, 286011, 103190, 45953, 10769, 112275, 112550, 104451,
    322708, 108344, 124432, 79923, 100891, 70052, 35833, 95125, 54021, 70625, 1001, 104658,
    164050, 15080, 107162, 85706, 74114, 79120, 260805, 150344, 64871, 28326, 45282, 44065, 12258,
    2408, 267706, 112998, 29587, 97536, 178057, 255723, 16413, 82394, 72036, 28987, 128663, 84453,
    127578, 96773, 104985, 129356, 170371, 117765, 30007, 137311, 381019, 53130, 244105, 403227,
    325259, 72668, 117923, 56666, 133675, 426072, 364488, 331121, 127157, 127189, 316393, 415880,
    21416, 419785, 99505, 215598, 246095, 77001, 141465, 384308, 225941, 241864, 375783, 284420]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (7, -3, 8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [43541, 93973, 37538, 127250, 52553, 42560, 38765, 100649, 157822, 266328, 64526, 315677,
    260983, 78902, 108818, 37564, 127357, 208123, 70776, 108344, 38937, 128557, 10077, 40538,
    44069, 79855, 124432, 79120, 10849, 10870, 107111, 169497, 70052, 266849, 11124, 12237, 11506,
    1001, 49182, 131041, 149338, 107811, 64871, 28326, 11494, 79856, 2408, 112998, 113048, 49685,
    187100, 164050, 84515, 96779, 104985, 179497, 130831, 107162, 65509, 73912, 105715, 105754,
    131209, 109936, 16015, 132760, 279437, 56666, 305492, 251395, 329719, 242570, 426072, 331121,
    224503, 416407, 389959, 21157, 380585, 339602, 141465, 247805, 254449, 233346]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (5, -1, 8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [37538, 9981, 100649, 38765, 269857, 49508, 100776, 199431, 64526, 48450, 10077, 37564, 123056,
    208123, 270733, 125591, 11359, 108344, 100747, 10849, 150054, 69378, 103301, 124432, 10359,
    107111, 107811, 331044, 260805, 70776, 112550, 28709, 128549, 241192, 35443, 164050, 74114,
    103112, 34768, 100891, 3698, 12233, 80637, 95125, 11494, 267666, 39350, 53774, 236729, 267706,
    104662, 29587, 261390, 266776, 179497, 65509, 53130, 64485, 103190, 45861, 28326, 45282,
    54021, 12258, 235134, 142934, 2008, 97536, 68671, 97572, 82394, 14288, 96773, 104985, 16578,
    129356, 126153, 56325, 159323, 130831, 170371, 30007, 137311, 244105, 131041, 159535, 131209,
    132407, 403227, 288130, 149338, 252972, 132760, 56666, 137969, 145811, 133675, 329719, 426072,
    365913, 281529, 380585, 253369, 359407, 99505, 215598, 23575, 141465, 241864, 375783, 269807,
    284420, 320017, 233346]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (5, -3, 8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [9981, 43573, 26593, 108717, 26642, 157771, 48450, 100649, 34414, 48809, 38765, 49508, 34796,
    123046, 42519, 94133, 64496, 37564, 94095, 68218, 124432, 344, 69731, 69855, 94046, 103094,
    38812, 109189, 252732, 104062, 235267, 66910, 100789, 10077, 42616, 279, 161387, 180184,
    52696, 53425, 125530, 10465, 100776, 107003, 139063, 64526, 340525, 103112, 78816, 286011,
    69950, 123056, 108276, 94168, 11412, 27488, 79373, 300185, 54021, 26964, 69961, 331044,
    103190, 53716, 69378, 70454, 94700, 277857, 235406, 64634, 12251, 95125, 80423, 128549, 42663,
    11359, 126952, 11404, 129703, 115514, 125589, 103372, 80087, 142172, 45282, 97329, 107040,
    48144, 282318, 115523, 43877, 280770, 103498, 158104, 96142, 303700, 243572, 103301, 299138,
    375415, 34768, 115610, 375979, 150054, 63610, 123177, 70694, 199768, 267666, 12050, 95203,
    299102, 79753, 44602, 64871, 79621, 115940, 37977, 44654, 235134, 124501, 54013, 317090,
    54970, 123668, 100891, 112275, 28242, 103315, 95664, 37916, 150930, 180313, 70233, 164050,
    96458, 142149, 82494, 10849, 302487, 38992, 97306, 3698, 43913, 28326, 80637, 42650, 321880,
    112550, 268100, 188387, 151037, 44761, 147425, 269922, 255577, 197578, 170169, 292889, 166275,
    282116, 272820, 200312, 116408, 110087, 82473, 143183, 84453, 143910, 187161, 35835, 377868,
    95481, 101590, 80380, 169224, 49585, 53774, 80963, 116086, 243142, 209015, 136554, 272567,
    303905, 267706, 29587, 68671, 96425, 113057, 2270, 71375, 103665, 84394, 95816, 117441, 82254,
    5346, 66489, 150076, 125734, 130250, 109804, 153131, 85649, 228267, 151707, 104985, 102133,
    46460, 117682, 201259, 72550, 200424, 53130, 84857, 316930, 244105, 243181, 83890, 140505,
    185887, 190317, 126348, 30395, 186723, 139192, 143711, 137685, 123495, 267208, 101203, 95374,
    43745, 12258, 158955, 112616, 30795, 189677, 241200, 195677, 252806, 300311, 142934, 340040,
    198177, 221121, 209463, 101321, 2717, 54329, 13938, 96402, 208910, 117458, 168439, 96668,
    124688, 136803, 96773, 261611, 340926, 73424, 129356, 126153, 125285, 343419, 48575, 116963,
    254708, 278164, 170371, 205956, 250365, 74512, 117765, 30007, 40346, 137311, 291025, 381019,
    105606, 126272, 43255, 209643, 149072, 105715, 181084, 147514, 82728, 83744, 327219, 85063,
    261761, 61969, 103801, 144291, 271661, 110300, 282128, 403227, 98284, 152939, 144438, 250721,
    56175, 149338, 126369, 132691, 72668, 170564, 126389, 137641, 84187, 16284, 131545, 178401,
    84250, 74114, 97206, 396697, 126422, 132821, 404919, 126453, 327456, 389458, 383071, 56666,
    274119, 374732, 142468, 274363, 145466, 47260, 87057, 182385, 6559, 195565, 295823, 387650,
    137969, 288759, 145811, 133675, 145881, 422077, 126556, 245064, 66663, 426072, 214253, 331121,
    162493, 365913, 260069, 32726, 316393, 323801, 263829, 75536, 191976, 7837, 252153, 397001,
    381566, 398333, 22716, 237967, 120432, 420936, 90022, 184065, 99505, 241632, 33428, 376781,
    121018, 397170, 356308, 215598, 343280, 215689, 23575, 371768, 232235, 297581, 225500, 276702,
    91461, 9750, 246427, 404604, 174642, 91626, 363382, 77399, 252214, 391982, 331253, 141465,
    216518, 384308, 265361, 241864, 430132, 78330, 134855, 375783, 324709, 135108, 216818, 381569,
    373746, 269807, 249425, 366869, 421232, 321749, 42439, 430054, 149829, 146869, 126911, 403994,
    233346, 233367, 302926, 333682]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, -3, 4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [69600, 48217, 43565, 34326, 268020, 94406, 66346, 94230, 79039, 157796, 34945, 269857, 34418,
    157848, 125475, 157943, 10359, 115375, 26708, 78876, 574, 64743, 100706, 70625, 180282,
    124474, 139342, 180213, 656, 1648, 80439, 44781, 178837, 255723, 108344, 45953, 39382, 95658,
    115738, 104451, 35443, 239780, 123705, 16536, 163191, 102122, 107162, 281002, 85706, 208130,
    10940, 107976, 158942, 94672, 200823, 392638, 116683, 186923, 233649, 128663, 185951, 127578,
    83145, 123384, 239864, 248283, 341006, 83513, 40999, 84934, 325259, 322846, 117915, 126401,
    146072, 6696, 255160, 87737, 119036, 364488, 75305, 256852, 415880, 173618, 369492, 297245,
    99558, 184205, 380800, 249203, 431371, 412602, 77001, 165534]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (7, -5, 8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [9946]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (7, -7, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [37538, 43565, 34326, 94406, 157796, 66346, 199431, 100756, 42538, 10359, 269857, 64464, 125475,
    157943, 199197, 103077, 34418, 42635, 78982, 175719, 26708, 894, 243480, 78876, 139342,
    115458, 44687, 80447, 205664, 79769, 11462, 107811, 656, 64656, 1648, 104555, 317550, 180282,
    236729, 266776, 137059, 64485, 10263, 129713, 37573, 48188, 12233, 168449, 10940, 95196,
    11490, 158157, 115738, 14800, 178837, 163190, 102122, 153508, 79324, 210878, 45861, 95617,
    170715, 169169, 239781, 255723, 350472, 14288, 127578, 83145, 123384, 248283, 56325, 179497,
    130831, 252885, 137356, 131041, 117881, 113702, 230532, 146072, 87737, 119036, 75305, 256852,
    253369, 359407, 380800, 246068, 280834, 232953, 350225]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (5, -5, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [48111, 34348, 26895, 35169, 78876, 199431, 37600, 103077, 10359, 42635, 42538, 129717, 53834,
    125475, 175719, 361419, 136234, 64464, 94560, 78982, 210878, 115458, 11462, 26907, 104081,
    35943, 107962, 67007, 104451, 205664, 2469, 136501, 37573, 42729, 12233, 136937, 35082, 28337,
    49970, 64692, 236729, 136961, 348734, 82167, 38294, 206781, 84219, 48188, 70771, 44687,
    168449, 10940, 12321, 11490, 61765, 158157, 272178, 64714, 239781, 255321, 14288, 268619,
    131740, 163190, 130713, 248283, 131865, 130831, 339689, 107491, 212548, 46488, 152712, 55360,
    153508, 230027, 97065, 262237, 387144, 206213, 396037, 113702, 171617, 56767, 126575, 207155,
    146223, 110929, 192860, 246068, 121674, 138305, 319102, 351612, 388874, 389726, 350225]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (5, -7, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43573, 26698, 37538, 34387, 34326, 103005, 100649, 48450, 48809, 43565, 38765, 199431, 34796,
    124432, 10017, 266328, 104090, 125475, 199197, 111820, 315976, 109189, 37564, 100747, 161387,
    42538, 100756, 100789, 279, 305, 10359, 53425, 157943, 64485, 107003, 94468, 48144, 78982,
    10465, 199387, 52698, 64526, 129703, 107811, 93996, 208123, 312843, 123177, 175719, 106964,
    109274, 270733, 11494, 115458, 317550, 68994, 27894, 280770, 80423, 95664, 10849, 10587,
    11124, 44687, 96138, 79513, 168449, 104555, 260983, 94828, 45861, 52677, 103498, 80089, 95329,
    151037, 37977, 136290, 80140, 35145, 42665, 241192, 34768, 10870, 186648, 12297, 12321, 28423,
    142771, 11898, 210878, 103372, 97306, 28326, 95246, 112550, 44753, 105251, 303700, 28709,
    180282, 49131, 302538, 266776, 79324, 37736, 94700, 44602, 42729, 44741, 123224, 49585,
    180313, 104842, 255638, 282116, 301611, 376095, 107246, 53786, 12233, 80380, 293892, 130279,
    243142, 201570, 81162, 29587, 206385, 164050, 315722, 104924, 66489, 148996, 350472, 67459,
    110087, 101925, 248283, 73424, 96866, 179497, 107475, 84819, 209643, 73912, 36694, 241411,
    237226, 248822, 80447, 105292, 96171, 299163, 46780, 14800, 101321, 97536, 2759, 201057, 2270,
    14037, 291553, 82240, 14088, 81420, 35366, 261390, 142236, 96543, 123668, 14288, 236790,
    104985, 16578, 118024, 164575, 56325, 48575, 254708, 278187, 418605, 278002, 40346, 65509,
    137311, 253923, 243181, 83691, 105754, 181514, 262168, 83900, 55360, 17419, 47132, 62472,
    271672, 186052, 67592, 63806, 63676, 5149, 112879, 127020, 44829, 195677, 198177, 96278,
    81949, 2727, 54329, 294258, 40041, 308977, 113057, 82394, 125734, 109804, 228249, 96779,
    195317, 239705, 243354, 190125, 55813, 110165, 270196, 262112, 30143, 143414, 181084, 187622,
    108856, 18074, 181125, 61969, 110300, 330376, 241023, 187528, 30358, 16015, 47097, 56175,
    149338, 38540, 132760, 267208, 97240, 84328, 244480, 56666, 213273, 5886, 230419, 57003,
    171721, 145464, 171835, 87088, 249673, 254058, 344802, 224150, 126546, 146072, 325900, 361450,
    263579, 364498, 248364, 323534, 389274, 433429, 323668, 293708, 408918, 309816, 191841, 21157,
    401310, 254169, 390638, 380585, 338691, 359407, 7837, 120432, 22806, 238085, 165907, 90538,
    238389, 399886, 23433, 163304, 375035, 339354, 60144, 384103, 204002, 303502, 403593, 24275,
    404604, 193303, 385873, 428664, 253459, 238625, 53300, 342677, 428848, 92260, 92307, 241864,
    247805, 291169, 375783, 122316, 254449, 92720, 428961, 216907, 249439, 359099, 366869, 92955,
    320017, 138995, 366968, 149829, 217239, 242774, 253520, 233346, 139252, 426285, 205092, 26517,
    243459]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -1, 4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [108717, 195201, 93973, 157771, 34414, 48217, 315677, 26593, 127250, 111508, 157796, 42560,
    208468, 100706, 66346, 94133, 38812, 10077, 10263, 69731, 94046, 34945, 108818, 243480, 26708,
    28110, 157822, 94095, 39382, 44069, 126952, 340525, 53517, 125591, 43877, 321880, 79983,
    163412, 66910, 69950, 10811, 101592, 71011, 12050, 11359, 94672, 35443, 266765, 130250, 79087,
    139342, 108276, 656, 95355, 79621, 266606, 79855, 64743, 113048, 46818, 151628, 109583,
    273192, 94230, 103094, 94933, 43913, 40538, 101203, 158955, 243572, 54013, 392638, 325770,
    81906, 49685, 379774, 150076, 136746, 164524, 84515, 151707, 73379, 159323, 40999, 291025,
    113365, 295053, 168662, 109936, 98284, 143687, 84187, 213086, 305492, 251395, 389611, 124112,
    242570, 87739, 119036, 228609, 154206, 260069, 88736, 254835, 120556, 353073, 192856, 24063,
    297581, 324535, 413643, 122079, 146582, 258038, 25836]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, -1, 8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [108717, 195201, 26642, 157771, 48217, 26593, 49508, 94133, 10077, 123056, 252732, 100706,
    66346, 78816, 26708, 69731, 38812, 94046, 34945, 26881, 53517, 104174, 375415, 94095, 104137,
    340525, 108276, 235406, 12216, 95125, 53724, 69378, 11462, 66910, 103112, 157836, 39290,
    125591, 43877, 63610, 142172, 197550, 35443, 126952, 139342, 331044, 277857, 64634, 268216,
    3698, 12050, 79769, 39697, 266765, 82494, 130250, 74114, 103094, 69950, 150344, 37916, 243572,
    269922, 197578, 229431, 46818, 371546, 186923, 151707, 109583, 362078, 115514, 375979, 43913,
    80637, 45282, 321880, 95374, 11412, 54021, 147425, 12258, 158955, 64714, 54013, 299138, 12630,
    189677, 68671, 299217, 150076, 139088, 96668, 273355, 124688, 228267, 129356, 30007, 137356,
    200424, 84936, 103801, 288130, 118149, 98284, 132691, 73939, 84187, 285523, 426539, 230532,
    133675, 124112, 87737, 214253, 291097, 154206, 231144, 365913, 260069, 263835, 253369, 88736,
    376554, 252153, 381566, 22742, 192860, 23575, 297581, 384754, 156994, 377012, 324709, 351612,
    430054, 387284]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, -3, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 48111, 34378, 48217, 44725, 129, 127250, 93933, 100706, 66346, 26708, 139342, 169474, 26881,
    34945, 63616, 226449, 10405, 39290, 193416, 107035, 43791, 272091, 79851, 28110, 29285, 12630,
    46818, 30007, 98284, 43913, 260946, 44069, 188387, 208205, 44815, 37916, 185754, 49998, 45988,
    325770, 166993, 244265, 129356, 304488, 292328, 30119, 200513, 109884, 31581, 62448, 14642,
    205812, 143687, 341294, 18831, 267293, 397730, 20128, 389611, 124112, 242570, 22742, 176461,
    238182, 246095, 276246, 76994, 24063, 156337, 400318]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -1, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [7, 48103, 26593, 93933, 10077, 43791, 157822, 26881, 169474, 66910, 39290, 43877, 369016,
    79556, 271, 103112, 340525, 298996, 199579, 28110, 222013, 114916, 39321, 115514, 64656,
    45282, 29285, 12058, 266606, 12630, 46828, 62224, 62058, 95355, 11438, 208205, 37916, 68398,
    45988, 357768, 189677, 252806, 325770, 112701, 63369, 200254, 208910, 178269, 244265, 343419,
    292328, 30007, 36517, 84847, 31581, 138817, 103801, 153508, 14642, 31804, 132691, 416786,
    426539, 18831, 145087, 397730, 137966, 323191, 336024, 124112, 245064, 6794, 22742, 22823,
    238182, 192860, 76994, 60565, 284157]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -3, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [48103, 26593, 102995, 93933, 37538, 26642, 48450, 34414, 100649, 37600, 49508, 38787, 38765,
    123046, 34796, 38812, 10077, 125475, 10017, 37564, 43790, 42538, 124432, 94046, 66910, 68218,
    103077, 64485, 123056, 64464, 10465, 10435, 78982, 103112, 94257, 208123, 279, 175719, 10359,
    42635, 26964, 69950, 107811, 271, 115458, 293790, 27856, 331044, 64714, 69378, 269922, 303725,
    64526, 12251, 107044, 317090, 48144, 210878, 94700, 64634, 115514, 235406, 53834, 37977, 3741,
    11898, 241192, 205664, 103301, 64099, 11462, 34768, 39290, 375979, 63610, 64656, 44687,
    340525, 277857, 45861, 12216, 80637, 168449, 95664, 54021, 95079, 53967, 136322, 67007,
    150930, 282116, 12233, 28326, 95108, 12321, 11494, 11704, 12050, 164050, 35366, 82494, 136274,
    103498, 42729, 377868, 95481, 112550, 303700, 37916, 28433, 53774, 239781, 201057, 65017,
    116364, 261390, 139088, 136501, 142149, 239661, 40868, 130831, 83885, 178401, 74114, 44602,
    3698, 53845, 101203, 42650, 45282, 101092, 49723, 151037, 267666, 39563, 12258, 44825, 12630,
    189677, 236729, 197578, 236512, 384893, 113057, 2270, 239807, 82240, 4036, 350472, 299217,
    303185, 81570, 14288, 50610, 40788, 83145, 104985, 248283, 126153, 48575, 170371, 140794,
    107491, 29087, 147514, 36694, 103801, 140505, 241023, 288130, 153508, 144438, 30395, 31804,
    126369, 132691, 262237, 387144, 227881, 137685, 123495, 62064, 150946, 34848, 101590, 123224,
    103315, 116086, 223122, 112608, 136975, 54770, 241200, 252806, 2546, 292889, 177394, 208910,
    166275, 117441, 130470, 101925, 117458, 143183, 137059, 124688, 136803, 127860, 29961, 143910,
    124707, 163190, 82519, 96773, 130713, 228267, 299278, 16578, 137201, 73424, 244265, 129356,
    402658, 362078, 56325, 372542, 254708, 126220, 250365, 278002, 30007, 36517, 137311, 291025,
    137356, 84847, 243920, 316930, 15510, 273457, 44910, 73912, 144085, 429394, 194302, 85063,
    287460, 18042, 138817, 356818, 330376, 282128, 85810, 187528, 85314, 126348, 250721, 56175,
    144469, 186052, 31826, 63792, 109611, 137659, 84187, 131545, 237305, 56666, 426539, 431912,
    145087, 397730, 145464, 234200, 253068, 87088, 309549, 249673, 254058, 125331, 145811, 145881,
    118735, 87395, 344795, 336024, 209971, 126556, 245064, 207155, 220692, 354540, 120432, 76211,
    397143, 90022, 120713, 22978, 241632, 393415, 363348, 393211, 328683, 23433, 421414, 192860,
    246068, 215689, 375035, 23575, 33626, 174376, 60565, 365246, 404604, 246482, 125076, 24674,
    188000, 134415, 426487, 77787, 421364, 53300, 92172, 42164, 297985, 238700, 225941, 241864,
    247610, 326260, 138305, 324709, 254449, 277268, 373746, 269807, 317450, 366968, 149829,
    126911, 319262, 253520, 233346, 233367, 325129, 387284, 333682, 354951, 424994, 93834]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -3, 4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [26698, 157771, 108717, 43565, 48809, 34326, 34387, 94133, 69855, 109189, 298996, 43573, 199197,
    42616, 53425, 108276, 300185, 100789, 79324, 129717, 96142, 11452, 107003, 125530, 157943,
    100747, 54013, 126952, 54970, 115523, 80087, 53786, 80423, 104555, 94095, 94468, 79513, 43877,
    103190, 280770, 35835, 97306, 11412, 80447, 158157, 317550, 299138, 180313, 301611, 110087,
    83900, 186723, 267208, 199387, 103372, 95125, 321880, 79621, 158955, 243572, 124501, 39321,
    243142, 30795, 46780, 142934, 125734, 96668, 109804, 294782, 179497, 125285, 343419, 65509,
    243181, 38540, 132760, 285523, 137969, 133675, 146072, 66663, 380800, 397170, 232235, 384103,
    428664, 216518, 249425, 366869, 350158]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, -5, 8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [157771, 34348, 48809, 94133, 69855, 136234, 42616, 125530, 108276, 107003, 26895, 298996,
    27070, 100789, 53425, 139063, 125516, 94168, 104081, 107883, 129717, 575, 96142, 43877,
    107962, 80423, 115689, 79753, 82473, 205440, 48188, 70694, 97306, 28337, 35278, 54013, 79556,
    180313, 46828, 110087, 84219, 94095, 199387, 103190, 95447, 115610, 35835, 268100, 95658,
    11412, 158157, 243572, 124501, 11872, 45988, 11448, 38294, 242169, 84453, 143354, 83542,
    117765, 201259, 327219, 152939, 186723, 97206, 26907, 35082, 321880, 279581, 79621, 1758,
    158955, 64692, 39321, 299138, 30795, 136554, 2469, 303905, 327247, 321438, 142934, 103665,
    319454, 67431, 125734, 168439, 109804, 268619, 131740, 116924, 83483, 343419, 46488, 243181,
    53165, 144291, 403227, 132607, 230027, 97065, 117890, 30651, 206213, 285523, 191067, 274363,
    6559, 195565, 137969, 354813, 133675, 66663, 146223, 354687, 22823, 414357, 110929, 8611,
    241689, 397170, 232235, 276702, 121685, 174642, 350992, 235118, 359099, 265982, 388874]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, -7, 8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [26696, 43565, 48809, 34326, 34387, 34705, 298996, 69786, 157943, 100789, 26881, 79324, 11124,
    104555, 54013, 66375, 248863, 48178, 96138, 11452, 100747, 129717, 575, 27894, 369016, 79556,
    94468, 79513, 95447, 280770, 52677, 80423, 11438, 28709, 68398, 994, 317550, 45988, 39321,
    46828, 104924, 67463, 199387, 10518, 53786, 80447, 27820, 180313, 112701, 178954, 302538,
    236444, 343419, 65203, 402437, 97206, 97232, 103372, 35082, 95355, 28337, 63299, 28423,
    158955, 130279, 40669, 46284, 46293, 327247, 286926, 63369, 291553, 136600, 151383, 181315,
    109804, 389546, 243354, 164636, 292328, 65509, 46488, 72627, 372519, 83779, 31581, 18074,
    63676, 132760, 30651, 267208, 206213, 234142, 137952, 242528, 146072, 325900, 134054, 22823,
    238182, 8645, 241689, 76994, 69573, 59945, 297660, 238625, 377479, 216518, 265528, 359099,
    329457, 242774]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -5, 8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [26696, 136213, 69855, 69786, 298996, 44547, 136234, 241, 125530, 125516, 26895, 123102, 49268,
    441, 575, 311071, 107883, 129717, 49452, 11289, 369016, 54013, 66375, 94468, 193433, 27894,
    11438, 5311, 115689, 248863, 10518, 28337, 68398, 11872, 79556, 284633, 11452, 46828, 95447,
    115749, 95658, 63313, 80447, 35278, 158157, 994, 64692, 27820, 124501, 45988, 39321, 243689,
    286941, 112701, 38294, 242173, 130003, 108946, 67443, 236444, 143945, 83542, 402437, 327219,
    97206, 97232, 35082, 321880, 279581, 63299, 1714, 142798, 267849, 30795, 210965, 48324, 1925,
    55593, 46284, 327247, 286926, 142934, 63369, 62287, 261187, 187609, 243310, 151383, 291023,
    130667, 268619, 131740, 243354, 309015, 131850, 294782, 143354, 83483, 41004, 149228, 65509,
    46488, 72627, 53165, 132593, 230027, 97065, 30402, 117890, 30651, 206213, 137952, 303358,
    354813, 325900, 22823, 414357, 238182, 8611, 120856, 241689, 174401, 297660, 276702, 121685,
    396550, 359099, 265982, 337032]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -7, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [7, 103005, 48139, 26649, 34378, 10013, 43565, 127250, 157771, 37548, 26696, 161387, 94316,
    52698, 242099, 61563, 27157, 266328, 44725, 94367, 43718, 10443, 34959, 277819, 42682, 44639,
    34623, 226449, 10485, 69767, 161300, 38902, 64464, 175719, 10405, 260728, 79040, 34591, 44608,
    44591, 34915, 42934, 64526, 38937, 63589, 61648, 243529, 27458, 39290, 53662, 177300, 243583,
    112255, 169557, 249960, 210903, 208791, 150412, 94947, 310145, 37811, 293806, 27416, 136384,
    169474, 962, 376018, 11536, 140056, 142771, 112018, 27331, 199579, 128526, 49131, 932, 247837,
    824, 123084, 125538, 79505, 243545, 54010, 205611, 210878, 175755, 11148, 537, 37955, 311431,
    53535, 281614, 37736, 39184, 112519, 1089, 63285, 299019, 43913, 28245, 48916, 28533, 44761,
    53944, 35855, 44032, 27942, 115885, 38988, 35881, 34891, 29274, 35107, 35130, 44085, 28266,
    71044, 35866, 142807, 125787, 37981, 28423, 208205, 266546, 36033, 44792, 49998, 150798,
    44741, 158034, 101592, 70720, 70621, 199778, 27953, 28123, 64912, 39658, 72923, 217774, 52880,
    11066, 196151, 96171, 39889, 201553, 116068, 217748, 176856, 284814, 36220, 243972, 253907,
    84375, 243734, 107316, 294258, 14915, 82257, 217732, 61786, 188405, 64805, 136527, 44121,
    196470, 335545, 69416, 325770, 29514, 266945, 243699, 52950, 13708, 354740, 243718, 66432,
    240748, 12981, 82056, 243603, 62266, 242324, 241007, 62110, 162041, 285716, 351073, 254470,
    2366, 236421, 294120, 180516, 123285, 54812, 2532, 130162, 140237, 188431, 112651, 49180,
    193570, 71768, 36268, 101170, 243989, 54392, 294311, 198520, 2814, 40041, 83416, 83464,
    243875, 140759, 41013, 418605, 15250, 65203, 365435, 36528, 229716, 43242, 126009, 46988,
    152568, 55887, 85720, 44908, 151884, 369549, 123781, 187149, 123792, 14630, 178208, 140957,
    31728, 31747, 132579, 125436, 17479, 242922, 322248, 17540, 17553, 41279, 109063, 51194,
    178810, 127672, 171248, 250596, 115177, 85540, 16349, 5220, 130279, 13433, 200041, 127030,
    243621, 62155, 13577, 71143, 261316, 185815, 179453, 40009, 131573, 17842, 140651, 237111,
    169973, 340974, 130632, 181359, 290818, 360477, 195843, 302352, 115065, 268647, 84552, 179093,
    107397, 83284, 48549, 243846, 96791, 109576, 244265, 40234, 125903, 40849, 44275, 96858,
    195431, 138811, 170355, 244064, 292328, 187180, 284878, 162283, 137324, 30119, 41084, 49001,
    170906, 255820, 407828, 105653, 4667, 194241, 15539, 372519, 46501, 181491, 40353, 369582,
    48305, 131041, 295053, 3326, 17146, 55257, 169291, 200571, 152686, 144176, 56003, 148799,
    151990, 320123, 209342, 46585, 46600, 132376, 360530, 290833, 171037, 85318, 132632, 97097,
    267181, 40474, 97167, 29186, 30470, 152963, 3621, 55539, 132740, 338210, 50341, 178400, 5207,
    206839, 166478, 112875, 56262, 46152, 252806, 272461, 400919, 170742, 322740, 16476, 101964,
    186712, 393647, 137129, 116866, 115040, 53049, 244314, 113146, 137203, 128903, 105456, 299537,
    299294, 320670, 15225, 55018, 4200, 357837, 181471, 110191, 181027, 280510, 180748, 84955,
    55888, 294637, 164313, 209288, 189375, 164329, 83691, 167577, 137484, 96972, 162328, 244287,
    18074, 177424, 131188, 61969, 190274, 16084, 304989, 281086, 48591, 123462, 16268, 226725,
    97220, 97240, 421014, 373583, 316236, 137884, 144841, 387598, 177580, 126483, 404065, 244480,
    341298, 392280, 191003, 244517, 171590, 237371, 315806, 274081, 288532, 378926, 244559,
    244560, 282942, 56784, 86466, 353927, 230380, 431157, 244618, 244634]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [244643, 413048, 106067, 244675, 317920, 274268, 56928, 209822, 244707, 237514, 19152, 244771,
    86765, 244797, 57003, 351166, 379528, 32136, 137935, 6331, 237615, 114033, 67679, 263003,
    429009, 244876, 19546, 427102, 19604, 269738, 110555, 19714, 421467, 429981, 244901, 87247,
    124036, 400178, 227057, 357559, 87331, 124077, 213809, 138099, 390849, 245004, 118737, 305821,
    230718, 245034, 44934, 20310, 245068, 267407, 57653, 229143, 210027, 245072, 57681, 182754,
    332244, 210068, 245113, 20412, 309690, 172118, 245146, 355713, 167672, 178432, 74666, 128997,
    245158, 214117, 162428, 44428, 41634, 214205, 291731, 245178, 407122, 381031, 416046, 355837,
    20804, 179146, 306084, 129235, 245221, 372772, 415265, 164843, 44947, 323534, 379085, 323628,
    245248, 352669, 256678, 154062, 110665, 306234, 327890, 154124, 167788, 256713, 349220,
    258745, 228651, 119335, 154206, 245264, 245290, 245301, 388497, 340423, 129560, 372869,
    429446, 245366, 283399, 370862, 428710, 420510, 427124, 7453, 245439, 7480, 390638, 231342,
    172653, 37084, 172660, 340004, 315888, 183423, 387156, 251991, 176384, 245519, 395300, 166549,
    172801, 169012, 289136, 363117, 245599, 172900, 224827, 41792, 275462, 257094, 154672, 119837,
    416131, 119842, 245647, 165165, 343176, 245657, 421140, 245669, 235341, 177718, 120021,
    187909, 120118, 356762, 33278, 306743, 162611, 51557, 8126, 278467, 22515, 183926, 231815,
    391009, 432973, 427491, 188180, 109105, 89716, 128134, 155194, 44983, 283795, 385747, 186201,
    430492, 245811, 173580, 237993, 249133, 245833, 76365, 245840, 332932, 414386, 401527, 120730,
    23005, 176461, 238182, 238269, 184191, 59549, 128313, 241648, 99551, 173866, 343592, 289310,
    292704, 409137, 245941, 342146, 280878, 245990, 59628, 417650, 23349, 347515, 238429, 23442,
    246057, 48377, 174004, 246069, 246095, 246106, 45036, 59930, 168107, 246255, 343905, 345598,
    373201, 60227, 91140, 279471, 60290, 166683, 204104, 99766, 394982, 246342, 207760, 186861,
    373806, 24158, 47765, 340739, 121542, 42022, 176589, 174534, 184871, 69298, 186309, 24384,
    77205, 399998, 347764, 392429, 246444, 121729, 307870]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [43541, 93973, 37534, 195201, 43573, 48217, 100649, 111508, 301758, 34326, 243480, 34485, 38765,
    43609, 129, 269586, 100656, 103077, 107811, 49312, 34646, 247936, 148640, 66334, 139342,
    42512, 109189, 34677, 34751, 293751, 268002, 128533, 42764, 69364, 107007, 199368, 199387,
    34547, 69876, 79449, 69896, 104324, 303108, 94493, 277847, 78982, 193416, 70162, 277832,
    150360, 282333, 150317, 79993, 80015, 11782, 178913, 320564, 248822, 94120, 43791, 39279,
    208123, 180202, 270733, 103179, 53748, 104493, 293964, 199682, 94933, 310701, 300269, 175789,
    150801, 39525, 95664, 104099, 44781, 79834, 63616, 80132, 220126, 236336, 111555, 10416,
    35809, 35894, 39382, 97322, 112540, 281634, 11506, 39156, 319300, 260983, 38883, 35417, 79697,
    140318, 1761, 163896, 39621, 247967, 79855, 34801, 68479, 266849, 158205, 28110, 39545,
    140322, 71011, 222178, 40569, 243142, 29431, 104842, 125187, 53971, 161490, 11124, 35910,
    40538, 95557, 49655, 161361, 12261, 177386, 199805, 116123, 82825, 2546, 178089, 12810,
    272721, 116244, 44128, 179428, 55641, 268679, 64663, 80089, 42729, 35187, 254344, 12237,
    52906, 13509, 127729, 271495, 180490, 101152, 13743, 50438, 104870, 311543, 68664, 372194,
    46828, 350434, 169702, 166309, 164070, 14108, 17824, 168610, 196606, 164549, 279620, 273672,
    249775, 236670, 282688, 84734, 196205, 107475, 243898, 262093, 181061, 200513, 31516, 131202,
    218129, 144319, 177460, 164399, 17402, 255987, 228418, 129515, 40483, 17581, 85482, 248079,
    5149, 44358, 84300, 95003, 12307, 101537, 44048, 11045, 1714, 149927, 107277, 66422, 80906,
    46139, 29353, 29465, 169882, 3870, 314964, 46776, 177011, 312945, 195660, 54863, 159063,
    185777, 321281, 280404, 169192, 48961, 169677, 4030, 13066, 82159, 104905, 343390, 189165,
    112358, 179458, 127082, 129199, 16578, 341006, 65044, 84627, 233774, 116513, 153249, 255930,
    55053, 4413, 170876, 36556, 179544, 241377, 108063, 194226, 111615, 333745, 5522, 147806,
    142408, 84975, 167216, 14552, 168642, 168662, 255846, 187622, 212619, 170524, 294882, 309175,
    152811, 189931, 321451, 41205, 401985, 126334, 312161, 117155, 51107, 351021, 123817, 85336,
    149338, 123918, 73976, 85456, 117322, 201473, 249604, 152122, 84260, 334610, 165895, 74247,
    86301, 248665, 171571, 237232, 244466, 344307, 313220, 274042, 182065, 65833, 211186, 398733,
    247306, 413448, 422251, 309448, 139663, 285039, 114020, 38580, 108530, 355597, 133602, 87289,
    148824, 309617, 146072, 230730, 376385, 6709, 182700, 247408, 195614, 20466, 20485, 118969,
    153759, 214222, 224455, 415419, 128060, 182992, 341773, 154131, 389082, 410149, 191875,
    397486, 388543, 338709, 283487, 418855, 172858, 348434, 179168, 179002, 58929, 430273, 89215,
    249850, 385252, 249889, 243018, 90259, 155474, 392350, 259481, 349664, 166669, 91374, 402596,
    165921, 114688, 372178, 77294, 248518, 187394, 174713]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 3, 4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [45155, 93930, 78790, 34502, 106983, 260269, 10062, 103094, 199197, 10386, 46035, 94060, 66346,
    104124, 150374, 1118, 124500, 112101, 79087, 311037, 42856, 79253, 94560, 112377, 158955,
    115795, 100693, 205384, 169411, 27293, 298996, 107169, 150454, 170645, 100968, 186664, 147240,
    70663, 1365, 28561, 105251, 12038, 43814, 179066, 101114, 405458, 81015, 252827, 250057,
    116211, 200221, 233853, 159212, 74402, 110165, 46528, 64753, 30691, 29252, 299326, 199243,
    95225, 112303, 11524, 125652, 80470, 112205, 108784, 105292, 221440, 169808, 147362, 28895,
    46176, 95885, 177059, 16486, 164575, 348525, 15205, 317681, 311179, 185996, 163233, 113365,
    166376, 170979, 83665, 218392, 55273, 178202, 117859, 294692, 45594, 113530, 131485, 18611,
    432045, 177595, 263496, 341725, 354085, 172630, 166570, 99130, 259888, 173210, 328364, 339076,
    41907, 166732, 77229, 193305]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 7, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [34414, 93930, 34387, 34502, 166779, 94230, 260269, 199197, 103094, 27243, 46035, 66346, 124500,
    150454, 94060, 104124, 94560, 112377, 115795, 49475, 79087, 27293, 10849, 45773, 100693,
    128508, 109274, 260946, 28599, 185754, 125654, 63222, 170645, 10359, 61603, 186664, 147240,
    1365, 107903, 101114, 81636, 81015, 250057, 200221, 147643, 74402, 389554, 279437, 42949,
    64753, 299326, 279598, 112324, 115836, 11524, 105292, 247861, 201057, 46176, 64184, 164575,
    129356, 15201, 317681, 244055, 110165, 255946, 163241, 113365, 166376, 131107, 105754, 262168,
    211179, 432045, 240828, 344722, 326900, 263500, 248364, 119133, 88170, 354085, 166570, 192174,
    99130, 183754, 328364, 428756, 41907, 297684, 193305]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 5, 8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [93930, 26682, 78790, 34502, 9952, 43584, 45214, 106983, 260269, 78913, 10062, 103094, 10076,
    45186, 199197, 10386, 124500, 46035, 94060, 34533, 42715, 27783, 124526, 28599, 136381, 42856,
    10992, 260946, 1118, 266519, 44703, 34987, 298996, 107169, 311037, 79326, 11670, 158955,
    150689, 49475, 100795, 100968, 70663, 1415, 28561, 105251, 185754, 150454, 163730, 405458,
    81015, 170032, 46528, 17369, 74065, 27293, 10359, 42949, 626, 30691, 1365, 299326, 199243,
    95217, 112303, 112324, 12038, 28141, 80470, 108784, 221440, 169808, 38186, 147362, 250055,
    49685, 46176, 16486, 317681, 311179, 185996, 239883, 31465, 166376, 55216, 218392, 178202,
    171043, 294692, 260098, 131485, 177551, 18611, 240828, 177595, 316268, 182805, 402073, 245197,
    354085, 414177, 166570, 173024, 99130, 173210, 297684, 166732, 77229]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, 7, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [26682, 34387, 34502, 78913, 166779, 79143, 115795, 150454, 34476, 260946, 10359, 104124, 79326,
    42856, 247731, 49475, 136381, 630, 185754, 80306, 125654, 44703, 150689, 100795, 10849,
    109274, 115927, 11158, 28599, 266519, 39440, 34987, 45773, 26895, 93996, 298996, 61603, 42949,
    248563, 10992, 11670, 1365, 199243, 1490, 46693, 405458, 81015, 38186, 115959, 250055, 64184,
    233853, 185965, 74402, 55216, 110239, 66859, 74065, 244189, 44687, 1118, 95217, 12038, 28281,
    35145, 105292, 2329, 169808, 247861, 42998, 36156, 302517, 344056, 13898, 46176, 29707,
    208910, 50081, 226618, 16486, 72414, 153227, 129356, 15205, 311587, 229703, 110165, 273443,
    343870, 4445, 131107, 105754, 17369, 102282, 325258, 16169, 260098, 326537, 177551, 18611,
    262765, 220909, 256226, 240828, 262920, 316268, 326900, 6726, 182805, 362734, 245197, 119133,
    154074, 88170, 414177, 58092, 183297, 231654, 183748, 328364, 237967, 429822, 428756, 41907,
    193166, 297684, 249260]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, 5, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [48111, 43573, 34387, 48809, 100649, 48217, 34786, 100706, 37564, 166779, 34646, 42764, 148640,
    79143, 38959, 107811, 199197, 107035, 247936, 45346, 125497, 69896, 375, 26881, 78982, 43791,
    199387, 42512, 193416, 63616, 259571, 208123, 150317, 27894, 10359, 180202, 10992, 248822,
    370649, 310701, 64117, 247971, 93996, 69876, 80306, 45773, 128508, 68994, 248563, 111551,
    42949, 248863, 115434, 49475, 79363, 101580, 28110, 42729, 11124, 140318, 64184, 64768,
    260946, 169224, 49585, 243142, 405458, 53971, 70683, 35894, 161330, 11506, 95664, 193915,
    3804, 81015, 116123, 2493, 12957, 169192, 46818, 13066, 82159, 201057, 266849, 80089, 112550,
    11494, 71011, 39621, 28709, 28599, 185754, 105292, 293211, 247861, 12668, 36156, 48961, 3998,
    46841, 343390, 321373, 164575, 129356, 116513, 229703, 110165, 187801, 65509, 197649, 15491,
    243955, 243181, 118116, 299575, 14642, 149338, 40483, 244189, 129531, 35417, 28326, 44069,
    169593, 149927, 80714, 170693, 3809, 239628, 42998, 169882, 130387, 46780, 62163, 80778,
    248889, 255704, 242403, 81420, 179458, 137076, 31152, 242357, 239691, 143895, 124707, 102029,
    84586, 185965, 55736, 176139, 127627, 143317, 56325, 4141, 15201, 196205, 107475, 4413,
    248963, 343870, 4445, 346769, 313105, 108063, 194226, 241145, 5522, 200513, 181084, 131107,
    187622, 300559, 144198, 51073, 31581, 85178, 65667, 55360, 164399, 255985, 47132, 46662,
    16023, 84094, 50312, 228428, 67592, 236986, 47151, 164796, 194318, 117322, 17700, 17719, 5149,
    84260, 140576, 165895, 375385, 383537, 182065, 171641, 18842, 432749, 5886, 249017, 256226,
    247306, 368368, 249036, 365703, 405505, 242963, 6377, 206990, 344802, 62596, 142555, 249098,
    195614, 423694, 401173, 225195, 420936, 120597, 428756, 168055, 424401, 23037, 399113, 376758,
    184169, 386854, 286762, 276246, 76994, 349664, 193166, 339514, 297684, 249260, 156582, 177842,
    386244, 24492, 204388]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [43541, 34326, 93973, 37534, 64485, 66346, 46035, 43609, 129, 34751, 10225, 199368, 27243,
    139342, 80015, 79855, 104124, 79324, 109189, 94507, 104493, 147143, 11782, 157943, 456,
    186648, 104300, 94120, 268002, 53425, 66335, 79834, 63222, 293751, 79087, 148677, 35809,
    11020, 35042, 79713, 95506, 280970, 100693, 26787, 68479, 40530, 12237, 321880, 53748, 112324,
    281634, 236336, 163059, 81636, 200221, 14108, 147838, 17419, 17581, 95003, 35187, 158205,
    254344, 39382, 97322, 105251, 104099, 101114, 299334, 82825, 64984, 29465, 314964, 169677,
    101792, 279601, 169702, 104905, 2270, 279620, 279371, 248283, 348680, 268679, 40315, 179544,
    181057, 163241, 111615, 166376, 168642, 177973, 15600, 131202, 123817, 209691, 212109, 388286,
    248079, 212715, 118397, 344307, 398733, 139663, 248719, 202132, 108534, 355597, 305739, 87289,
    146072, 376385, 263500, 243018, 177765, 41907, 259481, 238389, 373243, 430114, 248518, 187394,
    91573, 193305]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 3, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [83, 34366, 34326, 10017, 100826, 93953, 48450, 48170, 111555, 64485, 66346, 139342, 64149,
    80015, 79851, 199480, 104300, 157943, 69971, 456, 293639, 45988, 53425, 109189, 66335, 79324,
    189109, 35042, 34768, 186648, 280970, 100693, 26787, 68479, 53834, 61815, 95506, 79834, 13537,
    268002, 235665, 79713, 123224, 127393, 12630, 314964, 101792, 43071, 35809, 64663, 49906,
    101073, 29285, 28550, 105251, 167021, 13445, 81636, 148746, 82825, 194008, 29465, 242001,
    299446, 279601, 222834, 2270, 279620, 248283, 268679, 40315, 144007, 247133, 137356, 179544,
    111611, 108091, 49023, 138832, 51117, 102282, 98284, 16015, 111692, 31897, 287007, 362520,
    139663, 47260, 209902, 360228, 249673, 213720, 146072, 197941, 419787, 22823, 243018, 173773,
    238389, 173908, 120885, 166689, 187394, 193303]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [34326, 10017, 78913, 26682, 34502, 10225, 111555, 37534, 129, 139342, 100795, 38867, 80015,
    79851, 199368, 10598, 79993, 34677, 79324, 189109, 94679, 11782, 34476, 104493, 82236, 34751,
    293751, 94120, 268002, 66334, 136262, 42856, 35809, 247731, 11020, 1761, 95506, 266519, 49464,
    189501, 63220, 103179, 11158, 39440, 247093, 14108, 64663, 158205, 79697, 115927, 129987,
    46693, 28550, 167021, 12261, 79834, 29353, 13509, 177386, 82825, 38186, 64984, 267707, 169677,
    166311, 112074, 13090, 15328, 73768, 74065, 248079, 125121, 95003, 35187, 11670, 39382, 1490,
    97322, 11045, 53748, 280365, 194008, 140075, 81767, 29465, 314964, 335560, 222834, 104905,
    29707, 208910, 82254, 14933, 50081, 279620, 346257, 249775, 236670, 311587, 282688, 84734,
    40315, 243898, 378434, 179544, 16933, 30080, 111615, 36588, 110239, 268450, 131202, 102282,
    212109, 325258, 17581, 260098, 326537, 274042, 398733, 139663, 355597, 133681, 87289, 331563,
    6709, 6726, 20466, 429822, 243018, 259481, 353185, 430114, 248518, 246452]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, 3, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [93933, 83, 69650, 26682, 10017, 100826, 48170, 10225, 34751, 48473, 37534, 129, 64485, 38867,
    64151, 69971, 293639, 857, 80015, 100815, 100795, 456, 94918, 94679, 94120, 104493, 27820,
    189501, 11801, 79324, 103179, 46693, 82236, 53427, 34476, 340525, 26787, 994, 79569, 243688,
    13541, 268002, 35823, 94507, 11670, 79697, 53834, 1269, 38105, 29285, 28550, 127393, 39321,
    267707, 335560, 164050, 13090, 62287, 236608, 212109, 125121, 1490, 129987, 61793, 280365,
    79834, 13509, 82825, 38186, 194008, 127718, 169677, 299446, 200189, 222834, 82240, 14933,
    50081, 142344, 131803, 346257, 236666, 270196, 247133, 179544, 110239, 143533, 268450, 187528,
    102282, 236963, 325258, 56220, 4962, 4987, 260098, 146025, 379019, 110929, 247495, 238389,
    173908, 334523, 155833, 247789, 418335, 47782, 373243]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, 1, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [37534, 195201, 26682, 34502, 34387, 43573, 166779, 10163, 34326, 301758, 78913, 45186, 34485,
    129, 42764, 26895, 34646, 45214, 34677, 49312, 38959, 216, 111820, 38867, 293751, 34751,
    199368, 199387, 34547, 42512, 298996, 69896, 100795, 34476, 268002, 10359, 69364, 66334, 302,
    79449, 38863, 630, 247731, 70162, 277832, 259221, 150317, 114828, 79851, 189501, 27283,
    277847, 11000, 53748, 11324, 319300, 42787, 44703, 300269, 150689, 180161, 39279, 10598,
    193416, 27890, 248822, 52900, 28141, 39440, 150454, 11782, 94120, 10416, 35809, 97322, 1415,
    104493, 220126, 49464, 199624, 136381, 180202, 42856, 39382, 39525, 11849, 293964, 104393,
    49475, 79326, 320564, 189109, 35894, 35910, 199243, 1490, 1118, 1761, 28599, 12261, 266519,
    175789, 34987, 27840, 35160, 40569, 163730, 42949, 34801, 103179, 11020, 158205, 49873,
    115927, 28671, 95217, 28106, 185754, 163714, 82236, 64663, 35417, 80089, 168449, 5300, 39859,
    28281, 49655, 161361, 27820, 12917, 46828, 136262, 101537, 79697, 282184, 44048, 150837,
    35234, 180324, 39545, 39621, 280365, 39156, 177386, 405458, 81015, 253880, 115959, 35503,
    127756, 320076, 127428, 116244, 201016, 55641, 101352, 64184, 151462, 14108, 41004, 118116,
    95003, 42729, 35187, 40538, 44683, 35082, 294039, 46693, 1470, 28709, 1714, 149927, 169808,
    351025, 38186, 195669, 29465, 267707, 314964, 127729, 312945, 250055, 12810, 197592, 2608,
    13743, 44128, 344056, 211090, 169677, 350434, 166309, 104905, 255638, 46176, 343390, 15020,
    247178, 185965, 279620, 341006, 16678, 170876, 239883, 16933, 170888, 5522, 55216, 15602,
    259771, 66859, 290103, 17369, 51107, 171086, 47075, 129515, 161620, 16169, 31884, 260098,
    74065, 85482, 194356, 11670, 11158, 71070, 11984, 11045, 40554, 12038, 104099, 66422, 1867,
    193922, 29353, 13509, 126968, 42998, 169882, 36156, 46776, 180490, 179383, 28610, 206355,
    67098, 13898, 169192, 48283, 44165, 255704, 112074, 82159, 2206, 189165, 29707, 208910,
    233853, 226618, 40172, 111885, 128889, 131677, 235015, 302337, 278116, 31252, 72414, 170032,
    153227, 286990, 84627, 15205, 311587, 282688, 159288, 73601, 255930, 250473, 15328, 43223,
    179544, 137395, 346769, 30080, 16951, 31356, 73768, 15430, 241377, 41146, 111611, 36603,
    335639, 31516, 14556, 168642, 300656, 143533, 82692, 170086, 14560, 15795, 171222, 177468,
    17402, 211179, 132657, 325258, 228418, 123918, 40483, 17581, 248079, 249604, 30681, 326537,
    177551, 274042, 18611, 65833, 211186, 262765, 398733, 247306, 240828, 405507, 262889, 148124,
    139663, 285039, 222444, 362653, 262920, 316268, 86965, 355597, 213554, 145731, 87289, 148824,
    402052, 20093, 309617, 326900, 430697, 376385, 6709, 6726, 247408, 195614, 20466, 383309,
    20704, 405884, 197307, 415419, 153941, 368717, 154074, 341773, 191818, 389082, 191875, 414177,
    58092, 382004, 323816, 47442, 372293, 327959, 428443, 339932, 418855, 330069, 166564, 248463,
    22067, 231618, 231654, 325109, 166148, 296871, 385382, 411505, 407305, 376700, 328364, 219384,
    420092, 76216, 428756, 392334, 184169, 259481, 393218, 289392, 23574, 174095, 349664, 33724,
    193166, 333205, 91374, 108213, 165921, 297684, 24346, 372178, 404578, 430114, 91541, 248518,
    77320, 156609]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, 3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [43541, 93973, 48217, 260269, 42560, 199405, 9952, 38765, 111508, 43584, 269586, 94060, 26809,
    247936, 403, 272235, 107811, 27208, 46035, 27783, 150801, 80015, 52830, 104324, 150360,
    282333, 42715, 124526, 79993, 79834, 43609, 10076, 43791, 107169, 100968, 94933, 303108,
    178040, 39299, 43686, 11506, 236336, 29431, 34533, 260946, 281634, 71011, 12064, 247967,
    382686, 130438, 311543, 68664, 107007, 38883, 1365, 45240, 140318, 299117, 112540, 95557,
    63616, 80132, 147362, 195660, 302517, 104870, 49685, 13984, 131693, 162159, 96919, 65231,
    273443, 31465, 200513, 17126, 321451, 401985, 126334, 171043, 16146, 44358, 84260, 84300,
    313220, 423164, 182700, 182805, 183297, 179002, 90259, 109121, 166669, 248477, 114688, 166732]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, 7, 8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [48111, 43541, 93908, 100649, 43584, 26809, 247936, 48217, 148640, 80015, 104324, 370649,
    208123, 79993, 43609, 107007, 139844, 64685, 107811, 79834, 80306, 29431, 78982, 1365, 150801,
    11506, 12064, 2546, 68664, 16154, 43791, 248563, 11692, 260946, 140318, 39407, 11093, 994,
    63616, 247967, 63220, 105292, 2314, 293211, 14933, 346257, 129356, 65044, 4141, 378434,
    273443, 282193, 4445, 131202, 126334, 102282, 212674, 248665, 315817, 6884, 90259, 109121,
    166669, 246452]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, 5, 8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [43541, 93908, 56, 199405, 42560, 96, 496, 9952, 27036, 79154, 43584, 26809, 26896, 43631,
    34630, 46035, 27783, 272235, 43791, 69919, 403, 150360, 282333, 104324, 193445, 104401, 10076,
    124526, 11107, 80306, 52830, 11801, 43609, 107169, 94933, 39299, 43686, 70718, 11910, 13984,
    34533, 27208, 1257, 39407, 1151, 71011, 130438, 38883, 298947, 1365, 150801, 1572, 299117,
    112540, 1791, 44781, 12064, 382686, 195369, 45471, 71598, 13768, 311543, 49685, 68664, 35347,
    50522, 65044, 96919, 3195, 273443, 282193, 31465, 261655, 321451, 401985, 126334, 416302,
    152991, 44358, 313220, 400982, 242548, 198970, 352709, 315349, 154318, 21555, 51593, 109121,
    166669, 248477, 403631, 166732]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, 7, 8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [48111, 93908, 10017, 48217, 48473, 56, 69650, 26809, 496, 26896, 10076, 370649, 125121, 79169,
    139844, 27783, 79154, 28218, 64685, 11107, 857, 80306, 11946, 11801, 247093, 43791, 272235,
    104243, 248563, 45240, 260946, 39407, 11506, 12064, 63220, 2546, 13984, 1365, 70718, 1791,
    167021, 11101, 12090, 994, 112053, 107277, 223122, 194008, 127719, 180577, 35347, 14933,
    17980, 3195, 378434, 16810, 4445, 261655, 152556, 55360, 102282, 316720, 407004, 295649, 6884,
    378386, 318519, 90259, 109121, 412225, 24476]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, 5, 8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [48111, 93908, 69650, 56, 37534, 34387, 48217, 10017, 26682, 34502, 48473, 166779, 129, 34751,
    272235, 34646, 26881, 216, 45214, 125121, 38959, 38867, 79143, 94184, 69896, 199387, 139844,
    61632, 94120, 100795, 103179, 11020, 370649, 857, 189501, 45773, 10598, 94918, 248863, 248563,
    63616, 266519, 11324, 43791, 994, 104493, 11801, 10359, 298996, 64685, 79890, 80306, 63220,
    340525, 35823, 39156, 27820, 11782, 79569, 158205, 112053, 260946, 115927, 28657, 49585,
    49475, 82236, 79697, 39382, 61741, 12090, 70887, 35910, 1490, 28326, 11158, 279598, 29285,
    46693, 1791, 11506, 185754, 161361, 193915, 46730, 169677, 46828, 46841, 151136, 62287, 29707,
    64184, 136322, 35894, 11670, 35082, 294039, 147223, 28110, 61793, 161330, 28550, 1214, 39621,
    1714, 243688, 149927, 5322, 293211, 405458, 81015, 169882, 267707, 81117, 255704, 4005,
    247093, 112074, 13058, 2206, 189165, 13090, 242403, 14108, 346257, 66556, 170888, 130972,
    243181, 118116, 47075, 237184, 171088, 228418, 16169, 74065, 212715, 101537, 150837, 35238,
    167021, 280365, 11093, 107277, 105300, 193922, 223122, 38186, 194008, 3809, 42998, 130387,
    36156, 62173, 180577, 55641, 14933, 50081, 130553, 268587, 273318, 128889, 247193, 239691,
    163449, 124707, 142344, 117638, 131803, 233759, 185965, 55736, 129356, 15205, 311587, 4148,
    65452, 351920, 41004, 243898, 378434, 164265, 41064, 16911, 15311, 179544, 346769, 16933,
    30080, 197649, 267073, 36603, 15872, 55360, 102282, 261826, 14642, 325258, 50312, 47151,
    40483, 161620, 260098, 113521, 260632, 111620, 313136, 316720, 326537, 247295, 337672, 56965,
    405505, 262889, 87289, 149905, 20110, 207118, 331563, 6709, 6726, 389503, 6884, 378386,
    399074, 360820, 318519, 343577, 328614, 336360, 428756, 109121, 107669, 247495, 23215, 412225,
    393218, 345446, 155833, 76994, 174095, 193166, 24410, 24476, 246452]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, 1, 4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [43573, 34326, 45186, 48809, 107035, 100649, 125497, 27894, 78982, 496, 34677, 148640, 247731,
    199368, 79154, 247936, 150317, 42512, 42764, 66334, 193416, 180202, 42856, 248822, 53748, 574,
    95003, 140318, 1761, 49464, 177386, 93996, 115434, 64663, 97322, 70718, 11849, 253880, 314964,
    166309, 229703, 189109, 39525, 1415, 129987, 39545, 11045, 28709, 12261, 247967, 1867, 29353,
    247861, 64984, 195669, 82159, 360462, 343390, 151462, 102029, 4141, 196205, 255930, 110165,
    65509, 4445, 15491, 241145, 243955, 111611, 5522, 171086, 129515, 85486, 248079, 43333,
    249604, 133129, 18611, 398733, 120571, 90259, 184169, 259481, 353185, 349664, 156325, 108213,
    165925, 430114, 340391]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, 3, 8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [93933, 83, 48170, 48809, 34348, 293790, 100649, 64485, 107035, 78982, 79154, 27894, 100815,
    53427, 26787, 180202, 11107, 208123, 248822, 49906, 140318, 39321, 177386, 321373, 64151,
    115434, 53971, 1269, 101580, 247861, 164050, 164575, 229703, 299575, 170587, 93996, 64591,
    53845, 129987, 169224, 205895, 64984, 55593, 147369, 247165, 82159, 343390, 280928, 236608,
    143905, 102029, 176139, 83390, 48637, 65043, 190125, 97889, 236864, 247133, 65509, 125952,
    261655, 241145, 243955, 170992, 55440, 56220, 30564, 350939, 133129, 256226, 383101, 251149,
    207127, 142555, 120571, 90259, 184169, 349664, 247789, 373243]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, 1, 8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [9993, 27055, 34326, 45186, 285431, 121, 34677, 26809, 496, 27890, 247731, 277847, 27739, 26787,
    42512, 150317, 11107, 79154, 66334, 193367, 518, 94342, 199243, 49464, 35443, 27283, 64663,
    53971, 95003, 294017, 1269, 97322, 70718, 52900, 11849, 247165, 13984, 54433, 16678, 189109,
    64591, 39525, 34848, 1415, 44048, 95217, 299117, 39545, 11045, 10953, 28709, 12261, 11946,
    1861, 29353, 64984, 46284, 253880, 54403, 343390, 151462, 236608, 17980, 311159, 255930,
    16810, 4445, 317709, 261655, 241145, 111611, 147838, 153522, 50389, 43333, 249604, 18611,
    407004, 295649, 20093, 365867, 184169, 353185, 276187, 23574, 349664, 291275, 165925, 24271]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, 3, 8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [26656, 9993, 93933, 48170, 83, 70, 27055, 34348, 189, 48809, 64485, 27180, 285431, 27739, 121,
    496, 277847, 53427, 26787, 193367, 49464, 518, 66334, 27894, 63991, 49906, 208123, 64151,
    248822, 70718, 53919, 11849, 55593, 247165, 229703, 170587, 53971, 294017, 1269, 53845, 37887,
    34848, 1415, 299117, 53807, 11045, 10953, 11535, 52900, 12261, 39321, 11946, 1861, 205895,
    64984, 13984, 54433, 153227, 83390, 48637, 65043, 317709, 261655, 56128, 153522, 54704, 30458,
    350939, 251149, 8549, 59676, 353185, 291275, 373243, 24271]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, 1, 8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [48111, 102995, 48137, 93933, 48809, 48217, 48450, 83, 48170, 37548, 26696, 125475, 160728,
    34786, 34747, 109171, 37564, 10017, 180161, 391, 293790, 79010, 79143, 293639, 44555, 107811,
    64151, 100815, 103073, 64485, 161300, 115390, 64464, 26881, 43791, 93996, 100756, 10359,
    94468, 48231, 208123, 78982, 69998, 125121, 340525, 228036, 222301, 236362, 169474, 27894,
    112184, 248832, 94679, 229047, 312113, 39596, 46063, 80063, 375979, 37868, 10518, 115595,
    45861, 79556, 39290, 64714, 11898, 45988, 157932, 49131, 129866, 175755, 248563, 236374,
    63616, 142771, 64025, 27820, 94184, 42949, 63610, 222013, 994, 27331, 248822, 10755, 123224,
    45773, 248863, 103179, 103372, 136310, 39108, 95447, 44815, 53971, 29285, 61793, 53936, 95329,
    167021, 196013, 127393, 12216, 101609, 48924, 80439, 303700, 68398, 136322, 34848, 95355,
    49906, 12321, 54067, 161330, 158141, 53967, 64755, 12233, 44687, 48610, 42729, 377868, 53834,
    53845, 28326, 29252, 129961, 44602, 44661, 61786, 43948, 28550, 49585, 217732, 150946, 129987,
    54915, 35366, 45282, 320580, 193915, 236421, 138778, 62224, 236591, 14933, 14067, 236597,
    236608, 14159, 247694, 139088, 116747, 142294, 136600, 236444, 14288, 158034, 64912, 205895,
    405458, 54752, 140123, 189572, 194008, 13537, 36156, 112701, 46828, 164050, 337857, 128801,
    321373, 30919, 164158, 71982, 248912, 50126, 222264, 130498, 29883, 101925, 35238, 68509,
    2461, 38186, 3809, 61871, 130150, 46284, 46780, 261576, 236512, 236538, 63369, 201057, 267004,
    267008, 151365, 169742, 35600, 30950, 82257, 82394, 288280, 140140, 116408, 103735, 65347,
    176139, 105007, 346257, 244265, 236666, 65436, 66556, 65192, 151720, 14476, 179527, 137356,
    179544, 15389, 4667, 243955, 62320, 168626, 118116, 56121, 170992, 236948, 237184, 132621,
    137552, 17477, 56175, 97095, 206818, 30402, 62492, 186052, 31864, 17567, 4962, 252972, 256020,
    200683, 47179, 322862, 30564, 107561, 350481, 16329, 5273, 194356, 142217, 62173, 247165,
    113057, 67395, 223598, 300429, 107935, 44221, 36335, 38399, 123360, 317838, 236755, 40790,
    130667, 242359, 136803, 236790, 127860, 124707, 127281, 82533, 117638, 179093, 181371, 195317,
    104985, 212486, 16578, 185965, 279620, 129356, 127627, 128691, 84667, 143970, 55813, 170351,
    372542, 48575, 163569, 41004, 418605, 110167, 218306, 194193, 65203, 186008, 236864, 65509,
    137311, 381019, 317709, 273154, 30143, 250392, 143414, 261640, 236891, 84936, 170461, 186932,
    110239, 115148, 48305, 167217, 300656, 137484, 282583, 55994, 66617, 221115, 98145, 18058,
    138817, 36694, 36723, 61983, 85153, 56100, 96031, 175983, 310278, 252915, 273694, 102282,
    205771, 255985, 62448, 123433, 14642, 16023, 273259, 237226, 84094, 56220, 41277, 85486,
    137669, 5113, 5645, 51244, 150124, 295018, 65289, 377886, 101836, 43132, 159191, 237109,
    179458, 220532, 31152, 130632, 177080, 378845, 116884, 83145, 142344, 236803, 97789, 291661,
    137180, 228279, 137203, 123749, 110150, 237126, 65132, 190125, 96866, 376095, 159332, 310251,
    105030, 30055, 3223, 237145, 48938, 262132, 15581, 162290, 140866, 83691, 4839, 143533,
    108460, 82728, 194302, 137519, 18040, 309184, 143585, 55360, 177468, 187528, 209358, 166455,
    46662, 63792, 31897, 38074, 133057, 86231, 144818, 118268, 171525, 242468, 287686, 315770,
    315782, 400968, 218686, 237305, 409460, 133129, 302183, 213149, 237369, 315806, 18831, 404114,
    237465, 355474, 237491, 335874, 201800, 221661, 182209, 365703, 251149, 415072]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [237514, 244721, 376265, 237546, 237555, 171721, 407693, 262932, 262954, 237632, 145464, 355597,
    145561, 171835, 230573, 19464, 209902, 6626, 237695, 394501, 237696, 110555, 249675, 138021,
    237737, 344664, 237766, 416286, 274545, 114180, 394399, 237786, 149905, 381812, 146025,
    208590, 20110, 202574, 221737, 44934, 62598, 142555, 57633, 394318, 182692, 213966, 133959,
    251514, 371891, 325900, 373998, 146261, 87670, 202709, 274743, 241563, 283264, 237862, 330546,
    405344, 22730, 378386, 283795, 22823, 237971, 238005, 302216, 309926, 238028, 238060, 41879,
    90055, 238067, 238085, 264342, 414935, 428756, 178634, 257364, 238134, 238175, 176451, 238182,
    107669, 238192, 238243, 120830, 342081, 409582, 264472, 370968, 372327, 340733, 238358,
    192648, 238389, 393211, 416634, 173908, 45692, 276136, 59652, 238406, 65979, 417650, 23332,
    345417, 23433, 231947, 280611, 47636, 238460, 221803, 37227, 243057, 430024, 76994, 353298,
    334539, 60144, 111040, 297464, 247789, 178682, 365198, 174378, 307491, 291985, 102879, 276628,
    184773, 349730, 373806, 400318, 397768, 91335, 339493, 259509, 373243, 350984, 24245, 257673,
    353382, 412361, 248511, 232507, 246405, 423587, 44537, 91633, 184983, 24586, 271216, 91729,
    254229, 234624, 125076, 138937, 24784, 431392, 421364, 342615, 329888, 238639, 53300, 377479,
    375139, 238655, 42164, 363510, 345669, 382402, 280241, 297985, 412430, 238687, 238700, 416720,
    325437, 424525, 289773, 25094, 363582, 238778, 254872, 241864, 225986, 299940, 238844, 146569,
    92550, 49062, 400840, 60896, 122249, 42377, 62848, 359031, 25500, 216862, 308287, 111142,
    204702, 238998, 359099, 135200, 286610, 239008, 239027, 92881, 111792, 239045, 239062, 239081,
    25707, 319065, 135359, 239094, 62906, 298386, 317450, 138969, 265867, 138501, 138524, 382866,
    141762, 334164, 320017, 414673, 335134, 366968, 157416, 298507, 387041, 239222, 239247,
    359557, 356811, 330990, 351488, 135641, 34171, 63007, 277611, 329457, 239321, 279121, 319262,
    93518, 100450, 334881, 205094, 247021, 226345, 234940, 239392, 108260, 127242, 124395, 185639,
    239497, 26448, 239507, 354951, 205316, 373534, 330174]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [7, 93953, 166779, 43565, 38765, 10013, 52698, 100826, 266328, 34387, 157822, 315976, 69860,
    139303, 44639, 277819, 125497, 69971, 70212, 104090, 199197, 27180, 66335, 10405, 64526,
    175719, 26787, 106964, 94700, 104555, 932, 34915, 66361, 53662, 34591, 103133, 210878, 724,
    115458, 266539, 39321, 199553, 260728, 34768, 39418, 537, 456, 199579, 115434, 157943, 68994,
    311431, 79505, 811, 94507, 11494, 169224, 112550, 208205, 95664, 105292, 44741, 101580,
    293892, 185754, 2270, 62266, 64170, 11124, 29274, 299019, 11438, 71011, 123285, 140599, 54770,
    29465, 239628, 69418, 127769, 55656, 82179, 62287, 14915, 70683, 254495, 1265, 79713, 260946,
    140318, 28110, 104597, 71037, 44121, 12630, 149141, 127718, 81117, 82056, 384872, 291553,
    242403, 64184, 164575, 125889, 126197, 229703, 292328, 365419, 365435, 187801, 36528, 209237,
    194241, 243181, 47097, 230027, 40474, 302546, 287007, 80365, 101073, 105251, 272173, 49998,
    126968, 293211, 81757, 66412, 169192, 54366, 63346, 243989, 40011, 54392, 299419, 222834,
    64993, 115026, 43071, 189349, 248265, 218279, 188462, 181662, 239691, 118024, 107449, 248283,
    124741, 179497, 165996, 170355, 73601, 243875, 117697, 144007, 40346, 247133, 239717, 180682,
    181014, 170441, 5477, 17013, 250489, 198251, 4729, 55257, 143458, 131107, 315039, 200571,
    148785, 18074, 138832, 131188, 110281, 117840, 29135, 40420, 240768, 241023, 226530, 62472,
    288338, 111692, 55431, 271672, 113478, 281086, 97167, 30470, 63676, 3621, 132760, 17735,
    193858, 30683, 97220, 341294, 230205, 86462, 251045, 56784, 285023, 432749, 145065, 5886,
    244618, 430098, 218833, 86956, 145603, 19776, 57290, 213720, 242528, 320888, 57438, 344802,
    20128, 57558, 67732, 22742, 173677, 399113, 420554, 429117, 8645, 243277, 242629, 334523,
    240901, 192856, 246095, 8954, 59746, 249188, 276246, 278605, 66006, 297446, 347681, 225474,
    24144, 340739, 339514]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [157771, 34326, 34366, 44725, 100706, 43573, 34378, 127250, 10299, 226449, 199410, 94006, 34945,
    45923, 150551, 199480, 104300, 107035, 111551, 128508, 34623, 11536, 100789, 10465, 375,
    235665, 186648, 108378, 69876, 79324, 79810, 178913, 199387, 68479, 242858, 61815, 266546,
    150594, 12981, 69786, 189109, 11148, 28533, 28709, 149927, 29492, 248208, 343390, 63989,
    129531, 150798, 43913, 1089, 35130, 44069, 53759, 243142, 269646, 242021, 80778, 360413,
    240748, 12957, 189237, 375666, 166993, 82240, 218231, 137076, 84515, 105427, 244064, 107475,
    140783, 30003, 108063, 241145, 85720, 44908, 299575, 304989, 67592, 110360, 143687, 338210,
    124809, 404065, 244480, 213273, 209793, 397730, 67679, 145635, 254058, 150207, 197941, 108160,
    128134, 385757, 389656, 76327, 243052, 166689, 412316, 24492]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [26593, 34366, 97, 70, 226449, 199410, 53419, 10077, 48821, 242103, 169429, 64044, 38787, 94006,
    45927, 150551, 186648, 331592, 10465, 79363, 798, 103151, 11801, 111551, 128508, 199484,
    79324, 100789, 69786, 34476, 375, 317550, 150594, 129703, 271, 79240, 63989, 94769, 242858,
    108378, 28709, 79810, 178913, 199387, 103498, 103280, 64656, 80380, 61815, 12058, 37977, 1051,
    114916, 357768, 81065, 82240, 239929, 43318, 241427, 129531, 80571, 63299, 10953, 39563,
    37916, 266606, 12258, 139362, 243142, 189677, 55593, 242021, 286926, 29492, 360413, 12957,
    48284, 248208, 200254, 186401, 126100, 389546, 105427, 164636, 244064, 107475, 170371, 140783,
    153309, 30007, 36517, 144060, 44908, 40403, 200615, 144438, 55507, 16169, 144525, 62058,
    428749, 404065, 320257, 230299, 397730, 398302, 254058, 358017, 150205, 133690, 138099,
    237993, 370912, 387870, 76327, 392311, 241689, 328683, 59945, 289628, 382373, 412316, 284157,
    307811]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [26649, 157771, 26682, 69650, 44725, 100706, 127250, 169429, 242103, 63117, 70, 48821, 226449,
    161323, 34959, 107035, 34623, 189501, 150551, 69767, 53427, 128508, 79454, 243583, 34476, 857,
    104493, 824, 11801, 37955, 186648, 28657, 243688, 94120, 100795, 199387, 38937, 112261, 54010,
    12981, 82236, 69786, 79363, 63991, 150798, 28533, 1089, 1214, 266546, 39617, 61765, 280365,
    310701, 116068, 46730, 81015, 311084, 325770, 61875, 16169, 63589, 38105, 63285, 28123, 12090,
    150594, 81636, 39889, 13509, 55593, 269646, 80778, 147369, 360413, 101170, 240748, 3998,
    50081, 226618, 137129, 268647, 41013, 15250, 132080, 241145, 44908, 180748, 46547, 132632,
    242922, 236963, 325258, 4987, 260098, 16268, 338210, 404065, 244480, 197839, 383101, 242963,
    106133, 138099, 207118, 251431, 245113, 91219, 176589]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [34366, 44725, 10117, 69650, 260654, 169429, 10299, 70, 48821, 94006, 53427, 161323, 45923,
    150551, 64044, 308862, 166013, 241, 235665, 186648, 243583, 798, 94120, 11801, 243688, 242103,
    69786, 34476, 271, 374, 79240, 312158, 178763, 63989, 402508, 242858, 64901, 53708, 857,
    317536, 185743, 37955, 63214, 311060, 357768, 303665, 150798, 43913, 97313, 28657, 28123,
    53759, 10953, 61765, 53919, 150594, 46730, 136975, 200850, 55593, 360413, 101170, 61875,
    48284, 108930, 169933, 50081, 161980, 126292, 200615, 244149, 63589, 64656, 38105, 28337,
    63299, 1214, 39563, 266606, 12090, 12258, 138739, 66422, 81638, 39889, 13509, 189677, 311084,
    80778, 240748, 12957, 29647, 35571, 248208, 226618, 268647, 241062, 105427, 55778, 226650,
    72475, 273412, 244064, 41013, 317783, 15254, 30007, 4424, 113268, 267073, 44908, 239929,
    325258, 16169, 260098, 338210, 62058, 428749, 19125, 239990, 397730, 398302, 240528, 133690,
    237993, 76327, 328626, 59613, 59945, 33626, 106641, 165438, 9571, 430117, 284157]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [26593, 97, 70, 63061, 93953, 10013, 38765, 124432, 10102, 34366, 38812, 34705, 100649, 10077,
    48821, 68218, 26964, 10481, 277819, 128564, 157822, 70212, 69860, 374, 94006, 106964, 10465,
    241, 242103, 69786, 271, 315976, 100833, 37600, 279, 64044, 26787, 100731, 34768, 94925,
    27180, 126928, 575, 193433, 109312, 64526, 66361, 94700, 127388, 37692, 64634, 53561, 798,
    150551, 166013, 100693, 27856, 210878, 34476, 175719, 66375, 34915, 37955, 115458, 10537,
    64656, 11801, 49144, 136362, 52625, 39321, 129849, 284633, 11124, 101001, 80571, 95557, 28433,
    114916, 150594, 932, 39248, 11462, 298996, 10299, 63989, 103498, 64170, 11704, 11438, 266606,
    12258, 11872, 64080, 235151, 42635, 12124, 1265, 112550, 64901, 272173, 61765, 140039, 45927,
    45829, 12186, 70683, 35082, 279581, 11494, 61815, 10953, 104597, 303725, 2270, 127567, 72082,
    179227, 150801, 48597, 97313, 37887, 95658, 299019, 95664, 12058, 39886, 286941, 360413,
    178954, 108930, 65017, 82179, 136464, 282116, 239584, 124965, 158685, 50610, 140783, 3698,
    53759, 208205, 71037, 39563, 37977, 37916, 357768, 195374, 136961, 197578, 117388, 286926,
    3882, 69416, 239781, 50081, 261390, 40735, 243310, 152199, 13332, 101919, 117458, 72360,
    107449, 241062, 248283, 118041, 55778, 273412, 126220, 244064, 317783, 15254, 36517, 239717,
    132102, 268689, 147514, 338276, 110281, 30334, 290232, 200615, 85314, 62474, 140515, 230027,
    239929, 3627, 17735, 364114, 241445, 62058, 97232, 112903, 42650, 28337, 101092, 49723, 63299,
    54021, 266686, 44825, 12630, 189677, 140599, 54770, 2469, 241200, 1925, 149141, 55593, 239628,
    142934, 12957, 63346, 54396, 248208, 64854, 381619, 177394, 43071, 29721, 208910, 169933,
    54503, 40127, 292507, 142149, 138760, 130586, 131603, 152232, 95955, 143183, 181315, 137059,
    181662, 31214, 102012, 131766, 107396, 83223, 389546, 299278, 143260, 147701, 402658, 105449,
    131920, 83483, 241270, 126197, 83558, 54613, 144007, 402437, 30007, 40346, 180682, 250489,
    44908, 73912, 369560, 110215, 17146, 98130, 18074, 330368, 98234, 117840, 29135, 170530,
    31711, 153508, 144389, 226530, 97046, 250556, 218156, 302546, 144525, 131545, 228113, 107573,
    97206, 206213, 124811, 97291, 428749, 5718, 393562, 344347, 397730, 398302, 254058, 213638,
    354813, 299610, 202484, 63861, 65936, 66662, 356729, 67732, 76154, 237993, 387866, 241584,
    76327, 314071, 120560, 283949, 241632, 328626, 8645, 302233, 363348, 241675, 238378, 45021,
    328683, 241724, 59746, 207532, 59811, 241818, 59945, 66006, 23921, 33626, 106641, 207768,
    264852, 193138, 382373, 60565, 412316, 284157, 404604, 24674, 232602, 134415, 426487, 384754,
    257857, 302875, 398459, 25177, 326260, 345799, 326481, 52230, 416191, 416803, 308392, 269527,
    386406, 366925, 242720, 149829, 233346, 241925, 93621, 185559, 426290, 384548]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [78790, 26642, 166779, 260654, 34387, 66910, 239545, 125497, 63166, 38787, 53419, 199410,
    205664, 52606, 103112, 331044, 331592, 80637, 811, 180267, 129703, 441, 52677, 178913, 537,
    456, 280770, 254495, 260946, 185754, 317550, 360398, 242145, 100747, 34591, 94524, 115916,
    63313, 139362, 95079, 81065, 62287, 82240, 239661, 147738, 140794, 83779, 103801, 79505,
    103280, 268216, 104528, 11030, 125781, 39638, 105292, 123285, 48324, 291553, 64184, 239676,
    229682, 239691, 325295, 125889, 248229, 124741, 229703, 292328, 153309, 334466, 291025,
    144060, 132691, 56784, 230299, 150205, 20128, 120713, 76920, 289628, 193280, 9914, 246482,
    249318, 379313, 391074, 241993, 146712, 337032, 240338, 333682]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [9963, 26642, 34414, 260654, 63183, 239545, 63094, 63166, 125497, 136234, 53419, 103112, 199410,
    331592, 235406, 1158, 205664, 94257, 129703, 331044, 94857, 402508, 277857, 101203, 80637,
    180267, 125516, 178913, 107883, 129717, 441, 10416, 52606, 242145, 49452, 94524, 129531,
    115749, 12302, 67007, 115916, 63313, 139362, 317090, 142798, 81065, 62266, 62287, 348619,
    67443, 239661, 152308, 125889, 140794, 300696, 132329, 108359, 104528, 27533, 80603, 70720,
    125781, 39638, 28723, 64692, 360384, 115689, 53774, 2409, 48324, 200186, 288180, 64184,
    360436, 327303, 111885, 131740, 196619, 130741, 65411, 248229, 124741, 229703, 131977, 153301,
    291025, 144060, 212344, 144267, 242462, 140505, 117890, 31826, 31840, 109611, 74114, 230299,
    87088, 150205, 383688, 145881, 240067, 120713, 173787, 289628, 246482, 379313, 227641, 188046,
    337032, 326626, 387284, 333682]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [69650, 166779, 260654, 10117, 34387, 44639, 180267, 52606, 94120, 185754, 34591, 186646,
    331592, 178763, 402508, 811, 617, 163054, 260946, 360398, 39418, 351559, 53925, 53427, 280770,
    52677, 254495, 63214, 53919, 311060, 185743, 46019, 537, 10407, 100747, 260728, 10416, 724,
    199579, 79505, 28657, 1214, 63313, 12090, 28723, 105292, 101170, 62266, 62287, 239647, 239663,
    109811, 268647, 355316, 140794, 55257, 132329, 47097, 244149, 12302, 1389, 1158, 27525, 28423,
    221069, 138739, 66422, 13509, 48324, 54366, 82056, 291553, 64184, 303165, 360436, 13196,
    389010, 304289, 229682, 239691, 164575, 125889, 124741, 72475, 50915, 292328, 181014, 170441,
    85707, 284902, 268450, 242462, 212109, 325258, 260098, 338210, 327085, 56784, 230299, 239990,
    234183, 320888, 20128, 57558, 283896, 120588, 173787, 59613, 8759, 8954, 76920, 207561,
    378521, 349681, 165438, 193280, 240229, 353480, 391074, 308082, 241993, 240565, 176713, 34070,
    337032, 240336, 78622]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [26642, 69650, 34414, 260654, 45156, 94132, 518, 63183, 239545, 10117, 63094, 63166, 43608, 314,
    136234, 125497, 205664, 53419, 49233, 103112, 579, 495, 79686, 254495, 724, 617, 402508, 1158,
    185754, 185743, 46019, 351559, 129717, 10416, 186646, 94857, 101203, 1214, 811, 53925, 53427,
    49452, 129531, 115749, 260946, 53807, 67007, 37930, 52606, 62266, 62287, 152308, 102180,
    244149, 327085, 441, 34591, 79505, 163050, 103280, 108359, 12302, 129929, 27525, 80603, 63313,
    39638, 28723, 64692, 53774, 48324, 101170, 200186, 288180, 360436, 299217, 239663, 131740,
    355316, 65411, 248229, 383533, 144060, 212344, 113331, 242462, 140505, 325258, 31840, 63499,
    74114, 383688, 145881, 20128, 240067, 283896, 173787, 8759, 76920, 349681, 246482, 240229,
    379313, 176713, 138989, 326626, 266180, 333682]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [7, 26656, 26682, 34348, 70, 166779, 10013, 44725, 69650, 260654, 63117, 34387, 48821, 242103,
    27299, 157822, 10405, 129692, 518, 63589, 139303, 161323, 44639, 123084, 27180, 26787, 27184,
    900, 53427, 34476, 37955, 103133, 79240, 857, 189501, 537, 311431, 199579, 79454, 308862,
    185743, 932, 45272, 175719, 104493, 54010, 11801, 10416, 34591, 10313, 317536, 11946, 39418,
    38937, 63991, 798, 112261, 11872, 824, 10953, 228049, 44741, 46693, 185754, 53919, 811,
    243688, 1490, 1433, 61765, 266606, 70887, 64170, 260946, 48597, 1089, 28657, 11030, 1791,
    39886, 63214, 12090, 49998, 138739, 105292, 81015, 240484, 55593, 69416, 81117, 13090, 14915,
    150798, 11670, 1269, 42650, 29274, 63285, 1151, 52879, 11494, 28266, 11438, 1214, 222178,
    357768, 44829, 46730, 293211, 200850, 54778, 54798, 303665, 66412, 180577, 61875, 63346,
    46841, 62266, 242403, 62287, 82236, 43071, 346178, 83416, 41013, 187801, 36528, 190168, 68732,
    40403, 244149, 62474, 212109, 170587, 250596, 111620, 43913, 1585, 38105, 123185, 62110,
    54021, 39889, 13509, 286941, 101170, 240748, 54366, 243989, 40009, 4005, 299419, 82056, 29721,
    280928, 35626, 167306, 109576, 48637, 55778, 226650, 250660, 124737, 72475, 4180, 113176,
    165996, 292328, 65523, 16933, 209237, 5477, 113268, 267073, 66588, 261655, 194215, 44908,
    180748, 369582, 46547, 109879, 55257, 131107, 55981, 200571, 209661, 17229, 15651, 15678,
    309213, 309060, 267140, 62428, 171088, 230027, 55431, 55440, 325258, 31829, 40474, 260098,
    63676, 5082, 338210, 68804, 97220, 56527, 197839, 274081, 393549, 309358, 282956, 56784,
    18885, 244618, 427335, 383101, 317918, 56965, 65850, 41487, 19408, 145594, 269738, 133656,
    240528, 146002, 57558, 114519, 59613, 412225, 377997, 240901, 240172, 425200, 345623, 106641,
    165438, 47782, 42022, 9571, 186309, 284157]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [26649, 157771, 127250, 43565, 56, 43718, 38765, 226449, 69971, 64526, 45786, 53662, 69767,
    100795, 199387, 115458, 266571, 34915, 210878, 35130, 112550, 310701, 44121, 108930, 34959,
    68994, 169224, 299019, 39621, 325770, 291553, 164575, 229703, 47075, 287007, 260728, 193367,
    101580, 28123, 36033, 105300, 116068, 12630, 140599, 13577, 48284, 169677, 200189, 241007,
    131931, 15225, 3157, 243875, 66566, 164265, 365435, 15311, 247133, 132036, 407828, 241145,
    194241, 4729, 46997, 17315, 178208, 132632, 161620, 5220, 230205, 344347, 38579, 138099,
    67732, 245113, 59549, 48377, 8954, 155833, 340739, 276735]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [93953, 34366, 314, 43565, 69971, 38765, 199197, 53662, 42580, 241, 64526, 69860, 178763, 64044,
    45786, 70212, 66361, 315976, 106964, 374, 210878, 94700, 115458, 402508, 64656, 277846,
    112550, 64901, 63299, 53708, 108930, 260728, 68994, 1830, 53759, 12258, 176845, 136961, 13004,
    248208, 164575, 235665, 79713, 97313, 279581, 28337, 53807, 28123, 28433, 140039, 80942,
    12630, 140599, 170134, 109681, 48284, 291553, 54435, 169933, 107449, 402658, 125889, 179497,
    365419, 365435, 30003, 247133, 180682, 170441, 194241, 4729, 405265, 330368, 200615, 85318,
    140515, 131510, 428749, 230205, 344347, 19125, 38579, 64431, 133690, 305793, 63861, 256545,
    67732, 173787, 59549, 59945]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [93908, 9997, 26649, 127250, 157771, 37534, 285431, 56, 121, 43565, 226449, 69896, 27055, 66387,
    189, 42580, 575, 100795, 199387, 64591, 53708, 45214, 374, 53662, 35823, 35130, 34915, 34959,
    210878, 115927, 1830, 176845, 13577, 169677, 164575, 47075, 158205, 104535, 3696, 97313, 1415,
    28337, 53807, 2297, 299019, 11253, 39621, 36033, 49655, 71044, 310701, 79890, 1861, 220788,
    48284, 54433, 241007, 131931, 50915, 66566, 164265, 15311, 49001, 17315, 309236, 153522,
    30458, 302580, 213185, 19125, 19144, 138099, 251415, 6755, 48377]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [9997, 285431, 34366, 314, 27055, 189, 241, 37677, 42580, 53658, 575, 178763, 66387, 199387,
    106964, 66361, 266571, 45786, 374, 64591, 45214, 112126, 28723, 53708, 211515, 443, 3696,
    1830, 53759, 299019, 63299, 11253, 39617, 12258, 176845, 1861, 220788, 13577, 65166, 235665,
    193367, 158205, 79713, 97313, 279581, 28337, 53807, 101092, 27525, 2297, 71044, 28433, 79890,
    80942, 116068, 12630, 355291, 48284, 13004, 198520, 54433, 169933, 137224, 40223, 402658,
    388290, 30003, 15311, 247133, 170441, 49001, 105761, 405265, 330368, 30458, 43318, 230205,
    182174, 19125, 19203, 63861, 251415, 6755, 67732, 173787, 8853, 232040, 33667, 60505]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [70, 63061, 69650, 260654, 166779, 93953, 34387, 78891, 34366, 10102, 10117, 314, 34705, 48821,
    315976, 10407, 157822, 518, 241, 128564, 139303, 129692, 69720, 161323, 271, 242103, 64044,
    26787, 100731, 106964, 10416, 27180, 94120, 53427, 69786, 34591, 37600, 374, 129142, 94925,
    68247, 163054, 66361, 178763, 37692, 64634, 109281, 857, 45923, 166792, 443, 575, 732, 64656,
    45272, 129849, 64080, 108299, 351559, 53925, 27157, 66375, 53658, 210878, 94700, 308862, 3696,
    129929, 798, 311060, 52606, 34476, 298996, 63989, 53807, 12258, 53708, 64012, 11801, 11462,
    115458, 617, 402508, 266606, 28433, 811, 176845, 49144, 279853, 235665, 27856, 186646, 254495,
    97313, 1158, 64901, 11438, 39886, 12090, 28723, 37930, 185743, 46019, 284633, 303725, 28148,
    188172, 37955, 79240, 79505, 45829, 260946, 46695, 11490, 27525, 10953, 48949, 53919, 68330,
    243688, 128624, 1563, 48597, 1389, 37887, 111845, 53759, 71037, 272173, 824, 69416, 66449,
    312158, 1269, 38105, 279581, 11984, 123185, 62106, 101092, 53900, 54021, 61765, 11872, 105292,
    80942, 357768, 239772, 286941, 13004, 108930, 62266, 62287, 55680, 136464, 30972, 65340,
    36348, 123639, 239647, 109576, 36528, 61702, 79713, 42650, 28657, 1151, 63299, 208205, 39563,
    12058, 222178, 28419, 12630, 112430, 189677, 48324, 136961, 12730, 55593, 3882, 101170,
    109681, 12957, 61875, 248208, 239781, 43071, 65317, 360436, 282116, 13196, 13284, 50588,
    152199, 142149, 239663, 50610, 109811, 228355, 126106, 355316, 244064, 65166, 83558, 180682,
    267073, 68732, 113331, 369560, 55257, 170498, 139128, 123792, 244149, 85314, 140515, 55440,
    55480, 212109, 325258, 170587, 131510, 327085, 127695, 124811, 69442, 12302, 80571, 28337,
    125766, 180324, 1214, 63214, 138739, 66422, 44825, 200850, 140599, 54798, 64979, 239628,
    54225, 66412, 54366, 63346, 54396, 82056, 208910, 54435, 35626, 169933, 81420, 50081, 389010,
    116018, 53019, 117458, 14986, 167391, 104964, 261595, 327278, 170256, 137129, 278143, 72360,
    389546, 143256, 83284, 65372, 402658, 143317, 83483, 124737, 72475, 273412, 102180, 50915,
    16854, 54613, 30003, 273426, 65523, 230046, 31403, 15455, 244088, 161980, 5477, 113268,
    151805, 113327, 44908, 126292, 131024, 284902, 140464, 55967, 132149, 67561, 132329, 268450,
    15736, 309213, 55273, 65677, 330368, 200615, 62474, 97046, 230027, 239929, 132691, 260098,
    126389, 364114, 17758, 97240, 428749, 230205, 56784, 392646, 182174, 427335, 86596, 65850,
    133564, 57164, 313432, 65916, 398302, 57317, 133690, 305681, 352354, 299610, 57418, 20128,
    305793, 63861, 87480, 57558, 66662, 355217, 67732, 237993, 22858, 409089, 76327, 314071,
    347368, 283896, 186249, 120588, 283949, 173787, 328626, 59613, 8759, 377997, 240907, 358712,
    59746, 76920, 241818, 207561, 59945, 66006, 346157, 33626, 106641, 165438, 264852, 427229,
    382373, 60505, 60565, 193280, 433344, 284157, 404604, 361179, 246480, 257761, 134415, 412952,
    381615, 426515, 282002, 384754, 302875, 240229, 353480, 308082, 25177, 228913, 289785, 69322,
    60853, 240316, 377056, 366776, 161171, 416803, 397380, 337032, 291256, 126894, 176797, 122597,
    404816, 61343, 240362, 93751, 157531, 78622, 61505]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [7, 26593, 26656, 38765, 94132, 37677, 70212, 10013, 69860, 150551, 126928, 103133, 34915,
    166013, 10077, 279, 27184, 10313, 277819, 150594, 39418, 127567, 64526, 64170, 1172, 63313,
    95557, 117388, 178954, 239906, 175719, 199579, 1585, 112550, 210951, 1704, 185754, 140039,
    317536, 54010, 932, 39889, 242403, 116370, 64184, 226650, 131920, 179497, 41013, 292328,
    170441, 31413, 85707, 338210, 102346, 62058, 97206, 344347, 18885, 240528, 356729, 90237,
    45021, 425200]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [26593, 97, 10013, 239545, 208468, 27273, 100649, 45156, 94132, 68218, 124432, 103112, 37677,
    70212, 411, 27299, 277819, 49276, 53419, 495, 95557, 150551, 199670, 126928, 579, 127388,
    53561, 79686, 166013, 150594, 43608, 10077, 175719, 129717, 189451, 49452, 10620, 52625,
    109312, 64170, 150878, 114916, 127567, 49233, 103498, 70683, 1172, 185754, 140039, 117388,
    198558, 54454, 40735, 279, 42635, 150801, 112550, 11704, 2297, 63313, 1324, 932, 39248,
    220788, 200186, 261390, 299217, 138760, 304289, 95955, 16558, 96831, 383533, 239717, 268391,
    85707, 304537, 102231, 30334, 117840, 290232, 239914, 63499, 107573, 97206, 344347, 18885,
    383688, 133801, 202484, 356729, 129288, 241632, 349681, 207768, 240565, 426290]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [7, 26656, 44725, 10013, 63117, 34348, 26682, 37677, 42580, 108740, 43608, 103133, 63589, 37621,
    27184, 45786, 495, 63682, 10313, 79890, 104493, 266571, 189501, 39418, 303665, 175719, 27299,
    104203, 199579, 64170, 1172, 210951, 1324, 185754, 317536, 220788, 178954, 70887, 43913, 1490,
    1593, 1830, 63313, 228049, 54010, 39889, 81051, 240748, 3999, 4005, 29721, 167306, 137224,
    55763, 388290, 226650, 15311, 137336, 170441, 267140, 338210, 97220, 344347, 18885, 56965,
    41487, 269738, 133656, 8853, 232040, 425200]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [26593, 26656, 34348, 27273, 208468, 93972, 42580, 45156, 69688, 45786, 94132, 37677, 108740,
    142039, 43854, 53419, 27299, 495, 175719, 411, 94439, 127388, 53561, 126928, 280321, 129765,
    43608, 79686, 104493, 266571, 39418, 199670, 10077, 129717, 189451, 52625, 150878, 1830,
    235134, 220788, 49233, 49276, 70683, 294039, 210951, 1693, 198558, 42635, 373915, 70887,
    101001, 1172, 11704, 2297, 63313, 95557, 199728, 81051, 228322, 117388, 164077, 54454, 299217,
    40735, 54556, 125750, 161959, 95955, 55763, 96831, 131920, 383533, 15311, 31413, 85707, 30334,
    208295, 261494, 107573, 97206, 18885, 383688, 405847, 133801, 356729, 22974, 241632, 23856,
    328930, 156891, 403745, 326310, 78465, 388013]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (4,0,4) (7,7,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (4,0,4) (7,5,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (4,0,4) (5,7,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (4,0,4) (5,5,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,3,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (4,0,4) (7,3,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (4,0,4) (7,1,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (4,0,4) (5,3,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (4,0,4) (5,1,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,1,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,7,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,5,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,7,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,5,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,3,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,3,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,1,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,3,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,1,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,1,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (4,0,4) (7,-1,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (4,0,4) (7,-3,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (4,0,4) (5,-1,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (4,0,4) (5,-3,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,-1,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (4,0,4) (7,-5,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (4,0,4) (7,-7,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (4,0,4) (5,-5,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (4,0,4) (5,-7,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,-3,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,-1,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,-3,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-1,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-3,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-1,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,-5,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,-7,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-5,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-7,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-3,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,7,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,5,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,7,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,5,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,3,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,3,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,1,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,3,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,1,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,1,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,7,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,5,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,7,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,5,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,3,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,3,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,1,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,3,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,1,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,1,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-1,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-3,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,-1,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,-3,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-1,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-5,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-7,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,-5,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,-7,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-3,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,-1,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,-3,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,-1,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,-3,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,-1,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,-5,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,-7,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,-5,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,-7,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,-3,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (4,0,4) (0,0,1) (1,1,0) R08.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (4,0,4) (0,0,1) (1,1,0) R08.union 0 :=
  done0

end Sun273568.Quad.Geo8.R08.PosZ

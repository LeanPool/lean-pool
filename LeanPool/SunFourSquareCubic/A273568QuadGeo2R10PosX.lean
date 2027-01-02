/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R10Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R10.PosX
/-- Packed bitset 0 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask0 : Nat := sunMask% [
  "b8fb88ffffffa8f988ffffffecfdccecfdccffffffadf9fcecfdcff9f9d9a8f9ecaafbf8aefbaafafb88a8",
  "ffa8e8fb8afffffffcfdedg12/88998affffffccddfedcfdce98d98aacf98eceddcefafbeac999aaaa9bfa",
  "fabffa88998aaabfabccddcffffffffcfdce48f180ffffffc8f98840ff9044f5c455ffd550f1f0c4f185cf",
  "fdcdf3f3f34ff1a060f3ff62ffa2c8f98850ffa0c8ff9bfffffff4ffc4g12/808f82a2afaf44cfc644cfd6",
  "54cfe604ff96ccdfcef8cfd6008fa2288ff622afaa888f8a008fea028ff2fffffff6ffcf9f87a0ffffff80",
  "81e4cf8fa1c4d5e4c5c5e491d1b1c4f5e4ceddecf0c1e2a881a0a0aff4b7b3b39f99b9808fb0a081a2ffff",
  "fff7fdf4dcffeefffffffcfdef44ffef44ffe764f5e654ffe6f6f5e6ccfdeef4f5e644f5e6fcfffe66f7e6",
  "ccfdee4cfff64cf5f6fffffff4fde6f4d1fffffffff0d5f2f4df91f4d5f4ffd5d4f1d198f4f994ffdddcf4",
  "d1d1fffffff0d3f0f2f3b2f8dbb8ffdfb0f1d1b2fffffff4fdd4g108/33f3b3ffffffafeba273ffb36ee7e",
  "677f7f776e7e6b6f3a6eefffef2e3e2ffffff23e3ffffffffaaefea22efe222efa2g12/88e988fffffffcc",
  "9f8ffffffccffcccccdccb8c9a8fcff8cfdfdddf8e9f8f8cda8e8cbf8aaefaaeaebaaffffff88c9aafffff",
  "ffcfdcc579399ffffffc083a8428fc854cfcc44f7ccffffff44f38cfedfcdffc3c84f83e860a3f86fa3faf",
  "fffff408faac08ffafffffff4ffcc208184ffffffb18ff464cfcceefdcc64c5e430e18424f18ffffffff1c",
  "1c62081a424e3f422a3aef8898cf08fa4g13/4fdc41f9391ffffff919991ffffff64c5c444f5c410c18004",
  "f186cfdfccf0c1cf9d9fb92f83f0a2a3f288f988008fa0f0818ffffffff5fddca2b3abffffff84938b22bf",
  "89ccdfcdffffff11d3996ff7cdccffedf0d3cd88bbf9ffffff73bfbf889b8fe6ffef00938bfffffff6ffed",
  "g108/91f1f3ffffff80c5c0919fd1e6e7eecfc5c490c1c084f3cffcdddcf4c5c48281e0a083f0ffffff88c",
  "9c8888fe09081c2fffffff4fdc4008ff8ffffffafa3b2008f90f4c5d4ffffff18c1f0ffffffcedfdcf0c1f",
  "00081b4208bf022a3b2ffffff44cff422b3b3fffffff4fdd44cdfc4ffffffccdfc44ccff54ccfc44edfc45",
  "ccfcfefffccffffffffdfc44fcfe6ffffff6eefe6cccfeccccfec4fcfc6fffffffcffc4cfcdcfffffffcfe",
  "5c44fefc44fc5c45fdfd55fc7f45ff5d5cfddccffc5c44fc5ff6fc7f46fe7e6cfcdcc5fcfe46fe7e6fffff",
  "ffffdcce89b8affffffe89b8ag18/dcdffcccfb8cfcdfccffffffeafffbe89bf8eabbaae8bb88c8ffaafab",
  "faafffffffcffcc8c898affffff808182c08fa244cdc644cdc711c38604f1a6ccddceffefe31281a2f08ff",
  "2aaabaaff8f8af08fa3018182fffffffcfdce11f1b1g13/1ff91ffffff55f5d511f19f15f195ddfdddf1f1",
  "d311f1ff33f3f3f3f7b39ff9999ffff111f193fffffff5fdd51391b9ffffffc081fa108fb844c5ed54c5ec",
  "g13/cddecf5c5ec0081a82883f8a2afaa8a89a800ffaf0087aefffffff4fdfc02c590ffffff84c1f10fcf9",
  "054cfd446cdd418c390f4f19cccfddcf0e1d000cdb4ffffff3ff3b288c99c00dfb2g13/6fffe"]

/-- Packed bitset 1 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask1 : Nat := sunMask% [
  "b8fb88ffffffa8f988ffffffecfdccecfdccffffffadf9fcecfdcff9f9d9a8f9a8aafbf8aafbaafafb88a8",
  "ffa8a8fb8afffffffcfdedg12/88998affffffccddfedcfdce98d98a8cf98eccddcefafbea8999aaaa9bfa",
  "fabffa88998aaabfabccddcffffffffcfdce40f180ffffffc8f98840ff9044f5c455ffd550f1f044f185cf",
  "fdcdf3f3f34ff1a060f3ff62ffa2c8f98850ffa0c8ff9bfffffff4ffc4g12/808f8222afaf44cfc644cfd6",
  "54cfe604ff96ccdfcef0cfd2008fa2208ff222afa2888f8a008fa2028ff2fffffff6ffcf9f83a0ffffff80",
  "81a08f8fa1c4d5e4c5c5e491d1b1c4f5e4ccddecf0c1e28081a0a0aff0b3b3b39f99b9808fb08081a2ffff",
  "fff7fdf4dcffeefffffffcfdef44ffef44ffe744f5e654ffe6f4f5e6ccfdeef4f5e644f5e6fcfffe66f7e6",
  "ccfdee44fff644f5f6fffffff4fde6f0d1fffffffff0d1f2f0df91f4d5f4ffd5d4f1d190f4f194ffdddcf0",
  "d1d1fffffff0d3f0f2f3b2f8dbb8ffdfb0f1d1b2fffffff4fdd4g108/33f3b3ffffffafe3a233ffb366e7e",
  "677f7f776e7e636f3a6eefffef2e3e2ffffff23e3ffffffffaaebaa22efa222efa2g12/88e988fffffff8c",
  "9f8ffffffccffcccccdcc98c9a8fcff8cfdfdddf8e9f8f8c9a8a8cbf8aaefaaaaebaaffffff88c9aafffff",
  "ffcfdcc519399ffffffc083a8408f8854c7cc44f7ccffffff44f38cfcdfcdffc3c84f83a860a3f86fa3faf",
  "fffff408faa408ffafffffff4ffcc208184ffffffb18ff464cfc4ecfdcc64c5e430e18424f18ffffffff1c",
  "1c62081a420a3f422a3a6f8898cf08fa4g13/4fdc41f9391ffffff919191ffffff44c5c444f5c410c18004",
  "f186cfdfccf0c1cf999fb92f83f022a3f288f988008fa0f0818ffffffff5fdd422b3abffffff80938b00bf",
  "89ccdfcdffffff11d3994ff7cdccffedf0d3c988bbf9ffffff33bfbf889b8b66ffef00938bfffffff6ffed",
  "g108/91f1f3ffffff8081c0919fd1e6e7e6cfc5c490c1c084f3cfdcdddcf4c5c48081e0a083f0ffffff888",
  "9c8808fe09081c2fffffff4fdc4008ff0ffffffafa3b2008f90f4c5d4ffffff10c1f0ffffffccdfdcf0c1f",
  "00081b02083f022a3b2ffffff44cff422b3b3fffffff4fdd44cdfc4ffffffccdfc44ccff54ccfc44cdfc45",
  "ccfcfcfffccffffffffdfc44dcfe6ffffff6eefe6cccfeccccfec4fcfc6fffffffcffc4cfcdcfffffffcfe",
  "5c44fefc44fc5c45fdfd55fc7f45ff5d5cfddccffc5c44fc5ff6fc7f46fe7e6cfcdcc5fcfe46fe7e6fffff",
  "ffffdc4c89b8affffffc89b8ag18/dcdffcccfb8cfcdfccffffffeafbfbe89bf8eabbaac8bb88c8ffaafab",
  "baafffffffcffcc88898affffff808182008fa244c5c644c5c711c38204f1a6ccddceffefe31081a2f08ff",
  "2aaabaaff8f8af08fa3018182fffffffcfdce11f1b1g13/1ff91ffffff55f5d511f19f15f195ddfdddf1f1",
  "d311f1bf33f3f3f3f3b39ff9991ffff111f193fffffff5fdd51191b9ffffff8081fa108fb844c5ed54c5ec",
  "g13/cddecf5c5ec0081a82083f822afaa8a89a800ffaf0083aafffffff4fdfc00c190ffffff80c1f10fcf9",
  "054cfd444c5d410c390f4f194ccfddcf0e1d000c1b0ffffff3ff3b288c99800dfb2g13/6fff6"]

/-- Packed bitset 2 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask2 : Nat := sunMask% [
  "fbg59/bfbg19/bg11/bg36/dfddg35/bffbfbbfbffffff9fdffbffffffffddg15/dfdg14/5fffffdffdffd",
  "5fffffffbg20/dffffffffbfffffffffdg23/5g24/bg40/7bg21/7fffff7ffff7fffffff7g136/dffffff7",
  "fff7g24/77g16/ddffff7ffff75ffdf7g35/bg15/bg27/bfbfbfffffffddg11/dg10/5fff7g113/bg12/7f",
  "fffbfffffff7fff7g30/bffbg14/7ffff73ffff3g13/9f9fbg18/dfffffddfffffffbg17/dfff9g21/bfff",
  "fffdffdfffffffffdfffffffff9g18/dfdffdg26/dffddf9ffffbfffbg13/dg21/dfffdfdg14/dffffffdf",
  "dfffdfdfffbg21/bfbg70/dffdfffff5g26/9ffffffffbg11/dg29/bg17/bdfdffdg26/dg23/dg14/bg11/",
  "dg111/df3g19/7g13/bg16/ddff9bdbffbffbffffffffbffffbfffff7ffddfffffffffdfff7fffffbg12/3",
  "ffffbg15/bg20/9ffbfffffbfbg12/7ffff73ffff3g11/7fffffdg79/dfffdg209/bffffffffbffbg11/dg",
  "18/df9fffdfddffdddg27/9b9ffffbg17/dffffdf9dg17/dfdg72/dffffdffffffdffdg13/dg24/dffdg28",
  "/ddg20/dfdffffdffffffdg14/dg108/"]

/-- Packed bitset 3 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask3 : Nat := sunMask% [
  "g61/bg21/bg11/bg144/dffdffdffffffffbg20/dg287/dg35/77g16/dfffff7fffff5ffdf7g92/dg11/dg",
  "128/bg12/7ffffbg60/7ffff7fffff3g42/ddg25/dfffdg28/dffdg19/bg20/dffdg26/dffdff9g72/dfdf",
  "ffdfffffbg94/dg56/dg29/bg17/bdfdg29/dg23/dg160/7g13/bg20/bbg16/bffffbfffff7g41/bg15/bg",
  "44/7ffff7bffff3g311/bffffffffbg35/bg10/ddg28/b9g29/9dg146/dffdg28/ddg20/dfdg11/dg123/"]

/-- Packed bitset 4 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask4 : Nat := sunMask% [
  "g83/bg48/dg53/dffffbffffffffdg18/dg20/dfffffdffffffffbg20/dg109/bg177/dg35/7g17/dfffff",
  "7ffff75g97/dg11/dg128/bg12/7ffffbg66/3g20/dg26/dg26/dg55/9g20/dffdg26/dffddf9g48/dfdg2",
  "3/dfffdfffffbg94/dffdg32/dg20/dg29/bg17/bdfdg29/dg23/dg174/bg20/bg17/bg34/bg12/7ffffbg",
  "36/9g23/7ffff7g23/dg293/bg44/bg11/dg27/bf9g29/9g93/dffffdffffffdg41/dg31/ddg20/dfdg11/",
  "dg123/"]

/-- Packed bitset 5 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask5 : Nat := sunMask% [
  "g61/bg21/bg156/dffdffdffffffffbg20/dg287/dffffff7g28/77g16/dfffff7ffff75ffdg94/dg11/dg",
  "128/bg12/7ffffbfffffff7g58/3g47/ddg25/dfffdg28/dffdfffffffffdfffffffffbg18/dfdffdg26/d",
  "ffddf9g44/dg20/dffffffdfdfffdfffffbg94/dffdg53/dg29/bg17/bdfdffdg26/dg23/dg26/dg133/7g",
  "13/bg20/bg17/bffffbfffff7g36/7ffffbg15/bg20/9g23/7ffff7g317/bg23/dg20/9ffffffdfffddg27",
  "/bb9g29/9dg92/dffffdffffffdffdg38/dffdg28/ddg20/dfdg11/dg14/dg108/"]

/-- Packed bitset 6 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask6 : Nat := sunMask% [
  "g132/dg53/dfdg11/dg16/dg22/dfffffd5g47/dg89/7g22/7fffff7g149/dffffff7fff7g24/77g16/ddf",
  "fff7ffff75g96/ddg11/dg141/7g12/7fff7g73/dg22/dfffffddg81/dg23/dg26/dffdg25/dg27/dg23/d",
  "fffffdg107/dg47/dg48/dg31/dg23/dg160/7g100/7g65/7ffff7g103/dfffdg265/ddg59/dg147/dg31/",
  "dg21/dfdffffdffffffdg123/"]

/-- Packed bitset 7 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask7 : Nat := sunMask% [
  "fffb8g29/cfffffffbffbg11/bffffffefffffffbffbaffffb9fbfffafffff8g42/effffdefffbaffffb9e",
  "fffffffffbeafffbafbf9bfbffbffefffb8abfbfbbffdfcg16/bb1g12/5fff94dff7fc5fffd57ffbffdfff",
  "95fffffffff3fb5ff3a07fffff7fffe6ffffc85fffa0dfff9g31/bfffbfffffffffeffeffffefbffffeg12",
  "/bfffeaffffffbfafaebfefaabfafeabg35/dfffffdg14/bg17/bffbffbffbfffffbffbffdfffff9fffffb",
  "g21/eg13/5fffef5g10/6fffffffff7f7fffffffff7ee5ff7e7ffffff7ff7e7dfffee7ffff65ff7g16/d3g",
  "18/91fff7ffffdfd4fff3bffffb96fffffffff3d9ffffffffd3f1fff3feffffb8ffdffcffdg127/bbg12/7",
  "fffb3fffffeffffff7fe7eg15/e3g11/3g10/efeebfefea3fffbg16/b8g25/dfffcefffbbfffff9effffff",
  "fffbfaffffbafffbfbfffffefffffaffffffbfffag15/9399g12/7fffea5fffff5ff7cg21/c3c85ff3f8ff",
  "b3f97fa3feffffff5f8ffadfcg17/a385g23/c7fc7e43ff3bf3fff8g16/baf3ff3f53fa3feffffffff8fag",
  "21/dg24/7fcfff7c4ffe7effff7e6fffffffff7cffffffdffd7f7ffe7f6ffffceffffffffc7dg15/b3abg1",
  "6/abdg11/3ffbbfffffcdffffffffd3cd9ffbf9ffffff7fbfbfdfdfdfffffef5f978g234/9g12/5fffdcff",
  "f7fcffffff7ff7g17/7f89ff7f4fffff13ff7f6ffffff5ffff5fff7bg18/5g12/5ffff55ffffcdfdfed7ff",
  "fefffffeeffffffffdfec7fffe6g12/dfcffdffefeedfcfeg15/cfcg13/7fffe75ff7fd5fdfd57fe7ff5ff",
  "fd5ffffffffc7cd5ff7ff7ff7f57fe7ffdfffcdffffff7fe7eg15/bbebg36/dffb8cg17/bff9bf9fffffff",
  "ffb89dfffbbffbfag15/abag17/af7fffff7fefefffefaf7g17/7ff3bfffbfffffabafffefafffafafffb7",
  "bg16/bb9g16/9bg12/bffbbf9ffbg11/bdfdffffffffbffffffff9ffb9f9ffffbg21/7fdg12/dffffd5ff7",
  "g28/d7fd5ff7fd7fd7fdffffffdfdfff7fffff5fd7g16/df9bg18/5fffff5fdfd73ff3bffff39g10/bdbff",
  "fff7ffffff3ff3bfffdbdf1fdfbg19/"]

/-- Packed bitset 8 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask8 : Nat := sunMask% [
  "g75/bbfffffbg11/bg70/bffffffffbfbbfbg20/dg18/bbdg12/7ffff7dfffffdfffd57ffbffffffdg10/b",
  "ffdfffff7g10/7fffffdg10/9g87/bfbg157/7fffffdg10/7g24/7g11/7fffffdfffff7ffff75g39/9g11/",
  "dg11/dg10/bdg10/bfffffbffffffbfffffffffdg127/bbg12/7fffb3g45/bg20/3fffbg16/bdg34/bbg16",
  "/bfbffffbg29/bg16/b99g12/7ffffbdfffffffffdg21/dbd95g11/7fbbffffffff7g26/b9dg23/dfffffd",
  "fffbbfffffdg17/bfffffffbfbbg61/dfffff5g35/7g20/dg37/bbdg15/bffffffdffffffffdfdg13/7fff",
  "bfdfdfdg11/9g234/bg12/7g17/7g22/b9g10/33ffff7ffffff7ffff7g23/dg12/dffffddfffffdfffff7g",
  "247/bbfbg10/bg11/bg35/bg17/bg23/bfffbfffffbg17/bfbg17/bbg16/bbg15/bbfdg14/bg20/9fffbg4",
  "9/dg31/dg21/dfdfff7fffff5fdg19/9bg24/dfdff77ffbbfffffdg10/bdg13/3ffbbfffdfdf7g23/"]

/-- Packed bitset 9 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask9 : Nat := sunMask% [
  "g64/efffffffbffffffffbffffffeg59/eg16/befffffafffffffffbffefffb8effbfbbffdg20/5g12/5ff",
  "ff4fff7ffffffff7fffffdffff5fffffffff7ffdg11/7ffff6fffffcfffffedg35/bfffbg24/eg17/bg18/",
  "bfbfeag36/dg20/bg17/bffbfffffbfffffbffbffffffffbg27/eg13/5g41/7fffeg10/7efffffef7fffff",
  "5ff7g36/b7fff7g11/3ffffffd7fffffffff3fdfffffffff3fffff3ffffffbg137/bbg12/7fffb3g12/7fe",
  "7eg16/7g11/3g10/efeebfffeabg21/dg41/dg12/bfffffbg24/bg19/b3bbg12/7ffffbg32/d3e9fffffff",
  "fb3ffffb3ffffffff7fbffbdfdg17/b3d5g23/dffffff3ff3ff7fffdg19/3fffff3fb3g10/bg48/7fdg17/",
  "6g17/dfff7fffff7f6g15/7g356/5fffdffff7g11/7g17/7ff9g11/bg20/7g19/dg12/7ffff7fffffdffff",
  "ff7g10/eg11/eg20/cffdffeffeg20/efcg13/7ffff7fff7fdg12/5fffd5ffffffffd7cfdfffff7fffff7f",
  "e7fffffffdffffff7ff7g16/bbfbg36/dffffdg20/bbg11/b9dg26/bbag17/bg17/af7g17/7fffbfffbg17",
  "/bfag23/bbg16/9bg18/dg14/bdfdffffffffbg11/b9fbffffbg45/7g29/7ff7fffff7ff7g20/7ff7g18/b",
  "bg30/3ff3bfffffdg10/bdbg12/3ff3bffffbffffffbg19/"]

/-- Packed bitset 10 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask10 : Nat := sunMask% [
  "fffbg77/bffbg63/ag17/efffffag16/b8bbfbfbbffdg18/bbg13/7ffff6g12/7ffbfffffff7fffffffff7",
  "ffffffaeg17/eg10/bg247/5fffffdg33/ef7fffeg17/ef7fffff5g39/91g15/3ffffffd7fffffffff7fdg",
  "22/b9ffffffffdg127/bbg12/7fffbbg14/e7eg16/7g22/efeebfefeebfffbg16/bcg54/effffbag17/ag1",
  "0/ag16/b99g12/7ffffadg31/d7cc5ff7fdg18/7faffbdfcg18/bddg23/dffffffbffbffffffdg90/dffff",
  "fffff7fffffff6fffffffff7cffffffdg16/ceffffffffcg344/bg12/5ffffeg12/7ff7g20/9g23/7ffff7",
  "g23/5g12/dffffddg11/7g10/effffffffdffcg26/effeg129/bfbg75/bbbg10/bg16/bag17/bg17/af7g1",
  "7/7ff7bg21/bfbfffffbg17/bbg16/9bg12/bffbbfdg15/dg22/b9fbffffbg36/dffffddg31/d7fdg20/df",
  "ffffffff5fdg19/bbg18/dg11/3fffbfffffdg11/dffffff7g14/dfdf7g23/"]

/-- Packed bitset 11 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask11 : Nat := sunMask% [
  "fffbg38/bg29/bg70/effffeg16/beffffbag17/ceffbfbbffdg18/bb1g12/7ffff6dff7fddffffd7ffbff",
  "fffff5fffffffffbfbffffe27fffff7fffe7fffffcg46/bg12/effffeffffffeg17/bffffffffafaffffff",
  "fffafeeg42/dg14/bg17/bffffffffbfffffbffbffffffffbg41/5fffffdg35/7ff7e7fffffffff7f7ffff",
  "ef7fffff5ff7g48/dfffffbfffff9g10/bdg10/bfffffbg16/dg127/bbg12/7fffb3g12/7fefeg15/ebg11",
  "/3g10/efeebfffeabg20/bcg29/eefffbffffffdefffffffffbfafffffag17/eg27/3bbg12/7ffffb7ffff",
  "fffffcg21/dbe9fffffffff7ffffb3ffffffff7f9ffbg21/385g23/dffc7ec3ff3bf3fff8g16/baf7ff3f7",
  "3fb3g10/9fag46/7fdg15/7f6g21/7f7fff7f7g15/7g38/dg22/dffffffffdffdg20/dfdfffffffdfdg236",
  "/bg12/7ffffffff7g11/7g19/bbff7fffffff73ffff7g15/7g234/eg41/ecg21/bg12/efffffbbg40/bf7f",
  "ffffffefffffefbf7g17/7ff3bfffbffffffbg10/bfbg23/b9g16/bbg18/9g41/bffffbg23/dg12/dffffd",
  "5ff7g28/dg23/dfff7fffff5fd7g18/9bg18/7fffffdfdfff3ff3bfffff9g10/bdg13/3ff3bfffffff3fff",
  "bg19/"]

/-- Packed bitset 12 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask12 : Nat := sunMask% [
  "fbg13/bg45/bg17/bffbbfffffffbffbg37/dffdg24/dfffffffdfddg14/ddffdfffffffddddg17/999g12",
  "/5ffff5dffdffffffff7ffbf3dffdd5fffdddfffff7dffdbg13/dffff9ffffffdfff9g253/dg11/7ffff7f",
  "ffffffdfdfffdfdff7g17/ddffff7ffff75ffdfffffffff7fffff5g15/3ffdf91f7fffdfffffffffbfbfff",
  "fd7ffdffdffdfddg19/9dfb9ffffffffdbg126/bbffffffbffbf37fffbbg17/7fffff7fffffff7g34/33ff",
  "bg14/9f9dg10/bfbg22/bbfffffffdfddffdfdfff9fdbg14/bffbbffffffd9f9bffffffffdffdff7fb99ff",
  "fffffffbbb7fbffbd7dg15/77ffffffdfddffdfdd5f9g21/7fffffd1dg10/7ffdffff99dffffffbg14/dfd",
  "g15/ddg15/9dbg60/7ffffffffddfdg11/75ffdf7ffdfdffffdffffdg15/dfffdfffffffffddg12/dg242/",
  "7g17/7g11/7fff7bg17/bbg10/b7fbg15/5fffbffffffbffbf35fffd7f7fdffffffff7ffbf3g18/9ffdbg1",
  "9/7ffff7g13/5ffdffdfff5g11/7ffdffdffdg29/dff5g159/b9bfffffffffbfbg61/bbfbbfffffffbffbf",
  "fffffffdffdffdfd9bg10/bbff9fbfffddg12/bffdfffffddfdfffffffbf9fbg25/b9dd9ffffffffdffdff",
  "bffbbg16/bbg15/bbfddfdfdfffdfdfdfdffddg16/9fffb9fffffff9f9bg31/dffffdd7fdg27/5ddfdg20/",
  "dfffffffffdddg10/7fffff3fd9bg12/5fdfb3dg11/7fffbffdfddffffffffdffdff7ddg14/99dfdf7ffff",
  "7g13/7ffff"]

/-- Packed bitset 13 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask13 : Nat := sunMask% [
  "fbg81/bg135/dg14/5g17/7ffbf7g18/dg287/dg32/dff7g17/dfffff7fffff5ffdg15/5g21/bg15/bfbg4",
  "1/bg137/bg12/7ffffbg17/7g48/3g18/9fdg37/bg15/dfff9g28/dffdfffffffffdg115/dfdg21/dfdg10",
  "7/dg11/7g342/bg52/bg30/7ffbg20/9g23/7ffff7g19/dfff7g53/dg239/bg84/bg29/bg18/bfffbg17/b",
  "g15/bg21/dg16/9ffff9fffffffffdg38/dg34/dg43/7g112/"]

/-- Packed bitset 14 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask14 : Nat := sunMask% [
  "fbg59/bg20/bg11/bg37/dffdg32/dg17/ddffdfffffffddddg18/bbg12/7ffff7g15/bg24/bg18/bg10/b",
  "g253/dg30/dfdff7g17/ddffff7fffff5ffdfffffffff7fffffdg20/99g15/bffffffdg11/ddg19/dffb9g",
  "136/bbg12/7fffbbg31/7g34/33g17/bfddg35/bg20/bffbg18/bfffffffbg20/ddg17/bg32/dfddg31/9d",
  "g13/dffffdfdg21/dfdg105/dfdg15/dg36/dfffffffffddg12/dg326/5fffbg12/5ffffff7fdffffffff7",
  "ffbg20/9g23/7ffff7g13/5ffdffdfff5g17/dg32/dff5g160/bbg76/bbfffffffbffbg11/dfffffbg17/b",
  "g17/bg23/bg26/bg17/bffbbg16/bbg15/bbfddg11/dfdfffdg16/9fffbffffffff9fdg32/dffffdd7fdg2",
  "8/dffdg20/dfffffffffdddg10/7fffff3fdbbg18/dg11/7fffbffdfddffffffffdffdg20/ddfdf7ffff7g",
  "13/7ffff"]

/-- Packed bitset 15 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask15 : Nat := sunMask% [
  "g83/bg137/bg12/7g20/bfbg41/bg264/dg11/7g12/dfdfffdfdff7g17/ddg13/dfffffffff7fffffdg27/",
  "dfffffffffbfbg11/dfffffdg19/9fffbg137/bg12/7g22/7g48/bbg19/dg37/bg19/bfdg15/bg10/dbf9g",
  "125/dfdg21/dfdg105/dfdg11/7g15/dg35/dg255/7g29/7ffffbg29/bg22/bg30/7ffbg20/9ffdg20/7ff",
  "ff7g19/dfff5g53/5g235/bg11/bg11/dfffffffffbg85/bg17/bfffbg33/bg11/dfdfdffffddg16/9ffff",
  "dfffffff9f9g32/dfffffd7fdg31/dg43/7fffff3fdfbg12/5fffffdg11/7g18/dfffff7fdg15/9fffffff",
  "ff7g18/"]

/-- Packed bitset 16 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask16 : Nat := sunMask% [
  "g82/bbg10/bg37/dffdg50/dg13/ddg17/dfdg12/5fffffdffdffffffff7ffbg20/dg22/dg10/9g253/dg3",
  "5/7g17/dfffff7ffff75ffdg36/9bg34/dg21/dfbbffffffffdg127/bbg12/7fffbbg66/3fffbg16/ddg35",
  "/bg16/dffffffbg18/bg28/99g17/bdfdg29/dfdddf9g27/dfdg13/dffffd9dg21/dfdg34/bg69/dffdg32",
  "/dg19/dfffffffffdg13/dg277/bg29/bg22/bg12/7g17/7ffbg20/9fffbg19/7ffff7g16/dffffff5g292",
  "/bbg10/bg11/dg21/bfbg37/bfbfbg25/bfffbg91/dg14/dg38/dffdg28/ddg22/dfffffffffdfdg123/"]

/-- Packed bitset 17 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask17 : Nat := sunMask% [
  "fffbag29/efffffffbffbg29/bag11/efffffbg37/dfdffefffffeffffeebffbdg11/effffbafbfbbfbfff",
  "fffdfffcfbfbfbbdfdfcg16/bag13/7fffff5ff7cfdfffdf7ff3ffffff9g10/7ffffffff7ffbff7fffbg17",
  "/9g33/bfbg12/6ffefe77fffb6g14/bfbf7ffff7ffafafffefef7fafeeg22/ag13/dfffafdff7ffdff7eff",
  "ff3g18/efbff3afbfffffbff3ffdfffffbfffbfbff7ag31/7fffefdfffeffffff7fffff7g18/7fffefffff",
  "ff7ff7f7dfffef7ffff65ff7g36/9g11/dfffffbfffff9g11/dg10/bfffffbg16/dfbg124/7b3g12/7fffb",
  "37fe7eefffff7ffefe6g14/eg12/bg10/efef3fefe23fffbg15/eb8g23/dfdfcfcfbfebaaffffdcfffffff",
  "feffcffffaffffbfbffefefffefeg11/ag15/9399g16/cb5fffcdffffcg21/d7cd7fbbef7g17/7f9ffbg20",
  "/a395g16/deffffdcffc7f43ff3b73ff39g19/7ffbf73fb3ffffcfffff8fbcg21/7b3g20/c7ecfff7c4fff",
  "ff3fff7a6ffffffffdfcfffffbffffff3ffe7f7ffffcdffefe6fff7bg15/bfabg14/bf8bdfdfcfffffffbf",
  "ffbb7fffcdffffffffdfcdg12/7fbfbfffdfcfffffef5fff8g124/3g14/9g11/dfffffbff3g17/7ffbff3f",
  "fbffbg20/bg22/bg12/3fffbbfff7dg10/7f3g15/7ff3ff7fffffff33ff7f7ffffff7ffff7fff7bg17/ddg",
  "12/5fffff5fefdfdfffcf7fffefffffeeg12/7fefeg13/dfefedffefecdfffeg125/cg36/efffbccg21/bf",
  "bffffefffffefffffaaffffbg33/bfbf5fcfffffffffbfefff1ff7bfffffffffefffffafbfffbfffbfag11",
  "/9fbf5f9f9g18/5g17/7ffffffdffff57ff7ff7ffff7fffffffff7fffff7fffffff7ffffffdg10/55ff7g1",
  "6/d3bdg18/5fd7fdg26/d7g14/bfffbfdfdfff3fffff5fd7g16/df9bg20/dfdfdfdfd73ff3b3ffff9g11/d",
  "g13/3ff3b7ffdfdf3fdfbg19/"]

/-- Packed bitset 18 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask18 : Nat := sunMask% [
  "g132/dg53/dg11/dfdg33/7fffffdfffffdfffdg37/7g21/dg48/7g48/7g149/7fffffdg10/7g24/7g11/7",
  "fffffdfffff7ffff75g51/dg23/dg269/dg25/dfffdg24/dg52/ddg23/dffffdg21/dfddg52/d5g16/dfff",
  "fffdfffff5g106/d5g47/dg46/dfdg31/dfdg13/7fffffffdfdg11/dg247/7g58/7ffffff7ffff7g432/df",
  "dfdg145/dg31/dg21/dg13/dg123/"]

/-- Packed bitset 19 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask19 : Nat := sunMask% [
  "fffbag29/efffffffbffbg30/ag11/efffffbg42/efffffefffffffffbdg11/effffbeffffffbg10/cfffb",
  "fbbg36/7fffffdfffcfdfffdf7ff7ffffffdg19/7g27/dg48/efffff77ffff6g18/7ffff7ffafffffffff7",
  "faffeg42/dg14/bg26/bfffffbffbffffffffbfffffbg35/7fffefdfffeg31/7g14/7f7ffffef7ffff65ff",
  "7g48/dfffffbfffff9g11/dg16/bg18/bg125/bbg12/7fffb3g14/efe6g14/eg23/efefbfefeag21/bcg23",
  "/dfffffefbfebfaffffdeg16/effffffbffefeg17/eg16/b99g16/efffffcdffffcg21/dffdg26/9ffbg21",
  "/395g23/cffc7fc3ff3b7bffb9g19/7ffff73fb3g10/9fbdg23/7g21/7fcfff7fffffff7fff7f6g23/7ffe",
  "7f7fffffdffeff6fff7g19/bg16/8bdfffcfffffffbfffbb7ffffdffffffffdffdg12/7fbfbfffdfdfffff",
  "ff5fff9g234/bg12/3fffbbfff7g11/7g20/bff7fffffff3bffff7g15/7g234/eg36/efffbecg23/bg10/e",
  "fffffbbffffbg35/bf7g11/bfefff3fffbg21/bfffbg13/bg26/dg105/bbdg18/dffffdg26/dg15/bfffbf",
  "ffffff3g27/9bg22/dfdfdfff3ff3bfffff9g11/dg13/3ff3bfffffff3fffbg19/"]

/-- Packed bitset 20 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask20 : Nat := sunMask% [
  "ffffbg70/bbg17/bg37/dg38/bfffffbfbffffffdg11/dfdg33/7fffffdfffffdfffdffffbffffffdg22/b",
  "ff7g21/9g35/bg41/bfffffffffbfbfffffff7g62/bg20/bffbffbfffffbffbg14/bg35/7fffffdg10/7g2",
  "4/7g11/7fffffdfffff7ffff75g39/9g11/dg11/dg11/dg10/bfffffbg16/dg127/bbg12/7fffbbg45/bg2",
  "0/3fffbg16/b9g34/bbbffffdg17/bg29/bg16/b99g17/bfffffdffffdg21/dfdd7ffbg20/7fdg25/d5g23",
  "/dffdff5fffbbfffffdg39/dffdg47/dffffd5g46/ddg28/bbg16/9bdg15/bbffffddffffffffdfdg13/7f",
  "bfbfffdfdg11/9g139/bg20/bg20/bffbg26/bg22/bg12/3ffffbg17/bg18/bg10/b3ffff7ffffff7ffff7",
  "ffffbg18/dg12/dfffff5fffffdg58/dg195/bfbg22/bg35/bg45/bfffbfbg11/dfffff9f9g18/dg72/dg5",
  "3/5g31/dg21/dfdfff7fffffdfdg123/"]

/-- Packed bitset 21 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask21 : Nat := sunMask% [
  "g137/eg16/dg35/dg49/dfffdfdfffdg11/dg47/dg145/dg107/dg53/dg11/dg51/dg11/dg11/dg269/dg2",
  "3/dfdfffdg75/dfddg22/ddffffdg21/dffdg26/dg43/defffffcfffffdg39/7ffffcfffffdg24/7f7g21/",
  "7fffffffefffffffff7f6g35/dffeffefff7g36/dfdfffdg13/7fffdfffffffffdffdg12/7fffffffdfdg2",
  "68/7g32/7g16/7ffffff7ffff7fff7g277/eg98/eg35/eg11/dg26/dg24/dffffdg27/7g14/dg10/d5ff7g",
  "16/dffdg18/dffffdg26/dg21/dg137/"]

/-- Packed bitset 22 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask22 : Nat := sunMask% [
  "g110/1303g12/9fba9b8f3453df55ff8f180fffffff8f9cdbaf32ffffffffaf32679f1023fff0438f18078",
  "f9093ff766fdf544g111/0fff0f0f414f0ff11f2f1f0f0f513f3f7b0f0fff0ffff1ffffff0f0ff1ffffff8",
  "f4f451f1f31ffaf010f1f058f0f11cf4f4d4f4f4fff454f2f080b4f08fb7f223b0f06db1ff51b1f111f0f0",
  "f8b0f041b0f10fbffffff8f00ff1f212bff810b0f08ffef445fcfc44f4f444fff01091f08095f4cfd1f201",
  "b1ff4599f11195f000f1f0f095f0f193f22fbffffff9f104d9ff069ff81095f4c5dff001ddf446dff464df",
  "fb1171f399fffffff1f71159f35551f353f1f315f1f3f15ffffff1f3ff5ffffff9f3157ff3135ffb91d1f3",
  "9159fb99ddf7f5d5f755dff01814f08014f08f35f20114f84515ff119ffffffcf0f014f04fb4f00f1g12/d",
  "f88a9fff1114f0915cf0011cf444dcf45f5ff91110f9881cfd8f99fb0110f9f537fd5ff0fd80f9f9f990f9",
  "4594fd4f5g12/1f9f21ff90010f9847ff9f11dff5fd4fd445ffffff5fff51ffffff3f3f5f1f5f51ffffff1",
  "f1fff1f1f515f5f5f3f3ff7ffffff9f1f551f9f71ffffff9f9fdd9f1f57df5f5d5f5f55ff898baf88c9ef8",
  "9f9ffaabbaf8cdfbf9db9ffa8ffbf8f8dffffffffd9f9ffffffff8fcdbf8fb9ff8899ff888dafc899g15/5",
  "f14f4df54f5df71f23ff0ff5f1ff99f90f01ffff0ff1ffffff0f01f1ffffff8f0ff51f03f1ffffff0f19f5",
  "8f01f1ef67ff4f45f5fffd213ffc014ffcf71ff4512ff4531fff792ff48f0fff010ff41d4ffff9ffffff8f",
  "f4655ff421fff4011ffd1d8ff411dff44d4ff447fff111fff801ff08f1ffffffff0451fff119ff080fffaf",
  "fbff0419ff10f1g14/0021ff8f11ff1805ff1111fff44dff666fff23f31f39114fa8f11f20112f24515f75",
  "5d0f220f1fef0f0f35190f20f1ffffff8f20451fa121ffa4018f2805cf6477cf64fd4f6c55fff3f3affefb",
  "effafbfff2f3affffbbff3g14/affefbbffbf3ffffffaffaf7bff2f3fff7f3affaffaff3f3eff7fffff7f7",
  "ffcf8f3f1c2f5f0cff5f245f1f44ff1f1f1fff8cff1f0f0fff04g14/9f144fffffffffc44f3f0c8fbf26ff",
  "df55ff5f55dfff01f14f28f36ffcf51f21f5ff04f11f1ff90f20ff0f8ff10f84f90f0ff1ffffff8f80f59f",
  "40f1ff80f12ffaf7af00f1cf4cfd4f44f5ff03010f0a0f4f0af31f22110f0671ff13198f0a0fff6f450f06",
  "19ff02ffffffff8f0ac51f1733ff82010f0a25df1351cf464d4f4645ff89f98f8f89cfcefd9fa89d8f8cd9",
  "dfdddd8f888fcfcfcdcfcdfd8f88f9ffffff8f88cdffffffff88899f88bd8f88b9efeeefcfcccdff77776f",
  "6e67ffffffffeeff6f66777f777fffffff6f6fe7g18/ef66efffffffffe6676f6e67ef6f77g14/efab8fcf",
  "89cfcff9ffef9b8fdff99fff99cfdfcfafefab8fcf9f8ffff9ffffff8fcfcd9fcff9ffcf8defffefffffff",
  "efcffdcfcfcdffa9815fa9014fadf15fa9534fad51g18/4fad19cfabf1ffffffdfaf455fa921ffaff3ffff",
  "ffcfa991ffed4d4fed45ffd9b9ffffffff5ff1ffffff1f5f511f51791f711f9fdf997f773b5f55f5ffffff",
  "9f55ff1ff13ffff333ff591d9f5511df557ddffddd"]

/-- Packed bitset 23 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask23 : Nat := sunMask% [
  "g110/1303g12/9fba9b8f3453df55ff8f100fffffff8f9cdbaf32ffffffffaf32679f1023fff0438f18078",
  "f1013ff766fdf5447g110/0fff0f0f414f0ff11f2f1f0f0f513f3f7b0f0fff0ffff1ffffff0f0ff1ffffff",
  "8f0f451f1f31ffaf010f1f058f0f11cf4f4d4f4f4fff454f2f080b4f08fb3f223b0f065b1ff11b1f111f0f",
  "0f0b0f041b0f10fbffffff8f00ff1f212bff810b0f08ffef445fcf444f4f444fff01091f08095f4cfd1f20",
  "1b1ff4591f11191f000f1f0f091f0f193f22fbffffff9f104d1ff069ff81095f4c5dff001ddf446dff464d",
  "ff31171f391fffffff1f31151f35551f313f1f315f1f3f15ffffff1f3ff5ffffff9f3157ff3135ffb1151f",
  "39159fb99ddf7f5d5f7555ff01014f08014f08f35f20114f04515ff119ffffff4f0f014f04fb4f00f1g12/",
  "df88a9fff1114f0915cf0011cf444d4f45f5ff91110f9801cf98f91fb0110f9f537fd5ff0f900f9f9f990f",
  "94594fd4f5g12/1f9f21ff90010f9847ff9f11dff5fd4fd445ffffff1fff51ffffff3f3f5f1f1f51ffffff",
  "1f1fff1f1f515f5f5f3f3ff7ffffff9f1f551f1f71ffffff9f9fdd9f1f57df5f5d5f5f55ff898baf88c9ef",
  "89f9ffaabbaf8cdfbf99b9ffa8ffbf8f8dffffffff99f9ffffffff8fcdbf8fb9ff8899ff888daf8899g15/",
  "1f14f4df54f5df71f23ff0ff5f1ff99f90f01ffff0ff1ffffff0f01f1ffffff8f0ff51f03f1ffffff0f19f",
  "58f01f1ef67ff4f45f5fff5213ffc014ffcf71ff4512ff4531fff792ff40f0fff010ff41d0ffff1ffffff8",
  "ff4651ff421fff4011ffd158ff411dff44d4ff447fff111fff801ff08f1ffffffff0451fff119ff000fffa",
  "ffbff0419ff10f1g14/0021ff8f11ff1805ff1111fff44dff666fff23f31f39114f28f11f20112f24515f7",
  "55d0f220f1f2f0f0f35190f20f1ffffff8f20451f2121ffa4010f2805cf6477cf64fd4f6455fff3f3affaf",
  "3effaf3fff2f3affff3bff3g14/aff6fbbff3f3ffffffaff2f7bff2f3fff7f3affaffaff3f3eff7fffff7f",
  "7ff8f8f3f1c2f5f0cff1f245f1f04ff1f1f1fff8cff1f0f0fff04g14/9f144fffffffff844f3f0c0fbf26f",
  "fdf55ff5f555fff01f10f28f36ffcf51f21f5ff04f11f1ff90f20ff0f0ff10f04f90f0ff1ffffff8f00f51",
  "f00f1ff80f12ffaf7af00f1cf44fd4f44f5ff03010f0a0f4f0af31f22110f0671ff13190f020fff6f450f0",
  "619ff02ffffffff8f02451f1333ff82010f0a259f1351cf464d4f4645ff89f98f8f89cfcefd9fa89d8f8cd",
  "9dfdddd8f888fcfcfcdcfcdfd8f88f9ffffff8f88cdffffffff88899f88bd8f88b9efeeefcfcccdff77776",
  "f6e67ffffffffeeff6f66777f777fffffff6f6f67g18/ef666fffffffffe6676f6e67ef6f77g14/efab8fc",
  "f89cfcff9ffef9b8fdff99fff99cfdfcfafefab8fcf9f8ffff9ffffff8fcfcd9fcff9ffcf8defffeffffff",
  "fefcffdcfcfcdffa9015fa9014fa9f15fa9534fad51g18/4fad194fabf1ffffffdfaf455fa921ffaff3fff",
  "fffcfa911ffed4d4fed45ffd9b9ffffffff5ff1ffffff1f5f511f51791f711f9fdf993f773b5f55f5fffff",
  "f9f51ff1ff13ffff333ff59159f5511df557ddffddd"]

/-- Packed bitset 24 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask24 : Nat := sunMask% [
  "g112/c7g21/7fbff57ffffff8g15/33g10/33e7ff33f7fffbc3ffbfa7ffd7ffffffeg121/eg11/9fff9fff",
  "ffdfbfbffbdfffff8ffffdffffffafag11/cfcdbfbfbfffffffafbfafbfbfffcfcfddg10/cfbfdfeg17/df",
  "bfffff9f9bdfff9fcfffffff9f9bg10/9bffbffbefff9bdfbfffffffdfdfdfdfcfffffffffbbffffdfffff",
  "ffff5ffffffff7ffdfd3ff5ff3ff7f8fffffffff7fa3g10/93fffff7ffff8bff7fefffff87ffdfc7g12/d7",
  "7g11/5ff7f5fff7dfdfffff5ff7ff5fffd5ffffff5g14/7f7fff7f7g11/7dfffffdffffdffffffffefcd5f",
  "7fffffffff5ff7fdfff7ff5ff39dffffffcf8f8dffffffcf8bg16/abafffffffffbfbfffffffcf47cdg10/",
  "938fdf8fffffffbfff93ffffdbffffff1fdbag13/6ff7g14/bfbfafffffffafbfe7ff9f9g41/dbffffff9f",
  "9fffdfdfdfffffffbfbg11/9fdg19/bfbg17/bf8bbfdfdg11/bbffffdfbf9ff9ffbbg16/dg11/9ffdbfbfb",
  "fff9bb9ffbfffafdf9g16/7f14f5fffffffff9g10/bff9ff93f23ffff0ff5g20/0ff53fa3f7ffffffafbff",
  "fffffffef67g13/5g15/7fffff7fffffff9fff7g29/7f5fff7f7g15/7fffffffdg116/bff3ff7g14/5ffff",
  "fbfffffdff3g17/bg14/7fffff7fffff5ffaff7ff7g127/9f7g11/5fffdffff7ff1fff9fffffff3fff9g22",
  "/7dg11/df3fffbfbff7ffdff7g10/b3f54g11/7ff7f7fffffb1f1ff91ff3ff3f8ff5ffffff0f1g12/3f5bf",
  "67f7ff8bff3ffff7afafffef4ffdffffffffa3c12f7fafffffff7ff7b3fff7fbff13999f4bffff6fc5ffff",
  "ffff03g12/c53f37bfff8ba1afafafdf37dfcfffcdffffffffabfb8fdf8fffffff9fffbdffffffdfdfdd9f",
  "cb8fcfcfedffffff8f8g11/8bcdffffffff8b89bfffbf8fffbfefefeg12/76f7feg16/7ff7f77ffffffff7",
  "f7fe7g20/77eg13/6fffe7ef7g17/efabafff8g11/9bfffffbffffddffffcfafefafffffffag13/efeffff",
  "fffffef8fefffefffffffefeffdffffffffaba37fffbfffffff7ffff3g30/efabg10/eff77fafa7ffaff3f",
  "fffffefafffffefeg11/b9g22/df3f53fd3f739fffdf9dffffffffdg15/3ff3bffffbb7ffffbfbf579fff5",
  "7fdffffff"]

/-- Packed bitset 25 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask25 : Nat := sunMask% [
  "g112/cg35/ag15/bbg16/bffffffbcbffbfefffdg141/bfffbg19/ag11/afbg11/efefbfbfbfffffffafbf",
  "eg55/9ffbg14/dffbg17/bffffffffbg25/bbg14/5g17/7fffffff8fffffffff7fb3g10/9ffffff7ffffcb",
  "ff7fffffff97g19/7g12/5ff7f5fff7ffffffff5ff7ffdfffddg23/7fff7f7g12/dg21/ddg12/5ff7fdfff",
  "7g14/dfffddffffffdfdg55/bbg16/b3g12/7g17/6ff7g26/afbg67/dfffffffbg15/dg19/bg19/bfabg16",
  "/bbg32/dg11/9ffdbfbfbfffffffffbfffafdg18/7f5g30/3fb3fffffff5g20/3ff53fb3g10/bg48/7g43/",
  "5fff7f7g15/7g356/5fffdffff7g14/7fffdg23/dg11/dg10/7g16/bffdg30/9fffffbfafffffffffeg16/",
  "dffefffffcfffbg25/ebcdg15/7b3fff7ffffffffbf6bffff6fd5ffffffff53g12/c5bf77bffffbb9bfffa",
  "ffff7g16/bbfbg12/dfffbg13/dfdb8fcfdfedffffffcf9g11/9fcdfffffffffb89g66/7f7g23/7feg17/e",
  "g23/bbg16/9bg58/9g27/abbbg48/efbbg10/efffffafbfffeffbffffffefag19/bbg30/3f739fffdf9g25",
  "/3ff3bffffbffffffbfbg17/"]

/-- Packed bitset 26 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask26 : Nat := sunMask% [
  "g112/e7g21/7g12/ag15/3g24/bcbffffe7fff7ffffffeg133/9fff9g31/afbg11/dfdfbfbfbfffffffbfb",
  "fffffffffefffdg63/bg18/bffffbbg139/7g12/dffffdfff7g43/7g17/7g11/dffffffffeg15/dfffffff",
  "f7g14/cfaf8dffffffcfdg17/abag11/bfffffffefffcdg11/bg12/bfff9bffffdfffffffffdfbg13/6g17",
  "/bfbfbfffffffafbg49/dfffffffff9fffdfffdfffffffbfbg53/bfebg32/bg17/dg15/bfbfffff9bf9ffb",
  "fffbfdg18/7f3g12/9g20/7ffff3ff5g20/7ff7bfbfffffffffbfbg48/7g11/7g31/7g21/7g124/bffbg17",
  "/dg32/bg26/dffag133/bg22/7g14/3fff9g23/dg11/dfbfffbffff7g16/bff7g41/7ffffffcf5g14/5ffe",
  "g14/7efafffffcffdffffffffabebg16/bbg14/eg31/cdbfbfbfff9fabefafafffbfffefffcdg119/7g21/",
  "7g18/eg21/7g19/e7g20/efabg17/bg18/afefafffffffag15/efffffffffef8fefffefffffffefeffdfff",
  "fffffbbbbg48/efbg23/afffffffffefbfffffffeg11/bbg34/9fffff9fffffffffdg19/bffffbbfffffff",
  "ffdfffffdfffffffff"]

/-- Packed bitset 27 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask27 : Nat := sunMask% [
  "g112/cg35/ag15/bg13/efffbfffffffcfffffefffdfffffffeg133/bfffbg31/afbg13/efbfbfbfffffff",
  "afbfffffbfffefeg230/7g12/dffffdg12/5fffffdfffddffffff5g16/7fffff7g11/7dg10/dg12/7f7g33",
  "/efffefffffffeg19/afag11/bfffffffefffeg11/9b8fdfffffffffbfff9bg30/6g29/afbfffff9f9g55/",
  "dfffdfffffffbg35/bg19/bfdbbfdfdg12/bg32/dg11/dffdbfbg11/bfffbfdg21/7f5g27/7f7ffffffff5",
  "g20/dffd3fbg11/bg92/7fffff7g140/bff7g17/dg14/3g17/bg14/7g14/aff7ff7g127/bf7g63/dg11/df",
  "7g25/bff56g29/1fffff7feff5ffffff5f5g14/7ff6ff7ffffff3ffff7afafffffcffdffffffffafc12f7f",
  "eg11/bbg12/bf6fffff6fd5g22/c53f3fbfff9fffffffafdf3fffefffcdg119/7efffeg73/efffeg23/bbg",
  "17/bg58/9g18/dffffffffafbbg17/bg30/efbg23/ag11/bfffffffeg11/b9g30/bfff9fffffdfffffffff",
  "dg19/bg11/bfbfdf9g13/"]

/-- Packed bitset 28 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask28 : Nat := sunMask% [
  "g112/eg27/77ffffffeg15/3g17/33f7ffffe7ffbfe7fff7ffffffeg133/bfffbfffffffffbffbffffffag",
  "11/bfag27/bfbfffffffffeg15/eg39/bfffffffffbg17/bffbefffffffbg15/efffffffffbg36/bffffag",
  "11/ag23/eg11/bfffffeg14/7g12/7ff7f7fff7g43/7g17/7g36/7ff7g11/3bfffffffffbg11/bg17/bbbf",
  "ffffffffbfbfffffffff7g27/bfffbg13/3ffbbg13/6g17/bfbfbfffffffafbg59/bg15/bfbg33/bfbg17/",
  "bfabg16/bg12/bffbg33/bfbfbfffffffffbfffbg22/7g12/bg13/bfff3fb3ffffaff7g20/6ff73fa3f7ff",
  "ffffffbfffffffffef67g13/7g21/7g43/7fff7f7g15/7g342/bg13/7ffffffff7g14/3fffbg37/bfffbff",
  "ff7g16/bg29/bffbg56/bg18/3eg16/7bg10/3bffffbg30/efbff7bfffffefefffaffff7ffefffefffffff",
  "ffaffbg12/bfffbg13/bfebafefefefffffffafag11/efeg13/bfffbfffffffefefeg12/7g40/eg21/7feg",
  "17/e7g20/effbg17/bg18/afefag21/efefffffffffefefefffefffffffeg13/bbb3g12/7ffff7g32/bg14",
  "/77fbfbfffefffffffffefffffffefeg11/bbg30/3f73bfffffbg25/3ff3bffffff7ffffffbff7g14/"]

/-- Packed bitset 29 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask29 : Nat := sunMask% [
  "g111/7f7g21/dg11/cg11/cfbg27/0fbff7ff7ffbff3fffefffff6g116/efefefffcfffffffbg24/dfffff",
  "fbg13/dfedbfffbfffeff9ffffffefffb9eg15/efff7fefff99fffffbg20/7f7fefffdcff7f9g11/5dffff",
  "bfafffd9ff7fffffffdfffffdfef7ffceg114/77ffdg11/dfdfffdg14/7g26/5f7fffffffffdfdfffff7ff",
  "fdfdffffff7ffffdffffefffeg12/dbffffdg16/3fbfffccffffdg17/aaaffff1ffffffbfffffffffcdeff",
  "ff5fffff7ffeffeffeffaffbffffbg14/dfbfffbfb9efdffd7g17/bfbfbg24/d7ff6fdg18/bg19/bffffff",
  "ffdffdfffbg13/dffdbg13/dffdg17/dffffeffffdg29/cg16/dg15/bfbfffffdcfdffbffdbfddfbg18/6f",
  "6df5g15/dg10/e7ffff2ff5ffffffff9g11/7ff7bfafffffffff2fbff7afcdf9efeffffff5fdfffffffffe",
  "ff6ffeffbffffffffdg11/cff6fffffeffcff7g20/efffffcfffffffdaffcf9fffcfdeffcg11/ee7fffeg2",
  "3/effffaffbffeebbffbg17/aag12/b7ffbfbbfffeeffffeffffe7f7g17/dfffdg12/efffffffefffff7f7",
  "g11/77e7ffbfffffe4edff2fefef76f7efecfdeg14/effeffag32/ag35/bfffffeg14/7ffffefef7f7ceff",
  "f0cg22/9fff7f2fefffccg16/ddefffffffffc5efbf8fafff6effffddff7ff5fffff7f7ffffff7ffffffff",
  "bg17/7ff7ffff7fffffd7f5g11/dff5fffffffff3ff7ffff7ffbffbffdffd7ffffdg221/7efeeeg31/efef",
  "eg21/77g11/7ffff6fe7ff6ff7g20/efedg11/bg20/efabafefbfbg13/dfedffffffffcfedefffefffffff",
  "efcffdg11/77ffded6fedf9fff9fbg32/bg13/efffffffffafffffffffefadb3fffdedg23/9g22/bfffffb",
  "g28/bbffffbfbg17/dffffff"]

/-- Packed bitset 30 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask30 : Nat := sunMask% [
  "g113/7g33/eg41/afbfffff7ffbffbfffeg124/efeg11/bg31/bg13/dffdbfffbg17/b9eg15/efffffeg45",
  "/9g17/bfafffdg11/dfffffdfeg120/7g17/dg45/7f7g17/7g22/eg39/7g11/dg17/aaaffffbffffffbfff",
  "ffffffcfeg10/7ffeffeffffffffbffffbg14/dfbg13/7g17/bfbfbg69/bffffffffdg38/dffdg22/eg34/",
  "eg16/dg15/bfbfffffdffdffbffdbfdffbg18/7f7ffdg27/7ffff3ff5ffffffffbg11/7ff7bfbfffffffff",
  "3fbffffffffbg21/eg29/eg35/efffffeg13/9fffeg118/eg37/eg29/eg10/eedffafeffffeg23/effeffe",
  "g74/eg21/ef7fffeg31/7fffeg23/eg11/efbfffag24/7g41/7ffffffff5g11/dff5g17/7ffbffbffdffdg",
  "227/7g36/efffeg21/77g18/e7g26/efedg11/bg20/efabffffffbg15/efffffffffdfefefffefffffffef",
  "fffdg62/bg23/bg11/bfffffffeg24/bg22/bfffffbg28/bbffffbg26/"]

/-- Packed bitset 31 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask31 : Nat := sunMask% [
  "g189/7fbff7ff7ffbff3fffffffff7g116/efefeg11/bg49/bfffbffffff9g10/b9eg15/efffffeg63/bfa",
  "g21/dfeg186/7g11/dfffff7g22/eg70/aaffff3ffffffbfffffffffefeg10/7ffeffeffffffffbg19/dff",
  "fffbg27/bfbg30/7g20/bg19/bffffffffdg24/bg13/dffdg17/dffffeg34/eg40/dffdfffffdg24/7f7ff",
  "dg27/7ffff3g23/7ff7bfbfffffffff3fbff7fffffbg11/dg18/bg71/affffbg21/efffffeg23/effffaff",
  "bg26/aag13/7ffbfbbg14/eg37/eg27/77efffbffffffefdff2fefff7ff7g21/efffffbg68/bfffffeg14/",
  "7ffffefef7fffefff9g23/9fff7fag35/dfffbf8fafffffffffdg56/7g20/dff7g17/7ffffffffdffdffff",
  "fdg258/eg43/efe7g26/efedg11/bg23/bg20/dfedffffffffdffdffffefffffffeffffdg86/bg19/eg47/",
  "bg34/bbffffbg26/"]

/-- Packed bitset 32 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask32 : Nat := sunMask% [
  "g111/7g23/dg11/dg52/bff3g126/efefeg11/bg31/bg15/efbfffbg13/effff9eg15/efff7feg10/bg22/",
  "7fefffffffffbg11/7dg30/effffdg119/dg11/dfdg18/7g26/5f7g21/dfdg16/eg17/bg51/baag11/bg16",
  "/7fffff7ffeffeffffffffbffffbg20/bfbbffffff7g50/7g40/bffffffffdg23/dg17/dg17/dffffeg34/",
  "cg32/bfbg11/bffdbffdg20/7f7df5g15/dg11/7ffff3g11/bg11/7ff7bfbfffffffffbfbfffbffdf9g11/",
  "dg18/bg35/7g35/affff9fffffdg116/eg24/dg20/efffff7f7g11/7fffffbg11/afffef7ff7efedfdg15/",
  "effeffag32/ag35/bfffffeg14/7ffffefef7fffefffbg23/bfff7fafefffeeg34/efeffffefffffdfffff",
  "dg14/7ffffffffbg17/7ff7ffff7ffffffff7g14/7g29/dfffffdg222/effeeg31/efffeg48/7g20/efedg",
  "11/bg20/efabbfefbfbg15/edg24/efeffdg15/dfdffeffbfff9g34/bg35/bdbffffdedg23/bg22/bfffff",
  "bg28/bbg24/dffffff"]

/-- Packed bitset 33 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask33 : Nat := sunMask% [
  "g147/eg41/efffffff7ffbffbfffefffff7g118/efeg11/bg31/bg17/bfffbg18/beg15/efffffeg63/bfa",
  "g23/eg186/7g17/7g22/efffeg65/aaag11/bfffffffffeg12/7ffeffefffffbffbg21/bg13/7g17/bfbfb",
  "g25/7ff7g40/bg73/eg34/eg74/6f6g29/e7ffff2g11/bg11/7ff7bfafffffffff2fbff7ffeffbefefffff",
  "f7g56/7g62/efffffeg23/eg16/bg17/aag13/7ffbffbfffeefffffffffeg37/eg29/efffffffffeeffffa",
  "feg28/eg95/7ffffefef7fffeg27/bfff7fag25/efffffffffefffbfafafffefffffffff7ff7g49/7fffff",
  "fff7g14/7g17/7ffbffbg270/eg43/efe7g26/efeg12/bg20/eg25/efffffffffefffefffefffffffeg17/",
  "7fffef6g43/bg13/efffffffffeg19/eg47/bg34/bbg31/"]

/-- Packed bitset 34 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask34 : Nat := sunMask% [
  "g110/bff3g18/df75f3ffffffdffdbfffffffffdddfff3g11/77f7df75f7ffffffff7ff7ffd1f3g122/aff",
  "fcfcfebffafff9fbfbfcfdffbffffffcfcg15/bfbg11/dfef9fbfbfffffffafbfffef9ffbeg13/efefffef",
  "ebffeeffffbbfbfffefbffffffffbfbfffefefffefffffbg12/eg22/efffffefeg119/d7fffddfffffffdf",
  "fddddff5d7ffffff7ff7ff7g11/5g14/5f7fff7f7ffffff7ffff7fffdfdfffffdfffffffffb93g14/bf9b6",
  "fd6f3g12/efffc7ffffff7f3g17/aaafffffff7fffb7ffffffeffecg11/dfcfdcfbeffeff9fbffbcfdfd3g",
  "12/dfbf9bffd7ff7g29/afbff7ffbf93g32/bfffdfffd9ffffff9f9fffdfffddffdfdfbfbg11/dffddffff",
  "dffffffbfbfffbfbg17/addbefeeebffabffffbbfbefdcg10/acffffefddffffffffdg15/bfag11/bfffbf",
  "d9dg19/5f5df5g15/5f1ffffff5fd7ffff3ff1ffffff9f9g11/5ff51f3ff5ffffff3fbfffbfdg18/df1fff",
  "cf5fffff7fffdfbfff4f3fffffffff4afffffbg22/7e7g16/bffffcb1fffceg117/aff37ff9f1efabfbfff",
  "fff6f7df1ffffff0fffffdfefffff7dff1f3g11/7ff55ffffdffffffaf2ff7ef7df7efedfdfffffffff3f3",
  "fffefbeffafbfffffbeffffbg39/ef7fff6f7ffffffafffffefffffeg15/bf7g20/cg11/cff7ffffffffeg",
  "17/ddg22/efffffdg10/b7f1ffffff6ffefffffbffff56f1ffffff5ff6ff6faff1ffd7ffff5g12/6f7ff66",
  "f7ffffff7ffff7efaafbffcefdffffffffa3c97f5bdfffffff9fbb994f56f1ffffffefefffff6fc5g20/5f",
  "c51f37bfffffffefafafff33d1effeddg119/7effeeg15/76f7g12/efffeg21/76g18/effffff7g14/efab",
  "cfcfc9g10/9bcfdfffffffffcfdfffefefabffcfdf9g13/dfcdg12/efffefffffffefcffdffffffffa999f",
  "ff9d9ffeffffff9fffffddg21/edffffbg14/dg20/b9bbfffdcdfffffffffdb9g22/d9ffffffbffd9fffff",
  "9fffffffffdg19/bg11/bfffddddg12/"]

/-- Packed bitset 35 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask35 : Nat := sunMask% [
  "g160/dg19/dg149/cfcfefffffff9g19/cg29/dfef9fffbfffffffafffffffdfffeg13/efefffefeffffff",
  "fffbg23/efeg45/efffffefeg227/bg15/bg21/efffeg27/bfag11/bfffffffefffeg11/dfcfdfffffffff",
  "9fbffbg18/dfffdg37/bfbff7ffbf9g33/bg17/dfffdfffdfffdfdg15/dg23/bg17/efdg15/bffbg20/efd",
  "dg24/bfag11/bfffbfdg21/5f5g38/5g20/dffd5fbffdffffffffbfffffdg55/eg29/e7g146/bfff7g35/d",
  "fffffff7g20/d5ffffdffffffafaff7ef7g127/bf7g35/7g27/dg39/bff1g36/6feff5ffdg20/7ff7ff7ff",
  "ffff7ffff7efafffffcffdffffffffafc97f7g11/bfbbg14/efffff6fd5g22/e71f3fbfffffffefafafff3",
  "fdfefffddg119/7efffeg101/bbg17/bg28/dg17/ddg29/dffffffffaf99ffffdg39/eg20/dg20/bffffff",
  "fcg11/b9g34/9fffffdg29/bg11/bfffdfdg13/"]

/-- Packed bitset 36 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask36 : Nat := sunMask% [
  "g135/dg11/dg11/dg16/77f7fff5f7g17/7g126/efefeg11/bg47/efbfffbg13/effffbeg13/efefffefef",
  "ffeefffffbg22/efefffeg41/efffffefeg245/bffffeg46/baag11/bg31/effeffbffffbg122/bfffffff",
  "fdg23/dfffffdg33/dfffffffbg15/eg11/cfffffffdg24/bfbg11/bfffbff9g20/7f7df5g15/dg11/7fff",
  "f7ff5g24/3fbff5ffffffbfbfffbg57/ag29/eg23/b9ffffeg142/dg44/7ffffdg12/effff7effdfdg15/e",
  "fffffeg59/7ffffffffbg29/7g32/cff7ffffffffeg17/dg23/efffffdg13/dffffff7ffffffffbg17/7ff",
  "7ffff5g21/7f7fffff7g23/dg228/effeeg16/eg14/efffeg48/7g20/efebg11/bg20/efffffeg19/edg24",
  "/efeffdfffffffffdfdfff9f9ffeffffff9fffffdg23/dg40/b9bbfffdeg46/dbg35/bg31/"]

/-- Packed bitset 37 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask37 : Nat := sunMask% [
  "g144/dg185/cfcfebffffff9fffffeg47/9fffbg15/dffbeg15/eg18/bg20/efefffeg41/efffffefeg245",
  "/bfeffff3g12/effff7g26/bfag11/bfffffffeg15/dg13/9ffffbeffff3g12/dfffdg45/bff3g41/bffff",
  "ffffdfffffffddffffdg24/dg14/bg19/dfefefebg11/beg19/efddg24/bfbg11/bfffbfdg21/5ffff5g17",
  "/3ffffff5g10/5g24/3g17/bg46/bg10/bg54/bg126/7ffff1g12/effffbffffff0fffffdg29/5ffffdg12",
  "/effff7effffdg120/7g106/dg23/7g12/6feff5ffdg26/7g20/cffdg10/cd7f5g27/efefffff6fddg24/5",
  "g13/efffff7fdfefffdg121/efffeg18/7g65/7g23/bg10/9bg12/dg15/dg48/dg10/ddg86/bfbbffffcg3",
  "6/bffffffbfff9fffffdg29/bg11/bg19/"]

/-- Packed bitset 38 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask38 : Nat := sunMask% [
  "g113/7g34/bg15/3g18/7f7g11/7fffffbg126/efefefffffffbfffbg31/bg13/dfefbfffbfffffffag10/",
  "beg15/efffffeg10/bfffffeg18/efffffffffbg43/eg120/7g17/dg18/7g26/7f7fff7f7g11/7g11/dfff",
  "ffffffbbg22/eg18/eg27/aaag11/bg11/eg13/efdfffffffffbffffbg20/bfbbffffff7g91/bffffffffd",
  "ffffffffbg11/dffdfffffdg32/bffbg21/eg11/eg16/dg15/bfbg11/bfffbfdg21/7f5g30/7ffff3ff5g2",
  "4/3fbff5ffffff3fbfffbfdg54/eg55/9fffeg118/bff3g38/eg11/bg14/7fffffdffffffffaff7ff7g127",
  "/bf7g35/7g67/b7f5g15/bfffffeg11/6ff6ffff3ffffffff5g12/7f7ffeff7ffffff7ffff7efaefbffcef",
  "dg227/7efffeg16/eg18/eg21/77g18/eg21/efabefcfeg12/bg14/dfffffefabffffffbg15/eg25/efcff",
  "dffffffffbbbbg15/bg34/bg35/bfffffffeg11/b9g34/bfffffbfffffffffdg19/bg15/dffdg12/"]

/-- Packed bitset 39 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask39 : Nat := sunMask% [
  "g112/e7g17/bfff7ffff77ffff7eeg15/3g17/bbaffffee7ffffe7ffb6fffff6eg127/efffffbfffbg19/a",
  "ffffbffffffbfeg15/bfffbg19/eg15/efffffffeg29/efbfffffffffeg17/bfbfefffffffafffffefffff",
  "efffeg118/7f7g21/7ffff7g35/7ff7g17/7g15/7ffffabafffffffeffag12/7ffffb3fffffffef2f2ffff",
  "fffeg19/aaafffff7fffffbfff37ffef6f6g10/7g11/affbfffbfffff7g10/a3g13/6g17/bfbfbffffe7fa",
  "g20/77g29/7fffffffff3fff7f7f77ffffff7f3g11/7g23/7fffff7f7g11/eg34/eg71/7fbffffff6fffff",
  "bffffffff7ffffbffbffa7ffff2ff3ffffff2g13/6ff7bfafffffffffafbfffffffffef67fffff7fffffff",
  "7ffffff7ffeg11/7g11/6ff7ffff7ffffff7g16/7fffefffffeg11/6fffffefffff7ffffff77fffffffffa",
  "fbfffffffff77fffff3bffaaafffaffbffffffff3g17/aabfffef7fffbg12/66ffff77fffeg35/abafffff",
  "efffffffffbg13/effffbbffffeefffafeffffeg17/3g29/3g56/ag14/7ffffffag22/7ffffff3fffffff3",
  "fff2g23/6g11/6fbfffaffff7fffff7fffff7ffffbff7g26/3ffbffbffffffff7ffffffff7g14/7g11/7ff",
  "fff7ffbfffff7g12/bag10/affffffbg11/bg35/efbfffbffffeefefffafffffffeffeefffffffffaffbg1",
  "6/bg15/aaafefefefffffffefag11/eg11/eeffffafbfffbeffefeeeg11/77g21/77g13/efefeg21/6feg1",
  "5/ef67g20/efebffffffeffffbfffffbg18/efefeg21/efefffefffffefefefffefffffffeg13/bbb3ffff",
  "ff6g41/efag13/67fffbafffefffffffffefbfffffef6g10/bbbg22/7fffffffff733fffffbbg20/7fffff",
  "fbbfffff77ffffffff77g14/"]

/-- Packed bitset 40 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask40 : Nat := sunMask% [
  "g112/eg22/7ffff77ffff7g17/3g17/bbaffffee7ffffe7fff6ffffffeg127/efffffbfffbg19/affffbff",
  "ffffbfeg39/eg15/eg39/bg27/bfffefffffffbg15/eg120/7g21/7g43/7g17/7g20/abafffffffeffeg17",
  "/bbfffffffffbfffffffffeg19/aaag11/bfffffffef6feg10/7g11/affbfffbg16/abg13/6g17/bfbfbff",
  "ffeffbg61/bg17/bg55/eg34/eg73/bg12/bg13/bffbffffffffaff3g20/6ff7bfag11/bfffffffffef67g",
  "13/7g21/7g19/7g23/7fffefffffeg11/7fffffeg13/7g28/bbffaaag15/3g17/babfffeg19/eg227/bg22",
  "/7g14/3fffbg37/bfffbffff7g16/bg29/bffbg56/bg18/bag17/bg11/bg35/efbfffbffffeefefffaffff",
  "fffeffeefffffffffaffbg16/bg15/eaafefefefffffffefag11/eg11/eeffffffbffffeffefeeeg12/7g4",
  "0/eg21/7g19/e7g20/effbg17/bg18/efefeg21/efefffffffffefefffffefffffffeg13/bbb3ffffffeg4",
  "3/bg14/7fffbbfffeg17/efeg11/bbg32/73bfffffbbg27/bbffffff7ffffffff77g14/"]

/-- Packed bitset 41 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask41 : Nat := sunMask% [
  "g135/7ffff77fffffeg41/efffffff7ffbffffff6g128/efffffffffbg31/bg41/eg15/eg37/efbfffffff",
  "ffeg17/bfbfefffffffag15/eg142/7g43/7g17/7g15/7ffffffeg10/ag58/aaafffff7fffffbfffffffff",
  "eg12/7g11/bffbfffffffff7g11/3g13/6g17/bfbfbffffe7g22/7g30/7fffffffffbfff7f7ff7ffffff7g",
  "13/7g23/7fffff7g13/eg34/eg95/7ffffbffbffefffff2g23/7ff7bfafffffffffbfbfffffffffef67fff",
  "ff7g17/eg11/7g11/6ff7g11/7g20/efffffeg11/7fffffeg35/77fffffbbfffeeg15/3g17/aaffffff7g1",
  "7/6ffff7ffffeg37/eg29/eg10/eg11/eg126/eg22/7ffffffbfffffff7g27/eg11/7fbfffaffff7fffff7",
  "fffff7g37/bg11/7ffffffff7g14/7g17/7ffbg258/7g14/eg43/ef67g41/bg20/eg25/efffffffffeffff",
  "fffefffffffeg23/6g41/efag13/effffbbfffeg19/eg46/73g34/bbfffff7g25/"]

/-- Packed bitset 42 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask42 : Nat := sunMask% [
  "g113/7g21/7g11/eg16/3g24/efffffff7fff6g134/efffffffffbg19/bffffbffffffbg17/bfffbg19/eg",
  "15/eg71/efffffffbg15/eg120/7g21/7g43/7g17/7g22/ag10/eg28/3g29/aaag11/bfffffffffefeg10/",
  "7g11/affbfffbg17/bg13/6g17/bfbfbfffffffag61/bg17/bg55/eg34/eg73/bg12/bffffffff7g10/e7f",
  "fff2ff3g20/7ff7bfafffffffffafbfffffffffef67g13/7g21/7g11/6g31/7fffefffffeg11/7fffffeg2",
  "3/afbfffffffff7g10/beag15/bg17/aaffffeg18/6efffffffffeg37/eg15/bg13/eg10/eefffafeffffe",
  "g126/ag22/7g14/3g27/eg11/efbfffaffff7fffff7g10/bff7g41/7ffffffff7g14/7g17/7ffbg236/7g2",
  "1/7g40/7g19/e7g20/efebg17/bg18/efeg25/efffffffffefefefffefffffffeg13/bbb3ffffff6g41/ef",
  "ag23/eg11/bfffffffeg11/bbg34/bg34/bbg31/"]

/-- Packed bitset 43 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask43 : Nat := sunMask% [
  "g112/e7g21/7ffff77fffffeeg33/bbbffffeefffffe7ffbfffffffeg127/efffffbfffbg19/ag11/bg41/",
  "eg15/eg49/eg17/bfffefffffffag11/eg122/7f7g21/7ffff7g35/7ff7g17/7g20/efefffffffeffeg12/",
  "7g15/7g29/eeefffff7fffffffff77ffefeg12/7g11/affbfffffffff7g10/b3g13/6g17/bfbfbffffe7fb",
  "g51/7fffffffffbfff7ffff7ffffff7g37/7fffff7g13/eg34/eg73/bg29/bffbfffffaffbg20/7ff7ffag",
  "11/bg11/67g13/7ffffff7g14/7g26/7g16/7fffefffffeg11/7fffffeg13/7g21/77fffffbbffbaag15/3",
  "g17/baffffff7g17/6g227/bg22/7g14/3g27/7g11/7fbfffbffff7g232/affbg16/bg15/aaafefeffffff",
  "fffefag29/bfbfffbfffefeeeg12/7g21/7g16/eg23/eg17/ef67g20/efffffffffeg67/eg15/eg13/bbf3",
  "ffffffeg57/e7fffbbfffeg17/ef6g10/bbbg33/7fffffffbg20/7ffffffbbfffff7fffffffff77g14/"]

/-- Packed bitset 44 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask44 : Nat := sunMask% [
  "a0916fa0810fffffffa0f518a9c5f8ffffffaff3fae4cf4ce4c54cb19519a29528f2c109a1abfcbaabaaa3",
  "bf2aa18f0fecfdccf0a10e048f01000100ffffff888d888045f0ffffff4f0b02ffffff4445442233220055",
  "00f2010181230498a988232f2245454f88f988304f22g108/8889ab8a89aaffffff888dfa88cdfaffffffc",
  "fcffeffffffdfcfee8a99aa9f9dbbfecfef99bbae9889aaafafbe9999bf888daacccdeefcfd4df2ff2afff",
  "ffff2fd08f1fdf9fffffffffbfbf4ffccf4fd4df2fd0afffd08f2f909f1fb0cfcfdccf3ffaaf1f90ffcf9c",
  "8f1fb1b0fa50f00010fffffff00250f806dffffffff2f272f4c4fff44454f20310f00150ff201ff81234f9",
  "8898f676f6fff114f8fc98fa2232f4ccd650e0900ffffff0c05818845f1ffffff0f03f24c4f444c4d44081",
  "10008150fff01f10923449889882b2f220f012f8889880f0f02f2e3b3266322ffffff2f27a3a267f2fffff",
  "f2f232266fff6fffffff63322323722f223232f2326faabaaf33f3bffffffaafbaa262322999f9b400102f",
  "fffff1115138ccdfaffffffff4746444f46e667f64011f2ff1f06f20103ffffff98898a232f62131f1f999",
  "dfb666766ccfd47aaf984ffffff880d20884df0ffffff8f4f02cf4f44cc5d54aa3b2a881d00fb0901ffef4",
  "4f88988ab2f2a89190fffffff8c89f2cccddf8a8fc8ffffffaa8d8898cdg14/dccfcccfcdccf899888f9dc",
  "9fa8bc989ab8c9f8988ebaffa89cdaf88898888898af191f17951f1g12/b155f1ffffff3f33f375fff57ff",
  "7f73111f1315df3f31ff131b3fdffffff333fff319fffb99bfbbfb9fb5ddf4fdccfdcffffff4c4544cf45f",
  "4ffffff4f474fcc4ff4ffffff4cf7cc6c55c4ff4545fdefccdccdce6f6f6efd454fcccddc5d555g109/339",
  "ff1001ff0ffffff444ff4804ff0ffffff0f1ff2dfdffd464ffc001ff1001ff2f2fff901fff4dfcffd2f2ff",
  "3676fff8c8ff8000ff600f3010483f1ffffff0007a18247f1g12/444f45444f45001301889f8fffffff012",
  "315999b99232f6305430f999bb9f00f1340ff1f22fb3fffffff44ff5fe5f5ffffffff4ff31f55ff5f44f75",
  "ff2f33f88fdfff3f11f01f3ff9af99f67ff7f63f35f88f99f00f11f199f310ff300ffffff4f07008047f0f",
  "fffff0f2322eccfcc544744445f44fffffff2f303456744f88b88232f22ffffff8fcbf8000342028141000",
  "100ffffff3627228f47f0ffffff0f5342544f54ffffffff1100041500f301810127049d99f9232f2201010",
  "f88f9880801f25391115ff111ffffff511519d1f5f1ffffff5f5393555f55f55555551511fffffff39119f",
  "fffffd9b999ffffff73f33fd999fbf1f113deb989e2332affffff421500f255f0ffffff4f9302567ff54f5",
  "544ffffff571711f63141473304ffffff633f2243510fca9989421902d9f999ffffbbfffffff9fd9bg12/d",
  "ffb9bddffffdffdddd9f99fd9ff99fbfb99d9fbfdd9f99dfbffbbf9f99fddfddddff99b44a10950018cfff",
  "fff402508c045g12/4effffff44454e4f110844554cf21109c9af8cf88d88ffffff51010fc8898844454e2",
  "1c529g12/354f01b1f5f0ffffff2f630f654f4f65656421d900655544ffffff217304f9c98863ef2221410",
  "ffffffff56102"]

/-- Packed bitset 45 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask45 : Nat := sunMask% [
  "a0912fa0810fffffffa0f518a1c5f8ffffffaff3fae4cf4ce4c54cb19119a29528f28109a1a3fcbaabaaa3",
  "bf2aa18f0fecfdccf0a10a008f01000100ffffff888d888045f0ffffff0f0302ffffff4445442233220015",
  "00f2010101230498a988232f2245454f88f988100f22g108/8889ab8889aaffffff888dba88cdfaffffffc",
  "fcffeffffffdfcfee8a99aa9f9dbbfecfef99bbae9889aaafafba9999bf8889aacccdeef4fd4df2ff2afff",
  "ffff2fd08f1fdf9fffffffffbfbf4ff4cf4fd4df2f90afffd08f2f909f1fb0cfcfdccf3ff2af1f90ff8f98",
  "8f1fb1b0fa10f00010fffffff00250f8065ffffffff2f232f444fff44454f00310f00150ff201ff01230f9",
  "8898f676f6fff110f8f898f22232f4cc565080100ffffff0805018845f1ffffff0f03f24c4f444c4544081",
  "10008150fff01f10923049889882b2f220f012f8889880f0f02f2a333222322ffffff2f2723a267f2fffff",
  "f2f232266fff6fffffff23322323722f223232f2326baabaaf33f33ffffffaafbaa222322999f9b000102f",
  "fffff11151388cdfaffffffff4746444f466667f60011f2ff1f02f20103ffffff98898a232f22131f1f999",
  "9fb666766ccfd4788f900ffffff880d20884df0ffffff8f0b02cf4f44cc5d54aa3b22881d00fb0901ff6f4",
  "4f88988ab2f2289190fffffff8809f2cccddf888f88ffffff8a8d8898cdg14/dccfcccfcdccf899888f9d8",
  "9fa8b8989ab8c9f8988abaffa8989af88898888898af191f13111f1g12/b155f1ffffff3f33f375fff57ff",
  "7f73111f13115f3f31ff13133f5ffffff333fff311fffb99bfbbfb9fb5ddf4fdccfdcffffff4c4544cf45f",
  "4ffffff4f474f4c4ff4ffffff4cf7444c5544ff4545fdefccdccdce6f6f66fd454fcccddc5d555g109/119",
  "ff1001ff0ffffff444ff4804ff0ffffff0f1ff2dfdffd464ff4001ff1001ff2f2fff101fff4dfcffd2f2ff",
  "3676fff888ff8000ff200f3010003f1ffffff0007218247f1g12/444f45444f45001301889f8fffffff012",
  "315999b99232f2301030f999bb9f00f1300ff1f22f33fffffff44ff5fc5f5ffffffff0ff31f55ff5f44f75",
  "ff2f33f88fdfff3f11f01f3ff9af99f67ff7f03f31f88f99f00f11f119f310ff300ffffff0f07008047f0f",
  "fffff0f2322cccfcc544744445f44fffffff2f303456744f88b88232f22ffffff8f8bf8000302008101000",
  "100ffffff3227228f47f0ffffff0f1302544f54ffffffff1100001500f301010123049999f9232f2201010",
  "f88f9880001f25191115ff111ffffff511511d1f5f1ffffff5f1313555f55f55555511111fffffff31111f",
  "fffffd9b999ffffff73f33fd999bbf1f113dab989623322ffffff421500f255f0ffffff4f1302567ff54f5",
  "544ffffff531711f23101433304ffffff633f2243110fca9989421102d9f999fbfbbbfffffff9fd9bg12/d",
  "ffb9bddffffdffdddd9f99fd9ff99fbfb99d9fbfdd9f999fbffbbf9f99fddfddddff99b40a109500108fff",
  "fff402508c045g12/4effffff44454e4f110844554cf21109c9af8cf88988ffffff51010fc8898844454e2",
  "1c121g12/314f01b1f5f0ffffff2f630f654f4f656564215100655544ffffff217304f9c988236f2221410",
  "ffffffff16102"]

/-- Packed bitset 46 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask46 : Nat := sunMask% [
  "bbg24/dg19/ddffdfcfffdfdfaffff8g13/bbffeefbfabbb8fag11/cfffbfbbg12/bf9f99dffffdfffffff",
  "fbfbbg10/dffffffff9df99g13/9bf9dfbbfbbdddg339/dfffdg13/4f7fdfd7g10/6f7fffdffffff55fdff",
  "dffdf7f5fdg13/dddfdf67g17/7fffffdfffdg16/99fffffdg11/bfdffddfdffffffffddg19/9ff9dfbfff",
  "bg126/bbffbbg12/7f7fbbg14/6fe6fffffff7fffff7ffffff7fbg13/bfffeffbffeabbg16/dfffcg36/bg",
  "10/dffffffffbff9ag13/bff9effffffdbg15/ag110/9ff5g20/5ffdg17/5g14/5ff7g60/5f4fcfdf5ffdf",
  "fffffff7fefdffff7g10/ddffdfddg12/dfdfcfffffffffcfcfffffff5fffdg109/33dg15/4f6ff6d75fff",
  "ffffffafbffedfffffff5ffff55ff721dg17/dfffffbff7efefffffffff55fffeg108/45ffbg13/4ffffff",
  "7g10/6fffbg19/bg17/dfffdf77ffffefffdfffffffc5ff9f7d9fb5g12/dfcffcd75ffdffffff6f2fa6fff",
  "fffff5ffff55ff5g24/efbfaeg12/e7ffeeff9fdg13/bfafabg16/efdffffdffffffffdffdaf9f99g12/9f",
  "9ffdffffab8f8fafffffffeffffb7f9f91g30/7ffff37g12/ddfd5g19/bffbffffffffbffbffffffff9ff9",
  "bffbf89g12/7f9fb5ff5fffffffff6fbfa2fffff5ffdfcfffffff771f91g18/73ffb3ebg10/e3ff9afbffb",
  "bg16/9bg16/bffdffffffffdffdffdffdffdg20/bfffff9ffdg13/4ffffdg12/df7ffcd77g22/ddfffff5f",
  "fd6d5ffcg13/dfffcffffffdddfffffffff45fffea1cfbbg12/3f4f93g12/2f6fbf7dffdff57ffffdffdf6",
  "55fd6g13/9dfdef3fff2g13/7ffba"]

/-- Packed bitset 47 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask47 : Nat := sunMask% [
  "g46/dg11/dg35/bg467/dfdg11/7g12/dffdffdffdf7g42/7fffffdg20/dg20/dffdg32/dg136/bfffbbg1",
  "2/7fffbg18/7g48/bbg20/dg36/bg22/9g17/bfffffffdg130/dg23/dg107/dg12/dffff7g30/dfffdg11/",
  "dg11/dg325/ddg23/7g10/7g23/bg23/7g18/5ff9ffdfffdg53/5g160/bdg30/7ffff77g12/dfff5g31/bf",
  "fbg18/bg85/bg11/bfffffbffbbg16/9g17/bffdffffffffdffdffdg32/9ffdg31/dfffffd7g33/d7dg21/",
  "dg19/7ffffbbffbbg12/3fffbg13/7fffbffdffdffffffffdffdg20/9ffdffffff7g18/"]

/-- Packed bitset 48 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask48 : Nat := sunMask% [
  "g50/dfcg12/bg22/afffcg19/bg19/dg15/bbg10/dg11/9bg22/bbdfdg339/dg17/5f7fffdg11/6f7g11/5",
  "g33/6g239/bfffbg15/7fbbg65/bbg17/dfffcg36/bg22/beg17/eg161/dg17/dg80/efeg15/7ffffffff7",
  "g34/efffffffffefeg139/5ffff6dg11/affffedg46/7eg125/cfffbg35/bg41/df7fffffeg19/dg15/dfc",
  "ffddffffdffffff6ffff7ffffffffdg59/dfdg13/bfefabg16/efdffffdg32/dffdffffeb9fffbg17/bg31",
  "/7ffff77g51/bg17/ag17/bg13/efffag11/eg11/bbg24/eg21/bg17/9bg16/bg11/dg41/dg13/cg23/dg2",
  "5/dg14/cg17/cffffffdfdg15/afdfbg13/3f4f93g12/2f6fbf7g37/dfdefffffag18/"]

/-- Packed bitset 49 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask49 : Nat := sunMask% [
  "g58/dg35/bg445/dg23/dg11/7fffffdffffff5g274/bfffbg17/bg26/7g28/bg11/bbg16/dfffdg59/9g1",
  "7/9fffffffdg154/dg96/7g10/dg12/dg21/dg13/dfffdg11/dg145/dg11/bfffffdg173/ddg38/bg37/df",
  "ffdf77g63/7g17/5g52/dg17/bg24/dg30/bffffdffffffbfffbg17/bg31/7ffff77g12/dffd5g31/bffbg",
  "17/dg17/bg17/bffffffdg43/bg17/bffbg17/9g17/bg11/dffdg35/9ffdg37/dg34/dfdg17/dfffdg24/b",
  "bffbg13/7fff9g13/3fffbf7dg11/dffdg20/9ffdff7fff7g18/"]

/-- Packed bitset 50 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask50 : Nat := sunMask% [
  "g88/bfffffbg37/dg27/dg29/dfffffffdg359/7fffdfdg11/7g15/dfffffdf7g17/dfffdf7g243/bbg16/",
  "bbg17/7g48/bg21/dg36/bg10/dg11/bg156/dg23/dg107/dg17/7g10/dffffffdg16/dg11/dg355/5g41/",
  "bg17/dfffff7g28/5g17/dfffffdg29/5g52/dg37/dffffdg11/dg18/dffffdg28/b3g30/7ffff77g39/bg",
  "11/bg17/bbg16/b7g16/bffffff7g12/7fffbbg22/b3g22/bbg16/9bg16/bg11/dfffffdg67/dffffddg34",
  "/d7ffffdg17/dffffffdg21/bbg12/3fffb3g12/7fffbfffffdg11/dg23/dffffff3g18/"]

/-- Packed bitset 51 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask51 : Nat := sunMask% [
  "ffffffffdfcg11/dfffdg14/ag10/dg11/eeffffffffag11/bfeeffcfffffffceffffffdfdfddg18/dfdff",
  "dffffffdfffdfffffffffdfdg24/dg12/dfdfffdfffddg114/afefafcfcfefffffff9fdffbdfdffbffffff",
  "cfcffeffffffffcg14/bffffff9g11/afefbe9fdfffcfcfeeg114/cfefff5g11/5f7fffdg11/6f6fff6f5f",
  "ffff4g21/cf6fffffffff6f6fffff5g127/bb6f7fe7ffffffbf3fb3ff7ff3ffffff6f7fe6effff7g16/b3f",
  "fffffbfbfaeg10/bfffffffefffeeffffffffdfdfcfcfffffffff9fdf9bdfdffbg12/dfdfdfffeg13/97g1",
  "8/bfeff6bfdfbg13/dfffcfeg13/9ffbdffffbffffff8fdffadfdfdfffdfdg11/eag10/eeffffffafbffea",
  "fbg129/7f7ff5g14/7ff1ffffff7f7ff77ffff5g24/7fbg11/3g85/eg151/bffffb7ffff5ffffff5ffff5d",
  "ffff1ffffff0ffffadg22/2ffffff4ffff4ffffffaffff7efffffcffffdg114/dfffbg13/7g21/9f7g41/7",
  "fffffffffdfdfffdfffffff9f9ff95g11/5f5ffdff5ff1ffffffaffffbefcffdff5g21/df7ff5ffffff3f2",
  "ff7ffffffffcffdffffff8f8fc96f4fcfffffff3f3fbbg12/efdfcfff6fddg24/5f6fedffffffafafafdf3",
  "fdg121/dffffdefffefffffff5fdff5ff5ff5g12/5f7ff7g17/7ffffff4f7feg13/efffffcfdfeg11/bbg1",
  "6/9bg12/dfffdg11/dg11/99g22/bfffffffdfffddffffffffaf99ffffdg29/deffffffffcfdg11/ceffff",
  "ffefafbcg14/9f9fffdfcfffffffbfdfb9g23/9ffffffbfff9fffdfdg17/ddffffffbfffbg13/bfffbg13/"]

/-- Packed bitset 52 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask52 : Nat := sunMask% [
  "g52/dg21/ag13/efffcfffffffceffffffffdfdg19/dg27/dg37/dfdg363/dg11/6f6fff7f7fffff5g21/c",
  "f6fffffffff6feg205/eg19/effffeg118/cg47/dg12/ag23/ebg167/7ffffdg24/7g275/dg11/afffffdg",
  "46/7efffffdg123/bg35/bg43/7fffffffffdfdfffdfffffffff9ffdg41/dffdg21/df7g11/aff7fffffff",
  "fcffdffffffff9fddg30/efffefff7ffdg40/efdfffdg233/bg47/dg11/ddg22/bfffffffdfffddfffffff",
  "fbf9dg46/dg11/deffffffefbfbg17/9fffffcg43/bfffbg31/bfffbg31/"]

/-- Packed bitset 53 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask53 : Nat := sunMask% [
  "ffffffffdg17/dg61/efffcfffffffdg31/dg11/dg55/dg131/cfeg15/dg11/cg47/efffffdg343/bbg23/",
  "7g12/effff7g26/bfag11/bfffffffeg15/dg19/dfdg85/dg33/dg188/5g17/7ffffff7ffff7fffff5g24/",
  "7g256/b7ffff5g30/dg29/5ffff5g12/efffffeffffdg118/bg108/dg20/5ff7ffffffefffffeffffdg24/",
  "df7ff5g20/cffdg10/dd6f4feg25/efffcfff6ffdg24/dg13/efefffffdg126/defffeg15/5ff7g12/5f7f",
  "f7g42/efffffefdfeg11/bbg30/dfffdg47/bg12/dg10/99g34/dg53/9fffffcg43/bfff9g35/bg13/bg17",
  "/"]

/-- Packed bitset 54 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask54 : Nat := sunMask% [
  "g26/dg14/bg32/ag13/efffcfffffffdfffffffffdg21/dfdg65/dg559/bg59/bbffffffbfffeg11/bffff",
  "fffeg160/bg23/bg192/7ffffdg24/7g251/bg23/dg17/dg22/7g24/efffffeg123/bg35/bg59/dfffffff",
  "dfdg23/5fffffffffeg10/dg24/df7g11/ag11/cffdffffffffdfdg31/efffeffffffdg24/dfefeg11/eff",
  "fffdg233/bg59/ddg22/bg12/dg10/9g59/dg29/bfffffcg43/bfffbg35/bg31/"]

/-- Packed bitset 55 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask55 : Nat := sunMask% [
  "g112/dg19/dg25/dfdg37/dfdg141/bffffbfffffbffffffefeg33/bg13/efffbfffffefeg337/bbg14/7f",
  "f3fffffbg12/effff7g26/bfag11/bfffffffefffeg25/bffffbfffffbg64/bg17/dg19/dffffbg12/dfff",
  "dfffffdg37/bg172/5g24/7g13/bg242/bg12/5ffff5fffffbffffff0fffffdg29/5ffff5g12/eg129/bg1",
  "3/7g91/bff9g12/7g10/bg12/efeffdffdg21/df7ff5g20/cffdffffffffbfc9g12/3f3fbbg12/efdfcfff",
  "6fddg24/7f7g13/afdf3fdg163/7f7ff7g64/bbg16/9bg12/dfffdg11/dg48/dffffffffbf99g44/eg41/b",
  "f9fffffcg36/bffffffbfff9fffffdg29/bg13/bg17/"]

/-- Packed bitset 56 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask56 : Nat := sunMask% [
  "ffffffffcf6g15/dg14/affff7fffdfceg20/eg13/afffcfffffffdffffffffddfbf777f77g12/df7fffff",
  "ffff7fff33ffffff75ff55fffffff9ff99g18/73ff33dfdfff99fff9g330/cfffff477g15/df7fffffffff",
  "6f6fffdffffff55g23/6fffffffff67eg135/efffeg25/afffaag19/bffbbffffffafffeffffffffbffbbf",
  "ffffffbffbbffffffbbffbf777f77g37/7fff7g10/3g20/bfffbbbg16/dfffcfffffc6g12/dg15/23dffff",
  "7g16/b2g10/7fffff9ffffffadfff9g132/dg14/dg15/7ffffd7g12/1g10/7g11/73fffff9dfffffdg17/e",
  "g73/efffffffffeg123/bfffff5ffff7g12/dg11/affffedfffff6ffffeg11/6ffffff0fffffdg10/7efff",
  "ffdg17/55dff5g14/7g21/755f55fffffff9ff9fffffff7f7fbfd9df9f73ff7fdddfdfd9dfb9fffffff9ff",
  "bg35/3fffffffefffdg25/dfff9f67ff7fefffffdfffdfffffff9fdfbfdfffdg13/df5fffffffffaf6f26f",
  "ffffdff5ff4g18/df7f5fffffffefef26ffffff9fdffdffffffffdfdfefdfccg24/efffeffffffdg24/dfe",
  "fcf9fdfffffffea9fdf9g13/dbdf9f5ffff5g12/dg11/7f7ff77fff7ff55f55g37/bffbfdbg119/bffbg35",
  "/bg11/ddfffffffdfffdg19/bffbff9ffffddffddg12/dddfdg13/dg16/effffffffdfdefffffffdffdcff",
  "ffffcfff9ff9ff9fffffffdddfdffbffbfffffffa9dfag31/2f6faf7d7fff6f7fe6g18/af7f8ff9df8ffbe",
  "ffag18/"]

/-- Packed bitset 57 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask57 : Nat := sunMask% [
  "g88/ag11/dg439/cg23/dg11/6fffffdg209/affffbg19/bffbg20/bffbbfffffffbffbbffffffbbffbg59",
  "/bg20/bfffbbbg16/dfffcg60/eg16/9fffffffdg172/dg493/dffbg73/dfff9f67ffffefffffffffdg48/",
  "7g59/dg10/dg42/dg30/bfffffffffebbfff9g13/dfff9g36/77g48/bffbffbg119/bffbg80/bfffff9g40",
  "/dg36/dffdcg13/9g17/bffbfffffffa9ffbg31/2fffff7dg35/9ffdffbfffeg18/"]

/-- Packed bitset 58 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask58 : Nat := sunMask% [
  "g41/ag32/eg13/afffeg699/bffffbg22/bbffffffafffeg11/bg19/bfffbg167/beg28/bg163/7g29/7g5",
  "51/efffffeg43/7fffffffffeg37/7g69/eg37/efeg11/eg239/bg83/bg60/eg30/efffbg67/bg35/bfffb",
  "g31/"]

/-- Packed bitset 59 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask59 : Nat := sunMask% [
  "g88/ag55/7g395/eg35/eg47/eg167/bffffbg19/bffbfffffffefffeffffffffbffbffffffffbffbbffff",
  "ffbfffbg59/bg20/bg87/eg211/3g10/7g12/3g407/bffbfffffff7fffbffffffff3g11/bffbg91/e7ffff",
  "eg21/bg31/effffeg42/efffbeg54/eg39/eg11/eg236/bffbg80/bg63/eg30/efffbg20/bffbfffffffab",
  "ffag31/3fffff7g29/eg12/bfffeg18/"]

/-- Packed bitset 60 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask60 : Nat := sunMask% [
  "g52/cg21/eg13/afffcfffffffdfffffffffdg21/dg27/dg37/dfdfffdffffdg330/cg23/dg11/6f7g11/d",
  "g23/7fffffffff6g203/efffeg31/bfffbg59/bg24/bg18/dfffcg60/eg197/dg24/7g251/bg23/dg11/af",
  "fffedg29/0g16/7efffffdg123/bg35/bg43/6fffffefffffdfffdfffffffbfdg21/dg11/affff7fffffff",
  "f5g21/df7g14/7g11/dffffffffdfdg31/efffeffffffdg26/efeg11/eb9fff9g13/dfdg33/7ffff77g51/",
  "bfdg123/bg35/bg11/dg35/bg60/effffffffdfdg11/dcffffffefff9g23/bfffffffafdfbg31/3f6fbf7f",
  "ffffff7g21/af7fbg12/ag18/"]

/-- Packed bitset 61 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask61 : Nat := sunMask% [
  "g24/effdffffffffafffffeffffffffdcfffddffafffffffcbcfafabffffbbefafbfefaf9fefefffcfffff",
  "ff8fbf8bg18/cffdfeffffffefbbag10/dcfafbbea8fffbaff9bcfffbffefff9caafbfabcfddffafffaag1",
  "32/bfbffbeffffeffffffeg17/afbffebffffbffefefbfbfaeffffaaafaffebfbfffafafaafffffffffdfd",
  "g15/df9fffdfdfffffffffbfffffffdfffdfffffdfafffff8fffffffffbfcfffdfdfffffafff9fffffffcf",
  "fffff4fadg14/5f2fffcg11/6f27ff6f4fffff5fff6f33ff4fffffff83ffcff7ffff9bff6fefffff11ffef",
  "cg14/7g15/7d5fff7g11/7ffffffd5g11/dfffffffff7fffff7f5fffffdg17/dg26/67f7fff7feffffff6f",
  "6fef6ffff7fffffffff7ee7ffff6ffe7efffefeg19/efffeeffffffbfffbbg12/bf77bbeffffeffffffff6",
  "7efffffffff77ff6f73fbg24/afefeabf7fbg13/dffdcg13/9ffdfafffdfeg12/dfffdffffddfbffbeafff",
  "ffaffffcffffffefffdfaffffffbffbeg13/cfefdg15/affadg17/dfcfcdffdfcfffdbc8cffffdff8bcf8f",
  "abbcffffffefaffb8fcfaf8f8b88fffffffff5f5g21/dfdffffff3f33ff7ffff5g12/bfffffffdfff3fb3f",
  "dffffffffbfffffffffbf9bg28/65dcfff5fcffffffff57cfff4ff7fffffffff7ccfffffdffc7cfffeffcf",
  "fddceffffffff45cfffcdg116/3fbff7g12/5f6ff6fffffeffffff0f3fffdfffffff7fffff3fff0g11/0ff",
  "ff6ffffffafaff76f6fff9fbg117/4fff9g13/5fffdffff5g11/39g10/7fffff3ff9ffffffff3dg10/9df6",
  "ffffffff3df8ff99fffffff1fbff1g12/7f6fffcffffdffffff2fffffefefffffdfff4f5ffdg12/4f6ff5f",
  "f9fff3faff3ffffff8fcff9ffffff0fa3c1g12/3fa7b3cff7fdffffff8f5fcf5f4fd5ffffffff13c9affff",
  "3ff83cf2f27bfff9bf9bfffab1f33bfafffabffffff7fbbb3g12/dfbd9ffff5fdffffff5fd3ff5fdfddffd",
  "dffdf95d9ffffffff93dfffffffffb999fffffffff3bfdff9fbffffffffbbabg12/7f37b7fff7feffffffe",
  "fbfaf7f7ff7fff7efffffff7fffb3ffb3eg13/7fbfb36ff3afefbbfbfffffffffbbbg15/d9bg12/dffb9fd",
  "ffffffffddfdff9dfdffffffffbdg10/99ffffffbfffffffffdddffffff5fa199g12/df25f8dff5g12/dff",
  "fffffff57cfcf13c86ffffcff93ffcfafacff9d88ffffff5f818fcf8d8fffffffbffdbbg30/3f739f7fdfd",
  "fff75ffbfffdbfffff7ffffff3f73bfffdfdfffffbbg18/"]

/-- Packed bitset 62 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask62 : Nat := sunMask% [
  "g42/eg39/efefffefefffeg37/dg15/ag17/eecfffbg18/aefbfabcfdg357/5fffffdg11/7g23/5g23/7g2",
  "43/bbg16/bbg14/efeg45/efeebfffbg17/cg53/eefffffag17/ag10/eg126/dg23/dg56/bg41/efdfffff",
  "fdg10/effffff7g10/cg23/cfffffffffcg357/5g41/9g23/7g28/5g14/efffdffffdffffff7fffffeg13/",
  "dffdg26/eg23/efcg13/7feff7g18/5fffd5ffffffffdfedeffff7g14/dffdffffef7g19/bfb3g30/7ffff",
  "f7g37/bfbbg10/bg15/bfabg14/bfb7g16/af7ffff7g12/7fffb3g22/b3efffeg17/bbg16/9bg16/bfdg15",
  "/dfdg65/dffffddg31/dffd7ffffdg14/dfffffffff5fdg19/bbg30/3fffbfffffdg11/dffffff7g14/dfd",
  "ffffffbg18/"]

/-- Packed bitset 63 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask63 : Nat := sunMask% [
  "g110/bf9bg18/dg15/bg11/dg21/bg15/dfdg141/bfbg15/eg28/bffffffbfbfffffffafafbffebfbfffef",
  "efeeg132/5fefffdg11/7fefff7fcfffffdg21/dfffffffdfff7fefffffdfffffcg137/6ff7g18/effff7g",
  "17/6ffffffffefeg19/efffeeg10/bbg12/bfffbbeg59/bffffaffffbg17/dg47/dg12/bg24/bg19/efdg1",
  "5/affag20/cfcdg24/afafbfffffffffbffbafcfbg42/dffffff7f7ffffffff5g24/7fbg11/bg43/dfffff",
  "fdg10/cg53/dg123/bg15/5f6ff6g12/0f3fffdfffffff7g21/0ffff6ffffffafaff7ef7g127/bg13/7g63",
  "/df7g11/dg13/bff5g12/7f6fffdffffdffffff3fffffefefffffdg21/df7ff5ff9fff3ffff7ffffffefcf",
  "fdffffffffafc9g12/3fafbbdffffdffffffefdfcfff6fddg17/bffffff3f3fbfff9fffbfffafdf3fffeff",
  "fefffffffffbff3g14/bf9g13/5fdfff5fdfddffdg29/bf9g11/bg55/7f7ff7g17/7g46/bbg16/9bg12/df",
  "ffdg11/dg48/dffffffffaf99g46/dg12/effffffefafacffbf8fffffffffbf9fffffcg11/bbg30/bfff9f",
  "ffdfdg25/bfffbg11/bbg18/"]

/-- Packed bitset 64 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask64 : Nat := sunMask% [
  "g52/cg27/bfffffbfefffdg17/bfbbg18/dg15/bg11/dg37/dfdg339/dg17/5f7fffdg11/6f7g11/5g33/6",
  "g239/bfffbbg14/7fbbg64/eaffffbg13/dfffcg47/dg12/ag24/bg154/dg17/dg38/bg61/eg41/eg133/b",
  "g17/5ffff6g12/afffffdg41/effff7eg125/cfffbg13/7g21/bg41/df6fffffffffdg13/bfbffdg14/eff",
  "fdffffdffffff2g13/dg35/bg23/bfd9g12/3fafbbg16/ef5fffddg32/9fffffffeb9fffbg18/bg14/bf9g",
  "13/7fffff7g37/bf9g11/bg15/bfbbg12/7fbfb7g18/7f7ff7ffffeg11/b3g24/eg21/bbg16/9bg28/dg57",
  "/bf99g17/cg26/dfcg12/eg14/9f8fffffffffdf9g13/bfffbbg30/bfffbfffffdg33/dfdffffffbg18/"]

/-- Packed bitset 65 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask65 : Nat := sunMask% [
  "g42/eg17/afffffffebefafaffffffbefafbfefafbg19/cg35/ag16/bffffffbfff9bcfffbffffffbcbffb",
  "fabffdg141/bg41/bffffbffefefbfbfbfffffaaafbffebfbg54/bg35/bg50/5g17/7ff7g17/3ff5ffffff",
  "ff3fffff7fffffbff7ffffffff7g35/7d5g15/7ffffffd5g21/7fffff7f7fffffdg136/bbg15/7bbfffffe",
  "ffffffffe7eg16/7g26/afefeag22/dg37/dfffdg18/bffffdg19/bg21/dg18/ag32/dbg10/9bcfefbbfef",
  "fffffefbffbefdg18/7f5g23/dffffff3f73ff7ffff5g24/3fb3g10/bg42/7dffffffcfffffffff7g25/df",
  "ff7cffffffeg372/5fffdg34/7ff9ffffffff7dg22/7g19/dg12/7g10/dffffff3fffffffeg11/5g15/7f7",
  "ff7ffdfffbffffbg20/abcdg12/3ff7b3fffffdffffffbf7fffffffd5ffffffff53ffbffff3fff3cf2f27b",
  "ffffbf9bfffafffb7g16/bbf3g12/dfffbg13/7ff7ff5fdffdg20/b3dg10/b99fffffffff7g16/bbag17/b",
  "g17/af7f7g15/7fffbfffb3eg15/bfbfeg21/bbg16/9bg36/dg21/9g137/bbg30/3f73bfffdfdg18/7ffff",
  "ff3ff3bg11/bg19/"]

/-- Packed bitset 66 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask66 : Nat := sunMask% [
  "3f22afffffff6ffa2faff22f6ff6ffeffeef7f666f2f22ffffaaaf3f222f2fff2f2f2f2f2f3f2fff7f6f6f",
  "6f6fafaaffaf222fffffffff66cg10/ef4ffff11fff645ff120aff4644ff1311ff8a88ffaa88fff22fffff",
  "ffff2222ff4ec4ff0f20ff02ffff0f08ffffff5ffec4ffffffeffecc4ff6d44ff6c44fffcc7ff6f45fffd5",
  "fffecd5ff7dd6ffee64fffcf6ff7e6fffec4cfffcccfffffeff6f4ffffffbf2ff2ffffffcffa848ff38fff",
  "ffffcf328a9f46858f2280ff8afa8f0288aff6aa9f5f91af22a2ffffff8f0f80ffffff8ff280ffffff1f36",
  "c3ffffff4ffa420ff2424ff6c60f324a1fd3572f1642ff9ada0f124b3fff622f3ff32f3262ff5e460f1f42",
  "0f12ff8f3242ffffff9fabc8ffffff5ffb001ffb025ff7441f9ff81fcb141f830fff8b8a1f83083ff3331f",
  "8ff1ffe767ffcf4f3fff101f83ffffc304ffffff1f2394ffffff4ffff48ff2f54ff6542f1f1c1ff6168f8a",
  "9cffffff0ff21c2ff2364f0f35afaaffff4e5fff0f140ff2ff8f8a9cffffff1f2f8cffffff4fff0c1ffffc",
  "4fff6d0f9f0d1f4f1c8f8f4cff8fcc8f8f8c7fff6e2f2f2faf2f2eff4f7cffffff0f0fffcf4f6cffffff3f",
  "f391ffffffeffa00aff2006ff644ffffff3f4204ffffffff8a882f020c3ff333ff1f112f2222ff4e442f0f",
  "00ffffffbf1391ffffff1f22cg19/7ff7d70f12fa1f53572f0252fffada2f226f2ff6628fafcb6f626aff4",
  "f4e4f4f4e0f02ff8f02f6ffffffffbbabffffffdfff89cffa89effecdcfdf89dfda8dffffffffdb99df9bb",
  "9ffffffff9f8dffbaabffdeedff9f89ffffffcf9a89ffffff3f2280g12/2ff200effecc2f16283fe2262f8",
  "380fffa88bff2f82ff2222f6f012f23a2ff4ef4af8f88ffffffaf2200ffffff5f77f5ffffff4ffff6fffff",
  "f4ff6ff4f57fcff5ff76f66f6ffcefc4f4ffceff6f64fcff56f66f6ff4ef56f6ff6ff77ffcfdefcffffff1",
  "f22d1ffffff4ffa011ff2014ff745ff1209bfca8d0f8201ff9a894f02f92ff2230f0fc16f3223ffcf471f1",
  "f311f53ffcf0243g222/1ff7f1ffffff5fff1f1ff7115ff7g11/7f71ff711ffffff1ff7193ff7f33fff33b",
  "fff33ffff55bfff99fff7ff9fff31g114/1f628fffffffcffa892ff2234ff645ffda891ffa050f4201ffcf",
  "891f4209fff2230fff012f6233fffe458f4f015f42ff8f4681ffffffffeeeeg12/8ffaa8ffffff8ffe8cbf",
  "eaaeff8aa8ff8b988f8f8faffaff8f8f89afafeafffeee9f9f99ff8aff8f8a88ffffff1f7391ffffff5ffa",
  "4f0ff2006ff6668fda8f9f4a041f4202ffca88ffffff2ff2220f4f852f6232ffffffff4f00ffffff8fda89",
  "ffffff1f2388ffffff4fff080ff2084ff74c0f12285f474c0f0208ff8aaf0f060aaff22aff2fabffffffff",
  "ce5f0f0f480f06ff8f0218ffffff1f3b91ffffff4ffef04ff6445ff7551f131f5f42340fff00ffaaae8f02",
  "082ff2260f4f012f2223ff6f440f0f400f02ff8f4220ffffff9fbf9bg18/5ff7571f1ffb1f539f5f1313ff",
  "9b9b9f9b9bffffff1f1f133f3333ff7f771fff1f1f13ffdf1317ffffff"]

/-- Packed bitset 67 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask67 : Nat := sunMask% [
  "3f22afffffff6ffa2f2ff22f6ff6ffeffeef7f666f2f22ffffaaaf3f222f2fff2f2f2f2f2f3f2fff7f6f6f",
  "6f6fafaaffaf222fffffffff66cg10/ef4ffff11fff645ff120aff4644ff1311ff8a88ffaa88fff22fffff",
  "ffff2222ff4e44ff0f20ff02ffff0f08ffffff5ff6c4ffffff6ffec44ff6d44ff6c44fffcc7ff6f45fffd5",
  "fffecd5ff7dd6ff6e64fffcf6ff7e6fffec4cfffcc4fffffeff6f4ffffffbf2ff2ffffffcffa848ff38fff",
  "ffffcf328a9f46858f2280ff8afa8f0288aff6a29f5f91af22a2ffffff8f0f80ffffff8ff280ffffff1f36",
  "c3ffffff4ffa420ff2424ff6460f324a1f53572f1642ff9ada0f124b3fff622f3ff32f3262ff5e460f1f42",
  "0f12ff8f3242ffffff9fabc8ffffff5ffb001ff3025ff7441f9ff81fc3141f830fff8b8a1f83083ff3331f",
  "8ff17fe767ffcf4f3fff101f83ffffc304ffffff1f2394ffffff4ffff40ff2f54ff6542f1f1c1ff6168f8a",
  "9cffffff0ff21c2ff2364f0f35afaaffff4e5fff0f140ff2ff8f8a9cffffff1f2f8cffffff4fff0c1ffffc",
  "4fff6d0f1f0d1f4f1c0f0f4cff8fcc8f8f8c7fff6e2f2f2f2f2f2eff4f7cffffff0f0fffcf4f6cffffff3f",
  "f391ffffff6ffa002ff2006ff644ffffff3f4204ffffffff8a882f020c3ff333ff1f112f2222ff4e442f0f",
  "00ffffffbf1311ffffff1f22cg19/7ff7570f12fa1f53572f0252fffada2f226f2ff6628fafcb6f6262ff4",
  "f464f4f460f02ff8f02f6ffffffffbbabffffffdfff89cffa89effecdcfdf89dfda8dffffffffdb99df9bb",
  "9ffffffff9f8dffbaabffdeedff9f89ffffffcf9a89ffffff3f2280g12/2ff200effecc2f16283f62262f0",
  "300fffa883ff2f82ff2222f6f012f2322ff4ef4af8f88ffffffaf2200ffffff5f77f5ffffff4ffff6fffff",
  "f4ff6ff4f57fcff57f76f66f6ffcefc4f4ffc6ff6f64f4ff56f66f6ff4ef56f6ff67f77ffcfdefcffffff1",
  "f22d1ffffff4ffa011ff2014ff745ff1209bfca8d0f0201ff9a894f02f92ff2230f0f416f3223ff4f471f1",
  "f311f53ffcf0243g222/1ff7f1ffffff5fff1f1ff7115ff7g11/7f71ff711ffffff1ff7193ff7f33fff333",
  "fff33ffff55bfff99fff7ff9fff31g114/1f628fffffffcffa892ff2234ff645ffda891ff2050f4201ffcf",
  "891f4209fff2230fff012f6233fffe450f4f015f42ff8f4601ffffffffeeeeg12/8ffaa8ffffff8ffe8cbf",
  "eaaeff8aa8ff8b988f8f8faffaff8f8f89afafeafffeee9f9f99ff8aff8f8a88ffffff1f7391ffffff5ffa",
  "4f0ff2006ff6668fda8f1f42041f4202ffca88ffffff2ff2220f4f052f6232ffffffff4f00ffffff8fda89",
  "ffffff1f2388ffffff4fff080ff2084ff74c0f12285f474c0f0208ff8aaf0f060a2ff22aff2f2bffffffff",
  "4e5f0f0f480f06ff8f0218ffffff1f3391ffffff4ffef04ff6445ff7551f131f5f42340fff00ffaaae0f02",
  "082ff2260f4f012f2223ff6f440f0f400f02ff8f4220ffffff9fbf9bg18/5ff7571f1ffb1f531f5f1313ff",
  "9b9b9f9b9bffffff1f1f133f3333ff7f771fff1f1f13ffdf1317ffffff"]

/-- Packed bitset 68 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask68 : Nat := sunMask% [
  "ffb3ag19/6ff7ffffffef7fffff2ff3ffffffff3feb3f2fff3fffffff2fbf2fffffff7fef6fefbfffafbg4",
  "3/bg10/bg10/ebag23/eeffafbaffffffffag13/eg13/efffffefffeg10/7ff7g17/6fffffeg29/eg13/ag",
  "32/effeff7effff6g17/bfffff7g12/efaffaffffffeg15/eg22/7ffffffeffff37g13/bffb6fffff6feff",
  "fffeff76fffffffffbf6fafb7ffeff3g12/eg17/eeffffeffffffeg46/eg43/bfffff7fff7fffff7f3fff3",
  "fffffbfffffff3ffb3f3ffb3g10/bg14/3fffffbffbg119/7b3g16/bb7ff7ffffffff7fefe6g12/3febae3",
  "ff3b3g14/efee7fffb3fffffffff7g10/a3eg19/7ff7ffbfffff3ff377ffff76g15/7e2ffffff6fef6g13/",
  "2fb7ffbfabg10/bbabg16/afefffefffffafffffag17/bbg22/efffbfbbg20/b3b7g12/effffeeffffebff",
  "f3f3ff3b7affbbg19/6ffff73fb3f7ffefffffbfbg24/7g21/7g13/7fff7f6ffffffffeg14/7ffe7f7ffff",
  "ffffeffefff7g16/bff3g18/efffefffff6fbfffbf6fff67g12/efffffefffff7fff77ffffefffffffbfff",
  "ffeg230/7f3g12/bfffbbfff7g11/7f7fff7f7ffffff3ffffb3ff7fffffff7bffff3g15/7ffbg121/efag1",
  "7/abffffefffffbg11/27ffffffffef2bffff6ffffff7ffff33ffffeg29/eg13/efffaag17/efffbaeg12/",
  "effbg12/ebffffeeffffbbfffffffffbg30/bf6fff7fffffffbfefbf3ff33g16/33f6fffff3febg10/ef3f",
  "ffffffbffbg10/efbg13/afffae6fff6effffaf7fe76ffff72fffffffffef2feff76eg18/efef6f2ff7ffe",
  "fe7g11/bb7g36/2fff36ffffffffef6effffffefffffafef27ffffee6g11/afe7g12/bbg22/7fffffff3ff",
  "3bffff337g18/7fffff3ff333ffffff7fff3f7ff7g14/"]

/-- Packed bitset 69 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask69 : Nat := sunMask% [
  "fff7eg22/7ffffffeg10/7g30/6g11/6g77/eg23/efffeg25/eg23/eg221/eg23/efffff6g23/eg23/eg17",
  "/eeg58/eg353/eg59/efffffffffefeg21/eg37/efffffeg96/efffffeffff7g40/7ffffeg32/7g21/7g17",
  "/7f6ffffffffeg17/e7f7ffffffffeffefff7g19/7g41/7g28/7g252/7g21/7g17/7g31/7g15/7g234/eg4",
  "2/eg28/efffffeg53/7fffffffffeffffff7g18/7fffffffffeg13/7g21/eg19/eg11/efffffeffff7g10/",
  "ef6ffff76g21/effffff7ffffeg14/7g70/77g58/7g46/777g30/"]

/-- Packed bitset 70 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask70 : Nat := sunMask% [
  "fff7g30/efffffff6g13/efffeg11/6fff6fffffff7fef7fefffffeg45/bg10/bg10/ebeg23/eeffafbbff",
  "ffffffeg13/eg34/7ff7g17/eg35/eg46/effffffeg43/bffbffffffeg45/eg23/efffffefefffffefffef",
  "ffffffffbfefffffffeg15/eg30/eg46/eg61/7g17/7g35/7g129/bg17/bg15/eg15/bffbg22/efeeffffb",
  "g22/beg22/7ffffffff7ff37g23/efffffff7fef6g13/3fb7ffbfebg10/bbabg16/bg11/afffffag18/bg2",
  "6/bffbg48/bfffff3ff3g31/73fb3f7ffefffffbg26/7g21/7g19/6g23/7ffeff7ffffffffeffefff7g16/",
  "bff3g28/7fbfffbg19/eg11/7fff77ffffefffffffbfffffeg232/3g16/bbfff7g19/7g11/bg11/7g21/7g",
  "126/bg17/bg23/3g29/3g35/eg17/bbg22/eeg12/eg15/efffffeeg15/bg36/7fffffffffefbffffbbg19/",
  "7fffff7ffbg10/ef3g10/bg10/eg15/bfffbg13/7fef7fffff3fffffffffefffeg25/ef7fffffffeg16/7g",
  "40/36g24/afffa7fffffeg14/eg13/bbg22/7fffffff3ff3bg25/7fffff3ff337g12/7ff7g14/"]

/-- Packed bitset 71 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask71 : Nat := sunMask% [
  "fffbbg29/efffffffbffbg11/bffbg11/bfffag65/bg10/bg10/ebeg23/eeffafbbg22/eg34/7g115/7g38",
  "/bffbg22/eg29/effffbg17/befffffeg21/bg25/eg77/eg65/bfffffbg10/bg17/bg143/7b3g16/bbfff7",
  "ffffffff7fefeg13/7febeeg20/efeefffffbg21/beg34/bfffffffeg16/efffffffffefeg13/bfffffffe",
  "g11/bbbbg16/bg11/ag24/bg26/bffbg20/b3b7g24/bfffbf3ff3bfbffbbg19/7fffff3fb3ffffefffffbf",
  "bg46/7g17/7f6g26/e7f7ffffffffeffefff7g16/bffbg30/bfffbf7g29/7fffffffffeg246/bg16/bbfff",
  "7g11/7fffff7f7g11/b3ff7ffffffffbffff7g15/7g234/eg40/baeg28/efffffefffffbbg40/bg15/efff",
  "7fffbg16/bbg10/bg10/efbg23/bg17/bg11/ef7ff7effff7ag11/effff7eg46/bb7g66/bfffb7g21/7g12",
  "/bbg30/3ff3bffffbbg19/7fffff3ff3b7ffffff7fffbg19/"]

/-- Packed bitset 72 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask72 : Nat := sunMask% [
  "fff7g41/7g118/eg26/effeffeg57/7g109/7g633/7g35/7g10/eg23/eg140/eg15/7f7g33/7ffffeg32/7",
  "g21/7g13/7fff7f6ffffffffeg17/eg11/effefff7g19/7g41/7g279/7f7g21/7g13/7fff7g47/7g277/eg",
  "35/eg62/effffff7g17/7g22/eg23/eg42/7g10/effffff7g22/effffff7ffffe7g13/7g41/6g50/eg102/",
  "7g14/"]

/-- Packed bitset 73 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask73 : Nat := sunMask% [
  "g110/7feg18/bfff7ffff7fffff7g17/bbg16/33a7ffffefffbfe7g10/ag12/7g15/7fffff7ff7fffff7ff",
  "7ff7ffff7ffffff7g44/7g20/effbbfbfffbg10/bbbbfffafafeffbffffffbfebfbg24/bfffbfffffffeff",
  "feg11/eg31/bg17/eg11/efffffbfffefffffffbfffefffffffag13/efeg13/bfffbg12/bbffbbfbfafag2",
  "7/efeg21/ebeg12/7g26/7g35/7ff7g17/7g22/efffffffefffeg11/7f7fff7fffffffefff6fffffffeg11",
  "/efff6fffffefffff7fffffff7fffffefff6g10/3bg10/b3fbff73fffff7fffffff3feb3g13/6feg15/3fa",
  "f3fffef7f3fff3g46/7ffffffff7f737f6f6f77ffffff6f2bffffffffefefff7ff36fffffffefefef6f77f",
  "fef63g10/bbabg16/bg11/bbfffbag18/bg14/bfbfffffffffbfbg21/2ff3g12/bg16/b3ffbffffaffbfff",
  "fffbffbfbffffffef6ff73fa3f7ffffffffbfffffffffbf73g13/7ffffff7g14/7ff7f7fffff7fff6f6ff7",
  "ffffff6f7fffffffffefeff77f6ff7ffffff7ffffffff7g16/67f7ffffff6ffb2bg14/333bbfebag15/3bf",
  "bg10/e77f3327ffef7fffffffff77ffefff6g228/bg10/3ffff77bfff7g14/3fff37g11/bg10/7g11/7fbf",
  "ffbffff7ffbg122/3ag10/baffff73g10/bg32/efff6fbff73fffff6fafff3ffff7ffaff7ag11/eg13/bff",
  "fbbg12/bffbafffffefffffffag21/efffffefbfffbfffffffaffbafffffffff73bg16/73ffff77g10/baf",
  "ffefag19/ef6fff7ff77fffffffffef2fffffffeffbafffffffffaffbffffffefffbbbfffbbffffffffbff",
  "bffefffafafbbg11/bffffffffeg11/eg15/ag13/7ff7ffffffeg29/efffe7g20/6fe7ff3b27ffefffffff",
  "ffefffffff6f2fffffffffbfbbg30/bf73bfffbfbbg20/7fff3ff337ffff7fffffff7f37ffff7f7fffffff"]

/-- Packed bitset 74 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask74 : Nat := sunMask% [
  "g112/eg52/bg16/bbafffffefffbfeg11/eg12/7g15/7fffff7ff7fffff7ff7ff7ffff7ffffff7g65/efff",
  "ffbg16/bbfffffag11/bffffbg24/bg11/eg15/eg31/bg29/efffffffffefffffffbg11/ag13/efeg13/bf",
  "ffbg12/bffffffffafeg29/eg21/ebeg75/7g43/efffffffeg15/7g13/efff6g23/6g19/7fffffefff6g10",
  "/7bg10/bffbff73fffff7fffffff7fef7g13/7feg23/efff3fff3g46/7ffffffff7f737feg29/7ff76g13/",
  "6f77ffff63g10/bbag17/bg11/bfffffag33/bfbfffffffffbg56/bfffbffffag12/bfbffffffff7ff7ffb",
  "3f7ffffffffbg26/7g21/7ffff7fffff7fffff6ff7ffffffff7g14/7ff6ff7g15/7g19/7fffffffffbg16/",
  "3f7bbffbag15/7bg12/efffbbag19/efff6g228/bg10/3fffff7bfff7g14/3fff77g11/bg10/7g13/bfffb",
  "ffff7g126/bg11/bfffff3g47/7fffff3g11/bg23/eg17/bbg15/bafffffeg29/efffffeg27/73bg17/3ff",
  "fff7g11/bfffeg23/7fff7fff7fffffffffef3g21/efffffffffefffbfbfffbg15/efffafeg35/eg15/eg1",
  "6/7ffffffeg34/7g26/bba7g20/ef6fffffffffbfbbg32/77ffffbg23/7fff7fff37g12/7ff7ffff7f7fff",
  "ffff"]

/-- Packed bitset 75 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask75 : Nat := sunMask% [
  "g112/eg18/bfff7ffff7g23/bg17/bbbfffffefffffe7g10/eg12/7g33/7fffffff7g51/7g20/efffffbff",
  "fbg11/bfffffffafeffbffffffbffffbg36/efffeg11/eg49/eg11/efffffffffefffffffbg11/eg124/7g",
  "62/7ff7g17/7g22/efffffffeg15/7g47/efffff7g13/eg14/7g11/bffbfffffffff7g11/3g13/6feg17/a",
  "fbfffefffbfffbg59/7g13/7g37/7fffff7g13/eg105/affbg29/bffffffffaffbg20/7ff7ffbg11/bg26/",
  "7ffffff7g14/7g26/7g16/7g21/7g19/7g29/bffebag15/3ffbg14/bbbfffff7g13/efff6g244/77ffff7g",
  "54/7fbfffbffff7g252/bbg15/bag13/eg41/efffeg34/77g15/eg21/ef6g17/ef6g21/efffffffffeg67/",
  "eg15/eg16/7ffffffeg29/eg27/e7fffbafffeg17/ef6g11/bbg33/7fffffffbg28/bfffff7g10/7g14/"]

/-- Packed bitset 76 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask76 : Nat := sunMask% [
  "g112/eg18/bffffffff7fffff7g17/bg17/bbafffffefffffe7g10/eg12/7g21/7g19/7g51/7g20/efffff",
  "bfffbg12/bbfffffag11/bfeffbg24/bg11/efffeg11/eg49/eg11/efffffbfffefffffffbg11/eg15/eg1",
  "3/bfffbg12/bbffbbfbfafag29/eg21/efeg12/7g62/7ff7g17/7g22/efffffffeg15/7f7fff7fffffffef",
  "ff6fffffffeg21/efffff7g13/efff6g10/7g11/bffbfffbfffff7fffffff3feb3g13/6feg15/bfafbfffe",
  "f7fbg59/7f7fff7f7f77ffffff7f3g35/7fffff7g13/eg105/aff3g29/bffffffffag23/6ff7ffag11/bg1",
  "1/77g13/7g21/7g19/7g23/7g21/7g19/7g26/3f3bbfebag15/3ffbg14/bbbfffef7g13/efff6g245/7fff",
  "f7g14/3fff3g23/7g11/7fbfffbffff7g125/3ag10/bfffff73g10/bg32/efff6fbfffbfffffefefffbfff",
  "f7ffefffeg25/bfffbbg12/bffbafffffefffffffag29/bfffbfffffffefffeg35/7g39/7g19/7g21/effb",
  "ffffffeffffbbfffbbg14/efffefeg35/eg15/eg16/7ffffffeg34/7g23/7fffbafffefffffffffeffffff",
  "fef6g11/bbg32/77ffffffbg28/bbfffff7g10/7g14/"]

/-- Packed bitset 77 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask77 : Nat := sunMask% [
  "g112/eg18/bg32/bbg16/bbbfffffefffbg13/eg12/7g24/7ffffffff7g14/7g65/efffffbg16/bbfffffa",
  "g11/bffffbg24/bg11/eg15/eg31/bg29/efffffffffefffffffbfffefffffffag13/efeg13/bfffbg12/b",
  "ffffffbfafeg29/eg22/beg75/7g43/efffffffeg15/7g13/efff6g23/6g11/7g13/eg14/7g11/b7fbff7f",
  "fffff7fffffff7fff7g39/efff3fff3g55/7f7f7feg25/efffffffefffffffefefefff7fffefeg13/eg35/",
  "eg102/bffffffffaffbg20/6ff7ffbg11/bg26/7g21/7ff7f7fffff7g15/7f7g14/7g12/7ffffffff7g19/",
  "7g29/bbffbag16/bfbg15/bbfffff7g13/efff6g228/bg10/3fffff7bfff7g31/bg22/7fbfffbffff7ffbg",
  "123/bg11/bfffff3g47/7fffffbfffff7fffff3g23/eg17/bbg15/bafffffeg29/eg58/77g15/eg21/ef6g",
  "17/ef7fffffffeg13/efffffffffeg67/eg15/eg16/7g41/7g20/effffffbbg21/ef7fffffffffbfbbg32/",
  "77g28/7fffffffbfffff7g10/7g14/"]

/-- Packed bitset 78 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask78 : Nat := sunMask% [
  "g42/affbg10/ebffafffefbfbfffafbfefffffefffffffafbfffaffbefffffffff6feg27/3ffbff67eg15/",
  "abeffffbafffffffff23f6ffffe6ffafa3ff67ffff6faag11/7g12/6ffff6fff7ff7fffff7fffff7ffff7f",
  "fffff7fffffeffffeffffffeffffefffff6effffeffffffeg29/bfffbfffffffffbfbbbfffafaffffeffff",
  "ffafafeaffffeag18/afbfeaffffffafffaag10/eg13/eg11/bffbffbffbffefbfffffffffafbbefbfffef",
  "afbfffaffbefffffffafffffefffffefffefffffffffafeg13/3fffbffff7ff3ffffb3febbfffa3ag13/bf",
  "fbbb3fbff7fff7e7ffefef7fffff3fa7ffffe7e6ffffffff33b7g17/7fff7ff7f3fbf7ff7bfffbbbg16/bf",
  "fff3ff7ffbbg13/77ffffffffbg10/7g15/7g11/7g35/7fffffff7g15/7f7fffff7g12/7b3g12/afffb2g1",
  "2/3fe3ag13/6fefeeffffffffbg11/efe6afbfeag20/bbg35/bffbfabffffffffbfabffffffebbfafefffe",
  "fefffefffffffffbfafffbfebg10/bbabg12/efffbbg10/bfffffag18/bffffffffbfefffbfbfffffffffb",
  "ffbg20/23e7g12/2ffffeffffffbfbfff3ff3ffffafe6fffffffffbffefffef2f6fe72fa3f6ffefffffbfe",
  "effffffaf63e7g11/7g21/7g17/7f6g23/7fff7f6g11/6fff7fffffffeffffffff23f3g26/33bbbfebafaf",
  "abffffffff6f3bfbaffbfb3f2fe77f33bfffeff7ffffff7f77ffeff7e7g227/3g12/7fffb3fff7g14/7ff7",
  "b7g11/bbffffbfffff7bfffb7fffff7bfffbffff7ffbg121/e3ag13/efffb3fff7ffffffbbfffbbfef6fe7",
  "ffffffbf6bebfffbafafffe7af67bfffffefbfefaffff7ffaf6fa3g10/eg13/afffbag12/bffbafffffeef",
  "fffffafffefaffbg12/eeffffeebfffbbffffffbffbbbffffffff73bg17/bg10/bbfffefbf7f6fbg16/bbf",
  "7f6fff7ff3bfffffffffefbg10/bg10/6fabg12/3fffbbffffff3f7ffb7f6fef2fefafffffffafffefefff",
  "efff6fefffffffffefffafffebffffffaf6fbbffffffff3bb3g12/6ffff6g22/b7ffffffaf2beaefffee3f",
  "6ff7af2ba7ffeff6ffffff2fffffff6bag11/bbg24/3f7ffb3f73bfff73b7ffffffbffbfbffffff3f7fff3",
  "ff3bffffff7ffffbf3ff7ffff73b7ffffff"]

/-- Packed bitset 79 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask79 : Nat := sunMask% [
  "g143/bg21/beg23/eeffbfbbg23/7g12/7ffff6fff7ffffffff7g10/7ffffff7g10/eg17/eg46/bg11/bbf",
  "fffeffffffeg17/bg20/bfeag51/bfffffbg17/bg14/bffbffffffffbg27/eg13/7g26/7g29/7f7ffffef7",
  "fffff7g51/bfffffbfffffbg28/bg143/7b3g16/b3g12/7fefeg13/7fefeeg20/efeebfffeag21/bg35/bg",
  "16/ebffffffebffffffffefeg13/bg19/bbbbg16/bg11/bg24/bg26/bffbg20/b3f7g24/bfbfff3ff3g26/",
  "7ffff73fb3ffffefffffbg48/7g17/7f6g23/7fff7f7g11/6fff7g17/7g29/7g41/7g17/7g235/bg12/7ff",
  "fb3fff7g17/7f7g11/bbg10/7bffff7g15/7g124/efeg17/b3g11/bg11/7ffffffffefebffffbffffff7ff",
  "efbfffffeg29/eg41/eeg34/eeffffbbg40/bg15/efbf7fffbg16/bbg10/bg10/efbg23/bg17/bfffffffb",
  "fffff7fffff3g41/bg26/bb7g12/7ffff7g22/b7ffffffffefeeffffeeffffffbfefa7ffeffeffffff3g21",
  "/bbg24/bffffb3ff3bffff7b7g18/7fffff3ff3bg11/bg19/"]

/-- Packed bitset 80 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask80 : Nat := sunMask% [
  "g110/7feg27/7fffff7g17/bbg16/33f7ffffe7ffbfe7g10/eg12/7g12/7ffffffff7ff7fffff7g10/7fff",
  "fff7g28/7eg11/eg29/bfffbfffffffffbffbbfffffag11/bfaffbg24/bfbfffffffffefffeg11/eg25/bf",
  "ffffbffbg14/eg11/efffffbffbefffffffbg11/efffefffffffffefeg17/bg12/bfffbbfffafag29/eg21",
  "/efeg12/7g17/7ffffffff7fff7g31/7ff7g17/7g20/7g15/7g79/7g12/7bg13/bfffbg13/3febbg13/6fe",
  "g23/efffbg62/bg14/bfbbg34/bg17/bbabg16/bg36/bg10/efffbfbfffffffffbg23/2ff7g12/3g17/3ff",
  "3ffffaff7g18/ef6ff73fa3f7ffffffffbg11/77g13/7g21/7g19/7g23/7fff7f7g15/7g16/eg29/77ffff",
  "efefefefffffffffef7g17/77ffffeff7ffffffff77ffefffeg241/7ffffffff7g14/7g29/bg11/bfffbff",
  "ff7g126/ag17/bg23/eg23/efffffbfffffefffffbg11/eg25/bfffbg13/bffbafffffefffffffag27/efb",
  "fffbg23/bg17/bg10/bffffffbfffffbg21/7g19/bg21/effbg12/bfffbbffffffbffffbffefffafefag21",
  "/efefffffffffefffefffefffffffeg13/bbb3g12/7ffff7g22/b7ffffffffbbfbffffffffeff7ffbba7ff",
  "eff7ffffffefffffffefeg11/bbg24/bffffb3f73bfffffbg25/3ff3bffffff7fffffffff7ffff77ffffff",
  "ff"]

/-- Packed bitset 81 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask81 : Nat := sunMask% [
  "g112/eg35/eg16/bffffffafffffffffbffeffffeeffbfbbg23/7g12/7ffff6fff7ff7fffff7g10/7fffff",
  "f7fffffeg22/eeffffeg36/bfffbg12/bffffffaffffeg17/bg18/afbfeag51/bffbffbffeg11/effbffbf",
  "ffffafffffbffbffffffffafffffeg35/7g16/bg29/bfffffffff7ffffffff7fffff7ff7g37/7g12/7g34/",
  "7fffbg14/7g129/b3g16/b3g12/7fe7eg13/6feffeg20/efeeafbfeag21/bg35/bg17/bfffffffbbg23/bg",
  "19/bbabg16/bbg35/bffffffffbfffffbg11/bffbg20/b7f7g30/3ff3fffffff7g18/bffff73fb3g10/bg4",
  "8/7g19/6g23/7fff7f6g11/7fff7g47/7g41/7g17/7g248/7ffffffff7g14/7g17/bg11/bg11/bffffffff",
  "7g124/efeg17/b3g10/bbffffffffeff7ffffffffeg14/7ffefbg11/ag37/bfffbg17/efffffeeg12/ag21",
  "/eebfffbbg21/bbg17/bg10/bbfffffbf7g21/bg23/bg23/bg17/bfffffffbg11/bg68/bb3g12/7ffff6g2",
  "2/b7ffffffefeffeefffeefffff7ffefa7ffeffeffffff6g21/bbg24/3ffffb3ff3bfffffbg10/bfbg12/3",
  "ff3bg11/bf3ff7g14/"]

/-- Packed bitset 82 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask82 : Nat := sunMask% [
  "g165/bg24/efffbfbg24/7g12/7ffff7fff7ff7fffff7fffff7ffff7g29/eg18/eg29/bfffbg11/bbffffe",
  "faffffeffffffbffffbg24/bfbfffffffffeg15/eg25/bg35/efffffbfffefffffffbg11/eg15/eg13/bff",
  "fbfffffffbffffbg10/ag43/bg53/7g53/7g128/7bg17/bg13/7feg15/7feg23/efffbg26/bg35/bffffag",
  "29/efeg13/bfafffbfebg10/bbabg16/bg11/bfffffag18/bg26/bg23/bff7g12/3g17/3ff3ffffag12/bf",
  "fffffffeffff73fb3f7ffefffffbg26/7g21/7g19/6g23/7fffff6g11/efff7g16/bbfbg26/bffbbffbafa",
  "fbg12/bg14/7fb3bg16/7ffeg232/3g12/7fffb3fff7g19/7g11/bg11/7g12/bffffffff7g126/ag17/bg2",
  "3/eg29/bfffffeg29/eg17/bbg16/efffffeeg28/eeffffeeffffbg10/bg11/3bg17/bg17/bfffefbg25/7",
  "ff7g10/efbg10/bg26/3fffbg13/7fffffffffbfffffffbg41/ag14/bb3g40/b7g28/a7fffffeffffff7ff",
  "fffffeg13/bbg24/bffffb3ff3bfffffbg25/3ff3bg13/7ff7g14/"]

/-- Packed bitset 83 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask83 : Nat := sunMask% [
  "fff7ffffffffefffeg17/efffef6fefefffffefffffef6fefff6fffff7g13/efef6fefffffeff7g10/efeg",
  "12/eg16/bbffffffffbbfbffabbfffebeg15/abaeffefefffafaaffffffffeg13/efffffffeffffffff7g1",
  "2/effff7g20/efffefefffeg25/eg13/bff6ffffffeffffebff7g13/abff7ffafbfffffbfffbffffafff7f",
  "eg18/bfbffbfffffffff7g42/ebbg21/efffffeeefffffefffeeffffffbfbfefffffffeg13/efeg10/bfbb",
  "fffbbffffffbffffag14/bfbg21/efeg13/bfffffffebg120/eeffffffefffeeg10/7g11/7fffff6eg10/e",
  "effff6effff6ffffffefffffeg12/eg14/7b7fffffffffbfebff7f7fff777ffffffffef7fffffffffabbfb",
  "ffb7ffff77g15/effebfff3g22/beg22/7f7fffffffff37faffbfbg12/eff76fffffffeff36fffffffefef",
  "ffafb7ffafe3g10/bbabg10/efffffbg11/abffffag10/bbffffffbg10/efffbfafffffffffbfbbg41/3g1",
  "1/bffebffffeffbfffbfffffffag11/7ffb3f7ffeffeffbffbg23/7g21/7g16/eff6ffffffffeg14/7efef",
  "f6ffefffefeffefff7ffeg14/3f3fffffffffbffbff7g12/7bbffbaffffbfffffbbffffbffefff6fffffef",
  "eff767ffffefffffffbfffffeg232/3g10/3fffff33fff7g18/73g11/bg10/77g16/bbfff7g126/bg11/bf",
  "ffff3g23/7g11/7fffff7fffff7fffff3g11/3g23/eg17/bbg10/bffffbaffffbebfffbbfffffffeg15/ef",
  "ffffeg47/7ffff77fffffffbfffbfbfebg14/eff77fefffffffff3fffffffffef3fffffffbg13/efffffff",
  "ffefff7g11/7fffff7fffef7fefef7fffefffffef7feg19/efffffef7fffffffeg16/7ffffffeffffag12/",
  "bfffbffffb3fafff62ffabbfffffffefff6eefffefefbb27fffffeg14/eg11/bfbbg21/777fffffffff7g1",
  "0/bbbg17/77ffff3g16/7g14/"]

/-- Packed bitset 84 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask84 : Nat := sunMask% [
  "fff7g38/eg13/eg33/efffffeff7g64/eg17/eg14/eg57/7g26/eg29/eg50/7g59/7g74/efffffeg23/eg4",
  "6/eg423/7g44/eff7g22/eg188/7fff7ffffeffeg29/7g21/7g19/6ffffffffeg14/7ffeg14/efff7g19/7",
  "g66/eg278/7g65/7g404/eg43/eg53/eg39/eg16/7g41/6g35/eg14/eg36/7g11/7g31/7g21/7g14/"]

/-- Packed bitset 85 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask85 : Nat := sunMask% [
  "g112/eg30/bffffffffbffbfffffffffbg16/bbafffffefffbg25/eg16/7g17/7g30/eg49/efffffbg16/b",
  "bfffffafbfffffffffbffffbg24/bfbg87/efffffffffefffffffbfffefffffffeg13/efeg10/bfbbfffbg",
  "12/bg38/efeg22/bg120/efffffffefffeg11/7g17/6g23/6g25/eg26/bffbg35/bffbg22/efffbfffbg46",
  "/7g11/37feg32/36fffffffefeg11/e3g10/bbag17/bg11/bfffffag33/bfafffffffffbfbg42/bg11/bff",
  "ebffffeffbg11/bg11/7ffb3f7ffefffffbg26/7g21/7g43/7ffeff7ffefffefeffffff7g35/7g14/bffba",
  "g16/bg12/eg11/eg13/eg232/bg10/3fffff7bfff7g31/bg28/bffff7g126/bg11/bfffff3g47/7fffff3g",
  "11/3g23/eg17/bbg15/bafffffeg29/efffffeg53/7g11/bg25/efffffffff3fffffffffef3g21/effffff",
  "fffefff7g11/7g27/eg23/efffffefffffffffeg16/7g41/7g29/7g20/eg11/bffbg33/7g53/7g14/"]

/-- Packed bitset 86 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask86 : Nat := sunMask% [
  "g143/bg21/bg16/bbg10/bffbg57/7g86/bg23/ag11/bffffbg26/bffbg84/efffffeg23/eg323/eg29/bg",
  "19/eg15/bffbg22/eg30/bg23/7g11/3g32/eff7g22/ebg10/bbfbg29/bg23/bg26/bffbg41/bg11/bfffb",
  "g19/bg11/7ffb3f7ffefffffbffbg23/7g21/7g19/7g23/7ffeff7ffffffffeffffff7g17/3f3g30/bffbg",
  "17/bg14/eff7f7g12/bfffffeg232/bg17/bfff7g31/bg33/7g253/bg150/eg19/eg23/eg35/eg17/eg29/",
  "efffffffffeg16/7g36/affff7g18/efffffeffff7g20/eg14/bg33/7g53/7g14/"]

/-- Packed bitset 87 in the quad geo2r10pos x certificate. -/
noncomputable def certificateQuadGeo2R10PosXMask87 : Nat := sunMask% [
  "g12/eg25/efffeg53/eff7g155/7g26/eg29/eg23/eg26/7ffeg56/7g74/efffffeg23/eg239/eg83/eg91",
  "/eg54/7g14/eg29/eff7g22/e7g154/eg36/7ffffeg32/7g21/7g43/7efeff7ffefffeffffffff7g86/eg2",
  "78/7g65/7g404/eg43/efffffffffeg43/eg39/eg16/7g41/7g29/7g20/eg36/7g11/7g53/7g14/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R10PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R10PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R10PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R10PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R10PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R10PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R10PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R10PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R10PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R10PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R10PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R10PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R10PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R10PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R10PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R10PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R10PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R10PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R10PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R10PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R10PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R10PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R10PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R10PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R10PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R10PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R10PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R10PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R10PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R10PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R10PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R10PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R10PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R10PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R10PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R10PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R10PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R10PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R10PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R10PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R10PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R10PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R10PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R10PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R10PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R10PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R10PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R10PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R10PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R10PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R10PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R10PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R10PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R10PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R10PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R10PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo2R10PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo2R10PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo2R10PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo2R10PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo2R10PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo2R10PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo2R10PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo2R10PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo2R10PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo2R10PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo2R10PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo2R10PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo2R10PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo2R10PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo2R10PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo2R10PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo2R10PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo2R10PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo2R10PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo2R10PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo2R10PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo2R10PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo2R10PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo2R10PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo2R10PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo2R10PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo2R10PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo2R10PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo2R10PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo2R10PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo2R10PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo2R10PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [63768, 16829, 63805, 22395, 16857, 33943, 23958, 114173, 6879, 40755, 95826, 142, 59502, 22564,
    44190, 135875, 24089, 22645, 145451, 17292, 225590, 245, 40422, 27937, 22442, 167200, 17302,
    17060, 196870, 68372, 31912, 168886, 365, 43432, 383, 97836, 50518, 187730, 64072, 108805,
    81469, 108782, 108799, 96141, 119819, 112954, 119831, 119665, 34274, 22553, 175267, 42068,
    17460, 223578, 164029, 44825, 25716, 124907, 41151, 80749, 64118, 50732, 923, 34151, 25412,
    974, 38615, 7974, 73142, 1332, 33692, 65329, 65044, 31331, 120590, 51061, 66037, 51262, 17395,
    31886, 151685, 164134, 78636, 7872, 33648, 120862, 50886, 730, 50978, 101686, 34512, 51439,
    84435, 91773, 98157, 45070, 222609, 18258, 24161, 189792, 230380, 151818, 51410, 167753,
    44683, 248481, 68131, 84389, 28620, 60270, 188653, 30972, 189828, 91616, 164167, 8427, 118758,
    112943, 26385, 42355, 190036, 2888, 125529, 99421, 95959, 18458, 207375, 61365, 164414,
    194473, 213167, 125219, 71241, 8704, 134650, 218364, 64387, 227332, 92054, 18566, 112875,
    164554, 60363, 125203, 159447, 51503, 60408, 80785, 77206, 1957, 34637, 64212, 155381, 138011,
    216061, 73531, 149336, 51822, 86519, 92284, 69458, 51572, 225642, 180490, 23089, 192526,
    138147, 78986, 31060, 87451, 60631, 92999, 35602, 256340, 137937, 138255, 176672, 127962,
    66638, 60785, 86401, 169418, 115458, 28760, 174633, 66789, 47298, 174650, 183548, 96441,
    89865, 173781, 32237, 101649, 200931, 20015, 176855, 198232, 9428, 192403, 194740, 9946,
    149395, 214411, 53719, 112508, 2383, 2397, 2404, 158936, 147711, 61786, 98806, 198915, 109457,
    41320, 52364, 40788, 34921, 90785, 53294, 158604, 93023, 93039, 211301, 108172, 38701, 77437,
    185269, 4110, 26348, 68686, 9592, 192299, 164515, 69266, 51834, 8936, 119221, 211260, 9995,
    164941, 72501, 217440, 84975, 107960, 46217, 114513, 107787, 210107, 246353, 69575, 228163,
    46985, 150071, 141358, 160430, 71277, 20242, 3771, 99577, 98352, 3804, 121955, 109300, 24687,
    182321, 174072, 35512, 192437, 162365, 52875, 53922, 35058, 90988, 26264, 92941, 34904,
    159832, 10400, 145607, 107829, 244594, 142243, 210802, 12026, 70463, 228204, 60660, 19555,
    71682, 11750, 122205, 208840, 126986, 29031, 20473, 92385, 179464, 87838, 243803, 224436,
    89971, 80061, 79026, 3309, 164807, 67021, 3411, 118740, 11457, 122015, 82046, 169085, 157399,
    71732, 74385, 159843, 115852, 62134, 147328, 136955, 209628, 228246, 205821, 262525, 103225,
    245108, 12323, 54762, 241448, 195672, 231243, 193769, 214832, 204205, 157631, 148023, 248260,
    165172, 249875, 12477, 177020, 210945, 70484, 146477, 242428, 130788, 129018, 229752, 4770,
    244266, 163617, 142932, 12988, 261377, 13065, 171163, 222773, 235938, 244132, 203874, 199179,
    74808, 74821, 128114, 236792, 160729, 130962, 137657, 62477, 131033, 143168, 248859, 177353,
    194371, 254984, 77664, 180606, 180341, 138996, 88889, 143226, 246550, 204391, 113524, 131090,
    226556, 110388, 20921, 152903, 181398, 140688, 219639, 257796, 20987, 205747, 190925, 213625,
    199265, 194186, 75111, 160277, 55824, 220488, 258102, 64767, 255045, 139240, 262299, 143449,
    191002, 120229, 213718, 36844, 182653, 177409, 108349, 168380, 113550, 93788, 168172, 156870,
    186212, 234171, 108370, 110814, 32871, 252002, 196096, 143807, 161013, 224594, 197885, 174783,
    250575, 5458, 224081, 182671, 37079, 196193, 247943, 247626, 228489, 202455, 236084, 56436,
    128688, 161155, 176572]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [65683, 176588, 191130, 14334, 176038, 165940, 144043, 144069, 111043, 106179, 262564, 69967,
    224743, 131738, 261185, 126287, 80245, 67461, 104186, 205784, 144150, 5698, 67499, 123473,
    171759, 262590, 236911, 211655, 212640, 148441, 68917, 177641, 62875, 208137, 255135, 254404,
    228973, 234634, 68765, 249180, 151068, 48864, 181667, 202605, 112915, 5917, 242995, 258803,
    5968, 104592, 117232, 229348, 132389, 257599, 111458, 111473, 209781, 248922, 180428, 115084,
    118401, 262711, 147200, 63301, 211975, 241366, 248941, 186661, 132837, 75971, 219956, 139714,
    189438, 127272, 124071, 219991, 191607, 6568, 139792, 70162, 221887, 43340, 191705, 243086,
    132981, 191741, 213899, 220111, 177945, 154270, 88953, 176118, 199795, 252883, 264663, 79556,
    184411, 191902, 215665, 105443, 101910, 258185, 198305, 259442, 128549, 58622, 149110, 166962,
    63649, 141057, 228843, 211128, 255836, 192144, 91329, 174342, 149163, 252980, 58871, 89543,
    16715, 84281, 222116, 255347, 59070]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [31748, 16810, 50283, 22383, 25012, 27928, 6834, 167106, 102049, 39805, 44115, 126875, 16933,
    155311, 40272, 50324, 31196, 24040, 44271, 33567, 7012, 116, 168397, 95951, 163991, 50429,
    16912, 25172, 50354, 80674, 87392, 173674, 127334, 22421, 65835, 59294, 124918, 78310, 70953,
    63899, 107653, 173957, 76867, 135891, 100387, 167264, 176245, 78330, 61288, 72829, 72699,
    198734, 50816, 150453, 31461, 125056, 182998, 119799, 23004, 31276, 42372, 189742, 25592,
    108583, 180207, 776, 184680, 80822, 22529, 38596, 25443, 7851, 237576, 220832, 137769, 31703,
    138339, 44363, 17323, 18377, 60332, 50998, 86174, 22857, 59547, 114919, 125015, 66722, 168832,
    120962, 99522, 47629, 26381, 994, 51114, 189768, 172799, 97882, 163706, 19035, 179796, 73159,
    61461, 35278, 34748, 99012, 125603, 23365, 35032, 99546, 219206, 66125, 134793, 11432, 54124,
    142038, 192651, 69378, 212815, 45601, 50958, 118277, 50975, 7803, 141816, 120796, 136259,
    24536, 34324, 141877, 162318, 189926, 86416, 80891, 254817, 134337, 187437, 61549, 179362,
    29802, 9370, 114404, 192563, 154691, 140489, 175610, 185370, 175311, 113657, 69613, 26233,
    53962, 130215, 61845, 225455, 42745, 115634, 54023, 108117, 2513, 69370, 70424, 43758, 155859,
    54090, 54159, 11585, 10477, 170691, 93401, 62022, 61242, 85757, 145708, 38859, 118348, 93428,
    62047, 79476, 18843, 107403, 11773, 35217, 91028, 113980, 20865, 171346, 186171, 237181,
    250587, 229999, 62641, 238758, 123397, 177607, 202538, 148466, 147364, 217933, 97183, 166326,
    114073, 30607, 99305, 126445, 236491, 225183, 139730, 189462, 218496, 245735, 240339, 87324,
    112288]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [67967, 22236, 167129, 68778, 70586, 63994, 50309, 98115, 28179, 60, 124882, 59240, 59394,
    22611, 69058, 89689, 167844, 100375, 151112, 106087, 86791, 17236, 44375, 76906, 60077, 34410,
    31846, 151930, 100840, 96510, 46163, 82270, 212937, 164896, 247136, 244537, 123488, 196244,
    144396, 27640, 256705, 220075, 259954, 255908]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [43, 67967, 50377, 22236, 70586, 98115, 78607, 72851, 124882, 28179, 63994, 50458, 22611,
    167844, 9731, 98018, 127949, 50309, 31214, 17236, 72982, 31846, 45283, 79763, 151930, 40126,
    53132, 164896, 247136, 14167, 123488, 144396, 6277, 15511, 220075]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [67967, 167129, 68778, 50377, 70586, 63832, 63994, 50309, 98115, 59240, 28179, 124882, 28075,
    89689, 100375, 78005, 98018, 106087, 127949, 76906, 113631, 60077, 66159, 31846, 151930,
    82270, 238980, 123488, 144396, 6277, 123961, 220075]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [70282, 33522, 22236, 68975, 439, 60, 50369, 28179, 50458, 22739, 167844, 98018, 31846, 45283,
    151930, 46163, 127949, 86791, 164896, 247136, 217808, 131587, 245015]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [43, 50283, 179074, 33522, 44133, 39805, 22236, 102063, 17266, 31214, 24040, 50377, 70319,
    176251, 7012, 217308, 22659, 31276, 59329, 50354, 439, 39897, 348, 163999, 155, 59311, 6945,
    44405, 107653, 17323, 59294, 81354, 68992, 994, 7188, 198734, 50816, 96100, 107675, 1258,
    72829, 51114, 96410, 70943, 7565, 168425, 180207, 26381, 24127, 167257, 61288, 60290, 182998,
    72417, 44874, 22911, 72982, 170113, 164185, 44915, 19021, 168832, 2140, 176785, 99480, 43967,
    9351, 52588, 54301, 193594, 206490, 79879, 29776, 164379, 162329, 113900, 61478, 2981, 34748,
    174609, 194223, 38774, 138339, 51739, 98018, 81560, 46706, 98959, 121393, 187926, 35032,
    129904, 98776, 29248, 86665, 154691, 138165, 134529, 54400, 102787, 170676, 32531, 47526,
    9484, 29725, 96798, 118542, 195569, 115634, 127949, 2572, 79476, 53409, 69378, 23180, 119344,
    248254, 170241, 69420, 164290, 102483, 60839, 8725, 45283, 213274, 2013, 121225, 172877,
    159790, 167932, 19822, 52514, 69280, 129933, 86644, 175610, 20119, 224430, 117775, 3125,
    35373, 138207, 82315, 11844, 35796, 183802, 88111, 89997, 53851, 82375, 109362, 170537, 46287,
    176744, 53962, 40126, 218653, 54023, 173176, 156803, 82053, 62047, 41603, 35217, 86814, 85132,
    112463, 170808, 62147, 195612, 204137, 260669, 70828, 54746, 54830, 214866, 235868, 138634,
    74641, 62291, 138719, 4243, 262599, 67142, 170958, 177036, 170969, 178553, 20865, 249014,
    116510, 163307, 171390, 221663, 247136, 81086, 152914, 240510, 214693, 56264, 5505, 257750,
    97076, 191207, 123488, 243946, 246056, 41641, 234256, 194682, 264843, 226808, 245449, 114065,
    144723, 15511, 191621, 258447, 261994, 154156, 173467, 87018, 30657, 76171, 253812, 172435,
    259428, 230284, 240979, 21823, 222069, 58905, 87324, 85812, 58989, 234391, 226313]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [31748, 167106, 44115, 126875, 126890, 44271, 50309, 17236, 22383, 50332, 25172, 173674, 453,
    124882, 25592, 16912, 201693, 184680, 95819, 50429, 7129, 72699, 220832, 108583, 167264,
    44363, 60237, 61448, 151930, 38596, 25886, 42372, 50998, 8060, 163706, 19035, 151909, 169071,
    189926, 120962, 195502, 80872, 98279, 66125, 47629, 80674, 50975, 172815, 17975, 7170, 141816,
    72927, 45203, 24536, 60332, 22857, 189760, 179796, 9731, 35326, 99012, 29656, 80891, 182387,
    32249, 180283, 61600, 114404, 73583, 86685, 192563, 178457, 174550, 69545, 3224, 114546,
    87890, 134578, 175311, 130215, 11391, 225455, 108117, 2513, 145713, 118348, 53393, 85771,
    18843, 107403, 170653, 74178, 91028, 171346, 225877, 226563, 123397, 224808, 70528, 120266,
    209476, 264191, 258816, 153628, 240013, 148709, 39503, 144396, 49120, 6277, 139730, 85373]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [6825, 22345, 189638, 126890, 7136, 30925, 403, 50309, 6967, 134053, 28035, 38540, 22604, 17257,
    40504, 7129, 7088, 1092, 201693, 117535, 120326, 59643, 44968, 43403, 59248, 193201, 7630,
    60076, 184606, 7350, 51133, 120734, 115151, 8062, 44707, 50332, 221318, 60179, 70327, 187693,
    168408, 73054, 24404, 92176, 65470, 50958, 50975, 136269, 17624, 147488, 66148, 125445,
    173714, 34715, 151826, 66096, 52024, 175597, 45486, 73583, 213169, 175311, 214440, 35205,
    50429, 22363, 28556, 170053, 66005, 184583, 7803, 61341, 9731, 80834, 99457, 136087, 19800,
    179157, 167947, 51852, 80890, 32249, 140459, 154716, 134563, 114546, 130016, 73946, 108990,
    108996, 85738, 43862, 142048, 12838, 145827, 119584, 226563, 131286, 48049, 218841, 231796,
    108716, 144382, 49120, 161602, 6279, 23855, 40185, 198292, 39634, 253985, 84160, 58895, 85630,
    41963]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [27928, 6825, 67967, 22345, 44115, 63832, 116, 22410, 126890, 50309, 25172, 22383, 117533,
    17257, 120326, 25884, 25592, 43403, 38540, 173674, 17005, 22604, 124882, 7375, 108583, 42372,
    164232, 44707, 168408, 59252, 50429, 221318, 60179, 50971, 79714, 70327, 184606, 167867, 8062,
    61448, 80891, 50958, 120796, 45203, 60332, 147488, 120734, 120926, 163706, 78710, 98279,
    157441, 3363, 66005, 7803, 17626, 34324, 9012, 189218, 179796, 9739, 35326, 170446, 2321,
    179157, 40646, 180283, 113917, 174550, 86715, 147780, 114546, 134578, 121441, 179772, 74178,
    27041, 261645, 225877, 212762, 48049, 253438, 231796, 204804, 204872, 153628, 248889, 200752,
    49120, 6277, 63147, 139730, 257338, 175092, 105419, 124386, 112023]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [44115, 95806, 29356, 7136, 17236, 124854, 68975, 50324, 25172, 159744, 7129, 25886, 7395, 8133,
    117535, 100387, 39876, 184680, 22604, 44968, 163284, 72715, 220832, 164232, 108583, 29597,
    7088, 115151, 34380, 187693, 167291, 135867, 50429, 7630, 17624, 184606, 51133, 60237, 168408,
    29437, 24404, 44355, 70625, 59970, 38596, 42372, 136269, 24324, 50996, 173714, 163706, 151909,
    189926, 151930, 52024, 92176, 175597, 195502, 167947, 29656, 96501, 73583, 96543, 35763, 3224,
    187841, 18671, 28556, 118277, 50975, 17975, 184583, 7803, 72927, 22857, 34324, 9014, 41380,
    85855, 80834, 99457, 42477, 179157, 42214, 66832, 9399, 61600, 174550, 69545, 52236, 87891,
    141340, 134578, 73946, 108986, 196951, 168078, 193267, 157334, 52993, 225447, 2513, 2532,
    118348, 79079, 112591, 142048, 91028, 46377, 256625, 221458, 152203, 138727, 55027, 248430,
    12838, 171346, 131286, 218841, 224808, 70528, 48635, 144231, 264191, 117201, 148709, 184352,
    97183, 144396, 139730, 144740, 145033, 198292, 39634, 84160, 58895, 135821, 16742]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [31748, 22383, 67967, 6825, 27928, 22345, 63832, 167106, 44148, 102049, 44115, 126875, 70586,
    50309, 31214, 116, 7012, 126890, 24040, 50429, 40272, 44263, 126793, 80674, 76906, 50354,
    50377, 16912, 59240, 25172, 76867, 163649, 95867, 63899, 173674, 65835, 22421, 217308, 107653,
    50918, 124882, 50816, 72699, 25592, 168425, 60237, 42372, 78005, 237576, 776, 78691, 50971,
    994, 120796, 89689, 180207, 44874, 28179, 8087, 170029, 125056, 137830, 108583, 189768, 2032,
    60439, 61448, 140415, 176785, 35326, 28075, 51114, 42405, 24324, 17626, 84613, 60290, 120804,
    60332, 86174, 163706, 19035, 179796, 9731, 34738, 167932, 43967, 125822, 108138, 17323, 26381,
    25884, 45203, 983, 125015, 46405, 51737, 189955, 42247, 98018, 52514, 40646, 35032, 190166,
    174550, 134578, 86779, 118822, 12055, 54301, 212815, 113631, 45601, 180759, 60179, 66005,
    7803, 70327, 45130, 34324, 154604, 112471, 121225, 2321, 86416, 80891, 42214, 98279, 180283,
    220609, 29802, 86665, 101119, 175610, 138165, 11032, 224430, 46179, 117775, 157441, 192423,
    25859, 86715, 114546, 73894, 134601, 79008, 214606, 23117, 29725, 3363, 53962, 130215, 115634,
    3968, 85096, 69370, 69670, 53206, 35888, 86600, 64569, 61242, 127949, 190231, 11769, 35217,
    74178, 79851, 116510, 221663, 225877, 226563, 152914, 212762, 135290, 258254, 93795, 156863,
    36971, 122864, 237181, 14167, 5492, 250587, 62641, 210388, 104098, 64799, 169838, 247669,
    123488, 249137, 14802, 243946, 246056, 132308, 153628, 240013, 248881, 49120, 161602, 6277,
    245449, 263795, 250629, 123961, 228700, 236491, 139730, 49334, 220080, 173465, 252413, 175092,
    133221, 200556, 245735, 202887, 87324, 154529, 226313]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16810, 44111, 6834, 39811, 50283, 25012, 16933, 39805, 68778, 155311, 87392, 124918, 173957,
    70953, 72829, 589, 135891, 50998, 198734, 59547, 119799, 8060, 17257, 100375, 189186, 65998,
    51554, 140472, 102996, 22472, 59294, 7735, 76996, 84598, 7851, 79763, 169071, 175061, 254817,
    26233, 54090, 54124, 142038, 118348, 62047, 107403, 112463, 217808, 249520, 186171, 48741,
    240339]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [50283, 39805, 22410, 155, 44133, 176251, 70319, 95819, 68830, 1258, 70953, 589, 124918, 69169,
    22659, 81321, 69209, 439, 22367, 72829, 59294, 170113, 69147, 45283, 41401, 98776, 114435,
    2572, 31276, 17257, 59329, 38893, 182998, 60252, 61478, 39024, 165014, 140500, 52697, 102780,
    102787, 138207, 127492, 96798, 54090, 165069, 35149, 112463, 171390, 81086, 253438, 231796,
    193907, 48258, 178766, 204804, 197966, 76171]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [16810, 44111, 39811, 25012, 50283, 22410, 64012, 68778, 155, 69169, 87392, 70620, 59458, 589,
    17257, 76996, 155786, 170113, 69147, 175061, 39024, 140472, 114435, 2572, 102996, 50493,
    80717, 174484, 120755, 38893, 174402, 195209, 248385, 127492, 26233, 35205, 119595, 210350,
    193907, 186171, 239732, 5578, 94254, 48741, 126535]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43, 6834, 50283, 39805, 25012, 168397, 155, 176251, 70953, 589, 173957, 78310, 135891, 141816,
    7851, 72829, 59547, 119799, 50998, 198734, 167264, 8060, 45283, 73159, 189926, 11432, 453,
    59294, 136259, 182998, 169071, 23365, 98776, 165014, 52697, 102825, 26233, 54023, 61993,
    43758, 118348, 163131, 62047, 107403, 112463, 171346, 214693, 186171, 238758, 94448, 264191,
    144396]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [43, 50283, 179074, 33522, 44115, 39805, 22236, 29356, 44271, 102063, 50369, 24040, 17266,
    17236, 95951, 68975, 168397, 50458, 39897, 348, 31276, 107655, 22739, 116, 59311, 163999,
    59294, 50324, 146653, 50429, 8133, 7395, 100387, 220832, 34472, 17454, 81354, 68992, 44363,
    7188, 1258, 147513, 18377, 72829, 198734, 115151, 167264, 100158, 96410, 70943, 50816, 184680,
    29597, 42372, 50998, 136275, 7565, 173957, 168425, 60237, 120689, 135867, 70625, 51114, 51133,
    73037, 167257, 7782, 141816, 17591, 24324, 61288, 1320, 160020, 7690, 167844, 73010, 108583,
    189760, 72982, 859, 175597, 38596, 25886, 50975, 184583, 136269, 149931, 80822, 120926, 10897,
    99457, 164918, 138339, 195502, 170053, 118277, 23180, 22857, 164379, 162329, 157436, 45283,
    113361, 163706, 197977, 121225, 35278, 189926, 151930, 69446, 136826, 194223, 99012, 46706,
    187926, 129904, 192563, 69521, 185370, 20119, 224430, 54400, 174550, 80044, 68151, 118542,
    66125, 127949, 79476, 53409, 61262, 142048, 65607, 69378, 147854, 24504, 17975, 34324, 187387,
    18438, 189201, 79878, 87734, 9014, 38754, 85855, 29925, 69410, 190012, 102483, 60839, 52446,
    172877, 31717, 19822, 84836, 29656, 137574, 182387, 137901, 180283, 29802, 98776, 86665,
    73583, 46179, 98792, 69545, 35373, 170676, 52236, 102825, 114564, 35796, 52769, 134578,
    182423, 179539, 82373, 108996, 30125, 168078, 202034, 157334, 96800, 46287, 90021, 169524,
    40126, 225455, 42745, 256240, 54023, 173176, 2513, 2532, 69370, 61993, 118348, 40164, 2572,
    62047, 20423, 85771, 41603, 107403, 43862, 35217, 112591, 74178, 112463, 91028, 141140,
    127196, 243422, 82716, 190384, 152203, 214866, 138727, 237612, 4243, 262599, 170958, 170969,
    178553, 54974, 138782, 168127, 135117, 253727, 171346, 110506, 247136, 108333, 217826, 171445,
    119273, 214693, 56264, 258694, 257748, 254184, 224808, 123488, 120266, 144231, 209476, 56870,
    234270, 67575, 80521, 67593, 154899, 243548, 148709, 97183, 144396, 40338, 99305, 225183,
    144731, 139730, 144740, 261994, 149691, 76171, 255785, 214182, 236311, 145033, 159069, 58112,
    111950, 198292, 16245, 135821, 163100, 16742]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [70282, 31748, 167106, 25012, 6834, 95806, 60, 22322, 33567, 31196, 34170, 439, 70668, 78310,
    150453, 97882, 80674, 25172, 453, 47629, 17323, 26381, 994, 172815, 189742, 69058, 25443,
    60332, 86174, 120414, 61478, 121408, 9356, 114404, 175610, 46163, 192423, 187841, 195563,
    105991, 115634, 38859, 164896, 201031, 208961, 85373, 253985, 239154, 87324]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [95806, 44133, 50354, 7129, 44405, 439, 25172, 34005, 168365, 155, 78310, 31218, 28556, 72715,
    96100, 70319, 22604, 76995, 187693, 31214, 22659, 59970, 100175, 38570, 40309, 159744, 151909,
    44968, 24536, 60290, 164098, 29776, 117724, 66674, 182353, 173714, 168832, 167947, 98018,
    200186, 170368, 121393, 121408, 35032, 190164, 140474, 96543, 35763, 3224, 187841, 18671,
    164185, 7630, 193594, 119692, 180203, 103017, 41380, 86274, 2720, 87748, 8725, 146833, 159790,
    176785, 61478, 35324, 213233, 69280, 87891, 28223, 73946, 108986, 196951, 29725, 195563,
    52993, 105991, 178472, 115634, 156803, 79079, 164896, 46377, 155507, 177036, 55027, 119708,
    245886, 20865, 131286, 218841, 5230, 242515, 225991, 80599, 39634, 235807, 253985, 58895,
    87324]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [31748, 167106, 6834, 126875, 126890, 31196, 33567, 95819, 34170, 31214, 50354, 439, 25172,
    72699, 70668, 7012, 44405, 453, 70319, 22659, 28179, 151909, 213088, 70586, 80674, 180207,
    44874, 19035, 61448, 168832, 24620, 120962, 125603, 23365, 98018, 47629, 164896, 164185,
    26381, 994, 172815, 44915, 60290, 60332, 86174, 59547, 176785, 61478, 121393, 98279, 35032,
    114404, 175610, 117775, 33818, 192423, 114546, 175311, 130215, 178472, 115634, 145713, 53425,
    170653, 20865, 194682, 216807, 166326, 85373, 189462, 175684, 239154, 87324, 234391]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [70282, 187301, 95806, 6834, 22322, 31196, 59327, 28441, 439, 17323, 78312, 201288, 44133,
    41347, 96106, 80674, 76995, 134197, 159744, 7129, 28556, 59970, 200699, 172815, 45203, 17519,
    72715, 34427, 163972, 257, 167734, 38570, 40309, 17472, 97882, 117724, 200186, 121408, 46163,
    70319, 69058, 25443, 29776, 170261, 201323, 51507, 225214, 159790, 66096, 61478, 213233,
    51852, 170368, 9356, 28223, 33828, 73946, 195563, 105991, 81103, 18843, 73732, 176753, 164896,
    46377, 206519, 195104, 262772, 131286, 218841, 147126, 95119, 261749, 124300, 39634, 253985,
    239154]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [41, 22280, 64930, 97477, 25043, 6879, 120483, 70572, 59219, 172726, 221326, 22604, 24042, 155,
    70586, 50354, 167200, 78312, 44195, 7088, 193201, 383, 176251, 59303, 59248, 120326, 81321,
    17074, 22739, 189638, 22811, 40504, 146653, 201252, 163284, 229775, 65964, 167852, 66005,
    2672, 31986, 64036, 188770, 91538, 197581, 33701, 124948, 134151, 50936, 72715, 203947, 39853,
    39870, 7436, 17563, 81469, 114282, 90876, 29197, 184265, 184606, 40904, 172738, 169339, 22777,
    60093, 17682, 183204, 24141, 50732, 17624, 18104, 174284, 112929, 167311, 59737, 7769, 61288,
    162772, 18258, 101688, 80748, 18365, 1250, 60009, 120818, 175013, 68047, 24127, 120796,
    188653, 24144, 34484, 17860, 24266, 73037, 59938, 84389, 24521, 98970, 25204, 8005, 66148,
    44758, 187693, 72982, 815, 7740, 164185, 994, 59746, 28561, 61279, 59643, 112383, 178339,
    129257, 59807, 108853, 1008, 193594, 72446, 128634, 84619, 42446, 81169, 42593, 80834, 194752,
    106545, 65112, 34985, 248390, 8603, 51871, 17591, 8999, 125203, 119992, 71392, 23289, 1926,
    227332, 33743, 19021, 173714, 107047, 155361, 197976, 60891, 217124, 136087, 167767, 42477,
    217338, 46599, 121907, 9258, 109060, 42215, 151880, 32476, 187934, 96586, 87856, 3224, 11840,
    130016, 11237, 189250, 3765, 3284, 183304, 159625, 173116, 119377, 159832, 90073, 187902,
    87997, 11488, 19453, 82112, 74147, 53480, 73263, 34602, 121725, 61341, 10847, 184930, 218667,
    229709, 34640, 138011, 176785, 184982, 9739, 121007, 195475, 23050, 134324, 163713, 60464,
    158547, 19263, 79953, 45578, 69280, 154716, 52613, 206877, 61634, 149395, 81839, 92649, 11060,
    54371, 26174, 190197, 176285, 246353, 30077, 81256, 200926, 175311, 29842, 108996, 3819,
    128966, 99054, 71555, 213280, 82010, 168732, 122026, 53102, 88153, 218397, 86796, 35205,
    10737, 125376, 194260, 93079, 135959, 103017, 18465, 86386, 227406, 1521, 179487, 43648,
    18546, 92176, 1760, 81560, 183245, 119221, 167952, 73583, 33785, 138165, 9441, 193232, 79658,
    11089, 212493, 193702, 35376, 147780, 240352, 141340, 28223, 147943, 20209, 42499, 19347,
    121993, 193267, 35058, 90027, 86763, 10323, 40126, 183576, 40128, 96374, 134839, 47221, 82087,
    40594, 142048, 93064, 35704, 68686, 121701, 8474, 114372, 220609, 200110, 20027, 151169,
    140494, 98320, 26734, 147711, 39096, 40812, 146454, 147849, 202079, 243322, 118583, 148023,
    235868, 4211, 265461, 55027, 55045, 221491, 177059, 39330, 213427, 145798, 171017, 39371,
    165218, 109918, 4508, 179300, 88548, 171099, 55280, 248430, 145827, 142762, 178622, 83057,
    263415, 215033, 247822, 71924, 148203, 245625, 218424, 83373, 233292, 13350, 165575, 74942,
    222838, 169192, 177369, 251204, 13658, 217781, 235979, 249014, 253201, 13730, 189280, 187503,
    174758, 47892, 152914, 75078, 20996, 257848, 188080, 173286, 205619, 253423, 214317, 5126,
    79292, 257515, 55819, 47970, 231468, 153015, 135279, 252341, 236055, 183090, 131360, 262305,
    231796, 184512, 243510, 234134, 193917, 237382, 197096, 21151, 143687, 163161, 235606, 239531,
    257962, 204573, 21272, 131537, 122965, 159305, 167539, 14167, 236068, 194393, 162837, 80247,
    230496, 156917, 5771, 221243, 262590, 166095, 216545, 197172, 252107, 33006, 149547, 131884,
    94254, 151723, 131933, 117090, 219789, 139555, 228571, 246666, 5789, 48872, 262350, 183942,
    132148, 63071, 181703, 111413, 153575, 177821, 246724, 214422, 216812, 214667, 6017, 202611,
    41677, 94557, 208178]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [149675, 126294, 123744, 37519, 258009, 166316, 260128, 49141, 245449, 23783, 153729, 67660,
    132595, 250120, 181760, 123865, 146150, 37656, 199634, 256891, 175411, 212700, 223291, 139839,
    218543, 128456, 220069, 191707, 154182, 111725, 57672, 65742, 140009, 95117, 227839, 206781,
    199803, 133221, 205924, 191802, 173493, 238958, 162632, 249967, 180689, 241818, 231149,
    241501, 239636, 58053, 187630, 83817, 77857, 230987, 21750, 173882, 23855, 158270, 257933,
    255819, 40185, 230284, 39600, 124362, 235793, 249347, 133615, 83945, 95579, 230323, 235710,
    239506, 245722, 16486, 259101, 260462, 205715, 231052, 187255, 58895, 58944, 218568, 41963,
    58989, 162254, 124797]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [33522, 33943, 22236, 39805, 50283, 16857, 22345, 403, 50309, 439, 167682, 44133, 22659, 114165,
    50377, 28507, 189687, 44284, 6939, 107653, 59270, 44386, 59294, 6945, 7129, 331, 25198, 17302,
    134053, 68992, 28556, 17255, 167798, 50816, 17533, 7350, 44590, 31929, 60037, 95996, 51114,
    119669, 120566, 169973, 22363, 108805, 68023, 286, 7194, 209180, 7630, 96410, 223578, 72829,
    227389, 115151, 68460, 84505, 31805, 730, 72961, 137751, 826, 120734, 8353, 17266, 41338,
    51442, 141267, 184718, 30976, 218653, 183033, 95979, 44919, 65050, 45283, 216098, 2140, 2931,
    108557, 65425, 207403, 52514, 81625, 92596, 140459, 102752, 210106, 96659, 42276, 66228,
    145510, 197782, 173176, 88130, 156803, 125751, 31331, 50975, 23180, 45070, 65329, 42068,
    180203, 51297, 119344, 184833, 125239, 164515, 61431, 24210, 159790, 151826, 176704, 151840,
    24388, 194223, 31714, 19822, 18599, 41268, 34809, 51613, 52214, 157441, 54400, 84975, 41434,
    242773, 53962, 26264, 43994, 71363, 188663, 119969, 180247, 60839, 160391, 158499, 61478,
    137559, 141929, 149336, 142115, 45927, 121344, 151996, 92336, 225640, 92358, 9351, 98776,
    9370, 46163, 10990, 190178, 117775, 53719, 147655, 31315, 86726, 69575, 92767, 43665, 96349,
    3804, 170537, 43688, 10245, 44037, 214440, 32313, 217390, 98219, 26283, 190312, 39161, 122049,
    10701, 32337, 66638, 130498, 198112, 233249, 255493, 229752, 232378, 20620, 55444, 177285,
    13464, 221613, 185948, 155734, 186034, 103835, 258102, 218841, 114797, 171412, 181529, 48082,
    253866, 211447, 43113, 206128, 223099, 116997, 144150, 139408, 186347, 191207, 230025, 68925,
    141711, 48821, 117140, 217947, 168204, 263081, 189337, 148675, 247418, 132427, 200754, 106245,
    180418, 31622, 171979, 254695, 249215, 113571, 123841, 258166, 21680, 186797, 119168, 15587,
    72330, 87018, 209819, 256108, 208543, 58369, 91253, 133923, 221044, 162216]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [6823, 63768, 16819, 77937, 63805, 24089, 17060, 348, 31218, 178292, 163999, 7029, 7136, 44405,
    140, 25149, 17323, 59502, 44825, 189828, 141832, 38540, 68131, 217308, 60179, 38615, 147488,
    182998, 31276, 50518, 164554, 19410, 22564, 170053, 86203, 65846, 108782, 60290, 59817,
    168425, 169398, 23232, 184918, 34715, 121225, 18566, 189945, 193677, 73230, 92300, 32237,
    134529, 160430, 169085, 127962, 85132, 100175, 50958, 175267, 248481, 206490, 77206, 8833,
    2879, 52024, 35324, 174609, 155820, 73820, 19800, 167947, 98018, 35032, 80947, 32531, 47526,
    3309, 90988, 225282, 53013, 61798, 195569, 173146, 211309, 4110, 64632, 247764, 200285,
    177189, 137657, 193388, 215827, 196096, 143807, 174783, 256029, 256061, 197893, 188615,
    181667, 163950, 246056, 132479, 247191, 154141, 43340, 173467, 177945, 198292, 208516, 101910,
    63529, 16457]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [6823, 30853, 16819, 118216, 44160, 167187, 163983, 167128, 64993, 44405, 31218, 142, 77917,
    38540, 7136, 192219, 568, 216266, 44238, 44486, 107147, 146627, 172759, 60129, 50520, 63950,
    68420, 31350, 50866, 147488, 182981, 25149, 86203, 7562, 59817, 40290, 23298, 99257, 53036,
    59970, 100175, 170053, 25389, 41002, 65846, 7322, 7872, 155773, 79754, 180777, 71241, 159021,
    26453, 189933, 179860, 46480, 92300, 10093, 211194, 92896, 43968, 180002, 127963, 22564,
    41115, 41131, 43488, 175846, 44863, 160022, 25444, 25737, 170151, 221337, 31556, 206447,
    70865, 35324, 174650, 138540, 73820, 167945, 98301, 29793, 182400, 221362, 134529, 117858,
    200207, 125345, 30155, 77105, 4320, 4623, 72563, 118871, 47726, 233362, 205847, 75159, 256029,
    163950, 198436, 261973, 212258, 94688, 240030, 221830, 113708, 16457]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [59088, 30853, 6823, 118216, 24089, 50411, 163999, 348, 163983, 30889, 44405, 126890, 38540,
    22702, 63950, 17060, 17323, 68420, 45167, 146627, 217308, 182981, 38615, 40994, 50606, 107147,
    77917, 25149, 41346, 147488, 172759, 44486, 99257, 53036, 41218, 44825, 923, 60290, 7562,
    50705, 59817, 169398, 149272, 184918, 189933, 18566, 19151, 189945, 138540, 32222, 92300,
    179243, 134529, 117858, 211194, 53013, 85132, 50866, 108782, 189800, 221337, 121179, 206447,
    2879, 108595, 155820, 98018, 121384, 35032, 98301, 182400, 213169, 200207, 47526, 10093,
    11223, 92896, 179772, 125345, 19410, 173146, 135941, 2555, 77119, 99748, 127949, 211301,
    42048, 115803, 122243, 247764, 200285, 202158, 4320, 4623, 137657, 62504, 152990, 253066,
    253355, 198394, 215827, 256029, 197893, 244572, 14832, 246056, 221830, 263706, 113708, 27742,
    177945]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [30837, 16819, 29356, 77937, 164001, 63805, 59319, 107147, 178292, 167160, 192219, 167816,
    22420, 142, 31218, 63861, 84521, 7136, 1092, 86203, 175846, 44976, 59817, 99257, 50520, 41216,
    59970, 170053, 43488, 1320, 248481, 23232, 180777, 31556, 155443, 71241, 23402, 92300, 142305,
    87936, 169085, 127962, 211309, 54319, 31214, 100175, 41131, 65846, 31350, 73142, 175267,
    129566, 162329, 35324, 189944, 175597, 73820, 167947, 29793, 134354, 84939, 66916, 10093,
    211194, 109133, 92768, 162981, 46287, 71545, 92852, 3397, 92866, 43968, 61798, 67026, 180002,
    11778, 214884, 64632, 119256, 258211, 160586, 130991, 246515, 242515, 181667, 163950, 56995,
    198436, 37529, 215915, 254461, 113708, 161719, 198292, 101910, 76443, 89208, 63568, 16457]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [44114, 118216, 42319, 6851, 33943, 30853, 6823, 97494, 187319, 438, 22702, 403, 44160, 163983,
    189687, 28454, 114173, 241, 192219, 107147, 168888, 167128, 167187, 44190, 28507, 6945, 22659,
    29381, 77917, 7131, 33954, 68992, 146627, 17302, 60037, 50477, 95996, 95911, 125087, 209170,
    749, 104, 50458, 28556, 18053, 115151, 117535, 34349, 172759, 568, 193221, 72961, 65860,
    31809, 163932, 69111, 167682, 1779, 24308, 25907, 81389, 72829, 78005, 44808, 752, 22363,
    64067, 100175, 64277, 175846, 137819, 7562, 31805, 65093, 18171, 60129, 140317, 17266, 78218,
    68420, 78636, 45268, 34304, 182981, 195337, 17702, 96100, 59817, 25737, 141267, 117607,
    184718, 125345, 113631, 25389, 86203, 7194, 65050, 91692, 156586, 121738, 125239, 98184,
    46480, 163746, 19822, 127474, 138383, 99257, 179243, 170580, 98219, 30155, 4013, 41131, 23180,
    141746, 41239, 43488, 91716, 60290, 25444, 60019, 29914, 41346, 79754, 18429, 221337, 40006,
    214461, 71241, 60408, 158499, 162318, 206447, 159021, 178404, 192327, 35324, 179860, 112367,
    24388, 99487, 206026, 170320, 45864, 1755, 31714, 174650, 45929, 167945, 79595, 141391,
    170399, 155356, 92596, 140463, 182400, 52214, 102752, 26624, 52704, 11860, 184294, 93260,
    11277, 81968, 20262, 46292, 115613, 43968, 101246, 130065, 53036, 173174, 125751, 81278,
    127963, 121675, 25428, 41151, 65846, 188663, 42068, 155773, 9033, 41380, 125435, 125185,
    46405, 19673, 45283, 198769, 61431, 23296, 70865, 151836, 189933, 175927, 176704, 108557,
    38965, 189944, 46512, 98012, 115248, 138540, 78932, 84836, 46627, 81625, 128944, 92358, 84568,
    145656, 61079, 79985, 26092, 29793, 30998, 115522, 3735, 157441, 101193, 200207, 96324,
    211194, 73885, 187442, 96659, 119752, 216906, 151050, 23502, 92790, 66960, 24703, 26209,
    168069, 26238, 19364, 227278, 10245, 44037, 71582, 214440, 64514, 159143, 248982, 30169,
    169027, 2547, 99748, 54251, 32337, 251787, 73743, 195598, 47247, 125865, 32379, 9605, 52398,
    125408, 130498, 130539, 77575, 4399, 202164, 190520, 199059, 202189, 114686, 135100, 4623,
    233249, 67209, 142770, 208913, 122749, 122851, 29302, 74965, 261310, 157098, 155734, 93511,
    205847, 201169, 116579, 230784, 244944, 36935, 156870, 240563, 5345, 143699, 207891, 159674,
    131487, 43113, 261511, 257152, 224081, 30387, 48778, 220701, 132066, 163950, 30570, 212985,
    254045, 244880, 94688, 114085, 221830, 200516, 263706, 196431, 205223, 57716, 205915, 262487,
    173548, 202844, 41871, 40371, 187024, 16457, 231175]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [33522, 39805, 22236, 22345, 107655, 44238, 38540, 59294, 6939, 170021, 50520, 25149, 22420,
    183025, 96410, 7262, 71028, 68023, 134053, 59970, 244916, 193445, 7630, 44590, 227389, 120734,
    149272, 127786, 102359, 164515, 26453, 61003, 92866, 44148, 59270, 41216, 95979, 50866,
    141202, 25461, 84322, 187723, 97976, 120908, 31556, 180247, 77199, 1984, 9717, 73820, 73347,
    19747, 92300, 87778, 9351, 174501, 98776, 9370, 89952, 147655, 66916, 242773, 147801, 157346,
    32313, 43994, 12079, 47259, 122243, 12606, 113510, 185957, 143829, 209777, 175713, 39543]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [33522, 39805, 6801, 38530, 158445, 59215, 135892, 6939, 22578, 76995, 17222, 63861, 50520,
    124835, 71028, 22420, 183025, 7262, 89716, 202, 134053, 120532, 41986, 72668, 59970, 1190,
    203128, 25149, 65802, 18193, 60178, 1308, 18382, 137832, 187723, 98920, 102684, 127786,
    102359, 26453, 192402, 92866, 180980, 20455, 157508, 59270, 41216, 50975, 50866, 141202,
    25461, 203013, 175829, 97976, 167239, 23018, 120908, 41184, 9682, 180247, 60865, 52005, 18531,
    1984, 9717, 73347, 19747, 92300, 174501, 53631, 47396, 183156, 194239, 147655, 202016, 242773,
    211291, 117882, 93292, 32313, 125714, 66555, 173140, 28587, 12079, 47259, 36230, 254903,
    243761, 116479, 113510, 216352, 29055, 175713, 241124, 224240, 182032]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [24993, 59134, 22345, 135892, 149827, 38540, 158444, 22578, 44148, 203128, 188288, 120734,
    120346, 51297, 89716, 202, 25149, 331, 38615, 45107, 193451, 170205, 18566, 28907, 63950,
    60178, 1308, 51083, 149272, 184457, 9682, 127786, 61003, 19747, 192402, 117882, 3838, 109011,
    20455, 157508, 101971, 18904, 18347, 7638, 125110, 50866, 97976, 25633, 41184, 9635, 180247,
    18531, 101040, 9717, 113602, 46737, 87778, 212334, 53617, 26132, 129969, 216076, 53719,
    147655, 202016, 3891, 125714, 173140, 180980, 3646, 47259, 115803, 165594, 185957, 216352,
    186183, 209523]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [30837, 39805, 44238, 29356, 59151, 158445, 59215, 6939, 135892, 170021, 22578, 22420, 76995,
    68023, 17222, 7262, 50520, 183025, 59978, 86474, 7239, 164067, 244916, 193445, 89718, 31214,
    7136, 31228, 63861, 72668, 187723, 227389, 90689, 127786, 73820, 173140, 65802, 7630, 1190,
    96410, 137832, 25461, 84322, 23018, 120908, 200902, 8547, 147726, 73347, 92300, 192402,
    216076, 183156, 211291, 32313, 92866, 43994, 125832, 54319, 20455, 157508, 122243, 243761,
    39543, 241124]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [118216, 22236, 24993, 6823, 22345, 30853, 33943, 50309, 163983, 16903, 44148, 167680, 107655,
    189687, 70668, 28507, 6939, 192219, 6945, 59294, 40755, 104, 146627, 241, 17302, 202, 331,
    33962, 77917, 141202, 107147, 60037, 68992, 38540, 63950, 59478, 25149, 45167, 91692, 157038,
    44486, 59526, 25699, 34349, 7562, 195323, 7322, 95911, 749, 22363, 68420, 38615, 7350, 568,
    141262, 60098, 172815, 17730, 65050, 172759, 50606, 31929, 51297, 7872, 170205, 7646, 31805,
    51083, 44808, 44892, 182981, 60129, 45107, 41346, 730, 188288, 137749, 216253, 44722, 28907,
    23180, 60290, 120734, 18130, 97976, 25633, 119867, 113602, 45927, 41338, 40994, 120777, 50866,
    78636, 137819, 221337, 175287, 23296, 73491, 189933, 9717, 176704, 60933, 38965, 46480, 61003,
    174650, 188672, 19747, 102272, 19822, 138379, 32222, 18599, 99257, 179243, 52214, 125345,
    173176, 30155, 125751, 41151, 149272, 125435, 51974, 180247, 158499, 45283, 185294, 65222,
    206447, 129863, 151836, 18566, 19151, 206026, 194223, 31714, 138540, 149336, 73347, 84836,
    141391, 42652, 92358, 35032, 77254, 212334, 182400, 20097, 157441, 117858, 147655, 10093,
    210106, 73885, 11223, 183802, 215863, 41459, 23502, 92790, 109011, 115613, 214440, 32313,
    42276, 92896, 43970, 98219, 43994, 173146, 2555, 3646, 108205, 26348, 35717, 115803, 95979,
    184833, 41184, 9682, 60839, 35324, 155820, 154673, 138077, 167945, 173044, 98301, 9351,
    129969, 77319, 149408, 26624, 117775, 53719, 96565, 200207, 41434, 183264, 31315, 77391,
    80051, 86726, 69575, 68646, 187442, 216906, 11277, 174716, 26209, 3838, 141936, 19364, 10245,
    157346, 44037, 93292, 53962, 43709, 145510, 85096, 10400, 53104, 135941, 77105, 99748, 127963,
    42048, 26963, 26979, 47259, 125863, 213073, 9605, 157601, 130498, 251041, 4279, 249892,
    200285, 202158, 4320, 202164, 12690, 114686, 4623, 233249, 163018, 177285, 36657, 122851,
    47726, 74965, 179811, 216352, 222510, 81086, 173276, 225897, 224487, 75159, 62633, 238452,
    198394, 42886, 36935, 186183, 207861, 240563, 211447, 225078, 43113, 228431, 158964, 256029,
    116997, 67480, 144150, 197893, 14548, 240656, 226742, 132066, 139578, 14827, 30570, 189337,
    212258, 254037, 219905, 180418, 261180, 31622, 244880, 171977, 240030, 57271, 263706, 113708,
    244762, 196431, 87018, 27742, 57716, 64885, 58091, 256108, 209523, 41871, 16457, 221044,
    22150, 220326]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [59088, 6801, 22702, 167187, 403, 50377, 50283, 44284, 24089, 29125, 439, 126890, 44133, 17060,
    31214, 187730, 18171, 50411, 217309, 50705, 126792, 183033, 180203, 8324, 184718, 125239,
    129855, 2140, 108782, 175846, 25737, 141267, 193451, 108595, 2931, 41401, 134529, 211194,
    17266, 18904, 42068, 227389, 120346, 119344, 69154, 119969, 160391, 8774, 24210, 121384,
    107222, 47526, 242775, 157081, 19410, 211301, 10701, 78376, 190415, 247764, 116362, 13464,
    253066, 14832, 217947, 258816, 94670, 104820, 186797, 177945, 218077, 258501, 58369]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [44114, 59134, 6851, 42319, 22702, 187319, 6801, 29125, 135892, 28454, 28063, 126890, 149827,
    167187, 403, 137394, 69032, 22659, 45268, 115151, 125087, 50458, 100175, 84810, 51027, 140319,
    126792, 438, 60178, 1779, 24308, 1308, 86010, 125239, 44190, 17266, 50477, 64067, 175846,
    29485, 25444, 41011, 60019, 81389, 18171, 193451, 184457, 121384, 170580, 41131, 18904, 91716,
    18053, 42068, 120346, 141267, 195337, 184718, 71241, 19673, 159021, 178404, 70865, 32412,
    179860, 145656, 102752, 216076, 185122, 32541, 35442, 211194, 151050, 54493, 3891, 53055,
    30169, 180980, 73743, 47247, 32377, 4391, 199059, 122770, 251938, 157098, 155734, 242700,
    199282, 257294, 94670, 218077]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [59088, 67967, 6801, 187319, 50283, 29125, 24089, 225222, 22654, 438, 126890, 44133, 28063,
    22460, 17060, 22659, 29213, 17532, 91493, 29503, 118692, 149827, 50411, 217309, 187730, 60178,
    91716, 84810, 120532, 126792, 31893, 7652, 91711, 97843, 18171, 129828, 2140, 108782, 175846,
    86010, 25592, 25737, 29516, 140338, 108595, 138463, 102770, 18904, 1779, 41011, 112954,
    120346, 69093, 119344, 69154, 81757, 120921, 8774, 141906, 140447, 121311, 46681, 160411,
    107222, 84704, 102752, 221362, 216076, 185122, 47526, 35442, 53055, 122004, 190415, 54833,
    247764, 13464, 160790, 253066, 14438, 239048, 62978, 258816, 94670, 104820, 258072]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [44114, 33522, 6851, 42319, 22702, 50283, 44133, 44284, 59270, 39805, 439, 167187, 7131, 125087,
    286, 22659, 403, 84322, 115151, 209170, 18171, 50477, 1779, 72829, 134053, 100175, 86203,
    51114, 81389, 86010, 244916, 193451, 184718, 183033, 175846, 91716, 25444, 227389, 141267,
    140319, 17702, 184457, 125239, 164515, 159021, 30976, 121384, 151050, 180002, 17266, 80717,
    41131, 65846, 7194, 43488, 42068, 25737, 119344, 71241, 160391, 24210, 108557, 179860, 112367,
    151996, 81625, 87778, 102752, 211194, 242773, 170580, 101246, 197782, 30169, 32337, 73743,
    4399, 12606, 207611, 13464, 155734, 205847, 199282, 30387, 220701, 48821, 117140, 217947,
    221830]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [30837, 16819, 118216, 39805, 44160, 163983, 29356, 142, 44238, 64993, 158445, 117535, 107147,
    6939, 6945, 17222, 167187, 28507, 22659, 50369, 241, 192219, 170021, 7131, 189687, 22420,
    50520, 107653, 31218, 164001, 68992, 7136, 167160, 104, 22702, 167682, 41115, 59270, 44590,
    403, 84521, 31214, 63861, 28556, 72829, 68023, 115151, 209180, 247468, 168888, 225590, 50458,
    156586, 227389, 87604, 18171, 72668, 108805, 78005, 193445, 50975, 44976, 141267, 68460,
    167816, 17266, 24308, 31805, 59817, 244916, 90689, 68129, 184718, 30976, 41216, 59970, 86203,
    96410, 1320, 18053, 170151, 155773, 251630, 114336, 8547, 175597, 92196, 80872, 99257, 92300,
    183156, 39125, 25428, 183033, 41131, 7630, 34542, 65846, 43488, 91796, 174432, 40004, 31556,
    102684, 71241, 206026, 200902, 1755, 31714, 188674, 45929, 127474, 188829, 98016, 182387,
    46992, 92768, 203458, 125345, 28994, 12079, 127962, 40164, 54319, 95979, 100175, 25389, 31350,
    7194, 175846, 188661, 137832, 25907, 42068, 125435, 120908, 35324, 179860, 112367, 189944,
    73820, 147726, 73347, 121344, 218374, 84836, 167945, 137871, 81625, 29793, 86625, 140459,
    96298, 165014, 183272, 66916, 10093, 210106, 211194, 46969, 96733, 96800, 170529, 92852,
    44037, 10293, 32313, 92866, 43968, 217390, 101246, 98219, 43994, 64514, 197782, 248982,
    156803, 115751, 121675, 10703, 32337, 11750, 11797, 237062, 130498, 214884, 198112, 138666,
    54856, 265219, 202189, 157659, 82965, 72563, 110013, 233249, 255493, 160586, 232378, 152498,
    137044, 130991, 246515, 226761, 48821, 106218, 163950, 174816, 248355, 174166, 209777, 37529,
    40339, 108474, 94680, 94688, 221830, 113708, 196431, 21680, 186797, 15693, 146199, 238570,
    83724, 241124, 95292, 210634, 256108, 146305, 218254, 16457, 235305]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [33943, 63805, 17302, 77937, 22236, 44133, 72961, 135867, 59294, 60037, 51114, 86474, 45168,
    120734, 214461, 22363, 1092, 78636, 25699, 137819, 155443, 115347, 96694, 96349, 26264,
    211309, 59151, 96041, 23180, 73142, 65050, 33760, 97882, 189201, 120926, 162329, 138540,
    45440, 96441, 225640, 84939, 147655, 200206, 142305, 109133, 3397, 214440, 87936, 66228,
    26283, 190312, 173176, 64632, 221551, 23652, 116365, 13464, 56995, 180418, 171979, 249215,
    198292, 85473, 101910, 63568, 91253]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [30853, 44114, 187319, 59215, 22578, 44133, 69111, 50477, 568, 60037, 17713, 51114, 86474,
    45168, 164067, 7562, 163932, 154582, 200630, 46480, 173140, 59151, 22363, 64067, 1779, 1092,
    141746, 78636, 137819, 95911, 65093, 140317, 29161, 179498, 45898, 81598, 192402, 96694,
    170588, 159143, 30155, 82021, 76995, 96041, 23180, 41151, 44863, 60290, 65050, 76916, 29914,
    23018, 189201, 117724, 164368, 125185, 42546, 127786, 46512, 114470, 138540, 52156, 182414,
    3735, 78997, 61696, 216076, 52704, 200207, 115536, 86726, 73885, 23502, 3397, 214440, 2547,
    73743, 47247, 64632, 4623, 67209, 243761, 83081, 152725, 23652, 186430, 205223, 228722, 57942,
    166620, 200565, 85473, 146274, 192178]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [33943, 30853, 44114, 6823, 17302, 59215, 22236, 146627, 69111, 72961, 44133, 50477, 568, 59294,
    60037, 68420, 51114, 86474, 7562, 46480, 78636, 137819, 163932, 120734, 65093, 96349, 30155,
    2547, 59151, 22363, 95996, 23180, 65050, 29914, 164368, 214461, 125185, 174650, 138540, 45442,
    81598, 182400, 52214, 52704, 147655, 200207, 23502, 168069, 157346, 3397, 71582, 214440,
    130065, 26283, 173176, 125751, 47247, 12606, 4623, 83081, 13464, 180418, 171979, 247191,
    205223, 146274, 40371]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [44114, 63805, 95806, 7029, 59215, 33605, 22236, 44133, 135867, 85677, 168397, 129328, 86474,
    45168, 154582, 200630, 59151, 1092, 141746, 50848, 87421, 149931, 163932, 77930, 129811,
    214461, 2277, 81598, 200186, 96694, 96349, 170588, 159143, 96041, 17571, 73142, 44863, 65050,
    76916, 23018, 97882, 18438, 189201, 29776, 65210, 141849, 164368, 120926, 162329, 42546,
    84859, 225640, 61696, 216076, 2349, 52704, 200206, 115536, 73885, 109133, 157350, 3397, 87936,
    11362, 26283, 121533, 108123, 64632, 67213, 221551, 207649, 83081, 23652, 116365, 232412,
    13464, 186430, 104563, 57942, 196620, 198292, 85473]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [6823, 50283, 22345, 97477, 16857, 50309, 40755, 126890, 77917, 22564, 50411, 50369, 217308,
    76867, 167680, 31214, 50354, 78312, 6945, 24089, 43403, 38540, 107655, 348, 189638, 17257,
    331, 63950, 25198, 81321, 245, 221318, 187730, 38615, 70327, 193586, 120818, 184435, 24555,
    124948, 44590, 60179, 201945, 95867, 146658, 78582, 124882, 41151, 192271, 50628, 24230,
    235523, 69006, 59526, 25592, 41218, 41338, 7803, 17730, 120777, 84613, 70943, 157038, 31805,
    50971, 155724, 147488, 24127, 50732, 17626, 81354, 730, 66005, 60290, 44892, 44683, 60039,
    120734, 189792, 169398, 68047, 97921, 40969, 147545, 69147, 108782, 18081, 7872, 137751,
    108853, 8217, 96100, 8087, 64168, 59760, 7646, 51297, 108833, 8157, 170113, 68131, 84435, 739,
    112929, 50958, 994, 51357, 50866, 30972, 34640, 138011, 2140, 154664, 180876, 118329, 189945,
    41401, 9222, 2321, 86416, 32476, 71087, 121725, 213167, 158515, 176690, 80785, 100447, 8774,
    108595, 178335, 60927, 99421, 155820, 194223, 38774, 164554, 149336, 19204, 24657, 78041,
    8936, 229801, 180490, 35032, 34613, 184833, 184918, 170249, 125445, 169418, 119969, 60839,
    64387, 158538, 188802, 46462, 122285, 38936, 217124, 24388, 174609, 167932, 60973, 129902,
    45927, 121907, 78710, 23424, 121393, 78052, 78860, 165014, 134563, 31315, 102802, 151036,
    114546, 114564, 170524, 248447, 145510, 197782, 122049, 218397, 61198, 10520, 114435, 175969,
    164665, 65295, 102609, 79509, 138274, 47221, 4071, 82116, 1806, 79879, 119344, 8474, 160391,
    19673, 8833, 42593, 18566, 43967, 182400, 190166, 175610, 138173, 197613, 61693, 35373, 47526,
    86715, 73856, 93256, 20160, 41459, 3771, 214598, 175311, 147697, 32313, 3431, 42276, 217390,
    43994, 173163, 113456, 85096, 97688, 102909, 145607, 11509, 106457, 164861, 69670, 164886,
    60631, 234118, 108145, 138262, 176672, 138291, 40812, 232872, 194279, 74178, 96955, 182233,
    190012, 138081, 9351, 114488, 86644, 73612, 134529, 46179, 11089, 54414, 213169, 193710,
    138207, 80051, 35442, 164796, 96773, 170593, 43688, 87920, 3891, 176744, 53962, 92896, 34868,
    66228, 115634, 19410, 173146, 35113, 185214, 185225, 54101, 125822, 219216, 254769, 53168,
    24766, 130113, 23141, 19485, 121079, 260802, 99726, 122130, 53371, 10701, 43556, 213069,
    23612, 78376, 126986, 108205, 88313, 41184, 24210, 187437, 32541, 130016, 3804, 46241, 159625,
    26209, 11306, 115613, 39147, 121043, 87455, 35888, 10542, 180916, 12055, 2572, 190231, 68686,
    246381, 247065, 54641, 261645, 253183, 228267, 54691, 249420, 54746, 183081, 54773, 241446,
    177000, 190415, 116039, 165153, 71789, 247764, 151310, 250797, 249892, 202158, 4320, 243634,
    177189, 229164, 129018, 136994, 160586, 71908, 195832, 20620, 122558, 228313, 199152, 184096,
    160154, 171258, 221592, 219547, 218424, 152751, 150182, 136444, 227609, 13449, 13464, 209688,
    222838, 180606, 180341, 195909, 106906, 169192, 177369, 13543, 229957, 152840, 206063, 116510,
    216352, 13759, 190899, 140688, 173251, 171390, 152922, 253423, 248407, 190936, 181425, 195930,
    253066, 55824, 137117, 224519, 202417, 217860, 238452, 231796, 256274, 215831, 242469, 199325,
    227311, 143506, 158727, 263020, 258254, 93795, 48268, 186183, 175656, 160961, 207896, 239531,
    207904, 239238, 196096, 122864, 204581, 37035, 5458, 206102, 131537, 122961, 21297, 5492,
    228463, 5505, 224664, 5520, 104089, 227187, 216491, 193532, 75289, 139343, 56505, 100901,
    256411, 224743, 176076]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [166005, 166019, 161194, 207148, 169838, 240621, 216838, 62726, 222217, 247669, 5662, 144150,
    245574, 204827, 206154, 106467, 80318, 112911, 144231, 94254, 191281, 256428, 14827, 75554,
    246032, 75594, 239457, 239551, 63018, 48864, 234270, 132148, 161463, 175216, 5917, 241322,
    258816, 6017, 189337, 240013, 219847, 151430, 246750, 100044, 149675, 247418, 114880, 144382,
    248889, 132479, 168789, 180428, 215915, 195187, 37564, 256459, 161602, 6307, 245449, 63175,
    258419, 99298, 249215, 113571, 104820, 249768, 243043, 253761, 181815, 189373, 144560, 29086,
    250906, 263795, 37676, 211962, 225549, 250629, 186632, 203613, 215441, 205111, 57452, 201117,
    132837, 113764, 209491, 144664, 153965, 200790, 189438, 37745, 177896, 257338, 257740, 105021,
    226065, 258447, 154156, 119168, 239089, 226413, 154193, 95117, 33262, 205196, 177945, 29113,
    218077, 206781, 85397, 30679, 137309, 140908, 200556, 163049, 180689, 247583, 241118, 231141,
    218168, 105296, 33364, 15983, 58016, 105356, 77857, 262820, 39583, 172435, 159069, 231616,
    124362, 76428, 89136, 58184, 112023, 67845, 89240, 112079, 58369, 95579, 197420, 265124,
    200591, 161989, 232001, 58706, 22044, 126675, 232225, 209136, 22085, 58895, 207315, 258467,
    126754, 151501]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [59088, 16829, 27928, 63768, 67967, 44133, 33943, 22252, 39821, 63832, 22395, 22383, 116,
    168886, 68372, 202, 140, 22367, 40274, 70620, 102049, 24049, 117533, 17060, 64998, 28907,
    59502, 16903, 33962, 17323, 17292, 76906, 135875, 22442, 7012, 59252, 79714, 63899, 31912,
    64072, 33692, 65328, 112837, 50816, 42092, 201690, 22964, 78005, 66037, 180106, 51410, 196870,
    50886, 39999, 71030, 17460, 102121, 227389, 78691, 31331, 22912, 983, 168425, 179128, 69169,
    78782, 42365, 60252, 173702, 95959, 923, 86174, 27989, 72417, 65184, 44874, 28179, 65124,
    154604, 45719, 17298, 113631, 101971, 26381, 64118, 51114, 164134, 180207, 115157, 163706,
    61448, 9739, 28075, 108805, 96411, 7652, 87428, 43583, 17850, 90689, 248481, 210081, 68630,
    9012, 71151, 237595, 60439, 51737, 51834, 98018, 51572, 208805, 98279, 140500, 52697, 45203,
    60138, 71167, 60408, 112471, 128902, 121225, 164432, 188672, 45910, 52514, 40646, 23409,
    173071, 198828, 102753, 164941, 136626, 147780, 18677, 41542, 53206, 32184, 134831, 35205,
    138598, 71723, 80717, 120796, 81469, 8324, 248254, 189218, 87759, 60418, 45756, 207201, 23093,
    53590, 176855, 86665, 232271, 194740, 52669, 164736, 102780, 243803, 157441, 113917, 224436,
    92676, 53741, 25859, 107787, 228163, 179772, 160474, 53013, 61896, 3968, 220805, 194797,
    108138, 102585, 86779, 243726, 54530, 64569, 88009, 96374, 211301, 108190, 71682, 77437,
    85132, 195452, 71732, 130359, 206361, 160481, 254767, 193327, 238723, 148361, 137659, 122770,
    116362, 258549, 138996, 149501, 143226, 140705, 219639, 75058, 152990, 181448, 79301, 131317,
    120229, 253438, 198388, 14071, 116757, 174783, 237183, 14167, 37059, 144037, 144069, 30515,
    123488, 72106, 212640, 187548, 154857, 14802, 197966, 68510, 246056, 262346, 202605, 63147,
    23768, 98892, 225503, 228700, 139730, 238070, 70162, 43330, 226579, 175092, 258501, 250359,
    161958, 179000, 260441, 200610, 133765, 192096, 133860, 189524, 58840, 162156, 221063, 231052,
    85812, 150339, 23938, 154529, 226313, 159996]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [44111, 31748, 68778, 63805, 44115, 126875, 80672, 91493, 44263, 64012, 64028, 17235, 225590,
    60749, 184576, 44190, 28507, 158450, 65015, 59458, 22421, 237576, 151685, 170212, 155, 145451,
    76996, 44998, 164021, 7465, 60332, 34324, 170107, 155786, 192403, 102996, 212815, 174484,
    95998, 7976, 84598, 120755, 42405, 24324, 72699, 91740, 227338, 190036, 194062, 179796, 2032,
    157288, 248385, 42214, 73536, 138147, 129961, 9946, 185370, 192423, 35425, 246353, 160430,
    210802, 70463, 61242, 46367, 90741, 93138, 75111, 258102, 48049, 135290, 215239, 250587,
    56436, 131736, 56610, 113127, 236491, 219991]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [41, 22236, 6801, 30864, 120532, 22578, 70319, 63930, 29125, 439, 155, 80672, 28063, 193039,
    65050, 91493, 22604, 120326, 44386, 33749, 18382, 7118, 22937, 184576, 188770, 17810, 61341,
    18904, 45167, 140294, 101686, 91740, 60146, 61478, 73536, 129961, 114420, 102787, 173174,
    142048, 102996, 44998, 1082, 86063, 7465, 7976, 42405, 41346, 29503, 155786, 120921, 227338,
    45283, 35425, 87491, 220653, 177291, 55866, 211447, 186347, 206640, 216634, 163206, 140009,
    235710, 124797]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [44111, 31748, 22236, 68778, 29125, 126875, 22578, 44263, 80672, 44238, 64012, 63930, 91493,
    44386, 22505, 40515, 17188, 65015, 59458, 22421, 184576, 189137, 145451, 7118, 76996, 174484,
    44998, 1082, 7465, 1105, 33749, 42405, 140294, 7716, 192403, 102996, 212815, 41002, 120755,
    45167, 18382, 60322, 91740, 155786, 59874, 227338, 155361, 197976, 9717, 61478, 138147, 52214,
    129959, 185370, 174560, 192423, 35425, 211277, 160430, 142048, 46367, 87491, 241251, 215239,
    208993, 131736, 56610, 234570, 252190, 236491, 124797]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [44111, 41, 31748, 22236, 29125, 24040, 126793, 22645, 63805, 96141, 155, 59294, 59329, 101688,
    145451, 173674, 22421, 120862, 31968, 61478, 129961, 102787, 164185, 95996, 7976, 24324,
    65044, 60332, 34324, 72699, 77206, 227332, 45283, 1603, 157288, 73531, 138147, 192403, 9946,
    112508, 246353, 160430, 127962, 54301, 35217, 66638, 142048, 233393, 240510, 135290, 215239,
    120258, 204872, 216634, 219991, 234772, 222116, 124797]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [41, 59088, 6801, 22236, 29125, 24993, 67967, 33943, 44133, 39821, 30855, 22383, 104, 97496,
    63930, 117533, 120483, 70319, 202, 120532, 16903, 59303, 28907, 126792, 28063, 44386, 17060,
    44195, 146627, 17302, 120326, 7118, 31893, 91493, 17292, 213132, 201254, 59478, 25149, 112383,
    29516, 7096, 45167, 81362, 8005, 129396, 18130, 184695, 18904, 33749, 1250, 90876, 39853,
    180203, 91740, 59737, 7652, 91538, 174243, 187693, 18171, 59294, 51100, 65050, 65964, 29197,
    17810, 87428, 25938, 120346, 168408, 42365, 8324, 107732, 7769, 41346, 60076, 72431, 227406,
    45283, 9739, 184995, 102272, 8603, 176401, 173174, 10439, 95979, 23180, 164271, 61341, 69154,
    18465, 136567, 135982, 204026, 180247, 129828, 129863, 189933, 138327, 92176, 188672, 138540,
    45910, 18599, 19263, 173044, 92358, 107222, 52588, 129969, 188854, 112500, 147780, 68646,
    11223, 179772, 125345, 43729, 217393, 71609, 77119, 194260, 142048, 26979, 172815, 86174,
    149272, 51974, 120921, 164342, 119992, 1521, 140338, 197976, 141906, 176704, 43648, 38950,
    179243, 25821, 73552, 164736, 32503, 138463, 81839, 53719, 157441, 114420, 185122, 96565,
    190197, 125751, 10400, 90073, 194772, 134839, 211301, 53472, 82624, 182494, 264957, 64634,
    199044, 262626, 200285, 4623, 258561, 198379, 177285, 116362, 222809, 136020, 246540, 156408,
    13572, 176311, 98413, 64744, 179393, 119471, 108305, 47940, 55866, 198394, 211447, 21274,
    237183, 155540, 153357, 48402, 14438, 186347, 197893, 14548, 240656, 228970, 253923, 5789,
    48855, 204929, 264843, 244880, 218328, 175411, 244762, 148817, 133158, 67763, 175092, 200610,
    231052, 221044, 187255, 218570, 258072, 124797, 50228, 149207]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [77901, 16829, 63832, 39786, 102049, 24042, 59179, 176251, 59502, 7029, 140, 40857, 50668,
    24049, 439, 17532, 22964, 17323, 27989, 193039, 41011, 29503, 140294, 172761, 50816, 227389,
    65184, 24266, 1926, 173071, 2607, 70620, 64072, 184576, 7976, 983, 17460, 34136, 218667, 1501,
    51739, 129463, 53013, 923, 45203, 43583, 179128, 101688, 60146, 40293, 136328, 237595, 19050,
    98018, 208813, 102770, 61833, 3968, 86796, 85132, 130359, 220653, 147008, 62291, 137659,
    122770, 36657, 14071, 123488, 163206, 63141, 114898, 218976, 235710]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [77901, 118216, 22280, 64930, 22611, 39798, 24042, 225222, 140, 29213, 22460, 17532, 22654,
    68420, 59643, 45252, 114282, 141202, 7350, 44486, 149827, 84810, 140294, 172759, 41011, 29503,
    97843, 107169, 101688, 40504, 71041, 91692, 7322, 34136, 24266, 218667, 34999, 129463, 246353,
    189250, 43970, 168732, 70620, 96411, 64036, 18104, 60129, 815, 108904, 237595, 1926, 46681,
    160411, 193232, 79658, 216076, 102537, 212493, 102770, 117858, 2417, 215863, 180005, 86796,
    42048, 74147, 96392, 130498, 253201, 75159, 225078, 256029, 14167, 221235, 94670, 114898,
    221850, 16486]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [77901, 16829, 63832, 118216, 39786, 64930, 39798, 102049, 22578, 225222, 59502, 140, 40857,
    59179, 29213, 149827, 22654, 17532, 24049, 64998, 22460, 68420, 45252, 27989, 44486, 41011,
    140294, 172761, 50816, 237595, 2607, 64072, 184576, 7976, 983, 7322, 34136, 24266, 1501,
    51739, 34999, 193039, 923, 29503, 179128, 101688, 106397, 65124, 115157, 60146, 108904, 71411,
    227338, 193232, 216076, 79822, 102770, 215863, 53012, 11349, 86796, 42048, 71723, 142065,
    69257, 62291, 138811, 254026, 114898, 243370, 221850, 218976]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [16829, 118216, 22280, 64930, 24042, 25043, 163999, 225222, 59502, 155, 17323, 439, 149827,
    176251, 68420, 17532, 50816, 40504, 59643, 114282, 41011, 44486, 42068, 7350, 101688, 24266,
    151826, 183033, 983, 29503, 172759, 18104, 815, 8999, 218667, 19050, 2879, 51871, 246353,
    53013, 168732, 85132, 18365, 923, 81469, 64036, 248481, 1926, 18546, 61634, 193232, 79658,
    102537, 212493, 117858, 77391, 73885, 242775, 61833, 53104, 99748, 86796, 42048, 74147,
    130498, 36657, 221243, 246083, 218976, 235710]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [59088, 77901, 6801, 22236, 67967, 29125, 39786, 39821, 63832, 22252, 30864, 22383, 70620,
    91493, 97496, 63930, 120532, 202, 140, 65783, 117533, 24049, 59502, 64998, 30889, 44386,
    59179, 31251, 40857, 22578, 102049, 22505, 70319, 193039, 70992, 28063, 59458, 17323, 7118,
    25149, 31893, 31912, 17591, 17532, 17188, 65015, 64072, 50919, 40515, 184576, 22964, 50816,
    180106, 17292, 71030, 140294, 184703, 22937, 17975, 33749, 84598, 60322, 89689, 172761,
    227389, 65184, 22912, 44998, 923, 96411, 983, 17460, 231856, 40293, 179436, 198868, 26381,
    79714, 120875, 90876, 29503, 179128, 180207, 115157, 43534, 60146, 98018, 35672, 95979, 95996,
    84505, 1082, 45167, 41346, 27989, 43583, 120346, 91740, 65124, 8324, 134073, 69154, 120921,
    164342, 9739, 142097, 51739, 85704, 155138, 3076, 53741, 71723, 51100, 86063, 172815, 7652,
    18072, 60076, 87428, 155786, 248481, 61341, 119992, 157258, 81169, 197976, 2888, 69446,
    184995, 188672, 207201, 208813, 198321, 220609, 20019, 232271, 138463, 79822, 114420, 113917,
    35425, 100485, 3968, 157465, 32673, 108138, 53206, 18767, 53279, 35205, 209311, 142048,
    142065, 69257, 86174, 135982, 31680, 237595, 227338, 35326, 38965, 107222, 198828, 194740,
    81805, 188854, 102780, 157441, 179751, 107787, 53013, 105990, 125372, 73655, 243726, 208840,
    194261, 85132, 96392, 130359, 206361, 189564, 254767, 62291, 55401, 163502, 137659, 122770,
    222809, 108305, 157841, 241781, 55866, 251971, 198388, 143503, 165763, 14071, 237183, 14167,
    97040, 261274, 252032, 208993, 144069, 116973, 131705, 237326, 117026, 14548, 154857, 206640,
    197966, 163206, 254026, 101500, 76013, 139730, 238070, 140009, 218133, 57893, 232653, 181988,
    179000, 248238, 87272, 201920, 231052, 89531, 124731]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [44111, 39798, 16829, 68778, 27928, 44133, 44307, 63804, 22421, 76906, 33939, 79608, 17298,
    120326, 76996, 174484, 59874, 7465, 164134, 44488, 17810, 66033, 189137, 52697, 87867, 31331,
    45203, 81469, 72417, 113025, 154604, 81675, 121225, 51834, 224436, 187944, 211301, 74148,
    195452, 260082, 258549, 123488, 56735, 246056, 228700, 16728]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [30836, 41, 39798, 16829, 44307, 63804, 118216, 44133, 59303, 16834, 33943, 126792, 24993,
    30855, 146627, 201254, 120483, 17060, 120326, 22654, 41011, 68439, 17810, 84520, 59874, 1501,
    29142, 7096, 7976, 72431, 1427, 34999, 26110, 173174, 138811, 177285, 250258, 218976]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30836, 44111, 39798, 16829, 44307, 24993, 63804, 126792, 30855, 33943, 16834, 6894, 201254,
    68439, 59319, 164134, 96016, 59874, 1501, 46905, 50461, 29142, 68088, 72417, 154604, 176775,
    1427, 61584, 224436, 187944, 77119, 74148, 108214, 118571, 138811, 260793, 236491, 218976]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [41, 16829, 44133, 24993, 33943, 28907, 7029, 126792, 16903, 439, 120326, 17060, 66033, 17302,
    79608, 39999, 18130, 59874, 187693, 1501, 164271, 164134, 17810, 17850, 174243, 68630, 71411,
    45283, 19050, 60439, 173071, 81256, 173174, 77119, 7096, 31331, 7465, 45203, 72417, 121225,
    190197, 147780, 81996, 217393, 211301, 195452, 177291, 260793, 5196, 211447, 186347, 123488,
    187548, 250258, 21902, 63560, 23938]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [41, 16829, 22236, 33943, 44133, 22363, 68372, 155, 7029, 30925, 439, 59311, 176251, 70319,
    59502, 28907, 44405, 16903, 17323, 163999, 44386, 140, 17060, 6967, 120326, 59294, 59329,
    28507, 59248, 22604, 65050, 44825, 51114, 188770, 119831, 34274, 50816, 50518, 59643, 71030,
    7350, 64072, 1250, 27989, 17460, 96141, 40904, 227389, 42068, 81362, 91538, 198734, 50705,
    65184, 179128, 776, 42365, 196870, 184606, 72431, 17810, 167753, 183206, 826, 7769, 60076,
    18258, 168425, 180207, 101688, 187693, 17302, 95996, 17682, 115157, 168408, 68630, 383,
    164185, 108805, 31331, 2672, 9739, 61478, 8603, 170667, 26381, 23180, 7976, 923, 50886, 18072,
    248481, 136320, 61341, 9012, 227406, 26424, 1926, 45283, 2879, 151826, 176785, 19263, 107222,
    173116, 173176, 122205, 142048, 95979, 84505, 102483, 19050, 1603, 121225, 214384, 51739,
    170446, 125608, 18599, 98018, 45543, 187934, 98301, 92596, 173071, 80947, 3065, 157441,
    102787, 84975, 147655, 112500, 107779, 147780, 68646, 183802, 121441, 128966, 109362, 141936,
    35058, 32608, 53013, 71609, 127949, 211301, 77437, 85132, 88290, 188653, 24144, 18365, 18458,
    189218, 61365, 51678, 71151, 155361, 100769, 137559, 51572, 52514, 225640, 98776, 69280,
    176855, 52588, 53696, 190178, 53719, 224436, 72501, 115409, 129648, 98320, 190197, 43665,
    11277, 96349, 182325, 90988, 179772, 99664, 40126, 43729, 3968, 156803, 169085, 35205, 54301,
    185073, 195448, 26348, 147849, 27041, 62134, 188896, 114634, 195672, 74641, 265461, 62291,
    262599, 199044, 200285, 4660, 193327, 137657, 177291, 136020, 116413, 156408, 219639, 81086,
    214317, 152990, 181448, 258102, 48049, 240510, 195972, 48122, 234411, 156863, 193917, 36959,
    165763, 211447, 174783, 222207, 67428, 209979, 194393, 14407, 223146, 186347, 5724, 123488,
    68917, 68765, 14802, 228571, 181667, 246056, 262350, 183942, 264843, 258803, 112723, 246764,
    97150, 184352, 144357, 229018, 118984, 262711, 132599, 182760, 192985, 140009, 173467, 87018,
    253602, 67763, 196495, 175092, 253812, 114120, 234313, 233826, 262835, 208543, 218208, 89278,
    235710, 63560, 249390, 89510, 231052, 85630, 85812, 58944, 241157, 234772, 41963, 226313,
    124797, 50228]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [59088, 63768, 27928, 39821, 67967, 23958, 63805, 63832, 24040, 22645, 22395, 135875, 97836,
    22383, 39805, 102049, 7012, 117533, 39897, 29125, 116, 145451, 22442, 223570, 43432, 25716,
    173674, 33692, 65329, 51410, 120862, 120590, 22964, 87428, 17860, 61448, 22912, 45203, 7654,
    8324, 163706, 51834, 29248, 164941, 89914, 160430, 35217, 79714, 164029, 24324, 164134, 45070,
    60332, 248254, 77206, 227332, 98279, 117814, 138147, 192403, 102752, 113917, 210107, 246353,
    160474, 98806, 127962, 66638, 141140, 54830, 116362, 249014, 212762, 79301, 253438, 154857,
    204872, 153531, 139730, 219991, 70162, 43330, 222069]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [59088, 6801, 67967, 120483, 25043, 24042, 63930, 202, 22383, 30889, 7088, 44195, 29125, 61279,
    146627, 78295, 17860, 40504, 17292, 114282, 18130, 169973, 90876, 39853, 24266, 174284, 29516,
    59737, 19151, 24521, 51871, 194772, 18904, 22912, 172815, 164271, 45203, 112383, 45167, 41346,
    29197, 8005, 65124, 8324, 125435, 218667, 69154, 18465, 173714, 189933, 8899, 102752, 185026,
    246353, 168732, 194260, 25149, 183033, 44968, 81469, 45070, 18104, 8999, 149272, 60814,
    164300, 1521, 42446, 23289, 140338, 197976, 18546, 92176, 188672, 138540, 173044, 117814,
    52214, 149403, 193232, 79658, 212493, 96565, 89914, 81256, 125751, 134839, 99748, 86796,
    74147, 26979, 257035, 257478, 4623, 233249, 145827, 55444, 116362, 36657, 83519, 179811,
    98413, 47892, 198394, 21272, 223097, 197893, 162620, 201065, 235630, 5789, 204929, 175411,
    258501, 187255, 218568]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [59088, 63768, 6801, 27928, 67967, 39821, 63930, 63832, 22395, 30889, 102049, 91493, 117533,
    22383, 202, 28063, 7096, 70620, 7118, 29125, 120532, 24049, 17292, 146627, 18904, 90876,
    22964, 112383, 983, 65328, 172761, 17850, 18130, 45167, 34136, 43583, 29516, 237595, 61448,
    19151, 25149, 22912, 79714, 164271, 45203, 7652, 39999, 65124, 189933, 45719, 51834, 207201,
    98279, 71723, 1082, 33749, 41346, 87428, 60146, 1521, 60439, 197976, 92176, 188672, 173044,
    208805, 52214, 52669, 113917, 89914, 136626, 81256, 125751, 194772, 86796, 69257, 116362,
    258549, 143226, 98413, 198388, 14071, 162620, 187548, 154857, 235630, 153531, 163206, 135557,
    43330, 179000, 87249, 200610, 23938]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [63768, 33522, 63805, 39805, 22395, 24042, 189687, 97836, 134053, 7012, 135875, 22659, 39897,
    17266, 7136, 403, 7088, 59219, 102063, 25149, 114173, 31276, 28556, 40504, 72829, 17005, 7194,
    223570, 22811, 115151, 50429, 182998, 34151, 167861, 17860, 72982, 44968, 65329, 120590,
    59737, 218653, 120862, 39853, 8427, 69154, 18465, 173714, 51834, 51871, 32237, 102752, 185026,
    160430, 168732, 194260, 193201, 164029, 164134, 45070, 8005, 174284, 97976, 115458, 120926,
    77206, 164515, 197976, 18546, 32463, 92176, 73531, 19800, 167947, 151880, 32249, 129908,
    140459, 29248, 52214, 10976, 149403, 78986, 84939, 217440, 210107, 246353, 81256, 71513,
    108990, 108996, 195569, 183576, 82053, 86796, 127962, 66638, 4110, 145827, 180316, 221613,
    218841, 181529, 232509, 143807, 21272, 201065, 188615, 48821, 226058, 200754, 216211, 175411,
    191621, 43340, 63529, 87249]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [43, 22236, 16819, 33522, 95806, 44133, 63805, 29356, 142, 44190, 114173, 68975, 50369, 7136,
    22659, 170029, 59311, 135867, 167200, 78312, 31214, 168365, 439, 22604, 16903, 245, 31218,
    70319, 59329, 28556, 7129, 41044, 50429, 365, 107653, 193586, 96410, 44915, 81354, 223578,
    70965, 7350, 107169, 120576, 229775, 77930, 68023, 7436, 203941, 115135, 198734, 72715,
    200869, 23180, 65329, 51262, 7194, 72417, 51061, 196902, 137819, 178347, 51133, 168425, 60093,
    68460, 170183, 178399, 34427, 17860, 66148, 72982, 59970, 108805, 100175, 86203, 209180,
    180203, 141267, 187693, 8427, 201288, 184718, 169973, 170053, 50975, 1250, 174432, 115151,
    189800, 141832, 7630, 24144, 73142, 160020, 51404, 184583, 175267, 137832, 119844, 45070,
    38596, 44968, 121725, 137559, 195502, 23402, 92300, 182387, 45130, 29776, 136563, 86401,
    69410, 243704, 102339, 51660, 51678, 206276, 71241, 1521, 64387, 164515, 156747, 113852,
    138057, 73820, 30976, 60464, 218374, 188829, 84859, 52514, 201991, 96165, 45531, 225640,
    187926, 101127, 149395, 26149, 102812, 35763, 159598, 35796, 242775, 150071, 47557, 43968,
    195555, 39125, 54023, 165050, 127962, 32337, 96934, 103017, 189201, 41380, 19622, 31556,
    229709, 120926, 125213, 149307, 134650, 113361, 163706, 18531, 34640, 2032, 172877, 184949,
    24210, 79763, 2140, 61478, 52024, 138327, 45378, 112367, 99457, 92176, 219163, 121358, 34765,
    167947, 81625, 149866, 129539, 23089, 9370, 66832, 29248, 138589, 33787, 109591, 46163,
    159822, 164941, 224430, 84939, 61698, 120029, 26160, 192599, 112500, 87891, 154737, 187841,
    141358, 96349, 108986, 196951, 82373, 164966, 170537, 113883, 52993, 61798, 195569, 218653,
    39147, 122015, 85738, 85078, 169087, 127949, 41603, 53443, 112591, 93079, 87748, 1481, 157436,
    173714, 92171, 175597, 106684, 45486, 129908, 98776, 192526, 247487, 232248, 192556, 174702,
    84945, 107960, 138207, 246353, 2375, 28223, 52769, 160430, 189250, 99577, 182423, 146573,
    108996, 212506, 230385, 157334, 46287, 53922, 66203, 160106, 231875, 142215, 115747, 102015,
    82087, 40598, 53409, 142048, 18857, 196935, 190164, 109133, 42499, 3280, 88111, 99630, 73946,
    118542, 246381, 256625, 241431, 195608, 236418, 205813, 190384, 74498, 245187, 243209, 241448,
    74588, 185544, 148021, 256776, 103348, 138640, 74641, 54934, 71789, 28798, 262599, 199044,
    82822, 170969, 146477, 55027, 85256, 151362, 109918, 198593, 88518, 88543, 55192, 248755,
    152448, 247488, 88548, 55229, 252490, 156481, 265533, 181220, 119256, 90285, 221551, 210200,
    229051, 158638, 88811, 136444, 260510, 231428, 221139, 259687, 13464, 237698, 204383, 254531,
    88897, 93485, 110388, 152903, 228902, 110449, 179393, 209408, 47861, 262657, 228342, 75078,
    257852, 99807, 79273, 188445, 239911, 199308, 103835, 193180, 120214, 131286, 99293, 218841,
    245653, 36829, 143441, 157896, 181529, 158770, 196087, 116766, 143807, 162513, 224594, 191089,
    175192, 56342, 159044, 177527, 230504, 97076, 21476, 256061, 191207, 194426, 161352, 161366,
    48635, 123488, 14541, 216589, 194158, 262699, 104335, 209476, 245369, 232773, 249163, 139523,
    226761, 220460, 225109, 37377, 56870, 234256, 5861, 56975, 56995, 80562, 80599, 258732,
    112737, 236590, 111473, 49094, 137231, 117305, 144396, 238443, 237942, 106247, 166316, 256437,
    180428, 115084, 57035, 256459, 108474, 192956, 254695, 262711, 67660, 259400, 254461, 218877,
    144716, 175411, 6568, 139785, 57548, 129159, 246184, 154980, 172165, 249256]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [33262, 255245, 245101, 155647, 154346, 238352, 233091, 199842, 239109, 226122, 249967, 77825,
    221189, 196620, 15948, 239636, 145033, 203779, 40185, 198292, 208516, 209819, 39634, 21823,
    256555, 182105, 243141, 242615, 63568, 91253, 16457, 163592, 83992, 84127, 124605, 38397,
    253985, 149178, 58895, 84222, 89554, 58958, 39739, 218568, 234772, 124797, 67942, 42290,
    224011, 84310]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [30837, 16857, 23958, 50283, 39805, 22395, 107147, 163972, 76853, 25090, 17292, 59327, 24040,
    59252, 17266, 22442, 22564, 31276, 212793, 17060, 27937, 44363, 167785, 34007, 59294, 95951,
    257, 38615, 70625, 383, 100158, 119665, 34153, 167734, 42374, 189699, 22963, 159744, 151818,
    40422, 7565, 44644, 81469, 120548, 72829, 34472, 97836, 1092, 17975, 50816, 220832, 8133,
    68129, 119196, 76995, 107675, 96041, 31331, 40309, 184680, 17236, 7782, 149935, 70943, 136275,
    222613, 64316, 248481, 154620, 29597, 34538, 50886, 7395, 187387, 167291, 112943, 167310,
    118758, 60770, 61279, 1008, 164271, 61288, 98157, 50996, 859, 117724, 115347, 182353, 223835,
    213167, 108944, 151946, 183069, 99012, 174633, 164554, 183548, 200186, 170368, 210107, 61262,
    77429, 73732, 185269, 118277, 25886, 120862, 136269, 1320, 65044, 22857, 25716, 60785, 85855,
    29925, 164379, 162329, 51507, 190012, 18566, 194223, 51737, 73531, 46589, 213233, 29656,
    51572, 96441, 121408, 200929, 198232, 9399, 73583, 92649, 98792, 69545, 35373, 89970, 73620,
    170524, 70410, 81901, 3804, 192437, 54305, 24808, 141140, 46377, 184695, 38570, 65929, 17571,
    2672, 38892, 119692, 44976, 8999, 61312, 66668, 125434, 18458, 38754, 218667, 19661, 61365,
    200889, 137975, 192299, 159447, 201323, 167375, 51503, 102483, 73472, 225148, 61501, 61009,
    217315, 127474, 51852, 46706, 173050, 102713, 147607, 93174, 81218, 86644, 138147, 192403,
    96543, 129986, 170676, 52236, 46217, 80044, 107787, 69575, 187445, 79026, 40585, 30125,
    109362, 162981, 168078, 127883, 245078, 169524, 54500, 61786, 105991, 180131, 98806, 113456,
    10737, 79476, 10755, 79079, 43860, 251776, 66638, 65607, 69378, 147854, 226509, 206519,
    221458, 183819, 259367, 62217, 12323, 214866, 237612, 180297, 250466, 28807, 55270, 190607,
    199152, 193492, 204321, 209383, 110281, 128662, 234634, 68765, 242515, 75619, 253752, 154899,
    204961, 112723, 148731, 40338, 94680, 108640, 43291, 256507, 128413, 219991, 220053, 139878,
    261994, 179659, 49303, 97274, 43340, 95119, 220111, 254102, 232653, 199857, 175499, 37863,
    166683, 16118, 238193, 101910, 16245, 235807, 149163, 58871, 38422, 84206, 146778, 90627,
    124746, 265767]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [70282, 179074, 197473, 22322, 44115, 31196, 39897, 59215, 17302, 28441, 134197, 96106, 184564,
    43432, 69011, 1332, 30972, 33692, 41347, 17454, 224436, 44271, 64072, 44825, 64119, 129328,
    50732, 45203, 108782, 97550, 98142, 25443, 17519, 9014, 86274, 207375, 218364, 19781, 34769,
    70783, 164596, 155794, 137574, 254817, 179464, 30045, 194247, 74270, 147711, 3962, 185212,
    62134, 152203, 12544, 169596, 247823, 177945, 199778, 163049, 188638, 214182, 124300]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [33975, 7049, 117535, 28507, 104, 63780, 76888, 6939, 176251, 167816, 81321, 175257, 85677,
    105813, 34275, 44617, 25593, 81418, 164185, 69011, 41347, 170117, 41115, 72668, 41131, 129328,
    69006, 193431, 180777, 89806, 81552, 10786, 22815, 164001, 66005, 50949, 42068, 107932, 70345,
    65184, 80834, 42477, 66811, 99257, 149252, 30045, 185212, 134839, 18843, 74147, 184564, 7769,
    164134, 98970, 44758, 117711, 120908, 213254, 71167, 200902, 151880, 54400, 87856, 3224,
    26734, 142305, 96737, 96798, 147697, 92866, 156803, 29730, 46319, 185073, 82604, 62134,
    246416, 192701, 69704, 12544, 258219, 135117, 165575, 27218, 13429, 257983, 104514, 230098,
    161719, 261423, 148866, 97776, 210644]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [179074, 33943, 44115, 120482, 17302, 196870, 39897, 104, 117535, 176251, 7976, 28441, 34274,
    6939, 187730, 43432, 44496, 137806, 44271, 50732, 134197, 64097, 164185, 68992, 25593, 170113,
    91773, 64072, 64118, 108782, 33692, 26385, 80834, 98018, 42214, 29725, 95979, 200699, 66005,
    44825, 1332, 98970, 42068, 213254, 207375, 218364, 71167, 92284, 134529, 224436, 54400, 96586,
    3224, 102825, 92405, 147697, 185212, 38701, 138289, 68686, 62134, 170808, 152203, 246416,
    169596, 135117, 48864, 242995, 257983, 111458, 161719, 220069, 177945, 264663, 214182, 135821,
    84281]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [70282, 16810, 179074, 197473, 22322, 50802, 28441, 72668, 134197, 44115, 44271, 117535, 43432,
    129328, 69011, 45138, 41347, 184564, 19574, 33692, 17519, 70345, 127765, 149252, 151532,
    220551, 29802, 30045, 74266, 169519, 96737, 2451, 81976, 18671, 185212, 152203, 169596,
    258219, 247823, 199778, 162696, 97776]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [30837, 16857, 64930, 22280, 25043, 39805, 6939, 107147, 50354, 59327, 59219, 28507, 24040,
    70572, 117535, 104, 6945, 76853, 17137, 221326, 81321, 167816, 59248, 63861, 70625, 164001,
    31276, 64036, 7029, 403, 201252, 69006, 44590, 22777, 86474, 66005, 72829, 107932, 34200,
    159744, 176251, 163932, 17563, 91600, 18258, 247468, 22702, 96041, 129328, 81469, 61288, 508,
    59548, 17266, 41115, 28035, 72668, 1092, 31350, 98970, 59807, 227389, 85677, 95979, 136269,
    17624, 60009, 156586, 59817, 118251, 18171, 170117, 44758, 29597, 61279, 41131, 7769, 34542,
    149931, 44976, 128634, 193445, 59737, 97882, 23232, 34985, 66811, 42215, 22815, 164185, 38570,
    1008, 108853, 180777, 101633, 136087, 188674, 163713, 80872, 138566, 213233, 99257, 79953,
    87936, 74147, 64257, 1085, 17571, 41002, 114282, 1320, 76916, 42068, 197559, 10847, 117724,
    60770, 79890, 225148, 18546, 217124, 151857, 200902, 184900, 42477, 31714, 73206, 109060,
    46706, 96441, 174268, 45578, 79658, 87856, 11840, 210106, 96694, 183304, 3397, 82010, 183576,
    18671, 64524, 31030, 40128, 54319, 138289, 994, 25389, 2672, 65846, 43488, 188661, 60307,
    129257, 114336, 117711, 120908, 18458, 162329, 115347, 204034, 179860, 80834, 66759, 194752,
    73347, 121907, 9258, 200186, 151880, 167952, 73583, 206877, 9989, 193232, 2339, 35376, 200206,
    183264, 82322, 46969, 32569, 142305, 200926, 193267, 92474, 71545, 71555, 42697, 32313, 92866,
    217390, 134792, 98219, 98806, 26283, 201906, 88130, 156803, 108123, 88153, 71320, 134839,
    211309, 46319, 237062, 54833, 134992, 235868, 265461, 27118, 243632, 171099, 258219, 178622,
    135119, 83363, 23652, 204321, 165575, 246515, 4992, 190841, 177706, 242515, 258787, 163950,
    257983, 104514, 216812, 112723, 149675, 132425, 94680, 132595, 123841, 186797, 220069, 95119,
    141724, 144890, 57942, 175474, 175499, 215604, 37863, 111898, 85473, 39600, 124362, 238193,
    235793, 58369, 260462, 187221, 90627, 248119, 162216, 235305]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [59294, 17060, 167785, 33605, 34007, 22564, 184564, 212793, 38615, 40309, 7565, 17959, 41347,
    34288, 81418, 182256, 120548, 40913, 8133, 68129, 59938, 149252, 17236, 119196, 31331, 119692,
    119665, 222613, 113191, 8395, 167310, 2277, 164554, 137437, 184646, 34153, 96027, 28007,
    127474, 169519, 225282, 50949, 65044, 72843, 124907, 8999, 149273, 85855, 149999, 194223,
    18599, 29656, 183245, 81218, 189615, 54400, 96586, 41418, 147655, 109362, 162981, 43688,
    10293, 105991, 173116, 121533, 2513, 10755, 10786, 4110, 250466, 77600, 193492, 27218, 120181,
    234634, 235040, 183969, 230545, 232953, 40338, 43291, 221866, 148866, 166683, 16118, 101910,
    16228, 38186]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [44160, 44114, 118216, 168397, 17222, 40504, 120483, 167187, 59215, 172726, 193209, 7088, 44195,
    31805, 192219, 59151, 189638, 33605, 45168, 129421, 167160, 31986, 87421, 96027, 112929,
    68129, 149252, 383, 17048, 119196, 24308, 80748, 50848, 924, 154582, 200630, 90689, 170151,
    59938, 8999, 2277, 102272, 127474, 98016, 51871, 216076, 130016, 73885, 203458, 159143,
    122026, 41216, 50949, 24127, 41239, 112383, 129811, 65210, 141849, 164368, 214461, 42546,
    70888, 96298, 96586, 189240, 30077, 81256, 169519, 168078, 35542, 10245, 44037, 10293, 28994,
    11488, 121675, 138666, 67213, 244556, 160586, 207649, 232412, 150701, 235054, 94688, 262895,
    146199, 140080, 182135]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [44160, 120483, 17222, 40504, 172726, 59294, 44195, 193209, 7088, 33605, 31805, 192219, 189638,
    17048, 45168, 119665, 8133, 31986, 39853, 120734, 112929, 167311, 2277, 383, 41216, 80748,
    170151, 59938, 8547, 127474, 98018, 51871, 130016, 203458, 24127, 175846, 91796, 155773, 8999,
    141849, 18599, 164483, 70888, 86644, 96586, 147655, 30077, 147780, 81256, 46992, 43665, 43688,
    10245, 44037, 10293, 225282, 28994, 173116, 190312, 119377, 11488, 10786, 214884, 138666,
    250466, 160586, 55440, 27218, 150701, 48872, 181667, 246724, 40339, 94688, 113708, 250347,
    240979, 101910, 76443, 182135]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [44160, 168397, 17222, 59350, 44195, 193209, 34007, 167785, 33605, 45168, 212793, 120548, 17060,
    59151, 17959, 924, 87421, 41347, 81418, 38615, 40309, 180097, 8133, 170151, 68129, 149252,
    257, 17236, 69011, 119692, 40913, 59938, 2277, 164554, 63847, 41216, 119196, 80748, 50848,
    112341, 184646, 96027, 28007, 8395, 103024, 102272, 51871, 216076, 73885, 225282, 50949,
    41239, 34288, 154582, 31805, 124907, 129811, 65210, 141849, 89806, 42546, 127474, 29656,
    198358, 70888, 30045, 115708, 84726, 41418, 189240, 169519, 35542, 43688, 44037, 10293,
    105991, 28994, 173116, 121533, 10755, 138666, 77600, 88619, 136144, 244556, 120181, 150701,
    235040, 183969, 166683, 235237, 182135, 124746]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [30837, 16857, 33943, 39805, 50283, 6939, 33975, 70572, 117535, 17302, 178292, 24040, 40422,
    59248, 196870, 7029, 6945, 31276, 176251, 17266, 70625, 7088, 59294, 22815, 38615, 184606,
    40904, 34274, 403, 163284, 68992, 119669, 72829, 107932, 66005, 136269, 50816, 44707, 64097,
    1092, 159744, 65184, 170117, 95979, 96041, 61288, 17563, 28666, 248481, 112943, 167310, 23232,
    28035, 17624, 81469, 227389, 70345, 8133, 61279, 164185, 60009, 60076, 70943, 383, 7976,
    98970, 168408, 44758, 17571, 65044, 42068, 59737, 61312, 19661, 115318, 217124, 51737, 136087,
    217338, 213233, 81560, 79953, 107222, 9989, 87936, 74147, 31331, 65846, 164134, 50886, 213254,
    60785, 162329, 1536, 61491, 100769, 214384, 80834, 2981, 194068, 42477, 194752, 98018, 198800,
    183557, 225620, 61554, 96501, 93174, 73583, 54400, 84975, 46217, 3224, 11844, 29725, 96798,
    92474, 82010, 119377, 71609, 134839, 35205, 211309, 76985, 79476, 43862, 138289, 10786, 4110,
    141140, 44825, 8999, 61341, 66668, 18458, 170241, 200889, 102483, 99411, 194223, 38774,
    121907, 18599, 51852, 46706, 151880, 96441, 140459, 69280, 167952, 20015, 198232, 52588,
    86644, 138147, 154691, 92627, 3065, 79658, 190178, 96586, 102787, 170676, 147655, 47484,
    114513, 66916, 141340, 43665, 200926, 109362, 162981, 193267, 71555, 147697, 3411, 32313,
    225282, 98219, 40126, 183576, 18671, 173116, 26283, 35078, 40128, 156803, 88153, 77437,
    251776, 185073, 66638, 11778, 62120, 62134, 190378, 246416, 114659, 235868, 265461, 180297,
    244513, 55270, 4660, 171099, 248430, 12838, 145827, 229164, 178622, 83057, 137657, 209383,
    165575, 27218, 120160, 13429, 237681, 201065, 258709, 48872, 181667, 118958, 264843, 257983,
    149675, 224112, 132427, 174168, 40338, 132599, 182760, 123841, 144723, 49243, 31150, 21680,
    161719, 186797, 220069, 191705, 199751, 87018, 87035, 252887, 166683, 253812, 259428, 240979,
    238193, 101910, 76443, 235793, 63529, 58369, 38096, 145200, 149163, 58871, 84206]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [63768, 179074, 23958, 124854, 17292, 25043, 24089, 107147, 22442, 167785, 44496, 22564, 17975,
    220832, 27937, 22857, 7565, 34153, 18258, 44405, 97836, 107675, 33692, 7395, 34472, 64316,
    184680, 29437, 22395, 17060, 17236, 64072, 164271, 60290, 50996, 39876, 222613, 68129, 164379,
    164554, 68372, 7782, 34538, 108782, 1320, 187387, 859, 26385, 118758, 91773, 29597, 18566,
    73531, 92284, 29656, 69458, 192403, 68686, 212793, 25886, 1008, 64118, 120862, 51114, 25716,
    136275, 42355, 117724, 2720, 85855, 115458, 137975, 192299, 115347, 223835, 213167, 73472,
    218364, 174633, 188674, 149336, 9399, 134529, 69545, 35373, 52236, 32531, 73620, 107787,
    84994, 3804, 168078, 90988, 2532, 82046, 38701, 79079, 24808, 185269, 112463, 221458, 214866,
    165172, 138727, 68765, 242515, 104514, 189337, 111458, 261994, 49303, 43340, 177945, 264663,
    84281]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [22280, 64930, 120483, 124854, 25043, 59327, 107147, 28507, 164001, 40504, 50354, 189638, 104,
    59219, 167816, 167785, 212793, 18258, 221326, 63861, 22781, 81321, 201252, 39853, 59938,
    59643, 80748, 64036, 508, 120734, 76853, 34542, 59817, 826, 29597, 200902, 152005, 38570,
    1085, 149931, 59807, 108853, 29437, 197559, 180777, 155443, 31714, 34985, 42215, 99257, 34819,
    30077, 130016, 142305, 44037, 3397, 20274, 54319, 60037, 41131, 994, 24127, 51114, 117711,
    60770, 115347, 18546, 193677, 188674, 138566, 8603, 80947, 73839, 10093, 81256, 96694, 92866,
    217390, 190312, 88130, 108123, 35704, 54833, 258211, 204321, 246515, 242515, 163950, 168588,
    153592, 104514, 168204, 246724, 216812, 258009, 94680, 95119, 39600, 124362, 219072, 260462,
    84281, 76819, 162216]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [63768, 23958, 124854, 25043, 38540, 24089, 17323, 189638, 97836, 221326, 44386, 167785, 212793,
    59219, 17074, 44496, 22564, 188770, 22777, 18258, 826, 17060, 6967, 22363, 222609, 50354,
    27937, 41115, 59643, 34153, 120734, 64316, 22395, 44405, 64036, 108853, 29593, 164379, 73531,
    164554, 40504, 348, 24127, 108782, 60290, 859, 91773, 175013, 125445, 174633, 149336, 34985,
    80947, 2672, 120862, 51114, 7565, 10847, 184918, 192299, 213167, 18546, 193677, 42215, 152005,
    65470, 154716, 134529, 78986, 147759, 217440, 32531, 47526, 210107, 130016, 81256, 3804, 3309,
    90988, 53962, 214440, 53013, 108117, 2532, 185269, 112463, 35704, 68686, 222178, 214866,
    165172, 247764, 68765, 168588, 75619, 168204, 246724, 216812, 189337, 132479, 49141, 193970,
    124122, 49303, 43340, 173467, 177945, 265785, 84281, 162216, 58989]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [23958, 22280, 25043, 107147, 25090, 59327, 104, 76853, 28507, 63861, 97836, 59219, 212793,
    221326, 167785, 129328, 18258, 22564, 27937, 167816, 187730, 164001, 120548, 22777, 17060,
    119196, 7565, 201252, 34153, 68129, 17236, 72668, 64036, 85677, 222613, 22395, 81321, 7769,
    17975, 34542, 40309, 119692, 59817, 64316, 29597, 180777, 164554, 73732, 107675, 25886, 7782,
    149931, 1320, 859, 108853, 85855, 164379, 151857, 73531, 149336, 34985, 9298, 152005, 192403,
    3397, 29730, 41131, 1008, 1085, 65929, 38892, 25716, 72843, 117711, 117724, 60770, 115347,
    73472, 225148, 101633, 200902, 188674, 29656, 42215, 99257, 34819, 102713, 81218, 147759,
    52236, 73620, 142305, 96694, 3804, 96737, 168078, 105991, 201906, 108123, 2532, 185212, 24808,
    185269, 35704, 227442, 214866, 258211, 152750, 204321, 234634, 242515, 104514, 235040, 112723,
    232953, 94680, 221866, 128413, 261994, 179651, 43340, 95119, 37863, 187221, 90627, 162216]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [30837, 16857, 197473, 23958, 107147, 63780, 25090, 76853, 104, 168397, 117535, 6939, 28507,
    7049, 59327, 28907, 59252, 17060, 81321, 7029, 176251, 22564, 167785, 31276, 34007, 70625,
    33605, 59350, 257, 167816, 212793, 95951, 38615, 129328, 29197, 189699, 69006, 24040, 17137,
    159744, 175257, 81418, 66005, 120548, 34288, 44590, 85677, 167734, 164001, 1092, 136269, 7565,
    72829, 31968, 184564, 41115, 22815, 41347, 34275, 107932, 34153, 8133, 68129, 44758, 17236,
    72668, 105813, 149931, 136275, 70345, 28007, 29597, 96041, 40309, 69011, 24324, 156586, 28673,
    59817, 8395, 119692, 76916, 96027, 193431, 66811, 119196, 95979, 76995, 41131, 7769, 34542,
    72446, 97550, 50996, 101956, 60770, 217124, 2277, 164554, 138566, 30045, 137437, 17959, 61279,
    50949, 25886, 1008, 1085, 17571, 2672, 100158, 44976, 1320, 98970, 184646, 188661, 60307,
    65044, 50886, 128634, 117724, 180777, 18458, 85855, 29925, 1862, 19661, 61365, 89806, 115347,
    51507, 125219, 1917, 71167, 80834, 151946, 200902, 73206, 121907, 29656, 81552, 149252, 9298,
    149375, 73583, 129986, 3076, 41418, 70410, 73885, 96694, 169519, 113427, 121533, 185212,
    134839, 10665, 82604, 38570, 65929, 164271, 120862, 8999, 114336, 117711, 125434, 120908,
    38754, 103024, 201323, 149999, 225148, 183069, 1719, 195475, 188674, 127474, 213233, 203771,
    164584, 51572, 99257, 200186, 173050, 151880, 138119, 121408, 183245, 174268, 170406, 220551,
    81218, 138147, 54344, 96543, 189615, 92627, 87856, 183264, 89970, 3224, 211194, 32569, 138210,
    96737, 200926, 2451, 109320, 40585, 128966, 96798, 109362, 162981, 168078, 127883, 43688,
    42697, 147697, 92866, 225282, 20274, 105991, 183576, 18671, 64524, 157081, 173163, 201906,
    12055, 118348, 29730, 76985, 82579, 46319, 10755, 43860, 121693, 237062, 206519, 227442,
    115977, 74525, 203504, 69704, 12544, 55270, 258219, 68213, 157706, 204321, 110281, 120181,
    195861, 234634, 242515, 253923, 104514, 235040, 230098, 183969, 112723, 230545, 148731, 40338,
    94684, 193970, 256507, 128413, 161719, 49303, 221879, 133032, 261423, 144929, 175499, 37863,
    166683, 85473, 97780, 16228, 235793]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [70282, 16810, 22280, 50283, 22322, 22395, 39991, 163972, 22446, 39805, 28441, 50802, 97836,
    59294, 7395, 40621, 25630, 44363, 19574, 50816, 31331, 45138, 25716, 200889, 162329, 217315,
    92649, 180131, 98806, 113456, 54233, 122165, 73732, 185269, 169596, 190607, 247823, 209383,
    101910]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [22280, 39805, 64930, 25043, 76888, 7163, 63847, 18258, 59219, 221326, 140240, 201252, 6945,
    59151, 29917, 64036, 25630, 70572, 50848, 118251, 113191, 170117, 182256, 22702, 19572, 924,
    87421, 41239, 59807, 154582, 193445, 138047, 115708, 17266, 25389, 1129, 114282, 45168, 42068,
    34200, 59548, 65360, 42546, 204034, 184900, 42477, 31714, 129902, 19179, 194752, 61023,
    196927, 73347, 102272, 51871, 9989, 224447, 52704, 189240, 238684, 141340, 98219, 122165,
    88619, 135119, 83363, 216812, 238193, 101910]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [16810, 64930, 39805, 22280, 50283, 25043, 163972, 17292, 22442, 119665, 18258, 221326, 76888,
    19574, 6945, 97836, 59294, 22963, 170117, 25630, 22702, 31331, 118251, 193445, 138047, 17266,
    7782, 81469, 61288, 42068, 112943, 162329, 194223, 73531, 19179, 149336, 61009, 217315, 98219,
    180131, 98806, 122165, 73732, 185269, 69378, 135119, 258709, 258194, 254102, 238193, 101910]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [70282, 16810, 64930, 22280, 68769, 163972, 22442, 39991, 39805, 76888, 63847, 97836, 25630,
    22702, 59151, 44363, 60149, 19572, 31331, 87421, 41239, 45138, 120804, 29917, 42068, 65360,
    42546, 182256, 121436, 180131, 165005, 54233, 122165, 73732, 135119, 83363, 209383, 101910]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,7,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,5,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,7,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,5,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,3,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,3,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,1,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,3,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,1,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,1,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,7,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,5,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,7,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,5,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,3,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,3,7) (0,1,1) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,1,5) (0,1,1) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,3,5) (0,1,1) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,1,7) (0,1,1) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,1,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (5,2,5) (2,1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-1,-1) (0,1,1) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-3,-3) (0,1,1) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-1,-3) (0,1,1) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-3,-1) (0,1,1) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,-1,-1) (0,1,1) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-5,-5) (0,1,1) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-7,-7) (0,1,1) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-5,-7) (0,1,1) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-7,-5) (0,1,1) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,-3,-3) (0,1,1) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-1,-5) (0,1,1) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-3,-7) (0,1,1) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-1,-7) (0,1,1) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-3,-5) (0,1,1) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,-1,-3) (0,1,1) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-5,-1) (0,1,1) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-7,-3) (0,1,1) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-5,-3) (0,1,1) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-7,-1) (0,1,1) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,-3,-1) (0,1,1) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (5,2,5) (2,-1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,7,-1) (0,1,1) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,5,-3) (0,1,1) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,7,-3) (0,1,1) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,5,-1) (0,1,1) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,3,-1) (0,1,1) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,3,-5) (0,1,1) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,1,-7) (0,1,1) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,3,-7) (0,1,1) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,1,-5) (0,1,1) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,1,-3) (0,1,1) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,7,-5) (0,1,1) R10.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,5,-7) (0,1,1) R10.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,7,-7) (0,1,1) R10.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,5,-5) (0,1,1) R10.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,3,-3) (0,1,1) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,3,-1) (0,1,1) R10.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,1,-3) (0,1,1) R10.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,3,-3) (0,1,1) R10.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,1,-1) (0,1,1) R10.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,1,-1) (0,1,1) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (5,2,5) (2,1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-1,7) (0,1,1) R10.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-3,5) (0,1,1) R10.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-1,5) (0,1,1) R10.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-3,7) (0,1,1) R10.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,-1,3) (0,1,1) R10.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-5,3) (0,1,1) R10.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-7,1) (0,1,1) R10.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-5,1) (0,1,1) R10.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-7,3) (0,1,1) R10.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,-3,1) (0,1,1) R10.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-1,3) (0,1,1) R10.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-3,1) (0,1,1) R10.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-1,1) (0,1,1) R10.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-3,3) (0,1,1) R10.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,-1,1) (0,1,1) R10.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-5,7) (0,1,1) R10.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-7,5) (0,1,1) R10.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-5,5) (0,1,1) R10.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (5,2,5) (8,-7,7) (0,1,1) R10.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (5,2,5) (4,-3,3) (0,1,1) R10.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (5,2,5) (2,-1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,0,0) (0,1,1) R10.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (5,2,5) (1,0,0) (0,1,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo2.R10.PosX

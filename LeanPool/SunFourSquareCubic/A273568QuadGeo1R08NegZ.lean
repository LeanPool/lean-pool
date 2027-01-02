/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R08Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R08.NegZ
/-- Packed bitset 0 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask0 : Nat := sunMask% [
  "8f8fcf3fffff5f3f5fff0f4f2f2f6f4f6f4fffff4fcfcfcf1f0f4f5f0fff8f8fcf1f1f5fffffff0fffef4f",
  "4fcfafffef3f2f6f8f8fcfffffffaaffffc12f4ff66f6fa22f7fffffff99dfdfff4f4ff11f5ff00f4fc74f",
  "4fffffff848f4fa00f6f804fefdbffdfa62f6fa88fcfb89fcf3bffef782f4f3f8f4f3a2f6ffa0f4fffffff",
  "384f5ff80f4ff80f5fffffffba0f4f3c0f6ffa1fef38ffcffaffcfba2f6fb88fcfffffffa3ffefffffff04",
  "0f6faaafef020f6f084f6f004f6f101f6f0f0f6f131f7f4cff6f060f6fc88fef00fffffeffefaabfefffff",
  "ff9ccfff32ffff102f4f140f4fffffff322f6f19ff5f104f4f132f4f102f6f131fff101f4fffffff100f7f",
  "105fcf9bffdf322f7f98afcf9fffcfafffef88efcf8ccfcfaaefef8acfefaacfcf89ffcf9ddfdfaaefefff",
  "ffff88cfcfcccfffaaefef88cfcf8affcfabg10/9a9fcfeaffef023f4f061f6f223f6f021f6f0a5f4f025f",
  "4ff6ff4f1fff5f8b9fcf465f5f17ff5f8f9fff02dfcf8affcf6e7f6f8affcf9a9fef36ffeff22f6f170f6f",
  "ffffff160f6f7a5f6f126f6f120f7f320f6f130f6ff30f6f360f6g13/9affff323f6fba8fefbbffff33fff",
  "f33ff7f3fff7f7fff7fffffffbbfffff7ff7f33ff7f7bff7f33ff7fbbffff37ff7f77ff7f33ffffbbffff3",
  "3ff7fffffffeccfcfaaffefa8afcfac8fcfaaafefaa8fcfa8ffcfffffffffcfcfa8ffcfabafcfa88feffff",
  "fffa88fefe8cfcfeeffcfffffffa88fcfafcfdffeffff056f5f044f5f366f7f0f4f5f1d5f5f044f5f146f5",
  "f046f5f074f5f045f5f0d4f5f044f7f044fdfaeffdf266f7f9fcfdfa88fcf33ffff757f5f24ff4f333f7ff",
  "fffff284fff204f4ff00f4f711f5f234f4f200f4f362f6faaafef205fcfffffff26ff6fafcfcf9f9fdf37f",
  "fff1dbfff151fdf373fff17ffdfff7fff155fdf3f1fdf9f9fdf171fdfffffff9d9fdf3f3fffd75fdf9fffd",
  "fbfffff9d9fdfffffdfffffffffef4fffcf4f7fef6fefcfcf6fcf4f6fff4f7fef6fffcf4f6fcf4f7fdf5f6",
  "fdf4fefcfef6fcfcfefffcfefef6g13/3affef02af6f060f6f326f6f131f7f1b5f7fffffff121f6f131f7f",
  "474f6f131fffffffff0f0f6ffacfefffffffa2bf6f8a8fff889fcf22ffeff5ffcfffffff223fef221fcf0f",
  "ffff095fcf101fffffffff4f1fdf011fcf2c1fcf889fef267fef8affcf263fefccdfcf888fcf2fffef002f",
  "4f040f4f666f6fffffff0e4fff444f4f100f4f050f4f1b0f4fffffff151f5f000f6fffffffceffefe66f6f",
  "aaafcfafaffffeffff08afff1d9g15/084fff086g15/2b0fff080fff8c0fff4c6fff195fffaaffff3b3fff",
  "889g117/2effef883fef0c1f6f2b3fef2a3f6fffffff085f6f1f1f6f0f9f6faf3f7f2a3fff0c1f6f089f6f",
  "085fef8fffef2a3f6fa89fef"]

/-- Packed bitset 1 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask1 : Nat := sunMask% [
  "8f8fcf3fffff5f3f5fff0f4f2f2f6f4f6f4fffff4fcfcfcf1f0f4f5f0fff8f8fcf1f1f5fffffff0fffef4f",
  "4fcfafffef3f2f6f8f8fcfffffffaaffffc12f4ff66f6fa22f7fffffff99dfdfff4f4ff11f5ff00f4fc74f",
  "4fffffff848f4fa00f6f804fefdbffdfa62f6fa88fcfb89fcf3bffef782f4f3f8f4f3a2f6f7a0f4fffffff",
  "384f5ff80f4ff80f5fffffffba0f4f3c0f6ffa1fef38ffcffaffcfba2f6fb88fcfffffff23ffefffffff04",
  "0f6faaafef020f6f084f6f004f6f101f6f0f0f6f131f7f4cff6f060f6fc88fef00fffffeffefaabfefffff",
  "ff9ccfff32ffff102f4f140f4fffffff322f6f19ff5f104f4f132f4f102f6f131fff101f4fffffff100f7f",
  "105fcf9bffdf322f7f98afcf9fffcfafffef88efcf8ccfcfaaefef8acfefaacfcf89ffcf9ddfdfaaefefff",
  "ffff88cfcfcccfffaaefef88cfcf8affcfabg10/9a9fcfeaffef023f4f061f6f223f6f021f6f0a5f4f025f",
  "4ff6ff4f1fff5f8b9fcf465f5f17ff5f8f9fff02dfcf8affcf6e7f6f8affcf9a9fef36ffeff22f6f170f6f",
  "ffffff160f6f7a5f6f126f6f120f7f320f6f130f6ff30f6f360f6g13/9affff323f6fba8fefbbffff33fff",
  "f33ff7f3fff7f7fff7fffffffbbfffff7ff7f33ff7f7bff7f33ff7fbbffff37ff7f77ff7f33ffffbbffff3",
  "3ff7fffffffeccfcfaaffefa8afcfac8fcfaaafefaa8fcfa8ffcfffffffffcfcfa8ffcfabafcfa88feffff",
  "fffa88fefe8cfcfeeffcfffffffa88fcfafcfdffeffff056f5f044f5f366f7f0f4f5f1d5f5f044f5f146f5",
  "f046f5f074f5f045f5f0d4f5f044f7f044fdfaeffdf266f7f9fcfdfa88fcf33ffff757f5f24ff4f333f7ff",
  "fffff284fff204f4ff00f4f711f5f234f4f200f4f362f6faaafef205fcfffffff26ff6fafcfcf9f9fdf37f",
  "fff1dbfff151fdf373fff17ffdfff7fff155fdf3f1fdf9f9fdf171fdfffffff9d9fdf3f3fffd75fdf9fffd",
  "fbfffff9d9fdfffffdfffffffffef4fffcf4f7fef6fefcfcf6fcf4f6fff4f7fef6fffcf4f6fcf4f7fdf5f6",
  "fdf4fefcfef6fcfcfefffcfefef6g13/3affef02af6f060f6f326f6f131f7f1b5f7fffffff121f6f131f7f",
  "474f6f131fffffffff0f0f6ffacfefffffffa2bf6f8a8fff889fcf22ffeff5ffcfffffff223fef221fcf0f",
  "ffff095fcf101fffffffff4f1fdf011fcf2c1fcf889fef267fef8affcf263fefccdfcf888fcf2fffef002f",
  "4f040f4f666f6fffffff0e4fff444f4f100f4f050f4f1b0f4fffffff151f5f000f6fffffffceffefe66f6f",
  "aaafcfafaffffeffff08afff1d9g15/084fff086g15/2b0fff080fff8c0fff4c6fff195fffaaffff3b3fff",
  "889g117/2effef083fef0c1f6f2b3fef2a3f6fffffff085f6f1f1f6f0f9f6faf3f7f2a3fff0c1f6f089f6f",
  "085fef8fffef2a3f6fa89fef"]

/-- Packed bitset 2 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask2 : Nat := sunMask% [
  "g114/bbffffffff7ff7ffffbbff7g17/7ff3ff7ff3ff6fe7ff6g19/a3ffeffbffffa7ff6fabffffffffeff",
  "bffefff6f6fffaf6fff3f7fff2f6fffffffff6f7ffbafeffb3f7ffffffffbg11/b7fefbbffeffbffffbbaf",
  "eg14/3g11/5g10/bbbg15/9f9fffbfbfff7g19/dffff3g10/bbg12/dg13/cffd4fcffffffffb6f6fffffff",
  "394ffffbefff5f6f6f7ffffffbg11/94f7fffffff9fffff3b6f7f99efcg15/efefedefffffffffcfdfefff",
  "ffffedffdfffffffffeg10/dg12/efefffefffffffffeg11/9g15/cffffffffb7f7f039f6g23/7fefffeg1",
  "5/dfffafffffffffdfefffefcfffcfffdfefffffffffefefbf8fefffffff9f8fffffffffbbefffdfcfffbb",
  "afeffffffffbg23/bffffffffefbbefefbffffffbffffffff7g11/7g17/7f33ff7ffbffff77ff7ffbg11/7",
  "ff7ff3fffffbffff3fff7fffffffffcfdfbfffffffefffff8fdfbfbfffafag19/dfadffdfefeffffdg12/d",
  "fffefffffffffdfffffffad8fdfffcg13/7faf4fffffff7f8f6f7fffffffaf4f7ff7ff7fad6g10/5g11/76",
  "fffa7ffffefffffa7ff7fbg19/7f7ff7g22/e76f7ff7ef7fffffffe7ef7ff7g12/efffe77g39/b51fffff3",
  "fff37g10/77ffff7fffff9fbfff77g23/7ffff9fffffbg25/ef6fffcfefffff7fefcfefffffff6fff7ffff",
  "fffffef6f6fff6g15/efefffefefefffefefef6g13/7fffffffefffafcfff3fffff3f9g17/9fffffbfff6g",
  "19/cg15/afbfffefcfffffffef67ffeg13/3f3fff27g16/179fffffffff6ffffff5g11/dffffa77fef8fff",
  "ef27ffefddffef9fffefffffffffef6fb54f6f7f7f7g19/93ef6f05ff6fffff6g25/dg11/abefefbg18/dd",
  "g46/9g22/bbffffbbffffb9dg117/7fffefffffffbf9fef3f3g15/bf5f7f1fdfef1fbfffffff7g15/df6ff",
  "f7fffffffff3f7f6fbf9fef"]

/-- Packed bitset 3 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask3 : Nat := sunMask% [
  "g114/bg17/bg35/efffeg19/bg11/efffefeg19/6fffffffefff3fffff3fefffffffff6fffffafeg27/7fe",
  "fbfffefffffffbfefeg67/7g19/dg149/efefedg10/cfdfeg45/efefffefffffffffeg11/dg15/cfffffff",
  "ff7fff2fbfeg29/eg19/ag11/efffefcfffcg19/bf9g23/efffffcg49/efffffefbg47/3g197/eg53/eg11",
  "/eg25/7g29/efffffeg29/eg46/d9g101/efefffdfefffffffefdfeg29/eg15/efeg13/efeg15/7fffffff",
  "efffafdfffbfffff3fdg17/dfffffffff6g19/cg15/afffffefdg27/3fffff6g17/7fbfffffffff6g23/af",
  "ffefffffff2fffefffffeg17/effd7g29/efeg11/eg41/efbg19/dg75/bfffffffdg219/"]

/-- Packed bitset 4 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask4 : Nat := sunMask% [
  "g114/bg12/7ffffbfff7g17/7ff7ff7ff7ff6fe7ff6g20/7g11/7ffefefffffffffefffffffff6f6fffafe",
  "fff3f7fff3f7fffffffff6f7fffffeg27/7feg13/bfefeg55/bg11/7g35/bg27/dfff5fdfffffffff7f7ff",
  "fffffbfdg34/d5f7fffffffbfffff3f7f7g21/efefedefffffffffcfdg34/dg12/efefffeg21/bg15/cfff",
  "ffffff7fff27bg31/eg19/eg11/efffefefffefffffeg11/efff8feg21/eg55/efffefefbg15/7g11/7g17",
  "/7f37ff7g11/7g14/7ff7ff7g24/efdfbfffffffefffffcfdfbfbfffffag47/dfffeg39/7feg11/efff7ff",
  "fffffefff7ff7g17/7g11/7ffffe7ffffefffffe7ff7g49/ef6fffffff7fffffffefef7g61/b51ffffffff",
  "f37g11/7ffff7g36/7ffffbfffffbg25/efefffcfefffffffefcfffffffffeg13/efeg21/efefffefefeff",
  "fffefeg15/7fffffffefffafcfff3fffff3g29/6g19/cg15/ag15/eg19/3f7fff67g16/77g10/6ffffff7g",
  "11/dffffe77fefafffff27ffffffffefffffeg11/6ff57f7fff7f7g20/7ff6ff7ff6g45/efefbg66/dg22/",
  "bfffffbg129/efffffffbfffef7g17/bf5f7fffffeg11/7g15/df6fff7fffffffff3f7f6fffffef"]

/-- Packed bitset 5 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask5 : Nat := sunMask% [
  "g114/aeg11/66f7fb37f7fffffffbfffffff6f7ff3ff7ff26ffff7ef7ffffffff6ef7faeefffebeffffbff",
  "ffa66f7faafffffag10/7a2f7fbfaffffb3f7ffa2f7fffffffba6f7ffaff7ffag10/ba2fffbf2f7ffeg16/",
  "beafffbabfffffffffbbg11/7ffffbbbfffb33f7fffffffb37f7fb3ff7fbf7f7g13/bf3f7fffffffbbg10/",
  "bbbfffffffffdcefff33ffffdcffdf1f6f5fffffff326f7f99ffdf9f6f5f53ffff10ff7f5fffff32g10/10",
  "6f7fbaffffbfffff32ef7fbag16/afffdfecffffbfffffaeffffafffdfadffdfbfffdffeg10/bdffffecff",
  "ffaeg16/bg11/bag10/4f7f5f065f7ff37f7f22df7f8fffdg13/1fff5fdfdfdf6e7fff97ff5fffffffaaff",
  "ffeeffff6e7f7fabfffffag11/aafffff8fffffffff9e8ffffadfff9aefffffffffbbdfffffcffffbeg22/",
  "bffffbabfffbabfffbffffffbffff33ff7f3fff7fffff7fffffffbbfffff7ff7f7bff7f7bff7f77ff7fbbf",
  "fffffff7f77ff7ffbfffffbffff3fff7ffffffffccfffaeffffaeaffffccfdfbfbffffe8fffacffdg13/bc",
  "ffdfffffdg13/bfffffeeeffffeg10/aebfffffeffffeffff676f7f4f4f5f77ff7f4f4f5fffdfdffffffff",
  "eff5f546f5ffffffff55fdfcd5f5f666fffeefffffeffff666f7ffffffffccg15/eeff5fff7fffffffffee",
  "efffef6ffffeffdffddfdfffcfdffc4fdfff6f7fffffffeeg16/efffff9fdfff37ffff1dbfff151ffff73f",
  "ff37g11/77fff3fffff9fffff57dfffffffff9d9fff3f7g15/bg25/efdfffcfdfffffffefcfdfefcfdfeff",
  "fdf7fffffffcfffffffff7fdfdfffffdfefefffefefffefffffefeg15/7effff12afff060fff33ffff13g1",
  "7/2ffff13dfff77dfff1b1fffffffff0f6ffffaefffffffffa2bg10/cdfff26g16/373fff26ffff9ffffff",
  "f7fff36g10/5fdfdf15ffdffc3fdf8cffffeeffffaeffff66ffffeeffff9cg10/006fff047fff777ffffff",
  "fff8eefffc46fff96ffff956g15/9dg24/7fffafffffbg11/98bg21/99dfff99g16/7fffff3b3fff9c0fff",
  "5f6fffbbffffbaffff3b3fffbbbg117/3fffff993fff1f1fff7bffff3b3f7fffffff995f7f1fff7f3fdf7f",
  "ffff7f3b3fffffffff5dff7fbbffffbfffff3b3f7fbfbfff"]

/-- Packed bitset 6 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask6 : Nat := sunMask% [
  "g114/ag12/7ff7fbfff7g17/7ff7ff7ff7fffff7ff7ffffffff7ff7fffffffeg12/7ff7fag19/6f7fffaff",
  "fff3f7fff2f7fffffffff6f7g25/bf2f7g19/bfeg28/7ffffbfbfffbfbg15/bg25/3g21/bg27/dfff7fdff",
  "fffffff7f7fffffffbf7g15/7g18/dff7fffffffbfffff7fff7fbg23/edg10/eg11/efffdg20/dfffffdg3",
  "4/bg15/dff75fffff7ffff7g26/dg14/7ffdfffffffeg11/efffffeg25/8fffffffffbfag11/eg11/dg39/",
  "bfffffbfbfffbg15/7g11/7g14/7ff7g13/7fff7g14/7ff7g27/cfffag12/dcfdfbfbfffff8g22/dffdg25",
  "/eg25/eg13/7fef4fffffffffdf7f5g17/5ff76f7ffffffff5ffffed5f5ff7ffffeg11/eg13/eg39/ef6g2",
  "9/6f7g49/b51fffff3fff37g11/77fff7g11/77g11/d9g21/bg25/efffffcfffffffffefcfffffffffeg13",
  "/cg29/efffefffffefeg15/7fffffffefffafcfff3fffff17g17/7fffff7dfff77g34/a7g34/3f3fff67g1",
  "6/37g17/5fffffd3fdffdffffefffffafffff67ffffefffffdg13/6ffff57fff7f7g21/d7fffff56g16/dg",
  "28/efffffbg72/deg15/bfffffbfffffbg119/7g11/bfdfff7g17/bf7f7f1g15/7g17/7g13/3f7f7ffffff",
  "f"]

/-- Packed bitset 7 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask7 : Nat := sunMask% [
  "g114/aeg11/6ff7ff3ff7g20/3ff7ffefffff7ff7ffffffff6ff7fafffffebfffffbfffff7ff7faafffffb",
  "g14/7fbffffffbff7ffbff7fffffffbbfffffbff7ffbg10/bbg28/bg17/bg17/bfffffbg11/b7ff7fbfff7",
  "fbfff7g13/bfff7fffffffbg11/bg11/dcffff7fffffdcffdf7fffdfffffff7fff7fffffffdfffdfffffff",
  "5fffff5fffff7eg10/5efffffeg10/7eff7g19/efffdfecg10/eeg10/efffdfffffdffeg16/edfffffeg28",
  "/bag10/cfffdfbeg34/9fffdfdfffdffeffffdfffdfffffffafffffeffffffeffffeffffffag11/ag16/be",
  "g11/ag10/bbg11/bg23/bffffbaffffbaffffbffffffbffffbfff7f3fff7fffff7g14/7ff7ffbg10/7fff7",
  "fbbg10/77fffffbg28/bfffffbg11/bg29/bfffdfffffdg13/bg41/efffffefffdfffffffdfffdg14/effd",
  "ffcffdffffffffdffffcdffdfeeg29/eg17/eff7g19/effffffeg17/effffffff7g25/eg11/3ffffffdfff",
  "f35fffff7ffff37g11/7ffff7fffff9fffff77g10/9dffffbg17/bg27/dfffffdfffffffefffdfffffffef",
  "ffdg19/7fffffffffdfefffffeg11/eg17/7fffffb3ffff37ffff33ffff13g17/3ffff1fffff77g35/3g34",
  "/77ffff66g16/36g10/dfffff15fffffcffffccffffeeffffaeffff66ffffeeg16/c0fffff4fffff7g22/d",
  "6ffffddg16/ddg28/efffffbg11/98g28/dg17/7fffff3bfffffeg10/bbffffbaffff3bffffbbg118/7fff",
  "ffddffffbfffff7bffff7fff7fffffffbbff7f1fff7f3fff7fffff7f3bg10/5dg10/bfffff3bff7fbfffff"]

/-- Packed bitset 8 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask8 : Nat := sunMask% [
  "8cffff36fff3c4ff1804ff9864ff5f04ff11ffffff8cff9804ff1814ff10ffffff04ffd0c4fff404ff1426",
  "ff3ae6ff7f8cffd804ff35abffbfa6ff369fff1ff4ff5fa0ff1580ff1588ff9c80ff9480ff1c90ff94d4ff",
  "5ff2fff6e2ff3691ff55a2ff3fa2ff3fb9ff9d80ff37faffbff6ff3f76ff77aaffbbaaff3362ff3faaffbb",
  "a2ffb322ff3b32ff3333fff3aaffbbffffff22ff33ffffffa2ff3feaffff22ff339cffbfa6ffb684ffd08c",
  "ff90adff9584ff99ffffff94ff908fff98d4ff909cff90ffffffc4ff90cfff90aeffb2a6ffff8cff9cffff",
  "fffcfffff2ff32f4ff10f5fff0ffff1ff3ff33f8ff98f1ff19f5ff5cffff10fffffff0ffbff2ff32f4ff54",
  "f2ff32faffbffcff98f1ff31ecffbf2eff362fff102fff50ffffff2cff51acff98afff102dff18fcff123c",
  "ff90afffb4ffffffaeff102eff32afff3faeff982cff3faag10/4fff540fff1066ff77ffff118affd8ffff",
  "ff43ff189fff9912ff120aff90d3ff11ffffff2aff32e7ff7f9aff9802ffb1caffbfffffff04ff94f0ff90",
  "20ff9100ff91aaffba80ff90ffffff10ff9090ff9023ffb2c4ffd431ff9fffffffbfffbfaaffbe00ffffbf",
  "fffffaff7314ff5910ff5974ff5510ff519cffd9f0ff5150ff5910ff5170ff5110ffd1d0ff5110ff55f6ff",
  "73baff7f98ffd910ff71ccffff2aff320fff104dff5428fff108ff11ccffdcffffff5dff5d18ff1f9cff98",
  "aaffbac8ff1108ff10faff33ffffff98ff9f08ff35ccffffeeffffccffdfedffdfeeffffdfffdffdffdfff",
  "ffffccffdffcffdfdcffdfddffdfccffdfeeg10/eeffffccffdfccffffaaffbf3bff33ffff332aff3f2aff",
  "3fffffffaaffbaaaff322aff3a3aff32ffffff2affb2eaff3a2affb22aff32bbff3fffffff2bff33g108/b",
  "8ffbffffffff4ff94f0ff96ffffff20ff95e8ffbca8ff9c22ffbc30ff9430ff9420ff96faffdca8fffc2af",
  "fb6f2ffbfa8ff9c20ffb5f8ffbf22ff3204ff1050ff10b0fff111ff1199ff99ffffff00ff1810ff1054ff5",
  "400ff90e4ff10ffffffaaff3ab3ffbf9bff99ffffffbffffffafffag12/20fff120fff9g12/20fffa74fff",
  "632fff031fff9e8fff020fff022fff6aaffffecfffc64fff5acffbfffffff84ff94c4ffd4e4ffd5ffffff8",
  "cff99c4ffd480ff9a90ff90fffffff0ff90d1ff91c4fff4a2fff2ffffff8aff9eafffb388ffbf22ff3604f",
  "ff4fffffff0ffff60ff3588ffbc88ff345fff3fffffff38ff3422ffb6f1ff7440ff3433ff37a2ff3f98ffb",
  "c98ffbddcfffff6ff76fcff74f6ff76fffffd54ff75dcfffcd4ff7f74fffe54ff7476ff76fcfffcd4ff74f",
  "fffff76ff76f6ff7ffeffffd7ff75g10/7ffdff9bffff13f9ff13f9ff1ffdff9bfbff33ffff1bffff13f9f",
  "f17fbffb3f9ff13fdff57fffffffbff3ffbff9bf9ff33"]

/-- Packed bitset 9 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask9 : Nat := sunMask% [
  "8cffff36fff344ff1804ff9864ff5f04ff11ffffff8cff9804ff1814ff10ffffff04ffd0c4fff404ff1426",
  "ff3ae6ff7f8cffd804ff35abffbfa6ff369fff1ff4ff5fa0ff1580ff1588ff9c80ff9480ff1c90ff94d4ff",
  "5ff2fff6e2ff3691ff55a2ff3fa2ff3fb9ff9d80ff37faffbff6ff3f76ff77aaffbb2aff3362ff3faaffbb",
  "a2ffb322ff3b32ff3333fff3aaffbbffffff22ff33ffffffa2ff3feaffff22ff339cffbfa6ffb684ffd08c",
  "ff90adff9584ff99ffffff94ff908fff98d4ff909cff90ffffffc4ff90cfff90aeffb2a6ffff8cff9cffff",
  "fffcfffff2ff32f4ff10f5fff0ffff1ff3ff33f8ff98f1ff19f5ff5cffff10fffffff0ffbff2ff32f4ff54",
  "f2ff32faffbffcff98f1ff31ecffbf2eff362fff102fff50ffffff2cff51acff98afff102dff18fcff123c",
  "ff90afffb4ffffffaeff102eff32afff3faeff982cff3faag10/4fff540fff1066ff77ffff118affd8ffff",
  "ff43ff189fff9912ff120aff90d3ff11ffffff2aff32e7ff7f9aff9802ffb1caffbfffffff04ff94f0ff90",
  "20ff9100ff91aaffba80ff90ffffff10ff9090ff9023ffb2c4ffd431ff9fffffffbfffbfaaffbe00ffffbf",
  "fffffaff7314ff5910ff5974ff5510ff519cffd9f0ff5150ff5910ff5170ff5110ffd1d0ff5110ff55f6ff",
  "73baff7f98ffd910ff71ccffff2aff320fff104dff5428fff108ff11ccffdcffffff5dff5d18ff1f9cff98",
  "aaffbac8ff1108ff10faff33ffffff98ff9f08ff35ccffffeeffffccffdfedffdfeeffffdfffdffdffdfff",
  "ffffccffdffcffdfdcffdfddffdfccffdfeeg10/eeffffccffdfccffffaaffbf3bff33ffff332aff3f2aff",
  "3fffffffaaffbaaaff322aff3a3aff32ffffff2affb2eaff3a2affb22aff32bbff3fffffff2bff33g108/b",
  "8ffbffffffff4ff94f0ff96ffffff20ff95e8ffbca8ff9c22ffbc30ff9430ff9420ff96faffdca8fffc2af",
  "fb6f2ffbfa8ff9c20ffb5f8ffbf22ff3204ff1050ff10b0fff111ff1199ff99ffffff00ff1810ff1054ff5",
  "400ff90e4ff10ffffffaaff3ab3ffbf9bff99ffffffbffffffafffag12/20fff120fff9g12/20fffa74fff",
  "632fff031fff9e8fff020fff022fff6aaffffecfffc64fff5acffbfffffff84ff94c4ffd4e4ffd5ffffff8",
  "cff99c4ffd480ff9a90ff90fffffff0ff90d1ff91c4fff4a2fff2ffffff8aff9eafffb388ffbf22ff3604f",
  "ff4fffffff0ffff60ff3588ffbc88ff345fff3fffffff38ff3422ffb6f1ff7440ff3433ff37a2ff3f98ffb",
  "c98ffbddcffff76ff76fcff74f6ff76fffffd54ff75dcfffcd4ff7f74fffe54ff7476ff76fcfffcd4ff74f",
  "fffff76ff76f6ff7ffeffffd7ff75g10/7ffdff9bffff13f9ff13f9ff1ffdff9bfbff33ffff1bffff13f9f",
  "f17fbffb3f9ff13fdff57fffffffbff3ffbff9bf9ff33"]

/-- Packed bitset 10 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask10 : Nat := sunMask% [
  "ccffff37fffbc5ffff04ffdf66ff7ff6ff59ffffff8cffd937ff7ff4ff59ffffff04ffd9f5ffff8cffffae",
  "fffffeffff8cffdbaeg10/aeg11/4ff5ff2ff7fffffffcfffdd88ffd7f1ff5d90ffd5d6ff5ffffffff7ff7",
  "7b9fffdeaffffbbffffb9ffddaag17/eff7fbffffffaff7f7aff7ffeffffbafffffaff7f3bffff3bffffba",
  "g10/7eg17/eg16/ag11/eefff7affff7a6fffbffffffb6fff2affffafffff2g17/3effffbaefffeefffffa",
  "efffeg120/afffffafffdfag11/aeffd9efffdcafffd8adffd8fefffafeffd8bg11/aefff8aefffeffffff",
  "befffaffffffbag10/cfffdf8ffff9feffffffffd9ceffddg12/9fffd99fffdbbafffbdfffdbffffffaaff",
  "ffefffff9affd9ebfffbeeg10/ceffdffeffddffffffceffddeefffeceffdcffffffdffffffeffdcg30/ee",
  "fffeeeffffbg10/bbfff5f15ff59ffff77ffffffddffdff1ff51d9ffd9f1ff5173ff5599fff9ffffff5fff",
  "75ffffffbfffff99ffd9bbg10/3ffff3bfff7f7fff77bbfffbfbfff9fffffdg12/bbff5fffffd9g10/733f",
  "ff71fbg16/bbffffeffffffeffffedffdfedffdfeeffffdfffdfffffdfffffffccffdffcffdfffffdfddff",
  "dfddffdfeeg10/effffffcffdfefffffbaffff3ffff3ffffff3eff7f3aff7ffffffffefffebffff2bafffa",
  "3fff73fffffffeffffffff7fffffffbafffebg11/bbfffbg109/cg11/4ffdffcffd7ffffff66ffd5edffff",
  "ecffdc66fffcf4fff4ffffff75ffdfffffdfecfffcfefffefeffffecffdceeg10/36ffff96ffff56fff9b2",
  "fffb13fff9ddfffdffffff00fff910fffd76g23/ag15/dg13/eg16/66fff766g16/26fffeffffff36fff0f",
  "5fff9fdffffecfffceefffeaeffffecfffceeffffbdg10/8fffffc4fff7g12/ccffffc4ffff84fffa90fff",
  "0fffffff0fff9ddfff7e4fff4g12/8afffeaffffb98ffff3ffff79cg11/6fffffffffddcfffc98g16/3fff",
  "7c32fffff5ff7754ff7fbbffffbaffff99ffffbbffffdcfffff6fff7fcfffff6g10/dffffddffffcdcffff",
  "74fffe54fff476fff6fcfffdd5fff7g19/eg23/dfffffffff3fbff73fbff7ffffffffbff73ffff7bffff73",
  "ffff7ffbfffbfffffffdff77fffffffbfffffbfffbfbfffb"]

/-- Packed bitset 11 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask11 : Nat := sunMask% [
  "fdffff37g11/5g11/7ff7ffffffffdffdf37ff7ffdff7fffffffb5fffff5ffffbdg16/bdffdfbg11/aeg11",
  "/6ff7g26/3ff7fbefffff7ff7ffffffff7ff7fbffffffbfffffbffffbffffffag20/7fbg12/bff7fffffff",
  "bbfffffbff7f3bffff7bffffbg47/ag11/eeg10/ag11/beffffag29/efffffaeffffefffffaeg124/effff",
  "fefffdfeg11/eeffffefffdfefffdfffffdffeg22/eeg17/eg10/bag10/cfffdfbg17/cfffdg13/9fffdf9",
  "fffdffaffffdfffdfffffffaaffffefffffdfffdfebfffffeg11/effdffeffdfffffffdeffdffefffffeg1",
  "7/effdg32/efffffeg16/bfff7f3fff7g20/7ff7ffbfffffbff7f73ff7fbbg10/7g35/bfffffbg18/bg22/",
  "bfffdfffffdg13/bffffffbg22/effffffeffffeg17/dfffdfffffdffffffffeffdffcffdfffffffddffff",
  "fdffdfeeg22/effffffeg17/eff7g14/eg11/eg17/effffffff7g140/dg11/4ffdffcffdfffffffeeffdfe",
  "dfffffdffdf77fffffeg10/75ffffffffdfecfffffefffffeffffecffdg19/97ffff77g16/dg11/03ffff1",
  "fffff77g23/bg29/eg23/7g16/26g10/bg12/dffffecffffeeffffaeffffecffffeefffffdg10/cffffff4",
  "g16/ccffffc4ffffceffffdcg16/ddg22/cg23/9cg22/ddffff99g16/3fffff33fffff7ffff54ffffbbfff",
  "fbaffff99ffffbbfffffcg11/dfffff6g10/dfffffdfffffdcffff7fffff5cffff76fffffeffffddg23/eg",
  "41/bff7ffffffffbff7fffff7fffff7fffff7ffbg11/dg17/bfffffbffff"]

/-- Packed bitset 12 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask12 : Nat := sunMask% [
  "g31/efffdg10/ddffff7fffff7dffffff7fffdffdg11/efffffefffffdffdg14/eg14/7g18/ddfffffffff",
  "7fdffff5dfff7g20/bg11/bfffffbg35/bff7ffffffffbg10/7bffff7g17/7g52/7g11/bfffffffefffag1",
  "1/2g25/efffefffffffeg152/d9ffffdcffffd8ffffd9fffffafeffd8g31/efffbfffffffag10/dfffdfdg",
  "15/dffeffdg13/dfffdfdfffdfffffffdfffdffffffffag10/dfffdffbg17/eg23/efffefefffeffffffdg",
  "10/cg31/eg21/bffff5fdfffd9g19/7ff5dffffdffbfff17bff55dg11/5g18/bfffffbg15/bg19/bfff9g2",
  "8/d9g49/eg22/dfffdfffffdg11/dg13/dfffdffdffdg32/afffffffff3ffffff7fff7g14/efffefffff2f",
  "fffff7fff73g43/bg113/dg11/4g17/effddfdg17/efff7g10/dfffffdg20/cffddg13/7ffffd7ffff5fff",
  "f9g13/dfffdg11/95ffffd7g24/bg29/eg52/7ffffbg19/efffffefffffeg11/dg10/dfffffdffff7g13/c",
  "ffffd4fffffffffbfafff3g12/ddg22/dag22/dcg23/cfffcd9g16/7fff7c7g11/5ffffffbfffffaffffd9",
  "fffffbg17/dg16/dffffdfffffcdcg10/5efff47ffff6ffffffddg23/eg33/3fffffffbg11/bfff3fffffb",
  "fffff3g31/bfffffbfffbfffffb"]

/-- Packed bitset 13 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask13 : Nat := sunMask% [
  "g11/7effffbf5ff99ffffff6cfff1ffffffefff99ffff3f7fff31ffffff6fffd1fdffffefffff66ff3bf6f",
  "fffecffd9g13/6g14/dg13/efffddc0ff96ffff3g18/7fbffbffffffff3ff3fffff7ffbffbffag27/bffff",
  "ff7bff7ffffffff3ffb7ffffbb7bfffbg10/bbffffff7g18/bfffffffffbg10/b7f7fff3eeffbaffffffee",
  "fffbfffffff6fff2ffffbbfeffb2g18/efffffeeffbbefffffffffbg115/efffbfffffbfefffbaefffdcg1",
  "0/d9ffffdcffff98ffff99ffff9affffffefffbdffffffeg11/efffffeeffbaeeffbfeeg10/cfffdfcfff9",
  "g11/dfeeffdg11/dfdg17/dbff9fffffffeaffffefffffdaff9fcaffbfcg12/6fff6fefffeg18/eefffeff",
  "ffff5g16/7fdg22/eeffffcg16/3dfffdf7afff9fffffffaffd1ffffdff2ffd9ffffdffafff1ffffffdfff",
  "f9ffffff5ffffffefffffbffffdaffdfdag16/dfffdbg12/dbffd9g16/dddg16/bdbffdbdg23/dbfffdeff",
  "ffffeffffccffdfeg15/dfffffdg11/dg13/dfffdfddffdfeg11/effffffcffdfcffffffeffffffff73fff",
  "f7f7aff7g14/efffefafffafffffbffff72g11/7fbfffb7fffff7aff72ffff7ffffffffbg113/dffbfffff",
  "fff4ffb7f4fffefffffffeffd5fcfffcg13/effb6g10/97ffffdffffffffeffb6fffffffcff9dfffffdfff",
  "ffff6ffbfc6ff9b50ff9g14/dffddg10/9b5eff91g16/9fffffffeaffbbf7g23/eg46/7ffff7g18/6fffff",
  "6efff7eeffffeeg11/dg15/6fffffeg13/cfffffcfff6fffffbfafff3g11/3f9g11/bfff3fffffffafffef",
  "fffffd9ffbfffffbfd4fff6g19/cfffcd8g22/7ffffff9ffff5fffff77ffbff2ffbfd8ffbfdaffbdg13/df",
  "ffff6fffeffffffddfffffffffcdcg10/5efff4g12/ddg17/6fffffeffffdg27/9bfffffff9ffdfffffdff",
  "bffb3ffff9bffffb3g10/bbf9ff9g14/bffbffbff9bffffbb"]

/-- Packed bitset 14 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask14 : Nat := sunMask% [
  "g31/efff7g10/ddffff7fffff75ffffff7fffd5g19/efffffcffddg13/eg33/dd8fffeffff3g23/bffffff",
  "ffbffbffffffffbffbffbg47/3fff7ffffbb7bfffbg10/bbffffff7g28/bg10/bg24/bg16/bfffffb2g28/",
  "bbg10/bg125/bfffffbg17/d9ffffdcffffdcffff99ffffbag10/bdg25/effbbfffffffeg10/dfffdfdfff",
  "9g11/dffeffdg13/dg17/dbff9ffffffffbg10/dfffbfdg18/eg59/dg23/eg22/dg18/bffdffffffffbffd",
  "fffffdffbg10/dg11/dg12/bffffdbffdfdbg20/dg14/bfff9g37/bffdbg37/effffdcffdg17/dfffffdg1",
  "1/dg13/dfffdfffffdg25/dffffffeffffffff7bg25/efffefffffafffffbffff73g11/7g31/bg116/bg11",
  "/bg14/effd5fdg17/effbg11/97ffffdg11/bffffffffcff9dfffffdg10/bfdfff9fdfff9g17/ddg10/9f5",
  "fffddg28/bbg25/eg70/7g12/efffffeg11/dg35/cfffffcfffffffffbfafff3g11/3f9g23/ag20/bfddg2",
  "3/cfffdd9g22/7ffffff9ffffdfffffffffbffaffffd8ffffdbffbdg13/dg16/dg11/dcg10/5efff4g31/e",
  "fffffeffffdg27/bbfffffffbg11/bfff3ffffbbffffb3g10/bbg19/bfffffbfffbffffbb"]

/-- Packed bitset 15 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask15 : Nat := sunMask% [
  "g115/7g33/df8ffbeffff3g23/bffffffff3ff3ffffffffbffbffag47/3ffb7ffffbb7bg14/bbg25/bffff",
  "fffffbg17/3g17/bg19/efff6g28/bg11/bg131/bag17/9fffffcffffbcfffff9ffffbg11/bdg25/effbbf",
  "effbffeg35/eg35/bffbffffffffbg11/bffbffeg75/7fdg77/bg53/bfffffbg21/bg17/bg17/dg17/bg43",
  "/efffffcg434/bbg34/bf7ffffdg16/bg11/bg26/eg51/7g29/7fffffffeg11/dg15/7g19/efffffcfff7f",
  "ffffbfafff7g11/3f9g11/bfff7fffffffag23/dfffeg19/cfffff9g29/9g14/bffffffff8ffbffaffbg55",
  "/7ffff6g91/bffb7ffffbbffffb7g10/bbffffbg20/bfffbffffff"]

/-- Packed bitset 16 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask16 : Nat := sunMask% [
  "e44f46f00d03280906373b3ff11933600902202906b809c2621f03300f32608d1f31f9f3ffffff644dcf60",
  "2f0aa33bfaf53913209d12aefa23affe3babfb77f7fb3bb7fb7faafaabbbfb33affa63a2ff23f6ff2fa2fe",
  "6ffbfbf3f6fa23efffefe3fa23affafbf3fa23a3fe23820f02ffffff2f2806bd999bf13d3340280222fa22",
  "a22a62021f02500f0af09c0200f8f2040802444dc776fa22f75dff842882ffffff911b17200c0238080635",
  "1d13b999bb8c888a000802a028420f1f027f2f36108c0244fff6262a22445d474028028f9cfa11391b0f98",
  "02c45cf6204c02ecdcce7f5dd7b9d9bb266a22014892a848c2025f0398cf8affffff00f8f2f44812444f47",
  "c87842ffffff0f680200ff42fffffff11f1f6c4e47753b5ff99bfb400a234f0b23e00a43ffffff700f03ff",
  "ffff40fbf3440a07766fe7f2faf3f65eff41fa07f09a03f46ecf200c8f28088f35199ff119bff2aaaf008a",
  "8fb33bff465fcf102f8f108ccf48faff450f8f644dcf4f2a8f961fff04288f0f988ff00802644f46381806",
  "351917f1f93f222a22664c46f22b62029f12333f33108c0201faf2ac888affffff51ff138218fa00280a82",
  "9f02af2a22f22e223b3b37373b337f7b33632a222f3a22f22b62223f26326f222aae2222faf2ffffffeeef",
  "ef733b7fe23afag12/c04912200d1f280916755d57311933ffffff004912a00952ffffff180f1200ad12f8",
  "fffaffffffdfddff4029128219fag12/a22b22f5dd57e80906b519f3ffffff800982924b02a1f94f821f02",
  "b00f03ffffff80f9f28c0b02c44df7c02f02a21ffa802912909d82f66e7e666f766e6e7777ff77ffffff66",
  "7e76667e76ee6e77667f76ffeffefffffff6fef6666e7eg12/ef7efeffffff66fe7fffffff33ff13b9999f",
  "351913ffffff333bf3391913f33b733f3f3399df9b119d1311f9f39d999f7f5d575139139359fb11f913ff",
  "ffffcc4c46644c46ec4c46fddfdf755f7fccceceffffffe47c46fffffff44f46ffffff55fdf7455c46cccd",
  "cf446c47c65cff446f4655fd5ff188f265ccf6299ff675d9f33199f301f8f28988fab188f2839ff2318ff2",
  "01dcf201f8f24ffff645cdf7fffffffb99fb01acf60199f2900982ffffff6c4d46ffffff31593300f91200",
  "0902b0fd4f021f02f00ff2408d0200f9f3f4290644fd47446d468219fa2029f200d942c0f813682d1268f8",
  "3f75395b773f3340f832ffffffe06853423f1f512f12ffffff40ffff4d3812546d57cf2c12cf7cfe5f3913",
  "40bc16800f02644ff6380f16359f13311f33008f021b1f13e4cf46021f02120f02048f0201fff2042f4f44",
  "6f47402f02a23ffa002f42009f02e66e66666e667c4c46755d5ffdddfff4fcc644cc46f44cf6475f465c4f",
  "4644dc46cefcfec44c46464d47557d57d75dff44ec4644dc46905f13305c0ab9dafe35591331fbf7105802",
  "98d88ab05842125f0232ff3232fe3f12f8f294fa0fdcddff50780a9258fa10780254dc46"]

/-- Packed bitset 17 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask17 : Nat := sunMask% [
  "e44f46f00d03280906373b3ff11933200902200902b00942221f03300f32208d1f31f9f3ffffff644d4f60",
  "2f02a33bfaf13913209912a2fa23affe33abfb37f7fb33b3fb3faafaabb3fb33affa63a2ff23f2ff2fa2fe",
  "2fb3fbf3f6fa23efffefe3fa23affafbf3fa23a3fa23800f02ffffff2f0806bd999bf1193300080222fa22",
  "a22a62021f02100f02f09c0200f8f2040802444d4772fa22f75dff002802ffffff911b13200c0238080635",
  "1913b999bb88888a000802a028420f1f023f2f32108c0244fff6262a22445d474028028f98fa1139130f98",
  "02c45cf6204c02ecdcce7f5d57b9d9bb226a22014812a04842025f0398cf8affffff00f8f2f44812444f47",
  "407802ffffff0f680200ff02ffffff711f1f6c4e47751b1ff99bfb400a234f0b23e00a43ffffff500f03ff",
  "ffff40fbf3440a03766f67f0faf3f65eff41fa03f09a03f44ecf200c8f28088f35199ff119bff22aaf000a",
  "8fb33bff465fcf102f8f108c8f00faff050f8f444dcf4f2a8f921fff00288f0f988ff00802644f46381806",
  "351913f1f93f222a22444c46f22b62021f12333f33108c0201faf28c888affffff51ff138218fa00280200",
  "9f02af2a22f22e223b3b37373b333f3b33232a222f3a22f22b62223f22322f2222ae2222faf2ffffffeeef",
  "ef733b3fa23afag12/800912200d1f280916755d57311933ffffff000912a00952ffffff100f1200ad12f8",
  "fffaffffffdfddff4029128219fag12/a22b22f55d57a80906b519f3ffffff800902900b02a1f94f821f02",
  "900f03ffffff80f9f2840b02c44df7c02f02821ffa802912909902f66e76666f766e6e7777ff77ffffff66",
  "7e76667e76e66e77667f76ffeffefffffff6fef6666e76g12/ef7efeffffff66fe7fffffff31ff13b9999f",
  "351913ffffff333bf3111913b33b733f3f33999f9b119d1311f9f39d999b5f5d575139139319fb11f913ff",
  "ffffc44c46644c466c4c46fddfdf755f77ccceceffffffe47c46fffffff44f46ffffff55fdf7455c46cccd",
  "cf446c47c65cff446f4655fd5ff188f265ccf6299ff63599f33199f301f8f28988fab188f2039ff2118ff2",
  "019cf201f8f24ffff645cdf7fffffff399fb01a8f20199f2900902ffffff6c4d46ffffff31193300f91200",
  "0902b0f94f021f02f00ff2008d0200f9f3f4290244fd47446d468219fa0029f2009902c0f813602d1268f8",
  "3f753913713b3340f832ffffffe02853423f1f512f12ffffff40ffff453812546d574f2812cf38fa5f3913",
  "40b812800f02644ff6380f16351f13311f33000f02111f13e44f46021f02100f02008f0201fff2042f0f44",
  "6f47402f02a23ffa002f02009f02e66e66666e667c4c46755d57fdddfff4fc46444c46f44cf6475f46544f",
  "4644dc46ccfcfe444c46444d47557d57d75dff446c4644dc46905f13305c02b9dafe35591331fbf3105802",
  "98d88ab05842125f02327f3232fe3f10f8f214fa0fdcddff5078029258fa10780254dc46"]

/-- Packed bitset 18 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask18 : Nat := sunMask% [
  "g114/affefbaffb7ffffb7fbffb7fafffebffffffafff73ffff63ffff6feffe6g11/efffffeffffff3fffb",
  "fbfffbe7efffe7g14/6a6fffbbffff3f7f7f3f6fffffffff2f7fbfbfefff7fffffffefffffff3f2b6fff6f",
  "ef7fffefffffffbfffeg18/7g10/7fbf9dfbg30/7fff77ffffff7f3f7fff5f57fffff3fffdfbg132/efefe",
  "fffffffffdfffefffeg31/dfffffdfdfffffefeg13/efffefffffefffffff2ffeffafc9cfff3bffffb9fff",
  "fafeg23/cf7fefefffffff5f2fcfff4dff6f6aff9fffffefffefcfdccfffbffbfffffefffeffbf9g23/aff",
  "effdffeg15/effbf8g21/bffffeffffffbffffbfffeea3ffb77bfff7fffff7g18/e3fff77ffffff6fff66f",
  "ffeg12/ef7ffbffeffafag12/dfffdfafffffefefffffdfdfffdg15/afeffag10/deg20/dfffeffffbdg33",
  "/7g13/eg11/efff7g11/7g13/efff7fffffffefffffefffffefff7g13/effff6ef6e77g17/6ffffffefeff",
  "fffff76g15/effef6f7g43/bfd9ffbf9dffffffff3f3ff3g10/737fff77ffdg15/df99ffff5d77fffff39f",
  "fffbbfff77g20/ee67ffdfff7fdf7fefcfeeffffffefff76ffffffffcfeefffffffffdffffff6fffefefff",
  "ffffeffcffefff76ffffffffbffb7ffff73fdff7ffdfffbf99ff1ffff3g12/bf9ff3ffdfff6ffef7dfffff",
  "efffffffcdf7g12/afffffcfddf7g24/3f7ff76ffff2g12/7fbff2ffffff6g13/3fefffffef6f7fe6affff",
  "a2ffff77fffe7g15/97fff7d5fff7f7ffffffag14/7f5fffff7eg15/9dfff7d5g10/dfefffffffffddebff",
  "ffbffffffffdfffbfdg21/eg17/eg11/afeg15/affffbbfffffefdg111/dffffffffeefffdaffbff9ff3ff",
  "bg14/bf7f7fff5fefffffff7ffe7ffffeff9ffb6fffddff7f7bfffff8ffbfff6f5fdd6f"]

/-- Packed bitset 19 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask19 : Nat := sunMask% [
  "g114/bg17/bg35/efffeg37/eg19/7g11/7fffff7g11/7fffffffeg19/7fffffff7fefffffeg11/eg67/7g",
  "19/5g151/eg65/eg13/eg25/dfcfffffffffbg35/efeg11/dfff5fffeg11/efffefcfffcfffbg17/bg29/d",
  "g57/bg47/3g15/eg17/eg25/dfffffbg35/ag37/dfffeg65/eg41/eg11/eg25/7g27/eg79/dfffffbg59/7",
  "g43/eg15/dg47/efeg31/7fffffffdfffffffffbfffff7g19/9fffffffff6g19/cg15/afffffefdg27/3ff",
  "fff7g17/7fbfffffffff6g23/ef7fefffffff2g31/7fffff7g53/7g27/bg17/bg77/bfffffffdg219/"]

/-- Packed bitset 20 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask20 : Nat := sunMask% [
  "g114/ag17/bg33/efefffeg11/eg23/efefffeg15/6fefffbfffff3fffff7fefffffffff7fffffffeg11/e",
  "fffffffbfafefff7fefffffefffffffbfffeg67/7g13/3fffff5g149/efeg13/efffeg31/dfffffdfdffff",
  "fefeg31/efffffffefcg15/efeg27/efefffffffdfffcfff6fffefefffbfffffefffefcfffcfffbg15/bf9",
  "g51/bf8g21/bg11/bg17/bg29/3g11/7g51/dfag13/dfdg19/ag37/dfffeg53/eg11/eg29/eg11/efffffe",
  "fffffeg25/7g27/eg31/6g51/bfdfffffffff3g17/7g23/dfdg15/bfffffbg25/efefffdfff7fffffefcfe",
  "fffffffeg13/efeg21/efefffffffefffffeg17/7g13/dfffbfffff3g29/6g19/cg15/afffffefdg27/3ff",
  "fff6g17/7g11/6g13/3fefffffffef7fefafffff2fffffffffeg21/7fffff7g81/bg17/bg55/eg15/bffff",
  "fbfffffffdg121/efffffffbfffff3g17/bf7fffffffeg27/dfffff7fffffffffbfffefffdfef"]

/-- Packed bitset 21 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask21 : Nat := sunMask% [
  "g230/7fefffffffff7fffff7g11/7fffffffeg19/7fffffff7fff7fffeg79/7g19/5fdg149/eg55/dg33/e",
  "fffffff3fffffffdfefffffffffbg33/7fefeg21/7fffbg11/dfdfcg21/bg97/efffffffbg29/3g35/7g29",
  "/bg35/bg37/dg149/7g107/dg17/7g47/dg59/dg81/7g17/bfbfff7g19/9fffffffff7g19/dg23/dg27/3f",
  "ffff7g17/7fbfffffffff7g29/bfffff3g31/7fffff7g53/7g45/bg53/bg17/bg13/dg219/"]

/-- Packed bitset 22 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask22 : Nat := sunMask% [
  "g123/bg18/eg23/efffffeg11/eg22/bffffffeg15/6a6fffbfffff3fffff7f7fffffffff3f7fbfffefff7",
  "fffffffefffffffbfag13/efffffffbg87/7g12/7g140/efefffffffffdfffefffeg39/dg21/efffffffff",
  "eg10/effffcbefffbfffffbbffffefeg23/dfffefefffffff5fffefffffffef6affbfffffefffffcfdfcg2",
  "1/9g23/bg29/9g42/eeaffff7fbfff7fffff7g19/3ffff7ffffffefffeeg24/effffag18/ag13/dg21/aff",
  "ffag11/eg24/eg53/eg11/eg29/eg11/efffffeg23/effff7ff6e7g18/7g17/7g15/effef6g47/dbffffdg",
  "11/7ff3g10/77g26/dg20/bffff77g20/eeffffdfff7fdf7fffdfffffffffefff77g10/eg31/effeffefff",
  "77g12/7ffff7ffffffffdfffbfdbff1ffff3g12/bffff3ffdfffefffffdfffffeg23/efffffcfdg27/7fff",
  "f76g17/7ffff2ffffffeg13/3feg19/2ffff7g21/b7fff7f7fff7f7g23/dfffff7eg46/deg18/bg53/bfeg",
  "15/bffffbbfffffffdg219/"]

/-- Packed bitset 23 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask23 : Nat := sunMask% [
  "fddf57fffff339db5f37bb7ffffffff39f53fffffff99fd373ff53f99f73ffffff31g16/73ff7ffffffff5",
  "fb5fb99fdbffffffaffefbaffb7ff7fb7fb7fb7g13/afff73f2ff63feff6fe3fe6ffffffff6fa63fffffff",
  "3fa67fffffbf7fa6ffbffebfaffefffffff3fea6fbffbfffbff7ffaef7fffffffbaef7ebaff66fafffefaf",
  "f66bafaffbeeaeeffffff7efa66ffffffbefbeeg12/bfffcaffffff75ff5fb99bfb9e8fdaffffffb0af521",
  "fff427faf763aaf6254ffff36ab62fffffffafb66fffffe11fb5f9fffceffdff77fffd7efdfcf7fdfdfffd",
  "fff6fef76ffffffefcfd75fff47dfffceffffff4g17/efff66ffffff4fff4ecfffceg10/dfedcecffdg10/",
  "eecfffffffffefffdffffffffeeg10/dfffffddg24/eeffffffffeeeff2ffeff2ecacf37dffff3dbfff2ef",
  "ffffffffb3g10/1fffdf9acecffafaff57ffcfffffff6fefffbeffff46facfcfdacffaafebffffceb89ecf",
  "bd9fdfffffffbeaffafffffffaaffa9affdabbbffbf88ecafbfeffbc8fcafffffffbg10/98ffcebabfebff",
  "bb73fffffb3bfb7f3fbb7ffffb73g13/7ff7733ff77ffffff3bbf773bfbg14/73fb7ffbfffbg13/8cbdbaf",
  "ffdfbbbffffddfdfb99bfbg12/a89ffaffffffb88fdaf9bfdbg18/eafbfffefffeg14/efffffffdfefefff",
  "ffdfffffffffdfdfdfffffffefffdff6ffdffcefdffffffff7ffffcccfdfffffffe6ffffeg11/ddffdffee",
  "e7feffff7fffffff7ff7fffffffe6fff6g13/6ff76g13/6feffe7ee7eg36/3ffff3f9dfff35dfffffffff3",
  "3fff3fffffffbffff7ffff39ffffb33fff391ffff9ddg10/bffffbbfffb11g11/dffd7fffffffceecffddf",
  "df77dfffeecfdfffffffe4ffd7fffffffeffe7ffffff7dg16/7ffff7eefeffe4ffcfffffdffd8afb6ffeff",
  "3b9fff77dbff33fbfb03fffbffffffb9ffff93fffbfd9fff65deff01fbff6g23/81feffabbbfbfc9fc7g18",
  "/75fff746g10/bdffdf36fff2fd8ffa4f8fdf05fffffcafc6ffffff66efe6aefffa26fffeccffeef8fff3f",
  "fffff68fbff75fbfff7fff346g10/e0efffd2ffff5deff6ffffffc1ffff4dfbf6g12/effffedffbffccfff",
  "efafff3fffff6b88fff35bfffffffff1f8ff2fffffff5fff6g12/3ffffaddffff14afffffffff73fff7baf",
  "ffa11ffff999ffbg109/9ff737ffeffb9daffbddbff39fbf77eff7effffffbaff721fff623bff72baff7f3",
  "afag14/7afa7ebafaff1afe6ffcdeef"]

/-- Packed bitset 24 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask24 : Nat := sunMask% [
  "g114/ag15/7fbfff7g17/7fffff7fffffefefff6g11/6g23/efffffefffffefffffff3fef6g11/7fffff7g",
  "11/7fffffeg11/6fffffffbfefeg19/bfffeg31/bfbg21/bg11/7fff7fffffffffbf7g37/7fffffefffcff",
  "fdfdfffffff6fef7g23/efffffff7g17/efffefffffff6fff7fefffeg13/efffeg13/eg69/efffffffffef",
  "ffefffffafefcfffdg11/efffffffffbg15/dfdfcfcfffffffdfffdfffffffefefffbfffffefffefefffef",
  "ffbfeg11/efff9g27/bg23/bf8feg19/bfffefffffeg13/3fff7fbfff7fffff7g17/7f3g11/7fff7g45/ef",
  "dfag13/dfdfbfbg15/ag15/dfffffdg19/eg65/eg29/eg11/efffffeg19/eg19/7fffffffeg21/7g21/ef7",
  "g49/bfdfffffffff3g17/7g23/dfdg15/bfffffbg25/efefffdfff7fffffefcfffffffffeg15/efffffff7",
  "g23/efffffeg17/7fffff3fffffffdfff3fffff1g25/dfff6fdfff4g29/afffffeg29/7fffff6g17/7g11/",
  "4fdfff7fffffffbfefffffffefffefafffff2fffffffffeg127/bg53/9feg15/bfffffbg131/bfffffbfdf",
  "ff7g17/bfff7g17/7f7g29/3fff7fffffff"]

/-- Packed bitset 25 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask25 : Nat := sunMask% [
  "g114/bffffbfffffff7ff7fb7ff7g20/3ff7bfeffffe7ff7ffffffff6ff73fffffff3g11/7ff7ffbfffbg1",
  "2/bfff7fbffffffbff7ffbff7fffffffbbfffffbff7ffbfffffbff7fbg29/bffbg14/bffffag12/bfbbfbb",
  "faffeffffffb7ff7f3fff7a7faf763eaf72ffffffbfab72fffffffefffeffffffbfffffbfffffffdfff7ff",
  "ff7efffdf7fdfffffffff6fff76ffffffffdfdf5fff5fdffffeffffff4g17/effffeffffff7fff7eeg17/e",
  "fffdg13/eeg14/dffffffffeg11/dg41/eefffffffffefefdfbfdg10/aeg21/9fffdf9fcfdffaffffdfffd",
  "fffffffefeg15/effffffabg10/affffff9fffffffffbeaffefffffffaffffbafffabbbffffa8efafbfeff",
  "be8ffag18/bafffebabfffffff7ffffffbbfff7f3fff7fffff7g14/7ff7ffbg10/3bff773bg17/3fffffbg",
  "18/dfffbfffffbbg10/bbbbfbg12/bbdfffffffffbbffdbffbfdbg19/bfbg22/efffffffffefeg15/dfdfd",
  "g14/effdffcffdg13/ecdfdg13/eg18/eef7ffffff7g10/7fffffffeefff6g13/efffeg13/efeffffee7eg",
  "36/3ffff3fdffff35dfffffffff37fff7g12/7ffffb9ffffb37fff3ffffff9ddg21/bg25/efdfffdfdffff",
  "fffefcfdg11/dg12/7ffffff7g17/7ffff7effeffeg17/6ffeffbbffff77dfffffffff13g16/93fffbffbf",
  "ff67deff0g30/3feg10/9g21/77fff766g11/dffdf36fffaffffff4f9fdff5fffffcbfd6ffffff66fff6af",
  "ffff66fffeeefffff9g10/eaffff75fffff7fff766g10/e4ffffd6ffffddeff7fffffff1ffffddfbf7g21/",
  "bg19/7b8efff7g11/7f8ff7g24/3ffffbfffffff5afffffffff73ffffbbffff3bffffbbbffbg114/7fffff",
  "bfffffbfdfffffffff7fff7fffffffbfff7f1fff7f3fff7fbfff7f3g17/7ffbffbffbff3fff7fffffff"]

/-- Packed bitset 26 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask26 : Nat := sunMask% [
  "g124/7fffff7g35/6fffffeg11/7g29/eg15/ef6g29/7eg11/effffeeg22/e6g11/eg17/bg35/7g14/bg13",
  "/7g12/7g10/7g18/7ffdfeg18/eg16/d7ffffceg28/eeg10/7effffceg14/cfeg93/effffffeffffcfefff",
  "dg11/eg25/dfffcfcg11/efffffffffeg17/dfcfffbffbg14/9g23/bffffffffbg20/bg44/bffff7fffff7",
  "g30/7g41/bg16/dg15/dfdg33/dfdfffbfdbg161/7g10/7g30/7g20/eeg46/dfffffdg32/7g41/bg26/efe",
  "fffdg11/dg25/eg34/eg16/affbg47/bg107/2fffffeffbg11/bfeg12/7g11/eg146/cg41/eg20/bffffff",
  "ffdg125/dg31/7g46/bffffff7fffdfff"]

/-- Packed bitset 27 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask27 : Nat := sunMask% [
  "ffffdffffff7ffdf7fffbf7g21/bffbfffff7ffdf77g40/5fff9fdg23/7g35/6fffffeg10/e7g11/7g17/e",
  "g17/7g30/efffff7fffffeffffeeg53/ag20/effeg11/effffe6ffff76ffafeaffffffffaf62g10/66g10/",
  "7fffffeg12/7ffdfefffdfdfffffffffeffeg16/c7ffffceg28/eeg10/5fffffcg15/cfeg15/eg23/eg53/",
  "effffffeffffcfefffdg11/eg25/dfffdfdg41/cfffag11/9fffff9fdg21/bffafffffbffffffff8fdafff",
  "fffffaffag22/dfffbg14/bffff7fffff7g30/7ffffffffbg49/dfffffffffbg29/bg11/dfdfffbfdbg76/",
  "dg17/dfffffdg47/dg12/7g10/7g30/7g20/eeg46/dfffffdg32/3g58/dfffffffffefefffdfdfffffffff",
  "dfdg23/e7g29/7fffeg118/bfffffbg50/2ffeffeff8fdfffffffffafe6g11/7g16/eg120/6ffeg32/6g26",
  "/eg20/effffffffdg125/dfffffdg72/bg10/dfff"]

/-- Packed bitset 28 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask28 : Nat := sunMask% [
  "g123/bg17/eg11/eg53/bg22/7a6fff9f9fffffffff7f5fffffffff3a7fff9fcg21/2e3fff5fffffffafff",
  "7fffffffbg21/5b7g27/7ef6g14/9fdg11/6fff5f57ff3ac2fffefaffff7bg128/7fefff7g11/7feffffff",
  "fff7fe7g26/7ffffffff7ffffffff7ffffffff7ffffc7g14/dbffff3f9g11/bfffffffff3bg16/9fdfffff",
  "ffff3fbfffffffff3b9g15/dfdg16/bbfffbfbg21/bbg16/9fbbffffffffbg25/bbg15/ea2ffff7fffff3g",
  "70/efag20/7fbfff7f3fff5f7g21/7ff2g14/bfbbg14/dfffffafbaff7g26/7fffb6g17/a2fffffffffb7f",
  "fffff2g22/2ffffff7ffffa2fffffeg10/e6ffffffff6ff7ff7e7g16/ef7g14/7ff7g20/6eg16/7g29/dbf",
  "fffdg11/7ff3g10/77fffff7g38/7ffffffb73g14/7ff7ff7e6fffdfdfffffffffdfdg10/e77g34/dg10/e",
  "fffffff7g41/bg14/bffag53/eg34/bg15/3ff2ffffffffbfbfffffffff2f2fffff77g17/2g14/7ffafffb",
  "ffffbg14/afffffffffbfbff7g23/bfffff7g11/7g23/eg23/cffbg10/efffffebffffffffdfdg21/ef8ff",
  "ffffbffffffffdfcg217/"]

/-- Packed bitset 29 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask29 : Nat := sunMask% [
  "g123/bg29/eg53/bg22/7eeg15/7g11/7effffffeg27/7fffffffeg99/5fd7fffff3fffffbg136/eg15/7g",
  "11/7ff7g35/7g17/7ffffeg15/dbg71/bg35/bffffbg23/bbg73/2g83/ag32/7g23/7ff2g32/dffffffffb",
  "g29/7g23/7g17/eg29/7fffff6fffffeg23/7ff7eg19/7g14/7ff7g68/dbg16/7g66/bg22/7eg16/dg60/e",
  "g49/bg14/bffbg104/3ff2g22/eg24/7g21/bg19/bfffffffffbfbff7g29/7g79/ebg41/bffffffffdfcg2",
  "17/"]

/-- Packed bitset 30 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask30 : Nat := sunMask% [
  "g153/eg53/bg24/6g28/eg42/eg64/ef6g14/bg13/6g10/ee6fffefeffff7g131/eg17/eg12/7g53/7ffff",
  "cg15/dfffffbg23/bbg16/bg24/bg16/dfdg21/bg23/bbg71/ee2ffff7fffff7g70/efag59/bg14/bffbg5",
  "3/7g23/eg17/6g35/6fffffeg11/6g11/7ffff7g36/7g21/eg46/dg38/7g45/bg24/6g15/dg12/eg47/eg1",
  "75/2ffffffffbg13/6g24/6g51/bfbg92/cg19/ebg32/efeffffffbffffffffdfcg217/"]

/-- Packed bitset 31 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask31 : Nat := sunMask% [
  "g153/eg53/bg24/6g28/eg30/7g11/eg106/ec7fffeg138/eg30/7g53/7ffffcg15/dg19/bg52/b9g35/bf",
  "ffbfbg21/bbg54/bg18/7g10/3g95/bfffff3fffff7g24/7g40/bg30/7ffffeg17/bg18/eg22/eg11/a6g1",
  "6/eg12/7ffff7g36/7g21/eg46/dg84/bg40/dg60/eg175/7ffffffffbfbg11/eg51/bg24/bg94/dg19/eg",
  "35/cg15/dfcg217/"]

/-- Packed bitset 32 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask32 : Nat := sunMask% [
  "g141/eg11/eg107/eg42/ag11/bg21/df7g28/ef6g14/9fdg11/6g10/ac6g10/7g131/eg17/eg71/cg15/d",
  "fffffbfdg11/bfffffffffbbg16/9fdg22/b9g35/bfffffbg21/bbg16/9fbfffffffffbg25/bg16/ea2fff",
  "f7fffff3g95/bfffff3fffdf7g24/3g40/bbg29/7ffffeg17/ag18/bg22/eg11/a3g16/e7g11/7ffff7g16",
  "/eg19/7g21/eg46/dfffffdg103/6fffdg11/dg12/eg47/eg156/bg18/2ffffffffbfbfffffffffaf6g42/",
  "affffffffbg24/bfbg26/bg65/cg29/dg25/dg15/dfdg217/"]

/-- Packed bitset 33 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask33 : Nat := sunMask% [
  "ffffdfffbff7ff9f3fffbf3fffffffffdfdfffffffffbffbffff9bffdf77ff9f9g21/bg13/1fffbfbffffb",
  "ffffffbfffff7fffff3g10/ebg10/affffffbfffff6fffffeg10/e7g11/3g11/bfffff6g15/efffffdf9bg",
  "10/9g10/efaffff93ffff4effdf8bg22/26g10/9g21/9f3g15/ca9efffffffffef6ffffd6ffff76ffafabf",
  "fffffffae62ffffffffbf06g10/1fff9f26fffffeffff76ffdfeffffff7g11/eg11/effffc7ffffceg16/7",
  "6g10/ceg10/5fffff46g14/cf6fffbg11/ebg22/cf67g14/bf37g15/effffff1fffbf0fffffeffffeffffd",
  "fefffff9g10/abg10/bffffffdfffffcfffdfdg11/bg11/9g11/bfffdf8g11/76ffbf3fffbg23/bbf2ffff",
  "93ffff77ff8f9bffffffffaefag22/1fff9f16ffefeffffe32ffff7fffff33g28/b7ffffffffefabg27/ef",
  "ag16/dfffbfbfff9fbfffdfdg21/bbg10/dfdfffbf9bg22/bfffbbfbg16/ebfffff7ffffag17/9g17/93ff",
  "ffc7g16/a3g10/87g16/97g10/77ffef7fffff77fffffffffeg19/7g20/eeg17/eg28/dfbfffdf57ffffff",
  "fffbg19/7ffffdg17/bg16/bfbffff9g11/dffffe77ffcf6fffdfdfffffffffdfdg10/eg12/eg34/eg16/a",
  "ffeg27/eg11/afaffffffffeffeg33/bfbffffffffbfffffbg11/cf6g17/9g18/affeffeff8f9fffffffff",
  "af26g10/57g17/6ffffffffbffaffffffffbffbfffffffffag11/ag28/befbg11/efffeg25/6ffafffffbf",
  "7fffffffffcf9eg11/6ffff93ffffffff8g11/ag11/bf8effbffaffffffff9f17ffffefffffffffcf6ffff",
  "f7g11/dg10/ef7fffff7ffff57ffffefffffffffeeeg23/7fffff67ffffdbffff7fffdfffffffbg24/7fff",
  "f93fffff7ffffbg28/bg10/df57"]

/-- Packed bitset 34 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask34 : Nat := sunMask% [
  "g124/7fffff7g22/eg12/6fffffeg10/e7g29/eg15/eg30/efeg11/effffeg23/e6g63/ef6g11/effafeg1",
  "1/6g11/c6g10/7g129/cfeg15/eg23/dff7g46/cg15/dfffffffdg22/bg12/dfffdfdg39/dfdg21/bg23/b",
  "bfbg14/9fdbffffffffbg42/ef2ffff7fffff7g30/7g41/ag32/dfdg33/dfdfffffdbg53/7ffffeg36/7ff",
  "ffeg17/eg11/e7g17/7g11/7ffef7fffff7g30/7g20/eeg46/dfffffdg32/7g41/bg23/7ffef6fffdg11/d",
  "fdg10/eg12/eg34/eg175/affeffeffag11/af6g76/bg73/eg20/cffeg11/efffffbffffffffdg11/eg13/",
  "cefffffaffffffffdfdg123/dg78/bg10/df7f"]

/-- Packed bitset 35 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask35 : Nat := sunMask% [
  "ffffdfffbff7ffdf7fffbf7g21/bffbffffffffdf77g26/bg13/5fffbffffffbg12/7fffff7g22/eg12/6f",
  "ffffeg11/7g11/7g17/eg24/bg21/efbfffff3fffffeffffebg22/66g32/9f7g35/d6ffffffffafeg11/62",
  "ffffffffbf46g10/5fff9feffffffefffff7ffdfeffffff7g28/c7ffffceg16/76g10/ceg10/5fffffceg1",
  "4/cfeg15/eg23/eg49/cfffffeffffeffffffefffffdg22/bg12/cfffffdg41/cg15/bg29/bffbffffdfff",
  "ffffff9fdbg11/bg26/bg14/bffff7fffff7g30/7g11/bg29/bg32/dg24/bg10/dffffffffbg27/bfbg16/",
  "eg11/eg35/dfffffcg17/eg11/cg30/7g10/77g29/7g20/eg18/eg28/dfffffdff7g29/7g58/dffffef7ff",
  "ef6fffdg11/dg12/eg12/eg34/eg16/ag42/ag47/bfbffffffffbfffffbg50/afffffeff8fdfffffffffef",
  "66g29/eg11/ag11/bg21/ag43/efffeg25/6ffafffffbg26/7g14/9g11/eg11/bfdg15/df5g15/cfefffff",
  "7g30/7ffff57ffffeg35/7g21/dg32/7fffff3fffff7g33/bg10/df7f"]

/-- Packed bitset 36 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask36 : Nat := sunMask% [
  "g14/dfbfffff7fffffffffdg14/bffffdbffdff7g40/7fffffbg34/eg11/eg29/eg46/eg30/effffffdg11",
  "/ag23/26g10/dg21/df7g28/ef7g14/afeg11/63ffffffffbf46g140/efeg15/eg23/dff7g40/dfffffcg2",
  "3/dg11/bg10/bg18/dg23/9g17/dg45/bbg16/9f9bg11/bg26/bfbg10/eb2ffff7fffff7g72/bg22/bffff",
  "fbfffdg35/dfffffffbbg22/bg30/7ffffag17/bg18/3g22/e3g10/a7g17/7g11/7ffef7g36/7g20/eg47/",
  "dfffffdf5g30/7g63/effffef6fffdg11/dg12/eg47/eg47/eg22/effeg33/bfbffffffffbg19/6g17/bg1",
  "8/afffffeffafbfffffffffef67g41/affffffffbg24/bg31/bg11/eg29/6ffefffffff7fffffffffcffeg",
  "11/7fffff7ffffffffcg11/eg13/deg14/df57g216/"]

/-- Packed bitset 37 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask37 : Nat := sunMask% [
  "ffffdfffbfffffdf7fffbf7g29/9bffdfffff9f9g21/bg13/7fffbfbg11/bfffff7fffff7g10/eg11/afff",
  "fffbfffff7g17/7g11/3g17/6g15/efffffdfdbg21/efbffff93fffffeffffbbg22/2eg10/dg21/9f7g35/",
  "d6ffffffffag13/62ffffffffbf46g140/cf6fffbg11/ebg24/77g40/7fffbf0fffffeg11/efffffdg10/a",
  "g11/bffffffdfffffdfffffdg23/9g17/cg12/7ffff7g27/bbf7g14/9f9g12/bg26/9f17g10/bfffff7fff",
  "ff7g29/bfffffffffefbg57/dfffffdg35/dffffffffbg29/bg16/effffff7ffffeg35/d7ffffd7g16/e3g",
  "10/97g17/7g11/7g41/7g20/eg47/dfffffdf5g10/bg19/7g46/dg11/dffffff7ffcf6fffdg11/dg12/eg4",
  "7/eg16/affeg27/eg11/ag10/effeg33/bfbffffffffbg17/ef6g36/afffffeffag11/eff6g38/bffaffff",
  "ffffbffbfffffffffag11/bg43/efffeg25/6ffeg32/7ffffd7ffffffffcg11/eg47/cfefffff7g22/efff",
  "ffff7ffff57g40/7g12/bffffffffdg32/7ffff93fffff7g33/bg10/df57"]

/-- Packed bitset 38 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask38 : Nat := sunMask% [
  "883011393f580cf0526af234082612a82316ee6e7988a893bb337fdd7751f824111df11ffffff0082ff008",
  "f1ffffffff0820923821d08f3201ffb3991ff3504ff2800fa22cefefc4ff6e48ffaaa28f2205cf66451ff2",
  "019f73104f33221fafff0f22696fff410f228f1fa284fff44g12/0dcf00f1ce800bca106feef601ca8039d",
  "b115dfe5c11da009ddfb9ffffff01ceff0fca069ffbf541da0f8fcaff199f110f8200808f46cccfcc99931",
  "18f8e984ff6cf888a882c92045cd6443aa222ffffff048302408aff828f0682a2f400a20845cf4f0fc7001",
  "b9f1189cf040c8fc00896082e86304fc6c4098600289600dcfeccffffff19f73109f7424cc6ff088746caa",
  "efc5fc64c09af08ffffff828f00808f0405af00888a8f8a8a984fc7cc018208f892087ee66610820011d73",
  "10f83060082ffffffffdff7f51282289d8a8ffaebcfbaca8f8acf8f9fff8feececffaca9fdefedfaaeaafe",
  "adedfdfeecf9fca8ffbffbf8afb9fefceffcacb8ffaeaffcfca8fcbca8f08830046de44f08f04fd9fc8008",
  "2000a82186ee6e632a2222c92005cc744988a8811d715048302119ffff08206f2a3f644e64c0182085fd75",
  "78a8e88828f040ecf00868e014af61fffffff0286202b96005ec6f4328e0013d7f1ffffff0286ff0687268",
  "aaff4028648038f08999fd99fbbd9999fddffbffb999bddbbdbd9ffffff999bddb9dbd9dddfdf99bbd9g12",
  "/9f9bff99fbdffbbbfdg12/8f8b88fa8a88889f8c8c8f89f88a8c8f8e98fdcecdc98a88ecdeccdcceccfff",
  "fffbbffbba88b8a888affffffff8baafcffffffcdfedc08f740038641ffffff248f400086410a86504cc6c",
  "4ffffff2896405dd755fffffff7f7f700874a2fafffffffff82a6f4ffffff018648999b999b9b99d19f153",
  "59f111193131f93f17ff7f71f933f3d93115df75513931191d711119317b3b3ff119317d7f7f511931b55d",
  "75d0ca30506cf45848f058c8fcf26a2270e82154cdeff0482056ebaf75cc64516fa0f37f7f78cfbcf8482f",
  "f15931786a2f504820d05a20d29874803c24f81ff4c458f48ffffff0bc259ddcfcc0182cf29f2cf5de65c7",
  "1824c15d759ffffff01ffff01934ef3b3fdf5c64cf38348199ff1028f00808f04848f00e4cf441b9f134cc",
  "fc4008f022c9f405ccf4610ff1811df19108f02408fff008f068aaffc008f18018f085993f34f82f2c28ff",
  "64c8ff262a2f24e82f24cc6f64082ff689ff65dc6f7f19fff51d7f34083f74082ff4086f6efe6f64093fag",
  "12/068620808f040f8ff00086000ef71f4cc6c500864f399711ffffff1f960811d71f01870200c6ff00861",
  "782a6f40886f8119719cccf4ffffffffccfcc66ef676cc644cfcedcffffffcccefc6ef6665cc64476f666f",
  "dd75544c74644c6ffffffffc6e6f544c64f45c64c199311339311ffffff1f9f11ffffff1b931d5dffd533b",
  "b333b93117fff7751931533f733ffffff55d7ff55f75f93f3f5119f1911d319"]

/-- Packed bitset 39 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask39 : Nat := sunMask% [
  "883011393f1808f0526af230082210a82316ee6e7988a893bb333fdd7751f820111d711ffffff0082ff008",
  "f17fffffff0820903821908f3201ff33191ff3504ff2000f222cefefc4ff6e48ffaaa28f2205cf66411ff2",
  "011f73100f33201f2fff0f22692fff410f228f1f2284dff44g12/05cf00f1ca000bca106feef601ca0039d",
  "b115dfe5411da0099dfb9ffffff01caff0fca069ffbf501da0f0fcaff199f110f8200808f06cccfcc11931",
  "18f8a984ff6cf888a882892005cd64432a222ffffff0083020082ff008f0682a2f400a20845cf4f0f87001",
  "b9f11898f040c8f000896000a86304fc6c4098600289600dcfeccffffff19f73109f7024cc6ff0887068aa",
  "efc5fc64c09af08ffffff028f00808f0405af00888a8f8a8a984fc7c4018200f892007ee66610820011d73",
  "10f83020082ffffffffdff7f5128228998a8ffaeb8f9aca8f8acf8f9fff8fcececffaca9fdefedfaaeaafa",
  "ada9fdfeecf9fca8ffbffbf8afb9fcfceff8acb8ffaeaff8fca8f8bca8f08830046d644f08f04fd9f88008",
  "2000a82106ee6e632a2222892005cc744988a8811d711008302119ffff08206f2a3f644e64c0182085fd75",
  "78a8e88828f04068f000286010af61fffffff0286202b96005ec6f412860013d7f1ffffff0286ff0287268",
  "2aff4028608038f08999bd99bbbd9999fddffbffb999bd99b9bd9ffffff999bd9b99bd9dddfdf99bbd9g12",
  "/9f9bff99fbdffbbbfdg12/8f8b88fa8a88889f8c8c8f89f88a888f8a98fdcecd898a88ecdeccdcceccfff",
  "fffbbffbb888b8a888affffffff8baafcffffffcdfedc08f740038641ffffff048f400086410a86504cc6c",
  "4ffffff2896405dd755fffffff7f7f70087422fafffffffff82a6f4ffffff018648999b999b9b99919f151",
  "59f111193131b93f17ff7f71f933f3993115df75511931111d71111931333b3ff119317d7f7f511931b55d",
  "75d0ca305068f05848f058c8f8f26a2270e82154cd6ff0482052eb2f75cc64514f20f37f7f78cfb8f0482f",
  "f15931786a2f504820d05a20d09834803824f81ff4c058f48ffffff0b82595dc7cc01824f29f24f5de65c1",
  "1824811d759ffffff01ffff01934ef3b3fdf5c64cf38348199ff1028f00808f04048f0044cf441b9f134cc",
  "fc4008f02289f005ccf4610ff1011df11108f02008fff008f068aaffc008f18018f085993f34f82f2c08ff",
  "6448ff262a2f24a82f24cc6f64082ff689ff25dc6f7f19fff51d7f34083f34082ff4082f6cfa2f64093fag",
  "12/028620808f040f8ff00086000af71f4cc6c500860f399711ffffff1f960011d71f0187020086ff00861",
  "782a6f40086f81197194ccf4ffffffffccfcc66ef6744c644cfcedcffffffcccefc6ef6665cc64476f666f",
  "5d75544c74644c6ffffffffc6e6f544c64f45c64c199311139311ffffff1f9f11ffffff1b93115df7d533b",
  "3333993117ff77711931133f733ffffff55d7ff55f75f93b3f5119f19119319"]

/-- Packed bitset 40 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask40 : Nat := sunMask% [
  "fddf7fffdff7f5df1ff7bf3ffffffffbdf73fffff7f99fdbfbff37fdff77g19/1fffff3bf3ffffffff1bf1",
  "ffb9f9ff8fbffbffbfbfffffff4ff7fffffffceffffcffef78ffffbb8fa33dcfff7d5ff3fffffffa6fb33a",
  "ffafff3fa37beffff91fa3ff9fffbffff7g13/bffffbfffffffbff7fffffffbbfff37bfb337fffff7ffff7",
  "g12/7g20/bbfffffffffbf3fafefbaa6af7feeeffeffffffafaffaffffffbeaffa2efb367eff763eaf32ff",
  "ffff2fab32effbffaeefbeffffff26bf3fefffffffcfff7fdf57cdcf5f6fcfd6ffffff6fcf76ffffffcfcf",
  "566cfe57dcfedeg18/4cffff6eef76ffffff5ffe5fcdffdfffffffafffbfae9f9fafbfffffffffaebfdbef",
  "ffdfafffdbfcfa9bfefeffbebabbffffffaf9f9faefag14/bebebfbd9a9ffaebffffffff8fcf9fbfff9fff",
  "fffffacfdfdefedffffffffafedfdffedf9fca9fffffffcbfb9fffffffefefbfffefffdffa9fcfda9ffeaf",
  "3ffffffff48f1ffd9fdaffffff0e8f5a6eeef6b6af72ffffff5dff5f9c8e9affffffac8f9a15fffff6bf3f",
  "ffbfff44fe5faf9e9fffff7ffffffb9fff7f3fff7bfffffffbff7ffffffff7ff77fbfffbfffff733ff73g1",
  "2/dfffff77ff7ffbg10/9bfffffbdfffbffbdb9f9fdg25/9b9fffffffffdfffdfdbbbdbg12/9ffbg28/eff",
  "fffcedeccdfdg13/dfdfdfffcedfffffffecfedffcfedeg12/ecdfdeecfeffffffffefefffffffffcdfedf",
  "faff7f2fee73ffffff2eaf72ffffff2aaff66eeef6ffffffeefffe7fff77g12/6fef7eg12/bfbfffffffff",
  "abfeg111/dfbff6fcfdff48f9fec8fdfffffffae8fdf6cdeffbdbfdf6efaf77efef7g12/aeffdfacfaff3f",
  "fbb7aefaffa4fb9fadbadfffffff2fcfff87ffff759ffbffffff0bfffbdfcfff91ffff29feff5dfeff719e",
  "g14/43ffff33bffffbbffff7feg10/9fffafcg21/5f9g10/48ff22efff25cfffe14fffafffffffcafff77f",
  "fff66eff6aeafff44ffffcddffff9fbff7feaf2c6efff7ffff6ffffff6effffcceeffc0efffecfff6ddfef",
  "7f9g10/59fbf740feffeaeefeffffff42fbg14/3fdf369c8fff7faff2ffffff7eff7f5ddfff91g16/3f9f3",
  "afffffff1ff7250ffff33bfbfbaafff98bfff999fbbfccg10/dcffff6efffffffffeg11/cccfff6ffff75c",
  "fff776fff7ffffffcccfff46g10/eeefff44ffffeg11/7fdf7fffffffbfdfbfffffff1bdf7fddfff7bbff7",
  "33ffb3b7fff77g18/7dffffffff7fbbfbff1bff3ffddfff"]

/-- Packed bitset 41 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask41 : Nat := sunMask% [
  "fddffffffff7f5ff5ff7bg13/77fffffff99fdffbff7ffdfff7g19/1fffffbg11/dbfdffbbfffffffffbff",
  "ffbfffffff6ff7g19/affffbfbff7bfefff7f7ff7ffffffff6ff73affffffbg17/bfffbg18/bg15/7fffff",
  "ffbbfffffbff7g25/7g35/affffeaeafffeefffeffffffag11/bebffaag10/6beaff2ffffffafabf2effbf",
  "faefffeffffffaebg129/efffdfeg11/eeffffefffdfefffdffeffdffeg16/efffdffeg17/efefffffffff",
  "eefffffffffcfefdfbg17/deffdg13/dfffdf9fcfdfffffffdbffdfffffffefefffffffffdfffdfcffffff",
  "eag10/cafdffd9fdaffffffdeffdffeeefefebffag13/e8edaffffffbc8fdafffffffeg11/effffbfbg14/",
  "bbfff7f3fff7g20/7ff77fbfffbffffff3bff77g25/bg18/dfffbfffdbbfbg27/bb9g13/dfffbbdbg12/bf",
  "fbg28/efffffffdfeg17/dfffdfffffdffffffffeffdffcffdg13/ecdfdfecg10/eg11/cffffffefffffff",
  "ff7ffffffeeef7fffffffeefff7eeeefeffffffeeg24/ef7eg24/effeg111/dg11/4ffdffcffdffffffffe",
  "ffdffffffffdffdffefffffefff7g13/effdffcg11/efefffcffdffdfeffffffff6fffff97ffff77dffbff",
  "ffff1bffffdfdfff99ffffabffff5dffff77deg14/4g20/eg10/dg40/ddff22efffbfdffff5ffffaffffff",
  "fcefffffffffeeeffeeeffffecffffcdfffff9fbffffffffc6effffffffeg18/c4ffffeeffffddfff7g12/",
  "d9fbf7f0g16/cffbg19/69cag15/7fff7fdddfff99g16/3f9f7efffffff1ff765fffffbbfffffaffff99bf",
  "ff999ffffccg10/deffff6eg21/dcdfff7fffff5cfff776fff7ffffffdccg22/eg30/dg13/7ffffffffbff",
  "73ffff7bffff77g19/dg11/bfbfffbfffffddfff"]

/-- Packed bitset 42 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask42 : Nat := sunMask% [
  "fdg20/bg20/9ffdbfbff3fffff77g19/dfffffbffbffffffff9ffdffbffbffbfffffffffbg10/7ffffffff",
  "eg15/bfaff3bfffff7f7ff7ffffffff7ff33fffffffbffbffefffffbffbffbfffbg43/bfffffbffbg47/bg",
  "17/befeg38/bffffff6feffb2g22/bffffffffeffbg125/bfffffbg17/dfffffdfffffdffcff9bfffffffe",
  "ffbbg10/9g20/effbffffffffag14/dfffffbg11/dffeffdg17/dfffff9ffffffffbff9g11/bg11/bg20/e",
  "g23/efffeg22/defffffffdffdg62/bg29/bg29/bg11/bg15/bffffdg26/bg14/dfffffdbg55/cg20/dfff",
  "ffdffffffffcffdffeffdg14/dffdg32/affffffff7bg10/7ffffffffafffffefffeg16/77g16/7g26/bg1",
  "43/effdffdg11/efffffefff7g16/dffdg17/cffdg170/efffff6fffbg25/efffffeg11/dg21/7g13/cfff",
  "ff4fffffcfffffffff7g13/9fff7f1fffffbg11/ag23/dg23/dfffff9g20/befffffff1fff7fdffffffffb",
  "ffafffff8fffffbffbg14/dg29/cg11/efff7f7fff7g25/efffffeg32/bffffffffbfffffdfffffbfff3ff",
  "ffbbfffff7g19/dg11/bfffffbg10/"]

/-- Packed bitset 43 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask43 : Nat := sunMask% [
  "ffdg11/df3fffbf3g21/bffbffffb7ffff77g28/3g11/5fffbfbffffbfffffffbg10/7g24/bffffb3fffff",
  "7g16/77g10/3g42/bg23/bffffb3g65/affeg17/affeg17/6ffff76ffaffaffffffffaf72g11/eg10/7fff",
  "ffffffdfffffff7fffdfffffdfd7ffffffffeffeg16/d7ffffdeg28/76g10/5g21/dfffffbg11/bg19/dg2",
  "1/bfbg53/9g35/dffffbdg11/bg11/bg17/dfffag11/9fbfff9fdfffffffffbg11/bffbg14/8f9afffffff",
  "fafbag10/bg11/dfff9f9g17/7fffff7g23/7g41/7g21/dg11/dg43/dffffbfbg44/eg11/dg37/dfffffdg",
  "18/eg40/7g11/77g11/eg17/eg20/ef7eg191/7fffff7g29/7fffeg124/9g29/9g20/bg11/bg23/7ffbg10",
  "4/eg29/eff8fffffbffbg38/9fbag10/72g10/bg15/dg17/cg38/7fffff7g58/7fffffffffdfbg23/77fff",
  "fbbffff77g33/bg10/dfff"]

/-- Packed bitset 44 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask44 : Nat := sunMask% [
  "ffdg11/df7fffbf3g21/bfffffffb7g32/bf3fffffffffbfdfffbfbffffbfffffffbg10/7g24/bffffb3ff",
  "fff7ffffbg11/33g10/37g17/bg52/b3g62/effeffeg20/eg23/6fffffeg170/bg11/bfdg17/9bg20/bfbg",
  "21/bfffff9fbg23/9g29/dfffffdfffffdg11/bg11/bg21/eg29/dg31/dg12/eg22/dfffdg113/dg11/dg4",
  "3/dffffbfbg44/eg11/dg37/dfffffdg33/eg25/7g11/77g34/77g14/ef7eg172/dg18/7g35/7fffefffff",
  "fdg162/3g17/bg23/7ffeg23/effaffeg107/8fffffbg43/beg11/eg20/bfffffdg17/dg38/7fffff7g32/",
  "eg37/bg24/7ffffbbfffff7g33/bg14/"]

/-- Packed bitset 45 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask45 : Nat := sunMask% [
  "g109/8fbg18/3g16/6feffffbafaf633fffefcf5ff38fff7f1fdffbbfffffff3f337f6fffffbffbff9faf9",
  "g41/7fbffbffbffbbfffffff7fff7ffffbbfffffff7ffffffffbffffffffbffbfffffffffbfffffeffeffb",
  "ff7g14/bffag15/bfffefff6fefff2g15/bg15/ebg130/effbefffffdg10/d8ffffdcfdff9cfffa99fffef",
  "efcfe98ffffb9ffffbg20/effbffdffbffaebg10/cf9fffff9ffffffffacfdffefedffaefbffafedffffed",
  "fffffbfffffbffbfb9ffffffffbdfbfffeeffffdebfffcfffffdg34/ee7f6g16/dffdffdcffdf55fddfdg1",
  "5/e7g10/cg25/dffffffffbffdffffffffbffffffffdffffffffbffdg26/bfffffbffdffbfffffb9g11/9f",
  "dg14/bfffbffffffff9ffffbdbd9fffffffbffd9g15/bg28/abbffeeffffcdfdg15/bfffffffdffffffffc",
  "dedffeffdg11/bff99f9ffffbfffffffffbaafffffffffdfefffafffff7ff7fffffffffbf7ffffffffaaff",
  "bfffff7fffffffbfffbffff77g11/7g19/7g11/beg114/bbff7ffffffffb5g13/effddfcfeg11/af7fef6f",
  "ff6fe9ffff7f7fdfbdffffbfff5f797fff2fffeff9ffdfefdg16/5dffbfdg17/ddffaffffff6dffff75dff",
  "f67ffff75dg14/b77fffb7g21/eeg22/bg21/7fefff7fafffbfffffffbg11/bfff7faeffffeg11/ddfffff",
  "effefecff6fffff7g13/ef6f6f4cffffcdff7fffff7fbffffffd7f3f9dbfff7fffff3d7f7fffffffag23/d",
  "8ffeg19/cdffdf98g19/bcffffbff9g11/ddfbffaaffff8dffff99fbdg13/ddfdffffff7ffffffffcfdfff",
  "fffffccffcfef6f7fef7f6f7f6f6ffd7d5g19/6effffedfdfffcg23/bfb3fffffffb9fdffdffd7fbbfb3ff",
  "db9bfffff7ffff9fffffbbfffffffff7fffffffffbf3fffb9fdfffffff"]

/-- Packed bitset 46 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask46 : Nat := sunMask% [
  "g109/bg44/bbffff3bfffffff7ff3ffffff9ffffbbfffffff3ff3ffefffffbffbffbfffbg43/bffbfffffb",
  "bfffffff7fff7ffffbbfffffff7g39/eg43/efff6fefff2g31/eg134/bg18/dfffffcffffbdffffb9fffff",
  "efeffbaffffbdffffbg20/effbfffffbffag20/bg14/eg26/bffffffffbffbffffffffbffbg11/bg72/cff",
  "fff5fdg65/bg11/bg17/bg29/bfffffbfffffbg35/bg21/dg11/9g49/efffffcg41/eg17/dg35/afffffff",
  "f7g20/ag26/77g11/7g31/bg116/bg11/bg14/efffdfcg17/eg15/7g16/b7fffffffeffbffffffdg41/dg1",
  "7/dg55/eg47/efffffffffbg23/7fefffffeg11/dg35/efffffcg15/7g11/3f9g11/bfff7fffffffag23/d",
  "g23/cfffff9g20/bcfffffff9g14/bffafffff8fffffbffbdg13/dg29/cg11/efff7f7fff7g25/efffffeg",
  "32/bbfffffffbfffffdfffffbffb3ffffbbfffff7g10/bbg19/bfffffbg10/"]

/-- Packed bitset 47 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask47 : Nat := sunMask% [
  "g149/eg10/37g10/7ffffff5ffffbbfffffff3ff3ffffffffbffbffbg56/bg17/bg26/bg21/efffff7g41/",
  "eg172/bg18/dfffffdfffffdfffffdfffffffdffffffffbdg28/bfffffbffeg35/eg35/bffbffffffffbg9",
  "3/5fdg65/bg65/bfffffbg35/bg21/dg61/efffffcg56/bfffffbg32/efffff7g23/ag39/7g31/bg261/dg",
  "17/dg11/dg43/eg47/eg33/7fffffffeg11/dg15/6g19/efffffdfffffffff7g17/3f9g11/bfff7fffffff",
  "ag23/dfffeg19/cfffffdg29/9g23/8fffffbffbdg53/7fffffeg11/dg83/7ffffbg17/bbg36/"]

/-- Packed bitset 48 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask48 : Nat := sunMask% [
  "g111/bg18/7g16/efeffffbbfffeb3fffffef5ffbg11/bbfffffff3ff37fefffffbfffffbfaf9g41/7fbff",
  "bfffffbbg11/7g22/bffffffffbg45/eg23/6fffff6g163/effbffffffdg10/dcfffffcffffddfffa99fff",
  "ffefefffag10/bg20/effffffffbg23/bg23/bffffeg12/bg11/bg11/bg10/eg72/dg39/dg34/bg11/bg17",
  "/bg29/bg11/bfffffbdg11/dg29/dffffffbd9fffffffbfff9g15/bg28/abbffffffffcdg25/dg11/dffef",
  "fdg14/bbfbg14/bag16/ag18/bg10/aag26/7g43/bg236/7fffbfdg17/ddfffffffffedfffffddg26/bf7g",
  "74/efffffefffbg23/7feeffffeg11/ddg10/ecffffffff7g13/efef7f4cg14/7fbg11/bfffff7fffff3ff",
  "f7fffffffbg23/d8g22/ddffff9g20/bcfffffffbg23/8dg41/dfdfffffffffcffdfffef7fffff7fffff7g",
  "26/efffffdfdg29/bffffffffbdfdffdffd7fffff7fffbfbfffff7g31/bfbfffbdfdfffffff"]

/-- Packed bitset 49 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask49 : Nat := sunMask% [
  "g109/cg39/eg10/b7g19/dffbbfffffff7ff37feg15/dg52/bffffffff7g26/bg78/eg172/bg18/dfffffd",
  "fffffdffffbdfffffffdfffffffffdg31/dffbg179/75fdg195/dg58/bffffffffcg41/eg47/dfffffeg29",
  "/eg39/7g293/dg17/dg11/dg91/efffffeg27/7feg17/dg15/6g19/efffefdg27/7fdg15/7g31/dfffeg19",
  "/cfffffdg29/dg17/efffffcg57/dfffff7g17/7g83/7g60/"]

/-- Packed bitset 50 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask50 : Nat := sunMask% [
  "ff9fdfffbfffffdf3fffbf3fffffffffbg11/bfffffffb7ffdfffff9fdg21/9f1g11/5fffbf3ffffbfffff",
  "fbfffff7fffff3g10/eg11/aefffffb7ffff6fffffeg11/77g10/27g10/efffff6g21/df93g21/efbffff9",
  "3fffffeffdfceg22/0efffbffffff4fffffffff9fdfffffffffcf6fffdfdfffffffff8efeg16/cefffffef",
  "fabfaffffffffef62ffffffff9f46g10/4fffffffffdffeffff7fffef6fffdfd7ffffffffeffeg10/77fff",
  "fc6ffffceg16/66g10/eeg10/4ffffffeg14/cf6fffbf1fffffffffabg12/6ffffffbffef67g14/ef27g22",
  "/6fff9f8fffffeffffeffffffefffff9g10/ag11/befffffdfffffcffffbdg11/bg11/9g11/efffffcg15/",
  "9f7fff9fdfffffffff9bg10/ba63ffffc6ffffffff8b9affffffffefaaffffffff9f86g10/4fff9f0effdf",
  "ffffefbfffcf6fffdf3g23/6fffffafffffffffcfag21/df6g15/df2fffdfdfffffffffdg30/bffffffdbf",
  "fdfdffffbfbg27/bg16/8bcfffffbbffdfeg35/dfffcfcg15/efabg14/abg18/eeffff7g11/77fffffffff",
  "efeg16/e6ffff77g14/ef6eg14/eefeg10/eg11/bfffdfffffdf5fffffffffdbg12/7fffff93ffffdffffb",
  "bbg10/bfffffffffdf9g11/dg11/dfffef7fffcf6fffdg11/dg20/7ffffeg17/efffffffffdf57fffeg16/",
  "affeg27/ag11/ag10/effeffebfeg27/bg10/bfffff9g11/cf6g15/9g11/bf63fffffaffffdefffffag11/",
  "2ffffffffdf46ffaffeffffffffbf2effffffffbffaffffffffbffbffffffffaag11/bg43/effeeg25/eff",
  "afffffbffbg22/6fffff93ffffffff9f8ag10/62ffffffff9g17/df5g15/dfffffff7g22/effffffe7ffdf",
  "57ffffeg27/eeffffff6fffffffffdbdfffff7g11/bg10/bg12/77ffff93ffff77g33/bg14/"]

/-- Packed bitset 51 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask51 : Nat := sunMask% [
  "ffdfffffbfffffdf3fffbf3g29/b7ffdfffff9fdg21/bf3g11/5fffbf3ffffbffffffbg11/3g10/eg18/bf",
  "ffff7g17/7g11/3g42/bg23/bffffb3g34/3g35/7g15/effeg17/effffffffeg11/ef76g11/eg20/dffeff",
  "ff7fffffffffdfd7ffffffffeffeg16/d7ffffdeg29/eg10/5ffffffeg14/cfffffbg11/ebg22/eg17/efb",
  "g27/9f9g10/eg12/9g10/bg18/dfffffdfffffdg11/bg11/bg17/dg15/9f7g35/d6ffffffff8f9g11/bag1",
  "0/b6g10/5fff9f1eg10/bfffff7fffff3g29/bg11/bg41/3fffdg11/dg41/dfdffffffbg27/bg16/eg11/d",
  "g37/dfffffdg15/eg17/eg38/7fffffffffeg25/7g14/eg17/eeg28/dfffffdf5g29/b3ffffdg17/bg23/d",
  "g21/cfffffdg11/dg20/7g34/d7fffeg16/ag30/ag22/eg36/bg10/bfffff9g29/dg20/afffffefffffbg1",
  "1/6g10/57g16/7eg11/ag21/ag55/effeeg25/effafffffbg41/9f9bg10/72ffffffffbg35/dg38/7ffdff",
  "7g50/dbffffff7g11/bg10/bg13/7ffff9bfffff7g33/bg14/"]

/-- Packed bitset 52 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask52 : Nat := sunMask% [
  "g130/7g10/eg19/7ffff7g17/77g10/77g38/dff7g23/bffffb3g34/3g51/eefeg23/efffffeffffffffef",
  "76g158/bg11/bbg19/bg22/bg27/9fbg23/9g10/bg18/dfffffdffffbdg11/bg11/bg39/bg11/9bg30/9g1",
  "1/bag22/dfff9f3fffdg11/dfffffffbg29/bg11/bg21/dg17/dfbfffdg11/dg37/dbffffdffffbfbg44/8",
  "bg10/dg37/dfffffdg33/ag37/77g34/77g14/ef7g192/7g34/d7fffeg47/eg76/bg11/eg17/bg11/bff3g",
  "17/bg11/7g10/77ffag11/bf3g123/afffffbffbg40/9ag11/ag44/dg38/7fffff7g32/eg17/dg19/bg10/",
  "bg12/77ffff9bfffff7g33/bg14/"]

/-- Packed bitset 53 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask53 : Nat := sunMask% [
  "g118/bfffff7fffff7g10/eg11/affffffbfffff7g17/7g11/3g17/6g21/dfdg22/efbffff93fffffeg28/",
  "0eg10/dfffffffffdg29/defeg16/dfffffffffeg13/66ffffffffdf46g23/effff7fffef6ffffff7g28/d",
  "7ffffdeg16/66g10/eeg10/dffffffeg14/cf6fffbg11/ebg19/bffef77g14/efeg23/7fffbf8fffffeg11",
  "/efffffdg10/ag11/bffffffdfffffdfffffdg23/9g17/cg15/9f7g35/d6ffffffff8f9g12/ag26/9f1eff",
  "dfffffffbfffdf7fffdf7g29/bfffffffffcfbg21/dg17/df6fffdg11/dg50/bg46/eg11/eg35/dfffffdg",
  "17/ebg53/7g29/7fffff7g14/eg17/eg29/dfffffdf5g10/bg18/b3ffffdg41/dg15/efffffcf6fffdg11/",
  "dg20/7g32/df57fffeg16/affeg27/eg11/ag10/effeg33/bg10/bfffff9g11/df7g15/dg20/bg11/bg11/",
  "3g38/bffaffffffffbffbfffffffffag11/bg43/effeeg28/afffffbg31/9bffffffff9ffbg11/ag44/dg3",
  "0/efffffff7ffff57g40/7fffffffffdfffffff7g22/bg13/7ffff93fffff7g33/bg14/"]

/-- Packed bitset 54 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask54 : Nat := sunMask% [
  "g141/eg12/eg11/7g17/7g11/7g17/6g21/dff7g23/bffffbbg34/3g11/7g40/efeg26/eg11/ef66g10/ee",
  "g32/ef7fffdff7ffffffffeg14/7ffffe7ffffdg29/eg11/dg23/7g16/bg19/bg22/ag23/7fff9f8g34/bg",
  "11/bg17/bg76/dbg18/d7ffffffffcf9g11/bag26/9f1effdg11/cg31/efffffafffffffffcfbg21/dg17/",
  "dfafffdg11/dg37/dbg11/bg44/8beg47/dfffffdg33/eg19/eg18/7g28/effffff7g14/efeg29/eg219/a",
  "g30/eg25/effeg41/bfffff9g11/dg17/dg11/bff3fffffbffffdffffffbg11/3ffffffffdf57g14/bf7g2",
  "1/bffbg21/bg43/effeeg28/afffffbg25/efffff9fffffffffdf9bg10/eag44/dg38/7ffff57g51/bg29/",
  "bg13/7ffff9bfffff7g33/bg14/"]

/-- Packed bitset 55 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask55 : Nat := sunMask% [
  "g141/efcg10/effffef7ffff6cffffecg10/76g10/77g15/e6cg32/dfbdg10/bdffffbdfffffdfffffdffd",
  "g17/df3ffffffdffdg42/efeg15/eefffffeefffffeffffffffefe6g20/efeg131/36g15/adcg10/5dfffa",
  "9dffff66fffbc8fffff5g23/dffffefffffag34/bg11/bfffffeg47/eg40/9bfdg15/ed5g10/9fffdf55ff",
  "ff76g14/abffffefdfff8a3cffdg11/8g18/edfffffffff8faffffe9g11/8fffdg17/9fbfffbg11/8fafff",
  "dff9ffffffffdffdg26/dbfffffbddfffffffffbf9g29/dg14/8bag47/dfffffcg33/abg18/edg26/8ffdg",
  "16/cdffffd5g11/7ffefeeg17/dffffffffafeag218/affdg11/dg14/eeg10/affffffefffffffefffffef",
  "ffffdg23/dg17/bffffffffefbg17/bfffffffffeff3g28/77g10/37ffeg13/2bg14/affeg26/eg41/bg35",
  "/8ffcg28/eg17/88ffdfdfffffeeg20/8g23/dg17/dfdfffffffffcffdfffef7fffff7g35/dffcedffffff",
  "fffdffdg26/dbdg11/77fffb9dffff77g10/7g22/bffffdfffffffff"]

/-- Packed bitset 56 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask56 : Nat := sunMask% [
  "g141/efeg17/7fffffeg17/eg10/77g15/eg34/dg13/bfffffbg35/3fffffffffdg42/efeg23/eg189/bg1",
  "8/9g53/bg34/bg65/eg40/9bg30/9g12/eg14/bbffffffdfff9bbfffdg11/9g29/bg41/9fffffbg11/9fff",
  "ffdg11/dg37/dg10/bg46/8bbg47/dfffffdg33/abg46/eg41/effeg278/eeg88/efbg30/3g40/37ffeg13",
  "/bbg122/8g49/9g12/eg20/9g23/dg38/7g45/eg41/bg13/7ffff9g40/bg14/"]

/-- Packed bitset 57 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask57 : Nat := sunMask% [
  "g159/ef7g51/eg34/dffdg11/dffffbg15/dg19/bfffffffffdg42/efeg15/efffffffeg172/bg16/bfdg1",
  "1/dfffbbdg17/dg34/bg34/bg17/eg47/eg76/df75g20/eg11/cfffffdg11/bg29/dg23/dg23/bg11/9fff",
  "ffdg11/dffdg26/dffffffbfdg56/8g89/ag47/8ffdg23/dg11/7g32/eg236/dg14/eeg10/effffffeg19/",
  "dg50/efbg71/37ffeg29/effeg26/eg77/8ffcg46/bg33/dg56/dfffef7g45/eg55/7fffbfdg39/bg14/"]

/-- Packed bitset 58 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask58 : Nat := sunMask% [
  "g141/efeg10/effffff7ffff7eg16/76g27/e6g47/bfffffbg35/3g52/efeg16/efffffeffffffeg10/e6g",
  "22/eg148/bg66/efffffag34/bg11/bg94/9bg18/d7g10/9g11/76g22/dfff9a3fffdg11/eg31/afffffbg",
  "11/bg21/dfbg15/cfafffdg11/dg30/bffffffdg10/bg46/8bag47/dfffffcg53/eg27/cg19/cfffffd7g4",
  "4/efeg219/ag29/eeg25/efffffeg89/3g29/7g10/77g16/7g123/8g31/eg17/9ag10/eeg83/7fffff7g81",
  "/bg13/7ffff9ffffff7g33/bg14/"]

/-- Packed bitset 59 in the quad geo1r08neg z certificate. -/
noncomputable def certificateQuadGeo1R08NegZMask59 : Nat := sunMask% [
  "g154/effffff7g51/e6g33/dg19/bg35/3fffffffffdg42/efeg16/efffffeeg40/eg148/bg18/9g11/dg4",
  "1/bg34/bg65/eg101/bg10/db3fffdg11/bg31/efffffbg11/bg23/bg15/9fafffdg11/dg37/dg10/bg46/",
  "dg55/cg53/eg27/dg19/cfffffdg47/eg250/eg25/eg64/bg30/7g40/37g16/3g123/dg49/bg11/eeg83/7",
  "g45/eg55/7g45/bg14/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R08NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R08NegZMask1
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R08NegZMask2
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := (sunMask% ["g2160/"])
private noncomputable def m7 : Nat := certificateQuadGeo1R08NegZMask3
private noncomputable def m8 : Nat := certificateQuadGeo1R08NegZMask4
private noncomputable def m9 : Nat := certificateQuadGeo1R08NegZMask5
private noncomputable def m10 : Nat := (sunMask% ["g2160/"])
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := certificateQuadGeo1R08NegZMask6
private noncomputable def m13 : Nat := certificateQuadGeo1R08NegZMask7
private noncomputable def m14 : Nat := certificateQuadGeo1R08NegZMask8
private noncomputable def m14c0 : Nat := certificateQuadGeo1R08NegZMask9
private noncomputable def m15 : Nat := (sunMask% ["g2160/"])
private noncomputable def m16 : Nat := (sunMask% ["g2160/"])
private noncomputable def m17 : Nat := certificateQuadGeo1R08NegZMask10
private noncomputable def m18 : Nat := (sunMask% ["g2160/"])
private noncomputable def m19 : Nat := (sunMask% ["g2160/"])
private noncomputable def m20 : Nat := certificateQuadGeo1R08NegZMask11
private noncomputable def m21 : Nat := certificateQuadGeo1R08NegZMask12
private noncomputable def m22 : Nat := certificateQuadGeo1R08NegZMask13
private noncomputable def m23 : Nat := (sunMask% ["g2160/"])
private noncomputable def m24 : Nat := (sunMask% ["g2160/"])
private noncomputable def m25 : Nat := certificateQuadGeo1R08NegZMask14
private noncomputable def m26 : Nat := certificateQuadGeo1R08NegZMask15
private noncomputable def m27 : Nat := certificateQuadGeo1R08NegZMask16
private noncomputable def m27c0 : Nat := certificateQuadGeo1R08NegZMask17
private noncomputable def m28 : Nat := certificateQuadGeo1R08NegZMask18
private noncomputable def m29 : Nat := certificateQuadGeo1R08NegZMask19
private noncomputable def m30 : Nat := certificateQuadGeo1R08NegZMask20
private noncomputable def m31 : Nat := certificateQuadGeo1R08NegZMask21
private noncomputable def m32 : Nat := certificateQuadGeo1R08NegZMask22
private noncomputable def m33 : Nat := certificateQuadGeo1R08NegZMask23
private noncomputable def m34 : Nat := certificateQuadGeo1R08NegZMask24
private noncomputable def m35 : Nat := certificateQuadGeo1R08NegZMask25
private noncomputable def m36 : Nat := certificateQuadGeo1R08NegZMask26
private noncomputable def m37 : Nat := certificateQuadGeo1R08NegZMask27
private noncomputable def m38 : Nat := certificateQuadGeo1R08NegZMask28
private noncomputable def m39 : Nat := certificateQuadGeo1R08NegZMask29
private noncomputable def m40 : Nat := certificateQuadGeo1R08NegZMask30
private noncomputable def m41 : Nat := certificateQuadGeo1R08NegZMask31
private noncomputable def m42 : Nat := certificateQuadGeo1R08NegZMask32
private noncomputable def m43 : Nat := certificateQuadGeo1R08NegZMask33
private noncomputable def m44 : Nat := certificateQuadGeo1R08NegZMask34
private noncomputable def m45 : Nat := certificateQuadGeo1R08NegZMask35
private noncomputable def m46 : Nat := certificateQuadGeo1R08NegZMask36
private noncomputable def m47 : Nat := certificateQuadGeo1R08NegZMask37
private noncomputable def m48 : Nat := certificateQuadGeo1R08NegZMask38
private noncomputable def m48c0 : Nat := certificateQuadGeo1R08NegZMask39
private noncomputable def m49 : Nat := certificateQuadGeo1R08NegZMask40
private noncomputable def m50 : Nat := certificateQuadGeo1R08NegZMask41
private noncomputable def m51 : Nat := certificateQuadGeo1R08NegZMask42
private noncomputable def m52 : Nat := certificateQuadGeo1R08NegZMask43
private noncomputable def m53 : Nat := certificateQuadGeo1R08NegZMask44
private noncomputable def m54 : Nat := certificateQuadGeo1R08NegZMask45
private noncomputable def m55 : Nat := certificateQuadGeo1R08NegZMask46
private noncomputable def m56 : Nat := certificateQuadGeo1R08NegZMask47
private noncomputable def m57 : Nat := certificateQuadGeo1R08NegZMask48
private noncomputable def m58 : Nat := certificateQuadGeo1R08NegZMask49
private noncomputable def m59 : Nat := certificateQuadGeo1R08NegZMask50
private noncomputable def m60 : Nat := certificateQuadGeo1R08NegZMask51
private noncomputable def m61 : Nat := certificateQuadGeo1R08NegZMask52
private noncomputable def m62 : Nat := certificateQuadGeo1R08NegZMask53
private noncomputable def m63 : Nat := certificateQuadGeo1R08NegZMask54
private noncomputable def m64 : Nat := certificateQuadGeo1R08NegZMask55
private noncomputable def m65 : Nat := certificateQuadGeo1R08NegZMask56
private noncomputable def m66 : Nat := certificateQuadGeo1R08NegZMask57
private noncomputable def m67 : Nat := certificateQuadGeo1R08NegZMask58
private noncomputable def m68 : Nat := certificateQuadGeo1R08NegZMask59

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 45992, 55402, 55382, 38737, 114679, 81631, 22301, 54254, 71879, 94629, 19420, 61068, 25546,
    25442, 78898, 55699, 29819, 274, 77930, 46151, 71964, 404, 96531, 131005, 61886, 94689, 87002,
    101390, 113729, 81231, 46501, 97409, 97371, 113752, 72047, 148948, 65951, 95449, 91578,
    175556, 97566, 96842, 34485, 115493, 104649, 97432, 18957, 52912, 640, 51157, 51195, 66076,
    1027, 79026, 61214, 1208, 85968, 46650, 111531, 79989, 101449, 67623, 103727, 1241, 994,
    34585, 24378, 166356, 631, 22814, 193422, 61228, 78136, 46656, 97483, 72094, 77182, 49482,
    34758, 31803, 148439, 39486, 899, 46294, 145335, 23537, 1577, 55977, 46307, 95264, 30888,
    72377, 55443, 34460, 155396, 80534, 18837, 22438, 34548, 78124, 150081, 25899, 20054, 38990,
    188919, 115545, 92533, 124731, 103527, 63135, 63143, 47278, 128445, 204219, 97962, 96345,
    72585, 35215, 46971, 81966, 81982, 155483, 87593, 142024, 77443, 102390, 97817, 51501, 139972,
    53646, 71057, 39038, 94732, 42087, 22684, 111616, 130542, 96890, 141799, 112153, 96959,
    135758, 101706, 96794, 49783, 62110, 102006, 47307, 56603, 7605, 22818, 98572, 166525, 78336,
    215224, 95533, 40973, 131361, 148674, 104783, 164740, 101753, 56468, 40239, 103840, 149982,
    72762, 105361, 115638, 101792, 105467, 98185, 158375, 57100, 90601, 115792, 42181, 77108,
    51459, 109326, 92246, 41928, 14470, 93116, 73797, 103334, 27268, 73544, 134510, 150679, 32544,
    36225, 124289, 52582, 93038, 104032, 68164, 35672, 71086, 49266, 67758, 1415, 195613, 97983,
    46845, 72689, 52611, 96700, 124964, 56655, 55555, 159394, 20196, 22477, 14762, 101786, 115651,
    153906, 47023, 115669, 159515, 135159, 93065, 9582, 54769, 47501, 95334, 79481, 73466, 95344,
    97034, 92747, 165447, 24709, 155643, 95834, 155675, 87822, 98837, 98862, 48037, 73886, 40879,
    63757, 96101, 63761, 9621, 51956, 136116, 79588, 79053, 53622, 41605, 103820, 161812, 32877,
    195448, 119793, 70891, 87806, 143758, 32124, 137489, 1975, 33613, 71037, 2208, 79530, 95849,
    118791, 112070, 105772, 73071, 41590, 87780, 219436, 146180, 116095, 116099, 189821, 213809,
    66654, 94906, 97130, 186546, 82825, 198158, 27656, 116159, 3543, 94959, 187603, 161938, 19187,
    10104, 106315, 151188, 213488, 163328, 219688, 116323, 191003, 64754, 71278, 196498, 88228,
    121022, 16080, 109535, 149195, 210654, 102722, 109541, 64850, 55186, 43143, 146503, 106522,
    116438, 116448, 175646, 88348, 168358, 104853, 185095, 88412, 112496, 116565, 67362, 204951,
    70162, 203319, 197368, 168626, 36863, 97165, 53872, 156344, 146749, 203809, 217636, 78033,
    107052, 93855, 4497, 83468, 118347, 99789, 185238, 175047, 93899, 184689, 123485, 4609,
    169664, 177663, 93952, 117072, 202584, 44012, 117130, 138551, 58276, 99947, 151828, 83623,
    60300, 182263, 213085, 104216, 185386, 4737, 44100, 37072, 104242, 88952, 74777, 88995, 74787,
    58379, 133352, 75426, 117407, 100392, 117436, 190347, 85615, 23231, 172907, 117459, 180740,
    12237, 147378, 117488, 117516, 100576, 95206, 113196, 115443, 113206, 117541, 104352, 104384,
    94531, 136530, 75754, 221496, 75855, 201726, 152440, 117594, 38097, 38115, 66826, 108150,
    203277, 201254, 196413, 45529, 199524, 118733, 152783, 111376, 79933, 117792, 152833, 117813,
    117859, 100917, 13217, 121565, 152890, 152898, 215156, 45773, 101028, 117964, 202785, 204782,
    110140, 49085, 29572, 209479, 45819, 16996, 118005, 103259, 104538, 195732]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat := [143592,140317,103271]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [5498]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5498]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [17186, 21530, 17125, 17082, 17433, 38761, 111232, 134744, 13820, 33781, 130521, 76506, 53198,
    49219, 94611, 46175, 5651, 55643, 21536, 18760, 76483, 300, 29853, 29729, 72031, 597, 21567,
    53226, 67586, 6855, 52825, 67800, 5724, 17465, 148477, 14011, 46772, 39821, 95260, 30804,
    94640, 161773, 51035, 46328, 177213, 80233, 13688, 200354, 14341, 22592, 148967, 208712,
    103286, 183463, 80273, 207104, 108928, 54534, 49500, 158363, 76673, 95221, 924, 103680, 72255,
    39491, 111252, 46726, 134862, 822, 134402, 49679, 35037, 62558, 6340, 81241, 78154, 13983,
    34387, 6028, 77887, 39144, 76757, 72314, 80697, 177291, 14727, 46959, 119183, 98222, 110665,
    92919, 154410, 98957, 53062, 61579, 54643, 14125, 62637, 14242, 6004, 72208, 49744, 14554,
    87379, 73110, 210969, 54856, 113949, 46938, 56488, 40223, 9492, 122910, 32923, 144453, 141549,
    81990, 103982, 98229, 141886, 20018, 35469, 112271, 30273, 2130, 95580, 157547, 143799,
    119184, 15353, 155623, 51480, 73526, 51939, 111845, 14903, 15932, 73055, 9612, 109051, 42048,
    36602, 154709, 85212, 27339, 73645, 3295, 2320, 17931, 8964, 41623, 24322, 96935, 23579,
    79135, 6657, 1618, 92581, 7526, 55544, 91680, 1693, 85860, 26191, 40131, 34822, 92453, 104758,
    81261, 121805, 105311, 178516, 86798, 94778, 52662, 40001, 145426, 91751, 79431, 95467, 92849,
    95745, 66344, 92867, 131725, 73733, 105900, 166583, 41198, 77094, 219761, 98753, 157524,
    81711, 26840, 66485, 101628, 119216, 15370, 41461, 90683, 101944, 55013, 47615, 101958, 82585,
    81535, 80734, 112122, 162299, 63821, 57271, 24802, 56968, 15974, 106045, 77158, 9465, 142142,
    121569, 91776, 206290, 125336, 185004, 106335, 151200, 169281, 124333, 222674, 158609, 211774,
    116487, 186140, 202078, 93539, 43292, 134616, 119390, 159985, 83310, 4088, 198942, 170877,
    190076, 93904, 161630, 107093, 203231, 50129, 109666, 112920, 152246, 80464, 94419, 107728,
    221981, 81083, 190363, 95178, 89467, 48912, 110003, 81590, 81094, 217585, 218779, 182808,
    152556, 117657, 108249, 184657, 77800, 179307, 220349, 108524, 100961, 71799, 201937, 157408,
    101158]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [5490]
private theorem eq5 : m4 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [5490]
private theorem eq6 : m4 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [25401, 13551, 5504, 49205, 32479, 5550, 5563, 19543, 46068, 76521, 130776, 33730, 92136, 6782,
    62987, 92208, 72111, 23823, 52467, 5590, 5795, 95242, 121223, 56020, 14274, 62694, 25906,
    19590, 92310, 86697, 54556, 101992, 22913, 76809, 27237, 73648, 25431, 17387, 49326, 6233,
    39281, 85761, 40073, 171967, 114129, 35222, 18153, 7135, 24583, 167968, 3204, 144513, 191972,
    47137, 73610, 57559, 21125, 165842, 64578, 158564, 219865, 183562, 132525, 208440, 147175,
    100373, 12323, 5356, 110272, 216369, 89995]
private theorem eq7 : m4 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [32479, 110173, 110463, 17337, 19543, 144, 5590, 76521, 25874, 67019, 139924, 103670, 92136,
    62987, 110159, 1594, 114815, 39281, 17482, 56020, 38882, 6233, 181607, 67615, 25431, 101329,
    5795, 46445, 97684, 17387, 111511, 19735, 62694, 25906, 22120, 5938, 86697, 101992, 149527,
    105269, 40073, 22913, 76809, 104006, 118185, 32185, 79578, 80056, 176872, 130939, 18866,
    62426, 34525, 55459, 5955, 50947, 167908, 85761, 87341, 191937, 109194, 26410, 68815, 154375,
    95729, 110826, 2613, 23064, 54974, 105931, 144513, 102441, 136593, 166594, 47137, 73610,
    90824, 57559, 69974, 204356, 83026, 183562, 10415, 208440, 44767, 110272, 216369, 140979,
    212129, 199924, 178036, 160897, 113610, 105125]
private theorem eq8 : m4 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [153138, 17125, 33781, 17337, 38761, 110463, 5651, 49219, 121223, 55643, 97311, 21567, 23727,
    101329, 94611, 46175, 72001, 103670, 92136, 86539, 51035, 181607, 46772, 97504, 139924, 67782,
    67587, 148477, 62396, 62558, 80233, 67019, 300, 95242, 25872, 103286, 59556, 822, 72118,
    104630, 76673, 931, 62426, 5955, 39248, 34103, 22592, 85761, 22120, 34117, 158363, 155421,
    46445, 17397, 54534, 103680, 85846, 38882, 49675, 35022, 5938, 97453, 81241, 97580, 150297,
    7298, 103982, 102441, 78154, 130939, 18866, 53089, 111511, 23573, 35037, 77887, 94745, 55544,
    115618, 176733, 26191, 118849, 141757, 57301, 32905, 197137, 92919, 104006, 15932, 136593,
    67342, 158066, 42048, 95221, 34709, 6820, 1128, 72208, 14554, 108982, 105269, 1376, 149885,
    104758, 98645, 109194, 148488, 81206, 26410, 102132, 105322, 178516, 9492, 119183, 154375,
    98229, 110665, 26840, 54974, 105931, 66485, 118185, 56521, 73526, 96085, 155062, 102461,
    98460, 162299, 118208, 18328, 36602, 73092, 32251, 176872, 85212, 27339, 73645, 32270, 2320,
    17931, 55459, 46785, 87289, 7526, 92592, 149527, 118159, 66163, 63293, 105631, 54834, 92453,
    166433, 135799, 30149, 7358, 103395, 86798, 105334, 7828, 18142, 72666, 67873, 95745, 110826,
    2613, 92867, 36017, 20018, 95580, 15847, 92765, 64157, 101628, 119216, 73493, 90683, 111845,
    114255, 15895, 150893, 118201, 105957, 15416, 98419, 98905, 103866, 57238, 137393, 9612,
    80734, 112122, 15965, 2250, 20989, 104742, 57271, 176081, 56968, 3295, 106037, 8964, 9465,
    174980, 199140, 106335, 215570, 222674, 158609, 3734, 215658, 103552, 122354, 104108, 184456,
    210359, 102741, 83026, 169430, 114972, 115020, 138342, 198948, 127602, 118396, 203231, 132990,
    118416, 160413, 169860, 28701, 100126, 213333, 178240, 107779, 109884, 208870, 152344, 176954,
    222851, 113151, 213133, 175994, 138834, 109968, 206146, 118621, 81590, 140979, 94587, 200390,
    71333, 117657, 217623, 215915, 118671, 210834, 52409, 117760, 154189, 164537, 77800, 166347,
    108496, 110582, 108524, 183309, 152955, 118762, 201937, 101158]
private theorem eq9 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 1, -4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [5490]
private theorem eq10 : m9 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5490]
private theorem eq11 : m9 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [17186, 32479, 17082, 111232, 17433, 110173, 13820, 134744, 53198, 76506, 261, 76483, 130521,
    72031, 6855, 14011, 148967, 67615, 67800, 53226, 86697, 208712, 144, 18760, 207104, 39187,
    17482, 78870, 39491, 13688, 5724, 1594, 14341, 97684, 56020, 30804, 6028, 76757, 183463,
    86280, 21536, 29729, 924, 6004, 39144, 80697, 71726, 34810, 122840, 90495, 46959, 15652,
    98223, 17856, 141886, 105900, 2130, 155623, 79578, 61579, 154709, 144215, 54643, 80273, 24322,
    17387, 46467, 14242, 134402, 13983, 137015, 92581, 104574, 82136, 98576, 98623, 76809, 113949,
    46872, 40575, 56488, 105311, 92410, 118870, 15091, 122910, 32923, 144453, 52662, 24307,
    141549, 145426, 81990, 73733, 98753, 105750, 15370, 55013, 73055, 73610, 77158, 41623, 204356,
    186140, 202078, 93539, 4088, 107078, 190076, 50129, 103468, 5295, 81083, 100640, 129261,
    45012, 110003, 216660, 216369, 81094, 214132, 182808, 178036, 152556, 108249, 173425, 105125]
private theorem eq12 : m9 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [33648, 17082, 97359, 25489, 61026, 97318, 61176, 76483, 18760, 6855, 90905, 78870, 67801,
    70766, 53226, 1594, 101492, 39042, 92358, 32484, 21536, 56020, 38903, 25823, 101413, 46203,
    924, 14229, 81646, 17385, 97647, 62637, 1022, 76757, 56104, 101673, 61422, 98623, 56488,
    57043, 114821, 15652, 98223, 51939, 60095, 47619, 57419, 61544, 32213, 69380, 61579, 73610,
    86280, 153377, 97684, 24322, 76862, 134402, 167908, 50473, 71726, 7235, 97941, 122840, 34850,
    137265, 53447, 24007, 92410, 15091, 141549, 171165, 30085, 15393, 101944, 153232, 79578,
    111878, 120024, 66602, 55081, 222354, 207675, 109519, 70135, 95956, 215031, 202078, 192587,
    93539, 196014, 157867, 11239, 103468, 129768, 112944, 164222, 103062, 104326, 181119, 109996,
    129261, 110003, 216369, 178036, 164393, 59200, 113529, 108249, 105125, 113658, 157372]
private theorem eq13 : m9 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [45996, 33648, 153138, 31502, 103670, 38761, 81631, 60437, 23727, 71879, 13848, 92136, 141144,
    31570, 76483, 46171, 97359, 38819, 17706, 46203, 97311, 61000, 39696, 23639, 94710, 46379,
    97504, 90905, 111503, 187383, 148337, 60869, 34117, 111440, 34103, 30835, 62396, 181607,
    113767, 137000, 92197, 39042, 53089, 111511, 97453, 95644, 76609, 101449, 139924, 54100,
    173969, 103763, 34745, 1027, 67587, 79026, 22120, 141188, 139265, 96735, 18957, 104630, 67019,
    39491, 46445, 96931, 49474, 155396, 39248, 17759, 62963, 137053, 97481, 111546, 56164, 78138,
    46294, 34527, 26078, 70726, 24370, 77887, 111558, 72094, 130939, 18831, 17464, 1128, 33595,
    23573, 35037, 6092, 155421, 5821, 46475, 34585, 39038, 56104, 1022, 96549, 78152, 34709,
    46538, 81646, 67782, 32845, 7286, 130263, 105631, 111734, 97987, 24397, 104783, 101753, 56655,
    35798, 40239, 53447, 24561, 26410, 35834, 171688, 154375, 111788, 162989, 137298, 56521,
    60095, 111584, 55024, 86280, 32270, 80534, 14985, 101673, 22684, 67823, 188919, 111616, 92592,
    52593, 103527, 128445, 57008, 102006, 73111, 165668, 115618, 35093, 166525, 102083, 215224,
    148488, 81206, 97718, 7031, 56271, 164740, 104799, 35158, 159394, 40994, 20196, 103395, 24007,
    92410, 149982, 101784, 105635, 30945, 81274, 98185, 70813, 20240, 92683, 77956, 78390, 182977,
    82091, 8478, 115932, 115791, 66408, 187428, 153288, 102352, 111845, 101945, 47619, 171133,
    102494, 32213, 57238, 87745, 109163, 111894, 41605, 103820, 2324, 54463, 97647, 1600, 55531,
    111904, 20497, 112153, 49536, 101706, 63143, 71726, 59874, 98562, 98623, 24555, 40170, 61432,
    105334, 32079, 105840, 35865, 145426, 72862, 112185, 147959, 82388, 78418, 112003, 111814,
    109220, 85937, 71631, 111834, 112062, 60072, 1989, 15393, 27268, 73544, 98905, 101968, 67342,
    98460, 111865, 140839, 112122, 111878, 2954, 57271, 41590, 87780, 21011, 30449, 73649, 106037,
    9465, 50473, 87289, 61785, 111696, 109194, 183129, 111977, 91732, 61910, 63496, 97011, 59797,
    112271, 134478, 98837, 73886, 15965, 48050, 176081, 55063, 22383, 174124, 42298, 42343, 57517,
    201400, 99416, 132274, 207675, 109501, 149195, 199169, 130322, 99596, 102720, 64850, 99619,
    116428, 169378, 183332, 112458, 67127, 61643, 103571, 123235, 191794, 70135, 57866, 112496,
    192587, 112521, 114356, 3908, 112541, 203149, 10505, 112576, 48393, 222324, 106793, 79601,
    48412, 155012, 141591, 115010, 202715, 203742, 112704, 102841, 117049, 102858, 112748, 187256,
    112755, 214918, 169730, 74513, 112793, 103468, 112832, 107215, 179723, 123553, 11314, 109699,
    37072, 100025, 112921, 94056, 104265, 112937, 112944, 80947, 160491, 91180, 218450, 183082,
    142770, 95082, 213764, 91124, 183388, 113002, 75005, 113034, 169963, 113050, 113075, 91142,
    155168, 196197, 203991, 133150, 91496, 139587, 162738, 44418, 212693, 144009, 138646, 212931,
    58612, 220023, 197726, 208849, 113094, 109889, 152353, 12237, 212563, 168765, 176954, 222851,
    113151, 113173, 37958, 173127, 113206, 140916, 100719, 75743, 206146, 129275, 113290, 201704,
    75855, 75875, 38099, 216093, 200390, 38188, 113368, 152476, 202625, 195006, 113404, 113414,
    89621, 76000, 180851, 202652, 108078, 38310, 113459, 113493, 113516, 198462, 71333, 59200,
    113529, 45321, 179213, 113583, 113593, 105113, 103619, 182872, 113610, 13217, 134037, 108524,
    49042, 100965, 218334, 29560, 59394, 113658, 113676, 113683, 183426, 101076, 186373, 134113,
    154916, 111202]
private theorem eq14c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -1, -2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat := [113722,216968,101168]
private theorem eq14c450 : m14c0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -1, -2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -1, -2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [5498]
private theorem eq15 : m14 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, -1, -4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [5498]
private theorem eq16 : m14 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, -3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [55402, 13540, 101329, 70717, 22301, 121223, 153179, 55435, 110463, 97318, 46151, 61026, 114679,
    33781, 18811, 55703, 300, 54254, 19420, 71939, 92358, 72047, 105232, 94689, 640, 38990, 61214,
    62793, 113752, 134312, 46650, 103286, 72001, 6884, 165794, 62558, 79088, 76862, 108910,
    101413, 103727, 18866, 38882, 49675, 177188, 166356, 65951, 76716, 66076, 113729, 170707,
    72377, 1241, 6820, 111438, 101492, 125767, 931, 55459, 49327, 5955, 104649, 150317, 39341,
    22744, 98607, 114746, 168349, 899, 78114, 97562, 62426, 34485, 23537, 95264, 148439, 176733,
    163044, 97740, 72762, 32905, 137111, 15652, 85040, 98201, 109072, 66298, 57070, 69327, 180132,
    60136, 2965, 53622, 150081, 18849, 17397, 55977, 134948, 94732, 42087, 124731, 105269, 111927,
    179465, 81685, 97962, 34850, 166433, 135799, 7358, 137265, 102132, 18142, 40684, 67873, 70891,
    70956, 147928, 140753, 95766, 105871, 149581, 50499, 97805, 98364, 102390, 105957, 30381,
    15416, 98419, 93139, 57419, 115728, 103866, 32548, 155726, 51501, 2929, 79053, 55081, 27534,
    5938, 46785, 14554, 108982, 135758, 67758, 105286, 40096, 54834, 104758, 98645, 96814, 161812,
    30149, 131361, 72538, 40631, 153883, 77248, 81966, 169032, 72666, 98229, 35272, 80010, 73232,
    155544, 78208, 150580, 141856, 110826, 57106, 2613, 36017, 20018, 155643, 92949, 200824,
    99163, 98332, 15895, 95849, 98347, 27502, 91772, 105772, 40879, 63757, 98912, 63761, 69380,
    3267, 141773, 124289, 22066, 104742, 22185, 51956, 176872, 27339, 73645, 71086, 17931, 215492,
    215658, 114896, 222354, 213857, 88275, 217099, 71783, 106522, 138140, 175646, 83026, 186141,
    83096, 97147, 114972, 204951, 70162, 203319, 21207, 106714, 10553, 106781, 188324, 112595,
    174220, 52093, 138342, 221859, 128797, 217636, 132990, 11307, 102940, 104975, 104216, 169860,
    115075, 105017, 95113, 144327, 155136, 115130, 114458, 201628, 115422, 107779, 164222, 152344,
    181119, 52285, 138834, 109996, 222943, 143192, 216369, 110016, 108019, 66824, 217623, 108496,
    110089, 197670, 115225, 59415, 108728, 157389, 101158]
private theorem eq17 : m14 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -1, -4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [5498]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, -1, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [5498]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, -3, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [20, 18706, 25442, 29744, 21567, 55643, 668, 61868, 78898, 25823, 70766, 131005, 59620, 78870,
    38946, 81719, 103680, 51035, 96842, 32484, 21536, 14229, 25222, 6855, 76673, 77930, 20054,
    97684, 49266, 56020, 87165, 6073, 22438, 5969, 18837, 137153, 115611, 114053, 1454, 57301,
    40973, 15091, 47015, 73493, 57205, 97817, 92987, 104019, 8910, 36602, 93038, 53646, 35672,
    2309, 39683, 17385, 822, 1055, 432, 96959, 1376, 63135, 47307, 61422, 32745, 32877, 55555,
    51314, 124673, 119183, 98165, 153307, 30085, 87822, 102461, 130274, 97849, 9621, 120024,
    87764, 68165, 122354, 184456, 99545, 102741, 10242, 169430, 202078, 196014, 128232, 146749,
    203809, 221768, 115360, 148200, 91080, 104242, 23231, 115433, 133583, 117459, 103062, 167467,
    104326, 175994, 95206, 115175, 206588, 202785, 59427, 104614, 143592]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -1, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [31242, 144119, 18706, 60692, 19517, 31065, 65880, 31324, 33702, 86114, 23521, 78898, 13629,
    159047, 20067, 25759, 25823, 46615, 59621, 38946, 22141, 60572, 61868, 101204, 836, 207634,
    61131, 70766, 111531, 33737, 19432, 81719, 122209, 14229, 17385, 62976, 5969, 49693, 97471,
    97817, 32484, 31676, 87165, 26085, 60556, 183064, 154647, 154306, 53117, 1454, 57301, 55555,
    98165, 144466, 41050, 78198, 87656, 114006, 153307, 69071, 69345, 104019, 39683, 97686, 31909,
    39099, 55451, 34570, 1114, 1055, 61138, 92505, 101993, 91639, 145799, 114053, 47307, 61422,
    77211, 32745, 97983, 186414, 56443, 98006, 1747, 14692, 26590, 31361, 103791, 77228, 26680,
    47015, 40001, 49840, 131710, 20679, 159012, 127431, 92987, 102511, 66574, 27505, 198042,
    196855, 43053, 169365, 99545, 204622, 102741, 183968, 10242, 110741, 128232, 179324, 115360,
    127848, 104956, 91080, 115392, 178241, 103062, 167467, 195470, 52721, 192396, 143592, 33509]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -3, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [31242, 17106, 13540, 18706, 19517, 22301, 60692, 31324, 65880, 101329, 13629, 86114, 55435,
    33702, 18811, 55703, 97318, 153179, 32484, 61868, 78898, 72001, 76521, 31676, 159047, 753,
    61026, 38946, 61215, 6573, 25823, 59621, 19432, 1576, 62793, 20067, 105232, 55993, 39857,
    62976, 31853, 113817, 92358, 31725, 134312, 65977, 33737, 177188, 25759, 46586, 122209, 62558,
    97471, 60572, 31909, 836, 50388, 111438, 170707, 101413, 61361, 18849, 87165, 101492, 110304,
    111531, 62871, 34635, 76862, 50374, 1055, 5959, 95264, 150317, 103286, 61237, 78114, 962,
    61138, 5969, 50955, 49693, 148439, 60556, 183064, 144982, 61974, 154306, 1455, 34850, 159474,
    66298, 149581, 114233, 101662, 104019, 34701, 39099, 34570, 6073, 26085, 134948, 114028,
    101993, 114053, 168846, 161803, 81685, 32745, 186414, 98607, 98006, 1747, 14692, 166433,
    79316, 135799, 17819, 115639, 63229, 35272, 35900, 41050, 78198, 120068, 41107, 158406,
    120100, 73276, 36000, 110826, 114006, 1975, 127431, 200824, 27502, 69345, 30381, 15416, 98419,
    114275, 180132, 57419, 103866, 98912, 102511, 32548, 8910, 155726, 124289, 60136, 77494,
    39683, 998, 23539, 49703, 19045, 68713, 145799, 114041, 68875, 179465, 105286, 98576, 97983,
    26590, 79290, 96814, 31361, 97740, 149892, 77001, 31760, 137111, 18142, 169032, 24478, 40299,
    49840, 135143, 105516, 70956, 47842, 115744, 155544, 140753, 20679, 150580, 73683, 91750,
    79430, 69173, 141856, 159012, 87656, 2607, 57106, 180304, 114220, 212991, 155643, 50499,
    92967, 99163, 49929, 103438, 91772, 114266, 40879, 63757, 63769, 66574, 36241, 3267, 40920,
    57294, 27505, 137447, 68165, 93156, 109403, 216423, 198042, 93257, 163204, 102659, 116372,
    207858, 204622, 71783, 10242, 222874, 212341, 57875, 123301, 114409, 174220, 114426, 128232,
    128797, 179324, 127848, 132990, 136772, 102940, 104216, 4741, 92090, 169940, 144327, 142813,
    114458, 201628, 211353, 37452, 145315, 86933, 37475, 143993, 122116, 157946, 178241, 103039,
    103062, 167467, 86461, 103493, 181167, 65078, 120564, 52721, 38297, 212785, 115206, 114549,
    192396, 220902, 101029, 59415, 108810, 33509]
private theorem eq22 : m14 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -3, -4) (1, 1, 0) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat := [5498]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, -5, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [5498]
private theorem eq24 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, -7, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [144119, 31065, 121223, 70717, 134998, 101204, 21918, 29853, 6890, 46650, 640, 54254, 19420,
    30803, 130727, 81719, 207634, 25687, 101285, 14229, 931, 72047, 153773, 46615, 61023, 33781,
    5803, 97686, 1241, 17385, 6063, 97562, 66076, 55459, 13966, 18938, 22141, 113948, 72538,
    144372, 102132, 26680, 68821, 51672, 57070, 147928, 153307, 105957, 19164, 899, 18866, 77180,
    62426, 49675, 5938, 72306, 432, 76716, 124731, 97962, 102071, 183753, 62437, 70891, 15260,
    95766, 105871, 121868, 207836, 36017, 20018, 27253, 92987, 87084, 41583, 2965, 168349, 137671,
    210924, 102741, 217099, 125124, 79625, 115360, 191036, 83623, 91080, 115392, 209339, 186970,
    107779, 198359, 156846, 165129]
private theorem eq25 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -5, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [5581, 17134, 60420, 32673, 144119, 25142, 50291, 134998, 13792, 29853, 31596, 19420, 13683,
    33974, 30803, 77908, 19591, 85831, 19403, 21918, 5803, 165794, 110463, 101530, 14229, 72110,
    13966, 18938, 22141, 120830, 175544, 113948, 26680, 68821, 114849, 96100, 61023, 97686, 35023,
    153773, 101285, 76716, 97909, 26158, 102063, 131326, 147992, 144372, 27031, 56720, 15260,
    146004, 27253, 47093, 92987, 214593, 181775, 185054, 207192, 102741, 125124, 187203, 162345,
    186970, 205028, 222163, 58634, 165101, 198359, 186329, 165129]
private theorem eq26 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -7, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [54029, 134141, 94611, 89, 22551, 13848, 46151, 55643, 94629, 76483, 25442, 21567, 5795, 21536,
    13820, 300, 157469, 33960, 86114, 76506, 33903, 97684, 924, 78124, 55443, 77180, 111511, 820,
    22438, 34525, 91315, 38971, 1594, 50947, 72314, 101285, 30833, 181607, 55459, 13983, 97443,
    65933, 24193, 24322, 14527, 33235, 110472, 49266, 56020, 76848, 97365, 14341, 95640, 6855,
    421, 104651, 95221, 38882, 5895, 14319, 25652, 80507, 6221, 195207, 25687, 17482, 26030,
    67615, 111252, 76757, 95242, 103680, 103657, 22744, 70766, 95260, 158363, 78136, 994, 25914,
    137015, 24378, 95660, 166356, 49410, 94640, 87255, 78870, 34381, 46772, 85761, 668, 183463,
    134402, 101262, 23608, 137070, 26001, 87172, 6500, 95449, 59620, 78154, 17387, 46467, 597,
    105193, 18866, 144989, 40027, 191934, 105263, 110776, 105286, 174802, 77248, 56343, 94745,
    92505, 155466, 1376, 7235, 105430, 105610, 49559, 98633, 92453, 122840, 76809, 166525, 79270,
    166433, 90495, 135799, 30149, 26410, 22477, 119793, 36343, 86798, 114129, 105334, 159387,
    101784, 77264, 51342, 105375, 77036, 105465, 119183, 26665, 32943, 47015, 98223, 105478,
    24307, 137149, 105382, 155483, 40001, 154375, 71837, 7526, 130542, 105269, 63135, 125662,
    7605, 98576, 108925, 34822, 118849, 1454, 149111, 1466, 1766, 35734, 96814, 105449, 124964,
    56468, 56488, 105311, 7430, 105322, 178516, 145426, 105503, 103982, 95729, 95467, 105526,
    105750, 105536, 92919, 171165, 103541, 98831, 105555, 51939, 15416, 118212, 130296, 105593,
    20436, 55544, 15017, 96890, 141742, 32905, 105635, 128422, 77066, 147845, 20638, 69132, 80010,
    78409, 131825, 91679, 81305, 145396, 95745, 165384, 105900, 166583, 150769, 54783, 9587,
    99038, 73345, 63537, 36533, 161201, 106009, 32722, 33613, 17894, 51459, 157524, 8133, 134973,
    78932, 104006, 141215, 144513, 73487, 51480, 73493, 51905, 200824, 114238, 102390, 101944,
    97817, 91697, 63743, 150690, 57238, 193426, 9408, 162299, 30879, 169101, 86280, 106045, 78485,
    54463, 8964, 145969, 1415, 105840, 49841, 105516, 78390, 36395, 68910, 78208, 95766, 105871,
    60720, 105882, 79363, 114201, 2668, 31096, 103993, 109304, 85155, 130008, 63985, 105973,
    105696, 186674, 95334, 85062, 135589, 105741, 118185, 92949, 79530, 49929, 98862, 105772,
    136593, 79578, 2926, 80734, 18328, 20989, 51956, 41590, 73610, 105802, 27339, 73645, 77510,
    77530, 72618, 90089, 105654, 66221, 165405, 35556, 207761, 87132, 77443, 98332, 30085, 27502,
    73071, 52582, 87780, 93174, 150932, 209504, 106063, 87873, 106117, 149652, 214593, 157590,
    163227, 201400, 204520, 106159, 97112, 27541, 210258, 94906, 223202, 91776, 57613, 3388,
    82825, 93289, 82862, 21851, 125336, 106218, 132109, 9889, 174451, 192456, 106262, 132179,
    174609, 129633, 219440, 193549, 10104, 192465, 211885, 151188, 27869, 106335, 99354, 93369,
    3685, 187655, 219017, 204351, 204356, 158609, 211774, 210639, 88228, 57752, 186269, 122354,
    211185, 112422, 211803, 184456, 149195, 210654, 104112, 163444, 106448, 106470, 106505,
    116438, 88338, 195983, 91872, 193581, 215031, 106633, 183562, 93510, 106650, 110235, 203963,
    10430, 171762, 106668, 3881, 193668, 106681, 106698, 85999, 128232, 165768, 151612, 203809,
    119097, 214782, 138389, 219887, 16320, 157817, 192023, 179642, 156373, 86513, 179672, 132744,
    128845, 116869, 219221, 28389, 205760, 107052, 93841, 107078, 198948, 83468, 109639, 210692,
    175060]
private theorem eq27c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 1, -2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [28456, 184125, 116997, 161630, 156434, 107093, 210750, 107107, 103588, 112774, 148200, 107132,
    103476, 132990, 148225, 177713, 107177, 80613, 83651, 213085, 83693, 99993, 4737, 54349,
    112920, 107248, 100083, 74777, 160471, 156594, 96178, 107301, 172697, 161993, 121906, 187131,
    142910, 107381, 107395, 167348, 107423, 133106, 152103, 107430, 222265, 148251, 162738,
    220135, 107456, 107539, 167398, 212931, 107567, 143022, 5006, 92025, 107609, 200782, 135931,
    92283, 107621, 31186, 58748, 100293, 16546, 181543, 84142, 81407, 133416, 107686, 107722,
    16590, 107772, 162056, 44767, 194920, 81083, 78660, 165198, 107779, 215742, 100460, 107811,
    94464, 104326, 148278, 29079, 107881, 107891, 96120, 175994, 129261, 130209, 192859, 104352,
    107942, 100719, 29194, 107964, 81590, 140960, 75855, 201726, 140993, 75875, 208945, 29208,
    107973, 107990, 79830, 113370, 202625, 65078, 138948, 108019, 147504, 108058, 133783, 212785,
    48993, 108086, 111106, 70311, 66826, 108150, 164393, 108202, 182824, 108211, 84557, 108249,
    108256, 133943, 152783, 77790, 108419, 108441, 199543, 162827, 77800, 111384, 108473, 201864,
    108489, 108496, 121565, 108524, 221892, 105125, 120766, 108531, 209030, 201164, 108563,
    108588, 181569, 108597, 104502, 201204, 108652, 108659, 45819, 108696, 105148, 50267, 89931,
    108764, 204794, 67556]
private theorem eq27c450 : m27c0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 1, -2) (1, 1,
  0) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 1, -2) (1, 1, 0)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [32, 17082, 17125, 13551, 55382, 55402, 13688, 5651, 92208, 33781, 92136, 33730, 25431, 46175,
    55699, 71939, 78898, 76521, 59604, 274, 110608, 49219, 234, 29819, 5590, 71879, 183762, 38737,
    53198, 5706, 38761, 17433, 61000, 77930, 71964, 110175, 81627, 18760, 46185, 23521, 19541,
    19461, 49250, 24163, 119483, 72111, 1208, 85968, 148948, 50837, 108928, 33217, 25874, 65951,
    17494, 150317, 72337, 39486, 878, 207104, 529, 33975, 208712, 80697, 46294, 14274, 38990,
    62987, 23579, 110183, 6233, 62684, 72031, 96531, 1241, 49679, 30804, 1577, 62694, 39038,
    14011, 155444, 111531, 18957, 76673, 1027, 94689, 46650, 177213, 6657, 1142, 79989, 5764,
    66076, 53226, 6028, 30888, 81231, 131005, 17765, 96704, 81241, 20052, 54643, 150081, 25899,
    14121, 19733, 14242, 23537, 67586, 34548, 6899, 39281, 6481, 91578, 101992, 104574, 149527,
    143706, 171967, 76972, 14727, 72487, 150523, 32923, 52662, 18153, 80273, 34460, 35037, 155035,
    1618, 42087, 124731, 1673, 87341, 54132, 66122, 85860, 40492, 98562, 97962, 76905, 17790,
    104760, 14703, 40973, 52611, 159394, 41038, 128455, 72585, 72799, 66136, 122910, 15143,
    141549, 24583, 81990, 78375, 143758, 110826, 164865, 73372, 51408, 161163, 47941, 157547,
    92246, 41928, 15353, 154410, 73055, 36225, 15964, 80056, 21693, 90824, 77158, 72092, 62637,
    96935, 17465, 55977, 94732, 47198, 92533, 63143, 105631, 176723, 155590, 55555, 40239, 72425,
    149982, 46959, 40260, 35907, 36380, 77334, 109228, 79431, 159515, 93067, 140106, 73733, 20026,
    115952, 112271, 81338, 9227, 15792, 73744, 115827, 82556, 64004, 141890, 41228, 27480, 118896,
    98753, 77108, 26840, 143799, 95344, 137227, 32185, 53622, 183528, 144215, 15974, 63833,
    103820, 8206, 68164, 35674, 9465, 149622, 109367, 110873, 174114, 57559, 121569, 97130,
    127468, 172035, 119307, 99255, 219948, 88179, 206312, 124333, 69974, 222674, 116487, 151338,
    10415, 114972, 219476, 163623, 4088, 77590, 198928, 99773, 205645, 74422, 109699, 75045,
    109756, 75072, 91142, 110986, 214013, 140198, 80080, 140545, 89301, 187069, 12323, 95206,
    100640, 45012, 110272, 216660, 216369, 81094, 100763, 223083, 212775, 193896, 113425, 59123,
    199924, 111132, 135566, 182808, 152556, 160897, 192891, 184657, 111184, 30653, 195573, 117990,
    76309, 198813, 29572, 209479, 16996, 101091, 111209, 101158]
private theorem eq28 : m27 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [20, 45992, 25401, 5550, 32516, 54187, 46068, 111232, 5504, 55436, 17206, 52498, 130776, 145763,
    19523, 114679, 6761, 52825, 49500, 62558, 6340, 39391, 34387, 46328, 77887, 39187, 110201,
    25805, 19665, 47137, 93038, 52467, 22301, 899, 134862, 145335, 6004, 95264, 46501, 39821,
    72330, 631, 51552, 135758, 56603, 40575, 81982, 162075, 91751, 87806, 92849, 47491, 78023,
    93116, 27237, 63796, 42048, 9782, 21125, 42723, 106315, 104177, 100384, 45529, 76377, 143592,
    118065]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20, 45992, 25401, 111232, 17337, 110159, 114679, 19420, 404, 52825, 62558, 49500, 6761, 103670,
    931, 61214, 110201, 62396, 6340, 109326, 22301, 34386, 46328, 46501, 157454, 93038, 899,
    51035, 134862, 97566, 947, 79135, 80534, 95264, 113729, 640, 112153, 135758, 128445, 56603,
    40575, 30932, 81982, 115669, 87806, 92849, 47491, 105931, 93116, 27237, 42048, 79053, 106315,
    3717, 83026, 104853, 208440, 104166, 99947, 100384, 221981, 38115, 45529, 157191, 104538,
    143592]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20, 45992, 25401, 144119, 5550, 32516, 55676, 5504, 130776, 17206, 52498, 54187, 136482,
    111232, 145763, 55436, 114679, 21574, 18749, 6761, 49500, 6745, 39170, 6340, 39391, 103670,
    53091, 21970, 34387, 46328, 110201, 63796, 52467, 145335, 34738, 72129, 130548, 46501, 25805,
    39821, 157454, 161122, 163044, 77023, 162075, 8534, 27237, 98316, 42048, 42723, 104177, 25382,
    29587, 76377, 143592, 118065]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 7, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [5550, 19403, 25161, 111232, 25462, 46097, 136482, 18749, 5637, 130776, 17337, 6745, 6709,
    62558, 108860, 70717, 81820, 34386, 39170, 25248, 6454, 22301, 31257, 6761, 165794, 121725,
    110201, 52825, 6476, 110336, 39391, 2355, 30932, 140753, 109326, 181656, 103670, 947, 25705,
    72129, 72330, 104626, 157454, 77313, 8534, 145966, 50898, 14229, 113842, 76867, 23564, 130548,
    112153, 135253, 97909, 32745, 1743, 163044, 161812, 137265, 20176, 67873, 59944, 8380, 162075,
    41828, 32661, 53518, 27237, 98316, 9834, 110377, 158111, 3717, 127602, 74378, 104166, 104177,
    58459, 100384, 212155, 190417, 139804, 171653, 76377, 143592]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 5, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [17086, 18681, 55382, 55402, 25161, 19403, 92136, 145739, 22301, 33781, 19420, 29744, 23521,
    38761, 25489, 77930, 46175, 18760, 78898, 55699, 274, 234, 18723, 84985, 70717, 183762, 72001,
    103670, 17337, 49250, 5706, 61000, 59556, 1208, 101441, 947, 49474, 85968, 103727, 108883,
    97580, 103286, 108928, 114815, 72047, 62684, 165794, 150317, 62558, 878, 931, 23537, 34548,
    60487, 23579, 30888, 65951, 25823, 97481, 796, 76716, 54254, 103763, 54563, 103645, 183422,
    46650, 154492, 108860, 29819, 71986, 135021, 84969, 38990, 39038, 148439, 81231, 96531, 1142,
    39486, 67019, 899, 14229, 51195, 38903, 49679, 5938, 6481, 25979, 131005, 94689, 157454,
    76867, 61214, 35037, 81241, 76673, 154647, 104574, 33264, 1241, 6454, 18957, 104626, 149527,
    47307, 46824, 52611, 54643, 150081, 25899, 62426, 22684, 112153, 71726, 82136, 63293, 1710,
    85860, 97941, 32745, 97962, 57301, 104758, 98645, 104783, 55555, 57043, 166574, 30932, 78375,
    77313, 140753, 26840, 96373, 119216, 97801, 87822, 93139, 120024, 87165, 34485, 55977, 70726,
    640, 46785, 94732, 14554, 108982, 124731, 81685, 18966, 105631, 54834, 98623, 46845, 215224,
    161812, 20169, 137265, 102132, 92410, 46989, 81982, 141549, 67873, 52860, 81293, 57070,
    109100, 82388, 110826, 115952, 112271, 32661, 189751, 159552, 109312, 54974, 66485, 95344,
    64157, 118791, 73544, 14903, 15932, 8910, 104742, 109043, 2965, 92533, 171943, 98572, 78336,
    207584, 30945, 35852, 72666, 98229, 41662, 36380, 109008, 140781, 91732, 79431, 93065, 51391,
    92867, 20018, 1989, 166626, 81338, 41828, 64004, 54267, 27480, 2784, 24500, 219761, 95580,
    98752, 77108, 105931, 27237, 154410, 109125, 2208, 40859, 130274, 111865, 63761, 137393,
    97849, 158066, 124289, 136116, 36602, 53622, 87764, 168349, 103812, 35674, 109367, 109388,
    174114, 42343, 196873, 121569, 97130, 206290, 82894, 184936, 142238, 175811, 116197, 158111,
    109477, 200038, 99445, 222354, 104108, 43038, 109535, 210359, 99545, 106443, 194478, 102741,
    109541, 64850, 106522, 132423, 83026, 10312, 151338, 114972, 116682, 169533, 217636, 43706,
    127602, 118347, 104166, 16372, 197448, 117049, 118383, 103468, 109695, 99900, 11307, 102940,
    99947, 109699, 37072, 169860, 181528, 144327, 155136, 215774, 109801, 110986, 109827, 120530,
    5323, 180724, 23231, 117459, 103062, 221043, 109939, 147378, 156856, 212757, 181119, 189301,
    95206, 143192, 89530, 110003, 216369, 58964, 110016, 70222, 195644, 149088, 192891, 103619,
    113610, 13217, 175388, 110089, 100965, 45773, 25093, 153021, 110140, 49085, 29572, 101091,
    134104, 168960, 104538, 201937, 79968, 143592, 119035, 101158]
private theorem eq33 : m27 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [32, 20, 45992, 17125, 76521, 110463, 38737, 49219, 5651, 25431, 110175, 101329, 404, 5590,
    52825, 72031, 24163, 110608, 1577, 148948, 111531, 86539, 25874, 114679, 19541, 6761, 6233,
    39281, 14011, 62396, 91578, 208712, 81631, 71879, 97311, 14242, 62987, 5955, 46501, 72255,
    110665, 13688, 71964, 207104, 62694, 6028, 95264, 80697, 72585, 144453, 92246, 80056, 93038,
    130939, 97566, 34460, 96935, 19733, 66076, 1027, 79135, 101992, 111616, 92592, 135758, 63143,
    66122, 115618, 26191, 72425, 46959, 115638, 32923, 52662, 81990, 115669, 180315, 41198, 36048,
    73055, 42048, 61579, 79053, 32251, 144215, 8206, 68164, 90824, 77158, 57559, 146180, 159108,
    69974, 222674, 71278, 116487, 104853, 214428, 10415, 142377, 53872, 4088, 83708, 74787,
    111025, 12323, 100640, 45012, 110272, 16732, 216660, 140979, 212129, 81094, 100763, 38115,
    199924, 182808, 71333, 152556, 108185, 215915, 209479]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [17125, 153138, 61868, 29729, 38737, 110463, 33929, 101329, 17706, 61068, 61026, 97318, 81669,
    97311, 17441, 38819, 39696, 404, 87002, 13916, 114679, 46445, 66076, 67675, 95264, 148948,
    111531, 31257, 86539, 33997, 101413, 90905, 139924, 81627, 59604, 34460, 187383, 6761, 92347,
    14011, 62396, 101492, 18837, 72377, 2929, 97359, 71964, 130939, 96931, 97679, 23564, 5955,
    39243, 34103, 46501, 119483, 91578, 110336, 72585, 15652, 39683, 97647, 1022, 1027, 67782,
    67587, 77887, 81719, 188919, 115618, 34850, 149982, 77334, 92246, 15895, 98364, 101646, 32213,
    69380, 111878, 109163, 93038, 71939, 5764, 34709, 25584, 97562, 26078, 25222, 6092, 80534,
    30824, 135758, 115611, 47735, 63143, 102006, 97909, 179457, 92374, 110218, 154680, 148488,
    81206, 140372, 164740, 56655, 40239, 53447, 103395, 32059, 31760, 18142, 26680, 20240, 112187,
    153288, 2054, 87563, 110487, 47539, 153307, 92987, 57419, 67342, 98460, 79053, 32251, 68165,
    198042, 174980, 158804, 71278, 109501, 70135, 116499, 104853, 10415, 142377, 53872, 11197,
    11239, 88906, 172625, 91080, 104265, 74787, 58425, 18537, 133583, 109889, 152344, 206146,
    201704, 104447, 212129, 121458, 164285, 71333, 59200, 45643, 117859, 110582, 218334, 209479,
    110597, 118762]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [32, 134820, 17125, 18710, 5637, 5651, 97311, 46185, 109, 71879, 25431, 13916, 5590, 25462,
    52467, 218, 24163, 29723, 46097, 25248, 111531, 33730, 31257, 19461, 59604, 39170, 148948,
    208712, 97318, 33997, 144839, 119483, 101308, 118846, 81627, 19541, 1022, 110191, 14011,
    91578, 38737, 13688, 71964, 14242, 72111, 62694, 25705, 6761, 130548, 121725, 80697, 81820,
    23564, 6028, 6233, 6476, 39879, 7214, 46852, 72406, 32923, 15141, 50898, 39683, 46294, 14274,
    19733, 62987, 67763, 81719, 155035, 154542, 134948, 72337, 101992, 87341, 2355, 135253, 97909,
    76905, 14703, 72442, 76972, 150523, 149982, 51314, 31870, 66136, 52662, 68801, 26680, 59944,
    82176, 141243, 162075, 180315, 36048, 145966, 85168, 32185, 149622, 198042, 118806, 96479,
    110377, 159869, 159108, 124333, 222674, 104177, 138624, 75045, 89297, 199924, 190417, 182808]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 3, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [32, 134820, 18710, 97311, 109, 71875, 13916, 24163, 46097, 52467, 25462, 29723, 118846, 218,
    25248, 101329, 31257, 39170, 39321, 19541, 130548, 33997, 144839, 155444, 81627, 97318, 59604,
    1022, 95264, 6761, 23775, 80697, 59586, 130939, 187383, 110191, 25705, 6233, 39310, 96060,
    101308, 50898, 62987, 121725, 6476, 39879, 6028, 30824, 110201, 72337, 145854, 7214, 131149,
    102069, 34850, 72406, 51314, 31870, 62171, 36048, 137207, 20052, 81820, 30102, 81632, 19733,
    23564, 5955, 67763, 6092, 134948, 154946, 30742, 101992, 135217, 2355, 135253, 97909, 76787,
    110218, 98607, 76905, 1846, 22353, 68801, 98165, 98185, 59944, 15260, 141243, 109027, 8380,
    131710, 148052, 1872, 9148, 47491, 98316, 71097, 198042, 194365, 118806, 110377, 159108, 3669,
    196483, 172498, 104177, 201628, 145315, 118537, 200789, 199924, 191619, 190417, 182806]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 1, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [32, 134820, 17082, 136482, 25161, 5504, 17125, 13551, 5550, 55384, 18710, 52467, 19541, 49287,
    13688, 5590, 72001, 5637, 33787, 21574, 71939, 25472, 71964, 46185, 5706, 18760, 70717, 81627,
    118846, 49250, 55676, 33730, 25462, 46097, 115513, 24163, 72111, 150077, 130548, 38737,
    103670, 31257, 62694, 5772, 113842, 6761, 145763, 121725, 14011, 119483, 209817, 46294, 1241,
    14284, 38990, 22001, 25922, 76716, 14229, 6745, 23564, 25248, 65951, 6481, 101308, 72282,
    80697, 157454, 72337, 1027, 148948, 111531, 773, 25431, 50836, 81820, 947, 145335, 76867,
    39170, 6454, 6476, 110336, 53091, 19733, 34738, 49679, 62987, 23579, 110191, 24272, 72330,
    2355, 135253, 66122, 178443, 72406, 77023, 8380, 140753, 154702, 145966, 50898, 20052, 80273,
    150081, 878, 72092, 21970, 17465, 6028, 110201, 177213, 104574, 54132, 63143, 61981, 72518,
    2432, 40973, 72442, 72630, 24579, 162075, 180315, 32661, 73372, 73744, 71986, 54643, 87165,
    62637, 147784, 72208, 60883, 1618, 97909, 85860, 76905, 1745, 161730, 17790, 104760, 14703,
    161122, 72716, 104783, 76972, 72425, 72799, 15663, 52662, 15141, 153934, 81990, 15715, 59944,
    35329, 78373, 82176, 72904, 9539, 20311, 93067, 51391, 20026, 115952, 36094, 2054, 15792,
    164865, 41812, 155799, 92733, 78023, 143799, 73440, 73466, 15353, 137227, 115913, 149622,
    9834, 222775, 199113, 163275, 223069, 198158, 159869, 169272, 136056, 124333, 222788, 110935,
    77590, 198928, 93862, 190097, 74422, 74933, 94149, 58459, 75045, 75145, 201671, 133173, 28824,
    133199, 168749, 11885, 23854, 75369, 215086, 89301, 217271, 220289, 190417, 207776, 192891,
    188037]
private theorem eq38 : m27 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [55402, 25401, 32516, 5651, 54187, 53198, 17206, 49219, 121745, 29819, 274, 14054, 92136, 52498,
    46175, 96531, 38761, 141057, 67586, 1208, 62684, 46142, 329, 30804, 1577, 46328, 35037, 529,
    150317, 208712, 90655, 111960, 14121, 96704, 81241, 30014, 92677, 35907, 8534, 8560, 55582,
    110873, 174114, 219476, 220405, 84726, 200309]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, 7, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [18681, 55402, 19403, 13916, 32516, 53198, 17206, 46142, 33997, 96531, 29723, 17337, 62684,
    38761, 97318, 92136, 78898, 81231, 6553, 46175, 234, 274, 14242, 1208, 35037, 165794, 150317,
    796, 108860, 208712, 96704, 81241, 18078, 7214, 161812, 30932, 92677, 95538, 15260, 77313,
    5144, 75981, 187990]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, 5, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [18681, 13568, 19403, 13916, 52498, 54187, 53198, 17206, 32516, 46142, 121745, 29723, 46175,
    38824, 141057, 14054, 30804, 120912, 97318, 17337, 274, 329, 34573, 14242, 67586, 46328, 1208,
    177189, 24292, 183059, 108860, 90655, 76947, 111960, 8534, 8560, 161, 34646, 6819, 23591,
    24515, 189693, 208712, 96706, 39486, 18064, 30014, 92677, 202141, 15260, 92867, 55582, 109344,
    28878]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, 7, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [18681, 19403, 13916, 59586, 38824, 46142, 46171, 121745, 33997, 29723, 120912, 6677, 796,
    150238, 76947, 97318, 161, 17337, 14054, 144839, 6553, 108860, 18064, 90655, 15260, 36040,
    68500, 30102, 15534, 34087, 7507, 7214, 1529, 30932, 30014, 92683, 8393, 77313, 73707, 41896,
    109312, 40829, 51876, 109344, 159924, 179326, 115379, 208607, 5144, 187990]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, 5, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [32, 134820, 18681, 25161, 17086, 18710, 19403, 52467, 109, 59586, 72001, 71875, 70717, 97309,
    19541, 29723, 81627, 25462, 29744, 13916, 17337, 118846, 24163, 218, 5706, 25489, 46097,
    130548, 25248, 23775, 97318, 33997, 103670, 50898, 31257, 114815, 144839, 108928, 6761,
    135085, 6233, 165794, 1022, 30824, 6106, 97580, 78898, 39170, 121725, 94678, 17649, 150077,
    110191, 25705, 39310, 49474, 23564, 14496, 46408, 110201, 6476, 6677, 175555, 76716, 81719,
    134948, 154946, 6454, 157454, 72337, 108860, 878, 14274, 38903, 38990, 62987, 101308, 84969,
    81820, 30102, 113842, 72092, 947, 19733, 207104, 6028, 30742, 155444, 796, 71933, 81632,
    18849, 5969, 72208, 30888, 110336, 104574, 135253, 111696, 7393, 72406, 8380, 162075, 148052,
    73707, 93065, 36040, 71986, 39683, 20052, 14229, 33264, 931, 76867, 25222, 67763, 155035,
    46785, 39879, 1347, 49540, 54132, 7214, 2355, 61981, 47307, 7558, 102030, 35095, 46824, 32745,
    102093, 2432, 1745, 46852, 76972, 1846, 32894, 1867, 92410, 68767, 22353, 31870, 124673,
    66136, 141549, 24476, 15260, 109100, 8448, 121868, 1872, 20311, 20026, 60072, 1991, 32661,
    54974, 105931, 54643, 87165, 97562, 101992, 145854, 124731, 135217, 97909, 76787, 192187,
    78277, 150450, 76905, 14703, 109194, 72716, 155590, 1529, 51314, 181697, 68801, 70891, 92683,
    81293, 59944, 62171, 78375, 57070, 141243, 77313, 140753, 41107, 110357, 9148, 115952, 36048,
    8072, 2821, 98752, 9300, 3182, 157547, 96373, 85168, 32185, 98316, 109344, 71097, 198042,
    116022, 15993, 114292, 211779, 194365, 118806, 97130, 214276, 222775, 190551, 48205, 110377,
    3464, 209115, 159910, 126332, 158111, 3669, 211044, 196483, 83255, 156295, 148157, 28207,
    43706, 77590, 172498, 127602, 190097, 104177, 75020, 138624, 196983, 145315, 109801, 167360,
    90402, 149038, 75143, 146989, 138646, 149054, 133173, 154508, 133199, 168749, 23854, 5144,
    94395, 123744, 140883, 180057, 18468, 118537, 205044, 222997, 206165, 173257, 195644, 222737,
    187990, 199924, 191619, 190417, 182806]
private theorem eq43 : m27 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 1, -4) (1, 1, 0) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [55402, 13551, 17125, 55382, 136482, 46185, 234, 33787, 46175, 80697, 5637, 13688, 49250, 46294,
    33730, 25431, 59604, 149277, 209817, 38737, 25472, 1027, 62694, 148948, 65951, 5590, 59556,
    21970, 72111, 23579, 1208, 35037, 6481, 154492, 18760, 50836, 150081, 34738, 46650, 81241,
    92533, 87341, 85860, 32923, 110826, 145966, 92136, 5772, 1241, 6745, 49679, 81231, 14011,
    178443, 72518, 17790, 104760, 52662, 82176, 150398, 79431, 154702, 164865, 41812, 41828,
    155799, 149622, 137981, 222674, 179326, 74933, 75369, 217271, 59123]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, 3, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [55402, 234, 33787, 19420, 46171, 5637, 55699, 34087, 60457, 492, 62813, 534, 65951, 149277,
    21595, 59556, 23579, 72328, 92136, 141669, 61304, 6745, 103763, 23539, 62694, 46650, 18760,
    810, 6049, 30803, 5938, 150317, 81241, 85860, 32917, 110847, 110826, 137207, 80204, 49675,
    34465, 49693, 39321, 14554, 92533, 131149, 63293, 32838, 81685, 97962, 98607, 102069, 104758,
    162495, 14732, 169032, 99007, 98229, 176110, 82176, 67961, 109008, 131710, 168849, 79431,
    22343, 164865, 148730, 145966, 31124, 40829, 146102, 221935, 206290, 137981, 179326, 16372,
    151979, 144327, 201628, 75369, 180724, 110063, 12628, 59123]
private theorem eq45 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, 1, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [13551, 55382, 5550, 46260, 136482, 161, 21574, 33787, 5637, 18760, 46296, 62694, 72165, 49250,
    34087, 31626, 22001, 149277, 25472, 33730, 21970, 1027, 120912, 31651, 492, 6481, 209817,
    25431, 313, 141669, 103763, 72111, 62813, 115513, 65951, 154492, 773, 50836, 62408, 6745,
    34738, 15534, 6870, 14011, 72328, 7505, 85860, 8265, 1801, 67961, 5772, 853, 61304, 49675,
    147784, 24272, 150238, 6553, 87341, 72518, 17790, 104760, 113948, 7805, 15663, 52662, 72828,
    82176, 150398, 91345, 87528, 168849, 155799, 145966, 31124, 40829, 71037, 149622, 62277,
    78534, 179326, 74422, 74933, 75045, 201671, 4960, 4988, 75369, 217271]
private theorem eq46 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, 3, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [13551, 198, 161, 134996, 31626, 5637, 46296, 39563, 31651, 62694, 21652, 534, 120912, 492,
    149277, 33730, 22024, 34738, 62813, 72328, 31853, 245, 141669, 810, 773, 62889, 313, 50836,
    853, 62408, 6745, 6049, 31048, 30803, 880, 191322, 8265, 1801, 1509, 1552, 7805, 32917, 32773,
    168849, 2531, 3082, 110818, 137207, 19457, 61304, 153211, 147784, 5938, 49693, 751, 7505,
    14554, 145785, 87341, 97962, 102069, 113948, 102144, 150523, 169032, 99007, 98229, 82176,
    67961, 109008, 131710, 9046, 87528, 118893, 41198, 145966, 31124, 40829, 149622, 146102, 3491,
    149754, 78534, 179326, 148163, 144327, 21305, 75045, 58501, 4960, 4988, 24956, 217279, 48967,
    25013, 153659, 200107]
private theorem eq47 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, 1, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [25161, 18681, 79, 109, 18811, 97311, 94629, 97318, 13848, 97359, 78898, 61026, 65880, 5803,
    32484, 72001, 31257, 13916, 76506, 86114, 71986, 78152, 17385, 87165, 97562, 76848, 1022,
    77180, 46475, 34525, 76867, 67675, 50955, 81719, 72306, 97365, 72047, 39281, 5938, 61138,
    33577, 97381, 104651, 39683, 96060, 92347, 101351, 14229, 97647, 820, 97443, 25823, 171665,
    97436, 122209, 30833, 18849, 931, 97679, 114815, 14319, 207634, 195207, 60457, 108883, 125296,
    6454, 110304, 46615, 5969, 165794, 103645, 101492, 170707, 97481, 97580, 39857, 78870, 96931,
    49474, 18930, 1114, 30824, 39248, 115482, 70766, 31853, 6726, 33264, 105232, 61176, 97471,
    76716, 1055, 534, 137000, 24182, 14405, 110336, 97616, 796, 67801, 97686, 78114, 55451, 753,
    128365, 62426, 97706, 63293, 1478, 193407, 91623, 177280, 1509, 86798, 46785, 14554, 154647,
    124731, 49540, 97909, 67758, 111696, 191322, 105286, 98572, 1427, 19073, 18966, 35095, 46824,
    98576, 97962, 98623, 1454, 27006, 56443, 97987, 98633, 125950, 111758, 102093, 34850, 1764,
    163044, 46872, 98038, 111938, 137265, 51314, 32059, 98127, 20219, 169032, 98165, 26680, 98185,
    137149, 127790, 98229, 7526, 111904, 91613, 145799, 7214, 111927, 114053, 57008, 179465,
    150450, 97983, 98607, 1801, 96814, 97718, 53447, 102132, 24438, 30945, 26667, 85040, 193186,
    98223, 77066, 40001, 24478, 98688, 169054, 66298, 131710, 128132, 73683, 121868, 22343, 14877,
    64217, 97801, 98380, 24770, 8910, 2926, 87044, 97849, 73637, 56603, 176733, 149111, 211918,
    94760, 7031, 97740, 99007, 92683, 35294, 183129, 115744, 15260, 57070, 109008, 109100, 15775,
    24593, 73276, 35383, 141856, 87656, 2607, 114201, 1991, 36048, 32661, 87563, 130006, 93076,
    42149, 2741, 90669, 105999, 32961, 15847, 9300, 80806, 148977, 137207, 82420, 98316, 3253,
    50499, 51905, 32538, 98873, 97817, 101646, 150679, 98912, 63769, 63777, 69380, 9408, 9612,
    98950, 161591, 86280, 98533, 32270, 68165, 71086, 77530, 195613, 80780, 32079, 176110, 72862,
    139369, 150721, 147928, 35998, 165384, 159025, 98716, 99036, 166626, 99052, 41828, 51768,
    140356, 73381, 99087, 219761, 98752, 109326, 54974, 105931, 41332, 92765, 98790, 99139, 40859,
    153307, 98831, 99163, 98332, 98364, 15408, 127451, 19026, 98419, 73886, 92987, 98905, 150690,
    137393, 48050, 63821, 2965, 176081, 21011, 14635, 179528, 137298, 135689, 2649, 8640, 8656,
    173588, 47934, 134478, 98837, 102494, 20989, 120024, 3295, 126215, 93174, 146102, 71097,
    198042, 137679, 142121, 116022, 181388, 61624, 170606, 163191, 196873, 114292, 97114, 151022,
    221935, 64495, 194365, 118806, 97130, 157627, 186546, 190551, 87947, 9889, 99190, 174451,
    116163, 151094, 99222, 177428, 207741, 99274, 135613, 174609, 215295, 198234, 203546, 200993,
    169263, 27869, 137981, 99354, 3669, 93403, 199156, 207091, 64815, 219991, 222354, 99507,
    10197, 109501, 102702, 99545, 210654, 99573, 163444, 64850, 99619, 99644, 71783, 43143,
    166882, 10269, 99660, 57803, 83026, 116499, 180447, 10312, 151325, 99695, 10430, 193624,
    156194, 196014, 67513, 112550, 222332, 213894, 174220, 207842, 115357, 96015, 141591, 177587,
    153624, 149754, 128782, 115010, 202715, 36890, 128232, 95611, 160032, 127543, 221768, 48489,
    55300, 104135, 107042, 86907, 4404, 83468, 110964, 127602, 109639, 33093, 161630, 99829,
    43935, 107093, 99868, 203421, 112755]
private theorem eq48c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -1, -2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [125675, 86915, 118403, 205003, 172625, 80613, 16445, 99961, 99993, 104216, 91080, 169860,
    100025, 87150, 191835, 167293, 80453, 221597, 109713, 100150, 192139, 100192, 199352, 48631,
    91180, 144327, 161993, 121906, 11628, 75001, 75020, 172711, 115392, 201628, 138632, 129012,
    81558, 144625, 145315, 83841, 148249, 44418, 139610, 223226, 154835, 143993, 80998, 179924,
    122116, 154508, 62321, 58612, 182393, 178299, 135931, 107621, 100217, 100252, 123758, 215698,
    100293, 18468, 118537, 129101, 100309, 84142, 187031, 100362, 100373, 147198, 200789, 100400,
    180724, 75479, 204172, 117436, 147268, 147319, 208863, 212526, 182493, 198359, 18537, 133583,
    159245, 18568, 85741, 16640, 58883, 109939, 206631, 148278, 139754, 94498, 179431, 181119,
    189301, 113173, 100601, 75726, 109996, 113206, 89518, 100693, 89530, 85757, 129275, 23255,
    140960, 200564, 75875, 58964, 113368, 202625, 194992, 110016, 195470, 65078, 182746, 173257,
    177956, 149088, 204048, 214380, 108058, 212785, 155005, 180881, 59200, 139804, 108249, 100798,
    214685, 79862, 16808, 208375, 108324, 65448, 103140, 100837, 100861, 100869, 31433, 45442,
    200433, 108340, 70401, 45643, 113593, 100937, 221892, 100965, 16939, 29560, 101020, 101029,
    208676, 214699, 101091, 221799, 157372, 168960, 101141, 71360, 101158, 45925, 120808, 67556,
    38701]
private theorem eq48c450 : m48c0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -1, -2) (1, 1,
  0) c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -1, -2) (1, 1, 0)
  (c48c0 ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [18710, 54029, 31502, 153138, 134141, 52467, 19420, 18723, 38761, 101329, 92136, 25489, 261,
    22301, 29744, 46203, 61868, 76483, 46171, 55703, 17706, 183762, 145739, 159357, 234, 17337,
    300, 54254, 70717, 59586, 67578, 71964, 79088, 34745, 18949, 153211, 24378, 141188, 104626,
    80507, 22744, 62558, 95242, 71384, 25687, 50388, 181607, 81241, 103286, 30102, 38882, 23539,
    96549, 62927, 23573, 6092, 34103, 6855, 23608, 85761, 78136, 103670, 51195, 103657, 24283,
    161112, 122776, 101238, 67019, 38819, 80204, 33903, 71933, 67782, 77887, 80534, 187383, 25979,
    46650, 111558, 46379, 56020, 130939, 103763, 55459, 25222, 5959, 94678, 97653, 1142, 97504,
    90905, 67587, 38971, 95264, 150317, 101413, 90495, 103791, 46445, 34381, 26030, 101449,
    103727, 55531, 72538, 92410, 77036, 34709, 46538, 39099, 18874, 188919, 115611, 71726, 7558,
    80741, 215224, 77228, 55555, 20196, 77248, 72739, 31760, 124673, 18142, 15652, 141549, 154375,
    67873, 70956, 77313, 150580, 150831, 66485, 96373, 30085, 111878, 118212, 32251, 924, 53089,
    1128, 31803, 139924, 87289, 22684, 40397, 105269, 1376, 47307, 14656, 7286, 32745, 134445,
    98645, 148488, 135799, 30149, 7358, 26410, 9492, 51342, 81966, 35865, 47015, 72666, 41069,
    78388, 73232, 140753, 82388, 105871, 20018, 1975, 61965, 81338, 73345, 92729, 95344, 134973,
    104006, 51939, 15895, 114283, 136593, 60136, 77494, 22383, 103820, 2337, 7605, 54834, 154680,
    166433, 24561, 2495, 101784, 70813, 49841, 35272, 20240, 105516, 159474, 114849, 95766, 91732,
    150593, 105882, 91750, 110826, 57106, 192103, 60072, 54769, 103993, 85155, 189751, 96563,
    68572, 101808, 131777, 35568, 20399, 101865, 78932, 14817, 2208, 171165, 92949, 69327, 111845,
    73536, 102441, 153232, 101968, 57419, 67342, 32215, 66602, 79588, 106037, 82694, 106117,
    207159, 137870, 104095, 42713, 174980, 106335, 42854, 159924, 57752, 207675, 122354, 104108,
    211803, 104112, 102741, 10242, 70135, 23148, 203963, 57866, 202078, 192587, 95995, 10449,
    107002, 198948, 210692, 198609, 104166, 210750, 117049, 112748, 187256, 103588, 74501, 169730,
    103468, 28611, 132990, 102940, 197988, 99947, 83623, 200184, 160413, 4737, 37072, 97273,
    100097, 104265, 158657, 196983, 11710, 86933, 162738, 157946, 94326, 111023, 163977, 215198,
    182417, 133354, 117281, 102974, 117407, 78660, 107779, 100460, 75579, 152344, 175994, 48900,
    173127, 5375, 222943, 129261, 143192, 206146, 5439, 201704, 216369, 75855, 104447, 75891,
    121458, 70222, 84377, 108019, 180851, 45234, 135561, 71333, 103619, 108496, 13217, 152898,
    66983, 29572, 196444, 118762, 201937, 180984, 188071, 143592]
private theorem eq49 : m48 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [13540, 55402, 18760, 31676, 60437, 121223, 134845, 33781, 274, 141144, 21567, 55643, 17441,
    46151, 81669, 29819, 404, 39696, 23639, 33960, 23727, 1241, 91315, 22120, 35037, 111440,
    39491, 157469, 71939, 6761, 131005, 640, 76673, 71875, 62777, 5821, 20067, 33235, 113752,
    103680, 33997, 81231, 56104, 155421, 96085, 25442, 61000, 899, 994, 31048, 49675, 5895,
    148337, 499, 65951, 87172, 113767, 101475, 32845, 57301, 49266, 24322, 22438, 79026, 38990,
    61214, 1594, 148439, 102006, 104783, 72762, 119183, 8478, 172007, 73493, 103334, 87822, 47619,
    18328, 104742, 30879, 35672, 33248, 86539, 31341, 150081, 111511, 38903, 34758, 39038, 30888,
    95660, 104665, 94732, 42087, 111616, 135758, 103527, 63135, 63143, 105430, 85860, 76809,
    104758, 56655, 57043, 140726, 103395, 178524, 149982, 114129, 35852, 153934, 162930, 161870,
    110847, 57100, 9587, 36094, 47491, 77108, 101945, 93139, 98460, 79578, 36602, 79053, 53622,
    73610, 209160, 194478, 210924, 109541, 106522, 193581, 215031, 104853, 114972, 203809, 217636,
    43706, 104864, 214609, 102858, 11307, 179723, 83651, 104975, 74787, 155136, 143952, 91142,
    81083, 23231, 215742, 109889, 156846, 75608, 104352, 179213, 105125, 218334, 45773, 108745,
    203707, 108764, 104614]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [134820, 33648, 45996, 13540, 29853, 121223, 60437, 55435, 153179, 61023, 31063, 33781, 39696,
    21918, 6573, 159047, 55668, 29723, 17464, 111440, 39491, 71939, 6890, 23727, 134996, 20067,
    113752, 33997, 153773, 101285, 113767, 60572, 81631, 71879, 46151, 34570, 49675, 30803,
    148337, 62871, 149581, 33737, 61000, 836, 13966, 35037, 49693, 183064, 32845, 14692, 8478,
    47619, 19164, 899, 5821, 998, 6049, 111511, 79026, 22120, 49703, 135213, 154306, 73111,
    186414, 1747, 26590, 61432, 113948, 131361, 164740, 56655, 103395, 180194, 72762, 137111,
    131718, 150769, 212991, 127431, 69071, 87827, 101945, 93139, 180132, 98460, 104019, 87084,
    66574, 110693, 185054, 43053, 169365, 204622, 210924, 102710, 217099, 134577, 183968, 125124,
    61643, 79625, 221859, 179324, 217636, 127848, 148813, 102858, 114458, 209339, 156617, 91142,
    186970, 196197, 103039, 107825, 109889, 156846, 75608, 192396, 179213, 117885, 218334]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [134820, 32, 17086, 46151, 89, 81627, 33960, 29723, 141669, 19403, 118846, 24163, 25462, 50898,
    130548, 33781, 157469, 135085, 31626, 134996, 110191, 6761, 25248, 773, 71875, 55643, 62777,
    22438, 35037, 34087, 33997, 183064, 5706, 899, 110472, 30742, 144839, 121725, 81231, 153773,
    72337, 218, 30803, 25705, 149277, 162495, 49693, 62813, 95660, 101308, 39966, 7235, 102022,
    155590, 147913, 7430, 119183, 68801, 91679, 150769, 64118, 20052, 61304, 878, 81632, 6049,
    31048, 49675, 72208, 155035, 30888, 39310, 6106, 56587, 14448, 122840, 166525, 102069, 113948,
    32894, 7393, 26421, 114129, 40667, 49837, 103982, 162930, 112187, 131825, 168849, 148052,
    1872, 2821, 105750, 26874, 137227, 126184, 144513, 87873, 193549, 158609, 211774, 88475,
    79625, 28172, 179326, 156617, 167348, 118507, 220135, 107456, 168749, 133416, 81083, 222997,
    108042]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -1, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [134820, 32, 13540, 17086, 76465, 153179, 46151, 62765, 89, 81631, 61023, 33960, 21918, 118846,
    19403, 50898, 24163, 29723, 141669, 130548, 39491, 13683, 157469, 241, 62777, 111440, 31626,
    60572, 55643, 110191, 6761, 101475, 72337, 25462, 71875, 134996, 22438, 20067, 144847, 113767,
    60437, 33737, 61000, 34570, 13966, 19591, 25705, 33997, 121725, 25248, 183064, 61304, 31048,
    49693, 153773, 149277, 39966, 2417, 1747, 162495, 7430, 32773, 218, 101530, 24322, 72094,
    6049, 30803, 1594, 67763, 50934, 72208, 155035, 101308, 39890, 70840, 101507, 102006, 7235,
    102030, 76809, 102069, 96332, 26590, 113948, 32894, 7393, 183753, 114129, 144462, 49837,
    195827, 51672, 7956, 2531, 131718, 150769, 2821, 145940, 26874, 145372, 219009, 201009, 79625,
    28172, 179324, 114458, 211353, 156617, 220135, 168749, 107570, 190265, 175246, 81083, 222997]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -3, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [134820, 18706, 13540, 17134, 31502, 153138, 33737, 153179, 77908, 101329, 19420, 13683, 61023,
    46171, 55703, 86539, 76483, 29853, 62777, 17706, 55668, 55435, 38819, 183762, 21918, 81631,
    234, 60437, 33702, 59586, 22301, 19517, 71964, 61000, 46203, 31063, 71875, 61868, 62765, 261,
    134996, 241, 67578, 29723, 101475, 34745, 19591, 111440, 141188, 312, 6890, 34103, 80190,
    50388, 101269, 111558, 101308, 81241, 30102, 836, 6783, 101253, 183064, 60572, 101530, 72094,
    23539, 67782, 30803, 71384, 159047, 144847, 153773, 46379, 46445, 17464, 13966, 62976, 5959,
    80534, 20067, 101413, 773, 39491, 101449, 79026, 25979, 139265, 97504, 65977, 67019, 19045,
    33248, 38946, 22120, 6092, 49693, 187383, 150317, 31944, 62993, 90905, 34701, 34709, 46538,
    81632, 39099, 6049, 34570, 96549, 61215, 23573, 158187, 101285, 113767, 97653, 101562, 70840,
    61974, 101507, 147992, 1747, 26590, 113948, 72538, 103791, 27031, 150338, 31909, 5821, 67763,
    95264, 101673, 55531, 101706, 168886, 35727, 32845, 150446, 102063, 32745, 186414, 2431,
    96332, 98006, 79290, 81206, 137293, 26410, 183753, 102144, 180194, 31760, 101786, 53329,
    72646, 18140, 144462, 49837, 154375, 159474, 120068, 94852, 41107, 8478, 115932, 97011, 20018,
    95821, 35493, 36516, 131770, 150831, 127431, 102352, 95848, 102425, 19164, 87084, 66574,
    46296, 998, 6073, 1128, 1576, 145854, 135213, 103527, 71726, 102006, 154306, 102032, 148488,
    32019, 56655, 24561, 81966, 32907, 49840, 20240, 70956, 51672, 109027, 82388, 158406, 91750,
    111834, 159012, 110826, 60034, 60074, 1975, 61965, 81316, 35478, 57332, 189751, 98259, 68572,
    53352, 53403, 3144, 101808, 166084, 9323, 79473, 172007, 14817, 103438, 69071, 73544, 55005,
    87827, 101945, 64300, 67342, 63757, 32215, 145372, 204185, 102537, 207159, 69809, 55150,
    102597, 138008, 99373, 201009, 71278, 185054, 207675, 43053, 169365, 204622, 102710, 102741,
    183968, 125124, 66739, 123301, 166948, 118996, 116668, 79625, 151548, 209275, 169526, 106968,
    107002, 179324, 127848, 191036, 102799, 190137, 102841, 210750, 117049, 102858, 28553, 179422,
    178897, 117133, 132990, 114458, 209339, 211353, 114492, 11694, 86933, 186970, 162738, 185570,
    125361, 102947, 77670, 219981, 133354, 48781, 175246, 102970, 103039, 75579, 152344, 156846,
    48967, 181153, 117612, 126695, 65120, 114576, 192396, 12767, 152898]
private theorem eq54 : m48 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [33648, 45996, 5581, 60692, 70717, 23727, 130727, 92136, 6573, 39696, 103286, 61361, 33997,
    54254, 38882, 67587, 62813, 113752, 61237, 78390, 38761, 31717, 963, 148337, 94678, 47619,
    130939, 92358, 50374, 153211, 111511, 35037, 39038, 49703, 34117, 139924, 91639, 7286, 80741,
    61432, 101753, 20196, 103395, 105635, 112187, 182977, 114849, 95766, 61910, 69173, 180132,
    98460, 57517, 93257, 61643, 203149, 223247, 169730, 103468, 113002, 220452, 107779, 109889,
    165129, 70222, 103619]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [33648, 45996, 5581, 25142, 33792, 103363, 13792, 60692, 60420, 49224, 46238, 31567, 31596,
    153755, 153163, 23727, 6573, 33997, 61361, 119570, 103286, 61237, 31725, 963, 148439, 62813,
    165641, 61131, 90037, 27253, 47619, 19403, 38761, 130939, 18831, 50374, 26085, 35037, 148337,
    55993, 62891, 111546, 91639, 7286, 32036, 103395, 105635, 112187, 68895, 182977, 114849,
    61910, 2531, 79430, 69173, 64256, 180132, 57517, 203149, 202173, 103468, 208748, 156578,
    113002, 142935, 205028, 222997]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [25142, 52467, 134141, 60692, 118846, 141669, 13562, 25561, 76465, 31596, 70717, 22024, 80209,
    122776, 103286, 17337, 61304, 963, 130548, 31626, 26030, 38761, 157469, 62813, 25705, 95242,
    6573, 33997, 87172, 119570, 149277, 80741, 32894, 78390, 66485, 26953, 54254, 153211, 121725,
    6149, 94678, 62891, 103727, 195827, 41166, 96373, 218, 810, 56020, 31048, 38971, 25248, 94745,
    87289, 1376, 206244, 98645, 7393, 20196, 114129, 178478, 141549, 131825, 114849, 2531, 103993,
    73345, 154275, 2821, 126184, 57517, 30483, 123348, 28172, 165768, 74387, 202173, 103468,
    220452, 196983, 21890, 168749, 70222, 222997, 184327, 108019]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -5, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [33648, 45996, 5581, 32479, 25142, 33792, 110616, 60420, 31596, 46238, 31567, 103363, 13562,
    60692, 153755, 49224, 23727, 38862, 25561, 33997, 61361, 22024, 31626, 119570, 61237, 54254,
    33290, 34491, 31717, 963, 62813, 64256, 19403, 18831, 1203, 148337, 165641, 55993, 6149,
    25248, 94678, 94745, 190527, 26174, 131825, 114849, 2531, 41166, 180132, 117035, 163819,
    202173, 103468, 208748, 156578, 222997]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -7, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [134820, 32, 54029, 134141, 18710, 17086, 52467, 19403, 89, 5706, 300, 81627, 17337, 46153,
    134996, 24163, 118846, 71875, 25489, 33960, 70717, 25462, 29723, 59586, 50898, 29744, 141669,
    34087, 130548, 25248, 55643, 6761, 54254, 218, 157469, 110191, 25687, 95242, 33997, 39321,
    50388, 153773, 22438, 154946, 95660, 22744, 76483, 25705, 31626, 6677, 157454, 14496, 30742,
    144839, 121725, 31048, 24378, 150077, 62813, 492, 85761, 92194, 149277, 17649, 1594, 72208,
    6106, 94678, 122776, 101308, 26030, 101530, 30102, 67782, 30803, 25222, 72337, 71933, 810,
    46296, 61304, 878, 6049, 153211, 836, 49693, 39310, 23608, 773, 84969, 20052, 95221, 6092,
    76757, 134948, 87172, 39966, 135253, 103791, 7393, 119793, 1872, 2531, 3082, 131436, 60072,
    126184, 33903, 56020, 34381, 81632, 24322, 38882, 38903, 38971, 67763, 155035, 1347, 2355,
    70840, 56587, 47307, 14448, 102030, 203495, 97941, 32745, 34824, 96332, 162495, 30149, 14732,
    32894, 1867, 22473, 102144, 7430, 92410, 166574, 31862, 105375, 77036, 181697, 105465, 32917,
    32773, 141549, 95766, 105871, 148052, 95729, 3103, 110818, 93065, 54783, 73345, 31124, 134973,
    144513, 924, 39099, 111511, 7505, 145854, 26141, 7235, 102069, 2432, 109194, 113948, 155590,
    26410, 26421, 114129, 193274, 115521, 40667, 144462, 49837, 105503, 70891, 49841, 59944,
    78409, 51672, 131825, 7956, 77313, 41107, 9046, 168849, 150769, 61965, 92908, 2821, 92729,
    51459, 150831, 64118, 157547, 66485, 96373, 26874, 104006, 51876, 109344, 159094, 211779,
    3340, 3354, 209732, 57613, 222775, 110377, 159766, 198158, 3491, 106260, 42628, 209115,
    159910, 126332, 219440, 193549, 211885, 158111, 219009, 159924, 222788, 211774, 88475, 156295,
    79625, 28172, 179326, 198609, 4604, 184125, 104177, 28516, 196983, 167348, 94240, 118507,
    90402, 222265, 162738, 220135, 107456, 4960, 133199, 4988, 168749, 107567, 220508, 23854,
    5144, 140883, 205044, 133416, 16590, 81083, 147245, 121458, 48967, 65100, 222997, 108019,
    108042, 187990, 121126, 164338, 23353]
private theorem eq59 : m48 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [153138, 183762, 101331, 92136, 55699, 46171, 76465, 6221, 23775, 46408, 34103, 101262, 110201,
    6476, 22483, 79088, 23539, 62889, 19420, 46097, 22024, 81820, 51195, 13966, 23579, 67019,
    61868, 113842, 19733, 55459, 62987, 150317, 81241, 1745, 31760, 91679, 20026, 110487, 135021,
    880, 5955, 6028, 135085, 39879, 61981, 141742, 92453, 166433, 135799, 147913, 24561, 77248,
    72590, 9492, 18142, 68801, 154375, 103982, 195827, 67961, 8448, 91750, 9148, 105526, 35493,
    92891, 85062, 145940, 105750, 78932, 40829, 106117, 69844, 214202, 106335, 158609, 3952,
    209275, 213918, 172697, 133106, 157946, 181543, 84377, 182806]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, -1, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [153138, 17134, 13540, 31502, 13562, 183762, 62765, 101331, 55703, 183064, 33737, 76465, 67578,
    72094, 13683, 61023, 62777, 6476, 213652, 60437, 13780, 13966, 79026, 111440, 34103, 21918,
    79088, 33290, 23539, 34745, 19591, 95264, 161112, 97653, 61868, 313, 34709, 1203, 150317,
    67019, 1747, 24561, 183753, 31760, 195827, 20018, 19420, 33256, 22024, 46445, 5959, 187383,
    20067, 26590, 178170, 72646, 18140, 15166, 91750, 9190, 35493, 103993, 162256, 184890, 145940,
    192422, 69844, 82961, 209275, 132847, 172697, 114458, 175246, 182806]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, -3, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [17134, 46142, 133, 19541, 39170, 76465, 72092, 39563, 31651, 13966, 46408, 21652, 120912,
    101262, 6476, 13683, 6745, 1203, 110201, 94640, 62889, 19457, 46097, 113842, 155444, 72328,
    313, 50836, 22024, 853, 62408, 19733, 62987, 34465, 23564, 71837, 54708, 110776, 8265, 1745,
    46852, 36343, 7805, 91679, 162075, 9148, 73707, 20026, 245, 81820, 947, 1260, 55459, 6028,
    150238, 101992, 54132, 101507, 141742, 92453, 166433, 1789, 72716, 135799, 183753, 68801,
    154375, 195827, 67961, 8448, 20793, 212991, 145940, 3182, 105750, 78932, 40829, 2892, 171729,
    214276, 48205, 187629, 106335, 201009, 209169, 182129, 148163, 166198, 77590, 132839, 94395,
    181543, 175246, 108110, 111106, 182806, 200107]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, -1, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [17134, 31502, 25142, 368, 13562, 133, 38862, 101331, 61868, 76465, 72092, 13966, 147800, 67578,
    39170, 23775, 120837, 6476, 13780, 13683, 33290, 79026, 46408, 21652, 39563, 213652, 97653,
    61023, 46097, 50836, 51195, 19591, 51053, 34103, 110201, 155444, 161112, 313, 22024, 853,
    1187, 1203, 20067, 32702, 62889, 71837, 72716, 31760, 7805, 40829, 33256, 62408, 81820, 1260,
    5955, 54564, 87197, 751, 101992, 8265, 155512, 57310, 26590, 183753, 72646, 18140, 15166,
    195827, 67961, 111977, 8448, 9148, 184890, 145940, 192422, 121376, 2892, 214276, 48205, 3434,
    69844, 82961, 201009, 132847, 175246, 126695, 201265, 108110, 182806]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, -3, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [134820, 32, 18706, 13562, 134141, 60420, 13540, 17134, 25142, 31500, 17086, 19403, 134996,
    5631, 33737, 21918, 300, 101331, 76465, 38862, 86539, 13780, 61000, 62765, 59586, 61868,
    17337, 71875, 25462, 67578, 110616, 13683, 118846, 141669, 51053, 29723, 19591, 14496, 25248,
    60437, 54254, 157469, 13966, 33256, 810, 20067, 25705, 153755, 33997, 213652, 101475, 101528,
    46445, 72094, 67782, 71530, 120837, 85761, 22024, 56020, 31048, 130548, 34103, 94678, 183064,
    19847, 101308, 97653, 72337, 79026, 111440, 155444, 39491, 61023, 313, 61304, 18831, 153211,
    38971, 31626, 87172, 26030, 149277, 6049, 34491, 23539, 30803, 1203, 5959, 54564, 144847,
    62891, 39966, 26174, 32894, 7393, 178170, 180194, 195827, 9190, 66485, 126184, 218, 46296,
    31909, 34709, 30102, 81632, 33290, 1576, 49693, 62813, 65977, 101673, 39890, 79230, 102059,
    103791, 14732, 56655, 102144, 181697, 15166, 2531, 131718, 81316, 95821, 73345, 33903, 924,
    39099, 6073, 1260, 134948, 190527, 7505, 188919, 135213, 70840, 150446, 92374, 186414, 2417,
    57310, 26590, 79290, 135819, 114129, 31760, 32917, 72646, 7487, 18140, 144462, 49837, 81289,
    68895, 109027, 147959, 120068, 135345, 158406, 7992, 68923, 3103, 110826, 192103, 60074,
    61965, 36094, 57332, 2054, 35493, 162256, 184890, 69243, 2165, 2821, 150817, 145940, 97245,
    145372, 69510, 3348, 209732, 222775, 156025, 3401, 110377, 3434, 159910, 69844, 158241, 82961,
    30483, 201009, 143880, 168608, 28172, 180532, 107002, 132847, 155308, 221820, 211353, 167360,
    11770, 21890, 144884, 217580, 152163, 138646, 133199, 190265, 175246, 48967, 181153, 133739,
    65100, 126695]
private theorem eq64 : m48 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -3, -4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [54029, 153138, 52467, 33960, 33792, 33702, 46238, 198, 6761, 46379, 24163, 70717, 71384, 22301,
    19420, 76483, 55643, 187383, 87197, 55703, 17706, 183762, 34570, 34745, 95264, 95242, 23608,
    122776, 81241, 150317, 62993, 60572, 87289, 80741, 1830, 7430, 2115, 51457, 96373, 144513,
    126332, 156295, 85321]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, -5, -8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 20 m65 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [153138, 5581, 33792, 153179, 55435, 103363, 33702, 46238, 126869, 38819, 17706, 144167, 19420,
    31567, 55703, 46379, 22301, 46384, 34745, 61215, 71384, 198, 134237, 31717, 17464, 62976,
    95264, 101253, 81241, 60572, 17831, 18233, 34701, 150317, 62993, 162918, 41166, 36077, 35526,
    51457, 9323, 124817, 190798, 10577, 133354, 48781, 114576]
private theorem eq66 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, -7, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [54029, 52467, 33960, 5706, 198, 29820, 55699, 126869, 6761, 24163, 21652, 23608, 17649, 751,
    105394, 133, 55643, 70717, 144167, 110191, 122776, 87197, 1828, 17831, 131436, 144513, 5776,
    878, 1187, 23775, 26141, 80741, 162918, 72718, 7430, 63420, 78388, 67961, 110357, 3082, 51459,
    96373, 40797, 3367, 126332, 146366, 156295, 109801, 205044, 182806]
private theorem eq67 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, -5, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [54029, 46036, 52467, 33960, 31567, 103363, 33702, 46238, 33792, 198, 126869, 24163, 55703,
    29820, 46384, 144167, 62976, 21652, 55643, 70717, 17706, 134237, 34570, 14249, 31717, 34745,
    61215, 25632, 22593, 122776, 80690, 105394, 17831, 41166, 36077, 18233, 133, 17394, 29867,
    5835, 62959, 62995, 111558, 78092, 60572, 162918, 1828, 57106, 35526, 3164, 51457, 144513,
    127039, 205044]
private theorem eq68 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, -7, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R08.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,3,-4) (1,1,0) R08.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,1,-4) (1,1,0) R08.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,7,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,5,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,7,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,5,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,3,-4) (1,1,0) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,3,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,1,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,3,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,1,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,1,-4) (1,1,0) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,-1,-4) (1,1,0) R08.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,-3,-4) (1,1,0) R08.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,-1,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,-3,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-1,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-3,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-1,-4) (1,1,0) R08.union m14 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,-5,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,-7,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-5,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-7,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-3,-4) (1,1,0) R08.union m14 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,7,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,5,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,7,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,5,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,3,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,3,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,1,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,3,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,1,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,1,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,7,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,5,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,7,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,5,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,3,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,3,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,1,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,3,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,1,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done43 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,1,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-1,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-3,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-1,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-3,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-1,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-5,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-7,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-5,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-7,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-3,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,-1,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,-3,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,-1,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,-3,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-1,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,-5,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,-7,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,-5,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,-7,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done64 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-3,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 17 19 dirs17 dirs19 (4,0,4) (0,0,-1) (1,1,0) R08.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 17 19 dirs17 dirs19 (4,0,4) (0,0,-1) (1,1,0) R08.union 0 :=
  done0

end Sun273568.Quad.Geo1.R08.NegZ

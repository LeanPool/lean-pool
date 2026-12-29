/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R08Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R08.PosX
/-- Packed bitset 0 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask0 : Nat := sunMask% [
  "f248fffffff4f24ff23262f89ac9f40040f001c8f8aec9f61ac8fffffff00044f22a62f64444f22a6ff040",
  "44f00458fe22f3ff20c0f1f0f0f1f244f5ff44f772f2f110f1f10840f733f2f9bec9ff18c0fdfcdef14f41",
  "fffffffbc8e8f100fff15557f9f8daffffffff0fd0f0f043f24045fcfac9f2f263f05041f1414ff041c1f8",
  "ead9fffffff0f85bf54445f26af3ff444ff0404fff4045f04071fee2f3ffc4c5f2fa62f00864fcff60f63a",
  "f2f03861f0896ff8fbe8f8aae9fffffff8f87af08860fffffff20860f8286ffffffff88ff8fe6efeff19f1",
  "f2f240f250f4fef2f2f27262f252f5fad8c8f245c0fbfbd9ff7fd1f2f85fffffffff6a62f260c0f24f4ff2",
  "4f40fa4f70fef2f2ff40d0fff8f8ff8874fffaf0ff3a62ff1f65ff0ff0ff3bf7g17/afff971ff7e6fff88e",
  "0fff97fff4860ff0870ffffffff5cf4f7f272fbaaeef7f262ffbaebfb3263ff6262f327e3fbabeff73be2f",
  "3ff7af322e2f32a62ff2262f3226ff76262f32272ff22f2ffaaeaf6f666f2f26ff6ff62f2f26ff2f263f2f",
  "262f2f3f2fffffffffbf3fafafaf2fa6af6fe76fff262f2f36ff7f777f2f272fff6f7fffff2f1f2f0f1224",
  "4fff262f332f3f5f7f5f57644f127c0fbaadbf53ac0g13/32e62f33379f122cff17351f56655ff26f6ff22",
  "c0f4f4f4fc4fc5f5f7d5ff76e6f6f4cfffffffffc5c5fcefeff67fe6fcffdeff44c4f7fff7f645c4f444ef",
  "f444c4f444d4fe66f6ff55d5fff440f94f44fefeeafaf662ffff41fc0c4ffffffffcbec9fe1cc0f8fc5af9",
  "15f1fa2e62fa0440f824fffc645cf80f50fe26f2fffffff4f54cf011f4f4f340f23372f01141f085c0f005",
  "d8f8abc9f419c0f0f95ff0f140f22b62faa9c8f001cff04141f00150fe23f2g13/00fcff4ff40f23f62f51",
  "f41f80fc0f62fe2fcefcdfffffff9ff5ff8cf40f23f62f20f48f08f4ff14f40f33f73ff6ff6ff0fd0f4f5f",
  "4f445fcfcfffcf677fff47ffdf445fcf645f6fcfffdf45df4fcfdfef455f4f66ff6f667f6fc45fff445f4f",
  "667fffe77f6fffffff5f466f10064f5f260f33272f91069f10061f101e4f9bbf9f5fcecf5fe7ef102f0f32",
  "e62f32060f140eff362f2f10270ff22f2ff00e0f0f040f888ccf4f241f2366af01041f00060f1f1d1f8aac",
  "9f4f8c2fff85bf8a8c8fafa62f62040f1115ff55445f0005ffeaafaff00cff0f8fff00f6ffcf26ffa326ff",
  "899eff000ffff01effabafff41ceff0f87ff01f6ff2fa6ff2066ff0f46ff0406ff4047ffe22ffff00effff",
  "ffff999fdfcfaf8fffffff898fbff88e8f889fffaaaeffc98e8fbf8faf888e8faafeefe88effa88eff8e8e",
  "bf88ff8feaafaff88f8f2f84ff44c44fcfa40f2fa62f159d5f2f844f149d0f8eaf9f6d8c0f0fc5af15971f",
  "27f62fa4841f8c8cffffffff04850fe6fffff48c1fafaeffafeeffefaeefffffffefefffffaeafbfbfbfff",
  "ffffeffeafefefefefeeefffaeefffaeafbfbfffafaeafafefafefafefffaeaf2f050f00044fcfbc8f2f26",
  "2f01051ff8040f009c8ffaafbfffffff0f8faf80040f22afff64444f0024ff26a62f08078ff66f6ff00c0f",
  "ff263f1004ff5f645f33363f1f241f10f51f101c1f9fae9f518e1f1fc5ff12049ff7e67f30441f10f4ff1c",
  "8c9f11051ff23f3ff19d1f2f262f22266fef2f2f676f6f2326ffffffff2f3f2fafeebf63ae2f2fa7ff2326",
  "3f63a62fa2262f6226ffffffff22272feaafaffa2eag109/2f372f3b377fff362f23366f23b63fffffff22",
  "7e3faabebf63be6f2fb7bf3f362f22b72f66766f2277ff26366fa2376fe2bf2ff67eff1ff62f3a276f5f26",
  "2f33267fffffff32262f111e3fffffff51fe2f1f8faf9cceaf76e6ff31173f1006ff17f62f128f2ff2ff2f",
  "f00e2f2f263f22267f6f263ffbbfbfffffff26263ff23e3fffffff63fe3f2fa7bf63263fa2f63f23273f2f",
  "2fff26263f22773fe22f3ff22f3f0f44ff00f47f4f642f23762ff3f43f004f2f00ff2f8aecbf51ff3f1ff5",
  "bff1442fffffff2f6f2f0044ff04453f01c5ffe2ff2ff04c2f0f1d8f05044g13/09061f010d0f211c2faba",
  "ebf618c0f2f85ef05150f23a62f31040ffffffff544cf91f50ff76f6ff3fc0ffffc8ffc8ccfff240ff3262",
  "fff263ffffffff01cfffbac9ff18cffff85aff0f40ffffffff0040ff1f5fff4240ff0452ff76f6ff20c0f"]

/-- Packed bitset 1 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask1 : Nat := sunMask% [
  "f040fffffff4f24ff23262f898c9f00040f001c0f8aac9f418c0fffffff00040f22a62f64444f2226ff040",
  "40f00050fe22f3ff00c0f1f0f0f1f044f5ff40f332f2f110f1f10040f323e2f9aac9ff18c0fdfcdef10f41",
  "fffffffb88c8f100fff15151f9f8d8ffffffff0fc0f0f041f04045fcfac9f27263f05041f0404ff041c1f8",
  "eac9fffffff0f85bf44445f26af3ff444ff0404fff4041f04051fe62f3ff44c5f2fa62f00864f4ff60f23a",
  "f2f01861f0086ff8f9e8f8aae9fffffff0f87af00860fffffff20860f0086ffffffff88ff8fe6ef6ff19f1",
  "f2f040f240f4f6f2f0f27262f250f1fac8c8f241c0fbfbd9ff5fd1f2f85fffffffff6a62f24040f24f4ff2",
  "4f40f24f50fe62f2ff40c0fff8f8ff0864fffaf0ff3a62ff1f61ff0f60ff3bf3g17/afff971ff6e6fff086",
  "0fff97fff4860ff0870ffffffff4ce4f3f262fbaaeef7f262ffbaebf33263ff2262f323e3fbaaeff73ae2f",
  "3ff7af32262f32a62ff2262f3226ff36262f32272ff22f2ffaaeaf6f666f2f26ff6ff62f2f26ff2f263f2f",
  "262f2f3e2fffffffffbf3fafafaf2f262f6fe66fff262f2f26ff7f777f2f272fff6f7fffff2f1f2f0f1224",
  "4f7f262f33263f5f6f5f56644f123c0f9aac9f53ac0g13/32a62f33351f1224ff17351f56655ff22f2ff22",
  "c0f4f4f4f44fc4f5f7d5ff76e6f4f4cfffffffff45c5fceecff67fe6f4ffdeff44c4f7fff7f644c4f444cf",
  "f444c4f444d4fe66f6ff55d5fff440f80f44fefeeafaf662ffff41f8044ffffffff8aec9fc1cc0f8fc5af9",
  "15f1fa2e62fa0440f804fffc4444f80f50fe26f2fffffff4f544f001f4f4f340f23362f01141f00140f001",
  "c0f8abc9f419c0f0f95ff0f140f22b62fa89c8f0014ff04141f00150fe23f2g13/00f4ff4ff40f23f62f01",
  "f41f00f40f22fe2fcefcdfffffff0ff5ff00f40f22f62f20f40f00f4ff04f40f33f73ff6ff6ff0fc0f4f5f",
  "4f445f4fcfffcf677fff45ff5f445f4f445f4fceffdf45df4f4fdfef445f4f66ff6f667f6f445fff445f4f",
  "667fffe67f6fffffff5f464f10064f5f260f33262f11061f10061f101e0f9bbf9f5fce4f5fc7ef10060f32",
  "a62f30060f1006ff362f2f10070ff22f2ff00e0f0f040f888ccf4f241f23262f01041f00040f1f1d1f8aac",
  "9f4f8c0fff85bf888c8f2fa62f20040f1115ff44445f0005ffeaafaff00cff0f0fff00f6ff4f26ff2326ff",
  "898eff000ffff01eff8aafff418eff0f87ff00f6ff2fa6ff2006ff0f06ff0406ff0007ffe22ffff00effff",
  "ffff999fdfcfae8fffffff898f9ff88e8f889eff8aaeffc98e8f8f8faf888e8faafeafa88eff888eff8c8e",
  "9f88ff8feaafaff88f8f0f84ff44c44f4fa40f2fa62f15951f0f840f049c0f8eaf9f458c0f0f85af15951f",
  "26f62f24841f8c8cffffffff04850fe6fffff48c1fafaeffafaeffefaeafffffffefeeffffaeafbfbfbfff",
  "ffffeffeafefefefefeeefffaeafffaeafbfbfffafaeafafafafefafafffaeaf0f040f00044fcfac8f2f26",
  "2f01041ff0040f001c0ffaafbfffffff0f8faf00040f22afff64444f0004ff26262f00050ff66f6ff00c0f",
  "ff263f1004ff5f645f33263f1f041f10f41f101c1f9fac9f518c1f1f85ff10041ff6e67f30041f10f4ff14",
  "041f10051ff22f3ff11d1f2f262f22266f6f2f2f676f6f2326ffffffff2f3f2fafaebf63ae2f2fa7ff2226",
  "3f22a62f22262f2226ffffffff22272feaafaff22e2g109/2f362f33377fff362f23362f23363fffffff22",
  "3e3faabebf63be2f2fb7bf2f362f22b62f66766f2236ff26362f22372fe23f2ff23eff1ff62f32266f5f26",
  "2f33263fffffff32262f101e3fffffff51fe2f1f8faf988eaf76e6ff31173f1006ff14f62f10072ff2ff2f",
  "f00e2f2f263f22267f6f263ffbbfbfffffff22263ff23e3fffffff63fe3f2fa7bf22263f22f63f22263f2f",
  "2fff26263f22273fe22f3ff22e3f0f44ff00f46f4f642f23662ff1f43f004f2f005f2f8aecbf51df3f1ff5",
  "bff0442fffffff2f4f2f0044ff04443f0045ffe2ff2ff04c2f0f040f01044g13/01041f01040f011c0faba",
  "ebf418c0f0f85af01040f23a62f21040ffffffff5444f01f50fe76f6ff1fc0ffffc8ff88ccfff240ff3262",
  "fff263ffffffff01cfffaac9ff18cffff85aff0f40ffffffff0040ff1f5fff4040ff0050ff66f6ff00c0f"]

/-- Packed bitset 2 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask2 : Nat := sunMask% [
  "fff7g20/9bffff5ff7bfffffff9fffbffbffbg13/7fb7ff7fd7ff7ff7ff3d97ffffffbg21/a7fffffeffff",
  "ffafffafbfffb7bfff3g13/bfffefeg15/bfbfff2fffff7fffffafag121/3fb7fff9g10/7bbffffff7ff5f",
  "d7ffffffff9g13/97g14/7ff7fffb97g29/6cffdffffff6fffffe6efff7fffffdfdffefeffffffdg20/ee7",
  "g15/ef7ffffffcg20/eafffffag13/dg39/eeffffcfcfff9ffffd9fbfffag17/37fffefeg17/7fffffffff",
  "afeg17/7fffffffffbf7ffff37ffff37fffe37ffff3g17/eeeg10/effffaeffbfag31/eg33/efeg13/3f2f",
  "afffafffff26g16/77ffba7effbfffbg20/aeeffbfbfbf7b2efffffffffe6g22/cfdg12/eg14/eg20/efff",
  "ffff7g11/ddffff7efffffeg18/de8ffefcg11/eafffffffdfddg17/cdg13/eefefffffdafffffffeeffff",
  "ffff8g13/6f76eg13/efffefcfdfdffdfdffff7ffffffdff6ffeffffddg16/dddfddddfffe57fffd7fdg12",
  "1/cfdfdffcg10/eg18/e7fffdfffdffdffffffdfffffffffeeffff6f7fffff5fff4cdffffeg131/ebeffff",
  "aeffffffff2f3fbf3f3fbfbf3g19/bfffffffag11/3f3fff7f7ffffe2g17/affffff6fffff7g16/bfffff3",
  "eg10/eeffffbg11/ag12/6g136/8cffffecffffafffbfaebfffffff3fbddfffbfffbfff9f6ffc9fffcdag1",
  "0/effffaf9faf8g27/afaefffffefffffeffffffffeg13/bg17/efefffffffffeeffffffffbfbfffag37/b",
  "cffffb6ff4f1ffffd15ffbbbeg16/bfffffffff2abfff6fd7ff1935ffaebffffc1g357/abfeeg13/ba7g17",
  "/bfffffffff2abg10/b7fff2f3ffffeg16/3fffaffef7ffff36ff3fb6g10/3fbfbf7eg18/efffffff7ef6f",
  "fbfbfbf3f37ff3ff7fffebfag13/af26bfffffffffbeffffffbfffffffff77fffffeffffffffefffbfffa7",
  "ffffffffeaf6ffaf27bfaf2ffffe7fffff7fbg13/bfeefffefeffffefffbbfeg15/effffbffffffbg24/ef",
  "fffbeeffbeefffffeg15/9ffddfffag15/1f0fdf1f1fdfbf7eg10/acdfffc7ffffffff2ff7ff3g13/cffff",
  "fffdg121/"]

/-- Packed bitset 3 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask3 : Nat := sunMask% [
  "g24/9bffff5fffbfffffff9fffbffbffbg21/dfffffffff3d9fffffffbg21/ag17/afbfffffbfff3g17/ef",
  "eg15/bfbfffafffff7fffffafag121/7ffffff9g10/7fbfffffffff5fdfffffffff9g13/bg22/b9g31/eff",
  "fffffff7fffffefefff7fffffdfdg11/dg47/cg21/ag19/dg45/efefff9ffffd9fbfffeg52/bg36/3fffff",
  "bfffffbfffffbg19/eg21/eg31/eg49/bfffag37/bfffbg29/bg38/dg71/dg32/8g17/ag29/dg13/efffff",
  "ffffafffffffefffffffff8g229/dfffdffdg30/7fffdfffdffdg24/7fffffdfff5ddg153/2f7fbf3f7fbg",
  "23/bfffffffag11/bfbfff7f7fffffag53/3g17/bg167/efffffffffbfefbfffffff3fffdfffffffbfffbf",
  "7fff9fffefag15/ef9fafcg27/bg77/bfbfffbg473/abffeg13/bbg28/6g12/bffff2g23/bfffag13/bg15",
  "/bfbg21/eg15/bfbfbfbfffbfffffffbg15/ag47/eg17/eg11/ag29/bg17/bg23/bg31/efffffefffbffff",
  "fffeg15/9fffdfffag15/1f0fdf1f5fdg21/efffffffff6g19/cfffffffdg121/"]

/-- Packed bitset 4 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask4 : Nat := sunMask% [
  "g24/9bffffffffbg14/bffbg21/dg41/e7fffffeffffffeg15/7g17/eg23/6fffff7fffffefeg124/7fff9",
  "g11/bfffffff7fffff7g22/97g21/b9g142/eag60/effffefffff9ffffdbfbfffag126/eeg21/eg31/eg33",
  "/efeg17/afffffffff76g16/77ffbf7eg29/effffffbfff7g11/7g22/cfdg12/eg14/eg20/eg53/9g16/ea",
  "g28/cdg13/effeffffffbg17/cg13/eff6eg13/efffefcg13/7g17/ddg16/dfdffddfffff5ffffd7fdg121",
  "/dfffdffcg29/e7g17/dg17/7fffff5fffdddffffeg131/ebeffffaeg10/7fffff7fffff3g19/bg21/3fff",
  "ff7ffffeag24/6fffff7g16/bfffff3g12/effffbg267/effefffffefffffeffffffffeg31/efeg10/efff",
  "fffffbfbfffbg473/abffeg13/bag28/aag11/bffffbffffffeg20/affeffffffbeffbg17/bffeg29/efff",
  "fbfbfbfbfffbffffffebg15/effeg35/effffffffeg17/eaf6ffffffffag32/efffefeffffeffffffeg15/",
  "eg36/effffbeg11/eg15/dffddfffag15/bf2fffbf3fffbf7g11/afffffcg29/dfffffffdg121/"]

/-- Packed bitset 5 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask5 : Nat := sunMask% [
  "2f7fbg14/3bfaf89bfffc25faf22ffff8affbf61bfafffffff081fef3ebfff645fefffffff041ffff15fbf",
  "fffffff75g11/3fefffffeffffffff73ffff6ffaff73fffffffbfffbfefffffeffeffbffffffffeffbfffb",
  "ffff77fffffffaffffffff6ffaf0f5fbf74ffffcfff9fffbfbf051fff145fffffffff8eff9fffffffcffff",
  "f5c5fdf6fbg17/1fdff43fdffffffffc5fdf2fffbfe0ffcfcfff8ff3ffaff39fff4cdfffffffff9bff9fff",
  "ffffdfbfaf0aff8fffffff2fdf8fff9g22/19f9f2f7fbf6f7fcfef3fafffbfaf6fffffafdfaf2fffffbfff",
  "9fffffffeg13/bfff2fff9fafffff2fffafffff8fff3fafff1f8ffffffffdffdfffbf8ffffffffdfffffcf",
  "fcg27/9f9ffffffffcdf8fff9ffffc9f8fffffaffffffffddfffff7fbffbbfeffffffffbbfbffb3ffff67f",
  "eff2fffffafffffbbfafffffaffe3faffebffff27fafffbffff73fbff23fafff3fafffbfaf7f7fffffffff",
  "7fffeg13/bfffeg15/bfffffbfef3fffefffffffff7fefbfbfff7f7g11/7fffffffff1f7fff56ffcffffff",
  "fffbg15/767fffbfffff73bfcg13/3effff37ffdfffbg10/effdfffffefff3fcf5fffffddffff7ffffff7g",
  "22/dffffff7ffffdffffffdg11/5g11/5g17/5ffffffdfffdfffffeg17/cfdfffffffffefffffffdfffcff",
  "fff9fffffafffffeg11/efdg21/6f7fffffffffefbfafffbfaf23bfffaaffbf237fffafffbf63bfbffffff",
  "f2f7faf3fbfffaaffafafbg17/7feg223/5f5fffdbbfdf5f3f9ff3bfff975fff137f9ffbbfffbbffff5fdf",
  "dfdfffff1f3fbf7fffff335fdfff9fff373fbff77fffff3fbfff9f9f1f5fdfd9bfdf5f7fdff3ffff115fff",
  "115fdfffffff9bffff5f9fffffbfff9b9fdfbg11/bf9fffd55fdff11g10/11fffffdg16/3fffff9dffff1g",
  "11/bfffff9ffffffbffff9g11/ag17/0dg10/89fffffffffd9ffdfcfff9fffffff89fffff8ff9faaffffaa",
  "fffffbffafffffaf88ff9faefffff8ffffafffffaeffbff9ff8fffffaffcffcfffdfff44ffcfcfbf9fffbf",
  "bf159fff2fffcff6bfff8effff7d9f9fdfffaf9f9f9fffffffa4df9faf9g10/4g11/5bf9fbg13/bg21/bfb",
  "g13/bg11/efffbfffffffafbfbfffffffbfffffffffbfefffffbfafffbfeabfffefbfbfffbfbffbbffffaf",
  "fffaabg17/bfbfbbbfbfeeffffeeffffbfbfffaebfbffabfbffffffffabfbfff7ffff43fffff7ffff7bfbf",
  "ff7fffffff9ff63fffffff9ff7bg10/eff9ffffffff55f9ffffffffc9fdfff1f9fff3fbfff9fff2f7fbf62",
  "3fefef3ffff7ffef233fffffffff2f3fffffffbf63bfffffbfff3b3fbf7fbfffa27fag14/23fafffbfaffa",
  "3fag109/bfffbg11/effbffefa3g10/a2fffffaffbfffffffefffffbfffefaeffffefffefafffffe7ffeff",
  "2ffefffffaff6g11/a3fffff3faff3g11/27faff33g10/1ffeffffffffcdfaffffffff9dfbfff9ffff7ffe",
  "fffbfffffffafff3fef2f7fff6f3fffefbfbfffbfbg25/6fffbfefffff6fffbfefffff6f7fbfafffffaf3f",
  "bfff7fbfff7fffff7fffafffffeaffffeffffffbg10/aag10/aafffffbg11/bg10/eg11/bffffffbg11/ef",
  "fff0f7fdf55bfdg13/2b3fff015fdfffffffabg10/efffff0d1fdf6fffff315fdfffffffffdfdff5ffdfff",
  "7g117/"]

/-- Packed bitset 6 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask6 : Nat := sunMask% [
  "g24/8bg10/7bffff8fffbfebffbfffffff6fdfefffbg15/1f9fffffffbg21/3g17/3g11/3g19/eg17/bfff",
  "bg13/ag121/3ffffff9g18/9g15/9g13/bfff5g11/7fffffff9g31/bfffffdfff3fbfffbfag23/9g21/bff",
  "fffff9g11/bfffff8fffffffffbfbffffffffdffdfffbf9g45/dfdffffffffdffafff9fffff9fbfffffag2",
  "0/bbg17/3g10/bg35/b7fffffbfffffbfffffbg11/bfff7g29/bg25/bfef7fffefffffffff7fffffbfff7g",
  "23/bfffffffffeg31/bffffffbbg21/bfffffffbg27/5ffffffdg150/dg489/3fffffffbg15/3f7fff3f7f",
  "ffffffffbg23/bg11/bfbg11/3g11/bg59/bg58/dffdfffffbfffffff9g17/afffffffffbfffffffcfffdf",
  "effffffdffffafffffafffbffdff8g27/bfbfffbfbfffffff3fffffffbfff8fffff7fff9fffffafdfffdff",
  "ffffffdff9faf9g10/dg12/bfbfbg13/bg49/eg13/bfbfffffffbg455/bg14/bffefabg10/bbffffffffbg",
  "17/efefffffefffefefffffeg37/bfbg45/dg13/bfff9g11/bg11/bfffag19/bfbg25/efffbg13/efffffe",
  "f7fffbfffffefffffff7fbg13/bg41/bg41/bg23/9fffdfffbg15/3f3fff3f7g27/4f5fdfffffff3f7g11/",
  "dfffffffdg121/"]

/-- Packed bitset 7 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask7 : Nat := sunMask% [
  "g22/bf9fffffffffefbfffff9fffffffffbg11/efbfffffffffefffffff9fffffffffbg29/eg14/6ffeff7",
  "ffffffffbg11/efffffbffffffffeffbg17/effffffff6g112/7ffffff5ffffdffffff7g34/dfffff5g11/",
  "7g150/dffdg53/9ffffffffcffag11/bfffffag121/7g57/ef3fffeg11/efffffff7g23/3fffffffffeg26",
  "/6ffffbffffff3ffeg13/3effff37g17/eg16/5ffffffdg11/7g29/7ffffdg65/eg17/eg11/eg11/cfffff",
  "bg11/eg11/eg23/6g11/efffafffffafabffffaaffffabffffaffffff3ffbfffffff2fffff3fffffbbffbf",
  "bg353/3ffffff9ffdf5fffdfffffff9ffffff3g10/9g17/9bffdfbg17/dffffffdg11/3g23/3fffffbffff",
  "f3g17/bg11/bg11/eg17/6g11/bg11/9ffffcfffdfffffff8bfffffag10/affffffbffafffffafeefffffe",
  "fffff8ffffbg39/cfefffbg13/afffeg17/dfdfffafffffdffffffffcff9fbg12/eg16/bg63/eg11/eg11/",
  "bg455/bg14/bffefag21/bg13/bfffefeeffffffffefffffffeffffff6g23/eg44/eg11/bg11/bg29/efbg",
  "21/bg29/bfefffffefffffefffffffffbfffffffefffffffffbg13/bffffffbg22/bbg10/bffffffbg11/b",
  "g22/bg23/1fffdff5g22/a3g22/efffff0fffdfffffff31ffdg14/7ffdg121/"]

/-- Packed bitset 8 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask8 : Nat := sunMask% [
  "g24/9bbffffbg10/9fffbffbbfbg15/bffffdffffbfbfff9f9fffffffbg21/2fffffffeffffffff73ffff6",
  "afeff73fffffffbfffffffffefeff7ffbfffffffffbfbffeag11/afag121/3ffffff9bfffffffff73fffff",
  "fbfff7g11/9g11/df9fff3bg10/7ffffffb9g142/9ffdffffffffbbfbffbg11/bg35/8efafff9fffffafbf",
  "fc8f8g121/6fffefff2g15/6f6fffafefefbf3g15/efefef2fffaf6fefffff7fffffbfff7fffffff6fag13",
  "/3fffafff6feg19/776fefb27fffbfffbf73efbg13/3eefff3f7fbffbeg10/66g15/4fffdffcg11/7ffeg1",
  "4/eg10/67ffffcfffeff6ffeg13/ecffffcg37/efffafefffffffffefefffffffffefffffffcg15/efefff",
  "afefffffffffefcg21/4fffcfffffffff7f9f63ffaf43ffffeaffffea7fffcfffff63ffbfffffff6f7faf6",
  "ebffffbbf9fe89fff4f9fbff51f9g121/4fffdffcffdfffffff6g11/667fffe67fffcfffdfcddfdfcfdfff",
  "67ffff6effff6e7ffffedfff4fdffff67g123/3ffffff9bfdfff3fdf33ffff1f1fff333fffffffff9g13/b",
  "fffbbbfffbfffff7bbfffb99fff5fdffffd9g41/bfffffafffff3g17/ag58/9ffffffafcfffffffbb8ffff",
  "fafffffffffafffffddcfdfffdfafeeffeffefffff8afffa88fffcfcffffdff8g13/efffffffefcfffafaf",
  "afafffffffffafafefffbfffbfffbfff9fdfcfcfafbfffffaffffffcaf9fac8g10/cg16/ag15/efffffffe",
  "fffffffeg21/efefffefffefffafffffafefbfbfffefbfbfffeg451/bg13/23ffef67g10/a2ffffffffbfe",
  "bg14/ef2effff6effefeaffff2ffffff6g16/bfffaffabfffffbfafbbg16/bbg11/bffbfffffffbfffbffe",
  "fffffbbfbfbfbfffbffffffebg15/afffbffa2g11/bfbfffffffff6ffffbg10/efffbfefafbfef7fffaeff",
  "ffab2fbfafffffefffffff7fbg13/affffffaffffffefffeffffffbffffaaefffaeffffaffffffbg11/bg1",
  "0/efefffffffffbfffffffeg15/8fffdff72g15/0b0fff232fffa37g15/efcfff273fffffffff392fdffff",
  "fffffcffff7ffdg121/"]

/-- Packed bitset 9 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask9 : Nat := sunMask% [
  "g24/9g27/bg15/bfffffffffbfbg13/bg21/6g17/7g11/7g17/efeg20/eeg11/efeg121/3ffffff9g10/7b",
  "g10/7g23/dfbg232/cffffffbg11/ag123/6fffeg19/ef6fffbg23/efffefffffff7g25/6feg13/3fffaff",
  "f6g23/7fffbf7fffffffff7fefbg15/efffffffbg31/6ffffffcg14/eg14/eg10/efffffefffeg115/eg41",
  "/4fffdfffffffff7fffefffffdg13/7g37/dffcdg10/d7fdg121/dfffdffcg29/e7g15/cfdfffffffff6eg",
  "11/edg10/eg131/bbfffffbfffffffff7f3fff7f3g46/bbg11/bg47/bfffff3g285/ag23/eg29/efeg11/a",
  "g11/bg571/affebfffffbffffbg17/bg35/bffbfffbg10/ebg15/afffbg17/bfffffffff7ffffbg10/efff",
  "bfefafffffffffeeffffffffbfag15/bg13/effffffeffffffefffeffffffbg11/eg54/eg15/8fffdfffag",
  "15/0f0fff3f3fffbf7g15/efcg37/dg121/"]

/-- Packed bitset 10 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask10 : Nat := sunMask% [
  "g24/9g17/9fffbfffffbg31/9fffffffffbg21/7fffffffeg14/6ffeff77g19/eg20/eg14/eg121/3fffff",
  "f9g10/73g10/7g23/dfffff3bg161/dffdg62/cffag17/ag121/7g57/ef3fffeg27/7feg13/3fffffffffe",
  "g19/777fefb27fffbfffff73g16/3eg23/eg16/4ffffffcg11/7g28/e7ffffcffffffeg64/ag11/eg11/ef",
  "ffffffdg21/ag11/efdg21/6g15/bf6fffaffbffffeaffffea7fffefffff63ffbfffffff6f7fff6efffffb",
  "ffbfeg137/effffffcffdfffffffeg11/66ffffe67fffcfffdfcddfdfcg11/6fffffeefffffedfffcfdfff",
  "f67g123/7ffffff9ffdfff7fdfffffffdfdfff737fffffffffdg18/bg17/9dfffdfdffffddg53/7g285/ag",
  "23/eg29/efffffefffeg11/efbg465/bg14/bffefeg21/bffbg14/efffffffefffffeaffffaffffff6g23/",
  "ag11/bg17/bg11/bg14/bffefffffbffbg139/effffffag10/eg11/eaffffefffffeffffffbg11/bg10/eg",
  "35/dfffdff7g16/cbdfff637g21/efffff6f7g10/9ffdfffffffffdffff7ffdg121/"]

/-- Packed bitset 11 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask11 : Nat := sunMask% [
  "g24/9bg16/9fffbffbffbg15/bffffdg20/bg21/3g17/3g11/3g19/eg17/bfffbg11/bfag121/3ffffff9g",
  "10/7bffffffbfff7g11/9g11/dfbg22/b9g208/cffefff9fffffbfbfffffbg121/7fffeg25/bg27/eg15/7",
  "fffffffff7g23/3fffafffffeg27/7fffbfffbf7fffbg23/bg31/4ffffffcg29/eg10/efffffcg23/edfff",
  "fcg65/efffffffdg15/eg17/eg23/6fffeg13/6fffefeg13/7fffeg36/ddg135/cfffdffcg10/eg18/e7ff",
  "fcfffdffddfffcg11/effffffe7fffffdfff4fdffffeg132/bg15/7f7fff7f7g47/bfff7fffffffbg53/3g",
  "17/bg267/bg67/bfffffffffbfbg477/abffefeg11/bag38/effbffff2ffffffeg16/bfffaffeffffffbfb",
  "fbg17/bg30/effffffffbfffbg11/bg15/afffbg17/bg25/efffbfeg11/efffffff7fbfafffffeffffffff",
  "fbg13/affffffeg10/eg23/affffffbg34/bg23/9fffdfffbg15/0f1fff3f7g21/eg19/7g11/dfffffffdg",
  "121/"]

/-- Packed bitset 12 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask12 : Nat := sunMask% [
  "g24/9g27/bg41/bg51/7g55/eg121/3ffffff9g11/bg34/dg168/9g11/bffbg14/bg35/8g20/bg121/6fff",
  "eg19/eg11/bf7g15/efffeg33/7feg121/6ffffffcg14/eg25/6fffffefffeg99/dg57/eg18/bffbffbg11",
  "/ag28/effffffbffbfeg15/bg121/7fffdffcg29/e7g15/cfdfffffffff6eg11/edg135/7g18/bffffdg48",
  "/bfffff9g66/7g285/ag23/eg29/eg597/affag11/bg17/bg14/bg20/bffbg139/effffffeg17/bg86/dg2",
  "1/dg29/dg19/dg17/dg121/"]

/-- Packed bitset 13 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask13 : Nat := sunMask% [
  "f4f118f4ff004ff302f7f7b3cdff8ce6f36b44ff4004f102f5f11fddff883efb2204fff014f14fffffff0f",
  "f70ff6f7a2ffffff54f5d5fffffff0f12849f32affffff00f324a2f36b62f36a01f100f1f1f8c8f98819f1",
  "1188f9fa00f11088f98a8ff30000f5218bffc810f11084f118f4ff08c5f30affffff84f30daef7eaf5ff5d",
  "d5f119fff988ccffc8ccfd6c84f3f8ffffff8cf98b8ff30895f5598fff99d4f54c13f35ff1ff11d9fb9ff3",
  "f7bf3ff355b3fbfff9f3f1fffffff5f75ddffb9919f31511fbf11ff311fdffdf5ff75511f7119bff9911f3",
  "11aefbbafdfd88cdfb8efcfdaf8cfbcdaefbfecef9c89ff988fdf988effbea8ff9888cf9f88cfb888cf98a",
  "affbaa8cfd888fff889df988f8f9f8f9f999ffffcefaffaaf8ff8cfffffff8f9c8f8f988f9f98ff8f9f8ff",
  "f988f8f9fcf8f9aaf9fd9bffff8ff8fd88ffffd9fdfddd58ff10f8f108dff74ff8f5f218f305fef76e58ff",
  "587af322fbff88d8f98898f30018f1ffffffff9ff98a1ff7001afd0ffbff8818f10f2ffd12ffff22g10/af",
  "cfffdeffffff4ff95f0fff0fffff0acff98a2ffb02fffdf6fffd46dff9fb5fff130ffd02ffffff1ff90218",
  "f150f0f1c0fffffff0f5e210f344b2f76a50f14014f1f4f3f36af8f9c81ff1f110f1f015f15198ffca3ff3",
  "5110fd40bbffc81ff15000f912f8f98afffffff2fda2f2fb2ea2fb6ac0f94220f9f6f3f90fc9ff8a08f902",
  "82f9f220f902ffffff4fff4622ff2f9bffbbffffff00f9fff0fff241fbf3f0fdf20ffbf4eafffa62fbf600",
  "fff0f3f9f8caf9f808f9f9f0f9f140f9fff8f9fa0ffbf001fdf18bfff810f9f066ff76ffffff63fb22feff",
  "a222fff6aafbfa62ffe22ffb22f3ff2affffff2bfbf22afbf222fb22aafbbf2fff2222ff2fabffaab2fbe2",
  "04f910f5f991f5fb33f5fdbb04fb14e6ff6e46f96004f940f5f908ccfd888cf90014fbf004ff088cf98b0f",
  "fb0004fd088fff889cff8822f332f0f100f1f382fff5e2f4f744a2f36a40f14000f900f1f148c8f9a989f1",
  "0044f5f4a2f322faf98a0ff3f000f5f0abffaa55f15100f3g15/6f5ff89fb8fb3f37f45f14f02f30ff1f10",
  "fc8f98f08f12f20f1ff32f10fc8f98f0ff70fccfdcf9fff9f14f10f11ff35f1ff1551ff17f3ffb719ff95f",
  "3ff7fd1ff7f11ff35f3ff3fd9fffd99ff9d13fff551ff1599ff9fffffff99fffddbff9d11ff1516f11ffff",
  "1014bf303f2f5a3ffffffe3f36bfff14f03f1f3fbfbabfaf9890af10182fff146ff458af98bffffff02f50",
  "f8bff8993f53140ff14f1f13541f306f0f5f600f725a2f36e40f14420f305f1f10cc8fd8caaf32600f3f4f",
  "0f10488f98effffff00f5048bff8c10f144ecfddcf8fd8cc9fb9ef8fdee88fbcdaafbeec8f9cefffffffff",
  "98cc8f99c99f99d88fdfdfcf98c88fd8e9ffbfd8afd9c8bff8e98f99cacfd98f4f98f45fb8ff4ffa244fbc",
  "4g12/8cf988f5f988ccf9d84cfdc404f9f036fba39df9fb0ffb8084ff828fff8fd4f98f88f998f8f988c9f",
  "b8af8fdfaf8ff8cfafbebc8f9f8fffffffbff88d9ff998af98889f9f8c8f9c8c9f98aaffba888fd88abffa",
  "ag114/00f110f8f500fffffff0ffa200f326afffea40f5402ff100f3f32ef8f98819f11100f1f802f10088",
  "fffa0ff30020fd209fff9998f98a04f1f0fff9c845fb42f4f5f304f344f6fb6af4f14804f54ff5f159ccf9",
  "cc0cf14104f1ff84f160dff9db4ff74644f5408fffcc34f36211f113f8f1f279f302f0f5a314f706b2ff6a",
  "54f756f8f112f3f10af8f98a1af14232f3f254fd46d8f98f1ff34210f5029bg11/afbfbfafbfafbfbaffbf",
  "fbbfeffeefffffffbfffbfffbaafbfbbafffffffffbaafefffefbfbbbfffbbafffbaafaffabfbffbafafba",
  "a3ff332fff32f4ff3f2fff5a20ff3f4eff36afff9c8fffffffff108cff9880ff1004ff5ff0ff10fffffff8",
  "ff3000ff581dfff991ff10800f1dff0f1f145ffcff4f5ef00ff8fa2f3ebcff1cf00ff81f1f189c8f98df8f",
  "f8900f1f14ff181ffffff0ff38140f5f38bff8f10f5c150f110f0f72449f302f8f5b248f384eafbea60f94",
  "040f700g12/4cf100ffffff50f504c8f98acff30f46f50fdfff995ff13188f9d8f8f9c8c9fbcff8fdea8ff",
  "bccg12/98f9c8f9f9c8efffeec8fdc8f8fff8c9f9c88af9cf8fffc888fdcd8bffc898f9c8"]

/-- Packed bitset 14 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask14 : Nat := sunMask% [
  "f4f110f4ff004ff302f7f7b38cfb8ca6f36b44ff4004f100f5f10fccff882ef32204fff004f10fffffff0f",
  "f30ff6f722ffffff54f545fffffff0f10041f302ffffff00f304a2f36b62f36200f100f1f1f8c8f98819f1",
  "1188f9f800f10088f98a0ff30000f5018bff8810f10084f118f4ff08c5f30affffff84f30ca6f36af5ff59",
  "95f119fdf988ccf988ccf54c84f1f8ffffff8cf98b8ff30895f5198fff89d4f54c11f31ff1ff11d9fb9ff1",
  "f7bf1ff315b3f3fbf1f3f1fffffff5f75ddffb9919f31111f3f11ff311fdffdf5ff75511f7119bff9911f3",
  "11aefbbafcf988cdfb8afcfdaf8cfb8caefbfaccf9c88ff988fdf988effbaa8ff9888cf9f88cf9888cf98a",
  "affbaa8cfd888fff889cf988f8f9f8f9f999ffffcefaffaaf8fb8cfffffff8f9c8f8f988f9f98ff8f9f8ff",
  "f988f8f9f8f8f988f9f99bffff8ff8fd88ffff99fdfddd18ff10f8f1005ff74ff8f5f218f304fef76e58ff",
  "403af322f9ff08d8f98818f10018f1ffffffff9ff98a1ff30018f50f9bff8818f10f0ff912ffff22g10/af",
  "cfffceffffff4ff94f0ff90fffff0acff98a0ff902fffdf6fffd469ff9fb1ffb130ffd02ffffff1ff90210",
  "f150f0f140fffffff0f5e210f344b2f36a50f14010f1f0f3f36ad8f9c81ff1f110f1f011f15198ffca1ff3",
  "5110f5409bffc81ff14000f912f8f98afffffff0fda2f2fb26a2fb6a40f94200f9f2f1f90fc8ff8a08f902",
  "00f9f200f902ffffff4fff4622ff2f9bff9bffffff00f9fff0fff041fbf2f0fdf20ffbf4a2fffa62fbf200",
  "fff0f1f9f8c8f9f808f9f1f0f9f100f9fff8f9fa0ffbf000fdf18bfff810f9f066ff76ffffff63fb22f2ff",
  "a222fbf6a2fbfa62ff622ffb22f3fb2affffff2afbf222fbf222fb22aafbaf2fff2222ff2fabffaa32fb22",
  "04f910f5f911f5fb13f5fdb304fb04e6ff6e44f94004f900f5f908ccf9880cf90004f9f004f9008cf98b0f",
  "fb0004fd008fff889cff8822f332f0f100f1f302fff5a2f4f744a2f36a40f14000f100f1f108c8f98908f1",
  "0044f5f422f322f8f98a0ff3f000f5f0abffaa11f11100f1g15/0f5ff88fb8fb3f37f40f14f00f10ff1f10",
  "fc8f98f08f10f00f1ff00f10f88f98f0ff30fccfdcf9fff9f10f10f11ff15f1ff1551ff17f1ffb711ff15b",
  "3ff7f51ff5f11ff15f3ff3fd9fffd99ff9d11fff511ff1599ff9fffffff99fffd9bff9d11ff1502f11ffff",
  "10143f303f2f5a3ffffffa2f36bfff14f02f1f1fbfbabfaf9890af10102fff146ff458af98bffffff02f50",
  "f8bff8913f11100ff14f1f11541f306f0f5f600f305a2f36e40f14400f105f1f10cc8f98c2af32600f1f4f",
  "0f10488f98effffff00f5048bff8c10f104ccfddcf8f98cc9fb8ef8fdae88fb8daafbeec8f9ccfffffffff",
  "98cc8f98c99f99d88f9fdf8f98c88f98e8ffbfd88fd8c8bff8c98f98c8cf998f4f98f45fb8ff4ffa204fb8",
  "4g12/8cf988f5f988ccf9884cfdc404f9f026fba39df9fb0ffb8004fd808fff8f14f98f88f998f8f988c9f",
  "b8af8fdfaf8ff8cfafbebc8f9f8fffffff9ff88d9ff9988f98888f9f888f98888f98a8ffb8888fd88abffa",
  "ag114/00f110f0f100fffffff0ffa200f304afffea40f1400ff100f3f32af8f98819f11100f1f000f10088",
  "fffa0ff30000f5009fff9998f98804f1f0fff9c845f342f4f5f204f344f6f36af4f14004f14ff5f159ccf9",
  "c80cf14104f1ff04f1409ff9db4ff74404f5408fffc814f14011f113f0f1f251f302f0f5a210f306b2ff6a",
  "54f546f0f102f1f10af8f98a18f10232f3f254f54698f98f1ff30210f5029bg11/afbfafafbfafbfbaffbf",
  "fbbfeffeefffffffbfbfbfffbaafbfbaafffffffffbaafefffefbfbbbfffbaafffbaafaffabfbffaafafba",
  "a2ff332fff32f4ff3f2fff5a20ff3f4aff36afff9c8fffffffff108cff9880ff1004ff5ff0ff10fffffff0",
  "ff3000ff5019fff991ff10000f19ff0f1f145ffc7f4f5ef00ff85a2f3eb4ff1cf00ff81f1f189c8f989f8f",
  "f8100f1f10ff181ffffff0ff38100f5f18bff8f10f18140f110f0f10041f302f0f5a240f304eafbea40f14",
  "040f100g12/48f100ffffff40f100c8f98a4ff30f40f50fdbff995ff11188f9d8f8f9c8c9fbcff8fdea8ff",
  "bccg12/88f9c8f9f9c8efffee88f9c8f8fff888f9c888f9cf8ffbc888fdc98bffc898f9c8"]

/-- Packed bitset 15 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask15 : Nat := sunMask% [
  "fffff8g16/bbdffffcffffefdffffc9fffbaffffbg11/eebffffadfffeg17/aag24/efffeeg13/6ffefe6f",
  "ffeeg17/7ffffffefffeg11/eg10/effffffff6fff6ffffb9fcffafcdffebffffff8efffdfeffefffffffd",
  "dffb9g13/cffedeffffbffffffbcfffbffffff9ffff9g12/3ffffff1ff7fd9fffff3ffbfbg29/dfffbffff",
  "fff3bffff9fffbg26/3g117/8f9ffbffffffffbffbbfefffcfffffff9fff9faffbbg17/dfffffef8ffaff9",
  "fffbg10/a9fffffffdg112/6fff7g19/eg11/eg17/efffee2fffabfffff6g18/3fff22g10/eag108/6ffff",
  "efcg11/7fff6fffffff6fffffffffefdg10/cdfffffdffffeffff6ecg57/afffffcg11/efffffag60/6g11",
  "/77ff73ffffa7fffffffaffffeefff2fffffaffff3affffff2ffffa2afff2bbffbfbg11/7fff2ffffffff3",
  "fff3g108/6fff7efcg15/efffffff6fffff4fff4ccfffcffff7cccffffedfffe6efff6eefffefeg10/7fff",
  "f6fffffff5fff7g108/3fff7ff1ff7f73ff77f3fff79bfffdf3ff7fffffff99fffdfffffff9ffffb9fffdb",
  "ffff7d9ffffb9g10/9ffffdfffffff1fff7g17/3g13/bg11/bfffbfffffbfafffbfafffbg13/bfffbg19/b",
  "fff3fffffff1ff3fc9ffefffffffabfffdf3ffffc1ffffabffffffff6dc9ffafefff6e2bfff6f9ffadb9ff",
  "feffffff5fff64fffffff1ffe6g10/efebg10/8affffffffefd9g16/c8ffbfb9ffbfabffffffffbfb8g10/",
  "9g12/8ffffaffffefeffafefffefffffffeeg26/aeeeffffefffeefefffefeffefbg11/bffffefffffffeg",
  "440/3bfbffffffff76f3ffa3fffffefeffeffffffffaffbaffffaafafffa3fff6a3afff2fefffffag10/3g",
  "24/ag11/bfffbg13/bfffffffffbffffbg11/bafefffefbffbffffffag11/bfffffffbffeeg108/affffff",
  "affffeg11/bafffffaffffefffffaafffbfffffbfbfffffbfffbffffffeg22/bfffffffeffffdffff8f2ff",
  "7ffffffffbfff3cafffdffffffe0fff0c8fff8g12/6cff78ffffffd8fffcg12/dfff7g12/3affff8faffef",
  "fbffeffbffeaeg22/9g10/eeeaffe8fafffffbfffdbag14/edfffffffbffff"]

/-- Packed bitset 16 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask16 : Nat := sunMask% [
  "g29/dg64/bg29/eg20/6g56/eg121/3ffffff9fffff9fffffbffbg35/bg164/9ffbffffffffbffbffefffd",
  "fffffffbg56/bdg120/6g23/eg29/efffef2g33/eg121/6ffffffcg11/7g34/eg82/dg301/dg29/7g16/ef",
  "ffffefffff6g149/3ffffffdff7ffffffff3fff7bffffdg36/bffff7ffffffb9g45/7g97/bg16/ag11/eg1",
  "7/efffefefffeffbg11/bg14/eg121/afffffffffafffffefffffffeg29/efffffefffeg590/ag11/bg17/",
  "bg178/bffffffbg28/eg81/7g12/7g17/7g22/7g29/7g121/"]

/-- Packed bitset 17 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask17 : Nat := sunMask% [
  "fffffcg16/bffffffcg11/cg22/effffffeg22/aeg24/efffeg14/6ffefe6g22/7g22/eg10/eg17/bffcff",
  "affdffeg12/dfeffeg29/eg43/3ffffff1fffffbfffff3ffffbg41/7bg35/3g119/dffbg11/bg20/eg21/d",
  "g37/dg172/3fffbffffff6g22/eg11/eeg108/6ffffffcg11/7fffefffffff6fffffffffefdg10/edg10/e",
  "ffff6g59/efffffcg299/eg31/dfffdfdfffdg23/eg23/efffffffdg112/3ffffff3ff7f7ffff7f3ffffbf",
  "fffdf3ff7g20/bffffbffffdfffff7fffffffbg10/bg12/1fff7g17/7g13/bg47/bg23/bg11/9ffbg18/df",
  "bfffffbg17/9ffbfffffff7ffff7g60/aeg11/bg16/eaffbfffffbfeg23/bg12/8ffffbffffffeffag14/e",
  "g26/eefeffffffffeffffffeffffffbg16/eg559/eg59/efffeg11/eg132/bffffffaffffeg18/ag23/bg4",
  "7/efffffffffef6ff7ffffffffbg17/0fff4fcfffdg17/dg28/7g12/7fffffffaffeffbffeffbg38/effff",
  "fedfag11/bg14/effffffffbffff"]

/-- Packed bitset 18 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask18 : Nat := sunMask% [
  "fffffdg16/bfdffffdg12/9fffbfffffbg13/bg27/bg29/eg14/6ffeff6g56/effffffff6ffffffffbffcf",
  "fffcdg10/8efffdfeg10/ddffbdg30/bcg10/bg17/3ffffff1ffffdbfffff3g34/dg17/bg150/dg14/bg50",
  "/cffbg17/bdg120/7fff7g55/3fffag29/ag121/6ffffffcg11/7g23/dg10/cdg16/ecg63/dg294/6fff7f",
  "fdg23/7fffff7fff7cdfffdffff7dg12/6ffff7eg17/7ffff7fffffff7fff7g108/3fff7ffbffff73ff77f",
  "3ffff9bfffdf3ff7fffffff99g11/bffffbbffffbffff7fffffff9g10/9ffffdfffffff3fff7g17/7g13/b",
  "g11/bg11/afffffag41/bfff7fffffff9ffffc9ffefffffffabfffdfbffffefffffabffffffffeff9ffafe",
  "fffeffbfffff9fffdb9g38/efeg21/effbg16/efffbffbffffabffffffffbg13/9g12/affffag11/eg11/e",
  "g29/efffffefffeg11/efbg576/ag11/bg17/bg26/bffefffffbffbg139/affffffbffffeg12/bfffffbg1",
  "0/abg11/bfffffbg10/eg35/dffffff7ff7ffffffffbg16/e3fff7c9fffdg12/6fff7ffffffff9fffdg12/",
  "dfff7g12/7g108/"]

/-- Packed bitset 19 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask19 : Nat := sunMask% [
  "fffff9g16/bbfffffdg11/dg24/bffffbg22/bbg28/eg20/6g29/efffeg11/eg10/eg18/9fcffaffdffebf",
  "ffffffefffdg17/dg16/eg18/bg24/3ffffff9fffffbfffffbffbfbg33/bg164/9ffbffffffffbffbg14/b",
  "fff9feg35/dg14/b9g180/3g10/eg23/ag120/6ffffffcg11/7fffeg19/dg10/edg81/cg17/eg276/effff",
  "eg31/dfffcfdfffcfffffeg12/effffeg23/eg120/3ffffff7ff7ffffffff3fff7bffffdg36/bffff7ffff",
  "ffb9g10/bg96/bg35/1ff7g18/dfffffff7g15/dfbffffffff7f3ffff7g18/7fff7dg120/bffffeffffag1",
  "3/eg28/eefffffefffeffffffeg18/bffffeg559/ag11/bfffbg13/bg33/eg11/ag132/bffffffbg16/bg1",
  "1/eg16/bfbg39/bg17/af2ff7ffffffffbfff3fefffdfffffff0fff0fcfffcg46/7g20/affeffbffeffbff",
  "faeg22/dg10/efffffeffag10/bbg14/eg13/"]

/-- Packed bitset 20 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask20 : Nat := sunMask% [
  "ffffbcg10/beffffbfdffffcffffefdffffc9fffafffffbfffffffbfffeffffffebfffefffffff9fffafff",
  "ffafffffffdffffdfffffff8ffed49ffaeffffff88ffffa2ffef62fffe83ffa5ffffffcfffae19ffb5ffff",
  "ff20ffb4bcfffedffff54fffe5ffffff10fff495ff3ff4fffdcdff3effffff9dfffdfeg27/edcff7ffffff",
  "effffffbcffffffff3cbfff7fffffbfffffff77fffff5ffffdffffff7g11/7g17/dffffdfffff5g11/7g11",
  "/5g17/5fffffefffbeffffedefffaeffffaf8fffffafffffeffffc9fffbdffffffefffee8fffadfffffebf",
  "ffacbffffeffffae8fffacffffacdfffecfffffffdfffdfffffeffffbeg19/effbffdffbg11/bdfefffefc",
  "ffbg24/dfdfffdf9ff3df8ffedfffffffbfffff8fffffeff6ff9fffffaffa7fbffacffffaef8ff6ffag15/",
  "effff24ffff2fffffacf8ffaf7fff7g31/7fffff3fff3fffff2effffff3fff27fffff6ffff66ffffff7fff",
  "f7ffffafffffff3fff261dfffff0ffe5fffffff3g10/b2ff6f50fff414fff5f3ff6fffffeeg12/35ff75f9",
  "fffe3fff751fff7cg10/740bff3ff8ffeffffffff7ffaeffffffe6ff6fcffff631fff7f3ff2fcfffaff8ff",
  "27fffff6a0ff2fffffff4fff66g29/76g10/effffffefffff6ffff74g11/cfffffag11/6g11/2ffff60fff",
  "f7g12/67ff7fffffffefffafffffafaaffffaaffff62ffff2fff6ff3ff6fffffff2ffffffaffff22ff6fba",
  "ffff3fff3f6fff2fffffafbaffefe7ff7ef5fff5f5ff77f7ffffeffffeeeffffd6fff5c4ff6df5ff6ccfff",
  "feccff75fffff6f4ffecfdffffffff66dffffdffffecdcffec67ff7ef4ff75f5fff6fffffeffffffe6ffff",
  "44fff544ff75f5ff7dcg12/efff6e6ff76feffff4ffff44ffff4ffffff57ff75g217/7fffffffff7fffff7",
  "f3g11/bg11/3fff7fbg11/bg11/6fffffag23/bfff7fffffff9fffdc9ffeeffffffc8fffdfaffefc8fffea",
  "affeffbffaeffffaeaaffaffafffef8ffadfcfffeg16/bdg13/effeffffffffbffff8affffafffefcag14/",
  "bfefffbffbffbffafffffeffbfbaffff9fffff8fffbfffffafdbffbfaffffcffffff4fffbfffffffcffffc",
  "g12/8fffadffffaccfffff6fffe7fffff63fffa7g10/bcfffffeffffafdfffbf89ffbcf8ffedc9fffeffff",
  "fef8fffcffffefc8fffcfffffffbfffcdfffbf8affadffffffecffecfdfffeafffac8fffacffffaeg114/a",
  "bfffefaffeg11/eeaafffeffffffeffffeaffffffbffeeffffeebbfffffefffeeeffeebbffffafffeeafff",
  "eeffffffbaffee1ffffcfffffddffffeffffff9ffffcffff6ffffffdffff6ffffffddfffee5fff65ffffff",
  "bfff6g12/6ffff64ffffec3fff7611ff3ffffff77dff66f7ffaf9ffffeb2ffff54fff6f8ff3ff3ff6effff",
  "ee1aff67fafff6f6ff66ffffff5fff6e1g24/effffffffeffffffffefffeg23/eg10/affefffeffffbffff",
  "ffeffffeg11/beffffeg109/abfffffaffffeg17/aag10/aafffffbffffeffffffbg10/eg11/bfffffeg12",
  "/effff55ff7ef0ff7dfffffffbg10/eaffffe8fffc40ff75g12/4cff75ffffff70ff74f9g10/5fff7fffff",
  "fdffff77f9fffcf8fffdf9ffeffbg29/bffeeffffeef9ffedfafffff9ffeffbfffffffffdffffedfffffdf",
  "affec"]

/-- Packed bitset 21 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask21 : Nat := sunMask% [
  "g22/bfdfffffffffefffffff9fffbfffffbfffffffbfffeg11/efffffff9fffffffffbg29/effffffffeff",
  "fff6fffff6ffffffffbg11/efffffbg11/bffeg14/effffffff6ffffffffbffcffffcfffbfffffff9fffff",
  "feg28/dcg16/bcg10/bg17/7ffffff5ffffdffffff7g34/dg168/dg14/bg41/bffffffffcffbg26/dg112/",
  "7fff7g55/3fffag11/6g17/ag11/eg109/5ffffffdg11/7g29/7ffffdffffffdg11/5g46/eg23/efffffcg",
  "11/cfffffbg11/eg11/efffff9g17/6g11/efffafffffaffffffffaffffe2ffffaffffff3ff7fffffff2ff",
  "ffffeffffbbffffbg137/6fff7ffcg23/6fffff6ffffcffffff5ff7g19/e6ff7ffeffffcfffff7g12/7g23",
  "9/3g11/bg11/bfffffbg11/bg11/eg29/bg11/9ffffcfffefffffffeafffffaffffeaffffaafffffbffaff",
  "fffafeeffeffefffff8fffffcg38/eg23/effag16/efffbfffffbffffffffeffbfbbg10/9g12/bffffbg15",
  "/bg47/eg11/eg11/bg455/3g11/7ff7ffag20/affbffbffefffffff3fff6ffeffffffff7g13/bg24/eg56/",
  "bg11/bg29/eg109/effffffeffffeg18/eg10/eeg28/eg30/effff5ffffff4ff7ffffffffbg22/cag16/4c",
  "ff7ffffffff0ff7g13/dfff7g20/effffffffeffbg38/efffffeffffffffbfffffbg14/effffffffbffff"]

/-- Packed bitset 22 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask22 : Nat := sunMask% [
  "fffffcg16/bffffffcg11/cg22/effffffeg22/ag25/ebffefffffffedfffff2ffefe2g35/9ffb7fffffeg",
  "10/effffffff4fff6ffffbffeffffeffffeg13/eg29/efffffffffeg36/7ffffff5g100/effffeg18/eg16",
  "/cg18/effffdfffffeg17/efffffeg11/efffffffdg14/beg19/eg21/dfffffefdffbg26/dffffffff7fff",
  "ffeg23/6g17/ecffffaeffff6g18/effffeeffff2g11/ef7fff7g47/6effffff7fffaffffff6ffff77g16/",
  "ag11/e6g108/6ffffffcg15/efffffff6fffffffff6g19/dfffffffff6f5g57/eg84/7fff7g11/eg14/aff",
  "fff6g14/efffffff7ffffffafffff3ff7ffbg10/7fff2ffffffffaffeg114/efcg23/efffffcfffdfcfffd",
  "g19/efffefffffffefffffffffefffffcg245/7g208/eg13/eeffffffffefeag16/efffbffbffbffbfffff",
  "fffbffbg23/bg56/eeg10/effffff6fffff7g11/efffffeg457/dff6fffffaffffffef2g11/cffffffffee",
  "ffffee7fff6ffafff6f7ff7g11/ee7g24/eg45/eg13/efffeffffbg29/eg116/eg23/eg71/efffffffffef",
  "6ff7g26/cfffcfcfffdg13/cfffdfffffff1ff75g16/7g12/7fffffffafffffbffeg41/eefbfffdfeg11/b",
  "g14/edfffffffbffff"]

/-- Packed bitset 23 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask23 : Nat := sunMask% [
  "fffdfag10/efffffbbfffffcg10/eafffdeefffbffffffafffffeefffff8g22/aag11/dfffffffffdffeff",
  "feg14/6ffefe6fffff5fdeg14/dfdf7fdfdfffffffffdfdfeg10/efffffff7cfdf6fffffafcffa8g12/aef",
  "bfdfeffeg10/dfdfff9f8fffffffeffeeedfbf8ffffffaffbfbffffffbffff9g12/3ff7g18/bfbg33/bfff",
  "ffff77g11/dg10/bg11/bdffffbffbfffffdfcfffffffffdffaffbg11/dg23/dfcfffdfcffffffeffdg13/",
  "cffffffbffdfcfffffffffbbbg10/bg14/efffafffffffffbfffffbfag34/bbg12/7ffffffff93g13/bffb",
  "ffffff7ffffffdffff77fffff9fff9bbg18/bffdfbg10/3fffffffbffdffbffffag34/7g12/ag10/33ffff",
  "f6fffffffffbfbg11/affffff7fffe6g108/6ffffffcfdfefffffffffdf6fffffff6fffffffdfff5fdf7ff",
  "ffffedfffefdfdffeffdf6g39/9fffffffafffbfbfffffefffbfcg17/efffdg17/9g13/ag240/bffbfeg16",
  "/effefffcfffffff8ffecfcffecfffbfag13/cfffcfffffffag10/bffff8fffffffdfffdg108/3ffffff3f",
  "f777g10/7bffffdf7ff7g20/bfffff9fffdfffff5ffffffbbg10/bg11/31fff7bff3fffffb27fff37g26/7",
  "f7f7fffffffffbaffff7ag13/bbfbg12/2fffffffbbg11/9f9bdf9fbfffff7f7fffffdfff7fff3ff777ff7",
  "fffffffffbffbffff77777f7f7g18/7fff7dffffffbffdf5g23/eaefffdg24/eafbbfffffffeffffdfffff",
  "fa8fffeffffffbg12/8fffcbffdfffcffag11/bffefbfdg16/ecfff9fcfcf9fefeffeefcfdfcffffffbdf9",
  "ffffffffbfffaefffffffcfdg241/eeefbfefffffff1fff47ff5f4fff3fefff9fef9fdf764f5fcffffffa8",
  "fffeffffff3ffff4ffffffbafffeg111/3fbfff3f2f9f36ffff7a3fffffefeff6ffffffffcf77efffffafe",
  "fbeaffff6afafff2fffffffffbg29/bfffafbfag10/bbfffffefffffffbg13/bg15/efffefffffffffbfbg",
  "19/ag112/bffbfffefbfbeg11/bffffffeg21/beefbfffffffbeffbfbg23/bffffffbefffbfffffaf6f77f",
  "fff37afffdf3fefbfdfffffff4ff70f4ff74g13/cg17/8fdg12/7g12/3fffffffaf9e8fbffeffffdfafffb",
  "g17/dfdfffbfeffffeffafde8fafff8ffffffabf9g12/edffffffbffffd"]

/-- Packed bitset 24 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask24 : Nat := sunMask% [
  "fffdfbg17/bfffffdg21/bffffffbg12/9g22/bbg11/dg12/efffeg19/e6ffffffffeg18/7g52/ag14/efb",
  "fdg15/dfdfff9fdg10/effffffdfffffffffbg13/dg12/3ff7g18/bfbg33/bg166/bbg11/bg18/bg52/bbg",
  "120/bffffag59/bfffff6fffffffffbg13/affffff7fffeeg108/6ffffffffdg11/df6g15/dfffffdfffff",
  "fffeg11/effff6g39/9g11/bfffffffefffffcg17/efffdg272/bffbfeg16/effffffcg11/dfffffdfffbf",
  "ag17/cg18/bffffag11/dg108/3ffffff7ff7g12/7bffffdg35/dfffff5g18/bg11/77fff7g10/6ffff37g",
  "40/bafffffeg14/bfbg12/3g20/bf9bg10/7f7fffffdfffffff3g17/bffbfffff777ffff7g18/7fff7dg11",
  "/5g24/aeg28/eaffbfffffffeg11/aag10/bg12/effffbfffffffffag14/efbg23/bfefeffffffffeefeff",
  "fefffffffffbffffffffbffffefffffffeg547/bfffbfbg12/bbg13/bg13/bg15/efffefffffffffbg21/e",
  "g112/bffbfffffbg14/bg28/bfffbfffffffbeffffbg23/bg17/af7f77ffffffafffff3fefffdfffffffef",
  "ff8fefffcg46/7g12/7fffffffbfbfffbg13/bg39/ag10/abf9g26/"]

/-- Packed bitset 25 in the quad geo3r08pos x certificate. -/
noncomputable def certificateQuadGeo3R08PosXMask25 : Nat := sunMask% [
  "fffffag16/bbfffffcg10/eaffffeg17/eefffffag22/aag11/dg12/efffeg14/6ffefe6fffff5ffeg18/7",
  "g28/efffffff7cfff6fffffffeffag20/effeg29/eg43/7g65/7g65/eg40/cfffffeg23/eg11/eg10/bg11",
  "/bg18/bg76/bg23/7ffffffdffff77fffffdffffbbg34/3g18/ag34/7g23/bbfffff6g23/bffffff7fffe6",
  "g108/6ffffffdg15/efffffff6g11/5fff7fffffffdfffeffffffeffff6g59/efffffcg316/eg14/8ffedf",
  "cffedg19/efffefffffffag15/afffffffdfffdg108/7ffffff7ff7f7g16/df7ff7g30/dfffff7g30/75ff",
  "f7g10/2fffff7g41/afffffag14/bg14/2ffffffffbg136/eeg28/eaffbfffffffeg12/9g23/8g11/effag",
  "11/bffeg20/effffffffeffffffffeefefffeg23/efffffffeg441/bfffffffdff6fffffabfffffffeffef",
  "fffffffcff7ffffffffeffebffff6bfafff3g43/eg59/efffeg31/eg119/eg23/eg23/efffffffffbfffff",
  "bg23/bfffffffefffffffffaf6ff7g12/bg13/4ff70f4ff75g31/9g14/7g12/3fffffffafffffbg53/ag11",
  "/bg28/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R08PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R08PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R08PosXMask2
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R08PosXMask3
private noncomputable def m5 : Nat := (sunMask% ["g3240/"])
private noncomputable def m6 : Nat := certificateQuadGeo3R08PosXMask4
private noncomputable def m7 : Nat := certificateQuadGeo3R08PosXMask5
private noncomputable def m8 : Nat := certificateQuadGeo3R08PosXMask6
private noncomputable def m9 : Nat := (sunMask% ["g3240/"])
private noncomputable def m10 : Nat := (sunMask% ["g3240/"])
private noncomputable def m11 : Nat := certificateQuadGeo3R08PosXMask7
private noncomputable def m12 : Nat := (sunMask% ["g3240/"])
private noncomputable def m13 : Nat := certificateQuadGeo3R08PosXMask8
private noncomputable def m14 : Nat := certificateQuadGeo3R08PosXMask9
private noncomputable def m15 : Nat := certificateQuadGeo3R08PosXMask10
private noncomputable def m16 : Nat := certificateQuadGeo3R08PosXMask11
private noncomputable def m17 : Nat := certificateQuadGeo3R08PosXMask12
private noncomputable def m18 : Nat := (sunMask% ["g3240/"])
private noncomputable def m19 : Nat := (sunMask% ["g3240/"])
private noncomputable def m20 : Nat := certificateQuadGeo3R08PosXMask13
private noncomputable def m20c0 : Nat := certificateQuadGeo3R08PosXMask14
private noncomputable def m21 : Nat := certificateQuadGeo3R08PosXMask15
private noncomputable def m22 : Nat := certificateQuadGeo3R08PosXMask16
private noncomputable def m23 : Nat := certificateQuadGeo3R08PosXMask17
private noncomputable def m24 : Nat := certificateQuadGeo3R08PosXMask18
private noncomputable def m25 : Nat := certificateQuadGeo3R08PosXMask19
private noncomputable def m26 : Nat := (sunMask% ["g3240/"])
private noncomputable def m27 : Nat := certificateQuadGeo3R08PosXMask20
private noncomputable def m28 : Nat := certificateQuadGeo3R08PosXMask21
private noncomputable def m29 : Nat := (sunMask% ["g3240/"])
private noncomputable def m30 : Nat := (sunMask% ["g3240/"])
private noncomputable def m31 : Nat := certificateQuadGeo3R08PosXMask22
private noncomputable def m32 : Nat := certificateQuadGeo3R08PosXMask23
private noncomputable def m33 : Nat := certificateQuadGeo3R08PosXMask24
private noncomputable def m34 : Nat := (sunMask% ["g3240/"])
private noncomputable def m35 : Nat := certificateQuadGeo3R08PosXMask25
private noncomputable def m36 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 32213, 58966, 58979, 59014, 25329, 115789, 49443, 189179, 198009, 8268, 277982, 198507,
    27463, 192631, 59100, 252, 59104, 76718, 198484, 203229, 59062, 38858, 94445, 27374, 519,
    59206, 79607, 59199, 59232, 163195, 222343, 82753, 95892, 39493, 59429, 74660, 256034, 59484,
    52067, 28534, 198612, 154505, 59497, 59507, 59533, 25679, 33472, 31816, 283505, 249741, 59664,
    231933, 211169, 724, 59443, 75995, 230685, 28679, 60373, 9022, 9986, 229255, 59628, 9554,
    185684, 28772, 59807, 21015, 9354, 107511, 1185, 70567, 59898, 76839, 75070, 26347, 116055,
    52723, 59734, 60134, 60042, 60058, 26121, 237483, 137790, 52748, 854, 60217, 21179, 60361,
    52272, 59987, 33189, 38768, 49523, 59756, 59600, 48567, 120037, 60072, 219250, 228210, 47634,
    59977, 52688, 60124, 27680, 228318, 60405, 145314, 144326, 9650, 59696, 59724, 28611, 60153,
    59760, 168818, 145330, 60467, 59689, 59823, 60019, 141243, 47624, 38882, 59599, 21287, 1063,
    1175, 60533, 21725, 1719, 77902, 197082, 60995, 54358, 104654, 71937, 111288, 60630, 61128,
    116296, 53118, 48020, 147003, 175325, 55834, 60698, 60714, 269249, 60725, 61168, 61196, 60492,
    60757, 60812, 137226, 60842, 61216, 60876, 274205, 191180, 194226, 77928, 60949, 136294,
    252219, 135418, 41214, 119858, 244440, 61049, 61059, 116900, 61082, 48770, 61484, 61497,
    61119, 271521, 146267, 180778, 288707, 60671, 137011, 61621, 186034, 232151, 138670, 63200,
    91664, 29870, 129384, 278155, 206436, 40850, 205793, 122152, 61669, 62549, 61686, 32538,
    50113, 236973, 61724, 204350, 204941, 61744, 12639, 87047, 14002, 11509, 112530, 11567, 62883,
    63583, 22090, 62947, 54163, 41581, 29986, 156461, 10823, 61884, 189273, 60857, 137187, 137202,
    60922, 197033, 72562, 254049, 61301, 54342, 275953, 91542, 198058, 131243, 110670, 244801,
    50945, 229496, 50975, 47748, 61392, 246081, 61424, 75339, 11784, 71400, 29249, 75371, 61468,
    47453, 61982, 54474, 94557, 30135, 63078, 166664, 29293, 61525, 61545, 53056, 278001, 23293,
    136816, 117079, 86056, 82632, 62208, 41730, 55030, 241741, 62278, 158587, 175480, 138955,
    136803, 129797, 62396, 147108, 146372, 217187, 54085, 13413, 36001, 63353, 61638, 131531,
    62492, 61659, 123236, 62581, 40875, 62608, 39024, 199342, 244817, 240958, 186115, 12498,
    61737, 104859, 259671, 11499, 199703, 266461, 62767, 62768, 151736, 22824, 146504, 138806,
    41031, 61781, 169140, 146586, 101053, 183782, 158483, 62972, 62988, 11646, 46286, 61207,
    63069, 61337, 61946, 184509, 61413, 198107, 116477, 248290, 61562, 33755, 61148, 219579,
    41297, 63765, 55924, 182052, 102420, 63168, 63193, 4887, 169393, 53863, 62250, 62260, 63231,
    12239, 63251, 63286, 97287, 63849, 182183, 105207, 107863, 62362, 249192, 55993, 63887, 63897,
    62442, 13916, 163707, 107694, 4174, 40784, 62458, 50099, 63398, 13459, 63433, 63450, 50303,
    23591, 63465, 62629, 188496, 63535, 86733, 235597, 179182, 109502, 80040, 61792, 62921,
    292840, 63980, 63621, 63676, 86786, 3044, 63680, 199437, 208659, 63715, 63782, 37028, 265409,
    63242, 63814, 37540, 63305, 97341, 194088, 63865, 26812, 131519, 63340, 79435, 197109, 63912,
    87058, 83863, 37733, 63551, 63552, 55491, 63610, 64010, 199397, 260736, 112706, 87552, 94274,
    327490, 91804, 98020, 274290, 246404, 324731, 318795, 236836, 41956, 208813, 281669, 137414,
    159171, 276660, 238028, 182385, 206212, 64560, 64588, 296085]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [225370, 78338, 64645, 164221, 64662, 285357, 64691, 225412, 316772, 109368, 263914, 254246,
    319800, 64787, 147778, 64921, 166882, 259104, 157025, 159451, 263960, 287555, 64931, 327624,
    64966, 310781, 42130, 311656, 64997, 225496, 298023, 193560, 314724, 293175, 65027, 176203,
    65055, 65094, 225524, 266836, 325972, 186487, 192955, 65242, 65263, 196522, 65279, 65296,
    65322, 205312, 65359, 191767, 282919, 65434, 65445, 65466, 65481, 300625, 259411, 42424,
    320264, 257924, 27966, 257952, 276618, 291009, 65578, 302218, 65593, 65606, 65628, 292626,
    65657, 65690, 65706, 256969, 301288, 207859, 321560, 209138, 106362, 102495, 65779, 275875,
    65833, 42582, 156587, 73396, 235291, 24124, 65930, 65945, 88092, 271816, 139761, 66057,
    193294, 94315, 56374, 314054, 240721, 314241, 133338, 320483, 66512, 278452, 73620, 6359,
    285492, 66550, 308775, 287794, 299115, 193641, 66618, 66645, 66675, 206871, 66691, 215212,
    66819, 310497, 304398, 201197, 292807, 307016, 303969, 177207, 323560, 28047, 197480, 66886,
    321262, 66899, 113419, 66953, 66986, 256580, 67007, 309601, 67018, 264485, 197167, 197824,
    67052, 275022, 67068, 67075, 250722, 67100, 67119, 67130, 309923, 120982, 67174, 43790, 67263,
    67280, 271598, 195299, 117659, 94959, 113537, 67301, 67318, 288850, 140575, 190895, 56863,
    67408, 149185, 272925, 67488, 67737, 67754, 67770, 220724, 277416, 57117, 195488, 67832,
    311844, 38225, 67843, 201586, 259058, 16860, 140797, 57337, 67925, 34744, 67948, 205581,
    57398, 304787, 235869, 67974, 67996, 241148, 155875, 126942, 68009, 287953, 205633, 68047,
    68051, 68076, 17111, 68107, 244248, 195666, 165634, 68149, 17170, 328209, 288024, 290598,
    258413, 210166, 239749, 187699, 220943, 220946, 68223, 279956, 68277, 68298, 90040, 285108,
    114717, 309195, 228916, 210270, 237272, 317018, 129256, 202050, 68399, 68405, 68431, 293681,
    68442, 68448, 68469, 301446, 157385, 58012, 236770, 68508, 68527, 142799, 68579, 308395,
    174632, 92221, 68815, 68835, 68848, 68876, 68895, 31494, 165208, 99249, 68901, 215933, 68928,
    326136, 99348, 211735, 310542, 239060, 243639, 285250, 68988, 69004, 69008, 313182, 69024,
    69071, 78877, 181653, 69080, 69093, 69116, 69130, 216022, 99527, 99544, 69210, 216046, 245672,
    181445, 31581, 69221, 69283, 69308, 269223, 268123, 275869, 79009, 252392, 107060, 135070,
    324174, 183345, 307670, 69404, 27230, 107188, 248122, 183415, 150198, 298842, 150254, 69450,
    162811, 69493, 69510, 128942, 234723, 286001, 90977, 69561, 210967, 273387, 227986, 173636,
    325063, 180225, 315374, 162923, 69651, 69664, 69692, 69701, 100046, 293961, 69727, 293979,
    100075, 156322, 163038, 69750, 69795, 239357, 326905, 69814, 150742, 192596, 306677, 163111,
    319987, 115764, 69852]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [25267, 39161, 74533, 25256, 115851, 69957, 25438, 74544, 51, 35161, 94354, 69930, 82185, 69972,
    28368, 165421, 123723, 25519, 49927, 27378, 211149, 185592, 25596, 76677, 70086, 168020,
    28419, 76700, 118667, 51676, 51687, 93267, 31675, 76661, 33433, 8545, 8324, 407, 25376, 26031,
    82789, 593, 47118, 32767, 20444, 48435, 48399, 49482, 33308, 92340, 51945, 82213, 39401,
    49797, 51731, 51918, 263662, 207933, 9190, 82936, 82911, 52171, 8655, 76774, 35615, 129302,
    9145, 76886, 75862, 59170, 130987, 76821, 145634, 74739, 282537, 77017, 181584, 275742, 92709,
    3108, 76761, 52667, 76875, 71036, 229223, 287159, 175188, 70764, 74848, 82951, 82419, 52418,
    75084, 218183, 82849, 1652, 207124, 296843, 74764, 70262, 20720, 74681, 80235, 232065, 70799,
    39518, 80522, 107527, 70577, 75104, 240062, 85213, 9537, 77813, 116231, 1142, 47427, 70822,
    118171, 21416, 21563, 76858, 70735, 26408, 35961, 27789, 38973, 131721, 206344, 102907,
    154352, 70804, 36607, 131107, 76031, 9156, 168348, 77120, 793, 150993, 75947, 71809, 224537,
    50984, 2300, 157928, 80501, 306269, 48846, 152209, 71561, 204881, 72172, 61707, 168519, 40931,
    77749, 77765, 71621, 75577, 103547, 77800, 55699, 317855, 71103, 144183, 21380, 131132, 70714,
    52340, 9118, 76953, 154625, 124139, 143050, 77174, 77395, 75184, 77423, 1971, 124215, 189872,
    77445, 13018, 75269, 136244, 30095, 46032, 35925, 77235, 77504, 131328, 144503, 208065, 3508,
    29038, 71935, 189934, 136758, 53620, 71481, 214290, 36942, 93148, 224756, 224812, 83227,
    77644, 22691, 274139, 72846, 77663, 26908, 5004, 4252, 77702, 131982, 81116, 224886, 308150,
    266686, 165756, 83289, 83823, 83323, 73033, 87114, 72339, 78256, 55609, 71632, 249182, 52940,
    1300, 52646, 85587, 77840, 131360, 258750, 83436, 72448, 189729, 131284, 26481, 208046, 36773,
    75353, 146116, 110743, 206084, 26683, 75402, 231835, 26694, 22469, 71980, 119037, 157874,
    276315, 191254, 109449, 74963, 75491, 72723, 224619, 120551, 54934, 3752, 75514, 83177, 33825,
    34247, 287110, 55131, 78085, 93704, 77583, 214477, 230526, 46153, 22633, 87290, 211273,
    280391, 197655, 26857, 87332, 13448, 4984, 213721, 83766, 229455, 40892, 78233, 185414,
    219492, 155313, 12640, 63507, 132117, 112617, 157016, 147688, 108649, 136272, 73068, 12866,
    37834, 22114, 41602, 72378, 84046, 206231, 132400, 232744, 78374, 78393, 50377, 51263, 159497,
    190043, 254318, 220075, 220092, 81366, 81389, 256118, 254344, 78437, 197143, 301947, 306827,
    301300, 137539, 98728, 78453, 159940, 98881, 133107, 78483, 310282, 240304, 226264, 133461,
    269854, 201099, 280957, 259890, 133529, 66838, 50462, 193112, 177263, 277767, 297117, 73669,
    256772, 24537, 267373, 174375, 121883, 78716, 73925, 226955, 289575, 80158, 78753, 34794,
    68143, 7797, 195713, 177637, 149487, 114624, 260241, 269181, 177720, 17543, 255622, 212037,
    114809, 121184, 46805, 260340, 130263, 130276, 202219, 114977, 255719, 84691, 68544, 167124,
    188150, 78938, 205762, 79033, 45202, 245353, 19294, 162711, 74476, 217451, 39148]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [8082]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [69880, 8173, 25282, 35169, 28432, 25774, 79247, 203160, 20318, 115860, 219219, 165426, 168000,
    33452, 79299, 107457, 294978, 70371, 92420, 266596, 25832, 51844, 70943, 1358, 79923, 102580,
    79350, 91170, 49503, 100727, 100417, 22167, 27716, 72486, 72634, 199579, 8493, 76118, 9178,
    3122, 71791, 163490, 71344, 74780, 135340, 241938, 22421, 79465, 83257, 23649, 146598, 146654,
    300753, 140049, 80101, 126096, 7645, 260236, 311976, 129673, 290283]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [8082]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [8173, 32237, 240045, 69937, 32245, 28432, 184931, 32265, 79247, 28294, 75805, 115860, 20278,
    20318, 79843, 35878, 203160, 49503, 79172, 79299, 107457, 145378, 266584, 25542, 79923, 79350,
    28348, 39315, 49553, 102382, 153979, 120010, 70556, 21128, 110376, 76015, 240184, 100354,
    189048, 79881, 130575, 79971, 112342, 173, 77108, 70870, 71087, 25967, 9178, 22167, 91472,
    145624, 80844, 77206, 241938, 45858, 46124, 199579, 77586, 81020, 78132, 79465, 49053, 111879,
    208429, 30799, 232719, 321303, 80069, 177065, 80101, 129218, 260236, 81648, 324859, 58016,
    150119]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [69884, 69903, 39161, 115793, 51, 69930, 69974, 47596, 123723, 35850, 69987, 70086, 51455,
    185592, 25774, 51676, 51921, 70207, 52132, 31675, 93267, 102382, 266584, 70106, 8274, 70072,
    70166, 79828, 70451, 118667, 107457, 8493, 289, 8545, 173679, 51918, 33488, 20444, 695,
    165426, 51945, 163176, 52042, 49805, 20226, 70309, 36472, 93323, 70841, 294978, 70371, 70943,
    70577, 39885, 107474, 76821, 70735, 71036, 70620, 70037, 91170, 70556, 70883, 70764, 102580,
    296843, 70505, 70262, 59833, 100417, 9134, 120634, 229223, 9630, 75947, 249182, 145634, 70956,
    71050, 35961, 47118, 9537, 168275, 39788, 9118, 22157, 70799, 35950, 207298, 1358, 144179,
    27716, 21563, 75559, 86073, 169654, 103547, 71193, 217675, 100727, 80235, 116328, 71087,
    71226, 21380, 52342, 3108, 85583, 77120, 1652, 71809, 10381, 53314, 173747, 274212, 71311,
    184073, 205961, 71561, 22004, 112423, 72208, 169647, 72300, 71621, 55699, 70870, 151092,
    50907, 52842, 71103, 71683, 1465, 39518, 71238, 72416, 3122, 83422, 71254, 175239, 71791,
    138384, 4844, 1823, 77998, 266411, 71855, 71344, 71376, 135340, 3508, 72634, 281362, 107548,
    71935, 306269, 71481, 146251, 10766, 214290, 156970, 2488, 199579, 72723, 199642, 3790, 72086,
    212556, 40296, 72172, 61707, 208221, 165548, 144544, 179162, 163713, 37661, 81138, 130005,
    72249, 203646, 96712, 83307, 252526, 87114, 37774, 132021, 22114, 116748, 70911, 52646, 22167,
    76953, 52831, 206705, 71717, 102706, 108809, 72486, 10889, 135344, 26473, 131816, 224537,
    163490, 137082, 232023, 71125, 71366, 23048, 3496, 53541, 80599, 266647, 212563, 53654,
    192803, 71980, 108854, 230844, 271282, 53807, 72751, 54934, 100907, 55011, 72757, 199652,
    86588, 2667, 172570, 55954, 72154, 72846, 72853, 111666, 117342, 274237, 72918, 100951, 79465,
    229455, 4331, 34350, 111150, 168521, 122179, 12815, 71600, 197239, 55537, 72367, 62940, 73068,
    72378, 105699, 139333, 307591, 84046, 87669, 242359, 303825, 73279, 194125, 105871, 206231,
    310039, 87802, 159250, 266892, 301947, 306827, 276333, 274031, 132839, 98728, 203726, 298913,
    301332, 125435, 73429, 240660, 133070, 176557, 73456, 200802, 15318, 252141, 311006, 238246,
    174314, 192176, 165975, 192217, 292935, 295938, 66838, 193112, 241097, 322127, 317619, 133685,
    73669, 256772, 118817, 38141, 129061, 272928, 327535, 67800, 121883, 67819, 323254, 89347,
    82719, 57295, 67862, 114110, 73946, 263313, 73964, 74010, 7645, 267468, 300035, 74031, 325650,
    161638, 149485, 260236, 237388, 311976, 204013, 123345, 264714, 221018, 238930, 177720,
    263539, 259437, 306648, 306489, 114732, 90060, 68361, 303298, 316857, 156002, 260929, 327128,
    261238, 17799, 175072, 74247, 115416, 202895, 109330, 74304, 74323, 263057, 211839, 282508,
    74406, 74448, 115652, 102017, 74486, 203066, 156395, 241603]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [74533, 25282, 115851, 35161, 69957, 35169, 8173, 25438, 49927, 74563, 32767, 74544, 92340,
    75801, 82789, 166046, 28376, 82185, 168020, 26017, 28432, 33433, 165421, 33452, 49482, 75132,
    183646, 190982, 280357, 92709, 75104, 150993, 8324, 115860, 25832, 198552, 33298, 75827,
    244792, 75901, 8655, 171816, 74720, 218183, 74764, 184054, 197997, 25596, 275742, 74681,
    39401, 100616, 175188, 50984, 317855, 130987, 21223, 116231, 49567, 74828, 74848, 36607, 1300,
    9178, 9156, 91472, 82849, 70737, 75254, 131982, 72339, 146598, 129302, 52679, 1142, 151182,
    70804, 52940, 76118, 198801, 131107, 151320, 75084, 168076, 1918, 77423, 131284, 75269,
    208046, 245110, 29241, 196401, 129723, 216333, 136244, 74780, 30095, 110743, 206084, 11269,
    26694, 74963, 180969, 75491, 103299, 55131, 77311, 274139, 186089, 83766, 185414, 158811,
    23649, 112663, 63028, 317028, 84053, 159924, 98881, 144242, 300753, 259890, 88762, 149115,
    319919, 267373, 75696, 78753, 34794, 75728, 195713, 114624, 212037, 322946, 268200, 130263,
    267618, 114977, 290283]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [8090]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [8090]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [51536, 35161, 69957, 115851, 32245, 69937, 8173, 35224, 25438, 92346, 75801, 28376, 33433,
    75811, 184054, 20253, 74544, 59082, 197997, 25596, 181853, 9036, 8324, 130968, 28348, 75104,
    290299, 171816, 74681, 75827, 39401, 27697, 115860, 9517, 198801, 8655, 130987, 271492, 74811,
    9227, 9000, 52629, 240184, 74764, 75184, 28980, 51731, 75862, 207933, 76095, 1142, 49567,
    1300, 76015, 131127, 76031, 92709, 9145, 91472, 91488, 145624, 53261, 29241, 173922, 50984,
    180967, 86940, 103504, 83323, 72339, 4551, 55574, 52679, 151121, 21223, 39748, 79335, 70804,
    76118, 990, 9178, 85587, 60673, 51328, 131382, 75209, 29177, 53292, 63045, 169252, 53023,
    229096, 257579, 32845, 241948, 75491, 34247, 211377, 103299, 55131, 155053, 175819, 76058,
    112663, 41543, 13643, 55585, 63028, 317855, 87596, 317028, 141835, 91845, 76373, 88140, 66066,
    300753, 6280, 277316, 324805, 88678, 149115, 267373, 75712, 121068, 296705, 57369, 210007,
    68341, 322946, 174601, 76570, 268200, 271650, 228796]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [8082]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [69880, 39161, 25256, 115851, 8173, 74544, 69957, 25438, 32245, 69937, 35161, 51, 69930, 69972,
    28376, 28432, 80357, 75801, 25515, 70086, 70110, 123723, 25774, 184054, 25596, 168016, 51929,
    26017, 28348, 102382, 185592, 51676, 93267, 115860, 266584, 107457, 8545, 31675, 33433, 25376,
    130968, 20444, 51918, 118667, 92340, 51731, 8324, 33308, 75827, 39401, 52042, 280357, 70943,
    74874, 190982, 76875, 76821, 49805, 47968, 70735, 793, 39885, 130987, 74681, 70556, 70371,
    36476, 207933, 75084, 120634, 74764, 75862, 1142, 79350, 80553, 70262, 8655, 189800, 70870,
    151092, 49567, 52842, 76118, 198801, 76015, 22167, 27716, 240184, 71036, 229223, 47427, 74848,
    92709, 70822, 218183, 91472, 85583, 35961, 27789, 28980, 70764, 71087, 1358, 76031, 75184,
    1971, 4844, 50984, 239409, 136244, 229096, 257579, 71435, 157928, 3508, 71561, 96487, 72168,
    218710, 168521, 83323, 103547, 63028, 70037, 47118, 9537, 208100, 71103, 70804, 52940, 1300,
    9178, 21380, 52340, 118171, 145624, 39518, 143050, 3122, 77423, 71791, 183684, 75254, 206395,
    129723, 173922, 214087, 79888, 80501, 122430, 32845, 241938, 163517, 241413, 71481, 146251,
    181898, 199579, 72723, 34247, 30396, 274139, 72853, 77670, 72908, 193507, 165748, 143489,
    81161, 158811, 103504, 72335, 112663, 72339, 22910, 37774, 72378, 317855, 249182, 31792,
    85587, 9118, 76953, 77842, 51328, 91414, 77856, 131382, 143776, 80844, 91267, 10889, 234913,
    208046, 224537, 29241, 30095, 208065, 266647, 85890, 204185, 108854, 109449, 74963, 75491,
    3752, 72086, 87237, 30412, 2667, 103299, 55131, 77663, 4252, 79907, 186089, 81065, 117342,
    165548, 79465, 136842, 4331, 81116, 111714, 78233, 30550, 266699, 86073, 155053, 249905,
    157016, 73033, 87114, 55537, 55585, 73068, 4641, 317028, 176008, 194125, 91845, 81296, 254318,
    145100, 5617, 81366, 266892, 14958, 301300, 76373, 73456, 144242, 300753, 238246, 277316,
    140105, 177065, 220426, 233589, 324805, 297117, 88762, 256772, 267373, 283816, 121883, 75712,
    114091, 89347, 121068, 296705, 210007, 226955, 289575, 80156, 325654, 161638, 81616, 7797,
    195713, 81641, 81648, 311980, 123345, 195756, 221018, 306648, 17543, 127107, 68341, 308380,
    322946, 46805, 156002, 313110, 268200, 130276, 267607, 58016, 135022, 162711, 228796, 165351,
    251774, 74486]
private theorem eq13 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (4, 1, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [94354, 32237, 25267, 74524, 35865, 74533, 82185, 28294, 49461, 27378, 203160, 49927, 184931,
    49503, 82677, 211149, 49482, 25967, 82849, 75947, 35216, 79828, 275742, 76886, 51687, 141259,
    232065, 144179, 77120, 188973, 71809, 25542, 280072, 129302, 110376, 82419, 9145, 813, 39636,
    168766, 72448, 216385, 93148, 79971, 123660, 208429, 51438, 20720, 206344, 116231, 145634,
    3108, 296843, 124139, 81987, 75269, 36773, 83053, 174893, 29001, 50213, 53620, 152209, 157874,
    230916, 108620, 36942, 206168, 96586, 77702, 83766, 308150, 81124, 49053, 94718, 41602,
    220075, 220094, 301947, 23987, 98728, 78483, 80069, 78568, 270185, 57295, 177720, 177732,
    121184, 134633, 329174, 260340, 130263, 84691, 203060, 234840, 39148]
private theorem eq14 : m13 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, 3, 7) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [35113, 69903, 94354, 32237, 20162, 51455, 75811, 51585, 82677, 79828, 70579, 121645, 79624,
    27697, 75947, 188973, 184931, 91170, 35224, 163176, 93323, 144456, 100417, 9630, 294978, 540,
    59833, 141259, 9145, 71809, 146702, 184479, 70778, 990, 144179, 131127, 91488, 296843, 77977,
    107548, 86940, 70883, 116328, 145634, 52646, 3108, 77120, 39636, 9773, 248343, 81987, 216385,
    71980, 119037, 156970, 36942, 124501, 163713, 72208, 213607, 203646, 86090, 203651, 12815,
    4551, 72367, 41916, 310039, 301947, 303900, 269565, 88140, 78568, 57295, 291176, 305729,
    303298, 215729, 109330, 74406, 203066]
private theorem eq15 : m13 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, 1, 5) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [69903, 25267, 32237, 94354, 74533, 27378, 203160, 82185, 49927, 82677, 49503, 695, 49482,
    70166, 48399, 275742, 75104, 150993, 75947, 165426, 59833, 70883, 145378, 144456, 102580,
    70577, 91170, 183646, 294978, 100727, 232065, 144183, 82617, 36613, 71809, 118548, 129302,
    116328, 70799, 110376, 100417, 82419, 70956, 3108, 82849, 77120, 10766, 75577, 206344, 116231,
    39788, 52646, 9145, 52667, 131284, 75269, 36773, 71366, 77235, 110743, 131328, 135340, 212563,
    206084, 50213, 107548, 75402, 53620, 152193, 152209, 71980, 119037, 157874, 156970, 230916,
    108620, 36942, 120551, 54934, 75514, 83177, 72846, 274237, 77702, 83766, 163713, 72208,
    203646, 86090, 77765, 72367, 92883, 301947, 269565, 98728, 159940, 78483, 259890, 78716, 7645,
    149485, 260236, 114624, 260241, 177720, 121184, 47898, 234228, 130263, 114977, 84691, 205762,
    115416, 203060]
private theorem eq16 : m13 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, 3, 5) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [35113, 69903, 25267, 8126, 35865, 94354, 32237, 65, 74524, 20162, 28294, 74533, 145138, 69987,
    51455, 75811, 203160, 32876, 20336, 25967, 50803, 49482, 280072, 82677, 51585, 79828, 183646,
    275742, 118548, 263662, 141259, 184931, 35216, 49512, 110376, 813, 39636, 168766, 188973,
    71809, 79971, 204203, 72367, 48037, 116328, 116231, 48479, 168071, 81987, 83053, 216385,
    214202, 206168, 184103, 96690, 86090, 203651, 92883, 303900, 109696, 23987, 65566, 80069,
    78568, 269951, 57099, 305729, 121184, 329174]
private theorem eq17 : m13 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, 1, 7) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [8082]
private theorem eq18 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (2, -1, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [8090]
private theorem eq19 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (2, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20c0 : List Nat :=
  [51536, 20129, 25438, 75801, 92363, 25774, 70037, 31675, 184054, 20253, 69987, 28376, 51731,
    51455, 85119, 115860, 70072, 130968, 70262, 150800, 59161, 70110, 25586, 51929, 70166, 59199,
    59214, 85135, 519, 79828, 218161, 85167, 75827, 85141, 52000, 52042, 85168, 283505, 163176,
    94461, 212075, 85277, 84811, 240062, 85213, 85216, 193236, 59429, 85196, 32343, 25705, 271492,
    59376, 85317, 85305, 93323, 47721, 168275, 76095, 151121, 39518, 85466, 70479, 9176, 59930,
    79264, 70480, 110343, 85503, 219250, 75887, 85349, 85407, 228210, 49567, 141243, 990, 85622,
    85587, 85583, 213086, 110322, 52211, 118306, 166493, 52230, 71224, 26099, 217485, 82996, 9630,
    76813, 178980, 9227, 9537, 141259, 93364, 70943, 9000, 59898, 9354, 85546, 95213, 95905, 9660,
    151092, 116328, 1334, 154804, 60074, 100314, 166513, 27502, 27716, 145624, 76971, 121645,
    39748, 120634, 231290, 217675, 1693, 71211, 50023, 52842, 52723, 76140, 71087, 131127, 76015,
    76031, 75254, 25902, 72572, 53253, 53292, 85648, 297691, 237516, 54358, 77977, 163490, 216385,
    61049, 53023, 63078, 276498, 53118, 276315, 109564, 229306, 61874, 108811, 21725, 51328,
    131255, 154856, 169229, 77445, 23010, 205019, 54307, 71271, 244801, 63061, 274212, 144482,
    30066, 116888, 235016, 71400, 29249, 245912, 3496, 53033, 182082, 228388, 11186, 85898,
    248158, 241948, 240993, 33731, 86262, 120098, 184458, 63733, 194108, 86352, 217306, 172044,
    71987, 208450, 13109, 63113, 81969, 32017, 268350, 199528, 102921, 117012, 75478, 41297,
    184587, 12148, 86518, 37028, 72783, 86570, 172550, 154123, 112423, 14002, 86733, 86090, 61787,
    13579, 55537, 4551, 72367, 22090, 72378, 317855, 197012, 71717, 61868, 72389, 172135, 71728,
    60725, 203420, 61203, 60492, 60757, 265268, 85689, 198914, 74915, 86152, 75209, 86166, 77902,
    157759, 4844, 228881, 21773, 26473, 229476, 53337, 85749, 71311, 206057, 61080, 189309,
    136594, 206077, 199179, 72634, 32845, 61130, 37326, 30210, 61573, 86869, 175297, 10766,
    108854, 23299, 26739, 86379, 11928, 85968, 78014, 86390, 54763, 163604, 34132, 86406, 86005,
    13153, 54851, 86458, 120733, 129171, 86047, 86060, 116612, 158036, 86940, 86505, 208654,
    13258, 229395, 163934, 80924, 36227, 41419, 236139, 103361, 203616, 244760, 246112, 107909,
    249517, 22641, 104801, 12642, 86073, 62768, 96712, 124984, 179182, 158811, 169654, 86783,
    73033, 72335, 72343, 169140, 87123, 37774, 12911, 54161, 116748, 83932, 56092, 80825, 60673,
    138381, 141330, 269257, 86115, 10889, 284787, 53002, 223506, 11112, 61027, 71366, 75343,
    230740, 119042, 218235, 119182, 94587, 94228, 213137, 169586, 182141, 269303, 86895, 12061,
    61621, 53824, 86912, 103217, 82020, 86543, 131842, 87237, 80704, 53901, 199652, 55071, 2667,
    237815, 96487, 155022, 63837, 87007, 77583, 87263, 107863, 214477, 46338, 193816, 131891,
    214365, 131922, 87036, 63887, 112342, 204326, 143489, 155053, 146488, 71164, 86697, 175819,
    86704, 249828, 86746, 185976, 248763, 62940, 152660, 183782, 87174, 54185, 41577, 12951,
    172497, 124668, 96469, 63200, 185390, 124354, 189838, 197632, 103000, 87309, 87320, 197655,
    78157, 80761, 87340, 55427, 22759, 23620, 281611, 112450, 193700, 71578, 254097, 93778, 87114,
    55585, 257199, 81221, 225102, 186152, 290568, 218283, 320742, 289917, 296937, 306767, 302995,
    87420, 87445, 291895, 30779, 143864, 87466, 34471, 73130, 82060, 82069, 23790, 73145]
private theorem eq20c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1)
  c20c0 = m20c0 := by decide +kernel
private noncomputable def c20c450 : List Nat :=
  [105579, 139297, 97902, 82090, 87498, 290769, 64391, 87552, 87596, 166820, 87609, 98013, 219794,
    184210, 143884, 236816, 87669, 176008, 87721, 91822, 141835, 87769, 159181, 125217, 238028,
    194490, 82536, 312475, 87802, 290961, 197143, 65524, 14961, 311751, 292626, 87893, 297847,
    148251, 65690, 301288, 329191, 203726, 91901, 87928, 65779, 172816, 73404, 87968, 88009,
    73411, 318897, 269602, 88028, 88064, 209270, 88140, 66066, 88154, 88169, 320085, 225896,
    88191, 88211, 274187, 81456, 181788, 66245, 139838, 229736, 88326, 88342, 250374, 125700,
    245256, 223991, 88409, 238199, 94315, 194860, 88469, 300753, 311006, 303948, 88522, 238246,
    88543, 88544, 179644, 66512, 88575, 88585, 261268, 6280, 277316, 274774, 282984, 298759,
    240740, 24290, 293310, 300769, 32633, 316188, 66625, 235832, 207057, 66671, 235410, 326396,
    81542, 88620, 142001, 88633, 324805, 88678, 327891, 88694, 297117, 250711, 67075, 303147,
    263588, 174785, 92072, 148942, 195232, 261310, 88769, 88784, 209739, 260831, 282027, 88809,
    213949, 67219, 88826, 308206, 81574, 244488, 88870, 238510, 289407, 259970, 195280, 277442,
    294913, 266430, 313842, 76419, 88963, 240869, 67301, 267373, 140575, 16459, 88998, 89018,
    67488, 89039, 177422, 319248, 89071, 89072, 309632, 226676, 260055, 89119, 312594, 209895,
    182804, 281554, 231607, 318546, 228643, 287359, 89168, 247187, 89216, 89242, 89274, 89290,
    67800, 220724, 89328, 57184, 89347, 239712, 182888, 57252, 57297, 89397, 313006, 57339, 34744,
    89424, 57369, 238785, 297202, 7450, 57456, 89488, 49185, 264537, 318990, 257641, 308939,
    293534, 89580, 285643, 89594, 89612, 256194, 322561, 89644, 138092, 89663, 215563, 142780,
    140862, 89690, 89721, 89786, 297293, 167044, 89795, 89813, 89836, 292315, 273039, 273043,
    122907, 291575, 89884, 89888, 263539, 263358, 303675, 259437, 90003, 306648, 90032, 90060,
    90069, 282232, 212429, 303298, 155981, 76540, 90156, 46721, 271826, 281229, 90197, 57835,
    78786, 322946, 323364, 90214, 7925, 78802, 277965, 156002, 197422, 68442, 327128, 57952,
    313362, 17786, 320381, 119597, 271650, 236770, 68508, 267659, 90284, 137111, 308395, 90309,
    161963, 90364, 90374, 90409, 90447, 58270, 106726, 278891, 171367, 316444, 90485, 106751,
    313660, 251437, 165122, 192387, 296814, 181566, 90566, 68835, 165248, 99348, 171509, 298818,
    180747, 213845, 171568, 103983, 90640, 90687, 327566, 188882, 90730, 295763, 134925, 227547,
    90760, 150139, 288111, 297889, 150359, 154487, 234740, 90977, 74398, 178698, 210967, 165351,
    150452, 74406, 156251, 107283, 127991, 196885, 173636, 69609, 203045, 268161, 58660, 129079,
    312130, 49783, 74448, 58725, 118087, 298882, 19864, 74486, 69738, 135240, 293979, 231176,
    308126, 269022, 271014, 20027]
private theorem eq20c450 : m20c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1)
  c20c450 = m20 := by decide +kernel
private theorem eq20 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1) (c20c0
  ++ c20c450) = m20 := (fastChain eq20c0 eq20c450)
private noncomputable def c21 : List Nat :=
  [69884, 8141, 74524, 51, 35161, 74548, 65, 58966, 69937, 32245, 8173, 115851, 20162, 20336,
    8268, 51636, 51585, 115789, 184931, 102382, 59062, 59014, 75811, 277982, 38856, 92692, 94445,
    48037, 185592, 70086, 28348, 266584, 118667, 59104, 51676, 70117, 80405, 49443, 203181,
    118932, 59100, 35224, 51918, 93267, 91168, 198507, 59040, 163195, 256034, 258829, 49512,
    115969, 48567, 102386, 36446, 197459, 70425, 135780, 80369, 793, 229223, 39885, 290299, 74681,
    70556, 28515, 36476, 207933, 39864, 168818, 253256, 47118, 21534, 32894, 277693, 76718, 80396,
    217047, 249182, 76839, 52688, 71103, 59696, 52940, 1063, 91349, 38882, 9118, 70735, 94184,
    48479, 1156, 116055, 27697, 1358, 118171, 168772, 181853, 75184, 123977, 192760, 1175, 70822,
    21287, 91212, 91525, 91404, 1971, 108816, 77856, 80844, 91267, 28980, 257579, 166664, 94668,
    55901, 137854, 75501, 12239, 203651, 103504, 83379, 25329, 75862, 33189, 31792, 47427, 59724,
    9120, 82448, 59618, 52752, 22167, 91488, 240184, 9022, 77423, 189273, 223601, 131382, 183684,
    77930, 36221, 136067, 29241, 3361, 173922, 137082, 203554, 214087, 79888, 266647, 104654,
    116275, 181898, 74963, 95491, 172408, 107761, 130446, 91584, 169339, 199579, 72723, 3752,
    212543, 46438, 199703, 80031, 62763, 112530, 138806, 11567, 63621, 37837, 158483, 63028,
    70870, 208100, 26347, 76118, 1565, 83095, 71791, 91221, 194234, 224429, 129723, 83053, 110670,
    94634, 116900, 71435, 157928, 40126, 3508, 122430, 214196, 116477, 91285, 163517, 154989,
    191254, 224472, 78027, 205069, 97005, 95352, 94678, 71511, 199818, 80664, 63123, 212610,
    185885, 158557, 141550, 71563, 248360, 112318, 169393, 30396, 103299, 63251, 55131, 266461,
    87058, 11509, 91701, 37733, 12696, 62921, 91731, 101053, 56044, 2965, 289075, 64174, 64232,
    132175, 181068, 132197, 129640, 158973, 280516, 91777, 303605, 266782, 64324, 273506, 105699,
    41916, 318795, 317028, 300579, 73279, 91845, 132728, 303900, 109696, 276618, 274017, 302218,
    174126, 284852, 91887, 24124, 191905, 233227, 95695, 229014, 283695, 275022, 326726, 190895,
    283816, 301366, 173144, 183918, 262437, 75712, 296705, 57321, 67948, 184996, 305729, 90090,
    153652, 281432, 261238, 31360, 92973, 18161, 188034, 68901, 310542, 69008, 270765, 74304,
    228796, 69561, 180225, 293961, 290498]
private theorem eq21 : m20 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (4, -1, 3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [75789, 20151, 31659, 28294, 32237, 35178, 35865, 69957, 25256, 69930, 8126, 49889, 49482,
    189179, 27463, 123723, 20268, 115912, 69972, 168071, 25659, 145138, 92796, 173681, 80357,
    59232, 20678, 32390, 9078, 92368, 49523, 25515, 20436, 33308, 25756, 48089, 129689, 60304,
    92822, 94645, 117147, 87047, 22131, 26017, 60124, 91311, 25967, 218183, 60533, 143778, 213131,
    109449, 93116, 173999, 51066, 29986, 103547, 92883, 65566, 76373, 101188, 57099, 114849,
    329174, 268200, 130276, 177947, 68668, 104071]
private theorem eq22 : m21 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, -1, 7) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [20151, 31659, 35865, 35178, 49889, 92314, 20268, 154045, 51775, 173681, 391, 70303, 27374,
    145138, 9078, 8839, 102580, 92421, 70579, 95866, 74811, 92394, 9517, 45932, 75104, 75941,
    92346, 32390, 70394, 52399, 27397, 82255, 95949, 70513, 94645, 35614, 92368, 60124, 52848,
    39547, 1448, 52629, 21543, 25756, 52773, 1652, 54342, 213629, 92812, 91311, 173773, 203352,
    35950, 100611, 46286, 138523, 60891, 92511, 26452, 274040, 168928, 261137, 50040, 146770,
    172192, 193448, 196377, 53314, 191434, 151445, 86197, 259558, 11736, 54368, 121712, 104225,
    100577, 62054, 13145, 184190, 167214, 138629, 93647, 206126, 102946, 237805, 87047, 27905,
    218564, 55574, 29986, 231849, 225157, 186184, 199977, 321908, 82108, 144760, 242530, 106303,
    256912, 148235, 233029, 101188, 112794, 305388, 93232, 57099, 255440, 247387, 278755, 174601,
    268668, 106618]
private theorem eq23 : m21 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, -3, 5) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [75789, 20151, 35178, 35865, 69930, 27463, 123723, 80357, 173681, 59232, 60153, 75947, 9036,
    92709, 48089, 70579, 25515, 92346, 20444, 59443, 59484, 45932, 52629, 854, 198552, 70394,
    9517, 49523, 173773, 94645, 271910, 21223, 145634, 70804, 59599, 59734, 82251, 77027, 50040,
    175325, 82632, 74811, 60124, 70778, 52848, 35950, 1652, 60304, 80489, 60533, 193448, 196377,
    53314, 259558, 213131, 146159, 37361, 138629, 75559, 12639, 87047, 218564, 152655, 55574,
    29986, 103547, 310039, 132364, 328837, 76373, 65930, 242762, 93234, 271598, 121064, 57295,
    129256, 278755, 174601, 268200, 68668]
private theorem eq24 : m21 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, -1, 5) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [35178, 35865, 31659, 25256, 32237, 49893, 154045, 8126, 51617, 92314, 20268, 51775, 25515, 391,
    173681, 92985, 145138, 168071, 52773, 70579, 59232, 20436, 9078, 228270, 35535, 27397, 49523,
    82251, 1652, 48089, 94645, 231886, 35614, 92796, 173773, 39547, 25756, 129689, 60304, 92822,
    60533, 3460, 104968, 277304, 117147, 197609, 100246, 190692, 92812, 91311, 70778, 52848,
    77027, 22989, 29497, 261137, 172192, 191434, 86197, 259558, 11736, 54368, 85859, 213131,
    104225, 109449, 100577, 93116, 248802, 124894, 191328, 184190, 167214, 33942, 102170, 72313,
    82108, 328397, 310039, 254400, 106303, 65566, 148235, 5844, 101188, 253901, 292152, 233644,
    93232, 185363, 161238, 247387, 114849, 278755, 177947, 268668, 68668]
private theorem eq25 : m21 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, -3, 7) (0, 1, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [8090]
private theorem eq26 : m20 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (4, -3, 1) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [69884, 20151, 8141, 20181, 115851, 20162, 20350, 204104, 75811, 20226, 189179, 102382, 27463,
    28348, 59014, 266584, 94437, 28839, 188992, 49443, 118667, 70086, 51676, 252, 59058, 59082,
    59232, 27374, 32715, 93267, 70117, 51945, 33221, 80405, 163127, 51910, 261476, 35224, 70303,
    95866, 8493, 256034, 70425, 59484, 35850, 222161, 70556, 59443, 28957, 290299, 70394, 48567,
    793, 26394, 75941, 80369, 204120, 229223, 94184, 25329, 92346, 36472, 74811, 192760, 77027,
    168749, 75104, 76718, 9517, 52629, 52342, 168818, 70735, 854, 70579, 70870, 70778, 1448,
    181853, 156434, 75862, 33189, 75995, 76118, 203352, 92457, 59696, 71683, 52646, 70822, 70714,
    82251, 21543, 203651, 12815, 101053, 11646, 60467, 52399, 247965, 52579, 60124, 52848, 116055,
    9134, 52738, 52752, 21287, 77120, 1652, 10823, 61168, 29533, 22349, 94645, 224379, 123961,
    156970, 85984, 75501, 151697, 104939, 116695, 218564, 63583, 119272, 249182, 52688, 52467,
    116141, 38882, 22167, 21563, 9014, 35283, 258727, 269238, 204436, 124180, 77856, 137202,
    274040, 110439, 50040, 252762, 94489, 92570, 53314, 36221, 136067, 54342, 137082, 53446,
    169252, 27806, 26206, 71343, 260660, 266647, 166664, 269271, 142268, 94668, 13065, 95352,
    256627, 12018, 53748, 63145, 138629, 199579, 72723, 117132, 55000, 112318, 94694, 185922,
    175382, 87058, 22824, 82513, 138806, 76058, 13613, 26266, 123473, 55574, 269315, 62972, 79335,
    71103, 35950, 28871, 1565, 206705, 151343, 3122, 46286, 10284, 71791, 138523, 10833, 60876,
    144095, 191230, 193448, 32827, 110670, 94522, 71125, 246081, 61069, 163822, 116477, 155252,
    29293, 55772, 154989, 55834, 62054, 199474, 55866, 94678, 107761, 55901, 254086, 63123, 54822,
    71551, 13145, 158255, 290734, 185885, 180967, 91466, 206103, 222440, 63168, 29800, 172529,
    188491, 206126, 76291, 172570, 63251, 55954, 75559, 87047, 146468, 152543, 11509, 112530,
    80040, 12696, 13643, 278178, 231849, 299048, 34424, 235767, 256651, 64170, 181068, 239529,
    132197, 320066, 186184, 205192, 199977, 266782, 82108, 273506, 221850, 105683, 105699, 91804,
    307591, 318795, 168606, 206231, 200238, 310039, 94790, 132338, 242421, 14958, 169941, 302218,
    65628, 204212, 303071, 65833, 156587, 320989, 182616, 24124, 65930, 258029, 271816, 27037,
    231071, 305388, 160279, 242762, 256580, 92016, 275022, 133685, 220659, 93234, 195275, 256772,
    149115, 271598, 284424, 94965, 113703, 327535, 121883, 119409, 57183, 294694, 38225, 82719,
    57295, 201586, 95066, 275271, 57321, 95077, 210007, 121923, 89989, 154288, 280166, 154448,
    263561, 153652, 305114, 222318, 171091, 281432, 278755, 46807, 273209, 301446, 301471, 268668,
    44885, 165053, 288495, 312783, 38372, 31450, 81710, 34860, 34877, 251415, 297657, 31494,
    106818, 310542, 74304, 157433, 307445, 162868, 228817, 193675, 102017, 268721]
private theorem eq27 : m20 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (4, -1, 1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private noncomputable def c28 : List Nat :=
  [20, 8173, 65, 51, 69937, 32245, 35161, 20444, 58966, 91170, 115789, 8268, 203181, 123723,
    198009, 277982, 74548, 8274, 183657, 38856, 35961, 79624, 59100, 185592, 59040, 102580,
    163195, 258829, 70371, 95164, 207933, 92709, 59104, 59833, 91349, 59664, 217047, 28515, 59987,
    70883, 52940, 100417, 59756, 253256, 75184, 28980, 198507, 47118, 74681, 28679, 76839, 21534,
    173773, 1156, 70804, 59724, 1063, 1175, 59599, 27697, 82448, 91212, 71945, 163517, 181898,
    72751, 82632, 12639, 203646, 62763, 63028, 83379, 184095, 184479, 60373, 59760, 70911, 26347,
    59734, 59618, 91488, 9118, 72416, 50161, 91404, 1971, 1719, 189273, 77928, 61413, 116900,
    47453, 122430, 199005, 111288, 71563, 212543, 55045, 103299, 55131, 80031, 61775, 122179,
    37733, 103504, 11567, 62921, 22114, 208659, 41912, 317028, 208813, 73279, 91845, 314034,
    303900, 276618, 269565, 65706, 191905, 283816, 277416, 75712, 296705, 304787, 305729, 317018,
    129256, 68901, 69004, 69008, 74323, 69561, 180225, 315374]
private theorem eq28 : m27 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, -1, 3) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [8082]
private theorem eq29 : m27 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, -3, 1) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [8082]
private theorem eq30 : m27 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, -1, 1) (0, 1, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [49889, 47946, 51, 8173, 65, 94357, 35161, 58966, 51775, 84763, 59271, 74548, 91168, 115789,
    70273, 184038, 8268, 154045, 92692, 48037, 51636, 47609, 203181, 8344, 145138, 129608, 115969,
    32390, 36446, 27697, 102580, 92421, 59104, 59040, 153980, 163195, 540, 49514, 52604, 20521,
    175172, 217047, 95164, 48479, 253256, 277982, 183657, 38856, 258829, 9078, 207933, 52668,
    211904, 91212, 11567, 28515, 184479, 76839, 91311, 154352, 1156, 82448, 59618, 151080, 168772,
    1607, 52773, 39765, 104654, 95366, 163742, 62763, 35614, 184095, 93350, 21534, 39864, 25960,
    53132, 39691, 91349, 91488, 240184, 9118, 151353, 10072, 83095, 108816, 92511, 168928, 26481,
    92590, 129723, 261078, 214087, 121712, 104225, 163517, 156773, 10254, 191254, 74963, 95491,
    122551, 205069, 167214, 29358, 71563, 72749, 103299, 55131, 80031, 103504, 235093, 158483,
    296949, 97794, 321908, 303605, 252788, 231204, 303900, 106303, 276618, 233029, 73370, 144785,
    125587, 75712, 316641, 154272, 277621, 90090, 106618, 68901, 74323, 306183, 69561, 290498]
private theorem eq31 : m27 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, -3, 3) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [31659, 8141, 49893, 74524, 51, 65, 58966, 74548, 115851, 8173, 35178, 20162, 154045, 20336,
    8260, 47609, 75811, 184935, 92314, 51775, 92985, 28348, 38856, 74577, 102382, 92692, 20635,
    264, 93267, 266584, 35535, 118667, 49443, 76657, 203181, 80405, 59040, 70415, 118932, 48039,
    70273, 150853, 75862, 59271, 35224, 123771, 8839, 145138, 49512, 91168, 8493, 258829, 70417,
    561, 198507, 51918, 20678, 74681, 28894, 93411, 110412, 174839, 35614, 217047, 175166, 129303,
    173773, 228270, 47118, 31706, 80369, 28515, 70778, 198667, 194180, 28973, 212317, 9078, 52848,
    27697, 100611, 22189, 70735, 211904, 60239, 197459, 94184, 192760, 39864, 48479, 39547, 27578,
    168772, 96063, 77120, 52773, 77027, 253256, 154336, 76718, 190692, 207933, 27397, 52579,
    21543, 9022, 102580, 51458, 150975, 75941, 28534, 154505, 33189, 91311, 163265, 21534, 47427,
    50924, 71683, 1358, 118171, 1618, 181853, 229223, 137052, 123977, 54681, 92861, 48051, 92812,
    154352, 1544, 1175, 39691, 9156, 91488, 1607, 1652, 92421, 70579, 39885, 91212, 138504,
    223601, 80844, 94489, 53270, 86197, 94645, 154989, 94668, 256627, 55903, 62155, 75501, 175669,
    172577, 151697, 27905, 86684, 203651, 213629, 104939, 11559, 76118, 59592, 207298, 9120,
    52752, 82255, 22167, 1565, 91365, 83095, 108816, 91221, 77856, 60891, 185076, 92527, 26452,
    179060, 189729, 100646, 110439, 294518, 172192, 144622, 92570, 36221, 259558, 75326, 85859,
    203554, 241919, 222715, 28980, 214087, 257579, 146884, 271266, 271521, 104225, 62054, 121515,
    95491, 72008, 224472, 71511, 142696, 191462, 91592, 80664, 124894, 102094, 184190, 95366,
    214349, 277304, 93728, 23496, 152268, 22659, 266461, 87058, 62763, 315220, 27620, 172637,
    104951, 83379, 70870, 26347, 35950, 82448, 240184, 185712, 92511, 86141, 168928, 146770,
    77059, 193448, 196377, 191434, 60995, 208046, 211329, 86211, 92590, 129723, 83053, 129958,
    94628, 169236, 3460, 174872, 35925, 121712, 11269, 191254, 100577, 93628, 63756, 224568,
    71543, 167214, 316877, 180944, 158557, 29358, 93647, 199579, 71563, 92867, 97246, 212543,
    206126, 30396, 102946, 237805, 102101, 103299, 105121, 80940, 105207, 166589, 194080, 102434,
    48973, 146367, 131519, 118781, 63897, 4086, 55421, 86653, 112468, 102170, 112530, 81154,
    76058, 12696, 93802, 93813, 246187, 146580, 56044, 112029, 280497, 61852, 289075, 296949,
    97794, 64230, 132175, 225157, 318729, 199975, 321908, 91777, 303605, 14177, 73175, 82108,
    105699, 144760, 298001, 254400, 106303, 109696, 274017, 148235, 159780, 233029, 106351,
    172755, 191902, 193725, 144785, 95695, 101188, 322093, 112794, 160234, 283695, 226029, 66326,
    186880, 302386, 329102, 307048, 88723, 292152, 301366, 95436, 183918, 218413, 217374, 185363,
    161240, 325601, 294694, 82719, 44126, 306093, 184781, 142647, 255204, 283420, 302477, 190227,
    262545, 255440, 294219, 247387, 277621, 171091, 68399, 278755, 31360, 31387, 268668, 106618,
    316041, 299501, 81710, 34860, 299190, 210546, 215940, 202689, 325532, 263398, 109299, 74304,
    311341, 99919, 69561, 285863, 193231, 293961, 268721]
private theorem eq32 : m20 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (4, -3, 3) (0, 1, 1) c32 =
  m32 := by decide +kernel
private noncomputable def c33 : List Nat :=
  [35161, 35865, 94137, 69937, 32245, 51636, 25515, 8189, 31751, 8126, 115785, 59104, 35126,
    35550, 211195, 253918, 20268, 391, 8224, 70117, 217467, 92394, 231886, 51676, 32894, 277499,
    185592, 108763, 76837, 25827, 70086, 109906, 36476, 39580, 52940, 1063, 25756, 131066, 143127,
    77532, 185789, 117147, 107694, 76745, 94160, 249182, 71103, 1156, 59724, 59618, 21287, 168071,
    77930, 91434, 146840, 157928, 10670, 185885, 72723, 48672, 33896, 138682, 197609, 72313,
    30655, 186184, 280516, 284852, 133043, 259871, 229031, 279831, 257167, 114849, 92973, 292417,
    188234]
private theorem eq33 : m32 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, -5, 7) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat := [8090]
private theorem eq34 : m32 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, -7, 5) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [69884, 35161, 47946, 94357, 51636, 59014, 31751, 20268, 35126, 59104, 95866, 229195, 224020,
    8344, 217467, 70117, 290299, 70394, 32800, 150992, 25600, 153980, 70822, 48567, 32894, 277499,
    75104, 92346, 391, 52399, 71103, 59696, 52629, 137202, 163822, 72723, 51945, 59618, 9118,
    204436, 10072, 274040, 257665, 77930, 137082, 266647, 55834, 185885, 229389, 163742, 103494,
    235093, 231849, 181068, 186184, 109405, 125587, 292417, 212820, 68901, 310341]
private theorem eq35 : m32 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, -5, 5) (0, 1, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat := [8090]
private theorem eq36 : m32 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (8, -7, 7) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,7,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,5,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,7,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,5,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (4,0,4) (4,3,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,3,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,1,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,3,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,1,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (4,0,4) (4,1,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 17 29 dirs17 dirs29 (4,0,4) (4,3,1) (0,1,1) R08.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done14 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,3,7) (0,1,1) R08.union m13 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,1,5) (0,1,1) R08.union m13 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,3,5) (0,1,1) R08.union m13 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,1,7) (0,1,1) R08.union m13 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done13 : Certified 17 29 dirs17 dirs29 (4,0,4) (4,1,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done1 : Certified 17 29 dirs17 dirs29 (4,0,4) (2,1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done13
private theorem done18 : Certified 17 29 dirs17 dirs29 (4,0,4) (2,-1,-1) (0,1,1) R08.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (4,0,4) (2,1,-1) (0,1,1) R08.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done22 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,-1,7) (0,1,1) R08.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,-3,5) (0,1,1) R08.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,-1,5) (0,1,1) R08.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,-3,7) (0,1,1) R08.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 29 dirs17 dirs29 (4,0,4) (4,-1,3) (0,1,1) R08.union m20 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done26 : Certified 17 29 dirs17 dirs29 (4,0,4) (4,-3,1) (0,1,1) R08.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done28 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,-1,3) (0,1,1) R08.union m27 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,-3,1) (0,1,1) R08.union m27 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,-1,1) (0,1,1) R08.union m27 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,-3,3) (0,1,1) R08.union m27 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done27 : Certified 17 29 dirs17 dirs29 (4,0,4) (4,-1,1) (0,1,1) R08.union m20 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done30 done31
private theorem done33 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,-5,7) (0,1,1) R08.union m32 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,-7,5) (0,1,1) R08.union m32 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,-5,5) (0,1,1) R08.union m32 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (4,0,4) (8,-7,7) (0,1,1) R08.union m32 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done32 : Certified 17 29 dirs17 dirs29 (4,0,4) (4,-3,3) (0,1,1) R08.union m20 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq32 done33 done34
    done35 done36
private theorem done20 : Certified 17 29 dirs17 dirs29 (4,0,4) (2,-1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done26
    done27 done32
private theorem done0 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,0,0) (0,1,1) R08.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done20

theorem complete : Certified 17 29 dirs17 dirs29 (4,0,4) (1,0,0) (0,1,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo3.R08.PosX

/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R06Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R06.NegX
/-- Packed bitset 0 in the quad geo6r06neg x certificate. -/
noncomputable def certificateQuadGeo6R06NegXMask0 : Nat := sunMask% [
  "89a8f899bffd8ff8f8ffffff8ba8f8c9aaf889affc89a8f99ff9f9fba8fc9dbdfdddfdffc9a9f9abbffacd",
  "edfc89a8f8abfbfag20/affcf9bffdfffff8f8eafff8eaf8f8f8f8ffaafefcf8f9fff8f8f9b9fbfdb9f9fd",
  "fffff9bbfffaaafafcecfcf8aff8f8f9f8f8f8f8fdfffdffffffe9a8f9b9bdffaff8f9e8e8fbb8aaf9ecec",
  "fdb9b9fdeceeffaffff9a9f8f9ffffffb9f9fbf9bbf9aaaafbedecfda8a8f9e8aff9a8a8f9g13/dedfdfdf",
  "dfdffffffccecfcccecfcccecfcccecfcdfecfdcffcfccdecffddfdfdfffffffcedffeefefeccfcfceeeef",
  "eeeeffeccecfcddfdfdffffffa9a8f9b9bdfdaffcffe8e8f9ececfdg12/a8b8f9effcfda9affdbfbbfbbff",
  "9fbfbb9f9abaafbffffffa8a8f9ffffffa8aff9b9bdf9ffffffcdfcfcdffdffffffffccfdfcdcfcfcccfef",
  "ceefefeccfcffffffffddfcfcddfdfdddfffffdfdfdeefefecefcfcccfcffecfdffccfcfcg18/bbffff8ff",
  "8f8dce8f8c8eaf8c8e8f8cceefc88f8f9affafa99eff89df9fb99f9fbc8e9f8aaeafafdfffd88eff88fe9f",
  "888f8fff9fdf9ffffff8fa9faddfdffcff8faddf9fbf8a8faffffff88bcfef8a8fb9ff9fb89a8faffb9fb9",
  "9f9fbc8a9faffffffccecfe88a8fa98ebfaffffff99bdfbffffff8fecff9ffdfd8ffff8cfecf88fecf8cff",
  "cf89ffdfd8fecf9fffcf89ffdf99ffdf99ffdffdffdfcaffefacfeefc8fecf9cfeff88ffcf89ffdf9fffff",
  "ffdecfdddfdffcffcfdccecfdccedfdffffffccfcfddcecfdcffdfdcdecffffffffddfdfffffffffeeeffc",
  "cecffeeffffcfedfdccecfddffdfdg126/8be8f8d9fdfd8ff8f8cdecfc99f9f9ffffffa9e8fc89e8f9affa",
  "f8ffffff9df9f9bdf9fbc9e9f8abeafacdecfc99f9f989e9f889ecfcddfdfdffffff8faaf89dbffd8ffafc",
  "d8eef888aaf8cfaff899bbff9dbbf98ffaff8dbaf89dfbf9bffbfbc8fbf8aaeafaddfffd88aafcaeabfa8c",
  "aff8f9bff9ffffffcfecff9fbdffaff8ffcae8ff9bb9ffcaa8ff8aa8ff9bf9ff8ff9ff8ba8ff9ff9ffdfff",
  "ffcea9ffaafaffceecffffffff8aa9fffaaaff9bbdffffffff8ba9f999bdfd8ff9f8eaebfa88aff8efabfa",
  "88a9fcccedfd8ffdf889bbf89df9f9ddfdffcaa9f8aaabffccedfcaaabfaacadf988e9f8f9bdf9ffffff89",
  "fff899fdfdaffefaeffefa88fcf9fafefa88fdfcfafdf9cffcf889fcf89dfdf9b9fdfbc8fdf8aafefbecfc",
  "fcbafeff88fdf8affefa99fdf9ffffff8ff9fb9ffdfd8ffdf9effbfb8ff9f9cffbf99ff9fdefffffcff9ff",
  "9ff9f99ff9f99ff9fbcffff9affbfbcffdfd8ff9f9fff9f9fff9f9dffff9ffffffc9a8f9ffffff8ff8f9ca",
  "ecfd88a8f9c8a8f9cdecfdc8a8f99ff8f989aaf99db9f999f9fbd8a9f9fffffffdecfd88a9f9aabbfba8a8",
  "f999fff9ffffff8da8f8ddfdfd8ff8f9c8e8f8a8a8f8c8acff99b9fdc8acf98ff8f889a8f8bdb9fbffffff",
  "c8a9fcaaaaffccecfc9db9fbffffffccecfc9fbff9g12/dffdfffffcfccfedfccfedfccfeffccfeefcefee",
  "ffcffcfccffcfcdffdffdffdg14/cfecfcffffffcffdffcfecg22/bffffffeffeaeafaeaeefaeaeafaeeaf",
  "feeaaafbeffafefbbbg15/bbbfbeeeeffeeeefffaaafaefabfbeaaafafbbffbfffffff9b9f9ffbdfdfffbf",
  "afce9f8f8a9f8f8a9f8f8e9fdf8a9f9fff9f9f9f9f8fffbfbf9f9fbffe9fcffabfafcedfdfca9faf9a9f8f",
  "9f9f9f9bffdffffff89a9ff9fbdfd8ff8f9c8f8f9ffffffc8a9f9ccecfdccecfdfff8fb89a8f99db9f9fff",
  "9ffe8a9f9aaaafbccecfd8ca9f988b9f998a8fd99bdf9ffffffafa8f8b9fdfdaff8f8ffffffa9a8fce9a8f",
  "8f9a8fca9a9f9aff8f8a9a8f9bffbfbb9f9fffbbbfbfbaafaedecfcedeffca9a9ffa9a8fcb9fdf9ffffff8",
  "9e8f8ddfdfffff8f8c8e8f889a8f8c8e8f8ffffffd9b9f98ff8f889a8f89dbbf9ddg10/aaaafaccecfc99f",
  "9f98aadfa8facf899bdf9ffffffcdecfcfbbfff8ff8fcffffffaafafacfecfc88acfc89a8ff8fffffa9a9f",
  "f9ff9f999f9fbf9b9ffaaaafaffffff8ca8f888a9f8ccfffcffbdf9g12/99bffdffffffc8eaff9faff8eaa",
  "ffa88aafc88aaff8ffaf8ffaffafdbbfbbbfbfbc8abf8aaaafacceefc88aaf8e8abf988aaf899bff9fffff",
  "fcdfcfdffffffcffcfccdfdffeffcfcddfcffcdfcfceffeffcffcfccdfdfcddfdfdffffffeffffeffffffe",
  "ffefecdfdfdeffffecdfcfeddfdfdffffff9fa8f89fbdfddff8f8dfecfcdfecfcdfa8fc9fa8fc9fa9f9fff",
  "fff9fa8f8ffffff9ffffbffabfabfbafadfecfc9fa8f89fa9fc9fa8f89fbdf9fffffff9a8f8ddfdfd8ff8f",
  "8c8f8fc88a8fff9b9f98caffc8cf8f9cffcfc89aef8bfbbffffffffcfa9f8ffffffeeeffe88e8f98fa9f9f",
  "fffff99bdf9ffffff"]

/-- Packed bitset 1 in the quad geo6r06neg x certificate. -/
noncomputable def certificateQuadGeo6R06NegXMask1 : Nat := sunMask% [
  "89a8f899bffd8ff8f8ffffff89a8f8c9a8f889affc89a8f99ff9f9f9a8f89db9f9ddfdffc9a9f9abbffacd",
  "edfc89a8f8abfbfag20/aff8f9bffdfffff8f8e8fff8a8f8f8f8f8ffaafef8f8f9fff8f8f9b9f9fdb9f9fd",
  "fdfff9b9fffaaafafcecfcf8aff8f8f9f8f8f8f8fdfffdffffffa9a8f9b9bdffaff8f9e8e8f9a8a8f9ecec",
  "fdb9b9fdececfdaffff9a9f8f9ffffffb9f9fbf9b9f9aaaafbedecfda8a8f9a8aff9a8a8f9g13/dedfdddf",
  "dfdffffffccecfcccecfcccecfcccecfccfecfdcffcfccdecffddfdfdfffffffcedffeefefeccfcfceeeef",
  "eeeeffeccecfcddfdfdffffffa9a8f9b9bdfdaff8ffe8e8f9ececfdg12/a8b8f9effcfda9aff9bfbbfbbff",
  "9fbf9b9f9abaafbffffffa8a8f9ffffffa8aff9b9bdf9ffffffcdfcfcddfdffffffffccfdfcccfcfcccfcf",
  "ceefefeccfcfdffffffcdfcfcddfdfdddfdfffdfdfdeefefeccfcfcccfcffccfdffccfcfcg18/bbffff8ff",
  "8f8c8e8f888e8f8c8e8f8ccecfc88f8f9affafa89eff89df9f999f9fbc8e9f8aaeafafdfffd88eff88fe9f",
  "888f8fff9fdf9ffffff8fa9faddfdff8ff8fad9f9fbf8a8faffffff88b8fef8a8fb9ff9fb89a8faffb9fb9",
  "9f9fbc8a9faffffffccecfe88a8fa88a9faffffff99bdfbffffff8fecff9ffdfd8ffff8cfecf88fecf8cff",
  "cf89ffdfd8fecf9fffcf89ffdf99ffdf99ffdffcffdf8affefacfecfc8fecf98feff88ffcf89ffdf9fffff",
  "ffdecfdddfdfdcffcfdccecfdccedfdffffffccfcfdccecfdcffdfdcdecfdffffffddfdffffffffeeeeffc",
  "cecfdeeffffcfedfdccecfdddfdfdg126/89e8f899fdfd8ff8f8cdecfc99f9f9ffffff89e8fc89e8f98ff8",
  "f8ffffff9df9f999f9fbc9e9f8abeafacdecfc99f9f989e9f889e8f8ddfdfdffffff8faaf899bffd8ffaf8",
  "c8eaf888aaf8cfaff899bbff99bbf98ffaff89baf89dbbf9bbfbfbc8fbf8aaaafaddfffd88aaf8aaabfa88",
  "aff8f9bff9ffffffcfecff9bbdff8ff8ffcae8ff9bb9ffcaa8ff8aa8ff9bf9ff8ff9ff8ba8ff9ff9ffdfff",
  "ffcaa9ffaafaffceecffffffff8aa9fffaa8ff9bbdffffffff89a9f999bdfd8ff9f8eaebfa88aff8efabfa",
  "88a9fcccedfd8ff9f889b9f89df9f9ddfdffc8a9f8aaabffccedfcaaabfa88a9f988a9f8f9bdf9ffffff89",
  "fff899fdfdaffefaeffefa88fcf9fafefa88fdfcf8fdf98ffcf889fcf89dfdf999fdfbc8fdf8aafefbccfc",
  "fcaafeff88fdf8affefa99fdf9ffffff8ff9f99ffdfd8ff9f9effbfb8ff9f9cff9f98ff9fdefffff8ff9ff",
  "8ff9f99ff9f99ff9fbcff9f9affbfbcffdfd8ff9f9fff9f9fff9f99ffdf9ffffff89a8f9ffffff8ff8f9c8",
  "e8f988a8f9c8a8f9cdecfd88a8f98ff8f989a8f99db9f999f9fbc8a9f9fffffffdecfd88a9f9aabbfb88a8",
  "f999fdf9ffffff89a8f8ddfdfd8ff8f9c8e8f888a8f8c8a8ff99b9fd88a8f98ff8f889a8f89db9f9ffffff",
  "c8a9f8aaaaffccecfc99b9f9ffffffccecfc99bff9g12/dffdfffffcfccfedfccfedfccfeffccfecfcefee",
  "ffcffcfccffcfcdffdfddffdg14/cfecfcffffffcffdffcfecg22/bffffffaffeaeafaeaaafaeaaafaeaaf",
  "feeaaafbeffafafbbbg15/bbbfbeeeeffeeeefffaaafaebabfbeaaafafbbffbfffffff9b9f9ffbdfdfffbf",
  "af8e9f8f8a9f8f8a9f8f8a9fdf8a9f9fff9f9f9f9f8ffbbfbf9f9fbffa9f8ffabfafcedfdf8a9f8f9a9f8f",
  "9f9f9f9bdf9ffffff89a9ff9fbdfd8ff8f9c8f8f9ffffffc8a9f9ccecfdccecfdfff8f989a8f99db9f9fff",
  "9ffc8a9f9aaaafbccecfd88a9f988b9f988a8f999bdf9ffffffafa8f8b9bdfdaff8f8ffffffa9a8f8e9a8f",
  "8f9a8fca9a9f9aff8f8a9a8f9bfbbfbb9f9fffbbbfbfbaafaedecfcedeffca9a9ffa9a8f8b9bdf9ffffff8",
  "9a8f8ddfdfffff8f8c8e8f888a8f8c8a8f8ffffff99b9f98ff8f889a8f89db9f9ddg10/aaaafaccecfc99f",
  "9f988a9f88fa8f899bdf9ffffffcdecfcbbbfff8ff8f8ffffffaafafacfecfc88a8fc89a8ff8fffff89a9f",
  "f9db9f999f9fbf9b9ffaaaafaffffff88a8f888a9f8ccfffcffbdf9g12/99bffdffffffc8eaff8faff8eaa",
  "ffa88aafc88aaff8ffaf8ffaffafdbbf9bbfbfbc8abf8aaaafacceefc88aaf888abf988aaf899bff9fffff",
  "fcdfcfdffffffcffcfccdfdffcdfcfccdfcffcdfcfceffeffcffcfccdfdfcddfdfdffffffeffffeffffffe",
  "ffefecdfdfdeffffecdfcfcddfdfdffffff9fa8f89fbdfd9ff8f8dfecfcdfecfcdfa8f89fa8fc9fa9f9fff",
  "fff9fa8f8ffffff9ffffbffabfabfbafadfecfc9fa8f89fa9f89fa8f89fbdf9fffffff9a8f8ddfdfd8ff8f",
  "8c8f8f888a8ffd9b9f988affc88f8f9cffcfc89a8f8bfbbfbffffffcfa9f8ffffffeeeffe88a8f98fa9f9f",
  "fffff99bdf9ffffff"]

/-- Packed bitset 2 in the quad geo6r06neg x certificate. -/
noncomputable def certificateQuadGeo6R06NegXMask2 : Nat := sunMask% [
  "2f2afbffbafa2f22ff3f62ffff3ffaff2fff6f7ffe2ffafb7f66fe7fffffff22ff6fe6fe7f7fffffffff2f",
  "26ff2f22ff3f33fb2f2ffa6ffefeafaafae222fa623ffa632afa6262fa6222faf222ff667ffeffffff7677",
  "fe77f7fff666ffef32fag12/eaaeffffffff7337fb6222fa6366faeaaffef223fbf677fff323fff263fbf2",
  "f3fbf22ffff677fff323fbf667fff6f7ffff23fff667fff667fffffffff32ffbf223fff33bfbf263fbf737",
  "fffaabff3377fb3373ffffffff3773fb7f73fbf373ff77f7ff3373fbffffff77f7fff377ff73f3fbf777ff",
  "fffffff377fb3373fb33f3fbbbg10/bffbfb232afb333bfb2322fb2262fffffffff222ffeeffff3722fb76",
  "e6ff66e6fffaaaff662ffb6f67fffffffff226fb22f2ff7f7fff222ffb2326fbaaaafb2fa2fa22b3feffff",
  "ff2fe2faf2a6faf3a2ff77f7ff77e6ffffe6fe66e6fff6e6ff62a2fa66e7feffffff26aefbffffff33b3fb",
  "22a2fa23a6faffffff3b73fbg12/2a62fe6a62fafaf3ff6e77fe2b62fbfeeefefee6fffb73ff6a7ffa6e67",
  "feg12/2a6ffaffffff2a62faef66feeaeafa3733ffbbbbff333bff33f3ff7333fffffffff7f7ff3337ff77",
  "77ff77g10/7733g14/3bf7ff3333ffb333ff33f3ff7f77ffbbbbff2e6afa6e76fe3b73fb3bfbfb6b62fafa",
  "62ff6ef7fe2be2fbffffff6ee6fffa6fff6a62g14/2b6ffa2a62fa7b73fb2a62fa6f6efeaaeafa3333fb33",
  "33fb3333fbf773fb7f77fbffffff7f77ff3333fb7777fffffffff333ff73f3fb7777ffffffffbbbffb3333",
  "fb3333ffbbbbfb3ff7fbbbbbfff266fff676fff36efffbfffff2e6fff267fff677fffbeefff666fff6e6ff",
  "f3f6fff666fff76g11/66ffff66fff377fff266fff36ffffaeeff2262fa7373fb2362fa2362fa6362faf26",
  "2ffffffffa373fb7666fe66e6fff662ff626afa666fffffffffaaeefe2a62fa7f73fb2266fa2766fafffff",
  "f222ffa2236fafbaefa3377fbe266faf226ff6677feabaefb7666ff77f7fff227ff622efe6f67feffffff3",
  "a67fa2226fb3337fbaaaefaa326faaafefa2263ff2237ffafabffaf67ff622ffffaabff6677fffbabff766",
  "7ff6ee7fff323ff6223ff6667ffffffff2227fffaabff3b33ffaefbff2327ffaaebff222afa66fefef32ff",
  "a766efef22afaf23aff767ffe272bfb766efffeeefff2faff722afe6f6ffeffffffbaaefa322ffa777fff2",
  "23afa232effaaaafbe6f6fea2f2faa3f2fae6f6fff3f3fbfaf2fff6f7fea3f2fbf6f6fff7fffff2f6ffe2f",
  "2fae6f7feffffffa2f6faaffafab3f3fbffffffb3f6faaafag122/6666ff6a32fbffffff6262fbe222fbf2",
  "22ff6777ff7333fb7666ff7ee6fffa2affffffff7777ffffffff6226fb6233fb7333fb6666ff6326fbeaaa",
  "fb6222faffffff2322fb6766fe6222fbff22ff77f7ff2322fb766efe77fffff222ff6222fa6667feffffff",
  "a2a7faf223fa3333fb6666ffffffffaaaafaaaaaff2233faf333fb62f2fa7333fbf232ffeffffefffffff6",
  "66ff66e6fff2ffff6af6faff67feffffff2226fa333fffffffff3222fa6ff6feaaaafaffffff3373fb2366",
  "fa3373fb62f6faf262fff677fe2362ff7666fefff6ffffe2ff6262fa6667feffffff2266fe2672fa3373fb",
  "3266fa2b66faaaeafa6a32fa6f32fa6b22fa6a66fafa22fafa22ff6e77fffffffffeeeff6ef6fffa22ff6a",
  "62fa6e67ffffffff6af6fa6a32fa7b33fb7b3ffbefeefeefaafaababfbbbbffaabaafbabeafafffffffffb",
  "fffffffeabaafbg13/bbaffeffefeefeffefffffffbeefaabaafabbfbfbafaafaefeefebbfbfb2f26fa2f7",
  "6fb2f26fa2f66fa6f66feffaeffff77fe3f26fbffeeff6fe6ffff66ff6f26ff6f7ffeffffff6f26fa6f66f",
  "f3f77fb3fa6faff36fbffaefa2a22fa6676fe23f3fa2363fa7222faf262ff7777ff2322fb7ee6fefffffff",
  "222ff6222faf66ffeg12/3333fb3333fb76e6fe2336faaafafaf337fbf33bfbf33ffbfbfbfbffffffff33f",
  "ff7f7fff337fbf7f7fff7f7fff333fff333g15/3f7fff3f3fbf333fbg18/22f2fa323ffa6f66fe3262ff6f",
  "22faf222ff7777ff2332fffefefefffffff333ff622bfa6667fefffffff266faffffffbbbffb2262fbf326",
  "fafffffffb33ff7333ff77f3fffbfbff7373fff333ffffffff73f7ff7777fffffffff333ff7337ff7777ff",
  "fffffffbbfff73b3fffbbbff7377fffbbg10/733fbf632faf732faf666faf622faf722fff677fef733fbff",
  "fffff6eg10/622faf667fefffffff636faf622faf733fbf622faffaefafeaafef62ffa223afaabaffa22fa",
  "fag12/667ffe23fafb7feefeeeeefff22affffaffa666ffeffffff2b6efa222afa333bfb222afa232efaaa",
  "aafa"]

/-- Packed bitset 3 in the quad geo6r06neg x certificate. -/
noncomputable def certificateQuadGeo6R06NegXMask3 : Nat := sunMask% [
  "2f22fbffbafa2f22ff2f62ffff3ffaff2fff6f7ffe2ff2fb7f66fe7ff7ffff22ff6f66fe7f7fffffffff2f",
  "26ff2f22ff3f33fb2f2ffa6ff6feafaafa6222fa623ffa6322fa6262fa6222faf222ff667ffeffffff7677",
  "fe77f7fff666ff6f32fag12/eaaeffffffff7333fb6222fa6326faeaaffaf223fbf677fff323fff263fbf2",
  "f3fbf22ffff677fff323fbf667fff6f7ffff23fff667fff667fffffffff32ffbf223fff333fbf223fbf337",
  "fbfaabff3373fb3373ffffffff3373fb7f73fbf373ff7777ff3373fbffffff77f7fff373ff7373fb7777ff",
  "fffffff377fb3373fb3373fbbbfbfbffffffbbfbfb2222fb3333fb2322fb2262fffffffff222ffeeffff23",
  "22fb7666ff66e6fffaaaff622ffb6f67fffffffff226fb22f2fb7f7fff222ffb2326fbaaaafb2fa2fa22b3",
  "faffffff2fe2faf2a2faf2a2ff77f7ff67e6ffffe6fe66e6fff6e6ff62a2fa66e7feffffff22a6fbffffff",
  "33b3fb22a2fa23a6faffffff3b73fbg12/2a62fa6a62fafaf3ff6e77fe2b62fbfeeefefee6fffb73ff6a7f",
  "fa6e67feg12/2a6ffaffffff2a62fa6f66feaaeafa3333ffbbbbff3333ff3373ff7333ffffffff77f7ff33",
  "33ff7777ff77f7ffffffff7333g14/33f7ff3333ff3333ff33f3ff7f77ffbbbbff2a62fa6e76fe3b73fb3b",
  "73fb6a62fafa62ff6ef7fe2b62fbffffff6ee6fffa6fff6a62g14/2b6ffa2a62fa3b73fb2a62fa6f66feaa",
  "eafa3333fb3333fb3333fbf373fb7f33fbffffff7777ff3333fb7777fffffffff333ff73f3fb7777ffffff",
  "ffbbbffb3333fb3333ffbbbbfb3ff7fbbbbbfff266fff276fff366fffbfffff266fff267fff677fffbeeff",
  "f666fff6e6fff2f6fff266fff767g10/66ffff66fff377fff266fff367fffaeeff2262fa3373fb2362fa22",
  "62fa6262faf262ffffffff2373fb7666fe66e6fff262ff6262fa6667ffffffffaaeefa2262fa3f73fb2262",
  "fa2366faffffff222ffa2236fafbaefa3377fb6226faf226ff6677feabaefb7666ff77f7fff227ff6226fa",
  "6f67feffffff2227fa2226fb3337fbaaaefa2326faaafefa2223ff2233ffafabff2f63ff622ffffaabff66",
  "77fffbabff7667ff66e7fff223ff6223ff6667ffffffff2227fffaabff3333ffaafbff2327ffaaabff222a",
  "fa66fefef32ffa666efef22afaf23aff667ffe232bfb766effeeeefff2faff622afa6f6ffeffffffaaaefa",
  "222ffa777fff223afa232effaaaafbe6f6fea2f2faa3f2fae6f6fff3f3fbf2f2ffe6f7fea3f2fbf6f6fff7",
  "fffff2f2ffe2f2fae6f7feffffffa2f6faaff2fab3f3fbffffffa3f6faaafag122/6666ff6232fbffffff6",
  "262fb6222fbf222ff6677ff7333fb7666ff66e6fff222ffffffff7777ffffffff6226fb6233fb7333fb666",
  "6ff6326fbeaaafb2222faffffff2322fb6666fe6222fbff22ff77f7ff2322fb7666fe77fffff222ff6222f",
  "a6667feffffff2227faf223fa3333fb6666ffffffffaaaafaaaaaff2233faf333fb22f2fa7333fbf232ffe",
  "efffeffffff7666ff66e6fff2ffff62f2faff67feffffff2226fa333fffffffff2222fa6ff6feaaaafafff",
  "fff3373fb2362fa3373fb62f2faf262fff677fe2362ff7666fefff6ffff62ff6262fa6667feffffff2266f",
  "a2272fa3373fb2262fa2366faaaeafa6a32fa6f32fa6b22fa6a62fafa22fafa22ff6e77fffffffffeeeff6",
  "ef6fffa22ff6a22fa6e67ffffffff6af6fa6a32fa7b33fb7b3ffbefeefeefaafaababfbabbffaabaafbabe",
  "afafffffffffbfffffffeabaafbg13/bbaffeffefeefeffeffffffabaefaabaafabbfbfbafaafaefeefebb",
  "fbfb2f26fa2f36fb2f26fa2f66fa6f66feffaeffff77fe2f26fbffeeff6fe6ffff26ff6f26ff6f77feffff",
  "ff2f26fa6f66ff3f37fb2f26faff36fbffaefa2222fa6676fe23f3fa2263fa6222faf222ff7777ff2322fb",
  "7666fefffffff222ff6222fa666ffeg12/3333fb3333fb6666fe2336faaafafaf333fbf333fbf33ffbfbfb",
  "fbffffffff33fff7f7fff333fbf777fff7f7fff333fff333fbg13/3f7fff3f3fbf333fbg18/22f2fa223ff",
  "a6766fe2262ff6f22faf222ff7777ff2332fffefefefffffff333ff6223fa6667fefffffff226faffffffb",
  "bbbfb2222fbf326faffffff7333ff7333ff73f3fffbfbff7333fff333ffffffff73f3ff7777fffffffff33",
  "3ff7333ff7777fffffffffbbfff7333fffbbbff7333fffbbg10/733fbf632faf732faf662faf622faf622f",
  "ff677fef733fbfffffff6eg10/622faf667fefffffff636faf622faf733fbf622faffaefafeaafaf22ffa2",
  "23afaabaffa22fafag12/667ffe23fafb7f6efeeeeefff22affffaffa666ffeffffff232efa222afa333bf",
  "b222afa232efaaaaafa"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3600/"])
private noncomputable def m2 : Nat := certificateQuadGeo6R06NegXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo6R06NegXMask1
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := (sunMask% ["g3600/"])
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := certificateQuadGeo6R06NegXMask2
private noncomputable def m7c0 : Nat := certificateQuadGeo6R06NegXMask3
private noncomputable def m8 : Nat := (sunMask% ["g3600/"])
private noncomputable def m9 : Nat := (sunMask% ["g3600/"])
private noncomputable def m10 : Nat := (sunMask% ["g3600/"])
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9069]
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 30 m1 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [6, 22267, 75428, 9083, 52742, 75497, 50696, 163207, 80342, 221448, 75519, 200152, 9289, 40321,
    242809, 63275, 9218, 9239, 75664, 119898, 22491, 27746, 55343, 22547, 52557, 28026, 52532,
    328, 53978, 63413, 9678, 49531, 137152, 80451, 80360, 22936, 309315, 313281, 242937, 155204,
    249190, 206925, 37575, 586, 48294, 170037, 257841, 91748, 129481, 163309, 232573, 235944,
    86662, 965, 134652, 109754, 161251, 1372, 75872, 100872, 160524, 76560, 240176, 345731, 34905,
    196744, 86045, 197387, 75993, 127344, 56125, 41322, 104323, 11005, 811, 83451, 33866, 135064,
    104489, 215093, 1272, 76117, 236608, 262541, 164650, 76594, 55824, 266912, 23889, 50298,
    64156, 98519, 39147, 296424, 64216, 136969, 27739, 203608, 85868, 134147, 160504, 170383,
    52969, 51283, 77950, 160942, 23239, 48450, 101115, 129555, 23122, 54585, 170999, 248907,
    76245, 23909, 64862, 65072, 155608, 89717, 247272, 238187, 43119, 65211, 201612, 261846,
    171217, 56916, 152104, 40373, 225116, 258907, 104392, 65622, 335220, 311117, 253160, 137987,
    247262, 119759, 41523, 64911, 242230, 271155, 226185, 66492, 170577, 101494, 81184, 98552,
    171112, 38797, 2365, 147073, 12174, 30213, 13005, 225862, 130419, 181420, 56759, 207217,
    80898, 135080, 41628, 1867, 2483, 251142, 101560, 1954, 173403, 191825, 77382, 50447, 262316,
    286854, 181663, 258729, 287093, 197953, 224420, 38575, 23373, 100923, 51349, 34539, 35718,
    188852, 93513, 219972, 215243, 161594, 99969, 237946, 207029, 313374, 2398, 92692, 91945,
    252971, 256916, 303237, 137424, 66521, 337689, 281770, 299536, 12289, 56350, 1928, 56832,
    67627, 85938, 222524, 13041, 202488, 3527, 91995, 252819, 56937, 165425, 161580, 56511, 56977,
    161656, 58717, 111199, 197987, 66674, 128270, 252895, 102721, 242337, 207425, 25635, 52622,
    106210, 42535, 260909, 67959, 215871, 210221, 210863, 42639, 41863, 270220, 122638, 12792,
    170834, 242045, 215944, 195393, 272885, 90370, 177466, 57577, 247648, 130132, 191822, 106835,
    207353, 77894, 283157, 92686, 210078, 220022, 220036, 51804, 32279, 102966, 226773, 181693,
    15202, 263268, 209273, 100033, 136726, 92934, 266086, 122117, 258761, 25582, 147546, 36241,
    101673, 241321, 181556, 249484, 13468, 135261, 184241, 226465, 224097, 258816, 68020, 260913,
    138645, 215896, 91113, 68609, 48784, 68048, 52850, 12711, 78452, 122434, 115339, 136289,
    115357, 243709, 300639, 48846, 52071, 87637, 118931, 14880, 170829, 186071, 165051, 114856,
    288985, 331889, 278853, 114874, 156512, 200440, 123292, 105790, 211413, 226713, 90357, 202268,
    132601, 13957, 106827, 281496, 201012, 89872, 202626, 94124, 57552, 235852, 77109, 188838,
    236118, 184175, 122088, 258741, 203877, 132377, 293619, 92295, 29129, 226406, 200932, 181735,
    54662, 66910, 83905, 166805, 181780, 209316, 3975, 87341, 279787, 171468, 165724, 209357,
    4023, 53452, 112856, 66194, 68121, 293981, 154398, 121814, 249428, 278608, 106543, 4185,
    112890, 327541, 317310, 294885, 248808, 226960, 261433, 276433, 185837, 121914, 99115, 192438,
    154451, 253467, 319169, 296454, 327573, 160779, 340422, 296923, 238387, 118964, 238457,
    139170, 241074, 148466, 305070, 238525, 148634, 167016, 353705, 339216, 322090, 359878,
    271411, 87783, 345853, 209465, 204197, 198486, 328384, 312103, 238612, 110540, 353425, 271431,
    253743, 357050, 211140, 178199, 70081, 223885, 161003, 148850, 356329, 192869, 313901, 204250,
    222819, 356648, 310552, 167300, 84546, 94551, 208106, 214133, 16789, 167432, 94636, 193129]
private theorem eq2c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [81701, 32779, 270005, 306503, 79112, 227895, 259327, 44702, 160092, 91292, 356810, 171959,
    178615, 161432, 107735, 322266, 212353, 149495, 244637, 175997, 94965, 130587, 304183, 333938,
    361898, 342424, 313648, 36716, 32880, 59364, 182295, 154753, 140108, 251281, 123455, 309914,
    217123, 290591, 95464, 337088, 228210, 220634, 358538, 193462, 272425, 276784, 301749, 283333,
    345685, 193488, 146509, 350490, 222930, 53635, 287872, 309117, 6886, 317123, 276867, 337126,
    311191, 6900, 289564, 302824, 254449, 281945, 344582, 157866, 239178, 217615, 349085, 283491,
    353483, 308030, 145656, 99331, 278821, 270244, 248047, 196659, 7431, 305123, 79398, 248073,
    343016, 84875, 36799, 163192, 84924, 46215, 217783, 301177, 344154, 204785, 254587, 285992,
    124637, 79507, 72604, 264309, 179264, 277127, 187434, 124738, 337228, 317176, 198875, 135682,
    82980, 162481, 163913, 104065, 179407, 83000, 330029, 337248, 163346, 46441, 217969, 168573,
    312791, 96687, 199122, 286228, 351704, 264416, 184465, 160362, 335828, 295971, 353528, 315808,
    61503, 61508, 353549, 260083, 218117, 33107, 357097, 351247, 46879, 320373, 168911, 26837,
    317854, 298879, 229079, 221093, 196899, 316653, 347069, 286284, 175524, 125662, 73379, 245789,
    272023, 325084, 73408, 347102, 277421, 153433, 336599, 301344, 286324, 357113, 180008, 176106,
    187721, 280976, 323970, 49228, 292513, 239617, 141704, 61583, 218455, 229233, 353598, 33229,
    256830, 218566, 314273, 27014, 281151, 205240, 9000, 9010, 332797, 180167, 73806]
private theorem eq2c450 : m2c0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [9065]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9065]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-4, -3, -3) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [9069]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-4, -1, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9065]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-4, -3, -1) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [37182, 22267, 22288, 40259, 49470, 22517, 103805, 91388, 129942, 80238, 134802, 214700, 137149,
    9315, 164333, 27701, 153151, 224847, 31572, 100658, 230851, 53978, 206055, 37323, 164297,
    50226, 368, 27746, 23212, 86257, 309315, 164406, 206925, 63707, 49548, 215036, 49531, 282396,
    281749, 63528, 83127, 137152, 86790, 111851, 100738, 158929, 10805, 55504, 23325, 285129,
    29993, 64716, 49873, 91064, 64350, 76283, 64642, 53992, 1588, 52969, 160524, 345731, 34905,
    196744, 249268, 86045, 197387, 161044, 55005, 38484, 234841, 76631, 252626, 219561, 223603,
    155507, 260747, 40412, 27885, 64628, 30161, 103516, 55771, 88936, 76245, 1130, 51008, 111149,
    23293, 206018, 184591, 103491, 1544, 252620, 31484, 76755, 129453, 184860, 55624, 101115,
    30178, 100872, 23909, 160918, 89318, 127419, 63791, 100954, 134147, 76363, 134943, 232152,
    86335, 28419, 160504, 1272, 51349, 64862, 89944, 80835, 185472, 104652, 42049, 66509, 76932,
    261846, 76953, 302548, 185523, 56450, 161580, 226211, 23836, 64757, 100283, 197282, 99969,
    238032, 78013, 238193, 241662, 87159, 340400, 132229, 153157, 65792, 92158, 266078, 29011,
    243479, 76971, 103863, 132283, 31918, 166200, 211789, 165447, 236226, 64972, 104860, 247455,
    102432, 247145, 183601, 197772, 252846, 11268, 81292, 121964, 183544, 242287, 185947, 263342,
    348181, 315135, 112182, 307424, 109868, 36008, 65610, 53427, 103991, 120409, 23859, 93501,
    98806, 248761, 164854, 114223, 64865, 147020, 92621, 89493, 272471, 247272, 137669, 114307,
    215307, 56826, 65403, 236582, 131940, 164937, 201561, 172871, 171217, 262316, 200898, 25281,
    86095, 224437, 247158, 202580, 121540, 215352, 136704, 201635, 43233, 240358, 38028, 240872,
    12027, 119589, 35796, 25635, 54479, 52622, 121664, 132442, 105487, 201383, 262343, 320575,
    319961, 3975, 161317, 309728, 84302, 253426, 293971, 243701, 3045, 52085, 223750, 48871,
    114787, 177412, 13842, 156436, 284865, 230133, 132558, 195393, 257398, 77051, 115533, 236799,
    237680, 68424, 4767, 15113, 67564, 283157, 325880, 222543, 221615, 262327, 121552, 105919,
    147494, 25498, 102448, 92927, 258741, 132377, 102729, 122159, 31942, 144927, 87077, 223692,
    30465, 106193, 13548, 235821, 41804, 271204, 210868, 200293, 68625, 14716, 165664, 68045,
    323605, 43861, 253416, 171424, 68695, 226631, 161785, 135306, 42698, 253291, 88552, 214439,
    147396, 201717, 220269, 118381, 221856, 4189, 153206, 114770, 166469, 100048, 175818, 29288,
    101364, 93281, 215932, 200957, 176673, 316799, 77713, 331889, 78702, 68318, 200440, 102777,
    310539, 67425, 29393, 67466, 145590, 202642, 235852, 211956, 93448, 210150, 67521, 99069,
    186124, 77109, 25985, 272973, 331380, 138047, 226737, 81365, 330888, 67640, 267545, 185615,
    252362, 256303, 66684, 258765, 147362, 274510, 25616, 36279, 192148, 58868, 262544, 41783,
    128447, 52041, 177561, 241353, 210863, 171417, 68743, 133762, 136289, 66977, 115357, 147678,
    110269, 106479, 106480, 33791, 93997, 211941, 123068, 67201, 13922, 154409, 66415, 77076,
    134321, 242388, 258927, 227051, 184290, 164097, 300281, 347662, 118964, 26030, 156852, 238457,
    338112, 320666, 241074, 15686, 313809, 259019, 16006, 306298, 353709, 306325, 213849, 84490,
    265504, 201790, 285625, 237426, 238612, 319335, 167136, 116309, 119634, 257156, 355893,
    211136, 107298, 238639, 49066, 300781, 315312, 291214, 116401, 309793, 273164, 262403, 315338,
    116496, 16433, 294757, 325989, 107415, 16476, 204281, 361636, 195628, 263853, 275791, 178358,
    16789, 16823]
private theorem eq7c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1) c7c0
  = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat :=
  [149126, 44473, 116810, 193129, 348700, 186588, 319430, 84575, 116860, 167643, 44539, 113255,
    139808, 178518, 157156, 328824, 233439, 327721, 186646, 312185, 178603, 329400, 256513,
    162095, 354077, 333060, 70682, 259352, 274560, 317600, 154745, 247824, 117021, 309884, 341175,
    17156, 315681, 308073, 150354, 162228, 72624, 136339, 18522, 295803, 258284, 18588, 18720,
    72787, 19090, 353820, 46445, 19140, 224610, 345278, 141211, 348879, 355148, 53704, 266378,
    19234, 264407, 335824, 158517, 8367, 46644, 289991, 324737, 315808, 310250, 46673, 141308,
    346398, 264547, 172279, 218080, 323908, 298819, 135758, 46739, 161211, 351971, 130747, 320373,
    298879, 292378, 19622, 224713, 316653, 8751, 287004, 292415, 141479, 187610, 347075, 79809,
    230406, 19864, 133112, 150946, 97049, 325145, 249167, 356943, 151007, 35481, 73531, 284758,
    303104, 293756, 361905, 229233, 356991, 187794, 296081, 332797, 354180, 50094, 347885, 260452,
    224290, 315978, 62619, 194743, 205500, 30804, 246429, 346423, 135904, 208874, 296289, 266609,
    199640, 301896, 353227, 316695, 210994, 102114, 49313, 205548, 302447, 354718, 325248, 246570,
    230559, 339051, 37537, 219075, 359845, 352454, 264965, 223369, 310705, 293533, 21569, 342674,
    136034, 111006, 265061, 354280, 355869, 21783, 361927, 248562, 281590, 169602, 265916, 246696,
    98035, 213628, 255906, 316131, 327109, 52698, 188479, 312612, 176231, 277938, 169842, 109339,
    281629, 47973, 136572, 98265, 229902, 338633, 126955, 339776, 103361, 22171, 54547, 314486]
private theorem eq7c450 : m7c0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat := [9069]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-4, 3, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [9069]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-4, 1, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9069]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-4, 3, -3) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9069]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-4, 1, -1) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9065]
private theorem eq12 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 0, 1) (-2, -1, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R06.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 29 dirs19 dirs29 (3,0,1) (-2,1,1) (0,1,1) R06.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq1
    sp1
private theorem done3 : Certified 19 29 dirs19 dirs29 (3,0,1) (-4,-1,-1) (0,1,1) R06.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (3,0,1) (-4,-3,-3) (0,1,1) R06.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (3,0,1) (-4,-1,-3) (0,1,1) R06.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (3,0,1) (-4,-3,-1) (0,1,1) R06.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (3,0,1) (-2,-1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (3,0,1) (-4,3,-1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (3,0,1) (-4,1,-3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (3,0,1) (-4,3,-3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (3,0,1) (-4,1,-1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (3,0,1) (-2,1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 19 29 dirs19 dirs29 (3,0,1) (-2,-1,1) (0,1,1) R06.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq12
    sp12
private theorem done0 : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,0,0) (0,1,1) R06.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done7
    done12

theorem complete : Certified 19 29 dirs19 dirs29 (3,0,1) (-1,0,0) (0,1,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo6.R06.NegX

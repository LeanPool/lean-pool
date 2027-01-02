/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R06Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R06.NegX
/-- Packed bitset 0 in the quad geo5r06neg x certificate. -/
noncomputable def certificateQuadGeo5R06NegXMask0 : Nat := sunMask% [
  "afaff8bffffdaffffaefeff8ffffffffbff9effffcafaff9affff8afaff8ffbff9bffffbefaff8afaffaff",
  "ffffafaffaafaff8efbff8ffbff9ffffff89acf899bdfdeffefaeaeefa89acf8d9bdf98cacfc8aacf9fffe",
  "faabaefa9dbdff9bfdfbcdadffaaaefaceeffc88acfa98adf888acf999bdf9fffffffbbbfbbfbfffaffafe",
  "eaeafafeeefeeaaafaffffffaaaaffeffeffabaafabfbbfbbbfbfbeaabfaaafafaefeffeabaafaffffffaa",
  "aaffbbbffbffffffd9bbfdd9bffdeffefccaeaf9ccaaf8c8aaffc8bafec8aaf9effef8ddbff9ddbbfdf9fb",
  "fbf8abfceafafacceefdc8aaf8dbbbf9c8aafcd9bff9ffffffefeefeb9bfffaffafae8fafab9bbf9e8aaf8",
  "acaafcadaaf9affaf8ffffffbdbbf9b9fffffdffffaaaffafceffcaafafafceffca8aaf8b9fff9ffffff89",
  "a8fc99bdffffffffc8ecf888a8f8f8a8fc88a8fc98a8fffff8f8cdecfcfdfdf9bbfbffeaabfaaaaafaecec",
  "fcf8a8f8fbbbfb88aaf899bff9ffffff8beffafbbffffff9fae8e9faccedffc8ebfaf8a9feffffff8ff9fa",
  "99a9fa9db9fb9df9fbc8affabbbbffecedfe99b9fbcceffeaaa9fa99bdfbffffff9fa8f899bfff9ffff8f8",
  "e8f899bdf9d9a8f8dcecfcdcecfdbff9f999f8fc9fb9fbbbfbfbd8a9f8feaffafffffff8bcf898a9f898f8",
  "fb99bdf9ffffffabaffaffffff9ff8f9efecf9f8a8f8ffffff8aa8fc98a8f99ff8ff89a8f89dbbf999f9ff",
  "d9b9f9ffffffccecfd88a8f888adfcfcecfd9fbdf9ffffffc9a8f8ffbfffcffcf9ebeafac8a8f8c8a8fcc8",
  "affcefa8f9dff9f9c9e8f8ffbbfbd9f9fbc8a9f8fbbbfbceecfcg12/c8aff9g12/abfaff9bfdff8ff8ffca",
  "f8ff8af8ffffffff8af8ff9bf9ff8fffff8bfcfffff9ff9bf9ffffffffaafaffcefcffabf8ffaafdff8af8",
  "ff9bfdg14/bbffff8ff8f8ccedfe88e8fad8e8f8ffffff88e8f98ff8f889effaffffffddfdffffffffaaeb",
  "faccecfc9ce8f888e9f8f8e8fad9fdfbffffff89aaf899bdfdfffcfcc8ecf8aaaafacfa9f8ffffff88a8f9",
  "8ff8f889abf8ffffff99f9fbg12/ccfffc88aff888a9f88faff8dffdfdffffffabfafabbbfffaffafaebea",
  "faabaafaebaafaabaafeababfbaffafaabfafag12/ebabfaabaafaeffffefffffffbabfaafabffbffffbff",
  "ffff89a8f9bbbfff8ff8f9c8e8f98ca8f9ccfffd8aa8fd88a8f9cffcfdedecfd9db9f999fffbcfa9f9baba",
  "fbdffdfdf8aff9ffffff99b9f9ffbfffffffffddeffcb9bffd9ffff8d9eff8d9aff8ddeffcbbaffed9aff9",
  "dffffc99aff89dbfff9ffffbd9aff8bbaffafffffe99aff8bbaffa99aff8fbbffbffffff89f8fc99bdfd8f",
  "f8f8cfe8f888f8f8f8a8f888a8fc88a8f9fff8f889a8f99dbff9b9f9fbeaabfaaaaafaccecff88acf888a9",
  "f888a8f8g18/99fdfdcffcfcf8eaf888e8f8d8e8f8d9f9fd88e8f9fff8fc89eff9ddf9f999f9fbc9e9f8aa",
  "effacceffcaaeafe88f9f8ffffffb9fdfdffffff89a8f89fbdfdeffafad9f9f988a8f8c8fcfa88a8fffff8",
  "fb8ff9f889e8f89fbff9d9f9fbc8a9f9aaaaffceecfcecfcfc98b9f899a8f8dffdfdffffff9da8f8g18/cc",
  "ecffc8f8f8ffecff88a8f99ff9fb89a8f8bdb9f9b9f9fbe8b9f8aaeafaececfc88e8f888a9fa88b8f8bfbd",
  "f9ffffffefeffabfffffaffffafeeefeafeafaefeafaafeafeaeebffaffffaafebfabffbfbbffbfbeeeffa",
  "aeeafaeeeefeaeeafaaeebfaffffffbffffbfffffff9aefcffffffbffefef8fafcb8aafef8aefcb8aafcf9",
  "aafdfffafcb9aaffbdbbfdb9fffffcabfcfabafefceefcb8aafcg12/b9bfffffffff99bff99fbffd8ffff9",
  "cceffda8fffbe8aff9f8affd8faff9fffff989bff9ddfffdd9ffffc8afffaaaffbcceffd88aff988aff988",
  "aff9g12/9bfffa9bffff8ffffacafffa8afffacafffacafffecffffbcfffff8bfffa9ffffbdfffffcefffa",
  "affffacefffe8affff8afffbdfffff9bfffbffffff"]

/-- Packed bitset 1 in the quad geo5r06neg x certificate. -/
noncomputable def certificateQuadGeo5R06NegXMask1 : Nat := sunMask% [
  "afaff8bffffdaffffaefeff8ffffffffbff9effffcafaff9affff8afaff8bfbff9bffffbefaff8afaffaff",
  "ffffafaffaafaff8afbff8ffbff9ffffff89acf899bdfdaffefaeaeefa89acf8d9bdf988acfc8aacf9fffe",
  "faabaefa9dbdff9bfdfbc9adffaaaefaceeffc88acfa98adf888acf999bdf9ffffffbbbbfbbbbfffaffafa",
  "eaeafafeeefeeaaafaffffffaaaaffeffeffabaafabfbbfbbbfbfbeaabfaaafafaefeffeabaafaffffffaa",
  "aaffbbbffbffffffd9bbf9d9bffdcffefccaeaf9c8aaf8c8aaffc8bafec8aaf9cffaf8d9bbf9ddbbf9f9fb",
  "fbf8abf8eafafacceefdc8aaf8dbbbf9c8aaf8d9bff9ffffffefeefeb9bfffaffafae8fafab9bbf9e8aaf8",
  "a8aafca9aaf9affaf8ffffffbdbbf9b9fbfbfdffffaaaffafceffcaafafafceffca8aaf8b9bff9ffffff89",
  "a8f899bdffffffffc8e8f888a8f8f8a8f888a8fc98a8fffff8f8cdecfcfdf9f9bbfbffeaabfaaaaafaecec",
  "fcf8a8f8fbbbfb88aaf899bff9ffffff8baffabbbffffff9fac8e9faccedffc8abfaf8a9feffffff8ff9fa",
  "99a9fa9db9fb99f9fbc8affabbbbffecedfe99b9fbcceffeaaa9fa99bdfbffffff9fa8f899bfff9ffff8f8",
  "e8f899b9f9d9a8f8dcecfcdcecfd9ff9f999f8f89fb9fbbbfbfbd8a9f8faaffafffffff8b8f898a9f898f8",
  "fb99bdf9ffffffabaffaffffff9ff8f9cfe8f9f8a8f8ffffff8aa8fc98a8f99ff8ff89a8f89dbbf999f9ff",
  "d9b9f9ffffffccecfd88a8f888a9f8fcecfd9fbdf9ffffffc9a8f8ffbfffcff8f9ebeafac8a8f8c8a8f8c8",
  "affccfa8f9dff9f9c9a8f8ffbbfbd9f9fbc8a9f8fbbbfbceecfcg12/c8aff9g12/abfaff9bfdff8ff8ffca",
  "f8ff8af8ffffffff8af8ff9bf9ff8fffff8bf8fffff9ff9bf9ffffffffaafaffcefcffabf8ffaaf9ff8af8",
  "ff9bfdg14/bbffff8ff8f8ccedfe88e8fad8e8f8ffffff88e8f98ff8f889effaffffffddfdffffffffaaeb",
  "faccecfc98e8f888e9f8f8e8fa99fdfbffffff89aaf899bdfdfffcfcc8e8f8aaaafacfa9f8ffffff88a8f9",
  "8ff8f889abf8ffffff99f9fbg12/ccfffc88aff888a9f88faff8dffdfdffffffabbafabbbfffaffafaebea",
  "faabaafaebaafaabaafeababfbaffafaabfafag12/ebabfaabaafaeffffefffffffbabfaafabffbbbffbff",
  "ffff89a8f9bbbfff8ff8f9c8e8f988a8f9ccfffd8aa8fd88a8f9cffcfdedecfd9db9f999fffbcfa9f9baba",
  "fbdffdfdf8aff9ffffff99b9f9ffbfffffffffddeffc99bffd9ffff8d9eff899aff8ddeffcbbaffe99aff9",
  "dffffc99aff89dbfff9ffffbd9aff8bbaffafffffe99aff8bbaffa99aff8fbbffbffffff89f8f899bdfd8f",
  "f8f8cfe8f888f8f8f8a8f888a8fc88a8f9fff8f889a8f99dbff9b9f9fbeaabfaaaaafaccecff88a8f888a9",
  "f888a8f8g18/99fdfdcffcfcf8eaf888e8f8d8e8f899f9fd88e8f9fff8f889eff99df9f999f9fbc9e9f8aa",
  "effacceffcaaeafa88f9f8ffffffb9fdf9ffffff89a8f89fbdfdaffafad9f9f988a8f8c8f8fa88a8ffffb8",
  "fb8ff9f889a8f89fbff999f9fbc8a9f9aaaaffceecfcecfcfc98b9f899a8f8dffdfdffffff99a8f8g18/cc",
  "ecffc8f8f8ffecff88a8f99ff9fb89a8f8bdb9f9b9f9fbe8b9f8aaaafaececfc88a8f888a9fa88b8f8bfbd",
  "f9ffffffafeffabfffffaffffafeeefeafeafaefeafaafeafeaeebfbaffbfaafebfabffbfbbffbfbeeeffa",
  "aeeafaeeeefeaeeafaaeebfaffffffbffffbfffffff9aafcffffffbffafef8fafcb8aafef8aafcb8aafcb9",
  "aafdbffafcb9aaffbdbbfdb9fbfff8abfcbabafefceefcb8aafcg12/b9bfffffffff99bff99fbffd8ffff9",
  "cceffd88fffbc8aff9f8affd8faff9fffff989bff9ddfffd99ffffc8afffaaaffbcceffd88aff988aff988",
  "aff9g12/9bfffa9bffff8ffffacafffa8afffacafffa8afffe8ffffbcfffff8bfffa9ffffb9bffffcafffa",
  "affffacefffe8affff8afffbdfffff9bfffbffffff"]

/-- Packed bitset 2 in the quad geo5r06neg x certificate. -/
noncomputable def certificateQuadGeo5R06NegXMask2 : Nat := sunMask% [
  "2222fb6776ff2722fb2262fbfffffff333ff6677ff2f2afb7766ff66e6ffff32ff626ffb6e77ffffffff22",
  "26ffffffff333ffbaabafb6326fbaaaffb2222ff2232fa2f22fa2262fa6232fff222ff6677fef322fb766f",
  "fe6ee6ffff22ff6262fag12/2226fa2222fa33f3fb2223faabaefaaaaafa33f3fbfff3fb2322ff2262fa76",
  "22fag18/7e66fe6ee6fff6e6ff6222fafe67feffffff22a6fa2222fe3b33fb2222fb2b26feaaaafb2222fa",
  "22f2fa23a3ffffe2ff6222fafbaafff677fe6766fff66ffe67e6fff226ff6222fbf777ffffffff2626fe66",
  "22fab333fb3b33ff2366faaafafa2ebafa2e3afa2f3bfa6f7afa6f3bfafebbffffffff2f3aff7e7efe6eff",
  "ffff3aff6efafa6efffeg18/3f3bfb2e3afa3f3efaafbafefaaafbfabafbfbaafbbafefbfbaffbfaaffffe",
  "ffffbfbbfbfeeefffeeefffaaffffaaefbfeefffffffffbaaefbffffffbbbbfbbaaafbbbaffbbaaafba2af",
  "ffa3bfffa3affff3efffe6affff2afffe6ffffa3affff6effff7fffff3ffffe2afffe6efffffffffa2efff",
  "f7ffffb3bfffa2ffffb3affffaafff2aefff2f7ffa2b6ffaf26ffa666ffef26ffff67ffe337ffb777fff67",
  "ffffff6fff626ffeg12/226ffa226ffa337ffb226ffa23fffaaaeffaeaaafaeabafaebaafaeaeefaeaaaff",
  "faaaffeefffeebaafbg13/aaaffeaaafffeefffffffffefaefafafefafbbfffffffffebaefaeaaafaaaaaf",
  "afffffff326fa2262fa622afaff33ff6677fe2323fbffffff66e6fff222ff622efaf777ffffffff2226faf",
  "22ffa333fff222ffag12/672ffaeebffa773ffb676ffa773ffbf62fff6e7ffe672ffb76fffef6effff73ff",
  "f662ffaefeffeffffffeeaffa662ffaffbfff662ffa672ffaeeaffa3262faa272fa337fff2262fa6262faf",
  "262ffeefffe2362fb7666fe66effff373ff7b73fbfffffeg12/6666fef777ff2f6ffaf366faaeeafe2322f",
  "a233ffa2332fafb62fa6322faf363fffffffeebaafbffeefe67e6fff766ff6322fbg18/236ffab333fbfff",
  "fff2326faefeefe2f22faa232faffffff2662faeaaffaf662fffffffffb63fb766efe66f6fff6f2ff6222f",
  "af667feffffff2237fa3f73fb3373fb2222fa6766feffffff22a2fbffffff2722fb2262fbfffffff222ffe",
  "effff33b7fbffffff77f7fff222ff62affb67e7ffffffff2226fb2fa2fb3333fb3622fbffffffaaaefba2f",
  "2ffa2f2ffffffffe6f6ffeafafff2f2ffe6f7ffa3f2fffff6ffe6f6fff2ffffe2f3ffe6f7ffffffffaaf7f",
  "fa2f2ffb3f3ffeaf2ffffffffaafaff6223fa3233fa6767fea263fa6223fafbabff6677feababfb76f7fee",
  "6e7ffffabffeaabfa6667feffffff2627fa2263fab33ffb22a3fa73f7faaaabfafffffffb3fffff6ffefa6",
  "ffafa2ffafaaffffe7ffffb2ffbff6ffefeeffffa2ffffa2ffaff6ffefffffffa2ffafb2ffefffffffaaff",
  "afb2ffafaaffa332afa23bafe23fafa236afa677efefb3bff677ffea36afb777efe6feefffb2bff776ffe6",
  "76ffeffffffe76efe233afa337bfb232afa2f3efaabaaffbfbbfbffffffabaafaaafafaefeefefabafffef",
  "ffeabaafbfeeefeeeeefffbfbffeaaafaeeeffeg12/aafafafbbffbeaaafaabaefaaaaaff2222fa2232fa2",
  "f32fa26f2fa6232faffffff66f7fe2323fb7f67ffeefeffff22ff7333fb666ffeffffffefeefe222afa3b3",
  "3fb2f22faabaefaaaaafa6e6efe3a3afa2b2afa7a6afafbbbfbfaaaff6efffe2baaff7e6efe6efffffa2af",
  "fffffff6e6fffffffff3f3ffb2a2afa3f3ffbaaaaff7fffffaaaffa6667fe3733fb6722fa3773fbf622faf",
  "62fff66fffe2f22fbf6e6feeeeefffe66ff6632ff6667feffffff2626fa26e2ffffffff2f23fe2726fabfa",
  "ffa33f7fb2fb6fa23aefbffffffe2affbffa6ffeffffe2ba6fb76e6fe76e6fff2a6ff66a6fa66e7fefffff",
  "f33bffbaaa6fa3bb7fb66e6fe23affaeefefe"]

/-- Packed bitset 3 in the quad geo5r06neg x certificate. -/
noncomputable def certificateQuadGeo5R06NegXMask3 : Nat := sunMask% [
  "2222fb6776ff2322fb2262fbfffffff333ff6677ff2f22fb7766ff66e6ffff32ff626ffb6677ffffffff22",
  "26ffffffff333ffbaabafb2326fbaaaffb2222ff2232fa2f22fa2262fa6232fff222ff6677fef322fb766f",
  "fe66e6ffff22ff6262fag12/2226fa2222fa33f3fb2223faabaefaaaaafa33f3fbfff3fb2322ff2262fa72",
  "22fag18/7666fe66e6fff666ff6222faf667feffffff2226fa2222fe3333fb2222fb2326feaaaafb2222fa",
  "22f2fa2323ffff62ff6222fafbaafff677fe6766ff766ffe67e6fff226ff6222fbf777ffffffff2226fe26",
  "22fa3333fb3333ff2366faaafafa2e3afa2e3afa2f3bfa2f7afa6f3bfafebbffffffff2f3aff7e7efe6eff",
  "ffff3aff6efafa6efffeg18/3f3bfb2e3afa3f3efaafbafebaaafbbabafbbbaafbbafefbfbaffbfaaffffe",
  "ffffbfbbfbfeeefffeeefffaaffffaaefbfeefffffffffbaaefbffffffbbbbfbbaaafbbbaffbbaaafba2af",
  "ffa3bfffa3affff3efffe2affff2afffe6ffffa3affff6effff7fffff3ffffe2afffe6efffffffffa2efff",
  "f7ffffb3bfffa2ffffb3affffaafff226fff2f7ffa236ffaf26ffa666ffef26ffff67ffe337ffb777fff67",
  "ffffff6fff626ffeg12/226ffa226ffa337ffb226ffa23fffaaaeffaeaaafaeabafaebaafaeaeefaeaaaff",
  "faaaffeefffeebaafbg13/aaaffeaaafffeefffffffffefaefafafefafbbfffffffffebaefaeaaafaaaaaf",
  "afffffff326fa2262fa6222faff33ff6677fe2323fbffffff66e6fff222ff6226fa7777ffffffff2226faf",
  "22ffa333fff222ffag12/672ffaeebffa773ffb676ffa773ffbf62fff667ffe672ffb76fffef6effff73ff",
  "f662ffaefeffeffffffeeaffa662ffaffbfff662ffa672ffaeeaffa3262fa2272fa337fff2262fa6262faf",
  "262ffeefffe2362fb7666fe66effff373ff7373fbfffffeg12/6666fe7777ff2f6ffaf366faaeeafe2322f",
  "a233ffa2332faf362fa6322faf363fffffffeabaafbffeefe67e6fff766ff6322fbg18/236ffa3333fbfff",
  "fff2326faefeefe2f22fa2232faffffff2262faeaaffaf262fffffffff363fb7666fe66f6fff2f2ff6222f",
  "af667feffffff2237fa3f73fb3373fb2222fa6766feffffff2222fbffffff2322fb2262fbfffffff222ffe",
  "effff3337fbffffff77f7fff222ff622ffb6767ffffffff2226fb2f22fb3333fb3622fbffffffaaaefba2f",
  "2ffa2f2ffffffffe6f6ffeafafff2f2ffe6f7ffa3f2fffff6ffe6f6fff2ffffe2f3ffe6f7ffffffffa2f7f",
  "fa2f2ffb3f3ffa2f2ffffffffaafaff2223fa3233fa6767fe2263fa6223fafbabff6677feababfb76f7fe6",
  "6e7ffffabffeaabfa6667feffffff2227fa2263fa333ffb2223fa33f7faaaabfafffffffb3fffff6ffefa6",
  "ffafa2ffafa2ffffe7ffffb2ffbff6ffefeeffffa2ffffa2ffaff6ffefffffffa2ffafb2ffefffffffa2ff",
  "afb2ffafaaffa332afa233afe23fafa236afa677efef33bff677ffe236afb777efe6feefff32bff776ffe6",
  "76ffeffffff676efe233afa337bfb232afa2f3efaabaaffbbbbfbffffffabaafaaafafaefeefefabafffef",
  "ffeabaafbfeeefeeeeefffbfbffeaaafaeeeffeg12/aafafafbbffbaaaafaabaefaaaaaff2222fa2232fa2",
  "f32fa22f2fa6232faffffff66f7fe2323fb7f67ffeefeffff22ff7333fb666ffeffffffefeefe2222fa333",
  "3fb2f22faabaefaaaaafa6e6efe3a3afa2b2afa3a6afa7b3bfbfa2aff6efffe2b2aff7e6efe6efffffa2af",
  "fffffff6e6fffffffff3f3ffb2a2afa3f3ffbaaaaff7f7fffaaaffa6667fe3733fb2722fa3773fbf622faf",
  "62fff667ffe2f22fbf666feeeeefff666ff6632ff6667feffffff2626fa2662ffffffff2f23fe2726fabfa",
  "ffa33f7fb2fb6fa23a6fbffffff62affbffa6ffeffffe23a6fb76e6fe76e6fff2a6ff62a6fa66e7fefffff",
  "f33bffb22a6fa33b7fb66e6fe23affaeefefe"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2880/"])
private noncomputable def m2 : Nat := certificateQuadGeo5R06NegXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo5R06NegXMask1
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := (sunMask% ["g2880/"])
private noncomputable def m5 : Nat := (sunMask% ["g2880/"])
private noncomputable def m6 : Nat := (sunMask% ["g2880/"])
private noncomputable def m7 : Nat := certificateQuadGeo5R06NegXMask2
private noncomputable def m7c0 : Nat := certificateQuadGeo5R06NegXMask3
private noncomputable def m8 : Nat := (sunMask% ["g2880/"])
private noncomputable def m9 : Nat := (sunMask% ["g2880/"])
private noncomputable def m10 : Nat := (sunMask% ["g2880/"])
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [7277]
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 24 m1 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [6, 18331, 63828, 7291, 63881, 43528, 134343, 69542, 181048, 63919, 174, 31341, 24065, 7490,
    7511, 64092, 74710, 108197, 53964, 26239, 100474, 18523, 64131, 183679, 43671, 33223, 426,
    41350, 113552, 69096, 18920, 200265, 128676, 139909, 204502, 169405, 7966, 42443, 69299,
    252659, 255985, 19443, 55020, 30571, 54899, 176533, 47812, 182510, 134510, 174903, 19234,
    69133, 180331, 69115, 54466, 19589, 30441, 210979, 200327, 64387, 150363, 225970, 134485,
    8522, 19519, 85212, 131642, 221984, 259815, 48330, 21187, 87412, 109879, 113727, 83787,
    216045, 8179, 48080, 48342, 26480, 98689, 78908, 112137, 109860, 7675, 211892, 1370, 100968,
    19395, 42505, 20242, 69614, 107781, 31403, 8594, 848, 94851, 29745, 1329, 48373, 140105,
    199839, 27376, 1565, 248013, 24709, 163763, 1611, 190566, 142829, 34293, 279527, 184380,
    74727, 3263, 71895, 135838, 188277, 184093, 1186, 176481, 88463, 96170, 89038, 55864, 159891,
    128899, 83954, 165949, 161435, 136322, 135685, 45830, 106564, 19905, 176720, 192797, 133750,
    135766, 151895, 209866, 2290, 55603, 25162, 1778, 3157, 238198, 195688, 27798, 35637, 26624,
    242438, 133005, 214417, 66422, 1512, 222009, 161478, 94793, 24731, 72162, 206670, 192674,
    21295, 204648, 222038, 69714, 1749, 48547, 55624, 71164, 101347, 20523, 181702, 2403, 49944,
    10838, 101403, 197621, 88173, 89888, 190833, 210000, 96472, 25331, 44270, 58029, 136805,
    127792, 114829, 12518, 169880, 126735, 25562, 96632, 31782, 31794, 219072, 84134, 12720,
    77745, 46192, 57539, 114723, 24916, 12761, 145581, 95386, 67157, 31007, 194971, 76848, 136338,
    48993, 149396, 111270, 128997, 65642, 20548, 3268, 75140, 66496, 92844, 56267, 206870, 65763,
    165504, 12050, 95010, 79920, 92721, 79951, 190630, 69499, 95199, 140260, 156978, 21709, 86378,
    34649, 41704, 140286, 37269, 26812, 2687, 80543, 250134, 252205, 99115, 102364, 109775, 12451,
    11410, 72079, 2829, 30524, 219838, 4223, 90205, 170055, 28802, 42909, 89717, 260109, 109811,
    229767, 66036, 20184, 83914, 58428, 232927, 90351, 58464, 37529, 12741, 35727, 22239, 114123,
    107071, 94510, 28917, 122585, 31596, 86055, 162009, 87686, 89886, 122637, 65287, 263828,
    56329, 122516, 28018, 80474, 173496, 188364, 174987, 168617, 58064, 102372, 231499, 114675,
    101870, 26882, 89697, 177332, 25464, 11585, 10530, 145519, 206957, 3825, 134597, 184491,
    20202, 67168, 140391, 76624, 268103, 67205, 22315, 13161, 128188, 279857, 132740, 233840,
    212725, 145863, 252229, 273678, 276884, 240997, 242366, 67291, 67308, 285720, 72890, 136900,
    93392, 285748, 90851, 287178, 283435, 251271, 157413, 97414, 289221, 235914, 216218, 243316,
    269396, 210950, 115428, 181252, 141019, 260311, 32018, 180695, 72951, 204872, 132158, 77950,
    22445, 97606, 285800, 143103, 152618, 261312, 223958, 59780, 199104, 67467, 14141, 162476,
    165649, 269883, 141111, 274829, 134109, 67528, 230063, 141143, 59961, 269602, 130028, 115598,
    166954, 165688, 214550, 268951, 14391, 60105, 137767, 81377, 292403, 81395, 238989, 22683,
    259225, 155915, 283572, 274303, 51042, 178275, 207836, 22726, 243506, 207853, 217231, 207863,
    157980, 222658, 285844, 260402, 130236, 237396, 123919, 118823, 213193, 267611, 283335, 61164,
    71376, 22995, 223232, 141273, 237518, 110383, 198369, 230188, 273831, 292428, 126543, 116386,
    103763, 85381, 147144, 39477, 153342, 221246, 103849, 232011, 153389, 67860, 143365, 51776,
    254131, 221309, 169317, 110450]
private theorem eq2c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [6100, 245178, 270427, 229393, 153478, 227716, 23123, 23164, 6203, 260648, 61499, 61507, 202391,
    224757, 15716, 134846, 191853, 52122, 186193, 246953, 277030, 82299, 158699, 213488, 104200,
    229436, 150674, 47177, 227863, 104392, 52432, 285899, 45190, 208737, 249659, 133574, 259702,
    227947, 82684, 147807, 144676, 128446, 252725, 6734, 243757, 285918, 16396, 259981, 252171,
    40072, 247206, 186479, 46320, 138482, 240593, 138524, 228065, 218766, 117229, 230490, 29326,
    242954, 43371, 257881, 199197, 62314, 224951, 71427, 257904, 153701, 23380, 245343, 52652,
    232468, 40375, 167551, 131324, 167574, 228180, 248948, 285221, 256864, 264811, 52805, 225739,
    68335, 148185, 70474, 62522, 159140, 75990]
private theorem eq2c450 : m2c0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [7273]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [7273]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-4, -3, -3) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [7277]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-4, -1, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [7273]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-4, -3, -1) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [32766, 18331, 18368, 35363, 18501, 88333, 78700, 108086, 68814, 111874, 180245, 83705, 64118,
    127071, 183199, 53991, 88744, 43649, 18766, 24008, 85522, 188547, 24043, 53951, 18887, 74854,
    94683, 85650, 230965, 54232, 131505, 169405, 42428, 176444, 71511, 113552, 42443, 231212,
    252659, 134998, 54283, 96104, 100243, 106043, 220241, 183680, 141851, 144902, 204550, 270963,
    151465, 92538, 151727, 229727, 195467, 19101, 118353, 31434, 33907, 21211, 225970, 64465,
    8522, 109187, 69623, 1329, 45463, 19745, 165231, 848, 89147, 135234, 88926, 128730, 32858,
    79081, 48107, 33620, 64407, 8532, 183877, 70724, 220045, 27688, 140050, 24960, 54947, 214292,
    214318, 48373, 106513, 189862, 19546, 25059, 87412, 8954, 200283, 70804, 100968, 45708,
    221984, 131783, 48301, 132623, 77182, 94780, 71860, 25119, 190472, 210601, 113943, 76543,
    3028, 45830, 161532, 188627, 48664, 101977, 9195, 88906, 94341, 211214, 206981, 154603,
    268088, 69668, 9070, 65157, 1641, 56558, 200530, 69360, 10127, 71164, 131890, 135511, 101479,
    215635, 20502, 71895, 204612, 128762, 109676, 101521, 206608, 65008, 182478, 65694, 118554,
    94818, 199575, 194415, 84750, 149441, 280911, 55864, 19879, 195482, 194971, 135436, 135462,
    24731, 77467, 9564, 219534, 111677, 101261, 10838, 9242, 55302, 19818, 194923, 182494, 65273,
    155381, 28171, 161409, 33034, 90005, 210014, 25341, 235596, 140272, 101731, 140689, 161721,
    102852, 2708, 33100, 219060, 21957, 273620, 102887, 165557, 11585, 136178, 114514, 98823,
    136237, 90322, 44777, 195665, 57509, 96654, 220452, 11786, 12828, 140391, 106498, 78558,
    144407, 9333, 135650, 36592, 131609, 57665, 101347, 48641, 28387, 159861, 75135, 161790,
    96666, 12888, 122633, 65287, 49503, 33062, 12920, 154775, 11145, 74450, 80077, 216585, 145401,
    95155, 216197, 89438, 58019, 58673, 187608, 161735, 86419, 72585, 74542, 26823, 170002,
    118465, 112307, 149678, 24817, 57085, 194457, 30497, 96906, 24842, 228917, 74158, 37463,
    119187, 89697, 169229, 154830, 267508, 80178, 11562, 226034, 70066, 41805, 226648, 145217,
    155558, 227159, 37929, 144369, 80697, 80586, 37550, 37580, 154850, 90408, 102655, 99264,
    113247, 50601, 21594, 50102, 34507, 50122, 173496, 177098, 73709, 168617, 218379, 72196,
    140311, 256004, 112112, 72079, 2825, 93078, 75370, 101824, 140333, 145750, 10497, 11541,
    157008, 34706, 220539, 126735, 149332, 85300, 214492, 129296, 12741, 46192, 140890, 243238,
    260729, 219000, 166502, 58919, 201145, 122876, 90559, 242366, 145933, 229002, 227188, 268696,
    72890, 175093, 268718, 201406, 44915, 273684, 162268, 287178, 251279, 157413, 160158, 97414,
    184897, 164928, 259774, 173651, 251288, 90993, 216218, 210950, 141019, 259692, 32041, 4866,
    123184, 201459, 123251, 251332, 74572, 99987, 277872, 59531, 259156, 267536, 276605, 282135,
    152656, 178007, 239887, 256280, 201696, 81102, 93442, 196258, 244605, 185127, 38645, 220838,
    97768, 207645, 271048, 81126, 290263, 43427, 81187, 230032, 292439, 59893, 154984, 191368,
    274835, 269602, 259188, 268949, 157849, 269639, 243402, 178180, 224091, 224698, 153567, 67903,
    165737, 61499, 153584, 61507, 202391, 61543, 239952, 250112, 208527, 234430, 126940, 88441,
    279823, 104175, 196772, 192016, 150674, 150709, 275771, 282864, 285899, 45162, 16280, 144676,
    128438, 6734, 196852, 289712, 74309, 61955, 247181, 61969, 224847, 239976, 292463, 247185,
    290287, 254036, 186479, 196884, 124801, 119654, 120361, 224877, 167410, 271935, 43353]
private theorem eq7c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1) c7c0
  = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat :=
  [202796, 202809, 242954, 110584, 288310, 271421, 174351, 224978, 138726, 124974, 225004, 23382,
    283390, 126996, 237899, 167502, 183241, 125066, 127485, 276329, 52824, 118969, 283875, 247914,
    250928, 33776, 91770, 205138, 109363, 289430, 203288, 35219, 108925, 236755, 236811, 42203,
    203337, 98284, 286350, 95770, 182277, 32689, 292474, 259610, 187178, 105488, 214081, 245707,
    179774, 255713, 92062, 265315, 246604, 94276, 227011, 68589, 209573, 231300, 17804, 179846,
    278799, 179932, 40801, 278010, 164576, 286370, 256331, 290969, 267912, 264914, 17973, 265491,
    92168, 271275, 40972, 282763, 278642, 209699, 171396, 286397, 292484, 274619, 87137, 83637,
    151421, 41139, 258843, 159729, 18255, 18302, 35357]
private theorem eq7c450 : m7c0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat := [7277]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-4, 3, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [7277]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-4, 1, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [7277]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-4, 3, -3) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [7277]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-4, 1, -1) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [7273]
private theorem eq12 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-2, -1, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R06.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 23 dirs19 dirs23 (3,0,1) (-2,1,1) (0,1,1) R06.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq1
    sp1
private theorem done3 : Certified 19 23 dirs19 dirs23 (3,0,1) (-4,-1,-1) (0,1,1) R06.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (3,0,1) (-4,-3,-3) (0,1,1) R06.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (3,0,1) (-4,-1,-3) (0,1,1) R06.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (3,0,1) (-4,-3,-1) (0,1,1) R06.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (3,0,1) (-2,-1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (3,0,1) (-4,3,-1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (3,0,1) (-4,1,-3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (3,0,1) (-4,3,-3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (3,0,1) (-4,1,-1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (3,0,1) (-2,1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 19 23 dirs19 dirs23 (3,0,1) (-2,-1,1) (0,1,1) R06.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq12
    sp12
private theorem done0 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,0,0) (0,1,1) R06.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done7
    done12

theorem complete : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,0,0) (0,1,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo5.R06.NegX

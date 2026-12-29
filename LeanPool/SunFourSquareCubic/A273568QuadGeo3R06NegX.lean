/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R06Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R06.NegX
/-- Packed bitset 0 in the quad geo3r06neg x certificate. -/
noncomputable def certificateQuadGeo3R06NegXMask0 : Nat := sunMask% [
  "f9acf8f9a8f8b9fff99bfff88bbcf8fba8fcfdfdfffbbafeabfafa99aff9f9aff999b9f999b9fdfffffff9",
  "b8ff89aafa8feff8c9a8f9fffffff8a8f8f8aff9f8acf8faacf8ffacfcfdfffdfafafef8f8f8ffaef9f8a8",
  "fafaaafff9fdfffeeffef8b8f8f8a8faffa8f8f9a8f9a8f8fff8aaf9b8fffbafacf9fffffffaa8fdfdfdfd",
  "fabaffa8f8f9ecacf9ffffffa8a8fdbbb9fda8aff9a8bff9a8affbafb8f9a9b8f9ccecfcfeecfcfceffdcd",
  "ecfcfeecfcfeeffedffdfdfefefeeefeffccecfffcecfccfecfcddfdfdfceffeeefefeccecfecfedfcffff",
  "ffbdb9fbf8a8fdffffffa8acf9afaff9fffffffdfdfdfbbbffa9fcf9a8bcf9faaafba8aff9b9f9fdb8aff9",
  "acf8f9a8a8fbafaafbada9f9dcfcfffcfcfcfeffffccfcfcfefcfcfefcfcddfdfdfefefedcfcfcccfcfdff",
  "fffffcfcfcfdfffdeefffeeefefefdfdffcffcfccdfcfcfffffffcecfef8eff9f8ecf8aaeefaffffffddfd",
  "fdfafafe88f8f888ecf9f8e8f899f9f999f9fdc8eff898fff8a8e8fa9fe8f8bbfbfb88fffbf8f8faf8affb",
  "8afcfb8bbdfafaaffedffdfffabafe88f8faf8eeffffa8fafffffff9b9ffaaeffac8bafa88e8fe8fa8faff",
  "ffff9ffdf9fffcf8bfeffb9ffdf98ffcf8fffcfcdffdfdfffefe8ffcf88feff9ffecf89ffdf9bg10/b8ffe",
  "f88fecfaaffeff8feff8ccecfffeeefffceffdccfcfdceeffdfeecfdddfdfffefeffecfcfdfffffffcecfd",
  "cfecfdfffffffcefffccfcfdeefeffcffcfdcdecg110/89e8f8fbeafeb9eff98fecfa8becfcfbeafeddfff",
  "dfffeff89f8fdcdecfdf9fcf889e8f899fbfd8bfff889faf8e9e8fa8fe8f8f9e8f8b9bff9ffaafcb8aff9f",
  "fffff8aeff8faeafcfffffffabbfe8afaff8caef9f9fbf988faf89fbbfdaafffa8fbff888fafeaffafc8de",
  "af88afffffaf8fffaefff9eacfffffffffaa8ffdffdfffafaff8bf8ffcafcfffaafff8aacfffbf9ff8aaff",
  "f8abaff8aa8ff8fa8ffcba8ff88adf8ffa9f9b8aff998bff8aaadf8faa9fcfffffffabbfe88f9f8f8aff9f",
  "9b9f9ffffffddfffd88aff888b9f888adfb8fb9f89ba9f899fdf9ffffffb9fff988fcff8ffcf8fafefcfff",
  "ffffffefeaafefaaefefff8fcf88afcff99fdff99fff988fcf888fcfb8ffdf889fcf88ff9f9fff9f9bffff",
  "bfffff98ffff9fff9fddffdfffffbff8ff9f98ffdfffff9fbcffdfd9ff9ff8ffff9cffdff8ffbfb8ff9f9c",
  "ffdfd88a8f9f8e8f9fceffdf9bdf98aacfdfaa9ffddfffdfbbaff88f8f988acf9f8a8f998a8fff9bffd88a",
  "fff88faf998a8fb8fa8fd89a8fdf8a8f8fcb8f8b8bff988acf89bbdf9fffffffdfdfdfafafe8ff8f88ffcf",
  "9f8a8f888a8f899b9fdcceffc88f8f888affa8fb9f8cdecfccfecfcffecffffefffffecfccfecfcffecfcd",
  "ffdfdfffefffffcfcffeefdffecfdcfecfcfffdfdcfeffccffcfccfeefecfecfcffecfcfbbbfbfffffffaa",
  "ffbeaaefaeaaefafeaafefffffffabbffeafafaeaaefbfbbbfbfaaafffbbbffeaaffaeabafaffffffefaaf",
  "aebaafff9f9f9f8a9f8f8aff9f8adf8faadf8faa9fefdfdfffafffff8f9f9f8adf9f9f9f8f8adf8fdb9fdf",
  "8bff8f8b9f8fca9faffabfcf9a9f888a8f9ffffffbbbffb88adf98fecf9faaffdfffffffabaff8ff8f9fff",
  "ffffbaafbf8a8f9ddfdfff9aff988b8f988acfbdfa8f98fa8f9edfcfdffa8f8b9aff9a9adf8fbadf8fbeff",
  "cfdfdfdfbbafeedfcfcfffffff9aaf8ade8f8b9b9ffbffff9a9f8fcb9affaafa8f8a9afff98a8f8fcecfcf",
  "8aff9ffffffeaaefafaa8fcddfdfdfabafe88f8f8f8fcf9f8a8f888a8ffbbbfff88aff888b8f888a8fa9fb",
  "9ffedecfc88a8f8f8a8f8bfbffb88acf88afcfcfaecfcddfdfdfebfff88f8f888bcfdfca8faffffff99b9f",
  "d88aff888f8f88fa8fa8fa8f899a8f888aff8faaaffbfaff989fef88aaef8fafefcfffffdfabafe88faf8f",
  "ffffff8abf8f9bff99fbbfd88aff898baff99bbfbafaaf889aaf8cdfcfcfdfcfcg12/cffcfcfffcfcddfdf",
  "dfffefeeffcfcfffffffdfcfcddfcfcddfdfdfdfffccdfdfcddfcfecffcfccdfcfc9fb8f8ffaffaffeffdf",
  "fffff9ffcf8ffa8ffdffdfdffbafe9ff8f89facfdffa8f89fe8fc9fb9fd9fbff99fb8fc9fbcfadfa8f8bfa",
  "bfaa8a8f8f8bbf8b8eff998aef8fffffffaa8fcddfdfdfbbafea8fcf8fffffff8a9ffffffff99bffdfffff",
  "f8abff8aaaffe8faff8abfafe"]

/-- Packed bitset 1 in the quad geo3r06neg x certificate. -/
noncomputable def certificateQuadGeo3R06NegXMask1 : Nat := sunMask% [
  "f9a8f8f9a8f8b9fff999fff88bbcf8fba8fcddfdfdfbbafeabfafa99aff9f9aff999b9f999b9fdfffffff9",
  "b8ff89a8fa8faff889a8f9fffffff8a8f8f8aff9f8acf8faacf8ffa8fcfdfffdfafafef8f8f8ffacf9f8a8",
  "f8faaafff9b9fffeeffef8b8f8f8a8faffa8f8f9a8f9a8f8fff8a8f9b8fff9afacf9fffffffaa8fdfdfdfd",
  "fabaffa8f8f9a8acf9ffffffa8a8f9b9b9fda8aff9a8bff9a8affbafb8f9a9b8f9ccecfcfcecfcfceffdcd",
  "ecfcfeecfcfeeffedffdfdfefefeeefeffccecfffcecfccfecfcddfdfdfceffeeefefeccecfecfedfcffff",
  "ffb9b9f9f8a8f9ffffffa8acf9afaff9fffffffdfdfdfbbbffa9f8f9a8bcf9faaafba8aff9b9f9fdb8aff9",
  "a8b8f9a8a8fbafaafba9a9f9dcfcfffcfcfcfeffffccfcfcfefcfcfefcfcddfdfdfefefedcfcfcccfcfdff",
  "fffffcfcfcfdfdfdeefffeeefefefdfdffcffcfccdfcfcfffffffcecfcb8eff9f8ecf8aaeefaffffffddfd",
  "fdfafafe88f8f888ecf9f8e8f899f9f999f9fd88eff898fff888e8fa9fe8f8bbfbfb88fffbf8f8faf8affb",
  "88fcfb8bbdfafaaffedffdfffabafe88f8faf8acffffa8fafffffff9b9ffaaaffa88b8fa88a8fa8fa8faff",
  "ffff9ffdf9fffcf8bfeffb9ffdf98ffcf8fffcfcdffdfdfffefe8ffcf88feff9ffecf89ffdf9bg10/b8ffc",
  "f88fecfaaffeff8feff8ccecfdfeeefffceffdccfcfdceeffdfeecfdddfdfffefeffccfcfdfffffffcecfd",
  "cfecfdfffffffcefffccfcfdeefeffcffcfdcdecg110/89e8f8fbeafab9eff98fecf88becf8fbeafeddfff",
  "dfffaff89f8f9cdecfdf9f8f889e8f899f9fd89fff889f8f889e8fa8fe8f8f9e8f899bbf9ffaaf8b8aff9f",
  "fffff8aaff8faaafcfffffffabbfe88faff88aef9f9fbf988faf89fbbfdaafffa8fbff888fafa8ffaf889a",
  "af88afffffaf8fffaafff9aacfffffffffaa8ffdffdfffabaff8bf8ff8afcfffaafff8aa8fffbb9ff8aaff",
  "f8ab8ff8aa8ff8fa8ff8ba8ff88a9f8ffa9f9b8aff998bdf88aadf8faa9fcfffffffabbfe88f9f8f8aff9f",
  "9b9f9ffffffddfffd88aff888b9f888a9fb8fb9f899a9f899fdf9ffffffb9fff988fcff8ffcf8fafcfcfff",
  "ffffffefeaafefaaafefff8fcf888fcff99fdff99fff988fcf888fcfb8ffdf889fcf88ff9f9fff9f9bffff",
  "bfffdf98ffdf9fff9fddffdfffffbff8ff9f98ffdfffff9f9cffdfd9ff9ff8ffff9cffdff8ff9fb8ff9f9c",
  "ffdfd88a8f9f8a8f9fceffdf9bdf98aacf9faa9fdddfdfdfbbaff88f8f988acf9f8a8f998a8fff9bffd88a",
  "fff88b8f998a8fb8fa8f989a8f9f8a8f8f8b8f8b8bff988acf89bbdf9fffffffdfdfdfafafe8ff8f88ffcf",
  "9f8a8f888a8f899b9fdcceffc88b8f888affa8fb9f8cdecfccfecfcffecffffefffffecfccfecfcffecfcd",
  "ffdfdfffefffffcfcffecfdffecfdcfecfcfffdfdcfeffccffcfccfecfecfecfcffecfcfbbbfbfffffffaa",
  "ffbeaaefaeaaefafaaafefffffffabbffeafafaeaaefbfbbbfbfaaafffbbbffeaaffaeabafaffffffefaaf",
  "aebaafff9b9f9f8a9f8f8aff9f8adf8faadf8faa9fcfdfdfdfabffff8f9f9f8adf9f9f9f8f8a9f8f9b9fdf",
  "8bff8f8b9f8f8a9faffa9f8f9a9f888a8f9ffffffbbbffb88adf98facf9faaffdfffffffabaff8ff8f9fff",
  "ffffbaafbf8a8f9ddfdfff9aff988b8f988a8fb9fa8f98fa8f9edfcfdffa8f8b9aff9a9adf8fbadf8fbaff",
  "cfdfdfdfbbafeedfcfcfffffff9a8f8a9a8f8b9b9ffbfbff9a9b8f8b9affaafa8f8a9afff98a8f8fcecfcf",
  "8aff9ffffffaaaefafaa8fcddfdfdfabafe88f8f8f8fcf9f8a8f888a8ffbbbbff88aff888b8f888a8fa9fb",
  "9ffcdecfc88a8f8f8a8f8bfbff988acf88afcf8faa8fcddfdfdfabfff88f8f888bcf9f8a8faffffff99b9f",
  "d88aff888b8f88fa8fa8fa8f899a8f888aff8faaaffbfaff989fef88aaef8fafafcfffffdfabafe88faf8f",
  "ffffff8abf8f9bbf99fbbfd88aff898baff99bbfb8faaf889aaf8cdfcfcfdfcfcg12/cffcfcfffcfcddfdf",
  "dfffefecffcfcfffffffdfcfcddfcfcddfdfdfdfffccdfdfcddfcfecffcfccdfcfc9fb8f8ffaff8ffeffdf",
  "fffff9ffcf8ffa8ffdffdfdffbafe9ff8f89facf9ffa8f89fa8f89fb9fd9fbff99fb8f89fb8fa9fa8f8bfa",
  "bfa88a8f8f8b9f8b8aff998acf8fffffffaa8fcddfdfdfbbafe88f8f8fffffff8a9ffffffff99bffdfffff",
  "f88bff8aaaffa8faff8abfafa"]

/-- Packed bitset 2 in the quad geo3r06neg x certificate. -/
noncomputable def certificateQuadGeo3R06NegXMask2 : Nat := sunMask% [
  "2f22faffffff2f22ffff6bfa7f7fffafbaffaf23faff33fa2f6ffa2f23fa6ff7ffbfbffb2fa2faaffafa6f",
  "62fa2fa2faff22fa2f22fe6f22fa6f23faeaaaff666ffa7ff7ffefbafee223feef32fa6e6fffe62fff6676",
  "feffffff6f6ffa6666fe6362fa62aafaf22ffb6ff2feff23fff667fff223fff26ffbf777ffffbbfff223ff",
  "ff33fffeeffbf667fffeffffffefffff23fbf667fff22ffbf2a3fbfafbfff22bffbffbfb33f3fb3b73ffff",
  "ffff77f7ffbffbffb37ffbbf73fb3f7ffb3373ffffffff3ffffb3f73fbf373fb73f3fbbbfbfff373ff3373",
  "ff3fb3fbffffff2222ff2263fb7777ffafbaffaaabfbffffff2f6ffb2f23fb6676ff232ffb2f22fb6666ff",
  "eeeeff2aa2fbf622fb262fff2fa2ff22efff22a2ff2ffbfbf7f7ffafbafee2a7feafbffa2feffaa2e3ff6f",
  "f6feaaaffbffa2fag12/22b2fbf2a2fa23aafe2f72fa7ee6fe6a63ff2a63fe7f77ffeffefefa6ffag12/2a",
  "63fa6e76ff2e6ffaafeafa2a6ffa7a66fa2ae2fafaeafa3a62ff3f33ff37f3ff3733ff3373ff7777ffbfbb",
  "ffbf33ffbf33ffbfffff3333ff7f7fffbbbfffffffff3f33ff7333ff7ff7fff333ffbbbbff2f6afa2af2ff",
  "2a62ff3b63fa7f77ffaffafeffffffaf72fa2eeffffa63faee76fe2a6ffaffffff2a72fa6a62fe2aeffafa",
  "62fe2a6ffebf33fb3333fbbbfbff33f3fbf777ffbfbbffbf33fbbfbffb3f7ffb7333fb7777ff3fbffb3f33",
  "fbf333fbffffff33b3fbf337fbbbbbffff66fff266fff266fff2f7fff7f7fffffefff26fffff76fffeefff",
  "ff6ffff6f6fff26fffffe6fff377fff377fff2eefff266fff3f7ff2f62fb2262fa2262ff2263fa777fffef",
  "fafea273faaff6fa3f7ffb6f67fe6f7ffe22fffa2f62fa26f2fa6272fa26e2faf272fa226affff66fa2227",
  "fa2226ff2f6ffaffffffafbefeaa27faaf36fa2e6ffa262ffe777fff222ffa6f66feffffffe626fa22e7fa",
  "f226fe2226feffffff6667ffaaabffbafbg10/bbfff223ffaf3bff6e6fff22f3ff66f7ff666fff2f23ffa2",
  "f3ff6223ff22e3fff227ff2223ffff3afa6e6ffea2faff326bfaffffffafbefea22ffbaf3afb2e6ffaffff",
  "fff67efeaaafff6f6eff222aff722afb22bafffa3afff22ffeaff2ffa2ffffe2f2ffa3f3fff7f7ffaffaff",
  "ffffffaff2faaffffbb6f3faeff6ffa2fffaaffffaa2f3fae3f2faa2f2faf2f2faa2fafeg108/efbafb622",
  "2fb6272ff7373fb777ffffffbffe233fbefbafb6e6ffbf2a3fb667effe22fff6f23ff6222fb6f22fb6ba2f",
  "bf222fb622aff3f33fb2622fa2222ff2f63ff7777ffafbafeababfaaf32fa2f6ffaffffffeefffe222ffa2",
  "f22fa22f2fa7b33fb22a2faf6f6fe2222fe2f22fa2222fa2222ff2273fe7777ffbffffea233ffaf33fbfee",
  "ffe2223fa6676fe222ffa3fa2faffffff6622faf2a2faf222fa2222ffffffff2262faf262g14/affafef26",
  "3fbaf7ffaeeeffe2267fa77f7ff6f6ffaefeafa2f62faf262fa22e3faf762fa2262feff22fa7b73ff7b33f",
  "fffffff7f77ffefbafeef27faef3ffb6e6ffa6a27fa6ef6fefe6fff6f2afa7a22fb6afffa6eaffafa22fa6",
  "a32ffffffffefeefeabaaffabebfaffffffaffefeababfabfbafaafeffaababfaeffefeabaffaefeefeaff",
  "afaebfafafffffffbaafaabaafe2f26fa6f66ff2f66ff2f67fa7ff7ffafffffaf27faafb6fa2f6ffa2f27f",
  "a7f76fe2f2ffe6f26ff2f27fa6f26fa3fa6faff3efa2f26fe3f22fe2f22faf222fff263ff7f77ffafbaffe",
  "667feffffff2e6ffe2223fa6676fe333ffb2f22fa2222fa7333fb22affaf226fe2222fffff3fbf333fbff3",
  "3ffff7bfbf777fffffbfff333fbff33fbfffffbff33fbff77fff33ffbff73fbf333fbff33fbf3bbfbf333f",
  "bf333ff2f2efe2a22fa2a23ffffffff7777ffefbafeffffffaf32fa2e6ffb262bfa667ffeffffff2ff6faf",
  "fffffeabaffaabffaf22ffaa22ffe7f33ff7333fffb33ffffffff7777ffffbbfff333ffff33g14/7777ff7",
  "f3fff7f33ff7733ff7333ff77b3fff333ff7337ffffaffaf622fef622fff673faf777ffffbafef623fffff",
  "2faff7ffbfffffff676fef66ffeff22faf632fbfeaefaf6a3fef722faf632feaffafa222ffa222ag10/7ff",
  "fafbafea22bfaaf3bfffe6ffa622bfff67efe222ffa2f2efa6f6ffe622afa66eefefa2afa26fafe"]

/-- Packed bitset 3 in the quad geo3r06neg x certificate. -/
noncomputable def certificateQuadGeo3R06NegXMask3 : Nat := sunMask% [
  "2f22faffffff2f22ffff63fa7f7fffafbaffaf23faff33fa2f6ffa2f23fa6ff7ffbfbffb2f22faaffafa6f",
  "22fa2fa2faff22fa2f22fe6f22fa6f23faeaaaff626ffa7777ffefbafee223faef32fa6e6fff622fff6676",
  "feffffff6f2ffa6666fe6322fa62a2faf22ffb6ff2feff23fff667fff223fff26ffbf777ffffbbfff223ff",
  "ff33fffeeffbf667fffeffffffefffff23fbf667fff22ffbf2a3fbfafbfbf223ffbffbfb3373fb3373ffff",
  "ffff77f7ffbffbffb37ffbbf73fb3f7ffb3373fbffffff3f7ffb3f73fbf373fb7373fbbbfbfbf373ff3373",
  "ff3f33fbffffff2222ff2263fb7777ffafbaffaaabfbffffff2f6ffb2f23fb6676ff232ffb2f22fb6666ff",
  "eeeeff22a2fbf222fb222fff2fa2ff22afff22a2ff2ff3fbf7f7ffafbafea2a3faafbffa2feffa22a3ff6f",
  "f6feaaaffbffa2fag12/22b2fbf2a2fa23a2fe2f72fa7e66fe2a63ff2a63fa7f77ffeffefefa6ffag12/2a",
  "63fa6e76ff2a6ffaafeafa2a6ffa7a62fa2ae2fafaeafa3a62ff3f33ff33f3ff3333ff3373ff7777ffbfbb",
  "ffbf33ffbf33ffbfffff3333ff7f77ffbbbfffffffff3f33ff7333ff7ff7fff333ffbbbbff2f62fa2af2ff",
  "2a62ff3b63fa7f77ffaffafeffffffaf72fa2e6ffffa63fa6e76fe2a6ffaffffff2a72fa6a62fa2aeffafa",
  "62fa2a6ffe3f33fb3333fbbbfbff33f3fbf777ffbfbbffbf33fbbfbbfb3f7ffb3333fb7777ff3f3ffb3f33",
  "fbf333fbffffff33b3fbf333fbbbbbffff66fff266fff266fff2f7fff7f7fffffefff267ffff76fffeefff",
  "ff67fff676fff26fffff66fff377fff377fff2e6fff266fff3f7ff2f62fb2262fa2262ff2263fa7777ffaf",
  "fafea273faaf72fa3f7ffb6f67fe6f7ffe22fffa2f62fa22f2fa6272fa22e2faf272fa2262ffff26fa2227",
  "fa2226ff2f6ffaffffffafbefea227faaf36fa2e6ffa2227fa777fff222ffa6f66feffffff6226fa22a7fa",
  "f226fa2226feffffff6667ffaaabffbafbg10/bbfff223ffaf33ff6e6fff22f3ff6677ff666fff2f23ff22",
  "f3ff6223ff22a3fff223ff2223ffff3afa666ffe22faff326bfaffffffafbafea22bfbaf3afb2e6ffaffff",
  "fff67efeaaafff6f6eff222aff722afb22bafff23afff22ffeaff2ffa2ffffa2f2ffa3f3fff7f7ffaffaff",
  "ffffffaff2faaffffbb2f3faeff6ffa2fffaaffffaa2f3fae3f2faa2f2faf2f2faa2f2feg108/efbafb622",
  "2fb6232ff7373fb777fffffbbffe233fbefbafb6e6ffbf223fb6676ff622fff6f23fb6222fb6f22fb63a2f",
  "bf222fb6222ff3f33fb2222fa2222ff2f63ff7777ffafbafeababfaaf32fa2f6ffaffffffeefffe222ffa2",
  "f22fa22f2fa7333fb22a2faf6f6fe2222fe2f22fa2222fa2222ff2273fa7777ffbffffea233ffaf33fbfe6",
  "ffa2223fa6676fe222ffa3f22faffffff6222faf2a2faf222fa2222ffffffff2262faf262g14/affafef26",
  "3fbaf7ffaaeeffa2263fa7777ff2f6ffaafeafa2f62faf262fa22e3faf362fa2262feff22fa7b33fb7b33f",
  "fffffff7f77ffefbafeef23faef3ffb6e6ffa6a23fa6ef6fefe6fff6f22fa7a22fb6afffa6aaffafa22fa6",
  "a32ffffffffefeefeabaaffabebfaffffffaffafeababfabfbafaafeffaababfaeffefeabaffaefeefeaff",
  "afaebfafafffffffbaafaabaafe2f26fa6f66ff2f26ff2f67fa7f77ffafbfffaf27faaf36fa2f6ffa2f27f",
  "a7f76fe2f2ffa2f26ff2f27fa6f26fa3fa6faff36fa2f26fe3f22fa2f22faf222fff263ff7f77ffafbaffe",
  "667feffffff2e6ffa2223fa6676fe333ffb2f22fa2222fa7333fb22affaf222fe2222fffff3fbf333fbff3",
  "3ffff73fbf777fffffbfff333fbff33fbfffffbff33fbff77fff33ffbff33fbf333fbff33fbf3b3fbf333f",
  "bf333ff2f22fa2222fa2223ffffffff7777ffafbafeffffffaf32fa2e6ffb2223fa667ffeffffff2ff2faf",
  "fffffeabaffaabffaf22ffa222ffe7f33ff7333fff333ffffffff7777ffffbbfff333ffff33g14/7777ff7",
  "f3fff7f33ff7333ff7333ff73b3fff333ff7333ffff2ffaf622faf622fff673faf777ffffbafef623fffff",
  "2faff7ffbfffffff676fef66ffeff22faf632fbfeaafaf6a3faf722faf632feaffafa222ffa222ag10/7ff",
  "fafbafea22bfaaf3bfffe6ffa222bfff67efe222ffa2f2afa6f6ffe622afa66eefef22afa22fafe"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3240/"])
private noncomputable def m2 : Nat := certificateQuadGeo3R06NegXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo3R06NegXMask1
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := (sunMask% ["g3240/"])
private noncomputable def m5 : Nat := (sunMask% ["g3240/"])
private noncomputable def m6 : Nat := (sunMask% ["g3240/"])
private noncomputable def m7 : Nat := certificateQuadGeo3R06NegXMask2
private noncomputable def m7c0 : Nat := certificateQuadGeo3R06NegXMask3
private noncomputable def m8 : Nat := (sunMask% ["g3240/"])
private noncomputable def m9 : Nat := (sunMask% ["g3240/"])
private noncomputable def m10 : Nat := (sunMask% ["g3240/"])
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [8093]
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 30 m1 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [6, 20091, 69908, 49814, 84757, 27337, 27310, 36329, 20275, 20458, 35853, 74579, 203174, 28379,
    183656, 8393, 38849, 224041, 59083, 70192, 25535, 51816, 25650, 49485, 26026, 49492, 52143,
    20435, 456, 50810, 59237, 59336, 8772, 47310, 8699, 92795, 135843, 627, 306332, 109895, 74686,
    189198, 150933, 52009, 80391, 144162, 52115, 217480, 180792, 79357, 181723, 236545, 85604,
    59763, 70896, 35248, 95971, 142220, 70464, 221568, 313923, 32889, 9725, 1083, 48090, 271064,
    60168, 185624, 80278, 70537, 102415, 21279, 52899, 77147, 123802, 118265, 144333, 214157,
    142851, 77375, 46181, 212088, 116136, 26094, 1093, 122044, 157556, 48454, 39505, 100378,
    116335, 118226, 94599, 1891, 198659, 50888, 110385, 70825, 59603, 21228, 96200, 131108,
    120072, 1615, 76752, 122321, 21392, 228228, 93396, 77849, 74892, 124220, 60921, 82485, 104186,
    136669, 63054, 54516, 198680, 1357, 104559, 198850, 75182, 138485, 76160, 175234, 218664,
    76206, 190573, 39985, 75225, 100645, 95287, 110459, 239927, 248675, 191229, 86180, 196368,
    85744, 118325, 208037, 222218, 252732, 71336, 53500, 256542, 53045, 217517, 229301, 61199,
    100744, 29164, 263181, 110446, 53150, 261138, 77454, 21814, 79696, 75287, 212107, 199447,
    151982, 135423, 180648, 128415, 29540, 77479, 216322, 71323, 271236, 74945, 131318, 157821,
    29025, 53701, 62071, 71994, 158224, 219623, 23366, 142717, 291661, 102920, 189812, 116647,
    86964, 48158, 53925, 63271, 206539, 55163, 40285, 221760, 2754, 62334, 40724, 87304, 248839,
    204894, 179313, 243924, 72219, 12585, 259694, 271917, 154147, 219413, 175822, 156553, 185521,
    276079, 147334, 203457, 206675, 276788, 208384, 26275, 55598, 5093, 248563, 5129, 112705,
    55702, 317844, 48525, 204433, 60873, 22258, 60981, 131189, 180271, 123937, 110885, 10402,
    110644, 75428, 119049, 142265, 112119, 179267, 163571, 237072, 138560, 80685, 117013, 119877,
    138624, 104795, 167337, 119908, 55205, 30473, 248373, 46341, 78127, 83745, 147119, 81050,
    138701, 12383, 48162, 143173, 225047, 104240, 22015, 4256, 41444, 272365, 109003, 151653,
    97462, 144571, 152453, 4374, 4411, 182331, 179041, 193265, 77322, 139017, 22744, 143078,
    112457, 49039, 260496, 87061, 147259, 156534, 245055, 211952, 111967, 146538, 231514, 248752,
    280262, 108648, 179203, 87119, 55550, 199764, 169137, 12833, 287551, 232590, 169159, 41141,
    278166, 103538, 13723, 23707, 91253, 110624, 198063, 11107, 111374, 85991, 278085, 213582,
    205083, 138590, 165765, 97012, 169068, 33823, 86407, 124882, 54856, 40645, 78108, 2784,
    103007, 4032, 97371, 21971, 61704, 232164, 205816, 2877, 132092, 222372, 163716, 111878,
    96707, 183766, 111950, 112529, 199753, 197236, 62912, 55558, 101027, 183791, 22123, 208660,
    56085, 55693, 64049, 81230, 139121, 306616, 237303, 257051, 141747, 129486, 208734, 35760,
    257335, 299814, 225205, 273505, 315253, 285354, 147715, 276156, 246447, 225419, 167448,
    108665, 132547, 165580, 257878, 236244, 5440, 98288, 105972, 314710, 282903, 327784, 268096,
    250086, 323284, 108161, 5550, 214889, 106048, 325323, 205293, 106115, 322685, 14833, 257603,
    205332, 65367, 148124, 14861, 106210, 65384, 125348, 282924, 310695, 200496, 65615, 174760,
    169962, 252839, 65660, 98717, 101168, 237349, 182562, 209203, 5753, 193900, 238145, 98833,
    297011, 319847, 304615, 78462, 285276, 176533, 33067, 76380, 88023, 209229, 176617, 256373,
    253772, 173543, 98922, 82341, 246649, 73507, 303695, 223243, 314580, 170231, 215062]
private theorem eq2c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [112816, 66174, 137582, 136854, 130049, 73568, 15521, 180665, 289307, 326489, 242751, 119311,
    220226, 235822, 240751, 317172, 43170, 302367, 113149, 133434, 207536, 125952, 304644, 133476,
    143323, 203805, 203815, 324503, 215153, 66698, 6618, 176976, 50441, 6670, 315289, 193312,
    285549, 222031, 177276, 177292, 303138, 237245, 149019, 78619, 286452, 284661, 142028, 164732,
    312963, 122802, 117638, 195323, 196742, 16439, 310809, 177399, 201549, 301369, 265874, 262338,
    161035, 215330, 319251, 56969, 226636, 67505, 209847, 226646, 238687, 183850, 184703, 215414,
    89139, 164863, 73865, 252032, 113995, 277032, 140830, 114258, 321978, 275299, 149230, 57598,
    306110, 16980, 324839, 153401, 7571, 57678, 273016, 270266, 319927, 262533, 307249, 190228,
    304280, 277194, 226956, 17063, 210120, 68023, 187669, 288724, 277220, 282177, 179808, 168315,
    189578, 327792, 68132, 44421, 7790, 205729, 190950, 197395, 149454, 237407, 220993, 7850,
    255381, 128749, 262591, 264776, 153489, 187823, 317240, 277249, 285111, 309000, 149695,
    210227, 223475, 234180, 90107, 258450, 282254, 90149, 74083, 276011, 44704, 281431, 78793,
    135729, 322170, 84674, 284514, 38353]
private theorem eq2c450 : m2c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [8089]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [8089]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-4, -3, -3) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [8093]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-4, -1, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [8089]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-4, -3, -1) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [35102, 20091, 20112, 47102, 141158, 74561, 141, 45693, 35547, 51778, 76683, 33438, 8259, 20233,
    197996, 123741, 8275, 145181, 25589, 28836, 107447, 45708, 50810, 145145, 48034, 384, 188999,
    35227, 25650, 20876, 79825, 235680, 240108, 59542, 52115, 280067, 79595, 253515, 25624, 95901,
    196961, 217558, 269039, 207926, 189807, 8699, 138138, 142220, 313923, 32889, 60364, 9893,
    52192, 39755, 79332, 26324, 203289, 138179, 239371, 180792, 229252, 79357, 181723, 142660,
    188962, 231948, 29452, 168444, 59790, 51901, 116311, 46199, 29115, 71115, 231970, 205891,
    21581, 261497, 27497, 118215, 145542, 1468, 52513, 118252, 48065, 84824, 48496, 1646, 9013,
    60274, 9962, 60119, 171947, 128319, 74747, 96188, 93371, 96037, 1357, 184472, 36599, 35644,
    39680, 36652, 22180, 70965, 93396, 1424, 21392, 50166, 259497, 217232, 94637, 11144, 241912,
    136605, 129409, 61986, 59644, 70825, 60520, 175244, 218664, 40401, 180390, 48617, 230458,
    71862, 146103, 10113, 271236, 71338, 53500, 131318, 199065, 54501, 29025, 29597, 247979,
    154943, 45855, 48819, 53657, 96368, 171906, 119028, 278004, 54625, 191249, 214179, 151354,
    236101, 76160, 141465, 76206, 100645, 136312, 48769, 235015, 40492, 287177, 131574, 50218,
    271526, 71926, 119811, 263775, 310022, 22462, 96148, 38831, 181964, 284263, 120103, 182032,
    26735, 199075, 104793, 2691, 124399, 53904, 123201, 103318, 142735, 131872, 111556, 111578,
    101734, 2784, 63868, 55327, 12341, 141408, 175670, 12383, 278146, 62497, 108868, 112383,
    103454, 272361, 129737, 204940, 62688, 169115, 86635, 72996, 223469, 71573, 37734, 145905,
    77739, 104942, 11552, 29949, 218563, 55558, 197629, 259653, 169159, 146697, 54235, 208662,
    185985, 71653, 131790, 8937, 71349, 3501, 26634, 124625, 172289, 154103, 189946, 191200,
    77541, 268321, 219610, 185393, 62071, 34084, 85991, 229359, 163843, 137937, 185166, 163427,
    269139, 182275, 91601, 208478, 72704, 86436, 291657, 36962, 214236, 224605, 124309, 119877,
    192848, 144541, 40275, 260417, 3981, 63314, 203623, 47509, 261607, 83201, 62433, 259609,
    62461, 40301, 135456, 72187, 21979, 77684, 5023, 96649, 240580, 163716, 193265, 61745, 257742,
    147205, 21623, 86652, 87063, 147259, 86656, 11510, 62773, 41491, 62803, 41009, 203658, 111950,
    158822, 276079, 239950, 179203, 87105, 63613, 29399, 23668, 5074, 4615, 2996, 87159, 4626,
    56078, 63716, 282833, 27844, 30215, 61147, 116963, 230880, 163579, 256636, 172072, 124896,
    208492, 116553, 138624, 217953, 40724, 63335, 235076, 254072, 136262, 22015, 105281, 40876,
    138999, 211400, 111120, 199343, 308154, 301846, 124950, 225059, 111745, 252749, 156715,
    152528, 155044, 259694, 175808, 151729, 197673, 179175, 76051, 62971, 112046, 72373, 278166,
    30654, 142335, 291884, 14079, 139089, 64032, 300450, 289080, 305148, 64114, 320756, 109024,
    237861, 141732, 257051, 271461, 307842, 208734, 14149, 225195, 139254, 316055, 305265, 125094,
    73168, 291529, 75617, 159334, 137450, 249202, 232726, 50358, 314544, 324271, 257867, 325478,
    64908, 244098, 327823, 257878, 249341, 167499, 14677, 249553, 190032, 65061, 176223, 299290,
    323290, 179475, 225531, 256893, 280632, 254317, 98362, 42190, 147959, 289947, 155437, 176327,
    283586, 125319, 98574, 23891, 327828, 176380, 65437, 225715, 87844, 266895, 320257, 300651,
    310613, 252837, 283626, 174130, 148330, 320279, 319845, 286295, 285276, 109285, 87983, 327260,
    274627, 294352, 46603, 256375, 253772, 186619, 144806, 98922, 187310]
private theorem eq7c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1) c7c0
  = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat :=
  [215328, 271222, 308837, 126541, 308244, 122836, 269977, 327843, 67584, 134015, 309354, 73801,
    170808, 170885, 182827, 285611, 183945, 287352, 84559, 247148, 247152, 57459, 89515, 114216,
    89543, 142033, 257634, 117789, 323100, 281102, 57647, 57678, 114400, 305668, 89732, 149296,
    260139, 286888, 319052, 179797, 187644, 287958, 313637, 236767, 168307, 206927, 190950,
    284036, 296603, 267510, 201937, 221013, 17390, 262550, 264776, 134517, 302661, 149531, 153503,
    304095, 251277, 255416, 283315, 305736, 303249, 256317, 309000, 149681, 149727, 237279, 38329,
    258450, 277281, 251324, 197415, 255684, 134737, 195898, 114923, 156084, 320376, 141113,
    257538, 38367, 122962, 311241, 178215, 285060, 207268, 184278, 69031, 101360, 243690, 202659,
    150000, 120208, 291268, 318510, 150029, 227538, 184290, 90789, 216057, 275583, 122991, 316349,
    69252, 197885, 69358, 99620, 27190, 101495, 239867, 307651, 214015, 108432, 307397, 35453,
    221443, 241589, 216132, 245606, 181502, 239882, 205863, 101981, 268151, 193176, 285784, 99819,
    210826, 127857, 320429, 304239, 312867, 196878, 150510, 165375, 19737, 150567, 58697, 69658,
    293944, 156312, 315987, 47027, 211897, 75760]
private theorem eq7c450 : m7c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat := [8093]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-4, 3, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [8093]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-4, 1, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [8093]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-4, 3, -3) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [8093]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-4, 1, -1) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [8089]
private theorem eq12 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-2, -1, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R06.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 29 dirs17 dirs29 (3,0,1) (-2,1,1) (0,1,1) R06.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq1
    sp1
private theorem done3 : Certified 17 29 dirs17 dirs29 (3,0,1) (-4,-1,-1) (0,1,1) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (3,0,1) (-4,-3,-3) (0,1,1) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (3,0,1) (-4,-1,-3) (0,1,1) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (3,0,1) (-4,-3,-1) (0,1,1) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (3,0,1) (-2,-1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (3,0,1) (-4,3,-1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (3,0,1) (-4,1,-3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (3,0,1) (-4,3,-3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (3,0,1) (-4,1,-1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (3,0,1) (-2,1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 17 29 dirs17 dirs29 (3,0,1) (-2,-1,1) (0,1,1) R06.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq12
    sp12
private theorem done0 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,0,0) (0,1,1) R06.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done7
    done12

theorem complete : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,0,0) (0,1,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo3.R06.NegX

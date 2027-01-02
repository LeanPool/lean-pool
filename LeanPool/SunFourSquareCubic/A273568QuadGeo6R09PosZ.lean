/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R09Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R09.PosZ
/-- Packed bitset 0 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask0 : Nat := sunMask% [
  "ffffff9ff7959f51f19f31519f1911ff5555bffb33ff1111g12/9ff311ff1111ff1313ff3955ff5f119f1f",
  "15ffffffdf7111bf333fffffffff95fbfff755ff37ffff1511bf1513ffffffbfff33bf1d11ffffffbf3d11",
  "bff715bf1ff1ffffffff1515ff7f77ff1f95ffffffff3513bf373fbfd591fff9fb9ffb199ff9f99ffb19bf",
  "fb3bfffd5dbffb3b9ff919ffffff9ff9999ffb59fffffffffd19dff91dffff3b9fffbdg18/9fff5bfff1ff",
  "9fff53ffffffbff191dffd55fff555bffb339fff1fffffff9ff111dff3719ff91ffff111dff555ffff1b9f",
  "ff3fffffffdff9f9bff3ff9fff19fff1fffff713dff5f7fff1179ff113fff557bffb3ffff99bffffffbff1",
  "139fff339ffff3fff11fdfff17ffff139fff17fffffffff113bff33f9ff113ff99f9dffffd9f99fb9f99f9",
  "9f9bf9fffdfdffffff9f99f9ffffff9fbbf99ffbf9dfddfdff99f9ff99fdff9ff9g12/dffffdbfbbff9f99",
  "f9fff9f9ffff11ff91f1ff9111ffffffffd555fffb33ff9111fffffffff153fffffffff111fff999ff9115",
  "ff9f19ff9f55g14/bf3fff99f9ff95ff9ff3179f99ffffffffbf3f37ff5557fffb379f111fffffffbfbbbf",
  "bff3g10/999fdf1117ff5f1f9f1f17ffffffdf339fffffff9ff117ff9ff99ffff19f1ff19f1ff1ffffffff",
  "dff5ffffff9f1ff1ffffffdf7ffd9ffff19f1ff1ff5ff5df1ff7ff5ff1bf1ff7ffffffdf3ff1bf3fff9f1f",
  "f1ffbffbfffbbbbfbffbbfbbbbg18/bfbbbbffffffbfbbbbbffbbbbfbfbbffbbbbffbbbfffbfbfbfbfbfff",
  "ffffffbbbbbfbbffbfbfbbffffff9fff339f9bf99f13119f1311ff5755bffb339f1311g18/9f9bb9ff135f",
  "df1715ff5f11df5f55ffffffdf3751ffbbbf9ff391ff91ff9ff3199ff1f19f31199f1111ff5557fffb339f",
  "f111g12/dff3119f1111ffffffdf111fff1f119f1f15ffffffdf3115bfbfbf9f1f11ff91f99ffff19ffff1",
  "dff1f1ffffffff55ffbffbf39f99f9ffffff9f31f19ff3f5df55f7ff1ff1df9bfdff3ff99f1ff5ffffffff",
  "b9f9bf73ff9f11f1ffb9f9fffbf3ffb9f1ffffffff79f9ff7df5fffbf7ff39f1ffffffffb9f9fffbf1ff3d",
  "f1ff7df5ff39f7ff3ff3ff3ff5ffffffff3df1ff3fffff39f1ff91f9fff311ff13f9ff1f11ff1111ff5d5d",
  "ffff7fff1591ffffffff3311ffff51ff1111ffffffff1115ffff31ff9f15fffffffff133ff333fff1117ff",
  "d1f9dffff1df91f1df13f1df11f3ff57f5fffbffff3ff3ffffffdf35f1dff3f5df55f5ffffffdf11ffff3f",
  "f1df9ff5ffffffdf31f1ffffffdfb1f1fff1f9dff755ff11f19ff111df1111ff5575bffb339f9b11ffffff",
  "9f33139fff119f911dff3333df3915ff1f919f9f9dffffffdfbd99ffffff9f3115ff91fb9ff3119f91f1bf",
  "b3fbbfbf3bffdd55ffffff9f9111ffffff9fb999dff755bfb3f3fff55fff9115ffbf339f9f15ffffffffb1",
  "11bfbbff9fd111ffdffdbffbfb9f11f1dfddddbf1ff1ff7555fffb339fd111ffffff9f31119ff3519f1119",
  "ff1111dff115ff1f3f9f9f5fffffffff3f11ffffff9ff111ffb3f9dff3119f33f1bfff99ffffffff7755bf",
  "fb33bf3311ffffff9f3f119ff311ff7755ffffffdf3315ff3f119f3f15g18/9ff311g122/91ff9ff31f9f1",
  "1ff9f111f9f11ffff555fbffbbf9ff11fffffffdf313fdff31f9f9f9fff333fdf1b5fff1f1fbf3f3ffffff",
  "fdf311fbf733f9ff19fffd5fddff715df15f5df1515df9f1dff7555ffff37df1515ffffffdfbd9ddff715d",
  "f1515ff151fdf1f55ff1ff7df1f15ffffffdf3df5ff373fdf1515ff99f9fff7119ff1f19f11119f1519ff5",
  "d5dffffff9f999dffffff9f3111bff31fffffffff9999df111fff1f319f1f15ffffffdf3111bfb33f9f111",
  "1ffb9f9fffffffffbf99f99f99fbb99ffddffffffff9f9999ffffff9fff99dfffdf9f9999ff999bdfb9fdf",
  "f9f999fdf9dffffffdfbb9fffbbbfdfb9b9ff91f99ff359bf33f39f11f1ffffffff5755bfff739f1111fff",
  "fffff71f1ffffffbf33b3ff11f1ff3337ff3f339f3f15g12/bf333f9f3111fff1f9dff3119ffff9dff7f5d",
  "ff1f1fff555bffb339ff11bffffff9ff111dff3119ff999fff337g10/119fff1fffffffdfff11ffff7ffff",
  "111ffb9f9dff3319f31f19f39119f3113ff7555fffb339fb9d9g18/9f3119ffffffdf3115ff3f119f3f37f",
  "fffffff3111ff33ff9f3111fff1fd9ff31d9f11f5ff11f5ff11f5ffd555bffb37bf111fffffffff31159ff",
  "3159f1f15ff9155dff115ff1f159f1f15ffffffdf3355ff777f9f111dg120/"]

/-- Packed bitset 1 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask1 : Nat := sunMask% [
  "ffffff9ff3159f11f19f31119f1111ff5555bffb33bf1111g12/9ff311ff1111ff1313ff3115ff1f119f1f",
  "15ffffffdf3111bf333fffffffff95fbfff755ff37ffff1511bf1513ffffffbfff33bf1511ffffffbf3511",
  "bff715bf1ff1ffffffff1515ff7f77ff1f15ffffffff3513bf373fbf1511fff9fb9ffb199ff9f99ffb19bf",
  "fb3bfffd5dbffb3b9ff919ffffff9ff9199ffb19fffffffff919dff91dffff3b9fffbdg18/9fff5bfff1ff",
  "9fff13ffffffbff111dff555fff555bffb339fff1fffffff9ff1119ff3319ff11ffff111dff555ffff139f",
  "ff3fffffffdff9f9bff3ff9fff11fff1fffff313dff5f7fff1179ff113fff557bffb3ffff99bffffffbff1",
  "139fff339ffff3fff11fdfff17ffff139fff17fffffffff113bff33f9ff113ff99f9dffffd9f99fb9f99f9",
  "9f9bf9fffdfdffffff9f99f9ffffff9fbbf99ffbf9dfddfdff99f9ff99fdff9ff9g12/dffffdbfbbff9f99",
  "f9fff9f9ffff11ff91f1ff9111ffffffffd555fffb33ff9111ffffffffb113fffffffff111fff999ff9115",
  "ff9f11ff9f55g14/bf3fff99f9ff91ff9ff3179f99ffffffffbf3f37ff5557bffb379f111fffffffbfbbbf",
  "bff3g10/999fdf1117ff1f1f9f1f17ffffffdf3317ffffff9ff117ff9ff99ffff19f1ff19f1ff1ffffffff",
  "5ff5ffffff9f1ff1ffffffdf7ff59ffff19f1ff1ff5ff5df1ff7ff1ff1bf1ff7ffffffdf3ff1bf3fff9f1f",
  "f1ffbbfbfffbbbbfbffbbfbbbbg18/bfbbbbffffffbfbbbbbffbbbbfbfbbffbbbbffbbbfffbfbfbfbfbfff",
  "ffffffbbbbbfbbffbfbfbbffffff9fff339f9bf99f13119f1311ff5755bffb339f1311g18/9f9bb9ff131f",
  "df1315ff1f11df5f55ffffffdf3351ffbbbf9ff311ff91ff9ff3119ff1f19f31119f1111ff5557fffb339f",
  "f111g12/9ff3119f1111ffffffdf111fff1f119f1f15ffffffdf3115bfbfbf9f1f11ff91f99ffff19ffff1",
  "9ff1f1ffffffff55ffbffbf39f99f9ffffff9f31f19ff3f5df55f7ff1ff1df9bfdff3ff19f1ff5ffffffff",
  "b9f9bf33ff9f11f1ffb9f9fffbf3ff39f1ffffffff39f1ff7df5fffbf7ff39f1ffffffffb9f9fffbf1ff39",
  "f1ff7df5ff39f7ff3ff3ff3ff5ffffffff39f1ff3bffff39f1ff91f9fff311ff13f1ff1f11ff1111ff5555",
  "ffff7fff1111ffffffff3311ffff11ff1111ffffffff1115ffff31ff1f15fffffffff133ff333fff1117ff",
  "91f9dffff1df11f1df13f1df11f3ff57f5fffbffff3ff3ffffffdf31f1dff3f5df55f5ffffffdf11ffff3f",
  "f1df1ff5ffffffdf31f1ffffffdf31f1fff1f9dff755ff11f19ff1119f1111ff5575bffb339f1311ffffff",
  "9f33139fff119f1115ff3333df3115ff1f119f9f9dffffffdfb999ffffff9f3115ff91fb9ff3119f91f1bf",
  "b3f3bfbf33ffd555ffffff9f9111ffffff9fb999dff755bfb3f3fff55fff9115ffbf339f9f15ffffffffb1",
  "11bfbbff9f9111ffdffdbffbfb9f11f1dfddddbf1ff1ff7555fffb339f1111ffffff9f31119ff3119f1111",
  "ff1111dff115ff1f3f9f1f5fffffffff3f11ffffff9ff111ffb3f99ff3119f33f1bffb99ffffffff7755bf",
  "fb33bf3311ffffff9f3f119ff311ff7755ffffffdf3315ff3f119f3f15g18/9ff311g122/91ff9ff31f9f1",
  "1ff9f111f9f11ffff555fbffb3f9ff11fffffff9f313f9ff31f9f1f1fff333fdf131fff1f1fbf3f3ffffff",
  "fdf311fbf333f9ff11fffd5fddff715df15f5df1515df1f15ff7555ffff37df1515ffffffdfbd9ddff715d",
  "f1515ff151fdf1f15ff1ff7df1f15ffffffdf35f5ff373fdf1515ff91f9fff3119ff1f19f11119f1111ff5",
  "555ffffff9f999dffffff9f3111bff31fffffffff9999df111fff1f319f1f15ffffffdf3111bf333f9f111",
  "1ffb9f9fffffffffbf99f99f99fbb99ffddffffffff9f9999ffffff9fbf99dfffdf9f9999ff999bdfb9fdf",
  "f9f999f9f9dffffffdfbb9fbfbbbf9fb9b9ff91f99ff311bf33f39f11f1ffffffff5755bffb339f1111fff",
  "fffff31f1ffffffbf3333ff11f1ff3337ff3f339f3f15g12/bf333f9f3111fff1f99ff3119ffff1dff7f59",
  "ff1f1fff555bffb339ff113ffffff9ff1119ff3119ff999fff337g10/119fff1fffffffdfff11ffff7ffff",
  "111ffb1f99ff3319f31f19f31119f3113ff7555bffb339fb999g18/9f3111ffffffdf3115ff3f119f3f37f",
  "fffffff3111ff33ff9f3111fff1fd9ff3159f11f5ff11f5ff11f5ff5555bffb37bf111fffffffff31159ff",
  "3159f1f15ff1115dff115ff1f159f1f15ffffffdf3355ff777f9f1115g120/"]

/-- Packed bitset 2 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask2 : Nat := sunMask% [
  "ffffffbfffffbg61/bfffffbg11/bg15/bfbg45/bg17/bfbddfbfffffbfbg35/bffbffbg12/9ff9ffbg44/",
  "9fffffdg14/dg174/dg16/ddg28/ddfffffffdffffffffddg17/dg10/ddg19/dffffdbfbg14/dfffffdg18",
  "/9fbfffdffffdffffffffbffdffffffffbg20/dbfbg12/9ffffffdffff9g41/ddg10/dfffff9dfffffffff",
  "bfffffbfdg15/bg15/bffbffbffbg44/bffbg16/bg23/bg201/bg67/bffdg62/bffffffffdfffffdg11/df",
  "fbg12/dffffffdg10/dffffffddffffdg30/dg28/ddfffffffffdddg134/bffffffbfbg44/bg11/bg11/bf",
  "ffffbfffffbg11/bffbffbg11/bffffffffdffbffdg11/dg26/bffffffffdffbg11/bffffffffdfffffdg1",
  "4/bg20/ddfffffdfffffdffdg26/dffdffffffffdffdg19/dg12/dffdfdg135/dg11/dg41/ddg35/dg10/d",
  "g20/bffbg11/dg12/dffffbg14/9fffdf9ffbffffffdg35/dg263/dffffbfffffdfffffdffffffdg70/9dg",
  "16/dg11/dfffffdg83/dg137/dg14/dg35/9g13/bddfffb9g13/9ffffdfffffffffbbg140/dffffdbfffff",
  "dg17/bffbfbg12/bfffffdffbfdfffdg19/9g39/bf9fff9fdg10/dfffffdffffbfbg27/dg35/9d9fffbg11",
  "/9fffffffdffb9g19/dfffbg16/bdfffffbfdffffffffb9fdg14/bffdfffffffffbg134/"]

/-- Packed bitset 3 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask3 : Nat := sunMask% [
  "g108/bg47/bg20/ddfbfffffbfbg54/dffbffbg44/9g20/dg222/dg16/ddg17/dg10/ddg73/dg62/9fffff",
  "fdffffdg41/ddg10/dfffff9dfffffffffbfffffffdg15/bg15/bg53/bg43/bg201/bg163/bg12/dffffff",
  "dg10/dffffffdg76/ddg135/bffffffbg46/bg35/bg17/bg11/bg53/bg11/bg41/bg36/dg29/dg11/dg35/",
  "dg149/dg41/ddg46/dg20/bg47/9fffffbg309/dg10/dfffffdg77/9dg34/dg83/dg137/dg50/dg13/bdff",
  "ffb9g18/dfffffffffbbg170/bffbg14/bffffffffbg95/bg65/bfffffbg11/bg11/dg23/bg16/bffffffb",
  "g10/b9g16/bg147/"]

/-- Packed bitset 4 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask4 : Nat := sunMask% [
  "ffffffbfffffbg61/bfffffbg11/bg15/bfbg45/bg21/dfbfffffbg303/dg47/dfffffffdg27/dg11/dg19",
  "/dffffdbfbg14/dg24/dfffffdffffdg11/dg30/bfbg19/dg47/dg17/dfffffffffbfffffbfdg15/bg15/b",
  "fffffbg47/bg19/bg23/bg269/bffdg62/bg14/dg11/dg22/dg17/ddg35/dg29/dg10/ddg134/bffffffbf",
  "bg80/bg17/bg11/bffffffffdffbffdg11/dg35/dg23/dfffffdg14/bg20/ddg11/dg29/dg11/dg22/dg17",
  "/dg190/dg67/bg47/bfffdfbfffffffffdg35/dg859/dffffdbg23/bffbg14/bfffffdffbfdg23/dg45/bg",
  "23/bg65/bfffffbg11/bfffffffdffbg48/bfdg26/bffdfffffffffbg134/"]

/-- Packed bitset 5 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask5 : Nat := sunMask% [
  "g108/bg47/bg21/dfffffffbfbg367/dg166/bg71/bg10/bg23/bg315/bg201/dfffffdg59/dg11/dg135/",
  "bg65/bg23/bg11/bfffffbg11/bg65/bg41/bg307/dg100/bg14/9g339/dg379/bg20/bg18/dfffffffffb",
  "bg170/bffbg14/bffffffffbg95/bg65/bfffffbg11/bg35/bg23/bg28/bg147/"]

/-- Packed bitset 6 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask6 : Nat := sunMask% [
  "g74/bfffffbg27/bfbg45/bg17/bfffdfffffffbfbg367/dg17/dg54/dg35/dffffffffbffdg29/dbfbg95",
  "/bg23/bg72/bg16/bg296/dg77/dg11/dg40/ddg35/dg28/ddg10/dg135/bg89/bg14/bffbg11/bg14/dg1",
  "1/dg35/dffbg11/bffffffffdfffffdg14/bg423/bfffdg11/dg35/dg889/bffbfbg12/bffffffffbfdg23",
  "/9g58/dg10/bg65/bd9fffbg11/bg59/bfdg26/bffdg144/"]

/-- Packed bitset 7 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask7 : Nat := sunMask% [
  "ffffffbfffbfbffbffbfbbg19/bg18/bffbfbffbfbbffbfffffbg11/bfbg10/bbbbfbbbg35/dfffffffbff",
  "fbbg12/bfffdfbfffffffbffbg32/bd9fffffffbg248/9ffffffdg17/dg10/bbg16/9bffffffbfffffbfff",
  "f9g12/bffff9g10/9dbffffbffffbfbffffffdffffdbfbfff9fbffffffffdg24/bfffffdffffdg11/dffbg",
  "26/dbfbg12/dffffff9ffffdffffbfbg17/bg16/ddg11/bffffd9fffbf9fffbfffffbfdg15/bfbg10/dff9",
  "ffbdf9fbbg23/bbg19/bffbg10/bf9fffbb9fffffffffbf9fffffffdfbg145/bg49/bg15/bfffffbg47/bb",
  "9fbg13/ddg11/bg28/bbffffffffbf9g11/ddg11/dffffffbffffbfffdffffffdffffdfffffdffffffddg3",
  "5/dg16/dg11/ddfffffffffdddg255/bf9ffff99ffbbffffffbfffffddg27/bfffffff9ffbfbfffffffffb",
  "b9ffffff9ffbffdfffffffffbffffbbbfffbffffffdfdfffffddfffffdfffffdg29/dffdg31/dfffffdfff",
  "fffdffdfdg135/dffdfffdfdg41/dffddg23/dg11/dg10/dg20/bfffffffbg14/dg10/bg13/bfffbfbffff",
  "fffffbg11/bg21/bfbdg17/bffffbbffbfffffffbg17/bbg23/bg23/bffbfbg24/bg250/ddfffdfffffdff",
  "ffffddg35/dg16/dg11/ddfffffffffdg259/dffffddffffffdg75/ddg29/ddfffdddg23/bffbbg13/bfff",
  "bfdffbfdg10/bg12/dg27/bfffffff9fffbbbfff9ffbfffbfffffdg10/bbbg28/bg18/dg15/999ffffffbf",
  "fbfbfffbffffffbd9fbg42/bbf9ffbfdffbfbg10/bbfffbffdffbffdffffffffbbffffffffbfbbg122/"]

/-- Packed bitset 8 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask8 : Nat := sunMask% [
  "ffffffbfffbffffbffbfbg42/bg16/bg11/bfbg10/bbfbfffbg43/bg17/bfffdfbg10/bg298/dg28/bbg17",
  "/bg12/bg22/dg10/bdfffffbg13/dffffdbfbg14/dg30/dffffdg11/dg29/dbg21/9fffffffffbg37/dg11",
  "/bfffffdg15/bfdg17/bg13/bfffffbfbg45/bg189/bg120/bffbg56/bffffffffbg14/dg11/dg382/bdff",
  "bfffffffbffffffdg35/dffffbg24/dg16/bg18/ddfffffdg35/dg47/dffffdg190/dg35/dg31/bg33/bg1",
  "3/bfffffbfffffffffbg419/ddg16/ddg35/dg28/ddg282/dg76/dg30/dffffddg23/bffbbg13/bfffbfdf",
  "fbfdg69/bg23/bbg29/bg34/bbg16/bffffffbdffbg42/bbffffbfdffffbg11/bfffffffffbffdffffffff",
  "fbg134/"]

/-- Packed bitset 9 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask9 : Nat := sunMask% [
  "ffffffbfffbfffffffbg41/bfffffffffbbffffffffbg11/bfbg11/bfbfffbg43/bg21/dg12/bg291/bfff",
  "fffdg28/bg18/bg12/bg22/dg10/bdfffffbg18/dbg16/dg77/dbg21/9g59/bfffffdg15/bfdg17/bg13/b",
  "fffffbfbg45/bg31/bfbg276/bdfbg13/ddg40/bbg10/bg11/ddg11/dg375/bf9ffff99ffbbg13/dg27/bg",
  "12/bg24/dfffffffffbffffffbg257/dg47/dg35/dg31/bg51/bfbfffffffffbg419/ddg16/ddg64/ddg26",
  "9/dg89/dg29/dfffffdg27/bg18/bffffbg71/bffbg20/bg30/bg52/bffffffbdffbg42/bbffffbffffffb",
  "g11/bfffffffffbffdfffffffffbg134/"]

/-- Packed bitset 10 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask10 : Nat := sunMask% [
  "g12/bfffffbfbg53/bfffffbg11/bfbg11/bfbfbfbg43/bfffbg17/dfffffffffbffbg364/dg17/dg37/bf",
  "bg14/dg30/dffffdg11/dg29/dbfbg29/bfbg17/bg17/dg11/bfffffdfffbfbfffbfffffffdg15/bg21/bf",
  "fbg44/bffbg16/bbg10/bg279/9fbg13/dg51/bfbg11/ddg11/dg40/ddg35/dg28/ddg10/dg256/bfdffff",
  "ffffbbg13/dg27/bfffffffdffbg11/bbbffffffdfffffdfffffffffbffffbbbg407/bg19/bfffffffffbg",
  "54/bffffffffbfffffffbg18/bg52/bg293/dg336/dg89/dg29/dffffffdg23/bffbbg17/bfdffbfdg23/d",
  "g58/dg10/bbg29/bg18/dg15/b99g15/bg10/bg42/bbffffbfdffbfbg21/bffdg144/"]

/-- Packed bitset 11 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask11 : Nat := sunMask% [
  "g18/bg46/bg14/bg11/bfbg11/bfbfffbg43/bfffbbg16/dg47/9g256/bg36/bg17/bg12/bffffbg17/dg1",
  "2/bfffffffffbfbg12/bg16/dg77/dbg51/bg17/dg11/bfffff9fffbfbfffffffffbfdg17/bg19/9fbbg24",
  "/bg19/bffbg12/9g15/bf9fffffffdg271/bg56/bffffffffbfbg31/bffffbg363/bf9ffffffffbbg13/dg",
  "27/bfffffffbffbfbfffffffffbg14/dfffffffffbffffffbfffbg297/dfffdg35/dg54/dg10/bg17/bg11",
  "/bg35/bdg17/bffffffffbg25/bbg23/bg26/bfbg24/bg268/dg336/dg89/dg29/dffffffdg50/bg53/bff",
  "fffffbg12/bg21/bbg28/bg35/99g15/bffffffffdg44/bbfbffbffffbfbg21/bffdffffffffbfffffffff",
  "bfbbg122/"]

/-- Packed bitset 12 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask12 : Nat := sunMask% [
  "g34/7g29/3fffffffffbf3fffff7fffffbfffff7g11/bfbfbf3fffffffffbffbg22/dfffffffbfffbg13/b",
  "fffdfffff3g15/7f7fff7f7g15/bfbfffbfbg149/dfffff5fffff5fffffbg17/1g17/5fffff7fffffbg53/",
  "5g11/7g29/7g11/dfffff7fffff7g23/7fffffffffbff9ffffffdg11/dffffdfffffdg18/bg10/dfffffff",
  "fbff9ffffffffbg15/dffffdbfbg14/9g11/dffff7dg10/7dffffbbg34/b9ffffffffbfbbffff7dg14/bg3",
  "7/7fff7g43/bfff7f7fff7f3fff7f7g11/bg18/dg17/dg11/dg18/dg10/dg11/dff7ffffffffdff7ffffff",
  "fffdffffdg104/bg11/bg27/dffffdffff7fdfff5g45/bfffffff7fff7f3dff7ffdffffffdfffddg14/bg2",
  "5/dfff7g31/7dg14/7f7fff3f3bff3f1g11/dfffbfbfffffffffbg33/bg17/bg37/3g15/bg43/7g47/7fff",
  "ff3fffff3g11/bfffff3g11/bffdffffffff7ffdfffffdfffffdff7f7dg22/7fffff7dg14/7f7fffff3dff",
  "ffbdg10/bfff3f3g311/7g11/7fffff7g54/dffffddfffffdffff5dffffbbg12/9fffdfffff59g11/bffff",
  "7fffff3g17/99g26/7g26/bg16/7ffffffbg14/7f7fffffffff7f3g167/dfdfffffffff5fbfffbg17/3fff",
  "ff5g21/bf1fbfff3g17/7g29/5fffffdg29/dfffffdg11/5fffff7g162/dg17/dg40/dg41/dg18/dg29/dg",
  "59/dg29/dg17/ddffffdffff7fbg17/9fff1fffff3dg22/1dbfff9g27/bff9g22/5fff7f5fffffbg49/bff",
  "f3fffffffffbfd9ff3g14/dg17/dg10/5dg22/1fffff1dg20/7f9dff7g147/"]

/-- Packed bitset 13 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask13 : Nat := sunMask% [
  "g122/bg33/bg21/dg45/bfffffbg325/dg55/dg73/bg21/bfbg95/bg23/bg491/bg89/bg17/bg221/bg11/",
  "bfffffbg11/bg107/bg423/dg339/dg29/dg401/dg157/dg11/bg21/dg165/bfffffbg249/"]

/-- Packed bitset 14 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask14 : Nat := sunMask% [
  "g74/bg31/bfbfbfbfffffffffbffbg30/bfffbg13/bfffdg45/bfbfffbfbg323/dg55/dg16/dfffffdg18/",
  "bg10/dffffffffbffbg29/dbfbg49/bg45/bg23/bg491/bg25/dg36/dg26/bf9g11/dfffffbg249/bg107/",
  "bfbg421/9g106/bg52/bg293/dg47/dg168/dg100/dg138/dg30/bg17/bfff9ffffffdg23/dg35/9g22/df",
  "ffffdfffffbg65/d9g17/dg29/dg22/bffffffdg23/dg150/"]

/-- Packed bitset 15 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask15 : Nat := sunMask% [
  "g64/7g11/7g17/7g17/7g12/bg48/bg207/dfffff5fffffdg23/7g83/5g41/7g11/dg11/7g23/7g12/bfff",
  "fffdg11/dffffdfffffdg29/dg11/bg29/dg29/dffff7dg11/dg41/dg16/7g225/7g11/7fffffffffdg289",
  "/7g31/7g15/7f7g189/7g47/7g11/7g17/7g23/7g17/7g25/7g29/7g21/7f7g384/dfffffdg11/dfffffbg",
  "12/bg10/dg11/bg29/9g26/7g26/bg38/7f7fffffffff7g169/dfdfffffffffdfbg21/7g29/5fbfff7g17/",
  "7g29/7g53/7fffff7g180/dg40/dg41/dg156/ddffffdffffffbg17/bfffdfffff7dg197/dg11/dg29/dg2",
  "0/7ffdff7g147/"]

/-- Packed bitset 16 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask16 : Nat := sunMask% [
  "g34/7g29/7g11/bg17/7g11/bfffff3g12/bg48/bfffffffffbg47/bg149/dfffff5g11/bg17/3g17/dg65",
  "/5g53/dg35/7g19/dg11/dffffdfffffdg41/bg24/dffffdbg16/bg11/dffff7g11/7dffffbbg34/b9g16/",
  "7g407/7g63/7g61/dfff7g31/7g15/7fffff7fffff7f3g11/dg105/7g15/bg145/7g17/7f7g29/7g15/7g1",
  "3/bg11/bfff7f3g384/dffffdffffffdffff5dffffbbg12/bfffdfffff7g41/99g26/7g26/bg16/7g21/7g",
  "11/7f3g287/5g35/dg17/5g269/dg157/dffffdffffffbg17/bfff1fffffbg24/dffffbg30/bg22/5fff7f",
  "5fffffbg65/dbg47/dg53/dff7g147/"]

/-- Packed bitset 17 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask17 : Nat := sunMask% [
  "g12/bffffbbg25/bfbbg17/bffffffffbfbbffbg11/bfbg11/bbbfbfbfffffffffdg11/bfffffdfdg13/bf",
  "ffbfbf9fd9g10/9dg32/9ffdffffffffbf9fffbfbg145/bfffdfffffddg10/bbbfffbg11/bffffffbg10/9",
  "9g16/bfffffffdfffffbfffffbffffbg12/dg11/dg11/bfffbfffff9bg10/bfbffffbg10/bfffffbg11/9g",
  "11/bbffffbfbffffbfffffdffffff9ffffb9g10/dfffffdffffff9ffff9g11/dg17/bg11/dg12/dffffdbg",
  "16/bffffffffdffbffdfdfffffffffdfdfffffbbff9g13/dg17/9bffbfbfff9fffffdfdg15/bfbg19/9fbg",
  "17/dfffffffff9fff9g13/bg13/9f9fffbfbfffdfffff9f9g253/bfffffbg17/bfbg29/bfbg33/bfbg21/b",
  "fffffffffbg22/dg10/dg17/9dg32/bfbfffffffff9f9dffffffffbf9fffffffffbfffff9ff9ffffffbfff",
  "f9g14/dfffbffffbff9ff9g32/bfffffbffdff9ffdg12/bg133/9ffbffffffff9ffbg10/dfffdfdfffffff",
  "ff9f9g11/9ffffffbg14/bfbg11/9g15/bfbfffbg255/bfbfffbg61/bg11/bg15/bfbfffbg10/dg11/bg11",
  "/dffffddffffbbffff99g10/ddfffffbg10/9g29/99g14/bfffffffffbfbffbbg17/bffffbg16/bffffffb",
  "g20/bfffffffbg19/bffffbg242/dfffffffffdf9fffdfffdfdfffdg11/bfdf9g29/9f9fffbfffffdg15/d",
  "g13/bg125/bff9g12/9fdfffdffffdffdg21/dfff9dg14/9fbfffbg21/dfffdfffbfbfffbffbffdffdffff",
  "ffffbfffffdg11/dg11/9fbg12/dg20/bfbfffffffffbfbdg14/bfbfffbffffffffdffffff9g11/dffffdf",
  "fffffbfffbf9fff9fffffffdfff9dg16/bg12/dg12/dfff9dg14/bff9g12/bfffffffffdfffffdfffffbfb",
  "fbfddg41/dg14/bf99ffffffbfbffbfffffdffffffdfdffdg14/dfddbfffbfff9f9g11/bfbg28/dff9f9df",
  "fffffffbfffffffffbfbg123/"]

/-- Packed bitset 18 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask18 : Nat := sunMask% [
  "g12/bg61/bfffffbg25/bfbfbfbg43/bfffbg17/dg45/bfbfffbfbg341/dg37/bffffbg11/dfffffdg71/d",
  "bg51/bg35/bfffffbfffbg23/bg21/9g63/9fffbfbfffffffffbf9g347/bg54/dg10/dg51/bfbfffffffff",
  "bf9dg10/dg15/bg77/bg11/bg149/bg77/bfbg27/bfbg396/dffffddffffbg17/dg47/9dg14/bg14/bg23/",
  "bg23/bg28/bg293/dg11/bg35/9fffbg284/dg86/bfbdg14/bfbg12/dffffffbg23/bfffbg17/bg30/dg35",
  "/bg22/dfffffdfffffbg65/9bg17/dg11/dg17/dg22/bg30/dffffbg145/"]

/-- Packed bitset 19 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask19 : Nat := sunMask% [
  "g18/bg46/bg28/bg11/bfbfffbg113/bfffffbg145/bfffffffffdg11/bg17/bg17/bg17/bg65/bg17/bg1",
  "7/bg17/9g12/bg11/bg29/dfffffdg23/dg29/dg12/dffffdbg51/bg17/dg17/9fffffbg11/dg17/bg19/d",
  "g63/9fffffbg11/9g259/bg119/bg87/bg11/bg11/bg102/dfffffdg149/bg22/dfffffdg30/bg16/bg29/",
  "bg396/dfffffdffffbg18/dg46/bdg53/bg23/bg28/bg24/bg268/dg47/dg288/dg89/dg16/bg12/dg48/d",
  "ffffdg29/dg35/9g12/bfffffffffdfffffdfffffbg48/dg16/99ffffffbg10/dffffffdg22/dg22/bfbg2",
  "8/dffffbdg18/bg125/"]

/-- Packed bitset 20 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask20 : Nat := sunMask% [
  "g12/bg63/bg29/bg125/bg149/dfffffddg10/bg17/bffffffbg10/dbg24/dfffffbg143/9ffffbg11/dff",
  "fffdg23/dg17/bg24/dffffdbg16/bffffffffdffbffdg11/dfffffffbbg34/bbg14/dg39/9g19/dg41/dg",
  "17/dfdg402/dg10/dg63/dfdg11/dg49/bg217/dg17/dg79/bg372/dg11/bg11/dffffddffffbbg16/dg47",
  "/99g29/bg23/bg23/bg308/dfffffffdfffffdg11/bg33/df9g288/dg26/dg26/dg35/dg16/bg12/dg18/d",
  "ffffdg24/dfff9dg42/dfff9dg17/bg22/dfffffdfffffbg65/dbg17/dffffffffdg19/ddg22/bg33/dfdg",
  "145/"]

/-- Packed bitset 21 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask21 : Nat := sunMask% [
  "g47/bg17/bg40/bg55/bffffbg10/bg53/bg149/dfffffdg11/bfbg15/bg17/9g25/dg11/bg51/dg47/dg3",
  "0/dg23/dfffffdg11/9g11/dg42/dffffdbg31/dg19/bg35/bg55/dg19/dfffffffff9fff9g29/9g17/dg3",
  "11/bg90/dg28/9dg46/dg11/9g18/9g26/dffffffffbffdffdg197/bg26/dg32/bg46/bg355/bfffffbg10",
  "/dg23/dffffddffffbbffff99g10/ddg16/9g29/99g48/bffffbg23/bg48/bg257/dfffffffffdfdfffdg1",
  "1/bfdfdg31/9g25/dg262/dg26/dg11/dfbg12/dg52/bg12/dg36/9fffdfffffffdffffdg42/dfffddg17/",
  "bg28/dfffffbfbg63/bbg58/bg11/bg181/"]

/-- Packed bitset 22 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask22 : Nat := sunMask% [
  "ffffffbbbfbbdddfdd99df9fdddfdddb9f9fb99fd9dddffd999f9ffbbfbbbbfffbfbbfbb9bffffbbbfbfdd",
  "dffdd99f99ffffff9fbf999dff9b9d9ff9feeeeeaaafaaeeeeeeaafebfefeeeefbbfbfaaafabfefeeeabaf",
  "aafbbfbbfbg10/bbffbbffffffaaaffefabfaaffffffafaeabfbffbfaaaefaf8fbff88f9f8cdfdfcc8fdff",
  "cffdfccaf9fca8fff8ccfdfc89f9f8d9fbf9ffffffeefffe9bf9f9abffffaafbfac8fff8fffffffffdfb99",
  "fbf989f9f9f8aaafaaabafddfdff89ecafcdeccfffffffa8af8fccefef89a88fd9b9ffbbfbffeaaabf9ff9",
  "9feaffaf88abffc8af8fffffff8fa88fd9f9ff88e8ffffea88fdcdccfcccccf8cc8fffccccfbe88cf8cfaf",
  "fcccecfdccccfddd99fffffffaeafafbffbbfbfeafffe8f8f8cf8fffffffffef89f9ff99fcd8f8f8fa888c",
  "f9c8eefeeef9ff9fcdfccccaf88cecffccccfcec99f99bf9f999ffffffeefeffffffffaaffaf89f8f8c8ff",
  "88ffffff8fff9999ff9988f8f8f99b99f88b88ffffff88cc8fffffffea88aca88f88ccccec8988c8d99999",
  "bbfbfbfafaaafbf999bbbfbfaf89f8cf8f88fffffffff88999ff99fffffffabaaa9a9988cddcccafffffdd",
  "ddccca9cafe89f89ccdceeabbaaad999d9bbfbfbffffff9ffd99aabeaf8898f8c89f8bffffff8ff8899ff9",
  "f9g127/ececceac988eeccccg13/a898cbb9f99eeeeeeab8aa8ffffffbbfbfbfaaaaabff999aafeafeecef",
  "ffb9f9fffffffefeccdffffffae8ff8f8aa8888af88cceccccceccfcdedccffeccceeaf88cdefec89a88bf",
  "ffffffbfffbebbaabffffffaabeaff8aff8cfef88ffffff8fa889f9f99988aaf8fafeaaabafafffffffbff",
  "fbfefeeeeeaaaaeaeafaaeeeeeefbbbbbfbffbbbbfbfbeaaabafbffbfbbbfbffffffffaffabffffffafaaa",
  "bbbfbbbaeaffaf8fb88f88988fcccccf8cc8ffdccccfa88ccf88f9afcccecfd9d99fdddddfffffffaeeaff",
  "fff99fafeaff888f8f88f88ffffffffa889ffffffff9bf9g121/8ca98fa8998ccccfcd9dd9ffdccdceb989",
  "ce8cf98fcccfccdf898d9d9fbfbfffbfbbfbbdbf999eebfbfc889fcg12/cfa8fffbf999c888fcffaf89aaf",
  "faaffffff88ff8fcdefcfdbaf8ca8af88ccefecbbafaaddffddbbfffbfaafaa9bff99aabfafb8aff8c8af8",
  "affffff8faf8999fff988aff8g126/c98bcfffffffcacecffdcfcfcb9fcfef8fcffcccfff9c8dfd999dfff",
  "fbffeaafefdbfbdfeabeefe888ffc8ffcfffffffcfa8cfdff9dfd999fff88a888889f8ccccccc9cc9fcdef",
  "cddaa88ca88ff8cecdecababaad99f99bffbfbeafaaa9bfb99aabeff99ddf9c98f8fffffffffaf8999f99b",
  "c8f8fcffaa9888ff98eccedccccfdfcfcedccbfafca88f98ecfefc898e98d99bb9fbfbfbeaaaba9fff99aa",
  "fefffffffff99f99ffffff9fbb9999ff99888af8fafaf89af9f8eefdfc8afcffcffcfcdbf8fcaffff8cefc",
  "fc8bf8f8dbfbf9ffffffeefafa9ff9f9aafeff9bf9fdcafff9ffffff8ffbf99bf9f99ef8f8g121/ceecc88",
  "898acccccc88cc8fdfdfddcafa8cefcfccccceec898888d99999bffbfbeffaab9bf99dbfbfbfecccfcc8ff",
  "98ffffff8fe899ffffffa888f8f88a8a89898afccfce88ccffcdcfeeca8fcea8ff8afeccfe99999bfbbbfb",
  "bbfbfbeaaaaa9bf99bafbebfccccg14/cfeccf99f9dffffffffbbbfbaaabeaffffffbbffffefeeeeeeeefe",
  "abafeaeeeeeeabeaeefbbffbffffffefaaeabbfbfbbabefffaaaffeaafeaffffffafebebfbfbfbaaaafbf8",
  "dfbcccddecccdcec88dfafdddcecffffffa8dfadccdcec899cacd99dfdbbffffeabeae9bfffdfafeafabbe",
  "fecf9ffcffffff8fbcad99fdbd89fcfcf9fbd9cfcdccccccccf8cdcg13/aa8fccccccec8988f8d999fdbff",
  "bfbffffff9ff9d9aafeefa888f8c88fd8ffffff8fb8c999f9d99d99f9f8ca8a88c98aefccdcffffffcdccc",
  "ccad98cafcfa8dcccecg18/eaebaeffffffaafeaf88c8f8g12/8fec89ffffff88c8f9ff8a89f88d88ccccc",
  "dffffffcdccccdb999dfffffffcceec8f8888d99b99bbfbfbeaafbaffffffaabeaf88fff8d99f99ffffffa",
  "faaebd9f9999888ffff8f88f8af89cccfcce9cf8fcdcfcdfb8f8ceecfcdcccffccdffccfb9fdbbbffffeaa",
  "faabbfff9bbbfbf888fffd98f88g18/888ff9"]

/-- Packed bitset 23 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask23 : Nat := sunMask% [
  "ffffffbbbfbbdddfdd99df9fdddfdddb9f9fb99f99dddffd999f9ffbbfbbbbfffbfbbfbb9bffffbbbfbfdd",
  "dffdd99f99ffffff9fbf9999ff99999ff9feeeeeaaafaaeeeeeeaafebfefeeeefbbfbfaaafabeefeeeabaf",
  "aafbbfbbbbfffbffffffbbffbbffffffaaaffafabfaaffffffafaeabfbffbbaaaefaf8fbff88f9f8ccfdfc",
  "88fdffcdfdfccaf9fca8fff8ccfdfc89f9f8d9f9f9ffffffeefffe9bf9f9aaffffaafbfac8fff8ffffffff",
  "f9f999f9f988f9f9f8aa8faaabafddfdff88ec8fcdeccfffffffa8af8fccefef89a88fd9b9ffbbfbffeaaa",
  "bf9bf99faabfaf88a9ffc8af8fffffff8fa88f99f9ff88a8ffffca88fccdccfcccccf8cc8ffdccccfac88c",
  "f8cf8ffcccecfdccccf9d999fffffffaeafafbffbbfafeafffc8f8f8cf8fffffffffef89f9ff99f8d8f8f8",
  "fa8888f988eefeeef9ff9fcdfccccaf88cecffccccfcec99f999f9f999ffffffeefeffffffffaaffaf88f8",
  "f8c8ff88ffffff8fff9999ff9988f8f8f99b99f88988ffffff88cc8fffffffca888ca88f88ccccec898888",
  "d99999bbfbfbeafaaafbf999bbbfbf8f89f8cf8f88fffffffff88999ff99fffffffabaaa889988ccdcccaf",
  "ffffcdddccca988fa89f89ccdcecabbaaad99999bbfbfbffffff9ff999aabeaf8898f8c89f89ffffff8fb8",
  "899ff9f9g127/ececcaa8988eeccccg12/ea898cbb9f99eeeeeeab8888ffffffbbfbfbfaaaaabff999aafe",
  "afeeccfffb9f9fffffffefeccdffffffaa8ff8f8aa8888af88cceccccceccfcdedccffeccca8af88ccefec",
  "89a889ffffffbbfffbeabaabffffffaabeaff8aff8cfaf88ffffff8fa889f9f99988a8f8fafaaaaaabafff",
  "ffffbfffbfefeeeeeaaaaeaaafaaeeeeeefbbbbbfbbbbbbbfbfbeaaababbfbbfbbbfbfffffffeaffabffff",
  "ffafaaabbbfbbbaaaffaf8fb88f88988fcccccf8cc8ffdccccfa888cf88f98fcccecf99999fdddddffffff",
  "faaaafffff99fafeaff888f8f88f88ffffffffa889ffffffff99f9g121/88a98f88998ccccfcd9dd9ffdcc",
  "dcca989ce88f98fcccfcc9f898d999f9fbfffbfbbfbbdbf999eabfbfc889f8g12/cfa8ffd9f999c888f8ff",
  "af89aaffaaffffff88ff8fcdefcfcaaf8ca8af88ccefecabafaaddffddbbfffbfaafaa9bff99aabfaf88af",
  "f8c8af88ffffff8faf8999fff988aff8g126/c889cfffffffc8cccffdcfcfca9fcfef8fcffcccfff988dfd",
  "999dffbfbffeaafefdbf9dfeabeefc888ffc8ffcfffffffcfa8cfdff9dfd999fff88a888889f8cccccc88c",
  "c9fcdcfcdca888ca88ff8cccdecababaad99f99bffbfbeafaaa9bf999aabeff9999f9c88f8fffffffffaf8",
  "999f99988f8f8ff8a9888fb98cccedccccfdfcdcedccafafca88f98ccfefc898a98d99b99bbfbfbeaaaba9",
  "ffb99aafefffffffff99f99ffffff9fbb9999ff99888af8fafaf88af9f8cefdfc8afcffcffcfccaf8fcaff",
  "ff8cefcfc8bf8f8dbf9f9ffffffeafafa9bf9f9aafeff9bf9f9cafff9ffffff8ff9f99bf9f98af8f8g121/",
  "ccecc888988cccccc88cc8fdddfddcaf88cefcfccccccec898888d99999bffbfbeffaab9bf999bfbfbfccc",
  "cfcc8ff98ffffff8fa899ffffff8888f8f88a8a88898acccfce88ccffcdcfceca8f8ea8ff8afcccfe99999",
  "bfbbbfbbbfbfbeaaaaa9bf99bafbebfccccg14/cfeccf99f99ffffffffbbbfbaaabeaffffffbbffffefeee",
  "eeeeefeaaafeaeeeeeeabaaeafbbffbffffffefaaeabbfbfbaabefffaaaffeaafeaffffffafabebfbfbfba",
  "aaafbf89fbcccddecccdcec88dfafcddcecffffffa89fadccdcec899cacd99dbdbbffffeabeae9bfffdfaf",
  "eafaabefecf9ffcffffff8fbcad99fdbd89fcfcf9fbd9cfcdccccccccf8cdcg13/a88fc8ccccec8988f8d9",
  "99d9bffbfbffffff9ff9d9aabeef8888f8c88fd8ffffff8fb8c999f9d99999f9f8ca8888c988cfccdcffff",
  "ffcdcccccad98cafcf88ccccecg18/eaebaaffffffaafeaf88c8f8g12/8fe889ffffff88c8f9ff8a89f889",
  "88cccccdffffffcdccccdb999dfffffffcccec8f8888d99999bbfbfbeaafbaffffffaabeaf88fff8d99f99",
  "ffffffafaaab99f9998888ffff8f88f88f89cccfcc88cf8fcdcfcdfa8f8ceccfcdcccffccdffccd99f99bb",
  "ffffeaafaa9bfff9bbbfbf888fffc88f88g18/888ff9"]

/-- Packed bitset 24 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask24 : Nat := sunMask% [
  "ffffffbfffbfdfdfff9fdfffffdfddg30/bffffbffffbb9g19/df99ffffffbfff9fbfff9g250/effffefef",
  "ffffffffeeefdfefcg11/eg27/efffdfffffffffefffffffffefefffffffdfeecfffffffdfeefffffbffff",
  "ffcefffdg12/cg11/ag16/dbg12/affffbbg16/dg11/8fffff9ffffbfafffffcfffffeg17/cg11/cg36/bg",
  "23/bfffffbffffdffffffffdfffff8f8fffffffffceeg15/bfag29/affffd9g15/8fcg17/9g13/bfbbfbg2",
  "6/bfbbg15/bffbffbffffffffbfffbbg14/bfbfffffffbffbg139/efffffeg24/bg23/bg17/bg35/bffffe",
  "ffeaffbfffbadfeeffdfeeffffefdcffffffffbff8g27/abfffffffbffebfffffffffefdcffffffffeedff",
  "fffff9fbbf9ffffffffefeg15/effeg38/effeg22/efffffffffefefffffffffeffffffbfaffffcfffeg11",
  "/dfddffffffffdg29/efafffff99ffffafffffffffcfc8g23/dg122/caf9ff8f98dfceffdfdfffffcefcff",
  "ffffffdfbg13/dffbfffffffbffbfbfffffffffbg21/dfeaffffff9fffffffffeffbfffffag14/eg11/bff",
  "bg23/bffaffag20/affeffffffffag11/affag126/df9bdfffffffdg35/dff9dfffffffffbfffdfffdfffb",
  "g13/dfffffffffbbfffffddfdfbfffffcff8bf8ffaffffffffcfffffeffdg28/bfbffffbffffbabfffbg15",
  "/8fbfffffffffafbg12/cffeffaffffbaffeg11/effeffffffbfbfbag23/bg26/bfbbg20/effag242/eeff",
  "ffcfceffddfffffcefffdfddg64/ddfffffffffeg11/efcfffbfbffdfdfffffffbfffffffdfffffffffbff",
  "fbg16/bffbffbfffffbffbff99bbfbfbg22/dffffffdg129/dffcffdffcffffffffdffffffefeg11/dg27/",
  "efeg20/dffcg18/dffffdfffffdffcfccffffffffcdg16/9fecg21/bg11/dfdfffeefffffffff8ffcfffff",
  "fffb9ffffffddffbbfdfffffbdffbbbfffdg24/b9g27/bbg31/dffddfffffff9ffbfffffbfbff9fb9ffdg1",
  "1/dg30/bbffffbffffbfbg11/bfffffffff9ff9ffffffffbbfffffdfdffbbg122/"]

/-- Packed bitset 25 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask25 : Nat := sunMask% [
  "ffffffbfffbfdfdfffbfffffffdfdg31/bffffbffffbbdg19/df99g10/9fbfffbg370/bffffffeg17/cg28",
  "/dbg12/ag22/dg11/cfffff9ffffffefffffcfffffeg29/dg66/bg19/8fafffffffffcfeg47/affffddg15",
  "/8fcg17/9g283/bg77/bg11/bfffbbg14/eg14/cg28/bg21/efdcffffffffefffffffffbffffbffffffffe",
  "feg15/eg77/efefffffffffeg245/cafdff8fb8ffdeg10/ceg29/bfffffffbffbfbg34/affffff9fffffff",
  "ffeffffffffeg14/eg41/effeg20/effeffffffffeg141/dfdg45/dffddg35/dg17/dg13/bfag11/eg37/b",
  "fbfffffffffbg21/eg11/afbg15/effeffffbaffeg11/eg14/eg23/bg26/bfbbg23/bg242/eeffffcfefff",
  "ddg12/dg65/ddfffffffffeg11/eg28/dg48/dg166/dffcffdffcffffffffdg20/dg50/dffcg34/ecfffff",
  "fffdg20/dg21/bg18/efffffffff9ffcg20/bbg72/bg52/bffff9fbdffdg11/dg30/bbffffbffffbfbg11/",
  "bfffffffff9ffdffffffffbbfffffdffffbbg122/"]

/-- Packed bitset 26 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask26 : Nat := sunMask% [
  "ffffffbfffbfdfffffbfffffffffdg31/bffffbffffbbdg21/99ffffffbfff9fbg323/dfffffffffefffff",
  "ffffefefffffffffeeefffffffffeeg12/dffffdg12/dg28/dbg12/bg22/dg11/8fffff9g12/cg35/dg36/",
  "bg29/bffffdffffffffdfffffff9g11/eg15/bg31/afffffdg15/8fcg17/bg325/bg43/efffbfffbbffeeg",
  "22/bffeg27/bbfffffffbffeg13/effffffffeeg118/efefffffffffeg29/dfdfffffffffdg31/efffffdg",
  "15/dfccg146/cffdff9f99dfeeffdg19/dg15/dffbfffffffbffbfbg31/dfeaffffffbfffffffffeffbfff",
  "ffbg53/bffbffag20/affeffffffffag11/affag126/dfdfdg43/dfffdg35/dg17/dfffffffffcff9ff9ff",
  "bffffffffcg37/bffffffbffffbg21/8fbfffffffffafbg15/effaffffbbffeg26/eg23/bg26/bfbbg20/e",
  "ffbg386/dg48/dg29/dg136/dffcffdffdffffffffdg20/dg50/dffdg32/dg11/cdg16/dg24/bg18/effff",
  "fffff9g11/bg11/bbg127/bffdfb9g14/dg30/bbffffbffffbfbg11/bfffffffff9ff9ffffffffbbfffffd",
  "fdffbg123/"]

/-- Packed bitset 27 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask27 : Nat := sunMask% [
  "g12/dfffff9fffffffdfddg30/bffffbffffbbg20/df99g10/9fbfffbg395/eg11/ag17/bg12/affffbg17",
  "/dg11/cfffffdffffffafffffcg23/cg11/cg66/bg31/cfeg17/ag29/afffff9g15/8fcg17/9g47/bg35/b",
  "g15/bfbg150/eg30/bg23/bg53/bffffeg26/effeg11/eg28/bg11/bfffffffffeffeffffffffeffffffff",
  "fbfbffbg26/effeg64/efffffffffefefffffffffeffffffffag62/eg23/cff8g23/dg122/cff9g14/dfff",
  "ffcffdg35/bffbfbfffffffffbg31/9g301/dfffdg35/dg17/dfdg25/cfffffeffdg28/bg11/beg20/cg11",
  "/afbg12/cg14/eg26/eg23/bg26/bfbbg23/ag242/eg19/efffdfddg89/dfffffbg12/bfffffffdg33/bg1",
  "5/9fffbfbg29/dg129/dffcg14/dg20/dg53/cg23/dfffffdg34/ecg50/bg11/bfffffffdfffbffdfffffb",
  "g34/bbg28/bg43/bg31/dg31/bfffffffffbfbg11/bg12/dffffffffbg11/bg123/"]

/-- Packed bitset 28 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask28 : Nat := sunMask% [
  "g18/bfffffffffdg31/bffffbffffbb9g21/99ffffffbfff9fbg279/cg11/eg31/dfffffffffefffffffff",
  "efefffffffdfffcfffffffffeg31/eg11/ag17/bg12/bffffbbg16/dg11/8fffffdffffffafffffcg35/dg",
  "36/bg29/bffffdffffffffdg19/eg15/bfag29/afffff9g15/afcg17/9g307/bg17/bg43/eg11/efffffeg",
  "17/bffag28/bfffffffbfffbg105/effeg22/eg11/efffffffffeg29/dfdfffffffffdg31/ag11/ag11/ca",
  "g146/cffdffffffdfefffdg19/dg15/dg10/bffbfbfffffffffbg21/dfffffffffbfffffffffeffbg59/bf",
  "fbffag20/affeg20/affag174/dfffdfffffffffbfffffffdfffbg13/dg17/dfffbfffffcg17/cg37/bg11",
  "/bfffffbg15/afbg11/bg15/effeffffffffeg26/eg23/bg26/bfbbg23/ag378/bfffffffdg33/bg11/bff",
  "f9fbfbg31/dg129/dffcg14/dg20/dg29/eg23/dg23/dg41/dg35/dg14/bffcg16/ddffbffdg146/dg31/b",
  "fffffffffbfbg11/bg12/dg17/dffbg123/"]

/-- Packed bitset 29 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask29 : Nat := sunMask% [
  "ffffffbfffbfdfffdfbfffffffffdfffffdfffffdffffffdg12/bffffbffffbb9g21/99ffffffbfff9fbff",
  "ffbg138/dfffffdffdffdffffffff9fffffffbg12/dffbg20/bg26/dffdffffdfffbfbg28/dg11/dfffeff",
  "fffffdg29/eg22/ecg10/effffef9ffffddfffecdfffcfffffdfdfffeaafffdfbfffffffffdfdffffd9fff",
  "ffffffeg25/dg11/8fffffdffffbffffffdffffddg22/bdfffffdfefffefbffbfffff9ffffffffeg11/ag1",
  "5/cfffffffefffdfbfffdffffbffffdf9fffff9fffffffaffdag15/bfbfefefffbfffdfffffffbffffffff",
  "faffffd9g15/af8g330/bg56/efbfbfffbbffeeffefeeg16/bffbefeffefffbbg16/bbfffffffaffebg11/",
  "bfffffffeffeg18/bfffbfbg11/bg23/eeg15/bffffabbeg33/bafffffffffefffffff9g10/ddg11/dfffd",
  "dffffdfffffffeeffdg19/afffff9fffffag11/8ag21/bg124/cf9cff9f99dfeeffdfffbfffffffff9a9cf",
  "fdfddffcffcfffb9ddffbfffffffbffbfbfffffffeg23/cffag16/ef99fffffbffffffcfffeg11/9fffffd",
  "ddffffdffffbfdfffdffffffbffbfbag20/afaeffffffcfffafdffffdffaff8g126/dfdfdfffffffeffeef",
  "ffffffefffcfffdfdg10/ddfdffddfffffffefffefffffffefffeg11/cg10/eeg15/cfffff9g11/cg11/eg",
  "11/dg13/bg11/bfffffbfffbg11/afbg11/bg15/ef9e9fff9bffefffffffffdfdfdffffag13/ebfdf9g10/",
  "bfbffabbg31/9ffb9fffffffffeafafffffcbff9f9ffffff9ffdg11/bfffffff9effffebffffffffbfffff",
  "fffeffefebffbffeffeg13/9ffffffdfffff9ffdfdfffefcg242/df9g11/df9fffffdfdfffff9fdfffffbf",
  "ffdfffbffd9ffffbffbffffffffbff9ff99fbfbg21/dffdff9fffdg129/dffcffddfddffdffffdfeg27/dd",
  "fdg18/dg29/efffeg12/dffffffffdfdfffffffffcg17/dfddffffffffdffdg23/dffffefffffffffafdcg",
  "16/ddffbffdffdfdedfffdfffefdg13/efffdcffdffddfcffcg18/efeffeg30/dffeg11/effffffbbffdf9",
  "9ffffdg15/ddddffffffffdffdfffffffffb9fffffffffbfbg11/bg12/9fffffffffbfffffdddffbffffff",
  "fbcffff9fffffffeg15/8ffffffdeffffcffffddffffffbfffffffffbbbffff9bfffbg11/aag23/9"]

/-- Packed bitset 30 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask30 : Nat := sunMask% [
  "ffffffbfffbfdfffffbfffffffffdfffffdg25/bffffbfffffbdg21/99ffffffbfffdfbg333/eg22/eg11/",
  "effffff9fffffdffffcffffcfffffffdfffebafffdg18/d9fffffffffeg25/dg11/cfffffdg129/dfdffff",
  "f9g11/eg15/bg31/efffffdg15/afcg330/bg58/bfbfffbbg26/bffbg27/bffffffffbg109/effeg34/eff",
  "fffffffefffffff9g23/dfffdfffffdg31/efffffdfffffag11/cag146/cf9cff9f99dfeeffdfffbg11/9f",
  "ffdg15/dffbfffffffbffbg33/dffag16/effbfffffbg53/bffbffag20/affeg20/affag126/dfdg45/dg6",
  "7/cfffff9g11/cg11/eg25/bg33/afbg27/efbeffffffffeg50/bg36/bg13/effbg378/bfffffffdfffff9",
  "fdg22/bg11/bfffffddfbfbg24/dffffffdg255/dg11/cg17/dg53/bg23/bfffffffdfdfffdg30/dg60/dg",
  "21/bfffdf99g20/dddg23/bfffffffffbg13/bg12/9fffffffffbfffffdddffbg123/"]

/-- Packed bitset 31 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask31 : Nat := sunMask% [
  "g16/dg11/dfffffdg30/bfffffbg22/ddg10/dffffffbg290/eg37/eg23/dg15/ef9fffffdfffefdfffcff",
  "fffdfffffefag23/9fffffffffeg37/cg17/dfffffdg23/dg31/eg35/efffdg15/dfdfffff9g31/efeg15/",
  "bfffffffffefffffdg15/efcg330/bg242/eg37/efffffffffeg35/dfffffdg203/cf9dff9fd9dfffffdg1",
  "5/9fffdfffffefffffffffdg10/bffbg33/cg19/efbffffffbffffffcg15/bffffffddffffdffffffdfffd",
  "ffffffbg26/efefffffffdfffefffffffffeffbg126/dfdg29/dg15/dg67/cfffff9g23/eg25/bg33/eg29",
  "/efbfffffffffeg50/bg36/bg13/effffffffdg12/dg22/9eg23/eg35/dfffffbffffdg248/dg13/dfdfff",
  "ffdfdfffff9fdfffffffffdg35/bg21/dg239/eg25/dg11/cg17/dg77/bfffffdfdfdfffdfffefdg21/dff",
  "ddfcffdg18/efeg33/dg25/dfddffffdg15/dfdfffffffffdffdg47/dg17/dg10/bdffff9fffffffeg22/d",
  "eg17/bg10/bg10/bg11/eg25/"]

/-- Packed bitset 32 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask32 : Nat := sunMask% [
  "g28/dfffffdg12/dg12/bffffbffffbb9g21/99ffffffbfffdfbffffbg274/dg15/eg37/eg23/cg33/cfff",
  "ffdfdfffefafffdfbg17/bfffffffffeg37/dfffffdg85/bg27/dfbfffdfffffffffdg35/bfbfffeg15/bf",
  "ffffffffafffff9g15/af8g330/bg220/eeg20/afbeg34/efffffffffeg31/dfffdfffffdfffffffeeg22/",
  "ag11/ag11/cag146/cffdffffffdfefffdg13/9f9cffdfffffcffcffffffdg10/bffbfbg31/dg22/bg28/b",
  "g30/bffffbag22/beg23/ag142/eg11/dg19/dfffdg11/eg23/cg11/eg15/cg17/cg11/eg11/dg13/bg11/",
  "bfffffbfffbg11/afbg27/effeffffffffeg32/eg17/bffeg33/bg13/eg365/dg23/dfffff9fdfffffbfff",
  "dg15/bg11/bfff9fbfbg31/dg129/dffcg113/dg20/eg56/dg14/affcg16/ddffbffdffdg31/ddfffffddf",
  "dffdg54/dg49/dfddffffffffdg23/bfbg11/bg12/9g16/ddffbffffffffcg35/dg77/d"]

/-- Packed bitset 33 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask33 : Nat := sunMask% [
  "g16/dg11/dfffffdfffffdg24/bfffffbg22/ddg10/dffffffbg138/dfffffdfffffdg16/bg12/dg53/dff",
  "ffdg46/dfffefffffffdg29/eg23/dg15/ef9fffffdfffffdfffcfffffdfdfffefafffffbfffffffffdfdf",
  "ffff9fffffffffeg37/dfffffdg11/dfffffdg29/dg25/eg27/efffffffefffdfffffdfffffffffdf9ffff",
  "f9g31/efeg15/bfffffffffafffffbg15/efcg330/bg178/bfffbfbg35/eg21/afbg35/efffffffffeg35/",
  "dfffffdg203/efbfff9f99dfffffdg15/9fffdfddffefffffffdddg10/bffbfbg31/cg21/bbfffffbfffff",
  "fcfffeg11/9fffffdddffffdffffffdfffdffffffbffffbg23/efffffffdfffeg12/9g128/dg29/dg83/cf",
  "ffff9g11/cg11/eg25/bg11/bg21/eg29/efdfffffffffefffffffffdfdfdg21/dg14/bffag33/9fffdfff",
  "ffffffeg365/dg13/dfdfffffdfdfffff9fdfffffffffdg35/bg21/dfffffdfffdg129/dffdffdffdg41/d",
  "g48/efffeg12/dg10/dfffffffffeg19/dg12/dg23/dffffefffffffffeffdg17/dffbffdffffdfdfffdff",
  "fefdg13/efffdfffdffddfcffdg18/efeg33/dg25/dfddg20/dfdfffffffffdffdg47/dg16/ddg10/bdfff",
  "f9fffffffeg22/deffffdffffddffffffbfffffffffbbg10/bg11/eg24/d"]

/-- Packed bitset 34 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask34 : Nat := sunMask% [
  "g13/dfffd99ffdffffffffb9f9fffffffdddffdg12/bbfffbfbffbbbfffffbbbfbffffffff9ffd9g10/999",
  "dff9bffbffffeefffffffffeeefefbbg14/bfaeafabfeffefafafaffbffbbg31/abffbffffffefafeffbff",
  "bfeaag124/cg16/bdfffffdffcfffffffefffafeeffffadff8g13/eeffbfbfff9feeffeg11/efffffffcff",
  "f8fdfffffaefffffffffefffffffcffeef8cfffffdfeeffefeeffffaffccfeeffcfcefdffbbfffffffaeff",
  "afbffbbg13/8ffcfffffffffef8bf9ffdbfefffafcfffcfffffffefffef9ffdffdffdcfbffbdeefffeffff",
  "fcbfff9ff9ff99ffffffeeg10/aag11/8ffd8ffffffcfffdd99ff99fefffcf9dg15/efcfcg13/aeafafecc",
  "fffbd9fdff9ff9ffffffffaffafffff9fbfbfbfffffffffafcg11/9ff9ff9ffffffffeg10/cfffecffffff",
  "dfdfecea9fafeeffefcedfeeffbfaedbffd9g12/bfff99bbbfbfffffffffbfcfffffffcffffdg137/cffff",
  "ffeefffcg13/bfffdbffffffefffeg12/bbfffffafffebffffdaag11/bg10/effffdffffffaefffcfaeg10",
  "/eefeefeefefffffeefffffefeefeeffefeebfbg16/bbfabffffffbbbfbfffffffffefefffffffffefefff",
  "ffffbaaffafag27/efaafaeg10/efffbfbffffffffbfffffaafbefffffffbbfbg11/efffffffffafafffff",
  "fffeaffff9fff9g25/b9fddffbfbbfddffdg19/bffbg11/bffffffff9bfd9g20/dffdg122/cff9ffffffcf",
  "effcdfdfdfffdfddef9f9cefefffffcffcffff9cfffffbfffffbffbfbfffffffefbfbg19/cfafffffff9be",
  "fdffcg258/cacfefffffffffdfdfffbffffeefffffdfffdfffdffffffffaafeffbffdffbbfeg11/cg11/cf",
  "dfffdffb9ffff8cffaffffffffeffff9cffffdffffffaffefeaffefecfeeffefaff9ffbbfffffbffffbaff",
  "ffbbfabg10/9ag11/afabfffffffafffeffeffefffffffeeffefeeffffffffefbfffebeafbaffffffbfaff",
  "fffffbbfbfffbfeefffffffffbg12/bbffbg19/afffag242/effdffffffcfefef8fefcfdfdfddffffffefe",
  "feecfcfecaf8f8cffffffbfffffefffafbfff9dbfbg21/cfff9dffffffaf8ffcfddffbfffffffcefefaccf",
  "ffdfdfeeee8fceaefffffecffeg11/bbffffffeeffebfff9bafbg21/cfefef9g132/cdffcffffffefffeef",
  "ddfffdddffcffffffefffaffddffdfffffffdfffdffffffeebfaeg10/afffffffffbffcg18/effffcf9fff",
  "dg13/defcg13/afafefcdefecadaffcd9fffdbg11/bfffddabg11/daffeffffffcfbfcdfdffddffbffdf9f",
  "ffbg11/dffffffddfffdfbff9dffffbfddfffdg19/bffbg31/dfff99ffffffbbfffffffffdfffffffdfffd",
  "fffffffddfddfb9f9dfffffffddffdff9f9ffbffbfbbg29/dffddffffffffbfffddffddbb9fffffcffcfff",
  "fffddfffdedcfcfffffefffdfddeeefefcccffcedffccffffdg32/dg22/efcffd"]

/-- Packed bitset 35 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask35 : Nat := sunMask% [
  "g18/9g15/dg25/bffffbffffbbg22/d9g10/9fbfffbg43/bfffbbg17/bg52/bg155/dg73/dg57/bg17/bg1",
  "2/bffffbg17/dg11/bbg11/bfffffdg23/dfffffdg23/9g47/dbg31/dg15/bfffbg17/dg11/bfffff9fffb",
  "fbfffffffffbfdg17/bg19/dg19/dg43/9g15/bfdfffffffdg173/bg23/bg53/bg75/bg43/bfbffbg80/bf",
  "bg21/bfbfffffffffbffffffffbg26/dg62/9g146/dffbg14/dg11/dfdg24/bfffffbffbfbfffffffffbg3",
  "1/bg265/dfdg11/dg21/dg13/bg11/bg44/bg14/dg37/bbg10/bbffffbg15/bg11/bfbg49/bfffbbg17/bf",
  "ffffbg26/bffbg23/bg365/bg12/bg13/dfdfbg23/bg15/9bffbg161/dffdg14/dg47/bfbg21/bffdg29/d",
  "g48/dffffdg32/bfffffffffdfbfddffffffffbffffffffbg28/ddffffbg29/bg35/99ffffffbg10/dg26/",
  "dfddg22/bg36/dffffffffbg11/bg123/"]

/-- Packed bitset 36 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask36 : Nat := sunMask% [
  "g18/dg15/dg12/dg12/bffffbffffbbbg21/d9g10/9g281/cg11/efeg51/efffffffcfffdg33/cfffffdfe",
  "fffefeeffffafffcffeg10/bfffffffffeffaffffbbg28/9fffffdbfffffafffffcg29/dg11/cg11/dffff",
  "ffeg28/8ffffffefffdfbfffd9ffffffffdg15/efffcg15/bfafefcg25/afffff9g15/afcg17/9g39/bfaf",
  "ffffefefffeeg24/bfffbbg14/bfefffffffeg142/eg41/eg12/bg41/eg16/effeg17/eg20/effeffeg20/",
  "bfbg95/eg21/afbeg22/eg11/ag45/dg11/dg25/bg23/dbg146/cff9ffffffdfefffdfdfdfffffffff9f9c",
  "ffffffffcffcg17/bffbfbg31/cg275/cfffeg11/dfffbg15/dfffdg11/efffffdg17/cg17/dfffbfffffd",
  "g17/dg11/bfffffbfffffdg13/bg11/bfffffbg15/bg13/bg15/effeg59/bffeg23/bffbg389/bg20/dfff",
  "ff9fdfffffffffdg15/bg11/bfff9bg30/bg133/dffcg34/eg25/efffeeg23/dg23/dfffffdg14/efdg15/",
  "bg20/dg17/dg14/ag13/dfffffddffbffdfffffbg28/9dffffbfdffffdg22/bg31/dg22/dg26/dfddfffff",
  "fffdg50/dg16/ddffbfffffcffcg12/efcfcfffffeg11/efdfdg74/d"]

/-- Packed bitset 37 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask37 : Nat := sunMask% [
  "g13/dfffdffffdfffffffffdfdfffffffffdffdg17/bg25/dffddg10/9dffffffffbg55/bfffffbbg44/bg",
  "11/bg124/dg26/dg11/bfffffffbdff9g23/9g25/dg57/bg17/bg17/bg29/bbg17/dg22/ddffffbdg11/db",
  "fff9ffffff9g31/dffddffffffdfffdfbfffbg43/bfffbfffffffbfbg25/bg29/bfffffbg19/dg19/dffff",
  "fffffdfdfffffbfbg23/9g15/bfdg313/bfbg101/bfbg69/bfbg14/dfff9g26/9ffffffffbffdffdg43/db",
  "ffdg146/dffbg14/dfffffffdfff9f9g17/bffffffbfffffbg46/bg368/dfffbg14/dg11/bg11/dg14/bg3",
  "1/dbg11/bffbg48/bfffbbffffffbfbg14/bg26/bg279/dfffffffffdfdfffdg13/dfffffbg27/9g25/dff",
  "f9fffffffbg10/bfffffffdffffffdg11/dfdfbfffffffdg31/9bg30/bg132/ddffdg18/dffffdg29/dg61",
  "/dfffdg16/dg19/dffffdfdfffddffffdg42/dfffddg13/dfffbg18/dfffffffff9dffffbfdffffdg54/df",
  "ffb9ffffffbg37/bfbg23/bg45/bfffffffffbfbg123/"]

/-- Packed bitset 38 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask38 : Nat := sunMask% [
  "g13/dfffffdg14/dfffffffdffffdg46/ddg10/dg15/eg10/eeg22/eefefffffefefffeg38/eg14/efffff",
  "ffeeg152/dg13/efffffffffdg13/efffffffffdg29/dfdg16/efffffffcfffffccfffffffefffefeeffff",
  "efffefeeffcfceg52/dffdffdffefffefdfffdfffffffeg21/dfefffffffffcfffffffdg10/eeg23/efffc",
  "g10/dffdffddfefffeg38/efefefeg47/efeg26/eg10/dg18/edg43/ddg16/dg150/cg29/dg11/eg23/eg4",
  "7/effeg17/effffffffefffffefeeffeffeffeg193/dg30/dg11/dg49/dg147/cfffffffffdfffffdfdfdg",
  "15/efffffeffeg332/cg23/efffffdg17/eg52/ceg16/dcffffdffffffeffffeefffffdfffffeffffdg36/",
  "eg22/efffffffffefffffffeg15/efffffffefffeg25/eg413/ddg10/dfffffddg13/dfffffffffdg31/dg",
  "31/dg132/cdffcg19/dfffcg25/dfffdg54/effffffdfffdg13/defdg19/dfefecfdfffdddfffdg16/ddg1",
  "4/effeg10/dg14/dg32/ddffffffdffffdg194/cffcffffffdfffffedcfcfffffeffffffffeffffcecffce",
  "dffccffffdg61/"]

/-- Packed bitset 39 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask39 : Nat := sunMask% [
  "g13/dffdffdffffddffdfdfffdg25/bbfffbfbffbb9fffffbbg10/dfffd9ffffff9fff9bfffffbfffff9fe",
  "eg10/eefffeeg11/bbfffffbfbbffffefefffefffffbbg31/abffbffffffbfffeffbffbffabffbfbg10/dd",
  "ffffddg10/dbfffffffffbddfffdffffffd9fff9g12/bbfffbbbg15/9g11/bddfffdfbfffbfceg10/dg11/",
  "dffdg15/efeffdffcg23/dffeffefffffffffefcg11/dg15/ef9cfffffffcffdffccfffffdfdfffefeefff",
  "fbffddffdfddfccffffbbfffffffeeffbffffbbg28/9bfdffd9fedff8faff9ffffffffeg17/bffbg20/bg1",
  "0/eeg10/eg12/affefffffffefffdfffffdffffffffbbfbbg26/affefffffbefeffefffffffbffbfbbffff",
  "fbffaaffffbfbbbfbfffffffffafeag13/bg11/eg10/dfffdg14/adfbg19/d9ffdbg12/9fff99g12/cfbfd",
  "bffffff8fffdg135/effcfffffffeeg16/bffbdffbfbbeeeffeefefeeffffffbbfffbfaafaaffffffbbffb",
  "ffffffffbbfffffffffefffeffffffffefffcffafbag12/efeg17/bffbefeffeeg16/bfbbfbg19/eg11/ef",
  "ffbbfbfffbfffffffaffbg33/bfbbffffeefffffffbffbbfffffffaafbafffffffbbg10/affebg10/abfff",
  "ffbfefffffdff9ffffffffdffdg11/dfffdfdffffffffddg10/dffdg11/bg11/bg11/dbg20/dg124/acf98",
  "ffffffdeffffdfdfdg21/cffcefffdfdbfffbfffffbfbbfbbfffffffeffbg19/cg21/99g12/cfffcfdffff",
  "fdfff9fffffffcffffcffffeedfffddbffffbffffbeffffdbefffafffffffefffeeffffff9fffab9ffffdf",
  "ffff8g140/dfcfffdfeffbffdfffbfffffdfffffdfffffffdffffffffbffefffffdfffbg13/cg11/efffff",
  "dfff9ffffccg16/dcffffdfffffeeg11/dfffffeffffbffbg11/bffbffbffabg11/ag13/bffffffffeffff",
  "ffffdefffffffeg10/dfffdfdffffeg17/efdfffbfffffbfeffffffffdg25/9fffdbg373/d9f9bfffffffd",
  "ffdfdddfffdfdfffdf9fdfffffbbffdg15/bfffffffbffb9fff9bbfbg21/dfffff9fffdg12/bg25/eg11/e",
  "fffeffffeeg16/eg20/eg14/ebfffffffefffbfcdffdg18/ddffeg20/ddfecddfffdffffffeefffedffffd",
  "g24/cfffeg12/df9fff9g13/defdg19/dfefecfdeffcd9fffdbffffbffffffdfffddbg11/dfaff8ffffff9",
  "fffdb99ffddffbff9fcefdeffffffffefdg13/ceffdcffffffdccffcg18/efeffeffffffeeg22/cg19/9f9",
  "9fffffffdffdg15/dfddffffffffdffdfffffffbfffffbfffffbbfbbfffffffbbfbffffffffbfff9g13/df",
  "fddfb9fffff8fb8ffffffffefffedcfcfdddfcg13/cccffcedffccffffdfbbfffffbffbbbbffffbfbfbfff",
  "ffffdfaff8g20/9ff9"]

/-- Packed bitset 40 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask40 : Nat := sunMask% [
  "g16/dg11/dfffffdg25/bffffbffffbbbg21/d9ffffffbfff9g281/dg15/efffffffdg29/eg23/dg15/eg1",
  "3/dfffcfffffdfdfffefeeffffbfffdfffffdfdfffffbfffffffffeffbffffbbg28/9fffffdbfffffag66/",
  "eg11/eg23/efffdfffffdg49/efeg15/bfffffffffafffffbg15/afeg59/bg57/bfffffffffag142/dg29/",
  "dg83/dffeg17/eg17/bffbffeffeg20/bfbg95/eeg20/afbeg22/eg11/ag29/dg11/dfffdfdfffffffffdg",
  "25/bg23/dbg146/cffdffffffdfffffdfdfdg21/cffeffffdfdg10/bffbfbg31/cg22/bg28/bg30/bffffb",
  "eg23/eg10/bg12/ag142/eg11/dfffbg19/dg11/efffffdg17/cg17/dfffbfffffcg17/cg11/eg11/dg13/",
  "bg11/bfffffbg15/ag13/bg18/eg59/bg36/bg379/dg13/dfdfffffdfdfffff9fdfffffffffdg15/bg11/b",
  "fff9g25/dfffff9fffdg129/dffdg18/dg25/dffdg12/effffefffffdg24/efffeg12/dg20/efdg30/dfff",
  "ffdg17/dg14/affcg10/dfffffddffbffdffeffeffffffffefdg13/efffdcffffffdfcffeg18/efeffeg30",
  "/dg33/dg15/dfddffffffffdg23/bfbg24/dg16/ddffbfffffcffcg12/efcfcg19/cfdffeffffddg38/eff",
  "eg23/d"]

/-- Packed bitset 41 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask41 : Nat := sunMask% [
  "g16/dffffffffdffffdfffdg32/bffbf9ffffffbg14/ddffffffbfffdg134/bg10/dfffffddg10/dg11/dd",
  "g10/ddfffdg19/bg15/dg12/ddfffdfbfffffceg10/dg11/dg18/effffdg29/effeg23/dg15/ef9fffffff",
  "fcfffffcffffffdfffffefefffffbffddffffddfdfffffbg47/dfffffdffffffffeffdffffffffeg53/eg2",
  "3/effeg11/dfffffdffffffffbffbg37/efeg22/bffbg21/efeg14/bg11/eg100/eg510/dg18/dg208/eef",
  "bfffffffdfffffdfdfdg21/cfffffffdfdg47/cg21/9dg12/cfffcfffffffdfff9fffffffdg11/dfffddg1",
  "0/bg23/efffffffdfffeg12/dg142/eg71/eg11/eg15/eg29/eg25/bg11/bfffffffffbg11/eg31/dfffff",
  "fffeg10/dfffffdg24/dg11/effffffffdg25/9fffdg374/ddf9ffffffffdffdfddffffdfdfffff9g11/dg",
  "27/9fffdfffbg21/dfffff9fffdg128/cdffdg18/ddg23/dfffdg23/dg24/cg36/defdg30/dfdfffdg16/d",
  "dg14/effdg10/dffdfffdffbffdfeeg13/dg13/cg11/ddcg21/efeg33/dg19/dfdffffffffdg18/dfdffff",
  "fffffdg50/dg13/dffddffffffffefbdg12/efefefddg16/edfffffdffddg16/bg11/bfffffffffeg26/d"]

/-- Packed bitset 42 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask42 : Nat := sunMask% [
  "g13/dffdffdg14/dg59/ddg10/dg145/dfffffddg10/dg11/ddg10/ddfffdg35/dg12/ddfffdfffffffcg2",
  "3/dg18/effffdffeg23/dg15/efcg11/dg15/effcfffffffcfffffcffffffdfffffefeefffffffddffffdd",
  "fccg52/dffdffddfefffeg13/eg52/eeg23/eg14/dfffffdg49/efeg26/eg20/efeeg25/eg29/eg213/cg2",
  "9/dg11/eg23/eg47/cffeffeg14/eg23/effeg193/dg11/dg18/dg10/ddg71/dg125/efffffffffdfffffd",
  "fdfdg21/cffeefffdg329/eg47/eg23/eg26/ceg16/ddffffdffffffeg11/dfffffeg41/eg22/effffffff",
  "fefffffffeg21/eg17/efdg11/effffffffdg29/dg374/ddg10/dffdffddfffffdfffdfffdfffffffffdg3",
  "1/dg31/dg132/cdffdg19/dg23/ddffdfdfffdffffffeefffefffffdg28/eg32/defdg19/dfefeeffffffd",
  "dfffdg16/ddg14/effcg10/dffdffddfffffdg14/efdg13/cefffcffffffdccffeg18/efeffeg170/cffcg",
  "14/efeg20/ccffefdffccffffdg33/eg23/dffd"]

/-- Packed bitset 43 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask43 : Nat := sunMask% [
  "g16/dffdg10/dfffdg37/dg21/dg11/dg146/dffffddg10/dg11/ddg10/ddg52/ddg11/ceg41/efeffdg26",
  "/dffeg26/dg15/eg10/cfffffcg12/efeffffffffddfffffdfdg53/dfffffdffedg16/eg77/effeg11/dg4",
  "5/efffffffffefeg47/efeg26/eg14/dg14/eg22/ddg50/dg135/eg11/eg29/eg23/eg304/dg102/dg125/",
  "eg15/dfdfdg21/cfffefffdfdg327/eg71/eg11/eg15/eg17/dg11/eg11/dfffffeg41/eg40/eg41/dg20/",
  "dg29/dg374/ddg10/dffdfdfdg23/dg27/dfffdg31/dfffdg38/eg59/eg14/eg14/cdg46/dffffddg10/eg",
  "72/defdg19/dfefefffffffddg20/dg15/eg13/dffdffdg23/dg13/ceg10/ddcg21/efeg10/eg162/cg11/",
  "efffffefeg20/dcffffdffdg39/eg23/dfff"]

/-- Packed bitset 44 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask44 : Nat := sunMask% [
  "33ffff77ff7733fffbf3ff3377ff77ffffff3bff33f3fff333fffbfffffff7ff77fffffff7ff33f7ff7737",
  "ff3b77ff77f7ff77ffffff73ff3f33ff33337ffb73ff33337f73f37f33ffffff7f7f77ffffff337f33337f",
  "bbfffffffb7f33fffffff77f33f77f77337f33337f37b37f33ffff73337fbff37f33f95ff91dff51ffffff",
  "f95f115dfff55d5f55fbff371b5f115d5fddfffffffb7f33fffffffd7f115d5f551d7f9199dfbdg18/3b7f",
  "3311dff9f3ff3311df1ff1df11fdff55ffffff33ff3717df3111df9ffffffff3ff33ffffffffdf1155df55",
  "33ff331fdff5b1df13dfdf9f33ffbf3bff3351fffbd9ff9b515f13f15f13d5fff77f7f777f7f335f7f1351",
  "5f9bfffffff37f33fffffffd5f13555f577f5f13ffffffd55f5f7f7f33f37f3f737f339ffff995ff5991ff",
  "fbf1ff3dd5ff5df5ff5db3ff3b93ff1991ff99fffffff3ff3bfffffff7ff3bd5ff5d95ff1f91ff1db1ff1b",
  "dfff19bbff7fb3ff3f337ffb37ff33737f33fbffbbf7ff77f77f77337f33337ff7bbffbbfffffffbffbfff",
  "fffff77f33f7ff77bbffbbb37f37b37f37ffffff337f7fb37f371ffff91fff151f5f11ff5f115fff555f5f",
  "55ffffff1f5f115f5f99g20/5ff15f5f551f5f111f5f359fff135f5f113f7fffffffff155ffd11ff111f5f",
  "1ff9df9977ff77555f5df37f3f135f11g13/37ff7fffffff55f15555f55ffffff115f95915f335f5f5133f",
  "f3ff37fb399dff999ff9d99df99ffffffddffffdddfddbfffbb9bfffbbbffbbfffffffbffbbfffffffddf9",
  "9dddfdd99df9999df9dbbffbfdfdfddbbffbfbbffbb737fff73ff37737f77f37f7777ff77777f77777f37f",
  "37f3f737g10/37f77fffffff77f3fffffff7f7f3f737f37f37f3fffffbffbffbf737f37195ff99dff11b9f",
  "f99f95f115fff577f7f773f7f331bdf11195f99ffffffff7f77ffffffff5f1f5f5f553b7f3b1f5f1fff7f7",
  "75f5f5fffffff7b7f33115ffd11fff5fffffff15f1555ff55555f75337f77575f7d195f9dfffffff37f37g",
  "12/555f5551ff1d915f17915f175f5fff33ff3f337f37ffffff33ff3333ff33f3ff3f77ff7ff77f773fff7",
  "3fffffff77g10/37f33fffffff77f77777f77337f33337f37b37ff37f7f33f37f3f337ff7135ff9f7ff551",
  "35f11f35ff157fff5575f55ffffff137ff15f5f99fffffff37f33fffffff75f11575f5f135f11135f15937",
  "fff7fff11337f3f337f771f5ff93fff731fff51ffff535fff5f5fff5fff7f739fdfd91f5fd9ffffffff7f7",
  "7ffffffff7f555f5f551f5ff19fdfdddf5f535fff51ffffff3fff7f115ff911ff11315f91f1ff11ddffdd5",
  "55f557f7f333fdf11115f99fffffff37f3ffffffff7ff33755f5531ff11575f559f5f935f5f1133ff7f337",
  "f33bf7ffb73fff7737ff3f37ff377fff7777ff7ffffff377ffb337ffbg19/77fff777ff7377ff3337ff7f3",
  "7ff37ffff3bbffffbbfff311fff9f3ffb391ff19f9ff1955ffd5dfff5537ff339bff9953ff9ffffffff3ff",
  "33fffffff5ff1155fff511ff11f1fff599ff137fff51ffffff33ff33337fff33fff333ff33fbff33ffffff",
  "f7fff7b37fb3337f333b7ffbfffffff37f33fffffff77f77777f77737f33337f37b37f337f7ffb337f7f33",
  "7ff35ffffd91fff11ffffff1fff177fff755fffd33fff39fffff13fff9g19/5fff1d7fff511fff931ffff9",
  "1fff35ffff3b3ffff33fff3135fff13ff1f9bff9ffbdf9f5fff5f575f5f337f3f3fdf1f135f9g23/1ff7ff",
  "5f9fff9f137fffd75fdfffffff777f7f3f7f3fffffff13ff515b5f11f35f1157ff55575ffd737f379bdf99",
  "135ff9fffffff37fb3ffffffff5f11777f77135f91ffffffd75f575fdf11ffffff3f7f3311dff995ff15ff",
  "fffff15ff155ff75df5f55ffffff13df11f3ff9bfffffff37f33fffffffddfddffffff115f11915f1fd5ff",
  "57ffffff3b7f3f337f3b315ff9g13/15ff977fffff55ffdf37fbbbbdf99777g11/7fbffffffff55f99757f",
  "fd315f9fffffffb55f9b7f5fd9f7ffffffffbbddfffd55ff55d57f55ffffff77ff7f557f55ffffff777fd5",
  "757fdg25/557f55557f57777f77d57f575f7fd5777f7ff77f7711fffd11ff15fffffff1df1557ff55555f5",
  "53b7ff7175f155fdffdfffffff3ff37fffffff55f15ffffff115f15915f1fb37f375f5f15ffffffbb7f371",
  "1dffb11ff1b115f17f15f1355ff57555f5733ff339bdf9f115f9bg20/5ff3555f5f1f5f131fff17b37f335",
  "f5f53337f3ff77f7771fff935ff91397fd7f17fd1ffffff7d7fd5f37fb3337f91g13/37fb3fffffff57f91",
  "fdffd5317f91317f9fb17ff3ff7f93337fbf337fbb3bfffb3fff333bff3ffbffbf7fff77ffffff3bfff33b",
  "ff333fffbbg10/33g10/337ffff73bff333bff37ffff77ffffff3bff3f3bff33"]

/-- Packed bitset 45 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask45 : Nat := sunMask% [
  "33ffff77ff7733fff3f3ff3377ff77ffffff33ff33f3ff3333fffbfffffff7ff77fffffff7ff33f7ff7733",
  "ff3377ff77f7ff77ffffff33ff3f33ff33337ffb33ff33337f33f37f33ffffff7f7f77ffffff337f33337f",
  "bbfffffff37f33fffffff77f33f77f77337f33337f37b37f33ff7f33337f3f337f33f95ff919ff11ffffff",
  "f95f115dfff55d5f55fbff371b5f115d5fddfffffffb7f33fffffffd7f115d5f55197f1199dfbdg18/3b7f",
  "3311dff9f3ff3311df1ff1df11f5ff55ffffff33ff3713df3111df9ffffffff3ff33ffffffffdf1155df55",
  "33ff331fdff5b1df13dfdf9f33ff3f33ff3351fffbd9ff9b515f13f15f1355fff77f7f777f7f335f7f1351",
  "5f9bfffffff37f33fffffff55f13555f577f5f13ffffffd55f577f7f33f37f3f737f339ffff991ff1991ff",
  "fbf1ff3dd5ff5df5ff5db3ff3b93ff1991ff99fffffff3ff3bfffffff7ff3bd5ff5d91ff1f91ff1db1ff1b",
  "dfff19b3ff3fb3ff3f337ffb33ff33337f33fbffbbf7ff77f77f77337f33337ff7bbffbbfffffffbffbfff",
  "fffff77f33f7ff77bbffbb337f37b37f37ffffff337f3f337f371ffff91fff151f5f11ff5f115fff555f5f",
  "55ffffff1f5f111f5f99g20/5ff15f5f551f5f111f5f359fff135f5f113f7fffffffff115ffd11ff111f5f",
  "1ff9df9977ff77555f55f37f3f135f11g13/37f37fffffff55f15555f55ffffff115f15915f335f5f1133f",
  "f3ff37f3399dff999ff9d99df99ffffffddffffdddfddbbffbb9bfffbbbffbbfffffffbffbbfffffffddf9",
  "9dddfdd99df9999df9dbbffbfdfdf9dbbffbfbbffbb737fff73ff37737f37f37f3777ff77777f77737f37f",
  "37f3f737fbffffffff37f37fffffff77f37ffffff737f37737f37f37f3fffffbffbffbf737f37195ff919f",
  "f11b9ff99f95f115fff577f7f773f7f331b5f11195f99ffffffff7f77ffffffff5f1f5f5f553b7f331f5f1",
  "fff7f775f5f5fffffff3b7f33115ffd11fff5fffffff15f1555ff55555f75337f37575f75115f9dfffffff",
  "37f37g12/555f5511ff15115f17915f175f5fff33ff3f337f37ffffff33ff33337f33f3ff3f77ff77f77f7",
  "73fff33ffffff777g10/37f33fffffff77f77777f77337f33337f37b37ff37f7f33f37f3f337ff7135ff9f",
  "7ff55135f11f35ff157fff5575f55ffffff137ff11f5f99fffffff37f33fffffff75f11575f5f135f11135",
  "f15937fff7fff11337f3f337f771f5ff93fff731fff51ffff535fff5f5fff5fff7f739fdfd91f5fd9fffff",
  "fff7f77ffffffff7f555f5f551f5ff19fdfdd9f5f535fff51ffffff3f7f7f115ff911ff11315f11f1ff11d",
  "dffdd555f553f7f333f5f11115f99fffffff37f3ffffffff77f33755f5531ff11575f559f5f135f5f1133f",
  "f3f337f333f7ffb33fff7337ff3f37ff377fff7777ff7ffffff337ff3337ffbg19/77fff777ff7337ff333",
  "7ff7b37ff37ffff3bbffff33fff311fff9f3ff3311ff11f1ff1155ff555fff5533ff339bff9913ff9fffff",
  "fff3ff33fffffff5ff1155fff511ff11f1fff591ff137fff11ffffff33ff33337fff33fff3337f33f37f33",
  "fffffff7fff7337f33337f33337ffbfffffff37f33fffffff77f77777f77337f33337f37b37f337f7ff333",
  "7f3f337ff35ffffd11fff11ffffff1fff177fff755fff533fff31fffff13fff9g19/5fff157fff511fff13",
  "1ffff91fff35ffff333ffff33fff3135fff13ff1f9bff9ffbdf9f57ff5f575f5f337f3f3f5f1f135f9g23/",
  "1ff7ff5f9fff9f137fffd75f5fffffff777f7f3f7f3fffffff13ff11135f11f35f1157ff55575ff5337f37",
  "9bdf99135ff9fffffff37f33fffffff75f11777f77135f11ffffffd75f575f5f11ffffff3f7f33115ff911",
  "ff15fffffff15ff155ff755f5f55ffffff135f11f3ff9bfffffff37f33fffffffddfddffffff115f11115f",
  "1fd5ff57ffffff337f3f337f33315ff9g13/15ff977fffff55ffdf37fbbbbdf99777g11/7fbffffffff55f",
  "99757ffd315f9fffffffb15f9b7f5f99777fffffffbbddfffd55ff55557f55ffffff77ff7f557f55ffffff",
  "777f55757fdg25/557f55557f57777f77d57f575f7f55777f7ff77f7711fffd11ff15fffffff15f1557ff5",
  "5555f55337ff7135f155f5ffdfffffff3ff37fffffff55f15ffffff115f15115f1fb37f375f5f15ffffff3",
  "37f37115ffb11ff13115f17f15f1355ff57555f57337f339bdf9f115f9bg20/5ff3555f571f5f131fff17b",
  "37f335f5f13337f3ff77f77317ff931ff91317f97f17f91ffffff757fd5f37fb3337f91g13/37fb3ffffff",
  "f57f9175ffd5317f91317f9fb17ff37f7f93337fbf337fb33bfffb3bff333bff3ffbff3f7fff77ffffff3b",
  "fff33bff333fffbbg10/33g10/337fff773bff333bff37ffff77ffffff3bff3f3bff33"]

/-- Packed bitset 46 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask46 : Nat := sunMask% [
  "b7g11/7fffff7g23/3ffffb3g11/7ff7g11/3fffffffb7ffffffff7g14/bff3fffffffbbfffbg37/bfffbg",
  "13/bffbbg24/bbffbg12/bffffbffbfffbg125/bfffffff7fffff5ff7ffdff7ffffffffbffbfffffffdg15",
  "/bbg10/7ffffffffbffbg13/dffffff3ffffffff3bg22/7fdg23/dg15/7g23/7g17/7fffff7g12/bg13/df",
  "ffddffffdfdfffdg11/99bg11/bfffbg18/9dg16/dffffdffffffbg18/7g17/7ff7ffbffbbf77fffbbffbg",
  "23/bbffffffbfffbfbb7f7g13/b37fffbbg52/dg28/9ffffff9ffffdbg29/bg19/dg11/dg10/b5g35/7fff",
  "ffffffbb7fffffffffdfdg10/b7g27/ddffffffdg15/bbg23/dg10/99dffdg12/dfdffdbffffffbg23/77f",
  "7ff7ff7g20/7g36/7f7g26/7ffffbg18/d7fffdg22/bg16/7g15/7fffbb7f3fbf7f3fffffffdf5f7ffffff",
  "ffbffbbg145/7ff7ff7ff7fbffffbfffffff7g11/7ff3bfffffff7ff7fff7fffb77f3fbb7f3fffffffff7f",
  "7ffb7ffff37fffb3g12/7ffff77ffdd7fffdf7df7dg11/ddfffbffffffff3ff3g15/7fff935f3dfbff3g11",
  "/3fbf7f3fb37g243/bffffbg13/77ffff7g17/77fffb3g23/7g10/b7ffffbb7g15/bfffffbbfffbg13/7ff",
  "fffdfffdfdfffdffff7dffffbbfbfffbdfffbffffffff3ffbbfffffff5ff3bffffff91ff3dg17/9ffffffb",
  "3ff3bb3g34/bbfffbfbfffbbbg11/7ff7ffffffff7ff7fff7fffffffffbf7f3g14/37f7fbb7ffbg23/dg12",
  "/bbg10/bbfffdg30/b9fffdg30/b3g18/dfffdfffffffdf7fbfffbfffdfff93g34/bfffbfbf7g16/77f7fb",
  "fffbg21/dfffdfff7g15/dffff3g11/bffbg11/3fffffff93dg17/dfffffffffbfff3ffffffbg14/5ffdff",
  "ffffffdffdg11/bg29/dffffffff5ffdff7g23/7ffbg19/ddffdfffffffddg40/dg30/dg135/bg18/5fffd",
  "dffffdffff7dbbfffff7ffffdffffdfffffff3ff3g19/93ff3fbbffbfffffffdfff3fffffffbbff7fbbg17",
  "/77f7ff5ff7ffdff7fbbfffffbfffff5g30/7fffffffffbfff7g13/b37f7ff77f7ff7g17/57ffdfffffffd",
  "fffdfbfffff37g16/7g11/5fffdfffffff57ffdfb7g22/37fffbg63/3g11/3fffffffbfff3fbfffbg19/bf",
  "ff3f"]

/-- Packed bitset 47 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask47 : Nat := sunMask% [
  "g64/7g11/3g17/7g17/3ffffffffbfffbg55/bffbg47/bg152/dff7ffffffffbffbg35/7ffffffffbffbg2",
  "0/3g32/7g41/7g23/7g36/bg23/dg77/dg25/7g17/7ff7g57/7f7g14/77g149/dg11/dg47/7g11/7g11/dg",
  "319/7g15/7fffffff3fff7f3g179/7g26/7ff3bfffffff7ff7fff7g10/b7fbg14/b7g10/7g12/7g10/7fff",
  "ff7ff7g45/7ffff7ff7fffff3g11/bfff7f3g252/bg13/7fffff7g47/7g17/bg41/7fffffffffdg10/7fff",
  "ffbbg19/bffbbfffffff7ff3bfffffff3ff3g18/9g49/bfffbg19/7ff7g15/7g28/bg131/3g30/df7fffff",
  "bg68/7ff7g83/7ffffffff7g18/dg20/bg80/7fffff7g46/ddffdfffffffddg40/dg30/dg154/5fffdffff",
  "fdffff7g26/bff3g26/bg149/7g17/5fffdfffffffdfffffbg23/7g23/57ffdfb7g147/"]

/-- Packed bitset 48 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask48 : Nat := sunMask% [
  "g76/bg35/bg12/bg58/bg47/bg152/dg14/bg223/dffffdfffffdg66/dffffdg272/dg11/dg57/bg11/dfd",
  "g123/bg155/dg65/bg11/dfdg287/dg73/bfffffbg252/bg84/bg17/bg34/dfffffdfffffdffffbbg22/bg",
  "11/bbg29/9g48/bffffbg48/bg169/dfffdfffffffdg111/dg39/bg11/bg48/bg134/dffdfffffffddg40/",
  "dg30/dg158/ddffffdg34/bg25/bg11/dfffbg38/dfffffdffffbg106/dfffffffdfffdg204/"]

/-- Packed bitset 49 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask49 : Nat := sunMask% [
  "g94/7g17/3ffffffffbfffbg55/bfffbg28/bg17/bg149/7g14/bffbg35/7g32/3g135/bg17/dg293/bg12",
  "2/7g10/b7g166/77f7g191/3g266/3g12/7g19/7g26/3g18/7g10/bff3g11/bg258/bg13/7g53/7g17/bg6",
  "2/7g228/dg13/bg83/7g32/7g77/7g83/3g48/bg14/7g71/7g47/dffdg235/5fffdg37/bg29/bg14/bg134",
  "/7g17/5fffdg13/bg35/7g17/bg148/"]

/-- Packed bitset 50 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask50 : Nat := sunMask% [
  "g12/bbfffbfbfffbg19/bfffbbffffbg22/bbg31/bffbfbbffffbbfffbffffffbbfffbfbfffbg18/bbfffb",
  "bfffbbg37/bg17/bffbffbg124/99fffbg13/bffdffdffdg11/bfbfffbbbdff9ffffffffbffbbg10/dbg12",
  "/bg11/dfff9fbbffffbbg20/bbfffffbg16/bbffffdffffffbg10/bbffffffffdf9bg28/bbg12/dffffdff",
  "ffffbbfffbfbffffddffddffffddffffff9fff99bdff9g37/b9ffddffffffdfffddbbffffbffffffbfffbf",
  "ffffffbffbbg18/bbffbbbbffffbfffbbg22/bg13/bbg17/bffffbbffffdg11/bfffbbg12/dfdfddffffff",
  "9fdf9dg26/dff9g12/bfdffdg10/bbg12/dddfffffffffbffffffbdg11/dfffffffff9bdg16/bg12/dg16/",
  "9dfffffffffdfdffffbg46/bg11/bg59/bfffffbffffffbg11/bfffffbg23/bffbg68/bfffff9g11/bffbb",
  "fbdfdbffffdg14/bff99fdff99g38/dfdfffffffffdfdffffffffbfffff9dffdg13/bg12/dffffbffffffd",
  "ffdg13/bffbg26/9dg147/bffffbg10/bbg24/bfffffffffbg11/bbg40/bfbfffbg127/d9g22/ddffdfdff",
  "fffffffbfbfff9fbdff9g11/bg11/bg17/dfffffffdfff9ffbffffbbffffbg47/bg41/bbg16/bfffffbbff",
  "ff99fff9ffffffbffffbfbfffbfdfffddfffddbffffb9bffd9g13/bg14/d9g13/9fffdg10/d9fffffffbff",
  "ffbbg10/bbffbffbfffbg12/bbffbbffffffbffffbg10/bbg24/bg18/bffffbbffffdffffdffffffbg10/b",
  "ffffffdffffdbbffff9fffffbffff9g19/dg16/b9g10/dffffffbg10/dfdg17/dfffdfffffffdfdfffffff",
  "ffdfdg92/bffdfdfffdffffffffbffbf9fdfbfbg12/bffbfffffffffdf9g25/dfff9fffffffbfffffbfdff",
  "9g14/dffbffffffffdfddffffffbfdf99ffff9g11/bbffffffffdfddg30/bfffbfbffffffdfffdg14/dg11",
  "/dg11/dffdg25/ddffdg26/dfdg13/ddfffdg24/dg71/dffffdg12/9ffffdg13/bffdfdffffddfffddffff",
  "ff9fff9ffffffdg10/bg11/bg13/b9ffdfffffffdfff9dg12/b9g22/ddffdfdfffdfbbffff9fffdffdffdg",
  "49/dg36/bg17/bffbffbffbg14/bg14/bg14/bg23/bg17/bffbffbg17/bfffffbffbg17/bg11/bg14/bg28",
  "/"]

/-- Packed bitset 51 in the quad geo6r09pos z certificate. -/
noncomputable def certificateQuadGeo6R09PosZMask51 : Nat := sunMask% [
  "g76/bg48/bg36/bffffbg64/bg149/dffdffdg11/bg11/9g12/bg10/dg25/dg93/dg67/dffffdfffffdfff",
  "fff9ffff9bg53/dffffdffffffbg10/bg11/bg22/bbg34/bg85/dg63/bg33/dg11/dfffffffff9fdg57/df",
  "dg63/bg59/bg148/bffffdfffffdg18/bg56/dfdg305/bg59/bg151/dfffdg11/bfbfffffbfff9g11/bg11",
  "/bg25/dfff9fffffffbg53/bg59/bfffffbg22/bfffffffdfffdffffddfffffb9ffffbg28/dbg28/d9g48/",
  "bffffbffffffbg65/bg267/dfdfffdg11/bfffdfffbg15/bg11/9g37/bg10/bg14/dg11/dfddg11/dg16/b",
  "g11/ddg62/dg11/dg40/dfffdg26/dfdg157/dffffdffffddffffff9g10/dg10/bg37/dfff9g38/dffdfff",
  "ffdfbg15/dg107/bg199/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R09PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R09PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R09PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R09PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R09PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R09PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R09PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R09PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R09PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R09PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R09PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R09PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R09PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R09PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R09PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R09PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R09PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R09PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R09PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R09PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R09PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R09PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R09PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R09PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R09PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R09PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R09PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R09PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R09PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R09PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R09PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R09PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R09PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R09PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R09PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R09PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R09PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R09PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R09PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R09PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R09PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R09PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R09PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R09PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R09PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R09PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R09PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R09PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R09PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R09PosZMask49
private noncomputable def m48 : Nat := (sunMask% ["g3600/"])
private noncomputable def m49 : Nat := certificateQuadGeo6R09PosZMask50
private noncomputable def m50 : Nat := certificateQuadGeo6R09PosZMask51
private noncomputable def m51 : Nat := (sunMask% ["g3600/"])
private noncomputable def m52 : Nat := (sunMask% ["g3600/"])
private noncomputable def m53 : Nat := (sunMask% ["g3600/"])
private noncomputable def m54 : Nat := (sunMask% ["g3600/"])
private noncomputable def m55 : Nat := (sunMask% ["g3600/"])
private noncomputable def m56 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [38260, 35, 261381, 27467, 29829, 75452, 9139, 22465, 82074, 29881, 33573, 40901, 119927,
    119870, 30992, 127075, 158868, 30013, 224032, 75760, 80279, 214854, 258488, 109539, 232518,
    75634, 252536, 75782, 40951, 130031, 49588, 85365, 342, 22726, 89241, 85829, 63641, 242868,
    175633, 155099, 226093, 31145, 86009, 55022, 355, 55089, 206990, 184139, 646, 209118, 312648,
    235939, 120289, 109662, 222198, 155528, 86700, 235731, 252687, 243063, 232153, 257056, 275103,
    120218, 76171, 40429, 224061, 51315, 104492, 111580, 241185, 160921, 260710, 55734, 171000,
    251604, 98590, 28411, 23684, 231377, 184886, 261262, 89137, 55625, 163078, 104550, 153998,
    279016, 51666, 22898, 222219, 249219, 145506, 48398, 10240, 155288, 55579, 51691, 171020,
    35575, 10229, 23906, 38566, 40407, 1349, 80409, 55880, 64515, 236598, 117865, 88918, 170522,
    38483, 56034, 146943, 215652, 164223, 3419, 65362, 185924, 243474, 80395, 51284, 41317, 76443,
    56300, 195322, 92763, 155550, 1916, 272840, 38961, 173437, 13033, 146988, 243336, 145849,
    65447, 34552, 64957, 28254, 11879, 92819, 258556, 137816, 12415, 48567, 275351, 12015, 55687,
    89770, 236201, 28883, 183256, 221965, 93631, 120915, 171191, 65786, 290434, 197951, 28937,
    68485, 186139, 261900, 165010, 295140, 235047, 201627, 78186, 188976, 121081, 43195, 87210,
    87225, 104859, 102440, 121948, 37990, 121530, 81315, 171282, 263341, 231202, 86421, 243190,
    130050, 177266, 156118, 267656, 13194, 13253, 279823, 250503, 237194, 128318, 135207, 235093,
    250524, 99782, 99688, 4546, 78338, 106137, 58827, 83727, 276508, 43845, 32429, 262698, 257628,
    224109, 67901, 132434, 175790, 260931, 154367, 43579, 148102, 253226, 49996, 2978, 177616,
    4044, 144721, 66961, 144402, 131212, 127908, 122482, 166933, 12766, 13738, 53308, 28992,
    134670, 166229, 43223, 102947, 283076, 138425, 15226, 203753, 306181, 135146, 226821, 57213,
    192269, 93004, 306202, 128252, 147386, 77536, 163521, 189090, 122199, 110042, 33982, 87483,
    39479, 14634, 186264, 37726, 90197, 48722, 67846, 171362, 205684, 119209, 306218, 177547,
    51521, 14683, 109960, 263387, 118082, 105503, 156271, 12681, 261307, 165705, 4656, 226928,
    287275, 28621, 128536, 223753, 87625, 290972, 122558, 333550, 30548, 85999, 262729, 198139,
    77862, 52629, 165130, 77897, 24225, 129715, 163670, 232168, 24035, 57190, 181709, 185638,
    25566, 234921, 66088, 57272, 302607, 15434, 175731, 138211, 122989, 90227, 156234, 114646,
    153207, 52134, 87672, 306239, 251165, 136763, 118948, 176706, 36495, 25946, 59108, 293304,
    93460, 105884, 220399, 327299, 340178, 59216, 232438, 146073, 140021, 309888, 233472, 264052,
    364125, 318494, 316900, 178729, 336531, 59353, 189417, 251278, 335677, 331528, 289368, 348378,
    212454, 361732, 145619, 271551, 350145, 313995, 230147, 270473, 82880, 307824, 250892, 304248,
    251360, 310938, 128778, 289061, 44949, 360939, 345506, 44999, 289123, 95346, 193360, 190767,
    228203, 208490, 306538, 153030, 287850, 258153, 302736, 350481, 306588, 38246, 280379, 193556,
    59922, 157622, 262190, 71659, 59968, 143663, 233742, 167850, 306629, 123854, 176005, 347463,
    124003, 276940, 143674, 276948, 351613, 232099, 359630, 274956, 193729, 322430, 145119, 71945,
    7293, 289718, 140769, 60095, 263055, 204782, 182487, 132961, 193977, 18348, 146261, 344145,
    347858, 18400, 292100, 304417, 72597, 60367, 86198, 18615, 319563, 60459, 353500, 190935,
    346084, 350801, 124908, 326128, 88046, 96302, 305526, 337269, 338849, 363277, 335336]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [284475, 146560, 153846, 96422, 325020, 60887, 361403, 96438, 259976, 259996, 131292, 282019,
    79679, 96522, 340894, 19050, 361533, 286978, 306764, 241441, 199093, 201925, 194185, 199156,
    264419, 158503, 158540, 150709, 223143, 335860, 306820, 325732, 306832, 125329, 213059,
    179761, 231295, 8464, 26807, 19431, 168847, 8521, 88056, 322587, 130185, 150820, 302428,
    35458, 260145, 218372, 61564, 317895, 234309, 191045, 97311, 184962, 236984, 297117, 158807,
    236994, 97399, 169360, 205254, 88134, 290149, 277633, 213251, 180204, 306972, 62097, 304672,
    355913, 40624, 62168, 189796, 326921, 355813, 33309, 107983, 20415, 292721, 20419, 126236,
    117235, 342248, 182784, 188111, 250084, 196013, 322670, 361419, 323525, 103883, 326360,
    326429, 321255, 336010, 113423, 97727, 264803, 288601, 255413, 74406, 319794, 194700, 361470,
    310970, 333660, 344680, 255524, 272584, 343608, 269722, 172522, 169537, 118772, 180691,
    260545, 364059, 262953, 307146, 275020, 40147, 266636, 142419, 307174, 255624, 111461, 108918,
    119488, 219134, 108998, 307231, 133428]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 90912, 75396, 9076, 75439, 49465, 63134, 127002, 75516, 40836, 65, 54811, 27502, 89, 257567,
    119825, 129388, 136153, 83120, 22681, 29958, 9286, 63220, 9213, 38284, 30971, 246917, 130263,
    55334, 241999, 83088, 75703, 63387, 30989, 23004, 22788, 38295, 541, 9513, 164302, 50224, 169,
    33628, 314, 250776, 236152, 708, 10486, 31127, 88731, 27600, 22612, 89355, 241051, 80264,
    200170, 203306, 184643, 181380, 55077, 38376, 120169, 31077, 31111, 137192, 23922, 99673,
    55303, 1645, 1597, 164734, 257546, 64585, 173752, 50929, 236688, 1419, 63955, 55840, 23614,
    76260, 219662, 101010, 15164, 252808, 66549, 166137, 86069, 103534, 236739, 241577, 155766,
    56480, 56998, 81377, 3926, 48595, 265326, 174023, 154423, 297565, 293230, 10552, 89398,
    104964, 30149, 24293, 120569, 10174, 219704, 49657, 104374, 40462, 91903, 120406, 242208,
    63988, 37937, 266921, 247044, 55861, 164746, 103465, 252589, 160629, 83772, 3373, 303242,
    226333, 144932, 12290, 207116, 162657, 220033, 144272, 261877, 65392, 170448, 81254, 257584,
    130435, 39275, 200907, 42203, 92201, 252822, 51826, 221569, 105937, 58005, 159227, 283024,
    98866, 32315, 3624, 114532, 113883, 191964, 284593, 177519, 258821, 52038, 154347, 43556,
    122353, 258837, 122396, 58534, 68049, 68659, 220215, 283109, 176632, 39571, 138261, 122506,
    211385, 66393, 253379, 94096, 67520, 115604, 118150, 323275, 181902, 353064, 299680, 347759,
    355093, 354859, 178752, 362628, 228080, 256622, 350190, 131261, 6366, 220674, 17593, 284911,
    71672, 214189, 72541, 18781, 220973, 162255, 201985, 46725, 46778, 258309, 218162, 213088,
    260174, 8753, 305885]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 85308, 129871, 242802, 86273, 75550, 209093, 104139, 109572, 86304, 54784, 22737, 231705,
    231737, 31024, 91577, 82333, 55717, 28034, 89540, 129564, 109728, 10043, 65326, 31867, 56781,
    143188, 155081, 284414, 42434, 248989, 260898, 101809, 161782, 210113, 173669, 272971, 157468,
    307929, 268478, 282124, 19377]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [40272, 37837, 75475, 54784, 50764, 129871, 27472, 109572, 22737, 188601, 63743, 203220, 265293,
    91577, 242940, 10043, 173101, 80310, 82333, 55709, 55717, 28034, 63918, 32174, 215170, 41389,
    181345, 65326, 191616, 166158, 188931, 258880, 231737, 42434, 248989, 42612, 161782, 155992,
    190811]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 40272, 230800, 85308, 153149, 242802, 86273, 75550, 50764, 104139, 75475, 48241, 129871,
    188653, 29840, 232491, 160493, 31024, 80310, 82333, 55717, 1678, 28034, 203220, 89540, 35385,
    56704, 65326, 171236, 77384, 231737, 248989, 223705, 226633, 178867, 85780, 282124, 19377]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [40272, 230800, 85308, 37837, 22364, 153149, 54784, 50764, 75475, 203220, 188653, 27472, 127106,
    109572, 55717, 265293, 34787, 91577, 80310, 82333, 28034, 63918, 215170, 41389, 91791, 173101,
    56704, 171236, 166158, 258880, 248989, 161782, 123022, 210113, 155992, 26267, 178867, 85780,
    273899, 282124, 262083, 19379]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 75396, 75439, 63134, 49465, 37837, 27472, 54811, 75475, 65, 54368, 40836, 127060, 54784,
    127154, 119825, 29958, 126976, 89, 257563, 246917, 119840, 136153, 38284, 169, 33628, 83120,
    63220, 30989, 109572, 38295, 23004, 9513, 249173, 34787, 10486, 242899, 541, 63563, 265293,
    50909, 38376, 9830, 181345, 50764, 85520, 31111, 708, 49543, 64440, 181332, 89355, 38769,
    86716, 120026, 209123, 80264, 203306, 1645, 1597, 203220, 63802, 120169, 173101, 103488,
    82333, 101437, 30149, 63955, 41389, 247044, 103465, 137192, 80310, 63918, 51117, 27868,
    103992, 236688, 120569, 91903, 120406, 164734, 56061, 258521, 160629, 252808, 103534, 143188,
    176405, 81254, 166158, 200907, 56480, 170728, 105286, 4388, 260778, 15346, 143368, 177519,
    25655, 258821, 2913, 258837, 42612, 115325, 48595, 324881, 77147, 104922, 24256, 11045, 80490,
    240887, 103907, 111563, 75830, 76260, 252589, 23139, 31867, 226323, 56781, 144272, 261877,
    297319, 136978, 290833, 188931, 155918, 307525, 340907, 81377, 159430, 13164, 32315, 251072,
    32343, 176575, 3624, 36327, 78322, 181596, 105399, 258793, 284593, 177583, 48587, 122396,
    58534, 177366, 53470, 207288, 23800, 211385, 166634, 253379, 59136, 67520, 289301, 323275,
    293230, 217111, 274587, 238830, 228082, 238868, 59672, 178867, 71672, 29528, 217299, 268478,
    196453, 214189, 85780, 79471, 187351, 72541, 308076, 354434, 258281, 308086, 308124, 130685,
    125086, 234112, 274032, 96529, 96573, 220973, 61340, 312467, 348855, 61474, 19372, 26797,
    326312, 274125, 297101, 47326, 214765, 355406]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [40272, 9076, 9286, 30941, 54567, 214909, 22681, 55077, 22788, 22737, 75516, 235663, 164302,
    242940, 120004, 63743, 129871, 83088, 188601, 200170, 55717, 164746, 10043, 99673, 48246,
    75703, 27600, 50224, 32174, 49657, 55861, 83545, 181380, 11205, 91458, 241999, 39136, 184643,
    64081, 257546, 191616, 155750, 66549, 261849, 121405, 39275, 258880, 252822, 58328, 113883,
    201691, 220215, 283109, 176632, 39571, 353064, 354859, 238971, 248297, 200544, 125011, 254831,
    309295, 262083, 254947, 305885, 362852]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [40274, 50734, 9286, 52934, 40804, 30941, 54567, 63177, 83088, 75512, 22737, 88731, 120004,
    235663, 129871, 82060, 242940, 63743, 164300, 188601, 200170, 484, 206913, 90945, 55717,
    32174, 10043, 99673, 48246, 75703, 98436, 39136, 83545, 279288, 38444, 203867, 261849, 11205,
    309318, 241999, 114341, 100822, 219662, 184643, 191616, 66549, 147914, 57338, 283111, 147699,
    305270, 170953, 118466, 196653, 86520, 238971, 248297, 81918, 309295, 262083, 363576, 239471,
    27060, 362852]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [230800, 40272, 30971, 9076, 22364, 75516, 214909, 88731, 127106, 164302, 90945, 64585, 31127,
    120004, 55717, 164746, 257546, 83088, 75703, 27600, 49657, 55861, 219662, 55305, 221821,
    98437, 55265, 200170, 3217, 100822, 242208, 82365, 91791, 64081, 56704, 261849, 121405, 39275,
    305016, 159227, 98866, 122272, 226437, 248989, 15400, 283109, 176632, 207488, 39571, 122506,
    170953, 354859, 273899, 270978, 356405, 343377, 125011, 282124, 262083, 163055, 19379, 258309,
    305885]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [230800, 40272, 30941, 40804, 22364, 75516, 54567, 119812, 88731, 136894, 235663, 484, 90945,
    75989, 241999, 200883, 49657, 272806, 48246, 31127, 27600, 206913, 39136, 146839, 13051,
    51808, 118466, 34749, 309318, 3217, 114341, 10199, 100822, 63988, 170497, 82365, 91791, 64081,
    305903, 56704, 191616, 101550, 221821, 39275, 197841, 207397, 57338, 14456, 230087, 161704,
    52859, 176632, 170953, 336983, 86520, 238971, 204874, 248297, 343377, 279690, 309295, 262083,
    231913, 305885, 27060, 362852]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [75379, 22297, 75402, 9076, 82038, 75439, 230800, 63134, 49464, 127002, 40836, 85308, 75516,
    75475, 75550, 83120, 22364, 153149, 22428, 50764, 257567, 100625, 63220, 9263, 119825, 30971,
    127106, 22666, 163228, 232491, 113750, 33628, 86769, 89211, 169971, 109556, 279725, 130263,
    31127, 27600, 83088, 113821, 215080, 50929, 98437, 181380, 188653, 146779, 112045, 191590,
    22612, 1645, 1597, 28132, 206089, 64585, 164302, 708, 160493, 203220, 37937, 181345, 257546,
    181332, 10552, 24293, 55861, 103465, 91791, 104572, 35385, 55305, 190022, 86716, 257584,
    171236, 176575, 3624, 51656, 80310, 120625, 3221, 1678, 234847, 103984, 63955, 134934, 63988,
    91842, 82368, 160629, 83772, 226333, 12290, 173752, 166116, 166137, 65392, 170448, 286890,
    134228, 197841, 30452, 81377, 155105, 31981, 43366, 232995, 192318, 13425, 248989, 203800,
    24644, 303802, 48363, 155248, 136966, 104964, 40462, 242208, 55840, 202453, 76116, 164746,
    23614, 127462, 76260, 252589, 23139, 120169, 56704, 15164, 172859, 28919, 144932, 12318,
    303264, 86069, 81254, 163473, 290641, 197826, 130435, 200907, 185545, 258910, 130322, 24453,
    53135, 129985, 172893, 165462, 173498, 56578, 82636, 220114, 175707, 77428, 87444, 276323,
    12433, 252761, 51278, 11993, 57995, 147510, 25465, 283024, 98866, 144923, 51496, 115220,
    52583, 114532, 110106, 122272, 267495, 226437, 15400, 303766, 68107, 283109, 39559, 176632,
    13648, 123022, 122515, 4206, 66393, 4258, 115604, 26267, 344943, 228058, 299694, 17360,
    354859, 271489, 178752, 283206, 256622, 208382, 157417, 178867, 85780, 60206, 200497, 273899,
    270978, 96305, 338875, 125011, 350899, 125086, 269120, 262083, 275540, 73106, 163055, 19379,
    46725, 315833, 258309, 285019, 169199, 37817, 281197, 282460, 201142, 310380, 314967, 205464,
    326433, 250908, 108369, 255674]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [3, 16, 90916, 65, 54811, 104139, 241051, 158918, 90954, 48241, 136153, 129871, 54560, 50224,
    89, 169, 9513, 541, 143103, 54822, 28034, 104374, 66549, 222045, 42203, 24020, 221569, 226633,
    78761, 253379, 67520, 214189, 81863, 179798]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [3, 169, 27472, 75703, 23004, 89, 119812, 30989, 146816, 54811, 104139, 65, 126976, 27502,
    246917, 120004, 10486, 136153, 9513, 541, 164734, 89355, 222045, 221569, 260778, 29840,
    200170, 240887, 120569, 91903, 82365, 127740, 166158, 105286, 251072, 15346, 253379, 67520,
    214189, 349707]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [90916, 37199, 52751, 63119, 104139, 29840, 127049, 272455, 146816, 158918, 127368, 75816,
    241051, 65, 54822, 54912, 54560, 563, 55918, 104292, 203532, 200170, 23591, 41364, 127779,
    86411, 27488, 28034, 27868, 30128, 86844, 127740, 98562, 287110, 222045, 35953, 250809,
    184192, 102640, 177287, 138112, 78761, 253379, 173309, 173669, 214219, 126595]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [37199, 169, 27472, 111058, 89, 40804, 119812, 29840, 127049, 158918, 246917, 126976, 54822,
    146816, 75816, 240895, 203532, 83166, 563, 55265, 200170, 86844, 1096, 27488, 136153, 24256,
    51296, 266921, 100864, 35665, 127740, 98562, 56836, 162747, 159412, 221569, 215334, 121549,
    262320, 159430, 202662, 207488, 78761, 66416, 173669, 273961, 292782, 269633, 196530]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 75379, 82038, 230800, 63134, 49465, 54369, 75516, 40836, 89, 27472, 75475, 40804, 22364,
    246917, 136153, 169, 126976, 119812, 257563, 127106, 249173, 75989, 55265, 63220, 27600,
    75955, 206913, 90945, 9513, 484, 22613, 30989, 50764, 31127, 34749, 230885, 146816, 34325,
    181345, 181332, 98437, 10344, 190022, 113750, 80264, 83166, 91791, 181312, 55305, 120625,
    3221, 203220, 49895, 64637, 38182, 63885, 234847, 103907, 103992, 91903, 63988, 64081, 120169,
    98562, 164918, 104922, 155248, 80310, 240887, 101437, 10847, 1096, 23614, 81180, 56781,
    128071, 12290, 12318, 197914, 121423, 147147, 197841, 51808, 155918, 105961, 159430, 260778,
    242359, 68515, 232875, 176632, 207488, 129542, 24741, 78605, 24256, 120569, 100822, 134934,
    242208, 55840, 82365, 247044, 56061, 56704, 127740, 191630, 137369, 92751, 303264, 247349,
    176405, 78158, 221821, 121405, 215496, 39275, 36198, 258910, 221569, 200344, 305016, 340907,
    253175, 176542, 98866, 13319, 98912, 251072, 4388, 138510, 153339, 122272, 248989, 176959,
    15400, 203800, 105399, 290663, 129651, 48823, 253292, 42820, 66393, 185416, 165938, 202748,
    67520, 303872, 289301, 170953, 181902, 157331, 233514, 299694, 348354, 17360, 249769, 256622,
    178867, 238930, 209621, 287988, 204675, 17972, 248019, 85780, 233830, 202893, 308076, 194093,
    338835, 273899, 234050, 236039, 262069, 125011, 128955, 60984, 349707, 46717, 262083, 163055,
    19379, 161204, 326292, 330339, 231913, 281028, 237825, 305885, 169280, 158829]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [75396, 75439, 9076, 37837, 54811, 30971, 611, 232491, 83120, 119825, 188653, 89211, 23004,
    1645, 181380, 64440, 64585, 164302, 708, 34780, 35665, 257546, 206089, 34787, 541, 1597,
    91010, 164734, 89355, 10486, 86716, 286890, 171236, 3624, 153149, 11045, 41389, 23139, 49618,
    15164, 166137, 144272, 81254, 51218, 188781, 188931, 147508, 81377, 105286, 15346, 43366,
    36327, 181596, 143368, 283109, 123022, 191991, 253379, 59672, 214189, 270978, 125086, 275540,
    125450, 258309]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [37199, 75396, 75439, 37837, 85303, 86771, 54567, 203524, 34787, 708, 1645, 209123, 119825,
    23004, 537, 64440, 272806, 86716, 119840, 33628, 34780, 164659, 41389, 86836, 164734, 89355,
    206089, 143368, 118466, 11045, 91010, 55981, 27868, 114341, 28431, 10199, 75830, 104539,
    170376, 23139, 305903, 161098, 144272, 251769, 103580, 105286, 147914, 3624, 36327, 181596,
    17489, 95279, 59672, 307238, 204874, 308086, 125086, 256992, 97126]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [37199, 75402, 37837, 30971, 9076, 30941, 232491, 203524, 453, 75550, 89211, 188653, 181380,
    64585, 164302, 708, 54355, 257546, 206089, 119825, 34797, 82350, 86836, 170376, 35665, 86716,
    172877, 3624, 143229, 153149, 1678, 76116, 63853, 49618, 224866, 170448, 286890, 147508,
    25465, 135182, 105286, 43366, 42761, 123402, 95113, 178752, 184051, 270978, 96305, 273961,
    364006, 338875, 350899, 125086, 269120]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [37199, 37837, 85303, 30971, 209078, 203532, 232491, 453, 30941, 75550, 86771, 181380, 188653,
    272806, 667, 54355, 23004, 164302, 127263, 35665, 98421, 48246, 34780, 55026, 34797, 86836,
    164734, 172877, 198115, 153149, 1552, 114341, 82350, 104539, 76116, 170376, 63853, 49618,
    144272, 56818, 121039, 25465, 103580, 135182, 36327, 143368, 201336, 147945, 339096, 58792,
    291532, 228073, 59672, 228119, 45077, 343188, 174470, 307238, 270978, 273961, 338875, 269120,
    97126]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [3, 27467, 27472, 49465, 126976, 89, 75494, 158858, 163200, 164249, 75512, 127062, 40804,
    246899, 40836, 85303, 63214, 54567, 203532, 27923, 246917, 249173, 169, 119927, 136894, 50215,
    258488, 232004, 235663, 48246, 34780, 34787, 53925, 75989, 89241, 80256, 86771, 397, 31077,
    33742, 91511, 88731, 256850, 270115, 30989, 34808, 9923, 49543, 90945, 579, 30992, 197582,
    183246, 131586, 275279, 241999, 163285, 206913, 83229, 185080, 55212, 55133, 654, 38498,
    41101, 134582, 104922, 28131, 1255, 160537, 240887, 1583, 164659, 41389, 185138, 1088, 247046,
    55870, 828, 83363, 86890, 234895, 213710, 33683, 134206, 219538, 10344, 980, 144743, 111138,
    35369, 91063, 64081, 55571, 41334, 272806, 155528, 222179, 51315, 164734, 104546, 56061,
    201546, 31483, 33696, 24256, 155248, 1373, 103907, 55784, 28411, 76785, 111580, 88941, 10078,
    203220, 55734, 120569, 114341, 120406, 56034, 38605, 10486, 34457, 31796, 11045, 30149,
    236598, 23610, 315111, 156086, 11543, 147468, 303404, 77228, 219730, 77233, 111164, 89729,
    184657, 25106, 154242, 77992, 102804, 77287, 232676, 65726, 276282, 66504, 236201, 252987,
    128060, 146971, 144272, 252708, 102627, 102883, 162683, 121362, 163473, 226375, 202483, 65942,
    286853, 56480, 232168, 130332, 22908, 100914, 10847, 81079, 213713, 89937, 184638, 251114,
    82542, 1734, 176376, 184157, 103891, 2291, 160629, 53308, 166712, 261295, 152752, 82407,
    290833, 13033, 146988, 241579, 261871, 3532, 235047, 147182, 65984, 170728, 155918, 10199,
    24310, 34338, 191630, 120761, 29014, 215496, 279748, 152916, 36198, 138386, 138425, 25480,
    122039, 128242, 13374, 128357, 4563, 15434, 175731, 32431, 90227, 25644, 220185, 279773,
    159566, 147646, 49996, 263406, 28605, 207488, 177034, 265416, 220266, 128568, 24127, 278602,
    42867, 177421, 33805, 230723, 67255, 92444, 323392, 190357, 68822, 114942, 166582, 189966,
    159617, 15012, 206413, 224464, 289301, 128675, 324881, 247234, 200344, 147816, 25513, 181709,
    103580, 39008, 39389, 290862, 147867, 32315, 248972, 237315, 33982, 251072, 147914, 57338,
    223676, 36327, 128316, 143368, 209299, 261491, 226429, 247599, 83727, 48722, 101744, 258785,
    257628, 224109, 93874, 52038, 106275, 175790, 166856, 260941, 263387, 48581, 122374, 12681,
    135283, 29188, 159265, 133761, 207288, 128536, 224383, 14834, 53224, 48870, 24741, 152234,
    303637, 211942, 42882, 220332, 186072, 122646, 122705, 192062, 172903, 173986, 12856, 87672,
    3113, 78772, 201422, 32124, 185416, 177487, 129705, 224899, 29417, 347643, 176735, 210158,
    118466, 32157, 203732, 252365, 39365, 222366, 189085, 87483, 153339, 237194, 138527, 3713,
    36061, 36376, 260847, 25655, 58465, 119207, 115273, 177547, 159550, 109960, 53169, 3907, 4642,
    78481, 219842, 25746, 262718, 3076, 339818, 203448, 29287, 93284, 225925, 183670, 173939,
    266767, 43678, 320263, 138787, 81557, 66393, 106774, 176710, 84408, 155992, 173675, 216142,
    307567, 148324, 192387, 106883, 68983, 327522, 161109, 115648, 253535, 257946, 320578, 285335,
    110428, 257668, 94389, 320619, 338119, 139208, 184730, 156883, 262602, 340476, 274918, 323557,
    253590, 285425, 309645, 237206, 260974, 161956, 118514, 313852, 330390, 339166, 323447, 15876,
    308921, 330406, 110481, 189288, 312052, 320689, 358120, 244257, 49767, 300708, 253673, 88784,
    261004, 148662, 353018, 53566, 263681, 116270, 90605, 221906, 356633, 279672, 307749, 306394,
    309784, 347211, 330369, 162008, 227441, 208049, 174196, 204284, 116577, 154664]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [203483, 331855, 330965, 244454, 263872, 167435, 291367, 193064, 275411, 356350, 287681, 273343,
    116816, 193149, 107599, 178430, 174285, 70444, 167636, 273344, 211568, 263982, 16862, 16888,
    225271, 116871, 330284, 313426, 193194, 154721, 276291, 361824, 227924, 356356, 259334,
    315459, 44746, 278186, 139955, 163822, 309870, 113296, 5958, 117032, 319224, 94926, 149576,
    123390, 353064, 345042, 361655, 285719, 303430, 86118, 129777, 285733, 274587, 348391, 336983,
    59672, 196396, 213913, 208443, 135459, 238930, 6366, 95397, 268292, 87943, 359250, 330599,
    211219, 257510, 258037, 6581, 220674, 268392, 323298, 258143, 284910, 212549, 334840, 309096,
    305397, 307944, 308758, 309131, 287910, 274956, 204643, 146226, 254435, 305466, 145122,
    131483, 271801, 345196, 172168, 221707, 278998, 336421, 288127, 305475, 266508, 196329,
    193907, 145661, 270054, 362346, 273814, 277049, 79383, 273833, 84853, 79399, 313480, 124359,
    322519, 18348, 344818, 30700, 251647, 217838, 206866, 7821, 268743, 202893, 304417, 338257,
    136338, 250998, 96058, 305507, 264324, 60459, 262506, 155157, 179348, 96274, 305526, 261133,
    249955, 128955, 297063, 274032, 315039, 349667, 231856, 19089, 33055, 323873, 277257, 305580,
    168595, 168631, 61428, 309295, 231574, 282636, 160380, 213044, 158552, 277351, 343444, 257811,
    46717, 225880, 262083, 351230, 26797, 260108, 213087, 168891, 46884, 280904, 293241, 305637,
    125473, 292318, 282275, 350289, 294567, 292395, 286266, 321111, 274135, 248377, 125614,
    125619, 310312, 278931, 133080, 347106, 34702, 245879, 296023, 285066, 292493, 286359, 187769,
    297101, 281019, 97126, 255158, 97280, 237825, 33206, 8902, 47326, 158807, 194465, 348925,
    292648, 187898]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [43, 29829, 235618, 54784, 30941, 75396, 75452, 9139, 37837, 27593, 75475, 40901, 83088, 29958,
    63220, 33628, 63278, 34202, 119840, 214699, 33573, 252536, 22624, 83134, 50764, 50736, 158868,
    85829, 23004, 109572, 99536, 127154, 342, 82060, 164328, 52934, 38295, 85520, 281754, 236169,
    136153, 98436, 9513, 134128, 537, 38376, 134858, 86009, 214951, 89137, 9830, 146662, 120026,
    63885, 76453, 309318, 83306, 251604, 250458, 146795, 226097, 173101, 265293, 86304, 484,
    136922, 209123, 64556, 181332, 103488, 51666, 23352, 30061, 120289, 89355, 258521, 279016,
    129482, 181345, 275106, 92214, 252687, 80310, 64490, 89561, 63994, 170376, 33678, 219530,
    219676, 34311, 133971, 81254, 160921, 260710, 38483, 39136, 171000, 170497, 153998, 279288,
    160607, 104633, 3348, 1856, 1916, 83665, 57272, 159445, 316781, 86334, 38566, 40407, 101437,
    27868, 103992, 10174, 75830, 91903, 164683, 88918, 134934, 102529, 176436, 28859, 143188,
    164918, 203867, 28937, 11205, 103537, 78184, 24453, 251769, 159430, 92294, 258821, 147699,
    77612, 80409, 91010, 51117, 83731, 10240, 159009, 111563, 249219, 241185, 11114, 23680, 23906,
    31461, 114192, 226227, 159159, 261833, 152739, 12171, 56781, 131915, 2510, 1968, 272840,
    38965, 221569, 164032, 226821, 80719, 249299, 13194, 234921, 198215, 152077, 163521, 210176,
    176886, 279823, 4388, 176575, 260778, 14456, 14471, 36349, 181596, 14634, 105399, 58400,
    232739, 138211, 144540, 284593, 121669, 42588, 258837, 42612, 148102, 156271, 115325, 48595,
    290663, 144721, 66961, 38068, 23800, 147666, 253350, 340119, 166933, 122570, 77862, 99064,
    170953, 25046, 329765, 356264, 338107, 309186, 313816, 305062, 339853, 198464, 244311, 70240,
    16530, 217047, 35099, 308716, 238830, 17489, 358011, 95279, 178867, 86520, 193360, 26334,
    360996, 71672, 287988, 315618, 206953, 196453, 295704, 310588, 79471, 212813, 187351, 179254,
    321036, 258281, 33015, 140919, 359557, 124908, 363034, 335336, 248297, 179599, 234112, 345638,
    96529, 312467, 221009, 19372, 312494, 260080, 239471, 275074, 321124, 296059, 297117, 205254]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [65, 54811, 29847, 22655, 91413, 38284, 54368, 31111, 63177, 119825, 76108, 103794, 232518,
    129871, 23139, 91458, 55022, 109539, 50909, 242940, 1645, 10043, 28069, 240177, 119583, 64140,
    275103, 64440, 131699, 63641, 200883, 236688, 1419, 63802, 104324, 85580, 252789, 221965,
    36190, 120818, 297319, 203306, 112246, 32174, 232153, 76260, 37628, 219662, 262530, 170522,
    184643, 86716, 89498, 137674, 147226, 54074, 137465, 65362, 225774, 265391, 32343, 57438,
    85669, 226928, 2978, 287275, 191732, 263486, 12769, 122554, 305270, 330861, 249590, 330911,
    107173, 16496, 32765, 26317, 259891, 308086, 46351]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [80344, 37269, 29847, 117, 22655, 54368, 200155, 103794, 63177, 119873, 119812, 119825, 232504,
    129871, 91413, 35297, 127186, 224310, 131699, 242940, 28069, 32198, 42079, 251513, 34749,
    127263, 10256, 1419, 87095, 63802, 240177, 184647, 161092, 131799, 120818, 252918, 43845,
    114764, 68812, 232082, 112246, 32174, 56031, 37628, 89416, 65027, 159406, 243122, 137674,
    100995, 131891, 65362, 36190, 42213, 267435, 276345, 185650, 105323, 88713, 57438, 85669,
    191964, 13554, 101798, 14701, 114678, 263486, 253379, 305270, 330861, 340761, 251858, 249673,
    359385, 18574, 259891, 46351, 317085, 213113]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [230800, 75379, 22364, 54811, 119812, 40951, 232518, 214854, 23139, 129871, 119825, 55022,
    127263, 137192, 242868, 109539, 63641, 42213, 3217, 1419, 163078, 119583, 64126, 275103,
    64440, 80842, 65731, 297319, 159114, 283076, 192207, 34749, 49895, 28431, 232153, 63802,
    170522, 104324, 76171, 266038, 54074, 221965, 131799, 65362, 295140, 197841, 93665, 112664,
    3624, 226928, 287275, 12766, 122554, 139190, 32765, 238971, 347463, 71945, 303251, 234050,
    204874, 308086]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [230800, 75379, 91413, 31055, 29847, 37269, 119812, 75696, 232082, 225903, 667, 200155, 49895,
    42213, 129871, 127186, 32198, 251513, 103376, 34749, 127263, 224310, 240177, 119583, 145700,
    64126, 275103, 89498, 42079, 267435, 185650, 252918, 114764, 56031, 262530, 243122, 137674,
    100995, 65362, 36190, 197951, 295140, 89671, 112664, 43355, 357034, 226928, 192207, 114678,
    263486, 40546, 303872, 276465, 340761, 251858, 359385, 238971, 234050, 259891, 204874, 317085]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 30941, 37269, 29847, 37837, 27593, 117, 80344, 30944, 40789, 232082, 119812, 63278, 158868,
    119840, 100722, 34202, 119873, 258502, 83134, 31055, 136153, 22624, 23004, 75696, 34749,
    50736, 88426, 109572, 50764, 200155, 261600, 82060, 127152, 34832, 127186, 98436, 119825,
    113820, 9513, 537, 262254, 22613, 99572, 196601, 258521, 235645, 211008, 127263, 175633,
    27982, 91413, 55027, 134858, 9830, 104539, 37628, 209123, 159001, 89137, 164300, 524, 158946,
    146662, 667, 89416, 309318, 120026, 215099, 76453, 145700, 64556, 181312, 265293, 251513,
    83306, 224310, 63885, 251604, 55607, 134156, 1061, 30061, 89704, 181345, 130387, 103376,
    38566, 51666, 171000, 10240, 54059, 84070, 240177, 155481, 33678, 32198, 111986, 279288,
    77937, 83731, 10256, 64490, 23249, 219530, 86850, 209817, 100881, 34311, 64885, 86334, 24286,
    104975, 27868, 37937, 170497, 11114, 86936, 31461, 196192, 206425, 42079, 3348, 127631,
    143188, 81254, 267435, 219813, 80310, 1552, 112246, 101437, 91010, 51117, 55959, 75830,
    164683, 120621, 136922, 134934, 55841, 102529, 56031, 170376, 262530, 219676, 226227, 159406,
    243130, 65199, 206732, 159093, 185475, 100995, 54074, 222350, 131799, 232412, 249462, 127765,
    131909, 127645, 303264, 247104, 1856, 155750, 65362, 1901, 42137, 272840, 65821, 155197,
    134966, 103537, 85944, 295140, 163494, 78184, 121605, 89671, 267538, 15283, 271175, 122167,
    185650, 316781, 210176, 176575, 14564, 243794, 34571, 36363, 105399, 132435, 258837, 114764,
    68812, 40407, 159009, 249219, 241185, 55675, 65027, 312993, 159159, 131891, 38796, 100381,
    102608, 236858, 185508, 343851, 215317, 120653, 120669, 36190, 131841, 2017, 170678, 56835,
    134186, 133714, 243470, 236870, 188960, 272976, 87421, 121086, 251769, 251672, 100034, 58018,
    276345, 80719, 249299, 92294, 247548, 105225, 185981, 276219, 152077, 163521, 32334, 252918,
    247552, 176886, 43355, 14456, 98941, 216146, 36349, 181596, 80735, 147945, 176959, 57347,
    88713, 58400, 144540, 57438, 249487, 121669, 51526, 166339, 58964, 42612, 57492, 68642, 58534,
    134281, 220227, 192207, 114678, 144721, 38068, 23800, 4124, 90296, 105610, 266116, 253350,
    263486, 147699, 144564, 77612, 216083, 43872, 251165, 77825, 48928, 30574, 329765, 297821,
    214448, 107139, 285508, 16087, 259092, 116354, 317540, 359385, 107408, 279145, 265833, 157146,
    328823, 44752, 340178, 247890, 123413, 251282, 357377, 313954, 135448, 251358, 358011, 95279,
    128792, 242433, 262444, 306025, 317128, 360996, 209669, 259557, 314064, 128883, 295704,
    262458, 168450, 179191, 262464, 326776, 187351, 214265, 179225, 314992, 245353, 179254,
    258281, 33015, 140919, 289870, 234050, 259891, 270985, 204874, 248297, 7963, 234112, 230319,
    245661, 351778, 355788, 277295, 339502, 213034, 19364, 312494, 125439, 239471, 317085, 288290,
    213113, 8816, 331767, 281084, 355387, 79912]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [75396, 29829, 9139, 75452, 235618, 75475, 52934, 83161, 54937, 29958, 478, 63177, 63220,
    103794, 214699, 82087, 252536, 85835, 85520, 33573, 232504, 242802, 129482, 230854, 85428,
    31265, 31448, 27575, 99536, 23352, 250458, 91759, 279016, 275106, 1968, 138656, 226642, 38295,
    236169, 91907, 87095, 23403, 261833, 161092, 56781, 164918, 120818, 28937, 121404, 53109,
    57272, 163594, 131414, 13554, 41797, 101798, 14701, 147434, 330861, 186311, 116285, 249673,
    287974, 217458, 363034, 335336, 46351, 201371, 130715, 321124]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [75379, 29829, 82018, 52744, 40292, 40956, 83161, 75475, 63177, 160461, 103794, 54937, 63220,
    478, 127003, 27628, 31265, 232504, 226073, 99536, 29958, 54368, 230854, 85428, 31246, 214951,
    242879, 30179, 64034, 31448, 38483, 1035, 23352, 91907, 76370, 250458, 120383, 332936, 183070,
    120814, 131414, 226642, 242810, 145488, 1678, 202554, 144863, 87095, 28767, 266045, 166047,
    185490, 56781, 249077, 131921, 2041, 121404, 53109, 135021, 203764, 251616, 248986, 313048,
    198115, 186311, 69519, 249673, 298060, 291620, 359339, 7211, 354411, 305818, 81900, 130715]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [75379, 230800, 29829, 235618, 40901, 9139, 52934, 52744, 201535, 75475, 214699, 127003, 33573,
    53974, 134128, 31265, 63220, 129482, 839, 38483, 49895, 30179, 76116, 64126, 196252, 185924,
    203764, 222441, 160921, 1678, 103984, 23707, 83554, 89608, 12071, 332936, 261833, 131921,
    135021, 93004, 58100, 57272, 163594, 260778, 112664, 114717, 147434, 276465, 330860, 305062,
    100114, 178867, 238956, 287974, 363034, 321124]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [75379, 82018, 9139, 52744, 40292, 40956, 83161, 160461, 129949, 27628, 50902, 31265, 127003,
    53974, 48318, 31448, 1035, 64126, 230854, 30179, 53330, 76116, 117878, 120184, 203623, 31351,
    166047, 183070, 120814, 243327, 131414, 226642, 242810, 1678, 219630, 127986, 247070, 202554,
    89608, 266045, 207215, 56781, 144484, 249077, 131921, 2041, 121404, 53109, 138042, 135021,
    58100, 57315, 260778, 3631, 195448, 251616, 210202, 68149, 198115, 186311, 237660, 298060,
    364103, 238956, 71867, 7211, 354411, 362226, 305818, 342567, 338907]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [75379, 230800, 30941, 22364, 75475, 9139, 37837, 82074, 40901, 63220, 214699, 22704, 119812,
    201535, 50736, 34749, 50764, 23004, 225680, 31418, 136153, 9513, 98437, 22726, 63861, 22613,
    262254, 453, 127263, 275222, 484, 63641, 346207, 153106, 99572, 225903, 667, 88667, 111986,
    164556, 120289, 91561, 98606, 120287, 181312, 82500, 172824, 175633, 104539, 170376, 209123,
    120225, 120026, 184878, 83554, 275103, 181345, 160921, 219630, 127986, 99706, 134934, 2156,
    120218, 190022, 102381, 63885, 23240, 202453, 176349, 279016, 120340, 263242, 181332, 184910,
    247105, 86334, 38566, 40407, 80409, 251606, 49895, 55625, 91903, 163078, 30061, 64126, 31461,
    51214, 56781, 221821, 185924, 80310, 260710, 3221, 101437, 27868, 171000, 28431, 241199,
    102529, 196252, 65093, 118916, 287260, 43109, 159095, 1787, 237284, 137369, 1916, 197914,
    81254, 3445, 50669, 197841, 302585, 236868, 4388, 106689, 98590, 249219, 171020, 64637, 23684,
    63853, 23906, 185862, 311025, 12071, 118020, 42079, 98821, 128071, 164918, 272840, 290434,
    197951, 133714, 295140, 260754, 24453, 221569, 251769, 121605, 89671, 67650, 247507, 13342,
    316781, 357034, 226914, 105399, 226928, 129651, 222063, 341682, 13836, 14908, 123173, 24802,
    287350, 132555, 156502, 251157, 57598, 198115, 103984, 100822, 82365, 89921, 42024, 312658,
    328360, 185508, 303264, 2010, 65447, 51248, 251672, 340907, 164032, 15283, 13194, 138474,
    286879, 40509, 58100, 57272, 163521, 192164, 260778, 138502, 242359, 112664, 43355, 98941,
    36349, 195448, 147945, 32357, 78338, 58792, 36046, 290663, 42680, 192207, 161325, 274884,
    4066, 131212, 25765, 48845, 147434, 87625, 155970, 198049, 221489, 89036, 51622, 29302,
    171637, 134677, 42937, 122690, 191776, 87353, 271224, 166604, 333550, 133808, 236790, 36495,
    102549, 49754, 262729, 314882, 243851, 43767, 85723, 202748, 67520, 303872, 170953, 276465,
    307601, 139190, 223797, 241073, 313816, 305062, 207705, 267022, 107139, 43975, 202795, 116564,
    70371, 178433, 341134, 171942, 291464, 322273, 217047, 247890, 186802, 266467, 128748, 304240,
    178867, 302682, 238956, 45077, 311172, 238971, 363782, 157663, 287988, 71945, 150042, 285857,
    193860, 84827, 295704, 233830, 305941, 140820, 18400, 212813, 308076, 286001, 258281, 273899,
    268895, 234050, 124908, 236039, 204874, 273961, 284475, 311250, 359161, 267165, 278309,
    330844, 335899, 292433, 353960, 29614, 305871, 286394, 230416, 275074, 231913, 8816, 310681,
    297117, 158829]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [38260, 35, 29829, 75396, 37269, 22465, 29881, 75452, 54369, 242868, 63278, 85829, 164341,
    119840, 113750, 214854, 83166, 40951, 109539, 158868, 537, 235939, 127186, 55022, 146816,
    51666, 38483, 1597, 55981, 39136, 1419, 170497, 129482, 76171, 133971, 305903, 221965, 120915,
    86394, 1856, 207397, 342, 91010, 75830, 51063, 103465, 279288, 34311, 56704, 92763, 1968,
    159430, 192269, 222307, 92294, 147386, 176575, 14456, 181596, 287275, 52859, 66961, 23800,
    253350, 122558, 306239, 17489, 307824, 95279, 86520, 45720, 124642, 33015, 124772, 153846,
    259996, 125086, 282019, 306832, 125329, 321124]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35, 29829, 37269, 40268, 27593, 22624, 83088, 119840, 251513, 91413, 75696, 31055, 232082,
    34202, 76453, 82060, 281754, 63278, 214951, 75965, 237279, 146662, 215103, 145700, 158868,
    127152, 127186, 158946, 224310, 54059, 84070, 33573, 30179, 86936, 159001, 34311, 172877,
    127003, 160906, 159316, 83306, 51666, 1678, 1061, 55841, 33678, 129482, 1856, 99989, 65821,
    219813, 80950, 203764, 247552, 114764, 164300, 159009, 75830, 37937, 170497, 55675, 76116,
    11114, 164737, 279288, 176436, 64826, 89608, 243122, 89498, 257345, 261833, 100995, 54074,
    3348, 1901, 1968, 2017, 283076, 249299, 93004, 92294, 112579, 105225, 185650, 176575, 100404,
    222441, 181596, 80735, 112466, 34571, 57347, 114678, 105610, 253350, 340119, 81463, 66282,
    48928, 30574, 135361, 329765, 340761, 186311, 285508, 110597, 113287, 364103, 358011, 95279,
    196643, 33015, 259996, 179599, 230319, 303045]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [38260, 52524, 40268, 22465, 75452, 82038, 209078, 214879, 54369, 127106, 232491, 164399,
    214854, 164341, 113750, 153149, 31127, 120058, 146816, 40878, 143018, 158868, 155099, 235939,
    109539, 22603, 10938, 222252, 98421, 40951, 342, 86836, 55022, 55026, 1552, 1678, 134152,
    120621, 129482, 76171, 221965, 120915, 196220, 1968, 120672, 172877, 137542, 80735, 14514,
    136199, 51063, 56004, 76116, 91791, 64417, 81180, 56704, 92761, 78119, 2017, 284575, 159430,
    192269, 135182, 222307, 147386, 181596, 266100, 15400, 122415, 287275, 213808, 156377, 156386,
    238311, 115530, 100011, 160140, 331528, 228073, 307824, 209602, 160878, 343188, 307238,
    189634, 334989, 338849, 259996, 230305, 19379, 232473, 197486, 316863, 246027]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [88354, 37269, 22624, 209078, 214879, 37298, 119840, 27660, 40268, 54369, 83166, 251513, 27960,
    76453, 275260, 120058, 890, 34202, 75696, 48283, 31055, 113750, 158946, 48376, 91687, 48318,
    9913, 55675, 75977, 146816, 145700, 252786, 524, 160906, 48363, 1678, 89540, 30179, 117886,
    33678, 111510, 243045, 197720, 138368, 54074, 120915, 127186, 159316, 83306, 224310, 1552,
    1061, 170497, 76116, 164737, 312993, 89498, 163455, 251711, 55026, 136199, 159009, 56004,
    91842, 11114, 720, 279288, 176436, 89608, 100995, 236624, 232412, 99989, 92761, 241630,
    106022, 202598, 147842, 112579, 164052, 247552, 80735, 235133, 57347, 114678, 213809, 111332,
    232187, 105610, 147699, 66282, 111620, 173626, 66353, 100072, 135361, 4308, 251211, 236927,
    285508, 16507, 110673, 341739, 167660, 345960, 99837, 198778, 364103, 209602, 270604, 343188,
    172036, 45720]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [75379, 230800, 30941, 37269, 129949, 40789, 9139, 82074, 232082, 127003, 214879, 119812, 22624,
    22704, 50736, 119840, 31055, 91413, 50764, 63278, 127152, 113791, 34749, 75696, 235645, 88426,
    200155, 48283, 113820, 53974, 453, 127186, 153106, 275222, 117783, 48318, 275260, 211008,
    127263, 251513, 158946, 164300, 33842, 524, 225903, 33615, 209123, 22613, 667, 99572, 30179,
    76453, 196601, 160906, 1061, 48376, 145700, 91872, 102381, 39136, 1177, 215103, 33678, 76077,
    120358, 203623, 240808, 120225, 83306, 55983, 251604, 76116, 155481, 111986, 185168, 279288,
    237909, 224310, 38566, 170376, 184878, 890, 111510, 720, 91815, 196192, 80409, 1552, 1678,
    159009, 55625, 247070, 170497, 11114, 117878, 86936, 176351, 64126, 303360, 120340, 34311,
    65199, 118020, 92761, 24453, 159316, 86334, 63885, 51666, 49895, 28431, 241185, 134156,
    219630, 127986, 64637, 202554, 55841, 30061, 23707, 243045, 275333, 159095, 54074, 56781,
    236624, 1901, 272840, 65821, 287118, 155197, 161628, 302585, 219813, 163494, 121086, 77937,
    91010, 51117, 27868, 98590, 23050, 23249, 76416, 37937, 56031, 55675, 243122, 312993, 206425,
    42079, 100995, 38796, 170609, 236858, 303264, 131841, 2017, 170676, 197951, 92186, 2656,
    295140, 58011, 89671, 135021, 247196, 15283, 202598, 163521, 192164, 80735, 32383, 105399,
    105610, 198049, 38085, 13836, 24802, 114854, 156502, 100072, 41992, 135361, 136199, 100801,
    100822, 84070, 10986, 82361, 23684, 164737, 176436, 89608, 159406, 12071, 3348, 137357,
    232412, 2510, 43123, 251726, 236738, 247379, 38965, 103560, 77392, 236870, 260754, 251769,
    251672, 90112, 189062, 58073, 147842, 92294, 302607, 185981, 185650, 3585, 252918, 247552,
    176886, 176575, 260778, 147935, 112664, 43355, 66115, 98941, 3638, 222441, 195448, 251616,
    243794, 58792, 57347, 134281, 192207, 114678, 224217, 161795, 213809, 131212, 278728, 24708,
    106515, 52077, 266116, 147699, 66282, 77647, 132501, 221489, 275311, 156386, 106578, 222049,
    14908, 307517, 43653, 138751, 32531, 29314, 42937, 287358, 173626, 201405, 156482, 271224,
    93361, 66353, 115459, 166604, 78761, 110340, 43001, 29394, 77825, 57598, 198115, 203713, 4308,
    276465, 329765, 251858, 235164, 207705, 186311, 308681, 100114, 214448, 107127, 350020,
    273084, 107139, 99137, 341702, 360379, 285508, 249710, 352474, 16507, 237660, 182099, 91215,
    209512, 94643, 341739, 167660, 298060, 167743, 244577, 70630, 340178, 320209, 289337, 336267,
    268124, 135448, 364103, 302682, 238956, 71427, 251381, 242433, 88627, 362226, 285857, 193860,
    228544, 204731, 220890, 302885, 245304, 179225, 201845, 245353, 286001, 200497, 179254, 60367,
    245408, 305818, 33015, 140919, 359539, 179299, 305839, 233920, 234050, 124908, 236039, 269019,
    270985, 204874, 330328, 273961, 153847, 350237, 236967, 234112, 338907, 18936, 230319, 125439,
    303045, 293468, 360459, 339945, 49186, 275599, 218249, 189706, 353960, 29614, 305871, 267183,
    8816, 33154, 97240, 49275]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35, 30944, 75550, 40901, 75475, 27593, 52934, 83088, 201535, 82060, 34202, 23004, 9513, 63220,
    231181, 37837, 136153, 98436, 146662, 75965, 103376, 120026, 240177, 839, 120289, 181345,
    181312, 117, 55027, 91561, 175633, 24286, 23831, 54059, 164556, 275103, 181332, 89137, 247105,
    75830, 134934, 104539, 64885, 143188, 121605, 316781, 80310, 101437, 83731, 10240, 249219,
    64490, 102529, 262530, 83554, 159001, 64826, 203660, 184910, 222350, 100381, 137369, 185508,
    172877, 81254, 50669, 133714, 164032, 105225, 294989, 147945, 357034, 4124, 253350, 340119,
    122570, 305062, 110597, 157146, 247890, 358011, 95279, 363782, 295704, 262465, 258281, 259891]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [22312, 82018, 27593, 37298, 52744, 30944, 83088, 160461, 155147, 127106, 50902, 63344, 50857,
    40292, 91482, 40956, 82060, 231181, 98436, 9513, 38343, 37837, 28101, 173151, 136153, 119825,
    242810, 34832, 31265, 120005, 158868, 146662, 120026, 24286, 104975, 75830, 262530, 64135,
    53330, 50439, 55027, 111854, 181311, 83731, 55607, 10256, 64490, 54059, 10456, 104539, 82130,
    752, 89137, 37357, 166047, 38168, 101583, 243327, 195379, 101437, 10240, 65027, 64885, 184910,
    266045, 100381, 155750, 36190, 290434, 241630, 121605, 163594, 57313, 14456, 39472, 147945,
    14579, 210202, 113870, 38068, 253350, 68255, 89041, 200958, 211402, 112941, 203839, 267701,
    236927, 110597, 70261, 167359, 157146, 247890, 95279, 71339, 190751, 71867, 273759, 172176,
    140739, 295704, 301796, 262458, 262464, 342567, 282688, 73447, 347557, 20067]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [88354, 22364, 27660, 209076, 27593, 83088, 127106, 37298, 37837, 50857, 40268, 40901, 29863,
    231181, 9513, 136153, 40956, 91561, 9913, 76235, 219657, 75977, 98437, 164556, 38168, 225680,
    55027, 89540, 104539, 262530, 210620, 312658, 247105, 53330, 195379, 23906, 83554, 64826,
    184910, 163455, 137369, 241630, 121605, 67650, 176542, 147945, 113870, 232187, 122570, 132553,
    171667, 112941, 236790, 262729, 314882, 160688, 4809, 319175, 305062, 236927, 70269, 247890,
    266467, 71339, 190751, 45720, 140820]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [88354, 27, 22364, 219432, 27660, 27593, 209076, 127106, 37298, 52744, 40901, 63344, 137242,
    136153, 154019, 40956, 29863, 111854, 117, 225682, 214993, 83248, 24286, 219657, 38168, 50902,
    98436, 38343, 55027, 23831, 76235, 10456, 195379, 164763, 104388, 91766, 89540, 23906, 262530,
    82130, 163455, 100381, 137369, 53330, 4438, 303746, 215817, 14579, 113870, 138964, 68255,
    238268, 236790, 294748, 203839, 160688, 267701, 330913, 78959, 236927, 70269, 167359, 71339,
    71867, 45720, 72196, 172176, 140739, 301796]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [38260, 75379, 37199, 82038, 9096, 54369, 22465, 40804, 82074, 75550, 29881, 40838, 40903,
    50217, 214854, 232491, 224032, 33548, 63220, 127106, 130263, 119812, 214871, 203532, 257563,
    109539, 153149, 127152, 113750, 127075, 75634, 389, 113791, 63368, 83166, 63643, 91643, 53925,
    27600, 75991, 155099, 100238, 206990, 146383, 188610, 183141, 120058, 176324, 237927, 22978,
    91836, 98615, 129953, 64725, 191590, 261707, 38470, 222030, 170374, 10273, 63853, 41224,
    10314, 3221, 1678, 23930, 35665, 55305, 134156, 76353, 23610, 120289, 10717, 134082, 76073,
    181345, 206089, 38580, 120625, 226126, 23736, 214030, 49618, 1383, 51691, 48398, 28145, 64515,
    38157, 49895, 1451, 117865, 83337, 86836, 1088, 56095, 35385, 134582, 48363, 155248, 160493,
    103984, 22908, 88918, 242208, 76116, 56051, 40407, 51284, 51666, 55840, 82368, 1373, 75882,
    55981, 41364, 111563, 28423, 56004, 83768, 28919, 81201, 12318, 165462, 12415, 165517, 80395,
    222211, 100914, 10223, 82365, 101503, 236841, 39193, 211046, 90009, 11591, 56300, 166087,
    303264, 1863, 209177, 65786, 152752, 56818, 215469, 165372, 38957, 65858, 85928, 65930,
    265361, 203674, 226215, 80923, 87225, 136228, 129612, 24045, 11260, 28254, 114250, 101219,
    112386, 111177, 236189, 51890, 127663, 77449, 57926, 32263, 30179, 56704, 127740, 173752,
    2463, 261295, 236739, 65392, 56836, 65417, 302554, 90094, 171236, 134228, 162747, 284575,
    121039, 87418, 166229, 87210, 102440, 43243, 28565, 11993, 42422, 305016, 252365, 147360,
    101676, 101683, 112609, 232828, 231769, 176579, 138510, 31981, 37644, 143229, 201336, 4563,
    15400, 235550, 147987, 348539, 41932, 14908, 183655, 67253, 192379, 77759, 115530, 68427,
    102573, 166677, 56874, 92189, 186137, 105911, 115033, 105961, 231753, 147508, 283076, 330889,
    105979, 25465, 25513, 81391, 209277, 57213, 135034, 40509, 31926, 211313, 185978, 147867,
    98891, 190270, 37406, 92331, 132402, 237315, 103593, 88498, 115181, 66846, 57336, 14514,
    66868, 232875, 235133, 110106, 13425, 226437, 248989, 243385, 186264, 36065, 222591, 42660,
    287275, 112816, 78447, 24644, 303791, 303802, 66150, 287295, 119272, 41899, 127908, 165783,
    135318, 48870, 78605, 155970, 81492, 266737, 166478, 341682, 24761, 32069, 171600, 211393,
    201591, 115433, 270165, 94032, 111616, 93330, 275373, 191776, 177161, 132553, 263458, 303654,
    81549, 211432, 93396, 39693, 48929, 159641, 136779, 136790, 82477, 59125, 303872, 12954,
    32159, 25065, 286890, 173765, 80970, 81375, 25552, 189062, 197985, 203692, 13267, 81400,
    115136, 87483, 261489, 195448, 279837, 226429, 87496, 43859, 122415, 159571, 303766, 68107,
    129651, 144721, 191991, 159602, 86433, 119778, 128568, 294875, 161817, 13730, 123105, 320559,
    242038, 220305, 317282, 316794, 78684, 175831, 287203, 48914, 85507, 57529, 68376, 68462,
    12882, 25946, 165938, 25952, 160688, 201500, 203715, 160963, 207360, 157331, 70875, 291532,
    360770, 254150, 254175, 17360, 79288, 178752, 212454, 287786, 303302, 251360, 302713, 270585,
    289123, 270604, 95397, 123621, 330631, 174404, 26417, 45583, 143674, 174434, 304325, 343188,
    304351, 172036, 168065, 335726, 362789, 100200, 278230, 288184, 18117, 289716, 158066, 305122,
    268578, 7471, 174632, 187217, 304371, 72491, 233830, 179178, 168421, 343857, 46270, 304421,
    60298, 344862, 163874, 96016, 259851, 124736, 18615, 295826, 194093, 235326, 72744, 184051,
    141016, 195876, 319623, 330195, 334945, 204849, 18781, 351432, 234050, 234065, 96265]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [271965, 124930, 270978, 83013, 96305, 262069, 259918, 236057, 60702, 273961, 152961, 282000,
    359161, 198952, 339486, 179599, 240937, 304565, 46399, 361597, 274074, 245694, 231870, 331078,
    303680, 52356, 255035, 79811, 360807, 258347, 49205, 218310, 255086, 287034, 286359, 187742,
    290566, 340853, 172436, 191008, 50521, 187769, 289008, 284760, 97107, 231913, 97146, 277536,
    194424, 304598, 174994, 20200, 97335, 290132, 136435, 304633, 306925, 8981, 274221, 61933,
    97446, 237239, 277633, 97463, 182707, 218686, 304643, 306962, 187954, 304668, 189789, 337851,
    97507, 223238, 107927, 299117, 142047, 306995, 20427, 205388, 324076, 79993, 182805, 313162,
    229475, 202411, 304751, 188180, 239793, 20634, 311056, 292737, 239829, 310370, 235607, 108217,
    230986, 142169, 255384, 251478, 180595, 205892, 364059, 27182, 136535, 196546, 360321, 317042,
    232357, 304853, 108918, 142495, 126667, 246620, 117548, 363816, 133428, 279258, 304867,
    314982, 169569, 74815, 355849, 142581, 316328, 343667, 329001, 142612, 98002, 301566, 331210,
    98049, 286738, 286794, 286815, 117585, 316345, 317264, 321400, 331216, 331247, 75059, 235468,
    322862, 361389, 354754, 344215, 206711, 98180, 49384, 323391, 113680, 117619, 281657, 188508,
    230589, 188555, 129353, 321956, 133956, 219354, 52511, 49417, 29802, 63013, 98354, 337499]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [22297, 261381, 9116, 230808, 27467, 49464, 65, 75475, 85308, 127002, 22364, 127049, 27488,
    75516, 100625, 100672, 75816, 54822, 75534, 151904, 48241, 75760, 30971, 119891, 206052,
    55265, 9263, 30013, 262249, 9655, 100702, 129887, 33573, 31127, 131699, 27670, 111058, 30018,
    9499, 342, 175633, 130031, 214906, 85365, 267253, 75731, 158918, 98437, 85829, 312648, 302227,
    285132, 22692, 103405, 275095, 35336, 252687, 50929, 120621, 10331, 181332, 28132, 251606,
    146779, 23097, 164302, 63988, 23139, 34497, 279016, 257544, 309631, 22726, 55593, 34457,
    51656, 1148, 23882, 134934, 114171, 120169, 64562, 304928, 25308, 260710, 51296, 38927,
    234845, 24293, 98590, 55627, 249219, 171020, 230885, 37939, 104550, 202453, 55880, 91791,
    88940, 64585, 81180, 221965, 131100, 261413, 127635, 92761, 152723, 236590, 287110, 231443,
    197836, 202482, 3516, 286853, 130322, 24453, 247123, 57887, 173498, 100023, 220114, 30259,
    252720, 240354, 235702, 42402, 86421, 58025, 66088, 122199, 185671, 279823, 173916, 166543,
    138762, 171702, 265305, 10552, 27741, 35615, 76443, 55687, 91842, 103513, 23684, 63826,
    104572, 170522, 89994, 153308, 247349, 131951, 197951, 78129, 188930, 39275, 147147, 200825,
    65949, 48678, 57057, 53135, 242283, 220132, 42373, 276323, 36209, 275351, 12015, 165545,
    57190, 284199, 102947, 105925, 231464, 57995, 163556, 253173, 57218, 13194, 202598, 147843,
    153615, 93004, 258757, 302607, 111206, 164069, 163521, 99769, 184933, 33982, 250503, 43366,
    232995, 122272, 4546, 14634, 253226, 2978, 283109, 176632, 211384, 303637, 111353, 175678,
    173923, 230733, 24785, 67321, 287358, 67342, 36106, 106662, 156664, 240268, 251837, 132578,
    166626, 29339, 66393, 59108, 127956, 228058, 364130, 298195, 271489, 359630, 204675, 145119,
    172151, 179070, 286959, 84827, 145181, 319519, 232296, 259716, 182474, 344145, 286003, 136375,
    7866, 18815, 338849, 335336, 60780, 356715, 289872, 339943, 287000, 286291, 347084, 309504,
    144678, 347126, 19908, 290089, 292452, 97050, 332753, 258381, 141691, 361025, 20106, 284087,
    229252, 73656, 299026, 322670, 361419, 37817, 40019, 346157, 33369, 201142, 36987, 205464,
    250908, 20907, 108369, 219041, 307146, 135943, 300084, 347912, 199935, 319865, 109090, 142637,
    181085, 360152, 319892, 169724, 47900, 200063, 319946]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [221772, 9076, 75402, 29829, 63119, 158868, 54912, 75452, 52751, 22428, 54340, 37319, 9139,
    230861, 279725, 33628, 55918, 28034, 30329, 35323, 29840, 203220, 146816, 120365, 190220,
    54560, 86769, 1597, 171000, 54577, 207015, 112045, 200907, 263321, 250809, 114892, 169971,
    27772, 1645, 98533, 100864, 40429, 163473, 11800, 101049, 166272, 177266, 177287, 138112,
    84214, 90185, 4044, 177048, 84371, 71094, 289583, 287984, 200497, 60459, 308097, 217904,
    361403, 96440, 231126, 288601, 126595, 189915, 50603, 319913, 47911, 213632]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [3, 52524, 30941, 9076, 29829, 75402, 258488, 158868, 164399, 453, 54912, 126976, 54340, 75452,
    9269, 146816, 9139, 86769, 63344, 55022, 203220, 34797, 113821, 24256, 82350, 235939, 120365,
    76171, 12290, 271304, 257584, 200907, 221569, 135182, 176706, 71094, 230217, 287988, 200497,
    60459, 361403, 96438]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [221772, 30941, 9076, 75402, 29829, 126976, 22273, 37565, 75466, 63119, 30982, 248676, 9185,
    284, 230861, 214995, 22428, 37319, 63285, 275279, 243085, 54340, 9269, 86769, 75754, 226168,
    41165, 112045, 40429, 232983, 200906, 92008, 166272, 223671, 114892, 9359, 9367, 27772,
    188594, 170976, 23845, 82350, 120365, 42294, 101049, 232694, 202657, 177048, 198064, 278857,
    105733, 172927, 287988, 308097, 111479, 50603]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [9057]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [3, 30941, 230800, 27467, 75516, 75534, 75475, 22364, 9359, 158868, 126976, 249173, 9269, 63861,
    98421, 484, 209078, 9263, 9407, 453, 31127, 34780, 164399, 22613, 130031, 206052, 127343,
    99572, 119891, 9499, 75731, 275279, 163228, 225682, 28189, 275103, 181332, 302540, 23097,
    80256, 98437, 22726, 279016, 64126, 10331, 10938, 335, 164302, 34511, 309631, 127986, 38729,
    64637, 64081, 129486, 81180, 235047, 236868, 34797, 1583, 98590, 10847, 100822, 163078, 23684,
    219634, 23906, 221967, 92761, 34457, 51656, 24256, 31804, 80310, 240895, 251606, 55627,
    171020, 82350, 134934, 2156, 117886, 91791, 55469, 42137, 197951, 188930, 42180, 3541, 24453,
    221569, 58025, 153615, 163521, 80409, 260710, 63887, 51296, 38927, 24293, 249219, 98606,
    63921, 55687, 147468, 128071, 247349, 56348, 2010, 164918, 232038, 197841, 166164, 147187,
    51808, 130332, 57029, 102947, 105925, 200344, 340907, 135182, 202598, 258757, 105201, 302607,
    164069, 37674, 33982, 98914, 232995, 352718, 99688, 4546, 78338, 312680, 176959, 105399,
    131212, 122482, 24741, 198049, 171550, 303637, 173923, 29302, 30285, 287358, 87345, 15489,
    156664, 156502, 195523, 190357, 68820, 270228, 29339, 32091, 66393, 221508, 198081, 176706,
    129705, 202748, 162445, 181898, 49015, 233514, 351865, 337005, 228073, 256622, 160878, 270568,
    340378, 95356, 230217, 287988, 124087, 7293, 286959, 212744, 124458, 344145, 158158, 245422,
    18647, 338835, 245431, 136375, 124865, 362843, 124908, 204874, 337269, 364004, 205808, 39907,
    60984, 339943, 312837, 145476, 187709, 292452, 218346, 20106, 158766, 297101, 73544, 8816,
    324287, 158829, 237538, 234352, 20287]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [52524, 127049, 151904, 54822, 9139, 30971, 258488, 136153, 82101, 246917, 33573, 40962, 175633,
    27472, 85829, 262249, 55089, 120621, 35336, 89211, 103405, 235939, 120169, 257544, 76171,
    64585, 75452, 27488, 27670, 28027, 55022, 219630, 230885, 120365, 304928, 279823, 43027,
    40951, 252687, 203220, 99706, 76443, 86900, 261413, 172877, 197826, 121081, 284199, 13194,
    13253, 15311, 77536, 189090, 251072, 43366, 32009, 122272, 14634, 238153, 93301, 14995,
    100011, 25005, 59108, 228058, 364130, 307824, 145119, 145181, 259716, 353500, 96274, 338849,
    361403, 96438, 289903, 234245, 304998]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [9057]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [9057]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [9057]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9057]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9057]
private theorem eq55 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 1, 4) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [9057]
private theorem eq56 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -1, 2) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,7,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,5,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,7,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,5,8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,3,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,3,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,1,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,3,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,1,8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,1,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,7,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,5,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,7,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,5,8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,3,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,3,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,1,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,3,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,1,8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,1,4) (1,1,0) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-1,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-3,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-1,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-3,8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-1,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-5,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-7,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-5,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-7,8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-3,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-1,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-3,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-1,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-3,8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-1,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-5,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-7,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-5,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-7,8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-3,4) (1,1,0) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,7,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,5,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,7,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,5,8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,3,4) (1,1,0) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,3,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,1,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,3,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,1,8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,1,4) (1,1,0) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,3,4) (1,1,0) R09.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,1,4) (1,1,0) R09.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done43 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,1,2) (1,1,0) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done56 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-1,2) (1,1,0) R09.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done0 : Certified 19 29 dirs19 dirs29 (4,1,2) (0,0,1) (1,1,0) R09.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 19 29 dirs19 dirs29 (4,1,2) (0,0,1) (1,1,0) R09.union 0 :=
  done0

end Sun273568.Quad.Geo6.R09.PosZ

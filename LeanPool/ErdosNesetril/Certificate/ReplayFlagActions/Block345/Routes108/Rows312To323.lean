/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan338345
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteValidation

/-! Check the stored routes for rows 312 through 323 of block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The flag-action routes for row index 312. -/
def RouteRow312 : Array (Route 1) := singleRoutes% "32877:0;32878:0;32881:0;32880:0;32904:0;32903:\
    0;32906:0;32905:0;32907:0;32910:0;32911:0;32908:0;32909:0;32913:0;32912:0;32915:0;32914:0;3291\
    7:0;32916:0;32918:0;32919:0;32922:0;32923:0;32920:0;32921:0;32925:0;32924:0"

/-- The route validity condition for a column of row 312. -/
abbrev RouteRow312Check (j : Fin 27) : Prop :=
  let route := (RouteRow312[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (312, 312 + j.val) = true

theorem RouteRow312OK : ∀ j : Fin 27, RouteRow312Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 27) RouteRow312 (fun k route =>
    routeWithLookup 312 (312 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 312 (312 + j.val) (RouteRow312[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 313. -/
def RouteRow313 : Array (Route 1) := singleRoutes% "32926:0;32929:0;32928:0;32952:0;32951:0;32954:\
    0;32953:0;32955:0;32958:0;32959:0;32956:0;32957:0;32961:0;32960:0;32963:0;32962:0;32965:0;3296\
    4:0;32966:0;32967:0;32970:0;32971:0;32968:0;32969:0;32973:0;32972:0"

/-- The route validity condition for a column of row 313. -/
abbrev RouteRow313Check (j : Fin 26) : Prop :=
  let route := (RouteRow313[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (313, 313 + j.val) = true

theorem RouteRow313OK : ∀ j : Fin 26, RouteRow313Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 26) RouteRow313 (fun k route =>
    routeWithLookup 313 (313 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 313 (313 + j.val) (RouteRow313[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 314. -/
def RouteRow314 : Array (Route 1) := singleRoutes% "33067:0;33121:;33090:0;33089:0;33092:0;33091:0;\
    33093:0;33096:0;33097:0;33094:0;33095:0;33099:0;33098:0;33101:0;33100:0;33103:0;33102:0;33104\
    :0;33105:0;33108:0;33109:0;33106:0;33107:0;33111:0;33110:0"

/-- The route validity condition for a column of row 314. -/
abbrev RouteRow314Check (j : Fin 25) : Prop :=
  let route := (RouteRow314[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (314, 314 + j.val) = true

theorem RouteRow314OK : ∀ j : Fin 25, RouteRow314Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 25) RouteRow314 (fun k route =>
    routeWithLookup 314 (314 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 314 (314 + j.val) (RouteRow314[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 315. -/
def RouteRow315 : Array (Route 1) := singleRoutes% "33021:0;33045:0;33044:0;33047:0;33046:0;33048:\
    0;33051:0;33052:0;33049:0;33050:0;33054:0;33053:0;33056:0;33055:0;33058:0;33057:0;33059:0;3306\
    0:0;33063:0;33064:0;33061:0;33062:0;33066:0;33065:0"

/-- The route validity condition for a column of row 315. -/
abbrev RouteRow315Check (j : Fin 24) : Prop :=
  let route := (RouteRow315[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (315, 315 + j.val) = true

theorem RouteRow315OK : ∀ j : Fin 24, RouteRow315Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 24) RouteRow315 (fun k route =>
    routeWithLookup 315 (315 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 315 (315 + j.val) (RouteRow315[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 316. -/
def RouteRow316 : Array (Route 1) := singleRoutes% "33122:;33123:;33124:;33125:;33126:;33127:;3312\
    8:;33129:;33130:;33131:;33132:;33133:;33134:;33135:;33136:;33137:;33138:;33139:;33140:;33141:;\
    33142:;33143:;33144:"

/-- The route validity condition for a column of row 316. -/
abbrev RouteRow316Check (j : Fin 23) : Prop :=
  let route := (RouteRow316[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (316, 316 + j.val) = true

theorem RouteRow316OK : ∀ j : Fin 23, RouteRow316Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 23) RouteRow316 (fun k route =>
    routeWithLookup 316 (316 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 316 (316 + j.val) (RouteRow316[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 317. -/
def RouteRow317 : Array (Route 1) := singleRoutes% "33122:0;33125:0;33124:0;33126:0;33129:0;33130:\
    0;33127:0;33128:0;33132:0;33131:0;33134:0;33133:0;33136:0;33135:0;33137:0;33138:0;33141:0;3314\
    2:0;33139:0;33140:0;33144:0;33143:0"

/-- The route validity condition for a column of row 317. -/
abbrev RouteRow317Check (j : Fin 22) : Prop :=
  let route := (RouteRow317[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (317, 317 + j.val) = true

theorem RouteRow317OK : ∀ j : Fin 22, RouteRow317Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 22) RouteRow317 (fun k route =>
    routeWithLookup 317 (317 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 317 (317 + j.val) (RouteRow317[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 318. -/
def RouteRow318 : Array (Route 1) := singleRoutes% "33145:;33146:;33147:;33148:;33149:;33150:;3315\
    1:;33152:;33153:;33154:;33155:;33156:;33157:;33158:;33159:;33160:;33161:;33162:;33163:;33164:;\
    33165:"

/-- The route validity condition for a column of row 318. -/
abbrev RouteRow318Check (j : Fin 21) : Prop :=
  let route := (RouteRow318[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (318, 318 + j.val) = true

theorem RouteRow318OK : ∀ j : Fin 21, RouteRow318Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 21) RouteRow318 (fun k route =>
    routeWithLookup 318 (318 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 318 (318 + j.val) (RouteRow318[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 319. -/
def RouteRow319 : Array (Route 1) := singleRoutes% "33145:0;33147:0;33150:0;33151:0;33148:0;33149:\
    0;33153:0;33152:0;33155:0;33154:0;33157:0;33156:0;33158:0;33159:0;33162:0;33163:0;33160:0;3316\
    1:0;33165:0;33164:0"

/-- The route validity condition for a column of row 319. -/
abbrev RouteRow319Check (j : Fin 20) : Prop :=
  let route := (RouteRow319[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (319, 319 + j.val) = true

theorem RouteRow319OK : ∀ j : Fin 20, RouteRow319Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 20) RouteRow319 (fun k route =>
    routeWithLookup 319 (319 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 319 (319 + j.val) (RouteRow319[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 320. -/
def RouteRow320 : Array (Route 1) := singleRoutes% "33166:;33167:;33168:;33167:0;33168:0;33169:;33\
    169:0;33170:;33170:0;33171:;33171:0;33172:;33173:;33174:;33175:;33174:0;33175:0;33176:;33176:0"

/-- The route validity condition for a column of row 320. -/
abbrev RouteRow320Check (j : Fin 19) : Prop :=
  let route := (RouteRow320[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (320, 320 + j.val) = true

theorem RouteRow320OK : ∀ j : Fin 19, RouteRow320Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 19) RouteRow320 (fun k route =>
    routeWithLookup 320 (320 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 320 (320 + j.val) (RouteRow320[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 321. -/
def RouteRow321 : Array (Route 1) := singleRoutes% "33177:;33178:;33179:;33180:;33181:;33182:;3318\
    3:;33184:;33185:;33186:;33187:;33188:;33189:;33190:;33191:;33192:;33193:;33194:"

/-- The route validity condition for a column of row 321. -/
abbrev RouteRow321Check (j : Fin 18) : Prop :=
  let route := (RouteRow321[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (321, 321 + j.val) = true

theorem RouteRow321OK : ∀ j : Fin 18, RouteRow321Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 18) RouteRow321 (fun k route =>
    routeWithLookup 321 (321 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 321 (321 + j.val) (RouteRow321[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 322. -/
def RouteRow322 : Array (Route 1) := singleRoutes% "33195:;33196:;33197:;33198:;33199:;33200:;3320\
    1:;33202:;33203:;33204:;33205:;33206:;33207:;33208:;33209:;33210:;33211:"

/-- The route validity condition for a column of row 322. -/
abbrev RouteRow322Check (j : Fin 17) : Prop :=
  let route := (RouteRow322[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (322, 322 + j.val) = true

theorem RouteRow322OK : ∀ j : Fin 17, RouteRow322Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 17) RouteRow322 (fun k route =>
    routeWithLookup 322 (322 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 322 (322 + j.val) (RouteRow322[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 323. -/
def RouteRow323 : Array (Route 1) := singleRoutes% "33177:0;33178:0;33182:0;33181:0;33184:0;33183:\
    0;33186:0;33185:0;33187:0;33188:0;33191:0;33192:0;33189:0;33190:0;33194:0;33193:0"

/-- The route validity condition for a column of row 323. -/
abbrev RouteRow323Check (j : Fin 16) : Prop :=
  let route := (RouteRow323[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (323, 323 + j.val) = true

theorem RouteRow323OK : ∀ j : Fin 16, RouteRow323Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 16) RouteRow323 (fun k route =>
    routeWithLookup 323 (323 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 323 (323 + j.val) (RouteRow323[j.val]?.getD default))).mpr checked

end EN.Certificate.ReplayFlagActions.Block345

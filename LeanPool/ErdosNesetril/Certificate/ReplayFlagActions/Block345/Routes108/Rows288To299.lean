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

/-! Check the stored routes for rows 288 through 299 of block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The flag-action routes for row index 288. -/
def RouteRow288 : Array (Route 1) := singleRoutes% "32776:;32777:;32778:;32779:;32780:;32781:;3278\
    2:;32783:;32784:;32785:;32786:;32787:;32788:;32789:;32790:;32791:;32792:;32793:;32794:;32795:;\
    32796:;32797:;32798:;32799:;32800:;32801:;32802:;32803:;32804:;32805:;32806:;32807:;32808:;328\
    09:;32810:;32811:;32812:;32813:;32814:;32815:;32816:;32817:;32818:;32819:;32820:;32821:;32822:;\
    32823:;32824:;32825:;32826:"

/-- The route validity condition for a column of row 288. -/
abbrev RouteRow288Check (j : Fin 51) : Prop :=
  let route := (RouteRow288[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (288, 288 + j.val) = true

theorem RouteRow288OK : ∀ j : Fin 51, RouteRow288Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 51) RouteRow288 (fun k route =>
    routeWithLookup 288 (288 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 288 (288 + j.val) (RouteRow288[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 289. -/
def RouteRow289 : Array (Route 1) := singleRoutes% "32827:;32828:;32829:;32830:;32831:;32832:;3283\
    3:;32834:;32835:;32836:;32837:;32838:;32839:;32840:;32841:;32842:;32843:;32844:;32845:;32846:;\
    32847:;32848:;32849:;32850:;32851:;32852:;32853:;32854:;32855:;32856:;32857:;32858:;32859:;328\
    60:;32861:;32862:;32863:;32864:;32865:;32866:;32867:;32868:;32869:;32870:;32871:;32872:;32873:;\
    32874:;32875:;32876:"

/-- The route validity condition for a column of row 289. -/
abbrev RouteRow289Check (j : Fin 50) : Prop :=
  let route := (RouteRow289[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (289, 289 + j.val) = true

theorem RouteRow289OK : ∀ j : Fin 50, RouteRow289Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 50) RouteRow289 (fun k route =>
    routeWithLookup 289 (289 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 289 (289 + j.val) (RouteRow289[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 290. -/
def RouteRow290 : Array (Route 1) := singleRoutes% "32877:;32878:;32879:;32880:;32881:;32882:;3288\
    3:;32884:;32885:;32886:;32887:;32888:;32889:;32890:;32891:;32892:;32893:;32894:;32895:;32896:;\
    32897:;32898:;32899:;32900:;32901:;32902:;32903:;32904:;32905:;32906:;32907:;32908:;32909:;329\
    10:;32911:;32912:;32913:;32914:;32915:;32916:;32917:;32918:;32919:;32920:;32921:;32922:;32923:;\
    32924:;32925:"

/-- The route validity condition for a column of row 290. -/
abbrev RouteRow290Check (j : Fin 49) : Prop :=
  let route := (RouteRow290[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (290, 290 + j.val) = true

theorem RouteRow290OK : ∀ j : Fin 49, RouteRow290Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 49) RouteRow290 (fun k route =>
    routeWithLookup 290 (290 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 290 (290 + j.val) (RouteRow290[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 291. -/
def RouteRow291 : Array (Route 1) := singleRoutes% "32926:;32927:;32928:;32929:;32930:;32931:;3293\
    2:;32933:;32934:;32935:;32936:;32937:;32938:;32939:;32940:;32941:;32942:;32943:;32944:;32945:;\
    32946:;32947:;32948:;32949:;32950:;32951:;32952:;32953:;32954:;32955:;32956:;32957:;32958:;329\
    59:;32960:;32961:;32962:;32963:;32964:;32965:;32966:;32967:;32968:;32969:;32970:;32971:;32972:;\
    32973:"

/-- The route validity condition for a column of row 291. -/
abbrev RouteRow291Check (j : Fin 48) : Prop :=
  let route := (RouteRow291[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (291, 291 + j.val) = true

theorem RouteRow291OK : ∀ j : Fin 48, RouteRow291Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 48) RouteRow291 (fun k route =>
    routeWithLookup 291 (291 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 291 (291 + j.val) (RouteRow291[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 292. -/
def RouteRow292 : Array (Route 1) := singleRoutes% "32974:;32975:;32976:;32977:;32978:;32979:;3298\
    0:;32981:;32982:;32983:;32984:;32985:;32986:;32987:;32988:;32989:;32990:;32991:;32992:;32993:;\
    32994:;32995:;32996:;32997:;32998:;32999:;33000:;33001:;33002:;33003:;33004:;33005:;33006:;330\
    07:;33008:;33009:;33010:;33011:;33012:;33013:;33014:;33015:;33016:;33017:;33018:;33019:;33020:"

/-- The route validity condition for a column of row 292. -/
abbrev RouteRow292Check (j : Fin 47) : Prop :=
  let route := (RouteRow292[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (292, 292 + j.val) = true

theorem RouteRow292OK : ∀ j : Fin 47, RouteRow292Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 47) RouteRow292 (fun k route =>
    routeWithLookup 292 (292 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 292 (292 + j.val) (RouteRow292[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 293. -/
def RouteRow293 : Array (Route 1) := singleRoutes% "33021:;33022:;33023:;33024:;33025:;33026:;3302\
    7:;33028:;33029:;33030:;33031:;33032:;33033:;33034:;33035:;33036:;33037:;33038:;33039:;33040:;\
    33041:;33042:;33043:;33044:;33045:;33046:;33047:;33048:;33049:;33050:;33051:;33052:;33053:;330\
    54:;33055:;33056:;33057:;33058:;33059:;33060:;33061:;33062:;33063:;33064:;33065:;33066:"

/-- The route validity condition for a column of row 293. -/
abbrev RouteRow293Check (j : Fin 46) : Prop :=
  let route := (RouteRow293[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (293, 293 + j.val) = true

theorem RouteRow293OK : ∀ j : Fin 46, RouteRow293Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 46) RouteRow293 (fun k route =>
    routeWithLookup 293 (293 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 293 (293 + j.val) (RouteRow293[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 294. -/
def RouteRow294 : Array (Route 1) := singleRoutes% "33067:;33068:;33069:;33070:;33071:;33072:;3307\
    3:;33074:;33075:;33076:;33077:;33078:;33079:;33080:;33081:;33082:;33083:;33084:;33085:;33086:;\
    33087:;33088:;33089:;33090:;33091:;33092:;33093:;33094:;33095:;33096:;33097:;33098:;33099:;331\
    00:;33101:;33102:;33103:;33104:;33105:;33106:;33107:;33108:;33109:;33110:;33111:"

/-- The route validity condition for a column of row 294. -/
abbrev RouteRow294Check (j : Fin 45) : Prop :=
  let route := (RouteRow294[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (294, 294 + j.val) = true

theorem RouteRow294OK : ∀ j : Fin 45, RouteRow294Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 45) RouteRow294 (fun k route =>
    routeWithLookup 294 (294 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 294 (294 + j.val) (RouteRow294[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 295. -/
def RouteRow295 : Array (Route 1) := singleRoutes% "32022:0;33112:;32024:0;32023:0;32025:0;32028:0;\
    32026:0;32027:0;32030:0;32029:0;32032:0;32031:0;32034:0;32033:0;32035:0;32036:0;32039:0;32037\
    :0;32038:0;32041:0;32040:0;32064:0;32063:0;32066:0;32065:0;32067:0;32070:0;32071:0;32068:0;320\
    69:0;32073:0;32072:0;32075:0;32074:0;32077:0;32076:0;32078:0;32079:0;32082:0;32083:0;32080:0;3\
    2081:0;32085:0;32084:0"

/-- The route validity condition for a column of row 295. -/
abbrev RouteRow295Check (j : Fin 44) : Prop :=
  let route := (RouteRow295[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (295, 295 + j.val) = true

theorem RouteRow295OK : ∀ j : Fin 44, RouteRow295Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 44) RouteRow295 (fun k route =>
    routeWithLookup 295 (295 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 295 (295 + j.val) (RouteRow295[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 296. -/
def RouteRow296 : Array (Route 1) := singleRoutes% "31957:0;31960:0;31959:0;31961:0;31964:0;31962:\
    0;31963:0;31966:0;31965:0;31968:0;31967:0;31970:0;31969:0;31971:0;31972:0;31975:0;31973:0;3197\
    4:0;31977:0;31976:0;32000:0;31999:0;32002:0;32001:0;32003:0;32006:0;32007:0;32004:0;32005:0;32\
    009:0;32008:0;32011:0;32010:0;32013:0;32012:0;32014:0;32015:0;32018:0;32019:0;32016:0;32017:0;\
    32021:0;32020:0"

/-- The route validity condition for a column of row 296. -/
abbrev RouteRow296Check (j : Fin 43) : Prop :=
  let route := (RouteRow296[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (296, 296 + j.val) = true

theorem RouteRow296OK : ∀ j : Fin 43, RouteRow296Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 43) RouteRow296 (fun k route =>
    routeWithLookup 296 (296 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 296 (296 + j.val) (RouteRow296[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 297. -/
def RouteRow297 : Array (Route 1) := singleRoutes% "32149:0;33113:;32150:0;32153:0;32151:0;32152:0;\
    32155:0;32154:0;32157:0;32156:0;32159:0;32158:0;32160:0;32161:0;32164:0;32162:0;32163:0;32166\
    :0;32165:0;32189:0;32188:0;32191:0;32190:0;32192:0;32195:0;32196:0;32193:0;32194:0;32198:0;321\
    97:0;32200:0;32199:0;32202:0;32201:0;32203:0;32204:0;32207:0;32208:0;32205:0;32206:0;32210:0;3\
    2209:0"

/-- The route validity condition for a column of row 297. -/
abbrev RouteRow297Check (j : Fin 42) : Prop :=
  let route := (RouteRow297[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (297, 297 + j.val) = true

theorem RouteRow297OK : ∀ j : Fin 42, RouteRow297Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 42) RouteRow297 (fun k route =>
    routeWithLookup 297 (297 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 297 (297 + j.val) (RouteRow297[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 298. -/
def RouteRow298 : Array (Route 1) := singleRoutes% "32086:0;32088:0;32091:0;32089:0;32090:0;32093:\
    0;32092:0;32095:0;32094:0;32097:0;32096:0;32098:0;32099:0;32102:0;32100:0;32101:0;32104:0;3210\
    3:0;32127:0;32126:0;32129:0;32128:0;32130:0;32133:0;32134:0;32131:0;32132:0;32136:0;32135:0;32\
    138:0;32137:0;32140:0;32139:0;32141:0;32142:0;32145:0;32146:0;32143:0;32144:0;32148:0;32147:0"

/-- The route validity condition for a column of row 298. -/
abbrev RouteRow298Check (j : Fin 41) : Prop :=
  let route := (RouteRow298[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (298, 298 + j.val) = true

theorem RouteRow298OK : ∀ j : Fin 41, RouteRow298Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 41) RouteRow298 (fun k route =>
    routeWithLookup 298 (298 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 298 (298 + j.val) (RouteRow298[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 299. -/
def RouteRow299 : Array (Route 1) := singleRoutes% "32211:0;32214:0;32212:0;32213:0;32216:0;32215:\
    0;32218:0;32217:0;32220:0;32219:0;32221:0;32222:0;32225:0;32223:0;32224:0;32227:0;32226:0;3225\
    0:0;32249:0;32252:0;32251:0;32253:0;32256:0;32257:0;32254:0;32255:0;32259:0;32258:0;32261:0;32\
    260:0;32263:0;32262:0;32264:0;32265:0;32268:0;32269:0;32266:0;32267:0;32271:0;32270:0"

/-- The route validity condition for a column of row 299. -/
abbrev RouteRow299Check (j : Fin 40) : Prop :=
  let route := (RouteRow299[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (299, 299 + j.val) = true

theorem RouteRow299OK : ∀ j : Fin 40, RouteRow299Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 40) RouteRow299 (fun k route =>
    routeWithLookup 299 (299 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 299 (299 + j.val) (RouteRow299[j.val]?.getD default))).mpr checked

end EN.Certificate.ReplayFlagActions.Block345

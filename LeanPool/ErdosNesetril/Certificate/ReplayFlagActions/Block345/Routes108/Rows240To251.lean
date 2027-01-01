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

/-! Check the stored routes for rows 240 through 251 of block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The flag-action routes for row index 240. -/
def RouteRow240 : Array (Route 1) := singleRoutes% "28567:0;31225:;31226:;28568:0;28570:0;28569:0;\
    28572:0;28571:0;28573:0;28574:0;28577:0;28578:0;28575:0;28576:0;28579:0;28664:0;28663:0;28666:\
    0;28665:0;28667:0;28669:0;28668:0;28671:0;28670:0;28673:0;28672:0;28675:0;28674:0;28676:0;2867\
    7:0;28679:0;28678:0;28681:0;28680:0;28704:0;28703:0;28706:0;28705:0;28707:0;28709:0;28710:0;28\
    708:0;28712:0;28711:0;28714:0;28713:0;28716:0;28715:0;28717:0;28718:0;28720:0;28721:0;28719:0;\
    28723:0;28722:0;28683:0;28682:0;28685:0;28684:0;28686:0;28689:0;28687:0;28688:0;28691:0;28690:\
    0;28693:0;28692:0;28695:0;28694:0;28696:0;28697:0;28700:0;28698:0;28699:0;28702:0;28701:0;2872\
    5:0;28724:0;28727:0;28726:0;28728:0;28731:0;28732:0;28729:0;28730:0;28734:0;28733:0;28736:0;28\
    735:0;28738:0;28737:0;28739:0;28740:0;28743:0;28744:0;28741:0;28742:0;28746:0;28745:0"

/-- The route validity condition for a column of row 240. -/
abbrev RouteRow240Check (j : Fin 99) : Prop :=
  let route := (RouteRow240[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (240, 240 + j.val) = true

theorem RouteRow240OK : ∀ j : Fin 99, RouteRow240Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 99) RouteRow240 (fun k route =>
    routeWithLookup 240 (240 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 240 (240 + j.val) (RouteRow240[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 241. -/
def RouteRow241 : Array (Route 1) := singleRoutes% "28021:0;28022:0;28025:0;28027:0;28026:0;28029:\
    0;28028:0;28030:0;28031:0;28034:0;28035:0;28032:0;28033:0;28036:0;28121:0;28120:0;28123:0;2812\
    2:0;28124:0;28126:0;28125:0;28128:0;28127:0;28130:0;28129:0;28132:0;28131:0;28133:0;28134:0;28\
    136:0;28135:0;28138:0;28137:0;28161:0;28160:0;28163:0;28162:0;28164:0;28166:0;28167:0;28165:0;\
    28169:0;28168:0;28171:0;28170:0;28173:0;28172:0;28174:0;28175:0;28177:0;28178:0;28176:0;28180:\
    0;28179:0;28140:0;28139:0;28142:0;28141:0;28143:0;28146:0;28144:0;28145:0;28148:0;28147:0;2815\
    0:0;28149:0;28152:0;28151:0;28153:0;28154:0;28157:0;28155:0;28156:0;28159:0;28158:0;28182:0;28\
    181:0;28184:0;28183:0;28185:0;28188:0;28189:0;28186:0;28187:0;28191:0;28190:0;28193:0;28192:0;\
    28195:0;28194:0;28196:0;28197:0;28200:0;28201:0;28198:0;28199:0;28203:0;28202:0"

/-- The route validity condition for a column of row 241. -/
abbrev RouteRow241Check (j : Fin 98) : Prop :=
  let route := (RouteRow241[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (241, 241 + j.val) = true

theorem RouteRow241OK : ∀ j : Fin 98, RouteRow241Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 98) RouteRow241 (fun k route =>
    routeWithLookup 241 (241 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 241 (241 + j.val) (RouteRow241[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 242. -/
def RouteRow242 : Array (Route 1) := singleRoutes% "28204:0;28207:0;28209:0;28208:0;28211:0;28210:\
    0;28212:0;28213:0;28216:0;28217:0;28214:0;28215:0;28218:0;28303:0;28302:0;28305:0;28304:0;2830\
    6:0;28308:0;28307:0;28310:0;28309:0;28312:0;28311:0;28314:0;28313:0;28315:0;28316:0;28318:0;28\
    317:0;28320:0;28319:0;28343:0;28342:0;28345:0;28344:0;28346:0;28348:0;28349:0;28347:0;28351:0;\
    28350:0;28353:0;28352:0;28355:0;28354:0;28356:0;28357:0;28359:0;28360:0;28358:0;28362:0;28361:\
    0;28322:0;28321:0;28324:0;28323:0;28325:0;28328:0;28326:0;28327:0;28330:0;28329:0;28332:0;2833\
    1:0;28334:0;28333:0;28335:0;28336:0;28339:0;28337:0;28338:0;28341:0;28340:0;28364:0;28363:0;28\
    366:0;28365:0;28367:0;28370:0;28371:0;28368:0;28369:0;28373:0;28372:0;28375:0;28374:0;28377:0;\
    28376:0;28378:0;28379:0;28382:0;28383:0;28380:0;28381:0;28385:0;28384:0"

/-- The route validity condition for a column of row 242. -/
abbrev RouteRow242Check (j : Fin 97) : Prop :=
  let route := (RouteRow242[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (242, 242 + j.val) = true

theorem RouteRow242OK : ∀ j : Fin 97, RouteRow242Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 97) RouteRow242 (fun k route =>
    routeWithLookup 242 (242 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 242 (242 + j.val) (RouteRow242[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 243. -/
def RouteRow243 : Array (Route 1) := singleRoutes% "28747:0;28749:0;28748:0;28751:0;28750:0;28752:\
    0;28753:0;28756:0;28757:0;28754:0;28755:0;28758:0;28843:0;28842:0;28845:0;28844:0;28846:0;2884\
    8:0;28847:0;28850:0;28849:0;28852:0;28851:0;28854:0;28853:0;28855:0;28856:0;28858:0;28857:0;28\
    860:0;28859:0;28883:0;28882:0;28885:0;28884:0;28886:0;28888:0;28889:0;28887:0;28891:0;28890:0;\
    28893:0;28892:0;28895:0;28894:0;28896:0;28897:0;28899:0;28900:0;28898:0;28902:0;28901:0;28862:\
    0;28861:0;28864:0;28863:0;28865:0;28868:0;28866:0;28867:0;28870:0;28869:0;28872:0;28871:0;2887\
    4:0;28873:0;28875:0;28876:0;28879:0;28877:0;28878:0;28881:0;28880:0;28904:0;28903:0;28906:0;28\
    905:0;28907:0;28910:0;28911:0;28908:0;28909:0;28913:0;28912:0;28915:0;28914:0;28917:0;28916:0;\
    28918:0;28919:0;28922:0;28923:0;28920:0;28921:0;28925:0;28924:0"

/-- The route validity condition for a column of row 243. -/
abbrev RouteRow243Check (j : Fin 96) : Prop :=
  let route := (RouteRow243[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (243, 243 + j.val) = true

theorem RouteRow243OK : ∀ j : Fin 96, RouteRow243Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 96) RouteRow243 (fun k route =>
    routeWithLookup 243 (243 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 243 (243 + j.val) (RouteRow243[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 244. -/
def RouteRow244 : Array (Route 1) := singleRoutes% "29104:0;31227:;29106:0;29105:0;29107:0;29108:0;\
    29111:0;29112:0;29109:0;29110:0;29113:0;29198:0;29197:0;29200:0;29199:0;29201:0;29203:0;29202\
    :0;29205:0;29204:0;29207:0;29206:0;29209:0;29208:0;29210:0;29211:0;29213:0;29212:0;29215:0;292\
    14:0;29238:0;29237:0;29240:0;29239:0;29241:0;29243:0;29244:0;29242:0;29246:0;29245:0;29248:0;2\
    9247:0;29250:0;29249:0;29251:0;29252:0;29254:0;29255:0;29253:0;29257:0;29256:0;29217:0;29216:0;\
    29219:0;29218:0;29220:0;29223:0;29221:0;29222:0;29225:0;29224:0;29227:0;29226:0;29229:0;29228\
    :0;29230:0;29231:0;29234:0;29232:0;29233:0;29236:0;29235:0;29259:0;29258:0;29261:0;29260:0;292\
    62:0;29265:0;29266:0;29263:0;29264:0;29268:0;29267:0;29270:0;29269:0;29272:0;29271:0;29273:0;2\
    9274:0;29277:0;29278:0;29275:0;29276:0;29280:0;29279:0"

/-- The route validity condition for a column of row 244. -/
abbrev RouteRow244Check (j : Fin 95) : Prop :=
  let route := (RouteRow244[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (244, 244 + j.val) = true

theorem RouteRow244OK : ∀ j : Fin 95, RouteRow244Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 95) RouteRow244 (fun k route =>
    routeWithLookup 244 (244 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 244 (244 + j.val) (RouteRow244[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 245. -/
def RouteRow245 : Array (Route 1) := singleRoutes% "28926:0;28929:0;28928:0;28930:0;28931:0;28934:\
    0;28935:0;28932:0;28933:0;28936:0;29021:0;29020:0;29023:0;29022:0;29024:0;29026:0;29025:0;2902\
    8:0;29027:0;29030:0;29029:0;29032:0;29031:0;29033:0;29034:0;29036:0;29035:0;29038:0;29037:0;29\
    061:0;29060:0;29063:0;29062:0;29064:0;29066:0;29067:0;29065:0;29069:0;29068:0;29071:0;29070:0;\
    29073:0;29072:0;29074:0;29075:0;29077:0;29078:0;29076:0;29080:0;29079:0;29040:0;29039:0;29042:\
    0;29041:0;29043:0;29046:0;29044:0;29045:0;29048:0;29047:0;29050:0;29049:0;29052:0;29051:0;2905\
    3:0;29054:0;29057:0;29055:0;29056:0;29059:0;29058:0;29082:0;29081:0;29084:0;29083:0;29085:0;29\
    088:0;29089:0;29086:0;29087:0;29091:0;29090:0;29093:0;29092:0;29095:0;29094:0;29096:0;29097:0;\
    29100:0;29101:0;29098:0;29099:0;29103:0;29102:0"

/-- The route validity condition for a column of row 245. -/
abbrev RouteRow245Check (j : Fin 94) : Prop :=
  let route := (RouteRow245[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (245, 245 + j.val) = true

theorem RouteRow245OK : ∀ j : Fin 94, RouteRow245Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 94) RouteRow245 (fun k route =>
    routeWithLookup 245 (245 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 245 (245 + j.val) (RouteRow245[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 246. -/
def RouteRow246 : Array (Route 1) := singleRoutes% "29457:0;31228:;29458:0;29459:0;29462:0;29463:0;\
    29460:0;29461:0;29464:0;29549:0;29548:0;29551:0;29550:0;29552:0;29554:0;29553:0;29556:0;29555\
    :0;29558:0;29557:0;29560:0;29559:0;29561:0;29562:0;29564:0;29563:0;29566:0;29565:0;29589:0;295\
    88:0;29591:0;29590:0;29592:0;29594:0;29595:0;29593:0;29597:0;29596:0;29599:0;29598:0;29601:0;2\
    9600:0;29602:0;29603:0;29605:0;29606:0;29604:0;29608:0;29607:0;29568:0;29567:0;29570:0;29569:0;\
    29571:0;29574:0;29572:0;29573:0;29576:0;29575:0;29578:0;29577:0;29580:0;29579:0;29581:0;29582\
    :0;29585:0;29583:0;29584:0;29587:0;29586:0;29610:0;29609:0;29612:0;29611:0;29613:0;29616:0;296\
    17:0;29614:0;29615:0;29619:0;29618:0;29621:0;29620:0;29623:0;29622:0;29624:0;29625:0;29628:0;2\
    9629:0;29626:0;29627:0;29631:0;29630:0"

/-- The route validity condition for a column of row 246. -/
abbrev RouteRow246Check (j : Fin 93) : Prop :=
  let route := (RouteRow246[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (246, 246 + j.val) = true

theorem RouteRow246OK : ∀ j : Fin 93, RouteRow246Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 93) RouteRow246 (fun k route =>
    routeWithLookup 246 (246 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 246 (246 + j.val) (RouteRow246[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 247. -/
def RouteRow247 : Array (Route 1) := singleRoutes% "29281:0;29283:0;29284:0;29287:0;29288:0;29285:\
    0;29286:0;29289:0;29374:0;29373:0;29376:0;29375:0;29377:0;29379:0;29378:0;29381:0;29380:0;2938\
    3:0;29382:0;29385:0;29384:0;29386:0;29387:0;29389:0;29388:0;29391:0;29390:0;29414:0;29413:0;29\
    416:0;29415:0;29417:0;29419:0;29420:0;29418:0;29422:0;29421:0;29424:0;29423:0;29426:0;29425:0;\
    29427:0;29428:0;29430:0;29431:0;29429:0;29433:0;29432:0;29393:0;29392:0;29395:0;29394:0;29396:\
    0;29399:0;29397:0;29398:0;29401:0;29400:0;29403:0;29402:0;29405:0;29404:0;29406:0;29407:0;2941\
    0:0;29408:0;29409:0;29412:0;29411:0;29435:0;29434:0;29437:0;29436:0;29438:0;29441:0;29442:0;29\
    439:0;29440:0;29444:0;29443:0;29446:0;29445:0;29448:0;29447:0;29449:0;29450:0;29453:0;29454:0;\
    29451:0;29452:0;29456:0;29455:0"

/-- The route validity condition for a column of row 247. -/
abbrev RouteRow247Check (j : Fin 92) : Prop :=
  let route := (RouteRow247[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (247, 247 + j.val) = true

theorem RouteRow247OK : ∀ j : Fin 92, RouteRow247Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 92) RouteRow247 (fun k route =>
    routeWithLookup 247 (247 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 247 (247 + j.val) (RouteRow247[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 248. -/
def RouteRow248 : Array (Route 1) := singleRoutes% "29632:0;29633:0;29636:0;29637:0;29634:0;29635:\
    0;29638:0;29723:0;29722:0;29725:0;29724:0;29726:0;29728:0;29727:0;29730:0;29729:0;29732:0;2973\
    1:0;29734:0;29733:0;29735:0;29736:0;29738:0;29737:0;29740:0;29739:0;29763:0;29762:0;29765:0;29\
    764:0;29766:0;29768:0;29769:0;29767:0;29771:0;29770:0;29773:0;29772:0;29775:0;29774:0;29776:0;\
    29777:0;29779:0;29780:0;29778:0;29782:0;29781:0;29742:0;29741:0;29744:0;29743:0;29745:0;29748:\
    0;29746:0;29747:0;29750:0;29749:0;29752:0;29751:0;29754:0;29753:0;29755:0;29756:0;29759:0;2975\
    7:0;29758:0;29761:0;29760:0;29784:0;29783:0;29786:0;29785:0;29787:0;29790:0;29791:0;29788:0;29\
    789:0;29793:0;29792:0;29795:0;29794:0;29797:0;29796:0;29798:0;29799:0;29802:0;29803:0;29800:0;\
    29801:0;29805:0;29804:0"

/-- The route validity condition for a column of row 248. -/
abbrev RouteRow248Check (j : Fin 91) : Prop :=
  let route := (RouteRow248[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (248, 248 + j.val) = true

theorem RouteRow248OK : ∀ j : Fin 91, RouteRow248Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 91) RouteRow248 (fun k route =>
    routeWithLookup 248 (248 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 248 (248 + j.val) (RouteRow248[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 249. -/
def RouteRow249 : Array (Route 1) := singleRoutes% "29806:0;29809:0;29810:0;29807:0;29808:0;29811:\
    0;29896:0;29895:0;29898:0;29897:0;29899:0;29901:0;29900:0;29903:0;29902:0;29905:0;29904:0;2990\
    7:0;29906:0;29908:0;29909:0;29911:0;29910:0;29913:0;29912:0;29936:0;29935:0;29938:0;29937:0;29\
    939:0;29941:0;29942:0;29940:0;29944:0;29943:0;29946:0;29945:0;29948:0;29947:0;29949:0;29950:0;\
    29952:0;29953:0;29951:0;29955:0;29954:0;29915:0;29914:0;29917:0;29916:0;29918:0;29921:0;29919:\
    0;29920:0;29923:0;29922:0;29925:0;29924:0;29927:0;29926:0;29928:0;29929:0;29932:0;29930:0;2993\
    1:0;29934:0;29933:0;29957:0;29956:0;29959:0;29958:0;29960:0;29963:0;29964:0;29961:0;29962:0;29\
    966:0;29965:0;29968:0;29967:0;29970:0;29969:0;29971:0;29972:0;29975:0;29976:0;29973:0;29974:0;\
    29978:0;29977:0"

/-- The route validity condition for a column of row 249. -/
abbrev RouteRow249Check (j : Fin 90) : Prop :=
  let route := (RouteRow249[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (249, 249 + j.val) = true

theorem RouteRow249OK : ∀ j : Fin 90, RouteRow249Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 90) RouteRow249 (fun k route =>
    routeWithLookup 249 (249 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 249 (249 + j.val) (RouteRow249[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 250. -/
def RouteRow250 : Array (Route 1) := singleRoutes% "30322:0;30323:0;31229:;31230:;30324:0;30409:0;\
    30408:0;30411:0;30410:0;30412:0;30414:0;30413:0;30416:0;30415:0;30418:0;30417:0;30420:0;30419:\
    0;30421:0;30422:0;30424:0;30423:0;30426:0;30425:0;30449:0;30448:0;30451:0;30450:0;30452:0;3045\
    4:0;30455:0;30453:0;30457:0;30456:0;30459:0;30458:0;30461:0;30460:0;30462:0;30463:0;30465:0;30\
    466:0;30464:0;30468:0;30467:0;30428:0;30427:0;30430:0;30429:0;30431:0;30434:0;30432:0;30433:0;\
    30436:0;30435:0;30438:0;30437:0;30440:0;30439:0;30441:0;30442:0;30445:0;30443:0;30444:0;30447:\
    0;30446:0;30470:0;30469:0;30472:0;30471:0;30473:0;30476:0;30477:0;30474:0;30475:0;30479:0;3047\
    8:0;30481:0;30480:0;30483:0;30482:0;30484:0;30485:0;30488:0;30489:0;30486:0;30487:0;30491:0;30\
    490:0"

/-- The route validity condition for a column of row 250. -/
abbrev RouteRow250Check (j : Fin 89) : Prop :=
  let route := (RouteRow250[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (250, 250 + j.val) = true

theorem RouteRow250OK : ∀ j : Fin 89, RouteRow250Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 89) RouteRow250 (fun k route =>
    routeWithLookup 250 (250 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 250 (250 + j.val) (RouteRow250[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 251. -/
def RouteRow251 : Array (Route 1) := singleRoutes% "30492:0;31231:;31232:;30493:0;30578:0;30577:0;\
    30580:0;30579:0;30581:0;30583:0;30582:0;30585:0;30584:0;30587:0;30586:0;30589:0;30588:0;30590:\
    0;30591:0;30593:0;30592:0;30595:0;30594:0;30618:0;30617:0;30620:0;30619:0;30621:0;30623:0;3062\
    4:0;30622:0;30626:0;30625:0;30628:0;30627:0;30630:0;30629:0;30631:0;30632:0;30634:0;30635:0;30\
    633:0;30637:0;30636:0;30597:0;30596:0;30599:0;30598:0;30600:0;30603:0;30601:0;30602:0;30605:0;\
    30604:0;30607:0;30606:0;30609:0;30608:0;30610:0;30611:0;30614:0;30612:0;30613:0;30616:0;30615:\
    0;30639:0;30638:0;30641:0;30640:0;30642:0;30645:0;30646:0;30643:0;30644:0;30648:0;30647:0;3065\
    0:0;30649:0;30652:0;30651:0;30653:0;30654:0;30657:0;30658:0;30655:0;30656:0;30660:0;30659:0"

/-- The route validity condition for a column of row 251. -/
abbrev RouteRow251Check (j : Fin 88) : Prop :=
  let route := (RouteRow251[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (251, 251 + j.val) = true

theorem RouteRow251OK : ∀ j : Fin 88, RouteRow251Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 88) RouteRow251 (fun k route =>
    routeWithLookup 251 (251 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 251 (251 + j.val) (RouteRow251[j.val]?.getD default))).mpr checked

end EN.Certificate.ReplayFlagActions.Block345

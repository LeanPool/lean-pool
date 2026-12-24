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

/-! Check the stored routes for rows 228 through 239 of block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The flag-action routes for row index 228. -/
def RouteRow228 : Array (Route 1) := singleRoutes% "22066:0;22067:0;22070:0;22068:0;22069:0;22071:\
    0;22092:0;22091:0;22094:0;22093:0;22095:0;22098:0;22099:0;22096:0;22097:0;22100:0;22102:0;2210\
    1:0;22104:0;22103:0;22105:0;22106:0;22109:0;22110:0;22107:0;22108:0;22111:0;22196:0;22195:0;22\
    198:0;22197:0;22199:0;22201:0;22200:0;22203:0;22202:0;22205:0;22204:0;22207:0;22206:0;22208:0;\
    22209:0;22211:0;22210:0;22213:0;22212:0;22236:0;22235:0;22238:0;22237:0;22239:0;22241:0;22242:\
    0;22240:0;22244:0;22243:0;22246:0;22245:0;22248:0;22247:0;22249:0;22250:0;22252:0;22253:0;2225\
    1:0;22255:0;22254:0;22215:0;22214:0;22217:0;22216:0;22218:0;22221:0;22219:0;22220:0;22223:0;22\
    222:0;22225:0;22224:0;22227:0;22226:0;22228:0;22229:0;22232:0;22230:0;22231:0;22234:0;22233:0;\
    22257:0;22256:0;22259:0;22258:0;22260:0;22263:0;22264:0;22261:0;22262:0;22266:0;22265:0;22268:\
    0;22267:0;22270:0;22269:0;22271:0;22272:0;22275:0;22276:0;22273:0;22274:0;22278:0;22277:0"

/-- The route validity condition for a column of row 228. -/
abbrev RouteRow228Check (j : Fin 111) : Prop :=
  let route := (RouteRow228[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (228, 228 + j.val) = true

theorem RouteRow228OK : ∀ j : Fin 111, RouteRow228Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 111) RouteRow228 (fun k route =>
    routeWithLookup 228 (228 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 228 (228 + j.val) (RouteRow228[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 229. -/
def RouteRow229 : Array (Route 1) := singleRoutes% "22279:0;22282:0;22280:0;22281:0;22283:0;22304:\
    0;22303:0;22306:0;22305:0;22307:0;22310:0;22311:0;22308:0;22309:0;22312:0;22314:0;22313:0;2231\
    6:0;22315:0;22317:0;22318:0;22321:0;22322:0;22319:0;22320:0;22323:0;22408:0;22407:0;22410:0;22\
    409:0;22411:0;22413:0;22412:0;22415:0;22414:0;22417:0;22416:0;22419:0;22418:0;22420:0;22421:0;\
    22423:0;22422:0;22425:0;22424:0;22448:0;22447:0;22450:0;22449:0;22451:0;22453:0;22454:0;22452:\
    0;22456:0;22455:0;22458:0;22457:0;22460:0;22459:0;22461:0;22462:0;22464:0;22465:0;22463:0;2246\
    7:0;22466:0;22427:0;22426:0;22429:0;22428:0;22430:0;22433:0;22431:0;22432:0;22435:0;22434:0;22\
    437:0;22436:0;22439:0;22438:0;22440:0;22441:0;22444:0;22442:0;22443:0;22446:0;22445:0;22469:0;\
    22468:0;22471:0;22470:0;22472:0;22475:0;22476:0;22473:0;22474:0;22478:0;22477:0;22480:0;22479:\
    0;22482:0;22481:0;22483:0;22484:0;22487:0;22488:0;22485:0;22486:0;22490:0;22489:0"

/-- The route validity condition for a column of row 229. -/
abbrev RouteRow229Check (j : Fin 110) : Prop :=
  let route := (RouteRow229[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (229, 229 + j.val) = true

theorem RouteRow229OK : ∀ j : Fin 110, RouteRow229Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 110) RouteRow229 (fun k route =>
    routeWithLookup 229 (229 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 229 (229 + j.val) (RouteRow229[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 230. -/
def RouteRow230 : Array (Route 1) := singleRoutes% "22912:0;31219:;31220:;22913:0;22934:0;22933:0;\
    22936:0;22935:0;22937:0;22940:0;22941:0;22938:0;22939:0;22942:0;22944:0;22943:0;22946:0;22945:\
    0;22947:0;22948:0;22951:0;22952:0;22949:0;22950:0;22953:0;23038:0;23037:0;23040:0;23039:0;2304\
    1:0;23043:0;23042:0;23045:0;23044:0;23047:0;23046:0;23049:0;23048:0;23050:0;23051:0;23053:0;23\
    052:0;23055:0;23054:0;23078:0;23077:0;23080:0;23079:0;23081:0;23083:0;23084:0;23082:0;23086:0;\
    23085:0;23088:0;23087:0;23090:0;23089:0;23091:0;23092:0;23094:0;23095:0;23093:0;23097:0;23096:\
    0;23057:0;23056:0;23059:0;23058:0;23060:0;23063:0;23061:0;23062:0;23065:0;23064:0;23067:0;2306\
    6:0;23069:0;23068:0;23070:0;23071:0;23074:0;23072:0;23073:0;23076:0;23075:0;23099:0;23098:0;23\
    101:0;23100:0;23102:0;23105:0;23106:0;23103:0;23104:0;23108:0;23107:0;23110:0;23109:0;23112:0;\
    23111:0;23113:0;23114:0;23117:0;23118:0;23115:0;23116:0;23120:0;23119:0"

/-- The route validity condition for a column of row 230. -/
abbrev RouteRow230Check (j : Fin 109) : Prop :=
  let route := (RouteRow230[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (230, 230 + j.val) = true

theorem RouteRow230OK : ∀ j : Fin 109, RouteRow230Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 109) RouteRow230 (fun k route =>
    routeWithLookup 230 (230 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 230 (230 + j.val) (RouteRow230[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 231. -/
def RouteRow231 : Array (Route 1) := singleRoutes% "22491:0;22492:0;22494:0;22515:0;22514:0;22517:\
    0;22516:0;22518:0;22521:0;22522:0;22519:0;22520:0;22523:0;22525:0;22524:0;22527:0;22526:0;2252\
    8:0;22529:0;22532:0;22533:0;22530:0;22531:0;22534:0;22619:0;22618:0;22621:0;22620:0;22622:0;22\
    624:0;22623:0;22626:0;22625:0;22628:0;22627:0;22630:0;22629:0;22631:0;22632:0;22634:0;22633:0;\
    22636:0;22635:0;22659:0;22658:0;22661:0;22660:0;22662:0;22664:0;22665:0;22663:0;22667:0;22666:\
    0;22669:0;22668:0;22671:0;22670:0;22672:0;22673:0;22675:0;22676:0;22674:0;22678:0;22677:0;2263\
    8:0;22637:0;22640:0;22639:0;22641:0;22644:0;22642:0;22643:0;22646:0;22645:0;22648:0;22647:0;22\
    650:0;22649:0;22651:0;22652:0;22655:0;22653:0;22654:0;22657:0;22656:0;22680:0;22679:0;22682:0;\
    22681:0;22683:0;22686:0;22687:0;22684:0;22685:0;22689:0;22688:0;22691:0;22690:0;22693:0;22692:\
    0;22694:0;22695:0;22698:0;22699:0;22696:0;22697:0;22701:0;22700:0"

/-- The route validity condition for a column of row 231. -/
abbrev RouteRow231Check (j : Fin 108) : Prop :=
  let route := (RouteRow231[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (231, 231 + j.val) = true

theorem RouteRow231OK : ∀ j : Fin 108, RouteRow231Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 108) RouteRow231 (fun k route =>
    routeWithLookup 231 (231 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 231 (231 + j.val) (RouteRow231[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 232. -/
def RouteRow232 : Array (Route 1) := singleRoutes% "22702:0;22704:0;22725:0;22724:0;22727:0;22726:\
    0;22728:0;22731:0;22732:0;22729:0;22730:0;22733:0;22735:0;22734:0;22737:0;22736:0;22738:0;2273\
    9:0;22742:0;22743:0;22740:0;22741:0;22744:0;22829:0;22828:0;22831:0;22830:0;22832:0;22834:0;22\
    833:0;22836:0;22835:0;22838:0;22837:0;22840:0;22839:0;22841:0;22842:0;22844:0;22843:0;22846:0;\
    22845:0;22869:0;22868:0;22871:0;22870:0;22872:0;22874:0;22875:0;22873:0;22877:0;22876:0;22879:\
    0;22878:0;22881:0;22880:0;22882:0;22883:0;22885:0;22886:0;22884:0;22888:0;22887:0;22848:0;2284\
    7:0;22850:0;22849:0;22851:0;22854:0;22852:0;22853:0;22856:0;22855:0;22858:0;22857:0;22860:0;22\
    859:0;22861:0;22862:0;22865:0;22863:0;22864:0;22867:0;22866:0;22890:0;22889:0;22892:0;22891:0;\
    22893:0;22896:0;22897:0;22894:0;22895:0;22899:0;22898:0;22901:0;22900:0;22903:0;22902:0;22904:\
    0;22905:0;22908:0;22909:0;22906:0;22907:0;22911:0;22910:0"

/-- The route validity condition for a column of row 232. -/
abbrev RouteRow232Check (j : Fin 107) : Prop :=
  let route := (RouteRow232[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (232, 232 + j.val) = true

theorem RouteRow232OK : ∀ j : Fin 107, RouteRow232Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 107) RouteRow232 (fun k route =>
    routeWithLookup 232 (232 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 232 (232 + j.val) (RouteRow232[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 233. -/
def RouteRow233 : Array (Route 1) := singleRoutes% "23121:0;23142:0;23141:0;23144:0;23143:0;23145:\
    0;23148:0;23149:0;23146:0;23147:0;23150:0;23152:0;23151:0;23154:0;23153:0;23155:0;23156:0;2315\
    9:0;23160:0;23157:0;23158:0;23161:0;23246:0;23245:0;23248:0;23247:0;23249:0;23251:0;23250:0;23\
    253:0;23252:0;23255:0;23254:0;23257:0;23256:0;23258:0;23259:0;23261:0;23260:0;23263:0;23262:0;\
    23286:0;23285:0;23288:0;23287:0;23289:0;23291:0;23292:0;23290:0;23294:0;23293:0;23296:0;23295:\
    0;23298:0;23297:0;23299:0;23300:0;23302:0;23303:0;23301:0;23305:0;23304:0;23265:0;23264:0;2326\
    7:0;23266:0;23268:0;23271:0;23269:0;23270:0;23273:0;23272:0;23275:0;23274:0;23277:0;23276:0;23\
    278:0;23279:0;23282:0;23280:0;23281:0;23284:0;23283:0;23307:0;23306:0;23309:0;23308:0;23310:0;\
    23313:0;23314:0;23311:0;23312:0;23316:0;23315:0;23318:0;23317:0;23320:0;23319:0;23321:0;23322:\
    0;23325:0;23326:0;23323:0;23324:0;23328:0;23327:0"

/-- The route validity condition for a column of row 233. -/
abbrev RouteRow233Check (j : Fin 106) : Prop :=
  let route := (RouteRow233[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (233, 233 + j.val) = true

theorem RouteRow233OK : ∀ j : Fin 106, RouteRow233Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 106) RouteRow233 (fun k route =>
    routeWithLookup 233 (233 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 233 (233 + j.val) (RouteRow233[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 234. -/
def RouteRow234 : Array (Route 1) := singleRoutes% "27279:0;31221:;27281:0;27280:0;27282:0;27285:0;\
    27286:0;27283:0;27284:0;27287:0;27289:0;27288:0;27291:0;27290:0;27292:0;27293:0;27296:0;27297\
    :0;27294:0;27295:0;27298:0;27383:0;27382:0;27385:0;27384:0;27386:0;27388:0;27387:0;27390:0;273\
    89:0;27392:0;27391:0;27394:0;27393:0;27395:0;27396:0;27398:0;27397:0;27400:0;27399:0;27423:0;2\
    7422:0;27425:0;27424:0;27426:0;27428:0;27429:0;27427:0;27431:0;27430:0;27433:0;27432:0;27435:0;\
    27434:0;27436:0;27437:0;27439:0;27440:0;27438:0;27442:0;27441:0;27402:0;27401:0;27404:0;27403\
    :0;27405:0;27408:0;27406:0;27407:0;27410:0;27409:0;27412:0;27411:0;27414:0;27413:0;27415:0;274\
    16:0;27419:0;27417:0;27418:0;27421:0;27420:0;27444:0;27443:0;27446:0;27445:0;27447:0;27450:0;2\
    7451:0;27448:0;27449:0;27453:0;27452:0;27455:0;27454:0;27457:0;27456:0;27458:0;27459:0;27462:0;\
    27463:0;27460:0;27461:0;27465:0;27464:0"

/-- The route validity condition for a column of row 234. -/
abbrev RouteRow234Check (j : Fin 105) : Prop :=
  let route := (RouteRow234[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (234, 234 + j.val) = true

theorem RouteRow234OK : ∀ j : Fin 105, RouteRow234Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 105) RouteRow234 (fun k route =>
    routeWithLookup 234 (234 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 234 (234 + j.val) (RouteRow234[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 235. -/
def RouteRow235 : Array (Route 1) := singleRoutes% "27091:0;27094:0;27093:0;27095:0;27098:0;27099:\
    0;27096:0;27097:0;27100:0;27102:0;27101:0;27104:0;27103:0;27105:0;27106:0;27109:0;27110:0;2710\
    7:0;27108:0;27111:0;27196:0;27195:0;27198:0;27197:0;27199:0;27201:0;27200:0;27203:0;27202:0;27\
    205:0;27204:0;27207:0;27206:0;27208:0;27209:0;27211:0;27210:0;27213:0;27212:0;27236:0;27235:0;\
    27238:0;27237:0;27239:0;27241:0;27242:0;27240:0;27244:0;27243:0;27246:0;27245:0;27248:0;27247:\
    0;27249:0;27250:0;27252:0;27253:0;27251:0;27255:0;27254:0;27215:0;27214:0;27217:0;27216:0;2721\
    8:0;27221:0;27219:0;27220:0;27223:0;27222:0;27225:0;27224:0;27227:0;27226:0;27228:0;27229:0;27\
    232:0;27230:0;27231:0;27234:0;27233:0;27257:0;27256:0;27259:0;27258:0;27260:0;27263:0;27264:0;\
    27261:0;27262:0;27266:0;27265:0;27268:0;27267:0;27270:0;27269:0;27271:0;27272:0;27275:0;27276:\
    0;27273:0;27274:0;27278:0;27277:0"

/-- The route validity condition for a column of row 235. -/
abbrev RouteRow235Check (j : Fin 104) : Prop :=
  let route := (RouteRow235[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (235, 235 + j.val) = true

theorem RouteRow235OK : ∀ j : Fin 104, RouteRow235Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 104) RouteRow235 (fun k route =>
    routeWithLookup 235 (235 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 235 (235 + j.val) (RouteRow235[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 236. -/
def RouteRow236 : Array (Route 1) := singleRoutes% "27652:0;31222:;27653:0;27656:0;27657:0;27654:0;\
    27655:0;27658:0;27660:0;27659:0;27662:0;27661:0;27663:0;27664:0;27667:0;27668:0;27665:0;27666\
    :0;27669:0;27754:0;27753:0;27756:0;27755:0;27757:0;27759:0;27758:0;27761:0;27760:0;27763:0;277\
    62:0;27765:0;27764:0;27766:0;27767:0;27769:0;27768:0;27771:0;27770:0;27794:0;27793:0;27796:0;2\
    7795:0;27797:0;27799:0;27800:0;27798:0;27802:0;27801:0;27804:0;27803:0;27806:0;27805:0;27807:0;\
    27808:0;27810:0;27811:0;27809:0;27813:0;27812:0;27773:0;27772:0;27775:0;27774:0;27776:0;27779\
    :0;27777:0;27778:0;27781:0;27780:0;27783:0;27782:0;27785:0;27784:0;27786:0;27787:0;27790:0;277\
    88:0;27789:0;27792:0;27791:0;27815:0;27814:0;27817:0;27816:0;27818:0;27821:0;27822:0;27819:0;2\
    7820:0;27824:0;27823:0;27826:0;27825:0;27828:0;27827:0;27829:0;27830:0;27833:0;27834:0;27831:0;\
    27832:0;27836:0;27835:0"

/-- The route validity condition for a column of row 236. -/
abbrev RouteRow236Check (j : Fin 103) : Prop :=
  let route := (RouteRow236[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (236, 236 + j.val) = true

theorem RouteRow236OK : ∀ j : Fin 103, RouteRow236Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 103) RouteRow236 (fun k route =>
    routeWithLookup 236 (236 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 236 (236 + j.val) (RouteRow236[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 237. -/
def RouteRow237 : Array (Route 1) := singleRoutes% "27466:0;27468:0;27471:0;27472:0;27469:0;27470:\
    0;27473:0;27475:0;27474:0;27477:0;27476:0;27478:0;27479:0;27482:0;27483:0;27480:0;27481:0;2748\
    4:0;27569:0;27568:0;27571:0;27570:0;27572:0;27574:0;27573:0;27576:0;27575:0;27578:0;27577:0;27\
    580:0;27579:0;27581:0;27582:0;27584:0;27583:0;27586:0;27585:0;27609:0;27608:0;27611:0;27610:0;\
    27612:0;27614:0;27615:0;27613:0;27617:0;27616:0;27619:0;27618:0;27621:0;27620:0;27622:0;27623:\
    0;27625:0;27626:0;27624:0;27628:0;27627:0;27588:0;27587:0;27590:0;27589:0;27591:0;27594:0;2759\
    2:0;27593:0;27596:0;27595:0;27598:0;27597:0;27600:0;27599:0;27601:0;27602:0;27605:0;27603:0;27\
    604:0;27607:0;27606:0;27630:0;27629:0;27632:0;27631:0;27633:0;27636:0;27637:0;27634:0;27635:0;\
    27639:0;27638:0;27641:0;27640:0;27643:0;27642:0;27644:0;27645:0;27648:0;27649:0;27646:0;27647:\
    0;27651:0;27650:0"

/-- The route validity condition for a column of row 237. -/
abbrev RouteRow237Check (j : Fin 102) : Prop :=
  let route := (RouteRow237[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (237, 237 + j.val) = true

theorem RouteRow237OK : ∀ j : Fin 102, RouteRow237Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 102) RouteRow237 (fun k route =>
    routeWithLookup 237 (237 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 237 (237 + j.val) (RouteRow237[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 238. -/
def RouteRow238 : Array (Route 1) := singleRoutes% "27837:0;27840:0;27841:0;27838:0;27839:0;27842:\
    0;27844:0;27843:0;27846:0;27845:0;27847:0;27848:0;27851:0;27852:0;27849:0;27850:0;27853:0;2793\
    8:0;27937:0;27940:0;27939:0;27941:0;27943:0;27942:0;27945:0;27944:0;27947:0;27946:0;27949:0;27\
    948:0;27950:0;27951:0;27953:0;27952:0;27955:0;27954:0;27978:0;27977:0;27980:0;27979:0;27981:0;\
    27983:0;27984:0;27982:0;27986:0;27985:0;27988:0;27987:0;27990:0;27989:0;27991:0;27992:0;27994:\
    0;27995:0;27993:0;27997:0;27996:0;27957:0;27956:0;27959:0;27958:0;27960:0;27963:0;27961:0;2796\
    2:0;27965:0;27964:0;27967:0;27966:0;27969:0;27968:0;27970:0;27971:0;27974:0;27972:0;27973:0;27\
    976:0;27975:0;27999:0;27998:0;28001:0;28000:0;28002:0;28005:0;28006:0;28003:0;28004:0;28008:0;\
    28007:0;28010:0;28009:0;28012:0;28011:0;28013:0;28014:0;28017:0;28018:0;28015:0;28016:0;28020:\
    0;28019:0"

/-- The route validity condition for a column of row 238. -/
abbrev RouteRow238Check (j : Fin 101) : Prop :=
  let route := (RouteRow238[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (238, 238 + j.val) = true

theorem RouteRow238OK : ∀ j : Fin 101, RouteRow238Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 101) RouteRow238 (fun k route =>
    routeWithLookup 238 (238 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 238 (238 + j.val) (RouteRow238[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 239. -/
def RouteRow239 : Array (Route 1) := singleRoutes% "28386:0;28387:0;31223:;31224:;28388:0;28390:0;\
    28389:0;28392:0;28391:0;28393:0;28394:0;28397:0;28398:0;28395:0;28396:0;28399:0;28484:0;28483:\
    0;28486:0;28485:0;28487:0;28489:0;28488:0;28491:0;28490:0;28493:0;28492:0;28495:0;28494:0;2849\
    6:0;28497:0;28499:0;28498:0;28501:0;28500:0;28524:0;28523:0;28526:0;28525:0;28527:0;28529:0;28\
    530:0;28528:0;28532:0;28531:0;28534:0;28533:0;28536:0;28535:0;28537:0;28538:0;28540:0;28541:0;\
    28539:0;28543:0;28542:0;28503:0;28502:0;28505:0;28504:0;28506:0;28509:0;28507:0;28508:0;28511:\
    0;28510:0;28513:0;28512:0;28515:0;28514:0;28516:0;28517:0;28520:0;28518:0;28519:0;28522:0;2852\
    1:0;28545:0;28544:0;28547:0;28546:0;28548:0;28551:0;28552:0;28549:0;28550:0;28554:0;28553:0;28\
    556:0;28555:0;28558:0;28557:0;28559:0;28560:0;28563:0;28564:0;28561:0;28562:0;28566:0;28565:0"

/-- The route validity condition for a column of row 239. -/
abbrev RouteRow239Check (j : Fin 100) : Prop :=
  let route := (RouteRow239[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (239, 239 + j.val) = true

theorem RouteRow239OK : ∀ j : Fin 100, RouteRow239Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 100) RouteRow239 (fun k route =>
    routeWithLookup 239 (239 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 239 (239 + j.val) (RouteRow239[j.val]?.getD default))).mpr checked

end EN.Certificate.ReplayFlagActions.Block345

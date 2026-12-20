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

/-! Check the stored routes for rows 276 through 287 of block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The flag-action routes for row index 276. -/
def RouteRow276 : Array (Route 1) := singleRoutes% "32086:;32087:;32088:;32089:;32090:;32091:;3209\
    2:;32093:;32094:;32095:;32096:;32097:;32098:;32099:;32100:;32101:;32102:;32103:;32104:;32105:;\
    32106:;32107:;32108:;32109:;32110:;32111:;32112:;32113:;32114:;32115:;32116:;32117:;32118:;321\
    19:;32120:;32121:;32122:;32123:;32124:;32125:;32126:;32127:;32128:;32129:;32130:;32131:;32132:;\
    32133:;32134:;32135:;32136:;32137:;32138:;32139:;32140:;32141:;32142:;32143:;32144:;32145:;32\
    146:;32147:;32148:"

/-- The route validity condition for a column of row 276. -/
abbrev RouteRow276Check (j : Fin 63) : Prop :=
  let route := (RouteRow276[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (276, 276 + j.val) = true

theorem RouteRow276OK : ∀ j : Fin 63, RouteRow276Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 63) RouteRow276 (fun k route =>
    routeWithLookup 276 (276 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 276 (276 + j.val) (RouteRow276[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 277. -/
def RouteRow277 : Array (Route 1) := singleRoutes% "32149:;32150:;32151:;32152:;32153:;32154:;3215\
    5:;32156:;32157:;32158:;32159:;32160:;32161:;32162:;32163:;32164:;32165:;32166:;32167:;32168:;\
    32169:;32170:;32171:;32172:;32173:;32174:;32175:;32176:;32177:;32178:;32179:;32180:;32181:;321\
    82:;32183:;32184:;32185:;32186:;32187:;32188:;32189:;32190:;32191:;32192:;32193:;32194:;32195:;\
    32196:;32197:;32198:;32199:;32200:;32201:;32202:;32203:;32204:;32205:;32206:;32207:;32208:;32\
    209:;32210:"

/-- The route validity condition for a column of row 277. -/
abbrev RouteRow277Check (j : Fin 62) : Prop :=
  let route := (RouteRow277[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (277, 277 + j.val) = true

theorem RouteRow277OK : ∀ j : Fin 62, RouteRow277Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 62) RouteRow277 (fun k route =>
    routeWithLookup 277 (277 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 277 (277 + j.val) (RouteRow277[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 278. -/
def RouteRow278 : Array (Route 1) := singleRoutes% "32211:;32212:;32213:;32214:;32215:;32216:;3221\
    7:;32218:;32219:;32220:;32221:;32222:;32223:;32224:;32225:;32226:;32227:;32228:;32229:;32230:;\
    32231:;32232:;32233:;32234:;32235:;32236:;32237:;32238:;32239:;32240:;32241:;32242:;32243:;322\
    44:;32245:;32246:;32247:;32248:;32249:;32250:;32251:;32252:;32253:;32254:;32255:;32256:;32257:;\
    32258:;32259:;32260:;32261:;32262:;32263:;32264:;32265:;32266:;32267:;32268:;32269:;32270:;32\
    271:"

/-- The route validity condition for a column of row 278. -/
abbrev RouteRow278Check (j : Fin 61) : Prop :=
  let route := (RouteRow278[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (278, 278 + j.val) = true

theorem RouteRow278OK : ∀ j : Fin 61, RouteRow278Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 61) RouteRow278 (fun k route =>
    routeWithLookup 278 (278 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 278 (278 + j.val) (RouteRow278[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 279. -/
def RouteRow279 : Array (Route 1) := singleRoutes% "32272:;32273:;32274:;32275:;32276:;32277:;3227\
    8:;32279:;32280:;32281:;32282:;32283:;32284:;32285:;32286:;32287:;32288:;32289:;32290:;32291:;\
    32292:;32293:;32294:;32295:;32296:;32297:;32298:;32299:;32300:;32301:;32302:;32303:;32304:;323\
    05:;32306:;32307:;32308:;32309:;32310:;32311:;32312:;32313:;32314:;32315:;32316:;32317:;32318:;\
    32319:;32320:;32321:;32322:;32323:;32324:;32325:;32326:;32327:;32328:;32329:;32330:;32331:"

/-- The route validity condition for a column of row 279. -/
abbrev RouteRow279Check (j : Fin 60) : Prop :=
  let route := (RouteRow279[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (279, 279 + j.val) = true

theorem RouteRow279OK : ∀ j : Fin 60, RouteRow279Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 60) RouteRow279 (fun k route =>
    routeWithLookup 279 (279 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 279 (279 + j.val) (RouteRow279[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 280. -/
def RouteRow280 : Array (Route 1) := singleRoutes% "32332:;32333:;32334:;32335:;32336:;32337:;3233\
    8:;32339:;32340:;32341:;32342:;32343:;32344:;32345:;32346:;32347:;32348:;32349:;32350:;32351:;\
    32352:;32353:;32354:;32355:;32356:;32357:;32358:;32359:;32360:;32361:;32362:;32363:;32364:;323\
    65:;32366:;32367:;32368:;32369:;32370:;32371:;32372:;32373:;32374:;32375:;32376:;32377:;32378:;\
    32379:;32380:;32381:;32382:;32383:;32384:;32385:;32386:;32387:;32388:;32389:;32390:"

/-- The route validity condition for a column of row 280. -/
abbrev RouteRow280Check (j : Fin 59) : Prop :=
  let route := (RouteRow280[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (280, 280 + j.val) = true

theorem RouteRow280OK : ∀ j : Fin 59, RouteRow280Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 59) RouteRow280 (fun k route =>
    routeWithLookup 280 (280 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 280 (280 + j.val) (RouteRow280[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 281. -/
def RouteRow281 : Array (Route 1) := singleRoutes% "32391:;32392:;32393:;32394:;32395:;32396:;3239\
    7:;32398:;32399:;32400:;32401:;32402:;32403:;32404:;32405:;32406:;32407:;32408:;32409:;32410:;\
    32411:;32412:;32413:;32414:;32415:;32416:;32417:;32418:;32419:;32420:;32421:;32422:;32423:;324\
    24:;32425:;32426:;32427:;32428:;32429:;32430:;32431:;32432:;32433:;32434:;32435:;32436:;32437:;\
    32438:;32439:;32440:;32441:;32442:;32443:;32444:;32445:;32446:;32447:;32448:"

/-- The route validity condition for a column of row 281. -/
abbrev RouteRow281Check (j : Fin 58) : Prop :=
  let route := (RouteRow281[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (281, 281 + j.val) = true

theorem RouteRow281OK : ∀ j : Fin 58, RouteRow281Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 58) RouteRow281 (fun k route =>
    routeWithLookup 281 (281 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 281 (281 + j.val) (RouteRow281[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 282. -/
def RouteRow282 : Array (Route 1) := singleRoutes% "32449:;32450:;32451:;32452:;32453:;32454:;3245\
    5:;32456:;32457:;32458:;32459:;32460:;32461:;32462:;32463:;32464:;32465:;32466:;32467:;32468:;\
    32469:;32470:;32471:;32472:;32473:;32474:;32475:;32476:;32477:;32478:;32479:;32480:;32481:;324\
    82:;32483:;32484:;32485:;32486:;32487:;32488:;32489:;32490:;32491:;32492:;32493:;32494:;32495:;\
    32496:;32497:;32498:;32499:;32500:;32501:;32502:;32503:;32504:;32505:"

/-- The route validity condition for a column of row 282. -/
abbrev RouteRow282Check (j : Fin 57) : Prop :=
  let route := (RouteRow282[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (282, 282 + j.val) = true

theorem RouteRow282OK : ∀ j : Fin 57, RouteRow282Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 57) RouteRow282 (fun k route =>
    routeWithLookup 282 (282 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 282 (282 + j.val) (RouteRow282[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 283. -/
def RouteRow283 : Array (Route 1) := singleRoutes% "32506:;32507:;32508:;32509:;32510:;32511:;3251\
    2:;32513:;32514:;32515:;32516:;32517:;32518:;32519:;32520:;32521:;32522:;32523:;32524:;32525:;\
    32526:;32527:;32528:;32529:;32530:;32531:;32532:;32533:;32534:;32535:;32536:;32537:;32538:;325\
    39:;32540:;32541:;32542:;32543:;32544:;32545:;32546:;32547:;32548:;32549:;32550:;32551:;32552:;\
    32553:;32554:;32555:;32556:;32557:;32558:;32559:;32560:;32561:"

/-- The route validity condition for a column of row 283. -/
abbrev RouteRow283Check (j : Fin 56) : Prop :=
  let route := (RouteRow283[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (283, 283 + j.val) = true

theorem RouteRow283OK : ∀ j : Fin 56, RouteRow283Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 56) RouteRow283 (fun k route =>
    routeWithLookup 283 (283 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 283 (283 + j.val) (RouteRow283[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 284. -/
def RouteRow284 : Array (Route 1) := singleRoutes% "32562:;32563:;32564:;32565:;32566:;32567:;3256\
    8:;32569:;32570:;32571:;32572:;32573:;32574:;32575:;32576:;32577:;32578:;32579:;32580:;32581:;\
    32582:;32583:;32584:;32585:;32586:;32587:;32588:;32589:;32590:;32591:;32592:;32593:;32594:;325\
    95:;32596:;32597:;32598:;32599:;32600:;32601:;32602:;32603:;32604:;32605:;32606:;32607:;32608:;\
    32609:;32610:;32611:;32612:;32613:;32614:;32615:;32616:"

/-- The route validity condition for a column of row 284. -/
abbrev RouteRow284Check (j : Fin 55) : Prop :=
  let route := (RouteRow284[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (284, 284 + j.val) = true

theorem RouteRow284OK : ∀ j : Fin 55, RouteRow284Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 55) RouteRow284 (fun k route =>
    routeWithLookup 284 (284 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 284 (284 + j.val) (RouteRow284[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 285. -/
def RouteRow285 : Array (Route 1) := singleRoutes% "32617:;32618:;32619:;32620:;32621:;32622:;3262\
    3:;32624:;32625:;32626:;32627:;32628:;32629:;32630:;32631:;32632:;32633:;32634:;32635:;32636:;\
    32637:;32638:;32639:;32640:;32641:;32642:;32643:;32644:;32645:;32646:;32647:;32648:;32649:;326\
    50:;32651:;32652:;32653:;32654:;32655:;32656:;32657:;32658:;32659:;32660:;32661:;32662:;32663:;\
    32664:;32665:;32666:;32667:;32668:;32669:;32670:"

/-- The route validity condition for a column of row 285. -/
abbrev RouteRow285Check (j : Fin 54) : Prop :=
  let route := (RouteRow285[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (285, 285 + j.val) = true

theorem RouteRow285OK : ∀ j : Fin 54, RouteRow285Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 54) RouteRow285 (fun k route =>
    routeWithLookup 285 (285 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 285 (285 + j.val) (RouteRow285[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 286. -/
def RouteRow286 : Array (Route 1) := singleRoutes% "32671:;32672:;32673:;32674:;32675:;32676:;3267\
    7:;32678:;32679:;32680:;32681:;32682:;32683:;32684:;32685:;32686:;32687:;32688:;32689:;32690:;\
    32691:;32692:;32693:;32694:;32695:;32696:;32697:;32698:;32699:;32700:;32701:;32702:;32703:;327\
    04:;32705:;32706:;32707:;32708:;32709:;32710:;32711:;32712:;32713:;32714:;32715:;32716:;32717:;\
    32718:;32719:;32720:;32721:;32722:;32723:"

/-- The route validity condition for a column of row 286. -/
abbrev RouteRow286Check (j : Fin 53) : Prop :=
  let route := (RouteRow286[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (286, 286 + j.val) = true

theorem RouteRow286OK : ∀ j : Fin 53, RouteRow286Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 53) RouteRow286 (fun k route =>
    routeWithLookup 286 (286 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 286 (286 + j.val) (RouteRow286[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 287. -/
def RouteRow287 : Array (Route 1) := singleRoutes% "32724:;32725:;32726:;32727:;32728:;32729:;3273\
    0:;32731:;32732:;32733:;32734:;32735:;32736:;32737:;32738:;32739:;32740:;32741:;32742:;32743:;\
    32744:;32745:;32746:;32747:;32748:;32749:;32750:;32751:;32752:;32753:;32754:;32755:;32756:;327\
    57:;32758:;32759:;32760:;32761:;32762:;32763:;32764:;32765:;32766:;32767:;32768:;32769:;32770:;\
    32771:;32772:;32773:;32774:;32775:"

/-- The route validity condition for a column of row 287. -/
abbrev RouteRow287Check (j : Fin 52) : Prop :=
  let route := (RouteRow287[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (287, 287 + j.val) = true

theorem RouteRow287OK : ∀ j : Fin 52, RouteRow287Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 52) RouteRow287 (fun k route =>
    routeWithLookup 287 (287 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 287 (287 + j.val) (RouteRow287[j.val]?.getD default))).mpr checked

end EN.Certificate.ReplayFlagActions.Block345

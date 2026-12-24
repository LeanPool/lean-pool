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

/-! Check the stored routes for rows 252 through 263 of block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The flag-action routes for row index 252. -/
def RouteRow252 : Array (Route 1) := singleRoutes% "29979:0;29980:0;29983:0;30068:0;30067:0;30070:\
    0;30069:0;30071:0;30073:0;30072:0;30075:0;30074:0;30077:0;30076:0;30079:0;30078:0;30080:0;3008\
    1:0;30083:0;30082:0;30085:0;30084:0;30108:0;30107:0;30110:0;30109:0;30111:0;30113:0;30114:0;30\
    112:0;30116:0;30115:0;30118:0;30117:0;30120:0;30119:0;30121:0;30122:0;30124:0;30125:0;30123:0;\
    30127:0;30126:0;30087:0;30086:0;30089:0;30088:0;30090:0;30093:0;30091:0;30092:0;30095:0;30094:\
    0;30097:0;30096:0;30099:0;30098:0;30100:0;30101:0;30104:0;30102:0;30103:0;30106:0;30105:0;3012\
    9:0;30128:0;30131:0;30130:0;30132:0;30135:0;30136:0;30133:0;30134:0;30138:0;30137:0;30140:0;30\
    139:0;30142:0;30141:0;30143:0;30144:0;30147:0;30148:0;30145:0;30146:0;30150:0;30149:0"

/-- The route validity condition for a column of row 252. -/
abbrev RouteRow252Check (j : Fin 87) : Prop :=
  let route := (RouteRow252[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (252, 252 + j.val) = true

theorem RouteRow252OK : ∀ j : Fin 87, RouteRow252Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 87) RouteRow252 (fun k route =>
    routeWithLookup 252 (252 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 252 (252 + j.val) (RouteRow252[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 253. -/
def RouteRow253 : Array (Route 1) := singleRoutes% "30151:0;30154:0;30239:0;30238:0;30241:0;30240:\
    0;30242:0;30244:0;30243:0;30246:0;30245:0;30248:0;30247:0;30250:0;30249:0;30251:0;30252:0;3025\
    4:0;30253:0;30256:0;30255:0;30279:0;30278:0;30281:0;30280:0;30282:0;30284:0;30285:0;30283:0;30\
    287:0;30286:0;30289:0;30288:0;30291:0;30290:0;30292:0;30293:0;30295:0;30296:0;30294:0;30298:0;\
    30297:0;30258:0;30257:0;30260:0;30259:0;30261:0;30264:0;30262:0;30263:0;30266:0;30265:0;30268:\
    0;30267:0;30270:0;30269:0;30271:0;30272:0;30275:0;30273:0;30274:0;30277:0;30276:0;30300:0;3029\
    9:0;30302:0;30301:0;30303:0;30306:0;30307:0;30304:0;30305:0;30309:0;30308:0;30311:0;30310:0;30\
    313:0;30312:0;30314:0;30315:0;30318:0;30319:0;30316:0;30317:0;30321:0;30320:0"

/-- The route validity condition for a column of row 253. -/
abbrev RouteRow253Check (j : Fin 86) : Prop :=
  let route := (RouteRow253[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (253, 253 + j.val) = true

theorem RouteRow253OK : ∀ j : Fin 86, RouteRow253Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 86) RouteRow253 (fun k route =>
    routeWithLookup 253 (253 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 253 (253 + j.val) (RouteRow253[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 254. -/
def RouteRow254 : Array (Route 1) := singleRoutes% "30661:0;30746:0;30745:0;30748:0;30747:0;30749:\
    0;30751:0;30750:0;30753:0;30752:0;30755:0;30754:0;30757:0;30756:0;30758:0;30759:0;30761:0;3076\
    0:0;30763:0;30762:0;30786:0;30785:0;30788:0;30787:0;30789:0;30791:0;30792:0;30790:0;30794:0;30\
    793:0;30796:0;30795:0;30798:0;30797:0;30799:0;30800:0;30802:0;30803:0;30801:0;30805:0;30804:0;\
    30765:0;30764:0;30767:0;30766:0;30768:0;30771:0;30769:0;30770:0;30773:0;30772:0;30775:0;30774:\
    0;30777:0;30776:0;30778:0;30779:0;30782:0;30780:0;30781:0;30784:0;30783:0;30807:0;30806:0;3080\
    9:0;30808:0;30810:0;30813:0;30814:0;30811:0;30812:0;30816:0;30815:0;30818:0;30817:0;30820:0;30\
    819:0;30821:0;30822:0;30825:0;30826:0;30823:0;30824:0;30828:0;30827:0"

/-- The route validity condition for a column of row 254. -/
abbrev RouteRow254Check (j : Fin 85) : Prop :=
  let route := (RouteRow254[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (254, 254 + j.val) = true

theorem RouteRow254OK : ∀ j : Fin 85, RouteRow254Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 85) RouteRow254 (fun k route =>
    routeWithLookup 254 (254 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 254 (254 + j.val) (RouteRow254[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 255. -/
def RouteRow255 : Array (Route 1) := singleRoutes% "31233:;31234:;31235:;31236:;31237:;31238:;3123\
    9:;31240:;31241:;31242:;31243:;31244:;31245:;31246:;31247:;31248:;31249:;31250:;31251:;31252:;\
    31253:;31254:;31255:;31256:;31257:;31258:;31259:;31260:;31261:;31262:;31263:;31264:;31265:;312\
    66:;31267:;31268:;31269:;31270:;31271:;31272:;31273:;31274:;31275:;31276:;31277:;31278:;31279:;\
    31280:;31281:;31282:;31283:;31284:;31285:;31286:;31287:;31288:;31289:;31290:;31291:;31292:;31\
    293:;31294:;31295:;31296:;31297:;31298:;31299:;31300:;31301:;31302:;31303:;31304:;31305:;31306\
    :;31307:;31308:;31309:;31310:;31311:;31312:;31313:;31314:;31315:;31316:"

/-- The route validity condition for a column of row 255. -/
abbrev RouteRow255Check (j : Fin 84) : Prop :=
  let route := (RouteRow255[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (255, 255 + j.val) = true

theorem RouteRow255OK : ∀ j : Fin 84, RouteRow255Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 84) RouteRow255 (fun k route =>
    routeWithLookup 255 (255 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 255 (255 + j.val) (RouteRow255[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 256. -/
def RouteRow256 : Array (Route 1) := singleRoutes% "31233:0;31236:0;31235:0;31237:0;31239:0;31238:\
    0;31241:0;31240:0;31243:0;31242:0;31245:0;31244:0;31246:0;31247:0;31249:0;31248:0;31251:0;3125\
    0:0;31274:0;31273:0;31276:0;31275:0;31277:0;31279:0;31280:0;31278:0;31282:0;31281:0;31284:0;31\
    283:0;31286:0;31285:0;31287:0;31288:0;31290:0;31291:0;31289:0;31293:0;31292:0;31253:0;31252:0;\
    31255:0;31254:0;31256:0;31259:0;31257:0;31258:0;31261:0;31260:0;31263:0;31262:0;31265:0;31264:\
    0;31266:0;31267:0;31270:0;31268:0;31269:0;31272:0;31271:0;31295:0;31294:0;31297:0;31296:0;3129\
    8:0;31301:0;31302:0;31299:0;31300:0;31304:0;31303:0;31306:0;31305:0;31308:0;31307:0;31309:0;31\
    310:0;31313:0;31314:0;31311:0;31312:0;31316:0;31315:0"

/-- The route validity condition for a column of row 256. -/
abbrev RouteRow256Check (j : Fin 83) : Prop :=
  let route := (RouteRow256[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (256, 256 + j.val) = true

theorem RouteRow256OK : ∀ j : Fin 83, RouteRow256Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 83) RouteRow256 (fun k route =>
    routeWithLookup 256 (256 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 256 (256 + j.val) (RouteRow256[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 257. -/
def RouteRow257 : Array (Route 1) := singleRoutes% "31317:;31318:;31319:;31320:;31321:;31322:;3132\
    3:;31324:;31325:;31326:;31327:;31328:;31329:;31330:;31331:;31332:;31333:;31334:;31335:;31336:;\
    31337:;31338:;31339:;31340:;31341:;31342:;31343:;31344:;31345:;31346:;31347:;31348:;31349:;313\
    50:;31351:;31352:;31353:;31354:;31355:;31356:;31357:;31358:;31359:;31360:;31361:;31362:;31363:;\
    31364:;31365:;31366:;31367:;31368:;31369:;31370:;31371:;31372:;31373:;31374:;31375:;31376:;31\
    377:;31378:;31379:;31380:;31381:;31382:;31383:;31384:;31385:;31386:;31387:;31388:;31389:;31390\
    :;31391:;31392:;31393:;31394:;31395:;31396:;31397:;31398:"

/-- The route validity condition for a column of row 257. -/
abbrev RouteRow257Check (j : Fin 82) : Prop :=
  let route := (RouteRow257[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (257, 257 + j.val) = true

theorem RouteRow257OK : ∀ j : Fin 82, RouteRow257Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 82) RouteRow257 (fun k route =>
    routeWithLookup 257 (257 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 257 (257 + j.val) (RouteRow257[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 258. -/
def RouteRow258 : Array (Route 1) := singleRoutes% "31317:0;31319:0;31321:0;31320:0;31323:0;31322:\
    0;31325:0;31324:0;31327:0;31326:0;31328:0;31329:0;31331:0;31330:0;31333:0;31332:0;31356:0;3135\
    5:0;31358:0;31357:0;31359:0;31361:0;31362:0;31360:0;31364:0;31363:0;31366:0;31365:0;31368:0;31\
    367:0;31369:0;31370:0;31372:0;31373:0;31371:0;31375:0;31374:0;31335:0;31334:0;31337:0;31336:0;\
    31338:0;31341:0;31339:0;31340:0;31343:0;31342:0;31345:0;31344:0;31347:0;31346:0;31348:0;31349:\
    0;31352:0;31350:0;31351:0;31354:0;31353:0;31377:0;31376:0;31379:0;31378:0;31380:0;31383:0;3138\
    4:0;31381:0;31382:0;31386:0;31385:0;31388:0;31387:0;31390:0;31389:0;31391:0;31392:0;31395:0;31\
    396:0;31393:0;31394:0;31398:0;31397:0"

/-- The route validity condition for a column of row 258. -/
abbrev RouteRow258Check (j : Fin 81) : Prop :=
  let route := (RouteRow258[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (258, 258 + j.val) = true

theorem RouteRow258OK : ∀ j : Fin 81, RouteRow258Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 81) RouteRow258 (fun k route =>
    routeWithLookup 258 (258 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 258 (258 + j.val) (RouteRow258[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 259. -/
def RouteRow259 : Array (Route 1) := singleRoutes% "31399:;31400:;31400:0;31401:;31401:0;31402:;31\
    402:0;31403:;31403:0;31404:;31405:;31406:;31406:0;31407:;31407:0;31408:;31409:;31410:;31411:;3\
    1412:;31413:;31414:;31415:;31416:;31417:;31418:;31419:;31420:;31421:;31422:;31423:;31424:;3142\
    5:;31426:;31427:;31428:;31409:0;31408:0;31411:0;31410:0;31412:0;31415:0;31413:0;31414:0;31417:\
    0;31416:0;31419:0;31418:0;31421:0;31420:0;31422:0;31423:0;31426:0;31424:0;31425:0;31428:0;3142\
    7:0;31429:;31429:0;31430:;31430:0;31431:;31432:;31433:;31432:0;31433:0;31434:;31434:0;31435:;3\
    1435:0;31436:;31436:0;31437:;31438:;31439:;31440:;31439:0;31440:0;31441:;31441:0"

/-- The route validity condition for a column of row 259. -/
abbrev RouteRow259Check (j : Fin 80) : Prop :=
  let route := (RouteRow259[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (259, 259 + j.val) = true

theorem RouteRow259OK : ∀ j : Fin 80, RouteRow259Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 80) RouteRow259 (fun k route =>
    routeWithLookup 259 (259 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 259 (259 + j.val) (RouteRow259[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 260. -/
def RouteRow260 : Array (Route 1) := singleRoutes% "31442:;31443:;31444:;31445:;31446:;31447:;3144\
    8:;31449:;31450:;31451:;31452:;31453:;31454:;31455:;31456:;31457:;31458:;31459:;31460:;31461:;\
    31462:;31463:;31464:;31465:;31466:;31467:;31468:;31469:;31470:;31471:;31472:;31473:;31474:;314\
    75:;31476:;31477:;31478:;31479:;31480:;31481:;31482:;31483:;31484:;31485:;31486:;31487:;31488:;\
    31489:;31490:;31491:;31492:;31493:;31494:;31495:;31496:;31497:;31498:;31499:;31500:;31501:;31\
    502:;31503:;31504:;31505:;31506:;31507:;31508:;31509:;31510:;31511:;31512:;31513:;31514:;31515\
    :;31516:;31517:;31518:;31519:;31520:"

/-- The route validity condition for a column of row 260. -/
abbrev RouteRow260Check (j : Fin 79) : Prop :=
  let route := (RouteRow260[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (260, 260 + j.val) = true

theorem RouteRow260OK : ∀ j : Fin 79, RouteRow260Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 79) RouteRow260 (fun k route =>
    routeWithLookup 260 (260 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 260 (260 + j.val) (RouteRow260[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 261. -/
def RouteRow261 : Array (Route 1) := singleRoutes% "31442:0;31445:0;31444:0;31447:0;31446:0;31449:\
    0;31448:0;31450:0;31451:0;31453:0;31452:0;31455:0;31454:0;31478:0;31477:0;31480:0;31479:0;3148\
    1:0;31483:0;31484:0;31482:0;31486:0;31485:0;31488:0;31487:0;31490:0;31489:0;31491:0;31492:0;31\
    494:0;31495:0;31493:0;31497:0;31496:0;31457:0;31456:0;31459:0;31458:0;31460:0;31463:0;31461:0;\
    31462:0;31465:0;31464:0;31467:0;31466:0;31469:0;31468:0;31470:0;31471:0;31474:0;31472:0;31473:\
    0;31476:0;31475:0;31499:0;31498:0;31501:0;31500:0;31502:0;31505:0;31506:0;31503:0;31504:0;3150\
    8:0;31507:0;31510:0;31509:0;31512:0;31511:0;31513:0;31514:0;31517:0;31518:0;31515:0;31516:0;31\
    520:0;31519:0"

/-- The route validity condition for a column of row 261. -/
abbrev RouteRow261Check (j : Fin 78) : Prop :=
  let route := (RouteRow261[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (261, 261 + j.val) = true

theorem RouteRow261OK : ∀ j : Fin 78, RouteRow261Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 78) RouteRow261 (fun k route =>
    routeWithLookup 261 (261 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 261 (261 + j.val) (RouteRow261[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 262. -/
def RouteRow262 : Array (Route 1) := singleRoutes% "31521:;31522:;31523:;31524:;31525:;31526:;3152\
    7:;31528:;31529:;31530:;31531:;31532:;31533:;31534:;31535:;31536:;31537:;31538:;31539:;31540:;\
    31541:;31542:;31543:;31544:;31545:;31546:;31547:;31548:;31549:;31550:;31551:;31552:;31553:;315\
    54:;31555:;31556:;31557:;31558:;31559:;31560:;31561:;31562:;31563:;31564:;31565:;31566:;31567:;\
    31568:;31569:;31570:;31571:;31572:;31573:;31574:;31575:;31576:;31577:;31578:;31579:;31580:;31\
    581:;31582:;31583:;31584:;31585:;31586:;31587:;31588:;31589:;31590:;31591:;31592:;31593:;31594\
    :;31595:;31596:;31597:"

/-- The route validity condition for a column of row 262. -/
abbrev RouteRow262Check (j : Fin 77) : Prop :=
  let route := (RouteRow262[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (262, 262 + j.val) = true

theorem RouteRow262OK : ∀ j : Fin 77, RouteRow262Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 77) RouteRow262 (fun k route =>
    routeWithLookup 262 (262 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 262 (262 + j.val) (RouteRow262[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 263. -/
def RouteRow263 : Array (Route 1) := singleRoutes% "31521:0;31524:0;31523:0;31526:0;31525:0;31527:\
    0;31528:0;31530:0;31529:0;31532:0;31531:0;31555:0;31554:0;31557:0;31556:0;31558:0;31560:0;3156\
    1:0;31559:0;31563:0;31562:0;31565:0;31564:0;31567:0;31566:0;31568:0;31569:0;31571:0;31572:0;31\
    570:0;31574:0;31573:0;31534:0;31533:0;31536:0;31535:0;31537:0;31540:0;31538:0;31539:0;31542:0;\
    31541:0;31544:0;31543:0;31546:0;31545:0;31547:0;31548:0;31551:0;31549:0;31550:0;31553:0;31552:\
    0;31576:0;31575:0;31578:0;31577:0;31579:0;31582:0;31583:0;31580:0;31581:0;31585:0;31584:0;3158\
    7:0;31586:0;31589:0;31588:0;31590:0;31591:0;31594:0;31595:0;31592:0;31593:0;31597:0;31596:0"

/-- The route validity condition for a column of row 263. -/
abbrev RouteRow263Check (j : Fin 76) : Prop :=
  let route := (RouteRow263[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (263, 263 + j.val) = true

theorem RouteRow263OK : ∀ j : Fin 76, RouteRow263Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 76) RouteRow263 (fun k route =>
    routeWithLookup 263 (263 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 263 (263 + j.val) (RouteRow263[j.val]?.getD default))).mpr checked

end EN.Certificate.ReplayFlagActions.Block345

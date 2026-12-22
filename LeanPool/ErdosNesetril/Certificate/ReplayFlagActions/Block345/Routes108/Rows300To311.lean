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

/-! Check the stored routes for rows 300 through 311 of block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The flag-action routes for row index 300. -/
def RouteRow300 : Array (Route 1) := singleRoutes% "32391:0;33114:;33115:;32393:0;32392:0;32395:0;\
    32394:0;32397:0;32396:0;32398:0;32399:0;32402:0;32400:0;32401:0;32404:0;32403:0;32427:0;32426:\
    0;32429:0;32428:0;32430:0;32433:0;32434:0;32431:0;32432:0;32436:0;32435:0;32438:0;32437:0;3244\
    0:0;32439:0;32441:0;32442:0;32445:0;32446:0;32443:0;32444:0;32448:0;32447:0"

/-- The route validity condition for a column of row 300. -/
abbrev RouteRow300Check (j : Fin 39) : Prop :=
  let route := (RouteRow300[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (300, 300 + j.val) = true

theorem RouteRow300OK : ∀ j : Fin 39, RouteRow300Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 39) RouteRow300 (fun k route =>
    routeWithLookup 300 (300 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 300 (300 + j.val) (RouteRow300[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 301. -/
def RouteRow301 : Array (Route 1) := singleRoutes% "32272:0;32273:0;32276:0;32275:0;32278:0;32277:\
    0;32280:0;32279:0;32281:0;32282:0;32285:0;32283:0;32284:0;32287:0;32286:0;32310:0;32309:0;3231\
    2:0;32311:0;32313:0;32316:0;32317:0;32314:0;32315:0;32319:0;32318:0;32321:0;32320:0;32323:0;32\
    322:0;32324:0;32325:0;32328:0;32329:0;32326:0;32327:0;32331:0;32330:0"

/-- The route validity condition for a column of row 301. -/
abbrev RouteRow301Check (j : Fin 38) : Prop :=
  let route := (RouteRow301[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (301, 301 + j.val) = true

theorem RouteRow301OK : ∀ j : Fin 38, RouteRow301Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 38) RouteRow301 (fun k route =>
    routeWithLookup 301 (301 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 301 (301 + j.val) (RouteRow301[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 302. -/
def RouteRow302 : Array (Route 1) := singleRoutes% "32332:0;32335:0;32334:0;32337:0;32336:0;32339:\
    0;32338:0;32340:0;32341:0;32344:0;32342:0;32343:0;32346:0;32345:0;32369:0;32368:0;32371:0;3237\
    0:0;32372:0;32375:0;32376:0;32373:0;32374:0;32378:0;32377:0;32380:0;32379:0;32382:0;32381:0;32\
    383:0;32384:0;32387:0;32388:0;32385:0;32386:0;32390:0;32389:0"

/-- The route validity condition for a column of row 302. -/
abbrev RouteRow302Check (j : Fin 37) : Prop :=
  let route := (RouteRow302[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (302, 302 + j.val) = true

theorem RouteRow302OK : ∀ j : Fin 37, RouteRow302Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 37) RouteRow302 (fun k route =>
    routeWithLookup 302 (302 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 302 (302 + j.val) (RouteRow302[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 303. -/
def RouteRow303 : Array (Route 1) := singleRoutes% "32506:0;33116:;32508:0;32507:0;32510:0;32509:0;\
    32511:0;32512:0;32515:0;32513:0;32514:0;32517:0;32516:0;32540:0;32539:0;32542:0;32541:0;32543\
    :0;32546:0;32547:0;32544:0;32545:0;32549:0;32548:0;32551:0;32550:0;32553:0;32552:0;32554:0;325\
    55:0;32558:0;32559:0;32556:0;32557:0;32561:0;32560:0"

/-- The route validity condition for a column of row 303. -/
abbrev RouteRow303Check (j : Fin 36) : Prop :=
  let route := (RouteRow303[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (303, 303 + j.val) = true

theorem RouteRow303OK : ∀ j : Fin 36, RouteRow303Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 36) RouteRow303 (fun k route =>
    routeWithLookup 303 (303 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 303 (303 + j.val) (RouteRow303[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 304. -/
def RouteRow304 : Array (Route 1) := singleRoutes% "32449:0;32452:0;32451:0;32454:0;32453:0;32455:\
    0;32456:0;32459:0;32457:0;32458:0;32461:0;32460:0;32484:0;32483:0;32486:0;32485:0;32487:0;3249\
    0:0;32491:0;32488:0;32489:0;32493:0;32492:0;32495:0;32494:0;32497:0;32496:0;32498:0;32499:0;32\
    502:0;32503:0;32500:0;32501:0;32505:0;32504:0"

/-- The route validity condition for a column of row 304. -/
abbrev RouteRow304Check (j : Fin 35) : Prop :=
  let route := (RouteRow304[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (304, 304 + j.val) = true

theorem RouteRow304OK : ∀ j : Fin 35, RouteRow304Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 35) RouteRow304 (fun k route =>
    routeWithLookup 304 (304 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 304 (304 + j.val) (RouteRow304[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 305. -/
def RouteRow305 : Array (Route 1) := singleRoutes% "32617:0;33117:;32619:0;32618:0;32620:0;32621:0;\
    32624:0;32622:0;32623:0;32626:0;32625:0;32649:0;32648:0;32651:0;32650:0;32652:0;32655:0;32656\
    :0;32653:0;32654:0;32658:0;32657:0;32660:0;32659:0;32662:0;32661:0;32663:0;32664:0;32667:0;326\
    68:0;32665:0;32666:0;32670:0;32669:0"

/-- The route validity condition for a column of row 305. -/
abbrev RouteRow305Check (j : Fin 34) : Prop :=
  let route := (RouteRow305[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (305, 305 + j.val) = true

theorem RouteRow305OK : ∀ j : Fin 34, RouteRow305Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 34) RouteRow305 (fun k route =>
    routeWithLookup 305 (305 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 305 (305 + j.val) (RouteRow305[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 306. -/
def RouteRow306 : Array (Route 1) := singleRoutes% "32562:0;32565:0;32564:0;32566:0;32567:0;32570:\
    0;32568:0;32569:0;32572:0;32571:0;32595:0;32594:0;32597:0;32596:0;32598:0;32601:0;32602:0;3259\
    9:0;32600:0;32604:0;32603:0;32606:0;32605:0;32608:0;32607:0;32609:0;32610:0;32613:0;32614:0;32\
    611:0;32612:0;32616:0;32615:0"

/-- The route validity condition for a column of row 306. -/
abbrev RouteRow306Check (j : Fin 33) : Prop :=
  let route := (RouteRow306[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (306, 306 + j.val) = true

theorem RouteRow306OK : ∀ j : Fin 33, RouteRow306Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 33) RouteRow306 (fun k route =>
    routeWithLookup 306 (306 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 306 (306 + j.val) (RouteRow306[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 307. -/
def RouteRow307 : Array (Route 1) := singleRoutes% "32724:0;33118:;32725:0;32726:0;32729:0;32727:0;\
    32728:0;32731:0;32730:0;32754:0;32753:0;32756:0;32755:0;32757:0;32760:0;32761:0;32758:0;32759\
    :0;32763:0;32762:0;32765:0;32764:0;32767:0;32766:0;32768:0;32769:0;32772:0;32773:0;32770:0;327\
    71:0;32775:0;32774:0"

/-- The route validity condition for a column of row 307. -/
abbrev RouteRow307Check (j : Fin 32) : Prop :=
  let route := (RouteRow307[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (307, 307 + j.val) = true

theorem RouteRow307OK : ∀ j : Fin 32, RouteRow307Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 32) RouteRow307 (fun k route =>
    routeWithLookup 307 (307 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 307 (307 + j.val) (RouteRow307[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 308. -/
def RouteRow308 : Array (Route 1) := singleRoutes% "32671:0;32673:0;32674:0;32677:0;32675:0;32676:\
    0;32679:0;32678:0;32702:0;32701:0;32704:0;32703:0;32705:0;32708:0;32709:0;32706:0;32707:0;3271\
    1:0;32710:0;32713:0;32712:0;32715:0;32714:0;32716:0;32717:0;32720:0;32721:0;32718:0;32719:0;32\
    723:0;32722:0"

/-- The route validity condition for a column of row 308. -/
abbrev RouteRow308Check (j : Fin 31) : Prop :=
  let route := (RouteRow308[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (308, 308 + j.val) = true

theorem RouteRow308OK : ∀ j : Fin 31, RouteRow308Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 31) RouteRow308 (fun k route =>
    routeWithLookup 308 (308 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 308 (308 + j.val) (RouteRow308[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 309. -/
def RouteRow309 : Array (Route 1) := singleRoutes% "32776:0;32777:0;32780:0;32778:0;32779:0;32782:\
    0;32781:0;32805:0;32804:0;32807:0;32806:0;32808:0;32811:0;32812:0;32809:0;32810:0;32814:0;3281\
    3:0;32816:0;32815:0;32818:0;32817:0;32819:0;32820:0;32823:0;32824:0;32821:0;32822:0;32826:0;32\
    825:0"

/-- The route validity condition for a column of row 309. -/
abbrev RouteRow309Check (j : Fin 30) : Prop :=
  let route := (RouteRow309[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (309, 309 + j.val) = true

theorem RouteRow309OK : ∀ j : Fin 30, RouteRow309Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 30) RouteRow309 (fun k route =>
    routeWithLookup 309 (309 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 309 (309 + j.val) (RouteRow309[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 310. -/
def RouteRow310 : Array (Route 1) := singleRoutes% "32827:0;32830:0;32828:0;32829:0;32832:0;32831:\
    0;32855:0;32854:0;32857:0;32856:0;32858:0;32861:0;32862:0;32859:0;32860:0;32864:0;32863:0;3286\
    6:0;32865:0;32868:0;32867:0;32869:0;32870:0;32873:0;32874:0;32871:0;32872:0;32876:0;32875:0"

/-- The route validity condition for a column of row 310. -/
abbrev RouteRow310Check (j : Fin 29) : Prop :=
  let route := (RouteRow310[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (310, 310 + j.val) = true

theorem RouteRow310OK : ∀ j : Fin 29, RouteRow310Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 29) RouteRow310 (fun k route =>
    routeWithLookup 310 (310 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 310 (310 + j.val) (RouteRow310[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 311. -/
def RouteRow311 : Array (Route 1) := singleRoutes% "32974:0;33119:;33120:;32976:0;32975:0;32999:0;\
    32998:0;33001:0;33000:0;33002:0;33005:0;33006:0;33003:0;33004:0;33008:0;33007:0;33010:0;33009:\
    0;33012:0;33011:0;33013:0;33014:0;33017:0;33018:0;33015:0;33016:0;33020:0;33019:0"

/-- The route validity condition for a column of row 311. -/
abbrev RouteRow311Check (j : Fin 28) : Prop :=
  let route := (RouteRow311[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (311, 311 + j.val) = true

theorem RouteRow311OK : ∀ j : Fin 28, RouteRow311Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 28) RouteRow311 (fun k route =>
    routeWithLookup 311 (311 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 311 (311 + j.val) (RouteRow311[j.val]?.getD default))).mpr checked

end EN.Certificate.ReplayFlagActions.Block345

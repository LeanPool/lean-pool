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

/-! Check the stored routes for rows 216 through 227 of block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The flag-action routes for row index 216. -/
def RouteRow216 : Array (Route 1) := singleRoutes% "19206:0;19209:0;19208:0;19210:0;19213:0;19211:\
    0;19212:0;19214:0;19216:0;19215:0;19218:0;19217:0;19219:0;19220:0;19223:0;19221:0;19222:0;1922\
    4:0;19245:0;19244:0;19247:0;19246:0;19248:0;19251:0;19252:0;19249:0;19250:0;19253:0;19255:0;19\
    254:0;19257:0;19256:0;19258:0;19259:0;19262:0;19263:0;19260:0;19261:0;19264:0;19349:0;19348:0;\
    19351:0;19350:0;19352:0;19354:0;19353:0;19356:0;19355:0;19358:0;19357:0;19360:0;19359:0;19361:\
    0;19362:0;19364:0;19363:0;19366:0;19365:0;19389:0;19388:0;19391:0;19390:0;19392:0;19394:0;1939\
    5:0;19393:0;19397:0;19396:0;19399:0;19398:0;19401:0;19400:0;19402:0;19403:0;19405:0;19406:0;19\
    404:0;19408:0;19407:0;19368:0;19367:0;19370:0;19369:0;19371:0;19374:0;19372:0;19373:0;19376:0;\
    19375:0;19378:0;19377:0;19380:0;19379:0;19381:0;19382:0;19385:0;19383:0;19384:0;19387:0;19386:\
    0;19410:0;19409:0;19412:0;19411:0;19413:0;19416:0;19417:0;19414:0;19415:0;19419:0;19418:0;1942\
    1:0;19420:0;19423:0;19422:0;19424:0;19425:0;19428:0;19429:0;19426:0;19427:0;19431:0;19430:0"

/-- The route validity condition for a column of row 216. -/
abbrev RouteRow216Check (j : Fin 123) : Prop :=
  let route := (RouteRow216[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (216, 216 + j.val) = true

theorem RouteRow216OK : ∀ j : Fin 123, RouteRow216Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 123) RouteRow216 (fun k route =>
    routeWithLookup 216 (216 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 216 (216 + j.val) (RouteRow216[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 217. -/
def RouteRow217 : Array (Route 1) := singleRoutes% "19881:0;31214:;19882:0;19885:0;19883:0;19884:0;\
    19886:0;19888:0;19887:0;19890:0;19889:0;19891:0;19892:0;19895:0;19893:0;19894:0;19896:0;19917\
    :0;19916:0;19919:0;19918:0;19920:0;19923:0;19924:0;19921:0;19922:0;19925:0;19927:0;19926:0;199\
    29:0;19928:0;19930:0;19931:0;19934:0;19935:0;19932:0;19933:0;19936:0;20021:0;20020:0;20023:0;2\
    0022:0;20024:0;20026:0;20025:0;20028:0;20027:0;20030:0;20029:0;20032:0;20031:0;20033:0;20034:0;\
    20036:0;20035:0;20038:0;20037:0;20061:0;20060:0;20063:0;20062:0;20064:0;20066:0;20067:0;20065\
    :0;20069:0;20068:0;20071:0;20070:0;20073:0;20072:0;20074:0;20075:0;20077:0;20078:0;20076:0;200\
    80:0;20079:0;20040:0;20039:0;20042:0;20041:0;20043:0;20046:0;20044:0;20045:0;20048:0;20047:0;2\
    0050:0;20049:0;20052:0;20051:0;20053:0;20054:0;20057:0;20055:0;20056:0;20059:0;20058:0;20082:0;\
    20081:0;20084:0;20083:0;20085:0;20088:0;20089:0;20086:0;20087:0;20091:0;20090:0;20093:0;20092\
    :0;20095:0;20094:0;20096:0;20097:0;20100:0;20101:0;20098:0;20099:0;20103:0;20102:0"

/-- The route validity condition for a column of row 217. -/
abbrev RouteRow217Check (j : Fin 122) : Prop :=
  let route := (RouteRow217[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (217, 217 + j.val) = true

theorem RouteRow217OK : ∀ j : Fin 122, RouteRow217Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 122) RouteRow217 (fun k route =>
    routeWithLookup 217 (217 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 217 (217 + j.val) (RouteRow217[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 218. -/
def RouteRow218 : Array (Route 1) := singleRoutes% "19657:0;19659:0;19662:0;19660:0;19661:0;19663:\
    0;19665:0;19664:0;19667:0;19666:0;19668:0;19669:0;19672:0;19670:0;19671:0;19673:0;19694:0;1969\
    3:0;19696:0;19695:0;19697:0;19700:0;19701:0;19698:0;19699:0;19702:0;19704:0;19703:0;19706:0;19\
    705:0;19707:0;19708:0;19711:0;19712:0;19709:0;19710:0;19713:0;19798:0;19797:0;19800:0;19799:0;\
    19801:0;19803:0;19802:0;19805:0;19804:0;19807:0;19806:0;19809:0;19808:0;19810:0;19811:0;19813:\
    0;19812:0;19815:0;19814:0;19838:0;19837:0;19840:0;19839:0;19841:0;19843:0;19844:0;19842:0;1984\
    6:0;19845:0;19848:0;19847:0;19850:0;19849:0;19851:0;19852:0;19854:0;19855:0;19853:0;19857:0;19\
    856:0;19817:0;19816:0;19819:0;19818:0;19820:0;19823:0;19821:0;19822:0;19825:0;19824:0;19827:0;\
    19826:0;19829:0;19828:0;19830:0;19831:0;19834:0;19832:0;19833:0;19836:0;19835:0;19859:0;19858:\
    0;19861:0;19860:0;19862:0;19865:0;19866:0;19863:0;19864:0;19868:0;19867:0;19870:0;19869:0;1987\
    2:0;19871:0;19873:0;19874:0;19877:0;19878:0;19875:0;19876:0;19880:0;19879:0"

/-- The route validity condition for a column of row 218. -/
abbrev RouteRow218Check (j : Fin 121) : Prop :=
  let route := (RouteRow218[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (218, 218 + j.val) = true

theorem RouteRow218OK : ∀ j : Fin 121, RouteRow218Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 121) RouteRow218 (fun k route =>
    routeWithLookup 218 (218 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 218 (218 + j.val) (RouteRow218[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 219. -/
def RouteRow219 : Array (Route 1) := singleRoutes% "20104:0;20107:0;20105:0;20106:0;20108:0;20110:\
    0;20109:0;20112:0;20111:0;20113:0;20114:0;20117:0;20115:0;20116:0;20118:0;20139:0;20138:0;2014\
    1:0;20140:0;20142:0;20145:0;20146:0;20143:0;20144:0;20147:0;20149:0;20148:0;20151:0;20150:0;20\
    152:0;20153:0;20156:0;20157:0;20154:0;20155:0;20158:0;20243:0;20242:0;20245:0;20244:0;20246:0;\
    20248:0;20247:0;20250:0;20249:0;20252:0;20251:0;20254:0;20253:0;20255:0;20256:0;20258:0;20257:\
    0;20260:0;20259:0;20283:0;20282:0;20285:0;20284:0;20286:0;20288:0;20289:0;20287:0;20291:0;2029\
    0:0;20293:0;20292:0;20295:0;20294:0;20296:0;20297:0;20299:0;20300:0;20298:0;20302:0;20301:0;20\
    262:0;20261:0;20264:0;20263:0;20265:0;20268:0;20266:0;20267:0;20270:0;20269:0;20272:0;20271:0;\
    20274:0;20273:0;20275:0;20276:0;20279:0;20277:0;20278:0;20281:0;20280:0;20304:0;20303:0;20306:\
    0;20305:0;20307:0;20310:0;20311:0;20308:0;20309:0;20313:0;20312:0;20315:0;20314:0;20317:0;2031\
    6:0;20318:0;20319:0;20322:0;20323:0;20320:0;20321:0;20325:0;20324:0"

/-- The route validity condition for a column of row 219. -/
abbrev RouteRow219Check (j : Fin 120) : Prop :=
  let route := (RouteRow219[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (219, 219 + j.val) = true

theorem RouteRow219OK : ∀ j : Fin 120, RouteRow219Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 120) RouteRow219 (fun k route =>
    routeWithLookup 219 (219 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 219 (219 + j.val) (RouteRow219[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 220. -/
def RouteRow220 : Array (Route 1) := singleRoutes% "20767:0;31215:;31216:;20768:0;20770:0;20769:0;\
    20772:0;20771:0;20773:0;20774:0;20777:0;20775:0;20776:0;20778:0;20799:0;20798:0;20801:0;20800:\
    0;20802:0;20805:0;20806:0;20803:0;20804:0;20807:0;20809:0;20808:0;20811:0;20810:0;20812:0;2081\
    3:0;20816:0;20817:0;20814:0;20815:0;20818:0;20903:0;20902:0;20905:0;20904:0;20906:0;20908:0;20\
    907:0;20910:0;20909:0;20912:0;20911:0;20914:0;20913:0;20915:0;20916:0;20918:0;20917:0;20920:0;\
    20919:0;20943:0;20942:0;20945:0;20944:0;20946:0;20948:0;20949:0;20947:0;20951:0;20950:0;20953:\
    0;20952:0;20955:0;20954:0;20956:0;20957:0;20959:0;20960:0;20958:0;20962:0;20961:0;20922:0;2092\
    1:0;20924:0;20923:0;20925:0;20928:0;20926:0;20927:0;20930:0;20929:0;20932:0;20931:0;20934:0;20\
    933:0;20935:0;20936:0;20939:0;20937:0;20938:0;20941:0;20940:0;20964:0;20963:0;20966:0;20965:0;\
    20967:0;20970:0;20971:0;20968:0;20969:0;20973:0;20972:0;20975:0;20974:0;20977:0;20976:0;20978:\
    0;20979:0;20982:0;20983:0;20980:0;20981:0;20985:0;20984:0"

/-- The route validity condition for a column of row 220. -/
abbrev RouteRow220Check (j : Fin 119) : Prop :=
  let route := (RouteRow220[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (220, 220 + j.val) = true

theorem RouteRow220OK : ∀ j : Fin 119, RouteRow220Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 119) RouteRow220 (fun k route =>
    routeWithLookup 220 (220 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 220 (220 + j.val) (RouteRow220[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 221. -/
def RouteRow221 : Array (Route 1) := singleRoutes% "20326:0;20327:0;20329:0;20331:0;20330:0;20333:\
    0;20332:0;20334:0;20335:0;20338:0;20336:0;20337:0;20339:0;20360:0;20359:0;20362:0;20361:0;2036\
    3:0;20366:0;20367:0;20364:0;20365:0;20368:0;20370:0;20369:0;20372:0;20371:0;20373:0;20374:0;20\
    377:0;20378:0;20375:0;20376:0;20379:0;20464:0;20463:0;20466:0;20465:0;20467:0;20469:0;20468:0;\
    20471:0;20470:0;20473:0;20472:0;20475:0;20474:0;20476:0;20477:0;20479:0;20478:0;20481:0;20480:\
    0;20504:0;20503:0;20506:0;20505:0;20507:0;20509:0;20510:0;20508:0;20512:0;20511:0;20514:0;2051\
    3:0;20516:0;20515:0;20517:0;20518:0;20520:0;20521:0;20519:0;20523:0;20522:0;20483:0;20482:0;20\
    485:0;20484:0;20486:0;20489:0;20487:0;20488:0;20491:0;20490:0;20493:0;20492:0;20495:0;20494:0;\
    20496:0;20497:0;20500:0;20498:0;20499:0;20502:0;20501:0;20525:0;20524:0;20527:0;20526:0;20528:\
    0;20531:0;20532:0;20529:0;20530:0;20534:0;20533:0;20536:0;20535:0;20538:0;20537:0;20539:0;2054\
    0:0;20543:0;20544:0;20541:0;20542:0;20546:0;20545:0"

/-- The route validity condition for a column of row 221. -/
abbrev RouteRow221Check (j : Fin 118) : Prop :=
  let route := (RouteRow221[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (221, 221 + j.val) = true

theorem RouteRow221OK : ∀ j : Fin 118, RouteRow221Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 118) RouteRow221 (fun k route =>
    routeWithLookup 221 (221 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 221 (221 + j.val) (RouteRow221[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 222. -/
def RouteRow222 : Array (Route 1) := singleRoutes% "20547:0;20549:0;20551:0;20550:0;20553:0;20552:\
    0;20554:0;20555:0;20558:0;20556:0;20557:0;20559:0;20580:0;20579:0;20582:0;20581:0;20583:0;2058\
    6:0;20587:0;20584:0;20585:0;20588:0;20590:0;20589:0;20592:0;20591:0;20593:0;20594:0;20597:0;20\
    598:0;20595:0;20596:0;20599:0;20684:0;20683:0;20686:0;20685:0;20687:0;20689:0;20688:0;20691:0;\
    20690:0;20693:0;20692:0;20695:0;20694:0;20696:0;20697:0;20699:0;20698:0;20701:0;20700:0;20724:\
    0;20723:0;20726:0;20725:0;20727:0;20729:0;20730:0;20728:0;20732:0;20731:0;20734:0;20733:0;2073\
    6:0;20735:0;20737:0;20738:0;20740:0;20741:0;20739:0;20743:0;20742:0;20703:0;20702:0;20705:0;20\
    704:0;20706:0;20709:0;20707:0;20708:0;20711:0;20710:0;20713:0;20712:0;20715:0;20714:0;20716:0;\
    20717:0;20720:0;20718:0;20719:0;20722:0;20721:0;20745:0;20744:0;20747:0;20746:0;20748:0;20751:\
    0;20752:0;20749:0;20750:0;20754:0;20753:0;20756:0;20755:0;20758:0;20757:0;20759:0;20760:0;2076\
    3:0;20764:0;20761:0;20762:0;20766:0;20765:0"

/-- The route validity condition for a column of row 222. -/
abbrev RouteRow222Check (j : Fin 117) : Prop :=
  let route := (RouteRow222[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (222, 222 + j.val) = true

theorem RouteRow222OK : ∀ j : Fin 117, RouteRow222Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 117) RouteRow222 (fun k route =>
    routeWithLookup 222 (222 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 222 (222 + j.val) (RouteRow222[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 223. -/
def RouteRow223 : Array (Route 1) := singleRoutes% "20986:0;20988:0;20987:0;20990:0;20989:0;20991:\
    0;20992:0;20995:0;20993:0;20994:0;20996:0;21017:0;21016:0;21019:0;21018:0;21020:0;21023:0;2102\
    4:0;21021:0;21022:0;21025:0;21027:0;21026:0;21029:0;21028:0;21030:0;21031:0;21034:0;21035:0;21\
    032:0;21033:0;21036:0;21121:0;21120:0;21123:0;21122:0;21124:0;21126:0;21125:0;21128:0;21127:0;\
    21130:0;21129:0;21132:0;21131:0;21133:0;21134:0;21136:0;21135:0;21138:0;21137:0;21161:0;21160:\
    0;21163:0;21162:0;21164:0;21166:0;21167:0;21165:0;21169:0;21168:0;21171:0;21170:0;21173:0;2117\
    2:0;21174:0;21175:0;21177:0;21178:0;21176:0;21180:0;21179:0;21140:0;21139:0;21142:0;21141:0;21\
    143:0;21146:0;21144:0;21145:0;21148:0;21147:0;21150:0;21149:0;21152:0;21151:0;21153:0;21154:0;\
    21157:0;21155:0;21156:0;21159:0;21158:0;21182:0;21181:0;21184:0;21183:0;21185:0;21188:0;21189:\
    0;21186:0;21187:0;21191:0;21190:0;21193:0;21192:0;21195:0;21194:0;21196:0;21197:0;21200:0;2120\
    1:0;21198:0;21199:0;21203:0;21202:0"

/-- The route validity condition for a column of row 223. -/
abbrev RouteRow223Check (j : Fin 116) : Prop :=
  let route := (RouteRow223[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (223, 223 + j.val) = true

theorem RouteRow223OK : ∀ j : Fin 116, RouteRow223Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 116) RouteRow223 (fun k route =>
    routeWithLookup 223 (223 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 223 (223 + j.val) (RouteRow223[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 224. -/
def RouteRow224 : Array (Route 1) := singleRoutes% "21421:0;31217:;21423:0;21422:0;21424:0;21425:0;\
    21428:0;21426:0;21427:0;21429:0;21450:0;21449:0;21452:0;21451:0;21453:0;21456:0;21457:0;21454\
    :0;21455:0;21458:0;21460:0;21459:0;21462:0;21461:0;21463:0;21464:0;21467:0;21468:0;21465:0;214\
    66:0;21469:0;21554:0;21553:0;21556:0;21555:0;21557:0;21559:0;21558:0;21561:0;21560:0;21563:0;2\
    1562:0;21565:0;21564:0;21566:0;21567:0;21569:0;21568:0;21571:0;21570:0;21594:0;21593:0;21596:0;\
    21595:0;21597:0;21599:0;21600:0;21598:0;21602:0;21601:0;21604:0;21603:0;21606:0;21605:0;21607\
    :0;21608:0;21610:0;21611:0;21609:0;21613:0;21612:0;21573:0;21572:0;21575:0;21574:0;21576:0;215\
    79:0;21577:0;21578:0;21581:0;21580:0;21583:0;21582:0;21585:0;21584:0;21586:0;21587:0;21590:0;2\
    1588:0;21589:0;21592:0;21591:0;21615:0;21614:0;21617:0;21616:0;21618:0;21621:0;21622:0;21619:0;\
    21620:0;21624:0;21623:0;21626:0;21625:0;21628:0;21627:0;21629:0;21630:0;21633:0;21634:0;21631\
    :0;21632:0;21636:0;21635:0"

/-- The route validity condition for a column of row 224. -/
abbrev RouteRow224Check (j : Fin 115) : Prop :=
  let route := (RouteRow224[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (224, 224 + j.val) = true

theorem RouteRow224OK : ∀ j : Fin 115, RouteRow224Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 115) RouteRow224 (fun k route =>
    routeWithLookup 224 (224 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 224 (224 + j.val) (RouteRow224[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 225. -/
def RouteRow225 : Array (Route 1) := singleRoutes% "21204:0;21207:0;21206:0;21208:0;21209:0;21212:\
    0;21210:0;21211:0;21213:0;21234:0;21233:0;21236:0;21235:0;21237:0;21240:0;21241:0;21238:0;2123\
    9:0;21242:0;21244:0;21243:0;21246:0;21245:0;21247:0;21248:0;21251:0;21252:0;21249:0;21250:0;21\
    253:0;21338:0;21337:0;21340:0;21339:0;21341:0;21343:0;21342:0;21345:0;21344:0;21347:0;21346:0;\
    21349:0;21348:0;21350:0;21351:0;21353:0;21352:0;21355:0;21354:0;21378:0;21377:0;21380:0;21379:\
    0;21381:0;21383:0;21384:0;21382:0;21386:0;21385:0;21388:0;21387:0;21390:0;21389:0;21391:0;2139\
    2:0;21394:0;21395:0;21393:0;21397:0;21396:0;21357:0;21356:0;21359:0;21358:0;21360:0;21363:0;21\
    361:0;21362:0;21365:0;21364:0;21367:0;21366:0;21369:0;21368:0;21370:0;21371:0;21374:0;21372:0;\
    21373:0;21376:0;21375:0;21399:0;21398:0;21401:0;21400:0;21402:0;21405:0;21406:0;21403:0;21404:\
    0;21408:0;21407:0;21410:0;21409:0;21412:0;21411:0;21413:0;21414:0;21417:0;21418:0;21415:0;2141\
    6:0;21420:0;21419:0"

/-- The route validity condition for a column of row 225. -/
abbrev RouteRow225Check (j : Fin 114) : Prop :=
  let route := (RouteRow225[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (225, 225 + j.val) = true

theorem RouteRow225OK : ∀ j : Fin 114, RouteRow225Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 114) RouteRow225 (fun k route =>
    routeWithLookup 225 (225 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 225 (225 + j.val) (RouteRow225[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 226. -/
def RouteRow226 : Array (Route 1) := singleRoutes% "21852:0;31218:;21853:0;21854:0;21857:0;21855:0;\
    21856:0;21858:0;21879:0;21878:0;21881:0;21880:0;21882:0;21885:0;21886:0;21883:0;21884:0;21887\
    :0;21889:0;21888:0;21891:0;21890:0;21892:0;21893:0;21896:0;21897:0;21894:0;21895:0;21898:0;219\
    83:0;21982:0;21985:0;21984:0;21986:0;21988:0;21987:0;21990:0;21989:0;21992:0;21991:0;21994:0;2\
    1993:0;21995:0;21996:0;21998:0;21997:0;22000:0;21999:0;22023:0;22022:0;22025:0;22024:0;22026:0;\
    22028:0;22029:0;22027:0;22031:0;22030:0;22033:0;22032:0;22035:0;22034:0;22036:0;22037:0;22039\
    :0;22040:0;22038:0;22042:0;22041:0;22002:0;22001:0;22004:0;22003:0;22005:0;22008:0;22006:0;220\
    07:0;22010:0;22009:0;22012:0;22011:0;22014:0;22013:0;22015:0;22016:0;22019:0;22017:0;22018:0;2\
    2021:0;22020:0;22044:0;22043:0;22046:0;22045:0;22047:0;22050:0;22051:0;22048:0;22049:0;22053:0;\
    22052:0;22055:0;22054:0;22057:0;22056:0;22058:0;22059:0;22062:0;22063:0;22060:0;22061:0;22065\
    :0;22064:0"

/-- The route validity condition for a column of row 226. -/
abbrev RouteRow226Check (j : Fin 113) : Prop :=
  let route := (RouteRow226[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (226, 226 + j.val) = true

theorem RouteRow226OK : ∀ j : Fin 113, RouteRow226Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 113) RouteRow226 (fun k route =>
    routeWithLookup 226 (226 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 226 (226 + j.val) (RouteRow226[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 227. -/
def RouteRow227 : Array (Route 1) := singleRoutes% "21637:0;21639:0;21640:0;21643:0;21641:0;21642:\
    0;21644:0;21665:0;21664:0;21667:0;21666:0;21668:0;21671:0;21672:0;21669:0;21670:0;21673:0;2167\
    5:0;21674:0;21677:0;21676:0;21678:0;21679:0;21682:0;21683:0;21680:0;21681:0;21684:0;21769:0;21\
    768:0;21771:0;21770:0;21772:0;21774:0;21773:0;21776:0;21775:0;21778:0;21777:0;21780:0;21779:0;\
    21781:0;21782:0;21784:0;21783:0;21786:0;21785:0;21809:0;21808:0;21811:0;21810:0;21812:0;21814:\
    0;21815:0;21813:0;21817:0;21816:0;21819:0;21818:0;21821:0;21820:0;21822:0;21823:0;21825:0;2182\
    6:0;21824:0;21828:0;21827:0;21788:0;21787:0;21790:0;21789:0;21791:0;21794:0;21792:0;21793:0;21\
    796:0;21795:0;21798:0;21797:0;21800:0;21799:0;21801:0;21802:0;21805:0;21803:0;21804:0;21807:0;\
    21806:0;21830:0;21829:0;21832:0;21831:0;21833:0;21836:0;21837:0;21834:0;21835:0;21839:0;21838:\
    0;21841:0;21840:0;21843:0;21842:0;21844:0;21845:0;21848:0;21849:0;21846:0;21847:0;21851:0;2185\
    0:0"

/-- The route validity condition for a column of row 227. -/
abbrev RouteRow227Check (j : Fin 112) : Prop :=
  let route := (RouteRow227[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (227, 227 + j.val) = true

theorem RouteRow227OK : ∀ j : Fin 112, RouteRow227Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 112) RouteRow227 (fun k route =>
    routeWithLookup 227 (227 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 227 (227 + j.val) (RouteRow227[j.val]?.getD default))).mpr checked

end EN.Certificate.ReplayFlagActions.Block345

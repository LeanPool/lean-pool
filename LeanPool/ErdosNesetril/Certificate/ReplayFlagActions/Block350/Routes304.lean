/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan346350
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block350.PackedCoordinates

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
350. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block350.Routes304 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 304. -/
def RouteRow304 : Array (Route 2) := doubleRoutes% "1390:0000100;1778:100;1392:0000100;1395:000010\
    01;1397:0000100;1395:0000100;1394:00001001;1393:0000100;1396:00001001;1394:0000100;1396:000010\
    0;1517:0000100;1515:00001001;1516:0000100;1515:0000100;1520:00001001;1522:0000100;1520:0000100;\
    1523:0000100;1519:00001001;1518:0000100;1521:00001001;1519:0000100;1521:0000100;1526:0000100;\
    1524:00001001;1525:0000100;1524:0000100;1527:0000100;1530:00001001;1532:0000100;1530:0000100;1\
    533:0000100;1529:00001001;1528:0000100;1531:00001001;1529:0000100;1531:0000100;1425:0000100;14\
    23:0000100;1424:0000100;1422:0000100;1431:0000100;1432:0000100;1428:0000100;1430:0000100;1426:\
    0000100;1427:0000100;1433:0000100;1429:0000100;1437:0000100;1435:0000100;1436:0000100;1434:000\
    0100;1438:0000100;1444:0000100;1445:0000100;1441:0000100;1443:0000100;1439:0000100;1440:000010\
    0;1446:0000100;1442:0000100;1556:0000100;1554:0000100;1555:0000100;1553:0000100;1562:0000100;1\
    563:0000100;1559:0000100;1565:0000100;1561:0000100;1557:0000100;1558:0000100;1564:0000100;1560\
    :0000100;1569:0000100;1567:0000100;1568:0000100;1566:0000100;1570:0000100;1576:0000100;1577:00\
    00100;1573:0000100;1579:0000100;1575:0000100;1571:0000100;1572:0000100;1578:0000100;1574:00001\
    00;1449:0000100;1447:00001001;1448:0000100;1447:0000100;1452:00001001;1454:0000100;1452:000010\
    0;1451:00001001;1450:0000100;1453:00001001;1451:0000100;1455:0000100;1453:0000100;1458:0000100;\
    1456:00001001;1457:0000100;1456:0000100;1459:0000100;1462:00001001;1464:0000100;1462:0000100;\
    1461:00001001;1460:0000100;1463:00001001;1461:0000100;1465:0000100;1463:0000100;1582:0000100;1\
    580:00001001;1581:0000100;1580:0000100;1585:00001001;1587:0000100;1585:0000100;1589:0000100;15\
    84:00001001;1583:0000100;1586:00001001;1584:0000100;1588:0000100;1586:0000100;1592:0000100;159\
    0:00001001;1591:0000100;1590:0000100;1593:0000100;1596:00001001;1598:0000100;1596:0000100;1600\
    :0000100;1595:00001001;1594:0000100;1597:00001001;1595:0000100;1599:0000100;1597:0000100"

/-- The route validity condition for a column of row 304. -/
abbrev RouteRow304Check (j : Fin 146) : Prop :=
  let route := (RouteRow304[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (304, 304 + j.val) = true

theorem RouteRow304OK : ∀ j : Fin 146, RouteRow304Check j :=
  Scan346350.checkRow (w := 146) RouteRow304 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (304, 304 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow304Valid (j : Fin 450) (h : 304 ≤ j.val) :
    let route := (RouteRow304[j.val - 304]?).getD default
    gluing (present := flagsPresent) ((304 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 304 < 146 := @Nat.sub_lt_sub_right j.val 450 304 h j.isLt
  let k : Fin 146 := ⟨j.val - 304, hj⟩
  have he : 304 + (j.val - 304) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow304OK k
  unfold RouteRow304Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (304 : Fin 450).val = 304 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((304 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 305. -/
def RouteRow305 : Array (Route 2) := doubleRoutes% "1268:100001;1271:100001;1272:100001;1274:10000\
    1;1270:1010001;1272:0000100;1269:1010001;1273:100001;1270:01000100;1271:1010001;1326:1010001;1\
    325:1010001;1327:1010001;1320:1010001;1328:1010001;1331:1010001;1322:1010001;1332:1010001;1329\
    :1010001;1321:1010001;1330:1010001;1323:1010001;1324:1010001;1335:100001;1334:100001;1336:1000\
    01;1333:100001;1337:100001;1338:100001;1341:100001;1335:1010001;1342:100001;1339:100001;1334:1\
    010001;1340:100001;1336:1010001;1337:1010001;1297:01000100;1295:01000100;1296:01000100;1290:01\
    000100;1299:01000100;1300:01000100;1293:01000100;1298:01000100;1291:01000100;1292:01000100;130\
    1:01000100;1294:01000100;1305:0000100;1303:0000100;1304:0000100;1302:0000100;1306:0000100;1308\
    :0000100;1309:0000100;1305:01000100;1307:0000100;1303:01000100;1304:01000100;1310:0000100;1306\
    :01000100;1354:1010001;1353:1010001;1354:01000100;1349:1010001;1355:1010001;1356:1010001;1351:\
    1010001;1357:1010001;1355:01000100;1350:1010001;1351:01000100;1357:01000100;1352:1010001;1360:\
    100001;1359:100001;1360:0000100;1358:100001;1361:100001;1362:100001;1363:100001;1360:1010001;1\
    364:100001;1362:0000100;1359:1010001;1360:01000100;1364:0000100;1361:1010001;1327:01000100;132\
    5:01000100;1326:01000100;1320:01000100;1329:01000100;1331:01000100;1323:01000100;1328:01000100;\
    1321:01000100;1330:01000100;1322:01000100;1332:01000100;1324:01000100;1336:0000100;1334:00001\
    00;1335:0000100;1333:0000100;1337:0000100;1339:0000100;1341:0000100;1336:01000100;1338:0000100;\
    1334:01000100;1340:0000100;1335:01000100;1342:0000100;1337:01000100;1377:1010001;1376:1010001;\
    1377:01000100;1372:1010001;1378:1010001;1380:1010001;1374:1010001;1381:1010001;1378:01000100;\
    1373:1010001;1379:1010001;1374:01000100;1381:01000100;1375:1010001;1384:100001;1383:100001;138\
    4:0000100;1382:100001;1385:100001;1386:100001;1388:100001;1384:1010001;1389:100001;1386:000010\
    0;1383:1010001;1387:100001;1384:01000100;1389:0000100;1385:1010001"

/-- The route validity condition for a column of row 305. -/
abbrev RouteRow305Check (j : Fin 145) : Prop :=
  let route := (RouteRow305[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (305, 305 + j.val) = true

theorem RouteRow305OK : ∀ j : Fin 145, RouteRow305Check j :=
  Scan346350.checkRow (w := 145) RouteRow305 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (305, 305 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow305Valid (j : Fin 450) (h : 305 ≤ j.val) :
    let route := (RouteRow305[j.val - 305]?).getD default
    gluing (present := flagsPresent) ((305 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 305 < 145 := @Nat.sub_lt_sub_right j.val 450 305 h j.isLt
  let k : Fin 145 := ⟨j.val - 305, hj⟩
  have he : 305 + (j.val - 305) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow305OK k
  unfold RouteRow305Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (305 : Fin 450).val = 305 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((305 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 306. -/
def RouteRow306 : Array (Route 2) := doubleRoutes% "1601:10000;1603:10000;1605:10000;1603:100001;1\
    603:00001001;1602:10000;1604:10000;1603:0000100;1604:100001;1656:10000;1655:10000;1657:10000;1\
    655:100001;1659:10000;1662:10000;1659:100001;1663:10000;1660:10000;1658:10000;1661:10000;1660:\
    100001;1661:100001;1665:10000;1664:10000;1666:10000;1664:100001;1667:10000;1669:10000;1672:100\
    00;1669:100001;1673:10000;1670:10000;1668:10000;1671:10000;1670:100001;1671:100001;1633:000010\
    0;1631:0000100;1632:0000100;1630:0000100;1639:0000100;1640:0000100;1636:0000100;1638:0000100;1\
    634:0000100;1635:0000100;1641:0000100;1637:0000100;1645:0000100;1643:0000100;1644:0000100;1642\
    :0000100;1646:0000100;1652:0000100;1653:0000100;1649:0000100;1651:0000100;1647:0000100;1648:00\
    00100;1654:0000100;1650:0000100;1689:100001;1688:100001;1689:0000100;1687:100001;1693:100001;1\
    694:100001;1691:100001;1695:100001;1693:0000100;1690:100001;1691:0000100;1695:0000100;1692:100\
    001;1698:100001;1697:100001;1698:0000100;1696:100001;1699:100001;1703:100001;1704:100001;1701:\
    100001;1705:100001;1703:0000100;1700:100001;1701:0000100;1705:0000100;1702:100001;1657:0000100;\
    1655:00001001;1656:0000100;1655:0000100;1660:00001001;1662:0000100;1660:0000100;1659:00001001;\
    1658:0000100;1661:00001001;1659:0000100;1663:0000100;1661:0000100;1666:0000100;1664:00001001;\
    1665:0000100;1664:0000100;1667:0000100;1670:00001001;1672:0000100;1670:0000100;1669:00001001;1\
    668:0000100;1671:00001001;1669:0000100;1673:0000100;1671:0000100;1707:10000;1706:10000;1707:00\
    00100;1706:100001;1709:10000;1711:10000;1709:100001;1712:10000;1709:00001001;1708:10000;1710:1\
    0000;1709:0000100;1712:0000100;1710:100001;1714:10000;1713:10000;1714:0000100;1713:100001;1715\
    :10000;1717:10000;1719:10000;1717:100001;1720:10000;1717:00001001;1716:10000;1718:10000;1717:0\
    000100;1720:0000100;1718:100001"

/-- The route validity condition for a column of row 306. -/
abbrev RouteRow306Check (j : Fin 144) : Prop :=
  let route := (RouteRow306[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (306, 306 + j.val) = true

theorem RouteRow306OK : ∀ j : Fin 144, RouteRow306Check j :=
  Scan346350.checkRow (w := 144) RouteRow306 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (306, 306 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow306Valid (j : Fin 450) (h : 306 ≤ j.val) :
    let route := (RouteRow306[j.val - 306]?).getD default
    gluing (present := flagsPresent) ((306 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 306 < 144 := @Nat.sub_lt_sub_right j.val 450 306 h j.isLt
  let k : Fin 144 := ⟨j.val - 306, hj⟩
  have he : 306 + (j.val - 306) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow306OK k
  unfold RouteRow306Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (306 : Fin 450).val = 306 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((306 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 307. -/
def RouteRow307 : Array (Route 2) := doubleRoutes% "1390:10;1397:10;1394:101;1391:10;1778:0100101;\
    1392:10;1395:101;1396:101;1443:101;1435:101;1444:101;1439:101;1436:101;1445:101;1440:101;1446:\
    101;1437:101;1434:101;1438:101;1441:101;1442:101;1461:10;1456:10;1462:10;1460:10;1463:10;1457:\
    10;1464:10;1461:101;1465:10;1458:10;1456:101;1459:10;1462:101;1463:101;1498:101;1491:101;1499:\
    101;1494:101;1492:101;1500:101;1495:101;1493:101;1490:101;1496:101;1501:101;1497:101;1519:10;1\
    515:10;1520:10;1518:10;1521:10;1516:10;1522:10;1519:101;1517:10;1515:101;1520:101;1523:10;1521\
    :101;1561:101;1554:101;1562:101;1557:101;1555:101;1563:101;1558:101;1564:101;1556:101;1553:101;\
    1559:101;1565:101;1560:101;1584:10;1580:10;1585:10;1583:10;1586:10;1581:10;1587:10;1584:101;1\
    588:10;1582:10;1580:101;1585:101;1589:10;1586:101;1511:101;1503:101;1512:101;1507:101;1504:101;\
    1513:101;1508:101;1505:101;1502:101;1506:101;1509:101;1514:101;1510:101;1529:10;1524:10;1530:\
    10;1528:10;1531:10;1525:10;1532:10;1529:101;1526:10;1524:101;1527:10;1530:101;1533:10;1531:101;\
    1575:101;1567:101;1576:101;1571:101;1568:101;1577:101;1572:101;1578:101;1569:101;1566:101;157\
    0:101;1573:101;1579:101;1574:101;1595:10;1590:10;1596:10;1594:10;1597:10;1591:10;1598:10;1595:\
    101;1599:10;1592:10;1590:101;1593:10;1596:101;1600:10;1597:101"

/-- The route validity condition for a column of row 307. -/
abbrev RouteRow307Check (j : Fin 143) : Prop :=
  let route := (RouteRow307[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (307, 307 + j.val) = true

theorem RouteRow307OK : ∀ j : Fin 143, RouteRow307Check j :=
  Scan346350.checkRow (w := 143) RouteRow307 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (307, 307 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow307Valid (j : Fin 450) (h : 307 ≤ j.val) :
    let route := (RouteRow307[j.val - 307]?).getD default
    gluing (present := flagsPresent) ((307 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 307 < 143 := @Nat.sub_lt_sub_right j.val 450 307 h j.isLt
  let k : Fin 143 := ⟨j.val - 307, hj⟩
  have he : 307 + (j.val - 307) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow307OK k
  unfold RouteRow307Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (307 : Fin 450).val = 307 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((307 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 308. -/
def RouteRow308 : Array (Route 2) := doubleRoutes% "1721:10;1779:100;1779:00001;1781:0000;1780:000\
    01;1779:0100101;1780:100;1745:101;1741:101;1746:101;1741:101000;1742:101;1747:101;1742:101000;\
    1748:101;1743:101;1740:101;1744:101;1743:101000;1744:101000;1750:10000;1749:10;1751:10000;1749\
    :100001;1752:10000;1750:10;1753:10;1750:101000;1754:10;1751:10;1749:101;1752:10;1751:101000;17\
    52:101000;1737:01000100;1735:01000100;1736:01000100;1731:01000100;1737:010001001;1738:01000100;\
    1733:01000100;1736:010001001;1731:010001001;1732:01000100;1739:01000100;1734:01000100;1743:00\
    00100;1741:0000100;1742:0000100;1740:0000100;1744:0000100;1746:0000100;1747:0000100;1743:01000\
    100;1745:0000100;1741:01000100;1742:01000100;1748:0000100;1744:01000100;1763:1010001;1762:1010\
    00;1763:01000100;1759:1010001;1763:101000;1764:101000;1760:101000;1765:101000;1763:010001001;1\
    759:101000;1760:01000100;1765:01000100;1761:101000;1768:100001;1767:100001;1768:0000100;1766:1\
    00001;1769:100001;1770:100001;1771:100001;1768:1010001;1772:100001;1770:0000100;1767:1010001;1\
    768:01000100;1772:0000100;1769:1010001;1746:00010100;1741:00010100;1745:00010100;1741:01000100\
    1;1743:00010100;1747:00010100;1743:010001001;1742:00010100;1740:00010100;1744:00010100;1742:01\
    0001001;1748:00010100;1744:010001001;1751:0000100;1749:00001001;1750:0000100;1749:0000100;1752\
    :0000100;1751:00010100;1753:0000100;1751:01000100;1750:00010100;1749:00010100;1752:00010100;17\
    50:01000100;1754:0000100;1752:01000100;1770:101;1767:101;1770:00010100;1767:101000;1768:101;17\
    71:101;1768:101000;1772:101;1768:00010100;1766:101;1769:101;1768:010001001;1772:00010100;1769:\
    101000;1774:10000;1773:10;1774:0000100;1773:100001;1775:10000;1774:10;1776:10;1774:101000;1777\
    :10;1774:00010100;1773:101;1775:10;1774:01000100;1777:0000100;1775:101000"

/-- The route validity condition for a column of row 308. -/
abbrev RouteRow308Check (j : Fin 142) : Prop :=
  let route := (RouteRow308[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (308, 308 + j.val) = true

theorem RouteRow308OK : ∀ j : Fin 142, RouteRow308Check j :=
  Scan346350.checkRow (w := 142) RouteRow308 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (308, 308 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow308Valid (j : Fin 450) (h : 308 ≤ j.val) :
    let route := (RouteRow308[j.val - 308]?).getD default
    gluing (present := flagsPresent) ((308 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 308 < 142 := @Nat.sub_lt_sub_right j.val 450 308 h j.isLt
  let k : Fin 142 := ⟨j.val - 308, hj⟩
  have he : 308 + (j.val - 308) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow308OK k
  unfold RouteRow308Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (308 : Fin 450).val = 308 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((308 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 309. -/
def RouteRow309 : Array (Route 2) := doubleRoutes% "1390:101000;1395:101000;1778:010001;1396:10100\
    0;1391:101000;1392:101000;1443:101000;1439:101000;1444:101000;1435:101000;1440:101000;1445:101\
    000;1436:101000;1446:101000;1441:101000;1434:101000;1442:101000;1437:101000;1438:101000;1461:1\
    010001;1460:101000;1462:1010001;1456:1010001;1463:1010001;1461:101000;1464:101000;1457:101000;\
    1465:101000;1462:101000;1456:101000;1463:101000;1458:101000;1459:101000;1486:1010001;1485:1010\
    00;1487:1010001;1481:1010001;1486:101000;1488:101000;1482:101000;1487:101000;1481:101000;1483:\
    101000;1489:101000;1484:101000;1508:1010001;1507:1010001;1509:1010001;1502:1010001;1510:101000\
    1;1511:1010001;1513:1010001;1504:1010001;1512:1010001;1503:1010001;1505:1010001;1514:1010001;1\
    506:1010001;1548:1010001;1547:101000;1549:1010001;1543:1010001;1548:101000;1550:101000;1544:10\
    1000;1551:101000;1549:101000;1543:101000;1545:101000;1552:101000;1546:101000;1572:1010001;1571\
    :1010001;1573:1010001;1566:1010001;1574:1010001;1575:1010001;1577:1010001;1568:1010001;1578:10\
    10001;1576:1010001;1567:1010001;1569:1010001;1579:1010001;1570:1010001;1511:101000;1507:101000;\
    1512:101000;1503:101000;1508:101000;1513:101000;1504:101000;1509:101000;1502:101000;1510:1010\
    00;1505:101000;1514:101000;1506:101000;1529:1010001;1528:101000;1530:1010001;1524:1010001;1531\
    :1010001;1529:101000;1532:101000;1525:101000;1530:101000;1524:101000;1531:101000;1526:101000;1\
    533:101000;1527:101000;1575:101000;1571:101000;1576:101000;1567:101000;1572:101000;1577:101000;\
    1568:101000;1578:101000;1573:101000;1566:101000;1574:101000;1569:101000;1579:101000;1570:1010\
    00;1595:1010001;1594:101000;1596:1010001;1590:1010001;1597:1010001;1595:101000;1598:101000;159\
    1:101000;1599:101000;1596:101000;1590:101000;1597:101000;1592:101000;1600:101000;1593:101000"

/-- The route validity condition for a column of row 309. -/
abbrev RouteRow309Check (j : Fin 141) : Prop :=
  let route := (RouteRow309[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (309, 309 + j.val) = true

theorem RouteRow309OK : ∀ j : Fin 141, RouteRow309Check j :=
  Scan346350.checkRow (w := 141) RouteRow309 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (309, 309 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow309Valid (j : Fin 450) (h : 309 ≤ j.val) :
    let route := (RouteRow309[j.val - 309]?).getD default
    gluing (present := flagsPresent) ((309 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 309 < 141 := @Nat.sub_lt_sub_right j.val 450 309 h j.isLt
  let k : Fin 141 := ⟨j.val - 309, hj⟩
  have he : 309 + (j.val - 309) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow309OK k
  unfold RouteRow309Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (309 : Fin 450).val = 309 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((309 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 310. -/
def RouteRow310 : Array (Route 2) := doubleRoutes% "1390:00010100;1778:100000;1392:00010100;1394:0\
    0010100;1396:00010100;1512:00010100;1503:00010100;1511:00010100;1507:00010100;1505:00010100;15\
    13:00010100;1509:00010100;1514:00010100;1504:00010100;1502:00010100;1506:00010100;1508:0001010\
    0;1510:00010100;1530:010010100;1524:010010100;1529:010010100;1528:00010100;1531:010010100;1526\
    :00010100;1532:00010100;1530:00010100;1533:00010100;1525:00010100;1524:00010100;1527:00010100;\
    1529:00010100;1531:00010100;1431:00010100;1423:00010100;1430:00010100;1426:00010100;1425:00010\
    100;1432:00010100;1428:00010100;1424:00010100;1422:00010100;1427:00010100;1433:00010100;1429:0\
    0010100;1452:010010100;1447:010010100;1451:010010100;1450:00010100;1453:010010100;1449:0001010\
    0;1454:00010100;1452:00010100;1448:00010100;1447:00010100;1451:00010100;1455:00010100;1453:000\
    10100;1562:00010100;1554:00010100;1561:00010100;1557:00010100;1556:00010100;1563:00010100;1559\
    :00010100;1565:00010100;1555:00010100;1553:00010100;1558:00010100;1564:00010100;1560:00010100;\
    1585:010010100;1580:010010100;1584:010010100;1583:00010100;1586:010010100;1582:00010100;1587:0\
    0010100;1585:00010100;1589:00010100;1581:00010100;1580:00010100;1584:00010100;1588:00010100;15\
    86:00010100;1444:00010100;1435:00010100;1443:00010100;1439:00010100;1437:00010100;1445:0001010\
    0;1441:00010100;1436:00010100;1434:00010100;1438:00010100;1440:00010100;1446:00010100;1442:000\
    10100;1462:010010100;1456:010010100;1461:010010100;1460:00010100;1463:010010100;1458:00010100;\
    1464:00010100;1462:00010100;1457:00010100;1456:00010100;1459:00010100;1461:00010100;1465:00010\
    100;1463:00010100;1576:00010100;1567:00010100;1575:00010100;1571:00010100;1569:00010100;1577:0\
    0010100;1573:00010100;1579:00010100;1568:00010100;1566:00010100;1570:00010100;1572:00010100;15\
    78:00010100;1574:00010100;1596:010010100;1590:010010100;1595:010010100;1594:00010100;1597:0100\
    10100;1592:00010100;1598:00010100;1596:00010100;1600:00010100;1591:00010100;1590:00010100;1593\
    :00010100;1595:00010100;1599:00010100;1597:00010100"

/-- The route validity condition for a column of row 310. -/
abbrev RouteRow310Check (j : Fin 140) : Prop :=
  let route := (RouteRow310[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (310, 310 + j.val) = true

theorem RouteRow310OK : ∀ j : Fin 140, RouteRow310Check j :=
  Scan346350.checkRow (w := 140) RouteRow310 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (310, 310 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow310Valid (j : Fin 450) (h : 310 ≤ j.val) :
    let route := (RouteRow310[j.val - 310]?).getD default
    gluing (present := flagsPresent) ((310 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 310 < 140 := @Nat.sub_lt_sub_right j.val 450 310 h j.isLt
  let k : Fin 140 := ⟨j.val - 310, hj⟩
  have he : 310 + (j.val - 310) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow310OK k
  unfold RouteRow310Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (310 : Fin 450).val = 310 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((310 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 311. -/
def RouteRow311 : Array (Route 2) := doubleRoutes% "1268:101;1271:101;1270:010001001;1271:101000;1\
    307:101;1303:101;1308:101;1303:101000;1304:101;1309:101;1304:101000;1310:101;1305:101;1302:101;\
    1306:101;1305:101000;1306:101000;1338:101;1334:101;1339:101;1334:101000;1340:101;1335:101;134\
    1:101;1335:101000;1342:101;1336:101;1333:101;1337:101;1336:101000;1337:101000;1299:010001001;1\
    295:010001001;1298:010001001;1291:010001001;1297:010001001;1300:010001001;1293:010001001;1296:\
    010001001;1290:010001001;1292:010001001;1301:010001001;1294:010001001;1329:010001001;1325:0100\
    01001;1328:010001001;1321:010001001;1330:010001001;1327:010001001;1331:010001001;1323:01000100\
    1;1326:010001001;1320:010001001;1322:010001001;1332:010001001;1324:010001001;1355:101000;1353:\
    101000;1355:010001001;1350:101000;1354:101000;1356:101000;1351:101000;1357:101000;1354:0100010\
    01;1349:101000;1351:010001001;1357:010001001;1352:101000;1378:101000;1376:101000;1378:01000100\
    1;1373:101000;1379:101000;1377:101000;1380:101000;1374:101000;1381:101000;1377:010001001;1372:\
    101000;1374:010001001;1381:010001001;1375:101000;1308:00010100;1303:00010100;1307:00010100;130\
    3:010001001;1305:00010100;1309:00010100;1305:010001001;1304:00010100;1302:00010100;1306:000101\
    00;1304:010001001;1310:00010100;1306:010001001;1339:00010100;1334:00010100;1338:00010100;1334:\
    010001001;1340:00010100;1336:00010100;1341:00010100;1336:010001001;1335:00010100;1333:00010100;\
    1337:00010100;1335:010001001;1342:00010100;1337:010001001;1362:101;1359:101;1362:00010100;135\
    9:101000;1360:101;1363:101;1360:101000;1364:101;1360:00010100;1358:101;1361:101;1360:010001001;\
    1364:00010100;1361:101000;1386:101;1383:101;1386:00010100;1383:101000;1387:101;1384:101;1388:\
    101;1384:101000;1389:101;1384:00010100;1382:101;1385:101;1384:010001001;1389:00010100;1385:101\
    000"

/-- The route validity condition for a column of row 311. -/
abbrev RouteRow311Check (j : Fin 139) : Prop :=
  let route := (RouteRow311[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (311, 311 + j.val) = true

theorem RouteRow311OK : ∀ j : Fin 139, RouteRow311Check j :=
  Scan346350.checkRow (w := 139) RouteRow311 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (311, 311 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow311Valid (j : Fin 450) (h : 311 ≤ j.val) :
    let route := (RouteRow311[j.val - 311]?).getD default
    gluing (present := flagsPresent) ((311 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 311 < 139 := @Nat.sub_lt_sub_right j.val 450 311 h j.isLt
  let k : Fin 139 := ⟨j.val - 311, hj⟩
  have he : 311 + (j.val - 311) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow311OK k
  unfold RouteRow311Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (311 : Fin 450).val = 311 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((311 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 312. -/
def RouteRow312 : Array (Route 2) := doubleRoutes% "1601:10;1603:00010100;1604:101;1651:101;1643:1\
    01;1652:101;1647:101;1644:101;1653:101;1648:101;1654:101;1645:101;1642:101;1646:101;1649:101;1\
    650:101;1669:10;1664:10;1670:10;1668:10;1671:10;1665:10;1672:10;1669:101;1673:10;1666:10;1664:\
    101;1667:10;1670:101;1671:101;1639:00010100;1631:00010100;1638:00010100;1634:00010100;1633:000\
    10100;1640:00010100;1636:00010100;1632:00010100;1630:00010100;1635:00010100;1641:00010100;1637\
    :00010100;1660:010010100;1655:010010100;1659:010010100;1658:00010100;1661:010010100;1657:00010\
    100;1662:00010100;1660:00010100;1656:00010100;1655:00010100;1659:00010100;1663:00010100;1661:0\
    0010100;1693:101;1688:101;1693:00010100;1690:101;1689:101;1694:101;1691:101;1695:101;1689:0001\
    0100;1687:101;1691:00010100;1695:00010100;1692:101;1709:10;1706:10;1709:010010100;1708:10;1710\
    :10;1707:10;1711:10;1709:101;1712:10;1707:00010100;1706:101;1709:00010100;1712:00010100;1710:1\
    01;1652:00010100;1643:00010100;1651:00010100;1647:00010100;1645:00010100;1653:00010100;1649:00\
    010100;1644:00010100;1642:00010100;1646:00010100;1648:00010100;1654:00010100;1650:00010100;167\
    0:010010100;1664:010010100;1669:010010100;1668:00010100;1671:010010100;1666:00010100;1672:0001\
    0100;1670:00010100;1665:00010100;1664:00010100;1667:00010100;1669:00010100;1673:00010100;1671:\
    00010100;1703:101;1697:101;1703:00010100;1700:101;1698:101;1704:101;1701:101;1705:101;1698:000\
    10100;1696:101;1699:101;1701:00010100;1705:00010100;1702:101;1717:10;1713:10;1717:010010100;17\
    16:10;1718:10;1714:10;1719:10;1717:101;1720:10;1714:00010100;1713:101;1715:10;1717:00010100;17\
    20:00010100;1718:101"

/-- The route validity condition for a column of row 312. -/
abbrev RouteRow312Check (j : Fin 138) : Prop :=
  let route := (RouteRow312[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (312, 312 + j.val) = true

theorem RouteRow312OK : ∀ j : Fin 138, RouteRow312Check j :=
  Scan346350.checkRow (w := 138) RouteRow312 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (312, 312 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow312Valid (j : Fin 450) (h : 312 ≤ j.val) :
    let route := (RouteRow312[j.val - 312]?).getD default
    gluing (present := flagsPresent) ((312 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 312 < 138 := @Nat.sub_lt_sub_right j.val 450 312 h j.isLt
  let k : Fin 138 := ⟨j.val - 312, hj⟩
  have he : 312 + (j.val - 312) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow312OK k
  unfold RouteRow312Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (312 : Fin 450).val = 312 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((312 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 313. -/
def RouteRow313 : Array (Route 2) := doubleRoutes% "1390:01000100;1392:01000100;1512:010001001;150\
    7:010001001;1511:010001001;1503:010001001;1509:010001001;1513:010001001;1505:010001001;1514:01\
    0001001;1508:010001001;1502:010001001;1510:010001001;1504:010001001;1506:010001001;1530:010001\
    00;1528:01000100;1529:01000100;1524:01000100;1531:01000100;1530:010001001;1532:01000100;1526:0\
    1000100;1533:01000100;1529:010001001;1524:010001001;1531:010001001;1525:01000100;1527:01000100;\
    1419:01000100;1417:01000100;1418:01000100;1413:01000100;1419:010001001;1420:01000100;1415:010\
    00100;1418:010001001;1413:010001001;1414:01000100;1421:01000100;1416:01000100;1441:01000100;14\
    39:01000100;1440:01000100;1434:01000100;1442:01000100;1444:01000100;1445:01000100;1437:0100010\
    0;1443:01000100;1435:01000100;1436:01000100;1446:01000100;1438:01000100;1549:01000100;1547:010\
    00100;1548:01000100;1543:01000100;1549:010001001;1550:01000100;1545:01000100;1552:01000100;154\
    8:010001001;1543:010001001;1544:01000100;1551:01000100;1546:01000100;1573:01000100;1571:010001\
    00;1572:01000100;1566:01000100;1574:01000100;1576:01000100;1577:01000100;1569:01000100;1579:01\
    000100;1575:01000100;1567:01000100;1568:01000100;1578:01000100;1570:01000100;1444:010001001;14\
    39:010001001;1443:010001001;1435:010001001;1441:010001001;1445:010001001;1437:010001001;1440:0\
    10001001;1434:010001001;1442:010001001;1436:010001001;1446:010001001;1438:010001001;1462:01000\
    100;1460:01000100;1461:01000100;1456:01000100;1463:01000100;1462:010001001;1464:01000100;1458:\
    01000100;1461:010001001;1456:010001001;1463:010001001;1457:01000100;1465:01000100;1459:0100010\
    0;1576:010001001;1571:010001001;1575:010001001;1567:010001001;1573:010001001;1577:010001001;15\
    69:010001001;1579:010001001;1572:010001001;1566:010001001;1574:010001001;1568:010001001;1578:0\
    10001001;1570:010001001;1596:01000100;1594:01000100;1595:01000100;1590:01000100;1597:01000100;\
    1596:010001001;1598:01000100;1592:01000100;1600:01000100;1595:010001001;1590:010001001;1597:01\
    0001001;1591:01000100;1599:01000100;1593:01000100"

/-- The route validity condition for a column of row 313. -/
abbrev RouteRow313Check (j : Fin 137) : Prop :=
  let route := (RouteRow313[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (313, 313 + j.val) = true

theorem RouteRow313OK : ∀ j : Fin 137, RouteRow313Check j :=
  Scan346350.checkRow (w := 137) RouteRow313 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (313, 313 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow313Valid (j : Fin 450) (h : 313 ≤ j.val) :
    let route := (RouteRow313[j.val - 313]?).getD default
    gluing (present := flagsPresent) ((313 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 313 < 137 := @Nat.sub_lt_sub_right j.val 450 313 h j.isLt
  let k : Fin 137 := ⟨j.val - 313, hj⟩
  have he : 313 + (j.val - 313) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow313OK k
  unfold RouteRow313Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (313 : Fin 450).val = 313 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((313 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 314. -/
def RouteRow314 : Array (Route 2) := doubleRoutes% "1601:101000;1651:101000;1647:101000;1652:10100\
    0;1643:101000;1648:101000;1653:101000;1644:101000;1654:101000;1649:101000;1642:101000;1650:101\
    000;1645:101000;1646:101000;1669:1010001;1668:101000;1670:1010001;1664:1010001;1671:1010001;16\
    69:101000;1672:101000;1665:101000;1673:101000;1670:101000;1664:101000;1671:101000;1666:101000;\
    1667:101000;1627:01000100;1625:01000100;1626:01000100;1621:01000100;1627:010001001;1628:010001\
    00;1623:01000100;1626:010001001;1621:010001001;1622:01000100;1629:01000100;1624:01000100;1649:\
    01000100;1647:01000100;1648:01000100;1642:01000100;1650:01000100;1652:01000100;1653:01000100;1\
    645:01000100;1651:01000100;1643:01000100;1644:01000100;1654:01000100;1646:01000100;1684:101000\
    1;1683:101000;1684:01000100;1680:1010001;1684:101000;1685:101000;1681:101000;1686:101000;1684:\
    010001001;1680:101000;1681:01000100;1686:01000100;1682:101000;1701:1010001;1700:1010001;1701:0\
    1000100;1696:1010001;1702:1010001;1703:1010001;1704:1010001;1698:1010001;1705:1010001;1703:010\
    00100;1697:1010001;1698:01000100;1705:01000100;1699:1010001;1652:010001001;1647:010001001;1651\
    :010001001;1643:010001001;1649:010001001;1653:010001001;1645:010001001;1648:010001001;1642:010\
    001001;1650:010001001;1644:010001001;1654:010001001;1646:010001001;1670:01000100;1668:01000100;\
    1669:01000100;1664:01000100;1671:01000100;1670:010001001;1672:01000100;1666:01000100;1669:010\
    001001;1664:010001001;1671:010001001;1665:01000100;1673:01000100;1667:01000100;1703:101000;170\
    0:101000;1703:010001001;1697:101000;1701:101000;1704:101000;1698:101000;1705:101000;1701:01000\
    1001;1696:101000;1702:101000;1698:010001001;1705:010001001;1699:101000;1717:1010001;1716:10100\
    0;1717:01000100;1713:1010001;1718:1010001;1717:101000;1719:101000;1714:101000;1720:101000;1717\
    :010001001;1713:101000;1718:101000;1714:01000100;1720:01000100;1715:101000"

/-- The route validity condition for a column of row 314. -/
abbrev RouteRow314Check (j : Fin 136) : Prop :=
  let route := (RouteRow314[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (314, 314 + j.val) = true

theorem RouteRow314OK : ∀ j : Fin 136, RouteRow314Check j :=
  Scan346350.checkRow (w := 136) RouteRow314 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (314, 314 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow314Valid (j : Fin 450) (h : 314 ≤ j.val) :
    let route := (RouteRow314[j.val - 314]?).getD default
    gluing (present := flagsPresent) ((314 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 314 < 136 := @Nat.sub_lt_sub_right j.val 450 314 h j.isLt
  let k : Fin 136 := ⟨j.val - 314, hj⟩
  have he : 314 + (j.val - 314) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow314OK k
  unfold RouteRow314Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (314 : Fin 450).val = 314 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((314 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 315. -/
def RouteRow315 : Array (Route 2) := doubleRoutes% "1390:100010;1394:100010;1397:100010;1394:10001\
    01;1778:01;1391:100010;1778:1010010;1392:100010;1395:100010;1393:100010;1396:100010;1395:10001\
    01;1396:1000101;1457:100010;1461:100010;1464:100010;1461:1000101;1465:100010;1456:100010;1458:\
    100010;1456:1000101;1459:100010;1462:100010;1460:100010;1463:100010;1462:1000101;1463:1000101;\
    1492:1000101;1498:1000101;1500:1000101;1495:1000101;1491:1000101;1493:1000101;1490:1000101;149\
    9:1000101;1494:1000101;1496:1000101;1501:1000101;1497:1000101;1555:1000101;1561:1000101;1563:1\
    000101;1558:1000101;1564:1000101;1554:1000101;1556:1000101;1553:1000101;1562:1000101;1557:1000\
    101;1559:1000101;1565:1000101;1560:1000101;1504:1000101;1511:1000101;1513:1000101;1508:1000101;\
    1503:1000101;1505:1000101;1502:1000101;1506:1000101;1512:1000101;1507:1000101;1509:1000101;15\
    14:1000101;1510:1000101;1568:1000101;1575:1000101;1577:1000101;1572:1000101;1578:1000101;1567:\
    1000101;1569:1000101;1566:1000101;1570:1000101;1576:1000101;1571:1000101;1573:1000101;1579:100\
    0101;1574:1000101;1516:100010;1519:100010;1522:100010;1519:1000101;1515:100010;1517:100010;151\
    5:1000101;1520:100010;1518:100010;1521:100010;1520:1000101;1523:100010;1521:1000101;1581:10001\
    0;1584:100010;1587:100010;1584:1000101;1588:100010;1580:100010;1582:100010;1580:1000101;1585:1\
    00010;1583:100010;1586:100010;1585:1000101;1589:100010;1586:1000101;1525:100010;1529:100010;15\
    32:100010;1529:1000101;1524:100010;1526:100010;1524:1000101;1527:100010;1530:100010;1528:10001\
    0;1531:100010;1530:1000101;1533:100010;1531:1000101;1591:100010;1595:100010;1598:100010;1595:1\
    000101;1599:100010;1590:100010;1592:100010;1590:1000101;1593:100010;1596:100010;1594:100010;15\
    97:100010;1596:1000101;1600:100010;1597:1000101"

/-- The route validity condition for a column of row 315. -/
abbrev RouteRow315Check (j : Fin 135) : Prop :=
  let route := (RouteRow315[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (315, 315 + j.val) = true

theorem RouteRow315OK : ∀ j : Fin 135, RouteRow315Check j :=
  Scan346350.checkRow (w := 135) RouteRow315 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (315, 315 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow315Valid (j : Fin 450) (h : 315 ≤ j.val) :
    let route := (RouteRow315[j.val - 315]?).getD default
    gluing (present := flagsPresent) ((315 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 315 < 135 := @Nat.sub_lt_sub_right j.val 450 315 h j.isLt
  let k : Fin 135 := ⟨j.val - 315, hj⟩
  have he : 315 + (j.val - 315) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow315OK k
  unfold RouteRow315Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (315 : Fin 450).val = 315 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((315 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 316. -/
def RouteRow316 : Array (Route 2) := doubleRoutes% "1390:00010;1397:00010;1394:000101;1778:101;139\
    5:00010;1393:00010;1396:00010;1391:00010;1778:010010;1392:00010;1395:000101;1396:000101;1461:0\
    0010;1457:00010;1464:00010;1461:000101;1465:00010;1456:00010;1462:00010;1460:00010;1463:00010;\
    1458:00010;1456:000101;1459:00010;1462:000101;1463:000101;1498:000101;1492:000101;1500:000101;\
    1495:000101;1491:000101;1499:000101;1494:000101;1493:000101;1490:000101;1496:000101;1501:00010\
    1;1497:000101;1561:000101;1555:000101;1563:000101;1558:000101;1564:000101;1554:000101;1562:000\
    101;1557:000101;1556:000101;1553:000101;1559:000101;1565:000101;1560:000101;1519:00010;1516:00\
    010;1522:00010;1519:000101;1515:00010;1520:00010;1518:00010;1521:00010;1517:00010;1515:000101;\
    1520:000101;1523:00010;1521:000101;1584:00010;1581:00010;1587:00010;1584:000101;1588:00010;158\
    0:00010;1585:00010;1583:00010;1586:00010;1582:00010;1580:000101;1585:000101;1589:00010;1586:00\
    0101;1511:000101;1504:000101;1513:000101;1508:000101;1503:000101;1512:000101;1507:000101;1505:\
    000101;1502:000101;1506:000101;1509:000101;1514:000101;1510:000101;1575:000101;1568:000101;157\
    7:000101;1572:000101;1578:000101;1567:000101;1576:000101;1571:000101;1569:000101;1566:000101;1\
    570:000101;1573:000101;1579:000101;1574:000101;1529:00010;1525:00010;1532:00010;1529:000101;15\
    24:00010;1530:00010;1528:00010;1531:00010;1526:00010;1524:000101;1527:00010;1530:000101;1533:0\
    0010;1531:000101;1595:00010;1591:00010;1598:00010;1595:000101;1599:00010;1590:00010;1596:00010;\
    1594:00010;1597:00010;1592:00010;1590:000101;1593:00010;1596:000101;1600:00010;1597:000101"

/-- The route validity condition for a column of row 316. -/
abbrev RouteRow316Check (j : Fin 134) : Prop :=
  let route := (RouteRow316[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (316, 316 + j.val) = true

theorem RouteRow316OK : ∀ j : Fin 134, RouteRow316Check j :=
  Scan346350.checkRow (w := 134) RouteRow316 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (316, 316 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow316Valid (j : Fin 450) (h : 316 ≤ j.val) :
    let route := (RouteRow316[j.val - 316]?).getD default
    gluing (present := flagsPresent) ((316 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 316 < 134 := @Nat.sub_lt_sub_right j.val 450 316 h j.isLt
  let k : Fin 134 := ⟨j.val - 316, hj⟩
  have he : 316 + (j.val - 316) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow316OK k
  unfold RouteRow316Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (316 : Fin 450).val = 316 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((316 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 317. -/
def RouteRow317 : Array (Route 2) := doubleRoutes% "1721:0100;1779:000100;1781:010001;1779:101;178\
    1:10;1780:101;1779:01;1781:0;1780:01;1779:010010;1780:000100;1750:100010;1750:00010;1753:00010;\
    1750:000101000;1754:00010;1749:00010;1751:100010;1749:1000101;1752:100010;1751:00010;1749:000\
    101;1752:00010;1751:000101000;1752:000101000;1737:0100000;1737:10100000;1738:0100000;1733:0100\
    000;1735:0100000;1736:0100000;1731:0100000;1736:10100000;1731:10100000;1732:0100000;1739:01000\
    00;1734:0100000;1763:1000101000;1763:000101000;1764:0100000;1760:000101000;1765:000101000;1762\
    :0100000;1763:0100000;1759:0100000;1763:10100000;1759:10100000;1760:0100000;1765:0100000;1761:\
    0100000;1743:0100;1746:0100;1747:0100;1743:0100000;1741:0100;1742:0100;1740:0100;1744:0100;174\
    5:0100;1741:0100000;1742:0100000;1748:0100;1744:0100000;1768:1000101;1770:1000101;1771:0100;17\
    68:1000101000;1772:1000101;1767:0100;1768:0100;1766:0100;1769:0100;1770:0100;1767:0100000;1768\
    :0100000;1772:0100;1769:0100000;1746:10100;1743:10100;1747:10100;1743:10100000;1741:10100;1745\
    :10100;1741:10100000;1742:10100;1740:10100;1744:10100;1742:10100000;1748:10100;1744:10100000;1\
    770:000101;1768:000101;1771:10100;1768:000101000;1772:000101;1767:10100;1770:10100;1767:101000\
    00;1768:10100;1766:10100;1769:10100;1768:10100000;1772:10100;1769:10100000;1751:0100;1751:1010\
    0;1753:0100;1751:0100000;1749:01001;1750:0100;1749:0100;1752:0100;1750:10100;1749:10100;1752:1\
    0100;1750:0100000;1754:0100;1752:0100000;1774:100010;1774:00010;1776:0100;1774:000101000;1777:\
    00010;1773:00010;1774:0100;1773:0100;1775:0100;1774:10100;1773:10100;1775:10100;1774:0100000;1\
    777:0100;1775:0100000"

/-- The route validity condition for a column of row 317. -/
abbrev RouteRow317Check (j : Fin 133) : Prop :=
  let route := (RouteRow317[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (317, 317 + j.val) = true

theorem RouteRow317OK : ∀ j : Fin 133, RouteRow317Check j :=
  Scan346350.checkRow (w := 133) RouteRow317 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (317, 317 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow317Valid (j : Fin 450) (h : 317 ≤ j.val) :
    let route := (RouteRow317[j.val - 317]?).getD default
    gluing (present := flagsPresent) ((317 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 317 < 133 := @Nat.sub_lt_sub_right j.val 450 317 h j.isLt
  let k : Fin 133 := ⟨j.val - 317, hj⟩
  have he : 317 + (j.val - 317) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow317OK k
  unfold RouteRow317Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (317 : Fin 450).val = 317 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((317 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 318. -/
def RouteRow318 : Array (Route 2) := doubleRoutes% "1390:000101000;1393:000101000;1395:1000101000;\
    1778:101000;1396:1000101000;1395:000101000;1778:01000;1396:000101000;1391:000101000;1392:00010\
    1000;1461:1000101000;1461:000101000;1464:000101000;1457:000101000;1465:000101000;1460:00010100\
    0;1462:1000101000;1456:1000101000;1463:1000101000;1462:000101000;1456:000101000;1463:000101000;\
    1458:000101000;1459:000101000;1486:1000101000;1486:000101000;1488:000101000;1482:000101000;14\
    85:000101000;1487:1000101000;1481:1000101000;1487:000101000;1481:000101000;1483:000101000;1489\
    :000101000;1484:000101000;1548:1000101000;1548:000101000;1550:000101000;1544:000101000;1551:00\
    0101000;1547:000101000;1549:1000101000;1543:1000101000;1549:000101000;1543:000101000;1545:0001\
    01000;1552:000101000;1546:000101000;1508:1000101000;1511:1000101000;1513:1000101000;1504:10001\
    01000;1507:1000101000;1509:1000101000;1502:1000101000;1510:1000101000;1512:1000101000;1503:100\
    0101000;1505:1000101000;1514:1000101000;1506:1000101000;1572:1000101000;1575:1000101000;1577:1\
    000101000;1568:1000101000;1578:1000101000;1571:1000101000;1573:1000101000;1566:1000101000;1574\
    :1000101000;1576:1000101000;1567:1000101000;1569:1000101000;1579:1000101000;1570:1000101000;15\
    11:000101000;1508:000101000;1513:000101000;1504:000101000;1507:000101000;1512:000101000;1503:0\
    00101000;1509:000101000;1502:000101000;1510:000101000;1505:000101000;1514:000101000;1506:00010\
    1000;1575:000101000;1572:000101000;1577:000101000;1568:000101000;1578:000101000;1571:000101000;\
    1576:000101000;1567:000101000;1573:000101000;1566:000101000;1574:000101000;1569:000101000;157\
    9:000101000;1570:000101000;1529:1000101000;1529:000101000;1532:000101000;1525:000101000;1528:0\
    00101000;1530:1000101000;1524:1000101000;1531:1000101000;1530:000101000;1524:000101000;1531:00\
    0101000;1526:000101000;1533:000101000;1527:000101000;1595:1000101000;1595:000101000;1598:00010\
    1000;1591:000101000;1599:000101000;1594:000101000;1596:1000101000;1590:1000101000;1597:1000101\
    000;1596:000101000;1590:000101000;1597:000101000;1592:000101000;1600:000101000;1593:000101000"

/-- The route validity condition for a column of row 318. -/
abbrev RouteRow318Check (j : Fin 132) : Prop :=
  let route := (RouteRow318[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (318, 318 + j.val) = true

theorem RouteRow318OK : ∀ j : Fin 132, RouteRow318Check j :=
  Scan346350.checkRow (w := 132) RouteRow318 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (318, 318 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow318Valid (j : Fin 450) (h : 318 ≤ j.val) :
    let route := (RouteRow318[j.val - 318]?).getD default
    gluing (present := flagsPresent) ((318 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 318 < 132 := @Nat.sub_lt_sub_right j.val 450 318 h j.isLt
  let k : Fin 132 := ⟨j.val - 318, hj⟩
  have he : 318 + (j.val - 318) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow318OK k
  unfold RouteRow318Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (318 : Fin 450).val = 318 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((318 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 319. -/
def RouteRow319 : Array (Route 2) := doubleRoutes% "1268:00010;1270:01001;1269:01001;1271:01001;12\
    70:101001;1269:00010;1271:00010;1272:01001;1273:00010;1335:100010;1335:00010;1341:00010;1338:0\
    0010;1342:00010;1333:00010;1336:100010;1334:100010;1337:100010;1336:00010;1334:00010;1337:0001\
    0;1339:00010;1340:00010;1314:01001;1314:101001;1318:01001;1316:01001;1311:01001;1313:01001;131\
    2:01001;1313:101001;1312:101001;1315:01001;1319:01001;1317:01001;1367:100010;1367:00010;1370:0\
    0010;1368:00010;1371:00010;1365:00010;1367:01001;1366:01001;1367:101001;1366:00010;1368:01001;\
    1371:01001;1369:00010;1323:01001;1327:01001;1331:01001;1329:01001;1320:01001;1322:01001;1321:0\
    1001;1324:01001;1326:01001;1325:01001;1328:01001;1332:01001;1330:01001;1374:100010;1377:100010;\
    1380:01001;1378:100010;1381:100010;1372:01001;1374:01001;1373:01001;1375:01001;1377:01001;137\
    6:01001;1378:01001;1381:01001;1379:01001;1327:101001;1323:101001;1331:101001;1329:101001;1320:\
    101001;1326:101001;1325:101001;1322:101001;1321:101001;1324:101001;1328:101001;1332:101001;133\
    0:101001;1377:00010;1374:00010;1380:00010;1378:00010;1381:00010;1372:00010;1377:101001;1376:00\
    010;1374:101001;1373:00010;1375:00010;1378:101001;1381:101001;1379:00010;1336:01001;1336:10100\
    1;1341:01001;1339:01001;1333:01001;1335:01001;1334:01001;1337:01001;1335:101001;1334:101001;13\
    37:101001;1338:01001;1342:01001;1340:01001;1384:100010;1384:00010;1388:00010;1386:00010;1389:0\
    0010;1382:00010;1384:01001;1383:01001;1385:01001;1384:101001;1383:00010;1385:00010;1386:01001;\
    1389:01001;1387:00010"

/-- The route validity condition for a column of row 319. -/
abbrev RouteRow319Check (j : Fin 131) : Prop :=
  let route := (RouteRow319[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (319, 319 + j.val) = true

theorem RouteRow319OK : ∀ j : Fin 131, RouteRow319Check j :=
  Scan346350.checkRow (w := 131) RouteRow319 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (319, 319 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow319Valid (j : Fin 450) (h : 319 ≤ j.val) :
    let route := (RouteRow319[j.val - 319]?).getD default
    gluing (present := flagsPresent) ((319 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 319 < 131 := @Nat.sub_lt_sub_right j.val 450 319 h j.isLt
  let k : Fin 131 := ⟨j.val - 319, hj⟩
  have he : 319 + (j.val - 319) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow319OK k
  unfold RouteRow319Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (319 : Fin 450).val = 319 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((319 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 320. -/
def RouteRow320 : Array (Route 2) := doubleRoutes% "1390:0100;1778:000100;1392:0100;1394:01001;139\
    3:0100;1396:01001;1394:0100;1396:0100;1526:0100;1530:01001;1532:0100;1530:0100;1533:0100;1524:\
    01001;1525:0100;1524:0100;1527:0100;1529:01001;1528:0100;1531:01001;1529:0100;1531:0100;1425:0\
    100;1431:0100;1432:0100;1428:0100;1423:0100;1424:0100;1422:0100;1430:0100;1426:0100;1427:0100;\
    1433:0100;1429:0100;1556:0100;1562:0100;1563:0100;1559:0100;1565:0100;1554:0100;1555:0100;1553\
    :0100;1561:0100;1557:0100;1558:0100;1564:0100;1560:0100;1437:0100;1444:0100;1445:0100;1441:010\
    0;1435:0100;1436:0100;1434:0100;1438:0100;1443:0100;1439:0100;1440:0100;1446:0100;1442:0100;15\
    69:0100;1576:0100;1577:0100;1573:0100;1579:0100;1567:0100;1568:0100;1566:0100;1570:0100;1575:0\
    100;1571:0100;1572:0100;1578:0100;1574:0100;1449:0100;1452:01001;1454:0100;1452:0100;1447:0100\
    1;1448:0100;1447:0100;1451:01001;1450:0100;1453:01001;1451:0100;1455:0100;1453:0100;1582:0100;\
    1585:01001;1587:0100;1585:0100;1589:0100;1580:01001;1581:0100;1580:0100;1584:01001;1583:0100;1\
    586:01001;1584:0100;1588:0100;1586:0100;1458:0100;1462:01001;1464:0100;1462:0100;1456:01001;14\
    57:0100;1456:0100;1459:0100;1461:01001;1460:0100;1463:01001;1461:0100;1465:0100;1463:0100;1592\
    :0100;1596:01001;1598:0100;1596:0100;1600:0100;1590:01001;1591:0100;1590:0100;1593:0100;1595:0\
    1001;1594:0100;1597:01001;1595:0100;1599:0100;1597:0100"

/-- The route validity condition for a column of row 320. -/
abbrev RouteRow320Check (j : Fin 130) : Prop :=
  let route := (RouteRow320[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (320, 320 + j.val) = true

theorem RouteRow320OK : ∀ j : Fin 130, RouteRow320Check j :=
  Scan346350.checkRow (w := 130) RouteRow320 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (320, 320 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow320Valid (j : Fin 450) (h : 320 ≤ j.val) :
    let route := (RouteRow320[j.val - 320]?).getD default
    gluing (present := flagsPresent) ((320 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 320 < 130 := @Nat.sub_lt_sub_right j.val 450 320 h j.isLt
  let k : Fin 130 := ⟨j.val - 320, hj⟩
  have he : 320 + (j.val - 320) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow320OK k
  unfold RouteRow320Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (320 : Fin 450).val = 320 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((320 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 321. -/
def RouteRow321 : Array (Route 2) := doubleRoutes% "1268:0100;1271:0100;1272:0100;1269:0100000;127\
    3:0100;1270:0100000;1271:0100000;1335:1000101;1338:1000101;1341:1000101;1335:1000101000;1342:1\
    000101;1334:1000101;1336:1000101;1333:1000101;1337:1000101;1339:1000101;1334:1000101000;1340:1\
    000101;1336:1000101000;1337:1000101000;1297:0100000;1299:0100000;1300:0100000;1293:0100000;129\
    5:0100000;1296:0100000;1290:0100000;1298:0100000;1291:0100000;1292:0100000;1301:0100000;1294:0\
    100000;1354:1000101000;1355:1000101000;1356:0100000;1351:1000101000;1357:1000101000;1353:01000\
    00;1354:0100000;1349:0100000;1355:0100000;1350:0100000;1351:0100000;1357:0100000;1352:0100000;\
    1305:0100;1308:0100;1309:0100;1305:0100000;1303:0100;1304:0100;1302:0100;1306:0100;1307:0100;1\
    303:0100000;1304:0100000;1310:0100;1306:0100000;1360:1000101;1362:1000101;1363:0100;1360:10001\
    01000;1364:1000101;1359:0100;1360:0100;1358:0100;1361:0100;1362:0100;1359:0100000;1360:0100000;\
    1364:0100;1361:0100000;1327:0100000;1329:0100000;1331:0100000;1323:0100000;1325:0100000;1326:\
    0100000;1320:0100000;1328:0100000;1321:0100000;1330:0100000;1322:0100000;1332:0100000;1324:010\
    0000;1377:1000101000;1378:1000101000;1380:0100000;1374:1000101000;1381:1000101000;1376:0100000;\
    1377:0100000;1372:0100000;1378:0100000;1373:0100000;1379:0100000;1374:0100000;1381:0100000;13\
    75:0100000;1336:0100;1339:0100;1341:0100;1336:0100000;1334:0100;1335:0100;1333:0100;1337:0100;\
    1338:0100;1334:0100000;1340:0100;1335:0100000;1342:0100;1337:0100000;1384:1000101;1386:1000101;\
    1388:0100;1384:1000101000;1389:1000101;1383:0100;1384:0100;1382:0100;1385:0100;1386:0100;1383\
    :0100000;1387:0100;1384:0100000;1389:0100;1385:0100000"

/-- The route validity condition for a column of row 321. -/
abbrev RouteRow321Check (j : Fin 129) : Prop :=
  let route := (RouteRow321[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (321, 321 + j.val) = true

theorem RouteRow321OK : ∀ j : Fin 129, RouteRow321Check j :=
  Scan346350.checkRow (w := 129) RouteRow321 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (321, 321 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow321Valid (j : Fin 450) (h : 321 ≤ j.val) :
    let route := (RouteRow321[j.val - 321]?).getD default
    gluing (present := flagsPresent) ((321 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 321 < 129 := @Nat.sub_lt_sub_right j.val 450 321 h j.isLt
  let k : Fin 129 := ⟨j.val - 321, hj⟩
  have he : 321 + (j.val - 321) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow321OK k
  unfold RouteRow321Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (321 : Fin 450).val = 321 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((321 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 322. -/
def RouteRow322 : Array (Route 2) := doubleRoutes% "1601:0100;1603:01001;1602:0100;1604:01001;1603\
    :0100;1604:0100;1665:100010;1669:100010;1672:100010;1669:1000101;1673:100010;1664:100010;1666:\
    100010;1664:1000101;1667:100010;1670:100010;1668:100010;1671:100010;1670:1000101;1671:1000101;\
    1633:0100;1639:0100;1640:0100;1636:0100;1631:0100;1632:0100;1630:0100;1638:0100;1634:0100;1635\
    :0100;1641:0100;1637:0100;1689:1000101;1693:1000101;1694:0100;1691:1000101;1695:1000101;1688:0\
    100;1689:0100;1687:0100;1693:0100;1690:0100;1691:0100;1695:0100;1692:0100;1645:0100;1652:0100;\
    1653:0100;1649:0100;1643:0100;1644:0100;1642:0100;1646:0100;1651:0100;1647:0100;1648:0100;1654\
    :0100;1650:0100;1698:1000101;1703:1000101;1704:0100;1701:1000101;1705:1000101;1697:0100;1698:0\
    100;1696:0100;1699:0100;1703:0100;1700:0100;1701:0100;1705:0100;1702:0100;1657:0100;1660:01001;\
    1662:0100;1660:0100;1655:01001;1656:0100;1655:0100;1659:01001;1658:0100;1661:01001;1659:0100;\
    1663:0100;1661:0100;1707:100010;1709:100010;1711:0100;1709:1000101;1712:100010;1706:01001;1707\
    :0100;1706:0100;1709:01001;1708:0100;1710:01001;1709:0100;1712:0100;1710:0100;1666:0100;1670:0\
    1001;1672:0100;1670:0100;1664:01001;1665:0100;1664:0100;1667:0100;1669:01001;1668:0100;1671:01\
    001;1669:0100;1673:0100;1671:0100;1714:100010;1717:100010;1719:0100;1717:1000101;1720:100010;1\
    713:01001;1714:0100;1713:0100;1715:0100;1717:01001;1716:0100;1718:01001;1717:0100;1720:0100;17\
    18:0100"

/-- The route validity condition for a column of row 322. -/
abbrev RouteRow322Check (j : Fin 128) : Prop :=
  let route := (RouteRow322[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (322, 322 + j.val) = true

theorem RouteRow322OK : ∀ j : Fin 128, RouteRow322Check j :=
  Scan346350.checkRow (w := 128) RouteRow322 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (322, 322 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow322Valid (j : Fin 450) (h : 322 ≤ j.val) :
    let route := (RouteRow322[j.val - 322]?).getD default
    gluing (present := flagsPresent) ((322 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 322 < 128 := @Nat.sub_lt_sub_right j.val 450 322 h j.isLt
  let k : Fin 128 := ⟨j.val - 322, hj⟩
  have he : 322 + (j.val - 322) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow322OK k
  unfold RouteRow322Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (322 : Fin 450).val = 322 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((322 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 323. -/
def RouteRow323 : Array (Route 2) := doubleRoutes% "1390:10100;1778:1000100;1392:10100;1394:10100;\
    1396:10100;1530:101001;1526:10100;1532:10100;1530:10100;1533:10100;1524:101001;1529:101001;152\
    8:10100;1531:101001;1525:10100;1524:10100;1527:10100;1529:10100;1531:10100;1431:10100;1425:101\
    00;1432:10100;1428:10100;1423:10100;1430:10100;1426:10100;1424:10100;1422:10100;1427:10100;143\
    3:10100;1429:10100;1562:10100;1556:10100;1563:10100;1559:10100;1565:10100;1554:10100;1561:1010\
    0;1557:10100;1555:10100;1553:10100;1558:10100;1564:10100;1560:10100;1452:101001;1449:10100;145\
    4:10100;1452:10100;1447:101001;1451:101001;1450:10100;1453:101001;1448:10100;1447:10100;1451:1\
    0100;1455:10100;1453:10100;1585:101001;1582:10100;1587:10100;1585:10100;1589:10100;1580:101001;\
    1584:101001;1583:10100;1586:101001;1581:10100;1580:10100;1584:10100;1588:10100;1586:10100;144\
    4:10100;1437:10100;1445:10100;1441:10100;1435:10100;1443:10100;1439:10100;1436:10100;1434:1010\
    0;1438:10100;1440:10100;1446:10100;1442:10100;1576:10100;1569:10100;1577:10100;1573:10100;1579\
    :10100;1567:10100;1575:10100;1571:10100;1568:10100;1566:10100;1570:10100;1572:10100;1578:10100;\
    1574:10100;1462:101001;1458:10100;1464:10100;1462:10100;1456:101001;1461:101001;1460:10100;14\
    63:101001;1457:10100;1456:10100;1459:10100;1461:10100;1465:10100;1463:10100;1596:101001;1592:1\
    0100;1598:10100;1596:10100;1600:10100;1590:101001;1595:101001;1594:10100;1597:101001;1591:1010\
    0;1590:10100;1593:10100;1595:10100;1599:10100;1597:10100"

/-- The route validity condition for a column of row 323. -/
abbrev RouteRow323Check (j : Fin 127) : Prop :=
  let route := (RouteRow323[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (323, 323 + j.val) = true

theorem RouteRow323OK : ∀ j : Fin 127, RouteRow323Check j :=
  Scan346350.checkRow (w := 127) RouteRow323 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (323, 323 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow323Valid (j : Fin 450) (h : 323 ≤ j.val) :
    let route := (RouteRow323[j.val - 323]?).getD default
    gluing (present := flagsPresent) ((323 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 323 < 127 := @Nat.sub_lt_sub_right j.val 450 323 h j.isLt
  let k : Fin 127 := ⟨j.val - 323, hj⟩
  have he : 323 + (j.val - 323) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow323OK k
  unfold RouteRow323Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (323 : Fin 450).val = 323 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((323 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 324. -/
def RouteRow324 : Array (Route 2) := doubleRoutes% "1268:10100;1271:10100;1270:10100000;1271:10100\
    000;1338:000101;1335:000101;1341:000101;1335:000101000;1342:000101;1334:000101;1339:000101;133\
    4:000101000;1340:000101;1336:000101;1333:000101;1337:000101;1336:000101000;1337:000101000;1299\
    :10100000;1297:10100000;1300:10100000;1293:10100000;1295:10100000;1298:10100000;1291:10100000;\
    1296:10100000;1290:10100000;1292:10100000;1301:10100000;1294:10100000;1355:000101000;1354:0001\
    01000;1356:10100000;1351:000101000;1357:000101000;1353:10100000;1355:10100000;1350:10100000;13\
    54:10100000;1349:10100000;1351:10100000;1357:10100000;1352:10100000;1329:10100000;1327:1010000\
    0;1331:10100000;1323:10100000;1325:10100000;1328:10100000;1321:10100000;1330:10100000;1326:101\
    00000;1320:10100000;1322:10100000;1332:10100000;1324:10100000;1378:000101000;1377:000101000;13\
    80:10100000;1374:000101000;1381:000101000;1376:10100000;1378:10100000;1373:10100000;1379:10100\
    000;1377:10100000;1372:10100000;1374:10100000;1381:10100000;1375:10100000;1308:10100;1305:1010\
    0;1309:10100;1305:10100000;1303:10100;1307:10100;1303:10100000;1304:10100;1302:10100;1306:1010\
    0;1304:10100000;1310:10100;1306:10100000;1362:000101;1360:000101;1363:10100;1360:000101000;136\
    4:000101;1359:10100;1362:10100;1359:10100000;1360:10100;1358:10100;1361:10100;1360:10100000;13\
    64:10100;1361:10100000;1339:10100;1336:10100;1341:10100;1336:10100000;1334:10100;1338:10100;13\
    34:10100000;1340:10100;1335:10100;1333:10100;1337:10100;1335:10100000;1342:10100;1337:10100000;\
    1386:000101;1384:000101;1388:10100;1384:000101000;1389:000101;1383:10100;1386:10100;1383:1010\
    0000;1387:10100;1384:10100;1382:10100;1385:10100;1384:10100000;1389:10100;1385:10100000"

/-- The route validity condition for a column of row 324. -/
abbrev RouteRow324Check (j : Fin 126) : Prop :=
  let route := (RouteRow324[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (324, 324 + j.val) = true

theorem RouteRow324OK : ∀ j : Fin 126, RouteRow324Check j :=
  Scan346350.checkRow (w := 126) RouteRow324 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (324, 324 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow324Valid (j : Fin 450) (h : 324 ≤ j.val) :
    let route := (RouteRow324[j.val - 324]?).getD default
    gluing (present := flagsPresent) ((324 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 324 < 126 := @Nat.sub_lt_sub_right j.val 450 324 h j.isLt
  let k : Fin 126 := ⟨j.val - 324, hj⟩
  have he : 324 + (j.val - 324) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow324OK k
  unfold RouteRow324Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (324 : Fin 450).val = 324 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((324 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 325. -/
def RouteRow325 : Array (Route 2) := doubleRoutes% "1601:10100;1603:10100;1604:10100;1669:00010;16\
    65:00010;1672:00010;1669:000101;1673:00010;1664:00010;1670:00010;1668:00010;1671:00010;1666:00\
    010;1664:000101;1667:00010;1670:000101;1671:000101;1639:10100;1633:10100;1640:10100;1636:10100;\
    1631:10100;1638:10100;1634:10100;1632:10100;1630:10100;1635:10100;1641:10100;1637:10100;1693:\
    000101;1689:000101;1694:10100;1691:000101;1695:000101;1688:10100;1693:10100;1690:10100;1689:10\
    100;1687:10100;1691:10100;1695:10100;1692:10100;1660:101001;1657:10100;1662:10100;1660:10100;1\
    655:101001;1659:101001;1658:10100;1661:101001;1656:10100;1655:10100;1659:10100;1663:10100;1661\
    :10100;1709:00010;1707:00010;1711:10100;1709:000101;1712:00010;1706:00010;1709:101001;1708:101\
    00;1710:00010;1707:10100;1706:10100;1709:10100;1712:10100;1710:10100;1652:10100;1645:10100;165\
    3:10100;1649:10100;1643:10100;1651:10100;1647:10100;1644:10100;1642:10100;1646:10100;1648:1010\
    0;1654:10100;1650:10100;1703:000101;1698:000101;1704:10100;1701:000101;1705:000101;1697:10100;\
    1703:10100;1700:10100;1698:10100;1696:10100;1699:10100;1701:10100;1705:10100;1702:10100;1670:1\
    01001;1666:10100;1672:10100;1670:10100;1664:101001;1669:101001;1668:10100;1671:101001;1665:101\
    00;1664:10100;1667:10100;1669:10100;1673:10100;1671:10100;1717:00010;1714:00010;1719:10100;171\
    7:000101;1720:00010;1713:00010;1717:101001;1716:10100;1718:00010;1714:10100;1713:10100;1715:10\
    100;1717:10100;1720:10100;1718:10100"

/-- The route validity condition for a column of row 325. -/
abbrev RouteRow325Check (j : Fin 125) : Prop :=
  let route := (RouteRow325[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (325, 325 + j.val) = true

theorem RouteRow325OK : ∀ j : Fin 125, RouteRow325Check j :=
  Scan346350.checkRow (w := 125) RouteRow325 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (325, 325 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow325Valid (j : Fin 450) (h : 325 ≤ j.val) :
    let route := (RouteRow325[j.val - 325]?).getD default
    gluing (present := flagsPresent) ((325 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 325 < 125 := @Nat.sub_lt_sub_right j.val 450 325 h j.isLt
  let k : Fin 125 := ⟨j.val - 325, hj⟩
  have he : 325 + (j.val - 325) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow325OK k
  unfold RouteRow325Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (325 : Fin 450).val = 325 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((325 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 326. -/
def RouteRow326 : Array (Route 2) := doubleRoutes% "1390:0100000;1392:0100000;1530:0100000;1530:10\
    100000;1532:0100000;1526:0100000;1533:0100000;1528:0100000;1529:0100000;1524:0100000;1531:0100\
    000;1529:10100000;1524:10100000;1531:10100000;1525:0100000;1527:0100000;1419:0100000;1419:1010\
    0000;1420:0100000;1415:0100000;1417:0100000;1418:0100000;1413:0100000;1418:10100000;1413:10100\
    000;1414:0100000;1421:0100000;1416:0100000;1549:0100000;1549:10100000;1550:0100000;1545:010000\
    0;1552:0100000;1547:0100000;1548:0100000;1543:0100000;1548:10100000;1543:10100000;1544:0100000;\
    1551:0100000;1546:0100000;1441:0100000;1444:0100000;1445:0100000;1437:0100000;1439:0100000;14\
    40:0100000;1434:0100000;1442:0100000;1443:0100000;1435:0100000;1436:0100000;1446:0100000;1438:\
    0100000;1573:0100000;1576:0100000;1577:0100000;1569:0100000;1579:0100000;1571:0100000;1572:010\
    0000;1566:0100000;1574:0100000;1575:0100000;1567:0100000;1568:0100000;1578:0100000;1570:010000\
    0;1444:10100000;1441:10100000;1445:10100000;1437:10100000;1439:10100000;1443:10100000;1435:101\
    00000;1440:10100000;1434:10100000;1442:10100000;1436:10100000;1446:10100000;1438:10100000;1576\
    :10100000;1573:10100000;1577:10100000;1569:10100000;1579:10100000;1571:10100000;1575:10100000;\
    1567:10100000;1572:10100000;1566:10100000;1574:10100000;1568:10100000;1578:10100000;1570:10100\
    000;1462:0100000;1462:10100000;1464:0100000;1458:0100000;1460:0100000;1461:0100000;1456:010000\
    0;1463:0100000;1461:10100000;1456:10100000;1463:10100000;1457:0100000;1465:0100000;1459:010000\
    0;1596:0100000;1596:10100000;1598:0100000;1592:0100000;1600:0100000;1594:0100000;1595:0100000;\
    1590:0100000;1597:0100000;1595:10100000;1590:10100000;1597:10100000;1591:0100000;1599:0100000;\
    1593:0100000"

/-- The route validity condition for a column of row 326. -/
abbrev RouteRow326Check (j : Fin 124) : Prop :=
  let route := (RouteRow326[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (326, 326 + j.val) = true

theorem RouteRow326OK : ∀ j : Fin 124, RouteRow326Check j :=
  Scan346350.checkRow (w := 124) RouteRow326 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (326, 326 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow326Valid (j : Fin 450) (h : 326 ≤ j.val) :
    let route := (RouteRow326[j.val - 326]?).getD default
    gluing (present := flagsPresent) ((326 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 326 < 124 := @Nat.sub_lt_sub_right j.val 450 326 h j.isLt
  let k : Fin 124 := ⟨j.val - 326, hj⟩
  have he : 326 + (j.val - 326) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow326OK k
  unfold RouteRow326Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (326 : Fin 450).val = 326 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((326 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 327. -/
def RouteRow327 : Array (Route 2) := doubleRoutes% "1601:0100000;1669:1000101000;1669:000101000;16\
    72:000101000;1665:000101000;1673:000101000;1668:000101000;1670:1000101000;1664:1000101000;1671\
    :1000101000;1670:000101000;1664:000101000;1671:000101000;1666:000101000;1667:000101000;1627:01\
    00000;1627:10100000;1628:0100000;1623:0100000;1625:0100000;1626:0100000;1621:0100000;1626:1010\
    0000;1621:10100000;1622:0100000;1629:0100000;1624:0100000;1684:1000101000;1684:000101000;1685:\
    0100000;1681:000101000;1686:000101000;1683:0100000;1684:0100000;1680:0100000;1684:10100000;168\
    0:10100000;1681:0100000;1686:0100000;1682:0100000;1649:0100000;1652:0100000;1653:0100000;1645:\
    0100000;1647:0100000;1648:0100000;1642:0100000;1650:0100000;1651:0100000;1643:0100000;1644:010\
    0000;1654:0100000;1646:0100000;1701:1000101000;1703:1000101000;1704:0100000;1698:1000101000;17\
    05:1000101000;1700:0100000;1701:0100000;1696:0100000;1702:0100000;1703:0100000;1697:0100000;16\
    98:0100000;1705:0100000;1699:0100000;1652:10100000;1649:10100000;1653:10100000;1645:10100000;1\
    647:10100000;1651:10100000;1643:10100000;1648:10100000;1642:10100000;1650:10100000;1644:101000\
    00;1654:10100000;1646:10100000;1703:000101000;1701:000101000;1704:10100000;1698:000101000;1705\
    :000101000;1700:10100000;1703:10100000;1697:10100000;1701:10100000;1696:10100000;1702:10100000;\
    1698:10100000;1705:10100000;1699:10100000;1670:0100000;1670:10100000;1672:0100000;1666:010000\
    0;1668:0100000;1669:0100000;1664:0100000;1671:0100000;1669:10100000;1664:10100000;1671:1010000\
    0;1665:0100000;1673:0100000;1667:0100000;1717:1000101000;1717:000101000;1719:0100000;1714:0001\
    01000;1720:000101000;1716:0100000;1717:0100000;1713:0100000;1718:0100000;1717:10100000;1713:10\
    100000;1718:10100000;1714:0100000;1720:0100000;1715:0100000"

/-- The route validity condition for a column of row 327. -/
abbrev RouteRow327Check (j : Fin 123) : Prop :=
  let route := (RouteRow327[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (327, 327 + j.val) = true

theorem RouteRow327OK : ∀ j : Fin 123, RouteRow327Check j :=
  Scan346350.checkRow (w := 123) RouteRow327 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (327, 327 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow327Valid (j : Fin 450) (h : 327 ≤ j.val) :
    let route := (RouteRow327[j.val - 327]?).getD default
    gluing (present := flagsPresent) ((327 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 327 < 123 := @Nat.sub_lt_sub_right j.val 450 327 h j.isLt
  let k : Fin 123 := ⟨j.val - 327, hj⟩
  have he : 327 + (j.val - 327) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow327OK k
  unfold RouteRow327Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (327 : Fin 450).val = 327 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((327 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 328. -/
def RouteRow328 : Array (Route 2) := doubleRoutes% "1782:0;1783:10100101000;1784:0000;1783:0000;17\
    85:0000;1783:10100101;1784:0;1783:0;1785:0;1787:10100101;1786:0;1788:10100101;1787:0;1788:0;18\
    16:0;1818:0000;1819:0000;1817:0000;1818:0;1819:0;1817:0;1823:0;1820:0;1821:0;1824:0;1822:0;182\
    5:0000;1827:0000;1828:0000;1826:0000;1829:0000;1831:0000;1832:0000;1830:0000;1836:0000;1833:00\
    00;1834:0000;1837:0000;1835:0000;1825:0;1831:0;1832:0;1830:0;1827:0;1828:0;1826:0;1829:0;1836:\
    0;1833:0;1834:0;1837:0;1835:0;1838:0;1840:0000;1841:0000;1839:0000;1842:0000;1840:0;1841:0;183\
    9:0;1842:0;1846:0;1843:0;1844:0;1847:0;1845:0;1848:0;1849:10100101000;1850:0000;1849:0000;1849\
    :10100101;1850:0;1849:0;1852:10100101;1851:0;1853:10100101;1852:0;1854:0;1853:0;1855:0000;1856\
    :10100101000;1857:0000;1856:0000;1858:0000;1859:10100101000;1860:0000;1859:0000;1862:101001010\
    00;1861:0000;1863:10100101000;1862:0000;1864:0000;1863:0000;1855:0;1859:10100101;1860:0;1859:0;\
    1856:10100101;1857:0;1856:0;1858:0;1862:10100101;1861:0;1863:10100101;1862:0;1864:0;1863:0;18\
    65:0;1866:10100101000;1867:0000;1866:0000;1868:0000;1866:10100101;1867:0;1866:0;1868:0;1870:10\
    100101;1869:0;1871:10100101;1870:0;1872:0;1871:0"

/-- The route validity condition for a column of row 328. -/
abbrev RouteRow328Check (j : Fin 122) : Prop :=
  let route := (RouteRow328[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (328, 328 + j.val) = true

theorem RouteRow328OK : ∀ j : Fin 122, RouteRow328Check j :=
  Scan346350.checkRow (w := 122) RouteRow328 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (328, 328 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow328Valid (j : Fin 450) (h : 328 ≤ j.val) :
    let route := (RouteRow328[j.val - 328]?).getD default
    gluing (present := flagsPresent) ((328 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 328 < 122 := @Nat.sub_lt_sub_right j.val 450 328 h j.isLt
  let k : Fin 122 := ⟨j.val - 328, hj⟩
  have he : 328 + (j.val - 328) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow328OK k
  unfold RouteRow328Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (328 : Fin 450).val = 328 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((328 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 329. -/
def RouteRow329 : Array (Route 2) := doubleRoutes% "1782:10;1784:10000;1783:10000;1785:10000;1783:\
    0100101;1787:0100101;1786:10;1788:0100101;1784:10;1783:10;1785:10;1787:10;1788:10;1818:10000;1\
    816:10;1819:10000;1817:10000;1818:10;1823:10;1820:10;1819:10;1817:10;1821:10;1824:10;1822:10;1\
    827:10000;1825:10000;1828:10000;1826:10000;1829:10000;1831:10000;1836:10000;1833:10000;1832:10\
    000;1830:10000;1834:10000;1837:10000;1835:10000;1849:0100101000;1848:10;1850:10000;1849:10000;\
    1849:0100101;1852:0100101;1851:10;1853:0100101;1850:10;1849:10;1852:10;1854:10;1853:10;1856:01\
    00101000;1855:10000;1857:10000;1856:10000;1858:10000;1859:0100101000;1862:0100101000;1861:1000\
    0;1863:0100101000;1860:10000;1859:10000;1862:10000;1864:10000;1863:10000;1831:10;1825:10;1832:\
    10;1830:10;1827:10;1836:10;1833:10;1828:10;1826:10;1829:10;1834:10;1837:10;1835:10;1840:10000;\
    1838:10;1841:10000;1839:10000;1842:10000;1840:10;1846:10;1843:10;1841:10;1839:10;1842:10;1844:\
    10;1847:10;1845:10;1859:0100101;1855:10;1860:10;1859:10;1856:0100101;1862:0100101;1861:10;1863\
    :0100101;1857:10;1856:10;1858:10;1862:10;1864:10;1863:10;1866:0100101000;1865:10;1867:10000;18\
    66:10000;1868:10000;1866:0100101;1870:0100101;1869:10;1871:0100101;1867:10;1866:10;1868:10;187\
    0:10;1872:10;1871:10"

/-- The route validity condition for a column of row 329. -/
abbrev RouteRow329Check (j : Fin 121) : Prop :=
  let route := (RouteRow329[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (329, 329 + j.val) = true

theorem RouteRow329OK : ∀ j : Fin 121, RouteRow329Check j :=
  Scan346350.checkRow (w := 121) RouteRow329 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (329, 329 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow329Valid (j : Fin 450) (h : 329 ≤ j.val) :
    let route := (RouteRow329[j.val - 329]?).getD default
    gluing (present := flagsPresent) ((329 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 329 < 121 := @Nat.sub_lt_sub_right j.val 450 329 h j.isLt
  let k : Fin 121 := ⟨j.val - 329, hj⟩
  have he : 329 + (j.val - 329) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow329OK k
  unfold RouteRow329Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (329 : Fin 450).val = 329 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((329 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 330. -/
def RouteRow330 : Array (Route 2) := doubleRoutes% "1873:0000;2014:;1874:0000;1875:0100101000;1876\
    :0000;1875:0000;1877:0000;1876:10000;1875:10000;1877:10000;1876:00001;1877:00001;1894:00001;18\
    94:100001;1895:00001;1893:00001;1899:00001;1900:00001;1896:00001;1900:100001;1896:100001;1897:\
    00001;1901:00001;1898:00001;1903:00001;1903:100001;1904:00001;1902:00001;1905:00001;1909:00001;\
    1910:00001;1906:00001;1910:100001;1906:100001;1907:00001;1911:00001;1908:00001;1912:0000;1913\
    :0000;1914:0000;1912:00001;1916:0000;1917:0000;1915:0000;1918:0000;1919:0000;1916:00001;1917:0\
    0001;1920:0000;1918:00001;1921:0000;1922:0000;1923:0000;1921:00001;1924:0000;1926:0000;1927:00\
    00;1925:0000;1928:0000;1929:0000;1926:00001;1927:00001;1930:0000;1928:00001;1913:10000;1912:10\
    000;1914:10000;1912:100001;1916:10000;1919:10000;1916:100001;1917:10000;1915:10000;1918:10000;\
    1917:100001;1920:10000;1918:100001;1922:10000;1921:10000;1923:10000;1921:100001;1924:10000;192\
    6:10000;1929:10000;1926:100001;1927:10000;1925:10000;1928:10000;1927:100001;1930:10000;1928:10\
    0001;1931:0000;1931:10000;1932:0000;1931:00001;1933:0100101000;1934:0000;1933:0000;1935:0000;1\
    934:10000;1933:10000;1935:10000;1934:00001;1936:0000;1935:00001;1937:0000;1937:10000;1938:0000;\
    1937:00001;1939:0000;1940:0100101000;1941:0000;1940:0000;1942:0000;1941:10000;1940:10000;1942\
    :10000;1941:00001;1943:0000;1942:00001"

/-- The route validity condition for a column of row 330. -/
abbrev RouteRow330Check (j : Fin 120) : Prop :=
  let route := (RouteRow330[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (330, 330 + j.val) = true

theorem RouteRow330OK : ∀ j : Fin 120, RouteRow330Check j :=
  Scan346350.checkRow (w := 120) RouteRow330 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (330, 330 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow330Valid (j : Fin 450) (h : 330 ≤ j.val) :
    let route := (RouteRow330[j.val - 330]?).getD default
    gluing (present := flagsPresent) ((330 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 330 < 120 := @Nat.sub_lt_sub_right j.val 450 330 h j.isLt
  let k : Fin 120 := ⟨j.val - 330, hj⟩
  have he : 330 + (j.val - 330) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow330OK k
  unfold RouteRow330Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (330 : Fin 450).val = 330 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((330 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 331. -/
def RouteRow331 : Array (Route 2) := doubleRoutes% "1782:00001;1785:00001;1786:00001;1787:00001;17\
    83:010001;1788:00001;1787:100001;1783:1010001;1788:100001;1784:010001;1785:010001;1804:010001;\
    1804:1010001;1805:010001;1800:010001;1806:010001;1807:010001;1801:010001;1807:1010001;1801:101\
    0001;1802:010001;1808:010001;1803:010001;1810:00001;1810:100001;1811:00001;1809:00001;1812:000\
    01;1813:00001;1814:00001;1810:010001;1814:100001;1810:1010001;1811:010001;1815:00001;1812:0100\
    01;1830:010001;1831:010001;1832:010001;1825:010001;1833:010001;1834:010001;1826:010001;1835:01\
    0001;1836:010001;1827:010001;1828:010001;1837:010001;1829:010001;1839:00001;1840:00001;1841:00\
    001;1838:00001;1842:00001;1843:00001;1844:00001;1839:010001;1845:00001;1846:00001;1840:010001;\
    1841:010001;1847:00001;1842:010001;1831:1010001;1830:1010001;1832:1010001;1825:1010001;1833:10\
    10001;1836:1010001;1827:1010001;1834:1010001;1826:1010001;1835:1010001;1828:1010001;1837:10100\
    01;1829:1010001;1840:100001;1839:100001;1841:100001;1838:100001;1842:100001;1843:100001;1846:1\
    00001;1840:1010001;1844:100001;1839:1010001;1845:100001;1841:1010001;1847:100001;1842:1010001;\
    1859:010001;1859:1010001;1860:010001;1855:010001;1861:010001;1862:010001;1856:010001;1863:0100\
    01;1862:1010001;1856:1010001;1863:1010001;1857:010001;1864:010001;1858:010001;1866:00001;1866:\
    100001;1867:00001;1865:00001;1868:00001;1869:00001;1870:00001;1866:010001;1871:00001;1870:1000\
    01;1866:1010001;1871:100001;1867:010001;1872:00001;1868:010001"

/-- The route validity condition for a column of row 331. -/
abbrev RouteRow331Check (j : Fin 119) : Prop :=
  let route := (RouteRow331[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (331, 331 + j.val) = true

theorem RouteRow331OK : ∀ j : Fin 119, RouteRow331Check j :=
  Scan346350.checkRow (w := 119) RouteRow331 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (331, 331 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow331Valid (j : Fin 450) (h : 331 ≤ j.val) :
    let route := (RouteRow331[j.val - 331]?).getD default
    gluing (present := flagsPresent) ((331 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 331 < 119 := @Nat.sub_lt_sub_right j.val 450 331 h j.isLt
  let k : Fin 119 := ⟨j.val - 331, hj⟩
  have he : 331 + (j.val - 331) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow331OK k
  unfold RouteRow331Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (331 : Fin 450).val = 331 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((331 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 332. -/
def RouteRow332 : Array (Route 2) := doubleRoutes% "1944:0000;1945:0100101000;1946:0000;1945:0000;\
    1947:0000;1946:10000;1945:10000;1947:10000;1946:00001;1947:00001;1964:00001;1964:100001;1965:0\
    0001;1963:00001;1969:00001;1970:00001;1966:00001;1970:100001;1966:100001;1967:00001;1971:00001;\
    1968:00001;1973:00001;1973:100001;1974:00001;1972:00001;1975:00001;1979:00001;1980:00001;1976\
    :00001;1980:100001;1976:100001;1977:00001;1981:00001;1978:00001;1982:0000;1983:0000;1984:0000;\
    1982:00001;1986:0000;1987:0000;1985:0000;1988:0000;1989:0000;1986:00001;1987:00001;1990:0000;1\
    988:00001;1991:0000;1992:0000;1993:0000;1991:00001;1994:0000;1996:0000;1997:0000;1995:0000;199\
    8:0000;1999:0000;1996:00001;1997:00001;2000:0000;1998:00001;1983:10000;1982:10000;1984:10000;1\
    982:100001;1986:10000;1989:10000;1986:100001;1987:10000;1985:10000;1988:10000;1987:100001;1990\
    :10000;1988:100001;1992:10000;1991:10000;1993:10000;1991:100001;1994:10000;1996:10000;1999:100\
    00;1996:100001;1997:10000;1995:10000;1998:10000;1997:100001;2000:10000;1998:100001;2001:0000;2\
    001:10000;2002:0000;2001:00001;2003:0100101000;2004:0000;2003:0000;2005:0000;2004:10000;2003:1\
    0000;2005:10000;2004:00001;2006:0000;2005:00001;2007:0000;2007:10000;2008:0000;2007:00001;2009\
    :0000;2010:0100101000;2011:0000;2010:0000;2012:0000;2011:10000;2010:10000;2012:10000;2011:0000\
    1;2013:0000;2012:00001"

/-- The route validity condition for a column of row 332. -/
abbrev RouteRow332Check (j : Fin 118) : Prop :=
  let route := (RouteRow332[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (332, 332 + j.val) = true

theorem RouteRow332OK : ∀ j : Fin 118, RouteRow332Check j :=
  Scan346350.checkRow (w := 118) RouteRow332 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (332, 332 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow332Valid (j : Fin 450) (h : 332 ≤ j.val) :
    let route := (RouteRow332[j.val - 332]?).getD default
    gluing (present := flagsPresent) ((332 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 332 < 118 := @Nat.sub_lt_sub_right j.val 450 332 h j.isLt
  let k : Fin 118 := ⟨j.val - 332, hj⟩
  have he : 332 + (j.val - 332) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow332OK k
  unfold RouteRow332Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (332 : Fin 450).val = 332 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((332 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 333. -/
def RouteRow333 : Array (Route 2) := doubleRoutes% "1782:00010;1784:100010;1783:100010;1785:100010;\
    1784:00010;1783:00010;1785:00010;1787:00010;1788:00010;1818:100010;1818:00010;1823:00010;1820\
    :00010;1816:00010;1819:100010;1817:100010;1819:00010;1817:00010;1821:00010;1824:00010;1822:000\
    10;1849:1010010;1849:010010;1852:010010;1851:00010;1853:010010;1848:00010;1850:100010;1849:100\
    010;1850:00010;1849:00010;1852:00010;1854:00010;1853:00010;1827:100010;1831:100010;1836:100010;\
    1833:100010;1825:100010;1828:100010;1826:100010;1829:100010;1832:100010;1830:100010;1834:1000\
    10;1837:100010;1835:100010;1856:1010010;1859:1010010;1862:1010010;1861:100010;1863:1010010;185\
    5:100010;1857:100010;1856:100010;1858:100010;1860:100010;1859:100010;1862:100010;1864:100010;1\
    863:100010;1831:00010;1827:00010;1836:00010;1833:00010;1825:00010;1832:00010;1830:00010;1828:0\
    0010;1826:00010;1829:00010;1834:00010;1837:00010;1835:00010;1859:010010;1856:010010;1862:01001\
    0;1861:00010;1863:010010;1855:00010;1860:00010;1859:00010;1857:00010;1856:00010;1858:00010;186\
    2:00010;1864:00010;1863:00010;1840:100010;1840:00010;1846:00010;1843:00010;1838:00010;1841:100\
    010;1839:100010;1842:100010;1841:00010;1839:00010;1842:00010;1844:00010;1847:00010;1845:00010;\
    1866:1010010;1866:010010;1870:010010;1869:00010;1871:010010;1865:00010;1867:100010;1866:100010;\
    1868:100010;1867:00010;1866:00010;1868:00010;1870:00010;1872:00010;1871:00010"

/-- The route validity condition for a column of row 333. -/
abbrev RouteRow333Check (j : Fin 117) : Prop :=
  let route := (RouteRow333[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (333, 333 + j.val) = true

theorem RouteRow333OK : ∀ j : Fin 117, RouteRow333Check j :=
  Scan346350.checkRow (w := 117) RouteRow333 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (333, 333 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow333Valid (j : Fin 450) (h : 333 ≤ j.val) :
    let route := (RouteRow333[j.val - 333]?).getD default
    gluing (present := flagsPresent) ((333 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 333 < 117 := @Nat.sub_lt_sub_right j.val 450 333 h j.isLt
  let k : Fin 117 := ⟨j.val - 333, hj⟩
  have he : 333 + (j.val - 333) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow333OK k
  unfold RouteRow333Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (333 : Fin 450).val = 333 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((333 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 334. -/
def RouteRow334 : Array (Route 2) := doubleRoutes% "1873:0;2014:000;1874:0;1876:100010;1875:100010;\
    1877:100010;1876:01;1877:01;1894:01;1899:01;1900:01;1896:01;1894:1000101;1895:01;1893:01;1900\
    :1000101;1896:1000101;1897:01;1901:01;1898:01;1912:0;1916:0;1917:0;1915:0;1918:0;1913:0;1914:0;\
    1912:01;1919:0;1916:01;1917:01;1920:0;1918:01;1903:01;1909:01;1910:01;1906:01;1903:1000101;19\
    04:01;1902:01;1905:01;1910:1000101;1906:1000101;1907:01;1911:01;1908:01;1921:0;1926:0;1927:0;1\
    925:0;1928:0;1922:0;1923:0;1921:01;1924:0;1929:0;1926:01;1927:01;1930:0;1928:01;1913:100010;19\
    16:100010;1919:100010;1916:1000101;1912:100010;1914:100010;1912:1000101;1917:100010;1915:10001\
    0;1918:100010;1917:1000101;1920:100010;1918:1000101;1931:0;1933:1010010;1934:0;1933:0;1935:0;1\
    931:100010;1932:0;1931:01;1934:100010;1933:100010;1935:100010;1934:01;1936:0;1935:01;1922:1000\
    10;1926:100010;1929:100010;1926:1000101;1921:100010;1923:100010;1921:1000101;1924:100010;1927:\
    100010;1925:100010;1928:100010;1927:1000101;1930:100010;1928:1000101;1937:0;1940:1010010;1941:\
    0;1940:0;1942:0;1937:100010;1938:0;1937:01;1939:0;1941:100010;1940:100010;1942:100010;1941:01;\
    1943:0;1942:01"

/-- The route validity condition for a column of row 334. -/
abbrev RouteRow334Check (j : Fin 116) : Prop :=
  let route := (RouteRow334[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (334, 334 + j.val) = true

theorem RouteRow334OK : ∀ j : Fin 116, RouteRow334Check j :=
  Scan346350.checkRow (w := 116) RouteRow334 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (334, 334 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow334Valid (j : Fin 450) (h : 334 ≤ j.val) :
    let route := (RouteRow334[j.val - 334]?).getD default
    gluing (present := flagsPresent) ((334 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 334 < 116 := @Nat.sub_lt_sub_right j.val 450 334 h j.isLt
  let k : Fin 116 := ⟨j.val - 334, hj⟩
  have he : 334 + (j.val - 334) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow334OK k
  unfold RouteRow334Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (334 : Fin 450).val = 334 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((334 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 335. -/
def RouteRow335 : Array (Route 2) := doubleRoutes% "1782:01;1785:01;1787:1000101;1783:1000101000;1\
    788:1000101;1784:01000;1785:01000;1804:01000;1806:01000;1807:01000;1801:01000;1804:1000101000;\
    1805:01000;1800:01000;1807:1000101000;1801:1000101000;1802:01000;1808:01000;1803:01000;1830:01\
    000;1833:01000;1834:01000;1826:01000;1835:01000;1831:01000;1832:01000;1825:01000;1836:01000;18\
    27:01000;1828:01000;1837:01000;1829:01000;1810:01;1813:01;1814:01;1810:01000;1810:1000101;1811\
    :01;1809:01;1812:01;1814:1000101;1810:1000101000;1811:01000;1815:01;1812:01000;1839:01;1843:01;\
    1844:01;1839:01000;1845:01;1840:01;1841:01;1838:01;1842:01;1846:01;1840:01000;1841:01000;1847\
    :01;1842:01000;1831:1000101000;1833:1000101000;1836:1000101000;1827:1000101000;1830:1000101000;\
    1832:1000101000;1825:1000101000;1834:1000101000;1826:1000101000;1835:1000101000;1828:10001010\
    00;1837:1000101000;1829:1000101000;1859:01000;1861:01000;1862:01000;1856:01000;1863:01000;1859\
    :1000101000;1860:01000;1855:01000;1862:1000101000;1856:1000101000;1863:1000101000;1857:01000;1\
    864:01000;1858:01000;1840:1000101;1843:1000101;1846:1000101;1840:1000101000;1839:1000101;1841:\
    1000101;1838:1000101;1842:1000101;1844:1000101;1839:1000101000;1845:1000101;1841:1000101000;18\
    47:1000101;1842:1000101000;1866:01;1869:01;1870:01;1866:01000;1871:01;1866:1000101;1867:01;186\
    5:01;1868:01;1870:1000101;1866:1000101000;1871:1000101;1867:01000;1872:01;1868:01000"

/-- The route validity condition for a column of row 335. -/
abbrev RouteRow335Check (j : Fin 115) : Prop :=
  let route := (RouteRow335[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (335, 335 + j.val) = true

theorem RouteRow335OK : ∀ j : Fin 115, RouteRow335Check j :=
  Scan346350.checkRow (w := 115) RouteRow335 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (335, 335 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow335Valid (j : Fin 450) (h : 335 ≤ j.val) :
    let route := (RouteRow335[j.val - 335]?).getD default
    gluing (present := flagsPresent) ((335 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 335 < 115 := @Nat.sub_lt_sub_right j.val 450 335 h j.isLt
  let k : Fin 115 := ⟨j.val - 335, hj⟩
  have he : 335 + (j.val - 335) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow335OK k
  unfold RouteRow335Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (335 : Fin 450).val = 335 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((335 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 336. -/
def RouteRow336 : Array (Route 2) := doubleRoutes% "1944:0;1946:100010;1945:100010;1947:100010;194\
    6:01;1947:01;1964:01;1969:01;1970:01;1966:01;1964:1000101;1965:01;1963:01;1970:1000101;1966:10\
    00101;1967:01;1971:01;1968:01;1982:0;1986:0;1987:0;1985:0;1988:0;1983:0;1984:0;1982:01;1989:0;\
    1986:01;1987:01;1990:0;1988:01;1973:01;1979:01;1980:01;1976:01;1973:1000101;1974:01;1972:01;19\
    75:01;1980:1000101;1976:1000101;1977:01;1981:01;1978:01;1991:0;1996:0;1997:0;1995:0;1998:0;199\
    2:0;1993:0;1991:01;1994:0;1999:0;1996:01;1997:01;2000:0;1998:01;1983:100010;1986:100010;1989:1\
    00010;1986:1000101;1982:100010;1984:100010;1982:1000101;1987:100010;1985:100010;1988:100010;19\
    87:1000101;1990:100010;1988:1000101;2001:0;2003:1010010;2004:0;2003:0;2005:0;2001:100010;2002:\
    0;2001:01;2004:100010;2003:100010;2005:100010;2004:01;2006:0;2005:01;1992:100010;1996:100010;1\
    999:100010;1996:1000101;1991:100010;1993:100010;1991:1000101;1994:100010;1997:100010;1995:1000\
    10;1998:100010;1997:1000101;2000:100010;1998:1000101;2007:0;2010:1010010;2011:0;2010:0;2012:0;\
    2007:100010;2008:0;2007:01;2009:0;2011:100010;2010:100010;2012:100010;2011:01;2013:0;2012:01"

/-- The route validity condition for a column of row 336. -/
abbrev RouteRow336Check (j : Fin 114) : Prop :=
  let route := (RouteRow336[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (336, 336 + j.val) = true

theorem RouteRow336OK : ∀ j : Fin 114, RouteRow336Check j :=
  Scan346350.checkRow (w := 114) RouteRow336 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (336, 336 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow336Valid (j : Fin 450) (h : 336 ≤ j.val) :
    let route := (RouteRow336[j.val - 336]?).getD default
    gluing (present := flagsPresent) ((336 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 336 < 114 := @Nat.sub_lt_sub_right j.val 450 336 h j.isLt
  let k : Fin 114 := ⟨j.val - 336, hj⟩
  have he : 336 + (j.val - 336) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow336OK k
  unfold RouteRow336Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (336 : Fin 450).val = 336 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((336 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 337. -/
def RouteRow337 : Array (Route 2) := doubleRoutes% "1873:10;2014:1000;1874:10;1876:101;1877:101;18\
    99:101;1894:101;1900:101;1896:101;1894:000101;1900:000101;1896:000101;1895:101;1893:101;1897:1\
    01;1901:101;1898:101;1916:10;1912:10;1917:10;1915:10;1918:10;1913:10;1919:10;1916:101;1914:10;\
    1912:101;1917:101;1920:10;1918:101;1916:00010;1913:00010;1919:00010;1916:000101;1912:00010;191\
    7:00010;1915:00010;1918:00010;1914:00010;1912:000101;1917:000101;1920:00010;1918:000101;1933:0\
    10010;1931:10;1934:10;1933:10;1935:10;1931:00010;1934:00010;1933:00010;1935:00010;1932:10;1931\
    :101;1934:101;1936:10;1935:101;1909:101;1903:101;1910:101;1906:101;1903:000101;1910:000101;190\
    6:000101;1904:101;1902:101;1905:101;1907:101;1911:101;1908:101;1926:10;1921:10;1927:10;1925:10;\
    1928:10;1922:10;1929:10;1926:101;1923:10;1921:101;1924:10;1927:101;1930:10;1928:101;1926:0001\
    0;1922:00010;1929:00010;1926:000101;1921:00010;1927:00010;1925:00010;1928:00010;1923:00010;192\
    1:000101;1924:00010;1927:000101;1930:00010;1928:000101;1940:010010;1937:10;1941:10;1940:10;194\
    2:10;1937:00010;1941:00010;1940:00010;1942:00010;1938:10;1937:101;1939:10;1941:101;1943:10;194\
    2:101"

/-- The route validity condition for a column of row 337. -/
abbrev RouteRow337Check (j : Fin 113) : Prop :=
  let route := (RouteRow337[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (337, 337 + j.val) = true

theorem RouteRow337OK : ∀ j : Fin 113, RouteRow337Check j :=
  Scan346350.checkRow (w := 113) RouteRow337 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (337, 337 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow337Valid (j : Fin 450) (h : 337 ≤ j.val) :
    let route := (RouteRow337[j.val - 337]?).getD default
    gluing (present := flagsPresent) ((337 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 337 < 113 := @Nat.sub_lt_sub_right j.val 450 337 h j.isLt
  let k : Fin 113 := ⟨j.val - 337, hj⟩
  have he : 337 + (j.val - 337) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow337OK k
  unfold RouteRow337Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (337 : Fin 450).val = 337 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((337 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 338. -/
def RouteRow338 : Array (Route 2) := doubleRoutes% "1782:101;1785:101;1784:101000;1785:101000;1806\
    :101000;1804:101000;1807:101000;1801:101000;1804:000101000;1807:000101000;1801:000101000;1805:\
    101000;1800:101000;1802:101000;1808:101000;1803:101000;1833:101000;1830:101000;1834:101000;182\
    6:101000;1835:101000;1831:101000;1836:101000;1827:101000;1832:101000;1825:101000;1828:101000;1\
    837:101000;1829:101000;1833:000101000;1831:000101000;1836:000101000;1827:000101000;1830:000101\
    000;1834:000101000;1826:000101000;1835:000101000;1832:000101000;1825:000101000;1828:000101000;\
    1837:000101000;1829:000101000;1861:101000;1859:101000;1862:101000;1856:101000;1863:101000;1859\
    :000101000;1862:000101000;1856:000101000;1863:000101000;1860:101000;1855:101000;1857:101000;18\
    64:101000;1858:101000;1813:101;1810:101;1814:101;1810:101000;1810:000101;1814:000101;1810:0001\
    01000;1811:101;1809:101;1812:101;1811:101000;1815:101;1812:101000;1843:101;1839:101;1844:101;1\
    839:101000;1845:101;1840:101;1846:101;1840:101000;1841:101;1838:101;1842:101;1841:101000;1847:\
    101;1842:101000;1843:000101;1840:000101;1846:000101;1840:000101000;1839:000101;1844:000101;183\
    9:000101000;1845:000101;1841:000101;1838:000101;1842:000101;1841:000101000;1847:000101;1842:00\
    0101000;1869:101;1866:101;1870:101;1866:101000;1871:101;1866:000101;1870:000101;1866:000101000;\
    1871:000101;1867:101;1865:101;1868:101;1867:101000;1872:101;1868:101000"

/-- The route validity condition for a column of row 338. -/
abbrev RouteRow338Check (j : Fin 112) : Prop :=
  let route := (RouteRow338[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (338, 338 + j.val) = true

theorem RouteRow338OK : ∀ j : Fin 112, RouteRow338Check j :=
  Scan346350.checkRow (w := 112) RouteRow338 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (338, 338 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow338Valid (j : Fin 450) (h : 338 ≤ j.val) :
    let route := (RouteRow338[j.val - 338]?).getD default
    gluing (present := flagsPresent) ((338 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 338 < 112 := @Nat.sub_lt_sub_right j.val 450 338 h j.isLt
  let k : Fin 112 := ⟨j.val - 338, hj⟩
  have he : 338 + (j.val - 338) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow338OK k
  unfold RouteRow338Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (338 : Fin 450).val = 338 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((338 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 339. -/
def RouteRow339 : Array (Route 2) := doubleRoutes% "1944:10;1946:101;1947:101;1969:101;1964:101;19\
    70:101;1966:101;1964:000101;1970:000101;1966:000101;1965:101;1963:101;1967:101;1971:101;1968:1\
    01;1986:10;1982:10;1987:10;1985:10;1988:10;1983:10;1989:10;1986:101;1984:10;1982:101;1987:101;\
    1990:10;1988:101;1986:00010;1983:00010;1989:00010;1986:000101;1982:00010;1987:00010;1985:00010;\
    1988:00010;1984:00010;1982:000101;1987:000101;1990:00010;1988:000101;2003:010010;2001:10;2004\
    :10;2003:10;2005:10;2001:00010;2004:00010;2003:00010;2005:00010;2002:10;2001:101;2004:101;2006\
    :10;2005:101;1979:101;1973:101;1980:101;1976:101;1973:000101;1980:000101;1976:000101;1974:101;\
    1972:101;1975:101;1977:101;1981:101;1978:101;1996:10;1991:10;1997:10;1995:10;1998:10;1992:10;1\
    999:10;1996:101;1993:10;1991:101;1994:10;1997:101;2000:10;1998:101;1996:00010;1992:00010;1999:\
    00010;1996:000101;1991:00010;1997:00010;1995:00010;1998:00010;1993:00010;1991:000101;1994:0001\
    0;1997:000101;2000:00010;1998:000101;2010:010010;2007:10;2011:10;2010:10;2012:10;2007:00010;20\
    11:00010;2010:00010;2012:00010;2008:10;2007:101;2009:10;2011:101;2013:10;2012:101"

/-- The route validity condition for a column of row 339. -/
abbrev RouteRow339Check (j : Fin 111) : Prop :=
  let route := (RouteRow339[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (339, 339 + j.val) = true

theorem RouteRow339OK : ∀ j : Fin 111, RouteRow339Check j :=
  Scan346350.checkRow (w := 111) RouteRow339 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (339, 339 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow339Valid (j : Fin 450) (h : 339 ≤ j.val) :
    let route := (RouteRow339[j.val - 339]?).getD default
    gluing (present := flagsPresent) ((339 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 339 < 111 := @Nat.sub_lt_sub_right j.val 450 339 h j.isLt
  let k : Fin 111 := ⟨j.val - 339, hj⟩
  have he : 339 + (j.val - 339) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow339OK k
  unfold RouteRow339Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (339 : Fin 450).val = 339 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((339 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 340. -/
def RouteRow340 : Array (Route 2) := doubleRoutes% "1873:01000;1874:01000;1890:01000;1890:101000;1\
    891:010001;1887:010001;1890:000101000;1891:01000;1887:01000;1891:101000;1887:101000;1888:01000;\
    1892:01000;1889:01000;1906:010001;1906:1010001;1907:010001;1902:010001;1908:010001;1909:01000\
    1;1910:010001;1903:010001;1910:1010001;1903:1010001;1904:010001;1911:010001;1905:010001;1906:0\
    1000;1909:01000;1910:01000;1903:01000;1906:1000101000;1907:01000;1902:01000;1908:01000;1910:10\
    00101000;1903:1000101000;1904:01000;1911:01000;1905:01000;1925:01000;1926:010001;1927:010001;1\
    921:010001;1928:010001;1926:01000;1927:01000;1921:01000;1928:01000;1929:01000;1922:01000;1923:\
    01000;1930:01000;1924:01000;1909:101000;1906:101000;1910:101000;1903:101000;1906:000101000;191\
    0:000101000;1903:000101000;1907:101000;1902:101000;1908:101000;1904:101000;1911:101000;1905:10\
    1000;1926:1010001;1925:101000;1927:1010001;1921:1010001;1928:1010001;1926:101000;1929:101000;1\
    922:101000;1927:101000;1921:101000;1928:101000;1923:101000;1930:101000;1924:101000;1926:100010\
    1000;1926:000101000;1929:000101000;1922:000101000;1925:000101000;1927:1000101000;1921:10001010\
    00;1928:1000101000;1927:000101000;1921:000101000;1928:000101000;1923:000101000;1930:000101000;\
    1924:000101000;1940:01000;1940:101000;1941:010001;1937:010001;1942:010001;1940:000101000;1941:\
    01000;1937:01000;1942:01000;1941:101000;1937:101000;1942:101000;1938:01000;1943:01000;1939:010\
    00"

/-- The route validity condition for a column of row 340. -/
abbrev RouteRow340Check (j : Fin 110) : Prop :=
  let route := (RouteRow340[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (340, 340 + j.val) = true

theorem RouteRow340OK : ∀ j : Fin 110, RouteRow340Check j :=
  Scan346350.checkRow (w := 110) RouteRow340 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (340, 340 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow340Valid (j : Fin 450) (h : 340 ≤ j.val) :
    let route := (RouteRow340[j.val - 340]?).getD default
    gluing (present := flagsPresent) ((340 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 340 < 110 := @Nat.sub_lt_sub_right j.val 450 340 h j.isLt
  let k : Fin 110 := ⟨j.val - 340, hj⟩
  have he : 340 + (j.val - 340) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow340OK k
  unfold RouteRow340Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (340 : Fin 450).val = 340 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((340 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 341. -/
def RouteRow341 : Array (Route 2) := doubleRoutes% "1944:01000;1960:01000;1960:101000;1961:010001;\
    1957:010001;1960:000101000;1961:01000;1957:01000;1961:101000;1957:101000;1958:01000;1962:01000;\
    1959:01000;1976:010001;1976:1010001;1977:010001;1972:010001;1978:010001;1979:010001;1980:0100\
    01;1973:010001;1980:1010001;1973:1010001;1974:010001;1981:010001;1975:010001;1976:01000;1979:0\
    1000;1980:01000;1973:01000;1976:1000101000;1977:01000;1972:01000;1978:01000;1980:1000101000;19\
    73:1000101000;1974:01000;1981:01000;1975:01000;1995:01000;1996:010001;1997:010001;1991:010001;\
    1998:010001;1996:01000;1997:01000;1991:01000;1998:01000;1999:01000;1992:01000;1993:01000;2000:\
    01000;1994:01000;1979:101000;1976:101000;1980:101000;1973:101000;1976:000101000;1980:000101000;\
    1973:000101000;1977:101000;1972:101000;1978:101000;1974:101000;1981:101000;1975:101000;1996:1\
    010001;1995:101000;1997:1010001;1991:1010001;1998:1010001;1996:101000;1999:101000;1992:101000;\
    1997:101000;1991:101000;1998:101000;1993:101000;2000:101000;1994:101000;1996:1000101000;1996:0\
    00101000;1999:000101000;1992:000101000;1995:000101000;1997:1000101000;1991:1000101000;1998:100\
    0101000;1997:000101000;1991:000101000;1998:000101000;1993:000101000;2000:000101000;1994:000101\
    000;2010:01000;2010:101000;2011:010001;2007:010001;2012:010001;2010:000101000;2011:01000;2007:\
    01000;2012:01000;2011:101000;2007:101000;2012:101000;2008:01000;2013:01000;2009:01000"

/-- The route validity condition for a column of row 341. -/
abbrev RouteRow341Check (j : Fin 109) : Prop :=
  let route := (RouteRow341[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (341, 341 + j.val) = true

theorem RouteRow341OK : ∀ j : Fin 109, RouteRow341Check j :=
  Scan346350.checkRow (w := 109) RouteRow341 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (341, 341 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow341Valid (j : Fin 450) (h : 341 ≤ j.val) :
    let route := (RouteRow341[j.val - 341]?).getD default
    gluing (present := flagsPresent) ((341 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 341 < 109 := @Nat.sub_lt_sub_right j.val 450 341 h j.isLt
  let k : Fin 109 := ⟨j.val - 341, hj⟩
  have he : 341 + (j.val - 341) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow341OK k
  unfold RouteRow341Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (341 : Fin 450).val = 341 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((341 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 342. -/
def RouteRow342 : Array (Route 2) := doubleRoutes% "1119:0101;1120:1010100;1264:010;1264:01010001;\
    1120:0101;1264:000010;1264:100100000;1265:010;1265:01010001;1267:010000;1266:010;1266:01010001;\
    1153:1010100;1154:1010100;1149:1010100000;1149:1010100;1155:1010100;1156:1010100;1150:1010100\
    000;1150:1010100;1151:1010100000;1151:1010100;1148:1010100;1152:1010100000;1152:1010100;1153:0\
    101;1156:0101;1150:0101000;1150:0101;1154:0101;1149:0101000;1149:0101;1155:0101;1151:0101000;1\
    151:0101;1148:0101;1152:0101000;1152:0101;1176:0101;1177:1010100;1173:1010100000;1173:1010100;\
    1178:1010100;1177:0101;1173:0101000;1173:0101;1178:0101;1174:0101000;1174:0101;1172:0101;1175:\
    0101000;1175:0101;1203:0101;1204:1010100;1200:1010100000;1200:1010100;1204:0101;1200:0101000;1\
    200:0101;1201:0101000;1201:0101;1205:0101;1199:0101;1202:0101000;1202:0101;1233:1010100;1234:1\
    010100;1229:1010100000;1229:1010100;1235:1010100;1236:1010100;1230:1010100000;1230:1010100;123\
    1:1010100000;1231:1010100;1237:1010100;1228:1010100;1232:1010100000;1232:1010100;1233:0101;123\
    6:0101;1230:0101000;1230:0101;1234:0101;1229:0101000;1229:0101;1235:0101;1231:0101000;1231:010\
    1;1237:0101;1228:0101;1232:0101000;1232:0101;1259:0101;1260:1010100;1256:1010100000;1256:10101\
    00;1261:1010100;1260:0101;1256:0101000;1256:0101;1261:0101;1257:0101000;1257:0101;1262:0101;12\
    55:0101;1258:0101000;1258:0101"

/-- The route validity condition for a column of row 342. -/
abbrev RouteRow342Check (j : Fin 108) : Prop :=
  let route := (RouteRow342[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (342, 342 + j.val) = true

theorem RouteRow342OK : ∀ j : Fin 108, RouteRow342Check j :=
  Scan346350.checkRow (w := 108) RouteRow342 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (342, 342 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow342Valid (j : Fin 450) (h : 342 ≤ j.val) :
    let route := (RouteRow342[j.val - 342]?).getD default
    gluing (present := flagsPresent) ((342 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 342 < 108 := @Nat.sub_lt_sub_right j.val 450 342 h j.isLt
  let k : Fin 108 := ⟨j.val - 342, hj⟩
  have he : 342 + (j.val - 342) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow342OK k
  unfold RouteRow342Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (342 : Fin 450).val = 342 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((342 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 343. -/
def RouteRow343 : Array (Route 2) := doubleRoutes% "1119:10101;1264:1010;1264:001010000;1120:10101;\
    1265:1010;1265:00100000;1264:1000010;1264:00100000;1267:00100;1266:1010;1266:00100000;1154:01\
    0100;1153:010100;1149:010100000;1149:010100;1155:010100;1156:010100;1151:010100000;1151:010100;\
    1150:010100000;1150:010100;1148:010100;1152:010100000;1152:010100;1204:010100;1203:10101;1200\
    :010100000;1200:010100;1204:10101;1201:10101000;1201:10101;1205:10101;1200:10101000;1200:10101;\
    1199:10101;1202:10101000;1202:10101;1234:010100;1233:010100;1229:010100000;1229:010100;1235:0\
    10100;1236:010100;1231:010100000;1231:010100;1237:010100;1230:010100000;1230:010100;1228:01010\
    0;1232:010100000;1232:010100;1156:10101;1153:10101;1150:10101000;1150:10101;1154:10101;1151:10\
    101000;1151:10101;1149:10101000;1149:10101;1155:10101;1148:10101;1152:10101000;1152:10101;1177\
    :010100;1176:10101;1173:010100000;1173:010100;1178:010100;1177:10101;1174:10101000;1174:10101;\
    1173:10101000;1173:10101;1178:10101;1172:10101;1175:10101000;1175:10101;1236:10101;1233:10101;\
    1230:10101000;1230:10101;1234:10101;1231:10101000;1231:10101;1237:10101;1229:10101000;1229:101\
    01;1235:10101;1228:10101;1232:10101000;1232:10101;1260:010100;1259:10101;1256:010100000;1256:0\
    10100;1261:010100;1260:10101;1257:10101000;1257:10101;1262:10101;1256:10101000;1256:10101;1261\
    :10101;1255:10101;1258:10101000;1258:10101"

/-- The route validity condition for a column of row 343. -/
abbrev RouteRow343Check (j : Fin 107) : Prop :=
  let route := (RouteRow343[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (343, 343 + j.val) = true

theorem RouteRow343OK : ∀ j : Fin 107, RouteRow343Check j :=
  Scan346350.checkRow (w := 107) RouteRow343 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (343, 343 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow343Valid (j : Fin 450) (h : 343 ≤ j.val) :
    let route := (RouteRow343[j.val - 343]?).getD default
    gluing (present := flagsPresent) ((343 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 343 < 107 := @Nat.sub_lt_sub_right j.val 450 343 h j.isLt
  let k : Fin 107 := ⟨j.val - 343, hj⟩
  have he : 343 + (j.val - 343) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow343OK k
  unfold RouteRow343Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (343 : Fin 450).val = 343 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((343 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 344. -/
def RouteRow344 : Array (Route 2) := doubleRoutes% "775:010100000;778:010100000;782:010100000;776:\
    1010100000;779:1010100000;776:010100000;779:010100000;1263:00100000;777:010100000;780:01010000\
    0;823:1010100000;823:010100000;817:010100000;820:010100000;824:010100000;825:010100000;818:101\
    0100000;821:1010100000;818:010100000;821:010100000;816:010100000;819:010100000;822:010100000;8\
    80:1010100000;881:1010100000;872:1010100000;876:1010100000;882:1010100000;873:1010100000;877:1\
    010100000;883:1010100000;874:1010100000;878:1010100000;871:1010100000;875:1010100000;879:10101\
    00000;931:1010100000;932:1010100000;923:1010100000;927:1010100000;933:1010100000;934:101010000\
    0;924:1010100000;928:1010100000;935:1010100000;925:1010100000;929:1010100000;922:1010100000;92\
    6:1010100000;930:1010100000;881:010100000;880:010100000;872:010100000;876:010100000;882:010100\
    000;874:010100000;878:010100000;873:010100000;877:010100000;883:010100000;871:010100000;875:01\
    0100000;879:010100000;932:010100000;931:010100000;923:010100000;927:010100000;933:010100000;93\
    4:010100000;925:010100000;929:010100000;924:010100000;928:010100000;935:010100000;922:01010000\
    0;926:010100000;930:010100000;969:1010100000;969:010100000;963:010100000;966:010100000;970:010\
    100000;964:1010100000;967:1010100000;971:1010100000;964:010100000;967:010100000;971:010100000;\
    962:010100000;965:010100000;968:010100000;1008:1010100000;1008:010100000;1002:010100000;1005:0\
    10100000;1009:010100000;1010:010100000;1003:1010100000;1006:1010100000;1011:1010100000;1003:01\
    0100000;1006:010100000;1011:010100000;1001:010100000;1004:010100000;1007:010100000"

/-- The route validity condition for a column of row 344. -/
abbrev RouteRow344Check (j : Fin 106) : Prop :=
  let route := (RouteRow344[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (344, 344 + j.val) = true

theorem RouteRow344OK : ∀ j : Fin 106, RouteRow344Check j :=
  Scan346350.checkRow (w := 106) RouteRow344 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (344, 344 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow344Valid (j : Fin 450) (h : 344 ≤ j.val) :
    let route := (RouteRow344[j.val - 344]?).getD default
    gluing (present := flagsPresent) ((344 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 344 < 106 := @Nat.sub_lt_sub_right j.val 450 344 h j.isLt
  let k : Fin 106 := ⟨j.val - 344, hj⟩
  have he : 344 + (j.val - 344) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow344OK k
  unfold RouteRow344Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (344 : Fin 450).val = 344 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((344 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 345. -/
def RouteRow345 : Array (Route 2) := doubleRoutes% "775:010100;782:010100;779:1010100;776:1010100;\
    779:010100;776:010100;1263:000010;780:010100;777:010100;823:1010100;823:010100;820:010100;817:\
    010100;824:010100;825:010100;821:1010100;818:1010100;821:010100;818:010100;816:010100;822:0101\
    00;819:010100;880:1010100;881:1010100;876:1010100;872:1010100;882:1010100;877:1010100;873:1010\
    100;883:1010100;878:1010100;874:1010100;871:1010100;879:1010100;875:1010100;931:1010100;932:10\
    10100;927:1010100;923:1010100;933:1010100;934:1010100;928:1010100;924:1010100;935:1010100;929:\
    1010100;925:1010100;922:1010100;930:1010100;926:1010100;881:010100;880:010100;876:010100;872:0\
    10100;882:010100;878:010100;874:010100;877:010100;873:010100;883:010100;871:010100;879:010100;\
    875:010100;932:010100;931:010100;927:010100;923:010100;933:010100;934:010100;929:010100;925:01\
    0100;928:010100;924:010100;935:010100;922:010100;930:010100;926:010100;969:1010100;969:010100;\
    966:010100;963:010100;970:010100;967:1010100;964:1010100;971:1010100;967:010100;964:010100;971\
    :010100;962:010100;968:010100;965:010100;1008:1010100;1008:010100;1005:010100;1002:010100;1009\
    :010100;1010:010100;1006:1010100;1003:1010100;1011:1010100;1006:010100;1003:010100;1011:010100;\
    1001:010100;1007:010100;1004:010100"

/-- The route validity condition for a column of row 345. -/
abbrev RouteRow345Check (j : Fin 105) : Prop :=
  let route := (RouteRow345[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (345, 345 + j.val) = true

theorem RouteRow345OK : ∀ j : Fin 105, RouteRow345Check j :=
  Scan346350.checkRow (w := 105) RouteRow345 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (345, 345 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow345Valid (j : Fin 450) (h : 345 ≤ j.val) :
    let route := (RouteRow345[j.val - 345]?).getD default
    gluing (present := flagsPresent) ((345 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 345 < 105 := @Nat.sub_lt_sub_right j.val 450 345 h j.isLt
  let k : Fin 105 := ⟨j.val - 345, hj⟩
  have he : 345 + (j.val - 345) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow345OK k
  unfold RouteRow345Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (345 : Fin 450).val = 345 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((345 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 346. -/
def RouteRow346 : Array (Route 2) := doubleRoutes% "1119:01010;1264:0001010;1264:010101;1264:10001\
    010;1264:1010101;1267:00000100;1266:0001010;1266:010101;1204:101010;1204:01010;1201:01010;1201\
    :01010000;1205:01010;1203:01010;1200:101010;1200:101010000;1200:01010;1200:01010000;1199:01010;\
    1202:01010;1202:01010000;1154:101010;1156:101010;1151:101010;1151:101010000;1153:101010;1149:\
    101010;1149:101010000;1155:101010;1150:101010;1150:101010000;1148:101010;1152:101010;1152:1010\
    10000;1234:101010;1236:101010;1231:101010;1231:101010000;1237:101010;1233:101010;1229:101010;1\
    229:101010000;1235:101010;1230:101010;1230:101010000;1228:101010;1232:101010;1232:101010000;11\
    56:01010;1154:01010;1151:01010;1151:01010000;1153:01010;1150:01010;1150:01010000;1149:01010;11\
    49:01010000;1155:01010;1148:01010;1152:01010;1152:01010000;1236:01010;1234:01010;1231:01010;12\
    31:01010000;1237:01010;1233:01010;1230:01010;1230:01010000;1229:01010;1229:01010000;1235:01010;\
    1228:01010;1232:01010;1232:01010000;1177:101010;1177:01010;1174:01010;1174:01010000;1176:0101\
    0;1173:101010;1173:101010000;1178:101010;1173:01010;1173:01010000;1178:01010;1172:01010;1175:0\
    1010;1175:01010000;1260:101010;1260:01010;1257:01010;1257:01010000;1262:01010;1259:01010;1256:\
    101010;1256:101010000;1261:101010;1256:01010;1256:01010000;1261:01010;1255:01010;1258:01010;12\
    58:01010000"

/-- The route validity condition for a column of row 346. -/
abbrev RouteRow346Check (j : Fin 104) : Prop :=
  let route := (RouteRow346[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (346, 346 + j.val) = true

theorem RouteRow346OK : ∀ j : Fin 104, RouteRow346Check j :=
  Scan346350.checkRow (w := 104) RouteRow346 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (346, 346 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow346Valid (j : Fin 450) (h : 346 ≤ j.val) :
    let route := (RouteRow346[j.val - 346]?).getD default
    gluing (present := flagsPresent) ((346 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 346 < 104 := @Nat.sub_lt_sub_right j.val 450 346 h j.isLt
  let k : Fin 104 := ⟨j.val - 346, hj⟩
  have he : 346 + (j.val - 346) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow346OK k
  unfold RouteRow346Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (346 : Fin 450).val = 346 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((346 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 347. -/
def RouteRow347 : Array (Route 2) := doubleRoutes% "775:101010;778:101010;776:101010;779:101010;12\
    63:1010101;777:101010;780:101010;880:0101000;882:0101000;873:0101000;877:0101000;883:0101000;8\
    81:0101000;872:0101000;876:0101000;874:0101000;878:0101000;871:0101000;875:0101000;879:0101000;\
    823:0101000;825:101010;818:0101000;821:0101000;823:101010;817:101010;820:101010;824:101010;81\
    8:101010;821:101010;816:101010;819:101010;822:101010;931:0101000;934:0101000;924:0101000;928:0\
    101000;935:0101000;932:0101000;923:0101000;927:0101000;933:0101000;925:0101000;929:0101000;922\
    :0101000;926:0101000;930:0101000;881:101010;882:101010;874:101010;878:101010;880:101010;872:10\
    1010;876:101010;873:101010;877:101010;883:101010;871:101010;875:101010;879:101010;969:0101000;\
    970:101010;964:0101000;967:0101000;971:0101000;969:101010;963:101010;966:101010;964:101010;967\
    :101010;971:101010;962:101010;965:101010;968:101010;932:101010;934:101010;925:101010;929:10101\
    0;931:101010;923:101010;927:101010;933:101010;924:101010;928:101010;935:101010;922:101010;926:\
    101010;930:101010;1008:0101000;1010:101010;1003:0101000;1006:0101000;1011:0101000;1008:101010;\
    1002:101010;1005:101010;1009:101010;1003:101010;1006:101010;1011:101010;1001:101010;1004:10101\
    0;1007:101010"

/-- The route validity condition for a column of row 347. -/
abbrev RouteRow347Check (j : Fin 103) : Prop :=
  let route := (RouteRow347[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (347, 347 + j.val) = true

theorem RouteRow347OK : ∀ j : Fin 103, RouteRow347Check j :=
  Scan346350.checkRow (w := 103) RouteRow347 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (347, 347 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow347Valid (j : Fin 450) (h : 347 ≤ j.val) :
    let route := (RouteRow347[j.val - 347]?).getD default
    gluing (present := flagsPresent) ((347 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 347 < 103 := @Nat.sub_lt_sub_right j.val 450 347 h j.isLt
  let k : Fin 103 := ⟨j.val - 347, hj⟩
  have he : 347 + (j.val - 347) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow347OK k
  unfold RouteRow347Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (347 : Fin 450).val = 347 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((347 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 348. -/
def RouteRow348 : Array (Route 2) := doubleRoutes% "775:0101;779:101010000;776:101010000;1263:010;\
    780:0101;777:0101;880:0101;882:0101;877:0101;873:0101;883:0101;881:0101;876:0101;872:0101;878:\
    0101;874:0101;871:0101;879:0101;875:0101;823:0101;825:0101;821:0101;818:0101;823:101010000;820\
    :0101;817:0101;824:0101;821:101010000;818:101010000;816:0101;822:0101;819:0101;931:0101;934:01\
    01;928:0101;924:0101;935:0101;932:0101;927:0101;923:0101;933:0101;929:0101;925:0101;922:0101;9\
    30:0101;926:0101;881:101010000;882:101010000;878:101010000;874:101010000;880:101010000;876:101\
    010000;872:101010000;877:101010000;873:101010000;883:101010000;871:101010000;879:101010000;875\
    :101010000;969:0101;970:0101;967:0101;964:0101;971:0101;969:101010000;966:0101;963:0101;967:10\
    1010000;964:101010000;971:101010000;962:0101;968:0101;965:0101;932:101010000;934:101010000;929\
    :101010000;925:101010000;931:101010000;927:101010000;923:101010000;933:101010000;928:101010000;\
    924:101010000;935:101010000;922:101010000;930:101010000;926:101010000;1008:0101;1010:0101;100\
    6:0101;1003:0101;1011:0101;1008:101010000;1005:0101;1002:0101;1009:0101;1006:101010000;1003:10\
    1010000;1011:101010000;1001:0101;1007:0101;1004:0101"

/-- The route validity condition for a column of row 348. -/
abbrev RouteRow348Check (j : Fin 102) : Prop :=
  let route := (RouteRow348[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (348, 348 + j.val) = true

theorem RouteRow348OK : ∀ j : Fin 102, RouteRow348Check j :=
  Scan346350.checkRow (w := 102) RouteRow348 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (348, 348 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow348Valid (j : Fin 450) (h : 348 ≤ j.val) :
    let route := (RouteRow348[j.val - 348]?).getD default
    gluing (present := flagsPresent) ((348 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 348 < 102 := @Nat.sub_lt_sub_right j.val 450 348 h j.isLt
  let k : Fin 102 := ⟨j.val - 348, hj⟩
  have he : 348 + (j.val - 348) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow348OK k
  unfold RouteRow348Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (348 : Fin 450).val = 348 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((348 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 349. -/
def RouteRow349 : Array (Route 2) := doubleRoutes% "775:01010;778:01010;1263:010101;777:01010;780:\
    01010;882:10101000;880:10101000;873:10101000;877:10101000;883:10101000;881:10101000;874:101010\
    00;878:10101000;872:10101000;876:10101000;871:10101000;875:10101000;879:10101000;882:01010;881\
    :01010;874:01010;878:01010;880:01010;873:01010;877:01010;883:01010;872:01010;876:01010;871:010\
    10;875:01010;879:01010;970:01010;969:10101000;964:10101000;967:10101000;971:10101000;969:01010;\
    964:01010;967:01010;971:01010;963:01010;966:01010;962:01010;965:01010;968:01010;825:01010;823\
    :10101000;818:10101000;821:10101000;823:01010;818:01010;821:01010;817:01010;820:01010;824:0101\
    0;816:01010;819:01010;822:01010;934:10101000;931:10101000;924:10101000;928:10101000;935:101010\
    00;932:10101000;925:10101000;929:10101000;923:10101000;927:10101000;933:10101000;922:10101000;\
    926:10101000;930:10101000;934:01010;932:01010;925:01010;929:01010;931:01010;924:01010;928:0101\
    0;935:01010;923:01010;927:01010;933:01010;922:01010;926:01010;930:01010;1010:01010;1008:101010\
    00;1003:10101000;1006:10101000;1011:10101000;1008:01010;1003:01010;1006:01010;1011:01010;1002:\
    01010;1005:01010;1009:01010;1001:01010;1004:01010;1007:01010"

/-- The route validity condition for a column of row 349. -/
abbrev RouteRow349Check (j : Fin 101) : Prop :=
  let route := (RouteRow349[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (349, 349 + j.val) = true

theorem RouteRow349OK : ∀ j : Fin 101, RouteRow349Check j :=
  Scan346350.checkRow (w := 101) RouteRow349 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (349, 349 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow349Valid (j : Fin 450) (h : 349 ≤ j.val) :
    let route := (RouteRow349[j.val - 349]?).getD default
    gluing (present := flagsPresent) ((349 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 349 < 101 := @Nat.sub_lt_sub_right j.val 450 349 h j.isLt
  let k : Fin 101 := ⟨j.val - 349, hj⟩
  have he : 349 + (j.val - 349) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow349OK k
  unfold RouteRow349Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (349 : Fin 450).val = 349 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((349 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 350. -/
def RouteRow350 : Array (Route 2) := doubleRoutes% "775:10101;1263:1010;780:10101;777:10101;882:10\
    101;880:10101;877:10101;873:10101;883:10101;881:10101;878:10101;874:10101;876:10101;872:10101;\
    871:10101;879:10101;875:10101;882:01010000;881:01010000;878:01010000;874:01010000;880:01010000;\
    877:01010000;873:01010000;883:01010000;876:01010000;872:01010000;871:01010000;879:01010000;87\
    5:01010000;970:10101;969:10101;967:10101;964:10101;971:10101;969:01010000;967:01010000;964:010\
    10000;971:01010000;966:10101;963:10101;962:10101;968:10101;965:10101;825:10101;823:10101;821:1\
    0101;818:10101;823:01010000;821:01010000;818:01010000;820:10101;817:10101;824:10101;816:10101;\
    822:10101;819:10101;934:10101;931:10101;928:10101;924:10101;935:10101;932:10101;929:10101;925:\
    10101;927:10101;923:10101;933:10101;922:10101;930:10101;926:10101;934:01010000;932:01010000;92\
    9:01010000;925:01010000;931:01010000;928:01010000;924:01010000;935:01010000;927:01010000;923:0\
    1010000;933:01010000;922:01010000;930:01010000;926:01010000;1010:10101;1008:10101;1006:10101;1\
    003:10101;1011:10101;1008:01010000;1006:01010000;1003:01010000;1011:01010000;1005:10101;1002:1\
    0101;1009:10101;1001:10101;1007:10101;1004:10101"

/-- The route validity condition for a column of row 350. -/
abbrev RouteRow350Check (j : Fin 100) : Prop :=
  let route := (RouteRow350[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (350, 350 + j.val) = true

theorem RouteRow350OK : ∀ j : Fin 100, RouteRow350Check j :=
  Scan346350.checkRow (w := 100) RouteRow350 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (350, 350 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow350Valid (j : Fin 450) (h : 350 ≤ j.val) :
    let route := (RouteRow350[j.val - 350]?).getD default
    gluing (present := flagsPresent) ((350 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 350 < 100 := @Nat.sub_lt_sub_right j.val 450 350 h j.isLt
  let k : Fin 100 := ⟨j.val - 350, hj⟩
  have he : 350 + (j.val - 350) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow350OK k
  unfold RouteRow350Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (350 : Fin 450).val = 350 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((350 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 351. -/
def RouteRow351 : Array (Route 2) := doubleRoutes% "707:0101;709:01010;709:0101;735:1010100;735:01\
    0100;732:010100000;732:010100;736:010100;737:010100;733:1010100000;733:1010100;733:010100000;7\
    33:010100;731:010100;734:010100000;734:010100;735:0101;737:0101;733:0101000;733:0101;735:10101\
    0;732:101010;732:0101;736:0101;733:101010;733:101010000;731:0101;734:101010;734:0101;757:0101;\
    758:1010100;754:1010100000;754:1010100;759:1010100;758:0101;754:0101000;754:0101;759:0101;755:\
    0101000;755:0101;753:0101;756:0101000;756:0101;737:01010;735:10101;733:10101000;733:10101;735:\
    01010;733:01010;733:01010000;732:01010;732:10101;736:01010;731:01010;734:01010;734:10101;758:0\
    10100;757:10101;754:010100000;754:010100;759:010100;758:10101;755:10101000;755:10101;754:10101\
    000;754:10101;759:10101;753:10101;756:10101000;756:10101;758:101010;758:01010;755:01010;755:01\
    010000;757:01010;754:101010;754:101010000;759:101010;754:01010;754:01010000;759:01010;753:0101\
    0;756:01010;756:01010000;773:0101;773:10101;771:010100000;771:010100;774:010100;773:01010;771:\
    101010;771:0101;774:0101;771:01010;771:10101;774:01010;770:0101;772:01010;772:0101"

/-- The route validity condition for a column of row 351. -/
abbrev RouteRow351Check (j : Fin 99) : Prop :=
  let route := (RouteRow351[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (351, 351 + j.val) = true

theorem RouteRow351OK : ∀ j : Fin 99, RouteRow351Check j :=
  Scan346350.checkRow (w := 99) RouteRow351 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (351, 351 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow351Valid (j : Fin 450) (h : 351 ≤ j.val) :
    let route := (RouteRow351[j.val - 351]?).getD default
    gluing (present := flagsPresent) ((351 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 351 < 99 := @Nat.sub_lt_sub_right j.val 450 351 h j.isLt
  let k : Fin 99 := ⟨j.val - 351, hj⟩
  have he : 351 + (j.val - 351) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow351OK k
  unfold RouteRow351Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (351 : Fin 450).val = 351 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((351 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 352. -/
def RouteRow352 : Array (Route 2) := doubleRoutes% "1012:01010;1014:01010;1056:1010100000;1056:010\
    100000;1050:010100000;1053:010100000;1057:010100000;1058:010100000;1051:1010100000;1054:101010\
    0000;1051:010100000;1054:010100000;1049:010100000;1052:010100000;1055:010100000;1056:0101000;1\
    058:101010;1051:0101000;1054:0101000;1056:101010;1050:101010;1053:101010;1057:101010;1051:1010\
    10;1054:101010;1049:101010;1052:101010;1055:101010;1092:0101000;1093:1010100000;1086:101010000\
    0;1089:1010100000;1094:1010100000;1093:0101000;1086:0101000;1089:0101000;1094:0101000;1087:010\
    1000;1090:0101000;1085:0101000;1088:0101000;1091:0101000;1058:01010;1056:10101000;1051:1010100\
    0;1054:10101000;1056:01010;1051:01010;1054:01010;1050:01010;1053:01010;1057:01010;1049:01010;1\
    052:01010;1055:01010;1093:010100000;1092:10101000;1086:010100000;1089:010100000;1094:010100000;\
    1093:10101000;1087:10101000;1090:10101000;1086:10101000;1089:10101000;1094:10101000;1085:1010\
    1000;1088:10101000;1091:10101000;1093:101010;1093:01010;1087:01010;1090:01010;1092:01010;1086:\
    101010;1089:101010;1094:101010;1086:01010;1089:01010;1094:01010;1085:01010;1088:01010;1091:010\
    10;1117:0101000;1117:10101000;1113:010100000;1115:010100000;1118:010100000;1117:01010;1113:101\
    010;1115:101010;1118:101010;1113:01010;1115:01010;1118:01010;1112:01010;1114:01010;1116:01010"

/-- The route validity condition for a column of row 352. -/
abbrev RouteRow352Check (j : Fin 98) : Prop :=
  let route := (RouteRow352[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (352, 352 + j.val) = true

theorem RouteRow352OK : ∀ j : Fin 98, RouteRow352Check j :=
  Scan346350.checkRow (w := 98) RouteRow352 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (352, 352 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow352Valid (j : Fin 450) (h : 352 ≤ j.val) :
    let route := (RouteRow352[j.val - 352]?).getD default
    gluing (present := flagsPresent) ((352 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 352 < 98 := @Nat.sub_lt_sub_right j.val 450 352 h j.isLt
  let k : Fin 98 := ⟨j.val - 352, hj⟩
  have he : 352 + (j.val - 352) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow352OK k
  unfold RouteRow352Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (352 : Fin 450).val = 352 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((352 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 353. -/
def RouteRow353 : Array (Route 2) := doubleRoutes% "1012:0101;1056:1010100;1056:010100;1053:010100;\
    1050:010100;1057:010100;1058:010100;1054:1010100;1051:1010100;1054:010100;1051:010100;1049:01\
    0100;1055:010100;1052:010100;1056:0101;1058:0101;1054:0101;1051:0101;1056:101010000;1053:0101;\
    1050:0101;1057:0101;1054:101010000;1051:101010000;1049:0101;1055:0101;1052:0101;1092:0101;1093\
    :1010100;1089:1010100;1086:1010100;1094:1010100;1093:0101;1089:0101;1086:0101;1094:0101;1090:0\
    101;1087:0101;1085:0101;1091:0101;1088:0101;1058:10101;1056:10101;1054:10101;1051:10101;1056:0\
    1010000;1054:01010000;1051:01010000;1053:10101;1050:10101;1057:10101;1049:10101;1055:10101;105\
    2:10101;1093:010100;1092:10101;1089:010100;1086:010100;1094:010100;1093:10101;1090:10101;1087:\
    10101;1089:10101;1086:10101;1094:10101;1085:10101;1091:10101;1088:10101;1093:101010000;1093:01\
    010000;1090:01010000;1087:01010000;1092:01010000;1089:101010000;1086:101010000;1094:101010000;\
    1089:01010000;1086:01010000;1094:01010000;1085:01010000;1091:01010000;1088:01010000;1117:0101;\
    1117:10101;1115:010100;1113:010100;1118:010100;1117:01010000;1115:0101;1113:0101;1118:0101;111\
    5:10101;1113:10101;1118:10101;1112:0101;1116:0101;1114:0101"

/-- The route validity condition for a column of row 353. -/
abbrev RouteRow353Check (j : Fin 97) : Prop :=
  let route := (RouteRow353[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (353, 353 + j.val) = true

theorem RouteRow353OK : ∀ j : Fin 97, RouteRow353Check j :=
  Scan346350.checkRow (w := 97) RouteRow353 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (353, 353 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow353Valid (j : Fin 450) (h : 353 ≤ j.val) :
    let route := (RouteRow353[j.val - 353]?).getD default
    gluing (present := flagsPresent) ((353 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 353 < 97 := @Nat.sub_lt_sub_right j.val 450 353 h j.isLt
  let k : Fin 97 := ⟨j.val - 353, hj⟩
  have he : 353 + (j.val - 353) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow353OK k
  unfold RouteRow353Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (353 : Fin 450).val = 353 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((353 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 354. -/
def RouteRow354 : Array (Route 2) := doubleRoutes% "1390:100100;1391:100100;1778:10000100;1778:001;\
    1392:100100;1397:100100;1394:100100;1394:0100010;1395:100100;1395:0100010;1393:100100;1396:10\
    0100;1396:0100010;1448:100100;1449:100100;1447:100100;1447:0100010;1454:100100;1451:100100;145\
    1:0100010;1455:100100;1452:100100;1452:0100010;1450:100100;1453:100100;1453:0100010;1457:10010\
    0;1458:100100;1456:100100;1456:0100010;1459:100100;1464:100100;1461:100100;1461:0100010;1465:1\
    00100;1462:100100;1462:0100010;1460:100100;1463:100100;1463:0100010;1516:100100;1517:100100;15\
    15:100100;1515:0100010;1522:100100;1519:100100;1519:0100010;1520:100100;1520:0100010;1523:1001\
    00;1518:100100;1521:100100;1521:0100010;1525:100100;1526:100100;1524:100100;1524:0100010;1527:\
    100100;1532:100100;1529:100100;1529:0100010;1530:100100;1530:0100010;1533:100100;1528:100100;1\
    531:100100;1531:0100010;1581:100100;1582:100100;1580:100100;1580:0100010;1587:100100;1584:1001\
    00;1584:0100010;1588:100100;1585:100100;1585:0100010;1589:100100;1583:100100;1586:100100;1586:\
    0100010;1591:100100;1592:100100;1590:100100;1590:0100010;1593:100100;1598:100100;1595:100100;1\
    595:0100010;1599:100100;1596:100100;1596:0100010;1600:100100;1594:100100;1597:100100;1597:0100\
    010"

/-- The route validity condition for a column of row 354. -/
abbrev RouteRow354Check (j : Fin 96) : Prop :=
  let route := (RouteRow354[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (354, 354 + j.val) = true

theorem RouteRow354OK : ∀ j : Fin 96, RouteRow354Check j :=
  Scan346350.checkRow (w := 96) RouteRow354 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (354, 354 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow354Valid (j : Fin 450) (h : 354 ≤ j.val) :
    let route := (RouteRow354[j.val - 354]?).getD default
    gluing (present := flagsPresent) ((354 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 354 < 96 := @Nat.sub_lt_sub_right j.val 450 354 h j.isLt
  let k : Fin 96 := ⟨j.val - 354, hj⟩
  have he : 354 + (j.val - 354) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow354OK k
  unfold RouteRow354Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (354 : Fin 450).val = 354 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((354 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 355. -/
def RouteRow355 : Array (Route 2) := doubleRoutes% "1390:00100;1778:0000100;1778:1001;1392:00100;1\
    397:00100;1395:00100;1395:001001;1394:00100;1394:001001;1393:00100;1396:00100;1396:001001;1517\
    :00100;1516:00100;1515:00100;1515:001001;1522:00100;1520:00100;1520:001001;1523:00100;1519:001\
    00;1519:001001;1518:00100;1521:00100;1521:001001;1526:00100;1525:00100;1524:00100;1524:001001;\
    1527:00100;1532:00100;1530:00100;1530:001001;1533:00100;1529:00100;1529:001001;1528:00100;1531\
    :00100;1531:001001;1449:00100;1448:00100;1447:00100;1447:001001;1454:00100;1452:00100;1452:001\
    001;1451:00100;1451:001001;1455:00100;1450:00100;1453:00100;1453:001001;1458:00100;1457:00100;\
    1456:00100;1456:001001;1459:00100;1464:00100;1462:00100;1462:001001;1461:00100;1461:001001;146\
    5:00100;1460:00100;1463:00100;1463:001001;1582:00100;1581:00100;1580:00100;1580:001001;1587:00\
    100;1585:00100;1585:001001;1589:00100;1584:00100;1584:001001;1588:00100;1583:00100;1586:00100;\
    1586:001001;1592:00100;1591:00100;1590:00100;1590:001001;1593:00100;1598:00100;1596:00100;1596\
    :001001;1600:00100;1595:00100;1595:001001;1599:00100;1594:00100;1597:00100;1597:001001"

/-- The route validity condition for a column of row 355. -/
abbrev RouteRow355Check (j : Fin 95) : Prop :=
  let route := (RouteRow355[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (355, 355 + j.val) = true

theorem RouteRow355OK : ∀ j : Fin 95, RouteRow355Check j :=
  Scan346350.checkRow (w := 95) RouteRow355 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (355, 355 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow355Valid (j : Fin 450) (h : 355 ≤ j.val) :
    let route := (RouteRow355[j.val - 355]?).getD default
    gluing (present := flagsPresent) ((355 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 355 < 95 := @Nat.sub_lt_sub_right j.val 450 355 h j.isLt
  let k : Fin 95 := ⟨j.val - 355, hj⟩
  have he : 355 + (j.val - 355) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow355OK k
  unfold RouteRow355Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (355 : Fin 450).val = 355 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((355 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 356. -/
def RouteRow356 : Array (Route 2) := doubleRoutes% "1268:00100;1269:00100;1271:00100;1274:00100;12\
    70:100100000;1272:100100;1270:00100000;1272:00100;1269:00100000;1271:00100000;1273:00100;1326:\
    100100000;1327:100100000;1320:100100000;1325:100100000;1331:100100000;1322:100100000;1328:1001\
    00000;1332:100100000;1323:100100000;1329:100100000;1321:100100000;1324:100100000;1330:10010000\
    0;1335:100100;1336:100100;1333:100100;1334:100100;1337:100100;1341:100100;1335:100100000;1338:\
    100100;1342:100100;1336:100100000;1339:100100;1334:100100000;1337:100100000;1340:100100;1327:0\
    0100000;1326:00100000;1320:00100000;1325:00100000;1331:00100000;1323:00100000;1329:00100000;13\
    22:00100000;1328:00100000;1332:00100000;1321:00100000;1324:00100000;1330:00100000;1336:00100;1\
    335:00100;1333:00100;1334:00100;1337:00100;1341:00100;1336:00100000;1339:00100;1335:00100000;1\
    338:00100;1342:00100;1334:00100000;1337:00100000;1340:00100;1377:100100000;1377:00100000;1372:\
    00100000;1376:00100000;1380:00100000;1374:100100000;1378:100100000;1381:100100000;1374:0010000\
    0;1378:00100000;1381:00100000;1373:00100000;1375:00100000;1379:00100000;1384:100100;1384:00100;\
    1382:00100;1383:00100;1385:00100;1388:00100;1384:100100000;1386:100100;1389:100100;1384:00100\
    000;1386:00100;1389:00100;1383:00100000;1385:00100000;1387:00100"

/-- The route validity condition for a column of row 356. -/
abbrev RouteRow356Check (j : Fin 94) : Prop :=
  let route := (RouteRow356[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (356, 356 + j.val) = true

theorem RouteRow356OK : ∀ j : Fin 94, RouteRow356Check j :=
  Scan346350.checkRow (w := 94) RouteRow356 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (356, 356 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow356Valid (j : Fin 450) (h : 356 ≤ j.val) :
    let route := (RouteRow356[j.val - 356]?).getD default
    gluing (present := flagsPresent) ((356 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 356 < 94 := @Nat.sub_lt_sub_right j.val 450 356 h j.isLt
  let k : Fin 94 := ⟨j.val - 356, hj⟩
  have he : 356 + (j.val - 356) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow356OK k
  unfold RouteRow356Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (356 : Fin 450).val = 356 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((356 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 357. -/
def RouteRow357 : Array (Route 2) := doubleRoutes% "1268:000010;1271:001001;1274:000010;1272:00001\
    0;1270:000010;1272:001001;1270:1000010;1269:000010;1273:000010;1271:000010;1326:000010;1327:00\
    0010;1325:000010;1320:000010;1331:000010;1328:000010;1322:000010;1332:000010;1329:000010;1323:\
    000010;1321:000010;1330:000010;1324:000010;1335:0100010;1336:0100010;1334:0100010;1333:000010;\
    1337:0100010;1341:000010;1338:000010;1335:000010;1342:000010;1339:000010;1336:000010;1334:0000\
    10;1340:000010;1337:000010;1327:1000010;1326:1000010;1325:1000010;1320:1000010;1331:1000010;13\
    29:1000010;1323:1000010;1328:1000010;1322:1000010;1332:1000010;1321:1000010;1330:1000010;1324:\
    1000010;1336:001001;1335:001001;1334:001001;1333:001001;1337:001001;1341:001001;1339:001001;13\
    36:1000010;1338:001001;1335:1000010;1342:001001;1334:1000010;1340:001001;1337:1000010;1377:000\
    010;1377:1000010;1376:000010;1372:000010;1380:000010;1378:000010;1374:000010;1381:000010;1378:\
    1000010;1374:1000010;1381:1000010;1373:000010;1379:000010;1375:000010;1384:0100010;1384:001001;\
    1383:001001;1382:000010;1385:001001;1388:000010;1386:000010;1384:000010;1389:000010;1386:0010\
    01;1384:1000010;1389:001001;1383:000010;1387:000010;1385:000010"

/-- The route validity condition for a column of row 357. -/
abbrev RouteRow357Check (j : Fin 93) : Prop :=
  let route := (RouteRow357[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (357, 357 + j.val) = true

theorem RouteRow357OK : ∀ j : Fin 93, RouteRow357Check j :=
  Scan346350.checkRow (w := 93) RouteRow357 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (357, 357 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow357Valid (j : Fin 450) (h : 357 ≤ j.val) :
    let route := (RouteRow357[j.val - 357]?).getD default
    gluing (present := flagsPresent) ((357 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 357 < 93 := @Nat.sub_lt_sub_right j.val 450 357 h j.isLt
  let k : Fin 93 := ⟨j.val - 357, hj⟩
  have he : 357 + (j.val - 357) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow357OK k
  unfold RouteRow357Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (357 : Fin 450).val = 357 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((357 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 358. -/
def RouteRow358 : Array (Route 2) := doubleRoutes% "1601:00100;1605:00100;1603:100100;1603:0100010;\
    1603:00100;1603:001001;1602:00100;1604:00100;1604:001001;1656:100100;1657:100100;1655:100100;\
    1655:0100010;1662:100100;1659:100100;1659:0100010;1663:100100;1660:100100;1660:0100010;1658:10\
    0100;1661:100100;1661:0100010;1665:100100;1666:100100;1664:100100;1664:0100010;1667:100100;167\
    2:100100;1669:100100;1669:0100010;1673:100100;1670:100100;1670:0100010;1668:100100;1671:100100;\
    1671:0100010;1657:00100;1656:00100;1655:00100;1655:001001;1662:00100;1660:00100;1660:001001;1\
    659:00100;1659:001001;1663:00100;1658:00100;1661:00100;1661:001001;1666:00100;1665:00100;1664:\
    00100;1664:001001;1667:00100;1672:00100;1670:00100;1670:001001;1669:00100;1669:001001;1673:001\
    00;1668:00100;1671:00100;1671:001001;1707:100100;1707:00100;1706:00100;1706:001001;1711:00100;\
    1709:100100;1709:0100010;1712:100100;1709:00100;1709:001001;1712:00100;1708:00100;1710:00100;1\
    710:001001;1714:100100;1714:00100;1713:00100;1713:001001;1715:00100;1719:00100;1717:100100;171\
    7:0100010;1720:100100;1717:00100;1717:001001;1720:00100;1716:00100;1718:00100;1718:001001"

/-- The route validity condition for a column of row 358. -/
abbrev RouteRow358Check (j : Fin 92) : Prop :=
  let route := (RouteRow358[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (358, 358 + j.val) = true

theorem RouteRow358OK : ∀ j : Fin 92, RouteRow358Check j :=
  Scan346350.checkRow (w := 92) RouteRow358 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (358, 358 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow358Valid (j : Fin 450) (h : 358 ≤ j.val) :
    let route := (RouteRow358[j.val - 358]?).getD default
    gluing (present := flagsPresent) ((358 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 358 < 92 := @Nat.sub_lt_sub_right j.val 450 358 h j.isLt
  let k : Fin 92 := ⟨j.val - 358, hj⟩
  have he : 358 + (j.val - 358) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow358OK k
  unfold RouteRow358Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (358 : Fin 450).val = 358 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((358 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 359. -/
def RouteRow359 : Array (Route 2) := doubleRoutes% "1721:00100;1779:0000100;1779:1001;1779:0010010;\
    1779:001;1781:00;1780:0000100;1780:001;1745:1010100;1746:1010100;1741:1010100000;1741:1010100;\
    1747:1010100;1742:1010100000;1742:1010100;1748:1010100;1743:1010100000;1743:1010100;1740:1010\
    100;1744:1010100000;1744:1010100;1750:100100;1751:100100;1749:100100;1749:000010;1752:100100;1\
    753:100100;1750:100100000;1750:000010;1754:100100;1751:100100000;1751:000010;1749:1010100;1752\
    :100100000;1752:000010;1746:010100;1745:010100;1741:010100000;1741:010100;1747:010100;1743:010\
    100000;1743:010100;1742:010100000;1742:010100;1748:010100;1740:010100;1744:010100000;1744:0101\
    00;1751:00100;1750:00100;1749:00100;1749:001001;1752:00100;1753:00100;1751:00100000;1751:01010\
    0;1750:00100000;1750:010100;1754:00100;1749:010100;1752:00100000;1752:010100;1770:1010100;1770\
    :010100;1767:010100000;1767:010100;1771:010100;1768:1010100000;1768:1010100;1772:1010100;1768:\
    010100000;1768:010100;1772:010100;1766:010100;1769:010100000;1769:010100;1774:100100;1774:0010\
    0;1773:00100;1773:000010;1775:00100;1776:00100;1774:100100000;1774:000010;1777:100100;1774:001\
    00000;1774:010100;1777:00100;1773:010100;1775:00100000;1775:010100"

/-- The route validity condition for a column of row 359. -/
abbrev RouteRow359Check (j : Fin 91) : Prop :=
  let route := (RouteRow359[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (359, 359 + j.val) = true

theorem RouteRow359OK : ∀ j : Fin 91, RouteRow359Check j :=
  Scan346350.checkRow (w := 91) RouteRow359 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (359, 359 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow359Valid (j : Fin 450) (h : 359 ≤ j.val) :
    let route := (RouteRow359[j.val - 359]?).getD default
    gluing (present := flagsPresent) ((359 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 359 < 91 := @Nat.sub_lt_sub_right j.val 450 359 h j.isLt
  let k : Fin 91 := ⟨j.val - 359, hj⟩
  have he : 359 + (j.val - 359) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow359OK k
  unfold RouteRow359Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (359 : Fin 450).val = 359 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((359 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 360. -/
def RouteRow360 : Array (Route 2) := doubleRoutes% "1390:100100000;1394:1010100000;1391:100100000;\
    1395:1010100000;1778:001000;1392:100100000;1396:1010100000;1443:1010100000;1444:1010100000;143\
    5:1010100000;1439:1010100000;1445:1010100000;1436:1010100000;1440:1010100000;1446:1010100000;1\
    437:1010100000;1441:1010100000;1434:1010100000;1438:1010100000;1442:1010100000;1461:100100000;\
    1462:100100000;1456:100100000;1460:100100000;1463:100100000;1464:100100000;1457:100100000;1461\
    :1010100000;1465:100100000;1458:100100000;1462:1010100000;1456:1010100000;1459:100100000;1463:\
    1010100000;1511:1010100000;1512:1010100000;1503:1010100000;1507:1010100000;1513:1010100000;150\
    4:1010100000;1508:1010100000;1505:1010100000;1509:1010100000;1514:1010100000;1502:1010100000;1\
    506:1010100000;1510:1010100000;1529:100100000;1530:100100000;1524:100100000;1528:100100000;153\
    1:100100000;1532:100100000;1525:100100000;1529:1010100000;1526:100100000;1530:1010100000;1533:\
    100100000;1524:1010100000;1527:100100000;1531:1010100000;1575:1010100000;1576:1010100000;1567:\
    1010100000;1571:1010100000;1577:1010100000;1568:1010100000;1572:1010100000;1578:1010100000;156\
    9:1010100000;1573:1010100000;1579:1010100000;1566:1010100000;1570:1010100000;1574:1010100000;1\
    595:100100000;1596:100100000;1590:100100000;1594:100100000;1597:100100000;1598:100100000;1591:\
    100100000;1595:1010100000;1599:100100000;1592:100100000;1596:1010100000;1600:100100000;1590:10\
    10100000;1593:100100000;1597:1010100000"

/-- The route validity condition for a column of row 360. -/
abbrev RouteRow360Check (j : Fin 90) : Prop :=
  let route := (RouteRow360[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (360, 360 + j.val) = true

theorem RouteRow360OK : ∀ j : Fin 90, RouteRow360Check j :=
  Scan346350.checkRow (w := 90) RouteRow360 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (360, 360 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow360Valid (j : Fin 450) (h : 360 ≤ j.val) :
    let route := (RouteRow360[j.val - 360]?).getD default
    gluing (present := flagsPresent) ((360 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 360 < 90 := @Nat.sub_lt_sub_right j.val 450 360 h j.isLt
  let k : Fin 90 := ⟨j.val - 360, hj⟩
  have he : 360 + (j.val - 360) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow360OK k
  unfold RouteRow360Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (360 : Fin 450).val = 360 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((360 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 361. -/
def RouteRow361 : Array (Route 2) := doubleRoutes% "1390:000010;1395:1010100;1391:000010;1778:0010\
    010;1396:1010100;1392:000010;1443:1010100;1444:1010100;1439:1010100;1435:1010100;1445:1010100;\
    1440:1010100;1436:1010100;1446:1010100;1441:1010100;1437:1010100;1434:1010100;1442:1010100;143\
    8:1010100;1461:000010;1462:000010;1460:000010;1456:000010;1463:000010;1464:000010;1461:1010100;\
    1457:000010;1465:000010;1462:1010100;1458:000010;1456:1010100;1463:1010100;1459:000010;1511:1\
    010100;1512:1010100;1507:1010100;1503:1010100;1513:1010100;1508:1010100;1504:1010100;1509:1010\
    100;1505:1010100;1514:1010100;1502:1010100;1510:1010100;1506:1010100;1529:000010;1530:000010;1\
    528:000010;1524:000010;1531:000010;1532:000010;1529:1010100;1525:000010;1530:1010100;1526:0000\
    10;1533:000010;1524:1010100;1531:1010100;1527:000010;1575:1010100;1576:1010100;1571:1010100;15\
    67:1010100;1577:1010100;1572:1010100;1568:1010100;1578:1010100;1573:1010100;1569:1010100;1579:\
    1010100;1566:1010100;1574:1010100;1570:1010100;1595:000010;1596:000010;1594:000010;1590:000010;\
    1597:000010;1598:000010;1595:1010100;1591:000010;1599:000010;1596:1010100;1592:000010;1600:00\
    0010;1590:1010100;1597:1010100;1593:000010"

/-- The route validity condition for a column of row 361. -/
abbrev RouteRow361Check (j : Fin 89) : Prop :=
  let route := (RouteRow361[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (361, 361 + j.val) = true

theorem RouteRow361OK : ∀ j : Fin 89, RouteRow361Check j :=
  Scan346350.checkRow (w := 89) RouteRow361 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (361, 361 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow361Valid (j : Fin 450) (h : 361 ≤ j.val) :
    let route := (RouteRow361[j.val - 361]?).getD default
    gluing (present := flagsPresent) ((361 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 361 < 89 := @Nat.sub_lt_sub_right j.val 450 361 h j.isLt
  let k : Fin 89 := ⟨j.val - 361, hj⟩
  have he : 361 + (j.val - 361) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow361OK k
  unfold RouteRow361Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (361 : Fin 450).val = 361 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((361 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 362. -/
def RouteRow362 : Array (Route 2) := doubleRoutes% "1390:00100000;1394:010100000;1778:1001000;1392\
    :00100000;1396:010100000;1512:010100000;1511:010100000;1503:010100000;1507:010100000;1513:0101\
    00000;1505:010100000;1509:010100000;1514:010100000;1504:010100000;1508:010100000;1502:01010000\
    0;1506:010100000;1510:010100000;1530:00100000;1529:00100000;1524:00100000;1528:00100000;1531:0\
    0100000;1532:00100000;1526:00100000;1530:010100000;1533:00100000;1525:00100000;1529:010100000;\
    1524:010100000;1527:00100000;1531:010100000;1444:010100000;1443:010100000;1435:010100000;1439:\
    010100000;1445:010100000;1437:010100000;1441:010100000;1436:010100000;1440:010100000;1446:0101\
    00000;1434:010100000;1438:010100000;1442:010100000;1462:00100000;1461:00100000;1456:00100000;1\
    460:00100000;1463:00100000;1464:00100000;1458:00100000;1462:010100000;1457:00100000;1461:01010\
    0000;1465:00100000;1456:010100000;1459:00100000;1463:010100000;1576:010100000;1575:010100000;1\
    567:010100000;1571:010100000;1577:010100000;1569:010100000;1573:010100000;1579:010100000;1568:\
    010100000;1572:010100000;1578:010100000;1566:010100000;1570:010100000;1574:010100000;1596:0010\
    0000;1595:00100000;1590:00100000;1594:00100000;1597:00100000;1598:00100000;1592:00100000;1596:\
    010100000;1600:00100000;1591:00100000;1595:010100000;1599:00100000;1590:010100000;1593:0010000\
    0;1597:010100000"

/-- The route validity condition for a column of row 362. -/
abbrev RouteRow362Check (j : Fin 88) : Prop :=
  let route := (RouteRow362[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (362, 362 + j.val) = true

theorem RouteRow362OK : ∀ j : Fin 88, RouteRow362Check j :=
  Scan346350.checkRow (w := 88) RouteRow362 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (362, 362 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow362Valid (j : Fin 450) (h : 362 ≤ j.val) :
    let route := (RouteRow362[j.val - 362]?).getD default
    gluing (present := flagsPresent) ((362 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 362 < 88 := @Nat.sub_lt_sub_right j.val 450 362 h j.isLt
  let k : Fin 88 := ⟨j.val - 362, hj⟩
  have he : 362 + (j.val - 362) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow362OK k
  unfold RouteRow362Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (362 : Fin 450).val = 362 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((362 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 363. -/
def RouteRow363 : Array (Route 2) := doubleRoutes% "1390:010100;1778:01000100;1396:010100;1392:010\
    100;1512:010100;1511:010100;1507:010100;1503:010100;1513:010100;1509:010100;1505:010100;1514:0\
    10100;1508:010100;1504:010100;1502:010100;1510:010100;1506:010100;1530:1000010;1529:1000010;15\
    28:010100;1524:1000010;1531:1000010;1532:010100;1530:010100;1526:010100;1533:010100;1529:01010\
    0;1525:010100;1524:010100;1531:010100;1527:010100;1444:010100;1443:010100;1439:010100;1435:010\
    100;1445:010100;1441:010100;1437:010100;1440:010100;1436:010100;1446:010100;1434:010100;1442:0\
    10100;1438:010100;1462:1000010;1461:1000010;1460:010100;1456:1000010;1463:1000010;1464:010100;\
    1462:010100;1458:010100;1461:010100;1457:010100;1465:010100;1456:010100;1463:010100;1459:01010\
    0;1576:010100;1575:010100;1571:010100;1567:010100;1577:010100;1573:010100;1569:010100;1579:010\
    100;1572:010100;1568:010100;1578:010100;1566:010100;1574:010100;1570:010100;1596:1000010;1595:\
    1000010;1594:010100;1590:1000010;1597:1000010;1598:010100;1596:010100;1592:010100;1600:010100;\
    1595:010100;1591:010100;1599:010100;1590:010100;1597:010100;1593:010100"

/-- The route validity condition for a column of row 363. -/
abbrev RouteRow363Check (j : Fin 87) : Prop :=
  let route := (RouteRow363[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (363, 363 + j.val) = true

theorem RouteRow363OK : ∀ j : Fin 87, RouteRow363Check j :=
  Scan346350.checkRow (w := 87) RouteRow363 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (363, 363 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow363Valid (j : Fin 450) (h : 363 ≤ j.val) :
    let route := (RouteRow363[j.val - 363]?).getD default
    gluing (present := flagsPresent) ((363 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 363 < 87 := @Nat.sub_lt_sub_right j.val 450 363 h j.isLt
  let k : Fin 87 := ⟨j.val - 363, hj⟩
  have he : 363 + (j.val - 363) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow363OK k
  unfold RouteRow363Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (363 : Fin 450).val = 363 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((363 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 364. -/
def RouteRow364 : Array (Route 2) := doubleRoutes% "1268:010100;1271:010100000;1271:010100;1307:10\
    10100;1308:1010100;1303:1010100000;1303:1010100;1309:1010100;1304:1010100000;1304:1010100;1310\
    :1010100;1305:1010100000;1305:1010100;1302:1010100;1306:1010100000;1306:1010100;1338:1010100;1\
    339:1010100;1334:1010100000;1334:1010100;1340:1010100;1341:1010100;1335:1010100000;1335:101010\
    0;1342:1010100;1336:1010100000;1336:1010100;1333:1010100;1337:1010100000;1337:1010100;1308:010\
    100;1307:010100;1303:010100000;1303:010100;1309:010100;1305:010100000;1305:010100;1304:0101000\
    00;1304:010100;1310:010100;1302:010100;1306:010100000;1306:010100;1339:010100;1338:010100;1334\
    :010100000;1334:010100;1340:010100;1341:010100;1336:010100000;1336:010100;1335:010100000;1335:\
    010100;1342:010100;1333:010100;1337:010100000;1337:010100;1362:1010100;1362:010100;1359:010100\
    000;1359:010100;1363:010100;1360:1010100000;1360:1010100;1364:1010100;1360:010100000;1360:0101\
    00;1364:010100;1358:010100;1361:010100000;1361:010100;1386:1010100;1386:010100;1383:010100000;\
    1383:010100;1387:010100;1388:010100;1384:1010100000;1384:1010100;1389:1010100;1384:010100000;1\
    384:010100;1389:010100;1382:010100;1385:010100000;1385:010100"

/-- The route validity condition for a column of row 364. -/
abbrev RouteRow364Check (j : Fin 86) : Prop :=
  let route := (RouteRow364[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (364, 364 + j.val) = true

theorem RouteRow364OK : ∀ j : Fin 86, RouteRow364Check j :=
  Scan346350.checkRow (w := 86) RouteRow364 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (364, 364 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow364Valid (j : Fin 450) (h : 364 ≤ j.val) :
    let route := (RouteRow364[j.val - 364]?).getD default
    gluing (present := flagsPresent) ((364 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 364 < 86 := @Nat.sub_lt_sub_right j.val 450 364 h j.isLt
  let k : Fin 86 := ⟨j.val - 364, hj⟩
  have he : 364 + (j.val - 364) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow364OK k
  unfold RouteRow364Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (364 : Fin 450).val = 364 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((364 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 365. -/
def RouteRow365 : Array (Route 2) := doubleRoutes% "1601:00100000;1604:010100000;1651:1010100000;1\
    652:1010100000;1643:1010100000;1647:1010100000;1653:1010100000;1644:1010100000;1648:1010100000;\
    1654:1010100000;1645:1010100000;1649:1010100000;1642:1010100000;1646:1010100000;1650:10101000\
    00;1669:100100000;1670:100100000;1664:100100000;1668:100100000;1671:100100000;1672:100100000;1\
    665:100100000;1669:1010100000;1673:100100000;1666:100100000;1670:1010100000;1664:1010100000;16\
    67:100100000;1671:1010100000;1652:010100000;1651:010100000;1643:010100000;1647:010100000;1653:\
    010100000;1645:010100000;1649:010100000;1644:010100000;1648:010100000;1654:010100000;1642:0101\
    00000;1646:010100000;1650:010100000;1670:00100000;1669:00100000;1664:00100000;1668:00100000;16\
    71:00100000;1672:00100000;1666:00100000;1670:010100000;1665:00100000;1669:010100000;1673:00100\
    000;1664:010100000;1667:00100000;1671:010100000;1703:1010100000;1703:010100000;1697:010100000;\
    1700:010100000;1704:010100000;1698:1010100000;1701:1010100000;1705:1010100000;1698:010100000;1\
    701:010100000;1705:010100000;1696:010100000;1699:010100000;1702:010100000;1717:100100000;1717:\
    00100000;1713:00100000;1716:00100000;1718:00100000;1719:00100000;1714:100100000;1717:101010000\
    0;1720:100100000;1714:00100000;1717:010100000;1720:00100000;1713:010100000;1715:00100000;1718:\
    010100000"

/-- The route validity condition for a column of row 365. -/
abbrev RouteRow365Check (j : Fin 85) : Prop :=
  let route := (RouteRow365[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (365, 365 + j.val) = true

theorem RouteRow365OK : ∀ j : Fin 85, RouteRow365Check j :=
  Scan346350.checkRow (w := 85) RouteRow365 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (365, 365 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow365Valid (j : Fin 450) (h : 365 ≤ j.val) :
    let route := (RouteRow365[j.val - 365]?).getD default
    gluing (present := flagsPresent) ((365 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 365 < 85 := @Nat.sub_lt_sub_right j.val 450 365 h j.isLt
  let k : Fin 85 := ⟨j.val - 365, hj⟩
  have he : 365 + (j.val - 365) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow365OK k
  unfold RouteRow365Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (365 : Fin 450).val = 365 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((365 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 366. -/
def RouteRow366 : Array (Route 2) := doubleRoutes% "1601:010100;1651:1010100;1652:1010100;1647:101\
    0100;1643:1010100;1653:1010100;1648:1010100;1644:1010100;1654:1010100;1649:1010100;1645:101010\
    0;1642:1010100;1650:1010100;1646:1010100;1669:000010;1670:000010;1668:000010;1664:000010;1671:\
    000010;1672:000010;1669:1010100;1665:000010;1673:000010;1670:1010100;1666:000010;1664:1010100;\
    1671:1010100;1667:000010;1652:010100;1651:010100;1647:010100;1643:010100;1653:010100;1649:0101\
    00;1645:010100;1648:010100;1644:010100;1654:010100;1642:010100;1650:010100;1646:010100;1670:10\
    00010;1669:1000010;1668:010100;1664:1000010;1671:1000010;1672:010100;1670:010100;1666:010100;1\
    669:010100;1665:010100;1673:010100;1664:010100;1671:010100;1667:010100;1703:1010100;1703:01010\
    0;1700:010100;1697:010100;1704:010100;1701:1010100;1698:1010100;1705:1010100;1701:010100;1698:\
    010100;1705:010100;1696:010100;1702:010100;1699:010100;1717:000010;1717:1000010;1716:010100;17\
    13:000010;1718:000010;1719:010100;1717:1010100;1714:000010;1720:000010;1717:010100;1714:010100;\
    1720:010100;1713:010100;1718:010100;1715:010100"

/-- The route validity condition for a column of row 366. -/
abbrev RouteRow366Check (j : Fin 84) : Prop :=
  let route := (RouteRow366[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (366, 366 + j.val) = true

theorem RouteRow366OK : ∀ j : Fin 84, RouteRow366Check j :=
  Scan346350.checkRow (w := 84) RouteRow366 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (366, 366 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow366Valid (j : Fin 450) (h : 366 ≤ j.val) :
    let route := (RouteRow366[j.val - 366]?).getD default
    gluing (present := flagsPresent) ((366 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 366 < 84 := @Nat.sub_lt_sub_right j.val 450 366 h j.isLt
  let k : Fin 84 := ⟨j.val - 366, hj⟩
  have he : 366 + (j.val - 366) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow366OK k
  unfold RouteRow366Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (366 : Fin 450).val = 366 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((366 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 367. -/
def RouteRow367 : Array (Route 2) := doubleRoutes% "1390:010000;1397:010000;1394:1001010;1394:0100\
    00;1391:010000;1778:100010100;1778:000001;1392:010000;1395:1001010;1395:010000;1393:010000;139\
    6:1001010;1396:010000;1457:010000;1464:010000;1461:1001010;1461:010000;1465:010000;1458:010000;\
    1456:1001010;1456:010000;1459:010000;1462:1001010;1462:010000;1460:010000;1463:1001010;1463:0\
    10000;1516:010000;1522:010000;1519:1001010;1519:010000;1517:010000;1515:1001010;1515:010000;15\
    20:1001010;1520:010000;1523:010000;1518:010000;1521:1001010;1521:010000;1581:010000;1587:01000\
    0;1584:1001010;1584:010000;1588:010000;1582:010000;1580:1001010;1580:010000;1585:1001010;1585:\
    010000;1589:010000;1583:010000;1586:1001010;1586:010000;1525:010000;1532:010000;1529:1001010;1\
    529:010000;1526:010000;1524:1001010;1524:010000;1527:010000;1530:1001010;1530:010000;1533:0100\
    00;1528:010000;1531:1001010;1531:010000;1591:010000;1598:010000;1595:1001010;1595:010000;1599:\
    010000;1592:010000;1590:1001010;1590:010000;1593:010000;1596:1001010;1596:010000;1600:010000;1\
    594:010000;1597:1001010;1597:010000"

/-- The route validity condition for a column of row 367. -/
abbrev RouteRow367Check (j : Fin 83) : Prop :=
  let route := (RouteRow367[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (367, 367 + j.val) = true

theorem RouteRow367OK : ∀ j : Fin 83, RouteRow367Check j :=
  Scan346350.checkRow (w := 83) RouteRow367 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (367, 367 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow367Valid (j : Fin 450) (h : 367 ≤ j.val) :
    let route := (RouteRow367[j.val - 367]?).getD default
    gluing (present := flagsPresent) ((367 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 367 < 83 := @Nat.sub_lt_sub_right j.val 450 367 h j.isLt
  let k : Fin 83 := ⟨j.val - 367, hj⟩
  have he : 367 + (j.val - 367) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow367OK k
  unfold RouteRow367Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (367 : Fin 450).val = 367 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((367 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 368. -/
def RouteRow368 : Array (Route 2) := doubleRoutes% "1721:010;1779:0100;1779:0001001;1779:1010100;1\
    781:000010;1781:001000;1780:01010;1779:00100101;1779:000001;1781:00000;1780:0100;1780:000001;1\
    750:010000;1753:010;1750:0101000;1750:010;1754:010;1751:010000;1749:1001010;1749:010;1752:0100\
    00;1751:0101000;1751:010;1749:0101;1752:0101000;1752:010;1746:101010;1747:101010;1743:101010;1\
    743:101010000;1745:101010;1741:101010;1741:101010000;1742:101010;1742:101010000;1748:101010;17\
    40:101010;1744:101010;1744:101010000;1770:0101;1771:0101;1768:0101000;1768:0101;1772:0101;1770\
    :101010;1767:101010;1767:0101;1768:101010;1768:101010000;1772:101010;1766:0101;1769:101010;176\
    9:0101;1751:00000100;1753:101010;1751:101010;1751:10001010;1750:00000100;1749:1010101;1749:100\
    01010;1752:00000100;1750:101010;1750:10001010;1754:101010;1749:101010;1752:101010;1752:1000101\
    0;1774:010000;1776:010;1774:0101000;1774:010;1777:010;1774:00000100;1773:1001010;1773:010;1775\
    :010000;1774:101010;1774:10001010;1777:101010;1773:0101;1775:101010;1775:010"

/-- The route validity condition for a column of row 368. -/
abbrev RouteRow368Check (j : Fin 82) : Prop :=
  let route := (RouteRow368[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (368, 368 + j.val) = true

theorem RouteRow368OK : ∀ j : Fin 82, RouteRow368Check j :=
  Scan346350.checkRow (w := 82) RouteRow368 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (368, 368 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow368Valid (j : Fin 450) (h : 368 ≤ j.val) :
    let route := (RouteRow368[j.val - 368]?).getD default
    gluing (present := flagsPresent) ((368 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 368 < 82 := @Nat.sub_lt_sub_right j.val 450 368 h j.isLt
  let k : Fin 82 := ⟨j.val - 368, hj⟩
  have he : 368 + (j.val - 368) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow368OK k
  unfold RouteRow368Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (368 : Fin 450).val = 368 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((368 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 369. -/
def RouteRow369 : Array (Route 2) := doubleRoutes% "1390:0101000;1394:0101000;1395:01010001;1778:1\
    010100000;1393:0101000;1396:01010001;1391:0101000;1395:0101000;1778:0010001;1392:0101000;1396:\
    0101000;1461:01010001;1464:0101000;1457:0101000;1461:0101000;1465:0101000;1462:01010001;1456:0\
    1010001;1460:0101000;1463:01010001;1458:0101000;1462:0101000;1456:0101000;1459:0101000;1463:01\
    01000;1511:0101000;1513:0101000;1504:0101000;1508:0101000;1512:0101000;1503:0101000;1507:01010\
    00;1505:0101000;1509:0101000;1514:0101000;1502:0101000;1506:0101000;1510:0101000;1575:0101000;\
    1577:0101000;1568:0101000;1572:0101000;1578:0101000;1576:0101000;1567:0101000;1571:0101000;156\
    9:0101000;1573:0101000;1579:0101000;1566:0101000;1570:0101000;1574:0101000;1529:01010001;1532:\
    0101000;1525:0101000;1529:0101000;1530:01010001;1524:01010001;1528:0101000;1531:01010001;1526:\
    0101000;1530:0101000;1533:0101000;1524:0101000;1527:0101000;1531:0101000;1595:01010001;1598:01\
    01000;1591:0101000;1595:0101000;1599:0101000;1596:01010001;1590:01010001;1594:0101000;1597:010\
    10001;1592:0101000;1596:0101000;1600:0101000;1590:0101000;1593:0101000;1597:0101000"

/-- The route validity condition for a column of row 369. -/
abbrev RouteRow369Check (j : Fin 81) : Prop :=
  let route := (RouteRow369[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (369, 369 + j.val) = true

theorem RouteRow369OK : ∀ j : Fin 81, RouteRow369Check j :=
  Scan346350.checkRow (w := 81) RouteRow369 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (369, 369 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow369Valid (j : Fin 450) (h : 369 ≤ j.val) :
    let route := (RouteRow369[j.val - 369]?).getD default
    gluing (present := flagsPresent) ((369 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 369 < 81 := @Nat.sub_lt_sub_right j.val 450 369 h j.isLt
  let k : Fin 81 := ⟨j.val - 369, hj⟩
  have he : 369 + (j.val - 369) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow369OK k
  unfold RouteRow369Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (369 : Fin 450).val = 369 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((369 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 370. -/
def RouteRow370 : Array (Route 2) := doubleRoutes% "1390:010;1395:010;1393:010;1778:1010100;1396:0\
    10;1395:0101;1391:010;1778:00100101;1396:0101;1392:010;1461:010;1464:010;1461:0101;1457:010;14\
    65:010;1462:010;1460:010;1456:010;1463:010;1462:0101;1458:010;1456:0101;1463:0101;1459:010;151\
    1:0101;1513:0101;1508:0101;1504:0101;1512:0101;1507:0101;1503:0101;1509:0101;1505:0101;1514:01\
    01;1502:0101;1510:0101;1506:0101;1575:0101;1577:0101;1572:0101;1568:0101;1578:0101;1576:0101;1\
    571:0101;1567:0101;1573:0101;1569:0101;1579:0101;1566:0101;1574:0101;1570:0101;1529:010;1532:0\
    10;1529:0101;1525:010;1530:010;1528:010;1524:010;1531:010;1530:0101;1526:010;1533:010;1524:010\
    1;1531:0101;1527:010;1595:010;1598:010;1595:0101;1591:010;1599:010;1596:010;1594:010;1590:010;\
    1597:010;1596:0101;1592:010;1600:010;1590:0101;1597:0101;1593:010"

/-- The route validity condition for a column of row 370. -/
abbrev RouteRow370Check (j : Fin 80) : Prop :=
  let route := (RouteRow370[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (370, 370 + j.val) = true

theorem RouteRow370OK : ∀ j : Fin 80, RouteRow370Check j :=
  Scan346350.checkRow (w := 80) RouteRow370 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (370, 370 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow370Valid (j : Fin 450) (h : 370 ≤ j.val) :
    let route := (RouteRow370[j.val - 370]?).getD default
    gluing (present := flagsPresent) ((370 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 370 < 80 := @Nat.sub_lt_sub_right j.val 450 370 h j.isLt
  let k : Fin 80 := ⟨j.val - 370, hj⟩
  have he : 370 + (j.val - 370) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow370OK k
  unfold RouteRow370Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (370 : Fin 450).val = 370 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((370 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 371. -/
def RouteRow371 : Array (Route 2) := doubleRoutes% "1390:00000100;1778:0100;1778:0001001;1392:0000\
    0100;1394:00000100;1394:000001001;1393:00000100;1396:00000100;1396:000001001;1526:00000100;153\
    2:00000100;1530:00000100;1530:000001001;1533:00000100;1525:00000100;1524:00000100;1524:0000010\
    01;1527:00000100;1529:00000100;1529:000001001;1528:00000100;1531:00000100;1531:000001001;1449:\
    00000100;1454:00000100;1452:00000100;1452:000001001;1448:00000100;1447:00000100;1447:000001001;\
    1451:00000100;1451:000001001;1455:00000100;1450:00000100;1453:00000100;1453:000001001;1582:00\
    000100;1587:00000100;1585:00000100;1585:000001001;1589:00000100;1581:00000100;1580:00000100;15\
    80:000001001;1584:00000100;1584:000001001;1588:00000100;1583:00000100;1586:00000100;1586:00000\
    1001;1458:00000100;1464:00000100;1462:00000100;1462:000001001;1457:00000100;1456:00000100;1456\
    :000001001;1459:00000100;1461:00000100;1461:000001001;1465:00000100;1460:00000100;1463:0000010\
    0;1463:000001001;1592:00000100;1598:00000100;1596:00000100;1596:000001001;1600:00000100;1591:0\
    0000100;1590:00000100;1590:000001001;1593:00000100;1595:00000100;1595:000001001;1599:00000100;\
    1594:00000100;1597:00000100;1597:000001001"

/-- The route validity condition for a column of row 371. -/
abbrev RouteRow371Check (j : Fin 79) : Prop :=
  let route := (RouteRow371[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (371, 371 + j.val) = true

theorem RouteRow371OK : ∀ j : Fin 79, RouteRow371Check j :=
  Scan346350.checkRow (w := 79) RouteRow371 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (371, 371 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow371Valid (j : Fin 450) (h : 371 ≤ j.val) :
    let route := (RouteRow371[j.val - 371]?).getD default
    gluing (present := flagsPresent) ((371 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 371 < 79 := @Nat.sub_lt_sub_right j.val 450 371 h j.isLt
  let k : Fin 79 := ⟨j.val - 371, hj⟩
  have he : 371 + (j.val - 371) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow371OK k
  unfold RouteRow371Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (371 : Fin 450).val = 371 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((371 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 372. -/
def RouteRow372 : Array (Route 2) := doubleRoutes% "1268:1001010;1269:1001010;1271:1001010;1270:10\
    10101;1272:1010101;1269:1010101;1271:1010101;1273:1001010;1335:1001010;1341:1001010;1335:01010\
    001;1338:1001010;1342:1001010;1336:1001010;1333:1001010;1334:1001010;1337:1001010;1336:0101000\
    1;1339:1001010;1334:01010001;1337:01010001;1340:1001010;1327:1010101;1331:1010101;1323:1010101;\
    1329:1010101;1326:1010101;1320:1010101;1325:1010101;1322:1010101;1328:1010101;1332:1010101;13\
    21:1010101;1324:1010101;1330:1010101;1377:01010001;1380:1010101;1374:01010001;1378:01010001;13\
    81:01010001;1377:1010101;1372:1010101;1376:1010101;1374:1010101;1378:1010101;1381:1010101;1373\
    :1010101;1375:1010101;1379:1010101;1336:00000100;1341:1010101;1336:1010101;1339:1010101;1335:0\
    0000100;1333:1010101;1334:00000100;1337:00000100;1335:1010101;1338:1010101;1342:1010101;1334:1\
    010101;1337:1010101;1340:1010101;1384:1001010;1388:1001010;1384:01010001;1386:1001010;1389:100\
    1010;1384:00000100;1382:1001010;1383:1001010;1385:1001010;1384:1010101;1386:1010101;1389:10101\
    01;1383:1010101;1385:1010101;1387:1001010"

/-- The route validity condition for a column of row 372. -/
abbrev RouteRow372Check (j : Fin 78) : Prop :=
  let route := (RouteRow372[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (372, 372 + j.val) = true

theorem RouteRow372OK : ∀ j : Fin 78, RouteRow372Check j :=
  Scan346350.checkRow (w := 78) RouteRow372 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (372, 372 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow372Valid (j : Fin 450) (h : 372 ≤ j.val) :
    let route := (RouteRow372[j.val - 372]?).getD default
    gluing (present := flagsPresent) ((372 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 372 < 78 := @Nat.sub_lt_sub_right j.val 450 372 h j.isLt
  let k : Fin 78 := ⟨j.val - 372, hj⟩
  have he : 372 + (j.val - 372) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow372OK k
  unfold RouteRow372Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (372 : Fin 450).val = 372 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((372 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 373. -/
def RouteRow373 : Array (Route 2) := doubleRoutes% "1268:010;1271:010000;1272:10001010;1270:100010\
    10;1269:010;1273:010;1271:010;1335:010000;1341:010;1338:010;1335:010;1342:010;1336:010000;1334\
    :010000;1333:010;1337:010000;1339:010;1336:010;1334:010;1340:010;1337:010;1327:10001010;1331:1\
    0001010;1329:10001010;1323:10001010;1326:10001010;1325:10001010;1320:10001010;1328:10001010;13\
    22:10001010;1332:10001010;1321:10001010;1330:10001010;1324:10001010;1377:010;1380:010;1378:010;\
    1374:010;1381:010;1377:10001010;1376:010;1372:010;1378:10001010;1374:10001010;1381:10001010;1\
    373:010;1379:010;1375:010;1336:000001001;1341:10001010;1339:10001010;1336:10001010;1335:000001\
    001;1334:000001001;1333:10001010;1337:000001001;1338:10001010;1335:10001010;1342:10001010;1334\
    :10001010;1340:10001010;1337:10001010;1384:010000;1388:010;1386:010;1384:010;1389:010;1384:000\
    001001;1383:010000;1382:010;1385:010000;1386:10001010;1384:10001010;1389:10001010;1383:010;138\
    7:010;1385:010"

/-- The route validity condition for a column of row 373. -/
abbrev RouteRow373Check (j : Fin 77) : Prop :=
  let route := (RouteRow373[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (373, 373 + j.val) = true

theorem RouteRow373OK : ∀ j : Fin 77, RouteRow373Check j :=
  Scan346350.checkRow (w := 77) RouteRow373 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (373, 373 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow373Valid (j : Fin 450) (h : 373 ≤ j.val) :
    let route := (RouteRow373[j.val - 373]?).getD default
    gluing (present := flagsPresent) ((373 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 373 < 77 := @Nat.sub_lt_sub_right j.val 450 373 h j.isLt
  let k : Fin 77 := ⟨j.val - 373, hj⟩
  have he : 373 + (j.val - 373) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow373OK k
  unfold RouteRow373Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (373 : Fin 450).val = 373 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((373 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 374. -/
def RouteRow374 : Array (Route 2) := doubleRoutes% "1601:010000;1603:00000100;1603:000001001;1602:\
    010000;1604:1001010;1604:010000;1665:010000;1672:010000;1669:1001010;1669:010000;1673:010000;1\
    666:010000;1664:1001010;1664:010000;1667:010000;1670:1001010;1670:010000;1668:010000;1671:1001\
    010;1671:010000;1657:00000100;1662:00000100;1660:00000100;1660:000001001;1656:00000100;1655:00\
    000100;1655:000001001;1659:00000100;1659:000001001;1663:00000100;1658:00000100;1661:00000100;1\
    661:000001001;1707:010000;1711:010000;1709:1001010;1709:010000;1712:010000;1707:00000100;1706:\
    1001010;1706:010000;1709:00000100;1709:000001001;1712:00000100;1708:010000;1710:1001010;1710:0\
    10000;1666:00000100;1672:00000100;1670:00000100;1670:000001001;1665:00000100;1664:00000100;166\
    4:000001001;1667:00000100;1669:00000100;1669:000001001;1673:00000100;1668:00000100;1671:000001\
    00;1671:000001001;1714:010000;1719:010000;1717:1001010;1717:010000;1720:010000;1714:00000100;1\
    713:1001010;1713:010000;1715:010000;1717:00000100;1717:000001001;1720:00000100;1716:010000;171\
    8:1001010;1718:010000"

/-- The route validity condition for a column of row 374. -/
abbrev RouteRow374Check (j : Fin 76) : Prop :=
  let route := (RouteRow374[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (374, 374 + j.val) = true

theorem RouteRow374OK : ∀ j : Fin 76, RouteRow374Check j :=
  Scan346350.checkRow (w := 76) RouteRow374 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (374, 374 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow374Valid (j : Fin 450) (h : 374 ≤ j.val) :
    let route := (RouteRow374[j.val - 374]?).getD default
    gluing (present := flagsPresent) ((374 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 374 < 76 := @Nat.sub_lt_sub_right j.val 450 374 h j.isLt
  let k : Fin 76 := ⟨j.val - 374, hj⟩
  have he : 374 + (j.val - 374) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow374OK k
  unfold RouteRow374Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (374 : Fin 450).val = 374 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((374 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 375. -/
def RouteRow375 : Array (Route 2) := doubleRoutes% "1390:101010;1394:101010;1778:10010100;1392:101\
    010;1396:101010;1530:1010101;1532:101010;1526:101010;1530:101010;1533:101010;1529:1010101;1524\
    :1010101;1528:101010;1531:1010101;1525:101010;1529:101010;1524:101010;1527:101010;1531:101010;\
    1444:101010;1445:101010;1437:101010;1441:101010;1443:101010;1435:101010;1439:101010;1436:10101\
    0;1440:101010;1446:101010;1434:101010;1438:101010;1442:101010;1576:101010;1577:101010;1569:101\
    010;1573:101010;1579:101010;1575:101010;1567:101010;1571:101010;1568:101010;1572:101010;1578:1\
    01010;1566:101010;1570:101010;1574:101010;1462:1010101;1464:101010;1458:101010;1462:101010;146\
    1:1010101;1456:1010101;1460:101010;1463:1010101;1457:101010;1461:101010;1465:101010;1456:10101\
    0;1459:101010;1463:101010;1596:1010101;1598:101010;1592:101010;1596:101010;1600:101010;1595:10\
    10101;1590:1010101;1594:101010;1597:1010101;1591:101010;1595:101010;1599:101010;1590:101010;15\
    93:101010;1597:101010"

/-- The route validity condition for a column of row 375. -/
abbrev RouteRow375Check (j : Fin 75) : Prop :=
  let route := (RouteRow375[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (375, 375 + j.val) = true

theorem RouteRow375OK : ∀ j : Fin 75, RouteRow375Check j :=
  Scan346350.checkRow (w := 75) RouteRow375 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (375, 375 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow375Valid (j : Fin 450) (h : 375 ≤ j.val) :
    let route := (RouteRow375[j.val - 375]?).getD default
    gluing (present := flagsPresent) ((375 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 375 < 75 := @Nat.sub_lt_sub_right j.val 450 375 h j.isLt
  let k : Fin 75 := ⟨j.val - 375, hj⟩
  have he : 375 + (j.val - 375) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow375OK k
  unfold RouteRow375Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (375 : Fin 450).val = 375 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((375 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 376. -/
def RouteRow376 : Array (Route 2) := doubleRoutes% "1390:10001010;1778:0100000;1396:101010000;1392\
    :10001010;1530:10001010;1532:10001010;1530:101010000;1526:10001010;1533:10001010;1529:10001010;\
    1528:10001010;1524:10001010;1531:10001010;1529:101010000;1525:10001010;1524:101010000;1531:10\
    1010000;1527:10001010;1444:101010000;1445:101010000;1441:101010000;1437:101010000;1443:1010100\
    00;1439:101010000;1435:101010000;1440:101010000;1436:101010000;1446:101010000;1434:101010000;1\
    442:101010000;1438:101010000;1576:101010000;1577:101010000;1573:101010000;1569:101010000;1579:\
    101010000;1575:101010000;1571:101010000;1567:101010000;1572:101010000;1568:101010000;1578:1010\
    10000;1566:101010000;1574:101010000;1570:101010000;1462:10001010;1464:10001010;1462:101010000;\
    1458:10001010;1461:10001010;1460:10001010;1456:10001010;1463:10001010;1461:101010000;1457:1000\
    1010;1465:10001010;1456:101010000;1463:101010000;1459:10001010;1596:10001010;1598:10001010;159\
    6:101010000;1592:10001010;1600:10001010;1595:10001010;1594:10001010;1590:10001010;1597:1000101\
    0;1595:101010000;1591:10001010;1599:10001010;1590:101010000;1597:101010000;1593:10001010"

/-- The route validity condition for a column of row 376. -/
abbrev RouteRow376Check (j : Fin 74) : Prop :=
  let route := (RouteRow376[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (376, 376 + j.val) = true

theorem RouteRow376OK : ∀ j : Fin 74, RouteRow376Check j :=
  Scan346350.checkRow (w := 74) RouteRow376 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (376, 376 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow376Valid (j : Fin 450) (h : 376 ≤ j.val) :
    let route := (RouteRow376[j.val - 376]?).getD default
    gluing (present := flagsPresent) ((376 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 376 < 74 := @Nat.sub_lt_sub_right j.val 450 376 h j.isLt
  let k : Fin 74 := ⟨j.val - 376, hj⟩
  have he : 376 + (j.val - 376) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow376OK k
  unfold RouteRow376Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (376 : Fin 450).val = 376 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((376 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 377. -/
def RouteRow377 : Array (Route 2) := doubleRoutes% "1268:0101;1271:101010;1271:0101;1338:0101;1341\
    :0101;1335:0101000;1335:0101;1342:0101;1339:0101;1334:0101000;1334:0101;1340:0101;1336:0101000;\
    1336:0101;1333:0101;1337:0101000;1337:0101;1308:101010;1309:101010;1305:101010;1305:101010000;\
    1307:101010;1303:101010;1303:101010000;1304:101010;1304:101010000;1310:101010;1302:101010;130\
    6:101010;1306:101010000;1362:0101;1363:0101;1360:0101000;1360:0101;1364:0101;1362:101010;1359:\
    101010;1359:0101;1360:101010;1360:101010000;1364:101010;1358:0101;1361:101010;1361:0101;1339:1\
    01010;1341:101010;1336:101010;1336:101010000;1338:101010;1334:101010;1334:101010000;1340:10101\
    0;1335:101010;1335:101010000;1342:101010;1333:101010;1337:101010;1337:101010000;1386:0101;1388\
    :0101;1384:0101000;1384:0101;1389:0101;1386:101010;1383:101010;1383:0101;1387:0101;1384:101010;\
    1384:101010000;1389:101010;1382:0101;1385:101010;1385:0101"

/-- The route validity condition for a column of row 377. -/
abbrev RouteRow377Check (j : Fin 73) : Prop :=
  let route := (RouteRow377[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (377, 377 + j.val) = true

theorem RouteRow377OK : ∀ j : Fin 73, RouteRow377Check j :=
  Scan346350.checkRow (w := 73) RouteRow377 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (377, 377 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow377Valid (j : Fin 450) (h : 377 ≤ j.val) :
    let route := (RouteRow377[j.val - 377]?).getD default
    gluing (present := flagsPresent) ((377 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 377 < 73 := @Nat.sub_lt_sub_right j.val 450 377 h j.isLt
  let k : Fin 73 := ⟨j.val - 377, hj⟩
  have he : 377 + (j.val - 377) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow377OK k
  unfold RouteRow377Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (377 : Fin 450).val = 377 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((377 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 378. -/
def RouteRow378 : Array (Route 2) := doubleRoutes% "1601:101010;1604:101010;1669:01010001;1672:010\
    1000;1665:0101000;1669:0101000;1673:0101000;1670:01010001;1664:01010001;1668:0101000;1671:0101\
    0001;1666:0101000;1670:0101000;1664:0101000;1667:0101000;1671:0101000;1652:101010;1653:101010;\
    1645:101010;1649:101010;1651:101010;1643:101010;1647:101010;1644:101010;1648:101010;1654:10101\
    0;1642:101010;1646:101010;1650:101010;1703:0101000;1704:101010;1698:0101000;1701:0101000;1705:\
    0101000;1703:101010;1697:101010;1700:101010;1698:101010;1701:101010;1705:101010;1696:101010;16\
    99:101010;1702:101010;1670:1010101;1672:101010;1666:101010;1670:101010;1669:1010101;1664:10101\
    01;1668:101010;1671:1010101;1665:101010;1669:101010;1673:101010;1664:101010;1667:101010;1671:1\
    01010;1717:01010001;1719:101010;1714:0101000;1717:0101000;1720:0101000;1717:1010101;1713:10101\
    01;1716:101010;1718:1010101;1714:101010;1717:101010;1720:101010;1713:101010;1715:101010;1718:1\
    01010"

/-- The route validity condition for a column of row 378. -/
abbrev RouteRow378Check (j : Fin 72) : Prop :=
  let route := (RouteRow378[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (378, 378 + j.val) = true

theorem RouteRow378OK : ∀ j : Fin 72, RouteRow378Check j :=
  Scan346350.checkRow (w := 72) RouteRow378 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (378, 378 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow378Valid (j : Fin 450) (h : 378 ≤ j.val) :
    let route := (RouteRow378[j.val - 378]?).getD default
    gluing (present := flagsPresent) ((378 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 378 < 72 := @Nat.sub_lt_sub_right j.val 450 378 h j.isLt
  let k : Fin 72 := ⟨j.val - 378, hj⟩
  have he : 378 + (j.val - 378) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow378OK k
  unfold RouteRow378Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (378 : Fin 450).val = 378 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((378 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 379. -/
def RouteRow379 : Array (Route 2) := doubleRoutes% "1601:010;1669:010;1672:010;1669:0101;1665:010;\
    1673:010;1670:010;1668:010;1664:010;1671:010;1670:0101;1666:010;1664:0101;1671:0101;1667:010;1\
    652:101010000;1653:101010000;1649:101010000;1645:101010000;1651:101010000;1647:101010000;1643:\
    101010000;1648:101010000;1644:101010000;1654:101010000;1642:101010000;1650:101010000;1646:1010\
    10000;1703:0101;1704:0101;1701:0101;1698:0101;1705:0101;1703:101010000;1700:0101;1697:0101;170\
    1:101010000;1698:101010000;1705:101010000;1696:0101;1702:0101;1699:0101;1670:10001010;1672:100\
    01010;1670:101010000;1666:10001010;1669:10001010;1668:10001010;1664:10001010;1671:10001010;166\
    9:101010000;1665:10001010;1673:10001010;1664:101010000;1671:101010000;1667:10001010;1717:010;1\
    719:010;1717:0101;1714:010;1720:010;1717:10001010;1716:010;1713:010;1718:010;1717:101010000;17\
    14:10001010;1720:10001010;1713:0101;1718:0101;1715:010"

/-- The route validity condition for a column of row 379. -/
abbrev RouteRow379Check (j : Fin 71) : Prop :=
  let route := (RouteRow379[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (379, 379 + j.val) = true

theorem RouteRow379OK : ∀ j : Fin 71, RouteRow379Check j :=
  Scan346350.checkRow (w := 71) RouteRow379 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (379, 379 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow379Valid (j : Fin 450) (h : 379 ≤ j.val) :
    let route := (RouteRow379[j.val - 379]?).getD default
    gluing (present := flagsPresent) ((379 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 379 < 71 := @Nat.sub_lt_sub_right j.val 450 379 h j.isLt
  let k : Fin 71 := ⟨j.val - 379, hj⟩
  have he : 379 + (j.val - 379) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow379OK k
  unfold RouteRow379Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (379 : Fin 450).val = 379 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((379 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 380. -/
def RouteRow380 : Array (Route 2) := doubleRoutes% "1782:00;1784:00;1783:00;1783:100001001;1785:00;\
    1784:00000;1783:00000;1783:1010010100;1785:00000;1787:00;1787:100001001;1786:00;1788:00;1788:\
    100001001;1848:00;1850:00;1849:00;1849:100001001;1850:00000;1849:00000;1849:1010010100;1852:00;\
    1852:100001001;1854:00;1851:00;1853:00;1853:100001001;1855:00;1857:00;1856:00;1856:100001001;\
    1858:00;1860:00;1859:00;1859:100001001;1862:00;1862:100001001;1864:00;1861:00;1863:00;1863:100\
    001001;1855:00000;1860:00000;1859:00000;1859:1010010100;1857:00000;1856:00000;1856:1010010100;\
    1858:00000;1862:00000;1862:1010010100;1864:00000;1861:00000;1863:00000;1863:1010010100;1865:00;\
    1867:00;1866:00;1866:100001001;1868:00;1867:00000;1866:00000;1866:1010010100;1868:00000;1870:\
    00;1870:100001001;1872:00;1869:00;1871:00;1871:100001001"

/-- The route validity condition for a column of row 380. -/
abbrev RouteRow380Check (j : Fin 70) : Prop :=
  let route := (RouteRow380[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (380, 380 + j.val) = true

theorem RouteRow380OK : ∀ j : Fin 70, RouteRow380Check j :=
  Scan346350.checkRow (w := 70) RouteRow380 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (380, 380 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow380Valid (j : Fin 450) (h : 380 ≤ j.val) :
    let route := (RouteRow380[j.val - 380]?).getD default
    gluing (present := flagsPresent) ((380 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 380 < 70 := @Nat.sub_lt_sub_right j.val 450 380 h j.isLt
  let k : Fin 70 := ⟨j.val - 380, hj⟩
  have he : 380 + (j.val - 380) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow380OK k
  unfold RouteRow380Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (380 : Fin 450).val = 380 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((380 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 381. -/
def RouteRow381 : Array (Route 2) := doubleRoutes% "1873:00;2014:0000;2014:10010000;1874:00;1876:0\
    0;1875:00;1875:10000100;1877:00;1876:001;1876:0100010;1875:100100;1877:001;1877:0100010;1913:1\
    00100;1914:100100;1912:100100;1912:0100010;1919:100100;1916:100100;1916:0100010;1917:100100;19\
    17:0100010;1920:100100;1915:100100;1918:100100;1918:0100010;1922:100100;1923:100100;1921:10010\
    0;1921:0100010;1924:100100;1929:100100;1926:100100;1926:0100010;1927:100100;1927:0100010;1930:\
    100100;1925:100100;1928:100100;1928:0100010;1931:00;1932:00;1931:001;1931:0100010;1934:00;1933\
    :00;1933:10000100;1935:00;1934:001;1934:0100010;1936:00;1933:100100;1935:001;1935:0100010;1937\
    :00;1938:00;1937:001;1937:0100010;1939:00;1941:00;1940:00;1940:10000100;1942:00;1941:001;1941:\
    0100010;1943:00;1940:100100;1942:001;1942:0100010"

/-- The route validity condition for a column of row 381. -/
abbrev RouteRow381Check (j : Fin 69) : Prop :=
  let route := (RouteRow381[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (381, 381 + j.val) = true

theorem RouteRow381OK : ∀ j : Fin 69, RouteRow381Check j :=
  Scan346350.checkRow (w := 69) RouteRow381 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (381, 381 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow381Valid (j : Fin 450) (h : 381 ≤ j.val) :
    let route := (RouteRow381[j.val - 381]?).getD default
    gluing (present := flagsPresent) ((381 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 381 < 69 := @Nat.sub_lt_sub_right j.val 450 381 h j.isLt
  let k : Fin 69 := ⟨j.val - 381, hj⟩
  have he : 381 + (j.val - 381) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow381OK k
  unfold RouteRow381Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (381 : Fin 450).val = 381 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((381 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 382. -/
def RouteRow382 : Array (Route 2) := doubleRoutes% "1782:001;1783:100100;1785:001;1787:001;1783:00\
    1000;1786:001;1788:001;1784:001000;1787:100100;1783:100100000;1785:001000;1788:100100;1831:100\
    100000;1832:100100000;1825:100100000;1830:100100000;1836:100100000;1827:100100000;1833:1001000\
    00;1828:100100000;1834:100100000;1837:100100000;1826:100100000;1829:100100000;1835:100100000;1\
    840:100100;1841:100100;1838:100100;1839:100100;1842:100100;1846:100100;1840:100100000;1843:100\
    100;1841:100100000;1844:100100;1847:100100;1839:100100000;1842:100100000;1845:100100;1859:0010\
    00;1860:001000;1855:001000;1859:100100000;1862:001000;1856:001000;1861:001000;1863:001000;1857\
    :001000;1862:100100000;1864:001000;1856:100100000;1858:001000;1863:100100000;1866:001;1867:001;\
    1865:001;1866:100100;1868:001;1870:001;1866:001000;1869:001;1871:001;1867:001000;1870:100100;\
    1872:001;1866:100100000;1868:001000;1871:100100"

/-- The route validity condition for a column of row 382. -/
abbrev RouteRow382Check (j : Fin 68) : Prop :=
  let route := (RouteRow382[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (382, 382 + j.val) = true

theorem RouteRow382OK : ∀ j : Fin 68, RouteRow382Check j :=
  Scan346350.checkRow (w := 68) RouteRow382 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (382, 382 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow382Valid (j : Fin 450) (h : 382 ≤ j.val) :
    let route := (RouteRow382[j.val - 382]?).getD default
    gluing (present := flagsPresent) ((382 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 382 < 68 := @Nat.sub_lt_sub_right j.val 450 382 h j.isLt
  let k : Fin 68 := ⟨j.val - 382, hj⟩
  have he : 382 + (j.val - 382) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow382OK k
  unfold RouteRow382Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (382 : Fin 450).val = 382 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((382 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 383. -/
def RouteRow383 : Array (Route 2) := doubleRoutes% "1782:000010;1785:0100010;1787:0010010;1786:000\
    010;1783:0010010;1788:0010010;1787:000010;1784:000010;1783:000010;1788:000010;1785:000010;1831\
    :000010;1832:000010;1830:000010;1825:000010;1836:000010;1833:000010;1827:000010;1834:000010;18\
    28:000010;1837:000010;1826:000010;1835:000010;1829:000010;1840:0100010;1841:0100010;1839:01000\
    10;1838:000010;1842:0100010;1846:000010;1843:000010;1840:000010;1844:000010;1841:000010;1847:0\
    00010;1839:000010;1845:000010;1842:000010;1859:0010010;1860:000010;1859:000010;1855:000010;186\
    2:0010010;1861:000010;1856:0010010;1863:0010010;1862:000010;1857:000010;1864:000010;1856:00001\
    0;1863:000010;1858:000010;1866:10000100;1867:0100010;1866:0100010;1865:000010;1868:0100010;187\
    0:0010010;1869:000010;1866:0010010;1871:0010010;1870:000010;1867:000010;1872:000010;1866:00001\
    0;1871:000010;1868:000010"

/-- The route validity condition for a column of row 383. -/
abbrev RouteRow383Check (j : Fin 67) : Prop :=
  let route := (RouteRow383[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (383, 383 + j.val) = true

theorem RouteRow383OK : ∀ j : Fin 67, RouteRow383Check j :=
  Scan346350.checkRow (w := 67) RouteRow383 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (383, 383 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow383Valid (j : Fin 450) (h : 383 ≤ j.val) :
    let route := (RouteRow383[j.val - 383]?).getD default
    gluing (present := flagsPresent) ((383 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 383 < 67 := @Nat.sub_lt_sub_right j.val 450 383 h j.isLt
  let k : Fin 67 := ⟨j.val - 383, hj⟩
  have he : 383 + (j.val - 383) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow383OK k
  unfold RouteRow383Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (383 : Fin 450).val = 383 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((383 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 384. -/
def RouteRow384 : Array (Route 2) := doubleRoutes% "1944:00;1946:00;1945:00;1945:10000100;1947:00;\
    1946:001;1946:0100010;1945:100100;1947:001;1947:0100010;1983:100100;1984:100100;1982:100100;19\
    82:0100010;1989:100100;1986:100100;1986:0100010;1987:100100;1987:0100010;1990:100100;1985:1001\
    00;1988:100100;1988:0100010;1992:100100;1993:100100;1991:100100;1991:0100010;1994:100100;1999:\
    100100;1996:100100;1996:0100010;1997:100100;1997:0100010;2000:100100;1995:100100;1998:100100;1\
    998:0100010;2001:00;2002:00;2001:001;2001:0100010;2004:00;2003:00;2003:10000100;2005:00;2004:0\
    01;2004:0100010;2006:00;2003:100100;2005:001;2005:0100010;2007:00;2008:00;2007:001;2007:010001\
    0;2009:00;2011:00;2010:00;2010:10000100;2012:00;2011:001;2011:0100010;2013:00;2010:100100;2012\
    :001;2012:0100010"

/-- The route validity condition for a column of row 384. -/
abbrev RouteRow384Check (j : Fin 66) : Prop :=
  let route := (RouteRow384[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (384, 384 + j.val) = true

theorem RouteRow384OK : ∀ j : Fin 66, RouteRow384Check j :=
  Scan346350.checkRow (w := 66) RouteRow384 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (384, 384 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow384Valid (j : Fin 450) (h : 384 ≤ j.val) :
    let route := (RouteRow384[j.val - 384]?).getD default
    gluing (present := flagsPresent) ((384 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 384 < 66 := @Nat.sub_lt_sub_right j.val 450 384 h j.isLt
  let k : Fin 66 := ⟨j.val - 384, hj⟩
  have he : 384 + (j.val - 384) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow384OK k
  unfold RouteRow384Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (384 : Fin 450).val = 384 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((384 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 385. -/
def RouteRow385 : Array (Route 2) := doubleRoutes% "1873:00000;2014:0;2014:100101000;1874:00000;18\
    76:000001;1876:010000;1875:010000;1877:000001;1877:010000;1913:010000;1919:010000;1916:1001010;\
    1916:010000;1914:010000;1912:1001010;1912:010000;1917:1001010;1917:010000;1920:010000;1915:01\
    0000;1918:1001010;1918:010000;1931:00000;1934:00000;1933:00000;1933:100010100;1935:00000;1932:\
    00000;1931:000001;1931:010000;1934:000001;1934:010000;1936:00000;1933:010000;1935:000001;1935:\
    010000;1922:010000;1929:010000;1926:1001010;1926:010000;1923:010000;1921:1001010;1921:010000;1\
    924:010000;1927:1001010;1927:010000;1930:010000;1925:010000;1928:1001010;1928:010000;1937:0000\
    0;1941:00000;1940:00000;1940:100010100;1942:00000;1938:00000;1937:000001;1937:010000;1939:0000\
    0;1941:000001;1941:010000;1943:00000;1940:010000;1942:000001;1942:010000"

/-- The route validity condition for a column of row 385. -/
abbrev RouteRow385Check (j : Fin 65) : Prop :=
  let route := (RouteRow385[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (385, 385 + j.val) = true

theorem RouteRow385OK : ∀ j : Fin 65, RouteRow385Check j :=
  Scan346350.checkRow (w := 65) RouteRow385 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (385, 385 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow385Valid (j : Fin 450) (h : 385 ≤ j.val) :
    let route := (RouteRow385[j.val - 385]?).getD default
    gluing (present := flagsPresent) ((385 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 385 < 65 := @Nat.sub_lt_sub_right j.val 450 385 h j.isLt
  let k : Fin 65 := ⟨j.val - 385, hj⟩
  have he : 385 + (j.val - 385) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow385OK k
  unfold RouteRow385Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (385 : Fin 450).val = 385 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((385 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 386. -/
def RouteRow386 : Array (Route 2) := doubleRoutes% "1782:000001;1783:1001010;1785:000001;1784:0010\
    001;1787:1001010;1783:01010001;1785:0010001;1788:1001010;1831:01010001;1836:01010001;1827:0101\
    0001;1833:01010001;1832:01010001;1825:01010001;1830:01010001;1828:01010001;1834:01010001;1837:\
    01010001;1826:01010001;1829:01010001;1835:01010001;1859:0010001;1862:0010001;1856:0010001;1861\
    :0010001;1863:0010001;1860:0010001;1855:0010001;1859:01010001;1857:0010001;1862:01010001;1864:\
    0010001;1856:01010001;1858:0010001;1863:01010001;1840:1001010;1846:1001010;1840:01010001;1843:\
    1001010;1841:1001010;1838:1001010;1839:1001010;1842:1001010;1841:01010001;1844:1001010;1847:10\
    01010;1839:01010001;1842:01010001;1845:1001010;1866:000001;1870:000001;1866:0010001;1869:00000\
    1;1871:000001;1867:000001;1865:000001;1866:1001010;1868:000001;1867:0010001;1870:1001010;1872:\
    000001;1866:01010001;1868:0010001;1871:1001010"

/-- The route validity condition for a column of row 386. -/
abbrev RouteRow386Check (j : Fin 64) : Prop :=
  let route := (RouteRow386[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (386, 386 + j.val) = true

theorem RouteRow386OK : ∀ j : Fin 64, RouteRow386Check j :=
  Scan346350.checkRow (w := 64) RouteRow386 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (386, 386 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow386Valid (j : Fin 450) (h : 386 ≤ j.val) :
    let route := (RouteRow386[j.val - 386]?).getD default
    gluing (present := flagsPresent) ((386 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 386 < 64 := @Nat.sub_lt_sub_right j.val 450 386 h j.isLt
  let k : Fin 64 := ⟨j.val - 386, hj⟩
  have he : 386 + (j.val - 386) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow386OK k
  unfold RouteRow386Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (386 : Fin 450).val = 386 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((386 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 387. -/
def RouteRow387 : Array (Route 2) := doubleRoutes% "1782:010;1785:010000;1787:010;1784:010;1783:01\
    0;1788:010;1785:010;1831:010;1836:010;1833:010;1827:010;1832:010;1830:010;1825:010;1834:010;18\
    28:010;1837:010;1826:010;1835:010;1829:010;1859:00100101;1862:00100101;1861:010;1856:00100101;\
    1863:00100101;1860:010;1859:010;1855:010;1862:010;1857:010;1864:010;1856:010;1863:010;1858:010;\
    1840:010000;1846:010;1843:010;1840:010;1841:010000;1839:010000;1838:010;1842:010000;1844:010;\
    1841:010;1847:010;1839:010;1845:010;1842:010;1866:100010100;1870:00100101;1869:010;1866:001001\
    01;1871:00100101;1867:010000;1866:010000;1865:010;1868:010000;1870:010;1867:010;1872:010;1866:\
    010;1871:010;1868:010"

/-- The route validity condition for a column of row 387. -/
abbrev RouteRow387Check (j : Fin 63) : Prop :=
  let route := (RouteRow387[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (387, 387 + j.val) = true

theorem RouteRow387OK : ∀ j : Fin 63, RouteRow387Check j :=
  Scan346350.checkRow (w := 63) RouteRow387 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (387, 387 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow387Valid (j : Fin 450) (h : 387 ≤ j.val) :
    let route := (RouteRow387[j.val - 387]?).getD default
    gluing (present := flagsPresent) ((387 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 387 < 63 := @Nat.sub_lt_sub_right j.val 450 387 h j.isLt
  let k : Fin 63 := ⟨j.val - 387, hj⟩
  have he : 387 + (j.val - 387) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow387OK k
  unfold RouteRow387Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (387 : Fin 450).val = 387 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((387 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 388. -/
def RouteRow388 : Array (Route 2) := doubleRoutes% "1944:00000;1946:000001;1946:010000;1945:010000;\
    1947:000001;1947:010000;1983:010000;1989:010000;1986:1001010;1986:010000;1984:010000;1982:100\
    1010;1982:010000;1987:1001010;1987:010000;1990:010000;1985:010000;1988:1001010;1988:010000;200\
    1:00000;2004:00000;2003:00000;2003:100010100;2005:00000;2002:00000;2001:000001;2001:010000;200\
    4:000001;2004:010000;2006:00000;2003:010000;2005:000001;2005:010000;1992:010000;1999:010000;19\
    96:1001010;1996:010000;1993:010000;1991:1001010;1991:010000;1994:010000;1997:1001010;1997:0100\
    00;2000:010000;1995:010000;1998:1001010;1998:010000;2007:00000;2011:00000;2010:00000;2010:1000\
    10100;2012:00000;2008:00000;2007:000001;2007:010000;2009:00000;2011:000001;2011:010000;2013:00\
    000;2010:010000;2012:000001;2012:010000"

/-- The route validity condition for a column of row 388. -/
abbrev RouteRow388Check (j : Fin 62) : Prop :=
  let route := (RouteRow388[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (388, 388 + j.val) = true

theorem RouteRow388OK : ∀ j : Fin 62, RouteRow388Check j :=
  Scan346350.checkRow (w := 62) RouteRow388 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (388, 388 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow388Valid (j : Fin 450) (h : 388 ≤ j.val) :
    let route := (RouteRow388[j.val - 388]?).getD default
    gluing (present := flagsPresent) ((388 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 388 < 62 := @Nat.sub_lt_sub_right j.val 450 388 h j.isLt
  let k : Fin 62 := ⟨j.val - 388, hj⟩
  have he : 388 + (j.val - 388) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow388OK k
  unfold RouteRow388Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (388 : Fin 450).val = 388 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((388 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 389. -/
def RouteRow389 : Array (Route 2) := doubleRoutes% "1873:001000;1876:0101000;2014:10010;1874:00100\
    0;1877:0101000;1909:0101000;1910:1010100000;1903:1010100000;1906:1010100000;1910:0101000;1903:\
    0101000;1906:0101000;1904:0101000;1907:0101000;1911:0101000;1902:0101000;1905:0101000;1908:010\
    1000;1926:100100000;1927:100100000;1921:100100000;1925:100100000;1928:100100000;1929:100100000;\
    1922:100100000;1926:1010100000;1923:100100000;1927:1010100000;1930:100100000;1921:1010100000;\
    1924:100100000;1928:1010100000;1926:01010001;1929:0101000;1922:0101000;1926:0101000;1927:01010\
    001;1921:01010001;1925:0101000;1928:01010001;1923:0101000;1927:0101000;1930:0101000;1921:01010\
    00;1924:0101000;1928:0101000;1940:001000;1941:001000;1937:001000;1940:100100000;1942:001000;19\
    41:0010001;1937:0010001;1940:0101000;1942:0010001;1938:001000;1941:0101000;1943:001000;1937:01\
    01000;1939:001000;1942:0101000"

/-- The route validity condition for a column of row 389. -/
abbrev RouteRow389Check (j : Fin 61) : Prop :=
  let route := (RouteRow389[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (389, 389 + j.val) = true

theorem RouteRow389OK : ∀ j : Fin 61, RouteRow389Check j :=
  Scan346350.checkRow (w := 61) RouteRow389 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (389, 389 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow389Valid (j : Fin 450) (h : 389 ≤ j.val) :
    let route := (RouteRow389[j.val - 389]?).getD default
    gluing (present := flagsPresent) ((389 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 389 < 61 := @Nat.sub_lt_sub_right j.val 450 389 h j.isLt
  let k : Fin 61 := ⟨j.val - 389, hj⟩
  have he : 389 + (j.val - 389) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow389OK k
  unfold RouteRow389Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (389 : Fin 450).val = 389 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((389 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 390. -/
def RouteRow390 : Array (Route 2) := doubleRoutes% "1873:010;2014:01000;1877:0101;1874:010;1909:01\
    01;1910:1010100;1906:1010100;1903:1010100;1910:0101;1906:0101;1903:0101;1907:0101;1904:0101;19\
    11:0101;1902:0101;1908:0101;1905:0101;1926:000010;1927:000010;1925:000010;1921:000010;1928:000\
    010;1929:000010;1926:1010100;1922:000010;1927:1010100;1923:000010;1930:000010;1921:1010100;192\
    8:1010100;1924:000010;1926:010;1929:010;1926:0101;1922:010;1927:010;1925:010;1921:010;1928:010;\
    1927:0101;1923:010;1930:010;1921:0101;1928:0101;1924:010;1940:0010010;1941:000010;1940:000010;\
    1937:000010;1942:000010;1941:010;1940:010;1937:010;1942:010;1941:0101;1938:010;1943:010;1937:\
    0101;1942:0101;1939:010"

/-- The route validity condition for a column of row 390. -/
abbrev RouteRow390Check (j : Fin 60) : Prop :=
  let route := (RouteRow390[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (390, 390 + j.val) = true

theorem RouteRow390OK : ∀ j : Fin 60, RouteRow390Check j :=
  Scan346350.checkRow (w := 60) RouteRow390 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (390, 390 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow390Valid (j : Fin 450) (h : 390 ≤ j.val) :
    let route := (RouteRow390[j.val - 390]?).getD default
    gluing (present := flagsPresent) ((390 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 390 < 60 := @Nat.sub_lt_sub_right j.val 450 390 h j.isLt
  let k : Fin 60 := ⟨j.val - 390, hj⟩
  have he : 390 + (j.val - 390) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow390OK k
  unfold RouteRow390Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (390 : Fin 450).val = 390 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((390 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 391. -/
def RouteRow391 : Array (Route 2) := doubleRoutes% "1782:0101;1785:0101000;1785:0101;1813:0101;181\
    4:1010100;1810:1010100000;1810:1010100;1814:0101;1810:0101000;1810:0101;1811:0101000;1811:0101;\
    1815:0101;1809:0101;1812:0101000;1812:0101;1843:1010100;1844:1010100;1839:1010100000;1839:101\
    0100;1845:1010100;1846:1010100;1840:1010100000;1840:1010100;1841:1010100000;1841:1010100;1847:\
    1010100;1838:1010100;1842:1010100000;1842:1010100;1843:0101;1846:0101;1840:0101000;1840:0101;1\
    844:0101;1839:0101000;1839:0101;1845:0101;1841:0101000;1841:0101;1847:0101;1838:0101;1842:0101\
    000;1842:0101;1869:0101;1870:1010100;1866:1010100000;1866:1010100;1871:1010100;1870:0101;1866:\
    0101000;1866:0101;1871:0101;1867:0101000;1867:0101;1872:0101;1865:0101;1868:0101000;1868:0101"

/-- The route validity condition for a column of row 391. -/
abbrev RouteRow391Check (j : Fin 59) : Prop :=
  let route := (RouteRow391[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (391, 391 + j.val) = true

theorem RouteRow391OK : ∀ j : Fin 59, RouteRow391Check j :=
  Scan346350.checkRow (w := 59) RouteRow391 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (391, 391 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow391Valid (j : Fin 450) (h : 391 ≤ j.val) :
    let route := (RouteRow391[j.val - 391]?).getD default
    gluing (present := flagsPresent) ((391 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 391 < 59 := @Nat.sub_lt_sub_right j.val 450 391 h j.isLt
  let k : Fin 59 := ⟨j.val - 391, hj⟩
  have he : 391 + (j.val - 391) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow391OK k
  unfold RouteRow391Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (391 : Fin 450).val = 391 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((391 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 392. -/
def RouteRow392 : Array (Route 2) := doubleRoutes% "1944:001000;1947:0101000;1979:0101000;1980:101\
    0100000;1973:1010100000;1976:1010100000;1980:0101000;1973:0101000;1976:0101000;1974:0101000;19\
    77:0101000;1981:0101000;1972:0101000;1975:0101000;1978:0101000;1996:100100000;1997:100100000;1\
    991:100100000;1995:100100000;1998:100100000;1999:100100000;1992:100100000;1996:1010100000;1993\
    :100100000;1997:1010100000;2000:100100000;1991:1010100000;1994:100100000;1998:1010100000;1996:\
    01010001;1999:0101000;1992:0101000;1996:0101000;1997:01010001;1991:01010001;1995:0101000;1998:\
    01010001;1993:0101000;1997:0101000;2000:0101000;1991:0101000;1994:0101000;1998:0101000;2010:00\
    1000;2011:001000;2007:001000;2010:100100000;2012:001000;2011:0010001;2007:0010001;2010:0101000;\
    2012:0010001;2008:001000;2011:0101000;2013:001000;2007:0101000;2009:001000;2012:0101000"

/-- The route validity condition for a column of row 392. -/
abbrev RouteRow392Check (j : Fin 58) : Prop :=
  let route := (RouteRow392[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (392, 392 + j.val) = true

theorem RouteRow392OK : ∀ j : Fin 58, RouteRow392Check j :=
  Scan346350.checkRow (w := 58) RouteRow392 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (392, 392 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow392Valid (j : Fin 450) (h : 392 ≤ j.val) :
    let route := (RouteRow392[j.val - 392]?).getD default
    gluing (present := flagsPresent) ((392 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 392 < 58 := @Nat.sub_lt_sub_right j.val 450 392 h j.isLt
  let k : Fin 58 := ⟨j.val - 392, hj⟩
  have he : 392 + (j.val - 392) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow392OK k
  unfold RouteRow392Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (392 : Fin 450).val = 392 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((392 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 393. -/
def RouteRow393 : Array (Route 2) := doubleRoutes% "1944:010;1979:0101;1980:1010100;1976:1010100;1\
    973:1010100;1980:0101;1976:0101;1973:0101;1977:0101;1974:0101;1981:0101;1972:0101;1978:0101;19\
    75:0101;1996:000010;1997:000010;1995:000010;1991:000010;1998:000010;1999:000010;1996:1010100;1\
    992:000010;1997:1010100;1993:000010;2000:000010;1991:1010100;1998:1010100;1994:000010;1996:010;\
    1999:010;1996:0101;1992:010;1997:010;1995:010;1991:010;1998:010;1997:0101;1993:010;2000:010;1\
    991:0101;1998:0101;1994:010;2010:0010010;2011:000010;2010:000010;2007:000010;2012:000010;2011:\
    010;2010:010;2007:010;2012:010;2011:0101;2008:010;2013:010;2007:0101;2012:0101;2009:010"

/-- The route validity condition for a column of row 393. -/
abbrev RouteRow393Check (j : Fin 57) : Prop :=
  let route := (RouteRow393[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (393, 393 + j.val) = true

theorem RouteRow393OK : ∀ j : Fin 57, RouteRow393Check j :=
  Scan346350.checkRow (w := 57) RouteRow393 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (393, 393 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow393Valid (j : Fin 450) (h : 393 ≤ j.val) :
    let route := (RouteRow393[j.val - 393]?).getD default
    gluing (present := flagsPresent) ((393 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 393 < 57 := @Nat.sub_lt_sub_right j.val 450 393 h j.isLt
  let k : Fin 57 := ⟨j.val - 393, hj⟩
  have he : 393 + (j.val - 393) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow393OK k
  unfold RouteRow393Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (393 : Fin 450).val = 393 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((393 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 394. -/
def RouteRow394 : Array (Route 2) := doubleRoutes% "1721:1010;1779:101010;1779:10100;1779:0010100;\
    1779:010100;1779:00010100;1779:0101010;1781:0100000;1781:1001000;1780:010100;1781:100000;1780:\
    10100;1780:0010100;1753:1010;1750:001010;1750:10101000;1750:1010;1754:1010;1751:001010;1751:10\
    101000;1751:1010;1749:001010;1749:1010;1752:001010;1749:10101;1752:10101000;1752:1010;1753:010\
    10;1751:010101000;1751:01010;1751:0001010;1750:010101000;1750:01010;1750:0001010;1754:01010;17\
    49:010101;1749:0001010;1752:010101000;1749:01010;1752:01010;1752:0001010;1776:1010;1774:001010;\
    1774:10101000;1774:1010;1777:1010;1774:010101000;1774:01010;1774:0001010;1777:01010;1773:0010\
    10;1773:1010;1775:001010;1773:01010;1775:01010;1775:1010"

/-- The route validity condition for a column of row 394. -/
abbrev RouteRow394Check (j : Fin 56) : Prop :=
  let route := (RouteRow394[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (394, 394 + j.val) = true

theorem RouteRow394OK : ∀ j : Fin 56, RouteRow394Check j :=
  Scan346350.checkRow (w := 56) RouteRow394 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (394, 394 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow394Valid (j : Fin 450) (h : 394 ≤ j.val) :
    let route := (RouteRow394[j.val - 394]?).getD default
    gluing (present := flagsPresent) ((394 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 394 < 56 := @Nat.sub_lt_sub_right j.val 450 394 h j.isLt
  let k : Fin 56 := ⟨j.val - 394, hj⟩
  have he : 394 + (j.val - 394) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow394OK k
  unfold RouteRow394Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (394 : Fin 450).val = 394 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((394 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 395. -/
def RouteRow395 : Array (Route 2) := doubleRoutes% "1390:001010;1394:001010;1394:1010000;1391:0010\
    10;1395:001010;1395:1010000;1778:00010100;1778:0101010;1392:001010;1393:001010;1396:001010;139\
    6:1010000;1464:001010;1457:001010;1461:001010;1461:1010000;1465:001010;1458:001010;1462:001010;\
    1462:1010000;1456:001010;1456:1010000;1459:001010;1460:001010;1463:001010;1463:1010000;1532:0\
    01010;1525:001010;1529:001010;1529:1010000;1526:001010;1530:001010;1530:1010000;1533:001010;15\
    24:001010;1524:1010000;1527:001010;1528:001010;1531:001010;1531:1010000;1598:001010;1591:00101\
    0;1595:001010;1595:1010000;1599:001010;1592:001010;1596:001010;1596:1010000;1600:001010;1590:0\
    01010;1590:1010000;1593:001010;1594:001010;1597:001010;1597:1010000"

/-- The route validity condition for a column of row 395. -/
abbrev RouteRow395Check (j : Fin 55) : Prop :=
  let route := (RouteRow395[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (395, 395 + j.val) = true

theorem RouteRow395OK : ∀ j : Fin 55, RouteRow395Check j :=
  Scan346350.checkRow (w := 55) RouteRow395 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (395, 395 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow395Valid (j : Fin 450) (h : 395 ≤ j.val) :
    let route := (RouteRow395[j.val - 395]?).getD default
    gluing (present := flagsPresent) ((395 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 395 < 55 := @Nat.sub_lt_sub_right j.val 450 395 h j.isLt
  let k : Fin 55 := ⟨j.val - 395, hj⟩
  have he : 395 + (j.val - 395) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow395OK k
  unfold RouteRow395Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (395 : Fin 450).val = 395 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((395 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 396. -/
def RouteRow396 : Array (Route 2) := doubleRoutes% "1390:10101000;1394:10101000;1395:001010000;139\
    1:10101000;1395:10101000;1778:010100000;1393:10101000;1396:001010000;1778:10010001;1392:101010\
    00;1396:10101000;1464:10101000;1461:001010000;1457:10101000;1461:10101000;1465:10101000;1462:0\
    01010000;1458:10101000;1462:10101000;1456:001010000;1460:10101000;1463:001010000;1456:10101000;\
    1459:10101000;1463:10101000;1532:10101000;1529:001010000;1525:10101000;1529:10101000;1530:001\
    010000;1526:10101000;1530:10101000;1533:10101000;1524:001010000;1528:10101000;1531:001010000;1\
    524:10101000;1527:10101000;1531:10101000;1598:10101000;1595:001010000;1591:10101000;1595:10101\
    000;1599:10101000;1596:001010000;1592:10101000;1596:10101000;1600:10101000;1590:001010000;1594\
    :10101000;1597:001010000;1590:10101000;1593:10101000;1597:10101000"

/-- The route validity condition for a column of row 396. -/
abbrev RouteRow396Check (j : Fin 54) : Prop :=
  let route := (RouteRow396[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (396, 396 + j.val) = true

theorem RouteRow396OK : ∀ j : Fin 54, RouteRow396Check j :=
  Scan346350.checkRow (w := 54) RouteRow396 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (396, 396 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow396Valid (j : Fin 450) (h : 396 ≤ j.val) :
    let route := (RouteRow396[j.val - 396]?).getD default
    gluing (present := flagsPresent) ((396 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 396 < 54 := @Nat.sub_lt_sub_right j.val 450 396 h j.isLt
  let k : Fin 54 := ⟨j.val - 396, hj⟩
  have he : 396 + (j.val - 396) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow396OK k
  unfold RouteRow396Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (396 : Fin 450).val = 396 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((396 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 397. -/
def RouteRow397 : Array (Route 2) := doubleRoutes% "1390:1010;1395:1010;1395:10101;1391:1010;1393:\
    1010;1778:010100;1396:1010;1778:010001001;1396:10101;1392:1010;1464:1010;1461:1010;1461:10101;\
    1457:1010;1465:1010;1462:1010;1462:10101;1458:1010;1460:1010;1456:1010;1463:1010;1456:10101;14\
    63:10101;1459:1010;1532:1010;1529:1010;1529:10101;1525:1010;1530:1010;1530:10101;1526:1010;153\
    3:1010;1528:1010;1524:1010;1531:1010;1524:10101;1531:10101;1527:1010;1598:1010;1595:1010;1595:\
    10101;1591:1010;1599:1010;1596:1010;1596:10101;1592:1010;1600:1010;1594:1010;1590:1010;1597:10\
    10;1590:10101;1597:10101;1593:1010"

/-- The route validity condition for a column of row 397. -/
abbrev RouteRow397Check (j : Fin 53) : Prop :=
  let route := (RouteRow397[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (397, 397 + j.val) = true

theorem RouteRow397OK : ∀ j : Fin 53, RouteRow397Check j :=
  Scan346350.checkRow (w := 53) RouteRow397 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (397, 397 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow397Valid (j : Fin 450) (h : 397 ≤ j.val) :
    let route := (RouteRow397[j.val - 397]?).getD default
    gluing (present := flagsPresent) ((397 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 397 < 53 := @Nat.sub_lt_sub_right j.val 450 397 h j.isLt
  let k : Fin 53 := ⟨j.val - 397, hj⟩
  have he : 397 + (j.val - 397) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow397OK k
  unfold RouteRow397Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (397 : Fin 450).val = 397 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((397 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 398. -/
def RouteRow398 : Array (Route 2) := doubleRoutes% "1390:010101000;1394:010101000;1394:0001010000;\
    1778:10100;1778:10001001;1392:010101000;1393:010101000;1396:010101000;1396:0001010000;1532:010\
    101000;1526:010101000;1530:010101000;1530:0001010000;1533:010101000;1525:010101000;1529:010101\
    000;1529:0001010000;1524:010101000;1524:0001010000;1527:010101000;1528:010101000;1531:01010100\
    0;1531:0001010000;1464:010101000;1458:010101000;1462:010101000;1462:0001010000;1457:010101000;\
    1461:010101000;1461:0001010000;1465:010101000;1456:010101000;1456:0001010000;1459:010101000;14\
    60:010101000;1463:010101000;1463:0001010000;1598:010101000;1592:010101000;1596:010101000;1596:\
    0001010000;1600:010101000;1591:010101000;1595:010101000;1595:0001010000;1599:010101000;1590:01\
    0101000;1590:0001010000;1593:010101000;1594:010101000;1597:010101000;1597:0001010000"

/-- The route validity condition for a column of row 398. -/
abbrev RouteRow398Check (j : Fin 52) : Prop :=
  let route := (RouteRow398[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (398, 398 + j.val) = true

theorem RouteRow398OK : ∀ j : Fin 52, RouteRow398Check j :=
  Scan346350.checkRow (w := 52) RouteRow398 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (398, 398 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow398Valid (j : Fin 450) (h : 398 ≤ j.val) :
    let route := (RouteRow398[j.val - 398]?).getD default
    gluing (present := flagsPresent) ((398 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 398 < 52 := @Nat.sub_lt_sub_right j.val 450 398 h j.isLt
  let k : Fin 52 := ⟨j.val - 398, hj⟩
  have he : 398 + (j.val - 398) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow398OK k
  unfold RouteRow398Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (398 : Fin 450).val = 398 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((398 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 399. -/
def RouteRow399 : Array (Route 2) := doubleRoutes% "1390:01010;1394:01010;1778:101010;1393:01010;1\
    396:010101;1778:0010100;1392:01010;1396:01010;1532:01010;1530:010101;1526:01010;1530:01010;153\
    3:01010;1529:010101;1525:01010;1529:01010;1524:010101;1528:01010;1531:010101;1524:01010;1527:0\
    1010;1531:01010;1464:01010;1462:010101;1458:01010;1462:01010;1461:010101;1457:01010;1461:01010;\
    1465:01010;1456:010101;1460:01010;1463:010101;1456:01010;1459:01010;1463:01010;1598:01010;159\
    6:010101;1592:01010;1596:01010;1600:01010;1595:010101;1591:01010;1595:01010;1599:01010;1590:01\
    0101;1594:01010;1597:010101;1590:01010;1593:01010;1597:01010"

/-- The route validity condition for a column of row 399. -/
abbrev RouteRow399Check (j : Fin 51) : Prop :=
  let route := (RouteRow399[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (399, 399 + j.val) = true

theorem RouteRow399OK : ∀ j : Fin 51, RouteRow399Check j :=
  Scan346350.checkRow (w := 51) RouteRow399 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (399, 399 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow399Valid (j : Fin 450) (h : 399 ≤ j.val) :
    let route := (RouteRow399[j.val - 399]?).getD default
    gluing (present := flagsPresent) ((399 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 399 < 51 := @Nat.sub_lt_sub_right j.val 450 399 h j.isLt
  let k : Fin 51 := ⟨j.val - 399, hj⟩
  have he : 399 + (j.val - 399) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow399OK k
  unfold RouteRow399Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (399 : Fin 450).val = 399 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((399 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 400. -/
def RouteRow400 : Array (Route 2) := doubleRoutes% "1390:0001010;1393:0001010;1778:101010000;1396:\
    0001010;1778:10100000;1396:01010000;1392:0001010;1532:0001010;1530:0001010;1530:01010000;1526:\
    0001010;1533:0001010;1529:0001010;1529:01010000;1525:0001010;1528:0001010;1524:0001010;1531:00\
    01010;1524:01010000;1531:01010000;1527:0001010;1464:0001010;1462:0001010;1462:01010000;1458:00\
    01010;1461:0001010;1461:01010000;1457:0001010;1465:0001010;1460:0001010;1456:0001010;1463:0001\
    010;1456:01010000;1463:01010000;1459:0001010;1598:0001010;1596:0001010;1596:01010000;1592:0001\
    010;1600:0001010;1595:0001010;1595:01010000;1591:0001010;1599:0001010;1594:0001010;1590:000101\
    0;1597:0001010;1590:01010000;1597:01010000;1593:0001010"

/-- The route validity condition for a column of row 400. -/
abbrev RouteRow400Check (j : Fin 50) : Prop :=
  let route := (RouteRow400[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (400, 400 + j.val) = true

theorem RouteRow400OK : ∀ j : Fin 50, RouteRow400Check j :=
  Scan346350.checkRow (w := 50) RouteRow400 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (400, 400 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow400Valid (j : Fin 450) (h : 400 ≤ j.val) :
    let route := (RouteRow400[j.val - 400]?).getD default
    gluing (present := flagsPresent) ((400 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 400 < 50 := @Nat.sub_lt_sub_right j.val 450 400 h j.isLt
  let k : Fin 50 := ⟨j.val - 400, hj⟩
  have he : 400 + (j.val - 400) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow400OK k
  unfold RouteRow400Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (400 : Fin 450).val = 400 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((400 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 401. -/
def RouteRow401 : Array (Route 2) := doubleRoutes% "1268:001010;1269:001010;1271:001010;1269:01010\
    1;1271:010101;1273:001010;1341:001010;1335:001010;1335:001010000;1338:001010;1342:001010;1336:\
    001010;1336:001010000;1339:001010;1333:001010;1334:001010;1337:001010;1334:001010000;1337:0010\
    10000;1340:001010;1341:010101;1336:010101000;1336:010101;1339:010101;1335:010101000;1335:01010\
    1;1338:010101;1342:010101;1333:010101;1334:010101000;1337:010101000;1334:010101;1337:010101;13\
    40:010101;1388:001010;1384:001010;1384:001010000;1386:001010;1389:001010;1384:010101000;1384:0\
    10101;1386:010101;1389:010101;1382:001010;1383:001010;1385:001010;1383:010101;1385:010101;1387\
    :001010"

/-- The route validity condition for a column of row 401. -/
abbrev RouteRow401Check (j : Fin 49) : Prop :=
  let route := (RouteRow401[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (401, 401 + j.val) = true

theorem RouteRow401OK : ∀ j : Fin 49, RouteRow401Check j :=
  Scan346350.checkRow (w := 49) RouteRow401 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (401, 401 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow401Valid (j : Fin 450) (h : 401 ≤ j.val) :
    let route := (RouteRow401[j.val - 401]?).getD default
    gluing (present := flagsPresent) ((401 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 401 < 49 := @Nat.sub_lt_sub_right j.val 450 401 h j.isLt
  let k : Fin 49 := ⟨j.val - 401, hj⟩
  have he : 401 + (j.val - 401) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow401OK k
  unfold RouteRow401Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (401 : Fin 450).val = 401 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((401 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 402. -/
def RouteRow402 : Array (Route 2) := doubleRoutes% "1268:1010;1271:1010000;1269:1010;1273:1010;127\
    1:1010;1341:1010;1335:1010000;1338:1010;1335:1010;1342:1010;1336:1010000;1339:1010;1336:1010;1\
    334:1010000;1333:1010;1337:1010000;1334:1010;1340:1010;1337:1010;1341:0001010;1336:0001010000;\
    1339:0001010;1336:0001010;1335:0001010000;1338:0001010;1335:0001010;1342:0001010;1334:00010100\
    00;1333:0001010;1337:0001010000;1334:0001010;1340:0001010;1337:0001010;1388:1010;1384:1010000;\
    1386:1010;1384:1010;1389:1010;1384:0001010000;1386:0001010;1384:0001010;1389:0001010;1383:1010\
    000;1382:1010;1385:1010000;1383:1010;1387:1010;1385:1010"

/-- The route validity condition for a column of row 402. -/
abbrev RouteRow402Check (j : Fin 48) : Prop :=
  let route := (RouteRow402[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (402, 402 + j.val) = true

theorem RouteRow402OK : ∀ j : Fin 48, RouteRow402Check j :=
  Scan346350.checkRow (w := 48) RouteRow402 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (402, 402 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow402Valid (j : Fin 450) (h : 402 ≤ j.val) :
    let route := (RouteRow402[j.val - 402]?).getD default
    gluing (present := flagsPresent) ((402 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 402 < 48 := @Nat.sub_lt_sub_right j.val 450 402 h j.isLt
  let k : Fin 48 := ⟨j.val - 402, hj⟩
  have he : 402 + (j.val - 402) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow402OK k
  unfold RouteRow402Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (402 : Fin 450).val = 402 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((402 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 403. -/
def RouteRow403 : Array (Route 2) := doubleRoutes% "1601:001010;1602:001010;1604:001010;1604:10100\
    00;1672:001010;1665:001010;1669:001010;1669:1010000;1673:001010;1666:001010;1670:001010;1670:1\
    010000;1664:001010;1664:1010000;1667:001010;1668:001010;1671:001010;1671:1010000;1672:01010100\
    0;1666:010101000;1670:010101000;1670:0001010000;1665:010101000;1669:010101000;1669:0001010000;\
    1673:010101000;1664:010101000;1664:0001010000;1667:010101000;1668:010101000;1671:010101000;167\
    1:0001010000;1719:001010;1714:001010;1717:001010;1717:1010000;1720:001010;1714:010101000;1717:\
    010101000;1717:0001010000;1720:010101000;1713:001010;1713:1010000;1715:001010;1716:001010;1718\
    :001010;1718:1010000"

/-- The route validity condition for a column of row 403. -/
abbrev RouteRow403Check (j : Fin 47) : Prop :=
  let route := (RouteRow403[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (403, 403 + j.val) = true

theorem RouteRow403OK : ∀ j : Fin 47, RouteRow403Check j :=
  Scan346350.checkRow (w := 47) RouteRow403 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (403, 403 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow403Valid (j : Fin 450) (h : 403 ≤ j.val) :
    let route := (RouteRow403[j.val - 403]?).getD default
    gluing (present := flagsPresent) ((403 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 403 < 47 := @Nat.sub_lt_sub_right j.val 450 403 h j.isLt
  let k : Fin 47 := ⟨j.val - 403, hj⟩
  have he : 403 + (j.val - 403) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow403OK k
  unfold RouteRow403Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (403 : Fin 450).val = 403 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((403 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 404. -/
def RouteRow404 : Array (Route 2) := doubleRoutes% "1268:01010;1271:01010;1271:10101;1341:10101;13\
    38:10101;1335:10101000;1335:10101;1342:10101;1339:10101;1336:10101000;1336:10101;1334:10101000;\
    1334:10101;1340:10101;1333:10101;1337:10101000;1337:10101;1341:01010;1339:01010;1336:01010;13\
    36:01010000;1338:01010;1335:01010;1335:01010000;1342:01010;1334:01010;1334:01010000;1340:01010;\
    1333:01010;1337:01010;1337:01010000;1388:01010;1386:10101;1384:10101000;1384:10101;1389:10101;\
    1386:01010;1384:01010;1384:01010000;1389:01010;1383:01010;1383:10101;1387:01010;1382:01010;13\
    85:01010;1385:10101"

/-- The route validity condition for a column of row 404. -/
abbrev RouteRow404Check (j : Fin 46) : Prop :=
  let route := (RouteRow404[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (404, 404 + j.val) = true

theorem RouteRow404OK : ∀ j : Fin 46, RouteRow404Check j :=
  Scan346350.checkRow (w := 46) RouteRow404 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (404, 404 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow404Valid (j : Fin 450) (h : 404 ≤ j.val) :
    let route := (RouteRow404[j.val - 404]?).getD default
    gluing (present := flagsPresent) ((404 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 404 < 46 := @Nat.sub_lt_sub_right j.val 450 404 h j.isLt
  let k : Fin 46 := ⟨j.val - 404, hj⟩
  have he : 404 + (j.val - 404) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow404OK k
  unfold RouteRow404Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (404 : Fin 450).val = 404 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((404 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 405. -/
def RouteRow405 : Array (Route 2) := doubleRoutes% "1601:01010;1604:01010;1672:10101000;1669:00101\
    0000;1665:10101000;1669:10101000;1673:10101000;1670:001010000;1666:10101000;1670:10101000;1664\
    :001010000;1668:10101000;1671:001010000;1664:10101000;1667:10101000;1671:10101000;1672:01010;1\
    670:010101;1666:01010;1670:01010;1669:010101;1665:01010;1669:01010;1673:01010;1664:010101;1668\
    :01010;1671:010101;1664:01010;1667:01010;1671:01010;1719:01010;1717:001010000;1714:10101000;17\
    17:10101000;1720:10101000;1717:010101;1714:01010;1717:01010;1720:01010;1713:010101;1716:01010;\
    1718:010101;1713:01010;1715:01010;1718:01010"

/-- The route validity condition for a column of row 405. -/
abbrev RouteRow405Check (j : Fin 45) : Prop :=
  let route := (RouteRow405[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (405, 405 + j.val) = true

theorem RouteRow405OK : ∀ j : Fin 45, RouteRow405Check j :=
  Scan346350.checkRow (w := 45) RouteRow405 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (405, 405 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow405Valid (j : Fin 450) (h : 405 ≤ j.val) :
    let route := (RouteRow405[j.val - 405]?).getD default
    gluing (present := flagsPresent) ((405 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 405 < 45 := @Nat.sub_lt_sub_right j.val 450 405 h j.isLt
  let k : Fin 45 := ⟨j.val - 405, hj⟩
  have he : 405 + (j.val - 405) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow405OK k
  unfold RouteRow405Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (405 : Fin 450).val = 405 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((405 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 406. -/
def RouteRow406 : Array (Route 2) := doubleRoutes% "1601:1010;1672:1010;1669:1010;1669:10101;1665:\
    1010;1673:1010;1670:1010;1670:10101;1666:1010;1668:1010;1664:1010;1671:1010;1664:10101;1671:10\
    101;1667:1010;1672:0001010;1670:0001010;1670:01010000;1666:0001010;1669:0001010;1669:01010000;\
    1665:0001010;1673:0001010;1668:0001010;1664:0001010;1671:0001010;1664:01010000;1671:01010000;1\
    667:0001010;1719:1010;1717:1010;1717:10101;1714:1010;1720:1010;1717:0001010;1717:01010000;1714\
    :0001010;1720:0001010;1716:1010;1713:1010;1718:1010;1713:10101;1718:10101;1715:1010"

/-- The route validity condition for a column of row 406. -/
abbrev RouteRow406Check (j : Fin 44) : Prop :=
  let route := (RouteRow406[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (406, 406 + j.val) = true

theorem RouteRow406OK : ∀ j : Fin 44, RouteRow406Check j :=
  Scan346350.checkRow (w := 44) RouteRow406 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (406, 406 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow406Valid (j : Fin 450) (h : 406 ≤ j.val) :
    let route := (RouteRow406[j.val - 406]?).getD default
    gluing (present := flagsPresent) ((406 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 406 < 44 := @Nat.sub_lt_sub_right j.val 450 406 h j.isLt
  let k : Fin 44 := ⟨j.val - 406, hj⟩
  have he : 406 + (j.val - 406) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow406OK k
  unfold RouteRow406Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (406 : Fin 450).val = 406 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((406 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 407. -/
def RouteRow407 : Array (Route 2) := doubleRoutes% "1873:100;2014:100100;2014:10000;2014:0010000;1\
    874:100;1876:100;1876:1001;1876:001001;1875:100;1875:0000100;1877:100;1875:00100;1877:1001;187\
    7:001001;1932:100;1931:100;1931:1001;1931:001001;1934:100;1934:1001;1934:001001;1936:100;1933:\
    100;1933:0000100;1935:100;1933:00100;1935:1001;1935:001001;1938:100;1937:100;1937:1001;1937:00\
    1001;1939:100;1941:100;1941:1001;1941:001001;1943:100;1940:100;1940:0000100;1942:100;1940:0010\
    0;1942:1001;1942:001001"

/-- The route validity condition for a column of row 407. -/
abbrev RouteRow407Check (j : Fin 43) : Prop :=
  let route := (RouteRow407[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (407, 407 + j.val) = true

theorem RouteRow407OK : ∀ j : Fin 43, RouteRow407Check j :=
  Scan346350.checkRow (w := 43) RouteRow407 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (407, 407 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow407Valid (j : Fin 450) (h : 407 ≤ j.val) :
    let route := (RouteRow407[j.val - 407]?).getD default
    gluing (present := flagsPresent) ((407 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 407 < 43 := @Nat.sub_lt_sub_right j.val 450 407 h j.isLt
  let k : Fin 43 := ⟨j.val - 407, hj⟩
  have he : 407 + (j.val - 407) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow407OK k
  unfold RouteRow407Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (407 : Fin 450).val = 407 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((407 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 408. -/
def RouteRow408 : Array (Route 2) := doubleRoutes% "1782:100;1783:100;1783:00001001;1785:100;1784:\
    100000;1787:100;1787:00001001;1783:100000;1783:010010100;1785:100000;1786:100;1788:100;1788:00\
    001001;1860:100000;1855:100000;1859:100000;1859:010010100;1857:100000;1862:100000;1862:0100101\
    00;1864:100000;1856:100000;1856:010010100;1858:100000;1861:100000;1863:100000;1863:010010100;1\
    867:100;1865:100;1866:100;1866:00001001;1868:100;1867:100000;1870:100;1870:00001001;1872:100;1\
    866:100000;1866:010010100;1868:100000;1869:100;1871:100;1871:00001001"

/-- The route validity condition for a column of row 408. -/
abbrev RouteRow408Check (j : Fin 42) : Prop :=
  let route := (RouteRow408[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (408, 408 + j.val) = true

theorem RouteRow408OK : ∀ j : Fin 42, RouteRow408Check j :=
  Scan346350.checkRow (w := 42) RouteRow408 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (408, 408 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow408Valid (j : Fin 450) (h : 408 ≤ j.val) :
    let route := (RouteRow408[j.val - 408]?).getD default
    gluing (present := flagsPresent) ((408 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 408 < 42 := @Nat.sub_lt_sub_right j.val 450 408 h j.isLt
  let k : Fin 42 := ⟨j.val - 408, hj⟩
  have he : 408 + (j.val - 408) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow408OK k
  unfold RouteRow408Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (408 : Fin 450).val = 408 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((408 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 409. -/
def RouteRow409 : Array (Route 2) := doubleRoutes% "1782:1001;1783:00100;1785:1001;1787:1001;1784:\
    1001000;1787:00100;1783:1001000;1786:1001;1788:1001;1783:00100000;1785:1001000;1788:00100;1860\
    :1001000;1859:1001000;1855:1001000;1859:00100000;1862:1001000;1857:1001000;1862:00100000;1864:\
    1001000;1856:1001000;1861:1001000;1863:1001000;1856:00100000;1858:1001000;1863:00100000;1867:1\
    001;1866:1001;1865:1001;1866:00100;1868:1001;1870:1001;1867:1001000;1870:00100;1872:1001;1866:\
    1001000;1869:1001;1871:1001;1866:00100000;1868:1001000;1871:00100"

/-- The route validity condition for a column of row 409. -/
abbrev RouteRow409Check (j : Fin 41) : Prop :=
  let route := (RouteRow409[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (409, 409 + j.val) = true

theorem RouteRow409OK : ∀ j : Fin 41, RouteRow409Check j :=
  Scan346350.checkRow (w := 41) RouteRow409 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (409, 409 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow409Valid (j : Fin 450) (h : 409 ≤ j.val) :
    let route := (RouteRow409[j.val - 409]?).getD default
    gluing (present := flagsPresent) ((409 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 409 < 41 := @Nat.sub_lt_sub_right j.val 450 409 h j.isLt
  let k : Fin 41 := ⟨j.val - 409, hj⟩
  have he : 409 + (j.val - 409) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow409OK k
  unfold RouteRow409Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (409 : Fin 450).val = 409 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((409 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 410. -/
def RouteRow410 : Array (Route 2) := doubleRoutes% "1782:001001;1785:001001;1787:0000100;1787:0010\
    01;1784:1000010;1786:001001;1783:01000100;1788:0000100;1783:1000010;1788:001001;1785:1000010;1\
    860:1000010;1859:01000100;1859:1000010;1855:1000010;1862:01000100;1862:1000010;1857:1000010;18\
    64:1000010;1861:1000010;1856:01000100;1863:01000100;1856:1000010;1863:1000010;1858:1000010;186\
    7:001001;1866:0000100;1866:001001;1865:001001;1868:001001;1870:0000100;1870:001001;1867:100001\
    0;1872:001001;1869:001001;1866:01000100;1871:0000100;1866:1000010;1871:001001;1868:1000010"

/-- The route validity condition for a column of row 410. -/
abbrev RouteRow410Check (j : Fin 40) : Prop :=
  let route := (RouteRow410[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (410, 410 + j.val) = true

theorem RouteRow410OK : ∀ j : Fin 40, RouteRow410Check j :=
  Scan346350.checkRow (w := 40) RouteRow410 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (410, 410 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow410Valid (j : Fin 450) (h : 410 ≤ j.val) :
    let route := (RouteRow410[j.val - 410]?).getD default
    gluing (present := flagsPresent) ((410 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 410 < 40 := @Nat.sub_lt_sub_right j.val 450 410 h j.isLt
  let k : Fin 40 := ⟨j.val - 410, hj⟩
  have he : 410 + (j.val - 410) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow410OK k
  unfold RouteRow410Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (410 : Fin 450).val = 410 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((410 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 411. -/
def RouteRow411 : Array (Route 2) := doubleRoutes% "1944:100;1946:100;1946:1001;1946:001001;1945:1\
    00;1945:0000100;1947:100;1945:00100;1947:1001;1947:001001;2002:100;2001:100;2001:1001;2001:001\
    001;2004:100;2004:1001;2004:001001;2006:100;2003:100;2003:0000100;2005:100;2003:00100;2005:100\
    1;2005:001001;2008:100;2007:100;2007:1001;2007:001001;2009:100;2011:100;2011:1001;2011:001001;\
    2013:100;2010:100;2010:0000100;2012:100;2010:00100;2012:1001;2012:001001"

/-- The route validity condition for a column of row 411. -/
abbrev RouteRow411Check (j : Fin 39) : Prop :=
  let route := (RouteRow411[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (411, 411 + j.val) = true

theorem RouteRow411OK : ∀ j : Fin 39, RouteRow411Check j :=
  Scan346350.checkRow (w := 39) RouteRow411 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (411, 411 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow411Valid (j : Fin 450) (h : 411 ≤ j.val) :
    let route := (RouteRow411[j.val - 411]?).getD default
    gluing (present := flagsPresent) ((411 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 411 < 39 := @Nat.sub_lt_sub_right j.val 450 411 h j.isLt
  let k : Fin 39 := ⟨j.val - 411, hj⟩
  have he : 411 + (j.val - 411) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow411OK k
  unfold RouteRow411Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (411 : Fin 450).val = 411 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((411 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 412. -/
def RouteRow412 : Array (Route 2) := doubleRoutes% "1873:100000;1876:001010;1876:1010000;2014:10;2\
    014:00101000;1874:100000;1875:001010;1877:001010;1877:1010000;1929:001010;1922:001010;1926:001\
    010;1926:1010000;1923:001010;1927:001010;1927:1010000;1930:001010;1921:001010;1921:1010000;192\
    4:001010;1925:001010;1928:001010;1928:1010000;1941:100000;1937:100000;1940:100000;1940:0001010\
    0;1942:100000;1938:100000;1941:001010;1941:1010000;1943:100000;1937:001010;1937:1010000;1939:1\
    00000;1940:001010;1942:001010;1942:1010000"

/-- The route validity condition for a column of row 412. -/
abbrev RouteRow412Check (j : Fin 38) : Prop :=
  let route := (RouteRow412[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (412, 412 + j.val) = true

theorem RouteRow412OK : ∀ j : Fin 38, RouteRow412Check j :=
  Scan346350.checkRow (w := 38) RouteRow412 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (412, 412 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow412Valid (j : Fin 450) (h : 412 ≤ j.val) :
    let route := (RouteRow412[j.val - 412]?).getD default
    gluing (present := flagsPresent) ((412 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 412 < 38 := @Nat.sub_lt_sub_right j.val 450 412 h j.isLt
  let k : Fin 38 := ⟨j.val - 412, hj⟩
  have he : 412 + (j.val - 412) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow412OK k
  unfold RouteRow412Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (412 : Fin 450).val = 412 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((412 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 413. -/
def RouteRow413 : Array (Route 2) := doubleRoutes% "1873:1001000;1876:10101000;2014:100100000;1875\
    :10101000;1877:10010001;2014:0010;1874:1001000;1877:10101000;1929:10101000;1926:001010000;1922\
    :10101000;1926:10101000;1927:001010000;1923:10101000;1927:10101000;1930:10101000;1921:00101000\
    0;1925:10101000;1928:001010000;1921:10101000;1924:10101000;1928:10101000;1941:1001000;1940:100\
    1000;1937:1001000;1940:00100000;1942:1001000;1941:10010001;1938:1001000;1941:10101000;1943:100\
    1000;1937:10010001;1940:10101000;1942:10010001;1937:10101000;1939:1001000;1942:10101000"

/-- The route validity condition for a column of row 413. -/
abbrev RouteRow413Check (j : Fin 37) : Prop :=
  let route := (RouteRow413[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (413, 413 + j.val) = true

theorem RouteRow413OK : ∀ j : Fin 37, RouteRow413Check j :=
  Scan346350.checkRow (w := 37) RouteRow413 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (413, 413 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow413Valid (j : Fin 450) (h : 413 ≤ j.val) :
    let route := (RouteRow413[j.val - 413]?).getD default
    gluing (present := flagsPresent) ((413 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 413 < 37 := @Nat.sub_lt_sub_right j.val 450 413 h j.isLt
  let k : Fin 37 := ⟨j.val - 413, hj⟩
  have he : 413 + (j.val - 413) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow413OK k
  unfold RouteRow413Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (413 : Fin 450).val = 413 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((413 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 414. -/
def RouteRow414 : Array (Route 2) := doubleRoutes% "1873:1010;1875:1010;2014:000010;1877:1010;2014\
    :101000;1877:10101;1874:1010;1929:1010;1926:1010;1926:10101;1922:1010;1927:1010;1927:10101;192\
    3:1010;1930:1010;1925:1010;1921:1010;1928:1010;1921:10101;1928:10101;1924:1010;1941:1000010;19\
    40:01000100;1940:010100;1937:1000010;1942:1000010;1941:1010;1941:10101;1938:1010;1943:1010;194\
    0:1010;1937:1010;1942:1010;1937:10101;1942:10101;1939:1010"

/-- The route validity condition for a column of row 414. -/
abbrev RouteRow414Check (j : Fin 36) : Prop :=
  let route := (RouteRow414[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (414, 414 + j.val) = true

theorem RouteRow414OK : ∀ j : Fin 36, RouteRow414Check j :=
  Scan346350.checkRow (w := 36) RouteRow414 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (414, 414 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow414Valid (j : Fin 450) (h : 414 ≤ j.val) :
    let route := (RouteRow414[j.val - 414]?).getD default
    gluing (present := flagsPresent) ((414 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 414 < 36 := @Nat.sub_lt_sub_right j.val 450 414 h j.isLt
  let k : Fin 36 := ⟨j.val - 414, hj⟩
  have he : 414 + (j.val - 414) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow414OK k
  unfold RouteRow414Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (414 : Fin 450).val = 414 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((414 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 415. -/
def RouteRow415 : Array (Route 2) := doubleRoutes% "1782:001010;1783:001010;1785:001010;1783:00101\
    0000;1785:10010001;1788:001010;1846:001010;1840:001010;1840:001010000;1843:001010;1841:001010;\
    1841:001010000;1844:001010;1847:001010;1838:001010;1839:001010;1842:001010;1839:001010000;1842\
    :001010000;1845:001010;1870:0101010;1866:0101010;1866:10010001;1869:001010;1871:0101010;1867:0\
    01010;1867:10010001;1870:001010;1872:001010;1865:001010;1866:001010;1868:001010;1866:001010000;\
    1868:10010001;1871:001010"

/-- The route validity condition for a column of row 415. -/
abbrev RouteRow415Check (j : Fin 35) : Prop :=
  let route := (RouteRow415[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (415, 415 + j.val) = true

theorem RouteRow415OK : ∀ j : Fin 35, RouteRow415Check j :=
  Scan346350.checkRow (w := 35) RouteRow415 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (415, 415 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow415Valid (j : Fin 450) (h : 415 ≤ j.val) :
    let route := (RouteRow415[j.val - 415]?).getD default
    gluing (present := flagsPresent) ((415 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 415 < 35 := @Nat.sub_lt_sub_right j.val 450 415 h j.isLt
  let k : Fin 35 := ⟨j.val - 415, hj⟩
  have he : 415 + (j.val - 415) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow415OK k
  unfold RouteRow415Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (415 : Fin 450).val = 415 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((415 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 416. -/
def RouteRow416 : Array (Route 2) := doubleRoutes% "1782:1010;1785:1010000;1783:1010;1788:1010;178\
    5:1010;1846:1010;1840:1010000;1843:1010;1840:1010;1841:1010000;1844:1010;1841:1010;1847:1010;1\
    839:1010000;1838:1010;1842:1010000;1839:1010;1845:1010;1842:1010;1870:00010100;1866:00010100;1\
    869:1010;1866:010001001;1871:00010100;1867:1010000;1870:1010;1867:1010;1872:1010;1866:1010000;\
    1865:1010;1868:1010000;1866:1010;1871:1010;1868:1010"

/-- The route validity condition for a column of row 416. -/
abbrev RouteRow416Check (j : Fin 34) : Prop :=
  let route := (RouteRow416[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (416, 416 + j.val) = true

theorem RouteRow416OK : ∀ j : Fin 34, RouteRow416Check j :=
  Scan346350.checkRow (w := 34) RouteRow416 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (416, 416 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow416Valid (j : Fin 450) (h : 416 ≤ j.val) :
    let route := (RouteRow416[j.val - 416]?).getD default
    gluing (present := flagsPresent) ((416 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 416 < 34 := @Nat.sub_lt_sub_right j.val 450 416 h j.isLt
  let k : Fin 34 := ⟨j.val - 416, hj⟩
  have he : 416 + (j.val - 416) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow416OK k
  unfold RouteRow416Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (416 : Fin 450).val = 416 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((416 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 417. -/
def RouteRow417 : Array (Route 2) := doubleRoutes% "1944:100000;1945:001010;1947:001010;1947:10100\
    00;1999:001010;1992:001010;1996:001010;1996:1010000;1993:001010;1997:001010;1997:1010000;2000:\
    001010;1991:001010;1991:1010000;1994:001010;1995:001010;1998:001010;1998:1010000;2011:100000;2\
    007:100000;2010:100000;2010:00010100;2012:100000;2008:100000;2011:001010;2011:1010000;2013:100\
    000;2007:001010;2007:1010000;2009:100000;2010:001010;2012:001010;2012:1010000"

/-- The route validity condition for a column of row 417. -/
abbrev RouteRow417Check (j : Fin 33) : Prop :=
  let route := (RouteRow417[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (417, 417 + j.val) = true

theorem RouteRow417OK : ∀ j : Fin 33, RouteRow417Check j :=
  Scan346350.checkRow (w := 33) RouteRow417 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (417, 417 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow417Valid (j : Fin 450) (h : 417 ≤ j.val) :
    let route := (RouteRow417[j.val - 417]?).getD default
    gluing (present := flagsPresent) ((417 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 417 < 33 := @Nat.sub_lt_sub_right j.val 450 417 h j.isLt
  let k : Fin 33 := ⟨j.val - 417, hj⟩
  have he : 417 + (j.val - 417) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow417OK k
  unfold RouteRow417Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (417 : Fin 450).val = 417 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((417 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 418. -/
def RouteRow418 : Array (Route 2) := doubleRoutes% "1782:10101;1785:10101000;1785:10101;1846:10101;\
    1843:10101;1840:10101000;1840:10101;1844:10101;1841:10101000;1841:10101;1847:10101;1839:10101\
    000;1839:10101;1845:10101;1838:10101;1842:10101000;1842:10101;1870:010100;1869:10101;1866:0101\
    00000;1866:010100;1871:010100;1870:10101;1867:10101000;1867:10101;1872:10101;1866:10101000;186\
    6:10101;1871:10101;1865:10101;1868:10101000;1868:10101"

/-- The route validity condition for a column of row 418. -/
abbrev RouteRow418Check (j : Fin 32) : Prop :=
  let route := (RouteRow418[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (418, 418 + j.val) = true

theorem RouteRow418OK : ∀ j : Fin 32, RouteRow418Check j :=
  Scan346350.checkRow (w := 32) RouteRow418 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (418, 418 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow418Valid (j : Fin 450) (h : 418 ≤ j.val) :
    let route := (RouteRow418[j.val - 418]?).getD default
    gluing (present := flagsPresent) ((418 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 418 < 32 := @Nat.sub_lt_sub_right j.val 450 418 h j.isLt
  let k : Fin 32 := ⟨j.val - 418, hj⟩
  have he : 418 + (j.val - 418) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow418OK k
  unfold RouteRow418Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (418 : Fin 450).val = 418 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((418 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 419. -/
def RouteRow419 : Array (Route 2) := doubleRoutes% "1944:1001000;1947:10101000;1999:10101000;1996:\
    001010000;1992:10101000;1996:10101000;1997:001010000;1993:10101000;1997:10101000;2000:10101000;\
    1991:001010000;1995:10101000;1998:001010000;1991:10101000;1994:10101000;1998:10101000;2011:10\
    01000;2010:1001000;2007:1001000;2010:00100000;2012:1001000;2011:10010001;2008:1001000;2011:101\
    01000;2013:1001000;2007:10010001;2010:10101000;2012:10010001;2007:10101000;2009:1001000;2012:1\
    0101000"

/-- The route validity condition for a column of row 419. -/
abbrev RouteRow419Check (j : Fin 31) : Prop :=
  let route := (RouteRow419[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (419, 419 + j.val) = true

theorem RouteRow419OK : ∀ j : Fin 31, RouteRow419Check j :=
  Scan346350.checkRow (w := 31) RouteRow419 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (419, 419 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow419Valid (j : Fin 450) (h : 419 ≤ j.val) :
    let route := (RouteRow419[j.val - 419]?).getD default
    gluing (present := flagsPresent) ((419 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 419 < 31 := @Nat.sub_lt_sub_right j.val 450 419 h j.isLt
  let k : Fin 31 := ⟨j.val - 419, hj⟩
  have he : 419 + (j.val - 419) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow419OK k
  unfold RouteRow419Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (419 : Fin 450).val = 419 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((419 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end
end
end

/- EN.Certificate.ReplayFlagActions.Block350.Routes420 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 420. -/
def RouteRow420 : Array (Route 2) := doubleRoutes% "1944:1010;1999:1010;1996:1010;1996:10101;1992:\
    1010;1997:1010;1997:10101;1993:1010;2000:1010;1995:1010;1991:1010;1998:1010;1991:10101;1998:10\
    101;1994:1010;2011:1000010;2010:01000100;2010:010100;2007:1000010;2012:1000010;2011:1010;2011:\
    10101;2008:1010;2013:1010;2010:1010;2007:1010;2012:1010;2007:10101;2012:10101;2009:1010"

/-- The route validity condition for a column of row 420. -/
abbrev RouteRow420Check (j : Fin 30) : Prop :=
  let route := (RouteRow420[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (420, 420 + j.val) = true

theorem RouteRow420OK : ∀ j : Fin 30, RouteRow420Check j :=
  Scan346350.checkRow (w := 30) RouteRow420 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (420, 420 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow420Valid (j : Fin 450) (h : 420 ≤ j.val) :
    let route := (RouteRow420[j.val - 420]?).getD default
    gluing (present := flagsPresent) ((420 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 420 < 30 := @Nat.sub_lt_sub_right j.val 450 420 h j.isLt
  let k : Fin 30 := ⟨j.val - 420, hj⟩
  have he : 420 + (j.val - 420) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow420OK k
  unfold RouteRow420Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (420 : Fin 450).val = 420 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((420 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 421. -/
def RouteRow421 : Array (Route 2) := doubleRoutes% "1873:0100;1876:01001;1876:0001001;1876:0100;20\
    14:010000;2014:100010;2014:0100100;1874:0100;1875:000100;1875:0100;1877:01001;1875:00000100;18\
    77:0001001;1877:0100;1938:0100;1941:01001;1941:0001001;1941:0100;1943:0100;1937:01001;1937:000\
    1001;1937:0100;1939:0100;1940:000100;1940:0100;1942:01001;1940:00000100;1942:0001001;1942:0100"

/-- The route validity condition for a column of row 421. -/
abbrev RouteRow421Check (j : Fin 29) : Prop :=
  let route := (RouteRow421[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (421, 421 + j.val) = true

theorem RouteRow421OK : ∀ j : Fin 29, RouteRow421Check j :=
  Scan346350.checkRow (w := 29) RouteRow421 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (421, 421 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow421Valid (j : Fin 450) (h : 421 ≤ j.val) :
    let route := (RouteRow421[j.val - 421]?).getD default
    gluing (present := flagsPresent) ((421 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 421 < 29 := @Nat.sub_lt_sub_right j.val 450 421 h j.isLt
  let k : Fin 29 := ⟨j.val - 421, hj⟩
  have he : 421 + (j.val - 421) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow421OK k
  unfold RouteRow421Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (421 : Fin 450).val = 421 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((421 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 422. -/
def RouteRow422 : Array (Route 2) := doubleRoutes% "1873:10100;1876:10001001;1876:10100;2014:00101\
    0;1875:1000100;1875:10100;1877:101001;2014:00010;2014:10100100;1874:10100;1875:010101000;1877:\
    10001001;1877:10100;1941:101001;1938:10100;1941:10001001;1941:10100;1943:10100;1937:101001;194\
    0:1000100;1940:10100;1942:101001;1937:10001001;1937:10100;1939:10100;1940:010101000;1942:10001\
    001;1942:10100"

/-- The route validity condition for a column of row 422. -/
abbrev RouteRow422Check (j : Fin 28) : Prop :=
  let route := (RouteRow422[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (422, 422 + j.val) = true

theorem RouteRow422OK : ∀ j : Fin 28, RouteRow422Check j :=
  Scan346350.checkRow (w := 28) RouteRow422 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (422, 422 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow422Valid (j : Fin 450) (h : 422 ≤ j.val) :
    let route := (RouteRow422[j.val - 422]?).getD default
    gluing (present := flagsPresent) ((422 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 422 < 28 := @Nat.sub_lt_sub_right j.val 450 422 h j.isLt
  let k : Fin 28 := ⟨j.val - 422, hj⟩
  have he : 422 + (j.val - 422) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow422OK k
  unfold RouteRow422Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (422 : Fin 450).val = 422 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((422 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 423. -/
def RouteRow423 : Array (Route 2) := doubleRoutes% "1873:01010;1876:01010;1875:0010100;2014:101010\
    00;1875:101010;1877:1010101;2014:0101000;1875:01010;1877:010101;2014:0000010;1874:01010;1877:0\
    1010;1941:1010101;1941:010101;1938:01010;1941:01010;1943:01010;1940:0010100;1937:1010101;1940:\
    101010;1942:1010101;1937:010101;1940:01010;1942:010101;1937:01010;1939:01010;1942:01010"

/-- The route validity condition for a column of row 423. -/
abbrev RouteRow423Check (j : Fin 27) : Prop :=
  let route := (RouteRow423[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (423, 423 + j.val) = true

theorem RouteRow423OK : ∀ j : Fin 27, RouteRow423Check j :=
  Scan346350.checkRow (w := 27) RouteRow423 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (423, 423 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow423Valid (j : Fin 450) (h : 423 ≤ j.val) :
    let route := (RouteRow423[j.val - 423]?).getD default
    gluing (present := flagsPresent) ((423 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 423 < 27 := @Nat.sub_lt_sub_right j.val 450 423 h j.isLt
  let k : Fin 27 := ⟨j.val - 423, hj⟩
  have he : 423 + (j.val - 423) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow423OK k
  unfold RouteRow423Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (423 : Fin 450).val = 423 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((423 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 424. -/
def RouteRow424 : Array (Route 2) := doubleRoutes% "1873:0100000;1875:0100000;1875:10001010;2014:1\
    010;1877:0100000;1875:0001010;2014:010;1877:0001010;2014:000101000;1877:01010000;1874:0100000;\
    1941:0100000;1941:0001010;1941:01010000;1938:0100000;1943:0100000;1940:0100000;1940:10001010;1\
    937:0100000;1942:0100000;1940:0001010;1937:0001010;1942:0001010;1937:01010000;1942:01010000;19\
    39:0100000"

/-- The route validity condition for a column of row 424. -/
abbrev RouteRow424Check (j : Fin 26) : Prop :=
  let route := (RouteRow424[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (424, 424 + j.val) = true

theorem RouteRow424OK : ∀ j : Fin 26, RouteRow424Check j :=
  Scan346350.checkRow (w := 26) RouteRow424 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (424, 424 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow424Valid (j : Fin 450) (h : 424 ≤ j.val) :
    let route := (RouteRow424[j.val - 424]?).getD default
    gluing (present := flagsPresent) ((424 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 424 < 26 := @Nat.sub_lt_sub_right j.val 450 424 h j.isLt
  let k : Fin 26 := ⟨j.val - 424, hj⟩
  have he : 424 + (j.val - 424) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow424OK k
  unfold RouteRow424Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (424 : Fin 450).val = 424 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((424 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 425. -/
def RouteRow425 : Array (Route 2) := doubleRoutes% "1782:01001;1783:000100;1783:01001;1785:01001;1\
    783:1000100;1783:101001;1785:101001;1786:01001;1788:000100;1788:01001;1867:01001;1867:101001;1\
    870:000100;1870:01001;1872:01001;1865:01001;1866:000100;1866:01001;1868:01001;1866:1000100;186\
    6:101001;1868:101001;1869:01001;1871:000100;1871:01001"

/-- The route validity condition for a column of row 425. -/
abbrev RouteRow425Check (j : Fin 25) : Prop :=
  let route := (RouteRow425[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (425, 425 + j.val) = true

theorem RouteRow425OK : ∀ j : Fin 25, RouteRow425Check j :=
  Scan346350.checkRow (w := 25) RouteRow425 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (425, 425 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow425Valid (j : Fin 450) (h : 425 ≤ j.val) :
    let route := (RouteRow425[j.val - 425]?).getD default
    gluing (present := flagsPresent) ((425 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 425 < 25 := @Nat.sub_lt_sub_right j.val 450 425 h j.isLt
  let k : Fin 25 := ⟨j.val - 425, hj⟩
  have he : 425 + (j.val - 425) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow425OK k
  unfold RouteRow425Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (425 : Fin 450).val = 425 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((425 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 426. -/
def RouteRow426 : Array (Route 2) := doubleRoutes% "1782:0001001;1783:00000100;1785:0001001;1783:1\
    0010100;1786:0001001;1788:0001001;1783:1010101;1785:1010101;1788:1010101;1867:0001001;1870:000\
    1001;1867:1010101;1870:1010101;1872:0001001;1866:0001001;1865:0001001;1866:00000100;1868:00010\
    01;1866:10010100;1869:0001001;1871:0001001;1866:1010101;1868:1010101;1871:1010101"

/-- The route validity condition for a column of row 426. -/
abbrev RouteRow426Check (j : Fin 24) : Prop :=
  let route := (RouteRow426[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (426, 426 + j.val) = true

theorem RouteRow426OK : ∀ j : Fin 24, RouteRow426Check j :=
  Scan346350.checkRow (w := 24) RouteRow426 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (426, 426 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow426Valid (j : Fin 450) (h : 426 ≤ j.val) :
    let route := (RouteRow426[j.val - 426]?).getD default
    gluing (present := flagsPresent) ((426 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 426 < 24 := @Nat.sub_lt_sub_right j.val 450 426 h j.isLt
  let k : Fin 24 := ⟨j.val - 426, hj⟩
  have he : 426 + (j.val - 426) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow426OK k
  unfold RouteRow426Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (426 : Fin 450).val = 426 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((426 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 427. -/
def RouteRow427 : Array (Route 2) := doubleRoutes% "1782:0100;1785:0100;1786:0100;1783:0100000;178\
    8:0100;1783:10001010;1788:10001010;1785:0100000;1867:0100;1870:0100;1870:10001010;1867:0100000;\
    1872:0100;1866:0100;1866:000001001;1865:0100;1868:0100;1869:0100;1866:0100000;1871:0100;1866:\
    10001010;1871:10001010;1868:0100000"

/-- The route validity condition for a column of row 427. -/
abbrev RouteRow427Check (j : Fin 23) : Prop :=
  let route := (RouteRow427[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (427, 427 + j.val) = true

theorem RouteRow427OK : ∀ j : Fin 23, RouteRow427Check j :=
  Scan346350.checkRow (w := 23) RouteRow427 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (427, 427 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow427Valid (j : Fin 450) (h : 427 ≤ j.val) :
    let route := (RouteRow427[j.val - 427]?).getD default
    gluing (present := flagsPresent) ((427 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 427 < 23 := @Nat.sub_lt_sub_right j.val 450 427 h j.isLt
  let k : Fin 23 := ⟨j.val - 427, hj⟩
  have he : 427 + (j.val - 427) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow427OK k
  unfold RouteRow427Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (427 : Fin 450).val = 427 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((427 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 428. -/
def RouteRow428 : Array (Route 2) := doubleRoutes% "1944:0100;1945:000100;1945:0100;1947:01001;194\
    5:00000100;1947:0001001;1947:0100;2008:0100;2011:01001;2011:0001001;2011:0100;2013:0100;2007:0\
    1001;2007:0001001;2007:0100;2009:0100;2010:000100;2010:0100;2012:01001;2010:00000100;2012:0001\
    001;2012:0100"

/-- The route validity condition for a column of row 428. -/
abbrev RouteRow428Check (j : Fin 22) : Prop :=
  let route := (RouteRow428[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (428, 428 + j.val) = true

theorem RouteRow428OK : ∀ j : Fin 22, RouteRow428Check j :=
  Scan346350.checkRow (w := 22) RouteRow428 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (428, 428 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow428Valid (j : Fin 450) (h : 428 ≤ j.val) :
    let route := (RouteRow428[j.val - 428]?).getD default
    gluing (present := flagsPresent) ((428 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 428 < 22 := @Nat.sub_lt_sub_right j.val 450 428 h j.isLt
  let k : Fin 22 := ⟨j.val - 428, hj⟩
  have he : 428 + (j.val - 428) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow428OK k
  unfold RouteRow428Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (428 : Fin 450).val = 428 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((428 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 429. -/
def RouteRow429 : Array (Route 2) := doubleRoutes% "1782:010101;1783:010101000;1785:10001001;1783:\
    010101;1785:010101;1788:010101;1870:0010100;1867:10001001;1867:010101;1870:010101;1872:010101;\
    1866:10001001;1866:0010100;1869:010101;1871:0010100;1865:010101;1866:010101000;1868:10001001;1\
    866:010101;1868:010101;1871:010101"

/-- The route validity condition for a column of row 429. -/
abbrev RouteRow429Check (j : Fin 21) : Prop :=
  let route := (RouteRow429[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (429, 429 + j.val) = true

theorem RouteRow429OK : ∀ j : Fin 21, RouteRow429Check j :=
  Scan346350.checkRow (w := 21) RouteRow429 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (429, 429 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow429Valid (j : Fin 450) (h : 429 ≤ j.val) :
    let route := (RouteRow429[j.val - 429]?).getD default
    gluing (present := flagsPresent) ((429 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 429 < 21 := @Nat.sub_lt_sub_right j.val 450 429 h j.isLt
  let k : Fin 21 := ⟨j.val - 429, hj⟩
  have he : 429 + (j.val - 429) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow429OK k
  unfold RouteRow429Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (429 : Fin 450).val = 429 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((429 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 430. -/
def RouteRow430 : Array (Route 2) := doubleRoutes% "1782:10100;1785:10100;1783:0001010;1788:000101\
    0;1785:0001010;1870:10100;1867:10100;1870:0001010;1867:0001010;1872:10100;1866:10100;1869:1010\
    0;1866:10100000;1871:10100;1866:0001010000;1865:10100;1868:10100;1866:0001010;1871:0001010;186\
    8:0001010"

/-- The route validity condition for a column of row 430. -/
abbrev RouteRow430Check (j : Fin 20) : Prop :=
  let route := (RouteRow430[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (430, 430 + j.val) = true

theorem RouteRow430OK : ∀ j : Fin 20, RouteRow430Check j :=
  Scan346350.checkRow (w := 20) RouteRow430 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (430, 430 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow430Valid (j : Fin 450) (h : 430 ≤ j.val) :
    let route := (RouteRow430[j.val - 430]?).getD default
    gluing (present := flagsPresent) ((430 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 430 < 20 := @Nat.sub_lt_sub_right j.val 450 430 h j.isLt
  let k : Fin 20 := ⟨j.val - 430, hj⟩
  have he : 430 + (j.val - 430) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow430OK k
  unfold RouteRow430Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (430 : Fin 450).val = 430 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((430 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 431. -/
def RouteRow431 : Array (Route 2) := doubleRoutes% "1944:10100;1945:010101000;1947:10001001;1947:1\
    0100;2011:101001;2008:10100;2011:10001001;2011:10100;2013:10100;2007:101001;2010:1000100;2010:\
    10100;2012:101001;2007:10001001;2007:10100;2009:10100;2010:010101000;2012:10001001;2012:10100"

/-- The route validity condition for a column of row 431. -/
abbrev RouteRow431Check (j : Fin 19) : Prop :=
  let route := (RouteRow431[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (431, 431 + j.val) = true

theorem RouteRow431OK : ∀ j : Fin 19, RouteRow431Check j :=
  Scan346350.checkRow (w := 19) RouteRow431 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (431, 431 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow431Valid (j : Fin 450) (h : 431 ≤ j.val) :
    let route := (RouteRow431[j.val - 431]?).getD default
    gluing (present := flagsPresent) ((431 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 431 < 19 := @Nat.sub_lt_sub_right j.val 450 431 h j.isLt
  let k : Fin 19 := ⟨j.val - 431, hj⟩
  have he : 431 + (j.val - 431) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow431OK k
  unfold RouteRow431Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (431 : Fin 450).val = 431 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((431 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 432. -/
def RouteRow432 : Array (Route 2) := doubleRoutes% "1782:01010;1785:01010;1785:01010000;1870:10101\
    0;1870:01010;1867:01010;1867:01010000;1872:01010;1869:01010;1866:101010;1866:101010000;1871:10\
    1010;1866:01010;1866:01010000;1871:01010;1865:01010;1868:01010;1868:01010000"

/-- The route validity condition for a column of row 432. -/
abbrev RouteRow432Check (j : Fin 18) : Prop :=
  let route := (RouteRow432[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (432, 432 + j.val) = true

theorem RouteRow432OK : ∀ j : Fin 18, RouteRow432Check j :=
  Scan346350.checkRow (w := 18) RouteRow432 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (432, 432 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow432Valid (j : Fin 450) (h : 432 ≤ j.val) :
    let route := (RouteRow432[j.val - 432]?).getD default
    gluing (present := flagsPresent) ((432 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 432 < 18 := @Nat.sub_lt_sub_right j.val 450 432 h j.isLt
  let k : Fin 18 := ⟨j.val - 432, hj⟩
  have he : 432 + (j.val - 432) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow432OK k
  unfold RouteRow432Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (432 : Fin 450).val = 432 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((432 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 433. -/
def RouteRow433 : Array (Route 2) := doubleRoutes% "1944:01010;1947:01010;2011:1010101;2011:010101;\
    2008:01010;2011:01010;2013:01010;2010:0010100;2007:1010101;2010:101010;2012:1010101;2007:0101\
    01;2010:01010;2012:010101;2007:01010;2009:01010;2012:01010"

/-- The route validity condition for a column of row 433. -/
abbrev RouteRow433Check (j : Fin 17) : Prop :=
  let route := (RouteRow433[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (433, 433 + j.val) = true

theorem RouteRow433OK : ∀ j : Fin 17, RouteRow433Check j :=
  Scan346350.checkRow (w := 17) RouteRow433 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (433, 433 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow433Valid (j : Fin 450) (h : 433 ≤ j.val) :
    let route := (RouteRow433[j.val - 433]?).getD default
    gluing (present := flagsPresent) ((433 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 433 < 17 := @Nat.sub_lt_sub_right j.val 450 433 h j.isLt
  let k : Fin 17 := ⟨j.val - 433, hj⟩
  have he : 433 + (j.val - 433) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow433OK k
  unfold RouteRow433Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (433 : Fin 450).val = 433 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((433 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 434. -/
def RouteRow434 : Array (Route 2) := doubleRoutes% "1944:0100000;2011:0100000;2011:0001010;2011:01\
    010000;2008:0100000;2013:0100000;2010:0100000;2010:10001010;2007:0100000;2012:0100000;2010:000\
    1010;2007:0001010;2012:0001010;2007:01010000;2012:01010000;2009:0100000"

/-- The route validity condition for a column of row 434. -/
abbrev RouteRow434Check (j : Fin 16) : Prop :=
  let route := (RouteRow434[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (434, 434 + j.val) = true

theorem RouteRow434OK : ∀ j : Fin 16, RouteRow434Check j :=
  Scan346350.checkRow (w := 16) RouteRow434 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (434, 434 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow434Valid (j : Fin 450) (h : 434 ≤ j.val) :
    let route := (RouteRow434[j.val - 434]?).getD default
    gluing (present := flagsPresent) ((434 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 434 < 16 := @Nat.sub_lt_sub_right j.val 450 434 h j.isLt
  let k : Fin 16 := ⟨j.val - 434, hj⟩
  have he : 434 + (j.val - 434) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow434OK k
  unfold RouteRow434Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (434 : Fin 450).val = 434 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((434 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 435. -/
def RouteRow435 : Array (Route 2) := doubleRoutes% "2015:;2016:;2016:00;2016:0000;2017:;2016:000;2\
    016:00000;2016:0;2017:0;2018:;2018:0;2019:;2018:00;2019:00;2019:0"

/-- The route validity condition for a column of row 435. -/
abbrev RouteRow435Check (j : Fin 15) : Prop :=
  let route := (RouteRow435[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (435, 435 + j.val) = true

theorem RouteRow435OK : ∀ j : Fin 15, RouteRow435Check j :=
  Scan346350.checkRow (w := 15) RouteRow435 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (435, 435 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow435Valid (j : Fin 450) (h : 435 ≤ j.val) :
    let route := (RouteRow435[j.val - 435]?).getD default
    gluing (present := flagsPresent) ((435 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 435 < 15 := @Nat.sub_lt_sub_right j.val 450 435 h j.isLt
  let k : Fin 15 := ⟨j.val - 435, hj⟩
  have he : 435 + (j.val - 435) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow435OK k
  unfold RouteRow435Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (435 : Fin 450).val = 435 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((435 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 436. -/
def RouteRow436 : Array (Route 2) := doubleRoutes% "2015:1;2016:100;2016:10000;2017:1;2016:1000;20\
    18:1;2018:10;2019:1;2016:100000;2016:10;2017:10;2018:100;2019:100;2019:10"

/-- The route validity condition for a column of row 436. -/
abbrev RouteRow436Check (j : Fin 14) : Prop :=
  let route := (RouteRow436[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (436, 436 + j.val) = true

theorem RouteRow436OK : ∀ j : Fin 14, RouteRow436Check j :=
  Scan346350.checkRow (w := 14) RouteRow436 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (436, 436 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow436Valid (j : Fin 450) (h : 436 ≤ j.val) :
    let route := (RouteRow436[j.val - 436]?).getD default
    gluing (present := flagsPresent) ((436 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 436 < 14 := @Nat.sub_lt_sub_right j.val 450 436 h j.isLt
  let k : Fin 14 := ⟨j.val - 436, hj⟩
  have he : 436 + (j.val - 436) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow436OK k
  unfold RouteRow436Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (436 : Fin 450).val = 436 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((436 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 437. -/
def RouteRow437 : Array (Route 2) := doubleRoutes% "2015:001;2016:00100;2017:001;2018:0010;2016:10\
    010;2018:001;2019:001;2016:0010;2018:1001;2019:0010;2016:00100000;2017:0010;2019:00100"

/-- The route validity condition for a column of row 437. -/
abbrev RouteRow437Check (j : Fin 13) : Prop :=
  let route := (RouteRow437[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (437, 437 + j.val) = true

theorem RouteRow437OK : ∀ j : Fin 13, RouteRow437Check j :=
  Scan346350.checkRow (w := 13) RouteRow437 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (437, 437 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow437Valid (j : Fin 450) (h : 437 ≤ j.val) :
    let route := (RouteRow437[j.val - 437]?).getD default
    gluing (present := flagsPresent) ((437 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 437 < 13 := @Nat.sub_lt_sub_right j.val 450 437 h j.isLt
  let k : Fin 13 := ⟨j.val - 437, hj⟩
  have he : 437 + (j.val - 437) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow437OK k
  unfold RouteRow437Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (437 : Fin 450).val = 437 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((437 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 438. -/
def RouteRow438 : Array (Route 2) := doubleRoutes% "2015:00001;2017:00001;2018:00001;2018:000010;2\
    016:010001;2019:00001;2018:001001;2016:1010001;2019:100001;2016:000010;2019:000010;2017:000010"

/-- The route validity condition for a column of row 438. -/
abbrev RouteRow438Check (j : Fin 12) : Prop :=
  let route := (RouteRow438[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (438, 438 + j.val) = true

theorem RouteRow438OK : ∀ j : Fin 12, RouteRow438Check j :=
  Scan346350.checkRow (w := 12) RouteRow438 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (438, 438 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow438Valid (j : Fin 450) (h : 438 ≤ j.val) :
    let route := (RouteRow438[j.val - 438]?).getD default
    gluing (present := flagsPresent) ((438 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 438 < 12 := @Nat.sub_lt_sub_right j.val 450 438 h j.isLt
  let k : Fin 12 := ⟨j.val - 438, hj⟩
  have he : 438 + (j.val - 438) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow438OK k
  unfold RouteRow438Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (438 : Fin 450).val = 438 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((438 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 439. -/
def RouteRow439 : Array (Route 2) := doubleRoutes% "2020:;2021:;2021:00;2021:0000;2022:;2021:100;2\
    021:10000;2022:1;2021:00100;2022:001;2022:00001"

/-- The route validity condition for a column of row 439. -/
abbrev RouteRow439Check (j : Fin 11) : Prop :=
  let route := (RouteRow439[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (439, 439 + j.val) = true

theorem RouteRow439OK : ∀ j : Fin 11, RouteRow439Check j :=
  Scan346350.checkRow (w := 11) RouteRow439 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (439, 439 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow439Valid (j : Fin 450) (h : 439 ≤ j.val) :
    let route := (RouteRow439[j.val - 439]?).getD default
    gluing (present := flagsPresent) ((439 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 439 < 11 := @Nat.sub_lt_sub_right j.val 450 439 h j.isLt
  let k : Fin 11 := ⟨j.val - 439, hj⟩
  have he : 439 + (j.val - 439) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow439OK k
  unfold RouteRow439Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (439 : Fin 450).val = 439 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((439 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 440. -/
def RouteRow440 : Array (Route 2) := doubleRoutes% "2015:0001;2016:000100;2016:01001;2017:0001;201\
    6:1000100;2016:00010;2017:00010;2018:01001;2019:000100;2019:00010"

/-- The route validity condition for a column of row 440. -/
abbrev RouteRow440Check (j : Fin 10) : Prop :=
  let route := (RouteRow440[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (440, 440 + j.val) = true

theorem RouteRow440OK : ∀ j : Fin 10, RouteRow440Check j :=
  Scan346350.checkRow (w := 10) RouteRow440 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (440, 440 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow440Valid (j : Fin 450) (h : 440 ≤ j.val) :
    let route := (RouteRow440[j.val - 440]?).getD default
    gluing (present := flagsPresent) ((440 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 440 < 10 := @Nat.sub_lt_sub_right j.val 450 440 h j.isLt
  let k : Fin 10 := ⟨j.val - 440, hj⟩
  have he : 440 + (j.val - 440) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow440OK k
  unfold RouteRow440Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (440 : Fin 450).val = 440 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((440 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 441. -/
def RouteRow441 : Array (Route 2) := doubleRoutes% "2015:000001;2016:1001010;2017:000001;2016:0000\
    010;2018:0001001;2019:0000010;2016:1010101;2017:100101;2019:1001010"

/-- The route validity condition for a column of row 441. -/
abbrev RouteRow441Check (j : Fin 9) : Prop :=
  let route := (RouteRow441[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (441, 441 + j.val) = true

theorem RouteRow441OK : ∀ j : Fin 9, RouteRow441Check j :=
  Scan346350.checkRow (w := 9) RouteRow441 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (441, 441 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow441Valid (j : Fin 450) (h : 441 ≤ j.val) :
    let route := (RouteRow441[j.val - 441]?).getD default
    gluing (present := flagsPresent) ((441 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 441 < 9 := @Nat.sub_lt_sub_right j.val 450 441 h j.isLt
  let k : Fin 9 := ⟨j.val - 441, hj⟩
  have he : 441 + (j.val - 441) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow441OK k
  unfold RouteRow441Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (441 : Fin 450).val = 441 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((441 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 442. -/
def RouteRow442 : Array (Route 2) := doubleRoutes% "2015:01;2017:01;2018:0100;2016:0100000;2019:01\
    00;2016:010;2019:010;2017:010"

/-- The route validity condition for a column of row 442. -/
abbrev RouteRow442Check (j : Fin 8) : Prop :=
  let route := (RouteRow442[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (442, 442 + j.val) = true

theorem RouteRow442OK : ∀ j : Fin 8, RouteRow442Check j :=
  Scan346350.checkRow (w := 8) RouteRow442 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (442, 442 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow442Valid (j : Fin 450) (h : 442 ≤ j.val) :
    let route := (RouteRow442[j.val - 442]?).getD default
    gluing (present := flagsPresent) ((442 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 442 < 8 := @Nat.sub_lt_sub_right j.val 450 442 h j.isLt
  let k : Fin 8 := ⟨j.val - 442, hj⟩
  have he : 442 + (j.val - 442) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow442OK k
  unfold RouteRow442Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (442 : Fin 450).val = 442 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((442 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 443. -/
def RouteRow443 : Array (Route 2) := doubleRoutes% "2020:0;2021:000100;2021:0100;2022:0001;2021:01\
    0000;2022:000001;2022:01"

/-- The route validity condition for a column of row 443. -/
abbrev RouteRow443Check (j : Fin 7) : Prop :=
  let route := (RouteRow443[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (443, 443 + j.val) = true

theorem RouteRow443OK : ∀ j : Fin 7, RouteRow443Check j :=
  Scan346350.checkRow (w := 7) RouteRow443 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (443, 443 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow443Valid (j : Fin 450) (h : 443 ≤ j.val) :
    let route := (RouteRow443[j.val - 443]?).getD default
    gluing (present := flagsPresent) ((443 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 443 < 7 := @Nat.sub_lt_sub_right j.val 450 443 h j.isLt
  let k : Fin 7 := ⟨j.val - 443, hj⟩
  have he : 443 + (j.val - 443) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow443OK k
  unfold RouteRow443Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (443 : Fin 450).val = 443 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((443 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 444. -/
def RouteRow444 : Array (Route 2) := doubleRoutes% "2015:00101;2016:001010;2017:001010;2016:010101;\
    2017:00101;2019:001010"

/-- The route validity condition for a column of row 444. -/
abbrev RouteRow444Check (j : Fin 6) : Prop :=
  let route := (RouteRow444[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (444, 444 + j.val) = true

theorem RouteRow444OK : ∀ j : Fin 6, RouteRow444Check j :=
  Scan346350.checkRow (w := 6) RouteRow444 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (444, 444 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow444Valid (j : Fin 450) (h : 444 ≤ j.val) :
    let route := (RouteRow444[j.val - 444]?).getD default
    gluing (present := flagsPresent) ((444 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 444 < 6 := @Nat.sub_lt_sub_right j.val 450 444 h j.isLt
  let k : Fin 6 := ⟨j.val - 444, hj⟩
  have he : 444 + (j.val - 444) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow444OK k
  unfold RouteRow444Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (444 : Fin 450).val = 444 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((444 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 445. -/
def RouteRow445 : Array (Route 2) := doubleRoutes% "2015:101;2017:101;2016:1010;2019:1010;2017:101\
    0"

/-- The route validity condition for a column of row 445. -/
abbrev RouteRow445Check (j : Fin 5) : Prop :=
  let route := (RouteRow445[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (445, 445 + j.val) = true

theorem RouteRow445OK : ∀ j : Fin 5, RouteRow445Check j :=
  Scan346350.checkRow (w := 5) RouteRow445 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (445, 445 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow445Valid (j : Fin 450) (h : 445 ≤ j.val) :
    let route := (RouteRow445[j.val - 445]?).getD default
    gluing (present := flagsPresent) ((445 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 445 < 5 := @Nat.sub_lt_sub_right j.val 450 445 h j.isLt
  let k : Fin 5 := ⟨j.val - 445, hj⟩
  have he : 445 + (j.val - 445) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow445OK k
  unfold RouteRow445Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (445 : Fin 450).val = 445 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((445 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 446. -/
def RouteRow446 : Array (Route 2) := doubleRoutes% "2020:10;2021:001010;2022:001010;2022:101"

/-- The route validity condition for a column of row 446. -/
abbrev RouteRow446Check (j : Fin 4) : Prop :=
  let route := (RouteRow446[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (446, 446 + j.val) = true

theorem RouteRow446OK : ∀ j : Fin 4, RouteRow446Check j :=
  Scan346350.checkRow (w := 4) RouteRow446 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (446, 446 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow446Valid (j : Fin 450) (h : 446 ≤ j.val) :
    let route := (RouteRow446[j.val - 446]?).getD default
    gluing (present := flagsPresent) ((446 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 446 < 4 := @Nat.sub_lt_sub_right j.val 450 446 h j.isLt
  let k : Fin 4 := ⟨j.val - 446, hj⟩
  have he : 446 + (j.val - 446) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow446OK k
  unfold RouteRow446Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (446 : Fin 450).val = 446 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((446 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 447. -/
def RouteRow447 : Array (Route 2) := doubleRoutes% "2015:0101;2017:01010;2017:0101"

/-- The route validity condition for a column of row 447. -/
abbrev RouteRow447Check (j : Fin 3) : Prop :=
  let route := (RouteRow447[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (447, 447 + j.val) = true

theorem RouteRow447OK : ∀ j : Fin 3, RouteRow447Check j :=
  Scan346350.checkRow (w := 3) RouteRow447 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (447, 447 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow447Valid (j : Fin 450) (h : 447 ≤ j.val) :
    let route := (RouteRow447[j.val - 447]?).getD default
    gluing (present := flagsPresent) ((447 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 447 < 3 := @Nat.sub_lt_sub_right j.val 450 447 h j.isLt
  let k : Fin 3 := ⟨j.val - 447, hj⟩
  have he : 447 + (j.val - 447) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow447OK k
  unfold RouteRow447Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (447 : Fin 450).val = 447 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((447 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

/-- The flag-action routes for row index 448. -/
def RouteRow448 : Array (Route 2) := doubleRoutes% "2020:0010;2022:01010"

/-- The route validity condition for a column of row 448. -/
abbrev RouteRow448Check (j : Fin 2) : Prop :=
  let route := (RouteRow448[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (448, 448 + j.val) = true

theorem RouteRow448OK : ∀ j : Fin 2, RouteRow448Check j :=
  Scan346350.checkRow (w := 2) RouteRow448 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (448, 448 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow448Valid (j : Fin 450) (h : 448 ≤ j.val) :
    let route := (RouteRow448[j.val - 448]?).getD default
    gluing (present := flagsPresent) ((448 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 448 < 2 := @Nat.sub_lt_sub_right j.val 450 448 h j.isLt
  let k : Fin 2 := ⟨j.val - 448, hj⟩
  have he : 448 + (j.val - 448) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow448OK k
  unfold RouteRow448Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (448 : Fin 450).val = 448 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((448 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

/-- The flag-action routes for row index 449. -/
def RouteRow449 : Array (Route 2) := doubleRoutes% "2020:010"

/-- The route validity condition for a column of row 449. -/
abbrev RouteRow449Check (j : Fin 1) : Prop :=
  let route := (RouteRow449[j.val]?).getD default
  packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (449, 449 + j.val) = true

theorem RouteRow449OK : ∀ j : Fin 1, RouteRow449Check j :=
  Scan346350.checkRow (w := 1) RouteRow449 (fun j route =>
    packedRouteOK 450 9 32 packedImages representativePages fallbackCoordinates route
    (449, 449 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow449Valid (j : Fin 450) (h : 449 ≤ j.val) :
    let route := (RouteRow449[j.val - 449]?).getD default
    gluing (present := flagsPresent) ((449 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 449 < 1 := @Nat.sub_lt_sub_right j.val 450 449 h j.isLt
  let k : Fin 1 := ⟨j.val - 449, hj⟩
  have he : 449 + (j.val - 449) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow449OK k
  unfold RouteRow449Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  have baseValue : (449 : Fin 450).val = 449 := by decide
  exact packedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages fallbackRepresentative _
    ((449 : Fin 450).cast flagsSize.symm, j.cast flagsSize.symm) (by
      simpa only [flagsSize, Fin.val_cast, baseValue] using hk)

end EN.Certificate.ReplayFlagActions.Block350
end
end
end
end

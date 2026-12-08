/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup000
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup001
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup002
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1620 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1032)
    (Tr.node (0) branch1317 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch949) (Tr.node
    (0) branch1129 branch672))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1031)
    (Tr.node (0) branch1219 branch763)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch1316 branch855) (Tr.node
    (0) branch1149 branch1619))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1621 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch1597 branch1600)
    (Tr.node (0) branch1603 branch1605)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1608 branch1611)
    (Tr.node (0) branch1614 branch1616))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1617 branch1611)
    (Tr.node (0) branch1614 branch1616)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch1603 branch1605)
    (Tr.node (0) branch1618 branch1620))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1275681870650235430843476621677797247984998959834796161468670`. -/
def branch1622 : Tr ℤ :=
  (Tr.node (1275681870650235430843476621677797247984998959834796161468670) (Tr.node
    (-504299808376989414288534471781168374336624025311477064586672) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch1623 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) branch1622 branch1152)
    (Tr.node (0) branch1339 branch880)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1055)
    (Tr.node (0) branch1244 branch786))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1056)
    (Tr.node (0) branch1340 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch972) (Tr.node
    (0) branch1153 branch698))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `490345110745718130442431244480712294861069747640739822376794`. -/
def branch1624 : Tr ℤ :=
  (Tr.node (490345110745718130442431244480712294861069747640739822376794) (Tr.node
    (-698120078367511473873532068236845241613888034084878148001196) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1625 : Tr ℤ :=
  (Tr.node (0) (Tr.node (340526565269840787843428309667545324175697612921674879220390) .nil .nil)
    (Tr.node (0) (Tr.node (1006181904387693171668584261047397369624422150552750361771682) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1626 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch1624 branch1058)
    (Tr.node (0) branch1342 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch974) (Tr.node
    (0) branch1246 branch788))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1059) (Tr.node
    (0) branch1247 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch975) (Tr.node
    (0) branch1155 branch1625))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `122782750072740341521360973639220412928267310258672446694234`. -/
def branch1627 : Tr ℤ :=
  (Tr.node (122782750072740341521360973639220412928267310258672446694234) (Tr.node
    (295066169044569260837968841439445595509627306225433707775330) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1628 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1253697866552303507993434095477256068733190049916432830448928) .nil
    .nil) (Tr.node (0) (Tr.node (-878598281937684299711791156474001822394543170165272396483750)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch1629 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) branch1627 branch1157)
    (Tr.node (0) branch1344 branch885)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch1440 branch977) (Tr.node
    (0) branch1249 branch791))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) branch1532 branch1061)
    (Tr.node (0) branch1345 branch792)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch1441 branch978) (Tr.node
    (0) branch1158 branch1628))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1630 : Tr ℤ :=
  (Tr.node (0) (Tr.node (633535496923121127952613204398778024328987219014397350820084) .nil .nil)
    (Tr.node (0) (Tr.node (444169269673952630579899631847818364795525367031097272044038) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1631 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) branch1534 branch1063)
    (Tr.node (0) branch1347 branch887)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) branch1443 branch980)
    (Tr.node (0) branch1251 branch705))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) branch1535 branch1064)
    (Tr.node (0) branch1252 branch794)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch1444 branch888) (Tr.node
    (0) branch1160 branch1630))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `312320708527124493730622724603376888349091486422041599394590`. -/
def branch1632 : Tr ℤ :=
  (Tr.node (312320708527124493730622724603376888349091486422041599394590) (Tr.node
    (-654404838579814009452249076680843698826133613387422922213774) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1633 : Tr ℤ :=
  (Tr.node (0) (Tr.node (354925993547133199774523744067037539418987223292840612028030) .nil .nil)
    (Tr.node (0) (Tr.node (67220638546729636964204842399340369869057512490638462762150) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch1634 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) branch1632 branch1162)
    (Tr.node (0) branch1349 branch890)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch1537 branch982)
    (Tr.node (0) branch1254 branch796))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) branch1538 branch1066)
    (Tr.node (0) branch1350 branch891)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch1446 branch983) (Tr.node
    (0) branch1163 branch1633))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `402515862924523902691357186805182756980565435923249661676648`. -/
def branch1635 : Tr ℤ :=
  (Tr.node (402515862924523902691357186805182756980565435923249661676648) (Tr.node
    (250653220388361158926970888939052314884783736463508710358804) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1636 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1243443898635802277366010695300295775562067274625163038486090) .nil
    .nil) (Tr.node (0) (Tr.node (483883993501471632391544605495479570655420230508073691915690)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1637 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) branch1635 branch1068)
    (Tr.node (0) branch1352 branch893)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) branch1448 branch985) (Tr.node
    (0) branch1256 branch798))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) branch1540 branch1069)
    (Tr.node (0) branch1257 branch799)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch1449 branch894)
    (Tr.node (0) branch1165 branch1636))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1018949940618047547917429885411786347654002569684244671261850`. -/
def branch1638 : Tr ℤ :=
  (Tr.node (1018949940618047547917429885411786347654002569684244671261850) (Tr.node
    (-333477847246157556204637674848061766645761164952511154380076) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1639 : Tr ℤ :=
  (Tr.node (0) (Tr.node (709997301065794212498979844576712489252423262710331781921712) .nil .nil)
    (Tr.node (0) (Tr.node (65703646079253810268974716506686574765610914278918212776882) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch1640 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) branch1638 branch1167)
    (Tr.node (0) branch1354 branch896)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch1451 branch987) (Tr.node
    (0) branch1259 branch801))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) branch1542 branch1071)
    (Tr.node (0) branch1260 branch802)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch1452 branch988)
    (Tr.node (0) branch1168 branch1639))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1641 : Tr ℤ :=
  (Tr.node (0) (Tr.node (373924396875916673066936146966895223286728437794582771050238) .nil .nil)
    (Tr.node (0) (Tr.node (98242805259374222075101891851931625663375974688522935413328) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1642 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) branch1544 branch1073)
    (Tr.node (0) branch1356 branch898)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch1454 branch990) (Tr.node
    (0) branch1262 branch715))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch1545 branch1074)
    (Tr.node (0) branch1263 branch804)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch1357 branch899)
    (Tr.node (0) branch1170 branch1641))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch1643 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) branch1632 branch1162)
    (Tr.node (0) branch1349 branch890)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch1537 branch982)
    (Tr.node (0) branch1254 branch796))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) branch1538 branch1066)
    (Tr.node (0) branch1350 branch891)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch1446 branch983) (Tr.node
    (0) branch1163 branch709))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch1644 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch1624 branch1058)
    (Tr.node (0) branch1342 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch974) (Tr.node
    (0) branch1246 branch788))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1059) (Tr.node
    (0) branch1247 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch975) (Tr.node
    (0) branch1155 branch1625))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1645 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1275681870650235430843476621677797247984998959834796161468670) .nil
    .nil) (Tr.node (0) (Tr.node (-504299808376989414288534471781168374336624025311477064586672)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1646 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1056)
    (Tr.node (0) branch1340 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch972) (Tr.node
    (0) branch1153 branch698))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1055)
    (Tr.node (0) branch1244 branch786)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) branch1339 branch880) (Tr.node
    (0) branch1173 branch1645))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1647 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch1623 branch1626)
    (Tr.node (0) branch1629 branch1631)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1634 branch1637)
    (Tr.node (0) branch1640 branch1642))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1643 branch1637)
    (Tr.node (0) branch1640 branch1642)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch1629 branch1631)
    (Tr.node (0) branch1644 branch1646))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1648 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1373626373626373626373626373) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-9052579365079365079365079366`. -/
def branch1649 : Tr ℤ :=
  (Tr.node (-9052579365079365079365079366) (Tr.node (0) (Tr.node (-5859375000000000000000000000)
    (Tr.node (-2314814814814814814814814814) branch1550 .nil) (Tr.node (0) branch1079 .nil))
    (Tr.node (0) (Tr.node (-5208333333333333333333333333) branch1269 .nil) (Tr.node (0) branch631
    .nil))) (Tr.node (0) (Tr.node (6250000000000000000000000000) (Tr.node
    (-4464285714285714285714285714) branch733 .nil) .nil) (Tr.node (0) (Tr.node
    (4629629629629629629629629629) branch1176 .nil) (Tr.node (0) branch723 branch1648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1650 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7812500000000000000000000001) (Tr.node (6578947368421052631578947368)
    (Tr.node (-4166666666666666666666666666) .nil .nil) (Tr.node (0) branch995 .nil)) (Tr.node
    (0) (Tr.node (0) branch1271 .nil) (Tr.node (0) branch810 .nil))) (Tr.node (0) (Tr.node
    (-7291666666666666666666666667) (Tr.node (0) branch1363 .nil) (Tr.node (0) branch810 .nil))
    (Tr.node (0) (Tr.node (4464285714285714285714285714) branch1081 .nil) (Tr.node (0) branch625
    branch1566))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1651 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1543209876543209876543209876) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-11288855820105820105820105822`. -/
def branch1652 : Tr ℤ :=
  (Tr.node (-11288855820105820105820105822) (Tr.node (8680555555555555555555555555) (Tr.node
    (5208333333333333333333333333) (Tr.node (3571428571428571428571428571) branch1553 .nil) .nil)
    (Tr.node (0) (Tr.node (4032258064516129032258064516) branch1273 .nil) (Tr.node (0) branch812
    .nil))) (Tr.node (0) (Tr.node (6944444444444444444444444445) (Tr.node
    (3787878787878787878787878787) branch1365 .nil) .nil) (Tr.node (0) (Tr.node
    (-4934210526315789473684210526) branch914 .nil) (Tr.node (0) .nil branch1651))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1653 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-8522727272727272727272727276) (Tr.node (-5401234567901234567901234569)
    (Tr.node (3472222222222222222222222222) branch1464 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch1278 .nil) (Tr.node (0) branch723 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) .nil .nil) (Tr.node (0) branch912 .nil)) (Tr.node (0) (Tr.node
    (-5357142857142857142857142857) branch1087 .nil) (Tr.node (0) branch631 branch1557))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-13963293650793650793650793653`. -/
def branch1654 : Tr ℤ :=
  (Tr.node (-13963293650793650793650793653) (Tr.node (9837962962962962962962962963) (Tr.node
    (5208333333333333333333333333) (Tr.node (0) branch1466 .nil) (Tr.node (0) branch830 .nil))
    (Tr.node (0) (Tr.node (-4166666666666666666666666667) branch1280 .nil) (Tr.node (0) branch816
    .nil))) (Tr.node (0) (Tr.node (-6944444444444444444444444444) (Tr.node
    (-4716981132075471698113207547) branch1370 .nil) (Tr.node (0) branch914 .nil)) (Tr.node (0)
    (Tr.node (0) branch1182 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1655 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1824817518248175182481751824) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1656 : Tr ℤ :=
  (Tr.node (0) (Tr.node (12400793650793650793650793651) (Tr.node (0) (Tr.node
    (-4385964912280701754385964912) branch1383 .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0)
    (Tr.node (-4573170731707317073170731707) branch1184 .nil) (Tr.node (0) branch731
    branch1655))) (Tr.node (0) (Tr.node (-6740196078431372549019607845) (Tr.node
    (-2976190476190476190476190476) branch1176 .nil) (Tr.node (0) branch631 .nil)) (Tr.node (0)
    (Tr.node (-5681818181818181818181818182) .nil .nil) (Tr.node (0) branch634 branch1559))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1657 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1845018450184501845018450184) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-9656084656084656084656084659`. -/
def branch1658 : Tr ℤ :=
  (Tr.node (-9656084656084656084656084659) (Tr.node (-7392473118279569892473118280) (Tr.node (0)
    (Tr.node (3472222222222222222222222222) branch1561 .nil) (Tr.node (0) branch1091 .nil))
    (Tr.node (0) (Tr.node (0) branch1282 .nil) (Tr.node (0) branch819 .nil))) (Tr.node (0)
    (Tr.node (6510416666666666666666666667) (Tr.node (3968253968253968253968253968) .nil .nil)
    (Tr.node (0) branch917 .nil)) (Tr.node (0) (Tr.node (-4746835443037974683544303798)
    branch1087 .nil) (Tr.node (0) branch733 branch1657))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1659 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-5303030303030303030303030303) (Tr.node
    (3125000000000000000000000000) branch1282 .nil) (Tr.node (0) branch1002 .nil)) (Tr.node (0)
    (Tr.node (-4310344827586206896551724138) branch1284 .nil) (Tr.node (0) branch821 .nil)))
    (Tr.node (0) (Tr.node (6076388888888888888888888889) (Tr.node (3968253968253968253968253968)
    branch1374 .nil) .nil) (Tr.node (0) (Tr.node (5208333333333333333333333333) branch1093 .nil)
    (Tr.node (0) branch637 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1660 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1700680272108843537414965986) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `16604662698412698412698412700`. -/
def branch1661 : Tr ℤ :=
  (Tr.node (16604662698412698412698412700) (Tr.node (-8487654320987654320987654322) (Tr.node (0)
    (Tr.node (0) branch1564 .nil) (Tr.node (0) branch1004 .nil)) (Tr.node (0) (Tr.node
    (-4120879120879120879120879121) branch1087 .nil) (Tr.node (0) branch823 .nil))) (Tr.node (0)
    (Tr.node (6944444444444444444444444445) (Tr.node (3472222222222222222222222222) branch1376
    .nil) (Tr.node (0) branch920 .nil)) (Tr.node (0) (Tr.node (-5000000000000000000000000000)
    .nil .nil) (Tr.node (0) branch735 branch1660))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1662 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1388888888888888888888888888) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1663 : Tr ℤ :=
  (Tr.node (0) (Tr.node (8854166666666666666666666667) (Tr.node (0) (Tr.node
    (2976190476190476190476190476) branch1568 .nil) (Tr.node (0) branch1098 .nil)) (Tr.node (0)
    (Tr.node (4385964912280701754385964912) .nil .nil) (Tr.node (0) branch826 .nil))) (Tr.node
    (0) (Tr.node (-6481481481481481481481481483) (Tr.node (3906250000000000000000000000)
    branch1100 .nil) (Tr.node (0) branch923 .nil)) (Tr.node (0) (Tr.node (0) branch1189 .nil)
    (Tr.node (0) branch739 branch1662))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1664 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7227891156462585034013605443) (Tr.node (-5208333333333333333333333333)
    (Tr.node (-4273504273504273504273504273) branch1474 .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-6193693693693693693693693694) (Tr.node (3676470588235294117647058823) branch1381 .nil)
    (Tr.node (0) branch920 .nil)) (Tr.node (0) (Tr.node (-5434782608695652173913043478)
    branch1100 .nil) (Tr.node (0) branch642 branch1570))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-12235449735449735449735449739`. -/
def branch1665 : Tr ℤ :=
  (Tr.node (-12235449735449735449735449739) (Tr.node (0) (Tr.node (-6578947368421052631578947368)
    (Tr.node (-4132231404958677685950413223) branch1476 .nil) .nil) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) branch1288 .nil) (Tr.node (0) branch828 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (4166666666666666666666666666) branch1383 .nil) (Tr.node (0) branch926
    .nil)) (Tr.node (0) (Tr.node (4166666666666666666666666667) branch1192 .nil) (Tr.node (0)
    branch644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1666 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1515151515151515151515151515) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1667 : Tr ℤ :=
  (Tr.node (0) (Tr.node (13268849206349206349206349207) (Tr.node (-5952380952380952380952380953)
    (Tr.node (0) branch1478 .nil) (Tr.node (0) branch1009 .nil)) (Tr.node (0) (Tr.node
    (3906250000000000000000000000) branch1194 .nil) (Tr.node (0) .nil branch1666))) (Tr.node (0)
    (Tr.node (7440476190476190476190476190) (Tr.node (-5154639175257731958762886597) branch1290
    .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0) (Tr.node (5681818181818181818181818181)
    branch923 .nil) (Tr.node (0) branch646 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `31581719748746366637646033753`. -/
def branch1668 : Tr ℤ :=
  (Tr.node (31581719748746366637646033753) (Tr.node (-27456262610080998684747949039) (Tr.node
    (-21576725084976857672353527747) (Tr.node (21184689153439153439153439156) branch1649
    branch1650) (Tr.node (0) branch1652 branch1556)) (Tr.node (0) (Tr.node
    (-16085035821877927141085035827) branch1368 branch1653) (Tr.node (0) branch1654 branch1656)))
    (Tr.node (0) (Tr.node (-21678632022004833778099960643) (Tr.node
    (-16260890321040696980546604610) branch1658 branch1659) (Tr.node (0) branch1661 branch1567))
    (Tr.node (0) (Tr.node (0) branch1663 branch1664) (Tr.node (0) branch1665 branch1667))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1669 : Tr ℤ :=
  (Tr.node (0) (Tr.node (453464364405845680858550632649549709249454447853624188080) .nil .nil)
    (Tr.node (0) (Tr.node (178137785319861318293557935619318620443593788308687031870) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1670 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-346312618849926527830494376347189806415022344698291162740) .nil .nil)
    (Tr.node (0) (Tr.node (176229649314237584113270949082471302443888794616750659258) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch1671 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) branch1573 branch1105) (Tr.node
    (0) branch1293 branch833)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch1481 branch11) (Tr.node
    (0) branch1197 branch1669))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) branch1482 branch1012) (Tr.node
    (0) branch1294 branch834)) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) branch1387 branch929) (Tr.node
    (0) branch1106 branch1670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1672 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (188617644818250183248234955452125107542494454015139814176) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1673 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) branch1575 branch11) (Tr.node
    (0) branch1296 branch836)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch1389 branch11) (Tr.node
    (0) branch1199 branch1672))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) branch1484 branch1014) (Tr.node
    (0) branch1200 branch746)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch1390 branch931) (Tr.node
    (0) branch1108 branch1576))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1674 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-239765360037136910557580551241683566038693881507158248130) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch1675 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) branch1578 branch1110) (Tr.node
    (0) branch1298 branch11)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch1392 branch933) (Tr.node
    (0) branch1202 branch1674))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) branch1486 branch11) (Tr.node
    (0) branch1299 branch749)) (Tr.node (0) (Tr.node (0) branch1393 branch934) (Tr.node (0)
    branch1111 branch1579))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1676 : Tr ℤ :=
  (Tr.node (0) (Tr.node (470913731930214941795786500554013320314639113095214266540) .nil .nil)
    (Tr.node (0) (Tr.node (-121921668857644313212145202781145515709439581257601284896) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1677 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) branch1488 branch1017) (Tr.node
    (0) branch1301 branch839)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch1395 branch936) (Tr.node
    (0) branch1204 branch56))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) branch1489
    branch1018) (Tr.node (0) branch1205 branch1676)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch1396 branch840) (Tr.node
    (0) branch1113 branch1581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1678 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-754869754505907779066387872687554172612388088682711273684) .nil .nil)
    (Tr.node (0) (Tr.node (-119419844385244113975119770716595293102121350076258197264) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch1679 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) branch1583
    branch1115) (Tr.node (0) branch1303 branch842)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch1491 branch938) (Tr.node
    (0) branch1207 branch1678))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) branch1492 branch1020) (Tr.node
    (0) branch1304 branch843)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch1398 branch11) (Tr.node
    (0) branch1116 branch1584))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1680 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-296330235382819111686640528784913532466663589861297156560) .nil .nil)
    (Tr.node (0) (Tr.node (185782791879527828822450799780027643984629815822034951856) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1681 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-231084570855309314154772813238905386364289327551466856976) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1682 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) branch1586
    branch1022) (Tr.node (0) branch1306 branch845)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch1400 branch940) (Tr.node
    (0) branch1209 branch1680))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) branch1494 branch1023) (Tr.node
    (0) branch1210 branch1681)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch1401 branch11) (Tr.node
    (0) branch1118 branch1587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1683 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-266615463943642433639348010459981359723048363140438771620) .nil .nil)
    (Tr.node (0) (Tr.node (185411728799066896538707191103558715790819408437449619840) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1684 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) branch1589 branch1120) (Tr.node (0) branch1308 branch847)) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) branch1403 branch942) (Tr.node
    (0) branch1212 branch1683))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) branch1496 branch11) (Tr.node
    (0) branch11 branch11)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch1404 branch943) (Tr.node
    (0) branch1121 branch1590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1685 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-852103456149553656688991786967786807377857137400475954202) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1686 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (187585912446003617515290691005483832997823880672713355140) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1687 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) branch1498
    branch11) (Tr.node (0) branch1310 branch849)) (Tr.node (0) (Tr.node (0) branch1406 branch945)
    (Tr.node (0) branch1214 branch1685))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch1499 branch1026) (Tr.node
    (0) branch1215 branch1686)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch1311 branch850) (Tr.node
    (0) branch1123 branch1592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1688 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11
    branch11)) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch56)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch11))
    (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch56))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1689 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11
    branch11)) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch56)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch56))
    (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch56))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1690 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch1671 branch1673)
    (Tr.node (0) branch1675 branch1677)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch1679 branch1682)
    (Tr.node (0) branch1684 branch1687))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch1688
    branch1689) (Tr.node (0) branch1688 branch1689)) (Tr.node (0) (Tr.node (0) branch1688
    branch1689) (Tr.node (0) branch1688 branch1689))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1691 : Tr ℤ :=
  (Tr.node (0) (Tr.node (722719062906118444380261037129701096577944351234227208940131) .nil .nil)
    (Tr.node (0) (Tr.node (719582946708012044026937738407977703240824393256195752323951) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1692 : Tr ℤ :=
  (Tr.node (0) (Tr.node (723970370309730243987531424292720281949619165387475090813905) .nil .nil)
    (Tr.node (0) (Tr.node (721463926853199529324782798284741482849072949570688231010658) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch1693 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) branch1596 branch1128)
    (Tr.node (0) branch1316 branch855)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1031)
    (Tr.node (0) branch1219 branch1691))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1032)
    (Tr.node (0) branch1317 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch949) (Tr.node
    (0) branch1129 branch1692))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1694 : Tr ℤ :=
  (Tr.node (0) (Tr.node (719997082000018789648404256313599840164251686282551808510648) .nil .nil)
    (Tr.node (0) (Tr.node (720695569553746630653786797519282154951836298855126679887859) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1695 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch1598 branch1034)
    (Tr.node (0) branch1319 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch951) (Tr.node
    (0) branch1221 branch1694))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1035)
    (Tr.node (0) branch1222 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch952) (Tr.node
    (0) branch1131 branch1599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1696 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726582988941841614292990447101017298008003166627595244273865) .nil .nil)
    (Tr.node (0) (Tr.node (718792270714470995217293350889314806973115326725789901464944) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch1697 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) branch1601 branch1133)
    (Tr.node (0) branch1321 branch860)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch1415 branch954) (Tr.node
    (0) branch1224 branch1696))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) branch1509 branch1037)
    (Tr.node (0) branch1322 branch769)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch1416 branch955) (Tr.node
    (0) branch1134 branch1602))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1698 : Tr ℤ :=
  (Tr.node (0) (Tr.node (718660941160327972051928049796055124080567320538665709732786) .nil .nil)
    (Tr.node (0) (Tr.node (721249088445504632857731428846204239782680848774277850648667) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1699 : Tr ℤ :=
  (Tr.node (0) (Tr.node (721877792474918353501374019525189960078378085423513540135601) .nil .nil)
    (Tr.node (0) (Tr.node (720751961848863465183736972563684939830130642701436969140103) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1700 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) branch1511 branch1039)
    (Tr.node (0) branch1324 branch862)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) branch1418 branch957) (Tr.node
    (0) branch1226 branch1698))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) branch1512 branch1040)
    (Tr.node (0) branch1227 branch1699)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch1419 branch863) (Tr.node
    (0) branch1136 branch1604))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1701 : Tr ℤ :=
  (Tr.node (0) (Tr.node (723684382837222680801399916885135336932594205924214592337105) .nil .nil)
    (Tr.node (0) (Tr.node (720521279705575584744723037033570485247480857871092571178955) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch1702 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) branch1606 branch1138)
    (Tr.node (0) branch1326 branch865)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch1514 branch959) (Tr.node
    (0) branch1229 branch1701))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) branch1515 branch1042)
    (Tr.node (0) branch1327 branch866)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch1421 branch960) (Tr.node
    (0) branch1139 branch1607))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1703 : Tr ℤ :=
  (Tr.node (0) (Tr.node (721974719228194250413165596992901979501169249006566145428211) .nil .nil)
    (Tr.node (0) (Tr.node (721279549791030255135875910116021031233051511273583513518407) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1704 : Tr ℤ :=
  (Tr.node (0) (Tr.node (725059677187339494699164639203418631483822669816098592049956) .nil .nil)
    (Tr.node (0) (Tr.node (719693733099447429197885260131032863905738020839176127104996) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1705 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) branch1609 branch1044)
    (Tr.node (0) branch1329 branch868)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) branch1423 branch962) (Tr.node
    (0) branch1231 branch1703))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) branch1517 branch1045)
    (Tr.node (0) branch1232 branch1704)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch1424 branch869) (Tr.node
    (0) branch1141 branch1610))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1706 : Tr ℤ :=
  (Tr.node (0) (Tr.node (723289185397285111627576296203495730690649634360692508529063) .nil .nil)
    (Tr.node (0) (Tr.node (719731471979368646479337568757654357956107455276311588528176) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch1707 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) branch1612 branch1143)
    (Tr.node (0) branch1331 branch871)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch1426 branch964) (Tr.node
    (0) branch1234 branch1706))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) branch1519 branch1047)
    (Tr.node (0) branch1235 branch779)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch1427 branch965) (Tr.node
    (0) branch1144 branch1613))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1708 : Tr ℤ :=
  (Tr.node (0) (Tr.node (721000268364421258016559043666874094008192218923798012993746) .nil .nil)
    (Tr.node (0) (Tr.node (722372646384910554419550804205876911830579435803072383999726) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1709 : Tr ℤ :=
  (Tr.node (0) (Tr.node (723922812379764111797554752001287290532650416666936240265079) .nil .nil)
    (Tr.node (0) (Tr.node (719045729952821657943018587601932264504889442428946855616956) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1710 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) branch1521 branch1049)
    (Tr.node (0) branch1333 branch873)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch1429 branch967) (Tr.node
    (0) branch1237 branch1708))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch1522 branch1050)
    (Tr.node (0) branch1238 branch1709)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch1334 branch874) (Tr.node
    (0) branch1146 branch1615))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch1711 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch1598 branch1034)
    (Tr.node (0) branch1319 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch951) (Tr.node
    (0) branch1221 branch1694))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1035)
    (Tr.node (0) branch1222 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch952) (Tr.node
    (0) branch1131 branch1599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1712 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1032)
    (Tr.node (0) branch1317 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch949) (Tr.node
    (0) branch1129 branch1692))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1031)
    (Tr.node (0) branch1219 branch1691)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch1316 branch855) (Tr.node
    (0) branch1149 branch1619))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1713 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch1693 branch1695)
    (Tr.node (0) branch1697 branch1700)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1702 branch1705)
    (Tr.node (0) branch1707 branch1710))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1702 branch1705)
    (Tr.node (0) branch1707 branch1710)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch1697 branch1700)
    (Tr.node (0) branch1711 branch1712))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1714 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-217304110385550286018203890336292961895683411408263612881114) .nil
    .nil) (Tr.node (0) (Tr.node (1016244307150674886658768506816354983912723461612990483607752)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1715 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-551223286744536711183412279942874023042541721293922482869430) .nil
    .nil) (Tr.node (0) (Tr.node (6083311109449181459262374984155440571075207674700812423114) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch1716 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) branch1622 branch1152)
    (Tr.node (0) branch1339 branch880)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1055)
    (Tr.node (0) branch1244 branch1714))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1056)
    (Tr.node (0) branch1340 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch972) (Tr.node
    (0) branch1153 branch1715))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1717 : Tr ℤ :=
  (Tr.node (0) (Tr.node (536773787312464546471184421387069938557127533592882471164806) .nil .nil)
    (Tr.node (0) (Tr.node (418173474440443679319742281132651334190869234777868773389542) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1718 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch1624 branch1058)
    (Tr.node (0) branch1342 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch974) (Tr.node
    (0) branch1246 branch1717))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1059) (Tr.node
    (0) branch1247 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch975) (Tr.node
    (0) branch1155 branch1625))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1719 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1320453670428862183988363491672278850171745507898128449789184) .nil
    .nil) (Tr.node (0) (Tr.node (1442123353661255211240811557161796300730015525332762160621094)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch1720 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) branch1627 branch1157)
    (Tr.node (0) branch1344 branch885)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch1440 branch977) (Tr.node
    (0) branch1249 branch1719))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) branch1532 branch1061)
    (Tr.node (0) branch1345 branch792)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch1441 branch978) (Tr.node
    (0) branch1158 branch1628))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1721 : Tr ℤ :=
  (Tr.node (0) (Tr.node (902929525450470099165570945388352015063861719201303158797686) .nil .nil)
    (Tr.node (0) (Tr.node (121979944658861255653075558689702366788293703033381090618222) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1722 : Tr ℤ :=
  (Tr.node (0) (Tr.node (29913084040967494572505662319620147387512070374832071886792) .nil .nil)
    (Tr.node (0) (Tr.node (375718591594566741721749122032405692090335113411547091757884) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1723 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) branch1534 branch1063)
    (Tr.node (0) branch1347 branch887)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) branch1443 branch980)
    (Tr.node (0) branch1251 branch1721))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) branch1535 branch1064)
    (Tr.node (0) branch1252 branch1722)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch1444 branch888) (Tr.node
    (0) branch1160 branch1630))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1724 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-494350930612466138885062380145919943680191707434642647812584) .nil
    .nil) (Tr.node (0) (Tr.node (506729489473672276901351353119474354298263175724017845340918)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch1725 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) branch1632 branch1162)
    (Tr.node (0) branch1349 branch890)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch1537 branch982)
    (Tr.node (0) branch1254 branch1724))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) branch1538 branch1066)
    (Tr.node (0) branch1350 branch891)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch1446 branch983) (Tr.node
    (0) branch1163 branch1633))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1726 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-14986999348489006897229628138226936442872466407117528835194) .nil .nil)
    (Tr.node (0) (Tr.node (105744047493704581402067041877352523740730590903462781046532) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1727 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-902379136698426876380145903401380574407751156652588139019240) .nil
    .nil) (Tr.node (0) (Tr.node (956686175023970497954339247558395374581884515792749369031292)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1728 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) branch1635 branch1068)
    (Tr.node (0) branch1352 branch893)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) branch1448 branch985) (Tr.node
    (0) branch1256 branch1726))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) branch1540 branch1069)
    (Tr.node (0) branch1257 branch1727)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch1449 branch894)
    (Tr.node (0) branch1165 branch1636))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1729 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-388307267319371929676158787673675299360695876364654234009974) .nil
    .nil) (Tr.node (0) (Tr.node (935893871881421180998978126126778320897258236601572833539282)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch1730 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) branch1638 branch1167)
    (Tr.node (0) branch1354 branch896)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch1451 branch987) (Tr.node
    (0) branch1259 branch1729))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) branch1542 branch1071)
    (Tr.node (0) branch1260 branch802)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch1452 branch988)
    (Tr.node (0) branch1168 branch1639))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1731 : Tr ℤ :=
  (Tr.node (0) (Tr.node (259614544324816458892047630913135284967014663289919762033842) .nil .nil)
    (Tr.node (0) (Tr.node (-474629321165683093673012757296486490645856009256516118793862) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1732 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-565187708269148169616087488224703014805736321461173665791184) .nil
    .nil) (Tr.node (0) (Tr.node (1309027438729435302394705696111119094997271662463639188919772)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1733 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) branch1544 branch1073)
    (Tr.node (0) branch1356 branch898)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch1454 branch990) (Tr.node
    (0) branch1262 branch1731))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch1545 branch1074)
    (Tr.node (0) branch1263 branch1732)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch1357 branch899)
    (Tr.node (0) branch1170 branch1641))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch1734 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch1624 branch1058)
    (Tr.node (0) branch1342 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch974) (Tr.node
    (0) branch1246 branch1717))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1059) (Tr.node
    (0) branch1247 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch975) (Tr.node
    (0) branch1155 branch1625))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1735 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1056)
    (Tr.node (0) branch1340 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch972) (Tr.node
    (0) branch1153 branch1715))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1055)
    (Tr.node (0) branch1244 branch1714)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) branch1339 branch880) (Tr.node
    (0) branch1173 branch1645))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1736 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch1716 branch1718)
    (Tr.node (0) branch1720 branch1723)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1725 branch1728)
    (Tr.node (0) branch1730 branch1733))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1725 branch1728)
    (Tr.node (0) branch1730 branch1733)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch1720 branch1723)
    (Tr.node (0) branch1734 branch1735))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-9052579365079365079365079366`. -/
def branch1737 : Tr ℤ :=
  (Tr.node (-9052579365079365079365079366) (Tr.node (0) (Tr.node (-5859375000000000000000000000)
    (Tr.node (-2314814814814814814814814814) branch1550 .nil) (Tr.node (0) branch1079 .nil))
    (Tr.node (0) (Tr.node (-3906250000000000000000000000) branch1269 .nil) (Tr.node (0) branch631
    .nil))) (Tr.node (0) (Tr.node (6250000000000000000000000000) (Tr.node
    (-4464285714285714285714285714) branch733 .nil) .nil) (Tr.node (0) (Tr.node
    (4629629629629629629629629629) branch1176 .nil) (Tr.node (0) branch723 branch1648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1738 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1623376623376623376623376623) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1739 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7812500000000000000000000001) (Tr.node (5482456140350877192982456140)
    (Tr.node (-4166666666666666666666666666) .nil .nil) (Tr.node (0) branch995 .nil)) (Tr.node
    (0) (Tr.node (0) branch1271 .nil) (Tr.node (0) branch810 branch1738))) (Tr.node (0) (Tr.node
    (-5729166666666666666666666667) (Tr.node (0) branch1363 .nil) (Tr.node (0) branch810 .nil))
    (Tr.node (0) (Tr.node (4464285714285714285714285714) branch1081 .nil) (Tr.node (0) branch625
    branch1566))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1740 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1666666666666666666666666666) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1741 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11160714285714285714285714286) (Tr.node (-5608974358974358974358974360)
    (Tr.node (-2604166666666666666666666666) branch1462 .nil) (Tr.node (0) branch998 .nil))
    (Tr.node (0) (Tr.node (-4464285714285714285714285714) .nil .nil) (Tr.node (0) branch631
    branch1740))) (Tr.node (0) (Tr.node (-6365740740740740740740740741) (Tr.node
    (-5000000000000000000000000000) branch1284 .nil) (Tr.node (0) branch908 .nil)) (Tr.node (0)
    (Tr.node (0) branch830 .nil) (Tr.node (0) branch628 branch1555))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1742 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1748251748251748251748251748) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1743 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7638888888888888888888888890) (Tr.node (5952380952380952380952380952)
    (Tr.node (-3968253968253968253968253968) .nil .nil) (Tr.node (0) branch1085 .nil)) (Tr.node
    (0) (Tr.node (3472222222222222222222222222) branch1276 .nil) (Tr.node (0) .nil branch1742)))
    (Tr.node (0) (Tr.node (5208333333333333333333333333) (Tr.node (3378378378378378378378378378)
    .nil .nil) (Tr.node (0) branch910 .nil)) (Tr.node (0) (Tr.node (3906250000000000000000000000)
    branch1179 .nil) (Tr.node (0) branch727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1744 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1096491228070175438596491228) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1745 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-6899350649350649350649350653) (Tr.node (-5401234567901234567901234569)
    (Tr.node (3472222222222222222222222222) branch1464 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch1278 .nil) (Tr.node (0) branch723 branch1744))) (Tr.node (0) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) .nil .nil) (Tr.node (0) branch912 .nil)) (Tr.node (0) (Tr.node
    (-5357142857142857142857142857) branch1087 .nil) (Tr.node (0) branch631 branch1557))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1746 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1773049645390070921985815602) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-12296626984126984126984126987`. -/
def branch1747 : Tr ℤ :=
  (Tr.node (-12296626984126984126984126987) (Tr.node (8680555555555555555555555556) (Tr.node
    (5208333333333333333333333333) (Tr.node (0) branch1466 .nil) (Tr.node (0) branch830 .nil))
    (Tr.node (0) (Tr.node (-4166666666666666666666666667) branch1280 .nil) (Tr.node (0) branch816
    branch1746))) (Tr.node (0) (Tr.node (-6944444444444444444444444444) (Tr.node
    (-4716981132075471698113207547) branch1370 .nil) (Tr.node (0) branch914 .nil)) (Tr.node (0)
    (Tr.node (0) branch1182 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1748 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1302083333333333333333333333) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-7989417989417989417989417993`. -/
def branch1749 : Tr ℤ :=
  (Tr.node (-7989417989417989417989417993) (Tr.node (-7392473118279569892473118280) (Tr.node (0)
    (Tr.node (3472222222222222222222222222) branch1561 .nil) (Tr.node (0) branch1091 .nil))
    (Tr.node (0) (Tr.node (0) branch1282 .nil) (Tr.node (0) branch819 branch1748))) (Tr.node (0)
    (Tr.node (6510416666666666666666666667) (Tr.node (3968253968253968253968253968) .nil .nil)
    (Tr.node (0) branch917 .nil)) (Tr.node (0) (Tr.node (-4746835443037974683544303798)
    branch1087 .nil) (Tr.node (0) branch733 branch1657))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1750 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1792114695340501792114695340) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1751 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-5303030303030303030303030303) (Tr.node
    (3125000000000000000000000000) branch1282 .nil) (Tr.node (0) branch1002 .nil)) (Tr.node (0)
    (Tr.node (-4310344827586206896551724138) branch1284 .nil) (Tr.node (0) branch821
    branch1750))) (Tr.node (0) (Tr.node (6076388888888888888888888889) (Tr.node
    (3968253968253968253968253968) branch1374 .nil) .nil) (Tr.node (0) (Tr.node
    (5208333333333333333333333333) branch1093 .nil) (Tr.node (0) branch637 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1752 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1461988304093567251461988304) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `16604662698412698412698412700`. -/
def branch1753 : Tr ℤ :=
  (Tr.node (16604662698412698412698412700) (Tr.node (-8487654320987654320987654322) (Tr.node (0)
    (Tr.node (0) branch1564 .nil) (Tr.node (0) branch1004 .nil)) (Tr.node (0) (Tr.node
    (-4120879120879120879120879121) branch1087 .nil) (Tr.node (0) branch823 branch1752)))
    (Tr.node (0) (Tr.node (6944444444444444444444444445) (Tr.node (3472222222222222222222222222)
    branch1376 .nil) (Tr.node (0) branch920 .nil)) (Tr.node (0) (Tr.node
    (-5000000000000000000000000000) .nil .nil) (Tr.node (0) branch735 branch1660))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1754 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-9085213032581453634085213033) (Tr.node (-5718954248366013071895424837)
    (Tr.node (-4347826086956521739130434782) branch1472 .nil) (Tr.node (0) branch923 .nil))
    (Tr.node (0) (Tr.node (-3472222222222222222222222222) branch1187 .nil) (Tr.node (0) branch737
    .nil))) (Tr.node (0) (Tr.node (7378472222222222222222222222) (Tr.node
    (-5050505050505050505050505050) branch1378 .nil) .nil) (Tr.node (0) (Tr.node
    (4687500000000000000000000000) branch1096 .nil) (Tr.node (0) .nil branch1566))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1755 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1754385964912280701754385964) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1756 : Tr ℤ :=
  (Tr.node (0) (Tr.node (8854166666666666666666666667) (Tr.node (0) (Tr.node
    (2976190476190476190476190476) branch1568 .nil) (Tr.node (0) branch1098 .nil)) (Tr.node (0)
    (Tr.node (3289473684210526315789473684) .nil .nil) (Tr.node (0) branch826 branch1755)))
    (Tr.node (0) (Tr.node (-6481481481481481481481481483) (Tr.node (3906250000000000000000000000)
    branch1100 .nil) (Tr.node (0) branch923 .nil)) (Tr.node (0) (Tr.node (0) branch1189 .nil)
    (Tr.node (0) branch739 branch1662))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1757 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1562500000000000000000000000) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1758 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7227891156462585034013605443) (Tr.node (-5208333333333333333333333333)
    (Tr.node (-4273504273504273504273504273) branch1474 .nil) .nil) (Tr.node (0) .nil (Tr.node
    (0) .nil branch1757))) (Tr.node (0) (Tr.node (-6193693693693693693693693694) (Tr.node
    (3676470588235294117647058823) branch1381 .nil) (Tr.node (0) branch920 .nil)) (Tr.node (0)
    (Tr.node (-5434782608695652173913043478) branch1100 .nil) (Tr.node (0) branch642
    branch1570))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1759 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1157407407407407407407407407) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-13392857142857142857142857146`. -/
def branch1760 : Tr ℤ :=
  (Tr.node (-13392857142857142857142857146) (Tr.node (0) (Tr.node (-5116959064327485380116959064)
    (Tr.node (-4132231404958677685950413223) branch1476 .nil) .nil) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) branch1288 .nil) (Tr.node (0) branch828 branch1759))) (Tr.node
    (0) (Tr.node (0) (Tr.node (4166666666666666666666666666) branch1383 .nil) (Tr.node (0)
    branch926 .nil)) (Tr.node (0) (Tr.node (4166666666666666666666666667) branch1192 .nil)
    (Tr.node (0) branch644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1761 : Tr ℤ :=
  (Tr.node (0) (Tr.node (12111441798941798941798941800) (Tr.node (-5952380952380952380952380953)
    (Tr.node (0) branch1478 .nil) (Tr.node (0) branch1009 .nil)) (Tr.node (0) (Tr.node
    (3906250000000000000000000000) branch1194 .nil) (Tr.node (0) .nil branch1666))) (Tr.node (0)
    (Tr.node (7440476190476190476190476190) (Tr.node (-5154639175257731958762886597) branch1290
    .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0) (Tr.node (5681818181818181818181818181)
    branch923 .nil) (Tr.node (0) branch646 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `29876633986844372752124351390`. -/
def branch1762 : Tr ℤ :=
  (Tr.node (29876633986844372752124351390) (Tr.node (-28408077912225248197418514341) (Tr.node
    (-20014225084976857672353527747) (Tr.node (20088197925368978000556947928) branch1737
    branch1739) (Tr.node (0) branch1652 branch1741)) (Tr.node (0) (Tr.node
    (-17242443229285334548492443234) branch1743 branch1745) (Tr.node (0) branch1747 branch1656)))
    (Tr.node (0) (Tr.node (-21313134945981441965234463567) (Tr.node
    (-14637513697664073603923227987) branch1749 branch1751) (Tr.node (0) branch1753 branch1754))
    (Tr.node (0) (Tr.node (0) branch1756 branch1758) (Tr.node (0) branch1760 branch1761))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1763 : Tr ℤ :=
  (Tr.node (0) (Tr.node (418068944610486621019560876994051806620174857225634065520) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1764 : Tr ℤ :=
  (Tr.node (0) (Tr.node (475943373504687137992115002048108404438295444499462701350) .nil .nil)
    (Tr.node (0) (Tr.node (184110058720033525264353395207286466376952222138670012302) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch1765 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) branch1573 branch1105) (Tr.node
    (0) branch1293 branch1763)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch1481 branch11) (Tr.node
    (0) branch1197 branch1669))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) branch1482 branch1012) (Tr.node
    (0) branch1294 branch1764)) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) branch1387 branch929) (Tr.node
    (0) branch1106 branch1670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1766 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-278584577299042625060536692661933539984961371920655455370) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1767 : Tr ℤ :=
  (Tr.node (0) (Tr.node (463857310304304495708877311364564397559239185645958797226) .nil .nil)
    (Tr.node (0) (Tr.node (184003660185415578386509706809731869259167101978729450580) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1768 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) branch1575 branch11) (Tr.node
    (0) branch1296 branch1766)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch1389 branch11) (Tr.node
    (0) branch1199 branch1672))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) branch1484 branch1014) (Tr.node
    (0) branch1200 branch1767)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch1390 branch931) (Tr.node
    (0) branch1108 branch1576))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1769 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (-106023784621548208638249195107110197392119435578469738280) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1770 : Tr ℤ :=
  (Tr.node (0) (Tr.node (437054846599140709814159609739885632674797851714750927832) .nil .nil)
    (Tr.node (0) (Tr.node (-272114263785418973218788779241356616942294589222769447952) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch1771 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) branch1578 branch1110) (Tr.node
    (0) branch1298 branch1769)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch1392 branch933) (Tr.node
    (0) branch1202 branch1674))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) branch1486 branch11) (Tr.node
    (0) branch1299 branch1770)) (Tr.node (0) (Tr.node (0) branch1393 branch934) (Tr.node (0)
    branch1111 branch1579))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1772 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-287675981503621704003484617790402029434016907528334425800) .nil .nil)
    (Tr.node (0) (Tr.node (-114851949319048127811409514367775695524246163105638822668) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1773 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) branch1488 branch1017) (Tr.node
    (0) branch1301 branch1772)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch1395 branch936) (Tr.node
    (0) branch1204 branch56))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) branch1489
    branch1018) (Tr.node (0) branch1205 branch1676)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch1396 branch840) (Tr.node
    (0) branch1113 branch1581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1774 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-233140581620919912184211014224755672629955158633364048554) .nil .nil)
    (Tr.node (0) (Tr.node (165346471959382693444990101686837969845064697144749200624) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1775 : Tr ℤ :=
  (Tr.node (0) (Tr.node (457126864811265768583248172694628494169485863144269675600) .nil .nil)
    (Tr.node (0) (Tr.node (-120840126119508451131599316062938958234924730457345739880) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch1776 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) branch1583
    branch1115) (Tr.node (0) branch1303 branch1774)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch1491 branch938) (Tr.node
    (0) branch1207 branch1678))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) branch1492 branch1020) (Tr.node
    (0) branch1304 branch1775)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch1398 branch11) (Tr.node
    (0) branch1116 branch1584))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1777 : Tr ℤ :=
  (Tr.node (0) (Tr.node (463198702105629069661249893885030979935741644402316960372) .nil .nil)
    (Tr.node (0) (Tr.node (175348744681513342014932943567725048761435777689991660032) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1778 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) branch1586
    branch1022) (Tr.node (0) branch1306 branch1777)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch1400 branch940) (Tr.node
    (0) branch1209 branch1680))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) branch1494 branch1023) (Tr.node
    (0) branch1210 branch1681)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch1401 branch11) (Tr.node
    (0) branch1118 branch1587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1779 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-256395323907786269944194877958734010098140396444688122840) .nil .nil)
    (Tr.node (0) (Tr.node (-112551538128684450429100546499367937015189348934762452632) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1780 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (194114931772051742635415296353125000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1781 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) branch1589 branch1120) (Tr.node (0) branch1308 branch1779)) (Tr.node (0)
    (Tr.node (-2295591808169901093544801169377044081918300989064551988306) branch1403 branch942)
    (Tr.node (0) branch1212 branch1683))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) branch1496 branch11) (Tr.node
    (0) branch11 branch1780)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch1404 branch943) (Tr.node
    (0) branch1121 branch1590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1782 : Tr ℤ :=
  (Tr.node (0) (Tr.node (491178333374084011661490582647416303214396261681019195960) .nil .nil)
    (Tr.node (0) (Tr.node (-273507727568980590523585088112058613229052165469031382284) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1783 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) branch1498
    branch11) (Tr.node (0) branch1310 branch1782)) (Tr.node (0) (Tr.node (0) branch1406
    branch945) (Tr.node (0) branch1214 branch1685))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch1499 branch1026) (Tr.node
    (0) branch1215 branch1686)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch1311 branch850) (Tr.node
    (0) branch1123 branch1592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1784 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11
    branch56)) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch56)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch56))
    (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch56))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1785 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch1765 branch1768)
    (Tr.node (0) branch1771 branch1773)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch1776 branch1778)
    (Tr.node (0) branch1781 branch1783))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch1784
    branch1784) (Tr.node (0) branch1784 branch1784)) (Tr.node (0) (Tr.node (0) branch1784
    branch1784) (Tr.node (0) branch1784 branch1784))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1786 : Tr ℤ :=
  (Tr.node (0) (Tr.node (723526680962933938820409553081541518835488309364367929281125) .nil .nil)
    (Tr.node (0) (Tr.node (719420502424255479631196865417220050035452270097241167960342) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1787 : Tr ℤ :=
  (Tr.node (0) (Tr.node (718215358968144410147524105650949153501531538367039662994520) .nil .nil)
    (Tr.node (0) (Tr.node (719755683622409046830646126012674516330333574570793934148681) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch1788 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) branch1596 branch1128)
    (Tr.node (0) branch1316 branch1786)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1031)
    (Tr.node (0) branch1219 branch1691))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1032)
    (Tr.node (0) branch1317 branch1787)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch949) (Tr.node
    (0) branch1129 branch1692))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1789 : Tr ℤ :=
  (Tr.node (0) (Tr.node (721140078878119737782069107490535711096234181980655908968438) .nil .nil)
    (Tr.node (0) (Tr.node (717945112217699518123278448572745908902900867312779518587540) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1790 : Tr ℤ :=
  (Tr.node (0) (Tr.node (723660878943046525894061708417855894193961280159765723736033) .nil .nil)
    (Tr.node (0) (Tr.node (719889271823345766928395373867068305043378870115940479617061) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1791 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch1598 branch1034)
    (Tr.node (0) branch1319 branch1789)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch951) (Tr.node
    (0) branch1221 branch1694))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1035)
    (Tr.node (0) branch1222 branch1790)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch952) (Tr.node
    (0) branch1131 branch1599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1792 : Tr ℤ :=
  (Tr.node (0) (Tr.node (721075971985556121478354571848366255384442172588102897919039) .nil .nil)
    (Tr.node (0) (Tr.node (721235319624351345796806767023408412821377685595447164146328) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1793 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720831807889914694409135557345275607667876962730626063374670) .nil .nil)
    (Tr.node (0) (Tr.node (717962694914570275844589402396315609909206131739109284314700) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch1794 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) branch1601 branch1133)
    (Tr.node (0) branch1321 branch1792)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch1415 branch954) (Tr.node
    (0) branch1224 branch1696))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) branch1509 branch1037)
    (Tr.node (0) branch1322 branch1793)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch1416 branch955) (Tr.node
    (0) branch1134 branch1602))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1795 : Tr ℤ :=
  (Tr.node (0) (Tr.node (719981595453578391479694011780156721487577819690221267403665) .nil .nil)
    (Tr.node (0) (Tr.node (719815998237002878770735050371385300208613832687563149747092) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1796 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) branch1511 branch1039)
    (Tr.node (0) branch1324 branch1795)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) branch1418 branch957) (Tr.node
    (0) branch1226 branch1698))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) branch1512 branch1040)
    (Tr.node (0) branch1227 branch1699)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch1419 branch863) (Tr.node
    (0) branch1136 branch1604))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1797 : Tr ℤ :=
  (Tr.node (0) (Tr.node (723997405536427315130839130550229827787521996609280259422535) .nil .nil)
    (Tr.node (0) (Tr.node (720316369027237684491932720746221619334766170890915977981192) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1798 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720089324685558276042382982824208959480460272340694272315527) .nil .nil)
    (Tr.node (0) (Tr.node (719637186924896009763296223187972599137685749198957145038015) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch1799 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) branch1606 branch1138)
    (Tr.node (0) branch1326 branch1797)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch1514 branch959) (Tr.node
    (0) branch1229 branch1701))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) branch1515 branch1042)
    (Tr.node (0) branch1327 branch1798)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch1421 branch960) (Tr.node
    (0) branch1139 branch1607))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1800 : Tr ℤ :=
  (Tr.node (0) (Tr.node (718203229371817494233496203668728191260013355571226082108696) .nil .nil)
    (Tr.node (0) (Tr.node (719300932323519623943384268678563148761807392885971758446447) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1801 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) branch1609 branch1044)
    (Tr.node (0) branch1329 branch1800)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) branch1423 branch962) (Tr.node
    (0) branch1231 branch1703))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) branch1517 branch1045)
    (Tr.node (0) branch1232 branch1704)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch1424 branch869) (Tr.node
    (0) branch1141 branch1610))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1802 : Tr ℤ :=
  (Tr.node (0) (Tr.node (724078571733125689531294241686059405201152016025105789535693) .nil .nil)
    (Tr.node (0) (Tr.node (719590029923859058628912616919040917064303955643985353674451) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1803 : Tr ℤ :=
  (Tr.node (0) (Tr.node (721116211033795283309485790508593297993865080063565627535936) .nil .nil)
    (Tr.node (0) (Tr.node (719652449884094368970205257388274730224210696517387134228272) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch1804 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) branch1612 branch1143)
    (Tr.node (0) branch1331 branch1802)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch1426 branch964) (Tr.node
    (0) branch1234 branch1706))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) branch1519 branch1047)
    (Tr.node (0) branch1235 branch1803)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch1427 branch965) (Tr.node
    (0) branch1144 branch1613))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1805 : Tr ℤ :=
  (Tr.node (0) (Tr.node (717011942444854000154381535485895006253168188389280546454873) .nil .nil)
    (Tr.node (0) (Tr.node (718154651252041287466930118855557694021367208513190991056439) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1806 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) branch1521 branch1049)
    (Tr.node (0) branch1333 branch1805)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch1429 branch967) (Tr.node
    (0) branch1237 branch1708))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch1522 branch1050)
    (Tr.node (0) branch1238 branch1709)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch1334 branch874) (Tr.node
    (0) branch1146 branch1615))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch1807 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch1598 branch1034)
    (Tr.node (0) branch1319 branch1789)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch951) (Tr.node
    (0) branch1221 branch1694))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1035)
    (Tr.node (0) branch1222 branch1790)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch952) (Tr.node
    (0) branch1131 branch1599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1808 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1032)
    (Tr.node (0) branch1317 branch1787)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch949) (Tr.node
    (0) branch1129 branch1692))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1031)
    (Tr.node (0) branch1219 branch1691)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch1316 branch855) (Tr.node
    (0) branch1149 branch1619))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1809 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch1788 branch1791)
    (Tr.node (0) branch1794 branch1796)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1799 branch1801)
    (Tr.node (0) branch1804 branch1806))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1799 branch1801)
    (Tr.node (0) branch1804 branch1806)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch1794 branch1796)
    (Tr.node (0) branch1807 branch1808))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1810 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-515980839761326544651786876890920732585224519105744721423994) .nil
    .nil) (Tr.node (0) (Tr.node (1107655618422656929169144712894432139778382963609207608656180)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1811 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1142368311323597344483750727561389721028207504472782002301756) .nil
    .nil) (Tr.node (0) (Tr.node (918789174986659650670905652351711246616028708247774301166144)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch1812 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) branch1622 branch1152)
    (Tr.node (0) branch1339 branch1810)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1055)
    (Tr.node (0) branch1244 branch1714))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1056)
    (Tr.node (0) branch1340 branch1811)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch972) (Tr.node
    (0) branch1153 branch1715))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1813 : Tr ℤ :=
  (Tr.node (0) (Tr.node (233881800052903760990254023413835226068014837737347318379912) .nil .nil)
    (Tr.node (0) (Tr.node (1941392223347635727126600880526196845971949144290636117939824) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1814 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-489733654632001078874781321660373073898641208034391986411998) .nil
    .nil) (Tr.node (0) (Tr.node (848944338155986408443266579002867307741776564295591134883364)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1815 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch1624 branch1058)
    (Tr.node (0) branch1342 branch1813)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch974) (Tr.node
    (0) branch1246 branch1717))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1059) (Tr.node
    (0) branch1247 branch1814)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch975) (Tr.node
    (0) branch1155 branch1625))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1816 : Tr ℤ :=
  (Tr.node (0) (Tr.node (259952456920454800158783019088261163492333464480445560074732) .nil .nil)
    (Tr.node (0) (Tr.node (65973629561761206553199381890497124844492081549822174045312) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1817 : Tr ℤ :=
  (Tr.node (0) (Tr.node (351069254435914049948986013222607405000377303085966269235014) .nil .nil)
    (Tr.node (0) (Tr.node (1917720878647881164039200512313025957569310016239797836915302) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch1818 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) branch1627 branch1157)
    (Tr.node (0) branch1344 branch1816)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch1440 branch977) (Tr.node
    (0) branch1249 branch1719))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) branch1532 branch1061)
    (Tr.node (0) branch1345 branch1817)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch1441 branch978) (Tr.node
    (0) branch1158 branch1628))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1819 : Tr ℤ :=
  (Tr.node (0) (Tr.node (597726877248784255521304405564558054815272438300511215614620) .nil .nil)
    (Tr.node (0) (Tr.node (881629982229596749673409224083306278526310656391500033075568) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1820 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) branch1534 branch1063)
    (Tr.node (0) branch1347 branch1819)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) branch1443 branch980)
    (Tr.node (0) branch1251 branch1721))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) branch1535 branch1064)
    (Tr.node (0) branch1252 branch1722)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch1444 branch888) (Tr.node
    (0) branch1160 branch1630))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1821 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-666141978705713587678822089402491288283970750232778036533650) .nil
    .nil) (Tr.node (0) (Tr.node (592532321707889134246027898718529792672890007246191846667876)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1822 : Tr ℤ :=
  (Tr.node (0) (Tr.node (574556698947195978341510944063668509412801110455435378036786) .nil .nil)
    (Tr.node (0) (Tr.node (985028828896447371319501331360082957306163091104539414028462) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch1823 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) branch1632 branch1162)
    (Tr.node (0) branch1349 branch1821)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch1537 branch982)
    (Tr.node (0) branch1254 branch1724))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) branch1538 branch1066)
    (Tr.node (0) branch1350 branch1822)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch1446 branch983) (Tr.node
    (0) branch1163 branch1633))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1824 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1147241996512901504596427111995973895132691851070023471759842) .nil
    .nil) (Tr.node (0) (Tr.node (1172642223347635727126600880527821845971949144290636117939824)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1825 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) branch1635 branch1068)
    (Tr.node (0) branch1352 branch1824)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) branch1448 branch985) (Tr.node
    (0) branch1256 branch1726))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) branch1540 branch1069)
    (Tr.node (0) branch1257 branch1727)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch1449 branch894)
    (Tr.node (0) branch1165 branch1636))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1826 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-685866463563959136517212979785081028771267218175465299171168) .nil
    .nil) (Tr.node (0) (Tr.node (1005434048542857179420759091484337202133591883834515953487432)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1827 : Tr ℤ :=
  (Tr.node (0) (Tr.node (266032714415617968744266297390617997529930220537036585016630) .nil .nil)
    (Tr.node (0) (Tr.node (979906870562009479322400991775714182741776564295591134883364) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch1828 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) branch1638 branch1167)
    (Tr.node (0) branch1354 branch1826)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch1451 branch987) (Tr.node
    (0) branch1259 branch1729))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) branch1542 branch1071)
    (Tr.node (0) branch1260 branch1827)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch1452 branch988)
    (Tr.node (0) branch1168 branch1639))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1829 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1509410350927172392392234627902904631779029247689312546894020) .nil
    .nil) (Tr.node (0) (Tr.node (1816968334762972653715585667494248561946160066563025375913484)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1830 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) branch1544 branch1073)
    (Tr.node (0) branch1356 branch1829)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch1454 branch990) (Tr.node
    (0) branch1262 branch1731))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch1545 branch1074)
    (Tr.node (0) branch1263 branch1732)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch1357 branch899)
    (Tr.node (0) branch1170 branch1641))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch1831 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch1624 branch1058)
    (Tr.node (0) branch1342 branch1813)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch974) (Tr.node
    (0) branch1246 branch1717))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1059) (Tr.node
    (0) branch1247 branch1814)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch975) (Tr.node
    (0) branch1155 branch1625))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1832 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1056)
    (Tr.node (0) branch1340 branch1811)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch972) (Tr.node
    (0) branch1153 branch1715))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1055)
    (Tr.node (0) branch1244 branch1714)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) branch1339 branch880) (Tr.node
    (0) branch1173 branch1645))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1833 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch1812 branch1815)
    (Tr.node (0) branch1818 branch1820)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1823 branch1825)
    (Tr.node (0) branch1828 branch1830))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1823 branch1825)
    (Tr.node (0) branch1828 branch1830)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch1818 branch1820)
    (Tr.node (0) branch1831 branch1832))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-7490079365079365079365079366`. -/
def branch1834 : Tr ℤ :=
  (Tr.node (-7490079365079365079365079366) (Tr.node (0) (Tr.node (-5859375000000000000000000000)
    (Tr.node (-2314814814814814814814814814) branch1550 .nil) (Tr.node (0) branch1079 .nil))
    (Tr.node (0) (Tr.node (-3906250000000000000000000000) branch1269 .nil) (Tr.node (0) branch631
    .nil))) (Tr.node (0) (Tr.node (6250000000000000000000000000) (Tr.node
    (-4464285714285714285714285714) branch733 .nil) .nil) (Tr.node (0) (Tr.node
    (4629629629629629629629629629) branch1176 .nil) (Tr.node (0) branch723 branch1648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1835 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1262626262626262626262626262) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1836 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7812500000000000000000000001) (Tr.node (5482456140350877192982456140)
    (Tr.node (-4166666666666666666666666666) .nil .nil) (Tr.node (0) branch995 .nil)) (Tr.node
    (0) (Tr.node (0) branch1271 .nil) (Tr.node (0) branch810 branch1738))) (Tr.node (0) (Tr.node
    (-5729166666666666666666666667) (Tr.node (0) branch1363 .nil) (Tr.node (0) branch810
    branch1835)) (Tr.node (0) (Tr.node (4464285714285714285714285714) branch1081 .nil) (Tr.node
    (0) branch625 branch1566))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1837 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1666666666666666666666666666) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-11288855820105820105820105822`. -/
def branch1838 : Tr ℤ :=
  (Tr.node (-11288855820105820105820105822) (Tr.node (8680555555555555555555555555) (Tr.node
    (4050925925925925925925925926) (Tr.node (3571428571428571428571428571) branch1553 .nil) .nil)
    (Tr.node (0) (Tr.node (4032258064516129032258064516) branch1273 .nil) (Tr.node (0) branch812
    .nil))) (Tr.node (0) (Tr.node (6944444444444444444444444445) (Tr.node
    (3787878787878787878787878787) branch1365 .nil) (Tr.node (0) .nil branch1837)) (Tr.node (0)
    (Tr.node (-4934210526315789473684210526) branch914 .nil) (Tr.node (0) .nil branch1651))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1839 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11160714285714285714285714286) (Tr.node (-5608974358974358974358974360)
    (Tr.node (-2604166666666666666666666666) branch1462 .nil) (Tr.node (0) branch998 .nil))
    (Tr.node (0) (Tr.node (-4464285714285714285714285714) .nil .nil) (Tr.node (0) branch631
    branch1740))) (Tr.node (0) (Tr.node (-6365740740740740740740740741) (Tr.node
    (-3750000000000000000000000000) branch1284 .nil) (Tr.node (0) branch908 branch1651)) (Tr.node
    (0) (Tr.node (0) branch830 .nil) (Tr.node (0) branch628 branch1555))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1840 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1700680272108843537414965986) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1841 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-6899350649350649350649350653) (Tr.node (-5401234567901234567901234569)
    (Tr.node (3472222222222222222222222222) branch1464 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch1278 .nil) (Tr.node (0) branch723 branch1744))) (Tr.node (0) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) .nil .nil) (Tr.node (0) branch912 branch1840)) (Tr.node (0)
    (Tr.node (-5357142857142857142857142857) branch1087 .nil) (Tr.node (0) branch631
    branch1557))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-10734126984126984126984126987`. -/
def branch1842 : Tr ℤ :=
  (Tr.node (-10734126984126984126984126987) (Tr.node (8680555555555555555555555556) (Tr.node
    (5208333333333333333333333333) (Tr.node (0) branch1466 .nil) (Tr.node (0) branch830 .nil))
    (Tr.node (0) (Tr.node (-4166666666666666666666666667) branch1280 .nil) (Tr.node (0) branch816
    branch1746))) (Tr.node (0) (Tr.node (-5456349206349206349206349206) (Tr.node
    (-4716981132075471698113207547) branch1370 .nil) (Tr.node (0) branch914 branch1759)) (Tr.node
    (0) (Tr.node (0) branch1182 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1843 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1288659793814432989690721649) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1844 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11243386243386243386243386244) (Tr.node (0) (Tr.node
    (-4385964912280701754385964912) branch1383 .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0)
    (Tr.node (-4573170731707317073170731707) branch1184 .nil) (Tr.node (0) branch731
    branch1655))) (Tr.node (0) (Tr.node (-6740196078431372549019607845) (Tr.node
    (-2976190476190476190476190476) branch1176 .nil) (Tr.node (0) branch631 branch1843)) (Tr.node
    (0) (Tr.node (-5681818181818181818181818182) .nil .nil) (Tr.node (0) branch634 branch1559))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1845 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-5303030303030303030303030303) (Tr.node
    (3125000000000000000000000000) branch1282 .nil) (Tr.node (0) branch1002 .nil)) (Tr.node (0)
    (Tr.node (-4310344827586206896551724138) branch1284 .nil) (Tr.node (0) branch821
    branch1750))) (Tr.node (0) (Tr.node (6076388888888888888888888889) (Tr.node
    (3968253968253968253968253968) branch1374 .nil) (Tr.node (0) .nil branch1757)) (Tr.node (0)
    (Tr.node (5208333333333333333333333333) branch1093 .nil) (Tr.node (0) branch637 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1846 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1250000000000000000000000000) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `16604662698412698412698412700`. -/
def branch1847 : Tr ℤ :=
  (Tr.node (16604662698412698412698412700) (Tr.node (-6944444444444444444444444446) (Tr.node (0)
    (Tr.node (0) branch1564 .nil) (Tr.node (0) branch1004 .nil)) (Tr.node (0) (Tr.node
    (-4120879120879120879120879121) branch1087 .nil) (Tr.node (0) branch823 branch1752)))
    (Tr.node (0) (Tr.node (5787037037037037037037037038) (Tr.node (3472222222222222222222222222)
    branch1376 .nil) (Tr.node (0) branch920 branch1846)) (Tr.node (0) (Tr.node
    (-5000000000000000000000000000) .nil .nil) (Tr.node (0) branch735 branch1660))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1848 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1488095238095238095238095238) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1849 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-9085213032581453634085213033) (Tr.node (-5718954248366013071895424837)
    (Tr.node (-4347826086956521739130434782) branch1472 .nil) (Tr.node (0) branch923 .nil))
    (Tr.node (0) (Tr.node (-3472222222222222222222222222) branch1187 .nil) (Tr.node (0) branch737
    .nil))) (Tr.node (0) (Tr.node (7378472222222222222222222222) (Tr.node
    (-3787878787878787878787878788) branch1378 .nil) (Tr.node (0) .nil branch1848)) (Tr.node (0)
    (Tr.node (4687500000000000000000000000) branch1096 .nil) (Tr.node (0) .nil branch1566))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1850 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1683501683501683501683501683) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-14550264550264550264550264553`. -/
def branch1851 : Tr ℤ :=
  (Tr.node (-14550264550264550264550264553) (Tr.node (0) (Tr.node (-5116959064327485380116959064)
    (Tr.node (-4132231404958677685950413223) branch1476 .nil) .nil) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) branch1288 .nil) (Tr.node (0) branch828 branch1759))) (Tr.node
    (0) (Tr.node (0) (Tr.node (4166666666666666666666666666) branch1383 .nil) (Tr.node (0)
    branch926 branch1850)) (Tr.node (0) (Tr.node (4166666666666666666666666667) branch1192 .nil)
    (Tr.node (0) branch644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1852 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1730103806228373702422145328) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1853 : Tr ℤ :=
  (Tr.node (0) (Tr.node (12111441798941798941798941800) (Tr.node (-5952380952380952380952380953)
    (Tr.node (0) branch1478 .nil) (Tr.node (0) branch1009 .nil)) (Tr.node (0) (Tr.node
    (3906250000000000000000000000) branch1194 .nil) (Tr.node (0) .nil branch1666))) (Tr.node (0)
    (Tr.node (7440476190476190476190476190) (Tr.node (-3865979381443298969072164948) branch1290
    .nil) (Tr.node (0) branch830 branch1852)) (Tr.node (0) (Tr.node
    (5681818181818181818181818181) branch923 .nil) (Tr.node (0) branch646 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `30333365322010541524264317345`. -/
def branch1854 : Tr ℤ :=
  (Tr.node (30333365322010541524264317345) (Tr.node (-24606791855784552581465166430) (Tr.node
    (-19683537254289026984522839916) (Tr.node (20088197925368978000556947928) branch1834
    branch1836) (Tr.node (0) branch1838 branch1839)) (Tr.node (0) (Tr.node
    (-15699233352742124671949233358) branch1743 branch1841) (Tr.node (0) branch1842 branch1844)))
    (Tr.node (0) (Tr.node (-22470542353388849372641870974) (Tr.node
    (-14637513697664073603923227987) branch1749 branch1845) (Tr.node (0) branch1847 branch1849))
    (Tr.node (0) (Tr.node (0) branch1756 branch1758) (Tr.node (0) branch1851 branch1853))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1855 : Tr ℤ :=
  (Tr.node (0) (Tr.node (439458926146316451017199574009304441855501981950478236890) .nil .nil)
    (Tr.node (0) (Tr.node (162874338348171470168024152901537560502539274028983252444) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch1856 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) branch1573 branch1105) (Tr.node
    (0) branch1293 branch1763)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch1481 branch11) (Tr.node
    (0) branch1197 branch1669))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) branch1482 branch1012) (Tr.node
    (0) branch1294 branch1764)) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) branch1387 branch1855) (Tr.node
    (0) branch1106 branch1670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1857 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (-106666773295590693969769946660666624015097055745425354652) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1858 : Tr ℤ :=
  (Tr.node (0) (Tr.node (417463247273073543781854909730048124508980102353442792480) .nil .nil)
    (Tr.node (0) (Tr.node (174856119638267466062071359521783979220663185279484214760) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1859 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) branch1575 branch11) (Tr.node
    (0) branch1296 branch1766)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch1389 branch1857) (Tr.node
    (0) branch1199 branch1672))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) branch1484 branch1014) (Tr.node
    (0) branch1200 branch1767)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch1390 branch1858) (Tr.node
    (0) branch1108 branch1576))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1860 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-281156401803856996001147653833731111301609449636488787560) .nil .nil)
    (Tr.node (0) (Tr.node (-110430255404996190514198070807713514079374217134039380900) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch1861 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) branch1578 branch1110) (Tr.node
    (0) branch1298 branch1769)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch1392 branch933) (Tr.node
    (0) branch1202 branch1674))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) branch1486 branch11) (Tr.node
    (0) branch1299 branch1770)) (Tr.node (0) (Tr.node (0) branch1393 branch1860) (Tr.node (0)
    branch1111 branch1579))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1862 : Tr ℤ :=
  (Tr.node (0) (Tr.node (397401114553176020054283326926320714633509015418280253040) .nil .nil)
    (Tr.node (0) (Tr.node (-253919288797167242058471564885157447380434167832455046166) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1863 : Tr ℤ :=
  (Tr.node (0) (Tr.node (419217166244819366463417431943730304562561688501354230134) .nil .nil)
    (Tr.node (0) (Tr.node (159044451721904585582174244785560110894831917058215886000) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1864 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) branch1488 branch1017) (Tr.node
    (0) branch1301 branch1772)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch1395 branch1862) (Tr.node
    (0) branch1204 branch56))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) branch1489
    branch1018) (Tr.node (0) branch1205 branch1676)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch1396 branch1863) (Tr.node
    (0) branch1113 branch1581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1865 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (162859441144269955250338978725000000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch1866 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) branch1583
    branch1115) (Tr.node (0) branch1303 branch1774)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch1491 branch938) (Tr.node
    (0) branch1207 branch1678))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) branch1492 branch1020) (Tr.node
    (0) branch1304 branch1775)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch1398 branch1865) (Tr.node
    (0) branch1116 branch1584))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1867 : Tr ℤ :=
  (Tr.node (0) (Tr.node (431981094919960089636227326597746173033823550386459137696) .nil .nil)
    (Tr.node (0) (Tr.node (154017059611154401930990376102500000000000000000000000000) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1868 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (167838867570987304036282440173782121999266336351201733352) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1869 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) branch1586
    branch1022) (Tr.node (0) branch1306 branch1777)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch1400 branch1867) (Tr.node
    (0) branch1209 branch1680))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) branch1494 branch1023) (Tr.node
    (0) branch1210 branch1681)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch1401 branch1868) (Tr.node
    (0) branch1118 branch1587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1870 : Tr ℤ :=
  (Tr.node (0) (Tr.node (438824883038376370619422788377244163275508982454761099480) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1871 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) branch1589 branch1120) (Tr.node (0) branch1308 branch1779)) (Tr.node (0)
    (Tr.node (-2295591808169901093544801169377044081918300989064551988306) branch1403 branch942)
    (Tr.node (0) branch1212 branch1683))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) branch1496 branch11) (Tr.node
    (0) branch11 branch1780)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch1404 branch1870) (Tr.node
    (0) branch1121 branch1590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1872 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-272845531945716211502598533450690719114509988620226357100) .nil .nil)
    (Tr.node (0) (Tr.node (-113100811715778784848558562595925587738327551744759177966) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1873 : Tr ℤ :=
  (Tr.node (0) (Tr.node (413113364771521158353697465419398910415239367074313306936) .nil .nil)
    (Tr.node (0) (Tr.node (-103379356355862881495239970164606644503365885588637611840) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1874 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) branch1498
    branch11) (Tr.node (0) branch1310 branch1782)) (Tr.node (0) (Tr.node (0) branch1406
    branch1872) (Tr.node (0) branch1214 branch1685))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch1499 branch1026) (Tr.node
    (0) branch1215 branch1686)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch1311 branch1873) (Tr.node
    (0) branch1123 branch1592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1875 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11
    branch56)) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch56)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch56))
    (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11 branch56))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1876 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11
    branch56)) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11 branch56)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch56))
    (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11 branch56))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1877 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch1856 branch1859)
    (Tr.node (0) branch1861 branch1864)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch1866 branch1869)
    (Tr.node (0) branch1871 branch1874))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch1875
    branch1876) (Tr.node (0) branch1875 branch1876)) (Tr.node (0) (Tr.node (0) branch1875
    branch1876) (Tr.node (0) branch1876 branch1876))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1878 : Tr ℤ :=
  (Tr.node (0) (Tr.node (717673112951946214028943073779406066216627247455250238595505) .nil .nil)
    (Tr.node (0) (Tr.node (719485530787026986197438516730754310859084464089890492323692) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch1879 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) branch1596 branch1128)
    (Tr.node (0) branch1316 branch1786)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1031)
    (Tr.node (0) branch1219 branch1691))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1032)
    (Tr.node (0) branch1317 branch1787)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch1878)
    (Tr.node (0) branch1129 branch1692))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1880 : Tr ℤ :=
  (Tr.node (0) (Tr.node (718603256422163892772680025954586755072358032801170621389423) .nil .nil)
    (Tr.node (0) (Tr.node (720290012649343535825716455827309927387215658312493497191665) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1881 : Tr ℤ :=
  (Tr.node (0) (Tr.node (718452368719005418218360026637865436032858835743918466126268) .nil .nil)
    (Tr.node (0) (Tr.node (719916652641164968048556649524401671428058953385217051097200) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1882 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch1598 branch1034)
    (Tr.node (0) branch1319 branch1789)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch1880)
    (Tr.node (0) branch1221 branch1694))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1035)
    (Tr.node (0) branch1222 branch1790)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch1881)
    (Tr.node (0) branch1131 branch1599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1883 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720666946777754375429462496035725402391683046884232815754440) .nil .nil)
    (Tr.node (0) (Tr.node (720047371226749603622092409728676651288113367743864458322424) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch1884 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) branch1601 branch1133)
    (Tr.node (0) branch1321 branch1792)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch1415 branch954) (Tr.node
    (0) branch1224 branch1696))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) branch1509 branch1037)
    (Tr.node (0) branch1322 branch1793)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch1416 branch1883)
    (Tr.node (0) branch1134 branch1602))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1885 : Tr ℤ :=
  (Tr.node (0) (Tr.node (718876873361213839595676188548079306270192679526759375685796) .nil .nil)
    (Tr.node (0) (Tr.node (719552664177029050596019899245368479354754159813951067019379) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1886 : Tr ℤ :=
  (Tr.node (0) (Tr.node (721665556221163414735891944930872926668946010191646429065222) .nil .nil)
    (Tr.node (0) (Tr.node (720154095687349612148889213615002387793637036773797807480583) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1887 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) branch1511 branch1039)
    (Tr.node (0) branch1324 branch1795)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) branch1418 branch1885)
    (Tr.node (0) branch1226 branch1698))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) branch1512 branch1040)
    (Tr.node (0) branch1227 branch1699)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch1419 branch1886)
    (Tr.node (0) branch1136 branch1604))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1888 : Tr ℤ :=
  (Tr.node (0) (Tr.node (718752797694879992587894138495276092383101282061771375087141) .nil .nil)
    (Tr.node (0) (Tr.node (720329048798570026324802796676774677603902841428074984638213) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch1889 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) branch1606 branch1138)
    (Tr.node (0) branch1326 branch1797)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch1514 branch959) (Tr.node
    (0) branch1229 branch1701))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) branch1515 branch1042)
    (Tr.node (0) branch1327 branch1798)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch1421 branch1888)
    (Tr.node (0) branch1139 branch1607))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1890 : Tr ℤ :=
  (Tr.node (0) (Tr.node (718663995003310637184730560454104247783728295191841175325284) .nil .nil)
    (Tr.node (0) (Tr.node (718727230340836121511338980364955568969494528323163797337636) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1891 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720007435911676786225898571165131573841280626943758532458753) .nil .nil)
    (Tr.node (0) (Tr.node (719954057108136539396600492267776142233856579175374988048248) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1892 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) branch1609 branch1044)
    (Tr.node (0) branch1329 branch1800)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) branch1423 branch1890)
    (Tr.node (0) branch1231 branch1703))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) branch1517 branch1045)
    (Tr.node (0) branch1232 branch1704)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch1424 branch1891)
    (Tr.node (0) branch1141 branch1610))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1893 : Tr ℤ :=
  (Tr.node (0) (Tr.node (717926955143304455990418326469015326856458976575561147442303) .nil .nil)
    (Tr.node (0) (Tr.node (718454223969377768466780372705787601599467017940555567550003) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch1894 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) branch1612 branch1143)
    (Tr.node (0) branch1331 branch1802)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch1426 branch964) (Tr.node
    (0) branch1234 branch1706))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) branch1519 branch1047)
    (Tr.node (0) branch1235 branch1803)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch1427 branch1893)
    (Tr.node (0) branch1144 branch1613))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1895 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720367626470445601675007240824590390334307989692149300072232) .nil .nil)
    (Tr.node (0) (Tr.node (721058770616120650920178491051800881055494534514536964174393) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1896 : Tr ℤ :=
  (Tr.node (0) (Tr.node (721873314991492055162702562259025759668067495221247520491714) .nil .nil)
    (Tr.node (0) (Tr.node (721050225320932545692509251096968788278297257764512149066006) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1897 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) branch1521 branch1049)
    (Tr.node (0) branch1333 branch1805)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch1429 branch1895)
    (Tr.node (0) branch1237 branch1708))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch1522 branch1050)
    (Tr.node (0) branch1238 branch1709)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch1334 branch1896)
    (Tr.node (0) branch1146 branch1615))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch1898 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch1598 branch1034)
    (Tr.node (0) branch1319 branch1789)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch1880)
    (Tr.node (0) branch1221 branch1694))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1035)
    (Tr.node (0) branch1222 branch1790)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch1881)
    (Tr.node (0) branch1131 branch1599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1899 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1032)
    (Tr.node (0) branch1317 branch1787)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch1878)
    (Tr.node (0) branch1129 branch1692))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1031)
    (Tr.node (0) branch1219 branch1691)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch1316 branch1786)
    (Tr.node (0) branch1149 branch1619))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1900 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch1879 branch1882)
    (Tr.node (0) branch1884 branch1887)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1889 branch1892)
    (Tr.node (0) branch1894 branch1897))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1889 branch1892)
    (Tr.node (0) branch1894 branch1897)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch1884 branch1887)
    (Tr.node (0) branch1898 branch1899))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1901 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1394281661357039113705006078168699666721187436591803221172810) .nil
    .nil) (Tr.node (0) (Tr.node (1077148171589681961084035041985379132966090641014874570874092)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch1902 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) branch1622 branch1152)
    (Tr.node (0) branch1339 branch1810)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1055)
    (Tr.node (0) branch1244 branch1714))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1056)
    (Tr.node (0) branch1340 branch1811)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch1901)
    (Tr.node (0) branch1153 branch1715))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1903 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1085020763030638177340401019058834880682222507031110193451834) .nil
    .nil) (Tr.node (0) (Tr.node (597027681607878462615993164088288826220484962439635358077752)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1904 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1129251792474360571544937108411969751218271763308327118557976) .nil
    .nil) (Tr.node (0) (Tr.node (824193783651729698537207299863721204287554733563190621294250)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1905 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch1624 branch1058)
    (Tr.node (0) branch1342 branch1813)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch1903)
    (Tr.node (0) branch1246 branch1717))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1059) (Tr.node
    (0) branch1247 branch1814)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch1904)
    (Tr.node (0) branch1155 branch1625))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1906 : Tr ℤ :=
  (Tr.node (0) (Tr.node (395175627877053810214136337382620668094658157527562754264514) .nil .nil)
    (Tr.node (0) (Tr.node (744537116569974217708163506317079886778429634147839612992496) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch1907 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) branch1627 branch1157)
    (Tr.node (0) branch1344 branch1816)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch1440 branch977) (Tr.node
    (0) branch1249 branch1719))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) branch1532 branch1061)
    (Tr.node (0) branch1345 branch1817)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch1441 branch1906)
    (Tr.node (0) branch1158 branch1628))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1908 : Tr ℤ :=
  (Tr.node (0) (Tr.node (991595909652312821874608505678839936797867448824003870517286) .nil .nil)
    (Tr.node (0) (Tr.node (1040350284196640973373592394432042018435441826048125570641204) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1909 : Tr ℤ :=
  (Tr.node (0) (Tr.node (81855719887668967331986574130003018873096485397059030733368) .nil .nil)
    (Tr.node (0) (Tr.node (686164564884508333547899877737956054275093033217455288647486) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1910 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) branch1534 branch1063)
    (Tr.node (0) branch1347 branch1819)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) branch1443 branch1908)
    (Tr.node (0) branch1251 branch1721))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) branch1535 branch1064)
    (Tr.node (0) branch1252 branch1722)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch1444 branch1909)
    (Tr.node (0) branch1160 branch1630))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1911 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1032587272474223296456399398352240900952385843407222496474952) .nil
    .nil) (Tr.node (0) (Tr.node (578629026767745245811745593887342386778429634147839612992496)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch1912 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) branch1632 branch1162)
    (Tr.node (0) branch1349 branch1821)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch1537 branch982)
    (Tr.node (0) branch1254 branch1724))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) branch1538 branch1066)
    (Tr.node (0) branch1350 branch1822)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch1446 branch1911)
    (Tr.node (0) branch1163 branch1633))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1913 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1064187429697304844007067685724334880682222507031110193451834) .nil
    .nil) (Tr.node (0) (Tr.node (1533134284403819636928100966038549518435441826048125570641204)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1914 : Tr ℤ :=
  (Tr.node (0) (Tr.node (620744820470823233079833047995942687864346040960625427835616) .nil .nil)
    (Tr.node (0) (Tr.node (802386979407303602627646980476404724507538897901113378833814) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1915 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) branch1635 branch1068)
    (Tr.node (0) branch1352 branch1824)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) branch1448 branch1913)
    (Tr.node (0) branch1256 branch1726))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) branch1540 branch1069)
    (Tr.node (0) branch1257 branch1727)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch1449 branch1914)
    (Tr.node (0) branch1165 branch1636))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1916 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1302112858879977144537756463963655670253825429697884965582154) .nil
    .nil) (Tr.node (0) (Tr.node (1679714556647241453876329238752952054013836968690158496404196)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch1917 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) branch1638 branch1167)
    (Tr.node (0) branch1354 branch1826)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch1451 branch987) (Tr.node
    (0) branch1259 branch1729))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) branch1542 branch1071)
    (Tr.node (0) branch1260 branch1827)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch1452 branch1916)
    (Tr.node (0) branch1168 branch1639))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1918 : Tr ℤ :=
  (Tr.node (0) (Tr.node (486230605622745476981381783941582439062777302756819503515510) .nil .nil)
    (Tr.node (0) (Tr.node (144216952937138780499230269604763006494918879199516763407930) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1919 : Tr ℤ :=
  (Tr.node (0) (Tr.node (14749637071518109472157177136637960156856820835906499976720) .nil .nil)
    (Tr.node (0) (Tr.node (167305507039989811791898175679410173656825079593851510687860) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1920 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) branch1544 branch1073)
    (Tr.node (0) branch1356 branch1829)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch1454 branch1918)
    (Tr.node (0) branch1262 branch1731))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch1545 branch1074)
    (Tr.node (0) branch1263 branch1732)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch1357 branch1919)
    (Tr.node (0) branch1170 branch1641))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch1921 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch1624 branch1058)
    (Tr.node (0) branch1342 branch1813)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch1903)
    (Tr.node (0) branch1246 branch1717))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1059) (Tr.node
    (0) branch1247 branch1814)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch1904)
    (Tr.node (0) branch1155 branch1625))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1922 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1056)
    (Tr.node (0) branch1340 branch1811)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch1901)
    (Tr.node (0) branch1153 branch1715))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1055)
    (Tr.node (0) branch1244 branch1714)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) branch1339 branch1810)
    (Tr.node (0) branch1173 branch1645))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1923 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch1902 branch1905)
    (Tr.node (0) branch1907 branch1910)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1912 branch1915)
    (Tr.node (0) branch1917 branch1920))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1912 branch1915)
    (Tr.node (0) branch1917 branch1920)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch1907 branch1910)
    (Tr.node (0) branch1921 branch1922))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1924 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1644736842105263157894736842) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-7490079365079365079365079366`. -/
def branch1925 : Tr ℤ :=
  (Tr.node (-7490079365079365079365079366) (Tr.node (0) (Tr.node (-5859375000000000000000000000)
    (Tr.node (-2314814814814814814814814814) branch1550 .nil) (Tr.node (0) branch1079 .nil))
    (Tr.node (0) (Tr.node (-3906250000000000000000000000) branch1269 .nil) (Tr.node (0) branch631
    .nil))) (Tr.node (0) (Tr.node (6250000000000000000000000000) (Tr.node
    (-4464285714285714285714285714) branch733 .nil) (Tr.node (0) .nil branch1924)) (Tr.node (0)
    (Tr.node (4629629629629629629629629629) branch1176 .nil) (Tr.node (0) branch723
    branch1648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1926 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-6324404761904761904761904763) (Tr.node (5482456140350877192982456140)
    (Tr.node (-4166666666666666666666666666) .nil .nil) (Tr.node (0) branch995 branch1662))
    (Tr.node (0) (Tr.node (0) branch1271 .nil) (Tr.node (0) branch810 branch1738))) (Tr.node (0)
    (Tr.node (-5729166666666666666666666667) (Tr.node (0) branch1363 .nil) (Tr.node (0) branch810
    branch1835)) (Tr.node (0) (Tr.node (4464285714285714285714285714) branch1081 .nil) (Tr.node
    (0) branch625 branch1566))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-11288855820105820105820105822`. -/
def branch1927 : Tr ℤ :=
  (Tr.node (-11288855820105820105820105822) (Tr.node (8680555555555555555555555555) (Tr.node
    (4050925925925925925925925926) (Tr.node (3571428571428571428571428571) branch1553 .nil) .nil)
    (Tr.node (0) (Tr.node (4032258064516129032258064516) branch1273 .nil) (Tr.node (0) branch812
    .nil))) (Tr.node (0) (Tr.node (5902777777777777777777777779) (Tr.node
    (3787878787878787878787878787) branch1365 .nil) (Tr.node (0) .nil branch1837)) (Tr.node (0)
    (Tr.node (-4934210526315789473684210526) branch914 .nil) (Tr.node (0) .nil branch1651))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1928 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063492) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1929 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11160714285714285714285714286) (Tr.node (-5608974358974358974358974360)
    (Tr.node (-2604166666666666666666666666) branch1462 .nil) (Tr.node (0) branch998 branch1928))
    (Tr.node (0) (Tr.node (-4464285714285714285714285714) .nil .nil) (Tr.node (0) branch631
    branch1740))) (Tr.node (0) (Tr.node (-6365740740740740740740740741) (Tr.node
    (-3750000000000000000000000000) branch1284 .nil) (Tr.node (0) branch908 branch1651)) (Tr.node
    (0) (Tr.node (0) branch830 .nil) (Tr.node (0) branch628 branch1555))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1930 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7638888888888888888888888890) (Tr.node (4960317460317460317460317460)
    (Tr.node (-3968253968253968253968253968) .nil .nil) (Tr.node (0) branch1085 .nil)) (Tr.node
    (0) (Tr.node (3472222222222222222222222222) branch1276 .nil) (Tr.node (0) .nil branch1742)))
    (Tr.node (0) (Tr.node (5208333333333333333333333333) (Tr.node (3378378378378378378378378378)
    .nil .nil) (Tr.node (0) branch910 .nil)) (Tr.node (0) (Tr.node (3906250000000000000000000000)
    branch1179 .nil) (Tr.node (0) branch727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1931 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1612903225806451612903225806) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1932 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-6899350649350649350649350653) (Tr.node (-5401234567901234567901234569)
    (Tr.node (3472222222222222222222222222) branch1464 .nil) (Tr.node (0) .nil branch1931))
    (Tr.node (0) (Tr.node (0) branch1278 .nil) (Tr.node (0) branch723 branch1744))) (Tr.node (0)
    (Tr.node (0) (Tr.node (3125000000000000000000000000) .nil .nil) (Tr.node (0) branch912
    branch1840)) (Tr.node (0) (Tr.node (-5357142857142857142857142857) branch1087 .nil) (Tr.node
    (0) branch631 branch1557))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1933 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11243386243386243386243386244) (Tr.node (0) (Tr.node
    (-4385964912280701754385964912) branch1383 .nil) (Tr.node (0) branch830 branch1848)) (Tr.node
    (0) (Tr.node (-4573170731707317073170731707) branch1184 .nil) (Tr.node (0) branch731
    branch1655))) (Tr.node (0) (Tr.node (-6740196078431372549019607845) (Tr.node
    (-2976190476190476190476190476) branch1176 .nil) (Tr.node (0) branch631 branch1843)) (Tr.node
    (0) (Tr.node (-5681818181818181818181818182) .nil .nil) (Tr.node (0) branch634 branch1559))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-9031084656084656084656084659`. -/
def branch1934 : Tr ℤ :=
  (Tr.node (-9031084656084656084656084659) (Tr.node (-7392473118279569892473118280) (Tr.node (0)
    (Tr.node (3472222222222222222222222222) branch1561 .nil) (Tr.node (0) branch1091 .nil))
    (Tr.node (0) (Tr.node (0) branch1282 .nil) (Tr.node (0) branch819 branch1748))) (Tr.node (0)
    (Tr.node (6510416666666666666666666667) (Tr.node (3968253968253968253968253968) .nil .nil)
    (Tr.node (0) branch917 .nil)) (Tr.node (0) (Tr.node (-4746835443037974683544303798)
    branch1087 .nil) (Tr.node (0) branch733 branch1657))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1935 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-5303030303030303030303030303) (Tr.node
    (3125000000000000000000000000) branch1282 .nil) (Tr.node (0) branch1002 .nil)) (Tr.node (0)
    (Tr.node (-4310344827586206896551724138) branch1284 .nil) (Tr.node (0) branch821
    branch1750))) (Tr.node (0) (Tr.node (6076388888888888888888888889) (Tr.node
    (2976190476190476190476190476) branch1374 .nil) (Tr.node (0) .nil branch1757)) (Tr.node (0)
    (Tr.node (5208333333333333333333333333) branch1093 .nil) (Tr.node (0) branch637 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `15562996031746031746031746034`. -/
def branch1936 : Tr ℤ :=
  (Tr.node (15562996031746031746031746034) (Tr.node (-6944444444444444444444444446) (Tr.node (0)
    (Tr.node (0) branch1564 .nil) (Tr.node (0) branch1004 .nil)) (Tr.node (0) (Tr.node
    (-4120879120879120879120879121) branch1087 .nil) (Tr.node (0) branch823 branch1752)))
    (Tr.node (0) (Tr.node (5787037037037037037037037038) (Tr.node (3472222222222222222222222222)
    branch1376 .nil) (Tr.node (0) branch920 branch1846)) (Tr.node (0) (Tr.node
    (-5000000000000000000000000000) .nil .nil) (Tr.node (0) branch735 branch1660))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1937 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1628664495114006514657980456) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1938 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-9085213032581453634085213033) (Tr.node (-5718954248366013071895424837)
    (Tr.node (-4347826086956521739130434782) branch1472 .nil) (Tr.node (0) branch923 branch1937))
    (Tr.node (0) (Tr.node (-3472222222222222222222222222) branch1187 .nil) (Tr.node (0) branch737
    .nil))) (Tr.node (0) (Tr.node (7378472222222222222222222222) (Tr.node
    (-3787878787878787878787878788) branch1378 .nil) (Tr.node (0) .nil branch1848)) (Tr.node (0)
    (Tr.node (4687500000000000000000000000) branch1096 .nil) (Tr.node (0) .nil branch1566))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1939 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1661129568106312292358803986) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1940 : Tr ℤ :=
  (Tr.node (0) (Tr.node (8854166666666666666666666667) (Tr.node (0) (Tr.node
    (2976190476190476190476190476) branch1568 .nil) (Tr.node (0) branch1098 .nil)) (Tr.node (0)
    (Tr.node (3289473684210526315789473684) .nil .nil) (Tr.node (0) branch826 branch1755)))
    (Tr.node (0) (Tr.node (-5092592592592592592592592595) (Tr.node (3906250000000000000000000000)
    branch1100 .nil) (Tr.node (0) branch923 branch1939)) (Tr.node (0) (Tr.node (0) branch1189
    .nil) (Tr.node (0) branch739 branch1662))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1941 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1618122977346278317152103559) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1942 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-8219954648526077097505668935) (Tr.node (-5208333333333333333333333333)
    (Tr.node (-4273504273504273504273504273) branch1474 .nil) (Tr.node (0) .nil branch1941))
    (Tr.node (0) .nil (Tr.node (0) .nil branch1757))) (Tr.node (0) (Tr.node
    (-6193693693693693693693693694) (Tr.node (3676470588235294117647058823) branch1381 .nil)
    (Tr.node (0) branch920 .nil)) (Tr.node (0) (Tr.node (-5434782608695652173913043478)
    branch1100 .nil) (Tr.node (0) branch642 branch1570))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1943 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1041666666666666666666666666) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1944 : Tr ℤ :=
  (Tr.node (0) (Tr.node (12111441798941798941798941800) (Tr.node (-5952380952380952380952380953)
    (Tr.node (0) branch1478 .nil) (Tr.node (0) branch1009 branch1943)) (Tr.node (0) (Tr.node
    (3906250000000000000000000000) branch1194 .nil) (Tr.node (0) .nil branch1666))) (Tr.node (0)
    (Tr.node (7440476190476190476190476190) (Tr.node (-3865979381443298969072164948) branch1290
    .nil) (Tr.node (0) branch830 branch1852)) (Tr.node (0) (Tr.node
    (5681818181818181818181818181) branch923 .nil) (Tr.node (0) branch646 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `23011062181786197883265720664`. -/
def branch1945 : Tr ℤ :=
  (Tr.node (23011062181786197883265720664) (Tr.node (-26640522014514711311623896588) (Tr.node
    (-19336315032066804762300617694) (Tr.node (19096134433305485937064884436) branch1925
    branch1926) (Tr.node (0) branch1927 branch1929)) (Tr.node (0) (Tr.node
    (-15699233352742124671949233358) branch1930 branch1932) (Tr.node (0) branch1842 branch1933)))
    (Tr.node (0) (Tr.node (-23462605845452341436133934466) (Tr.node
    (-13149418459568835508685132749) branch1934 branch1935) (Tr.node (0) branch1936 branch1938))
    (Tr.node (0) (Tr.node (0) branch1940 branch1942) (Tr.node (0) branch1851 branch1944))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1946 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (-94316564979948122473373399201200581946546478056440944556) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1947 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-204950904208953864064806511908640617467535431916193635254) .nil .nil)
    (Tr.node (0) (Tr.node (135635718598151344797355055027082028986072028218581653616) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch1948 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) branch1573 branch1105) (Tr.node
    (0) branch1293 branch1763)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch1481 branch1946) (Tr.node
    (0) branch1197 branch1669))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) branch1482 branch1947) (Tr.node
    (0) branch1294 branch1764)) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) branch1387 branch1855) (Tr.node
    (0) branch1106 branch1670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1949 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-212424954999850202852499576151632123711153054312411229772) .nil .nil)
    (Tr.node (0) (Tr.node (-220636880687341435075772057513657017413787925932928366096) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1950 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) branch1575 branch11) (Tr.node
    (0) branch1296 branch1766)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch1389 branch1857) (Tr.node
    (0) branch1199 branch1672))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) branch1484 branch1949) (Tr.node
    (0) branch1200 branch1767)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch1390 branch1858) (Tr.node
    (0) branch1108 branch1576))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1951 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-265593982924512307143447583467693475270767160090252942800) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1952 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (-74951859737754066475096959920948963144396603322456722184) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch1953 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) branch1578 branch1110) (Tr.node
    (0) branch1298 branch1769)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch1392 branch1951) (Tr.node
    (0) branch1202 branch1674))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) branch1486 branch1952) (Tr.node
    (0) branch1299 branch1770)) (Tr.node (0) (Tr.node (0) branch1393 branch1860) (Tr.node (0)
    branch1111 branch1579))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1954 : Tr ℤ :=
  (Tr.node (0) (Tr.node (381110556686869187491446214111219454416592416373381302956) .nil .nil)
    (Tr.node (0) (Tr.node (144154303401179681581152791178274124582324500378806221364) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1955 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) branch1488 branch1017) (Tr.node
    (0) branch1301 branch1772)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch1395 branch1862) (Tr.node
    (0) branch1204 branch56))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) branch1489
    branch1954) (Tr.node (0) branch1205 branch1676)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch1396 branch1863) (Tr.node
    (0) branch1113 branch1581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1956 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-247655941774139067687192743433331488625578760901354648542) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1957 : Tr ℤ :=
  (Tr.node (0) (Tr.node (349209278486231189539333161483411083332064629294117208432) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch1958 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) branch1583
    branch1115) (Tr.node (0) branch1303 branch1774)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch1491 branch1956) (Tr.node
    (0) branch1207 branch1678))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) branch1492 branch1957) (Tr.node
    (0) branch1304 branch1775)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch1398 branch1865) (Tr.node
    (0) branch1116 branch1584))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1959 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-554703368305870449475336353520054539983979846789134028928) .nil .nil)
    (Tr.node (0) (Tr.node (-89491620466539210106130961200522531466672180455891481168) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1960 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) branch1586
    branch1022) (Tr.node (0) branch1306 branch1777)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch1400 branch1867) (Tr.node
    (0) branch1209 branch1680))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) branch1494 branch1959) (Tr.node
    (0) branch1210 branch1681)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch1401 branch1868) (Tr.node
    (0) branch1118 branch1587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1961 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-599203813723052608798685461749845400366169077481328574890) .nil .nil)
    (Tr.node (0) (Tr.node (-100775300073124722671974476186104051967373715041909874340) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1962 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (-80431066330259025645411524684883426120145886921215201638) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1963 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) branch1589 branch1120) (Tr.node (0) branch1308 branch1779)) (Tr.node (0)
    (Tr.node (-2295591808169901093544801169377044081918300989064551988306) branch1403 branch1961)
    (Tr.node (0) branch1212 branch1683))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) branch1496 branch1962) (Tr.node
    (0) branch11 branch1780)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch1404 branch1870) (Tr.node
    (0) branch1121 branch1590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1964 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-228715519510347342951421396818366789765802743430831871652) .nil .nil)
    (Tr.node (0) (Tr.node (-222964624626696551212078592913552640238914207224269700444) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1965 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) branch1498
    branch56) (Tr.node (0) branch1310 branch1782)) (Tr.node (0) (Tr.node (0) branch1406
    branch1872) (Tr.node (0) branch1214 branch1685))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch1499 branch1964) (Tr.node
    (0) branch1215 branch1686)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch1311 branch1873) (Tr.node
    (0) branch1123 branch1592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1966 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11
    branch56)) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11 branch56)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11 branch56))
    (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11 branch56))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1967 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11
    branch56)) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11 branch56)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11 branch56))
    (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11 branch56))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1968 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch1948 branch1950)
    (Tr.node (0) branch1953 branch1955)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch1958 branch1960)
    (Tr.node (0) branch1963 branch1965))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch1966
    branch1966) (Tr.node (0) branch1966 branch1966)) (Tr.node (0) (Tr.node (0) branch1966
    branch1966) (Tr.node (0) branch1966 branch1967))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1969 : Tr ℤ :=
  (Tr.node (0) (Tr.node (719342347044179843222246757384426680050131571036653109924439) .nil .nil)
    (Tr.node (0) (Tr.node (721361654689266548110835477110228331748880269685894805174378) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1970 : Tr ℤ :=
  (Tr.node (0) (Tr.node (721719664471287120308596114348949432127158003020184415073529) .nil .nil)
    (Tr.node (0) (Tr.node (722021349740310515357355503597033603827471626280450417974253) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch1971 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) branch1596 branch1128)
    (Tr.node (0) branch1316 branch1786)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1969)
    (Tr.node (0) branch1219 branch1691))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1970)
    (Tr.node (0) branch1317 branch1787)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch1878)
    (Tr.node (0) branch1129 branch1692))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1972 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720984054269486855915961208972276995495037407211972438929230) .nil .nil)
    (Tr.node (0) (Tr.node (720181770772292246829997158464880173231919698756319211914468) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1973 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch1598 branch1034)
    (Tr.node (0) branch1319 branch1789)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch1880)
    (Tr.node (0) branch1221 branch1694))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1972)
    (Tr.node (0) branch1222 branch1790)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch1881)
    (Tr.node (0) branch1131 branch1599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1974 : Tr ℤ :=
  (Tr.node (0) (Tr.node (718515397166195973319639251184883661277875269753154940959665) .nil .nil)
    (Tr.node (0) (Tr.node (720871855343571510895979970233547485562868386719421747900725) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1975 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720147491409622245862481853050194453300599594541976439796992) .nil .nil)
    (Tr.node (0) (Tr.node (723262642274472859769825498308340469355470566702210572444831) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch1976 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) branch1601 branch1133)
    (Tr.node (0) branch1321 branch1792)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch1415 branch1974)
    (Tr.node (0) branch1224 branch1696))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) branch1509 branch1975)
    (Tr.node (0) branch1322 branch1793)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch1416 branch1883)
    (Tr.node (0) branch1134 branch1602))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1977 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720917269383403440965415057509983640878564232272233560346169) .nil .nil)
    (Tr.node (0) (Tr.node (720132560026802580900600268371375426523367527272641627375000) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1978 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) branch1511 branch1039)
    (Tr.node (0) branch1324 branch1795)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) branch1418 branch1885)
    (Tr.node (0) branch1226 branch1698))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) branch1512 branch1977)
    (Tr.node (0) branch1227 branch1699)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch1419 branch1886)
    (Tr.node (0) branch1136 branch1604))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1979 : Tr ℤ :=
  (Tr.node (0) (Tr.node (721133070737315817059974981077553481651713874373342411526022) .nil .nil)
    (Tr.node (0) (Tr.node (719808524796256380912056791201357044686675251089816155509379) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1980 : Tr ℤ :=
  (Tr.node (0) (Tr.node (719199819735169098695821683803637364297759053438476630507149) .nil .nil)
    (Tr.node (0) (Tr.node (722247096051022884928543414412647062606335841231407992222659) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch1981 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) branch1606 branch1138)
    (Tr.node (0) branch1326 branch1797)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch1514 branch1979)
    (Tr.node (0) branch1229 branch1701))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) branch1515 branch1980)
    (Tr.node (0) branch1327 branch1798)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch1421 branch1888)
    (Tr.node (0) branch1139 branch1607))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1982 : Tr ℤ :=
  (Tr.node (0) (Tr.node (718410963904152444280373597127815814248275022661828025646468) .nil .nil)
    (Tr.node (0) (Tr.node (721674389776645992750853028111643093225179811046508737525153) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1983 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) branch1609 branch1044)
    (Tr.node (0) branch1329 branch1800)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) branch1423 branch1890)
    (Tr.node (0) branch1231 branch1703))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) branch1517 branch1982)
    (Tr.node (0) branch1232 branch1704)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch1424 branch1891)
    (Tr.node (0) branch1141 branch1610))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1984 : Tr ℤ :=
  (Tr.node (0) (Tr.node (715899146768717027413526214618495446972166209823908018109958) .nil .nil)
    (Tr.node (0) (Tr.node (721853130860085718923343982183070578742902194747202003290702) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1985 : Tr ℤ :=
  (Tr.node (0) (Tr.node (722229492426282353431680331339591122918860121893412882142526) .nil .nil)
    (Tr.node (0) (Tr.node (721722085248911744692520304476662064522169082853190541283332) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch1986 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) branch1612 branch1143)
    (Tr.node (0) branch1331 branch1802)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch1426 branch1984)
    (Tr.node (0) branch1234 branch1706))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) branch1519 branch1985)
    (Tr.node (0) branch1235 branch1803)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch1427 branch1893)
    (Tr.node (0) branch1144 branch1613))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1987 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720046417747881269522446237673790870473158694063244552858391) .nil .nil)
    (Tr.node (0) (Tr.node (721621349740310515357355503597041603827471626280450417974253) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1988 : Tr ℤ :=
  (Tr.node (0) (Tr.node (721946492714471195596009217007438341588977666310219445191597) .nil .nil)
    (Tr.node (0) (Tr.node (719976670356822809556440890851912629308131093081199042743833) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1989 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) branch1521 branch1987)
    (Tr.node (0) branch1333 branch1805)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch1429 branch1895)
    (Tr.node (0) branch1237 branch1708))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch1522 branch1988)
    (Tr.node (0) branch1238 branch1709)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch1334 branch1896)
    (Tr.node (0) branch1146 branch1615))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1990 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) branch1521 branch1049)
    (Tr.node (0) branch1333 branch1805)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch1429 branch1895)
    (Tr.node (0) branch1237 branch1708))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch1522 branch1988)
    (Tr.node (0) branch1238 branch1709)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch1334 branch1896)
    (Tr.node (0) branch1146 branch1615))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch1991 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch1598 branch1034)
    (Tr.node (0) branch1319 branch1789)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch1880)
    (Tr.node (0) branch1221 branch1694))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1972)
    (Tr.node (0) branch1222 branch1790)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch1881)
    (Tr.node (0) branch1131 branch1599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1992 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1970)
    (Tr.node (0) branch1317 branch1787)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch1878)
    (Tr.node (0) branch1129 branch1692))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1969)
    (Tr.node (0) branch1219 branch1691)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch1316 branch1786)
    (Tr.node (0) branch1149 branch1619))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1993 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch1971 branch1973)
    (Tr.node (0) branch1976 branch1978)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1981 branch1983)
    (Tr.node (0) branch1986 branch1989))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1981 branch1983)
    (Tr.node (0) branch1986 branch1990)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch1976 branch1978)
    (Tr.node (0) branch1991 branch1992))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1994 : Tr ℤ :=
  (Tr.node (0) (Tr.node (825075645514513848492679025219365862853073097470543730515324) .nil .nil)
    (Tr.node (0) (Tr.node (-50132090521623987942790002371091967648336425977039757178646) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1995 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-30521541167199377813503686520582204661323238338349953023900) .nil .nil)
    (Tr.node (0) (Tr.node (-461790843957805017218902057199051279549928118100758352926064) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch1996 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) branch1622 branch1152)
    (Tr.node (0) branch1339 branch1810)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1994)
    (Tr.node (0) branch1244 branch1714))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1995)
    (Tr.node (0) branch1340 branch1811)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch1901)
    (Tr.node (0) branch1153 branch1715))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1997 : Tr ℤ :=
  (Tr.node (0) (Tr.node (242198121368271393799306104165018131262722326799548020616698) .nil .nil)
    (Tr.node (0) (Tr.node (670893830602514777523551476526517827902489940397280081906712) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1998 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch1624 branch1058)
    (Tr.node (0) branch1342 branch1813)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch1903)
    (Tr.node (0) branch1246 branch1717))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1997) (Tr.node
    (0) branch1247 branch1814)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch1904)
    (Tr.node (0) branch1155 branch1625))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1999 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1110099705544612496827242241473625811167357638738026096018760) .nil
    .nil) (Tr.node (0) (Tr.node (249302773409893861442349029838562549013262805931317192712018)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2000 : Tr ℤ :=
  (Tr.node (0) (Tr.node (548361315812715838243750548615609202691293755370976592045326) .nil .nil)
    (Tr.node (0) (Tr.node (-1233085000294045636505144594551841689994998549915729427650746) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch2001 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) branch1627 branch1157)
    (Tr.node (0) branch1344 branch1816)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch1440 branch1999)
    (Tr.node (0) branch1249 branch1719))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) branch1532 branch2000)
    (Tr.node (0) branch1345 branch1817)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch1441 branch1906)
    (Tr.node (0) branch1158 branch1628))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2002 : Tr ℤ :=
  (Tr.node (0) (Tr.node (271186506430719354415457399892668091837170549386616501335420) .nil .nil)
    (Tr.node (0) (Tr.node (698074779578972500402133364551401720258450835311260353379486) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2003 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) branch1534 branch1063)
    (Tr.node (0) branch1347 branch1819)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) branch1443 branch1908)
    (Tr.node (0) branch1251 branch1721))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) branch1535 branch2002)
    (Tr.node (0) branch1252 branch1722)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch1444 branch1909)
    (Tr.node (0) branch1160 branch1630))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2004 : Tr ℤ :=
  (Tr.node (0) (Tr.node (196531629223787031450072508931858500697684626292598868359918) .nil .nil)
    (Tr.node (0) (Tr.node (892617754535547501715872344313779279110109861842700589475862) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2005 : Tr ℤ :=
  (Tr.node (0) (Tr.node (894261476988114554074712323608946688728091258148406982837882) .nil .nil)
    (Tr.node (0) (Tr.node (-602430795531611260068970495326236098782334032547327109682530) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch2006 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) branch1632 branch1162)
    (Tr.node (0) branch1349 branch1821)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch1537 branch2004)
    (Tr.node (0) branch1254 branch1724))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) branch1538 branch2005)
    (Tr.node (0) branch1350 branch1822)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch1446 branch1911)
    (Tr.node (0) branch1163 branch1633))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2007 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1165937562523325170975258756326582198850418380301392389128550) .nil
    .nil) (Tr.node (0) (Tr.node (-247066857075038963802808356232677967952479118069278168664530)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2008 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) branch1635 branch1068)
    (Tr.node (0) branch1352 branch1824)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) branch1448 branch1913)
    (Tr.node (0) branch1256 branch1726))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) branch1540 branch2007)
    (Tr.node (0) branch1257 branch1727)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch1449 branch1914)
    (Tr.node (0) branch1165 branch1636))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2009 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2017938593469806726248465930010336175248401434186708324867160) .nil
    .nil) (Tr.node (0) (Tr.node (-342406363048173579058150175723862638547123434820176807443908)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2010 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-207405053234903209375297070435381868737277673200451979383302) .nil
    .nil) (Tr.node (0) (Tr.node (-279480201471715403653229612742909098181380047372330138682642)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch2011 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) branch1638 branch1167)
    (Tr.node (0) branch1354 branch1826)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch1451 branch2009)
    (Tr.node (0) branch1259 branch1729))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) branch1542 branch2010)
    (Tr.node (0) branch1260 branch1827)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch1452 branch1916)
    (Tr.node (0) branch1168 branch1639))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2012 : Tr ℤ :=
  (Tr.node (0) (Tr.node (586906499769559562275800806612927045664421766772459204362002) .nil .nil)
    (Tr.node (0) (Tr.node (-211790843957805017218902057204051279549928118100758352926064) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2013 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-94187776098333539445469221703750660359598534098372618791520) .nil .nil)
    (Tr.node (0) (Tr.node (793323367936612791683513028943170818767912126282679563022664) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2014 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) branch1544 branch2012)
    (Tr.node (0) branch1356 branch1829)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch1454 branch1918)
    (Tr.node (0) branch1262 branch1731))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch1545 branch2013)
    (Tr.node (0) branch1263 branch1732)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch1357 branch1919)
    (Tr.node (0) branch1170 branch1641))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2015 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) branch1544 branch1073)
    (Tr.node (0) branch1356 branch1829)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch1454 branch1918)
    (Tr.node (0) branch1262 branch1731))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch1545 branch2013)
    (Tr.node (0) branch1263 branch1732)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch1357 branch1919)
    (Tr.node (0) branch1170 branch1641))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch2016 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch1624 branch1058)
    (Tr.node (0) branch1342 branch1813)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch1903)
    (Tr.node (0) branch1246 branch1717))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1997) (Tr.node
    (0) branch1247 branch1814)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch1904)
    (Tr.node (0) branch1155 branch1625))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2017 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1995)
    (Tr.node (0) branch1340 branch1811)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch1901)
    (Tr.node (0) branch1153 branch1715))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1994)
    (Tr.node (0) branch1244 branch1714)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) branch1339 branch1810)
    (Tr.node (0) branch1173 branch1645))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2018 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch1996 branch1998)
    (Tr.node (0) branch2001 branch2003)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch2006 branch2008)
    (Tr.node (0) branch2011 branch2014))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch2006 branch2008)
    (Tr.node (0) branch2011 branch2015)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch2001 branch2003)
    (Tr.node (0) branch2016 branch2017))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-7490079365079365079365079366`. -/
def branch2019 : Tr ℤ :=
  (Tr.node (-7490079365079365079365079366) (Tr.node (0) (Tr.node (-4557291666666666666666666667)
    (Tr.node (-2314814814814814814814814814) branch1550 .nil) (Tr.node (0) branch1079 .nil))
    (Tr.node (0) (Tr.node (-3906250000000000000000000000) branch1269 .nil) (Tr.node (0) branch631
    .nil))) (Tr.node (0) (Tr.node (6250000000000000000000000000) (Tr.node
    (-4464285714285714285714285714) branch733 .nil) (Tr.node (0) .nil branch1924)) (Tr.node (0)
    (Tr.node (4629629629629629629629629629) branch1176 .nil) (Tr.node (0) branch723
    branch1648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2020 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1582278481012658227848101265) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-11288855820105820105820105822`. -/
def branch2021 : Tr ℤ :=
  (Tr.node (-11288855820105820105820105822) (Tr.node (8680555555555555555555555555) (Tr.node
    (4050925925925925925925925926) (Tr.node (3571428571428571428571428571) branch1553 .nil)
    (Tr.node (0) .nil branch2020)) (Tr.node (0) (Tr.node (4032258064516129032258064516)
    branch1273 .nil) (Tr.node (0) branch812 .nil))) (Tr.node (0) (Tr.node
    (5902777777777777777777777779) (Tr.node (2840909090909090909090909091) branch1365 .nil)
    (Tr.node (0) .nil branch1837)) (Tr.node (0) (Tr.node (-4934210526315789473684210526)
    branch914 .nil) (Tr.node (0) .nil branch1651))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2022 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1543209876543209876543209876) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2023 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11160714285714285714285714286) (Tr.node (-5608974358974358974358974360)
    (Tr.node (-2604166666666666666666666666) branch1462 .nil) (Tr.node (0) branch998 branch1928))
    (Tr.node (0) (Tr.node (-4464285714285714285714285714) .nil .nil) (Tr.node (0) branch631
    branch1740))) (Tr.node (0) (Tr.node (-6365740740740740740740740741) (Tr.node
    (-3750000000000000000000000000) branch1284 .nil) (Tr.node (0) branch908 branch1651)) (Tr.node
    (0) (Tr.node (0) branch830 branch2022) (Tr.node (0) branch628 branch1555))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2024 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-6250000000000000000000000002) (Tr.node (4960317460317460317460317460)
    (Tr.node (-3968253968253968253968253968) .nil .nil) (Tr.node (0) branch1085 branch1748))
    (Tr.node (0) (Tr.node (3472222222222222222222222222) branch1276 .nil) (Tr.node (0) .nil
    branch1742))) (Tr.node (0) (Tr.node (5208333333333333333333333333) (Tr.node
    (3378378378378378378378378378) .nil .nil) (Tr.node (0) branch910 .nil)) (Tr.node (0) (Tr.node
    (3906250000000000000000000000) branch1179 .nil) (Tr.node (0) branch727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2025 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7846320346320346320346320349) (Tr.node (-5401234567901234567901234569)
    (Tr.node (3472222222222222222222222222) branch1464 .nil) (Tr.node (0) .nil branch1931))
    (Tr.node (0) (Tr.node (0) branch1278 .nil) (Tr.node (0) branch723 branch1744))) (Tr.node (0)
    (Tr.node (0) (Tr.node (3125000000000000000000000000) .nil .nil) (Tr.node (0) branch912
    branch1840)) (Tr.node (0) (Tr.node (-5357142857142857142857142857) branch1087 .nil) (Tr.node
    (0) branch631 branch1557))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-11775793650793650793650793653`. -/
def branch2026 : Tr ℤ :=
  (Tr.node (-11775793650793650793650793653) (Tr.node (8680555555555555555555555556) (Tr.node
    (5208333333333333333333333333) (Tr.node (0) branch1466 .nil) (Tr.node (0) branch830
    branch1943)) (Tr.node (0) (Tr.node (-4166666666666666666666666667) branch1280 .nil) (Tr.node
    (0) branch816 branch1746))) (Tr.node (0) (Tr.node (-5456349206349206349206349206) (Tr.node
    (-3537735849056603773584905661) branch1370 .nil) (Tr.node (0) branch914 branch1759)) (Tr.node
    (0) (Tr.node (0) branch1182 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2027 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1552795031055900621118012422) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2028 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11243386243386243386243386244) (Tr.node (0) (Tr.node
    (-4385964912280701754385964912) branch1383 .nil) (Tr.node (0) branch830 branch1848)) (Tr.node
    (0) (Tr.node (-4573170731707317073170731707) branch1184 .nil) (Tr.node (0) branch731
    branch1655))) (Tr.node (0) (Tr.node (-6740196078431372549019607845) (Tr.node
    (-2976190476190476190476190476) branch1176 .nil) (Tr.node (0) branch631 branch1843)) (Tr.node
    (0) (Tr.node (-5681818181818181818181818182) .nil branch2027) (Tr.node (0) branch634
    branch1559))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `15562996031746031746031746034`. -/
def branch2029 : Tr ℤ :=
  (Tr.node (15562996031746031746031746034) (Tr.node (-6944444444444444444444444446) (Tr.node (0)
    (Tr.node (0) branch1564 .nil) (Tr.node (0) branch1004 branch1752)) (Tr.node (0) (Tr.node
    (-4120879120879120879120879121) branch1087 .nil) (Tr.node (0) branch823 branch1752)))
    (Tr.node (0) (Tr.node (5787037037037037037037037038) (Tr.node (3472222222222222222222222222)
    branch1376 .nil) (Tr.node (0) branch920 branch1846)) (Tr.node (0) (Tr.node
    (-5000000000000000000000000000) .nil .nil) (Tr.node (0) branch735 branch1660))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2030 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-946969696969696969696969696) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2031 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7623224728487886382623224729) (Tr.node (-5718954248366013071895424837)
    (Tr.node (-4347826086956521739130434782) branch1472 .nil) (Tr.node (0) branch923 branch1937))
    (Tr.node (0) (Tr.node (-3472222222222222222222222222) branch1187 .nil) (Tr.node (0) branch737
    .nil))) (Tr.node (0) (Tr.node (7378472222222222222222222222) (Tr.node
    (-3787878787878787878787878788) branch1378 .nil) (Tr.node (0) .nil branch1848)) (Tr.node (0)
    (Tr.node (4687500000000000000000000000) branch1096 branch2030) (Tr.node (0) .nil
    branch1566))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2032 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1179245283018867924528301886) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2033 : Tr ℤ :=
  (Tr.node (0) (Tr.node (7812500000000000000000000001) (Tr.node (0) (Tr.node
    (2976190476190476190476190476) branch1568 .nil) (Tr.node (0) branch1098 branch2032)) (Tr.node
    (0) (Tr.node (3289473684210526315789473684) .nil .nil) (Tr.node (0) branch826 branch1755)))
    (Tr.node (0) (Tr.node (-5092592592592592592592592595) (Tr.node (3906250000000000000000000000)
    branch1100 .nil) (Tr.node (0) branch923 branch1939)) (Tr.node (0) (Tr.node (0) branch1189
    .nil) (Tr.node (0) branch739 branch1662))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2034 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-8219954648526077097505668935) (Tr.node (-5208333333333333333333333333)
    (Tr.node (-4273504273504273504273504273) branch1474 .nil) (Tr.node (0) .nil branch1941))
    (Tr.node (0) .nil (Tr.node (0) .nil branch1757))) (Tr.node (0) (Tr.node
    (-6193693693693693693693693694) (Tr.node (3676470588235294117647058823) branch1381 .nil)
    (Tr.node (0) branch920 .nil)) (Tr.node (0) (Tr.node (-5434782608695652173913043478)
    branch1100 branch1662) (Tr.node (0) branch642 branch1570))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-13088276246170983013088276249`. -/
def branch2035 : Tr ℤ :=
  (Tr.node (-13088276246170983013088276249) (Tr.node (0) (Tr.node (-5116959064327485380116959064)
    (Tr.node (-4132231404958677685950413223) branch1476 .nil) .nil) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) branch1288 .nil) (Tr.node (0) branch828 branch1759))) (Tr.node
    (0) (Tr.node (0) (Tr.node (3125000000000000000000000000) branch1383 .nil) (Tr.node (0)
    branch926 branch1850)) (Tr.node (0) (Tr.node (4166666666666666666666666667) branch1192 .nil)
    (Tr.node (0) branch644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2036 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1557632398753894080996884735) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2037 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11069775132275132275132275134) (Tr.node (-5952380952380952380952380953)
    (Tr.node (0) branch1478 .nil) (Tr.node (0) branch1009 branch1943)) (Tr.node (0) (Tr.node
    (3906250000000000000000000000) branch1194 .nil) (Tr.node (0) .nil branch1666))) (Tr.node (0)
    (Tr.node (7440476190476190476190476190) (Tr.node (-3865979381443298969072164948) branch1290
    .nil) (Tr.node (0) branch830 branch1852)) (Tr.node (0) (Tr.node
    (4734848484848484848484848485) branch923 branch2036) (Tr.node (0) branch646 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `20118715840118828838608388415`. -/
def branch2038 : Tr ℤ :=
  (Tr.node (20118715840118828838608388415) (Tr.node (-27449913095132207023459231064) (Tr.node
    (-19336315032066804762300617694) (Tr.node (18149164736335788967367914740) branch2019
    branch1926) (Tr.node (0) branch2021 branch2023)) (Tr.node (0) (Tr.node
    (-15352011130519902449727011136) branch2024 branch2025) (Tr.node (0) branch2026 branch2028)))
    (Tr.node (0) (Tr.node (-23107492209088705072497570829) (Tr.node
    (-13149418459568835508685132749) branch1934 branch1935) (Tr.node (0) branch2029 branch2031))
    (Tr.node (0) (Tr.node (0) branch2033 branch2034) (Tr.node (0) branch2035 branch2037))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2039 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-189255685036742757021627008060925544630593854202463485924) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch2040 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) branch1573 branch2039) (Tr.node
    (0) branch1293 branch1763)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch1481 branch1946) (Tr.node
    (0) branch1197 branch1669))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) branch1482 branch1947) (Tr.node
    (0) branch1294 branch1764)) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) branch1387 branch1855) (Tr.node
    (0) branch1106 branch1670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2041 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (-74149948794978159709053931296885064601294901255089424060) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2042 : Tr ℤ :=
  (Tr.node (0) (Tr.node (286832682098714887110919691412923784790141248625845157476) .nil .nil)
    (Tr.node (0) (Tr.node (-62571101320287499463773794431678676038962503892455328056) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2043 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) branch1575 branch2041) (Tr.node
    (0) branch1296 branch1766)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch1389 branch1857) (Tr.node
    (0) branch1199 branch1672))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) branch1484 branch1949) (Tr.node
    (0) branch1200 branch1767)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch1390 branch1858) (Tr.node
    (0) branch2042 branch1576))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2044 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-194818660391700160004126128941146440176740924967843394576) .nil .nil)
    (Tr.node (0) (Tr.node (136328988194457420835612441082287279022218900266083215074) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch2045 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) branch1578 branch2044) (Tr.node
    (0) branch1298 branch1769)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch1392 branch1951) (Tr.node
    (0) branch1202 branch1674))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) branch1486 branch1952) (Tr.node
    (0) branch1299 branch1770)) (Tr.node (0) (Tr.node (0) branch1393 branch1860) (Tr.node (0)
    branch1111 branch1579))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2046 : Tr ℤ :=
  (Tr.node (0) (Tr.node (337786075847979116633529369191284486486696536130182847188) .nil .nil)
    (Tr.node (0) (Tr.node (-210869207636344063060323443052543707112739799641392996360) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1206070319473031229133577465955150543810272634662399829150`. -/
def branch2047 : Tr ℤ :=
  (Tr.node (-1206070319473031229133577465955150543810272634662399829150) (Tr.node (0) .nil .nil)
    (Tr.node (0) (Tr.node (-70722986198132755953657427067443198879051834159124147724) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2048 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) branch1488 branch2046) (Tr.node
    (0) branch1301 branch1772)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch1395 branch1862) (Tr.node
    (0) branch1204 branch56))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) branch1489
    branch1954) (Tr.node (0) branch1205 branch1676)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch1396 branch1863) (Tr.node
    (0) branch2047 branch1581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2049 : Tr ℤ :=
  (Tr.node (0) (Tr.node (320933263943476463853808408308593750000000000000000000000) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch2050 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) branch1583
    branch2049) (Tr.node (0) branch1303 branch1774)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch1491 branch1956) (Tr.node
    (0) branch1207 branch1678))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) branch1492 branch1957) (Tr.node
    (0) branch1304 branch1775)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch1398 branch1865) (Tr.node
    (0) branch1116 branch1584))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2051 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-199510106336441174950709578944532576773113968133301029184) .nil .nil)
    (Tr.node (0) (Tr.node (133347582157793962325247168365734760589854402785453187072) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1912835845455582654367091741437500000000000000000000000000`. -/
def branch2052 : Tr ℤ :=
  (Tr.node (1912835845455582654367091741437500000000000000000000000000) (Tr.node
    (-164086224355265802924997988608821166410404752498384695840) .nil .nil) (Tr.node (0) (Tr.node
    (-199523966832154299123497108994551094327510361333902596544) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2053 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) branch1586
    branch2051) (Tr.node (0) branch1306 branch1777)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch1400 branch1867) (Tr.node
    (0) branch1209 branch1680))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) branch1494 branch1959) (Tr.node
    (0) branch1210 branch1681)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch1401 branch1868) (Tr.node
    (0) branch2052 branch1587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2054 : Tr ℤ :=
  (Tr.node (0) (Tr.node (326727465222120250585743746207404252006389995003797739560) .nil .nil)
    (Tr.node (0) (Tr.node (127944045168531344142963942928172545042973351830267852936) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1134418601586412831380295002589016825363920672111121834964`. -/
def branch2055 : Tr ℤ :=
  (Tr.node (-1134418601586412831380295002589016825363920672111121834964) (Tr.node
    (292926544008416755449331986881223585686976804448646485950) .nil .nil) (Tr.node (0) (Tr.node
    (119748932943132278270067467815027349583062008573823487216) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2056 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) branch1589 branch2054) (Tr.node (0) branch1308 branch1779)) (Tr.node (0)
    (Tr.node (-2295591808169901093544801169377044081918300989064551988306) branch1403 branch1961)
    (Tr.node (0) branch1212 branch1683))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) branch1496 branch1962) (Tr.node
    (0) branch11 branch1780)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch1404 branch1870) (Tr.node
    (0) branch2055 branch1590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1985961010195161237118381142634476159986442236400407660874`. -/
def branch2057 : Tr ℤ :=
  (Tr.node (1985961010195161237118381142634476159986442236400407660874) (Tr.node
    (-495779071603650089005208287732159028306255283192555558472) .nil .nil) (Tr.node (0) (Tr.node
    (-75795744406706048280606156550894216778530082882399704320) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2058 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) branch1498
    branch56) (Tr.node (0) branch1310 branch1782)) (Tr.node (0) (Tr.node (0) branch1406
    branch1872) (Tr.node (0) branch1214 branch1685))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch1499 branch1964) (Tr.node
    (0) branch1215 branch1686)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch1311 branch1873) (Tr.node
    (0) branch2057 branch1592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2059 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11
    branch56)) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11 branch56)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11 branch56))
    (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch56 branch56))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2060 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch2040 branch2043)
    (Tr.node (0) branch2045 branch2048)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch2050 branch2053)
    (Tr.node (0) branch2056 branch2058))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch1967
    branch2059) (Tr.node (0) branch2059 branch2059)) (Tr.node (0) (Tr.node (0) branch1967
    branch2059) (Tr.node (0) branch2059 branch2059))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2061 : Tr ℤ :=
  (Tr.node (0) (Tr.node (723184122607043270590263957215702296803241368660082059194107) .nil .nil)
    (Tr.node (0) (Tr.node (719021529695084295988070589493223026970881725682989879113770) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch2062 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) branch1596 branch2061)
    (Tr.node (0) branch1316 branch1786)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1969)
    (Tr.node (0) branch1219 branch1691))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1970)
    (Tr.node (0) branch1317 branch1787)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch1878)
    (Tr.node (0) branch1129 branch1692))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2063 : Tr ℤ :=
  (Tr.node (0) (Tr.node (719779560842102007897314956362863485158520193466894163757874) .nil .nil)
    (Tr.node (0) (Tr.node (721886971592685697048461919308887461046287872077078391477469) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `713802497560951519578067100980698672207764865083070716871291`. -/
def branch2064 : Tr ℤ :=
  (Tr.node (713802497560951519578067100980698672207764865083070716871291) (Tr.node
    (721564828892298842099322643310615648832366534296388154996820) .nil .nil) (Tr.node (0)
    (Tr.node (722118342614327833021328642507543865232892191815528123956504) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2065 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch1598 branch2063)
    (Tr.node (0) branch1319 branch1789)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch1880)
    (Tr.node (0) branch1221 branch1694))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1972)
    (Tr.node (0) branch1222 branch1790)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch1881)
    (Tr.node (0) branch2064 branch1599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2066 : Tr ℤ :=
  (Tr.node (0) (Tr.node (722179498902155751084934528628867543714063378535062604271009) .nil .nil)
    (Tr.node (0) (Tr.node (720543825657884561223551044597569931897363180104556800458242) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch2067 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) branch1601 branch2066)
    (Tr.node (0) branch1321 branch1792)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch1415 branch1974)
    (Tr.node (0) branch1224 branch1696))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) branch1509 branch1975)
    (Tr.node (0) branch1322 branch1793)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch1416 branch1883)
    (Tr.node (0) branch1134 branch1602))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2068 : Tr ℤ :=
  (Tr.node (0) (Tr.node (719563978816858381835361967912126689593670259645759836377340) .nil .nil)
    (Tr.node (0) (Tr.node (720328765854995194752154119850570940143442479679159263937451) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `722478717025729192019110493121013919817530018707873464481057`. -/
def branch2069 : Tr ℤ :=
  (Tr.node (722478717025729192019110493121013919817530018707873464481057) (Tr.node
    (719309761160045067294743873883396782002352291160527195979471) .nil .nil) (Tr.node (0)
    (Tr.node (721990283320319258427519043669325964875910377125080543255310) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2070 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) branch1511 branch2068)
    (Tr.node (0) branch1324 branch1795)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) branch1418 branch1885)
    (Tr.node (0) branch1226 branch1698))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) branch1512 branch1977)
    (Tr.node (0) branch1227 branch1699)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch1419 branch1886)
    (Tr.node (0) branch2069 branch1604))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2071 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720762412234638760083578012422196642713407210556059979599092) .nil .nil)
    (Tr.node (0) (Tr.node (719918736998525529878713492727103246983238916726160529516157) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch2072 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) branch1606 branch2071)
    (Tr.node (0) branch1326 branch1797)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch1514 branch1979)
    (Tr.node (0) branch1229 branch1701))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) branch1515 branch1980)
    (Tr.node (0) branch1327 branch1798)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch1421 branch1888)
    (Tr.node (0) branch1139 branch1607))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2073 : Tr ℤ :=
  (Tr.node (0) (Tr.node (722045433857975023770330829378758564523599558546259243122954) .nil .nil)
    (Tr.node (0) (Tr.node (720376335487597949376158294951753284304233065552026032407076) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720096589271709897003111192691518337110763101414640381774290`. -/
def branch2074 : Tr ℤ :=
  (Tr.node (720096589271709897003111192691518337110763101414640381774290) (Tr.node
    (721716369023093400463541240933348372146995870983864286862037) .nil .nil) (Tr.node (0)
    (Tr.node (720635318661552293627438475034587599550353101769188740026446) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2075 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) branch1609 branch2073)
    (Tr.node (0) branch1329 branch1800)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) branch1423 branch1890)
    (Tr.node (0) branch1231 branch1703))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) branch1517 branch1982)
    (Tr.node (0) branch1232 branch1704)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch1424 branch1891)
    (Tr.node (0) branch2074 branch1610))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2076 : Tr ℤ :=
  (Tr.node (0) (Tr.node (719735795135106817999556069005829798333659644525993508351601) .nil .nil)
    (Tr.node (0) (Tr.node (721056607841164809478692020626254869027789780101928512518759) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719967349032357807476613813277379728375101674337966894306399`. -/
def branch2077 : Tr ℤ :=
  (Tr.node (719967349032357807476613813277379728375101674337966894306399) (Tr.node
    (720183467365439658114271978737598336231694361698442973549898) .nil .nil) (Tr.node (0)
    (Tr.node (722022743062858063294179201244427932818718744737395255784740) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch2078 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) branch1612 branch2076)
    (Tr.node (0) branch1331 branch1802)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch1426 branch1984)
    (Tr.node (0) branch1234 branch1706))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) branch1519 branch1985)
    (Tr.node (0) branch1235 branch1803)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch1427 branch1893)
    (Tr.node (0) branch2077 branch1613))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `716051199558942681263511246159488154330805940197497696371276`. -/
def branch2079 : Tr ℤ :=
  (Tr.node (716051199558942681263511246159488154330805940197497696371276) (Tr.node
    (720818960971856343242584902643313569745295929412930921284135) .nil .nil) (Tr.node (0)
    (Tr.node (720505796353173689783783743087062148354727220561105919347047) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2080 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) branch1521 branch1987)
    (Tr.node (0) branch1333 branch1805)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch1429 branch1895)
    (Tr.node (0) branch1237 branch1708))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch1522 branch1988)
    (Tr.node (0) branch1238 branch1709)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch1334 branch1896)
    (Tr.node (0) branch2079 branch1615))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch2081 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch1598 branch2063)
    (Tr.node (0) branch1319 branch1789)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch1880)
    (Tr.node (0) branch1221 branch1694))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1972)
    (Tr.node (0) branch1222 branch1790)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch1881)
    (Tr.node (0) branch2064 branch1599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720578798994376509107034332439238517559636854954708872285266`. -/
def branch2082 : Tr ℤ :=
  (Tr.node (720578798994376509107034332439238517559636854954708872285266) (Tr.node
    (723184122607043270590263957215702296803241368660082059194107) .nil .nil) (Tr.node (0)
    (Tr.node (719021529695084295988070589493223026970881725682989879113770) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2083 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1970)
    (Tr.node (0) branch1317 branch1787)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch1878)
    (Tr.node (0) branch1129 branch1692))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1969)
    (Tr.node (0) branch1219 branch1691)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch1316 branch1786)
    (Tr.node (0) branch2082 branch1619))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2084 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch2062 branch2065)
    (Tr.node (0) branch2067 branch2070)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch2072 branch2075)
    (Tr.node (0) branch2078 branch2080))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch2072 branch2075)
    (Tr.node (0) branch2078 branch2080)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch2067 branch2070)
    (Tr.node (0) branch2081 branch2083))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2085 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-607258114686388595625587902603354236361306442023181685559846) .nil
    .nil) (Tr.node (0) (Tr.node (1438260454923730458981353796095799552686069436792940023859664)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch2086 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) branch1622 branch2085)
    (Tr.node (0) branch1339 branch1810)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1994)
    (Tr.node (0) branch1244 branch1714))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1995)
    (Tr.node (0) branch1340 branch1811)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch1901)
    (Tr.node (0) branch1153 branch1715))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2087 : Tr ℤ :=
  (Tr.node (0) (Tr.node (690010993794924404821631942097303564995764350534915064622298) .nil .nil)
    (Tr.node (0) (Tr.node (-384473429082600437479847556162305151037514630432440712664020) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1363669825824135843141982487854317743230336037444621903113268`. -/
def branch2088 : Tr ℤ :=
  (Tr.node (1363669825824135843141982487854317743230336037444621903113268) (Tr.node
    (10471174446412942792622125911428787220593765335287308665290) .nil .nil) (Tr.node (0)
    (Tr.node (-553243885327253293787547517547169539098011106146493258815326) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2089 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch1624 branch2087)
    (Tr.node (0) branch1342 branch1813)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch1903)
    (Tr.node (0) branch1246 branch1717))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1997) (Tr.node
    (0) branch1247 branch1814)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch1904)
    (Tr.node (0) branch2088 branch1625))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2090 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-219653062379434643081703721432302001204823888182725200668738) .nil
    .nil) (Tr.node (0) (Tr.node (466763512013079036199018088159060674492668588168469826627104)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch2091 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) branch1627 branch2090)
    (Tr.node (0) branch1344 branch1816)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch1440 branch1999)
    (Tr.node (0) branch1249 branch1719))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) branch1532 branch2000)
    (Tr.node (0) branch1345 branch1817)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch1441 branch1906)
    (Tr.node (0) branch1158 branch1628))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2092 : Tr ℤ :=
  (Tr.node (0) (Tr.node (765891343179050894184064888190338151954630935659289018831886) .nil .nil)
    (Tr.node (0) (Tr.node (598659252134901002242365551833054850336346800908795228148776) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `197144453587188653633123149770750481325574132682717141208488`. -/
def branch2093 : Tr ℤ :=
  (Tr.node (197144453587188653633123149770750481325574132682717141208488) (Tr.node
    (887389442031542225045326237854102537466875671810248102683692) .nil .nil) (Tr.node (0)
    (Tr.node (-467679592786171601992575931950711277479662450715124938684684) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2094 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) branch1534 branch2092)
    (Tr.node (0) branch1347 branch1819)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) branch1443 branch1908)
    (Tr.node (0) branch1251 branch1721))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) branch1535 branch2002)
    (Tr.node (0) branch1252 branch1722)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch1444 branch1909)
    (Tr.node (0) branch2093 branch1630))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2095 : Tr ℤ :=
  (Tr.node (0) (Tr.node (320256957944538928435128953309311280045176111817274799331262) .nil .nil)
    (Tr.node (0) (Tr.node (864944988024782002860538629646338964789824360206894416734952) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch2096 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) branch1632 branch2095)
    (Tr.node (0) branch1349 branch1821)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch1537 branch2004)
    (Tr.node (0) branch1254 branch1724))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) branch1538 branch2005)
    (Tr.node (0) branch1350 branch1822)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch1446 branch1911)
    (Tr.node (0) branch1163 branch1633))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2097 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-159691387157456547559320438863351196908997554226989697282482) .nil
    .nil) (Tr.node (0) (Tr.node (568737953227768343743739413189360373199068286875597860754120)
    .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `513967444871754890761030106893662981325574132682717141208488`. -/
def branch2098 : Tr ℤ :=
  (Tr.node (513967444871754890761030106893662981325574132682717141208488) (Tr.node
    (-48781016694259377616849544577066028799476879467880250634548) .nil .nil) (Tr.node (0)
    (Tr.node (406272612118520694059390837455534357504780153835088143932442) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2099 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) branch1635 branch2097)
    (Tr.node (0) branch1352 branch1824)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) branch1448 branch1913)
    (Tr.node (0) branch1256 branch1726))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) branch1540 branch2007)
    (Tr.node (0) branch1257 branch1727)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch1449 branch1914)
    (Tr.node (0) branch2098 branch1636))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2100 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706510665332110996276732475699003497968191301254462152786958) .nil .nil)
    (Tr.node (0) (Tr.node (141146825630121394184498309944125596671777589837432668199094) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `519085174241474401041082903209013048305193169523845594503336`. -/
def branch2101 : Tr ℤ :=
  (Tr.node (519085174241474401041082903209013048305193169523845594503336) (Tr.node
    (553346254502072248917533303107232639284757596327743617305590) .nil .nil) (Tr.node (0)
    (Tr.node (-491199776423372740867560137784929402299443952438261815340714) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch2102 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) branch1638 branch2100)
    (Tr.node (0) branch1354 branch1826)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch1451 branch2009)
    (Tr.node (0) branch1259 branch1729))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) branch1542 branch2010)
    (Tr.node (0) branch1260 branch1827)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch1452 branch1916)
    (Tr.node (0) branch2101 branch1639))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1039149241736221562616624501730625760086428417541942763589838`. -/
def branch2103 : Tr ℤ :=
  (Tr.node (1039149241736221562616624501730625760086428417541942763589838) (Tr.node
    (303329114860578433230848107766305680947687668130006409779066) .nil .nil) (Tr.node (0)
    (Tr.node (486845527088429035929222342444922745641107219920558234328784) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2104 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) branch1544 branch2012)
    (Tr.node (0) branch1356 branch1829)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch1454 branch1918)
    (Tr.node (0) branch1262 branch1731))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch1545 branch2013)
    (Tr.node (0) branch1263 branch1732)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch1357 branch1919)
    (Tr.node (0) branch2103 branch1641))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch2105 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch1624 branch2087)
    (Tr.node (0) branch1342 branch1813)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch1903)
    (Tr.node (0) branch1246 branch1717))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1997) (Tr.node
    (0) branch1247 branch1814)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch1904)
    (Tr.node (0) branch2088 branch1625))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `455088914565257770802146371642828903567240413861701070685212`. -/
def branch2106 : Tr ℤ :=
  (Tr.node (455088914565257770802146371642828903567240413861701070685212) (Tr.node
    (-607258114686388595625587902603354236361306442023181685559846) .nil .nil) (Tr.node (0)
    (Tr.node (1438260454923730458981353796095799552686069436792940023859664) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2107 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1995)
    (Tr.node (0) branch1340 branch1811)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch1901)
    (Tr.node (0) branch1153 branch1715))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1994)
    (Tr.node (0) branch1244 branch1714)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) branch1339 branch1810)
    (Tr.node (0) branch2106 branch1645))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2108 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch2086 branch2089)
    (Tr.node (0) branch2091 branch2094)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch2096 branch2099)
    (Tr.node (0) branch2102 branch2104))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch2096 branch2099)
    (Tr.node (0) branch2102 branch2104)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch2091 branch2094)
    (Tr.node (0) branch2105 branch2107))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2109 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1344086021505376344086021505) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-8466641865079365079365079366`. -/
def branch2110 : Tr ℤ :=
  (Tr.node (-8466641865079365079365079366) (Tr.node (0) (Tr.node (-4557291666666666666666666667)
    (Tr.node (-2314814814814814814814814814) branch1550 .nil) (Tr.node (0) branch1079 .nil))
    (Tr.node (0) (Tr.node (-3906250000000000000000000000) branch1269 .nil) (Tr.node (0) branch631
    .nil))) (Tr.node (0) (Tr.node (5208333333333333333333333334) (Tr.node
    (-3348214285714285714285714286) branch733 .nil) (Tr.node (0) .nil branch1924)) (Tr.node (0)
    (Tr.node (4629629629629629629629629629) branch1176 branch2109) (Tr.node (0) branch723
    branch1648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2111 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-6324404761904761904761904763) (Tr.node (5482456140350877192982456140)
    (Tr.node (-4166666666666666666666666666) .nil .nil) (Tr.node (0) branch995 branch1662))
    (Tr.node (0) (Tr.node (0) branch1271 .nil) (Tr.node (0) branch810 branch1738))) (Tr.node (0)
    (Tr.node (-5729166666666666666666666667) (Tr.node (0) branch1363 .nil) (Tr.node (0) branch810
    branch1835)) (Tr.node (0) (Tr.node (4464285714285714285714285714) branch1081 branch1835)
    (Tr.node (0) branch625 branch1566))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-9899966931216931216931216934`. -/
def branch2112 : Tr ℤ :=
  (Tr.node (-9899966931216931216931216934) (Tr.node (8680555555555555555555555555) (Tr.node
    (4050925925925925925925925926) (Tr.node (3571428571428571428571428571) branch1553 .nil)
    (Tr.node (0) .nil branch2020)) (Tr.node (0) (Tr.node (4032258064516129032258064516)
    branch1273 .nil) (Tr.node (0) branch812 .nil))) (Tr.node (0) (Tr.node
    (5902777777777777777777777779) (Tr.node (2840909090909090909090909091) branch1365 .nil)
    (Tr.node (0) .nil branch1837)) (Tr.node (0) (Tr.node (-4934210526315789473684210526)
    branch914 branch1928) (Tr.node (0) .nil branch1651))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2113 : Tr ℤ :=
  (Tr.node (0) (Tr.node (10168650793650793650793650794) (Tr.node (-5608974358974358974358974360)
    (Tr.node (-2604166666666666666666666666) branch1462 .nil) (Tr.node (0) branch998 branch1928))
    (Tr.node (0) (Tr.node (-4464285714285714285714285714) .nil .nil) (Tr.node (0) branch631
    branch1740))) (Tr.node (0) (Tr.node (-6365740740740740740740740741) (Tr.node
    (-3750000000000000000000000000) branch1284 .nil) (Tr.node (0) branch908 branch1651)) (Tr.node
    (0) (Tr.node (0) branch830 branch2022) (Tr.node (0) branch628 branch1555))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2114 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-6250000000000000000000000002) (Tr.node (4960317460317460317460317460)
    (Tr.node (-3968253968253968253968253968) .nil .nil) (Tr.node (0) branch1085 branch1748))
    (Tr.node (0) (Tr.node (3472222222222222222222222222) branch1276 .nil) (Tr.node (0) .nil
    branch1742))) (Tr.node (0) (Tr.node (5208333333333333333333333333) (Tr.node
    (3378378378378378378378378378) .nil .nil) (Tr.node (0) branch910 .nil)) (Tr.node (0) (Tr.node
    (3906250000000000000000000000) branch1179 branch1662) (Tr.node (0) branch727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2115 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-976562500000000000000000000) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2116 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7846320346320346320346320349) (Tr.node (-5401234567901234567901234569)
    (Tr.node (3472222222222222222222222222) branch1464 .nil) (Tr.node (0) .nil branch1931))
    (Tr.node (0) (Tr.node (0) branch1278 .nil) (Tr.node (0) branch723 branch1744))) (Tr.node (0)
    (Tr.node (0) (Tr.node (3125000000000000000000000000) .nil .nil) (Tr.node (0) branch912
    branch1840)) (Tr.node (0) (Tr.node (-5357142857142857142857142857) branch1087 branch2115)
    (Tr.node (0) branch631 branch1557))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2117 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1515151515151515151515151515) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-12817460317460317460317460319`. -/
def branch2118 : Tr ℤ :=
  (Tr.node (-12817460317460317460317460319) (Tr.node (7688492063492063492063492064) (Tr.node
    (5208333333333333333333333333) (Tr.node (0) branch1466 .nil) (Tr.node (0) branch830
    branch1943)) (Tr.node (0) (Tr.node (-4166666666666666666666666667) branch1280 .nil) (Tr.node
    (0) branch816 branch1746))) (Tr.node (0) (Tr.node (-5456349206349206349206349206) (Tr.node
    (-3537735849056603773584905661) branch1370 .nil) (Tr.node (0) branch914 branch1759)) (Tr.node
    (0) (Tr.node (0) branch1182 branch2117) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2119 : Tr ℤ :=
  (Tr.node (0) (Tr.node (10201719576719576719576719578) (Tr.node (0) (Tr.node
    (-4385964912280701754385964912) branch1383 .nil) (Tr.node (0) branch830 branch1848)) (Tr.node
    (0) (Tr.node (-4573170731707317073170731707) branch1184 .nil) (Tr.node (0) branch731
    branch1655))) (Tr.node (0) (Tr.node (-6740196078431372549019607845) (Tr.node
    (-2976190476190476190476190476) branch1176 .nil) (Tr.node (0) branch631 branch1843)) (Tr.node
    (0) (Tr.node (-4419191919191919191919191920) .nil branch2027) (Tr.node (0) branch634
    branch1559))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2120 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1116071428571428571428571428) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-7642195767195767195767195771`. -/
def branch2121 : Tr ℤ :=
  (Tr.node (-7642195767195767195767195771) (Tr.node (-6048387096774193548387096775) (Tr.node (0)
    (Tr.node (3472222222222222222222222222) branch1561 .nil) (Tr.node (0) branch1091 .nil))
    (Tr.node (0) (Tr.node (0) branch1282 .nil) (Tr.node (0) branch819 branch1748))) (Tr.node (0)
    (Tr.node (5533854166666666666666666667) (Tr.node (2976190476190476190476190476) .nil .nil)
    (Tr.node (0) branch917 .nil)) (Tr.node (0) (Tr.node (-4746835443037974683544303798)
    branch1087 branch2120) (Tr.node (0) branch733 branch1657))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2122 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1529051987767584097859327217) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2123 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-5303030303030303030303030303) (Tr.node
    (3125000000000000000000000000) branch1282 .nil) (Tr.node (0) branch1002 .nil)) (Tr.node (0)
    (Tr.node (-4310344827586206896551724138) branch1284 .nil) (Tr.node (0) branch821
    branch1750))) (Tr.node (0) (Tr.node (6076388888888888888888888889) (Tr.node
    (2976190476190476190476190476) branch1374 .nil) (Tr.node (0) .nil branch1757)) (Tr.node (0)
    (Tr.node (5208333333333333333333333333) branch1093 branch2122) (Tr.node (0) branch637
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2124 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1510574018126888217522658610) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `14586433531746031746031746034`. -/
def branch2125 : Tr ℤ :=
  (Tr.node (14586433531746031746031746034) (Tr.node (-6944444444444444444444444446) (Tr.node (0)
    (Tr.node (0) branch1564 .nil) (Tr.node (0) branch1004 branch1752)) (Tr.node (0) (Tr.node
    (-4120879120879120879120879121) branch1087 .nil) (Tr.node (0) branch823 branch1752)))
    (Tr.node (0) (Tr.node (5787037037037037037037037038) (Tr.node (3472222222222222222222222222)
    branch1376 .nil) (Tr.node (0) branch920 branch1846)) (Tr.node (0) (Tr.node
    (-5000000000000000000000000000) .nil branch2124) (Tr.node (0) branch735 branch1660))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2126 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7623224728487886382623224729) (Tr.node (-5718954248366013071895424837)
    (Tr.node (-4347826086956521739130434782) branch1472 .nil) (Tr.node (0) branch923 branch1937))
    (Tr.node (0) (Tr.node (-3472222222222222222222222222) branch1187 .nil) (Tr.node (0) branch737
    .nil))) (Tr.node (0) (Tr.node (7378472222222222222222222222) (Tr.node
    (-3787878787878787878787878788) branch1378 .nil) (Tr.node (0) .nil branch1848)) (Tr.node (0)
    (Tr.node (3645833333333333333333333334) branch1096 branch2030) (Tr.node (0) .nil
    branch1566))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2127 : Tr ℤ :=
  (Tr.node (0) (Tr.node (7812500000000000000000000001) (Tr.node (0) (Tr.node
    (2976190476190476190476190476) branch1568 .nil) (Tr.node (0) branch1098 branch2032)) (Tr.node
    (0) (Tr.node (3289473684210526315789473684) .nil .nil) (Tr.node (0) branch826 branch1755)))
    (Tr.node (0) (Tr.node (-5092592592592592592592592595) (Tr.node (2929687500000000000000000000)
    branch1100 .nil) (Tr.node (0) branch923 branch1939)) (Tr.node (0) (Tr.node (0) branch1189
    branch1943) (Tr.node (0) branch739 branch1662))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-14080339738234475076580339741`. -/
def branch2128 : Tr ℤ :=
  (Tr.node (-14080339738234475076580339741) (Tr.node (0) (Tr.node (-5116959064327485380116959064)
    (Tr.node (-4132231404958677685950413223) branch1476 .nil) .nil) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) branch1288 .nil) (Tr.node (0) branch828 branch1759))) (Tr.node
    (0) (Tr.node (0) (Tr.node (3125000000000000000000000000) branch1383 .nil) (Tr.node (0)
    branch926 branch1850)) (Tr.node (0) (Tr.node (4166666666666666666666666667) branch1192 .nil)
    (Tr.node (0) branch644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2129 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1483679525222551928783382789) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2130 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11069775132275132275132275134) (Tr.node (-5952380952380952380952380953)
    (Tr.node (0) branch1478 .nil) (Tr.node (0) branch1009 branch1943)) (Tr.node (0) (Tr.node
    (3906250000000000000000000000) branch1194 branch2129) (Tr.node (0) .nil branch1666)))
    (Tr.node (0) (Tr.node (7440476190476190476190476190) (Tr.node (-3865979381443298969072164948)
    branch1290 .nil) (Tr.node (0) branch830 branch1852)) (Tr.node (0) (Tr.node
    (4734848484848484848484848485) branch923 branch2036) (Tr.node (0) branch646 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `16181638736712087143435246209`. -/
def branch2131 : Tr ℤ :=
  (Tr.node (16181638736712087143435246209) (Tr.node (-28302467658624270515522723128) (Tr.node
    (-21354544198733471428967284360) (Tr.node (18149164736335788967367914740) branch2110
    branch2111) (Tr.node (0) branch2112 branch2113)) (Tr.node (0) (Tr.node
    (-14007925109014526105640989631) branch2114 branch2116) (Tr.node (0) branch2118 branch2119)))
    (Tr.node (0) (Tr.node (-22886532613129109112901611233) (Tr.node
    (-14141481951632327572177196241) branch2121 branch2123) (Tr.node (0) branch2125 branch2126))
    (Tr.node (0) (Tr.node (0) branch2127 branch2034) (Tr.node (0) branch2128 branch2130))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1407244120743912478325395349410466651430679754799598084306`. -/
def branch2132 : Tr ℤ :=
  (Tr.node (1407244120743912478325395349410466651430679754799598084306) (Tr.node
    (290884562317927799092360897699637356265620874826342870800) .nil .nil) (Tr.node (0) (Tr.node
    (105015366906528857715948217467907525223161167151362456090) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1666982411558144708125745790667122649469802548203761793200`. -/
def branch2133 : Tr ℤ :=
  (Tr.node (1666982411558144708125745790667122649469802548203761793200) (Tr.node
    (-457920952243202322648869014525000000000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (117177807432470029372294066126223241856929208865685577516) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch2134 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) branch1573 branch2039) (Tr.node
    (0) branch1293 branch1763)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch1481 branch1946) (Tr.node
    (0) branch2132 branch1669))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) branch1482 branch1947) (Tr.node
    (0) branch1294 branch1764)) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) branch1387 branch1855) (Tr.node
    (0) branch2133 branch1670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-972832272758083081746333902319317681911903735399813577616`. -/
def branch2135 : Tr ℤ :=
  (Tr.node (-972832272758083081746333902319317681911903735399813577616) (Tr.node
    (288858862364701962703276604481513032808659074386990297312) .nil .nil) (Tr.node (0) (Tr.node
    (-187150190857331228307571510319371594134337150594664629688) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2136 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) branch1575 branch2041) (Tr.node
    (0) branch1296 branch1766)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch1389 branch1857) (Tr.node
    (0) branch2135 branch1672))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) branch1484 branch1949) (Tr.node
    (0) branch1200 branch1767)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch1390 branch1858) (Tr.node
    (0) branch2042 branch1576))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1502943353905727868101626935632978292016700083108162542780`. -/
def branch2137 : Tr ℤ :=
  (Tr.node (1502943353905727868101626935632978292016700083108162542780) (Tr.node
    (275625130823573229590596036932431781243133909285706357098) .nil .nil) (Tr.node (0) (Tr.node
    (94822812219887281828587048989313400179272139629704288608) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1014692952826689749524137579149665417089368658628532061916`. -/
def branch2138 : Tr ℤ :=
  (Tr.node (-1014692952826689749524137579149665417089368658628532061916) (Tr.node
    (310128895080834438699178329383712710120399823141464800624) .nil .nil) (Tr.node (0) (Tr.node
    (-196044308653925593977405721171875000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch2139 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) branch1578 branch2044) (Tr.node
    (0) branch1298 branch1769)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch1392 branch1951) (Tr.node
    (0) branch2137 branch1674))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) branch1486 branch1952) (Tr.node
    (0) branch1299 branch1770)) (Tr.node (0) (Tr.node (0) branch1393 branch1860) (Tr.node (0)
    branch2138 branch1579))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2140 : Tr ℤ :=
  (Tr.node (0) (Tr.node (267759580117673900225989469415899101158183156099822388242) .nil .nil)
    (Tr.node (0) (Tr.node (-57199174590840931415186931691249779510612876555451003800) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-927725460163889328854223419945937652695775284197686052010`. -/
def branch2141 : Tr ℤ :=
  (Tr.node (-927725460163889328854223419945937652695775284197686052010) (Tr.node
    (-184824016444043766231742903535594202946192017316826648080) .nil .nil) (Tr.node (0) (Tr.node
    (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2142 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) branch1488 branch2046) (Tr.node
    (0) branch1301 branch1772)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch1395 branch1862) (Tr.node
    (0) branch2140 branch56))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) branch1489
    branch1954) (Tr.node (0) branch2141 branch1676)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch1396 branch1863) (Tr.node
    (0) branch2047 branch1581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-918539730310463226765515981552683881266478185239672340796`. -/
def branch2143 : Tr ℤ :=
  (Tr.node (-918539730310463226765515981552683881266478185239672340796) (Tr.node
    (295131814774393505869388966023612242969430372394231098762) .nil .nil) (Tr.node (0) (Tr.node
    (109571396458346534663771464977381587870469431395006152760) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1637037895552352848059940227280646241351316084390830492114`. -/
def branch2144 : Tr ℤ :=
  (Tr.node (1637037895552352848059940227280646241351316084390830492114) (Tr.node
    (-179521601644531706308304486193462159420745440520479627688) .nil .nil) (Tr.node (0) (Tr.node
    (-58538695229721189108894154169511753596667449649033982110) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch2145 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) branch1583
    branch2049) (Tr.node (0) branch1303 branch1774)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch1491 branch1956) (Tr.node
    (0) branch2143 branch1678))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) branch1492 branch1957) (Tr.node
    (0) branch1304 branch1775)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch1398 branch1865) (Tr.node
    (0) branch2144 branch1584))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1074692258617079745058507243185864107471625358827482609004`. -/
def branch2146 : Tr ℤ :=
  (Tr.node (-1074692258617079745058507243185864107471625358827482609004) (Tr.node (0) .nil .nil)
    (Tr.node (0) (Tr.node (-52448870392223541436545425806269173117919400003657472900) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2147 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) branch1586
    branch2051) (Tr.node (0) branch1306 branch1777)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch1400 branch1867) (Tr.node
    (0) branch2146 branch1680))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) branch1494 branch1959) (Tr.node
    (0) branch1210 branch1681)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch1401 branch1868) (Tr.node
    (0) branch2052 branch1587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2148 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-163840483109365558285119727939379021249534743434505700640) .nil .nil)
    (Tr.node (0) (Tr.node (-189525754088218236089399074880786850716873662236117925332) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2149 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) branch1589 branch2054) (Tr.node (0) branch1308 branch1779)) (Tr.node (0)
    (Tr.node (-2295591808169901093544801169377044081918300989064551988306) branch1403 branch1961)
    (Tr.node (0) branch2148 branch1683))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) branch1496 branch1962) (Tr.node
    (0) branch11 branch1780)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch1404 branch1870) (Tr.node
    (0) branch2055 branch1590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1767674177889306607066686664978788137766624894848886889040`. -/
def branch2150 : Tr ℤ :=
  (Tr.node (1767674177889306607066686664978788137766624894848886889040) (Tr.node
    (-157461372702445063664470760725044828673991749692227139720) .nil .nil) (Tr.node (0) (Tr.node
    (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1466208618916443828184675626260329315056014261662847426580`. -/
def branch2151 : Tr ℤ :=
  (Tr.node (1466208618916443828184675626260329315056014261662847426580) (Tr.node
    (285844559842962388521121782146376461777100758877265572810) .nil .nil) (Tr.node (0) (Tr.node
    (-52419342023544923062963290784034486326249220292419030844) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2152 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) branch1498
    branch56) (Tr.node (0) branch1310 branch1782)) (Tr.node (0) (Tr.node (0) branch1406
    branch1872) (Tr.node (0) branch2150 branch1685))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch1499 branch1964) (Tr.node
    (0) branch2151 branch1686)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch1311 branch1873) (Tr.node
    (0) branch2057 branch1592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2153 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11
    branch56)) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch56 branch56)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11 branch56))
    (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch56 branch56))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2154 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch11
    branch56)) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch56 branch56)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch56 branch56))
    (Tr.node (0) (Tr.node (0) branch11 branch56) (Tr.node (0) branch56 branch56))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2155 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch2134 branch2136)
    (Tr.node (0) branch2139 branch2142)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch2145 branch2147)
    (Tr.node (0) branch2149 branch2152))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch2153
    branch2153) (Tr.node (0) branch2153 branch2154)) (Tr.node (0) (Tr.node (0) branch2153
    branch2153) (Tr.node (0) branch2153 branch2154))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `717938660283493073355273809375199760001554586520914601203292`. -/
def branch2156 : Tr ℤ :=
  (Tr.node (717938660283493073355273809375199760001554586520914601203292) (Tr.node
    (719362076712268859801304160928809664067665635853408775447589) .nil .nil) (Tr.node (0)
    (Tr.node (720915765252148546238032664820665733452561844320104095283188) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720049494847044149524163331714955230976283641909069970219316`. -/
def branch2157 : Tr ℤ :=
  (Tr.node (720049494847044149524163331714955230976283641909069970219316) (Tr.node
    (719645486185977853302241614523758402574105223442962631368161) .nil .nil) (Tr.node (0)
    (Tr.node (721821316418247427620685973767301295266722208522411066246775) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch2158 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) branch1596 branch2061)
    (Tr.node (0) branch1316 branch1786)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1969)
    (Tr.node (0) branch2156 branch1691))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1970)
    (Tr.node (0) branch1317 branch1787)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch1878)
    (Tr.node (0) branch2157 branch1692))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723092962371175354880839517438865913225152483778065603784846`. -/
def branch2159 : Tr ℤ :=
  (Tr.node (723092962371175354880839517438865913225152483778065603784846) (Tr.node
    (719656795002414402621571388270230296849583246979418643235264) .nil .nil) (Tr.node (0)
    (Tr.node (722803580923535368282860495520666721122783747153252557320065) .nil .nil) .nil))

end TernaryGoldbach.MinorArcs.SmallG2

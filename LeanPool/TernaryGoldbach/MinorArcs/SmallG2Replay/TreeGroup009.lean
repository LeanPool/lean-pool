/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup007
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup008
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4860 : Tr ℤ :=
  (Tr.node (0) (Tr.node (707304526748971193415637861) (Tr.node (-621890547263681592039800995)
    (Tr.node (-210437710437710437710437710) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859 .nil))) (Tr.node (0)
    (Tr.node (-563063063063063063063063063) (Tr.node (277777777777777777777777777) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (435540069686411149825783972) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868055555555555555555555557`. -/
def branch4861 : Tr ℤ :=
  (Tr.node (868055555555555555555555557) (Tr.node (-591856060606060606060606060) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (440140845070422535211267606) (Tr.node
    (-288683602771362586605080831) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4666
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4862 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-707304526748971193415637861) (Tr.node (448028673835125448028673835)
    (Tr.node (-268817204301075268817204301) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (604838709677419354838709678) (Tr.node (233644859813084112149532710) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (438596491228070175438596491) .nil .nil) (Tr.node (0) branch4456
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4863 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1017720306513409961685823755) (Tr.node (-485751295336787564766839378)
    .nil .nil) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) (Tr.node (0)
    branch4528 .nil))) (Tr.node (0) (Tr.node (-726744186046511627906976744) (Tr.node
    (-324675324675324675324675324) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-301932367149758454106280193) .nil .nil) (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4864 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3757947040448920657710455470) (Tr.node (-1455324646114119798330324650)
    (Tr.node (-1709242724867724867724867727) branch4852 branch4658) (Tr.node (0) branch4853
    branch4660)) (Tr.node (0) (Tr.node (-1364677815570672713529856388) branch4855 branch3892)
    (Tr.node (0) branch4663 branch4857))) (Tr.node (0) (Tr.node (-1824843779192015373867854535)
    (Tr.node (-1146329365079365079365079367) branch4858 branch4453) (Tr.node (0) branch4665
    branch4860)) (Tr.node (0) (Tr.node (0) branch4861 branch4862) (Tr.node (0) branch4669
    branch4863))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-217202432667245873153779322`. -/
def branch4865 : Tr ℤ :=
  (Tr.node (-217202432667245873153779322) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4866 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-735294117647058823529411765) (Tr.node (0) (Tr.node
    (-244379276637341153470185728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-325945241199478487614080834) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-489556135770234986945169713) (Tr.node (209380234505862646566164154) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil .nil) (Tr.node (0) branch4865
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-154320987654320987654320987`. -/
def branch4867 : Tr ℤ :=
  (Tr.node (-154320987654320987654320987) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1032282282282282282282282283`. -/
def branch4868 : Tr ℤ :=
  (Tr.node (-1032282282282282282282282283) (Tr.node (651041666666666666666666667) (Tr.node
    (-505050505050505050505050505) (Tr.node (-248262164846077457795431976) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-219298245614035087719298245) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (385802469135802469135802469) .nil .nil) (Tr.node (0) branch4867 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4869 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-801282051282051282051282052) (Tr.node (-462962962962962962962962962)
    (Tr.node (-274423710208562019758507135) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4501 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (306372549019607843137254901) .nil
    .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4467 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `191131498470948012232415902`. -/
def branch4870 : Tr ℤ :=
  (Tr.node (191131498470948012232415902) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4871 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-651041666666666666666666666) (Tr.node (-497017892644135188866799204)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-500000000000000000000000000) (Tr.node (-281848928974069898534385569) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4870 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-872331691297208538587848935`. -/
def branch4872 : Tr ℤ :=
  (Tr.node (-872331691297208538587848935) (Tr.node (-678294573643410852713178295) (Tr.node
    (462962962962962962962962962) (Tr.node (-254323499491353001017293997) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (545851528384279475982532751) (Tr.node (270562770562770562770562770)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0)
    branch4677 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4873 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-614250614250614250614250614) .nil .nil) (Tr.node (0)
    (Tr.node (344352617079889807162534435) .nil .nil) (Tr.node (0) branch4573 .nil))) (Tr.node
    (0) (Tr.node (558035714285714285714285715) (Tr.node (-316055625790139064475347661) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-325520833333333333333333333) .nil .nil) (Tr.node (0) branch4441
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-221827861579414374445430346`. -/
def branch4874 : Tr ℤ :=
  (Tr.node (-221827861579414374445430346) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1132246376811594202898550726`. -/
def branch4875 : Tr ℤ :=
  (Tr.node (1132246376811594202898550726) (Tr.node (578703703703703703703703704) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-336473755047106325706594885) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-372023809523809523809523810) .nil .nil) (Tr.node (0) (Tr.node
    (-406504065040650406504065040) .nil .nil) (Tr.node (0) branch4874 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4876 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (555555555555555555555555555)
    (Tr.node (-267379679144385026737967914) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-453720508166969147005444646) .nil .nil) (Tr.node (0) branch4471 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4877 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1904674455774692134091581482) (Tr.node (2001687005211441301666865579)
    (Tr.node (-1149533887629125724363819604) branch4866 branch4178) (Tr.node (0) branch4461
    branch4671)) (Tr.node (0) (Tr.node (1704420194003527336860670195) branch4868 branch4465)
    (Tr.node (0) branch4673 branch4869))) (Tr.node (0) (Tr.node (2418726910620707613188816198)
    (Tr.node (1513567138567138567138567141) branch4871 branch4676) (Tr.node (0) branch4872
    branch4873)) (Tr.node (0) (Tr.node (1671523644179894179894179898) branch4875 branch4876)
    (Tr.node (0) branch4680 branch4475))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-148809523809523809523809523`. -/
def branch4878 : Tr ℤ :=
  (Tr.node (-148809523809523809523809523) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-931571815718157181571815720`. -/
def branch4879 : Tr ℤ :=
  (Tr.node (-931571815718157181571815720) (Tr.node (694444444444444444444444444) (Tr.node
    (-493096646942800788954635108) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) (Tr.node (245098039215686274509803921) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-393700787401574803149606299) .nil .nil) (Tr.node (0) branch4878
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-221043324491600353669319186`. -/
def branch4880 : Tr ℤ :=
  (Tr.node (-221043324491600353669319186) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1008064516129032258064516130`. -/
def branch4881 : Tr ℤ :=
  (Tr.node (1008064516129032258064516130) (Tr.node (663481953290870488322717622) (Tr.node
    (469924812030075187969924812) (Tr.node (-162760416666666666666666666) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (320512820512820512820512820) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-516528925619834710743801653) (Tr.node (-285714285714285714285714285) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4880 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-214961306964746345657781599`. -/
def branch4882 : Tr ℤ :=
  (Tr.node (-214961306964746345657781599) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4883 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-959429824561403508771929825) (Tr.node (-632911392405063291139240506)
    .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) (Tr.node (0)
    branch4882 .nil))) (Tr.node (0) (Tr.node (637755102040816326530612245) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4884 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604939) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-331125827814569536423841059) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-505390835579514824797843666) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) (Tr.node (0) branch4560
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-139508928571428571428571428`. -/
def branch4885 : Tr ℤ :=
  (Tr.node (-139508928571428571428571428) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4886 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-779478458049886621315192745) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4885 .nil))) (Tr.node (0)
    (Tr.node (593354430379746835443037974) (Tr.node (238095238095238095238095238) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (429553264604810996563573883) .nil .nil) (Tr.node (0) branch4485
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1128472222222222222222222223`. -/
def branch4887 : Tr ℤ :=
  (Tr.node (1128472222222222222222222223) (Tr.node (-642437591776798825256975037) (Tr.node
    (-517598343685300207039337474) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) (Tr.node (-288350634371395617070357554) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (357142857142857142857142857) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1383377425044091710758377427`. -/
def branch4888 : Tr ℤ :=
  (Tr.node (1383377425044091710758377427) (Tr.node (694444444444444444444444445) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-580495356037151702786377709) .nil .nil) (Tr.node (0) (Tr.node (359195402298850574712643678)
    .nil .nil) (Tr.node (0) branch4691 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4889 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-874681933842239185750636133) (Tr.node (-372023809523809523809523810)
    (Tr.node (231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) .nil .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-324254215304798962386511024) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4890 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1972961551035116276925301822) (Tr.node (-1401423733295078324318090404)
    (Tr.node (1266258818342151675485008821) branch4879 branch4683) (Tr.node (0) branch4477
    branch4684)) (Tr.node (0) (Tr.node (0) branch4881 branch4479) (Tr.node (0) branch4687
    branch4883))) (Tr.node (0) (Tr.node (0) (Tr.node (1345899470899470899470899473) branch4884
    branch4483) (Tr.node (0) branch4689 branch4886)) (Tr.node (0) (Tr.node
    (-1325113378684807256235827667) branch4887 branch4191) (Tr.node (0) branch4888 branch4889))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `181159420289855072463768115`. -/
def branch4891 : Tr ℤ :=
  (Tr.node (181159420289855072463768115) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-916666666666666666666666667`. -/
def branch4892 : Tr ℤ :=
  (Tr.node (-916666666666666666666666667) (Tr.node (739644970414201183431952662) (Tr.node
    (-365497076023391812865497076) (Tr.node (183553597650513950073421439) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-492125984251968503937007874) (Tr.node (-279955207166853303471444568) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4891 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1215277777777777777777777777`. -/
def branch4893 : Tr ℤ :=
  (Tr.node (-1215277777777777777777777777) (Tr.node (-791139240506329113924050633) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-513698630136986301369863013) (Tr.node (-186011904761904761904761904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node (0) branch4438
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1120902906617192331478045765`. -/
def branch4894 : Tr ℤ :=
  (Tr.node (-1120902906617192331478045765) (Tr.node (0) (Tr.node (510204081632653061224489795)
    (Tr.node (192604006163328197226502311) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (336021505376344086021505376) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-263713080168776371308016877) .nil .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `160875160875160875160875160`. -/
def branch4895 : Tr ℤ :=
  (Tr.node (160875160875160875160875160) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4896 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-812647754137115839243498819) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) (Tr.node (0) branch4895 .nil))) (Tr.node (0) .nil
    (Tr.node (0) (Tr.node (-476190476190476190476190476) .nil .nil) (Tr.node (0) branch4448
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-213128729752770673486786018`. -/
def branch4897 : Tr ℤ :=
  (Tr.node (-213128729752770673486786018) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4898 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-617283950617283950617283950)
    (Tr.node (257731958762886597938144329) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch4897 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-469043151969981238273921200) .nil .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4899 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-694444444444444444444444446) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-369276218611521418020679468) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-639931740614334470989761092) (Tr.node (-219298245614035087719298245) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) (Tr.node (0) branch4495
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `188821752265861027190332326`. -/
def branch4900 : Tr ℤ :=
  (Tr.node (188821752265861027190332326) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4901 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (400641025641025641025641026) (Tr.node
    (207986688851913477537437603) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-387596899224806201550387596) .nil .nil) (Tr.node (0) branch4900 .nil))) (Tr.node (0)
    (Tr.node (625000000000000000000000000) (Tr.node (295508274231678486997635933) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch4497
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3216281197278667538190112506`. -/
def branch4902 : Tr ℤ :=
  (Tr.node (-3216281197278667538190112506) (Tr.node (3342629947713478012977552472) (Tr.node
    (2386971479624988396918221480) (Tr.node (0) branch4892 branch4695) (Tr.node (0) branch4697
    branch4698)) (Tr.node (0) (Tr.node (-1273699294532627865961199299) branch4893 branch4195)
    (Tr.node (0) branch4894 branch4896))) (Tr.node (0) (Tr.node (-1664043918116599820860472492)
    (Tr.node (-1277983677747828691224917643) branch4325 branch4702) (Tr.node (0) branch4704
    branch4898)) (Tr.node (0) (Tr.node (0) branch4706 branch4899) (Tr.node (0) branch4707
    branch4901))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1085069444444444444444444445`. -/
def branch4903 : Tr ℤ :=
  (Tr.node (-1085069444444444444444444445) (Tr.node (625000000000000000000000000) (Tr.node
    (370919881305637982195845697) .nil .nil) (Tr.node (0) (Tr.node (308641975308641975308641975)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (452898550724637681159420290) .nil .nil) (Tr.node (0)
    (Tr.node (-394944707740916271721958925) .nil .nil) (Tr.node (0) branch4829 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1088514109347442680776014111`. -/
def branch4904 : Tr ℤ :=
  (Tr.node (1088514109347442680776014111) (Tr.node (0) (Tr.node (504032258064516129032258064)
    (Tr.node (-175070028011204481792717086) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (277777777777777777777777777) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4710 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `118371212121212121212121212`. -/
def branch4905 : Tr ℤ :=
  (Tr.node (118371212121212121212121212) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-892857142857142857142857144`. -/
def branch4906 : Tr ℤ :=
  (Tr.node (-892857142857142857142857144) (Tr.node (0) (Tr.node (-385802469135802469135802469)
    (Tr.node (-249750249750249750249750249) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-469924812030075187969924812) (Tr.node (-286368843069873997709049255) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-405186385737439222042139384) .nil .nil) (Tr.node (0) branch4905
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-215331610680447889750215331`. -/
def branch4907 : Tr ℤ :=
  (Tr.node (-215331610680447889750215331) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4908 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-836374695863746958637469586) (Tr.node (-636132315521628498727735368)
    (Tr.node (-217013888888888888888888888) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-239463601532567049808429118) .nil .nil) (Tr.node (0) branch4907 .nil))) (Tr.node (0)
    (Tr.node (706214689265536723163841807) (Tr.node (297619047619047619047619047) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-479846449136276391554702495) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-219876868953386103781882145`. -/
def branch4909 : Tr ℤ :=
  (Tr.node (-219876868953386103781882145) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `909391534391534391534391535`. -/
def branch4910 : Tr ℤ :=
  (Tr.node (909391534391534391534391535) (Tr.node (0) (Tr.node (-503018108651911468812877263)
    (Tr.node (-154320987654320987654320987) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-332005312084993359893758300) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (262605042016806722689075630) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4909
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4911 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-711697722567287784679089028) (Tr.node (-599520383693045563549160671)
    (Tr.node (224014336917562724014336917) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (434027777777777777777777777) (Tr.node (-312109862671660424469413233) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-458715596330275229357798165) .nil .nil) (Tr.node (0) branch4510
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4912 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1001602564102564102564102565) (Tr.node (0) (Tr.node
    (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (356125356125356125356125356) .nil .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (669642857142857142857142857) .nil .nil) (Tr.node (0) (Tr.node
    (425170068027210884353741496) .nil .nil) (Tr.node (0) branch4335 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4913 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4136031523731085729059791357) (Tr.node (0) (Tr.node
    (-1051239209133945976051239210) branch4903 branch4709) (Tr.node (0) branch4904 branch4502))
    (Tr.node (0) (Tr.node (-1397962640340689121176926057) branch4906 branch4504) (Tr.node (0)
    branch4712 branch4908))) (Tr.node (0) (Tr.node (-2085373805418996670369885193) (Tr.node
    (-1917989417989417989417989420) branch4910 branch4506) (Tr.node (0) branch4507 branch4508))
    (Tr.node (0) (Tr.node (-1563251563251563251563251566) branch4714 branch4911) (Tr.node (0)
    branch4716 branch4912))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-135281385281385281385281385`. -/
def branch4914 : Tr ℤ :=
  (Tr.node (-135281385281385281385281385) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-898692810457516339869281046`. -/
def branch4915 : Tr ℤ :=
  (Tr.node (-898692810457516339869281046) (Tr.node (-733855185909980430528375734) (Tr.node
    (406504065040650406504065040) (Tr.node (-244259892525647288715192965) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-422297297297297297297297297) (Tr.node (-279173646007816862088218872)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-390930414386239249413604378) .nil .nil) (Tr.node (0)
    branch4914 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1157407407407407407407407408`. -/
def branch4916 : Tr ℤ :=
  (Tr.node (1157407407407407407407407408) (Tr.node (-694444444444444444444444444) (Tr.node
    (440140845070422535211267605) (Tr.node (-173611111111111111111111111) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (469924812030075187969924812) (Tr.node (-284252416145537237066515065) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4917 : Tr ℤ :=
  (Tr.node (0) (Tr.node (922309027777777777777777779) (Tr.node (-625782227784730913642052565)
    .nil .nil) (Tr.node (0) (Tr.node (-381388253241800152555301296) .nil .nil) (Tr.node (0)
    branch4642 .nil))) (Tr.node (0) (Tr.node (-488281250000000000000000000) (Tr.node
    (295159386068476977567886658) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-328947368421052631578947368) .nil .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `205761316872427983539094650`. -/
def branch4918 : Tr ℤ :=
  (Tr.node (205761316872427983539094650) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4919 : Tr ℤ :=
  (Tr.node (0) (Tr.node (710227272727272727272727272) (Tr.node (-336021505376344086021505376)
    (Tr.node (236742424242424242424242424) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-329163923633969716919025674) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch4918 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-867346938775510204081632654`. -/
def branch4920 : Tr ℤ :=
  (Tr.node (-867346938775510204081632654) (Tr.node (-620039682539682539682539683) (Tr.node
    (-396825396825396825396825396) .nil .nil) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-545851528384279475982532751) (Tr.node (267094017094017094017094017) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4413
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1041666666666666666666666667`. -/
def branch4921 : Tr ℤ :=
  (Tr.node (1041666666666666666666666667) (Tr.node (0) (Tr.node (-512820512820512820512820512)
    (Tr.node (218531468531468531468531468) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (252016129032258064516129032) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-220458553791887125220458553) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4922 : Tr ℤ :=
  (Tr.node (0) (Tr.node (790550595238095238095238096) (Tr.node (-590318772136953955135773317)
    (Tr.node (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-634517766497461928934010152) (Tr.node (-309597523219814241486068111) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-215610176800344976282880551`. -/
def branch4923 : Tr ℤ :=
  (Tr.node (-215610176800344976282880551) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4924 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-845633456334563345633456335) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) .nil .nil) (Tr.node (0) branch4923 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (281531531531531531531531531) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (459558823529411764705882352) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3183931072596112313683025501`. -/
def branch4925 : Tr ℤ :=
  (Tr.node (-3183931072596112313683025501) (Tr.node (-2036174724804506088836459356) (Tr.node (0)
    (Tr.node (1295194003527336860670194005) branch4915 branch4719) (Tr.node (0) branch4720
    branch4211)) (Tr.node (0) (Tr.node (0) branch4916 branch4515) (Tr.node (0) branch4723
    branch4917))) (Tr.node (0) (Tr.node (2345025679729627098048150684) (Tr.node
    (1579034391534391534391534392) branch4919 branch4725) (Tr.node (0) branch4920 branch4520))
    (Tr.node (0) (Tr.node (-1240079365079365079365079368) branch4921 branch4922) (Tr.node (0)
    branch4728 branch4924))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `201775625504439063761097659`. -/
def branch4926 : Tr ℤ :=
  (Tr.node (201775625504439063761097659) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `848765432098765432098765433`. -/
def branch4927 : Tr ℤ :=
  (Tr.node (848765432098765432098765433) (Tr.node (-612745098039215686274509803) (Tr.node
    (-492610837438423645320197044) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (469924812030075187969924812) (Tr.node
    (-217013888888888888888888888) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4926
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1335903679653679653679653681`. -/
def branch4928 : Tr ℤ :=
  (Tr.node (1335903679653679653679653681) (Tr.node (765931372549019607843137255) (Tr.node
    (496031746031746031746031746) (Tr.node (137061403508771929824561403) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-296384113811499703615886188) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `177683013503909026297085998`. -/
def branch4929 : Tr ℤ :=
  (Tr.node (177683013503909026297085998) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4930 : Tr ℤ :=
  (Tr.node (0) (Tr.node (716145833333333333333333334) (Tr.node (-619578686493184634448574969)
    (Tr.node (238549618320610687022900763) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4929 .nil))) (Tr.node (0) (Tr.node (679347826086956521739130434) (Tr.node
    (306372549019607843137254901) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4528
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4931 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-700815494393476044852191642) (Tr.node (-405844155844155844155844155)
    .nil .nil) (Tr.node (0) (Tr.node (355618776671408250355618776) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (534188034188034188034188034) .nil .nil) (Tr.node (0) (Tr.node
    (416666666666666666666666666) .nil .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1072898295120517342739564964`. -/
def branch4932 : Tr ℤ :=
  (Tr.node (-1072898295120517342739564964) (Tr.node (675154320987654320987654322) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703703) (Tr.node (276854928017718715393133997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (376506024096385542168674698) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-216356555603634790134141064`. -/
def branch4933 : Tr ℤ :=
  (Tr.node (-216356555603634790134141064) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4934 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-483870967741935483870967742) (Tr.node
    (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (372023809523809523809523809) .nil .nil) (Tr.node (0) branch4933 .nil))) (Tr.node (0)
    (Tr.node (672043010752688172043010753) (Tr.node (269687162891046386192017259) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4935 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1375943301780622354785034213) (Tr.node
    (1400049603174603174603174605) branch4927 branch4731) (Tr.node (0) branch4733 branch4091))
    (Tr.node (0) (Tr.node (-1317619959861339171683999273) branch4734 branch4525) (Tr.node (0)
    branch4928 branch4527))) (Tr.node (0) (Tr.node (2510539249737926874316234816) (Tr.node
    (1571160871756109851347946588) branch4350 branch4738) (Tr.node (0) branch4740 branch4930))
    (Tr.node (0) (Tr.node (1780030588624338624338624344) branch4742 branch4931) (Tr.node (0)
    branch4932 branch4934))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-217485863418877772944758590`. -/
def branch4936 : Tr ℤ :=
  (Tr.node (-217485863418877772944758590) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1054067460317460317460317461`. -/
def branch4937 : Tr ℤ :=
  (Tr.node (1054067460317460317460317461) (Tr.node (-739644970414201183431952662) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-326583932070542129327237099) .nil .nil) .nil)) (Tr.node (0) .nil
    (Tr.node (0) (Tr.node (-392156862745098039215686274) .nil .nil) (Tr.node (0) branch4936
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `165343915343915343915343915`. -/
def branch4938 : Tr ℤ :=
  (Tr.node (165343915343915343915343915) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `954861111111111111111111112`. -/
def branch4939 : Tr ℤ :=
  (Tr.node (954861111111111111111111112) (Tr.node (723938223938223938223938224) (Tr.node
    (-506585612968591691995947315) (Tr.node (-248632521133764296369965191) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (512295081967213114754098360) .nil .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4938 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4940 : Tr ℤ :=
  (Tr.node (0) (Tr.node (913742690058479532163742690) (Tr.node (548245614035087719298245614)
    (Tr.node (-274876305662451896646509070) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-262605042016806722689075630) .nil .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1072303921568627450980392158`. -/
def branch4941 : Tr ℤ :=
  (Tr.node (1072303921568627450980392158) (Tr.node (0) (Tr.node (414593698175787728026533996)
    (Tr.node (-161082474226804123711340206) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (305250305250305250305250305) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-502008032128514056224899598) (Tr.node (-282326369282891022021456804) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch4528
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `194099378881987577639751552`. -/
def branch4942 : Tr ℤ :=
  (Tr.node (194099378881987577639751552) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4943 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (385802469135802469135802469)
    (Tr.node (-250626566416040100250626566) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (280583613916947250280583613) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-524475524475524475524475525) (Tr.node (-201612903225806451612903225) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node (0) branch4942
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4944 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-692346424974823766364551864) (Tr.node (493096646942800788954635108)
    (Tr.node (-267809319764327798607391537) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) (Tr.node (-310366232153941651148355058) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4545 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `161917098445595854922279792`. -/
def branch4945 : Tr ℤ :=
  (Tr.node (161917098445595854922279792) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4946 : Tr ℤ :=
  (Tr.node (0) (Tr.node (779478458049886621315192745) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (370370370370370370370370370) .nil .nil) (Tr.node (0) branch4945 .nil))) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) (Tr.node (242248062015503875968992248) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-483091787439613526570048309) .nil .nil) (Tr.node (0) branch4441
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5361112648796287782694308654`. -/
def branch4947 : Tr ℤ :=
  (Tr.node (5361112648796287782694308654) (Tr.node (-2255928701595630883852492062) (Tr.node (0)
    (Tr.node (0) branch4937 branch4745) (Tr.node (0) branch4747 branch4748)) (Tr.node (0)
    (Tr.node (-1259702598988313274027559745) branch4939 branch4539) (Tr.node (0) branch4750
    branch4940))) (Tr.node (0) (Tr.node (2515964199687396568488186427) (Tr.node
    (1555610670194003527336860673) branch4941 branch4752) (Tr.node (0) branch4753 branch4543))
    (Tr.node (0) (Tr.node (-1097883597883597883597883600) branch4943 branch4944) (Tr.node (0)
    branch4755 branch4946))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1178075396825396825396825399`. -/
def branch4948 : Tr ℤ :=
  (Tr.node (-1178075396825396825396825399) (Tr.node (607638888888888888888888889) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-342700479780671692940370116) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-542691751085383502170767004) .nil .nil) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) .nil .nil) (Tr.node (0) branch4757 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-221336874723328906595838866`. -/
def branch4949 : Tr ℤ :=
  (Tr.node (-221336874723328906595838866) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-888625592417061611374407585`. -/
def branch4950 : Tr ℤ :=
  (Tr.node (-888625592417061611374407585) (Tr.node (667735042735042735042735043) (Tr.node
    (480769230769230769230769230) .nil .nil) (Tr.node (0) (Tr.node (306372549019607843137254901)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (250000000000000000000000000) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (303398058252427184466019417) .nil .nil) (Tr.node (0) branch4949
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `179211469534050179211469534`. -/
def branch4951 : Tr ℤ :=
  (Tr.node (179211469534050179211469534) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4952 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4951 .nil))) (Tr.node (0) (Tr.node
    (-706214689265536723163841808) (Tr.node (-321543408360128617363344051) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch4555
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-219780219780219780219780219`. -/
def branch4953 : Tr ℤ :=
  (Tr.node (-219780219780219780219780219) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1165021929824561403508771930`. -/
def branch4954 : Tr ℤ :=
  (Tr.node (1165021929824561403508771930) (Tr.node (644329896907216494845360825) (Tr.node (0)
    (Tr.node (226449275362318840579710144) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (442216981132075471698113208) .nil .nil) (Tr.node (0) (Tr.node (384024577572964669738863287)
    .nil .nil) (Tr.node (0) branch4953 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `160256410256410256410256410`. -/
def branch4955 : Tr ℤ :=
  (Tr.node (160256410256410256410256410) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4956 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4955 .nil))) (Tr.node (0)
    (Tr.node (-685557586837294332723948812) .nil .nil) (Tr.node (0) (Tr.node
    (450450450450450450450450450) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-961538461538461538461538463`. -/
def branch4957 : Tr ℤ :=
  (Tr.node (-961538461538461538461538463) (Tr.node (600137174211248285322359398) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-288850375505488157134604274) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-410172272354388843314191960) .nil .nil) (Tr.node (0) branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4958 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-828598484848484848484848484) (Tr.node (-598802395209580838323353293)
    .nil .nil) (Tr.node (0) (Tr.node (-371195248700816629547141796) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (595238095238095238095238095) (Tr.node (259605399792315680166147455) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (343406593406593406593406593) .nil .nil) (Tr.node (0) branch4558
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `189393939393939393939393939`. -/
def branch4959 : Tr ℤ :=
  (Tr.node (189393939393939393939393939) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4960 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795717592592592592592592595) (Tr.node (459558823529411764705882353)
    (Tr.node (268528464017185821697099892) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4959 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (305250305250305250305250305) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-486854917234664070107108081) .nil .nil) (Tr.node (0)
    branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4961 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2464622763385922031562398341) (Tr.node (-1483860423488906461042683956)
    (Tr.node (-1042097998619737750172532784) branch4364 branch4231) (Tr.node (0) branch4948
    branch4552)) (Tr.node (0) (Tr.node (-2278990299823633156966490302) branch4950 branch4554)
    (Tr.node (0) branch4760 branch4952))) (Tr.node (0) (Tr.node (2816182340307488032112686731)
    (Tr.node (-1157908449575116241782908453) branch4954 branch4234) (Tr.node (0) branch4763
    branch4956)) (Tr.node (0) (Tr.node (2057911706349206349206349208) branch4957 branch4958)
    (Tr.node (0) branch4767 branch4960))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1021241830065359477124183007`. -/
def branch4962 : Tr ℤ :=
  (Tr.node (1021241830065359477124183007) (Tr.node (0) (Tr.node (452079566003616636528028933)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (271444082519001085776330076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (446428571428571428571428572) .nil .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807)
    .nil .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `204081632653061224489795918`. -/
def branch4963 : Tr ℤ :=
  (Tr.node (204081632653061224489795918) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4964 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-786163522012578616352201258) (Tr.node (378787878787878787878787878)
    .nil .nil) (Tr.node (0) (Tr.node (-333111259160559626915389740) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (425170068027210884353741497) (Tr.node (213310580204778156996587030) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) (Tr.node (0) branch4963
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1099484379739156809220503489`. -/
def branch4965 : Tr ℤ :=
  (Tr.node (-1099484379739156809220503489) .nil (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (245821042281219272369714847) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (317258883248730964467005076) .nil .nil) (Tr.node (0) branch4773
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-133547008547008547008547008`. -/
def branch4966 : Tr ℤ :=
  (Tr.node (-133547008547008547008547008) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4967 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-804093567251461988304093568) (Tr.node (0) (Tr.node
    (251004016064257028112449799) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) (Tr.node (0) branch4966 .nil))) (Tr.node (0)
    (Tr.node (651041666666666666666666667) (Tr.node (-208333333333333333333333333) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (394944707740916271721958925) .nil .nil) (Tr.node (0) branch4568
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `164041994750656167979002624`. -/
def branch4968 : Tr ℤ :=
  (Tr.node (164041994750656167979002624) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868055555555555555555555556`. -/
def branch4969 : Tr ℤ :=
  (Tr.node (868055555555555555555555556) (Tr.node (631313131313131313131313131) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (500000000000000000000000000) (Tr.node (234741784037558685446009389) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-396510705789056304520222045) .nil .nil) (Tr.node (0) branch4968
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4970 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-761351052048726467331118495) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (282805429864253393665158371) .nil .nil) (Tr.node (0) branch4597 .nil))) (Tr.node (0)
    (Tr.node (-578703703703703703703703703) (Tr.node (303030303030303030303030303) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-467726847521047708138447146) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-171467764060356652949245541`. -/
def branch4971 : Tr ℤ :=
  (Tr.node (-171467764060356652949245541) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-914634146341463414634146343`. -/
def branch4972 : Tr ℤ :=
  (Tr.node (-914634146341463414634146343) (Tr.node (676406926406926406926406926) (Tr.node
    (427350427350427350427350427) .nil .nil) (Tr.node (0) (Tr.node (-336700336700336700336700336)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-523012552301255230125523013) .nil .nil) (Tr.node
    (0) .nil (Tr.node (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `208855472013366750208855472`. -/
def branch4973 : Tr ℤ :=
  (Tr.node (208855472013366750208855472) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4974 : Tr ℤ :=
  (Tr.node (0) (Tr.node (983796296296296296296296296) (Tr.node (418526785714285714285714286) .nil
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4973
    .nil))) (Tr.node (0) (Tr.node (-714285714285714285714285714) (Tr.node
    (304878048780487804878048780) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (361271676300578034682080924) .nil .nil) (Tr.node (0) branch4576 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4975 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3115013778338955608505194050) (Tr.node (0) (Tr.node
    (1482190098261526832955404385) branch4962 branch4769) (Tr.node (0) branch4770 branch4771))
    (Tr.node (0) (Tr.node (1553797688666109718741297689) branch4964 branch4567) (Tr.node (0)
    branch4965 branch4967))) (Tr.node (0) (Tr.node (-1604547986126933495354547992) (Tr.node
    (1424541170634920634920634922) branch4969 branch4775) (Tr.node (0) branch4777 branch4970))
    (Tr.node (0) (Tr.node (0) branch4972 branch4574) (Tr.node (0) branch4780 branch4974))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1079776422764227642276422765`. -/
def branch4976 : Tr ℤ :=
  (Tr.node (1079776422764227642276422765) (Tr.node (-558035714285714285714285715) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-327868852459016393442622950) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (462962962962962962962962963) (Tr.node (210437710437710437710437710) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) (Tr.node (0) branch4584
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-150966183574879227053140096`. -/
def branch4977 : Tr ℤ :=
  (Tr.node (-150966183574879227053140096) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4978 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-621890547263681592039800996) (Tr.node (487329434697855750487329434)
    (Tr.node (235849056603773584905660377) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-404203718674211802748585286) .nil .nil) (Tr.node (0) branch4977 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-215053763440860215053763440`. -/
def branch4979 : Tr ℤ :=
  (Tr.node (-215053763440860215053763440) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4980 : Tr ℤ :=
  (Tr.node (0) (Tr.node (911458333333333333333333334) (Tr.node (595238095238095238095238095) .nil
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4979 .nil))) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) (Tr.node (293427230046948356807511737) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-478468899521531100478468899) .nil .nil) (Tr.node (0) branch4584
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `210970464135021097046413502`. -/
def branch4981 : Tr ℤ :=
  (Tr.node (210970464135021097046413502) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1000727802037845705967976711`. -/
def branch4982 : Tr ℤ :=
  (Tr.node (-1000727802037845705967976711) (Tr.node (-694444444444444444444444444) (Tr.node
    (-501504513540621865596790371) .nil .nil) (Tr.node (0) (Tr.node (289351851851851851851851851)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-506072874493927125506072874) (Tr.node
    (-283286118980169971671388101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4983 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-621118012422360248447204968) (Tr.node
    (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-379650721336370539104024297) .nil .nil) (Tr.node (0) branch4573 .nil))) (Tr.node (0)
    (Tr.node (-683060109289617486338797814) (Tr.node (-243664717348927875243664717) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4984 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (520833333333333333333333333) .nil
    .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-311526479750778816199376947) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1279884381736233588085439940`. -/
def branch4985 : Tr ℤ :=
  (Tr.node (1279884381736233588085439940) (Tr.node (-685307017543859649122807018) (Tr.node
    (-554938956714761376248612652) (Tr.node (194704049844236760124610591) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-581395348837209302325581395) (Tr.node (289351851851851851851851851)
    .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4986 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2040466115991805894252441638) (Tr.node (-2919687258708640287587656014)
    (Tr.node (-1024284357617690951024284359) branch4976 branch4246) (Tr.node (0) branch4783
    branch4784)) (Tr.node (0) (Tr.node (0) branch4978 branch4583) (Tr.node (0) branch4785
    branch4980))) (Tr.node (0) (Tr.node (-1614648516176529758872713034) (Tr.node
    (1493930905695611577964519145) branch4982 branch4587) (Tr.node (0) branch4588 branch4983))
    (Tr.node (0) (Tr.node (-1344317920404876926616057054) branch4787 branch4984) (Tr.node (0)
    branch4985 branch4594))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `163185378590078328981723237`. -/
def branch4987 : Tr ℤ :=
  (Tr.node (163185378590078328981723237) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1012731481481481481481481483`. -/
def branch4988 : Tr ℤ :=
  (Tr.node (1012731481481481481481481483) (Tr.node (-742574257425742574257425743) (Tr.node
    (462962962962962962962962962) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (326797385620915032679738562) .nil .nil) (Tr.node (0) branch4987 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1056067588325652841781874041`. -/
def branch4989 : Tr ℤ :=
  (Tr.node (-1056067588325652841781874041) (Tr.node (0) (Tr.node (462962962962962962962962962)
    (Tr.node (-171703296703296703296703296) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (321750321750321750321750321) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-214684413911550021468441391`. -/
def branch4990 : Tr ℤ :=
  (Tr.node (-214684413911550021468441391) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4991 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-819830246913580246913580248) (Tr.node (524109014675052410901467505)
    (Tr.node (-179597701149425287356321839) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-383141762452107279693486590) .nil .nil) (Tr.node (0) branch4990 .nil))) (Tr.node (0)
    (Tr.node (657894736842105263157894737) (Tr.node (-320307495195387572069186418) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4601 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-219202104340201665935992985`. -/
def branch4992 : Tr ℤ :=
  (Tr.node (-219202104340201665935992985) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1139322916666666666666666667`. -/
def branch4993 : Tr ℤ :=
  (Tr.node (-1139322916666666666666666667) (Tr.node (-766871165644171779141104295) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-503355704697986577181208054) .nil .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4992 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-932835820895522388059701494`. -/
def branch4994 : Tr ℤ :=
  (Tr.node (-932835820895522388059701494) (Tr.node (578703703703703703703703704) (Tr.node
    (476190476190476190476190476) (Tr.node (208855472013366750208855472) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (390625000000000000000000000) .nil .nil) (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1550099206349206349206349208`. -/
def branch4995 : Tr ℤ :=
  (Tr.node (-1550099206349206349206349208) (Tr.node (791139240506329113924050633) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-352858151023288637967537050) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-577812018489984591679506933) (Tr.node (-186011904761904761904761904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) (Tr.node (0) branch4798
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4996 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-482625482625482625482625483) (Tr.node
    (256937307297019527235354573) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (290697674418604651162790697) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (718390804597701149425287356) (Tr.node (-323624595469255663430420711) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3353877605450335356590162657`. -/
def branch4997 : Tr ℤ :=
  (Tr.node (-3353877605450335356590162657) (Tr.node (0) (Tr.node (-1527026630904747248237552949)
    (Tr.node (-990423717696444969172241903) branch4988 branch4790) (Tr.node (0) branch4791
    branch4598)) (Tr.node (0) (Tr.node (1693121693121693121693121695) branch4989 branch4600)
    (Tr.node (0) branch4388 branch4991))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1684441137566137566137566139) branch4993 branch4794) (Tr.node (0) branch4795 branch4605))
    (Tr.node (0) (Tr.node (1794532627865961199294532632) branch4994 branch4607) (Tr.node (0)
    branch4995 branch4996))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `861528822055137844611528822`. -/
def branch4998 : Tr ℤ :=
  (Tr.node (861528822055137844611528822) (Tr.node (753012048192771084337349397) (Tr.node
    (-495540138751238850346878097) (Tr.node (-153186274509803921568627450) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-328731097961867192636423405) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-355113636363636363636363636) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-857546408393866020984665055`. -/
def branch4999 : Tr ℤ :=
  (Tr.node (-857546408393866020984665055) (Tr.node (718390804597701149425287357) (Tr.node
    (-529100529100529100529100529) (Tr.node (244140625000000000000000000) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) .nil
    (Tr.node (0) .nil (Tr.node (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-221533008418254319893664155`. -/
def branch5000 : Tr ℤ :=
  (Tr.node (-221533008418254319893664155) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1116071428571428571428571430`. -/
def branch5001 : Tr ℤ :=
  (Tr.node (1116071428571428571428571430) (Tr.node (-627240143369175627240143369) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (310559006211180124223602484) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (214776632302405498281786941) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-308641975308641975308641975) .nil .nil) (Tr.node (0) branch5000
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5002 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969698) (Tr.node (477099236641221374045801526)
    (Tr.node (-276395798783858485351022664) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-385505011565150346954510408) .nil .nil) (Tr.node (0) branch4764 .nil))) (Tr.node (0)
    (Tr.node (616776315789473684210526316) .nil .nil) (Tr.node (0) (Tr.node
    (-480307396733909702209414024) .nil .nil) (Tr.node (0) branch4611 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-213949507916131792896876337`. -/
def branch5003 : Tr ℤ :=
  (Tr.node (-213949507916131792896876337) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5004 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-792964244521337946943483276) (Tr.node (-624219725343320848938826466)
    (Tr.node (264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5003 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-318674314850223072020395156) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-473036896877956480605487228) .nil .nil) (Tr.node (0)
    branch4616 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5005 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node
    (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (360750360750360750360750360) .nil .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) (Tr.node (0) branch4401 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5006 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4069793383697298288712473057) (Tr.node (-1331841121046276792785922757)
    (Tr.node (0) branch4998 branch4802) (Tr.node (0) branch4999 branch4610)) (Tr.node (0)
    (Tr.node (1725777116402116402116402119) branch5001 branch4261) (Tr.node (0) branch4807
    branch5002))) (Tr.node (0) (Tr.node (2918512999656025627025232304) (Tr.node
    (-1181782850597283586974308626) branch4398 branch4614) (Tr.node (0) branch4809 branch5004))
    (Tr.node (0) (Tr.node (2060222763347763347763347767) branch4811 branch4812) (Tr.node (0)
    branch4814 branch5005))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5189302838944191799940927961`. -/
def branch5007 : Tr ℤ :=
  (Tr.node (5189302838944191799940927961) (Tr.node (-6709468474204510837969379604) (Tr.node
    (-4877482807583513812648239186) (Tr.node (5871340457954492960874317385) branch4825
    branch4836) (Tr.node (0) branch4850 branch4864)) (Tr.node (0) (Tr.node
    (-4690805827589129588784871191) branch4877 branch4890) (Tr.node (0) branch4902 branch4913)))
    (Tr.node (0) (Tr.node (-6205576533865319014016118949) (Tr.node
    (-4066920623240704422162522904) branch4925 branch4935) (Tr.node (0) branch4947 branch4961))
    (Tr.node (0) (Tr.node (0) branch4975 branch4986) (Tr.node (0) branch4997 branch5006))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `154130702836004932182490752`. -/
def branch5008 : Tr ℤ :=
  (Tr.node (154130702836004932182490752) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5009 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444445) (Tr.node (0) (Tr.node
    (238095238095238095238095238) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (295508274231678486997635933) .nil .nil) (Tr.node (0) branch5008 .nil))) (Tr.node (0)
    (Tr.node (-585937500000000000000000000) (Tr.node (225225225225225225225225225) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4621 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `175808720112517580872011251`. -/
def branch5010 : Tr ℤ :=
  (Tr.node (175808720112517580872011251) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5011 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-600961538461538461538461538) (Tr.node
    (201938610662358642972536348) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-372023809523809523809523809) .nil .nil) (Tr.node (0) branch5010 .nil))) (Tr.node (0)
    (Tr.node (-651041666666666666666666667) (Tr.node (272925764192139737991266375) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1180555555555555555555555556`. -/
def branch5012 : Tr ℤ :=
  (Tr.node (1180555555555555555555555556) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-509510869565217391304347826) .nil .nil) (Tr.node (0) (Tr.node (333333333333333333333333333)
    .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-208333333333333333333333333`. -/
def branch5013 : Tr ℤ :=
  (Tr.node (-208333333333333333333333333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5014 : Tr ℤ :=
  (Tr.node (0) (Tr.node (767543859649122807017543860) (Tr.node (527426160337552742616033755) .nil
    .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch5013
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-446428571428571428571428571) .nil .nil) (Tr.node (0) branch4408
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1190476190476190476190476191`. -/
def branch5015 : Tr ℤ :=
  (Tr.node (1190476190476190476190476191) (Tr.node (749400479616306954436450840) (Tr.node
    (-385802469135802469135802469) (Tr.node (192012288786482334869431643) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-294811320754716981132075471) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4626 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-206953642384105960264900662`. -/
def branch5016 : Tr ℤ :=
  (Tr.node (-206953642384105960264900662) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5017 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-568181818181818181818181818) .nil .nil) (Tr.node (0) .nil
    (Tr.node (0) branch5016 .nil))) (Tr.node (0) (Tr.node (568181818181818181818181818) (Tr.node
    (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (329815303430079155672823218) .nil .nil) (Tr.node (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-212585034013605442176870748`. -/
def branch5018 : Tr ℤ :=
  (Tr.node (-212585034013605442176870748) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5019 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-753837719298245614035087720) (Tr.node (400641025641025641025641026)
    (Tr.node (251509054325955734406438631) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5018 .nil))) (Tr.node (0) (Tr.node (668449197860962566844919786) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-466417910447761194029850746) .nil .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-137061403508771929824561403`. -/
def branch5020 : Tr ℤ :=
  (Tr.node (-137061403508771929824561403) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5021 : Tr ℤ :=
  (Tr.node (0) (Tr.node (616039426523297491039426524) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-367647058823529411764705882) .nil .nil) (Tr.node (0) branch5020 .nil))) (Tr.node (0) .nil
    (Tr.node (0) (Tr.node (-452898550724637681159420289) .nil .nil) (Tr.node (0) branch4415
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1234174225245653817082388511`. -/
def branch5022 : Tr ℤ :=
  (Tr.node (1234174225245653817082388511) (Tr.node (675154320987654320987654322) (Tr.node
    (-548245614035087719298245614) .nil .nil) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) .nil .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) (Tr.node (-297619047619047619047619047) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5023 : Tr ℤ :=
  (Tr.node (0) (Tr.node (972985347985347985347985349) (Tr.node (-478316326530612244897959183)
    (Tr.node (-172176308539944903581267217) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-385802469135802469135802469) .nil .nil) (Tr.node (0) branch4823 .nil))) (Tr.node (0)
    (Tr.node (589622641509433962264150943) (Tr.node (308641975308641975308641975) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4417 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2639521607410707145929688257`. -/
def branch5024 : Tr ℤ :=
  (Tr.node (-2639521607410707145929688257) (Tr.node (0) (Tr.node (-1406511069340016708437761071)
    (Tr.node (-1551477072310405643738977074) branch4818 branch5009) (Tr.node (0) branch4624
    branch5011)) (Tr.node (0) (Tr.node (-1194093088624338624338624342) branch5012 branch5014)
    (Tr.node (0) branch5015 branch4412))) (Tr.node (0) (Tr.node (2488133211817422343738133215)
    (Tr.node (-1209520266439909297052154196) branch4272 branch5017) (Tr.node (0) branch4630
    branch5019)) (Tr.node (0) (Tr.node (1726925338036449147560258675) branch4821 branch5021)
    (Tr.node (0) branch5022 branch5023))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `199362041467304625199362041`. -/
def branch5025 : Tr ℤ :=
  (Tr.node (199362041467304625199362041) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5026 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-775709219858156028368794327) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch5025
    .nil))) (Tr.node (0) (Tr.node (592417061611374407582938388) (Tr.node
    (-236742424242424242424242424) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-437062937062937062937062937) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-824922360248447204968944103`. -/
def branch5027 : Tr ℤ :=
  (Tr.node (-824922360248447204968944103) (Tr.node (708616780045351473922902495) (Tr.node
    (478927203065134099616858237) .nil .nil) (Tr.node (0) (Tr.node (-341530054644808743169398907)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (274725274725274725274725274) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (217013888888888888888888888) .nil .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-868055555555555555555555557`. -/
def branch5028 : Tr ℤ :=
  (Tr.node (-868055555555555555555555557) (Tr.node (578703703703703703703703704) (Tr.node
    (443262411347517730496453900) (Tr.node (-187687687687687687687687687) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (250501002004008016032064128) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-425170068027210884353741496) (Tr.node (274122807017543859649122807) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (386996904024767801857585139) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-209030100334448160535117056`. -/
def branch5029 : Tr ℤ :=
  (Tr.node (-209030100334448160535117056) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5030 : Tr ℤ :=
  (Tr.node (0) (Tr.node (769927536231884057971014494) (Tr.node (555555555555555555555555555)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (304136253041362530413625304) .nil .nil) (Tr.node (0) branch5029 .nil))) (Tr.node (0)
    (Tr.node (568181818181818181818181818) (Tr.node (289351851851851851851851851) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4423 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5031 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047621) (Tr.node (-473484848484848484848484849)
    (Tr.node (-275330396475770925110132158) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-320512820512820512820512820) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) (Tr.node (0) branch4425 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5032 : Tr ℤ :=
  (Tr.node (0) (Tr.node (894360269360269360269360270) (Tr.node (-347222222222222222222222222)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch4829 .nil))) (Tr.node (0) (Tr.node (-679347826086956521739130435) (Tr.node
    (301932367149758454106280193) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-210437710437710437710437710`. -/
def branch5033 : Tr ℤ :=
  (Tr.node (-210437710437710437710437710) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5034 : Tr ℤ :=
  (Tr.node (0) (Tr.node (789141414141414141414141415) (Tr.node (563063063063063063063063063)
    (Tr.node (-268240343347639484978540772) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (641025641025641025641025641) (Tr.node (258799171842650103519668737) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (398089171974522292993630573) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1065009337068160597572362281`. -/
def branch5035 : Tr ℤ :=
  (Tr.node (-1065009337068160597572362281) (Tr.node (0) (Tr.node (510204081632653061224489795)
    (Tr.node (-161498708010335917312661498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (333333333333333333333333333) .nil .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-411184210526315789473684211) (Tr.node (-299043062200956937799043062) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) (Tr.node (0) branch4644
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5036 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2259893136148070953062559213) (Tr.node (2079357959292169818485607960)
    (Tr.node (-998677248677248677248677251) branch4827 branch5026) (Tr.node (0) branch5027
    branch4422)) (Tr.node (0) (Tr.node (0) branch5028 branch5030) (Tr.node (0) branch4636
    branch5031))) (Tr.node (0) (Tr.node (-1493549877463290026957259559) (Tr.node (0) branch4828
    branch4639) (Tr.node (0) branch4641 branch5032)) (Tr.node (0) (Tr.node
    (1901455026455026455026455028) branch4831 branch5034) (Tr.node (0) branch5035 branch4835))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `171467764060356652949245541`. -/
def branch5037 : Tr ℤ :=
  (Tr.node (171467764060356652949245541) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5038 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-723379629629629629629629630) (Tr.node (-560538116591928251121076233)
    (Tr.node (195618153364632237871674491) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (310945273631840796019900497) .nil .nil) (Tr.node (0) branch5037 .nil))) (Tr.node (0)
    (Tr.node (558035714285714285714285715) (Tr.node (-301204819277108433734939759) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5039 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-725210970464135021097046414) (Tr.node (502008032128514056224899598)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0)
    branch4705 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (420875420875420875420875420) .nil .nil) (Tr.node (0)
    branch4433 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-852272727272727272727272728`. -/
def branch5040 : Tr ℤ :=
  (Tr.node (-852272727272727272727272728) (Tr.node (655136268343815513626834381) .nil (Tr.node
    (0) (Tr.node (-333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-390625000000000000000000000) (Tr.node (-284738041002277904328018223) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301204819277108433734939759) .nil .nil) (Tr.node (0) branch4837
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `156445556946182728410513141`. -/
def branch5041 : Tr ℤ :=
  (Tr.node (156445556946182728410513141) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5042 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047620) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (336927223719676549865229110) .nil .nil) (Tr.node (0) branch5041 .nil))) (Tr.node (0)
    (Tr.node (578703703703703703703703704) (Tr.node (162760416666666666666666666) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (425170068027210884353741496) .nil .nil) (Tr.node (0) branch4435
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5043 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (448564593301435406698564593) (Tr.node
    (205930807248764415156507413) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318066157760814249363867684) .nil .nil) (Tr.node (0) branch4840 .nil))) (Tr.node (0)
    (Tr.node (637755102040816326530612245) (Tr.node (308641975308641975308641975) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil) (Tr.node (0) branch4438
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5044 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-801282051282051282051282052) (Tr.node (534188034188034188034188034)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4528 .nil))) (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node
    (287356321839080459770114942) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (422297297297297297297297297) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-210084033613445378151260504`. -/
def branch5045 : Tr ℤ :=
  (Tr.node (-210084033613445378151260504) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5046 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-702711640211640211640211641) (Tr.node (516528925619834710743801652)
    .nil .nil) (Tr.node (0) (Tr.node (-368731563421828908554572271) .nil .nil) (Tr.node (0)
    branch5045 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (340599455040871934604904632) .nil .nil) (Tr.node (0)
    branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2975396189015893273143986470`. -/
def branch5047 : Tr ℤ :=
  (Tr.node (-2975396189015893273143986470) (Tr.node (2963716808383672016504889332) (Tr.node
    (2101064292676134781397939294) (Tr.node (1289682539682539682539682541) branch4287 branch5038)
    (Tr.node (0) branch4648 branch5039)) (Tr.node (0) (Tr.node (1638504864311315924219150029)
    branch5040 branch5042) (Tr.node (0) branch4839 branch5043))) (Tr.node (0) (Tr.node
    (2480141589242466435448891595) (Tr.node (1499744468494468494468494471) branch4843 branch5044)
    (Tr.node (0) branch4655 branch4845)) (Tr.node (0) (Tr.node (-1083437761069340016708437762)
    branch4846 branch5046) (Tr.node (0) branch4293 branch4849))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `154894671623296158612143742`. -/
def branch5048 : Tr ℤ :=
  (Tr.node (154894671623296158612143742) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5049 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-784050179211469534050179212) (Tr.node (-390625000000000000000000000)
    (Tr.node (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-358166189111747851002865329) .nil .nil) (Tr.node (0) branch5048 .nil))) (Tr.node (0)
    (Tr.node (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node
    (420875420875420875420875420) .nil .nil) (Tr.node (0) branch4657 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `185459940652818991097922848`. -/
def branch5050 : Tr ℤ :=
  (Tr.node (185459940652818991097922848) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5051 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (555555555555555555555555555)
    (Tr.node (203252032520325203252032520) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-375375375375375375375375375) .nil .nil) (Tr.node (0) branch5050 .nil))) (Tr.node (0) .nil
    (Tr.node (0) .nil (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1116071428571428571428571429`. -/
def branch5052 : Tr ℤ :=
  (Tr.node (-1116071428571428571428571429) (Tr.node (-602617079889807162534435262) (Tr.node
    (457875457875457875457875457) (Tr.node (216262975778546712802768166) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node (-283446712018140589569160997)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-399361022364217252396166134) .nil .nil) (Tr.node (0)
    branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5053 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) (Tr.node
    (-182215743440233236151603498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0)
    (Tr.node (-612745098039215686274509804) (Tr.node (-305623471882640586797066014) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4452
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5054 : Tr ℤ :=
  (Tr.node (0) (Tr.node (707304526748971193415637861) (Tr.node (-466417910447761194029850747)
    (Tr.node (-210437710437710437710437710) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859 .nil))) (Tr.node (0)
    (Tr.node (-563063063063063063063063063) (Tr.node (277777777777777777777777777) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (435540069686411149825783972) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-205254515599343185550082101`. -/
def branch5055 : Tr ℤ :=
  (Tr.node (-205254515599343185550082101) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1097282347282347282347282349`. -/
def branch5056 : Tr ℤ :=
  (Tr.node (-1097282347282347282347282349) (Tr.node (0) (Tr.node (484496124031007751937984496)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) .nil .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-432525951557093425605536332) .nil .nil) (Tr.node (0) branch4668 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5057 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3757947040448920657710455470) (Tr.node (-1255004133293606977817504138)
    (Tr.node (-1709242724867724867724867727) branch4852 branch5049) (Tr.node (0) branch4853
    branch5051)) (Tr.node (0) (Tr.node (-1166265117157974300831443690) branch4855 branch3892)
    (Tr.node (0) branch4663 branch4857))) (Tr.node (0) (Tr.node (-1765271339104869404368943859)
    (Tr.node (-1146329365079365079365079367) branch5052 branch5053) (Tr.node (0) branch4665
    branch5054)) (Tr.node (0) (Tr.node (0) branch4861 branch4862) (Tr.node (0) branch5056
    branch4863))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5058 : Tr ℤ :=
  (Tr.node (0) (Tr.node (662878787878787878787878788) (Tr.node (-559284116331096196868008948)
    (Tr.node (-198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (266524520255863539445628997) .nil .nil) (Tr.node (0) branch5025 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-300842358604091456077015643) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5059 : Tr ℤ :=
  (Tr.node (0) (Tr.node (813802083333333333333333334) (Tr.node (-390625000000000000000000000)
    (Tr.node (246548323471400394477317554) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-372578241430700447093889716) .nil .nil) (Tr.node (0) branch4878 .nil))) (Tr.node (0)
    (Tr.node (616776315789473684210526316) .nil .nil) (Tr.node (0) (Tr.node
    (425170068027210884353741496) .nil .nil) (Tr.node (0) branch4462 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-844594594594594594594594596`. -/
def branch5060 : Tr ℤ :=
  (Tr.node (-844594594594594594594594596) (Tr.node (651041666666666666666666667) (Tr.node
    (-505050505050505050505050505) (Tr.node (-248262164846077457795431976) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-219298245614035087719298245) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (385802469135802469135802469) .nil .nil) (Tr.node (0) branch4867 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5061 : Tr ℤ :=
  (Tr.node (0) (Tr.node (756766381766381766381766382) (Tr.node (-580046403712296983758700696)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) .nil .nil) (Tr.node (0)
    branch4977 .nil))) (Tr.node (0) (Tr.node (538793103448275862068965517) (Tr.node
    (-306748466257668711656441717) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-277777777777777777777777777) .nil .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5062 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-801282051282051282051282052) (Tr.node (-347222222222222222222222222)
    (Tr.node (-274423710208562019758507135) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4501 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (306372549019607843137254901) .nil
    .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4467 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `155279503105590062111801242`. -/
def branch5063 : Tr ℤ :=
  (Tr.node (155279503105590062111801242) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5064 : Tr ℤ :=
  (Tr.node (0) (Tr.node (736531986531986531986531987) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (314070351758793969849246231) .nil .nil) (Tr.node (0) branch5063 .nil))) (Tr.node (0)
    (Tr.node (548245614035087719298245614) (Tr.node (227686703096539162112932604) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-440917107583774250440917107) .nil .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5065 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-460687960687960687960687961) .nil .nil) (Tr.node (0)
    (Tr.node (344352617079889807162534435) .nil .nil) (Tr.node (0) branch4573 .nil))) (Tr.node
    (0) (Tr.node (558035714285714285714285715) (Tr.node (-316055625790139064475347661) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-325520833333333333333333333) .nil .nil) (Tr.node (0) branch4441
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `192012288786482334869431643`. -/
def branch5066 : Tr ℤ :=
  (Tr.node (192012288786482334869431643) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5067 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (555555555555555555555555555)
    (Tr.node (-267379679144385026737967914) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) (Tr.node (0) branch5066 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-453720508166969147005444646) .nil .nil) (Tr.node (0) branch4471 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `198728139904610492845786963`. -/
def branch5068 : Tr ℤ :=
  (Tr.node (198728139904610492845786963) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1020008942544153811759445564`. -/
def branch5069 : Tr ℤ :=
  (Tr.node (-1020008942544153811759445564) (Tr.node (-771604938271604938271604938) (Tr.node
    (514403292181069958847736625) (Tr.node (193798449612403100775193798) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) (Tr.node (0) branch5068
    .nil))) (Tr.node (0) (Tr.node (-573394495412844036697247706) (Tr.node
    (-224014336917562724014336917) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5070 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1706261757361993721393168784) (Tr.node (2001687005211441301666865579)
    (Tr.node (-951121189216427311665406906) branch4866 branch5058) (Tr.node (0) branch4461
    branch5059)) (Tr.node (0) (Tr.node (1704420194003527336860670195) branch5060 branch5061)
    (Tr.node (0) branch4673 branch5062))) (Tr.node (0) (Tr.node (2253382995276792269273472283)
    (Tr.node (1513567138567138567138567141) branch4871 branch5064) (Tr.node (0) branch4872
    branch5065)) (Tr.node (0) (Tr.node (1671523644179894179894179898) branch4875 branch5067)
    (Tr.node (0) branch5069 branch4475))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5071 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) (Tr.node
    (-183823529411764705882352941) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-270562770562770562770562770) .nil .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0)
    (Tr.node (-595238095238095238095238095) (Tr.node (-302297460701330108827085852) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (328083989501312335958005249) .nil .nil) (Tr.node (0) branch4682
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5072 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-739247311827956989247311829) (Tr.node (578703703703703703703703703)
    (Tr.node (-270855904658721560130010834) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-244140625000000000000000000) .nil .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-595238095238095238095238095) .nil .nil) (Tr.node (0) (Tr.node
    (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5073 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-670077972709551656920077973) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-366032210834553440702781844) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-217013888888888888888888888) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) (Tr.node (0) branch4478
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5074 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-959429824561403508771929825) (Tr.node (-474683544303797468354430380)
    .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) (Tr.node (0)
    branch4882 .nil))) (Tr.node (0) (Tr.node (637755102040816326530612245) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5075 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-600137174211248285322359398) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-331125827814569536423841059) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-505390835579514824797843666) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) (Tr.node (0) branch4560
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `195618153364632237871674491`. -/
def branch5076 : Tr ℤ :=
  (Tr.node (195618153364632237871674491) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5077 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-744047619047619047619047619) (Tr.node (548245614035087719298245614)
    (Tr.node (230627306273062730627306273) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5076 .nil))) (Tr.node (0) (Tr.node (609756097560975609756097560) .nil .nil) (Tr.node
    (0) (Tr.node (-444049733570159857904085257) .nil .nil) (Tr.node (0) branch4482 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5078 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-813802083333333333333333334) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-370370370370370370370370370) .nil .nil) (Tr.node (0) branch4817 .nil))) (Tr.node (0)
    (Tr.node (-644329896907216494845360825) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5079 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1923121040668290120625461312) (Tr.node (-1401423733295078324318090404)
    (Tr.node (1266258818342151675485008821) branch4879 branch5071) (Tr.node (0) branch4477
    branch5072)) (Tr.node (0) (Tr.node (0) branch4881 branch5073) (Tr.node (0) branch4687
    branch5074))) (Tr.node (0) (Tr.node (0) (Tr.node (1345899470899470899470899473) branch5075
    branch5077) (Tr.node (0) branch4689 branch4886)) (Tr.node (0) (Tr.node
    (-1473922902494331065759637190) branch4887 branch5078) (Tr.node (0) branch4888 branch4889))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `992063492063492063492063493`. -/
def branch5080 : Tr ℤ :=
  (Tr.node (992063492063492063492063493) (Tr.node (-659879336349924585218702866) (Tr.node
    (-524109014675052410901467505) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) (Tr.node (0) branch4696 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-211685012701100762066045723`. -/
def branch5081 : Tr ℤ :=
  (Tr.node (-211685012701100762066045723) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5082 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737847222222222222222222222) (Tr.node (558035714285714285714285714)
    .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch5081 .nil))) (Tr.node (0) (Tr.node
    (612745098039215686274509804) (Tr.node (-313676286072772898368883312) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-300480769230769230769230769) .nil .nil) (Tr.node (0) branch4488
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1099537037037037037037037037`. -/
def branch5083 : Tr ℤ :=
  (Tr.node (-1099537037037037037037037037) (Tr.node (-615330520393811533052039382) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-513698630136986301369863013) (Tr.node (-186011904761904761904761904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node (0) branch4438
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-208855472013366750208855472`. -/
def branch5084 : Tr ℤ :=
  (Tr.node (-208855472013366750208855472) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5085 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-662331406551059730250481697) (Tr.node (0) (Tr.node
    (257201646090534979423868312) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5084 .nil))) (Tr.node (0)
    (Tr.node (621890547263681592039800995) (Tr.node (-307503075030750307503075030) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (420875420875420875420875420) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-979344729344729344729344729`. -/
def branch5086 : Tr ℤ :=
  (Tr.node (-979344729344729344729344729) (Tr.node (540123456790123456790123457) (Tr.node
    (-499001996007984031936127744) (Tr.node (-246791707798617966436327739) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (247524752475247524752475247) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-434027777777777777777777777) (Tr.node (-282485875706214689265536723) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5087 : Tr ℤ :=
  (Tr.node (0) (Tr.node (860881542699724517906336088) (Tr.node (-572082379862700228832951945)
    (Tr.node (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4730 .nil))) (Tr.node (0)
    (Tr.node (-446428571428571428571428572) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch4701
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5088 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-462962962962962962962962963)
    (Tr.node (257731958762886597938144329) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch4897 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-469043151969981238273921200) .nil .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-131027253668763102725366876`. -/
def branch5089 : Tr ℤ :=
  (Tr.node (-131027253668763102725366876) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5090 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-694444444444444444444444446) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-369276218611521418020679468) .nil .nil) (Tr.node (0) branch5089 .nil))) (Tr.node (0)
    (Tr.node (-639931740614334470989761092) (Tr.node (-219298245614035087719298245) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) (Tr.node (0) branch4495
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5091 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-740270727580372250423011844) (Tr.node (-551876379690949227373068432)
    (Tr.node (243664717348927875243664717) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4452 .nil))) (Tr.node (0) (Tr.node (576036866359447004608294930) (Tr.node
    (-298685782556750298685782556) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (408496732026143790849673202) .nil .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3030749943433460204610685904`. -/
def branch5092 : Tr ℤ :=
  (Tr.node (-3030749943433460204610685904) (Tr.node (3458370688454218753718293212) (Tr.node
    (2221627564281073053002877565) (Tr.node (0) branch4892 branch4695) (Tr.node (0) branch5080
    branch5082)) (Tr.node (0) (Tr.node (-1273699294532627865961199299) branch5083 branch5085)
    (Tr.node (0) branch4894 branch4896))) (Tr.node (0) (Tr.node (-1614440743513425217685869317)
    (Tr.node (-1081442797244684037136867329) branch5086 branch5087) (Tr.node (0) branch4704
    branch5088)) (Tr.node (0) (Tr.node (0) branch4706 branch5090) (Tr.node (0) branch5091
    branch4901))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5093 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-788288288288288288288288289) (Tr.node (541125541125541125541125541)
    (Tr.node (253036437246963562753036437) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) .nil .nil) (Tr.node (0) branch4813 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-303030303030303030303030303) .nil .nil) .nil) (Tr.node (0) .nil
    (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5094 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-588235294117647058823529411) (Tr.node
    (200000000000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (320512820512820512820512820) .nil .nil) (Tr.node (0) branch4942 .nil))) (Tr.node (0)
    (Tr.node (-631313131313131313131313131) (Tr.node (257201646090534979423868312) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node (0) branch4503
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-144675925925925925925925925`. -/
def branch5095 : Tr ℤ :=
  (Tr.node (-144675925925925925925925925) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1412172011661807580174927115`. -/
def branch5096 : Tr ℤ :=
  (Tr.node (1412172011661807580174927115) (Tr.node (656906906906906906906906908) .nil (Tr.node
    (0) (Tr.node (-350631136044880785413744740) .nil .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (473484848484848484848484849) (Tr.node (-208333333333333333333333333)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-427350427350427350427350427) .nil .nil) (Tr.node (0)
    branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5097 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-836374695863746958637469586) (Tr.node (-477099236641221374045801526)
    (Tr.node (-217013888888888888888888888) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-239463601532567049808429118) .nil .nil) (Tr.node (0) branch4907 .nil))) (Tr.node (0)
    (Tr.node (706214689265536723163841807) (Tr.node (297619047619047619047619047) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-479846449136276391554702495) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `156054931335830212234706616`. -/
def branch5098 : Tr ℤ :=
  (Tr.node (156054931335830212234706616) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5099 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (432525951557093425605536332)
    (Tr.node (-264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-277777777777777777777777777) .nil .nil) (Tr.node (0) branch5098 .nil))) (Tr.node (0)
    (Tr.node (578703703703703703703703704) .nil .nil) (Tr.node (0) (Tr.node
    (-445632798573975044563279857) .nil .nil) (Tr.node (0) branch4505 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `958994708994708994708994710`. -/
def branch5100 : Tr ℤ :=
  (Tr.node (958994708994708994708994710) (Tr.node (744047619047619047619047619) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (555555555555555555555555555) (Tr.node (-212585034013605442176870748) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-421585160202360876897133220) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5101 : Tr ℤ :=
  (Tr.node (0) (Tr.node (912800687285223367697594502) (Tr.node (407608695652173913043478261)
    (Tr.node (205254515599343185550082101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-686813186813186813186813187) (Tr.node (307125307125307125307125307) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `184365781710914454277286135`. -/
def branch5102 : Tr ℤ :=
  (Tr.node (184365781710914454277286135) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5103 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-711697722567287784679089028) (Tr.node (-599520383693045563549160671)
    (Tr.node (224014336917562724014336917) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5102 .nil))) (Tr.node (0) (Tr.node (434027777777777777777777777) (Tr.node
    (-312109862671660424469413233) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-458715596330275229357798165) .nil .nil) (Tr.node (0) branch4510 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1364087301587301587301587301`. -/
def branch5104 : Tr ℤ :=
  (Tr.node (1364087301587301587301587301) (Tr.node (807493540051679586563307494) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (-354609929078014184397163120)
    .nil .nil) (Tr.node (0) branch4808 .nil))) (Tr.node (0) (Tr.node
    (-584112149532710280373831776) (Tr.node (-300120048019207683073229291) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (324675324675324675324675324) .nil .nil) (Tr.node (0) branch4715
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5105 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3836255816346682692482841738) (Tr.node (0) (Tr.node
    (-1188300612642717905875800613) branch4903 branch5093) (Tr.node (0) branch4904 branch4502))
    (Tr.node (0) (Tr.node (-1194710607820363917924893537) branch4906 branch5094) (Tr.node (0)
    branch5096 branch5097))) (Tr.node (0) (Tr.node (-1682397299501314282099261629) (Tr.node
    (-1917989417989417989417989420) branch4910 branch5099) (Tr.node (0) branch5100 branch5101))
    (Tr.node (0) (Tr.node (-1363889521784258626363889525) branch4714 branch5103) (Tr.node (0)
    branch5104 branch4912))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-205676676264911559029206088`. -/
def branch5106 : Tr ℤ :=
  (Tr.node (-205676676264911559029206088) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5107 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-558659217877094972067039106) (Tr.node
    (195312500000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (340136054421768707482993197) .nil .nil) (Tr.node (0) branch5106 .nil))) (Tr.node (0)
    (Tr.node (-586854460093896713615023474) .nil .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch4718 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-211237853823405154203633291`. -/
def branch5108 : Tr ℤ :=
  (Tr.node (-211237853823405154203633291) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5109 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (548245614035087719298245614) (Tr.node
    (-269541778975741239892183288) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5108 .nil))) (Tr.node (0)
    (Tr.node (651041666666666666666666666) (Tr.node (297619047619047619047619047) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (440917107583774250440917107) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1003086419753086419753086421`. -/
def branch5110 : Tr ℤ :=
  (Tr.node (1003086419753086419753086421) (Tr.node (-578703703703703703703703704) (Tr.node
    (440140845070422535211267605) (Tr.node (-173611111111111111111111111) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (469924812030075187969924812) (Tr.node (-284252416145537237066515065) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1085654387541179994010182692`. -/
def branch5111 : Tr ℤ :=
  (Tr.node (-1085654387541179994010182692) (Tr.node (-702811244979919678714859438) (Tr.node
    (505050505050505050505050505) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-294985250737463126843657817) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch4722 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5112 : Tr ℤ :=
  (Tr.node (0) (Tr.node (922309027777777777777777779) (Tr.node (-469336670838548185231539424)
    .nil .nil) (Tr.node (0) (Tr.node (-381388253241800152555301296) .nil .nil) (Tr.node (0)
    branch4642 .nil))) (Tr.node (0) (Tr.node (-488281250000000000000000000) (Tr.node
    (295159386068476977567886658) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-328947368421052631578947368) .nil .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5113 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-794732061762034514078110808) (Tr.node (496031746031746031746031746)
    (Tr.node (218722659667541557305336832) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4959 .nil))) (Tr.node (0) (Tr.node (-496031746031746031746031746) (Tr.node
    (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-440528634361233480176211453) .nil .nil) (Tr.node (0) branch4724 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `159438775510204081632653061`. -/
def branch5114 : Tr ℤ :=
  (Tr.node (159438775510204081632653061) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5115 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil) (Tr.node (0) branch5114
    .nil))) (Tr.node (0) (Tr.node (-670840787119856887298747764) (Tr.node
    (-196540880503144654088050314) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-466853408029878618113912231) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `174703004891684136967155835`. -/
def branch5116 : Tr ℤ :=
  (Tr.node (174703004891684136967155835) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5117 : Tr ℤ :=
  (Tr.node (0) (Tr.node (790550595238095238095238096) (Tr.node (-590318772136953955135773317)
    (Tr.node (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch5116 .nil))) (Tr.node (0)
    (Tr.node (-634517766497461928934010152) (Tr.node (-309597523219814241486068111) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1384755291005291005291005293`. -/
def branch5118 : Tr ℤ :=
  (Tr.node (-1384755291005291005291005293) (Tr.node (-730994152046783625730994152) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (292397660818713450292397660) .nil .nil) (Tr.node (0) branch4966
    .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778) .nil .nil) (Tr.node (0) (Tr.node
    (-428449014567266495287060839) .nil .nil) (Tr.node (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2666525600922347956991839543`. -/
def branch5119 : Tr ℤ :=
  (Tr.node (-2666525600922347956991839543) (Tr.node (-1834561821578699637223556131) (Tr.node (0)
    (Tr.node (1121582892416225749559082894) branch4915 branch5107) (Tr.node (0) branch4720
    branch5109)) (Tr.node (0) (Tr.node (0) branch5110 branch4515) (Tr.node (0) branch5111
    branch5112))) (Tr.node (0) (Tr.node (2345025679729627098048150684) (Tr.node
    (1579034391534391534391534392) branch4919 branch5113) (Tr.node (0) branch4920 branch5115))
    (Tr.node (0) (Tr.node (-1042294554952782800884066710) branch4921 branch5117) (Tr.node (0)
    branch5118 branch4924))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `115740740740740740740740740`. -/
def branch5120 : Tr ℤ :=
  (Tr.node (115740740740740740740740740) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5121 : Tr ℤ :=
  (Tr.node (0) (Tr.node (675154320987654320987654322) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-357398141529664045746962115) .nil .nil) (Tr.node (0) branch5120 .nil))) (Tr.node (0)
    (Tr.node (546647230320699708454810496) (Tr.node (226449275362318840579710144) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (363901018922852983988355167) .nil .nil) (Tr.node (0) branch4730
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1059094809094809094809094811`. -/
def branch5122 : Tr ℤ :=
  (Tr.node (1059094809094809094809094811) (Tr.node (-664388762338648443432042521) (Tr.node
    (-525762355415352260778128286) (Tr.node (231481481481481481481481481) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (538793103448275862068965517) (Tr.node (254065040650406504065040650)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (390625000000000000000000000) .nil .nil) (Tr.node (0)
    branch4732 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5123 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) (Tr.node
    (202922077922077922077922077) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (351617440225035161744022503) .nil .nil) (Tr.node (0) branch4918 .nil))) (Tr.node (0)
    (Tr.node (600961538461538461538461539) (Tr.node (-314267756128221244500314267) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1054067460317460317460317461`. -/
def branch5124 : Tr ℤ :=
  (Tr.node (-1054067460317460317460317461) (Tr.node (-619249823071479122434536448) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-515818431911966987620357634) .nil .nil) (Tr.node (0) (Tr.node
    (-403551251008878127522195318) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5125 : Tr ℤ :=
  (Tr.node (0) (Tr.node (754830917874396135265700483) (Tr.node (-584795321637426900584795321)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0)
    branch4560 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-450045004500450045004500450) .nil .nil) (Tr.node (0)
    branch4524 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063493`. -/
def branch5126 : Tr ℤ :=
  (Tr.node (-992063492063492063492063493) (Tr.node (520833333333333333333333334) (Tr.node
    (-500500500500500500500500500) (Tr.node (205761316872427983539094650) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-282965478211658177702320316) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (368188512518409425625920471) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-207727461570419609472372247`. -/
def branch5127 : Tr ℤ :=
  (Tr.node (-207727461570419609472372247) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5128 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555555) (Tr.node (-574052812858783008036739380)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0)
    branch5127 .nil))) (Tr.node (0) (Tr.node (-609756097560975609756097561) (Tr.node
    (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (332446808510638297872340425) .nil .nil) (Tr.node (0) branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5129 : Tr ℤ :=
  (Tr.node (0) (Tr.node (716145833333333333333333334) (Tr.node (-464684014869888475836431227)
    (Tr.node (238549618320610687022900763) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4929 .nil))) (Tr.node (0) (Tr.node (679347826086956521739130434) (Tr.node
    (306372549019607843137254901) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4528
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `157828282828282828282828282`. -/
def branch5130 : Tr ℤ :=
  (Tr.node (157828282828282828282828282) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5131 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-700815494393476044852191642) (Tr.node (-405844155844155844155844155)
    .nil .nil) (Tr.node (0) (Tr.node (355618776671408250355618776) .nil .nil) (Tr.node (0)
    branch5130 .nil))) (Tr.node (0) (Tr.node (534188034188034188034188034) .nil .nil) (Tr.node
    (0) (Tr.node (416666666666666666666666666) .nil .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-205002050020500205002050020`. -/
def branch5132 : Tr ℤ :=
  (Tr.node (-205002050020500205002050020) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1072898295120517342739564964`. -/
def branch5133 : Tr ℤ :=
  (Tr.node (-1072898295120517342739564964) (Tr.node (675154320987654320987654322) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132 .nil))) (Tr.node (0)
    (Tr.node (578703703703703703703703703) (Tr.node (276854928017718715393133997) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (376506024096385542168674698) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5134 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1375943301780622354785034213) (Tr.node
    (1400049603174603174603174605) branch4927 branch5121) (Tr.node (0) branch5122 branch5123))
    (Tr.node (0) (Tr.node (-1317619959861339171683999273) branch5124 branch5125) (Tr.node (0)
    branch4928 branch4527))) (Tr.node (0) (Tr.node (2510539249737926874316234816) (Tr.node
    (1405816956412194507432602673) branch5126 branch5128) (Tr.node (0) branch4740 branch5129))
    (Tr.node (0) (Tr.node (1780030588624338624338624344) branch4742 branch5131) (Tr.node (0)
    branch5133 branch4934))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `196540880503144654088050314`. -/
def branch5135 : Tr ℤ :=
  (Tr.node (196540880503144654088050314) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5136 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-769569041336851363236587512) (Tr.node (517598343685300207039337474)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) .nil .nil) (Tr.node (0) branch5135 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (289351851851851851851851851) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-435919790758500435919790758) .nil .nil) (Tr.node (0) branch4744 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-811688311688311688311688313`. -/
def branch5137 : Tr ℤ :=
  (Tr.node (-811688311688311688311688313) (Tr.node (-694444444444444444444444444) (Tr.node
    (496031746031746031746031746) (Tr.node (189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (-220458553791887125220458553) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4746 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `781250000000000000000000001`. -/
def branch5138 : Tr ℤ :=
  (Tr.node (781250000000000000000000001) (Tr.node (563063063063063063063063064) (Tr.node
    (-506585612968591691995947315) (Tr.node (-248632521133764296369965191) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (512295081967213114754098360) .nil .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4938 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-208768267223382045929018789`. -/
def branch5139 : Tr ℤ :=
  (Tr.node (-208768267223382045929018789) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5140 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (544662309368191721132897603) (Tr.node
    (-165343915343915343915343915) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-364697301239970824215900802) .nil .nil) (Tr.node (0) branch5139 .nil))) (Tr.node (0)
    (Tr.node (516528925619834710743801653) (Tr.node (-307314074984634296250768285) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil) (Tr.node (0) branch4538
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5141 : Tr ℤ :=
  (Tr.node (0) (Tr.node (913742690058479532163742690) (Tr.node (411184210526315789473684211)
    (Tr.node (-274876305662451896646509070) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-262605042016806722689075630) .nil .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `155472636815920398009950248`. -/
def branch5142 : Tr ℤ :=
  (Tr.node (155472636815920398009950248) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5143 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-263296471827277514481305950) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch5142 .nil))) (Tr.node (0)
    (Tr.node (-605815831987075928917609047) .nil .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5144 : Tr ℤ :=
  (Tr.node (0) (Tr.node (885416666666666666666666667) (Tr.node (-462392108508014796547472256)
    (Tr.node (204248366013071895424836601) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-675675675675675675675675675) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4542 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5145 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-692346424974823766364551864) (Tr.node (493096646942800788954635108)
    (Tr.node (-267809319764327798607391537) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4817 .nil))) (Tr.node (0) (Tr.node (-578703703703703703703703703) (Tr.node
    (-310366232153941651148355058) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4545
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `170415814587593728698023176`. -/
def branch5146 : Tr ℤ :=
  (Tr.node (170415814587593728698023176) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1042023524037912527121160216`. -/
def branch5147 : Tr ℤ :=
  (Tr.node (-1042023524037912527121160216) (Tr.node (789141414141414141414141414) .nil (Tr.node
    (0) (Tr.node (-352360817477096546863988724) .nil .nil) (Tr.node (0) branch5146 .nil)))
    (Tr.node (0) (Tr.node (-576036866359447004608294931) (Tr.node (280583613916947250280583613)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4954634671523116001513374157`. -/
def branch5148 : Tr ℤ :=
  (Tr.node (4954634671523116001513374157) (Tr.node (-2215511300067118244228741327) (Tr.node (0)
    (Tr.node (0) branch4937 branch5136) (Tr.node (0) branch5137 branch4748)) (Tr.node (0)
    (Tr.node (-1259702598988313274027559745) branch5138 branch5140) (Tr.node (0) branch4750
    branch5141))) (Tr.node (0) (Tr.node (2631704940428137309228927167) (Tr.node
    (1410934744268077601410934748) branch4941 branch5143) (Tr.node (0) branch4753 branch5144))
    (Tr.node (0) (Tr.node (-1097883597883597883597883600) branch4943 branch5145) (Tr.node (0)
    branch5147 branch4946))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `180635838150289017341040462`. -/
def branch5149 : Tr ℤ :=
  (Tr.node (180635838150289017341040462) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5150 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-744047619047619047619047619) (Tr.node (470809792843691148775894538)
    (Tr.node (-186011904761904761904761904) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-358422939068100358422939068) .nil .nil) (Tr.node (0) branch5149 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (-302846759539672925499697153) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `199840127897681854516386890`. -/
def branch5151 : Tr ℤ :=
  (Tr.node (199840127897681854516386890) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5152 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-746471226927252985884907709) (Tr.node (-610500610500610500610500610)
    (Tr.node (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5151 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (405844155844155844155844155) .nil .nil) (Tr.node (0) branch4551 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-149521531100478468899521531`. -/
def branch5153 : Tr ℤ :=
  (Tr.node (-149521531100478468899521531) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5154 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-676007866273352999016715832) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch5153
    .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095) (Tr.node
    (-212585034013605442176870748) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-451671183378500451671183378) .nil .nil) (Tr.node (0) branch4553 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5155 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-828598484848484848484848484) (Tr.node (-598802395209580838323353293)
    .nil .nil) (Tr.node (0) (Tr.node (-371195248700816629547141796) .nil .nil) (Tr.node (0)
    branch4675 .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095) (Tr.node
    (259605399792315680166147455) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (343406593406593406593406593) .nil .nil) (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5156 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2414782253019095875262557831) (Tr.node (-1279612057475834565617847355)
    (Tr.node (-1177967563837129054520358870) branch4364 branch5150) (Tr.node (0) branch4948
    branch5152)) (Tr.node (0) (Tr.node (-2163249559082892416225749562) branch4950 branch5154)
    (Tr.node (0) branch4760 branch4952))) (Tr.node (0) (Tr.node (2671506414381562106186760806)
    (Tr.node (-1157908449575116241782908453) branch4954 branch4234) (Tr.node (0) branch4763
    branch4956)) (Tr.node (0) (Tr.node (2057911706349206349206349208) branch4957 branch5155)
    (Tr.node (0) branch4767 branch4960))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `154320987654320987654320987`. -/
def branch5157 : Tr ℤ :=
  (Tr.node (154320987654320987654320987) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5158 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-765529308836395450568678916) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5157 .nil))) (Tr.node (0) (Tr.node (551470588235294117647058823) .nil .nil) (Tr.node
    (0) (Tr.node (-435161009573542210617928633) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-211416490486257928118393234`. -/
def branch5159 : Tr ℤ :=
  (Tr.node (-211416490486257928118393234) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5160 : Tr ℤ :=
  (Tr.node (0) (Tr.node (835298742138364779874213837) (Tr.node (-603136308805790108564535585)
    (Tr.node (148809523809523809523809523) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) (Tr.node (0) branch5159 .nil))) (Tr.node (0)
    (Tr.node (543478260869565217391304348) (Tr.node (300480769230769230769230769) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4564 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5161 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-611460517120894479385045423) (Tr.node (378787878787878787878787878)
    .nil .nil) (Tr.node (0) (Tr.node (-333111259160559626915389740) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (425170068027210884353741497) (Tr.node (213310580204778156996587030) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) (Tr.node (0) branch4963
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-208594075928243637880684188`. -/
def branch5162 : Tr ℤ :=
  (Tr.node (-208594075928243637880684188) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5163 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (-580720092915214866434378629)
    (Tr.node (-265251989389920424403183023) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5162 .nil))) (Tr.node (0) (Tr.node (-558035714285714285714285714) (Tr.node
    (-306936771025168815224063842) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4566 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-204498977505112474437627811`. -/
def branch5164 : Tr ℤ :=
  (Tr.node (-204498977505112474437627811) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1027243048519644264325115391`. -/
def branch5165 : Tr ℤ :=
  (Tr.node (-1027243048519644264325115391) (Tr.node (672043010752688172043010753) (Tr.node
    (520833333333333333333333333) (Tr.node (215331610680447889750215331) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) (Tr.node (0) branch5164
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (402576489533011272141706924) .nil .nil) (Tr.node (0) branch4779
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5166 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3081944995270172539722125267) (Tr.node (0) (Tr.node
    (1333380574452003023431594862) branch4962 branch5158) (Tr.node (0) branch4770 branch5160))
    (Tr.node (0) (Tr.node (1553797688666109718741297689) branch5161 branch5163) (Tr.node (0)
    branch4965 branch4967))) (Tr.node (0) (Tr.node (-1553107656908826499469774329) (Tr.node
    (1424541170634920634920634922) branch4969 branch4775) (Tr.node (0) branch4777 branch4970))
    (Tr.node (0) (Tr.node (0) branch4972 branch4574) (Tr.node (0) branch5165 branch4974))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `200320512820512820512820512`. -/
def branch5167 : Tr ℤ :=
  (Tr.node (200320512820512820512820512) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5168 : Tr ℤ :=
  (Tr.node (0) (Tr.node (833333333333333333333333334) (Tr.node (537634408602150537634408602)
    (Tr.node (239463601532567049808429118) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5167 .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095) (Tr.node
    (251762336354481369587109768) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-438212094653812445223488168) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `159033078880407124681933842`. -/
def branch5169 : Tr ℤ :=
  (Tr.node (159033078880407124681933842) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5170 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-741639697950377562028047467) (Tr.node (456204379562043795620437956)
    (Tr.node (-217013888888888888888888888) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-283446712018140589569160997) .nil .nil) (Tr.node (0) branch5169 .nil))) (Tr.node (0)
    (Tr.node (-663716814159292035398230089) .nil .nil) (Tr.node (0) (Tr.node
    (-464252553389043639740018570) .nil .nil) (Tr.node (0) branch4580 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `197005516154452324665090622`. -/
def branch5171 : Tr ℤ :=
  (Tr.node (197005516154452324665090622) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5172 : Tr ℤ :=
  (Tr.node (0) (Tr.node (776681286549707602339181287) (Tr.node (-434027777777777777777777777)
    .nil .nil) (Tr.node (0) (Tr.node (-366300366300366300366300366) .nil .nil) (Tr.node (0)
    branch5171 .nil))) (Tr.node (0) (Tr.node (-628140703517587939698492462) (Tr.node
    (269396551724137931034482758) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (337837837837837837837837837) .nil .nil) (Tr.node (0) branch4582 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5173 : Tr ℤ :=
  (Tr.node (0) (Tr.node (911458333333333333333333334) (Tr.node (446428571428571428571428572) .nil
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4979 .nil))) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) (Tr.node (293427230046948356807511737) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-478468899521531100478468899) .nil .nil) (Tr.node (0) branch4584
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1000727802037845705967976711`. -/
def branch5174 : Tr ℤ :=
  (Tr.node (-1000727802037845705967976711) (Tr.node (-578703703703703703703703704) (Tr.node
    (-501504513540621865596790371) .nil .nil) (Tr.node (0) (Tr.node (289351851851851851851851851)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-506072874493927125506072874) (Tr.node
    (-283286118980169971671388101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-135869565217391304347826086`. -/
def branch5175 : Tr ℤ :=
  (Tr.node (-135869565217391304347826086) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5176 : Tr ℤ :=
  (Tr.node (0) (Tr.node (759548611111111111111111112) (Tr.node (0) (Tr.node
    (219876868953386103781882145) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) (Tr.node (0) branch5175 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (410509031198686371100164203) .nil .nil) (Tr.node (0) branch4586 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5177 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-465838509316770186335403726) (Tr.node
    (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-379650721336370539104024297) .nil .nil) (Tr.node (0) branch4573 .nil))) (Tr.node (0)
    (Tr.node (-683060109289617486338797814) (Tr.node (-243664717348927875243664717) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-160875160875160875160875160`. -/
def branch5178 : Tr ℤ :=
  (Tr.node (-160875160875160875160875160) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5179 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (520833333333333333333333333) .nil
    .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0) branch5178
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-311526479750778816199376947) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4528
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1279884381736233588085439940`. -/
def branch5180 : Tr ℤ :=
  (Tr.node (1279884381736233588085439940) (Tr.node (-685307017543859649122807018) (Tr.node
    (-554938956714761376248612652) (Tr.node (194704049844236760124610591) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0) (Tr.node
    (-581395348837209302325581395) (Tr.node (289351851851851851851851851) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5181 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2371153946679636582083129468) (Tr.node (-2919687258708640287587656014)
    (Tr.node (-1157831366164699498032831367) branch4976 branch5168) (Tr.node (0) branch4783
    branch5170)) (Tr.node (0) (Tr.node (0) branch4978 branch5172) (Tr.node (0) branch4785
    branch5173))) (Tr.node (0) (Tr.node (-1576795537147080141187801231) (Tr.node
    (1493930905695611577964519145) branch5174 branch5176) (Tr.node (0) branch4588 branch5177))
    (Tr.node (0) (Tr.node (-1495284103979756153669197150) branch4787 branch5179) (Tr.node (0)
    branch5180 branch4594))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `190985485103132161955691367`. -/
def branch5182 : Tr ℤ :=
  (Tr.node (190985485103132161955691367) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5183 : Tr ℤ :=
  (Tr.node (0) (Tr.node (826719576719576719576719577) (Tr.node (-562429696287964004499437570)
    .nil .nil) (Tr.node (0) (Tr.node (-356887937187723054960742326) .nil .nil) (Tr.node (0)
    branch5182 .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node
    (-301750150875075437537718768) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-284090909090909090909090909) .nil .nil) (Tr.node (0) branch4789 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-211774671749258788648877594`. -/
def branch5184 : Tr ℤ :=
  (Tr.node (-211774671749258788648877594) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5185 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (566893424036281179138321995) (Tr.node
    (-270416441319632233639805300) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch5184
    .nil))) (Tr.node (0) (Tr.node (657894736842105263157894736) .nil .nil) (Tr.node (0) (Tr.node
    (-462534690101757631822386679) .nil .nil) (Tr.node (0) branch4597 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-864055299539170506912442398`. -/
def branch5186 : Tr ℤ :=
  (Tr.node (-864055299539170506912442398) (Tr.node (0) (Tr.node (462962962962962962962962962)
    (Tr.node (-171703296703296703296703296) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (321750321750321750321750321) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5187 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (437062937062937062937062937)
    (Tr.node (-265816055289739500265816055) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch5120 .nil))) (Tr.node (0)
    (Tr.node (-623960066555740432612312812) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch4599
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5188 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-819830246913580246913580248) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-383141762452107279693486590) .nil .nil) (Tr.node (0) branch4990 .nil))) (Tr.node (0)
    (Tr.node (657894736842105263157894737) (Tr.node (-320307495195387572069186418) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4601 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1139322916666666666666666667`. -/
def branch5189 : Tr ℤ :=
  (Tr.node (-1139322916666666666666666667) (Tr.node (-596455351056578050443081119) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-503355704697986577181208054) .nil .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4992 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-207555002075550020755500207`. -/
def branch5190 : Tr ℤ :=
  (Tr.node (-207555002075550020755500207) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5191 : Tr ℤ :=
  (Tr.node (0) (Tr.node (701121794871794871794871795) (Tr.node (476190476190476190476190476)
    (Tr.node (-263574064312071692145492883) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5190 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (286368843069873997709049255) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (424448217317487266553480475) .nil .nil) (Tr.node (0) branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `153562653562653562653562653`. -/
def branch5192 : Tr ℤ :=
  (Tr.node (153562653562653562653562653) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1550099206349206349206349208`. -/
def branch5193 : Tr ℤ :=
  (Tr.node (-1550099206349206349206349208) (Tr.node (791139240506329113924050633) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-352858151023288637967537050) .nil .nil) (Tr.node (0) branch5192 .nil))) (Tr.node (0)
    (Tr.node (-577812018489984591679506933) (Tr.node (-186011904761904761904761904) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) (Tr.node (0) branch4798
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2811016982636743542711613829`. -/
def branch5194 : Tr ℤ :=
  (Tr.node (-2811016982636743542711613829) (Tr.node (0) (Tr.node (-1327664589437442623038190908)
    (Tr.node (-990423717696444969172241903) branch4988 branch5183) (Tr.node (0) branch4791
    branch5185)) (Tr.node (0) (Tr.node (1693121693121693121693121695) branch5186 branch5187)
    (Tr.node (0) branch4388 branch5188))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1510830026455026455026455028) branch5189 branch5191) (Tr.node (0) branch4795 branch4605))
    (Tr.node (0) (Tr.node (1910273368606701940035273372) branch4994 branch4607) (Tr.node (0)
    branch5193 branch4996))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `176928520877565463552724699`. -/
def branch5195 : Tr ℤ :=
  (Tr.node (176928520877565463552724699) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5196 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (434027777777777777777777778)
    .nil .nil) (Tr.node (0) (Tr.node (-376222723852520692249811888) .nil .nil) (Tr.node (0)
    branch5195 .nil))) (Tr.node (0) (Tr.node (625000000000000000000000000) (Tr.node
    (-315457413249211356466876971) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (248015873015873015873015873) .nil .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5197 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-680019782393669634025717113) (Tr.node (-588928150765606595995288574)
    (Tr.node (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (275330396475770925110132158) .nil .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) (Tr.node (298685782556750298685782556) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5198 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) (Tr.node (0) branch4501
    .nil))) (Tr.node (0) (Tr.node (525210084033613445378151261) (Tr.node
    (-297441998810232004759071980) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch4806 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-208246563931695127030403998`. -/
def branch5199 : Tr ℤ :=
  (Tr.node (-208246563931695127030403998) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5200 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (-446428571428571428571428571)
    (Tr.node (198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-363108206245461147421931735) .nil .nil) (Tr.node (0) branch5199 .nil))) (Tr.node (0)
    (Tr.node (-615763546798029556650246306) (Tr.node (254841997961264016309887869) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4613 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5201 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-792964244521337946943483276) (Tr.node (-468164794007490636704119850)
    (Tr.node (264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5003 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-318674314850223072020395156) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-473036896877956480605487228) .nil .nil) (Tr.node (0)
    branch4616 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `158227848101265822784810126`. -/
def branch5202 : Tr ℤ :=
  (Tr.node (158227848101265822784810126) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5203 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-713914849428868120456905506) (Tr.node (0) (Tr.node
    (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-371747211895910780669144981) .nil .nil) (Tr.node (0) branch5202 .nil))) (Tr.node (0)
    (Tr.node (-649913344887348353552859618) (Tr.node (-212585034013605442176870748) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (400641025641025641025641025) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-929002091792789467208071861`. -/
def branch5204 : Tr ℤ :=
  (Tr.node (-929002091792789467208071861) (Tr.node (-757575757575757575757575758) (Tr.node
    (508130081300813008130081300) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4878 .nil))) (Tr.node (0) (Tr.node
    (-504032258064516129032258064) (Tr.node (-300300300300300300300300300) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (360750360750360750360750360) .nil .nil) (Tr.node (0) branch4813
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5205 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4185534124438039029453213797) (Tr.node (-1331841121046276792785922757)
    (Tr.node (0) branch4998 branch4802) (Tr.node (0) branch4999 branch5196)) (Tr.node (0)
    (Tr.node (1725777116402116402116402119) branch5001 branch5197) (Tr.node (0) branch5198
    branch5002))) (Tr.node (0) (Tr.node (2757637838780864751864357144) (Tr.node
    (-1181782850597283586974308626) branch4398 branch5200) (Tr.node (0) branch4809 branch5201))
    (Tr.node (0) (Tr.node (1910701232247284878863826236) branch4811 branch5203) (Tr.node (0)
    branch5204 branch5005))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `7371142078999769997597571528`. -/
def branch5206 : Tr ℤ :=
  (Tr.node (7371142078999769997597571528) (Tr.node (-5583809575300933545491741784) (Tr.node
    (-5181214224403200949087813149) (Tr.node (5971794685767211339630431989) branch5024
    branch5036) (Tr.node (0) branch5047 branch5057)) (Tr.node (0) (Tr.node
    (-4141002035177810295745148046) branch5070 branch5079) (Tr.node (0) branch5092 branch5105)))
    (Tr.node (0) (Tr.node (-5843937944240738411947066307) (Tr.node
    (-4008054835474660901643299060) branch5119 branch5134) (Tr.node (0) branch5148 branch5156))
    (Tr.node (0) (Tr.node (0) branch5166 branch5181) (Tr.node (0) branch5194 branch5205))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-790550595238095238095238098`. -/
def branch5207 : Tr ℤ :=
  (Tr.node (-790550595238095238095238098) (Tr.node (694444444444444444444444444) (Tr.node
    (490196078431372549019607843) (Tr.node (-252016129032258064516129032) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4413 .nil))) (Tr.node (0) (Tr.node
    (-459558823529411764705882352) (Tr.node (240847784200385356454720616) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch4623
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5208 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-450721153846153846153846154) (Tr.node
    (201938610662358642972536348) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-372023809523809523809523809) .nil .nil) (Tr.node (0) branch5010 .nil))) (Tr.node (0)
    (Tr.node (-651041666666666666666666667) (Tr.node (272925764192139737991266375) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-123274161735700197238658777`. -/
def branch5209 : Tr ℤ :=
  (Tr.node (-123274161735700197238658777) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1041666666666666666666666668`. -/
def branch5210 : Tr ℤ :=
  (Tr.node (1041666666666666666666666668) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0) branch5209
    .nil))) (Tr.node (0) (Tr.node (-509510869565217391304347826) .nil .nil) (Tr.node (0) (Tr.node
    (333333333333333333333333333) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5211 : Tr ℤ :=
  (Tr.node (0) (Tr.node (603070175438596491228070176) (Tr.node (527426160337552742616033755) .nil
    .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch5013
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-446428571428571428571428571) .nil .nil) (Tr.node (0) branch4408
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `187969924812030075187969924`. -/
def branch5212 : Tr ℤ :=
  (Tr.node (187969924812030075187969924) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1190476190476190476190476191`. -/
def branch5213 : Tr ℤ :=
  (Tr.node (1190476190476190476190476191) (Tr.node (749400479616306954436450840) (Tr.node
    (-385802469135802469135802469) (Tr.node (192012288786482334869431643) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch5212
    .nil))) (Tr.node (0) (Tr.node (520833333333333333333333333) (Tr.node
    (-294811320754716981132075471) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4626
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-196540880503144654088050314`. -/
def branch5214 : Tr ℤ :=
  (Tr.node (-196540880503144654088050314) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-954861111111111111111111112`. -/
def branch5215 : Tr ℤ :=
  (Tr.node (-954861111111111111111111112) (Tr.node (-588037634408602150537634409) (Tr.node
    (-372023809523809523809523809) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch5214
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-199044585987261146496815286`. -/
def branch5216 : Tr ℤ :=
  (Tr.node (-199044585987261146496815286) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1074735449735449735449735450`. -/
def branch5217 : Tr ℤ :=
  (Tr.node (1074735449735449735449735450) (Tr.node (0) (Tr.node (-512295081967213114754098360)
    (Tr.node (-177556818181818181818181818) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5216 .nil))) (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node
    (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (304136253041362530413625304) .nil .nil) (Tr.node (0) branch4820 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2756409169515494860473500361`. -/
def branch5218 : Tr ℤ :=
  (Tr.node (-2756409169515494860473500361) (Tr.node (0) (Tr.node (-1546019997911445279866332499)
    (Tr.node (-1551477072310405643738977074) branch4818 branch5009) (Tr.node (0) branch5207
    branch5208)) (Tr.node (0) (Tr.node (-1194093088624338624338624342) branch5210 branch5211)
    (Tr.node (0) branch5213 branch4412))) (Tr.node (0) (Tr.node (2333812224163101356083812228)
    (Tr.node (-1209520266439909297052154196) branch5215 branch5017) (Tr.node (0) branch4630
    branch5019)) (Tr.node (0) (Tr.node (1582249412110523221634332750) branch5217 branch5021)
    (Tr.node (0) branch5022 branch5023))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5219 : Tr ℤ :=
  (Tr.node (0) (Tr.node (540123456790123456790123457) (Tr.node (368731563421828908554572271)
    (Tr.node (-245098039215686274509803921) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-393081761006289308176100628) .nil .nil) (Tr.node (0) branch4826 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-868055555555555555555555557`. -/
def branch5220 : Tr ℤ :=
  (Tr.node (-868055555555555555555555557) (Tr.node (578703703703703703703703704) (Tr.node
    (443262411347517730496453900) (Tr.node (-187687687687687687687687687) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (250501002004008016032064128) .nil .nil) (Tr.node (0) branch4448
    .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (274122807017543859649122807) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (386996904024767801857585139) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `152625152625152625152625152`. -/
def branch5221 : Tr ℤ :=
  (Tr.node (152625152625152625152625152) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1356792717086834733893557425`. -/
def branch5222 : Tr ℤ :=
  (Tr.node (1356792717086834733893557425) (Tr.node (762195121951219512195121951) (Tr.node
    (407166123778501628664495114) .nil .nil) (Tr.node (0) (Tr.node (304878048780487804878048780)
    .nil .nil) (Tr.node (0) branch5221 .nil))) (Tr.node (0) (Tr.node
    (-564759036144578313253012048) .nil .nil) (Tr.node (0) (Tr.node
    (-425170068027210884353741496) .nil .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `180375180375180375180375180`. -/
def branch5223 : Tr ℤ :=
  (Tr.node (180375180375180375180375180) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-808189655172413793103448276`. -/
def branch5224 : Tr ℤ :=
  (Tr.node (-808189655172413793103448276) (Tr.node (0) (Tr.node (-500000000000000000000000000)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch5223 .nil))) (Tr.node (0)
    (Tr.node (-504032258064516129032258064) (Tr.node (-204248366013071895424836601) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5225 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-636574074074074074074074074) (Tr.node (-372023809523809523809523809)
    (Tr.node (248015873015873015873015873) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-361271676300578034682080924) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-608766233766233766233766234) (Tr.node (228519195612431444241316270) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch4638
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-202265372168284789644012944`. -/
def branch5226 : Tr ℤ :=
  (Tr.node (-202265372168284789644012944) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1152544351073762838468720824`. -/
def branch5227 : Tr ℤ :=
  (Tr.node (1152544351073762838468720824) (Tr.node (0) (Tr.node (-534188034188034188034188034)
    (Tr.node (-255102040816326530612244897) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) .nil .nil) (Tr.node (0) branch5226 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-293427230046948356807511737) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-419463087248322147651006711) .nil .nil) (Tr.node (0) branch4640 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `149700598802395209580838323`. -/
def branch5228 : Tr ℤ :=
  (Tr.node (149700598802395209580838323) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1171875000000000000000000001`. -/
def branch5229 : Tr ℤ :=
  (Tr.node (-1171875000000000000000000001) (Tr.node (-639619883040935672514619883) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (308641975308641975308641975) .nil .nil) (Tr.node (0) branch5228 .nil))) (Tr.node (0)
    (Tr.node (-526685393258426966292134832) (Tr.node (-198412698412698412698412698) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-408496732026143790849673202) .nil .nil) (Tr.node (0) branch4642
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5230 : Tr ℤ :=
  (Tr.node (0) (Tr.node (789141414141414141414141415) (Tr.node (422297297297297297297297298)
    (Tr.node (-268240343347639484978540772) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (641025641025641025641025641) (Tr.node (258799171842650103519668737) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (398089171974522292993630573) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5231 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1958484957135725274050213535) (Tr.node (2079357959292169818485607960)
    (Tr.node (-1128885582010582010582010584) branch5219 branch5026) (Tr.node (0) branch5027
    branch4422)) (Tr.node (0) (Tr.node (0) branch5220 branch5030) (Tr.node (0) branch5222
    branch5031))) (Tr.node (0) (Tr.node (-1493549877463290026957259559) (Tr.node (0) branch5224
    branch5225) (Tr.node (0) branch5227 branch5032)) (Tr.node (0) (Tr.node
    (2025462962962962962962962964) branch5229 branch5230) (Tr.node (0) branch5035 branch4835))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5232 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-656906906906906906906906908) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch5020 .nil))) (Tr.node (0)
    (Tr.node (-535714285714285714285714286) .nil .nil) (Tr.node (0) (Tr.node
    (-412541254125412541254125412) .nil .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5233 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-725210970464135021097046414) (Tr.node (376506024096385542168674699)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0)
    branch4705 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (420875420875420875420875420) .nil .nil) (Tr.node (0)
    branch4433 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-203252032520325203252032520`. -/
def branch5234 : Tr ℤ :=
  (Tr.node (-203252032520325203252032520) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1106532356532356532356532358`. -/
def branch5235 : Tr ℤ :=
  (Tr.node (-1106532356532356532356532358) (Tr.node (-707928802588996763754045308) (Tr.node
    (-541125541125541125541125541) (Tr.node (-198412698412698412698412698) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5234 .nil))) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (277777777777777777777777777) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (369822485207100591715976331) .nil .nil) (Tr.node (0) branch4651
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `147579693034238488783943329`. -/
def branch5236 : Tr ℤ :=
  (Tr.node (147579693034238488783943329) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1120780590717299578059071730`. -/
def branch5237 : Tr ℤ :=
  (Tr.node (1120780590717299578059071730) (Tr.node (-592818428184281842818428185) (Tr.node (0)
    (Tr.node (205254515599343185550082101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (288018433179723502304147465) .nil .nil) (Tr.node (0) branch5236 .nil))) (Tr.node (0)
    (Tr.node (-372023809523809523809523810) (Tr.node (211505922165820642978003384) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) (Tr.node (0) branch4842
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5238 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-629578754578754578754578756) (Tr.node (534188034188034188034188034)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4528 .nil))) (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node
    (287356321839080459770114942) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (422297297297297297297297297) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-201938610662358642972536348`. -/
def branch5239 : Tr ℤ :=
  (Tr.node (-201938610662358642972536348) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5240 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-531914893617021276595744680) (Tr.node
    (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-344352617079889807162534435) .nil .nil) (Tr.node (0) branch5239 .nil))) (Tr.node (0)
    (Tr.node (-548245614035087719298245614) (Tr.node (243664717348927875243664717) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (313283208020050125313283208) .nil .nil) (Tr.node (0) branch4654
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1005116959064327485380116959`. -/
def branch5241 : Tr ℤ :=
  (Tr.node (1005116959064327485380116959) (Tr.node (-634057971014492753623188407) (Tr.node
    (490196078431372549019607843) (Tr.node (231910946196660482374768089) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) .nil (Tr.node (0) (Tr.node (338753387533875338753387533) .nil .nil)
    (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5242 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-702711640211640211640211641) (Tr.node (387396694214876033057851239)
    .nil .nil) (Tr.node (0) (Tr.node (-368731563421828908554572271) .nil .nil) (Tr.node (0)
    branch5045 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (340599455040871934604904632) .nil .nil) (Tr.node (0)
    branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3602094569620523877774591098`. -/
def branch5243 : Tr ℤ :=
  (Tr.node (-3602094569620523877774591098) (Tr.node (3087724744891608524441397268) (Tr.node
    (2101064292676134781397939294) (Tr.node (1289682539682539682539682541) branch4287 branch5038)
    (Tr.node (0) branch5232 branch5233)) (Tr.node (0) (Tr.node (1638504864311315924219150029)
    branch5040 branch5042) (Tr.node (0) branch5235 branch5043))) (Tr.node (0) (Tr.node
    (2480141589242466435448891595) (Tr.node (1341916185666185666185666189) branch5237 branch5238)
    (Tr.node (0) branch5240 branch4845)) (Tr.node (0) (Tr.node (-1220499164578111946532999165)
    branch5241 branch5242) (Tr.node (0) branch4293 branch4849))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `163398692810457516339869281`. -/
def branch5244 : Tr ℤ :=
  (Tr.node (163398692810457516339869281) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-939207650273224043715846995`. -/
def branch5245 : Tr ℤ :=
  (Tr.node (-939207650273224043715846995) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (299760191846522781774580335) .nil .nil) (Tr.node (0) branch5244 .nil))) (Tr.node (0)
    (Tr.node (-496031746031746031746031746) (Tr.node (-280898876404494382022471910) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4851 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-201288244766505636070853462`. -/
def branch5246 : Tr ℤ :=
  (Tr.node (-201288244766505636070853462) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-843253968253968253968253970`. -/
def branch5247 : Tr ℤ :=
  (Tr.node (-843253968253968253968253970) (Tr.node (612745098039215686274509805) (Tr.node
    (438596491228070175438596491) (Tr.node (-253549695740365111561866125) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node (0) branch5246
    .nil))) (Tr.node (0) (Tr.node (541125541125541125541125541) (Tr.node
    (281531531531531531531531531) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5248 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (416666666666666666666666667)
    (Tr.node (203252032520325203252032520) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-375375375375375375375375375) .nil .nil) (Tr.node (0) branch5050 .nil))) (Tr.node (0) .nil
    (Tr.node (0) .nil (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-203915171288743882544861337`. -/
def branch5249 : Tr ℤ :=
  (Tr.node (-203915171288743882544861337) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1151895943562610229276895945`. -/
def branch5250 : Tr ℤ :=
  (Tr.node (1151895943562610229276895945) (Tr.node (771604938271604938271604938) (Tr.node
    (-545851528384279475982532751) .nil .nil) (Tr.node (0) (Tr.node (291375291375291375291375291)
    .nil .nil) (Tr.node (0) branch5249 .nil))) (Tr.node (0) (Tr.node
    (-568181818181818181818181818) (Tr.node (-234962406015037593984962406) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4662
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063493`. -/
def branch5251 : Tr ℤ :=
  (Tr.node (-992063492063492063492063493) (Tr.node (-602617079889807162534435262) (Tr.node
    (457875457875457875457875457) (Tr.node (216262975778546712802768166) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5066 .nil))) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (-283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-399361022364217252396166134) .nil .nil) (Tr.node (0) branch4651
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `108506944444444444444444444`. -/
def branch5252 : Tr ℤ :=
  (Tr.node (108506944444444444444444444) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1258116883116883116883116884`. -/
def branch5253 : Tr ℤ :=
  (Tr.node (1258116883116883116883116884) (Tr.node (-694444444444444444444444445) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-346260387811634349030470914) .nil .nil) (Tr.node (0) branch5252 .nil))) (Tr.node (0)
    (Tr.node (483247422680412371134020618) (Tr.node (-200320512820512820512820512) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4664 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-200000000000000000000000000`. -/
def branch5254 : Tr ℤ :=
  (Tr.node (-200000000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `702711640211640211640211642`. -/
def branch5255 : Tr ℤ :=
  (Tr.node (702711640211640211640211642) (Tr.node (-591856060606060606060606060) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) (Tr.node (0) branch5254 .nil))) (Tr.node (0) (Tr.node
    (440140845070422535211267606) (Tr.node (-288683602771362586605080831) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4666 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-907888407888407888407888410`. -/
def branch5256 : Tr ℤ :=
  (Tr.node (-907888407888407888407888410) (Tr.node (0) (Tr.node (484496124031007751937984496)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) .nil .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-432525951557093425605536332) .nil .nil) (Tr.node (0) branch4668 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5257 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3618438111877492086281884042) (Tr.node (-1255004133293606977817504138)
    (Tr.node (-1709242724867724867724867727) branch5245 branch5049) (Tr.node (0) branch5247
    branch5248)) (Tr.node (0) (Tr.node (-1166265117157974300831443690) branch4855 branch3892)
    (Tr.node (0) branch5250 branch4857))) (Tr.node (0) (Tr.node (-1765271339104869404368943859)
    (Tr.node (-1146329365079365079365079367) branch5251 branch5053) (Tr.node (0) branch5253
    branch5054)) (Tr.node (0) (Tr.node (0) branch5255 branch4862) (Tr.node (0) branch5256
    branch4863))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5258 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-571895424836601307189542484) (Tr.node (0) (Tr.node
    (-244379276637341153470185728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-325945241199478487614080834) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-489556135770234986945169713) (Tr.node (209380234505862646566164154) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil .nil) (Tr.node (0) branch4865
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-200481154771451483560545308`. -/
def branch5259 : Tr ℤ :=
  (Tr.node (-200481154771451483560545308) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-798872180451127819548872183`. -/
def branch5260 : Tr ℤ :=
  (Tr.node (-798872180451127819548872183) (Tr.node (0) (Tr.node (434027777777777777777777777)
    (Tr.node (189107413010590015128593040) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-340136054421768707482993197) .nil .nil) (Tr.node (0) branch5259 .nil))) (Tr.node (0)
    (Tr.node (504032258064516129032258064) (Tr.node (-231481481481481481481481481) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-197941409342834520981789390`. -/
def branch5261 : Tr ℤ :=
  (Tr.node (-197941409342834520981789390) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-844594594594594594594594596`. -/
def branch5262 : Tr ℤ :=
  (Tr.node (-844594594594594594594594596) (Tr.node (651041666666666666666666667) (Tr.node
    (-505050505050505050505050505) (Tr.node (-248262164846077457795431976) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) .nil .nil) (Tr.node (0) branch5261
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil) (Tr.node (0) branch4867
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5263 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-542534722222222222222222222) (Tr.node (-497017892644135188866799204)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0)
    branch4528 .nil))) (Tr.node (0) (Tr.node (-500000000000000000000000000) (Tr.node
    (-281848928974069898534385569) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4870
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-872331691297208538587848935`. -/
def branch5264 : Tr ℤ :=
  (Tr.node (-872331691297208538587848935) (Tr.node (-678294573643410852713178295) (Tr.node
    (462962962962962962962962962) (Tr.node (-254323499491353001017293997) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4732 .nil))) (Tr.node (0) (Tr.node
    (545851528384279475982532751) (Tr.node (270562770562770562770562770) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4677
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-130208333333333333333333333`. -/
def branch5265 : Tr ℤ :=
  (Tr.node (-130208333333333333333333333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1132246376811594202898550726`. -/
def branch5266 : Tr ℤ :=
  (Tr.node (1132246376811594202898550726) (Tr.node (578703703703703703703703704) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-336473755047106325706594885) .nil .nil) (Tr.node (0) branch5265
    .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) .nil .nil) (Tr.node (0) (Tr.node
    (-406504065040650406504065040) .nil .nil) (Tr.node (0) branch4874 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5267 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (416666666666666666666666667)
    (Tr.node (-267379679144385026737967914) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) (Tr.node (0) branch5066 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-453720508166969147005444646) .nil .nil) (Tr.node (0) branch4471 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5268 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1860582745016314709047489771) (Tr.node (2001687005211441301666865579)
    (Tr.node (-951121189216427311665406906) branch5258 branch5058) (Tr.node (0) branch5260
    branch5059)) (Tr.node (0) (Tr.node (1704420194003527336860670195) branch5262 branch5061)
    (Tr.node (0) branch4673 branch5062))) (Tr.node (0) (Tr.node (2377390931784728777209980219)
    (Tr.node (1372801372801372801372801376) branch5263 branch5064) (Tr.node (0) branch5264
    branch5065)) (Tr.node (0) (Tr.node (1671523644179894179894179898) branch5266 branch5267)
    (Tr.node (0) branch5069 branch4475))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-196078431372549019607843137`. -/
def branch5269 : Tr ℤ :=
  (Tr.node (-196078431372549019607843137) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-931571815718157181571815720`. -/
def branch5270 : Tr ℤ :=
  (Tr.node (-931571815718157181571815720) (Tr.node (540123456790123456790123457) (Tr.node
    (-493096646942800788954635108) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch5269 .nil)))
    (Tr.node (0) (Tr.node (-408496732026143790849673202) (Tr.node (245098039215686274509803921)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-393700787401574803149606299) .nil .nil) (Tr.node (0)
    branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `150784077201447527141133896`. -/
def branch5271 : Tr ℤ :=
  (Tr.node (150784077201447527141133896) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5272 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil) (Tr.node (0) branch5271
    .nil))) (Tr.node (0) (Tr.node (506756756756756756756756757) (Tr.node
    (-181159420289855072463768115) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-414593698175787728026533996) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5273 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-739247311827956989247311829) (Tr.node (434027777777777777777777778)
    (Tr.node (-270855904658721560130010834) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-244140625000000000000000000) .nil .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-595238095238095238095238095) .nil .nil) (Tr.node (0) (Tr.node
    (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1008064516129032258064516130`. -/
def branch5274 : Tr ℤ :=
  (Tr.node (1008064516129032258064516130) (Tr.node (663481953290870488322717622) (Tr.node
    (469924812030075187969924812) (Tr.node (-162760416666666666666666666) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (320512820512820512820512820) .nil .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (-516528925619834710743801653) (Tr.node
    (-285714285714285714285714285) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4880
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `178062678062678062678062678`. -/
def branch5275 : Tr ℤ :=
  (Tr.node (178062678062678062678062678) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1074735449735449735449735450`. -/
def branch5276 : Tr ℤ :=
  (Tr.node (1074735449735449735449735450) (Tr.node (-718390804597701149425287357) (Tr.node
    (452898550724637681159420289) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) .nil .nil) (Tr.node (0) branch5275
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-425894378194207836456558773) .nil .nil) (Tr.node (0) branch4686
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5277 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (548245614035087719298245614)
    (Tr.node (230627306273062730627306273) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5076 .nil))) (Tr.node (0) (Tr.node (609756097560975609756097560) .nil .nil) (Tr.node
    (0) (Tr.node (-444049733570159857904085257) .nil .nil) (Tr.node (0) branch4482 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `185185185185185185185185185`. -/
def branch5278 : Tr ℤ :=
  (Tr.node (185185185185185185185185185) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1039873780837636259323006312`. -/
def branch5279 : Tr ℤ :=
  (Tr.node (-1039873780837636259323006312) (Tr.node (738770685579196217494089835) (Tr.node
    (-535331905781584582441113490) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch5278 .nil)))
    (Tr.node (0) (Tr.node (459558823529411764705882353) (Tr.node (283446712018140589569160997)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-288018433179723502304147465) .nil .nil) (Tr.node (0)
    branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-199840127897681854516386890`. -/
def branch5280 : Tr ℤ :=
  (Tr.node (-199840127897681854516386890) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1128472222222222222222222223`. -/
def branch5281 : Tr ℤ :=
  (Tr.node (1128472222222222222222222223) (Tr.node (-642437591776798825256975037) (Tr.node
    (-517598343685300207039337474) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) .nil .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-473484848484848484848484848) (Tr.node
    (-288350634371395617070357554) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1244488536155202821869488539`. -/
def branch5282 : Tr ℤ :=
  (Tr.node (1244488536155202821869488539) (Tr.node (694444444444444444444444445) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-580495356037151702786377709) .nil .nil) (Tr.node (0) (Tr.node (359195402298850574712643678)
    .nil .nil) (Tr.node (0) branch4691 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5283 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2080949323496572948908289594) (Tr.node (-1208522498727177089750189170)
    (Tr.node (1374765762786596119929453265) branch5270 branch5071) (Tr.node (0) branch5272
    branch5273)) (Tr.node (0) (Tr.node (0) branch5274 branch5073) (Tr.node (0) branch5276
    branch5074))) (Tr.node (0) (Tr.node (0) (Tr.node (1345899470899470899470899473) branch5075
    branch5277) (Tr.node (0) branch5279 branch4886)) (Tr.node (0) (Tr.node
    (-1473922902494331065759637190) branch5281 branch5078) (Tr.node (0) branch5282 branch4889))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-916666666666666666666666667`. -/
def branch5284 : Tr ℤ :=
  (Tr.node (-916666666666666666666666667) (Tr.node (616370808678500986193293885) (Tr.node
    (-365497076023391812865497076) (Tr.node (183553597650513950073421439) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-492125984251968503937007874) (Tr.node (-279955207166853303471444568) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4891 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `186011904761904761904761904`. -/
def branch5285 : Tr ℤ :=
  (Tr.node (186011904761904761904761904) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `992063492063492063492063493`. -/
def branch5286 : Tr ℤ :=
  (Tr.node (992063492063492063492063493) (Tr.node (-659879336349924585218702866) (Tr.node
    (-524109014675052410901467505) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) .nil .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) (Tr.node (0) branch4696
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5287 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737847222222222222222222222) (Tr.node (418526785714285714285714286)
    .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch5081 .nil))) (Tr.node (0) (Tr.node
    (612745098039215686274509804) (Tr.node (-313676286072772898368883312) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-300480769230769230769230769) .nil .nil) (Tr.node (0) branch4488
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `169376693766937669376693766`. -/
def branch5288 : Tr ℤ :=
  (Tr.node (169376693766937669376693766) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1120902906617192331478045765`. -/
def branch5289 : Tr ℤ :=
  (Tr.node (-1120902906617192331478045765) (Tr.node (0) (Tr.node (510204081632653061224489795)
    (Tr.node (192604006163328197226502311) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (336021505376344086021505376) .nil .nil) (Tr.node (0) branch5288 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-263713080168776371308016877) .nil .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5290 : Tr ℤ :=
  (Tr.node (0) (Tr.node (731749311294765840220385675) (Tr.node (-572082379862700228832951945)
    (Tr.node (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4730 .nil))) (Tr.node (0)
    (Tr.node (-446428571428571428571428572) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch4701
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1213972431077694235588972431`. -/
def branch5291 : Tr ℤ :=
  (Tr.node (1213972431077694235588972431) (Tr.node (639619883040935672514619883) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4686 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node
    (-325520833333333333333333333) .nil .nil) (Tr.node (0) branch4703 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-199521149241819632881085395`. -/
def branch5292 : Tr ℤ :=
  (Tr.node (-199521149241819632881085395) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `837053571428571428571428573`. -/
def branch5293 : Tr ℤ :=
  (Tr.node (837053571428571428571428573) (Tr.node (-672043010752688172043010752) (Tr.node
    (449640287769784172661870503) .nil .nil) (Tr.node (0) (Tr.node (-337381916329284750337381916)
    .nil .nil) (Tr.node (0) branch5292 .nil))) (Tr.node (0) (Tr.node
    (-525210084033613445378151261) .nil .nil) (Tr.node (0) (Tr.node
    (-284090909090909090909090909) .nil .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3299039564793257003003975524`. -/
def branch5294 : Tr ℤ :=
  (Tr.node (-3299039564793257003003975524) (Tr.node (3316647332445148458933712714) (Tr.node
    (2063799281452790224720049283) (Tr.node (0) branch5284 branch4695) (Tr.node (0) branch5286
    branch5287)) (Tr.node (0) (Tr.node (-1273699294532627865961199299) branch5083 branch5085)
    (Tr.node (0) branch5289 branch4896))) (Tr.node (0) (Tr.node (-1422428454726942882816437674)
    (Tr.node (-1081442797244684037136867329) branch5086 branch5290) (Tr.node (0) branch5291
    branch5088)) (Tr.node (0) (Tr.node (0) branch5293 branch5090) (Tr.node (0) branch5091
    branch4901))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `147232037691401648998822143`. -/
def branch5295 : Tr ℤ :=
  (Tr.node (147232037691401648998822143) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1085069444444444444444444445`. -/
def branch5296 : Tr ℤ :=
  (Tr.node (-1085069444444444444444444445) (Tr.node (625000000000000000000000000) (Tr.node
    (370919881305637982195845697) .nil .nil) (Tr.node (0) (Tr.node (308641975308641975308641975)
    .nil .nil) (Tr.node (0) branch5295 .nil))) (Tr.node (0) (Tr.node
    (452898550724637681159420290) .nil .nil) (Tr.node (0) (Tr.node (-394944707740916271721958925)
    .nil .nil) (Tr.node (0) branch4829 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `176056338028169014084507042`. -/
def branch5297 : Tr ℤ :=
  (Tr.node (176056338028169014084507042) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1088514109347442680776014111`. -/
def branch5298 : Tr ℤ :=
  (Tr.node (1088514109347442680776014111) (Tr.node (0) (Tr.node (504032258064516129032258064)
    (Tr.node (-175070028011204481792717086) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5297 .nil))) (Tr.node (0)
    (Tr.node (473484848484848484848484849) (Tr.node (277777777777777777777777777) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4710 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-892857142857142857142857144`. -/
def branch5299 : Tr ℤ :=
  (Tr.node (-892857142857142857142857144) (Tr.node (0) (Tr.node (-385802469135802469135802469)
    (Tr.node (-249750249750249750249750249) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4445 .nil))) (Tr.node (0) (Tr.node (-469924812030075187969924812) (Tr.node
    (-286368843069873997709049255) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-405186385737439222042139384) .nil .nil) (Tr.node (0) branch4905 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5300 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-441176470588235294117647059) (Tr.node
    (200000000000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (320512820512820512820512820) .nil .nil) (Tr.node (0) branch4942 .nil))) (Tr.node (0)
    (Tr.node (-631313131313131313131313131) (Tr.node (257201646090534979423868312) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node (0) branch4503
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1270448655652737285390346617`. -/
def branch5301 : Tr ℤ :=
  (Tr.node (1270448655652737285390346617) (Tr.node (656906906906906906906906908) .nil (Tr.node
    (0) (Tr.node (-350631136044880785413744740) .nil .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (473484848484848484848484849) (Tr.node (-208333333333333333333333333)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-427350427350427350427350427) .nil .nil) (Tr.node (0)
    branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-197628458498023715415019762`. -/
def branch5302 : Tr ℤ :=
  (Tr.node (-197628458498023715415019762) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `909391534391534391534391535`. -/
def branch5303 : Tr ℤ :=
  (Tr.node (909391534391534391534391535) (Tr.node (0) (Tr.node (-503018108651911468812877263)
    (Tr.node (-154320987654320987654320987) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-332005312084993359893758300) .nil .nil) (Tr.node (0) branch5302 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (262605042016806722689075630) .nil .nil) .nil) (Tr.node (0) .nil
    (Tr.node (0) branch4909 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-202757502027575020275750202`. -/
def branch5304 : Tr ℤ :=
  (Tr.node (-202757502027575020275750202) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `958994708994708994708994710`. -/
def branch5305 : Tr ℤ :=
  (Tr.node (958994708994708994708994710) (Tr.node (744047619047619047619047619) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5304 .nil))) (Tr.node (0) (Tr.node (555555555555555555555555555) (Tr.node
    (-212585034013605442176870748) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-421585160202360876897133220) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5306 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-711697722567287784679089028) (Tr.node (-449640287769784172661870504)
    (Tr.node (224014336917562724014336917) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5102 .nil))) (Tr.node (0) (Tr.node (434027777777777777777777777) (Tr.node
    (-312109862671660424469413233) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-458715596330275229357798165) .nil .nil) (Tr.node (0) branch4510 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1199613617376775271512113617`. -/
def branch5307 : Tr ℤ :=
  (Tr.node (1199613617376775271512113617) (Tr.node (807493540051679586563307494) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (-354609929078014184397163120)
    .nil .nil) (Tr.node (0) branch4808 .nil))) (Tr.node (0) (Tr.node
    (-584112149532710280373831776) (Tr.node (-300120048019207683073229291) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (324675324675324675324675324) .nil .nil) (Tr.node (0) branch4715
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5308 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4068770697299063644863794118) (Tr.node (0) (Tr.node
    (-1188300612642717905875800613) branch5296 branch5093) (Tr.node (0) branch5298 branch4502))
    (Tr.node (0) (Tr.node (-1004161827332559039876113050) branch5299 branch5300) (Tr.node (0)
    branch5301 branch5097))) (Tr.node (0) (Tr.node (-1682397299501314282099261629) (Tr.node
    (-1917989417989417989417989420) branch5303 branch5099) (Tr.node (0) branch5305 branch5101))
    (Tr.node (0) (Tr.node (-1363889521784258626363889525) branch4714 branch5306) (Tr.node (0)
    branch5307 branch4912))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `150240384615384615384615384`. -/
def branch5309 : Tr ℤ :=
  (Tr.node (150240384615384615384615384) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1081194196428571428571428573`. -/
def branch5310 : Tr ℤ :=
  (Tr.node (1081194196428571428571428573) (Tr.node (607638888888888888888888889) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (319284802043422733077905491) .nil .nil) (Tr.node (0) branch5309 .nil))) (Tr.node (0)
    (Tr.node (443262411347517730496453901) (Tr.node (217013888888888888888888888) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (359195402298850574712643678) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5311 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (411184210526315789473684211) (Tr.node
    (-269541778975741239892183288) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5108 .nil))) (Tr.node (0)
    (Tr.node (651041666666666666666666666) (Tr.node (297619047619047619047619047) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (440917107583774250440917107) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `190548780487804878048780487`. -/
def branch5312 : Tr ℤ :=
  (Tr.node (190548780487804878048780487) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1003086419753086419753086421`. -/
def branch5313 : Tr ℤ :=
  (Tr.node (1003086419753086419753086421) (Tr.node (-578703703703703703703703704) (Tr.node
    (440140845070422535211267605) (Tr.node (-173611111111111111111111111) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) (Tr.node (0) branch5312
    .nil))) (Tr.node (0) (Tr.node (469924812030075187969924812) (Tr.node
    (-284252416145537237066515065) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4609
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5314 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-652896486229819563152896486) .nil (Tr.node (0) (Tr.node
    (-363636363636363636363636363) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-617792421746293245469522241) (Tr.node (229779411764705882352941176) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-446827524575513851653261840) .nil .nil) (Tr.node (0) branch4514
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5315 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (-336021505376344086021505376)
    (Tr.node (236742424242424242424242424) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-329163923633969716919025674) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch4918 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-201694231544977813634530052`. -/
def branch5316 : Tr ℤ :=
  (Tr.node (-201694231544977813634530052) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-867346938775510204081632654`. -/
def branch5317 : Tr ℤ :=
  (Tr.node (-867346938775510204081632654) (Tr.node (-620039682539682539682539683) (Tr.node
    (-396825396825396825396825396) .nil .nil) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) (Tr.node (0) branch5316 .nil))) (Tr.node (0)
    (Tr.node (-545851528384279475982532751) (Tr.node (267094017094017094017094017) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4413
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-199123855037833532457188371`. -/
def branch5318 : Tr ℤ :=
  (Tr.node (-199123855037833532457188371) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1041666666666666666666666667`. -/
def branch5319 : Tr ℤ :=
  (Tr.node (1041666666666666666666666667) (Tr.node (0) (Tr.node (-512820512820512820512820512)
    (Tr.node (218531468531468531468531468) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (252016129032258064516129032) .nil .nil) (Tr.node (0) branch5318 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (-220458553791887125220458553) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5320 : Tr ℤ :=
  (Tr.node (0) (Tr.node (790550595238095238095238096) (Tr.node (-442739079102715466351829988)
    (Tr.node (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch5116 .nil))) (Tr.node (0)
    (Tr.node (-634517766497461928934010152) (Tr.node (-309597523219814241486068111) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2474954719696294317145096248`. -/
def branch5321 : Tr ℤ :=
  (Tr.node (-2474954719696294317145096248) (Tr.node (-1642549532792217302354124488) (Tr.node (0)
    (Tr.node (1121582892416225749559082894) branch4915 branch5107) (Tr.node (0) branch5310
    branch5311)) (Tr.node (0) (Tr.node (0) branch5313 branch5314) (Tr.node (0) branch5111
    branch5112))) (Tr.node (0) (Tr.node (2200349753803701172122224759) (Tr.node
    (1413690476190476190476190477) branch5315 branch5113) (Tr.node (0) branch5317 branch5115))
    (Tr.node (0) (Tr.node (-1042294554952782800884066710) branch5319 branch5320) (Tr.node (0)
    branch5118 branch4924))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-201045436268596702854845195`. -/
def branch5322 : Tr ℤ :=
  (Tr.node (-201045436268596702854845195) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1059094809094809094809094811`. -/
def branch5323 : Tr ℤ :=
  (Tr.node (1059094809094809094809094811) (Tr.node (-664388762338648443432042521) (Tr.node
    (-525762355415352260778128286) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5322 .nil))) (Tr.node (0) (Tr.node
    (538793103448275862068965517) (Tr.node (254065040650406504065040650) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (390625000000000000000000000) .nil .nil) (Tr.node (0) branch4732
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5324 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (202922077922077922077922077) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (351617440225035161744022503) .nil .nil) (Tr.node (0) branch4918 .nil))) (Tr.node (0)
    (Tr.node (600961538461538461538461539) (Tr.node (-314267756128221244500314267) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-140765765765765765765765765`. -/
def branch5325 : Tr ℤ :=
  (Tr.node (-140765765765765765765765765) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1054067460317460317460317461`. -/
def branch5326 : Tr ℤ :=
  (Tr.node (-1054067460317460317460317461) (Tr.node (-619249823071479122434536448) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5325 .nil))) (Tr.node (0) (Tr.node
    (-515818431911966987620357634) .nil .nil) (Tr.node (0) (Tr.node
    (-403551251008878127522195318) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-203665987780040733197556008`. -/
def branch5327 : Tr ℤ :=
  (Tr.node (-203665987780040733197556008) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1335903679653679653679653681`. -/
def branch5328 : Tr ℤ :=
  (Tr.node (1335903679653679653679653681) (Tr.node (765931372549019607843137255) (Tr.node
    (496031746031746031746031746) (Tr.node (137061403508771929824561403) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) (Tr.node (0) branch5327
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296384113811499703615886188) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `190694126620900076277650648`. -/
def branch5329 : Tr ℤ :=
  (Tr.node (190694126620900076277650648) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-811688311688311688311688313`. -/
def branch5330 : Tr ℤ :=
  (Tr.node (-811688311688311688311688313) (Tr.node (520833333333333333333333334) (Tr.node
    (-500500500500500500500500500) (Tr.node (205761316872427983539094650) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5329
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (368188512518409425625920471) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5331 : Tr ℤ :=
  (Tr.node (0) (Tr.node (737847222222222222222222222) (Tr.node (-574052812858783008036739380)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0)
    branch5127 .nil))) (Tr.node (0) (Tr.node (-609756097560975609756097561) (Tr.node
    (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (332446808510638297872340425) .nil .nil) (Tr.node (0) branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-942211055276381909547738694`. -/
def branch5332 : Tr ℤ :=
  (Tr.node (-942211055276381909547738694) (Tr.node (0) (Tr.node (-517063081695966907962771458)
    (Tr.node (188253012048192771084337349) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-338066260987153482082488167) .nil .nil) (Tr.node (0) branch4764 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288184438040345821325648414) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-254065040650406504065040650) .nil .nil) (Tr.node (0) branch4741 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5333 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1375943301780622354785034213) (Tr.node
    (1400049603174603174603174605) branch4927 branch5121) (Tr.node (0) branch5323 branch5324))
    (Tr.node (0) (Tr.node (-1126049078635285531837255978) branch5326 branch5125) (Tr.node (0)
    branch5328 branch4527))) (Tr.node (0) (Tr.node (2634547186245863382252742752) (Tr.node
    (1405816956412194507432602673) branch5330 branch5331) (Tr.node (0) branch4740 branch5129))
    (Tr.node (0) (Tr.node (1888537533068783068783068788) branch5332 branch5131) (Tr.node (0)
    branch5133 branch4934))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1054067460317460317460317461`. -/
def branch5334 : Tr ℤ :=
  (Tr.node (1054067460317460317460317461) (Tr.node (-575279421433267587113740960) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-326583932070542129327237099) .nil .nil) .nil)) (Tr.node (0) .nil
    (Tr.node (0) (Tr.node (-392156862745098039215686274) .nil .nil) (Tr.node (0) branch4936
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-811688311688311688311688313`. -/
def branch5335 : Tr ℤ :=
  (Tr.node (-811688311688311688311688313) (Tr.node (-694444444444444444444444444) (Tr.node
    (496031746031746031746031746) (Tr.node (189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch4749
    .nil))) (Tr.node (0) (Tr.node (488281250000000000000000000) (Tr.node
    (-220458553791887125220458553) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4746
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `165016501650165016501650165`. -/
def branch5336 : Tr ℤ :=
  (Tr.node (165016501650165016501650165) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `781250000000000000000000001`. -/
def branch5337 : Tr ℤ :=
  (Tr.node (781250000000000000000000001) (Tr.node (563063063063063063063063064) (Tr.node
    (-506585612968591691995947315) (Tr.node (-248632521133764296369965191) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5336 .nil))) (Tr.node (0) (Tr.node
    (512295081967213114754098360) .nil .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    .nil .nil) (Tr.node (0) branch4938 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-138888888888888888888888888`. -/
def branch5338 : Tr ℤ :=
  (Tr.node (-138888888888888888888888888) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1330700549450549450549450551`. -/
def branch5339 : Tr ℤ :=
  (Tr.node (1330700549450549450549450551) (Tr.node (-709651257096512570965125710) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (328947368421052631578947368) .nil .nil) (Tr.node (0) branch5338 .nil))) (Tr.node (0)
    (Tr.node (532670454545454545454545454) .nil .nil) (Tr.node (0) (Tr.node
    (-424088210347752332485156912) .nil .nil) (Tr.node (0) branch4749 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-196927924379677038204017329`. -/
def branch5340 : Tr ℤ :=
  (Tr.node (-196927924379677038204017329) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1072303921568627450980392158`. -/
def branch5341 : Tr ℤ :=
  (Tr.node (1072303921568627450980392158) (Tr.node (0) (Tr.node (414593698175787728026533996)
    (Tr.node (-161082474226804123711340206) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (305250305250305250305250305) .nil .nil) (Tr.node (0) branch5340 .nil))) (Tr.node (0)
    (Tr.node (-502008032128514056224899598) (Tr.node (-282326369282891022021456804) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch4528
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5342 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-692346424974823766364551864) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4817 .nil))) (Tr.node (0) (Tr.node (-578703703703703703703703703) (Tr.node
    (-310366232153941651148355058) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4545
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4803801051229268434938534855`. -/
def branch5343 : Tr ℤ :=
  (Tr.node (4803801051229268434938534855) (Tr.node (-2514508213647365157808988239) (Tr.node (0)
    (Tr.node (0) branch5334 branch5136) (Tr.node (0) branch5335 branch4748)) (Tr.node (0)
    (Tr.node (-1259702598988313274027559745) branch5337 branch5140) (Tr.node (0) branch5339
    branch5141))) (Tr.node (0) (Tr.node (2477383952773816321574606180) (Tr.node
    (1410934744268077601410934748) branch5341 branch5143) (Tr.node (0) branch4753 branch5144))
    (Tr.node (0) (Tr.node (-1236772486772486772486772488) branch4943 branch5342) (Tr.node (0)
    branch5147 branch4946))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `179597701149425287356321839`. -/
def branch5344 : Tr ℤ :=
  (Tr.node (179597701149425287356321839) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1062925170068027210884353742`. -/
def branch5345 : Tr ℤ :=
  (Tr.node (1062925170068027210884353742) (Tr.node (-584502338009352037408149633) (Tr.node
    (473484848484848484848484848) (Tr.node (227479526842584167424931756) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0) branch5344
    .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (-281056773468240584598088813) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-125502008032128514056224899`. -/
def branch5346 : Tr ℤ :=
  (Tr.node (-125502008032128514056224899) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1178075396825396825396825399`. -/
def branch5347 : Tr ℤ :=
  (Tr.node (-1178075396825396825396825399) (Tr.node (607638888888888888888888889) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-342700479780671692940370116) .nil .nil) (Tr.node (0) branch5346
    .nil))) (Tr.node (0) (Tr.node (-542691751085383502170767004) .nil .nil) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) .nil .nil) (Tr.node (0) branch4757 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5348 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-746471226927252985884907709) (Tr.node (-457875457875457875457875458)
    (Tr.node (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5151 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (405844155844155844155844155) .nil .nil) (Tr.node (0) branch4551 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-888625592417061611374407585`. -/
def branch5349 : Tr ℤ :=
  (Tr.node (-888625592417061611374407585) (Tr.node (667735042735042735042735043) (Tr.node
    (480769230769230769230769230) .nil .nil) (Tr.node (0) (Tr.node (306372549019607843137254901)
    .nil .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (250000000000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (303398058252427184466019417) .nil .nil) (Tr.node (0) branch4949 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-985314760824964906597559660`. -/
def branch5350 : Tr ℤ :=
  (Tr.node (-985314760824964906597559660) (Tr.node (-651041666666666666666666667) (Tr.node
    (520833333333333333333333333) (Tr.node (-257864878803506962351727694) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (568181818181818181818181818) (Tr.node (247279920870425321463897131)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-426985482493595217762596071) .nil .nil) (Tr.node (0)
    branch4759 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-129132231404958677685950413`. -/
def branch5351 : Tr ℤ :=
  (Tr.node (-129132231404958677685950413) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1027960526315789473684210527`. -/
def branch5352 : Tr ℤ :=
  (Tr.node (1027960526315789473684210527) (Tr.node (644329896907216494845360825) (Tr.node (0)
    (Tr.node (226449275362318840579710144) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) .nil .nil) (Tr.node (0) branch5351 .nil))) (Tr.node (0)
    (Tr.node (442216981132075471698113208) .nil .nil) (Tr.node (0) (Tr.node
    (384024577572964669738863287) .nil .nil) (Tr.node (0) branch4953 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5353 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-645539906103286384976525823) (Tr.node (-576701268742791234140715109)
    (Tr.node (250000000000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (271739130434782608695652173) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-548245614035087719298245614) (Tr.node (267094017094017094017094017) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-202675314146736927442237535`. -/
def branch5354 : Tr ℤ :=
  (Tr.node (-202675314146736927442237535) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5355 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-537056928034371643394199785) (Tr.node
    (191717791411042944785276073) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (288350634371395617070357554) .nil .nil) (Tr.node (0) branch5354 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (284090909090909090909090909) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) (Tr.node (0) branch4762
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-778388278388278388278388280`. -/
def branch5356 : Tr ℤ :=
  (Tr.node (-778388278388278388278388280) (Tr.node (600137174211248285322359398) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288850375505488157134604274) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-410172272354388843314191960) .nil .nil) (Tr.node (0) branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5357 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-828598484848484848484848484) (Tr.node (-449101796407185628742514970)
    .nil .nil) (Tr.node (0) (Tr.node (-371195248700816629547141796) .nil .nil) (Tr.node (0)
    branch4675 .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095) (Tr.node
    (259605399792315680166147455) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (343406593406593406593406593) .nil .nil) (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5358 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2388561810608722114774380867) (Tr.node (-1279612057475834565617847355)
    (Tr.node (-1177967563837129054520358870) branch5345 branch5150) (Tr.node (0) branch5347
    branch5348)) (Tr.node (0) (Tr.node (-2163249559082892416225749562) branch5349 branch5154)
    (Tr.node (0) branch5350 branch4952))) (Tr.node (0) (Tr.node (2530740648615796340420995041)
    (Tr.node (-1157908449575116241782908453) branch5352 branch5353) (Tr.node (0) branch5355
    branch4956)) (Tr.node (0) (Tr.node (1893438022138680033416875524) branch5356 branch5357)
    (Tr.node (0) branch4767 branch4960))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `167000668002672010688042752`. -/
def branch5359 : Tr ℤ :=
  (Tr.node (167000668002672010688042752) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `892857142857142857142857144`. -/
def branch5360 : Tr ℤ :=
  (Tr.node (892857142857142857142857144) (Tr.node (569661458333333333333333334) (Tr.node
    (-522466039707419017763845350) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5359
    .nil))) (Tr.node (0) (Tr.node (534188034188034188034188034) (Tr.node
    (-289855072463768115942028985) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5361 : Tr ℤ :=
  (Tr.node (0) (Tr.node (835298742138364779874213837) (Tr.node (-452352231604342581423401689)
    (Tr.node (148809523809523809523809523) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) (Tr.node (0) branch5159 .nil))) (Tr.node (0)
    (Tr.node (543478260869565217391304348) (Tr.node (300480769230769230769230769) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4564 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-164473684210526315789473684`. -/
def branch5362 : Tr ℤ :=
  (Tr.node (-164473684210526315789473684) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1099484379739156809220503489`. -/
def branch5363 : Tr ℤ :=
  (Tr.node (-1099484379739156809220503489) (Tr.node (0) .nil (Tr.node (0) .nil (Tr.node (0)
    branch5362 .nil))) (Tr.node (0) (Tr.node (488281250000000000000000000) (Tr.node
    (245821042281219272369714847) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (317258883248730964467005076) .nil .nil) (Tr.node (0) branch4773 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-196772924045651318378591105`. -/
def branch5364 : Tr ℤ :=
  (Tr.node (-196772924045651318378591105) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868055555555555555555555556`. -/
def branch5365 : Tr ℤ :=
  (Tr.node (868055555555555555555555556) (Tr.node (631313131313131313131313131) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5364 .nil))) (Tr.node (0) (Tr.node (500000000000000000000000000) (Tr.node
    (234741784037558685446009389) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-396510705789056304520222045) .nil .nil) (Tr.node (0) branch4968 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1250413359788359788359788362`. -/
def branch5366 : Tr ℤ :=
  (Tr.node (-1250413359788359788359788362) (Tr.node (-679875679875679875679875680) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch4885 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-417710944026733500417710944) .nil .nil) (Tr.node (0) branch4776 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `191570881226053639846743295`. -/
def branch5367 : Tr ℤ :=
  (Tr.node (191570881226053639846743295) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-914634146341463414634146343`. -/
def branch5368 : Tr ℤ :=
  (Tr.node (-914634146341463414634146343) (Tr.node (676406926406926406926406926) (Tr.node
    (427350427350427350427350427) .nil .nil) (Tr.node (0) (Tr.node (-336700336700336700336700336)
    .nil .nil) (Tr.node (0) branch5367 .nil))) (Tr.node (0) (Tr.node
    (-523012552301255230125523013) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5369 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2943056106381283650833236379) (Tr.node (0) (Tr.node
    (1333380574452003023431594862) branch4962 branch5158) (Tr.node (0) branch5360 branch5361))
    (Tr.node (0) (Tr.node (1553797688666109718741297689) branch5161 branch5163) (Tr.node (0)
    branch5363 branch4967))) (Tr.node (0) (Tr.node (-1691996545797715388358663217) (Tr.node
    (1261780753968253968253968256) branch5365 branch4775) (Tr.node (0) branch5366 branch4970))
    (Tr.node (0) (Tr.node (0) branch5368 branch4574) (Tr.node (0) branch5165 branch4974))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `147058823529411764705882352`. -/
def branch5370 : Tr ℤ :=
  (Tr.node (147058823529411764705882352) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1079776422764227642276422765`. -/
def branch5371 : Tr ℤ :=
  (Tr.node (1079776422764227642276422765) (Tr.node (-434027777777777777777777779) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-327868852459016393442622950) .nil .nil) (Tr.node (0) branch5370 .nil))) (Tr.node (0)
    (Tr.node (462962962962962962962962963) (Tr.node (210437710437710437710437710) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) (Tr.node (0) branch4584
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-201207243460764587525150905`. -/
def branch5372 : Tr ℤ :=
  (Tr.node (-201207243460764587525150905) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5373 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (459558823529411764705882352) (Tr.node
    (-157828282828282828282828282) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) (Tr.node (0) branch5372 .nil))) (Tr.node (0)
    (Tr.node (449640287769784172661870504) (Tr.node (-291205591147350029120559114) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil .nil) (Tr.node (0) branch4782
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5374 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-621890547263681592039800996) (Tr.node (487329434697855750487329434)
    (Tr.node (235849056603773584905660377) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) .nil .nil) (Tr.node (0) branch4724 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-404203718674211802748585286) .nil .nil) (Tr.node (0) branch4977 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `164365548980933596318211702`. -/
def branch5375 : Tr ℤ :=
  (Tr.node (164365548980933596318211702) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-818777292576419213973799128`. -/
def branch5376 : Tr ℤ :=
  (Tr.node (-818777292576419213973799128) (Tr.node (-578703703703703703703703704) (Tr.node
    (-501504513540621865596790371) .nil .nil) (Tr.node (0) (Tr.node (289351851851851851851851851)
    .nil .nil) (Tr.node (0) branch5375 .nil))) (Tr.node (0) (Tr.node
    (-506072874493927125506072874) (Tr.node (-283286118980169971671388101) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch4981
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5377 : Tr ℤ :=
  (Tr.node (0) (Tr.node (596788194444444444444444446) (Tr.node (0) (Tr.node
    (219876868953386103781882145) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) (Tr.node (0) branch5175 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (410509031198686371100164203) .nil .nil) (Tr.node (0) branch4586 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-202511138112596192790603483`. -/
def branch5378 : Tr ℤ :=
  (Tr.node (-202511138112596192790603483) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1224578373015873015873015875`. -/
def branch5379 : Tr ℤ :=
  (Tr.node (1224578373015873015873015875) (Tr.node (0) (Tr.node (445632798573975044563279857)
    (Tr.node (-202922077922077922077922077) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5378 .nil))) (Tr.node (0) (Tr.node (-496031746031746031746031746) (Tr.node
    (277777777777777777777777777) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-420521446593776282590412111) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `149880095923261390887290167`. -/
def branch5380 : Tr ℤ :=
  (Tr.node (149880095923261390887290167) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1183712121212121212121212122`. -/
def branch5381 : Tr ℤ :=
  (Tr.node (1183712121212121212121212122) (Tr.node (686813186813186813186813187) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-338524035206499661475964793) .nil .nil) (Tr.node (0) branch5380
    .nil))) (Tr.node (0) (Tr.node (487012987012987012987012987) .nil .nil) (Tr.node (0) (Tr.node
    (-409500409500409500409500409) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5382 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (390625000000000000000000000) .nil
    .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0) branch5178
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-311526479750778816199376947) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4528
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1125563394081912600431118953`. -/
def branch5383 : Tr ℤ :=
  (Tr.node (1125563394081912600431118953) (Tr.node (-685307017543859649122807018) (Tr.node
    (-554938956714761376248612652) (Tr.node (194704049844236760124610591) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0) (Tr.node
    (-581395348837209302325581395) (Tr.node (289351851851851851851851851) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5384 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2371153946679636582083129468) (Tr.node (-2811180314264195843143211570)
    (Tr.node (-1157831366164699498032831367) branch5371 branch5168) (Tr.node (0) branch5373
    branch5170)) (Tr.node (0) (Tr.node (0) branch5374 branch5172) (Tr.node (0) branch4785
    branch5173))) (Tr.node (0) (Tr.node (-1717561302912845906953566996) (Tr.node
    (1493930905695611577964519145) branch5376 branch5377) (Tr.node (0) branch5379 branch5177))
    (Tr.node (0) (Tr.node (-1304589977358856077391546502) branch5381 branch5382) (Tr.node (0)
    branch5383 branch4594))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1012731481481481481481481483`. -/
def branch5385 : Tr ℤ :=
  (Tr.node (1012731481481481481481481483) (Tr.node (-577557755775577557755775578) (Tr.node
    (462962962962962962962962962) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (326797385620915032679738562) .nil .nil) (Tr.node (0) branch4987 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5386 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (-270416441319632233639805300) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch5184
    .nil))) (Tr.node (0) (Tr.node (657894736842105263157894736) .nil .nil) (Tr.node (0) (Tr.node
    (-462534690101757631822386679) .nil .nil) (Tr.node (0) branch4597 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1139322916666666666666666667`. -/
def branch5387 : Tr ℤ :=
  (Tr.node (-1139322916666666666666666667) (Tr.node (-596455351056578050443081119) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5338 .nil))) (Tr.node (0) (Tr.node
    (-503355704697986577181208054) .nil .nil) (Tr.node (0) (Tr.node (347222222222222222222222222)
    .nil .nil) (Tr.node (0) branch4992 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1021414482952944491406029869`. -/
def branch5388 : Tr ℤ :=
  (Tr.node (-1021414482952944491406029869) (Tr.node (733568075117370892018779343) (Tr.node
    (-533617929562433297758804695) (Tr.node (191131498470948012232415902) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) (Tr.node (0) branch4584
    .nil))) (Tr.node (0) (Tr.node (-550660792951541850220264317) (Tr.node
    (256147540983606557377049180) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4538
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-199600798403193612774451097`. -/
def branch5389 : Tr ℤ :=
  (Tr.node (-199600798403193612774451097) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-932835820895522388059701494`. -/
def branch5390 : Tr ℤ :=
  (Tr.node (-932835820895522388059701494) (Tr.node (578703703703703703703703704) (Tr.node
    (476190476190476190476190476) (Tr.node (208855472013366750208855472) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5389 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (274122807017543859649122807) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (390625000000000000000000000) .nil .nil) (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3083440766965289776019751898`. -/
def branch5391 : Tr ℤ :=
  (Tr.node (-3083440766965289776019751898) (Tr.node (0) (Tr.node (-1327664589437442623038190908)
    (Tr.node (-1119555949101403646858192316) branch5385 branch5183) (Tr.node (0) branch4791
    branch5386)) (Tr.node (0) (Tr.node (1693121693121693121693121695) branch5186 branch5187)
    (Tr.node (0) branch4388 branch5188))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1510830026455026455026455028) branch5387 branch5191) (Tr.node (0) branch5388 branch4605))
    (Tr.node (0) (Tr.node (1910273368606701940035273372) branch5390 branch4607) (Tr.node (0)
    branch5193 branch4996))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `171703296703296703296703296`. -/
def branch5392 : Tr ℤ :=
  (Tr.node (171703296703296703296703296) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `861528822055137844611528822`. -/
def branch5393 : Tr ℤ :=
  (Tr.node (861528822055137844611528822) (Tr.node (627510040160642570281124498) (Tr.node
    (-495540138751238850346878097) (Tr.node (-153186274509803921568627450) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-328731097961867192636423405) .nil .nil) (Tr.node (0) branch5392
    .nil))) (Tr.node (0) (Tr.node (-355113636363636363636363636) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4609
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5394 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-680019782393669634025717113) (Tr.node (-441696113074204946996466431)
    (Tr.node (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (275330396475770925110132158) .nil .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) (Tr.node (298685782556750298685782556) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `183150183150183150183150183`. -/
def branch5395 : Tr ℤ :=
  (Tr.node (183150183150183150183150183) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-833333333333333333333333335`. -/
def branch5396 : Tr ℤ :=
  (Tr.node (-833333333333333333333333335) (Tr.node (0) (Tr.node (418760469011725293132328308)
    (Tr.node (239234449760765550239234449) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5395 .nil))) (Tr.node (0)
    (Tr.node (508130081300813008130081300) (Tr.node (248015873015873015873015873) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5397 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-759548611111111111111111111) (Tr.node (-446428571428571428571428571)
    (Tr.node (198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-363108206245461147421931735) .nil .nil) (Tr.node (0) branch5199 .nil))) (Tr.node (0)
    (Tr.node (-615763546798029556650246306) (Tr.node (254841997961264016309887869) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4613 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1281415343915343915343915345`. -/
def branch5398 : Tr ℤ :=
  (Tr.node (1281415343915343915343915345) (Tr.node (0) (Tr.node (403225806451612903225806451)
    (Tr.node (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) (Tr.node (0) branch5095 .nil))) (Tr.node (0)
    (Tr.node (462962962962962962962962963) .nil .nil) (Tr.node (0) (Tr.node
    (400641025641025641025641025) .nil .nil) (Tr.node (0) branch4808 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-200240288346015218261914297`. -/
def branch5399 : Tr ℤ :=
  (Tr.node (-200240288346015218261914297) .nil .nil)

end TernaryGoldbach.MinorArcs.SmallG2

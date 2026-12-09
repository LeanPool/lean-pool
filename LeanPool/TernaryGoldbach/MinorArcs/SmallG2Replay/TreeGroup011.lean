/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup008
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup009
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup010
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `132978723404255319148936170`. -/
def branch5940 : Tr ℤ :=
  (Tr.node (132978723404255319148936170) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5941 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795717592592592592592592595) (Tr.node (459558823529411764705882353)
    (Tr.node (268528464017185821697099892) .nil .nil) (Tr.node (0) branch5940 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (305250305250305250305250305) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-486854917234664070107108081) .nil .nil) (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5942 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2291924933327800512523138727) (Tr.node (-1370389109037199852473330288)
    (Tr.node (-996808143547273982056590755) branch5929 branch5726) (Tr.node (0) branch5728
    branch5543)) (Tr.node (0) (Tr.node (-2054742614638447971781305118) branch5931 branch5544)
    (Tr.node (0) branch5932 branch5934))) (Tr.node (0) (Tr.node (2509039259726907451532106152)
    (Tr.node (-1157908449575116241782908453) branch5936 branch5734) (Tr.node (0) branch5937
    branch5735)) (Tr.node (0) (Tr.node (1856235641186299081035923143) branch5939 branch5548)
    (Tr.node (0) branch5737 branch5941))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `885076252723311546840958607`. -/
def branch5943 : Tr ℤ :=
  (Tr.node (885076252723311546840958607) (Tr.node (0) (Tr.node (452079566003616636528028933)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (271444082519001085776330076) .nil .nil) (Tr.node (0) branch5550 .nil))) (Tr.node (0)
    (Tr.node (446428571428571428571428572) .nil .nil) (Tr.node (0) (Tr.node
    (-274122807017543859649122807) .nil .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `992063492063492063492063493`. -/
def branch5944 : Tr ℤ :=
  (Tr.node (992063492063492063492063493) (Tr.node (569661458333333333333333334) (Tr.node
    (-522466039707419017763845350) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5359
    .nil))) (Tr.node (0) (Tr.node (534188034188034188034188034) (Tr.node
    (-289855072463768115942028985) .nil .nil) (Tr.node (0) branch4724 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5945 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-611460517120894479385045423) (Tr.node (378787878787878787878787878)
    .nil .nil) (Tr.node (0) (Tr.node (-333111259160559626915389740) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (425170068027210884353741497) (Tr.node (213310580204778156996587030) .nil .nil)
    (Tr.node (0) branch4566 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil)
    (Tr.node (0) branch4963 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-175746924428822495606326889`. -/
def branch5946 : Tr ℤ :=
  (Tr.node (-175746924428822495606326889) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5947 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-804093567251461988304093568) (Tr.node (0) (Tr.node
    (251004016064257028112449799) .nil .nil) (Tr.node (0) branch5946 .nil)) (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) (Tr.node (0) branch4966 .nil))) (Tr.node (0)
    (Tr.node (506365740740740740740740742) (Tr.node (-208333333333333333333333333) .nil .nil)
    (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (394944707740916271721958925) .nil .nil)
    (Tr.node (0) branch4568 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868055555555555555555555556`. -/
def branch5948 : Tr ℤ :=
  (Tr.node (868055555555555555555555556) (Tr.node (631313131313131313131313131) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5364 .nil))) (Tr.node (0) (Tr.node (500000000000000000000000000) (Tr.node
    (234741784037558685446009389) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (-396510705789056304520222045) .nil .nil) (Tr.node (0) branch4968 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5949 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-761351052048726467331118495) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (282805429864253393665158371) .nil .nil) (Tr.node (0) branch4597 .nil))) (Tr.node (0)
    (Tr.node (-482253086419753086419753086) (Tr.node (303030303030303030303030303) .nil .nil)
    (Tr.node (0) branch5557 .nil)) (Tr.node (0) (Tr.node (-467726847521047708138447146) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-740418118466898954703832755`. -/
def branch5950 : Tr ℤ :=
  (Tr.node (-740418118466898954703832755) (Tr.node (676406926406926406926406926) (Tr.node
    (427350427350427350427350427) .nil .nil) (Tr.node (0) (Tr.node (-336700336700336700336700336)
    .nil .nil) (Tr.node (0) branch5367 .nil))) (Tr.node (0) (Tr.node
    (-523012552301255230125523013) .nil (Tr.node (0) branch5705 .nil)) (Tr.node (0) .nil (Tr.node
    (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-849938083980637172126533831`. -/
def branch5951 : Tr ℤ :=
  (Tr.node (-849938083980637172126533831) (Tr.node (528033794162826420890937021) (Tr.node
    (390625000000000000000000000) (Tr.node (215331610680447889750215331) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) (Tr.node (0) branch5164
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node
    (0) branch5288 .nil)) (Tr.node (0) (Tr.node (402576489533011272141706924) .nil .nil) (Tr.node
    (0) branch4779 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-176740897843761046306115235`. -/
def branch5952 : Tr ℤ :=
  (Tr.node (-176740897843761046306115235) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5953 : Tr ℤ :=
  (Tr.node (0) (Tr.node (983796296296296296296296296) (Tr.node (418526785714285714285714286) .nil
    (Tr.node (0) branch5952 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil
    .nil) (Tr.node (0) branch4973 .nil))) (Tr.node (0) (Tr.node (-555555555555555555555555556)
    (Tr.node (304878048780487804878048780) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (361271676300578034682080924) .nil .nil) (Tr.node (0) branch4576 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5954 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2927112228830263242669971073) (Tr.node (0) (Tr.node
    (1333380574452003023431594862) branch5943 branch5739) (Tr.node (0) branch5944 branch5553))
    (Tr.node (0) (Tr.node (1407598858256752993595098859) branch5945 branch5742) (Tr.node (0)
    branch5744 branch5947))) (Tr.node (0) (Tr.node (-1327599891078480023962008498) (Tr.node
    (1261780753968253968253968256) branch5948 branch5556) (Tr.node (0) branch5747 branch5949))
    (Tr.node (0) (Tr.node (0) branch5950 branch5560) (Tr.node (0) branch5951 branch5953))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `952743902439024390243902440`. -/
def branch5955 : Tr ℤ :=
  (Tr.node (952743902439024390243902440) (Tr.node (-434027777777777777777777779) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-327868852459016393442622950) .nil .nil) (Tr.node (0) branch5370 .nil))) (Tr.node (0)
    (Tr.node (462962962962962962962962963) (Tr.node (210437710437710437710437710) .nil .nil)
    (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil)
    (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5956 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (344669117647058823529411764) (Tr.node
    (-157828282828282828282828282) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) (Tr.node (0) branch5372 .nil))) (Tr.node (0)
    (Tr.node (449640287769784172661870504) (Tr.node (-291205591147350029120559114) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil .nil) (Tr.node (0) branch4782
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5957 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-741639697950377562028047467) (Tr.node (456204379562043795620437956)
    (Tr.node (-217013888888888888888888888) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-283446712018140589569160997) .nil .nil) (Tr.node (0) branch5169 .nil))) (Tr.node (0)
    (Tr.node (-516224188790560471976401181) .nil .nil) (Tr.node (0) (Tr.node
    (-464252553389043639740018570) .nil .nil) (Tr.node (0) branch4580 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `150150150150150150150150150`. -/
def branch5958 : Tr ℤ :=
  (Tr.node (150150150150150150150150150) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5959 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-621890547263681592039800996) (Tr.node (487329434697855750487329434)
    (Tr.node (235849056603773584905660377) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) .nil .nil) (Tr.node (0) branch4724 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (264550264550264550264550264) .nil .nil) (Tr.node (0) branch5958 .nil))
    (Tr.node (0) (Tr.node (-404203718674211802748585286) .nil .nil) (Tr.node (0) branch4977
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5960 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-565843621399176954732510289) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-349895031490552834149755073) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-567322239031770045385779123) (Tr.node (222419928825622775800711743) .nil .nil) (Tr.node (0)
    branch5754 .nil)) (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node
    (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-126008064516129032258064516`. -/
def branch5961 : Tr ℤ :=
  (Tr.node (-126008064516129032258064516) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5962 : Tr ℤ :=
  (Tr.node (0) (Tr.node (911458333333333333333333334) (Tr.node (446428571428571428571428572) .nil
    (Tr.node (0) branch5961 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4979 .nil))) (Tr.node (0)
    (Tr.node (-578703703703703703703703703) (Tr.node (293427230046948356807511737) .nil .nil)
    (Tr.node (0) branch5565 .nil)) (Tr.node (0) (Tr.node (-478468899521531100478468899) .nil
    .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1079902447089947089947089950`. -/
def branch5963 : Tr ℤ :=
  (Tr.node (1079902447089947089947089950) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5378 .nil))) (Tr.node (0) (Tr.node (-496031746031746031746031746) (Tr.node
    (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5757 .nil)) (Tr.node (0) (Tr.node
    (-420521446593776282590412111) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `175438596491228070175438596`. -/
def branch5964 : Tr ℤ :=
  (Tr.node (175438596491228070175438596) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1048430735930735930735930737`. -/
def branch5965 : Tr ℤ :=
  (Tr.node (1048430735930735930735930737) (Tr.node (686813186813186813186813187) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-338524035206499661475964793) .nil .nil) (Tr.node (0) branch5380
    .nil))) (Tr.node (0) (Tr.node (487012987012987012987012987) .nil (Tr.node (0) branch5964
    .nil)) (Tr.node (0) (Tr.node (-409500409500409500409500409) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1222014011365863217715069570`. -/
def branch5966 : Tr ℤ :=
  (Tr.node (1222014011365863217715069570) (Tr.node (-685307017543859649122807018) (Tr.node
    (-416204217536071032186459489) (Tr.node (194704049844236760124610591) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0) (Tr.node
    (-581395348837209302325581395) (Tr.node (289351851851851851851851851) .nil .nil) (Tr.node (0)
    branch5760 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-177242112725983693725629209`. -/
def branch5967 : Tr ℤ :=
  (Tr.node (-177242112725983693725629209) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5968 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-878033205619412515964240104) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) .nil .nil) (Tr.node (0) branch5967 .nil)) (Tr.node
    (0) (Tr.node (339673913043478260869565217) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-564152159896840747904577692) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node
    (0) branch5285 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4593 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5969 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1946256962194142779819140870) (Tr.node (-2714729696980245225859260953)
    (Tr.node (-979768688102021435354768689) branch5955 branch5753) (Tr.node (0) branch5956
    branch5957)) (Tr.node (0) (Tr.node (0) branch5959 branch5564) (Tr.node (0) branch5960
    branch5962))) (Tr.node (0) (Tr.node (-1670639380990923985031645074) (Tr.node
    (1493930905695611577964519145) branch5376 branch5756) (Tr.node (0) branch5963 branch5759))
    (Tr.node (0) (Tr.node (-1261456782051747726804935046) branch5965 branch5569) (Tr.node (0)
    branch5966 branch5968))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `172532781228433402346445824`. -/
def branch5970 : Tr ℤ :=
  (Tr.node (172532781228433402346445824) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868055555555555555555555558`. -/
def branch5971 : Tr ℤ :=
  (Tr.node (868055555555555555555555558) (Tr.node (-577557755775577557755775578) (Tr.node
    (462962962962962962962962962) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node
    (0) branch5970 .nil)) (Tr.node (0) (Tr.node (326797385620915032679738562) .nil .nil) (Tr.node
    (0) branch4987 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5972 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (-270416441319632233639805300) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch5184
    .nil))) (Tr.node (0) (Tr.node (548245614035087719298245614) .nil (Tr.node (0) branch5575
    .nil)) (Tr.node (0) (Tr.node (-462534690101757631822386679) .nil .nil) (Tr.node (0)
    branch4597 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-699473337722185648452929561`. -/
def branch5973 : Tr ℤ :=
  (Tr.node (-699473337722185648452929561) (Tr.node (0) (Tr.node (462962962962962962962962962)
    (Tr.node (-171703296703296703296703296) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (321750321750321750321750321) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1114738009899300221880867044`. -/
def branch5974 : Tr ℤ :=
  (Tr.node (1114738009899300221880867044) (Tr.node (662878787878787878787878788) (Tr.node
    (355113636363636363636363636) (Tr.node (-257069408740359897172236503) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-217013888888888888888888888) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (563063063063063063063063063) (Tr.node (270562770562770562770562770) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (392464678178963893249607535) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5975 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-819830246913580246913580248) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) .nil .nil) (Tr.node (0) branch4878 .nil)) (Tr.node
    (0) (Tr.node (-383141762452107279693486590) .nil .nil) (Tr.node (0) branch4990 .nil)))
    (Tr.node (0) (Tr.node (511695906432748538011695907) (Tr.node (-320307495195387572069186418)
    .nil .nil) (Tr.node (0) branch5580 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4601 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `149075730471079308288610614`. -/
def branch5976 : Tr ℤ :=
  (Tr.node (149075730471079308288610614) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1030815972222222222222222223`. -/
def branch5977 : Tr ℤ :=
  (Tr.node (-1030815972222222222222222223) (Tr.node (-596455351056578050443081119) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5338 .nil))) (Tr.node (0) (Tr.node
    (-503355704697986577181208054) .nil (Tr.node (0) branch5976 .nil)) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4992 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1021414482952944491406029869`. -/
def branch5978 : Tr ℤ :=
  (Tr.node (-1021414482952944491406029869) (Tr.node (733568075117370892018779343) (Tr.node
    (-400213447171824973319103522) (Tr.node (191131498470948012232415902) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) (Tr.node (0) branch4584
    .nil))) (Tr.node (0) (Tr.node (-550660792951541850220264317) (Tr.node
    (256147540983606557377049180) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-181093806591814559942049981`. -/
def branch5979 : Tr ℤ :=
  (Tr.node (-181093806591814559942049981) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-755152807391613361762615496`. -/
def branch5980 : Tr ℤ :=
  (Tr.node (-755152807391613361762615496) (Tr.node (578703703703703703703703704) (Tr.node
    (476190476190476190476190476) (Tr.node (208855472013366750208855472) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5389 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (274122807017543859649122807) .nil .nil) (Tr.node (0) branch5979 .nil)) (Tr.node (0) (Tr.node
    (390625000000000000000000000) .nil .nil) (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5981 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-482625482625482625482625483) (Tr.node
    (256937307297019527235354573) .nil .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node
    (290697674418604651162790697) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (598659003831417624521072797) (Tr.node (-323624595469255663430420711) .nil .nil) (Tr.node (0)
    branch5275 .nil)) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3472945072274580103352292702`. -/
def branch5982 : Tr ℤ :=
  (Tr.node (-3472945072274580103352292702) (Tr.node (0) (Tr.node (-1144916051425746716605442370)
    (Tr.node (-947379640561458743276925099) branch5971 branch5765) (Tr.node (0) branch5766
    branch5972)) (Tr.node (0) (Tr.node (1424024470899470899470899474) branch5973 branch5578)
    (Tr.node (0) branch5974 branch5975))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1510830026455026455026455028) branch5977 branch5583) (Tr.node (0) branch5978 branch5584))
    (Tr.node (0) (Tr.node (1863280887403694421238280891) branch5980 branch4607) (Tr.node (0)
    branch5771 branch5981))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `133832976445396145610278372`. -/
def branch5983 : Tr ℤ :=
  (Tr.node (133832976445396145610278372) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `704887218045112781954887218`. -/
def branch5984 : Tr ℤ :=
  (Tr.node (704887218045112781954887218) (Tr.node (627510040160642570281124498) (Tr.node
    (-495540138751238850346878097) (Tr.node (-153186274509803921568627450) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-328731097961867192636423405) .nil .nil) (Tr.node (0) branch5392
    .nil))) (Tr.node (0) (Tr.node (-355113636363636363636363636) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5983 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-975248856604788808178638689`. -/
def branch5985 : Tr ℤ :=
  (Tr.node (-975248856604788808178638689) (Tr.node (718390804597701149425287357) (Tr.node
    (-396825396825396825396825397) (Tr.node (244140625000000000000000000) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) .nil (Tr.node (0) branch5775 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5986 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (434027777777777777777777778)
    .nil .nil) (Tr.node (0) (Tr.node (-376222723852520692249811888) .nil .nil) (Tr.node (0)
    branch5195 .nil))) (Tr.node (0) (Tr.node (486111111111111111111111112) (Tr.node
    (-315457413249211356466876971) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5987 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969698) (Tr.node (477099236641221374045801526)
    (Tr.node (-276395798783858485351022664) .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node
    (0) (Tr.node (-385505011565150346954510408) .nil .nil) (Tr.node (0) branch4764 .nil)))
    (Tr.node (0) (Tr.node (479714912280701754385964913) .nil (Tr.node (0) branch5595 .nil))
    (Tr.node (0) (Tr.node (-480307396733909702209414024) .nil .nil) (Tr.node (0) branch4611
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-179533213644524236983842010`. -/
def branch5988 : Tr ℤ :=
  (Tr.node (-179533213644524236983842010) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-833333333333333333333333335`. -/
def branch5989 : Tr ℤ :=
  (Tr.node (-833333333333333333333333335) (Tr.node (0) (Tr.node (418760469011725293132328308)
    (Tr.node (239234449760765550239234449) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5395 .nil))) (Tr.node (0)
    (Tr.node (508130081300813008130081300) (Tr.node (248015873015873015873015873) .nil .nil)
    (Tr.node (0) branch5988 .nil)) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-113224637681159420289855072`. -/
def branch5990 : Tr ℤ :=
  (Tr.node (-113224637681159420289855072) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1178075396825396825396825398`. -/
def branch5991 : Tr ℤ :=
  (Tr.node (-1178075396825396825396825398) (Tr.node (-620039682539682539682539683) (Tr.node
    (487329434697855750487329434) .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    .nil .nil) (Tr.node (0) branch5399 .nil))) (Tr.node (0) (Tr.node
    (-531914893617021276595744681) (Tr.node (-289184499710815500289184499) .nil .nil) (Tr.node
    (0) branch5990 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123152) .nil .nil) (Tr.node
    (0) branch4810 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5992 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node
    (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0)
    (Tr.node (360750360750360750360750360) .nil .nil) (Tr.node (0) branch4501 .nil))) (Tr.node
    (0) (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (365497076023391812865497076) .nil .nil) (Tr.node (0) branch4401 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5993 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3743700724011739154005615695) (Tr.node (-1553874378793820254615098870)
    (Tr.node (0) branch5984 branch5774) (Tr.node (0) branch5985 branch5986)) (Tr.node (0)
    (Tr.node (1671523644179894179894179897) branch5777 branch5594) (Tr.node (0) branch5198
    branch5987))) (Tr.node (0) (Tr.node (2690319244676556361841681408) (Tr.node
    (-1009961544755359188348879073) branch5989 branch5778) (Tr.node (0) branch5780 branch5599))
    (Tr.node (0) (Tr.node (1775419846965899597478544851) branch5991 branch5600) (Tr.node (0)
    branch5781 branch5992))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4473700893376715577256269303`. -/
def branch5994 : Tr ℤ :=
  (Tr.node (4473700893376715577256269303) (Tr.node (-5674676342570433744116327311) (Tr.node
    (-4754205038297410170561475757) (Tr.node (5329184802481334515109293457) branch5795
    branch5810) (Tr.node (0) branch5824 branch5834)) (Tr.node (0) (Tr.node
    (-3705520637604754017515365192) branch5849 branch5858) (Tr.node (0) branch5874 branch5886)))
    (Tr.node (0) (Tr.node (-4868455353777685609944737494) (Tr.node
    (-3501365241955755966617418963) branch5902 branch5916) (Tr.node (0) branch5928 branch5942))
    (Tr.node (0) (Tr.node (0) branch5954 branch5969) (Tr.node (0) branch5982 branch5993))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-899057539682539682539682542`. -/
def branch5995 : Tr ℤ :=
  (Tr.node (-899057539682539682539682542) (Tr.node (694444444444444444444444444) (Tr.node
    (367647058823529411764705883) (Tr.node (-252016129032258064516129032) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4413 .nil))) (Tr.node (0) (Tr.node
    (-459558823529411764705882352) (Tr.node (240847784200385356454720616) .nil .nil) (Tr.node (0)
    branch5786 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node
    (0) branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5996 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-450721153846153846153846154) (Tr.node
    (201938610662358642972536348) .nil .nil) (Tr.node (0) branch4895 .nil)) (Tr.node (0) (Tr.node
    (-372023809523809523809523809) .nil .nil) (Tr.node (0) branch5010 .nil))) (Tr.node (0)
    (Tr.node (-506365740740740740740740742) (Tr.node (272925764192139737991266375) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `922619047619047619047619049`. -/
def branch5997 : Tr ℤ :=
  (Tr.node (922619047619047619047619049) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0) branch5209
    .nil))) (Tr.node (0) (Tr.node (-509510869565217391304347826) .nil (Tr.node (0) branch5640
    .nil)) (Tr.node (0) (Tr.node (333333333333333333333333333) .nil .nil) (Tr.node (0) branch4642
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1036155202821869488536155204`. -/
def branch5998 : Tr ℤ :=
  (Tr.node (1036155202821869488536155204) (Tr.node (636990407673860911270983215) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch5212
    .nil))) (Tr.node (0) (Tr.node (520833333333333333333333333) (Tr.node
    (-294811320754716981132075471) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4626
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `142207053469852104664391353`. -/
def branch5999 : Tr ℤ :=
  (Tr.node (142207053469852104664391353) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6000 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-426136363636363636363636364) .nil (Tr.node (0) branch5999
    .nil)) (Tr.node (0) .nil (Tr.node (0) branch5016 .nil))) (Tr.node (0) (Tr.node
    (568181818181818181818181818) (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0)
    branch5607 .nil)) (Tr.node (0) (Tr.node (329815303430079155672823218) .nil .nil) (Tr.node (0)
    branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6001 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-753837719298245614035087720) (Tr.node (400641025641025641025641026)
    (Tr.node (251509054325955734406438631) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5018 .nil))) (Tr.node (0) (Tr.node (557040998217468805704099822)
    (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node
    (0) (Tr.node (-466417910447761194029850746) .nil .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `933012093726379440665154952`. -/
def branch6002 : Tr ℤ :=
  (Tr.node (933012093726379440665154952) (Tr.node (0) (Tr.node (-384221311475409836065573770)
    (Tr.node (-177556818181818181818181818) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5216 .nil))) (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node
    (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (304136253041362530413625304) .nil .nil) (Tr.node (0) branch4820 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-172651933701657458563535911`. -/
def branch6003 : Tr ℤ :=
  (Tr.node (-172651933701657458563535911) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6004 : Tr ℤ :=
  (Tr.node (0) (Tr.node (616039426523297491039426524) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6003 .nil)) (Tr.node (0)
    (Tr.node (-367647058823529411764705882) .nil .nil) (Tr.node (0) branch5020 .nil))) (Tr.node
    (0) (Tr.node (0) .nil (Tr.node (0) branch5409 .nil)) (Tr.node (0) (Tr.node
    (-452898550724637681159420289) .nil .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2474931938629472773702042944`. -/
def branch6005 : Tr ℤ :=
  (Tr.node (-2474931938629472773702042944) (Tr.node (0) (Tr.node (-1182451274967722336143388777)
    (Tr.node (-1455026455026455026455026457) branch5785 branch5603) (Tr.node (0) branch5995
    branch5996)) (Tr.node (0) (Tr.node (-1020481977513227513227513231) branch5997 branch5604)
    (Tr.node (0) branch5998 branch5790))) (Tr.node (0) (Tr.node (2060514733123674832786321190)
    (Tr.node (-1023508361678004535147392292) branch5791 branch6000) (Tr.node (0) branch5609
    branch6001)) (Tr.node (0) (Tr.node (1556867670720009901296451009) branch6002 branch6004)
    (Tr.node (0) branch5793 branch5794))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-120192307692307692307692307`. -/
def branch6006 : Tr ℤ :=
  (Tr.node (-120192307692307692307692307) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6007 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-609485815602836879432624115) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) .nil .nil) (Tr.node (0) branch6006 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch5025 .nil))) (Tr.node (0) (Tr.node (592417061611374407582938388) (Tr.node
    (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0)
    (Tr.node (-437062937062937062937062937) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-938146997929606625258799175`. -/
def branch6008 : Tr ℤ :=
  (Tr.node (-938146997929606625258799175) (Tr.node (708616780045351473922902495) (Tr.node
    (359195402298850574712643678) .nil .nil) (Tr.node (0) (Tr.node (-341530054644808743169398907)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (274725274725274725274725274) .nil .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node
    (217013888888888888888888888) .nil .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-174094707520891364902506963`. -/
def branch6009 : Tr ℤ :=
  (Tr.node (-174094707520891364902506963) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6010 : Tr ℤ :=
  (Tr.node (0) (Tr.node (810185185185185185185185185) (Tr.node (0) (Tr.node
    (225225225225225225225225225) .nil .nil) (Tr.node (0) branch6009 .nil)) (Tr.node (0) (Tr.node
    (-374251497005988023952095808) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (548245614035087719298245614) (Tr.node (235404896421845574387947269) .nil .nil) (Tr.node (0)
    branch5415 .nil)) (Tr.node (0) (Tr.node (434027777777777777777777777) .nil .nil) (Tr.node (0)
    branch4421 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-172176308539944903581267217`. -/
def branch6011 : Tr ℤ :=
  (Tr.node (-172176308539944903581267217) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6012 : Tr ℤ :=
  (Tr.node (0) (Tr.node (769927536231884057971014494) (Tr.node (416666666666666666666666667)
    (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch6011 .nil)) (Tr.node
    (0) (Tr.node (304136253041362530413625304) .nil .nil) (Tr.node (0) branch5029 .nil)))
    (Tr.node (0) (Tr.node (568181818181818181818181818) (Tr.node (289351851851851851851851851)
    .nil .nil) (Tr.node (0) branch5417 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4423 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1098078120136943666355431065`. -/
def branch6013 : Tr ℤ :=
  (Tr.node (1098078120136943666355431065) (Tr.node (635162601626016260162601626) (Tr.node
    (407166123778501628664495114) .nil .nil) (Tr.node (0) (Tr.node (304878048780487804878048780)
    .nil .nil) (Tr.node (0) branch5221 .nil))) (Tr.node (0) (Tr.node
    (-564759036144578313253012048) .nil (Tr.node (0) branch4867 .nil)) (Tr.node (0) (Tr.node
    (-425170068027210884353741496) .nil .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-171232876712328767123287671`. -/
def branch6014 : Tr ℤ :=
  (Tr.node (-171232876712328767123287671) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6015 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-636574074074074074074074074) (Tr.node (-372023809523809523809523809)
    (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0) branch6014 .nil)) (Tr.node (0)
    (Tr.node (-361271676300578034682080924) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-608766233766233766233766234) (Tr.node (228519195612431444241316270) .nil .nil) (Tr.node (0)
    branch4968 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node
    (0) branch4638 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6016 : Tr ℤ :=
  (Tr.node (0) (Tr.node (894360269360269360269360270) (Tr.node (-347222222222222222222222222)
    .nil (Tr.node (0) branch4715 .nil)) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil
    .nil) (Tr.node (0) branch4829 .nil))) (Tr.node (0) (Tr.node (-528381642512077294685990339)
    (Tr.node (301932367149758454106280193) .nil .nil) (Tr.node (0) branch5422 .nil)) (Tr.node (0)
    (Tr.node (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6017 : Tr ℤ :=
  (Tr.node (0) (Tr.node (789141414141414141414141415) (Tr.node (422297297297297297297297298)
    (Tr.node (-268240343347639484978540772) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (534188034188034188034188035) (Tr.node (258799171842650103519668737) .nil .nil)
    (Tr.node (0) branch5425 .nil)) (Tr.node (0) (Tr.node (398089171974522292993630573) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6018 : Tr ℤ :=
  (Tr.node (0) (Tr.node (651041666666666666666666670) (Tr.node (-434027777777777777777777777)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5808 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4834 .nil))) (Tr.node (0) (Tr.node (-560897435897435897435897436)
    .nil (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node (-484496124031007751937984496) .nil
    .nil) (Tr.node (0) branch4429 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6019 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2136763671598650263290992247) (Tr.node (1820464197108933951039214199)
    (Tr.node (-955274470899470899470899473) branch5797 branch6007) (Tr.node (0) branch6008
    branch6010)) (Tr.node (0) (Tr.node (0) branch5800 branch6012) (Tr.node (0) branch6013
    branch5421))) (Tr.node (0) (Tr.node (-1246214175164352433902019445) (Tr.node (0) branch5802
    branch6015) (Tr.node (0) branch5803 branch6016)) (Tr.node (0) (Tr.node
    (1727098002943867605521740862) branch5806 branch6017) (Tr.node (0) branch5807 branch6018))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-170068027210884353741496598`. -/
def branch6020 : Tr ℤ :=
  (Tr.node (-170068027210884353741496598) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6021 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-614872685185185185185185186) (Tr.node (-420403587443946188340807175)
    (Tr.node (195618153364632237871674491) .nil .nil) (Tr.node (0) branch6020 .nil)) (Tr.node (0)
    (Tr.node (310945273631840796019900497) .nil .nil) (Tr.node (0) branch5037 .nil))) (Tr.node
    (0) (Tr.node (558035714285714285714285715) (Tr.node (-301204819277108433734939759) .nil .nil)
    (Tr.node (0) branch5621 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-689935064935064935064935066`. -/
def branch6022 : Tr ℤ :=
  (Tr.node (-689935064935064935064935066) (Tr.node (655136268343815513626834381) .nil (Tr.node
    (0) (Tr.node (-333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-390625000000000000000000000) (Tr.node (-284738041002277904328018223) .nil .nil) (Tr.node
    (0) branch5813 .nil)) (Tr.node (0) (Tr.node (301204819277108433734939759) .nil .nil) (Tr.node
    (0) branch4837 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `143184421534936998854524627`. -/
def branch6023 : Tr ℤ :=
  (Tr.node (143184421534936998854524627) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6024 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047620) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) .nil .nil) (Tr.node (0) branch6023 .nil)) (Tr.node (0)
    (Tr.node (336927223719676549865229110) .nil .nil) (Tr.node (0) branch5041 .nil))) (Tr.node
    (0) (Tr.node (578703703703703703703703704) (Tr.node (162760416666666666666666666) .nil .nil)
    (Tr.node (0) branch5624 .nil)) (Tr.node (0) (Tr.node (425170068027210884353741496) .nil .nil)
    (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-928469678469678469678469680`. -/
def branch6025 : Tr ℤ :=
  (Tr.node (-928469678469678469678469680) (Tr.node (-556229773462783171521035600) (Tr.node
    (-405844155844155844155844156) (Tr.node (-198412698412698412698412698) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5234 .nil))) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0)
    branch5626 .nil)) (Tr.node (0) (Tr.node (369822485207100591715976331) .nil .nil) (Tr.node (0)
    branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `128205128205128205128205128`. -/
def branch6026 : Tr ℤ :=
  (Tr.node (128205128205128205128205128) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6027 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-629578754578754578754578756) (Tr.node (400641025641025641025641026)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6026 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node (-520833333333333333333333333)
    (Tr.node (287356321839080459770114942) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node (0)
    (Tr.node (422297297297297297297297297) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-142045454545454545454545454`. -/
def branch6028 : Tr ℤ :=
  (Tr.node (-142045454545454545454545454) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6029 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-763888888888888888888888890) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 .nil)) (Tr.node
    (0) (Tr.node (-377643504531722054380664652) .nil .nil) (Tr.node (0) branch4844 .nil)))
    (Tr.node (0) (Tr.node (476579520697167755991285404) .nil (Tr.node (0) branch5285 .nil))
    (Tr.node (0) (Tr.node (-336021505376344086021505376) .nil .nil) (Tr.node (0) branch4441
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `848475355054302422723475355`. -/
def branch6030 : Tr ℤ :=
  (Tr.node (848475355054302422723475355) (Tr.node (-634057971014492753623188407) (Tr.node
    (367647058823529411764705883) (Tr.node (231910946196660482374768089) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 .nil)) (Tr.node (0) (Tr.node
    (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-172890733056708160442600276`. -/
def branch6031 : Tr ℤ :=
  (Tr.node (-172890733056708160442600276) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6032 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-702711640211640211640211641) (Tr.node (387396694214876033057851239)
    .nil (Tr.node (0) branch6031 .nil)) (Tr.node (0) (Tr.node (-368731563421828908554572271) .nil
    .nil) (Tr.node (0) branch5045 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0) (Tr.node
    (340599455040871934604904632) .nil .nil) (Tr.node (0) branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6033 : Tr ℤ :=
  (Tr.node (0) (Tr.node (835905349794238683127572017) (Tr.node (-480769230769230769230769231)
    (Tr.node (-277161862527716186252771618) .nil .nil) (Tr.node (0) branch5822 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4848 .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5212 .nil)) (Tr.node (0)
    (Tr.node (454545454545454545454545454) .nil .nil) (Tr.node (0) branch4445 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2705724851347743230678709276`. -/
def branch6034 : Tr ℤ :=
  (Tr.node (-2705724851347743230678709276) (Tr.node (2656194924392658707097555650) (Tr.node
    (1798560083921926027189185087) (Tr.node (1252480158730158730158730160) branch5812 branch6021)
    (Tr.node (0) branch5623 branch5233)) (Tr.node (0) (Tr.node (1378088197644649257552483363)
    branch6022 branch6024) (Tr.node (0) branch6025 branch5628))) (Tr.node (0) (Tr.node
    (2183501427801545981245704946) (Tr.node (1341916185666185666185666189) branch5817 branch6027)
    (Tr.node (0) branch5818 branch6029)) (Tr.node (0) (Tr.node (-1301911577188585498834806314)
    branch6030 branch6032) (Tr.node (0) branch5631 branch6033))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6035 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-616039426523297491039426524) (Tr.node (-390625000000000000000000000)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node
    (0) (Tr.node (-358166189111747851002865329) .nil .nil) (Tr.node (0) branch5048 .nil)))
    (Tr.node (0) (Tr.node (496031746031746031746031746) .nil (Tr.node (0) branch5634 .nil))
    (Tr.node (0) (Tr.node (420875420875420875420875420) .nil .nil) (Tr.node (0) branch4657
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6036 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (416666666666666666666666667)
    (Tr.node (203252032520325203252032520) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (-375375375375375375375375375) .nil .nil) (Tr.node (0) branch5050 .nil))) (Tr.node
    (0) (Tr.node (0) .nil (Tr.node (0) branch5441 .nil)) (Tr.node (0) .nil (Tr.node (0)
    branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `129265770423991726990692864`. -/
def branch6037 : Tr ℤ :=
  (Tr.node (129265770423991726990692864) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6038 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047619) (Tr.node (405844155844155844155844156) .nil
    (Tr.node (0) branch6037 .nil)) .nil) (Tr.node (0) (Tr.node (628140703517587939698492462)
    (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0)
    (Tr.node (375375375375375375375375375) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1131854256854256854256854258`. -/
def branch6039 : Tr ℤ :=
  (Tr.node (1131854256854256854256854258) (Tr.node (-545634920634920634920634922) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-346260387811634349030470914) .nil .nil) (Tr.node (0) branch5252 .nil))) (Tr.node (0)
    (Tr.node (483247422680412371134020618) (Tr.node (-200320512820512820512820512) .nil .nil)
    (Tr.node (0) branch5640 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4664 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `131440588853838065194532071`. -/
def branch6040 : Tr ℤ :=
  (Tr.node (131440588853838065194532071) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6041 : Tr ℤ :=
  (Tr.node (0) (Tr.node (707304526748971193415637861) (Tr.node (-466417910447761194029850747)
    (Tr.node (-210437710437710437710437710) .nil .nil) (Tr.node (0) branch6040 .nil)) (Tr.node
    (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859 .nil)))
    (Tr.node (0) (Tr.node (-563063063063063063063063063) (Tr.node (277777777777777777777777777)
    .nil .nil) (Tr.node (0) branch5278 .nil)) (Tr.node (0) (Tr.node (435540069686411149825783972)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `799162257495590828924162259`. -/
def branch6042 : Tr ℤ :=
  (Tr.node (799162257495590828924162259) (Tr.node (-591856060606060606060606060) (Tr.node
    (372023809523809523809523810) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) (Tr.node (0) branch5254 .nil))) (Tr.node (0) (Tr.node
    (440140845070422535211267606) (Tr.node (-288683602771362586605080831) .nil .nil) (Tr.node (0)
    branch5436 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4666 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6043 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-707304526748971193415637861) (Tr.node (448028673835125448028673835)
    (Tr.node (-268817204301075268817204301) .nil .nil) (Tr.node (0) branch5532 .nil)) .nil)
    (Tr.node (0) (Tr.node (470430107526881720430107528) (Tr.node (233644859813084112149532710)
    .nil .nil) (Tr.node (0) branch5447 .nil)) (Tr.node (0) (Tr.node (438596491228070175438596491)
    .nil .nil) (Tr.node (0) branch4456 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6044 : Tr ℤ :=
  (Tr.node (0) (Tr.node (897988505747126436781609196) (Tr.node (-485751295336787564766839378)
    .nil (Tr.node (0) branch5832 .nil)) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil
    .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node (-565245478036175710594315246)
    (Tr.node (-324675324675324675324675324) .nil .nil) (Tr.node (0) branch5449 .nil)) (Tr.node
    (0) (Tr.node (-301932367149758454106280193) .nil .nil) (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6045 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3200490790274972706711180510) (Tr.node (-1464227780017253701464227783)
    (Tr.node (-1600735780423280423280423283) branch5633 branch6035) (Tr.node (0) branch5825
    branch6036)) (Tr.node (0) (Tr.node (-1228269085411942554799697658) branch5826 branch6038)
    (Tr.node (0) branch5827 branch5828))) (Tr.node (0) (Tr.node (-1383304550888081187580727071)
    (Tr.node (-979662698412698412698412701) branch5251 branch5445) (Tr.node (0) branch6039
    branch6041)) (Tr.node (0) (Tr.node (0) branch6042 branch6043) (Tr.node (0) branch5831
    branch6044))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-121832358674463937621832358`. -/
def branch6046 : Tr ℤ :=
  (Tr.node (-121832358674463937621832358) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6047 : Tr ℤ :=
  (Tr.node (0) (Tr.node (662878787878787878787878788) (Tr.node (-419463087248322147651006711)
    (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node (0) branch6046 .nil)) (Tr.node
    (0) (Tr.node (266524520255863539445628997) .nil .nil) (Tr.node (0) branch5025 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-300842358604091456077015643) .nil .nil) (Tr.node (0)
    branch5223 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-908521303258145363408521305`. -/
def branch6048 : Tr ℤ :=
  (Tr.node (-908521303258145363408521305) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-340136054421768707482993197) .nil .nil) (Tr.node (0) branch5259 .nil))) (Tr.node (0)
    (Tr.node (504032258064516129032258064) (Tr.node (-231481481481481481481481481) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `144675925925925925925925925`. -/
def branch6049 : Tr ℤ :=
  (Tr.node (144675925925925925925925925) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6050 : Tr ℤ :=
  (Tr.node (0) (Tr.node (813802083333333333333333334) (Tr.node (-390625000000000000000000000)
    (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch6049 .nil)) (Tr.node (0)
    (Tr.node (-372578241430700447093889716) .nil .nil) (Tr.node (0) branch4878 .nil))) (Tr.node
    (0) (Tr.node (479714912280701754385964913) .nil .nil) (Tr.node (0) (Tr.node
    (425170068027210884353741496) .nil .nil) (Tr.node (0) branch4462 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-683719433719433719433719436`. -/
def branch6051 : Tr ℤ :=
  (Tr.node (-683719433719433719433719436) (Tr.node (651041666666666666666666667) (Tr.node
    (-505050505050505050505050505) (Tr.node (-248262164846077457795431976) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) .nil .nil) (Tr.node (0) branch5261
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) .nil .nil) (Tr.node
    (0) branch5837 .nil)) (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil) (Tr.node
    (0) branch4867 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6052 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553542673107890499194847021) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (515109890109890109890109890) (Tr.node (221238938053097345132743362) .nil .nil) (Tr.node (0)
    branch5648 .nil)) (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) (Tr.node (0)
    branch4672 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-170881749829118250170881749`. -/
def branch6053 : Tr ℤ :=
  (Tr.node (-170881749829118250170881749) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6054 : Tr ℤ :=
  (Tr.node (0) (Tr.node (578703703703703703703703705) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) .nil .nil) (Tr.node (0) branch6053 .nil)) (Tr.node (0)
    (Tr.node (314070351758793969849246231) .nil .nil) (Tr.node (0) branch5063 .nil))) (Tr.node
    (0) (Tr.node (548245614035087719298245614) (Tr.node (227686703096539162112932604) .nil .nil)
    (Tr.node (0) branch4510 .nil)) (Tr.node (0) (Tr.node (-440917107583774250440917107) .nil
    .nil) (Tr.node (0) branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-832421091041780696953110749`. -/
def branch6055 : Tr ℤ :=
  (Tr.node (-832421091041780696953110749) (Tr.node (-678294573643410852713178295) (Tr.node
    (347222222222222222222222222) (Tr.node (-254323499491353001017293997) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4732 .nil))) (Tr.node (0) (Tr.node
    (545851528384279475982532751) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0)
    branch4677 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6056 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-460687960687960687960687961) .nil (Tr.node (0) branch5640
    .nil)) (Tr.node (0) (Tr.node (344352617079889807162534435) .nil .nil) (Tr.node (0) branch4573
    .nil))) (Tr.node (0) (Tr.node (558035714285714285714285715) (Tr.node
    (-316055625790139064475347661) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-325520833333333333333333333) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6057 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2062125167540880090755728620) (Tr.node (1742397683422119512345076258)
    (Tr.node (-909785210380448475686570927) branch5835 branch6047) (Tr.node (0) branch6048
    branch6050)) (Tr.node (0) (Tr.node (1405423280423280423280423283) branch6051 branch5647)
    (Tr.node (0) branch6052 branch5840))) (Tr.node (0) (Tr.node (2196179334242486073676954106)
    (Tr.node (1372801372801372801372801376) branch5842 branch6054) (Tr.node (0) branch6055
    branch6056)) (Tr.node (0) (Tr.node (1642969185115566694514062939) branch5845 branch5267)
    (Tr.node (0) branch5846 branch5848))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-170415814587593728698023176`. -/
def branch6058 : Tr ℤ :=
  (Tr.node (-170415814587593728698023176) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6059 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (-183823529411764705882352941) .nil .nil) (Tr.node (0) branch6058 .nil)) (Tr.node (0)
    (Tr.node (-270562770562770562770562770) .nil .nil) (Tr.node (0) branch4501 .nil))) (Tr.node
    (0) (Tr.node (-595238095238095238095238095) (Tr.node (-302297460701330108827085852) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (328083989501312335958005249) .nil .nil) (Tr.node (0)
    branch4682 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `130616509926854754440961337`. -/
def branch6060 : Tr ℤ :=
  (Tr.node (130616509926854754440961337) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6061 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-739247311827956989247311829) (Tr.node (434027777777777777777777778)
    (Tr.node (-270855904658721560130010834) .nil .nil) (Tr.node (0) branch6060 .nil)) (Tr.node
    (0) (Tr.node (-244140625000000000000000000) .nil .nil) (Tr.node (0) branch4528 .nil)))
    (Tr.node (0) (Tr.node (-496031746031746031746031746) .nil (Tr.node (0) branch5461 .nil))
    (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `864055299539170506912442398`. -/
def branch6062 : Tr ℤ :=
  (Tr.node (864055299539170506912442398) (Tr.node (663481953290870488322717622) (Tr.node
    (352443609022556390977443609) (Tr.node (-162760416666666666666666666) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (320512820512820512820512820) .nil .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (-516528925619834710743801653) (Tr.node
    (-285714285714285714285714285) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4880
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `150602409638554216867469879`. -/
def branch6063 : Tr ℤ :=
  (Tr.node (150602409638554216867469879) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6064 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-670077972709551656920077973) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0) branch6063 .nil)) (Tr.node (0)
    (Tr.node (-366032210834553440702781844) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch4651 .nil)) (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) (Tr.node (0)
    branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-106837606837606837606837606`. -/
def branch6065 : Tr ℤ :=
  (Tr.node (-106837606837606837606837606) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6066 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (411184210526315789473684211)
    (Tr.node (230627306273062730627306273) .nil .nil) (Tr.node (0) branch6065 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5076 .nil))) (Tr.node (0) (Tr.node (609756097560975609756097560) .nil
    (Tr.node (0) branch5663 .nil)) (Tr.node (0) (Tr.node (-444049733570159857904085257) .nil
    .nil) (Tr.node (0) branch4482 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6067 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-779478458049886621315192745) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4885 .nil))) (Tr.node
    (0) (Tr.node (461497890295358649789029536) (Tr.node (238095238095238095238095238) .nil .nil)
    (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node (429553264604810996563573883) .nil .nil)
    (Tr.node (0) branch4485 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `979662698412698412698412700`. -/
def branch6068 : Tr ℤ :=
  (Tr.node (979662698412698412698412700) (Tr.node (-642437591776798825256975037) (Tr.node
    (-388198757763975155279503106) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) .nil .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-473484848484848484848484848) (Tr.node
    (-288350634371395617070357554) .nil .nil) (Tr.node (0) branch5856 .nil)) (Tr.node (0)
    (Tr.node (357142857142857142857142857) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6069 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-813802083333333333333333334) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) .nil .nil) (Tr.node (0) branch4796 .nil)) (Tr.node (0)
    (Tr.node (-370370370370370370370370370) .nil .nil) (Tr.node (0) branch4817 .nil))) (Tr.node
    (0) (Tr.node (-501145475372279495990836198) .nil (Tr.node (0) branch5469 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `159642401021711366538952745`. -/
def branch6070 : Tr ℤ :=
  (Tr.node (159642401021711366538952745) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1244488536155202821869488539`. -/
def branch6071 : Tr ℤ :=
  (Tr.node (1244488536155202821869488539) (Tr.node (545634920634920634920634922) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 .nil)) (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-580495356037151702786377709) .nil (Tr.node (0) branch5667 .nil))
    (Tr.node (0) (Tr.node (359195402298850574712643678) .nil .nil) (Tr.node (0) branch4691
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6072 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-715648854961832061068702291) (Tr.node (-372023809523809523809523810)
    (Tr.node (231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) .nil .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-324254215304798962386511024) .nil .nil) (Tr.node (0) branch5471
    .nil)) (Tr.node (0) (Tr.node (462962962962962962962962962) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6073 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2001680937348246089118979211) (Tr.node (-1294256380757355416224811941)
    (Tr.node (1230089836860670194003527340) branch5850 branch6059) (Tr.node (0) branch5659
    branch6061)) (Tr.node (0) (Tr.node (0) branch6062 branch6064) (Tr.node (0) branch5853
    branch5662))) (Tr.node (0) (Tr.node (0) (Tr.node (1345899470899470899470899473) branch5854
    branch6066) (Tr.node (0) branch5855 branch6067)) (Tr.node (0) (Tr.node
    (-1243435970879579902136293116) branch6068 branch6069) (Tr.node (0) branch6071 branch6072))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1088514109347442680776014110`. -/
def branch6074 : Tr ℤ :=
  (Tr.node (1088514109347442680776014110) (Tr.node (-659879336349924585218702866) (Tr.node
    (-393081761006289308176100629) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) .nil .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) (Tr.node (0) branch4696
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `152068126520681265206812652`. -/
def branch6075 : Tr ℤ :=
  (Tr.node (152068126520681265206812652) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6076 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737847222222222222222222222) (Tr.node (418526785714285714285714286)
    .nil (Tr.node (0) branch6075 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5081 .nil)))
    (Tr.node (0) (Tr.node (476579520697167755991285404) (Tr.node (-313676286072772898368883312)
    .nil .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node
    (-300480769230769230769230769) .nil .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6077 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-662331406551059730250481697) (Tr.node (0) (Tr.node
    (257201646090534979423868312) .nil .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5084 .nil))) (Tr.node (0)
    (Tr.node (621890547263681592039800995) (Tr.node (-307503075030750307503075030) .nil .nil)
    (Tr.node (0) branch5479 .nil)) (Tr.node (0) (Tr.node (420875420875420875420875420) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-778190063904349618635332923`. -/
def branch6078 : Tr ℤ :=
  (Tr.node (-778190063904349618635332923) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (192604006163328197226502311) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (336021505376344086021505376) .nil .nil) (Tr.node (0) branch5288 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-263713080168776371308016877) .nil .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-171115674195756331279945242`. -/
def branch6079 : Tr ℤ :=
  (Tr.node (-171115674195756331279945242) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6080 : Tr ℤ :=
  (Tr.node (0) (Tr.node (731749311294765840220385675) (Tr.node (-429061784897025171624713959)
    (Tr.node (144675925925925925925925925) .nil .nil) (Tr.node (0) branch6079 .nil)) (Tr.node (0)
    (Tr.node (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4730 .nil))) (Tr.node
    (0) (Tr.node (-446428571428571428571428572) .nil (Tr.node (0) branch5672 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4701 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1092140072403230297967140073`. -/
def branch6081 : Tr ℤ :=
  (Tr.node (1092140072403230297967140073) (Tr.node (639619883040935672514619883) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4686 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) .nil (Tr.node (0) branch5275 .nil)) (Tr.node (0)
    (Tr.node (-325520833333333333333333333) .nil .nil) (Tr.node (0) branch4703 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `837053571428571428571428573`. -/
def branch6082 : Tr ℤ :=
  (Tr.node (837053571428571428571428573) (Tr.node (-672043010752688172043010752) (Tr.node
    (337230215827338129496402878) .nil .nil) (Tr.node (0) (Tr.node (-337381916329284750337381916)
    .nil .nil) (Tr.node (0) branch5292 .nil))) (Tr.node (0) (Tr.node
    (-525210084033613445378151261) .nil (Tr.node (0) branch5869 .nil)) (Tr.node (0) (Tr.node
    (-284090909090909090909090909) .nil .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-173010380622837370242214532`. -/
def branch6083 : Tr ℤ :=
  (Tr.node (-173010380622837370242214532) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6084 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-694444444444444444444444446) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch6083 .nil)) (Tr.node (0)
    (Tr.node (-369276218611521418020679468) .nil .nil) (Tr.node (0) branch5089 .nil))) (Tr.node
    (0) (Tr.node (-497724687144482366325369739) (Tr.node (-219298245614035087719298245) .nil
    .nil) (Tr.node (0) branch4891 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil
    .nil) (Tr.node (0) branch4495 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3036054941027770570710281446`. -/
def branch6085 : Tr ℤ :=
  (Tr.node (-3036054941027770570710281446) (Tr.node (2766689555857684908965862783) (Tr.node
    (2015573972810814916078073975) (Tr.node (0) branch5860 branch5671) (Tr.node (0) branch6074
    branch6076)) (Tr.node (0) (Tr.node (-914902998236331569664903003) branch5863 branch6077)
    (Tr.node (0) branch6078 branch5866))) (Tr.node (0) (Tr.node (-1347745803888829859829465107)
    (Tr.node (-1081442797244684037136867329) branch5868 branch6080) (Tr.node (0) branch6081
    branch5088)) (Tr.node (0) (Tr.node (0) branch6082 branch6084) (Tr.node (0) branch5871
    branch5873))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6086 : Tr ℤ :=
  (Tr.node (0) (Tr.node (682043650793650793650793652) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch6070 .nil)) (Tr.node (0)
    (Tr.node (-375939849624060150375939849) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-518979833926453143534994070) (Tr.node (-205592105263157894736842105) .nil .nil) (Tr.node
    (0) branch5223 .nil)) (Tr.node (0) (Tr.node (438596491228070175438596491) .nil .nil) (Tr.node
    (0) branch4501 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-722789115646258503401360546`. -/
def branch6087 : Tr ℤ :=
  (Tr.node (-722789115646258503401360546) (Tr.node (0) (Tr.node (-289351851851851851851851852)
    (Tr.node (-249750249750249750249750249) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4445 .nil))) (Tr.node (0) (Tr.node (-469924812030075187969924812) (Tr.node
    (-286368843069873997709049255) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0)
    (Tr.node (-405186385737439222042139384) .nil .nil) (Tr.node (0) branch4905 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6088 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-441176470588235294117647059) (Tr.node
    (200000000000000000000000000) .nil .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0) (Tr.node
    (320512820512820512820512820) .nil .nil) (Tr.node (0) branch4942 .nil))) (Tr.node (0)
    (Tr.node (-631313131313131313131313131) (Tr.node (257201646090534979423868312) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node (0) branch4503
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `767668178382464096749811037`. -/
def branch6089 : Tr ℤ :=
  (Tr.node (767668178382464096749811037) (Tr.node (0) (Tr.node (-503018108651911468812877263)
    (Tr.node (-154320987654320987654320987) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-332005312084993359893758300) .nil .nil) (Tr.node (0) branch5302 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (262605042016806722689075630) .nil .nil) .nil) (Tr.node (0) .nil
    (Tr.node (0) branch4909 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-171585449553877831159917638`. -/
def branch6090 : Tr ℤ :=
  (Tr.node (-171585449553877831159917638) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6091 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (432525951557093425605536332)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 .nil)) (Tr.node
    (0) (Tr.node (-277777777777777777777777777) .nil .nil) (Tr.node (0) branch5098 .nil)))
    (Tr.node (0) (Tr.node (578703703703703703703703704) .nil (Tr.node (0) branch5682 .nil))
    (Tr.node (0) (Tr.node (-445632798573975044563279857) .nil .nil) (Tr.node (0) branch4505
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `958994708994708994708994710`. -/
def branch6092 : Tr ℤ :=
  (Tr.node (958994708994708994708994710) (Tr.node (620039682539682539682539683) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5304 .nil))) (Tr.node (0) (Tr.node (555555555555555555555555555) (Tr.node
    (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch5684 .nil)) (Tr.node (0)
    (Tr.node (-421585160202360876897133220) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6093 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-711697722567287784679089028) (Tr.node (-449640287769784172661870504)
    (Tr.node (224014336917562724014336917) .nil .nil) (Tr.node (0) branch6046 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5102 .nil))) (Tr.node (0) (Tr.node (434027777777777777777777777)
    (Tr.node (-312109862671660424469413233) .nil .nil) (Tr.node (0) branch5278 .nil)) (Tr.node
    (0) (Tr.node (-458715596330275229357798165) .nil .nil) (Tr.node (0) branch4510 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `164690382081686429512516469`. -/
def branch6094 : Tr ℤ :=
  (Tr.node (164690382081686429512516469) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1199613617376775271512113617`. -/
def branch6095 : Tr ℤ :=
  (Tr.node (1199613617376775271512113617) (Tr.node (686369509043927648578811370) (Tr.node
    (347222222222222222222222222) .nil (Tr.node (0) branch6094 .nil)) (Tr.node (0) (Tr.node
    (-354609929078014184397163120) .nil .nil) (Tr.node (0) branch4808 .nil))) (Tr.node (0)
    (Tr.node (-584112149532710280373831776) (Tr.node (-300120048019207683073229291) .nil .nil)
    (Tr.node (0) branch5687 .nil)) (Tr.node (0) (Tr.node (324675324675324675324675324) .nil .nil)
    (Tr.node (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6096 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3506374025267825497811257745) (Tr.node (0) (Tr.node
    (-1005552074631021999443052075) branch5875 branch5679) (Tr.node (0) branch5876 branch6086))
    (Tr.node (0) (Tr.node (-1258226867982965543941153700) branch6087 branch6088) (Tr.node (0)
    branch5879 branch5881))) (Tr.node (0) (Tr.node (-1735404613538040083530945412) (Tr.node
    (-1818783068783068783068783071) branch6089 branch6091) (Tr.node (0) branch6092 branch5882))
    (Tr.node (0) (Tr.node (-1146619418150518628987528513) branch5884 branch6093) (Tr.node (0)
    branch6095 branch5885))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6097 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-418994413407821229050279330) (Tr.node
    (195312500000000000000000000) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (340136054421768707482993197) .nil .nil) (Tr.node (0) branch5106 .nil))) (Tr.node (0)
    (Tr.node (-586854460093896713615023474) .nil .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch4718 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-122549019607843137254901960`. -/
def branch6098 : Tr ℤ :=
  (Tr.node (-122549019607843137254901960) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6099 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (411184210526315789473684211) (Tr.node
    (-269541778975741239892183288) .nil .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5108 .nil))) (Tr.node
    (0) (Tr.node (542534722222222222222222222) (Tr.node (297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (440917107583774250440917107) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `870811287477954144620811289`. -/
def branch6100 : Tr ℤ :=
  (Tr.node (870811287477954144620811289) (Tr.node (-578703703703703703703703704) (Tr.node
    (440140845070422535211267605) (Tr.node (-173611111111111111111111111) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) (Tr.node (0) branch5312
    .nil))) (Tr.node (0) (Tr.node (469924812030075187969924812) (Tr.node
    (-284252416145537237066515065) .nil .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-171762281003091721058055650`. -/
def branch6101 : Tr ℤ :=
  (Tr.node (-171762281003091721058055650) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6102 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-652896486229819563152896486) (Tr.node (0) .nil (Tr.node (0) branch6101
    .nil)) (Tr.node (0) (Tr.node (-363636363636363636363636363) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-617792421746293245469522241) (Tr.node (229779411764705882352941176) .nil .nil)
    (Tr.node (0) branch5691 .nil)) (Tr.node (0) (Tr.node (-446827524575513851653261840) .nil
    .nil) (Tr.node (0) branch4514 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-910951382649495857043026857`. -/
def branch6103 : Tr ℤ :=
  (Tr.node (-910951382649495857043026857) (Tr.node (-552208835341365461847389559) (Tr.node
    (378787878787878787878787879) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-294985250737463126843657817) .nil .nil) (Tr.node (0) branch5693 .nil))
    (Tr.node (0) (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch4722
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `128073770491803278688524590`. -/
def branch6104 : Tr ℤ :=
  (Tr.node (128073770491803278688524590) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6105 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-624432334241598546775658492) (Tr.node (372023809523809523809523810)
    (Tr.node (218722659667541557305336832) .nil .nil) (Tr.node (0) branch6104 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node (-496031746031746031746031746)
    (Tr.node (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-440528634361233480176211453) .nil .nil) (Tr.node (0) branch4724 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `892857142857142857142857144`. -/
def branch6106 : Tr ℤ :=
  (Tr.node (892857142857142857142857144) (Tr.node (0) (Tr.node (-384615384615384615384615384)
    (Tr.node (218531468531468531468531468) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (252016129032258064516129032) .nil .nil) (Tr.node (0) branch5318 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (-220458553791887125220458553) .nil .nil)
    (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6107 : Tr ℤ :=
  (Tr.node (0) (Tr.node (790550595238095238095238096) (Tr.node (-442739079102715466351829988)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch5856 .nil)) (Tr.node
    (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch5116 .nil)))
    (Tr.node (0) (Tr.node (-634517766497461928934010152) (Tr.node (-309597523219814241486068111)
    .nil .nil) (Tr.node (0) branch5506 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2023330078895653622208909848`. -/
def branch6108 : Tr ℤ :=
  (Tr.node (-2023330078895653622208909848) (Tr.node (-2151515439943608324712888780) (Tr.node (0)
    (Tr.node (1230089836860670194003527338) branch5888 branch6097) (Tr.node (0) branch5890
    branch6099)) (Tr.node (0) (Tr.node (0) branch6100 branch6102) (Tr.node (0) branch6103
    branch5895))) (Tr.node (0) (Tr.node (2052640300398683250975271354) (Tr.node
    (1413690476190476190476190477) branch5897 branch6105) (Tr.node (0) branch5898 branch5899))
    (Tr.node (0) (Tr.node (-1139452005541279358734388716) branch6106 branch6107) (Tr.node (0)
    branch5901 branch5509))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-170357751277683134582623509`. -/
def branch6109 : Tr ℤ :=
  (Tr.node (-170357751277683134582623509) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6110 : Tr ℤ :=
  (Tr.node (0) (Tr.node (675154320987654320987654322) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) .nil .nil) (Tr.node (0) branch6109 .nil)) (Tr.node (0)
    (Tr.node (-357398141529664045746962115) .nil .nil) (Tr.node (0) branch5120 .nil))) (Tr.node
    (0) (Tr.node (546647230320699708454810496) (Tr.node (226449275362318840579710144) .nil .nil)
    (Tr.node (0) branch5701 .nil)) (Tr.node (0) (Tr.node (363901018922852983988355167) .nil .nil)
    (Tr.node (0) branch4730 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1059094809094809094809094811`. -/
def branch6111 : Tr ℤ :=
  (Tr.node (1059094809094809094809094811) (Tr.node (-664388762338648443432042521) (Tr.node
    (-394321766561514195583596215) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5322 .nil))) (Tr.node (0) (Tr.node
    (538793103448275862068965517) (Tr.node (254065040650406504065040650) .nil .nil) (Tr.node (0)
    branch5703 .nil)) (Tr.node (0) (Tr.node (390625000000000000000000000) .nil .nil) (Tr.node (0)
    branch4732 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-174155346569139672587948450`. -/
def branch6112 : Tr ℤ :=
  (Tr.node (-174155346569139672587948450) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6113 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (202922077922077922077922077) .nil .nil) (Tr.node (0) branch6112 .nil)) (Tr.node (0) (Tr.node
    (351617440225035161744022503) .nil .nil) (Tr.node (0) branch4918 .nil))) (Tr.node (0)
    (Tr.node (467414529914529914529914531) (Tr.node (-314267756128221244500314267) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1036029942279942279942279945`. -/
def branch6114 : Tr ℤ :=
  (Tr.node (1036029942279942279942279945) (Tr.node (651041666666666666666666667) (Tr.node
    (372023809523809523809523810) (Tr.node (137061403508771929824561403) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) (Tr.node (0) branch5327
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296384113811499703615886188) .nil .nil) (Tr.node
    (0) branch5705 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6115 : Tr ℤ :=
  (Tr.node (0) (Tr.node (737847222222222222222222222) (Tr.node (-430539609644087256027554535)
    .nil (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil
    .nil) (Tr.node (0) branch5127 .nil))) (Tr.node (0) (Tr.node (-609756097560975609756097561)
    (Tr.node (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (332446808510638297872340425) .nil .nil) (Tr.node (0) branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6116 : Tr ℤ :=
  (Tr.node (0) (Tr.node (716145833333333333333333334) (Tr.node (-464684014869888475836431227)
    (Tr.node (238549618320610687022900763) .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4929 .nil))) (Tr.node (0) (Tr.node (566123188405797101449275362)
    (Tr.node (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5518 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-762742282842785355348169420`. -/
def branch6117 : Tr ℤ :=
  (Tr.node (-762742282842785355348169420) (Tr.node (0) (Tr.node (-387797311271975180972078594)
    (Tr.node (188253012048192771084337349) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-338066260987153482082488167) .nil .nil) (Tr.node (0) branch4764 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288184438040345821325648414) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-254065040650406504065040650) .nil .nil) (Tr.node (0) branch4741 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6118 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-700815494393476044852191642) (Tr.node (-405844155844155844155844155)
    .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (355618776671408250355618776) .nil
    .nil) (Tr.node (0) branch5130 .nil))) (Tr.node (0) (Tr.node (534188034188034188034188034)
    .nil (Tr.node (0) branch5521 .nil)) (Tr.node (0) (Tr.node (416666666666666666666666666) .nil
    .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6119 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1144461820299140873303552732) (Tr.node
    (1269841269841269841269841272) branch5904 branch6110) (Tr.node (0) branch6111 branch6113))
    (Tr.node (0) (Tr.node (-1066183178252143769385148698) branch5906 branch5513) (Tr.node (0)
    branch6114 branch5909))) (Tr.node (0) (Tr.node (2304426164488812213436868056) (Tr.node
    (1405816956412194507432602673) branch5911 branch6115) (Tr.node (0) branch5708 branch6116))
    (Tr.node (0) (Tr.node (1627468193052074631021999449) branch6117 branch6118) (Tr.node (0)
    branch5913 branch5915))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-923096511331805449452508277`. -/
def branch6120 : Tr ℤ :=
  (Tr.node (-923096511331805449452508277) (Tr.node (-694444444444444444444444444) (Tr.node
    (372023809523809523809523810) (Tr.node (189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch4749
    .nil))) (Tr.node (0) (Tr.node (488281250000000000000000000) (Tr.node
    (-220458553791887125220458553) .nil .nil) (Tr.node (0) branch5713 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4746 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-173913043478260869565217391`. -/
def branch6121 : Tr ℤ :=
  (Tr.node (-173913043478260869565217391) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6122 : Tr ℤ :=
  (Tr.node (0) (Tr.node (670077972709551656920077973) (Tr.node (-416666666666666666666666666)
    (Tr.node (-270124257158292814694759589) .nil .nil) (Tr.node (0) branch6121 .nil)) (Tr.node
    (0) (Tr.node (-373412994772218073188946975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (444613821138211382113821139) (Tr.node (234962406015037593984962406) .nil .nil) (Tr.node (0)
    branch5528 .nil)) (Tr.node (0) (Tr.node (384024577572964669738863287) .nil .nil) (Tr.node (0)
    branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-171998624011007911936704506`. -/
def branch6123 : Tr ℤ :=
  (Tr.node (-171998624011007911936704506) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6124 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (408496732026143790849673203) (Tr.node
    (-165343915343915343915343915) .nil .nil) (Tr.node (0) branch6123 .nil)) (Tr.node (0)
    (Tr.node (-364697301239970824215900802) .nil .nil) (Tr.node (0) branch5139 .nil))) (Tr.node
    (0) (Tr.node (516528925619834710743801653) (Tr.node (-307314074984634296250768285) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil) (Tr.node (0) branch4538
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1076961233211233211233211236`. -/
def branch6125 : Tr ℤ :=
  (Tr.node (1076961233211233211233211236) (Tr.node (-557583130575831305758313058) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (328947368421052631578947368) .nil .nil) (Tr.node (0) branch5338 .nil))) (Tr.node (0)
    (Tr.node (532670454545454545454545454) .nil (Tr.node (0) branch4951 .nil)) (Tr.node (0)
    (Tr.node (-424088210347752332485156912) .nil .nil) (Tr.node (0) branch4749 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6126 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-263296471827277514481305950) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0) branch5142 .nil))) (Tr.node
    (0) (Tr.node (-605815831987075928917609047) .nil (Tr.node (0) branch5717 .nil)) (Tr.node (0)
    (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `971395502645502645502645505`. -/
def branch6127 : Tr ℤ :=
  (Tr.node (971395502645502645502645505) (Tr.node (-683060109289617486338797814) (Tr.node
    (-399361022364217252396166134) .nil .nil) (Tr.node (0) (Tr.node (258264462809917355371900826)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) (Tr.node
    (-292911540714704159343878148) .nil .nil) (Tr.node (0) branch5719 .nil)) (Tr.node (0)
    (Tr.node (-418410041841004184100418410) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-174886323889471843301853795`. -/
def branch6128 : Tr ℤ :=
  (Tr.node (-174886323889471843301853795) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6129 : Tr ℤ :=
  (Tr.node (0) (Tr.node (885416666666666666666666667) (Tr.node (-462392108508014796547472256)
    (Tr.node (204248366013071895424836601) .nil .nil) (Tr.node (0) branch6128 .nil)) .nil)
    (Tr.node (0) (Tr.node (-525525525525525525525525525) (Tr.node (-248015873015873015873015873)
    .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4542 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6130 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-692346424974823766364551864) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4817 .nil))) (Tr.node (0) (Tr.node (-482253086419753086419753086)
    (Tr.node (-310366232153941651148355058) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4545 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-974577480872444901221879640`. -/
def branch6131 : Tr ℤ :=
  (Tr.node (-974577480872444901221879640) (Tr.node (670770202020202020202020202) .nil (Tr.node
    (0) (Tr.node (-352360817477096546863988724) .nil .nil) (Tr.node (0) branch5146 .nil)))
    (Tr.node (0) (Tr.node (-576036866359447004608294931) (Tr.node (280583613916947250280583613)
    .nil .nil) (Tr.node (0) branch5721 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6132 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612247) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) .nil .nil) (Tr.node (0) branch5926 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) .nil .nil) (Tr.node (0) branch4945 .nil))) (Tr.node
    (0) (Tr.node (-520833333333333333333333333) (Tr.node (242248062015503875968992248) .nil .nil)
    (Tr.node (0) branch4749 .nil)) (Tr.node (0) (Tr.node (-483091787439613526570048309) .nil
    .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4413822057612366061593982833`. -/
def branch6133 : Tr ℤ :=
  (Tr.node (4413822057612366061593982833) (Tr.node (-1651490766763184445594138395) (Tr.node (0)
    (Tr.node (0) branch5917 branch5712) (Tr.node (0) branch6120 branch6122)) (Tr.node (0)
    (Tr.node (-904849119134833420547706266) branch5920 branch6124) (Tr.node (0) branch6125
    branch5922))) (Tr.node (0) (Tr.node (2288326101437343859232441119) (Tr.node
    (1410934744268077601410934748) branch5534 branch6126) (Tr.node (0) branch6127 branch6129))
    (Tr.node (0) (Tr.node (-1319270398217766638819270399) branch4943 branch6130) (Tr.node (0)
    branch6131 branch6132))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-170590242238143978164448993`. -/
def branch6134 : Tr ℤ :=
  (Tr.node (-170590242238143978164448993) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6135 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-632440476190476190476190477) (Tr.node (353107344632768361581920904)
    (Tr.node (-186011904761904761904761904) .nil .nil) (Tr.node (0) branch6134 .nil)) (Tr.node
    (0) (Tr.node (-358422939068100358422939068) .nil .nil) (Tr.node (0) branch5149 .nil)))
    (Tr.node (0) (Tr.node (520833333333333333333333333) (Tr.node (-302846759539672925499697153)
    .nil .nil) (Tr.node (0) branch5725 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-719363574813811780636425189`. -/
def branch6136 : Tr ℤ :=
  (Tr.node (-719363574813811780636425189) (Tr.node (667735042735042735042735043) (Tr.node
    (360576923076923076923076923) .nil .nil) (Tr.node (0) (Tr.node (306372549019607843137254901)
    .nil .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (250000000000000000000000000) .nil .nil) (Tr.node (0) branch5930 .nil)) (Tr.node (0) (Tr.node
    (303398058252427184466019417) .nil .nil) (Tr.node (0) branch4949 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6137 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-676007866273352999016715832) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch5153 .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095) (Tr.node
    (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (-451671183378500451671183378) .nil .nil) (Tr.node (0) branch4553 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `910479323308270676691729324`. -/
def branch6138 : Tr ℤ :=
  (Tr.node (910479323308270676691729324) (Tr.node (644329896907216494845360825) (Tr.node (0)
    (Tr.node (226449275362318840579710144) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) .nil .nil) (Tr.node (0) branch5351 .nil))) (Tr.node (0)
    (Tr.node (442216981132075471698113208) .nil (Tr.node (0) branch5935 .nil)) (Tr.node (0)
    (Tr.node (384024577572964669738863287) .nil .nil) (Tr.node (0) branch4953 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6139 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-645539906103286384976525823) (Tr.node (-432525951557093425605536332)
    (Tr.node (250000000000000000000000000) .nil .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (271739130434782608695652173) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-548245614035087719298245614) (Tr.node (267094017094017094017094017) .nil .nil) (Tr.node (0)
    branch5733 .nil)) (Tr.node (0) (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-175377060680462995440196422`. -/
def branch6140 : Tr ℤ :=
  (Tr.node (-175377060680462995440196422) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6141 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) (Tr.node (0) branch6140 .nil)) (Tr.node (0)
    (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4955 .nil))) (Tr.node
    (0) (Tr.node (-533211456429006703229737965) .nil (Tr.node (0) branch5546 .nil)) (Tr.node (0)
    (Tr.node (450450450450450450450450450) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-885225885225885225885225886`. -/
def branch6142 : Tr ℤ :=
  (Tr.node (-885225885225885225885225886) (Tr.node (600137174211248285322359398) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288850375505488157134604274) .nil .nil) (Tr.node (0) branch5938
    .nil)) (Tr.node (0) (Tr.node (-410172272354388843314191960) .nil .nil) (Tr.node (0)
    branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `144425187752744078567302137`. -/
def branch6143 : Tr ℤ :=
  (Tr.node (144425187752744078567302137) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6144 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-828598484848484848484848484) (Tr.node (-449101796407185628742514970)
    .nil (Tr.node (0) branch6143 .nil)) (Tr.node (0) (Tr.node (-371195248700816629547141796) .nil
    .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0) (Tr.node (462962962962962962962962963)
    (Tr.node (259605399792315680166147455) .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node (0)
    (Tr.node (343406593406593406593406593) .nil .nil) (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6145 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-592161929371231696813092163) (Tr.node (416666666666666666666666666)
    (Tr.node (216450216450216450216450216) .nil .nil) (Tr.node (0) branch4938 .nil)) (Tr.node (0)
    (Tr.node (-279017857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (484496124031007751937984496) (Tr.node (-204248366013071895424836601) .nil .nil) (Tr.node (0)
    branch5736 .nil)) (Tr.node (0) (Tr.node (-432900432900432900432900432) .nil .nil) (Tr.node
    (0) branch4766 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6146 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2384263065930756566511837618) (Tr.node (-1492938128645042989728232248)
    (Tr.node (-996808143547273982056590755) branch5929 branch6135) (Tr.node (0) branch5728
    branch5543)) (Tr.node (0) (Tr.node (-2054742614638447971781305118) branch6136 branch6137)
    (Tr.node (0) branch5932 branch5934))) (Tr.node (0) (Tr.node (2481481940502921560879548833)
    (Tr.node (-989558281224947891614558285) branch6138 branch6139) (Tr.node (0) branch5937
    branch6141)) (Tr.node (0) (Tr.node (1714190186640844535581377689) branch6142 branch6144)
    (Tr.node (0) branch6145 branch5941))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-170010200612036722203332199`. -/
def branch6147 : Tr ℤ :=
  (Tr.node (-170010200612036722203332199) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6148 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-601487314085739282589676292) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) (Tr.node (0) branch6147 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5157 .nil))) (Tr.node (0) (Tr.node (551470588235294117647058823)
    .nil (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node (-435161009573542210617928633) .nil
    .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `992063492063492063492063493`. -/
def branch6149 : Tr ℤ :=
  (Tr.node (992063492063492063492063493) (Tr.node (569661458333333333333333334) (Tr.node
    (-391849529780564263322884013) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5359
    .nil))) (Tr.node (0) (Tr.node (534188034188034188034188034) (Tr.node
    (-289855072463768115942028985) .nil .nil) (Tr.node (0) branch4724 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6150 : Tr ℤ :=
  (Tr.node (0) (Tr.node (835298742138364779874213837) (Tr.node (-452352231604342581423401689)
    (Tr.node (148809523809523809523809523) .nil .nil) (Tr.node (0) branch5169 .nil)) (Tr.node (0)
    (Tr.node (325520833333333333333333333) .nil .nil) (Tr.node (0) branch5159 .nil))) (Tr.node
    (0) (Tr.node (543478260869565217391304348) (Tr.node (300480769230769230769230769) .nil .nil)
    (Tr.node (0) branch5552 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4564 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-112410071942446043165467625`. -/
def branch6151 : Tr ℤ :=
  (Tr.node (-112410071942446043165467625) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6152 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (-435540069686411149825783972)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5162 .nil))) (Tr.node (0) (Tr.node (-558035714285714285714285714)
    (Tr.node (-306936771025168815224063842) .nil .nil) (Tr.node (0) branch5741 .nil)) (Tr.node
    (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4566 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-170940170940170940170940170`. -/
def branch6153 : Tr ℤ :=
  (Tr.node (-170940170940170940170940170) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6154 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-427594070695553021664766248) (Tr.node
    (-171703296703296703296703296) .nil .nil) (Tr.node (0) branch6153 .nil)) (Tr.node (0)
    (Tr.node (-359971202303815694744420446) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (563063063063063063063063063) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1153962742504409171075837745`. -/
def branch6155 : Tr ℤ :=
  (Tr.node (-1153962742504409171075837745) (Tr.node (-679875679875679875679875680) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch4885 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-204248366013071895424836601) .nil .nil) (Tr.node (0) branch5746
    .nil)) (Tr.node (0) (Tr.node (-417710944026733500417710944) .nil .nil) (Tr.node (0)
    branch4776 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `131027253668763102725366876`. -/
def branch6156 : Tr ℤ :=
  (Tr.node (131027253668763102725366876) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6157 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-761351052048726467331118495) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) .nil .nil) (Tr.node (0) branch6156 .nil)) (Tr.node (0)
    (Tr.node (282805429864253393665158371) .nil .nil) (Tr.node (0) branch4597 .nil))) (Tr.node
    (0) (Tr.node (-482253086419753086419753086) (Tr.node (303030303030303030303030303) .nil .nil)
    (Tr.node (0) branch5557 .nil)) (Tr.node (0) (Tr.node (-467726847521047708138447146) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-740418118466898954703832755`. -/
def branch6158 : Tr ℤ :=
  (Tr.node (-740418118466898954703832755) (Tr.node (676406926406926406926406926) (Tr.node
    (320512820512820512820512821) .nil .nil) (Tr.node (0) (Tr.node (-336700336700336700336700336)
    .nil .nil) (Tr.node (0) branch5367 .nil))) (Tr.node (0) (Tr.node
    (-523012552301255230125523013) .nil (Tr.node (0) branch5705 .nil)) (Tr.node (0) .nil (Tr.node
    (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-132275132275132275132275132`. -/
def branch6159 : Tr ℤ :=
  (Tr.node (-132275132275132275132275132) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6160 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (443262411347517730496453900)
    (Tr.node (257997936016511867905056759) .nil .nil) (Tr.node (0) branch6159 .nil)) (Tr.node (0)
    (Tr.node (-368459837877671333824613117) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (450102880658436213991769548) .nil (Tr.node (0) branch5559 .nil)) (Tr.node (0) (Tr.node
    (434027777777777777777777777) .nil .nil) (Tr.node (0) branch4573 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6161 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2684370901530112413107376806) (Tr.node (0) (Tr.node
    (1209372637944066515495086926) branch5943 branch6148) (Tr.node (0) branch6149 branch6150))
    (Tr.node (0) (Tr.node (1270537454747981063770537456) branch5945 branch6152) (Tr.node (0)
    branch5744 branch5947))) (Tr.node (0) (Tr.node (-1459875023353612299094283630) (Tr.node
    (1261780753968253968253968256) branch5948 branch6154) (Tr.node (0) branch6155 branch6157))
    (Tr.node (0) (Tr.node (0) branch6158 branch6160) (Tr.node (0) branch5951 branch5953))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6162 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444446) (Tr.node (403225806451612903225806452)
    (Tr.node (239463601532567049808429118) .nil .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5167 .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095)
    (Tr.node (251762336354481369587109768) .nil .nil) (Tr.node (0) branch5752 .nil)) (Tr.node (0)
    (Tr.node (-438212094653812445223488168) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-174276751481352387591495294`. -/
def branch6163 : Tr ℤ :=
  (Tr.node (-174276751481352387591495294) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6164 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-741639697950377562028047467) (Tr.node (456204379562043795620437956)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch6163 .nil)) (Tr.node
    (0) (Tr.node (-283446712018140589569160997) .nil .nil) (Tr.node (0) branch5169 .nil)))
    (Tr.node (0) (Tr.node (-516224188790560471976401181) .nil .nil) (Tr.node (0) (Tr.node
    (-464252553389043639740018570) .nil .nil) (Tr.node (0) branch4580 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6165 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-621890547263681592039800996) (Tr.node (365497076023391812865497076)
    (Tr.node (235849056603773584905660377) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) .nil .nil) (Tr.node (0) branch4724 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (264550264550264550264550264) .nil .nil) (Tr.node (0) branch5958 .nil))
    (Tr.node (0) (Tr.node (-404203718674211802748585286) .nil .nil) (Tr.node (0) branch4977
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-172354360565322302654257152`. -/
def branch6166 : Tr ℤ :=
  (Tr.node (-172354360565322302654257152) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6167 : Tr ℤ :=
  (Tr.node (0) (Tr.node (776681286549707602339181287) (Tr.node (-325520833333333333333333333)
    .nil (Tr.node (0) branch6166 .nil)) (Tr.node (0) (Tr.node (-366300366300366300366300366) .nil
    .nil) (Tr.node (0) branch5171 .nil))) (Tr.node (0) (Tr.node (-628140703517587939698492462)
    (Tr.node (269396551724137931034482758) .nil .nil) (Tr.node (0) branch4914 .nil)) (Tr.node (0)
    (Tr.node (337837837837837837837837837) .nil .nil) (Tr.node (0) branch4582 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6168 : Tr ℤ :=
  (Tr.node (0) (Tr.node (596788194444444444444444446) (Tr.node (0) (Tr.node
    (219876868953386103781882145) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) (Tr.node (0) branch5175 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5195 .nil))
    (Tr.node (0) (Tr.node (410509031198686371100164203) .nil .nil) (Tr.node (0) branch4586
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6169 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-465838509316770186335403726) (Tr.node
    (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (-379650721336370539104024297) .nil .nil) (Tr.node (0) branch4573 .nil))) (Tr.node
    (0) (Tr.node (-531268973891924711596842745) (Tr.node (-243664717348927875243664717) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node (0)
    branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-169548999660902000678195998`. -/
def branch6170 : Tr ℤ :=
  (Tr.node (-169548999660902000678195998) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1222014011365863217715069570`. -/
def branch6171 : Tr ℤ :=
  (Tr.node (1222014011365863217715069570) (Tr.node (-685307017543859649122807018) (Tr.node
    (-416204217536071032186459489) (Tr.node (194704049844236760124610591) .nil .nil) (Tr.node (0)
    branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0) (Tr.node
    (-581395348837209302325581395) (Tr.node (289351851851851851851851851) .nil .nil) (Tr.node (0)
    branch5760 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6172 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-718390804597701149425287359) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) .nil .nil) (Tr.node (0) branch5967 .nil)) (Tr.node
    (0) (Tr.node (339673913043478260869565217) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-564152159896840747904577692) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node
    (0) branch5285 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4593 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6173 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2211988254711149582540229304) (Tr.node (-2714729696980245225859260953)
    (Tr.node (-979768688102021435354768689) branch5955 branch6162) (Tr.node (0) branch5956
    branch6164)) (Tr.node (0) (Tr.node (0) branch6165 branch6167) (Tr.node (0) branch5960
    branch5962))) (Tr.node (0) (Tr.node (-1501720462072005066112726156) (Tr.node
    (1371381886087768440709617185) branch5376 branch6168) (Tr.node (0) branch5963 branch6169))
    (Tr.node (0) (Tr.node (-1096766399970061297292418577) branch5965 branch5569) (Tr.node (0)
    branch6171 branch6172))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `148809523809523809523809523`. -/
def branch6174 : Tr ℤ :=
  (Tr.node (148809523809523809523809523) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6175 : Tr ℤ :=
  (Tr.node (0) (Tr.node (702711640211640211640211641) (Tr.node (-421822272215973003374578178)
    .nil (Tr.node (0) branch6174 .nil)) (Tr.node (0) (Tr.node (-356887937187723054960742326) .nil
    .nil) (Tr.node (0) branch5182 .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778)
    (Tr.node (-301750150875075437537718768) .nil .nil) (Tr.node (0) branch5764 .nil)) (Tr.node
    (0) (Tr.node (-284090909090909090909090909) .nil .nil) (Tr.node (0) branch4789 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-108506944444444444444444444`. -/
def branch6176 : Tr ℤ :=
  (Tr.node (-108506944444444444444444444) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6177 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (-270416441319632233639805300) .nil .nil) (Tr.node (0) branch6176 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch5184 .nil))) (Tr.node (0) (Tr.node (548245614035087719298245614) .nil
    (Tr.node (0) branch5575 .nil)) (Tr.node (0) (Tr.node (-462534690101757631822386679) .nil
    .nil) (Tr.node (0) branch4597 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `166555629580279813457694870`. -/
def branch6178 : Tr ℤ :=
  (Tr.node (166555629580279813457694870) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6179 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (437062937062937062937062937)
    (Tr.node (-265816055289739500265816055) .nil .nil) (Tr.node (0) branch6178 .nil)) (Tr.node
    (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (-623960066555740432612312812) .nil (Tr.node (0) branch5577 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4599 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `980329407748762587472264894`. -/
def branch6180 : Tr ℤ :=
  (Tr.node (980329407748762587472264894) (Tr.node (520833333333333333333333334) (Tr.node
    (355113636363636363636363636) (Tr.node (-257069408740359897172236503) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-217013888888888888888888888) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (563063063063063063063063063) (Tr.node (270562770562770562770562770) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (392464678178963893249607535) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-857048933972010895087818167`. -/
def branch6181 : Tr ℤ :=
  (Tr.node (-857048933972010895087818167) (Tr.node (733568075117370892018779343) (Tr.node
    (-400213447171824973319103522) (Tr.node (191131498470948012232415902) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) (Tr.node (0) branch4584
    .nil))) (Tr.node (0) (Tr.node (-550660792951541850220264317) (Tr.node
    (256147540983606557377049180) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `168350168350168350168350168`. -/
def branch6182 : Tr ℤ :=
  (Tr.node (168350168350168350168350168) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6183 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604940) (Tr.node (0) (Tr.node
    (227066303360581289736603088) .nil .nil) (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (237642585551330798479087452) .nil .nil) (Tr.node (0)
    branch4732 .nil)) (Tr.node (0) (Tr.node (-469483568075117370892018779) .nil .nil) (Tr.node
    (0) branch4604 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-755152807391613361762615496`. -/
def branch6184 : Tr ℤ :=
  (Tr.node (-755152807391613361762615496) (Tr.node (578703703703703703703703704) (Tr.node
    (357142857142857142857142857) (Tr.node (208855472013366750208855472) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5389 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (274122807017543859649122807) .nil .nil) (Tr.node (0) branch5979 .nil)) (Tr.node (0) (Tr.node
    (390625000000000000000000000) .nil .nil) (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6185 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-182748538011695906432748538) .nil .nil)
    (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node (307503075030750307503075030) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (434027777777777777777777779) (Tr.node
    (-310752019888129272840273461) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch4606 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3318994789588374386758935921`. -/
def branch6186 : Tr ℤ :=
  (Tr.node (-3318994789588374386758935921) (Tr.node (0) (Tr.node (-1266748410100210654227274728)
    (Tr.node (-947379640561458743276925099) branch5971 branch6175) (Tr.node (0) branch5766
    branch6177)) (Tr.node (0) (Tr.node (1424024470899470899470899474) branch5973 branch6179)
    (Tr.node (0) branch6180 branch5975))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1510830026455026455026455028) branch5977 branch5583) (Tr.node (0) branch6181 branch6183))
    (Tr.node (0) (Tr.node (1863280887403694421238280891) branch6184 branch6185) (Tr.node (0)
    branch5771 branch5981))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-170706725844998292932741550`. -/
def branch6187 : Tr ℤ :=
  (Tr.node (-170706725844998292932741550) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6188 : Tr ℤ :=
  (Tr.node (0) (Tr.node (561683006535947712418300655) (Tr.node (425170068027210884353741496)
    (Tr.node (242954324586977648202137998) .nil .nil) (Tr.node (0) branch6187 .nil)) (Tr.node (0)
    (Tr.node (298685782556750298685782556) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-600000000000000000000000000) (Tr.node (-197784810126582278481012658) .nil .nil) (Tr.node
    (0) branch5773 .nil)) (Tr.node (0) (Tr.node (-439753737906772207563764291) .nil .nil)
    (Tr.node (0) branch4801 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6189 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (434027777777777777777777778)
    .nil (Tr.node (0) branch5375 .nil)) (Tr.node (0) (Tr.node (-376222723852520692249811888) .nil
    .nil) (Tr.node (0) branch5195 .nil))) (Tr.node (0) (Tr.node (486111111111111111111111112)
    (Tr.node (-315457413249211356466876971) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node
    (0) (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `129399585921325051759834368`. -/
def branch6190 : Tr ℤ :=
  (Tr.node (129399585921325051759834368) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6191 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-680019782393669634025717113) (Tr.node (-441696113074204946996466431)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6190 .nil)) (Tr.node
    (0) (Tr.node (275330396475770925110132158) .nil .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node (298685782556750298685782556)
    .nil .nil) (Tr.node (0) branch5593 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-674603174603174603174603177`. -/
def branch6192 : Tr ℤ :=
  (Tr.node (-674603174603174603174603177) (Tr.node (0) (Tr.node (418760469011725293132328308)
    (Tr.node (239234449760765550239234449) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5395 .nil))) (Tr.node (0)
    (Tr.node (508130081300813008130081300) (Tr.node (248015873015873015873015873) .nil .nil)
    (Tr.node (0) branch5988 .nil)) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1178075396825396825396825398`. -/
def branch6193 : Tr ℤ :=
  (Tr.node (-1178075396825396825396825398) (Tr.node (-620039682539682539682539683) (Tr.node
    (365497076023391812865497076) .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    .nil .nil) (Tr.node (0) branch5399 .nil))) (Tr.node (0) (Tr.node
    (-531914893617021276595744681) (Tr.node (-289184499710815500289184499) .nil .nil) (Tr.node
    (0) branch5990 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123152) .nil .nil) (Tr.node
    (0) branch4810 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `151699029126213592233009708`. -/
def branch6194 : Tr ℤ :=
  (Tr.node (151699029126213592233009708) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6195 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-713914849428868120456905506) (Tr.node (0) (Tr.node
    (260416666666666666666666666) .nil .nil) (Tr.node (0) branch6194 .nil)) (Tr.node (0) (Tr.node
    (-371747211895910780669144981) .nil .nil) (Tr.node (0) branch5202 .nil))) (Tr.node (0)
    (Tr.node (-505488157134604274985557481) (Tr.node (-212585034013605442176870748) .nil .nil)
    (Tr.node (0) branch5395 .nil)) (Tr.node (0) (Tr.node (400641025641025641025641025) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-117481203007518796992481203`. -/
def branch6196 : Tr ℤ :=
  (Tr.node (-117481203007518796992481203) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1050126122800541405192567985`. -/
def branch6197 : Tr ℤ :=
  (Tr.node (-1050126122800541405192567985) (Tr.node (-595238095238095238095238096) (Tr.node
    (381097560975609756097560975) (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0)
    branch6196 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4878 .nil))) (Tr.node (0) (Tr.node
    (-504032258064516129032258064) (Tr.node (-300300300300300300300300300) .nil .nil) (Tr.node
    (0) branch5297 .nil)) (Tr.node (0) (Tr.node (360750360750360750360750360) .nil .nil) (Tr.node
    (0) branch4813 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6198 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3623968923245455629101401136) (Tr.node (-1383806351582935900873602272)
    (Tr.node (0) branch5984 branch6188) (Tr.node (0) branch5985 branch6189)) (Tr.node (0)
    (Tr.node (1671523644179894179894179897) branch5777 branch6191) (Tr.node (0) branch5198
    branch5987))) (Tr.node (0) (Tr.node (2558044112401424086709406276) (Tr.node
    (-1009961544755359188348879073) branch6192 branch5778) (Tr.node (0) branch5780 branch5599))
    (Tr.node (0) (Tr.node (1775419846965899597478544851) branch6193 branch6195) (Tr.node (0)
    branch6197 branch5992))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2369180942130831721107208429`. -/
def branch6199 : Tr ℤ :=
  (Tr.node (2369180942130831721107208429) (Tr.node (-6211183301113492494570929331) (Tr.node
    (-4505555748948598408266275239) (Tr.node (5210290868483233850341962024) branch6005
    branch6019) (Tr.node (0) branch6034 branch6045)) (Tr.node (0) (Tr.node
    (-3921577063449182761621133743) branch6057 branch6073) (Tr.node (0) branch6085 branch6096)))
    (Tr.node (0) (Tr.node (-5196243116905176255746325987) (Tr.node
    (-3529949570352114438163860435) branch6108 branch6119) (Tr.node (0) branch6133 branch6146))
    (Tr.node (0) (Tr.node (0) branch6161 branch6173) (Tr.node (0) branch6186 branch6198))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-103648424543946932006633499`. -/
def branch6200 : Tr ℤ :=
  (Tr.node (-103648424543946932006633499) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-899057539682539682539682542`. -/
def branch6201 : Tr ℤ :=
  (Tr.node (-899057539682539682539682542) (Tr.node (694444444444444444444444444) (Tr.node
    (367647058823529411764705883) (Tr.node (-252016129032258064516129032) .nil .nil) (Tr.node (0)
    branch6200 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4413 .nil))) (Tr.node (0) (Tr.node
    (-459558823529411764705882352) (Tr.node (240847784200385356454720616) .nil .nil) (Tr.node (0)
    branch5786 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node
    (0) branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `922619047619047619047619049`. -/
def branch6202 : Tr ℤ :=
  (Tr.node (922619047619047619047619049) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) (Tr.node (0)
    branch5362 .nil)) (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0)
    branch5209 .nil))) (Tr.node (0) (Tr.node (-509510869565217391304347826) .nil (Tr.node (0)
    branch5640 .nil)) (Tr.node (0) (Tr.node (333333333333333333333333333) .nil .nil) (Tr.node (0)
    branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `153751537515375153751537515`. -/
def branch6203 : Tr ℤ :=
  (Tr.node (153751537515375153751537515) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `897266313932980599647266316`. -/
def branch6204 : Tr ℤ :=
  (Tr.node (897266313932980599647266316) (Tr.node (636990407673860911270983215) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) .nil .nil) (Tr.node (0)
    branch6203 .nil)) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node
    (0) branch5212 .nil))) (Tr.node (0) (Tr.node (520833333333333333333333333) (Tr.node
    (-294811320754716981132075471) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4626
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-781250000000000000000000001`. -/
def branch6205 : Tr ℤ :=
  (Tr.node (-781250000000000000000000001) (Tr.node (-588037634408602150537634409) (Tr.node
    (-279017857142857142857142857) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch5214
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) .nil .nil) (Tr.node
    (0) branch5244 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `161082474226804123711340206`. -/
def branch6206 : Tr ℤ :=
  (Tr.node (161082474226804123711340206) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6207 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-530478395061728395061728397) (Tr.node (-365497076023391812865497076)
    (Tr.node (211505922165820642978003384) .nil .nil) (Tr.node (0) branch6206 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-190548780487804878048780487) .nil .nil) (Tr.node (0) branch4415 .nil)) (Tr.node (0)
    (Tr.node (-416666666666666666666666666) .nil .nil) (Tr.node (0) branch4629 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `933012093726379440665154952`. -/
def branch6208 : Tr ℤ :=
  (Tr.node (933012093726379440665154952) (Tr.node (0) (Tr.node (-384221311475409836065573770)
    (Tr.node (-177556818181818181818181818) .nil .nil) (Tr.node (0) branch4528 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5216 .nil))) (Tr.node (0) (Tr.node (-520833333333333333333333333)
    (Tr.node (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (304136253041362530413625304) .nil .nil) (Tr.node (0) branch4820 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `126646403242147922998986828`. -/
def branch6209 : Tr ℤ :=
  (Tr.node (126646403242147922998986828) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1085364701436130007558578988`. -/
def branch6210 : Tr ℤ :=
  (Tr.node (1085364701436130007558578988) (Tr.node (530478395061728395061728397) (Tr.node
    (-411184210526315789473684211) .nil (Tr.node (0) branch6209 .nil)) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) .nil .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) (Tr.node (-297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5611 .nil)) (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6211 : Tr ℤ :=
  (Tr.node (0) (Tr.node (858516483516483516483516485) (Tr.node (-478316326530612244897959183)
    (Tr.node (-172176308539944903581267217) .nil .nil) (Tr.node (0) branch5157 .nil)) (Tr.node
    (0) (Tr.node (-385802469135802469135802469) .nil .nil) (Tr.node (0) branch4823 .nil)))
    (Tr.node (0) (Tr.node (589622641509433962264150943) (Tr.node (308641975308641975308641975)
    .nil .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4417 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2058083095355049602371655120`. -/
def branch6212 : Tr ℤ :=
  (Tr.node (-2058083095355049602371655120) (Tr.node (0) (Tr.node (-1019690858301055669476722111)
    (Tr.node (-1455026455026455026455026457) branch5785 branch5603) (Tr.node (0) branch6201
    branch5996)) (Tr.node (0) (Tr.node (-857721560846560846560846565) branch6202 branch5604)
    (Tr.node (0) branch6204 branch5790))) (Tr.node (0) (Tr.node (2060514733123674832786321190)
    (Tr.node (-1023508361678004535147392292) branch6205 branch6000) (Tr.node (0) branch6207
    branch6001)) (Tr.node (0) (Tr.node (1556867670720009901296451009) branch6208 branch6004)
    (Tr.node (0) branch6210 branch6211))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `145687645687645687645687645`. -/
def branch6213 : Tr ℤ :=
  (Tr.node (145687645687645687645687645) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-938146997929606625258799175`. -/
def branch6214 : Tr ℤ :=
  (Tr.node (-938146997929606625258799175) (Tr.node (708616780045351473922902495) (Tr.node
    (359195402298850574712643678) .nil (Tr.node (0) branch6213 .nil)) (Tr.node (0) (Tr.node
    (-341530054644808743169398907) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (496031746031746031746031746) (Tr.node (274725274725274725274725274) .nil .nil) (Tr.node (0)
    branch5265 .nil)) (Tr.node (0) (Tr.node (217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-702711640211640211640211642`. -/
def branch6215 : Tr ℤ :=
  (Tr.node (-702711640211640211640211642) (Tr.node (578703703703703703703703704) (Tr.node
    (332446808510638297872340425) (Tr.node (-187687687687687687687687687) .nil .nil) (Tr.node (0)
    branch5869 .nil)) (Tr.node (0) (Tr.node (250501002004008016032064128) .nil .nil) (Tr.node (0)
    branch4448 .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (274122807017543859649122807) .nil .nil) (Tr.node (0) branch5799 .nil)) (Tr.node (0) (Tr.node
    (386996904024767801857585139) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6216 : Tr ℤ :=
  (Tr.node (0) (Tr.node (769927536231884057971014494) (Tr.node (416666666666666666666666667)
    (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch6011 .nil)) (Tr.node
    (0) (Tr.node (304136253041362530413625304) .nil .nil) (Tr.node (0) branch5029 .nil)))
    (Tr.node (0) (Tr.node (441919191919191919191919192) (Tr.node (289351851851851851851851851)
    .nil .nil) (Tr.node (0) branch5417 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4423 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `140291806958473625140291806`. -/
def branch6217 : Tr ℤ :=
  (Tr.node (140291806958473625140291806) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1098078120136943666355431065`. -/
def branch6218 : Tr ℤ :=
  (Tr.node (1098078120136943666355431065) (Tr.node (635162601626016260162601626) (Tr.node
    (407166123778501628664495114) .nil (Tr.node (0) branch6217 .nil)) (Tr.node (0) (Tr.node
    (304878048780487804878048780) .nil .nil) (Tr.node (0) branch5221 .nil))) (Tr.node (0)
    (Tr.node (-564759036144578313253012048) .nil (Tr.node (0) branch4867 .nil)) (Tr.node (0)
    (Tr.node (-425170068027210884353741496) .nil .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-654248768472906403940886700`. -/
def branch6219 : Tr ℤ :=
  (Tr.node (-654248768472906403940886700) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node
    (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch5223 .nil)))
    (Tr.node (0) (Tr.node (-504032258064516129032258064) (Tr.node (-204248366013071895424836601)
    .nil .nil) (Tr.node (0) branch5801 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `160462130937098844672657252`. -/
def branch6220 : Tr ℤ :=
  (Tr.node (160462130937098844672657252) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1060267857142857142857142859`. -/
def branch6221 : Tr ℤ :=
  (Tr.node (-1060267857142857142857142859) (Tr.node (-639619883040935672514619883) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) (Tr.node (0) branch6220 .nil)) (Tr.node (0)
    (Tr.node (308641975308641975308641975) .nil .nil) (Tr.node (0) branch5228 .nil))) (Tr.node
    (0) (Tr.node (-526685393258426966292134832) (Tr.node (-198412698412698412698412698) .nil
    .nil) (Tr.node (0) branch5805 .nil)) (Tr.node (0) (Tr.node (-408496732026143790849673202)
    .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-169376693766937669376693766`. -/
def branch6222 : Tr ℤ :=
  (Tr.node (-169376693766937669376693766) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-996075513538748832866479928`. -/
def branch6223 : Tr ℤ :=
  (Tr.node (-996075513538748832866479928) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (-161498708010335917312661498) .nil .nil) (Tr.node (0) branch6222 .nil)) (Tr.node
    (0) (Tr.node (333333333333333333333333333) .nil .nil) (Tr.node (0) branch4528 .nil)))
    (Tr.node (0) (Tr.node (-411184210526315789473684211) (Tr.node (-299043062200956937799043062)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) (Tr.node (0)
    branch4644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6224 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2092374467053195717836446793) (Tr.node (1820464197108933951039214199)
    (Tr.node (-955274470899470899470899473) branch5797 branch6007) (Tr.node (0) branch6214
    branch6010)) (Tr.node (0) (Tr.node (0) branch6215 branch6216) (Tr.node (0) branch6218
    branch5421))) (Tr.node (0) (Tr.node (-1376422508497685767235352778) (Tr.node (0) branch6219
    branch6015) (Tr.node (0) branch5803 branch6016)) (Tr.node (0) (Tr.node
    (1727098002943867605521740862) branch6221 branch6017) (Tr.node (0) branch6223 branch6018))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-166444740346205059920106524`. -/
def branch6225 : Tr ℤ :=
  (Tr.node (-166444740346205059920106524) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6226 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-656906906906906906906906908) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) (Tr.node (0) branch6225 .nil)) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch5020 .nil))) (Tr.node (0)
    (Tr.node (-535714285714285714285714286) .nil (Tr.node (0) branch5501 .nil)) (Tr.node (0)
    (Tr.node (-412541254125412541254125412) .nil .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-689935064935064935064935066`. -/
def branch6227 : Tr ℤ :=
  (Tr.node (-689935064935064935064935066) (Tr.node (655136268343815513626834381) (Tr.node (0)
    .nil (Tr.node (0) branch5221 .nil)) (Tr.node (0) (Tr.node (-333333333333333333333333333) .nil
    .nil) .nil)) (Tr.node (0) (Tr.node (-390625000000000000000000000) (Tr.node
    (-284738041002277904328018223) .nil .nil) (Tr.node (0) branch5813 .nil)) (Tr.node (0)
    (Tr.node (301204819277108433734939759) .nil .nil) (Tr.node (0) branch4837 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6228 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047620) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) .nil .nil) (Tr.node (0) branch6023 .nil)) (Tr.node (0)
    (Tr.node (336927223719676549865229110) .nil .nil) (Tr.node (0) branch5041 .nil))) (Tr.node
    (0) (Tr.node (450102880658436213991769548) (Tr.node (162760416666666666666666666) .nil .nil)
    (Tr.node (0) branch5624 .nil)) (Tr.node (0) (Tr.node (425170068027210884353741496) .nil .nil)
    (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-110035211267605633802816901`. -/
def branch6229 : Tr ℤ :=
  (Tr.node (-110035211267605633802816901) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-768213268213268213268213270`. -/
def branch6230 : Tr ℤ :=
  (Tr.node (-768213268213268213268213270) (Tr.node (-556229773462783171521035600) (Tr.node
    (-405844155844155844155844156) (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node
    (0) branch6229 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5234 .nil))) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0)
    branch5626 .nil)) (Tr.node (0) (Tr.node (369822485207100591715976331) .nil .nil) (Tr.node (0)
    branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6231 : Tr ℤ :=
  (Tr.node (0) (Tr.node (639619883040935672514619883) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-575153374233128834355828221) (Tr.node (223613595706618962432915921) .nil .nil) (Tr.node (0)
    branch5630 .nil)) (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2652060087063163904619715055`. -/
def branch6232 : Tr ℤ :=
  (Tr.node (-2652060087063163904619715055) (Tr.node (2529932298130032444471293024) (Tr.node
    (1798560083921926027189185087) (Tr.node (1252480158730158730158730160) branch5812 branch6021)
    (Tr.node (0) branch6226 branch5233)) (Tr.node (0) (Tr.node (1378088197644649257552483363)
    branch6227 branch6228) (Tr.node (0) branch6230 branch5628))) (Tr.node (0) (Tr.node
    (2183501427801545981245704946) (Tr.node (1341916185666185666185666189) branch5817 branch6027)
    (Tr.node (0) branch5818 branch6029)) (Tr.node (0) (Tr.node (-1301911577188585498834806314)
    branch6030 branch6032) (Tr.node (0) branch6231 branch6033))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `125125125125125125125125125`. -/
def branch6233 : Tr ℤ :=
  (Tr.node (125125125125125125125125125) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-958994708994708994708994710`. -/
def branch6234 : Tr ℤ :=
  (Tr.node (-958994708994708994708994710) (Tr.node (481442577030812324929971990) (Tr.node
    (328947368421052631578947369) (Tr.node (-253549695740365111561866125) .nil .nil) (Tr.node (0)
    branch6233 .nil)) (Tr.node (0) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node
    (0) branch5246 .nil))) (Tr.node (0) (Tr.node (541125541125541125541125541) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5636 .nil)) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6235 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-578703703703703703703703704) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node
    (0) (Tr.node (316455696202531645569620253) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-517955801104972375690607735) (Tr.node (-178062678062678062678062678) .nil .nil) (Tr.node
    (0) branch4813 .nil)) (Tr.node (0) (Tr.node (353107344632768361581920903) .nil .nil) (Tr.node
    (0) branch4854 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6236 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047619) (Tr.node (405844155844155844155844156) .nil
    (Tr.node (0) branch6037 .nil)) .nil) (Tr.node (0) (Tr.node (523450586264656616415410385)
    (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0)
    (Tr.node (375375375375375375375375375) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-168690958164642375168690958`. -/
def branch6237 : Tr ℤ :=
  (Tr.node (-168690958164642375168690958) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1013007054673721340388007057`. -/
def branch6238 : Tr ℤ :=
  (Tr.node (1013007054673721340388007057) (Tr.node (655864197530864197530864198) (Tr.node
    (-409388646288209606986899564) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (291375291375291375291375291) .nil .nil) (Tr.node (0) branch5249 .nil))) (Tr.node (0)
    (Tr.node (-568181818181818181818181818) (Tr.node (-234962406015037593984962406) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4662
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6239 : Tr ℤ :=
  (Tr.node (0) (Tr.node (625000000000000000000000002) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) .nil .nil) (Tr.node (0) branch5037 .nil)) (Tr.node (0)
    (Tr.node (365497076023391812865497076) .nil .nil) (Tr.node (0) branch4856 .nil))) (Tr.node
    (0) (Tr.node (-548245614035087719298245614) (Tr.node (-224014336917562724014336917) .nil
    .nil) (Tr.node (0) branch4834 .nil)) (Tr.node (0) (Tr.node (-478927203065134099616858237)
    .nil .nil) (Tr.node (0) branch4450 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `123152709359605911330049261`. -/
def branch6240 : Tr ℤ :=
  (Tr.node (123152709359605911330049261) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063493`. -/
def branch6241 : Tr ℤ :=
  (Tr.node (-992063492063492063492063493) (Tr.node (-602617079889807162534435262) (Tr.node
    (343406593406593406593406593) (Tr.node (216262975778546712802768166) .nil .nil) (Tr.node (0)
    branch6240 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5066 .nil))) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (-283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-399361022364217252396166134) .nil .nil) (Tr.node (0) branch4651
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1131854256854256854256854258`. -/
def branch6242 : Tr ℤ :=
  (Tr.node (1131854256854256854256854258) (Tr.node (-545634920634920634920634922) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) (Tr.node (0) branch5244 .nil)) (Tr.node
    (0) (Tr.node (-346260387811634349030470914) .nil .nil) (Tr.node (0) branch5252 .nil)))
    (Tr.node (0) (Tr.node (483247422680412371134020618) (Tr.node (-200320512820512820512820512)
    .nil .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4664 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `157232704402515723270440251`. -/
def branch6243 : Tr ℤ :=
  (Tr.node (157232704402515723270440251) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `799162257495590828924162259`. -/
def branch6244 : Tr ℤ :=
  (Tr.node (799162257495590828924162259) (Tr.node (-591856060606060606060606060) (Tr.node
    (372023809523809523809523810) .nil (Tr.node (0) branch6243 .nil)) (Tr.node (0) (Tr.node
    (313283208020050125313283208) .nil .nil) (Tr.node (0) branch5254 .nil))) (Tr.node (0)
    (Tr.node (440140845070422535211267606) (Tr.node (-288683602771362586605080831) .nil .nil)
    (Tr.node (0) branch5436 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4666 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-868431337181337181337181340`. -/
def branch6245 : Tr ℤ :=
  (Tr.node (-868431337181337181337181340) (Tr.node (0) (Tr.node (363372093023255813953488372)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) .nil .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5642
    .nil)) (Tr.node (0) (Tr.node (-432525951557093425605536332) .nil .nil) (Tr.node (0)
    branch4668 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6246 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3293496742655925087663561462) (Tr.node (-1303971369760843445053971373)
    (Tr.node (-1600735780423280423280423283) branch5633 branch6035) (Tr.node (0) branch6234
    branch6036)) (Tr.node (0) (Tr.node (-1228269085411942554799697658) branch6235 branch6236)
    (Tr.node (0) branch6238 branch6239))) (Tr.node (0) (Tr.node (-1511905373933348677292661227)
    (Tr.node (-979662698412698412698412701) branch6241 branch5445) (Tr.node (0) branch6242
    branch6041)) (Tr.node (0) (Tr.node (0) branch6244 branch6043) (Tr.node (0) branch6245
    branch6044))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-166333998669328010645375914`. -/
def branch6247 : Tr ℤ :=
  (Tr.node (-166333998669328010645375914) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-908521303258145363408521305`. -/
def branch6248 : Tr ℤ :=
  (Tr.node (-908521303258145363408521305) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) .nil .nil) (Tr.node (0) branch6247 .nil)) (Tr.node (0)
    (Tr.node (-340136054421768707482993197) .nil .nil) (Tr.node (0) branch5259 .nil))) (Tr.node
    (0) (Tr.node (504032258064516129032258064) (Tr.node (-231481481481481481481481481) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-683719433719433719433719436`. -/
def branch6249 : Tr ℤ :=
  (Tr.node (-683719433719433719433719436) (Tr.node (651041666666666666666666667) (Tr.node
    (-378787878787878787878787879) (Tr.node (-248262164846077457795431976) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) .nil .nil) (Tr.node (0) branch5261
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) .nil .nil) (Tr.node
    (0) branch5837 .nil)) (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil) (Tr.node
    (0) branch4867 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6250 : Tr ℤ :=
  (Tr.node (0) (Tr.node (756766381766381766381766382) (Tr.node (-435034802784222737819025522)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) .nil .nil) (Tr.node (0)
    branch4977 .nil))) (Tr.node (0) (Tr.node (419061302681992337164750958) (Tr.node
    (-306748466257668711656441717) .nil .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0)
    (Tr.node (-277777777777777777777777777) .nil .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `159235668789808917197452229`. -/
def branch6251 : Tr ℤ :=
  (Tr.node (159235668789808917197452229) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6252 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553542673107890499194847021) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) .nil .nil) (Tr.node (0) branch6251 .nil)) .nil)
    (Tr.node (0) (Tr.node (515109890109890109890109890) (Tr.node (221238938053097345132743362)
    .nil .nil) (Tr.node (0) branch5648 .nil)) (Tr.node (0) (Tr.node (396825396825396825396825396)
    .nil .nil) (Tr.node (0) branch4672 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6253 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-542534722222222222222222222) (Tr.node (-372763419483101391650099403)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0)
    branch4528 .nil))) (Tr.node (0) (Tr.node (-500000000000000000000000000) (Tr.node
    (-281848928974069898534385569) .nil .nil) (Tr.node (0) branch5841 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4870 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `125376128385155466399197592`. -/
def branch6254 : Tr ℤ :=
  (Tr.node (125376128385155466399197592) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-832421091041780696953110749`. -/
def branch6255 : Tr ℤ :=
  (Tr.node (-832421091041780696953110749) (Tr.node (-532945736434108527131782947) (Tr.node
    (347222222222222222222222222) (Tr.node (-254323499491353001017293997) .nil .nil) (Tr.node (0)
    branch6254 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4732 .nil))) (Tr.node (0) (Tr.node
    (545851528384279475982532751) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0)
    branch4677 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-165453342157511581733951025`. -/
def branch6256 : Tr ℤ :=
  (Tr.node (-165453342157511581733951025) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1002846790890269151138716358`. -/
def branch6257 : Tr ℤ :=
  (Tr.node (1002846790890269151138716358) (Tr.node (578703703703703703703703704) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-336473755047106325706594885) .nil .nil)
    (Tr.node (0) branch5265 .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) .nil
    (Tr.node (0) branch5844 .nil)) (Tr.node (0) (Tr.node (-406504065040650406504065040) .nil
    .nil) (Tr.node (0) branch4874 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-953987815783590431477755423`. -/
def branch6258 : Tr ℤ :=
  (Tr.node (-953987815783590431477755423) (Tr.node (-675154320987654320987654321) (Tr.node
    (385802469135802469135802469) (Tr.node (193798449612403100775193798) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) (Tr.node (0) branch5068
    .nil))) (Tr.node (0) (Tr.node (-573394495412844036697247706) (Tr.node
    (-224014336917562724014336917) .nil .nil) (Tr.node (0) branch5653 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6259 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1738470064474012318005602929) (Tr.node (1742397683422119512345076258)
    (Tr.node (-909785210380448475686570927) branch5835 branch6047) (Tr.node (0) branch6248
    branch6050)) (Tr.node (0) (Tr.node (1405423280423280423280423283) branch6249 branch6250)
    (Tr.node (0) branch6252 branch5840))) (Tr.node (0) (Tr.node (2064876813234082712332416291)
    (Tr.node (1372801372801372801372801376) branch6253 branch6054) (Tr.node (0) branch6255
    branch6056)) (Tr.node (0) (Tr.node (1735975137496519075466443891) branch6257 branch5267)
    (Tr.node (0) branch6258 branch5848))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-762195121951219512195121954`. -/
def branch6260 : Tr ℤ :=
  (Tr.node (-762195121951219512195121954) (Tr.node (540123456790123456790123457) (Tr.node
    (-369822485207100591715976331) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch5269 .nil)))
    (Tr.node (0) (Tr.node (-408496732026143790849673202) (Tr.node (245098039215686274509803921)
    .nil .nil) (Tr.node (0) branch5392 .nil)) (Tr.node (0) (Tr.node
    (-393700787401574803149606299) .nil .nil) (Tr.node (0) branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6261 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) .nil .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil)
    (Tr.node (0) branch5271 .nil))) (Tr.node (0) (Tr.node (506756756756756756756756757) (Tr.node
    (-181159420289855072463768115) .nil .nil) (Tr.node (0) branch5658 .nil)) (Tr.node (0)
    (Tr.node (-414593698175787728026533996) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `864055299539170506912442398`. -/
def branch6262 : Tr ℤ :=
  (Tr.node (864055299539170506912442398) (Tr.node (663481953290870488322717622) (Tr.node
    (352443609022556390977443609) (Tr.node (-162760416666666666666666666) .nil .nil) (Tr.node (0)
    branch4895 .nil)) (Tr.node (0) (Tr.node (320512820512820512820512820) .nil .nil) (Tr.node (0)
    branch4867 .nil))) (Tr.node (0) (Tr.node (-516528925619834710743801653) (Tr.node
    (-285714285714285714285714285) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4880
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-164149704530531845042678923`. -/
def branch6263 : Tr ℤ :=
  (Tr.node (-164149704530531845042678923) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6264 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-600137174211248285322359398) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) .nil .nil) (Tr.node (0) branch6263 .nil)) (Tr.node (0)
    (Tr.node (-331125827814569536423841059) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-505390835579514824797843666) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch5682 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) (Tr.node
    (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-872537770128131573914706446`. -/
def branch6265 : Tr ℤ :=
  (Tr.node (-872537770128131573914706446) (Tr.node (627955082742316784869976360) (Tr.node
    (-401498929336188436830835118) .nil (Tr.node (0) branch5244 .nil)) (Tr.node (0) .nil (Tr.node
    (0) branch5278 .nil))) (Tr.node (0) (Tr.node (459558823529411764705882353) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node
    (-288018433179723502304147465) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6266 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1957714487131795872668762761) (Tr.node (-1409997121498096156965552681)
    (Tr.node (1230089836860670194003527340) branch6260 branch6059) (Tr.node (0) branch6261
    branch6061)) (Tr.node (0) (Tr.node (0) branch6262 branch6064) (Tr.node (0) branch5853
    branch5662))) (Tr.node (0) (Tr.node (0) (Tr.node (1345899470899470899470899473) branch6264
    branch6066) (Tr.node (0) branch6265 branch6067)) (Tr.node (0) (Tr.node
    (-1081098308541917564473955454) branch6068 branch6069) (Tr.node (0) branch6071 branch6072))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-164798945286750164798945286`. -/
def branch6267 : Tr ℤ :=
  (Tr.node (-164798945286750164798945286) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1000330687830687830687830688`. -/
def branch6268 : Tr ℤ :=
  (Tr.node (-1000330687830687830687830688) (Tr.node (-615330520393811533052039382) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) .nil .nil) (Tr.node (0) branch6267 .nil)) (Tr.node
    (0) (Tr.node (277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-513698630136986301369863013) (Tr.node (-186011904761904761904761904) .nil .nil) (Tr.node
    (0) branch5411 .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node
    (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6269 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-662331406551059730250481697) (Tr.node (0) (Tr.node
    (257201646090534979423868312) .nil .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5084 .nil))) (Tr.node (0)
    (Tr.node (518242122719734660033167496) (Tr.node (-307503075030750307503075030) .nil .nil)
    (Tr.node (0) branch5479 .nil)) (Tr.node (0) (Tr.node (420875420875420875420875420) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-168350168350168350168350168`. -/
def branch6270 : Tr ℤ :=
  (Tr.node (-168350168350168350168350168) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-778190063904349618635332923`. -/
def branch6271 : Tr ℤ :=
  (Tr.node (-778190063904349618635332923) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (192604006163328197226502311) .nil .nil) (Tr.node (0) branch6270 .nil)) (Tr.node (0)
    (Tr.node (336021505376344086021505376) .nil .nil) (Tr.node (0) branch5288 .nil))) (Tr.node
    (0) (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-263713080168776371308016877) .nil .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-648656898656898656898656899`. -/
def branch6272 : Tr ℤ :=
  (Tr.node (-648656898656898656898656899) (Tr.node (540123456790123456790123457) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) .nil .nil) (Tr.node
    (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-434027777777777777777777777) (Tr.node (-282485875706214689265536723)
    .nil .nil) (Tr.node (0) branch5867 .nil)) (Tr.node (0) (Tr.node (330687830687830687830687830)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `146370023419203747072599531`. -/
def branch6273 : Tr ℤ :=
  (Tr.node (146370023419203747072599531) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1092140072403230297967140073`. -/
def branch6274 : Tr ℤ :=
  (Tr.node (1092140072403230297967140073) (Tr.node (502558479532163742690058480) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) (Tr.node (0) branch6273 .nil)) (Tr.node
    (0) (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4686 .nil)))
    (Tr.node (0) (Tr.node (520833333333333333333333333) .nil (Tr.node (0) branch5275 .nil))
    (Tr.node (0) (Tr.node (-325520833333333333333333333) .nil .nil) (Tr.node (0) branch4703
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `930059523809523809523809525`. -/
def branch6275 : Tr ℤ :=
  (Tr.node (930059523809523809523809525) (Tr.node (-672043010752688172043010752) (Tr.node
    (337230215827338129496402878) .nil (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (-337381916329284750337381916) .nil .nil) (Tr.node (0) branch5292 .nil))) (Tr.node (0)
    (Tr.node (-525210084033613445378151261) .nil (Tr.node (0) branch5869 .nil)) (Tr.node (0)
    (Tr.node (-284090909090909090909090909) .nil .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6276 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-581641285956006768189509306) (Tr.node (-413907284768211920529801324)
    (Tr.node (243664717348927875243664717) .nil .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4452 .nil))) (Tr.node (0) (Tr.node (576036866359447004608294930)
    (Tr.node (-298685782556750298685782556) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node
    (0) (Tr.node (408496732026143790849673202) .nil .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2813959787208665303461762184`. -/
def branch6277 : Tr ℤ :=
  (Tr.node (-2813959787208665303461762184) (Tr.node (2766689555857684908965862783) (Tr.node
    (1886973149765547426366139819) (Tr.node (0) branch5860 branch5671) (Tr.node (0) branch6074
    branch6076)) (Tr.node (0) (Tr.node (-1030643738977072310405643743) branch6268 branch6269)
    (Tr.node (0) branch6271 branch5866))) (Tr.node (0) (Tr.node (-1186870643013668984668589947)
    (Tr.node (-1081442797244684037136867329) branch6272 branch6080) (Tr.node (0) branch6274
    branch5088)) (Tr.node (0) (Tr.node (0) branch6275 branch6084) (Tr.node (0) branch6276
    branch5873))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-167000668002672010688042752`. -/
def branch6278 : Tr ℤ :=
  (Tr.node (-167000668002672010688042752) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `959913286302175191064079955`. -/
def branch6279 : Tr ℤ :=
  (Tr.node (959913286302175191064079955) (Tr.node (0) (Tr.node (378024193548387096774193548)
    (Tr.node (-175070028011204481792717086) .nil .nil) (Tr.node (0) branch6278 .nil)) (Tr.node
    (0) (Tr.node (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5297 .nil)))
    (Tr.node (0) (Tr.node (473484848484848484848484849) (Tr.node (277777777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4710 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `123885034687809712586719524`. -/
def branch6280 : Tr ℤ :=
  (Tr.node (123885034687809712586719524) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-722789115646258503401360546`. -/
def branch6281 : Tr ℤ :=
  (Tr.node (-722789115646258503401360546) (Tr.node (0) (Tr.node (-289351851851851851851851852)
    (Tr.node (-249750249750249750249750249) .nil .nil) (Tr.node (0) branch6280 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4445 .nil))) (Tr.node (0) (Tr.node (-469924812030075187969924812)
    (Tr.node (-286368843069873997709049255) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node
    (0) (Tr.node (-405186385737439222042139384) .nil .nil) (Tr.node (0) branch4905 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6282 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-441176470588235294117647059) (Tr.node
    (200000000000000000000000000) .nil .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0) (Tr.node
    (320512820512820512820512820) .nil .nil) (Tr.node (0) branch4942 .nil))) (Tr.node (0)
    (Tr.node (-491021324354657687991021325) (Tr.node (257201646090534979423868312) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node (0) branch4503
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-168804861580013504388926401`. -/
def branch6283 : Tr ℤ :=
  (Tr.node (-168804861580013504388926401) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1142897635244574020084224169`. -/
def branch6284 : Tr ℤ :=
  (Tr.node (1142897635244574020084224169) (Tr.node (516141141141141141141141143) (Tr.node (0)
    .nil (Tr.node (0) branch6283 .nil)) (Tr.node (0) (Tr.node (-350631136044880785413744740) .nil
    .nil) (Tr.node (0) branch5095 .nil))) (Tr.node (0) (Tr.node (473484848484848484848484849)
    (Tr.node (-208333333333333333333333333) .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node
    (0) (Tr.node (-427350427350427350427350427) .nil .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6285 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-684306569343065693430656934) (Tr.node (-477099236641221374045801526)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch5880 .nil)) (Tr.node
    (0) (Tr.node (-239463601532567049808429118) .nil .nil) (Tr.node (0) branch4907 .nil)))
    (Tr.node (0) (Tr.node (588512241054613935969868173) (Tr.node (297619047619047619047619047)
    .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-479846449136276391554702495) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `767668178382464096749811037`. -/
def branch6286 : Tr ℤ :=
  (Tr.node (767668178382464096749811037) (Tr.node (0) (Tr.node (-377263581488933601609657948)
    (Tr.node (-154320987654320987654320987) .nil .nil) (Tr.node (0) branch5265 .nil)) (Tr.node
    (0) (Tr.node (-332005312084993359893758300) .nil .nil) (Tr.node (0) branch5302 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (262605042016806722689075630) .nil .nil) .nil) (Tr.node
    (0) .nil (Tr.node (0) branch4909 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6287 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (432525951557093425605536332)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 .nil)) (Tr.node
    (0) (Tr.node (-277777777777777777777777777) .nil .nil) (Tr.node (0) branch5098 .nil)))
    (Tr.node (0) (Tr.node (450102880658436213991769548) .nil (Tr.node (0) branch5682 .nil))
    (Tr.node (0) (Tr.node (-445632798573975044563279857) .nil .nil) (Tr.node (0) branch4505
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-104690117252931323283082077`. -/
def branch6288 : Tr ℤ :=
  (Tr.node (-104690117252931323283082077) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `958994708994708994708994710`. -/
def branch6289 : Tr ℤ :=
  (Tr.node (958994708994708994708994710) (Tr.node (620039682539682539682539683) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) .nil .nil) (Tr.node (0) branch6288 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5304 .nil))) (Tr.node (0) (Tr.node (555555555555555555555555555)
    (Tr.node (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch5684 .nil)) (Tr.node
    (0) (Tr.node (-421585160202360876897133220) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6290 : Tr ℤ :=
  (Tr.node (0) (Tr.node (607638888888888888888888889) (Tr.node (389408099688473520249221183) .nil
    (Tr.node (0) branch5908 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (216637781629116117850953206) .nil .nil) (Tr.node (0) branch5883 .nil)) (Tr.node (0) (Tr.node
    (341530054644808743169398907) .nil .nil) (Tr.node (0) branch4713 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1062552213868003341687552214`. -/
def branch6291 : Tr ℤ :=
  (Tr.node (1062552213868003341687552214) (Tr.node (686369509043927648578811370) (Tr.node
    (347222222222222222222222222) .nil (Tr.node (0) branch6094 .nil)) (Tr.node (0) (Tr.node
    (-354609929078014184397163120) .nil .nil) (Tr.node (0) branch4808 .nil))) (Tr.node (0)
    (Tr.node (-584112149532710280373831776) (Tr.node (-300120048019207683073229291) .nil .nil)
    (Tr.node (0) branch5687 .nil)) (Tr.node (0) (Tr.node (324675324675324675324675324) .nil .nil)
    (Tr.node (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6292 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3386642224501541972907043186) (Tr.node (0) (Tr.node
    (-1005552074631021999443052075) branch5875 branch5679) (Tr.node (0) branch6279 branch6086))
    (Tr.node (0) (Tr.node (-1097764737045866699268496448) branch6281 branch6282) (Tr.node (0)
    branch6284 branch6285))) (Tr.node (0) (Tr.node (-1703308441735985928535613946) (Tr.node
    (-1725777116402116402116402119) branch6286 branch6287) (Tr.node (0) branch6289 branch5882))
    (Tr.node (0) (Tr.node (-1146619418150518628987528513) branch6290 branch6093) (Tr.node (0)
    branch6291 branch5885))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `145348837209302325581395348`. -/
def branch6293 : Tr ℤ :=
  (Tr.node (145348837209302325581395348) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1081194196428571428571428573`. -/
def branch6294 : Tr ℤ :=
  (Tr.node (1081194196428571428571428573) (Tr.node (607638888888888888888888889) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) .nil .nil) (Tr.node (0) branch6293 .nil)) (Tr.node
    (0) (Tr.node (319284802043422733077905491) .nil .nil) (Tr.node (0) branch5309 .nil)))
    (Tr.node (0) (Tr.node (443262411347517730496453901) (Tr.node (217013888888888888888888888)
    .nil .nil) (Tr.node (0) branch5889 .nil)) (Tr.node (0) (Tr.node (359195402298850574712643678)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `870811287477954144620811289`. -/
def branch6295 : Tr ℤ :=
  (Tr.node (870811287477954144620811289) (Tr.node (-578703703703703703703703704) (Tr.node
    (330105633802816901408450704) (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4955 .nil)) (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) (Tr.node (0)
    branch5312 .nil))) (Tr.node (0) (Tr.node (469924812030075187969924812) (Tr.node
    (-284252416145537237066515065) .nil .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6296 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-652896486229819563152896486) (Tr.node (0) .nil (Tr.node (0) branch6101
    .nil)) (Tr.node (0) (Tr.node (-363636363636363636363636363) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-480505216913783635365183966) (Tr.node (229779411764705882352941176) .nil .nil)
    (Tr.node (0) branch5691 .nil)) (Tr.node (0) (Tr.node (-446827524575513851653261840) .nil
    .nil) (Tr.node (0) branch4514 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-753718678246980133772586606`. -/
def branch6297 : Tr ℤ :=
  (Tr.node (-753718678246980133772586606) (Tr.node (-552208835341365461847389559) (Tr.node
    (378787878787878787878787879) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-294985250737463126843657817) .nil .nil) (Tr.node (0) branch5693 .nil))
    (Tr.node (0) (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch4722
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-167168171180207288532263457`. -/
def branch6298 : Tr ℤ :=
  (Tr.node (-167168171180207288532263457) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-827664399092970521541950115`. -/
def branch6299 : Tr ℤ :=
  (Tr.node (-827664399092970521541950115) (Tr.node (-620039682539682539682539683) (Tr.node
    (-297619047619047619047619047) .nil (Tr.node (0) branch6298 .nil)) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) (Tr.node (0) branch5316 .nil))) (Tr.node (0)
    (Tr.node (-545851528384279475982532751) (Tr.node (267094017094017094017094017) .nil .nil)
    (Tr.node (0) branch5695 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil
    .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `93005952380952380952380952`. -/
def branch6300 : Tr ℤ :=
  (Tr.node (93005952380952380952380952) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `892857142857142857142857144`. -/
def branch6301 : Tr ℤ :=
  (Tr.node (892857142857142857142857144) (Tr.node (0) (Tr.node (-384615384615384615384615384)
    (Tr.node (218531468531468531468531468) .nil .nil) (Tr.node (0) branch6300 .nil)) (Tr.node (0)
    (Tr.node (252016129032258064516129032) .nil .nil) (Tr.node (0) branch5318 .nil))) (Tr.node
    (0) (Tr.node (520833333333333333333333333) (Tr.node (-220458553791887125220458553) .nil .nil)
    (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6302 : Tr ℤ :=
  (Tr.node (0) (Tr.node (790550595238095238095238096) (Tr.node (-442739079102715466351829988)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch5856 .nil)) (Tr.node
    (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch5116 .nil)))
    (Tr.node (0) (Tr.node (-493513818386914833615341230) (Tr.node (-309597523219814241486068111)
    .nil .nil) (Tr.node (0) branch5506 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1384755291005291005291005293`. -/
def branch6303 : Tr ℤ :=
  (Tr.node (-1384755291005291005291005293) (Tr.node (-574352548036758563074352548) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) (Tr.node (0)
    branch5887 .nil)) (Tr.node (0) (Tr.node (292397660818713450292397660) .nil .nil) (Tr.node (0)
    branch4966 .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778) .nil (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (-428449014567266495287060839) .nil .nil) (Tr.node
    (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6304 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-691881918819188191881918820) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) .nil .nil) (Tr.node (0) branch4923 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5508 .nil))
    (Tr.node (0) (Tr.node (459558823529411764705882352) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2294494100059674786230073868`. -/
def branch6305 : Tr ℤ :=
  (Tr.node (-2294494100059674786230073868) (Tr.node (-1986933478126623466253375943) (Tr.node (0)
    (Tr.node (1230089836860670194003527338) branch5888 branch6097) (Tr.node (0) branch6294
    branch6099)) (Tr.node (0) (Tr.node (0) branch6295 branch6296) (Tr.node (0) branch6297
    branch5895))) (Tr.node (0) (Tr.node (2145646252779635631927652306) (Tr.node
    (1413690476190476190476190477) branch5897 branch6105) (Tr.node (0) branch6299 branch5899))
    (Tr.node (0) (Tr.node (-1139452005541279358734388716) branch6301 branch6302) (Tr.node (0)
    branch6303 branch6304))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `694444444444444444444444446`. -/
def branch6306 : Tr ℤ :=
  (Tr.node (694444444444444444444444446) (Tr.node (-612745098039215686274509803) (Tr.node
    (-369458128078817733990147783) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    .nil .nil) (Tr.node (0) branch5511 .nil))) (Tr.node (0) (Tr.node
    (469924812030075187969924812) (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch5903 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `125000000000000000000000000`. -/
def branch6307 : Tr ℤ :=
  (Tr.node (125000000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1059094809094809094809094811`. -/
def branch6308 : Tr ℤ :=
  (Tr.node (1059094809094809094809094811) (Tr.node (-664388762338648443432042521) (Tr.node
    (-394321766561514195583596215) (Tr.node (231481481481481481481481481) .nil .nil) (Tr.node (0)
    branch6307 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5322 .nil))) (Tr.node (0) (Tr.node
    (538793103448275862068965517) (Tr.node (254065040650406504065040650) .nil .nil) (Tr.node (0)
    branch5703 .nil)) (Tr.node (0) (Tr.node (390625000000000000000000000) .nil .nil) (Tr.node (0)
    branch4732 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1054067460317460317460317461`. -/
def branch6309 : Tr ℤ :=
  (Tr.node (-1054067460317460317460317461) (Tr.node (-619249823071479122434536448) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) (Tr.node
    (0) branch5338 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5325 .nil))) (Tr.node (0) (Tr.node
    (-515818431911966987620357634) .nil (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node
    (-403551251008878127522195318) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1036029942279942279942279945`. -/
def branch6310 : Tr ℤ :=
  (Tr.node (1036029942279942279942279945) (Tr.node (651041666666666666666666667) (Tr.node
    (372023809523809523809523810) (Tr.node (137061403508771929824561403) .nil .nil) (Tr.node (0)
    branch5499 .nil)) (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) (Tr.node
    (0) branch5327 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296384113811499703615886188) .nil
    .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-657081014223871366728509587`. -/
def branch6311 : Tr ℤ :=
  (Tr.node (-657081014223871366728509587) (Tr.node (520833333333333333333333334) (Tr.node
    (-375375375375375375375375375) (Tr.node (205761316872427983539094650) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5329
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) .nil .nil) (Tr.node
    (0) branch5910 .nil)) (Tr.node (0) (Tr.node (368188512518409425625920471) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `139586823003908431044109436`. -/
def branch6312 : Tr ℤ :=
  (Tr.node (139586823003908431044109436) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6313 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) (Tr.node
    (-255232261357835630423685553) .nil .nil) (Tr.node (0) branch6312 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-182748538011695906432748538) .nil .nil) (Tr.node (0)
    branch4878 .nil)) (Tr.node (0) (Tr.node (-419815281276238455079764903) .nil .nil) (Tr.node
    (0) branch4739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-165837479270315091210613598`. -/
def branch6314 : Tr ℤ :=
  (Tr.node (-165837479270315091210613598) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-867432400095716678631251497`. -/
def branch6315 : Tr ℤ :=
  (Tr.node (-867432400095716678631251497) (Tr.node (0) (Tr.node (-387797311271975180972078594)
    (Tr.node (188253012048192771084337349) .nil .nil) (Tr.node (0) branch6314 .nil)) (Tr.node (0)
    (Tr.node (-338066260987153482082488167) .nil .nil) (Tr.node (0) branch4764 .nil))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-288184438040345821325648414) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-254065040650406504065040650) .nil .nil) (Tr.node (0) branch4741 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-110815602836879432624113475`. -/
def branch6316 : Tr ℤ :=
  (Tr.node (-110815602836879432624113475) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1003453850676072898295120519`. -/
def branch6317 : Tr ℤ :=
  (Tr.node (-1003453850676072898295120519) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) (Tr.node (0) branch6316 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132 .nil)))
    (Tr.node (0) (Tr.node (578703703703703703703703703) (Tr.node (276854928017718715393133997)
    .nil .nil) (Tr.node (0) branch5116 .nil)) (Tr.node (0) (Tr.node (376506024096385542168674698)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6318 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1270724446561767135929815358) (Tr.node
    (1269841269841269841269841272) branch6306 branch6110) (Tr.node (0) branch6308 branch6113))
    (Tr.node (0) (Tr.node (-1185914979018427294289363257) branch6309 branch5513) (Tr.node (0)
    branch6310 branch5909))) (Tr.node (0) (Tr.node (2174217831155478880103534723) (Tr.node
    (1273541824137062232300327541) branch6311 branch6115) (Tr.node (0) branch6313 branch6116))
    (Tr.node (0) (Tr.node (1509096980930862509809878237) branch6315 branch6118) (Tr.node (0)
    branch6317 branch5915))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `138657792567942318358291735`. -/
def branch6319 : Tr ℤ :=
  (Tr.node (138657792567942318358291735) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-923096511331805449452508277`. -/
def branch6320 : Tr ℤ :=
  (Tr.node (-923096511331805449452508277) (Tr.node (-694444444444444444444444444) (Tr.node
    (372023809523809523809523810) (Tr.node (189393939393939393939393939) .nil .nil) (Tr.node (0)
    branch6319 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch4749 .nil))) (Tr.node (0) (Tr.node (488281250000000000000000000) (Tr.node
    (-220458553791887125220458553) .nil .nil) (Tr.node (0) branch5713 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4746 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `632440476190476190476190478`. -/
def branch6321 : Tr ℤ :=
  (Tr.node (632440476190476190476190478) (Tr.node (563063063063063063063063064) (Tr.node
    (-379939209726443768996960487) (Tr.node (-248632521133764296369965191) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5336 .nil))) (Tr.node (0) (Tr.node
    (512295081967213114754098360) .nil (Tr.node (0) branch5919 .nil)) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4938 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `155957579538365564566437928`. -/
def branch6322 : Tr ℤ :=
  (Tr.node (155957579538365564566437928) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1076961233211233211233211236`. -/
def branch6323 : Tr ℤ :=
  (Tr.node (1076961233211233211233211236) (Tr.node (-557583130575831305758313058) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) (Tr.node (0) branch6322 .nil)) (Tr.node (0)
    (Tr.node (328947368421052631578947368) .nil .nil) (Tr.node (0) branch5338 .nil))) (Tr.node
    (0) (Tr.node (532670454545454545454545454) .nil (Tr.node (0) branch4951 .nil)) (Tr.node (0)
    (Tr.node (-424088210347752332485156912) .nil .nil) (Tr.node (0) branch4749 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `787815126050420168067226893`. -/
def branch6324 : Tr ℤ :=
  (Tr.node (787815126050420168067226893) (Tr.node (0) (Tr.node (310945273631840796019900497)
    (Tr.node (-161082474226804123711340206) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (305250305250305250305250305) .nil .nil) (Tr.node (0) branch5340 .nil))) (Tr.node (0)
    (Tr.node (-502008032128514056224899598) (Tr.node (-282326369282891022021456804) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch4528
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-114468864468864468864468864`. -/
def branch6325 : Tr ℤ :=
  (Tr.node (-114468864468864468864468864) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `971395502645502645502645505`. -/
def branch6326 : Tr ℤ :=
  (Tr.node (971395502645502645502645505) (Tr.node (-536690085870413739266198283) (Tr.node
    (-399361022364217252396166134) .nil (Tr.node (0) branch6325 .nil)) (Tr.node (0) (Tr.node
    (258264462809917355371900826) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (372023809523809523809523809) (Tr.node (-292911540714704159343878148) .nil .nil) (Tr.node (0)
    branch5719 .nil)) (Tr.node (0) (Tr.node (-418410041841004184100418410) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-165617754223252732692944683`. -/
def branch6327 : Tr ℤ :=
  (Tr.node (-165617754223252732692944683) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6328 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (385802469135802469135802469)
    (Tr.node (-250626566416040100250626566) .nil .nil) (Tr.node (0) branch6327 .nil)) (Tr.node
    (0) (Tr.node (280583613916947250280583613) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-524475524475524475524475525) (Tr.node (-201612903225806451612903225) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node (0) branch4942
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-974577480872444901221879640`. -/
def branch6329 : Tr ℤ :=
  (Tr.node (-974577480872444901221879640) (Tr.node (670770202020202020202020202) (Tr.node (0)
    .nil (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node (-352360817477096546863988724) .nil
    .nil) (Tr.node (0) branch5146 .nil))) (Tr.node (0) (Tr.node (-576036866359447004608294931)
    (Tr.node (280583613916947250280583613) .nil .nil) (Tr.node (0) branch5721 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4192971243507880995167052457`. -/
def branch6330 : Tr ℤ :=
  (Tr.node (4192971243507880995167052457) (Tr.node (-1617648444909166685143629407) (Tr.node (0)
    (Tr.node (0) branch5917 branch5712) (Tr.node (0) branch6320 branch6122)) (Tr.node (0)
    (Tr.node (-1019317983603697889412175130) branch6321 branch6124) (Tr.node (0) branch6323
    branch5922))) (Tr.node (0) (Tr.node (2159725278392076369520506963) (Tr.node
    (1410934744268077601410934748) branch6324 branch6126) (Tr.node (0) branch6326 branch6129))
    (Tr.node (0) (Tr.node (-1319270398217766638819270399) branch6328 branch6130) (Tr.node (0)
    branch6329 branch6132))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `921201814058956916099773244`. -/
def branch6331 : Tr ℤ :=
  (Tr.node (921201814058956916099773244) (Tr.node (-584502338009352037408149633) (Tr.node
    (355113636363636363636363636) (Tr.node (227479526842584167424931756) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0) branch5344
    .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (-281056773468240584598088813) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `162443144899285250162443144`. -/
def branch6332 : Tr ℤ :=
  (Tr.node (162443144899285250162443144) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1178075396825396825396825399`. -/
def branch6333 : Tr ℤ :=
  (Tr.node (-1178075396825396825396825399) (Tr.node (477430555555555555555555556) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0)
    branch6332 .nil)) (Tr.node (0) (Tr.node (-342700479780671692940370116) .nil .nil) (Tr.node
    (0) branch5346 .nil))) (Tr.node (0) (Tr.node (-542691751085383502170767004) .nil (Tr.node (0)
    branch5727 .nil)) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil .nil) (Tr.node
    (0) branch4757 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-165180046250412950115626032`. -/
def branch6334 : Tr ℤ :=
  (Tr.node (-165180046250412950115626032) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-719363574813811780636425189`. -/
def branch6335 : Tr ℤ :=
  (Tr.node (-719363574813811780636425189) (Tr.node (667735042735042735042735043) (Tr.node
    (360576923076923076923076923) .nil (Tr.node (0) branch6334 .nil)) (Tr.node (0) (Tr.node
    (306372549019607843137254901) .nil .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (250000000000000000000000000) .nil .nil) (Tr.node (0) branch5930 .nil))
    (Tr.node (0) (Tr.node (303398058252427184466019417) .nil .nil) (Tr.node (0) branch4949
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6336 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-676007866273352999016715832) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch5153 .nil))) (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node
    (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (-451671183378500451671183378) .nil .nil) (Tr.node (0) branch4553 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `136836343732895457033388067`. -/
def branch6337 : Tr ℤ :=
  (Tr.node (136836343732895457033388067) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `910479323308270676691729324`. -/
def branch6338 : Tr ℤ :=
  (Tr.node (910479323308270676691729324) (Tr.node (644329896907216494845360825) (Tr.node (0)
    (Tr.node (226449275362318840579710144) .nil .nil) (Tr.node (0) branch6337 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) .nil .nil) (Tr.node (0) branch5351 .nil))) (Tr.node
    (0) (Tr.node (442216981132075471698113208) .nil (Tr.node (0) branch5935 .nil)) (Tr.node (0)
    (Tr.node (384024577572964669738863287) .nil .nil) (Tr.node (0) branch4953 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6339 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-402792696025778732545649839) (Tr.node
    (191717791411042944785276073) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node
    (288350634371395617070357554) .nil .nil) (Tr.node (0) branch5354 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (284090909090909090909090909) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) (Tr.node (0) branch4762
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6340 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2360862338502429651663741769) (Tr.node (-1329539435834585473388362967)
    (Tr.node (-996808143547273982056590755) branch6331 branch6135) (Tr.node (0) branch6333
    branch5543)) (Tr.node (0) (Tr.node (-2054742614638447971781305118) branch6335 branch6336)
    (Tr.node (0) branch5932 branch5934))) (Tr.node (0) (Tr.node (2481481940502921560879548833)
    (Tr.node (-989558281224947891614558285) branch6338 branch6139) (Tr.node (0) branch6339
    branch6141)) (Tr.node (0) (Tr.node (1714190186640844535581377689) branch6142 branch6144)
    (Tr.node (0) branch6145 branch5941))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `124750499001996007984031936`. -/
def branch6341 : Tr ℤ :=
  (Tr.node (124750499001996007984031936) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `992063492063492063492063493`. -/
def branch6342 : Tr ℤ :=
  (Tr.node (992063492063492063492063493) (Tr.node (569661458333333333333333334) (Tr.node
    (-391849529780564263322884013) (Tr.node (237416904083570750237416904) .nil .nil) (Tr.node (0)
    branch6341 .nil)) (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node
    (0) branch5359 .nil))) (Tr.node (0) (Tr.node (534188034188034188034188034) (Tr.node
    (-289855072463768115942028985) .nil .nil) (Tr.node (0) branch4724 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-164636154099440237076061903`. -/
def branch6343 : Tr ℤ :=
  (Tr.node (-164636154099440237076061903) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6344 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-611460517120894479385045423) (Tr.node (378787878787878787878787878)
    .nil (Tr.node (0) branch6343 .nil)) (Tr.node (0) (Tr.node (-333111259160559626915389740) .nil
    .nil) .nil)) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (213310580204778156996587030) .nil .nil) (Tr.node (0) branch4566 .nil)) (Tr.node (0) (Tr.node
    (378787878787878787878787878) .nil .nil) (Tr.node (0) branch4963 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6345 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (-435540069686411149825783972)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5162 .nil))) (Tr.node (0) (Tr.node (-465029761904761904761904762)
    (Tr.node (-306936771025168815224063842) .nil .nil) (Tr.node (0) branch5741 .nil)) (Tr.node
    (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4566 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-763320190071782428470326561`. -/
def branch6346 : Tr ℤ :=
  (Tr.node (-763320190071782428470326561) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch6159
    .nil)) (Tr.node (0) .nil (Tr.node (0) branch5362 .nil))) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (245821042281219272369714847) .nil .nil) (Tr.node (0)
    branch5743 .nil)) (Tr.node (0) (Tr.node (317258883248730964467005076) .nil .nil) (Tr.node (0)
    branch4773 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1153962742504409171075837745`. -/
def branch6347 : Tr ℤ :=
  (Tr.node (-1153962742504409171075837745) (Tr.node (-534188034188034188034188035) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-204248366013071895424836601) .nil .nil) (Tr.node (0)
    branch5746 .nil)) (Tr.node (0) (Tr.node (-417710944026733500417710944) .nil .nil) (Tr.node
    (0) branch4776 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-740418118466898954703832755`. -/
def branch6348 : Tr ℤ :=
  (Tr.node (-740418118466898954703832755) (Tr.node (676406926406926406926406926) (Tr.node
    (320512820512820512820512821) .nil (Tr.node (0) branch6049 .nil)) (Tr.node (0) (Tr.node
    (-336700336700336700336700336) .nil .nil) (Tr.node (0) branch5367 .nil))) (Tr.node (0)
    (Tr.node (-523012552301255230125523013) .nil (Tr.node (0) branch5705 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-960753686817516604750647306`. -/
def branch6349 : Tr ℤ :=
  (Tr.node (-960753686817516604750647306) (Tr.node (528033794162826420890937021) (Tr.node
    (390625000000000000000000000) (Tr.node (215331610680447889750215331) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) (Tr.node (0) branch5164
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node
    (0) branch5288 .nil)) (Tr.node (0) (Tr.node (402576489533011272141706924) .nil .nil) (Tr.node
    (0) branch4779 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6350 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (418526785714285714285714286) .nil
    (Tr.node (0) branch5952 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil
    .nil) (Tr.node (0) branch4973 .nil))) (Tr.node (0) (Tr.node (-555555555555555555555555556)
    (Tr.node (304878048780487804878048780) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (361271676300578034682080924) .nil .nil) (Tr.node (0) branch4576 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6351 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2568630160789371672366636066) (Tr.node (0) (Tr.node
    (1209372637944066515495086926) branch5943 branch6148) (Tr.node (0) branch6342 branch6150))
    (Tr.node (0) (Tr.node (1270537454747981063770537456) branch6344 branch6345) (Tr.node (0)
    branch6346 branch5947))) (Tr.node (0) (Tr.node (-1296476330543154782754414349) (Tr.node
    (1261780753968253968253968256) branch5948 branch6154) (Tr.node (0) branch6347 branch6157))
    (Tr.node (0) (Tr.node (0) branch6348 branch6160) (Tr.node (0) branch6349 branch6350))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `154607297464440321583178726`. -/
def branch6352 : Tr ℤ :=
  (Tr.node (154607297464440321583178726) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6353 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (344669117647058823529411764) (Tr.node
    (-157828282828282828282828282) .nil .nil) (Tr.node (0) branch6352 .nil)) (Tr.node (0)
    (Tr.node (325520833333333333333333333) .nil .nil) (Tr.node (0) branch5372 .nil))) (Tr.node
    (0) (Tr.node (449640287769784172661870504) (Tr.node (-291205591147350029120559114) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil .nil) (Tr.node (0) branch4782
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6354 : Tr ℤ :=
  (Tr.node (0) (Tr.node (776681286549707602339181287) (Tr.node (-325520833333333333333333333)
    .nil (Tr.node (0) branch6166 .nil)) (Tr.node (0) (Tr.node (-366300366300366300366300366) .nil
    .nil) (Tr.node (0) branch5171 .nil))) (Tr.node (0) (Tr.node (-488553880513679508654383026)
    (Tr.node (269396551724137931034482758) .nil .nil) (Tr.node (0) branch4914 .nil)) (Tr.node (0)
    (Tr.node (337837837837837837837837837) .nil .nil) (Tr.node (0) branch4582 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6355 : Tr ℤ :=
  (Tr.node (0) (Tr.node (781250000000000000000000001) (Tr.node (446428571428571428571428572) .nil
    (Tr.node (0) branch5961 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4979 .nil))) (Tr.node (0)
    (Tr.node (-578703703703703703703703703) (Tr.node (293427230046948356807511737) .nil .nil)
    (Tr.node (0) branch5565 .nil)) (Tr.node (0) (Tr.node (-478468899521531100478468899) .nil
    .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-164203612479474548440065681`. -/
def branch6356 : Tr ℤ :=
  (Tr.node (-164203612479474548440065681) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-662819713038053649407361200`. -/
def branch6357 : Tr ℤ :=
  (Tr.node (-662819713038053649407361200) (Tr.node (-578703703703703703703703704) (Tr.node
    (-376128385155466399197592779) .nil (Tr.node (0) branch6356 .nil)) (Tr.node (0) (Tr.node
    (289351851851851851851851851) .nil .nil) (Tr.node (0) branch5375 .nil))) (Tr.node (0)
    (Tr.node (-506072874493927125506072874) (Tr.node (-283286118980169971671388101) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch4981
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `125754527162977867203219315`. -/
def branch6358 : Tr ℤ :=
  (Tr.node (125754527162977867203219315) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1079902447089947089947089950`. -/
def branch6359 : Tr ℤ :=
  (Tr.node (1079902447089947089947089950) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) .nil .nil) (Tr.node (0) branch6358 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5378 .nil))) (Tr.node (0) (Tr.node (-496031746031746031746031746)
    (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5757 .nil)) (Tr.node (0)
    (Tr.node (-420521446593776282590412111) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1093413188320595728003135414`. -/
def branch6360 : Tr ℤ :=
  (Tr.node (1093413188320595728003135414) (Tr.node (-685307017543859649122807018) (Tr.node
    (-416204217536071032186459489) (Tr.node (194704049844236760124610591) .nil .nil) (Tr.node (0)
    branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0) (Tr.node
    (-581395348837209302325581395) (Tr.node (289351851851851851851851851) .nil .nil) (Tr.node (0)
    branch5760 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6361 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2344263386986281857672504436) (Tr.node (-2714729696980245225859260953)
    (Tr.node (-979768688102021435354768689) branch5955 branch6162) (Tr.node (0) branch6353
    branch6164)) (Tr.node (0) (Tr.node (0) branch6165 branch6354) (Tr.node (0) branch5960
    branch6355))) (Tr.node (0) (Tr.node (-1340845301196844190951850996) (Tr.node
    (1371381886087768440709617185) branch6357 branch6168) (Tr.node (0) branch6359 branch6169))
    (Tr.node (0) (Tr.node (-1096766399970061297292418577) branch5965 branch5569) (Tr.node (0)
    branch6360 branch6172))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868055555555555555555555558`. -/
def branch6362 : Tr ℤ :=
  (Tr.node (868055555555555555555555558) (Tr.node (-577557755775577557755775578) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node
    (0) branch5970 .nil)) (Tr.node (0) (Tr.node (326797385620915032679738562) .nil .nil) (Tr.node
    (0) branch4987 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6363 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-661375661375661375661375662) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5741 .nil)) (Tr.node (0)
    (Tr.node (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) (Tr.node (-205592105263157894736842105) .nil .nil) (Tr.node (0)
    branch4796 .nil)) (Tr.node (0) (Tr.node (-413564929693961952026468155) .nil .nil) (Tr.node
    (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `137287204832509610104338275`. -/
def branch6364 : Tr ℤ :=
  (Tr.node (137287204832509610104338275) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-699473337722185648452929561`. -/
def branch6365 : Tr ℤ :=
  (Tr.node (-699473337722185648452929561) (Tr.node (0) (Tr.node (347222222222222222222222222)
    (Tr.node (-171703296703296703296703296) .nil .nil) (Tr.node (0) branch6364 .nil)) (Tr.node
    (0) (Tr.node (321750321750321750321750321) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6366 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (437062937062937062937062937)
    (Tr.node (-265816055289739500265816055) .nil .nil) (Tr.node (0) branch6178 .nil)) (Tr.node
    (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (-485302273987798114254021077) .nil (Tr.node (0) branch5577 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4599 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `126262626262626262626262626`. -/
def branch6367 : Tr ℤ :=
  (Tr.node (126262626262626262626262626) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `980329407748762587472264894`. -/
def branch6368 : Tr ℤ :=
  (Tr.node (980329407748762587472264894) (Tr.node (520833333333333333333333334) (Tr.node
    (355113636363636363636363636) (Tr.node (-257069408740359897172236503) .nil .nil) (Tr.node (0)
    branch6367 .nil)) (Tr.node (0) (Tr.node (-217013888888888888888888888) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (563063063063063063063063063) (Tr.node (270562770562770562770562770)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (392464678178963893249607535) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-131302521008403361344537815`. -/
def branch6369 : Tr ℤ :=
  (Tr.node (-131302521008403361344537815) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-937810019841269841269841271`. -/
def branch6370 : Tr ℤ :=
  (Tr.node (-937810019841269841269841271) (Tr.node (-596455351056578050443081119) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) (Tr.node
    (0) branch6369 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5338 .nil))) (Tr.node (0) (Tr.node
    (-503355704697986577181208054) .nil (Tr.node (0) branch5976 .nil)) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4992 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `162760416666666666666666666`. -/
def branch6371 : Tr ℤ :=
  (Tr.node (162760416666666666666666666) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-857048933972010895087818167`. -/
def branch6372 : Tr ℤ :=
  (Tr.node (-857048933972010895087818167) (Tr.node (623532863849765258215962442) (Tr.node
    (-400213447171824973319103522) (Tr.node (191131498470948012232415902) .nil .nil) (Tr.node (0)
    branch6371 .nil)) (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) (Tr.node
    (0) branch4584 .nil))) (Tr.node (0) (Tr.node (-550660792951541850220264317) (Tr.node
    (256147540983606557377049180) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `124254473161033797216699801`. -/
def branch6373 : Tr ℤ :=
  (Tr.node (124254473161033797216699801) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-858801231935560293769248995`. -/
def branch6374 : Tr ℤ :=
  (Tr.node (-858801231935560293769248995) (Tr.node (578703703703703703703703704) (Tr.node
    (357142857142857142857142857) (Tr.node (208855472013366750208855472) .nil .nil) (Tr.node (0)
    branch6373 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5389 .nil))) (Tr.node (0) (Tr.node (0)
    (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0) branch5979 .nil)) (Tr.node (0)
    (Tr.node (390625000000000000000000000) .nil .nil) (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `141003948110547095318668922`. -/
def branch6375 : Tr ℤ :=
  (Tr.node (141003948110547095318668922) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1438492063492063492063492066`. -/
def branch6376 : Tr ℤ :=
  (Tr.node (-1438492063492063492063492066) (Tr.node (659282700421940928270042195) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) .nil .nil) (Tr.node (0) branch6375 .nil)) (Tr.node
    (0) (Tr.node (-352858151023288637967537050) .nil .nil) (Tr.node (0) branch5192 .nil)))
    (Tr.node (0) (Tr.node (-577812018489984591679506933) (Tr.node (-186011904761904761904761904)
    .nil .nil) (Tr.node (0) branch5770 .nil)) (Tr.node (0) (Tr.node (393081761006289308176100628)
    .nil .nil) (Tr.node (0) branch4798 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3131928856288919430053508407`. -/
def branch6377 : Tr ℤ :=
  (Tr.node (-3131928856288919430053508407) (Tr.node (0) (Tr.node (-1104305265200925404064831584)
    (Tr.node (-947379640561458743276925099) branch6362 branch6175) (Tr.node (0) branch6363
    branch6177)) (Tr.node (0) (Tr.node (1424024470899470899470899474) branch6365 branch6366)
    (Tr.node (0) branch6368 branch5975))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1371941137566137566137566140) branch6370 branch5583) (Tr.node (0) branch6372 branch6183))
    (Tr.node (0) (Tr.node (1731005755128562146106005759) branch6374 branch6185) (Tr.node (0)
    branch6376 branch5981))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `704887218045112781954887218`. -/
def branch6378 : Tr ℤ :=
  (Tr.node (704887218045112781954887218) (Tr.node (627510040160642570281124498) (Tr.node
    (-371655104063429137760158573) (Tr.node (-153186274509803921568627450) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-328731097961867192636423405) .nil .nil) (Tr.node (0) branch5392
    .nil))) (Tr.node (0) (Tr.node (-355113636363636363636363636) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5983 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-818312258990225091920007177`. -/
def branch6379 : Tr ℤ :=
  (Tr.node (-818312258990225091920007177) (Tr.node (598659003831417624521072798) (Tr.node
    (-396825396825396825396825397) (Tr.node (244140625000000000000000000) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) .nil (Tr.node (0) branch5775 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `988520408163265306122448982`. -/
def branch6380 : Tr ℤ :=
  (Tr.node (988520408163265306122448982) (Tr.node (-627240143369175627240143369) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) .nil .nil) (Tr.node (0) branch5130 .nil)) (Tr.node
    (0) (Tr.node (310559006211180124223602484) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (214776632302405498281786941) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-308641975308641975308641975) .nil .nil) (Tr.node (0) branch5000
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6381 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) .nil .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil
    .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node (525210084033613445378151261)
    (Tr.node (-297441998810232004759071980) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch4806 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6382 : Tr ℤ :=
  (Tr.node (0) (Tr.node (820707070707070707070707072) (Tr.node (477099236641221374045801526)
    (Tr.node (-276395798783858485351022664) .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node
    (0) (Tr.node (-385505011565150346954510408) .nil .nil) (Tr.node (0) branch4764 .nil)))
    (Tr.node (0) (Tr.node (479714912280701754385964913) .nil (Tr.node (0) branch5595 .nil))
    (Tr.node (0) (Tr.node (-480307396733909702209414024) .nil .nil) (Tr.node (0) branch4611
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `123274161735700197238658777`. -/
def branch6383 : Tr ℤ :=
  (Tr.node (123274161735700197238658777) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-674603174603174603174603177`. -/
def branch6384 : Tr ℤ :=
  (Tr.node (-674603174603174603174603177) (Tr.node (0) (Tr.node (314070351758793969849246231)
    (Tr.node (239234449760765550239234449) .nil .nil) (Tr.node (0) branch6383 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5395 .nil))) (Tr.node
    (0) (Tr.node (508130081300813008130081300) (Tr.node (248015873015873015873015873) .nil .nil)
    (Tr.node (0) branch5988 .nil)) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6385 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-759548611111111111111111111) (Tr.node (-334821428571428571428571429)
    (Tr.node (198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-363108206245461147421931735) .nil .nil) (Tr.node (0) branch5199 .nil))) (Tr.node (0)
    (Tr.node (-478927203065134099616858239) (Tr.node (254841997961264016309887869) .nil .nil)
    (Tr.node (0) branch5252 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4613 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-167954316425932146456163923`. -/
def branch6386 : Tr ℤ :=
  (Tr.node (-167954316425932146456163923) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1037073780129335684891240449`. -/
def branch6387 : Tr ℤ :=
  (Tr.node (1037073780129335684891240449) (Tr.node (0) (Tr.node (403225806451612903225806451)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6386 .nil)) (Tr.node
    (0) (Tr.node (334224598930481283422459893) .nil .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (462962962962962962962962963) .nil (Tr.node (0) branch5779 .nil))
    (Tr.node (0) (Tr.node (400641025641025641025641025) .nil .nil) (Tr.node (0) branch4808
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1178075396825396825396825398`. -/
def branch6388 : Tr ℤ :=
  (Tr.node (-1178075396825396825396825398) (Tr.node (-620039682539682539682539683) (Tr.node
    (365497076023391812865497076) .nil (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) (Tr.node (0) branch5399 .nil))) (Tr.node (0)
    (Tr.node (-531914893617021276595744681) (Tr.node (-289184499710815500289184499) .nil .nil)
    (Tr.node (0) branch5990 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123152) .nil .nil)
    (Tr.node (0) branch4810 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-888627414790205487879906487`. -/
def branch6389 : Tr ℤ :=
  (Tr.node (-888627414790205487879906487) (Tr.node (-595238095238095238095238096) (Tr.node
    (381097560975609756097560975) (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0)
    branch6196 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4878 .nil))) (Tr.node (0) (Tr.node
    (-504032258064516129032258064) (Tr.node (-300300300300300300300300300) .nil .nil) (Tr.node
    (0) branch5297 .nil)) (Tr.node (0) (Tr.node (360750360750360750360750360) .nil .nil) (Tr.node
    (0) branch4813 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6390 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3393759318035850419496191532) (Tr.node (-1219224389765951042414089435)
    (Tr.node (0) branch6378 branch6188) (Tr.node (0) branch6379 branch6189)) (Tr.node (0)
    (Tr.node (1534462240671122250069618494) branch6380 branch6191) (Tr.node (0) branch6381
    branch6382))) (Tr.node (0) (Tr.node (2651050064782376467661787228) (Tr.node
    (-848879070528555064637538867) branch6384 branch6385) (Tr.node (0) branch6387 branch5599))
    (Tr.node (0) (Tr.node (1657048634844687476266423639) branch6388 branch6195) (Tr.node (0)
    branch6389 branch5992))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3844178728938436741646907141`. -/
def branch6391 : Tr ℤ :=
  (Tr.node (3844178728938436741646907141) (Tr.node (-5638206574581283236184315102) (Tr.node
    (-4662628189427797937874244276) (Tr.node (5094958279067307976004627400) branch6212
    branch6224) (Tr.node (0) branch6232 branch6246)) (Tr.node (0) (Tr.node
    (-4241326853107580037116478027) branch6259 branch6266) (Tr.node (0) branch6277 branch6292)))
    (Tr.node (0) (Tr.node (-5113382992509402635171192999) (Tr.node
    (-2951115222652099518091213916) branch6305 branch6318) (Tr.node (0) branch6330 branch6340))
    (Tr.node (0) (Tr.node (0) branch6351 branch6361) (Tr.node (0) branch6377 branch6390))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `844594594594594594594594596`. -/
def branch6392 : Tr ℤ :=
  (Tr.node (844594594594594594594594596) (Tr.node (-542534722222222222222222222) (Tr.node
    (347222222222222222222222222) .nil (Tr.node (0) branch4413 .nil)) (Tr.node (0) (Tr.node
    (313283208020050125313283208) .nil .nil) (Tr.node (0) branch4474 .nil))) (Tr.node (0)
    (Tr.node (405844155844155844155844156) (Tr.node (-279017857142857142857142857) .nil .nil)
    (Tr.node (0) branch5784 .nil)) (Tr.node (0) (Tr.node (292740046838407494145199063) .nil .nil)
    (Tr.node (0) branch4817 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-899057539682539682539682542`. -/
def branch6393 : Tr ℤ :=
  (Tr.node (-899057539682539682539682542) (Tr.node (578703703703703703703703704) (Tr.node
    (367647058823529411764705883) (Tr.node (-252016129032258064516129032) .nil .nil) (Tr.node (0)
    branch6200 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4413 .nil))) (Tr.node (0) (Tr.node
    (-459558823529411764705882352) (Tr.node (240847784200385356454720616) .nil .nil) (Tr.node (0)
    branch5786 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node
    (0) branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-159438775510204081632653061`. -/
def branch6394 : Tr ℤ :=
  (Tr.node (-159438775510204081632653061) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6395 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-450721153846153846153846154) (Tr.node
    (201938610662358642972536348) .nil .nil) (Tr.node (0) branch4895 .nil)) (Tr.node (0) (Tr.node
    (-372023809523809523809523809) .nil .nil) (Tr.node (0) branch5010 .nil))) (Tr.node (0)
    (Tr.node (-506365740740740740740740742) (Tr.node (272925764192139737991266375) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (0) branch6394 .nil) (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `120772946859903381642512077`. -/
def branch6396 : Tr ℤ :=
  (Tr.node (120772946859903381642512077) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6397 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (239463601532567049808429118) .nil .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) (Tr.node
    (366568914956011730205278592) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-536151960784313725490196079) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4703 .nil)) (Tr.node (0) (Tr.node (-473484848484848484848484848) branch6396 .nil)
    (Tr.node (0) branch4411 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-632440476190476190476190478`. -/
def branch6398 : Tr ℤ :=
  (Tr.node (-632440476190476190476190478) (Tr.node (-588037634408602150537634409) (Tr.node
    (-279017857142857142857142857) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch5214
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) .nil .nil) (Tr.node
    (0) branch5244 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6399 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-426136363636363636363636364) .nil (Tr.node (0) branch5999
    .nil)) (Tr.node (0) .nil (Tr.node (0) branch5016 .nil))) (Tr.node (0) (Tr.node
    (441919191919191919191919192) (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0)
    branch5607 .nil)) (Tr.node (0) (Tr.node (329815303430079155672823218) .nil .nil) (Tr.node (0)
    branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6400 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-753837719298245614035087720) (Tr.node (400641025641025641025641026)
    (Tr.node (251509054325955734406438631) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5018 .nil))) (Tr.node (0) (Tr.node (557040998217468805704099822)
    (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node
    (0) (Tr.node (-466417910447761194029850746) branch5856 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1989102851742453048598630759`. -/
def branch6401 : Tr ℤ :=
  (Tr.node (-1989102851742453048598630759) (Tr.node (0) (Tr.node (-1019690858301055669476722111)
    (Tr.node (-1455026455026455026455026457) branch6392 branch5603) (Tr.node (0) branch6393
    branch6395)) (Tr.node (0) (Tr.node (-857721560846560846560846565) branch6202 branch5604)
    (Tr.node (0) branch6204 branch6397))) (Tr.node (0) (Tr.node (2060514733123674832786321190)
    (Tr.node (-1023508361678004535147392292) branch6398 branch6399) (Tr.node (0) branch6207
    branch6400)) (Tr.node (0) (Tr.node (1556867670720009901296451009) branch6208 branch6004)
    (Tr.node (0) branch6210 branch6211))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `149342891278375149342891278`. -/
def branch6402 : Tr ℤ :=
  (Tr.node (149342891278375149342891278) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6403 : Tr ℤ :=
  (Tr.node (0) (Tr.node (540123456790123456790123457) (Tr.node (368731563421828908554572271)
    (Tr.node (-245098039215686274509803921) .nil .nil) (Tr.node (0) branch6402 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0)
    (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node (0) branch5796 .nil)) (Tr.node
    (0) (Tr.node (-393081761006289308176100628) .nil .nil) (Tr.node (0) branch4826 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-787180814354727398205659079`. -/
def branch6404 : Tr ℤ :=
  (Tr.node (-787180814354727398205659079) (Tr.node (602324263038548752834467121) (Tr.node
    (359195402298850574712643678) .nil (Tr.node (0) branch6213 .nil)) (Tr.node (0) (Tr.node
    (-341530054644808743169398907) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (496031746031746031746031746) (Tr.node (274725274725274725274725274) .nil .nil) (Tr.node (0)
    branch5265 .nil)) (Tr.node (0) (Tr.node (217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6405 : Tr ℤ :=
  (Tr.node (0) (Tr.node (608766233766233766233766236) (Tr.node (-473484848484848484848484849)
    (Tr.node (-275330396475770925110132158) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-320512820512820512820512820) .nil .nil) (Tr.node (0) branch5420 .nil)) (Tr.node (0)
    (Tr.node (297619047619047619047619047) branch5682 .nil) (Tr.node (0) branch4425 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6406 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-636574074074074074074074074) (Tr.node (-372023809523809523809523809)
    (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0) branch6014 .nil)) (Tr.node (0)
    (Tr.node (-361271676300578034682080924) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-473484848484848484848484849) (Tr.node (228519195612431444241316270) .nil .nil) (Tr.node (0)
    branch4968 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node
    (0) branch4638 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-159033078880407124681933842`. -/
def branch6407 : Tr ℤ :=
  (Tr.node (-159033078880407124681933842) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6408 : Tr ℤ :=
  (Tr.node (0) (Tr.node (789141414141414141414141415) (Tr.node (422297297297297297297297298)
    (Tr.node (-268240343347639484978540772) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (534188034188034188034188035) (Tr.node (258799171842650103519668737) .nil .nil)
    (Tr.node (0) branch5425 .nil)) (Tr.node (0) (Tr.node (398089171974522292993630573) branch6407
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-842889239028944911297852478`. -/
def branch6409 : Tr ℤ :=
  (Tr.node (-842889239028944911297852478) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (-161498708010335917312661498) .nil .nil) (Tr.node (0) branch6222 .nil)) (Tr.node
    (0) (Tr.node (333333333333333333333333333) .nil .nil) (Tr.node (0) branch4528 .nil)))
    (Tr.node (0) (Tr.node (-411184210526315789473684211) (Tr.node (-299043062200956937799043062)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) (Tr.node (0)
    branch4644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `121713729308666017526777020`. -/
def branch6410 : Tr ℤ :=
  (Tr.node (121713729308666017526777020) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6411 : Tr ℤ :=
  (Tr.node (0) (Tr.node (651041666666666666666666670) (Tr.node (-434027777777777777777777777)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5808 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4834 .nil))) (Tr.node (0) (Tr.node (-560897435897435897435897436)
    .nil (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node (-363372093023255813953488372)
    branch6410 .nil) (Tr.node (0) branch4429 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6412 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2064754517558246222886951844) (Tr.node (1911838466114781904255588468)
    (Tr.node (-955274470899470899470899473) branch6403 branch6007) (Tr.node (0) branch6404
    branch6010)) (Tr.node (0) (Tr.node (0) branch6215 branch6216) (Tr.node (0) branch6218
    branch6405))) (Tr.node (0) (Tr.node (-1376422508497685767235352778) (Tr.node (0) branch6219
    branch6406) (Tr.node (0) branch5803 branch6016)) (Tr.node (0) (Tr.node
    (1591816617662482324136459477) branch6221 branch6408) (Tr.node (0) branch6409 branch6411))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-101626016260162601626016260`. -/
def branch6413 : Tr ℤ :=
  (Tr.node (-101626016260162601626016260) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-744047619047619047619047620`. -/
def branch6414 : Tr ℤ :=
  (Tr.node (-744047619047619047619047620) (Tr.node (-520833333333333333333333333) (Tr.node
    (-367647058823529411764705883) (Tr.node (237191650853889943074003795) .nil .nil) (Tr.node (0)
    branch6413 .nil)) (Tr.node (0) (Tr.node (244618395303326810176125244) .nil .nil) (Tr.node (0)
    branch5278 .nil))) (Tr.node (0) (Tr.node (490196078431372549019607843) .nil (Tr.node (0)
    branch5811 .nil)) (Tr.node (0) (Tr.node (-391849529780564263322884012) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6415 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516141141141141141141141143) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) (Tr.node (0) branch6225 .nil)) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch5020 .nil))) (Tr.node (0)
    (Tr.node (-535714285714285714285714286) .nil (Tr.node (0) branch5501 .nil)) (Tr.node (0)
    (Tr.node (-412541254125412541254125412) .nil .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-159642401021711366538952745`. -/
def branch6416 : Tr ℤ :=
  (Tr.node (-159642401021711366538952745) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6417 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-725210970464135021097046414) (Tr.node (376506024096385542168674699)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0)
    branch4705 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (420875420875420875420875420) branch6416 .nil) (Tr.node (0)
    branch4433 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-161290322580645161290322580`. -/
def branch6418 : Tr ℤ :=
  (Tr.node (-161290322580645161290322580) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6419 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (448564593301435406698564593) (Tr.node
    (205930807248764415156507413) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318066157760814249363867684) .nil .nil) (Tr.node (0) branch4840 .nil))) (Tr.node (0)
    (Tr.node (496031746031746031746031747) (Tr.node (308641975308641975308641975) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (356125356125356125356125356) branch6418 .nil) (Tr.node (0)
    branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `875904159132007233273056059`. -/
def branch6420 : Tr ℤ :=
  (Tr.node (875904159132007233273056059) (Tr.node (-592818428184281842818428185) (Tr.node (0)
    (Tr.node (205254515599343185550082101) .nil .nil) (Tr.node (0) branch5157 .nil)) (Tr.node (0)
    (Tr.node (288018433179723502304147465) .nil .nil) (Tr.node (0) branch5236 .nil))) (Tr.node
    (0) (Tr.node (-372023809523809523809523810) (Tr.node (211505922165820642978003384) .nil .nil)
    (Tr.node (0) branch5816 .nil)) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil)
    (Tr.node (0) branch4842 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6421 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-629578754578754578754578756) (Tr.node (400641025641025641025641026)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6026 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778)
    (Tr.node (287356321839080459770114942) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node (0)
    (Tr.node (422297297297297297297297297) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6422 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-763888888888888888888888890) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 .nil)) (Tr.node
    (0) (Tr.node (-377643504531722054380664652) .nil .nil) (Tr.node (0) branch4844 .nil)))
    (Tr.node (0) (Tr.node (476579520697167755991285404) .nil (Tr.node (0) branch5285 .nil))
    (Tr.node (0) (Tr.node (-336021505376344086021505376) branch5839 .nil) (Tr.node (0) branch4441
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `939849624060150375939849624`. -/
def branch6423 : Tr ℤ :=
  (Tr.node (939849624060150375939849624) (Tr.node (-634057971014492753623188407) (Tr.node
    (367647058823529411764705883) (Tr.node (231910946196660482374768089) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 .nil)) (Tr.node (0) (Tr.node
    (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6424 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-702711640211640211640211641) (Tr.node (387396694214876033057851239)
    .nil (Tr.node (0) branch6031 .nil)) (Tr.node (0) (Tr.node (-368731563421828908554572271) .nil
    .nil) (Tr.node (0) branch5045 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0) (Tr.node
    (340599455040871934604904632) branch5880 .nil) (Tr.node (0) branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `141723356009070294784580498`. -/
def branch6425 : Tr ℤ :=
  (Tr.node (141723356009070294784580498) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6426 : Tr ℤ :=
  (Tr.node (0) (Tr.node (835905349794238683127572017) (Tr.node (-480769230769230769230769231)
    (Tr.node (-277161862527716186252771618) .nil .nil) (Tr.node (0) branch5822 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4848 .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5212 .nil)) (Tr.node (0)
    (Tr.node (340909090909090909090909091) branch6425 .nil) (Tr.node (0) branch4445 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2367287613258827355185126406`. -/
def branch6427 : Tr ℤ :=
  (Tr.node (-2367287613258827355185126406) (Tr.node (2499474208461416460065834935) (Tr.node
    (1798560083921926027189185087) (Tr.node (1252480158730158730158730160) branch6414 branch6021)
    (Tr.node (0) branch6415 branch6417)) (Tr.node (0) (Tr.node (1378088197644649257552483363)
    branch6227 branch6228) (Tr.node (0) branch6230 branch6419))) (Tr.node (0) (Tr.node
    (2067760687060805240504964206) (Tr.node (1215653559403559403559403563) branch6420 branch6421)
    (Tr.node (0) branch5818 branch6422)) (Tr.node (0) (Tr.node (-1145269973178560436178164710)
    branch6423 branch6424) (Tr.node (0) branch6231 branch6426))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-768442622950819672131147542`. -/
def branch6428 : Tr ℤ :=
  (Tr.node (-768442622950819672131147542) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch6243 .nil)) (Tr.node (0)
    (Tr.node (299760191846522781774580335) .nil .nil) (Tr.node (0) branch5244 .nil))) (Tr.node
    (0) (Tr.node (-496031746031746031746031746) (Tr.node (-280898876404494382022471910) .nil
    .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4851 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-804673721340388007054673723`. -/
def branch6429 : Tr ℤ :=
  (Tr.node (-804673721340388007054673723) (Tr.node (481442577030812324929971990) (Tr.node
    (328947368421052631578947369) (Tr.node (-253549695740365111561866125) .nil .nil) (Tr.node (0)
    branch6233 .nil)) (Tr.node (0) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node
    (0) branch5246 .nil))) (Tr.node (0) (Tr.node (541125541125541125541125541) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5636 .nil)) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-160051216389244558258642765`. -/
def branch6430 : Tr ℤ :=
  (Tr.node (-160051216389244558258642765) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6431 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (416666666666666666666666667)
    (Tr.node (203252032520325203252032520) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (-375375375375375375375375375) .nil .nil) (Tr.node (0) branch5050 .nil))) (Tr.node
    (0) (Tr.node (0) .nil (Tr.node (0) branch5441 .nil)) (Tr.node (0) (Tr.node (0) branch6430
    .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1099812610229276895943562612`. -/
def branch6432 : Tr ℤ :=
  (Tr.node (1099812610229276895943562612) (Tr.node (655864197530864197530864198) (Tr.node
    (-409388646288209606986899564) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (291375291375291375291375291) .nil .nil) (Tr.node (0) branch5249 .nil))) (Tr.node (0)
    (Tr.node (-568181818181818181818181818) (Tr.node (-234962406015037593984962406) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4662
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6433 : Tr ℤ :=
  (Tr.node (0) (Tr.node (625000000000000000000000002) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) .nil .nil) (Tr.node (0) branch5037 .nil)) (Tr.node (0)
    (Tr.node (365497076023391812865497076) .nil .nil) (Tr.node (0) branch4856 .nil))) (Tr.node
    (0) (Tr.node (-548245614035087719298245614) (Tr.node (-224014336917562724014336917) .nil
    .nil) (Tr.node (0) branch4834 .nil)) (Tr.node (0) (Tr.node (-359195402298850574712643678)
    .nil .nil) (Tr.node (0) branch4450 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6434 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (359195402298850574712643678) (Tr.node
    (-182215743440233236151603498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0)
    (Tr.node (-476579520697167755991285404) (Tr.node (-305623471882640586797066014) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4452
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1018217893217893217893217895`. -/
def branch6435 : Tr ℤ :=
  (Tr.node (1018217893217893217893217895) (Tr.node (-545634920634920634920634922) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) (Tr.node (0) branch5244 .nil)) (Tr.node
    (0) (Tr.node (-346260387811634349030470914) .nil .nil) (Tr.node (0) branch5252 .nil)))
    (Tr.node (0) (Tr.node (483247422680412371134020618) (Tr.node (-200320512820512820512820512)
    .nil .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4664 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6436 : Tr ℤ :=
  (Tr.node (0) (Tr.node (707304526748971193415637861) (Tr.node (-466417910447761194029850747)
    (Tr.node (-210437710437710437710437710) .nil .nil) (Tr.node (0) branch6040 .nil)) (Tr.node
    (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859 .nil)))
    (Tr.node (0) (Tr.node (-563063063063063063063063063) (Tr.node (277777777777777777777777777)
    .nil .nil) (Tr.node (0) branch5278 .nil)) (Tr.node (0) (Tr.node (435540069686411149825783972)
    branch6046 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6437 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-707304526748971193415637861) (Tr.node (448028673835125448028673835)
    (Tr.node (-268817204301075268817204301) .nil .nil) (Tr.node (0) branch5532 .nil)) .nil)
    (Tr.node (0) (Tr.node (470430107526881720430107528) (Tr.node (233644859813084112149532710)
    .nil .nil) (Tr.node (0) branch5447 .nil)) (Tr.node (0) (Tr.node (438596491228070175438596491)
    branch6300 .nil) (Tr.node (0) branch4456 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-162548764629388816644993498`. -/
def branch6438 : Tr ℤ :=
  (Tr.node (-162548764629388816644993498) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6439 : Tr ℤ :=
  (Tr.node (0) (Tr.node (897988505747126436781609196) (Tr.node (-485751295336787564766839378)
    .nil (Tr.node (0) branch5832 .nil)) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil
    .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node (-565245478036175710594315246)
    (Tr.node (-324675324675324675324675324) .nil .nil) (Tr.node (0) branch5449 .nil)) (Tr.node
    (0) (Tr.node (-301932367149758454106280193) branch6438 .nil) (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6440 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3273482803535973309483935181) (Tr.node (-1148884521125607713044045815)
    (Tr.node (-1600735780423280423280423283) branch6428 branch6035) (Tr.node (0) branch6429
    branch6431)) (Tr.node (0) (Tr.node (-1071627481401917492143056054) branch6235 branch6236)
    (Tr.node (0) branch6432 branch6433))) (Tr.node (0) (Tr.node (-1627646114674089418033401967)
    (Tr.node (-823412698412698412698412701) branch6241 branch6434) (Tr.node (0) branch6435
    branch6436)) (Tr.node (0) (Tr.node (0) branch6244 branch6437) (Tr.node (0) branch6245
    branch6439))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `142369020501138952164009111`. -/
def branch6441 : Tr ℤ :=
  (Tr.node (142369020501138952164009111) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6442 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-571895424836601307189542484) (Tr.node (0) (Tr.node
    (-244379276637341153470185728) .nil .nil) (Tr.node (0) branch6441 .nil)) (Tr.node (0)
    (Tr.node (-325945241199478487614080834) .nil .nil) (Tr.node (0) branch5252 .nil))) (Tr.node
    (0) (Tr.node (-489556135770234986945169713) (Tr.node (209380234505862646566164154) .nil .nil)
    (Tr.node (0) branch4623 .nil)) (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil
    .nil) (Tr.node (0) branch4865 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `119617224880382775119617224`. -/
def branch6443 : Tr ℤ :=
  (Tr.node (119617224880382775119617224) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6444 : Tr ℤ :=
  (Tr.node (0) (Tr.node (813802083333333333333333334) (Tr.node (-390625000000000000000000000)
    (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch6049 .nil)) (Tr.node (0)
    (Tr.node (-372578241430700447093889716) .nil .nil) (Tr.node (0) branch4878 .nil))) (Tr.node
    (0) (Tr.node (479714912280701754385964913) .nil .nil) (Tr.node (0) (Tr.node
    (425170068027210884353741496) branch6443 .nil) (Tr.node (0) branch4462 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-161186331399097356544165054`. -/
def branch6445 : Tr ℤ :=
  (Tr.node (-161186331399097356544165054) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6446 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-655594405594405594405594407) (Tr.node (-347222222222222222222222222)
    (Tr.node (-274423710208562019758507135) .nil .nil) (Tr.node (0) branch5839 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5454 .nil)) (Tr.node (0) (Tr.node
    (0) branch6445 .nil) (Tr.node (0) branch4467 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6447 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-542534722222222222222222222) (Tr.node (-372763419483101391650099403)
    .nil (Tr.node (0) branch5130 .nil)) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil
    .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node (-500000000000000000000000000)
    (Tr.node (-281848928974069898534385569) .nil .nil) (Tr.node (0) branch5841 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4870 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6448 : Tr ℤ :=
  (Tr.node (0) (Tr.node (578703703703703703703703705) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) .nil .nil) (Tr.node (0) branch6053 .nil)) (Tr.node (0)
    (Tr.node (314070351758793969849246231) .nil .nil) (Tr.node (0) branch5063 .nil))) (Tr.node
    (0) (Tr.node (426413255360623781676413256) (Tr.node (227686703096539162112932604) .nil .nil)
    (Tr.node (0) branch4510 .nil)) (Tr.node (0) (Tr.node (-440917107583774250440917107) .nil
    .nil) (Tr.node (0) branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6449 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-460687960687960687960687961) .nil (Tr.node (0) branch5640
    .nil)) (Tr.node (0) (Tr.node (344352617079889807162534435) .nil .nil) (Tr.node (0) branch4573
    .nil))) (Tr.node (0) (Tr.node (558035714285714285714285715) (Tr.node
    (-316055625790139064475347661) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-325520833333333333333333333) branch5813 .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-158730158730158730158730158`. -/
def branch6450 : Tr ℤ :=
  (Tr.node (-158730158730158730158730158) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6451 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (416666666666666666666666667)
    (Tr.node (-267379679144385026737967914) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) (Tr.node (0) branch5066 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-453720508166969147005444646) branch6450 .nil) (Tr.node (0) branch4471 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6452 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1651664508918456762450047374) (Tr.node (1742397683422119512345076258)
    (Tr.node (-909785210380448475686570927) branch6442 branch6047) (Tr.node (0) branch6248
    branch6444)) (Tr.node (0) (Tr.node (1405423280423280423280423283) branch6249 branch6250)
    (Tr.node (0) branch6252 branch6446))) (Tr.node (0) (Tr.node (2157882765615035093284797243)
    (Tr.node (1372801372801372801372801376) branch6447 branch6448) (Tr.node (0) branch6255
    branch6449)) (Tr.node (0) (Tr.node (1735975137496519075466443891) branch6257 branch6451)
    (Tr.node (0) branch6258 branch5848))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-113019891500904159132007233`. -/
def branch6453 : Tr ℤ :=
  (Tr.node (-113019891500904159132007233) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-762195121951219512195121954`. -/
def branch6454 : Tr ℤ :=
  (Tr.node (-762195121951219512195121954) (Tr.node (540123456790123456790123457) (Tr.node
    (-369822485207100591715976331) .nil (Tr.node (0) branch6453 .nil)) (Tr.node (0) .nil (Tr.node
    (0) branch5269 .nil))) (Tr.node (0) (Tr.node (-408496732026143790849673202) (Tr.node
    (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5392 .nil)) (Tr.node (0) (Tr.node
    (-393700787401574803149606299) .nil .nil) (Tr.node (0) branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6455 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (-183823529411764705882352941) .nil .nil) (Tr.node (0) branch6058 .nil)) (Tr.node (0)
    (Tr.node (-270562770562770562770562770) .nil .nil) (Tr.node (0) branch4501 .nil))) (Tr.node
    (0) (Tr.node (-462962962962962962962962963) (Tr.node (-302297460701330108827085852) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (328083989501312335958005249) .nil .nil) (Tr.node (0)
    branch4682 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6456 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-739247311827956989247311829) (Tr.node (434027777777777777777777778)
    (Tr.node (-270855904658721560130010834) .nil .nil) (Tr.node (0) branch6060 .nil)) (Tr.node
    (0) (Tr.node (-244140625000000000000000000) .nil .nil) (Tr.node (0) branch4528 .nil)))
    (Tr.node (0) (Tr.node (-496031746031746031746031746) .nil (Tr.node (0) branch5461 .nil))
    (Tr.node (0) (Tr.node (385802469135802469135802469) branch5265 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1018931878306878306878306879`. -/
def branch6457 : Tr ℤ :=
  (Tr.node (1018931878306878306878306879) (Tr.node (-564449917898193760262725781) (Tr.node
    (339673913043478260869565217) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) .nil .nil) (Tr.node (0) branch5275
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) .nil .nil) (Tr.node
    (0) branch5660 .nil)) (Tr.node (0) (Tr.node (-425894378194207836456558773) .nil .nil)
    (Tr.node (0) branch4686 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6458 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-474683544303797468354430380)
    .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) (Tr.node (0)
    branch4882 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031747) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5464 .nil)) (Tr.node (0)
    (Tr.node (-330687830687830687830687830) branch5157 .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6459 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (411184210526315789473684211)
    (Tr.node (230627306273062730627306273) .nil .nil) (Tr.node (0) branch6065 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5076 .nil))) (Tr.node (0) (Tr.node (508130081300813008130081300) .nil
    (Tr.node (0) branch5663 .nil)) (Tr.node (0) (Tr.node (-444049733570159857904085257) .nil
    .nil) (Tr.node (0) branch4482 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-721935360489577357047236567`. -/
def branch6460 : Tr ℤ :=
  (Tr.node (-721935360489577357047236567) (Tr.node (627955082742316784869976360) (Tr.node
    (-401498929336188436830835118) .nil (Tr.node (0) branch5244 .nil)) (Tr.node (0) .nil (Tr.node
    (0) branch5278 .nil))) (Tr.node (0) (Tr.node (459558823529411764705882353) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node
    (-288018433179723502304147465) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `155086848635235732009925558`. -/
def branch6461 : Tr ℤ :=
  (Tr.node (155086848635235732009925558) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6462 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-813802083333333333333333334) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) .nil .nil) (Tr.node (0) branch4796 .nil)) (Tr.node (0)
    (Tr.node (-370370370370370370370370370) .nil .nil) (Tr.node (0) branch4817 .nil))) (Tr.node
    (0) (Tr.node (-501145475372279495990836198) .nil (Tr.node (0) branch5469 .nil)) (Tr.node (0)
    (Tr.node (0) branch6461 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1128747795414462081128747799`. -/
def branch6463 : Tr ℤ :=
  (Tr.node (1128747795414462081128747799) (Tr.node (545634920634920634920634922) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 .nil)) (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-580495356037151702786377709) .nil (Tr.node (0) branch5667 .nil))
    (Tr.node (0) (Tr.node (359195402298850574712643678) .nil .nil) (Tr.node (0) branch4691
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6464 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-715648854961832061068702291) (Tr.node (-372023809523809523809523810)
    (Tr.node (231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) .nil .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-324254215304798962386511024) .nil .nil) (Tr.node (0) branch5471
    .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch5930 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6465 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2219258498675807416680306772) (Tr.node (-1409997121498096156965552681)
    (Tr.node (1230089836860670194003527340) branch6454 branch6455) (Tr.node (0) branch6261
    branch6456)) (Tr.node (0) (Tr.node (0) branch6262 branch6064) (Tr.node (0) branch6457
    branch6458))) (Tr.node (0) (Tr.node (0) (Tr.node (1215691137566137566137566140) branch6264
    branch6459) (Tr.node (0) branch6460 branch6067)) (Tr.node (0) (Tr.node
    (-1081098308541917564473955454) branch6068 branch6462) (Tr.node (0) branch6463 branch6464))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-163078930202217873450750163`. -/
def branch6466 : Tr ℤ :=
  (Tr.node (-163078930202217873450750163) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-750000000000000000000000001`. -/
def branch6467 : Tr ℤ :=
  (Tr.node (-750000000000000000000000001) (Tr.node (616370808678500986193293885) (Tr.node
    (-274122807017543859649122807) (Tr.node (183553597650513950073421439) .nil .nil) (Tr.node (0)
    branch6466 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node
    (0) branch5474 .nil))) (Tr.node (0) (Tr.node (-492125984251968503937007874) (Tr.node
    (-279955207166853303471444568) .nil .nil) (Tr.node (0) branch5859 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4891 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1088514109347442680776014110`. -/
def branch6468 : Tr ℤ :=
  (Tr.node (1088514109347442680776014110) (Tr.node (-518476621417797888386123681) (Tr.node
    (-393081761006289308176100629) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) .nil .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) (Tr.node (0) branch4696
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6469 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737847222222222222222222222) (Tr.node (418526785714285714285714286)
    .nil (Tr.node (0) branch6075 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5081 .nil)))
    (Tr.node (0) (Tr.node (476579520697167755991285404) (Tr.node (-313676286072772898368883312)
    .nil .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node
    (-300480769230769230769230769) branch5449 .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `86805555555555555555555555`. -/
def branch6470 : Tr ℤ :=
  (Tr.node (86805555555555555555555555) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6471 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-664893617021276595744680853) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5865 .nil)) (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) (Tr.node (0) branch4895 .nil))) (Tr.node (0)
    (Tr.node (0) .nil (Tr.node (0) branch5482 .nil)) (Tr.node (0) (Tr.node
    (-357142857142857142857142857) branch6470 .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6472 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-462962962962962962962962963)
    (Tr.node (257731958762886597938144329) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch4897 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-469043151969981238273921200) branch6174 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-162232316677482154445165476`. -/
def branch6473 : Tr ℤ :=
  (Tr.node (-162232316677482154445165476) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6474 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (400641025641025641025641026) (Tr.node
    (207986688851913477537437603) .nil .nil) (Tr.node (0) branch5872 .nil)) (Tr.node (0) (Tr.node
    (-387596899224806201550387596) .nil .nil) (Tr.node (0) branch4900 .nil))) (Tr.node (0)
    (Tr.node (486111111111111111111111112) (Tr.node (295508274231678486997635933) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) branch6473 .nil) (Tr.node (0)
    branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2907202074539808056291262001`. -/
def branch6475 : Tr ℤ :=
  (Tr.node (-2907202074539808056291262001) (Tr.node (2766689555857684908965862783) (Tr.node
    (1886973149765547426366139819) (Tr.node (0) branch6467 branch5671) (Tr.node (0) branch6468
    branch6469)) (Tr.node (0) (Tr.node (-1146384479717813051146384483) branch6268 branch6269)
    (Tr.node (0) branch6271 branch6471))) (Tr.node (0) (Tr.node (-1186870643013668984668589947)
    (Tr.node (-924210092842168313866427078) branch6272 branch6080) (Tr.node (0) branch6274
    branch6472)) (Tr.node (0) (Tr.node (0) branch6275 branch6084) (Tr.node (0) branch6276
    branch6474))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `136165577342047930283224400`. -/
def branch6476 : Tr ℤ :=
  (Tr.node (136165577342047930283224400) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-883556547619047619047619049`. -/
def branch6477 : Tr ℤ :=
  (Tr.node (-883556547619047619047619049) (Tr.node (625000000000000000000000000) (Tr.node
    (370919881305637982195845697) .nil (Tr.node (0) branch6476 .nil)) (Tr.node (0) (Tr.node
    (308641975308641975308641975) .nil .nil) (Tr.node (0) branch5295 .nil))) (Tr.node (0)
    (Tr.node (452898550724637681159420290) .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0)
    (Tr.node (-394944707740916271721958925) .nil .nil) (Tr.node (0) branch4829 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `120076849183477425552353506`. -/
def branch6478 : Tr ℤ :=
  (Tr.node (120076849183477425552353506) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6479 : Tr ℤ :=
  (Tr.node (0) (Tr.node (682043650793650793650793652) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch6070 .nil)) (Tr.node (0)
    (Tr.node (-375939849624060150375939849) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-518979833926453143534994070) (Tr.node (-205592105263157894736842105) .nil .nil) (Tr.node
    (0) branch5223 .nil)) (Tr.node (0) (Tr.node (438596491228070175438596491) branch6478 .nil)
    (Tr.node (0) branch4501 .nil))))

end TernaryGoldbach.MinorArcs.SmallG2

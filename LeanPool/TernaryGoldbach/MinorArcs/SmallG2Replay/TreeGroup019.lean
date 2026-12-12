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
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup011
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup012
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup013
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup014
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup015
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup016
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup017
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup018
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10260 : Tr ℤ :=
  (Tr.node (0) (Tr.node (575641779345483049186752893) (Tr.node (-362769485903814262023217248)
    (Tr.node (-210437710437710437710437710) branch6383 .nil) (Tr.node (0) branch6040 branch9120))
    (Tr.node (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859
    .nil))) (Tr.node (0) (Tr.node (-492680180180180180180180181) (Tr.node
    (208333333333333333333333333) branch7426 .nil) (Tr.node (0) branch5278 branch8991)) (Tr.node
    (0) (Tr.node (326655052264808362369337979) branch6046 .nil) (Tr.node (0) .nil branch8401))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `755759479717813051146384481`. -/
def branch10261 : Tr ℤ :=
  (Tr.node (755759479717813051146384481) (Tr.node (-532670454545454545454545454) (Tr.node
    (289351851851851851851851853) (Tr.node (0) branch8204 .nil) (Tr.node (0) branch6243 .nil))
    (Tr.node (0) (Tr.node (234962406015037593984962406) .nil .nil) (Tr.node (0) branch5254
    branch9264))) (Tr.node (0) (Tr.node (366784037558685446009389672) (Tr.node
    (-288683602771362586605080831) branch6159 .nil) (Tr.node (0) branch5436 branch9869)) (Tr.node
    (0) (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4666 branch8818))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-681944760892129313181944764`. -/
def branch10262 : Tr ℤ :=
  (Tr.node (-681944760892129313181944764) (Tr.node (0) (Tr.node (282622739018087855297157623)
    (Tr.node (-259875259875259875259875259) .nil .nil) (Tr.node (0) .nil branch9681)) (Tr.node
    (0) (Tr.node (265392781316348195329087048) branch6046 .nil) (Tr.node (0) branch5055 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7622 .nil) (Tr.node
    (0) branch5642 branch9659)) (Tr.node (0) (Tr.node (-324394463667820069204152249) branch6597
    .nil) (Tr.node (0) branch4668 branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10263 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2420615552516498062595262551) (Tr.node (-1029431186401789795948817798)
    (Tr.node (-1242829740465431254904939120) branch10058 branch10258) (Tr.node (0) branch9863
    branch10059)) (Tr.node (0) (Tr.node (-807220371756712608842934659) branch10060 branch10061)
    (Tr.node (0) branch10062 branch10064))) (Tr.node (0) (Tr.node (-1080201922831944840256050869)
    (Tr.node (-652602149312675628465102152) branch10259 branch10065) (Tr.node (0) branch9868
    branch10260)) (Tr.node (0) (Tr.node (0) branch10261 branch10067) (Tr.node (0) branch10262
    branch10069))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10264 : Tr ℤ :=
  (Tr.node (0) (Tr.node (487012987012987012987012988) (Tr.node (-326249067859806114839671887)
    (Tr.node (-198412698412698412698412698) branch6888 .nil) (Tr.node (0) branch6046 branch9874))
    (Tr.node (0) (Tr.node (266524520255863539445628997) branch7238 .nil) (Tr.node (0) branch5025
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-225631768953068592057761733) branch7625 .nil)
    (Tr.node (0) branch5223 branch9662)) (Tr.node (0) (Tr.node (0) branch4759 .nil) (Tr.node (0)
    .nil branch8624))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10265 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-62940584088620342396777442) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10266 : Tr ℤ :=
  (Tr.node (0) (Tr.node (591422466422466422466422467) (Tr.node (-338360402165506573859242073)
    (Tr.node (0) branch8025 .nil) (Tr.node (0) .nil branch10265)) (Tr.node (0) (Tr.node
    (262605042016806722689075630) branch7053 .nil) (Tr.node (0) branch4977 branch9051))) (Tr.node
    (0) (Tr.node (419061302681992337164750958) (Tr.node (-230061349693251533742331288) branch6900
    .nil) (Tr.node (0) branch5646 branch9667)) (Tr.node (0) (Tr.node
    (-277777777777777777777777777) branch6273 .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-726581712497205454951933828`. -/
def branch10267 : Tr ℤ :=
  (Tr.node (-726581712497205454951933828) (Tr.node (-610853909465020576131687243) (Tr.node
    (300068587105624142661179699) (Tr.node (193798449612403100775193798) branch8216 .nil) .nil)
    (Tr.node (0) (Tr.node (-263713080168776371308016878) .nil .nil) (Tr.node (0) branch5068
    branch8735))) (Tr.node (0) (Tr.node (-350407747196738022426095821) (Tr.node
    (-224014336917562724014336917) branch7637 .nil) (Tr.node (0) branch5653 branch8498)) (Tr.node
    (0) (Tr.node (0) branch6642 .nil) (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10268 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1286966504164877682199623473) (Tr.node (1327444202837144394072768145)
    (Tr.node (-785279998939146808820994286) branch10072 branch10264) (Tr.node (0) branch10073
    branch10075)) (Tr.node (0) (Tr.node (1065080865275797049676191981) branch10076 branch10266)
    (Tr.node (0) branch9669 branch10079))) (Tr.node (0) (Tr.node (1469013072229472860183548537)
    (Tr.node (978873717360559465822623722) branch9875 branch9876) (Tr.node (0) branch9878
    branch9674)) (Tr.node (0) (Tr.node (1255269624868963437158117411) branch10080 branch10082)
    (Tr.node (0) branch10267 branch10083))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10269 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-253182870370370370370370371) (Tr.node
    (-183823529411764705882352941) branch8219 .nil) (Tr.node (0) branch6058 .nil)) (Tr.node (0)
    (Tr.node (-202922077922077922077922078) branch7061 .nil) (Tr.node (0) branch4501
    branch9280))) (Tr.node (0) (Tr.node (-363756613756613756613756614) (Tr.node
    (-226723095525997581620314389) branch7642 .nil) (Tr.node (0) .nil branch9681)) (Tr.node (0)
    (Tr.node (328083989501312335958005249) branch6646 .nil) (Tr.node (0) branch4682 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10270 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-100684655658477648006443817) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10271 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (319809941520467836257309942)
    (Tr.node (230627306273062730627306273) branch8042 .nil) (Tr.node (0) branch6065 branch10270))
    (Tr.node (0) .nil (Tr.node (0) branch5076 branch9288))) (Tr.node (0) (Tr.node
    (431910569105691056910569105) .nil (Tr.node (0) branch5663 branch9686)) (Tr.node (0) (Tr.node
    (-333037300177619893428063943) branch5422 .nil) (Tr.node (0) branch4482 branch8640))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10272 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-492657380412482453298779832) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) branch7586 .nil) (Tr.node (0) branch5642 branch10094))
    (Tr.node (0) (Tr.node (-217013888888888888888888889) branch6049 .nil) (Tr.node (0) branch4885
    branch9069))) (Tr.node (0) (Tr.node (461497890295358649789029536) (Tr.node
    (238095238095238095238095238) branch7448 .nil) (Tr.node (0) branch4955 branch8900)) (Tr.node
    (0) (Tr.node (322164948453608247422680413) .nil .nil) (Tr.node (0) branch4485 branch8430))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `738053902116402116402116405`. -/
def branch10273 : Tr ℤ :=
  (Tr.node (738053902116402116402116405) (Tr.node (-412995594713656387665198239) (Tr.node
    (-301932367149758454106280194) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) branch6610 .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-335385101010101010101010101) (Tr.node
    (-288350634371395617070357554) branch7857 .nil) (Tr.node (0) branch5856 branch9502)) (Tr.node
    (0) (Tr.node (267857142857142857142857143) branch6425 .nil) (Tr.node (0) .nil branch8847))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `934120602432005940777870607`. -/
def branch10274 : Tr ℤ :=
  (Tr.node (934120602432005940777870607) (Tr.node (446428571428571428571428573) (Tr.node
    (346068660022148394241417497) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 branch9355)) (Tr.node (0) (Tr.node (242248062015503875968992248) branch5869 .nil)
    (Tr.node (0) .nil branch9292))) (Tr.node (0) (Tr.node (-354747162022703818369453046) (Tr.node
    (0) branch7653 .nil) (Tr.node (0) branch5667 branch9691)) (Tr.node (0) (Tr.node
    (269396551724137931034482759) branch6656 .nil) (Tr.node (0) branch4691 branch8644))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10275 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-457409426875075730037562100) (Tr.node (-289351851851851851851851853)
    (Tr.node (231481481481481481481481481) branch7859 .nil) (Tr.node (0) .nil branch10098))
    (Tr.node (0) (Tr.node (291375291375291375291375291) branch5449 .nil) (Tr.node (0) branch4609
    branch9073))) (Tr.node (0) (Tr.node (0) (Tr.node (-243190661478599221789883268) branch7451
    .nil) (Tr.node (0) branch5471 branch9479)) (Tr.node (0) (Tr.node
    (347222222222222222222222222) branch5930 .nil) (Tr.node (0) .nil branch8435))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10276 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1472917723319465999414276999) (Tr.node (-1008625848936165432128088086)
    (Tr.node (966137856214610600575512860) branch10085 branch10269) (Tr.node (0) branch10086
    branch10087)) (Tr.node (0) (Tr.node (0) branch10088 branch10090) (Tr.node (0) branch10091
    branch10093))) (Tr.node (0) (Tr.node (0) (Tr.node (986543457760563023720918461) branch9287
    branch10271) (Tr.node (0) branch9889 branch10272)) (Tr.node (0) (Tr.node
    (-808647482333297915897679065) branch10273 branch10096) (Tr.node (0) branch10274
    branch10275))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10277 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-100928542591844973758578926) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10278 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-438687035507844756399669697) (Tr.node (0) (Tr.node
    (257201646090534979423868312) branch6524 .nil) (Tr.node (0) branch5477 branch10277)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) branch7077 .nil) (Tr.node (0) branch5084 .nil)))
    (Tr.node (0) (Tr.node (440505804311774461028192372) (Tr.node (-230627306273062730627306273)
    branch7426 .nil) (Tr.node (0) branch5479 branch8739)) (Tr.node (0) (Tr.node
    (315656565656565656565656565) branch6663 .nil) (Tr.node (0) .nil branch8650))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10279 : Tr ℤ :=
  (Tr.node (0) (Tr.node (75437537718768859384429692) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10280 : Tr ℤ :=
  (Tr.node (0) (Tr.node (571871310507674144037780403) (Tr.node (-333714721586575133485888635)
    (Tr.node (144675925925925925925925925) branch7776 .nil) (Tr.node (0) branch6079 branch10279))
    (Tr.node (0) (Tr.node (254065040650406504065040650) .nil .nil) (Tr.node (0) branch4730
    branch9300))) (Tr.node (0) (Tr.node (-372023809523809523809523811) (Tr.node (0) branch6932
    .nil) (Tr.node (0) branch5672 branch9698)) (Tr.node (0) (Tr.node (0) branch5436 .nil)
    (Tr.node (0) branch4701 branch8655))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `671192956349206349206349209`. -/
def branch10281 : Tr ℤ :=
  (Tr.node (671192956349206349206349209) (Tr.node (-588037634408602150537634408) (Tr.node
    (262290167865707434052757795) (Tr.node (0) branch6396 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-253036437246963562753036437) branch7265 .nil) (Tr.node (0) branch5292
    branch9490))) (Tr.node (0) (Tr.node (-320961718020541549953314661) (Tr.node (0) branch6614
    .nil) (Tr.node (0) branch5869 branch9902)) (Tr.node (0) (Tr.node
    (-284090909090909090909090909) branch6878 .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1997859066527137613347503787`. -/
def branch10282 : Tr ℤ :=
  (Tr.node (-1997859066527137613347503787) (Tr.node (1988887426331465042404630470) (Tr.node
    (1356472601722700205783308866) (Tr.node (0) branch10101 branch10102) (Tr.node (0) branch10103
    branch10105)) (Tr.node (0) (Tr.node (-776553828454413249734887165) branch9896 branch10278)
    (Tr.node (0) branch9897 branch10107))) (Tr.node (0) (Tr.node (-1043853617330747996256984236)
    (Tr.node (-615662405011958140061417127) branch10108 branch10280) (Tr.node (0) branch10109
    branch10111)) (Tr.node (0) (Tr.node (0) branch10281 branch10112) (Tr.node (0) branch9705
    branch9493))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10283 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-410231660231660231660231663) (Tr.node (315656565656565656565656566)
    (Tr.node (253036437246963562753036437) branch8240 .nil) (Tr.node (0) .nil branch9218))
    (Tr.node (0) (Tr.node (268817204301075268817204301) branch7088 .nil) (Tr.node (0) branch4813
    branch9307))) (Tr.node (0) (Tr.node (0) (Tr.node (-227272727272727272727272728) branch7666
    .nil) (Tr.node (0) branch5678 branch8498)) (Tr.node (0) (Tr.node (0) branch5380 .nil)
    (Tr.node (0) branch4584 branch8662))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `702908478206097253716301337`. -/
def branch10284 : Tr ℤ :=
  (Tr.node (702908478206097253716301337) (Tr.node (0) (Tr.node (-293427230046948356807511738)
    (Tr.node (-154320987654320987654320987) branch6512 .nil) (Tr.node (0) branch5265 .nil))
    (Tr.node (0) (Tr.node (-249003984063745019920318725) branch6888 .nil) (Tr.node (0) branch5302
    branch9502))) (Tr.node (0) (Tr.node (0) (Tr.node (262605042016806722689075630) branch7879
    .nil) (Tr.node (0) .nil branch9912)) (Tr.node (0) (Tr.node (0) branch6367 .nil) (Tr.node (0)
    branch4909 branch8869))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10285 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-100765820233776702942361950) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10286 : Tr ℤ :=
  (Tr.node (0) (Tr.node (525210084033613445378151262) (Tr.node (360438292964244521337946944)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 branch10285))
    (Tr.node (0) (Tr.node (-208333333333333333333333333) branch5436 .nil) (Tr.node (0) branch5098
    branch9097))) (Tr.node (0) (Tr.node (353652263374485596707818931) (Tr.node (0) branch7568
    .nil) (Tr.node (0) branch5682 branch9712)) (Tr.node (0) (Tr.node
    (-334224598930481283422459893) branch6679 .nil) (Tr.node (0) branch4505 branch8668))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10287 : Tr ℤ :=
  (Tr.node (0) (Tr.node (75075075075075075075075075) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `918637740183792815371762741`. -/
def branch10288 : Tr ℤ :=
  (Tr.node (918637740183792815371762741) (Tr.node (605620155038759689922480621) (Tr.node
    (347222222222222222222222222) (Tr.node (0) branch7986 .nil) (Tr.node (0) branch6094
    branch10287)) (Tr.node (0) (Tr.node (-265957446808510638297872340) branch7277 .nil) (Tr.node
    (0) branch4808 branch9315))) (Tr.node (0) (Tr.node (-356957424714434060228452754) (Tr.node
    (-225090036014405762304921969) branch7679 .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (324675324675324675324675324) branch6683 .nil) (Tr.node (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10289 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2465507683636566929521330469) (Tr.node (0) (Tr.node
    (-663832294718721311519095455) branch9905 branch10283) (Tr.node (0) branch9908 branch10116))
    (Tr.node (0) (Tr.node (-728560915835751232662077836) branch9909 branch10117) (Tr.node (0)
    branch9911 branch10119))) (Tr.node (0) (Tr.node (-1303546104155227804166317823) (Tr.node
    (-1446949975497907828734896408) branch10284 branch10286) (Tr.node (0) branch9915
    branch10121)) (Tr.node (0) (Tr.node (-755281318281425717516375424) branch10122 branch10124)
    (Tr.node (0) branch10288 branch10126))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `733208406819517930629041742`. -/
def branch10290 : Tr ℤ :=
  (Tr.node (733208406819517930629041742) (Tr.node (-491898148148148148148148149) (Tr.node
    (256748826291079812206572770) (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4955 .nil)) (Tr.node (0) (Tr.node (207641196013289036544850498) .nil .nil) (Tr.node (0)
    branch5312 branch9512))) (Tr.node (0) (Tr.node (365497076023391812865497076) (Tr.node
    (-284252416145537237066515065) branch6859 .nil) (Tr.node (0) branch5891 branch9923)) (Tr.node
    (0) (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4609 branch8881))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10291 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-432437932437932437932437933) (Tr.node (0) (Tr.node (0) branch8071 .nil)
    (Tr.node (0) branch6101 branch10115)) (Tr.node (0) (Tr.node (-272727272727272727272727273)
    .nil .nil) (Tr.node (0) .nil branch9106))) (Tr.node (0) (Tr.node
    (-377539813289401427786930260) (Tr.node (229779411764705882352941176) branch7685 .nil)
    (Tr.node (0) branch5691 .nil)) (Tr.node (0) (Tr.node (-335120643431635388739946380)
    branch4905 .nil) (Tr.node (0) branch4514 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10292 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-100502512562814070351758793) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10293 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-413585052549630206305955625) (Tr.node (289351851851851851851851853)
    (Tr.node (218722659667541557305336832) branch8259 .nil) (Tr.node (0) branch6104 branch10292))
    (Tr.node (0) .nil (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node
    (-434027777777777777777777778) (Tr.node (219298245614035087719298245) .nil .nil) (Tr.node (0)
    .nil branch9724)) (Tr.node (0) (Tr.node (-330396475770925110132158590) branch6098 .nil)
    (Tr.node (0) branch4724 branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2014982137999208418469033026`. -/
def branch10294 : Tr ℤ :=
  (Tr.node (-2014982137999208418469033026) (Tr.node (-1388789661546672338669638757) (Tr.node (0)
    (Tr.node (1048809813886568272533184815) branch9919 branch9719) (Tr.node (0) branch10128
    branch10129)) (Tr.node (0) (Tr.node (0) branch10290 branch10291) (Tr.node (0) branch10130
    branch10131))) (Tr.node (0) (Tr.node (1524013642160023961895814209) (Tr.node
    (1033653759217668992105082332) branch9519 branch10293) (Tr.node (0) branch9929 branch10133))
    (Tr.node (0) (Tr.node (-756227786057362038965701043) branch10134 branch10136) (Tr.node (0)
    branch9934 branch10138))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10295 : Tr ℤ :=
  (Tr.node (0) (Tr.node (83584085590103644266131728) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10296 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) branch8267 .nil) (Tr.node (0) branch6109 branch10295))
    (Tr.node (0) (Tr.node (-268048606147248034310221587) branch7108 .nil) (Tr.node (0) branch5120
    branch9326))) (Tr.node (0) (Tr.node (334062196307094266277939748) (Tr.node
    (226449275362318840579710144) branch7696 .nil) (Tr.node (0) branch5701 branch9734)) (Tr.node
    (0) (Tr.node (272925764192139737991266376) .nil .nil) (Tr.node (0) branch4730 branch8683))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10297 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-100989699050696828923449808) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10298 : Tr ℤ :=
  (Tr.node (0) (Tr.node (567920404876926616057050840) (Tr.node (-341130604288499025341130605)
    (Tr.node (0) branch8083 .nil) (Tr.node (0) .nil branch10297)) (Tr.node (0) (Tr.node
    (274122807017543859649122807) branch7112 .nil) (Tr.node (0) branch4560 branch9122))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-173611111111111111111111111) branch7699 .nil) (Tr.node (0)
    branch5508 branch9736)) (Tr.node (0) (Tr.node (-337533753375337533753375338) branch6703 .nil)
    (Tr.node (0) branch4524 branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `793368957431457431457431461`. -/
def branch10299 : Tr ℤ :=
  (Tr.node (793368957431457431457431461) (Tr.node (574448529411764705882352942) (Tr.node
    (289351851851851851851851853) (Tr.node (137061403508771929824561403) branch6512 .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-262054507337526205450733753) .nil
    .nil) (Tr.node (0) branch5327 branch9331))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-296384113811499703615886188) branch6563 .nil) (Tr.node (0) branch5705 branch8951)) (Tr.node
    (0) (Tr.node (0) branch6705 .nil) (Tr.node (0) branch4735 branch8689))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-586434068576925719782862641`. -/
def branch10300 : Tr ℤ :=
  (Tr.node (-586434068576925719782862641) (Tr.node (520833333333333333333333334) (Tr.node
    (-291958625291958625291958625) (Tr.node (205761316872427983539094650) branch8482 .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7122 .nil) (Tr.node (0) branch5329
    branch9073))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) branch7898
    .nil) (Tr.node (0) branch5910 branch9941)) (Tr.node (0) (Tr.node
    (276141384388807069219440354) branch6914 .nil) (Tr.node (0) .nil branch8896))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10301 : Tr ℤ :=
  (Tr.node (0) (Tr.node (59185606060606060606060606) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10302 : Tr ℤ :=
  (Tr.node (0) (Tr.node (576636904761904761904761906) (Tr.node (-334864140834290088021431305)
    (Tr.node (0) branch6504 .nil) (Tr.node (0) branch5499 branch10301)) (Tr.node (0) (Tr.node
    (-195312500000000000000000000) branch7116 .nil) (Tr.node (0) branch5127 branch9071)))
    (Tr.node (0) (Tr.node (-372628726287262872628726288) (Tr.node (219298245614035087719298245)
    branch7703 .nil) (Tr.node (0) .nil branch9740)) (Tr.node (0) (Tr.node
    (332446808510638297872340425) branch6707 .nil) (Tr.node (0) branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10303 : Tr ℤ :=
  (Tr.node (0) (Tr.node (92764378478664192949907235) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-666790432872304217333457102`. -/
def branch10304 : Tr ℤ :=
  (Tr.node (-666790432872304217333457102) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) branch8278 .nil) (Tr.node (0) branch6316
    branch10303)) (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0)
    branch5132 .nil))) (Tr.node (0) (Tr.node (409915123456790123456790124) (Tr.node
    (276854928017718715393133997) branch7707 .nil) (Tr.node (0) branch5116 branch9227)) (Tr.node
    (0) (Tr.node (282379518072289156626506024) .nil .nil) (Tr.node (0) .nil branch8695))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10305 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-919264469864598787907577393) (Tr.node
    (976480915831244778613199669) branch10141 branch10296) (Tr.node (0) branch10143 branch9937))
    (Tr.node (0) (Tr.node (-875170627136749338806205112) branch10144 branch10298) (Tr.node (0)
    branch10299 branch10147))) (Tr.node (0) (Tr.node (1875490308923423255743620226) (Tr.node
    (1025780239439387309061494528) branch10300 branch10302) (Tr.node (0) branch9742 branch10149))
    (Tr.node (0) (Tr.node (1299584225709299571611898926) branch9944 branch10150) (Tr.node (0)
    branch10304 branch10151))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10306 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-100260677762181672348105073) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10307 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-400490011307953260459856769) (Tr.node (301932367149758454106280194)
    (Tr.node (228102189781021897810218978) .nil .nil) (Tr.node (0) .nil branch10306)) (Tr.node
    (0) (Tr.node (192901234567901234567901234) branch6530 .nil) (Tr.node (0) branch5135
    branch9338))) (Tr.node (0) (Tr.node (0) (Tr.node (217013888888888888888888889) branch7710
    .nil) (Tr.node (0) branch5711 branch9748)) (Tr.node (0) (Tr.node
    (-326939843068875326939843069) branch6713 .nil) (Tr.node (0) branch4744 branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10308 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-100583383625025145845906256) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10309 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-321502057613168724279835391) (Tr.node
    (-263296471827277514481305950) .nil .nil) (Tr.node (0) branch5436 branch10308)) (Tr.node (0)
    (Tr.node (260416666666666666666666667) branch7130 .nil) (Tr.node (0) branch5142 branch9345)))
    (Tr.node (0) (Tr.node (-370220786214324178782983308) .nil (Tr.node (0) branch5717
    branch9375)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6718 .nil) (Tr.node
    (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10310 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-521507696734282837001870236) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) branch8101 .nil) (Tr.node (0) branch5436 branch8416))
    (Tr.node (0) (Tr.node (0) branch7132 .nil) (Tr.node (0) branch4817 branch9145))) (Tr.node (0)
    (Tr.node (-409915123456790123456790124) (Tr.node (-232774674115456238361266294) .nil .nil)
    (Tr.node (0) branch4724 branch9757)) (Tr.node (0) (Tr.node (0) branch5265 .nil) (Tr.node (0)
    branch4545 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3122600339529920869412064114`. -/
def branch10311 : Tr ℤ :=
  (Tr.node (3122600339529920869412064114) (Tr.node (-1386250819599358351494214754) (Tr.node (0)
    (Tr.node (0) branch10153 branch10307) (Tr.node (0) branch10155 branch10156)) (Tr.node (0)
    (Tr.node (-768020269899969148089448846) branch10157 branch10158) (Tr.node (0) branch9948
    branch10160))) (Tr.node (0) (Tr.node (1569865521690327022759939342) (Tr.node
    (1006064653953908339873252159) branch9951 branch10309) (Tr.node (0) branch10161 branch10163))
    (Tr.node (0) (Tr.node (-777885798325892869652648609) branch10164 branch10310) (Tr.node (0)
    branch9954 branch10167))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10312 : Tr ℤ :=
  (Tr.node (0) (Tr.node (75301204819277108433734939) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10313 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-558035714285714285714285716) (Tr.node (353107344632768361581920904)
    (Tr.node (-186011904761904761904761904) branch5120 .nil) (Tr.node (0) branch6134
    branch10312)) (Tr.node (0) (Tr.node (-268817204301075268817204301) .nil .nil) (Tr.node (0)
    branch5149 branch9351))) (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node
    (-227135069654754694124772865) branch7724 .nil) (Tr.node (0) branch5725 branch9762)) (Tr.node
    (0) (Tr.node (0) branch6726 .nil) (Tr.node (0) .nil branch8707))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-587861212861212861212861215`. -/
def branch10314 : Tr ℤ :=
  (Tr.node (-587861212861212861212861215) (Tr.node (385802469135802469135802472) (Tr.node (0)
    (Tr.node (241545893719806763285024154) branch8300 .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch7323 .nil) (Tr.node (0) branch4959 branch9360))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-288850375505488157134604274) branch7925 .nil) (Tr.node (0)
    branch5938 branch9964)) (Tr.node (0) (Tr.node (-307629204265791632485643970) branch6174 .nil)
    (Tr.node (0) branch4764 branch8928))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10315 : Tr ℤ :=
  (Tr.node (0) (Tr.node (87535014005602240896358543) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10316 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-484496124031007751937984498) (Tr.node (347222222222222222222222222)
    (Tr.node (216450216450216450216450216) branch8303 .nil) (Tr.node (0) branch4938 branch10315))
    (Tr.node (0) (Tr.node (-209263392857142857142857143) branch7326 .nil) (Tr.node (0) .nil
    branch8720))) (Tr.node (0) (Tr.node (403746770025839793281653747) (Tr.node
    (-204248366013071895424836601) branch5760 .nil) (Tr.node (0) branch5736 .nil)) (Tr.node (0)
    (Tr.node (-324675324675324675324675324) branch6738 .nil) (Tr.node (0) branch4766
    branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10317 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1556839991377945726566016818) (Tr.node (-1049616111625354301751735790)
    (Tr.node (-658059839982036778375451148) branch10170 branch10313) (Tr.node (0) branch9957
    branch10172)) (Tr.node (0) (Tr.node (-1607273501690533854276544341) branch10173 branch10174)
    (Tr.node (0) branch9961 branch9766))) (Tr.node (0) (Tr.node (1843717789732247027954120128)
    (Tr.node (-659194090214823867136466823) branch9962 branch10175) (Tr.node (0) branch9963
    branch10177)) (Tr.node (0) (Tr.node (1313211254248842883617676391) branch10314 branch10179)
    (Tr.node (0) branch10316 branch10181))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10318 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-398387701537307836520434948) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) (Tr.node (0) branch6147 branch9853))
    (Tr.node (0) (Tr.node (0) branch7329 .nil) (Tr.node (0) branch5157 branch9364))) (Tr.node (0)
    (Tr.node (337009803921568627450980393) (Tr.node (0) branch7736 .nil) (Tr.node (0) branch4878
    branch9773)) (Tr.node (0) (Tr.node (-326370757180156657963446475) branch6741 .nil) (Tr.node
    (0) branch4642 branch8718))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10319 : Tr ℤ :=
  (Tr.node (0) (Tr.node (401549508692365835222978083) (Tr.node (-338753387533875338753387534)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 branch9759))
    (Tr.node (0) (Tr.node (0) branch7147 .nil) (Tr.node (0) branch5162 branch9163))) (Tr.node (0)
    (Tr.node (-395275297619047619047619048) (Tr.node (-230202578268876611418047882) .nil .nil)
    (Tr.node (0) branch5741 branch8498)) (Tr.node (0) (Tr.node (-260416666666666666666666667)
    branch6744 .nil) (Tr.node (0) branch4566 branch8722))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `670958092833092833092833094`. -/
def branch10320 : Tr ℤ :=
  (Tr.node (670958092833092833092833094) (Tr.node (526094276094276094276094276) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) branch4905 .nil) (Tr.node (0) branch6542 .nil))
    (Tr.node (0) (Tr.node (0) branch7534 .nil) (Tr.node (0) branch5364 branch8393))) (Tr.node (0)
    (Tr.node (416666666666666666666666667) (Tr.node (234741784037558685446009389) .nil .nil)
    (Tr.node (0) branch5095 branch9974)) (Tr.node (0) (Tr.node (-297383029341792228390166534)
    branch6953 .nil) (Tr.node (0) branch4968 branch8938))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10321 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1953647226963146393333856559) (Tr.node (0) (Tr.node
    (1000843502605720650833432791) branch10184 branch10318) (Tr.node (0) branch10186 branch9970))
    (Tr.node (0) (Tr.node (1124444106900247251124444109) branch10187 branch10319) (Tr.node (0)
    branch10189 branch10190))) (Tr.node (0) (Tr.node (-908589933308939473940845179) (Tr.node
    (998126679150527834738361057) branch10320 branch10191) (Tr.node (0) branch9977 branch10193))
    (Tr.node (0) (Tr.node (0) branch9783 branch10194) (Tr.node (0) branch10195 branch10197))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10322 : Tr ℤ :=
  (Tr.node (0) (Tr.node (87780898876404494382022471) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10323 : Tr ℤ :=
  (Tr.node (0) (Tr.node (522486772486772486772486775) (Tr.node (313620071684587813620071685)
    (Tr.node (239463601532567049808429118) branch8315 .nil) (Tr.node (0) branch5891 branch10322))
    (Tr.node (0) .nil (Tr.node (0) branch5167 .nil))) (Tr.node (0) (Tr.node
    (421626984126984126984126985) (Tr.node (188821752265861027190332326) branch7749 .nil)
    (Tr.node (0) branch5752 branch9221)) (Tr.node (0) (Tr.node (-328659070990359333917616126)
    branch5695 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-591555763498994940042974979`. -/
def branch10324 : Tr ℤ :=
  (Tr.node (-591555763498994940042974979) (Tr.node (-491898148148148148148148149) (Tr.node
    (-292544299565362754931461051) (Tr.node (0) branch7544 .nil) (Tr.node (0) branch6356 .nil))
    (Tr.node (0) (Tr.node (217013888888888888888888889) branch7547 .nil) (Tr.node (0) branch5375
    branch9578))) (Tr.node (0) (Tr.node (-393612235717498875393612236) (Tr.node
    (-283286118980169971671388101) .nil .nil) (Tr.node (0) .nil branch8973)) (Tr.node (0)
    (Tr.node (-248015873015873015873015873) branch5436 .nil) (Tr.node (0) branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10325 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-100704934541792547834843907) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10326 : Tr ℤ :=
  (Tr.node (0) (Tr.node (395275297619047619047619050) (Tr.node (0) (Tr.node
    (219876868953386103781882145) branch7676 .nil) (Tr.node (0) branch5642 branch10325)) (Tr.node
    (0) (Tr.node (248015873015873015873015873) branch7158 .nil) (Tr.node (0) branch5175
    branch9381))) (Tr.node (0) (Tr.node (0) (Tr.node (228937728937728937728937728) branch7757
    .nil) (Tr.node (0) branch5195 branch9793)) (Tr.node (0) (Tr.node
    (307881773399014778325123153) .nil .nil) (Tr.node (0) branch4586 branch8735))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `769600769600769600769600772`. -/
def branch10327 : Tr ℤ :=
  (Tr.node (769600769600769600769600772) (Tr.node (496031746031746031746031747) (Tr.node
    (323498964803312629399585921) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-253893026404874746106973595) branch5760 .nil) (Tr.node (0) branch5380
    branch9385))) (Tr.node (0) (Tr.node (297619047619047619047619048) (Tr.node (0) branch7949
    .nil) (Tr.node (0) branch5964 branch9985)) (Tr.node (0) (Tr.node
    (-307125307125307125307125307) branch6970 .nil) (Tr.node (0) .nil branch8957))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10328 : Tr ℤ :=
  (Tr.node (0) (Tr.node (75030012004801920768307322) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `877160751673422238724382978`. -/
def branch10329 : Tr ℤ :=
  (Tr.node (877160751673422238724382978) (Tr.node (-616776315789473684210526317) (Tr.node
    (-323714391416944136145024047) (Tr.node (194704049844236760124610591) branch7676 .nil)
    (Tr.node (0) branch6170 branch10328)) (Tr.node (0) .nil (Tr.node (0) branch4703 branch9387)))
    (Tr.node (0) (Tr.node (-355297157622739018087855298) (Tr.node (289351851851851851851851851)
    branch7762 .nil) (Tr.node (0) branch5760 branch9040)) (Tr.node (0) (Tr.node (0) branch6159
    .nil) (Tr.node (0) .nil branch8739))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10330 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1415821734153862848873598550) (Tr.node (-2139626276688850551162878481)
    (Tr.node (-743936050953594813243936054) branch10200 branch10323) (Tr.node (0) branch9981
    branch10202)) (Tr.node (0) (Tr.node (0) branch10203 branch10205) (Tr.node (0) branch9575
    branch10207))) (Tr.node (0) (Tr.node (-1240383743553729714577754984) (Tr.node
    (988651790461000987316776797) branch10324 branch10326) (Tr.node (0) branch9984 branch9796))
    (Tr.node (0) (Tr.node (-820367011062766001635326589) branch10327 branch10209) (Tr.node (0)
    branch10329 branch10211))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10331 : Tr ℤ :=
  (Tr.node (0) (Tr.node (75210589651022864019253910) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10332 : Tr ℤ :=
  (Tr.node (0) (Tr.node (549178004535147392290249435) (Tr.node (-328083989501312335958005250)
    .nil (Tr.node (0) branch6174 branch10331)) (Tr.node (0) (Tr.node
    (-267665952890792291220556745) .nil .nil) (Tr.node (0) branch5182 branch9390))) (Tr.node (0)
    (Tr.node (-361689814814814814814814816) (Tr.node (-226312613156306578153289076) branch4759
    .nil) (Tr.node (0) branch5764 .nil)) (Tr.node (0) (Tr.node (-284090909090909090909090909)
    branch6765 .nil) (Tr.node (0) branch4789 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-528262380220905566527686346`. -/
def branch10333 : Tr ℤ :=
  (Tr.node (-528262380220905566527686346) (Tr.node (0) (Tr.node (270061728395061728395061729)
    (Tr.node (-171703296703296703296703296) branch8553 .nil) (Tr.node (0) branch6364 .nil))
    (Tr.node (0) (Tr.node (241312741312741312741312741) branch6504 .nil) (Tr.node (0) .nil
    branch9586))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (237416904083570750237416904) branch7958 .nil) (Tr.node (0) .nil branch9990)) (Tr.node (0)
    (Tr.node (301932367149758454106280193) branch6978 .nil) (Tr.node (0) branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10334 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (364219114219114219114219115)
    (Tr.node (-265816055289739500265816055) .nil .nil) (Tr.node (0) branch6178 branch9664))
    (Tr.node (0) (Tr.node (-217013888888888888888888889) branch7169 .nil) (Tr.node (0) branch5120
    branch8629))) (Tr.node (0) (Tr.node (-381308929561841375485302276) (Tr.node (0) branch7768
    .nil) (Tr.node (0) branch5577 branch9227)) (Tr.node (0) .nil (Tr.node (0) branch4599
    branch8746))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10335 : Tr ℤ :=
  (Tr.node (0) (Tr.node (95419847328244274809160305) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10336 : Tr ℤ :=
  (Tr.node (0) (Tr.node (515109890109890109890109891) (Tr.node (357142857142857142857142857)
    (Tr.node (-263574064312071692145492883) .nil .nil) (Tr.node (0) .nil branch10335)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) branch7172 .nil) (Tr.node (0) branch5190
    branch9396))) (Tr.node (0) (Tr.node (0) (Tr.node (214776632302405498281786942) branch7772
    .nil) .nil) (Tr.node (0) (Tr.node (318336162988115449915110357) branch6771 .nil) (Tr.node (0)
    branch4764 branch8750))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2453259553323176629494562446`. -/
def branch10337 : Tr ℤ :=
  (Tr.node (-2453259553323176629494562446) (Tr.node (0) (Tr.node (-906154661119697800083474150)
    (Tr.node (-719343123649343745037524945) branch10214 branch10332) (Tr.node (0) branch9989
    branch10217)) (Tr.node (0) (Tr.node (1101181905732344328835556911) branch10333 branch10334)
    (Tr.node (0) branch9993 branch10220))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1012585124427229690387585128) branch9995 branch10336) (Tr.node (0) branch10222 branch10223))
    (Tr.node (0) (Tr.node (1268828994195739648872798006) branch9997 branch9998) (Tr.node (0)
    branch9809 branch10225))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10338 : Tr ℤ :=
  (Tr.node (0) (Tr.node (474147992530345471521942112) (Tr.node (354308390022675736961451247)
    (Tr.node (242954324586977648202137998) branch7586 .nil) (Tr.node (0) branch6187 branch8973))
    (Tr.node (0) (Tr.node (224014336917562724014336917) branch7181 .nil) (Tr.node (0) .nil
    branch9402))) (Tr.node (0) (Tr.node (-366666666666666666666666667) (Tr.node
    (-197784810126582278481012658) branch7779 .nil) (Tr.node (0) branch5773 .nil)) (Tr.node (0)
    (Tr.node (-329815303430079155672823219) branch6779 .nil) (Tr.node (0) branch4801
    branch8758))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10339 : Tr ℤ :=
  (Tr.node (0) (Tr.node (75574365175332527206771463) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10340 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-625206679894179894179894181) (Tr.node (-260416666666666666666666668)
    (Tr.node (198412698412698412698412698) branch8149 .nil) (Tr.node (0) .nil branch10339))
    (Tr.node (0) (Tr.node (-272331154684095860566448802) .nil .nil) (Tr.node (0) branch5199
    branch8359))) (Tr.node (0) (Tr.node (-376299945265462506841817189) (Tr.node
    (191131498470948012232415902) branch6962 .nil) (Tr.node (0) branch5252 .nil)) (Tr.node (0)
    (Tr.node (0) branch6786 .nil) (Tr.node (0) branch4613 branch8764))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `791124706055261610817166377`. -/
def branch10341 : Tr ℤ :=
  (Tr.node (791124706055261610817166377) (Tr.node (0) (Tr.node (336021505376344086021505376)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6386 .nil)) (Tr.node
    (0) (Tr.node (250668449197860962566844920) branch7370 .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (385802469135802469135802470) (Tr.node (0) branch7789 .nil) (Tr.node
    (0) branch5779 .nil)) (Tr.node (0) (Tr.node (300480769230769230769230769) branch6788 .nil)
    (Tr.node (0) branch4808 branch8981))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10342 : Tr ℤ :=
  (Tr.node (0) (Tr.node (83416750083416750083416750) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-697803941377992785581524875`. -/
def branch10343 : Tr ℤ :=
  (Tr.node (-697803941377992785581524875) (Tr.node (-394248608534322820037105753) (Tr.node
    (296409214092140921409214092) (Tr.node (248015873015873015873015873) branch8353 .nil)
    (Tr.node (0) branch6196 branch10342)) (Tr.node (0) (Tr.node (0) branch7375 .nil) (Tr.node (0)
    branch4878 branch9409))) (Tr.node (0) (Tr.node (-420026881720430107526881720) (Tr.node
    (-225225225225225225225225225) .nil .nil) (Tr.node (0) branch5297 branch9821)) (Tr.node (0)
    (Tr.node (270562770562770562770562770) branch6791 .nil) (Tr.node (0) branch4813
    branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10344 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2668654269441813167673045472) (Tr.node (-998424681983950343246523523)
    (Tr.node (0) branch10001 branch10338) (Tr.node (0) branch10003 branch10004)) (Tr.node (0)
    (Tr.node (1219100643387481955676635928) branch10005 branch10227) (Tr.node (0) branch10008
    branch10228))) (Tr.node (0) (Tr.node (1899232597207453164451745983) (Tr.node
    (-744377931708371209185099584) branch10010 branch10340) (Tr.node (0) branch10341
    branch10231)) (Tr.node (0) (Tr.node (1331979403377211227006493166) branch10232 branch10234)
    (Tr.node (0) branch10343 branch9607))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1509278704124009808959118876`. -/
def branch10345 : Tr ℤ :=
  (Tr.node (1509278704124009808959118876) (Tr.node (-4178735904342913329577566666) (Tr.node
    (-3689444623607859221680393046) (Tr.node (3511271181651230934793165351) branch10242
    branch10252) (Tr.node (0) branch10257 branch10263)) (Tr.node (0) (Tr.node
    (-2576928403829325941883104881) branch10268 branch10276) (Tr.node (0) branch10282
    branch10289))) (Tr.node (0) (Tr.node (-3900975337503958382934994566) (Tr.node
    (-2331533925804135337892339726) branch10294 branch10305) (Tr.node (0) branch10311
    branch10317)) (Tr.node (0) (Tr.node (0) branch10321 branch10330) (Tr.node (0) branch10337
    branch10344))))

end TernaryGoldbach.MinorArcs.SmallG2

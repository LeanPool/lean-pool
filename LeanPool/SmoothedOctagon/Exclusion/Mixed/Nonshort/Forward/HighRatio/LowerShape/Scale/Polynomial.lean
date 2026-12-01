/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.UnitShape.Boundary

/-!
# The high-ratio residual and its scale slope

The rows are the actual duration coefficients of `128 S` and `-128 S_h`.
They are integer polynomials, connected by exact derivative identities.
-/

@[expose] public section
namespace SmoothedOctagon.HighRatioScale

/-- The coefficient of duration to the power 0 in `128 S`, in increasing scale degree. -/
def row0 {R : Type*} [CommRing R] (h j : R) : R :=
  (-208896 * j ^ 6 - 607424 * j ^ 5 - 132352 * j ^ 4 + 1388434 * j ^ 3 + 1069090 * j ^ 2
    - 77064 * j)
    + (-208896 * j ^ 6 - 3682944 * j ^ 5 - 7873344 * j ^ 4 - 4037328 * j ^ 3 + 3482926
      * j ^ 2 + 2358884 * j - 77064) * h ^ 1
    + (208896 * j ^ 6 + 98304 * j ^ 5 - 15379200 * j ^ 4 - 29890366 * j ^ 3 - 16850694
      * j ^ 2 + 532862 * j + 1289794) * h ^ 2
    + (208896 * j ^ 6 + 3682944 * j ^ 5 + 8461184 * j ^ 4 - 24621232 * j ^ 3 - 45995834
      * j ^ 2 - 21272476 * j - 1561630) * h ^ 3
    + (509120 * j ^ 5 + 15511552 * j ^ 4 + 31886102 * j ^ 3 - 11551674 * j ^ 2 - 29282514 * j
      - 8326758) * h ^ 4
    + (-587840 * j ^ 4 + 28863872 * j ^ 3 + 46918986 * j ^ 2 + 4870908 * j - 5911126) * h ^ 5
    + (-3178858 * j ^ 3 + 27687582 * j ^ 2 + 30663002 * j + 3706502) * h ^ 6
    + (-4051774 * j ^ 2 + 13668412 * j + 7476134) * h ^ 7
    + (2807198 - 2210558 * j) * h ^ 8
    + (-449578) * h ^ 9

/-- The coefficient of duration to the power 1 in `128 S`, in increasing scale degree. -/
def row1 {R : Type*} [CommRing R] (h j : R) : R :=
  (-216064 * j ^ 7 - 3849728 * j ^ 6 - 9487872 * j ^ 5 - 4176140 * j ^ 4 + 9554733 * j ^ 3
    + 8917035 * j ^ 2 + 855774 * j - 77064)
    + (-208896 * j ^ 7 - 4796416 * j ^ 6 - 43314304 * j ^ 5 - 89937956 * j ^ 4 - 56282516
      * j ^ 3 + 15627823 * j ^ 2 + 19440954 * j + 1230606) * h ^ 1
    + (216064 * j ^ 7 + 3144704 * j ^ 6 - 8149504 * j ^ 5 - 147546616 * j ^ 4 - 283487151
      * j ^ 3 - 181173553 * j ^ 2 - 19306591 * j + 7660695) * h ^ 2
    + (208896 * j ^ 7 + 4796416 * j ^ 6 + 43660288 * j ^ 5 + 69417784 * j ^ 4 - 175106128
      * j ^ 3 - 352956301 * j ^ 2 - 182107198 * j - 19402433) * h ^ 3
    + (705024 * j ^ 6 + 17637376 * j ^ 5 + 154885572 * j ^ 4 + 265788591 * j ^ 3 - 21258687
      * j ^ 2 - 177039883 * j - 58369293) * h ^ 4
    + (-345984 * j ^ 5 + 22560172 * j ^ 4 + 249025572 * j ^ 3 + 358322093 * j ^ 2 + 83111254
      * j - 24819673) * h ^ 5
    + (-4993920 * j ^ 4 + 2619027 * j ^ 3 + 204834757 * j ^ 2 + 211687475 * j + 36962357) * h ^ 6
    + (-9726720 * j ^ 3 - 18539087 * j ^ 2 + 84164142 * j + 46167037) * h ^ 7
    + (-8865024 * j ^ 2 - 15615399 * j + 13776073) * h ^ 8
    + (-4027776 * j - 3960433) * h ^ 9
    + (-737664) * h ^ 10

/-- The coefficient of duration to the power 2 in `128 S`, in increasing scale degree. -/
def row2 {R : Type*} [CommRing R] (h j : R) : R :=
  (-417792 * j ^ 8 - 5433344 * j ^ 7 - 29218560 * j ^ 6 - 64555424 * j ^ 5 - 61060070 * j ^ 4
    - 15607058 * j ^ 3 + 6074177 * j ^ 2 + 875817 * j + 93404)
    + (417792 * j ^ 8 + 1032192 * j ^ 7 - 22260736 * j ^ 6 - 158234432 * j ^ 5 - 328232642
      * j ^ 4 - 261028870 * j ^ 3 - 38593088 * j ^ 2 + 28962716 * j + 3304321) * h ^ 1
    + (3983360 * j ^ 7 + 28082688 * j ^ 6 + 3762304 * j ^ 5 - 356163644 * j ^ 4 - 750122556
      * j ^ 3 - 549017555 * j ^ 2 - 112261651 * j + 8238399) * h ^ 2
    + (417792 * j ^ 7 + 22260736 * j ^ 6 + 160760768 * j ^ 5 + 260467388 * j ^ 4 - 261562364
      * j ^ 3 - 739481300 * j ^ 2 - 442673472 * j - 60641557) * h ^ 3
    + (1135872 * j ^ 6 + 60793120 * j ^ 5 + 423473730 * j ^ 4 + 706598950 * j ^ 3 + 141471275
      * j ^ 2 - 282494549 * j - 119393961) * h ^ 4
    + (-2526336 * j ^ 5 + 76945254 * j ^ 4 + 582411042 * j ^ 3 + 808877344 * j ^ 2
      + 267760500 * j - 18469443) * h ^ 5
    + (-15047040 * j ^ 4 + 29729544 * j ^ 3 + 429500519 * j ^ 2 + 426441079 * j + 90148901) * h ^ 6
    + (-26830080 * j ^ 3 - 26510348 * j ^ 2 + 159787440 * j + 84284993) * h ^ 7
    + (-23735808 * j ^ 2 - 29370680 * j + 23352297) * h ^ 8
    + (-10647168 * j - 7978090) * h ^ 9
    + (-1938816) * h ^ 10

/-- The coefficient of duration to the power 3 in `128 S`, in increasing scale degree. -/
def row3 {R : Type*} [CommRing R] (h j : R) : R :=
  (-1114112 * j ^ 8 - 12476928 * j ^ 7 - 55305856 * j ^ 6 - 119024936 * j ^ 5 - 133770328
    * j ^ 4 - 79011490 * j ^ 3 - 28174754 * j ^ 2 - 8877464 * j - 858496)
    + (1114112 * j ^ 8 + 3553280 * j ^ 7 - 32030336 * j ^ 6 - 203073872 * j ^ 5 - 414611544
      * j ^ 4 - 360856160 * j ^ 3 - 101839038 * j ^ 2 + 10485580 * j + 1204392) * h ^ 1
    + (8610304 * j ^ 7 + 52076672 * j ^ 6 + 31790272 * j ^ 5 - 329533136 * j ^ 4 - 752713378
      * j ^ 3 - 602491898 * j ^ 2 - 149571742 * j + 2916014) * h ^ 2
    + (313344 * j ^ 7 + 34423936 * j ^ 6 + 213563056 * j ^ 5 + 332031056 * j ^ 4 - 117924720
      * j ^ 3 - 610562662 * j ^ 2 - 428612052 * j - 68427266) * h ^ 3
    + (835584 * j ^ 6 + 78927464 * j ^ 5 + 459634184 * j ^ 4 + 719757722 * j ^ 3 + 272907354
      * j ^ 2 - 159331622 * j - 101787618) * h ^ 4
    + (-2181984 * j ^ 5 + 98900488 * j ^ 4 + 558267792 * j ^ 3 + 716151750 * j ^ 2
      + 295015524 * j + 13957902) * h ^ 5
    + (-12476640 * j ^ 4 + 56436138 * j ^ 3 + 379891458 * j ^ 2 + 336289926 * j + 82880602) * h ^ 6
    + (-22342080 * j ^ 3 - 1557666 * j ^ 2 + 134375172 * j + 59208522) * h ^ 7
    + (-19939776 * j ^ 2 - 16274730 * j + 19271098) * h ^ 8
    + (-9029856 * j - 5181694) * h ^ 9
    + (-1659744) * h ^ 10

/-- The coefficient of duration to the power 4 in `128 S`, in increasing scale degree. -/
def row4 {R : Type*} [CommRing R] (h j : R) : R :=
  (-974848 * j ^ 8 - 10140288 * j ^ 7 - 41101632 * j ^ 6 - 88691504 * j ^ 5 - 112446020
    * j ^ 4 - 88241806 * j ^ 3 - 47110260 * j ^ 2 - 16817978 * j - 2187128)
    + (974848 * j ^ 8 + 3304960 * j ^ 7 - 18355264 * j ^ 6 - 104487520 * j ^ 5 - 205607500
      * j ^ 4 - 186984900 * j ^ 3 - 64383838 * j ^ 2 - 3701004 * j - 2098602) * h ^ 1
    + (6756992 * j ^ 7 + 36392768 * j ^ 6 + 26412672 * j ^ 5 - 118502504 * j ^ 4 - 291050402
      * j ^ 3 - 251090604 * j ^ 2 - 62439416 * j + 3368352) * h ^ 2
    + (78336 * j ^ 7 + 22816064 * j ^ 6 + 120409760 * j ^ 5 + 160428776 * j ^ 4 + 3707800
      * j ^ 3 - 192849686 * j ^ 2 - 171423636 * j - 29935176) * h ^ 3
    + (248064 * j ^ 6 + 46797232 * j ^ 5 + 219850924 * j ^ 4 + 285194238 * j ^ 3 + 150469668
      * j ^ 2 - 15625708 * j - 38099952) * h ^ 4
    + (-440640 * j ^ 5 + 59458724 * j ^ 4 + 238940780 * j ^ 3 + 240039510 * j ^ 2 + 122981916
      * j + 20148532) * h ^ 5
    + (-3182400 * j ^ 4 + 44537970 * j ^ 3 + 153430140 * j ^ 2 + 92864024 * j + 28652192) * h ^ 6
    + (-6103680 * j ^ 3 + 17194014 * j ^ 2 + 54815940 * j + 12217624) * h ^ 7
    + (-5698944 * j ^ 2 + 2019078 * j + 8772456) * h ^ 8
    + (-2673216 * j - 332378) * h ^ 9
    + (-505920) * h ^ 10

/-- The coefficient of duration to the power 5 in `128 S`, in increasing scale degree. -/
def row5 {R : Type*} [CommRing R] (h j : R) : R :=
  (-313344 * j ^ 8 - 3111168 * j ^ 7 - 12017152 * j ^ 6 - 26523848 * j ^ 5 - 37390620 * j ^ 4
    - 34926835 * j ^ 3 - 22415433 * j ^ 2 - 8901294 * j - 1314648)
    + (313344 * j ^ 8 + 1087488 * j ^ 7 - 3979264 * j ^ 6 - 19578000 * j ^ 5 - 35563780
      * j ^ 4 - 32049084 * j ^ 3 - 9830937 * j ^ 2 - 675414 * j - 1235934) * h ^ 1
    + (2023680 * j ^ 7 + 9719296 * j ^ 6 + 6423744 * j ^ 5 - 12679800 * j ^ 4 - 35005015
      * j ^ 3 - 34356837 * j ^ 2 - 4290003 * j + 3074571) * h ^ 2
    + (6264064 * j ^ 6 + 27476592 * j ^ 5 + 25641720 * j ^ 4 + 9802688 * j ^ 3 - 16599077
      * j ^ 2 - 28606686 * j - 5084749) * h ^ 3
    + (13056 * j ^ 6 + 12170504 * j ^ 5 + 43991220 * j ^ 4 + 34186015 * j ^ 3 + 29336709
      * j ^ 2 + 10031057 * j - 6752961) * h ^ 4
    + (31008 * j ^ 5 + 16042060 * j ^ 4 + 43698556 * j ^ 3 + 17697141 * j ^ 2 + 18331542 * j
      + 7673771) * h ^ 5
    + (-40800 * j ^ 4 + 14505835 * j ^ 3 + 27713001 * j ^ 2 - 29097 * j + 2765985) * h ^ 6
    + (-212160 * j ^ 3 + 8732873 * j ^ 2 + 11108862 * j - 1890103) * h ^ 7
    + (-277440 * j ^ 2 + 3189337 * j + 2261325) * h ^ 8
    + (537015 - 158304 * j) * h ^ 9
    + (-34272) * h ^ 10

/-- The coefficient of duration to the power 6 in `128 S`, in increasing scale degree. -/
def row6 {R : Type*} [CommRing R] (h j : R) : R :=
  (-8704 * j ^ 8 - 73728 * j ^ 7 - 257920 * j ^ 6 - 685152 * j ^ 5 - 1345238 * j ^ 4
    - 1792218 * j ^ 3 - 1686511 * j ^ 2 - 903759 * j - 156484)
    + (8704 * j ^ 8 + 30208 * j ^ 7 + 76160 * j ^ 6 + 745280 * j ^ 5 + 1903694 * j ^ 4
      + 2926570 * j ^ 3 + 3403400 * j ^ 2 + 1611452 * j + 70409) * h ^ 1
    + (43520 * j ^ 7 + 40320 * j ^ 6 - 413312 * j ^ 5 + 256548 * j ^ 4 - 110860 * j ^ 3
      - 1028555 * j ^ 2 + 1048509 * j + 774383) * h ^ 2
    + (141440 * j ^ 6 + 9920 * j ^ 5 - 1478116 * j ^ 4 + 495892 * j ^ 3 - 739508 * j ^ 2
      - 3447552 * j - 664789) * h ^ 3
    + (343264 * j ^ 5 + 68690 * j ^ 4 - 2374994 * j ^ 3 + 2445003 * j ^ 2 + 2104755 * j
      - 847089) * h ^ 4
    + (594422 * j ^ 4 + 117538 * j ^ 3 - 3292824 * j ^ 2 + 1462596 * j + 1259781) * h ^ 5
    + (738072 * j ^ 3 + 270063 * j ^ 2 - 2568153 * j + 68389) * h ^ 6
    + (628932 * j ^ 2 + 373504 * j - 735407) * h ^ 7
    + (318648 * j + 160801) * h ^ 8
    + (70006) * h ^ 9

/-- The coefficient of duration to the power 0 in `-128 S_h`, in increasing scale degree. -/
def slopeRow0 {R : Type*} [CommRing R] (h j : R) : R :=
  (208896 * j ^ 6 + 3682944 * j ^ 5 + 7873344 * j ^ 4 + 4037328 * j ^ 3 - 3482926 * j ^ 2
    - 2358884 * j + 77064)
    + (-417792 * j ^ 6 - 196608 * j ^ 5 + 30758400 * j ^ 4 + 59780732 * j ^ 3 + 33701388
      * j ^ 2 - 1065724 * j - 2579588) * h ^ 1
    + (-626688 * j ^ 6 - 11048832 * j ^ 5 - 25383552 * j ^ 4 + 73863696 * j ^ 3 + 137987502
      * j ^ 2 + 63817428 * j + 4684890) * h ^ 2
    + (-2036480 * j ^ 5 - 62046208 * j ^ 4 - 127544408 * j ^ 3 + 46206696 * j ^ 2 + 117130056
      * j + 33307032) * h ^ 3
    + (2939200 * j ^ 4 - 144319360 * j ^ 3 - 234594930 * j ^ 2 - 24354540 * j + 29555630) * h ^ 4
    + (19073148 * j ^ 3 - 166125492 * j ^ 2 - 183978012 * j - 22239012) * h ^ 5
    + (28362418 * j ^ 2 - 95678884 * j - 52332938) * h ^ 6
    + (17684464 * j - 22457584) * h ^ 7
    + (4046202) * h ^ 8

/-- The coefficient of duration to the power 1 in `-128 S_h`, in increasing scale degree. -/
def slopeRow1 {R : Type*} [CommRing R] (h j : R) : R :=
  (208896 * j ^ 7 + 4796416 * j ^ 6 + 43314304 * j ^ 5 + 89937956 * j ^ 4 + 56282516 * j ^ 3
    - 15627823 * j ^ 2 - 19440954 * j - 1230606)
    + (-432128 * j ^ 7 - 6289408 * j ^ 6 + 16299008 * j ^ 5 + 295093232 * j ^ 4 + 566974302
      * j ^ 3 + 362347106 * j ^ 2 + 38613182 * j - 15321390) * h ^ 1
    + (-626688 * j ^ 7 - 14389248 * j ^ 6 - 130980864 * j ^ 5 - 208253352 * j ^ 4 + 525318384
      * j ^ 3 + 1058868903 * j ^ 2 + 546321594 * j + 58207299) * h ^ 2
    + (-2820096 * j ^ 6 - 70549504 * j ^ 5 - 619542288 * j ^ 4 - 1063154364 * j ^ 3
      + 85034748 * j ^ 2 + 708159532 * j + 233477172) * h ^ 3
    + (1729920 * j ^ 5 - 112800860 * j ^ 4 - 1245127860 * j ^ 3 - 1791610465 * j ^ 2
      - 415556270 * j + 124098365) * h ^ 4
    + (29963520 * j ^ 4 - 15714162 * j ^ 3 - 1229008542 * j ^ 2 - 1270124850 * j - 221774142)
      * h ^ 5
    + (68087040 * j ^ 3 + 129773609 * j ^ 2 - 589148994 * j - 323169259) * h ^ 6
    + (70920192 * j ^ 2 + 124923192 * j - 110208584) * h ^ 7
    + (36249984 * j + 35643897) * h ^ 8
    + (7376640) * h ^ 9

/-- The coefficient of duration to the power 2 in `-128 S_h`, in increasing scale degree. -/
def slopeRow2 {R : Type*} [CommRing R] (h j : R) : R :=
  (-417792 * j ^ 8 - 1032192 * j ^ 7 + 22260736 * j ^ 6 + 158234432 * j ^ 5 + 328232642
    * j ^ 4 + 261028870 * j ^ 3 + 38593088 * j ^ 2 - 28962716 * j - 3304321)
    + (-7966720 * j ^ 7 - 56165376 * j ^ 6 - 7524608 * j ^ 5 + 712327288 * j ^ 4 + 1500245112
      * j ^ 3 + 1098035110 * j ^ 2 + 224523302 * j - 16476798) * h ^ 1
    + (-1253376 * j ^ 7 - 66782208 * j ^ 6 - 482282304 * j ^ 5 - 781402164 * j ^ 4
      + 784687092 * j ^ 3 + 2218443900 * j ^ 2 + 1328020416 * j + 181924671) * h ^ 2
    + (-4543488 * j ^ 6 - 243172480 * j ^ 5 - 1693894920 * j ^ 4 - 2826395800 * j ^ 3
      - 565885100 * j ^ 2 + 1129978196 * j + 477575844) * h ^ 3
    + (12631680 * j ^ 5 - 384726270 * j ^ 4 - 2912055210 * j ^ 3 - 4044386720 * j ^ 2
      - 1338802500 * j + 92347215) * h ^ 4
    + (90282240 * j ^ 4 - 178377264 * j ^ 3 - 2577003114 * j ^ 2 - 2558646474 * j
      - 540893406) * h ^ 5
    + (187810560 * j ^ 3 + 185572436 * j ^ 2 - 1118512080 * j - 589994951) * h ^ 6
    + (189886464 * j ^ 2 + 234965440 * j - 186818376) * h ^ 7
    + (95824512 * j + 71802810) * h ^ 8
    + (19388160) * h ^ 9

/-- The coefficient of duration to the power 3 in `-128 S_h`, in increasing scale degree. -/
def slopeRow3 {R : Type*} [CommRing R] (h j : R) : R :=
  (-1114112 * j ^ 8 - 3553280 * j ^ 7 + 32030336 * j ^ 6 + 203073872 * j ^ 5 + 414611544
    * j ^ 4 + 360856160 * j ^ 3 + 101839038 * j ^ 2 - 10485580 * j - 1204392)
    + (-17220608 * j ^ 7 - 104153344 * j ^ 6 - 63580544 * j ^ 5 + 659066272 * j ^ 4
      + 1505426756 * j ^ 3 + 1204983796 * j ^ 2 + 299143484 * j - 5832028) * h ^ 1
    + (-940032 * j ^ 7 - 103271808 * j ^ 6 - 640689168 * j ^ 5 - 996093168 * j ^ 4
      + 353774160 * j ^ 3 + 1831687986 * j ^ 2 + 1285836156 * j + 205281798) * h ^ 2
    + (-3342336 * j ^ 6 - 315709856 * j ^ 5 - 1838536736 * j ^ 4 - 2879030888 * j ^ 3
      - 1091629416 * j ^ 2 + 637326488 * j + 407150472) * h ^ 3
    + (10909920 * j ^ 5 - 494502440 * j ^ 4 - 2791338960 * j ^ 3 - 3580758750 * j ^ 2
      - 1475077620 * j - 69789510) * h ^ 4
    + (74859840 * j ^ 4 - 338616828 * j ^ 3 - 2279348748 * j ^ 2 - 2017739556 * j
      - 497283612) * h ^ 5
    + (156394560 * j ^ 3 + 10903662 * j ^ 2 - 940626204 * j - 414459654) * h ^ 6
    + (159518208 * j ^ 2 + 130197840 * j - 154168784) * h ^ 7
    + (81268704 * j + 46635246) * h ^ 8
    + (16597440) * h ^ 9

/-- The coefficient of duration to the power 4 in `-128 S_h`, in increasing scale degree. -/
def slopeRow4 {R : Type*} [CommRing R] (h j : R) : R :=
  (-974848 * j ^ 8 - 3304960 * j ^ 7 + 18355264 * j ^ 6 + 104487520 * j ^ 5 + 205607500
    * j ^ 4 + 186984900 * j ^ 3 + 64383838 * j ^ 2 + 3701004 * j + 2098602)
    + (-13513984 * j ^ 7 - 72785536 * j ^ 6 - 52825344 * j ^ 5 + 237005008 * j ^ 4
      + 582100804 * j ^ 3 + 502181208 * j ^ 2 + 124878832 * j - 6736704) * h ^ 1
    + (-235008 * j ^ 7 - 68448192 * j ^ 6 - 361229280 * j ^ 5 - 481286328 * j ^ 4 - 11123400
      * j ^ 3 + 578549058 * j ^ 2 + 514270908 * j + 89805528) * h ^ 2
    + (-992256 * j ^ 6 - 187188928 * j ^ 5 - 879403696 * j ^ 4 - 1140776952 * j ^ 3
      - 601878672 * j ^ 2 + 62502832 * j + 152399808) * h ^ 3
    + (2203200 * j ^ 5 - 297293620 * j ^ 4 - 1194703900 * j ^ 3 - 1200197550 * j ^ 2
      - 614909580 * j - 100742660) * h ^ 4
    + (19094400 * j ^ 4 - 267227820 * j ^ 3 - 920580840 * j ^ 2 - 557184144 * j - 171913152) * h ^ 5
    + (42725760 * j ^ 3 - 120358098 * j ^ 2 - 383711580 * j - 85523368) * h ^ 6
    + (45591552 * j ^ 2 - 16152624 * j - 70179648) * h ^ 7
    + (24058944 * j + 2991402) * h ^ 8
    + (5059200) * h ^ 9

/-- The coefficient of duration to the power 5 in `-128 S_h`, in increasing scale degree. -/
def slopeRow5 {R : Type*} [CommRing R] (h j : R) : R :=
  (-313344 * j ^ 8 - 1087488 * j ^ 7 + 3979264 * j ^ 6 + 19578000 * j ^ 5 + 35563780 * j ^ 4
    + 32049084 * j ^ 3 + 9830937 * j ^ 2 + 675414 * j + 1235934)
    + (-4047360 * j ^ 7 - 19438592 * j ^ 6 - 12847488 * j ^ 5 + 25359600 * j ^ 4 + 70010030
      * j ^ 3 + 68713674 * j ^ 2 + 8580006 * j - 6149142) * h ^ 1
    + (-18792192 * j ^ 6 - 82429776 * j ^ 5 - 76925160 * j ^ 4 - 29408064 * j ^ 3 + 49797231
      * j ^ 2 + 85820058 * j + 15254247) * h ^ 2
    + (-52224 * j ^ 6 - 48682016 * j ^ 5 - 175964880 * j ^ 4 - 136744060 * j ^ 3 - 117346836
      * j ^ 2 - 40124228 * j + 27011844) * h ^ 3
    + (-155040 * j ^ 5 - 80210300 * j ^ 4 - 218492780 * j ^ 3 - 88485705 * j ^ 2 - 91657710
      * j - 38368855) * h ^ 4
    + (244800 * j ^ 4 - 87035010 * j ^ 3 - 166278006 * j ^ 2 + 174582 * j - 16595910) * h ^ 5
    + (1485120 * j ^ 3 - 61130111 * j ^ 2 - 77762034 * j + 13230721) * h ^ 6
    + (2219520 * j ^ 2 - 25514696 * j - 18090600) * h ^ 7
    + (1424736 * j - 4833135) * h ^ 8
    + (342720) * h ^ 9

/-- The coefficient of duration to the power 6 in `-128 S_h`, in increasing scale degree. -/
def slopeRow6 {R : Type*} [CommRing R] (h j : R) : R :=
  (-8704 * j ^ 8 - 30208 * j ^ 7 - 76160 * j ^ 6 - 745280 * j ^ 5 - 1903694 * j ^ 4 - 2926570
    * j ^ 3 - 3403400 * j ^ 2 - 1611452 * j - 70409)
    + (-87040 * j ^ 7 - 80640 * j ^ 6 + 826624 * j ^ 5 - 513096 * j ^ 4 + 221720 * j ^ 3
      + 2057110 * j ^ 2 - 2097018 * j - 1548766) * h ^ 1
    + (-424320 * j ^ 6 - 29760 * j ^ 5 + 4434348 * j ^ 4 - 1487676 * j ^ 3 + 2218524 * j ^ 2
      + 10342656 * j + 1994367) * h ^ 2
    + (-1373056 * j ^ 5 - 274760 * j ^ 4 + 9499976 * j ^ 3 - 9780012 * j ^ 2 - 8419020 * j
      + 3388356) * h ^ 3
    + (-2972110 * j ^ 4 - 587690 * j ^ 3 + 16464120 * j ^ 2 - 7312980 * j - 6298905) * h ^ 4
    + (-4428432 * j ^ 3 - 1620378 * j ^ 2 + 15408918 * j - 410334) * h ^ 5
    + (-4402524 * j ^ 2 - 2614528 * j + 5147849) * h ^ 6
    + (-2549184 * j - 1286408) * h ^ 7
    + (-630054) * h ^ 8

/-- Evaluate the duration polynomial `128 S` at the given scale and duration. -/
def value {R : Type*} [CommRing R] (h j y : R) : R :=
  row0 h j +
    row1 h j * y ^ 1 +
    row2 h j * y ^ 2 +
    row3 h j * y ^ 3 +
    row4 h j * y ^ 4 +
    row5 h j * y ^ 5 +
    row6 h j * y ^ 6

/-- Evaluate the negative scale slope `-128 S_h` at the given scale and duration. -/
def slope {R : Type*} [CommRing R] (h j y : R) : R :=
  slopeRow0 h j +
    slopeRow1 h j * y ^ 1 +
    slopeRow2 h j * y ^ 2 +
    slopeRow3 h j * y ^ 3 +
    slopeRow4 h j * y ^ 4 +
    slopeRow5 h j * y ^ 5 +
    slopeRow6 h j * y ^ 6

theorem row0_derivative (h j : ℝ) :
    ((row0 Polynomial.X (Polynomial.C j)).derivative).eval h = -slopeRow0 h j := by
  simp only [row0, slopeRow0, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, Polynomial.derivative_neg,
    Polynomial.derivative_pow, zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_neg, Polynomial.eval_one]
  ring1

theorem row1_derivative (h j : ℝ) :
    ((row1 Polynomial.X (Polynomial.C j)).derivative).eval h = -slopeRow1 h j := by
  simp only [row1, slopeRow1, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, Polynomial.derivative_neg,
    Polynomial.derivative_pow, zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_neg, Polynomial.eval_one]
  ring1

theorem row2_derivative (h j : ℝ) :
    ((row2 Polynomial.X (Polynomial.C j)).derivative).eval h = -slopeRow2 h j := by
  simp only [row2, slopeRow2, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, Polynomial.derivative_neg,
    Polynomial.derivative_pow, zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_neg, Polynomial.eval_one]
  ring1

theorem row3_derivative (h j : ℝ) :
    ((row3 Polynomial.X (Polynomial.C j)).derivative).eval h = -slopeRow3 h j := by
  simp only [row3, slopeRow3, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, Polynomial.derivative_neg,
    Polynomial.derivative_pow, zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_neg, Polynomial.eval_one]
  ring1

theorem row4_derivative (h j : ℝ) :
    ((row4 Polynomial.X (Polynomial.C j)).derivative).eval h = -slopeRow4 h j := by
  simp only [row4, slopeRow4, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, Polynomial.derivative_neg,
    Polynomial.derivative_pow, zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_neg, Polynomial.eval_one]
  ring1

theorem row5_derivative (h j : ℝ) :
    ((row5 Polynomial.X (Polynomial.C j)).derivative).eval h = -slopeRow5 h j := by
  simp only [row5, slopeRow5, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, Polynomial.derivative_neg,
    Polynomial.derivative_pow, zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_neg, Polynomial.eval_one]
  ring1

theorem row6_derivative (h j : ℝ) :
    ((row6 Polynomial.X (Polynomial.C j)).derivative).eval h = -slopeRow6 h j := by
  simp only [row6, slopeRow6, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, Polynomial.derivative_neg,
    Polynomial.derivative_pow, zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  ring1

/-- The residual numerator `128 S` as a polynomial in duration. -/
noncomputable def valuePolynomial (j y : ℝ) : Polynomial ℝ :=
  value Polynomial.X (Polynomial.C j) (Polynomial.C y)

theorem valuePolynomial_eval (h j y : ℝ) : (valuePolynomial j y).eval h = value h j y := by
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_neg,
    valuePolynomial, value, row0, row1, row2, row3, row4, row5, row6]

/-- The scale slope `-128 S_h` as a polynomial in duration. -/
noncomputable def slopePolynomial (j y : ℝ) : Polynomial ℝ :=
  slope Polynomial.X (Polynomial.C j) (Polynomial.C y)

theorem slopePolynomial_eval (h j y : ℝ) : (slopePolynomial j y).eval h = slope h j y := by
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_neg,
    slopePolynomial, slope, slopeRow0, slopeRow1, slopeRow2, slopeRow3, slopeRow4,
    slopeRow5, slopeRow6]

/-- The difference polynomial used to compare the certified scale slopes. -/
noncomputable def slopeGapPolynomial (h y : ℝ) : Polynomial ℝ :=
  slope (Polynomial.C h) Polynomial.X (Polynomial.C y)

theorem slopeGapPolynomial_eval (h j y : ℝ) : (slopeGapPolynomial h y).eval j = slope h j y := by
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_neg,
    slopeGapPolynomial, slope, slopeRow0, slopeRow1, slopeRow2, slopeRow3, slopeRow4,
    slopeRow5, slopeRow6]

theorem value_derivative (h j y : ℝ) :
    (valuePolynomial j y).derivative.eval h = -slope h j y := by
  simp only [valuePolynomial, value, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_pow, mul_zero, add_zero,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    row0_derivative, row1_derivative, row2_derivative, row3_derivative, row4_derivative,
    row5_derivative, row6_derivative]
  unfold slope
  ring

end SmoothedOctagon.HighRatioScale

/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.UpperRatio.CentralFace.Ratio.Defs

/-!
# Smaller-short window, upper ratio: the central x comparison, the seven polynomial signs

The signs used by the central x comparison, in cleared form. With `X = x - 13/6 ∈ [0, 7/30]`,
`A = 4/3 - a ∈ [0, 1/3]`, each statement below is a polynomial in `(X, A)` once the atoms
`S, K, B, D, D_x, ℓ, U, V` are substituted; `linarith` expands it and a termwise rule applies:
every term of total degree at most two is kept, a term of total degree at least three is
discarded when it has the favourable sign and is otherwise bounded by its value at the far corner
times `A²/(1/3)²` (when its `A`-degree is at least two) or `X²/(7/30)²` (`urcx_box`). The
resulting quadratic has the required sign on the rectangle by `A² ≤ A/3`, `XA ≤ X/3` and the
nonnegativity of `X, A, X², XA, A²`.

The exact cleared numerators `N₀ = aB²K⁴R₀` (134 monomials, degree 17), `N₁ = aB²K³R₁`
(99 monomials, degree 14) and the cleared coefficients `M_v, M_u` are bounded directly by this
termwise rule; no coefficient table is printed, the polynomials are the products of the
primitives of `Ratio/Defs` and are expanded by `linarith` itself. The resulting quadratic
bounds are `N₀ ≤ -1501.7 + 3100.7A + 2203.5A² - 17392X - 37078XA - 67329X²` and
`N₁ ≤ -274.4 + 281.6A + 967.6A² - 2068X - 315XA - 4942X²` (coefficients rounded). The two
numerator signs raise `maxRecDepth` to 2000 for the normalization inside `linarith`.

## Main API

* `urcx_N0_neg`, `urcx_N1_neg`: `R₀(U, V) < 0`, `R₁(U, V) < 0` in cleared form.
* `urcx_Mv0_pos`, `urcx_Mu0_pos`, `urcx_Mv1_pos`, `urcx_Mu1_pos`: the incoming coefficients
  `C` and `C_x` of both tests are positive.
* `urcx_Z_pos`: `Z = 2SB - ℓK > 0`, so `T_x > 0`.
-/

@[expose] public section

namespace SmoothedOctagon

open Real Set

/-- Terms of the first cleared numerator that have total degree at most two,
retained explicitly in the box bound. -/
private noncomputable def upperRatioNumeratorBase (X A : ℝ) : ℝ :=
  -(20892318652595473696307 / 304336228633804800) * X ^ 2
  - (2507573476199343414847 / 67630273029734400) * X * A
  - (3175859125834629399383 / 182601737180282880) * X
  - (1127012721182341996042079 / 12985012421709004800) * A ^ 2
  + (45296047447215417297851 / 14608138974422630400) * A
  - (2193722580577128122443 / 1460813897442263040)

private noncomputable def upperRatioNumeratorRow0 (A : ℝ) : ℝ :=
    (2143799999649 / 6871947673600) * A ^ 12 + (242542188147657 / 13743895347200) * A ^ 11
    - (771162396373271 / 2061584302080) * A ^ 10 + (58904691798409769 / 30923764531200) * A ^ 9
    + (56195532677773751447 / 26718132554956800) * A ^ 8
    - (1602144927339312842317 / 32061759065948160) * A ^ 7
    + (17423846264435496276511 / 96185277197844480) * A ^ 6
    - (204560281098061115593393 / 721389578983833600) * A ^ 5
    + (55305902916960824703991 / 360694789491916800) * A ^ 4
    + (321820643270826969746873 / 4328337473903001600) * A ^ 3

private noncomputable def upperRatioNumeratorRow1 (X A : ℝ) : ℝ :=
    (33523814709 / 171798691840) * X * A ^ 12 + (34041265695477 / 3435973836800) * X * A ^ 11
    - (2205786520249103 / 10307921510400) * X * A ^ 10
    + (200707800061521431 / 371085174374400) * X * A ^ 9
    + (2183850915348034483 / 222651104624640) * X * A ^ 8
    - (522742301642349614581 / 6679533138739200) * X * A ^ 7
    + (4576683006952554269789 / 20038599416217600) * X * A ^ 6
    - (3671914877831984142727 / 15028949562163200) * X * A ^ 5
    - (2781741731024204325689 / 22543424343244800) * X * A ^ 4
    + (46877261746255417545943 / 108208436847575040) * X * A ^ 3
    - (317175211780380019143083 / 1623126552713625600) * X * A ^ 2

private noncomputable def upperRatioNumeratorRow2 (X A : ℝ) : ℝ :=
    (2580353469 / 53687091200) * X ^ 2 * A ^ 12 + (180197742081 / 85899345920) * X ^ 2 * A ^ 11
    - (417022763604569 / 10307921510400) * X ^ 2 * A ^ 10
    - (6588605743026589 / 30923764531200) * X ^ 2 * A ^ 9
    + (474373009744765207 / 74217034874880) * X ^ 2 * A ^ 8
    - (1896147618729466831 / 49478023249920) * X ^ 2 * A ^ 7
    + (551774514282663008813 / 6679533138739200) * X ^ 2 * A ^ 6
    + (86328393913846123907 / 3339766569369600) * X ^ 2 * A ^ 5
    - (277986126835705889813 / 751447478108160) * X ^ 2 * A ^ 4
    + (27378886474634850789707 / 60115798248652800) * X ^ 2 * A ^ 3
    - (997281345946685279617 / 20038599416217600) * X ^ 2 * A ^ 2
    - (1154580081471054715477 / 13526054605946880) * X ^ 2 * A

private noncomputable def upperRatioNumeratorRow3 (X A : ℝ) : ℝ :=
    (39049857 / 6710886400) * X ^ 3 * A ^ 12 + (5800287861 / 26843545600) * X ^ 3 * A ^ 11
    - (1128494686867 / 429496729600) * X ^ 3 * A ^ 10
    - (40281549269633 / 412316860416) * X ^ 3 * A ^ 9
    + (23422330322940253 / 15461882265600) * X ^ 3 * A ^ 8
    - (1264603225353951781 / 185542587187200) * X ^ 3 * A ^ 7
    + (392655826829110699 / 556627761561600) * X ^ 3 * A ^ 6
    + (33381633863800217057 / 417470821171200) * X ^ 3 * A ^ 5
    - (542280391062757256203 / 2504824927027200) * X ^ 3 * A ^ 4
    + (85730391763503239203 / 601157982486528) * X ^ 3 * A ^ 3
    + (2176861924418888597 / 20615843020800) * X ^ 3 * A ^ 2
    - (461078689451324759689 / 16907568257433600) * X ^ 3 * A
    - (3117164158255567434337 / 25361352386150400) * X ^ 3

private noncomputable def upperRatioNumeratorRow4 (X A : ℝ) : ℝ :=
    (581013 / 1677721600) * X ^ 4 * A ^ 12 + (21338073 / 1677721600) * X ^ 4 * A ^ 11
    - (733493319 / 26843545600) * X ^ 4 * A ^ 10 - (5243131812979 / 429496729600) * X ^ 4 * A ^ 9
    + (2768817245522971 / 20615843020800) * X ^ 4 * A ^ 8
    - (10574824980861329 / 123695058124800) * X ^ 4 * A ^ 7
    - (608182344882452111 / 123695058124800) * X ^ 4 * A ^ 6
    + (14601999945303367631 / 556627761561600) * X ^ 4 * A ^ 5
    - (35638152896005741093 / 834941642342400) * X ^ 4 * A ^ 4
    - (92336469274317581 / 4947802324992) * X ^ 4 * A ^ 3
    + (81085626749593597937 / 1113255523123200) * X ^ 4 * A ^ 2
    + (640334954011018689587 / 11271712171622400) * X ^ 4 * A
    - (2001852367127242838653 / 16907568257433600) * X ^ 4

private noncomputable def upperRatioNumeratorRow5 (X A : ℝ) : ℝ :=
    (1701 / 209715200) * X ^ 5 * A ^ 12 + (93069 / 167772160) * X ^ 5 * A ^ 11
    - (18185103 / 3355443200) * X ^ 5 * A ^ 10 - (14343047631 / 26843545600) * X ^ 5 * A ^ 9
    + (1251842342897 / 858993459200) * X ^ 5 * A ^ 8
    + (56951247735011 / 644245094400) * X ^ 5 * A ^ 7
    - (6467385029056759 / 7730941132800) * X ^ 5 * A ^ 6
    + (7276559097452243 / 2899102924800) * X ^ 5 * A ^ 5
    + (1075310521719203 / 858993459200) * X ^ 5 * A ^ 4
    - (186908468049187127 / 10436770529280) * X ^ 5 * A ^ 3
    + (99458345010504719 / 13915694039040) * X ^ 5 * A ^ 2
    + (14478202684891836589 / 234827336908800) * X ^ 5 * A
    - (23458100482899545053 / 352241005363200) * X ^ 5

private noncomputable def upperRatioNumeratorRow6 (X A : ℝ) : ℝ :=
    (1701 / 104857600) * X ^ 6 * A ^ 11 - (113859 / 167772160) * X ^ 6 * A ^ 10
    - (40773087 / 3355443200) * X ^ 6 * A ^ 9 - (12598367691 / 53687091200) * X ^ 6 * A ^ 8
    + (398522916747 / 53687091200) * X ^ 6 * A ^ 7 - (6994785682963 / 214748364800) * X ^ 6 * A ^ 6
    - (62109307972859 / 483183820800) * X ^ 6 * A ^ 5
    + (3715618092184619 / 2899102924800) * X ^ 6 * A ^ 4
    - (88469319805991 / 40265318400) * X ^ 6 * A ^ 3
    - (122536967973842491 / 17394617548800) * X ^ 6 * A ^ 2
    + (174353715054224513 / 6522981580800) * X ^ 6 * A
    - (652980378540162797 / 29353417113600) * X ^ 6

private noncomputable def upperRatioNumeratorRow7 (X A : ℝ) : ℝ :=
    -(567 / 104857600) * X ^ 7 * A ^ 10 - (743823 / 838860800) * X ^ 7 * A ^ 9
    - (67202343 / 6710886400) * X ^ 7 * A ^ 8 + (2085764391 / 6710886400) * X ^ 7 * A ^ 7
    + (15942359821 / 13421772800) * X ^ 7 * A ^ 6 - (150769361563 / 5033164800) * X ^ 7 * A ^ 5
    + (644439086959 / 7549747200) * X ^ 7 * A ^ 4 + (61770779533727 / 181193932800) * X ^ 7 * A ^ 3
    - (936224363688941 / 362387865600) * X ^ 7 * A ^ 2
    + (2328045901574513 / 407686348800) * X ^ 7 * A - (2525208962408729 / 611529523200) * X ^ 7

private noncomputable def upperRatioNumeratorRow8 (X A : ℝ) : ℝ :=
    -(567 / 104857600) * X ^ 8 * A ^ 9 - (402759 / 335544320) * X ^ 8 * A ^ 8
    + (54065619 / 3355443200) * X ^ 8 * A ^ 7 + (608869413 / 3355443200) * X ^ 8 * A ^ 6
    - (3003729157 / 1677721600) * X ^ 8 * A ^ 5 - (7609422551 / 1258291200) * X ^ 8 * A ^ 4
    + (304490476061 / 3355443200) * X ^ 8 * A ^ 3 - (9439740613009 / 30198988800) * X ^ 8 * A ^ 2
    + (22064610101107 / 45298483200) * X ^ 8 * A - (118757321928113 / 407686348800) * X ^ 8

private noncomputable def upperRatioNumeratorRow9 (X A : ℝ) : ℝ :=
    -(567 / 41943040) * X ^ 9 * A ^ 8 - (64179 / 104857600) * X ^ 9 * A ^ 7
    + (2503611 / 104857600) * X ^ 9 * A ^ 6 - (2756853 / 26214400) * X ^ 9 * A ^ 5
    - (184950189 / 209715200) * X ^ 9 * A ^ 4 + (1921326011 / 314572800) * X ^ 9 * A ^ 3
    - (188460151 / 39321600) * X ^ 9 * A ^ 2 - (3614167193 / 157286400) * X ^ 9 * A
    + (246783847001 / 8493465600) * X ^ 9

private noncomputable def upperRatioNumeratorRow10 (X A : ℝ) : ℝ :=
    -(567 / 26214400) * X ^ 10 * A ^ 7 + (28701 / 52428800) * X ^ 10 * A ^ 6
    + (14013 / 6553600) * X ^ 10 * A ^ 5 - (369651 / 5242880) * X ^ 10 * A ^ 4
    + (1986679 / 13107200) * X ^ 10 * A ^ 3 + (250245493 / 157286400) * X ^ 10 * A ^ 2
    - (1622397139 / 235929600) * X ^ 10 * A + (4555588447 / 707788800) * X ^ 10

private noncomputable def upperRatioNumeratorRow11 (X A : ℝ) : ℝ :=
    (27 / 204800) * X ^ 11 * A ^ 5 - (2403 / 1638400) * X ^ 11 * A ^ 4
    - (5061 / 1638400) * X ^ 11 * A ^ 3 + (147447 / 1638400) * X ^ 11 * A ^ 2
    - (65773 / 196608) * X ^ 11 * A + (190451 / 614400) * X ^ 11

/-- Higher-degree groups of the first cleared numerator, indexed by the exponent of `X`. -/
private noncomputable def upperRatioNumeratorGroup (X A : ℝ) (j : Fin 12) : ℝ :=
  match (j : ℕ) with
  | 0 => upperRatioNumeratorRow0 A
  | 1 => upperRatioNumeratorRow1 X A
  | 2 => upperRatioNumeratorRow2 X A
  | 3 => upperRatioNumeratorRow3 X A
  | 4 => upperRatioNumeratorRow4 X A
  | 5 => upperRatioNumeratorRow5 X A
  | 6 => upperRatioNumeratorRow6 X A
  | 7 => upperRatioNumeratorRow7 X A
  | 8 => upperRatioNumeratorRow8 X A
  | 9 => upperRatioNumeratorRow9 X A
  | 10 => upperRatioNumeratorRow10 X A
  | 11 => upperRatioNumeratorRow11 X A
  | _ => 0

/-- Upper bounds of the monomial groups using the coordinate square charged in the box proof. -/
private noncomputable def upperRatioNumeratorGroupBound (X A : ℝ) (j : Fin 12) : ℝ :=
  match (j : ℕ) with
  | 0 =>
    (23838865992193050164303 / 541042184237875200) * A ^ 2
  | 1 =>
    (139408052283113502252049 / 4057816381784064000) * A ^ 2
  | 2 =>
    (2796533783541631331051 / 333976656936960000) * A ^ 2
  | 3 =>
    (2414057908435783653881411 / 1217344914535219200000) * A ^ 2
  | 4 =>
    (31376412746539915789763 / 30433622863380480000) * X ^ 2
    + (14204453399841920952793 / 64925062108545024000) * A ^ 2
  | 5 =>
    (4966023520917899950027 / 19021014289612800000) * X ^ 2
    + (77667957254143274318573 / 15216811431690240000000) * A ^ 2
  | 6 =>
    (418623269845193055713 / 15850845241344000000) * X ^ 2
    + (437232524575222900433 / 19021014289612800000000) * A ^ 2
  | 7 =>
    (39127467467762839991 / 29720334827520000000) * X ^ 2
    + (36749211108742839553 / 7925422620672000000000) * A ^ 2
  | 8 =>
    (2595879313785137443 / 99067782758400000000) * X ^ 2
    + (15799147642486501111 / 59440669655040000000000) * A ^ 2
  | 9 =>
    (203237109710744543 / 185752092672000000000) * X ^ 2
    + (2584788676427111 / 619173642240000000000) * A ^ 2
  | 10 =>
    (26262060834854047 / 464380231680000000000) * X ^ 2
    + (759757576146107 / 967458816000000000000) * A ^ 2
  | 11 =>
    (7685384806757 / 12093235200000000000) * X ^ 2
    + (58313342977813 / 5804752896000000000000) * A ^ 2
  | _ => 0

private theorem upperRatioNumeratorGroup_le {X A : ℝ}
    (hX : 0 ≤ X) (hX' : X ≤ 7 / 30) (hA : 0 ≤ A) (hA' : A ≤ 1 / 3) (j : Fin 12) :
    upperRatioNumeratorGroup X A j ≤ upperRatioNumeratorGroupBound X A j := by
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  fin_cases j
  · norm_num only [upperRatioNumeratorGroup, upperRatioNumeratorGroupBound,
      upperRatioNumeratorRow0]
    linarith only [hAA 0 12 (by norm_num), hAA 0 11 (by norm_num), hm 0 10, hAA 0 9 (by norm_num),
      hAA 0 8 (by norm_num), hm 0 7, hAA 0 6 (by norm_num), hm 0 5, hAA 0 4 (by norm_num),
      hAA 0 3 (by norm_num)]
  · norm_num only [upperRatioNumeratorGroup, upperRatioNumeratorGroupBound,
      upperRatioNumeratorRow1]
    linarith only [hAA 1 12 (by norm_num), hAA 1 11 (by norm_num), hm 1 10, hAA 1 9 (by norm_num),
      hAA 1 8 (by norm_num), hm 1 7, hAA 1 6 (by norm_num), hm 1 5, hm 1 4, hAA 1 3 (by norm_num),
      hm 1 2]
  · norm_num only [upperRatioNumeratorGroup, upperRatioNumeratorGroupBound,
      upperRatioNumeratorRow2]
    linarith only [hAA 2 12 (by norm_num), hAA 2 11 (by norm_num), hm 2 10, hm 2 9,
      hAA 2 8 (by norm_num), hm 2 7, hAA 2 6 (by norm_num), hAA 2 5 (by norm_num), hm 2 4,
      hAA 2 3 (by norm_num), hm 2 2, hm 2 1]
  · norm_num only [upperRatioNumeratorGroup, upperRatioNumeratorGroupBound,
      upperRatioNumeratorRow3]
    linarith only [hAA 3 12 (by norm_num), hAA 3 11 (by norm_num), hm 3 10, hm 3 9,
      hAA 3 8 (by norm_num), hm 3 7, hAA 3 6 (by norm_num), hAA 3 5 (by norm_num), hm 3 4,
      hAA 3 3 (by norm_num), hAA 3 2 (by norm_num), hm 3 1, hm 3 0]
  · norm_num only [upperRatioNumeratorGroup, upperRatioNumeratorGroupBound,
      upperRatioNumeratorRow4]
    linarith only [hAA 4 12 (by norm_num), hAA 4 11 (by norm_num), hm 4 10, hm 4 9,
      hAA 4 8 (by norm_num), hm 4 7, hm 4 6, hAA 4 5 (by norm_num), hm 4 4, hm 4 3,
      hAA 4 2 (by norm_num), hXX 4 1 (by norm_num), hm 4 0]
  · norm_num only [upperRatioNumeratorGroup, upperRatioNumeratorGroupBound,
      upperRatioNumeratorRow5]
    linarith only [hAA 5 12 (by norm_num), hAA 5 11 (by norm_num), hm 5 10, hm 5 9,
      hAA 5 8 (by norm_num), hAA 5 7 (by norm_num), hm 5 6, hAA 5 5 (by norm_num),
      hAA 5 4 (by norm_num), hm 5 3, hAA 5 2 (by norm_num), hXX 5 1 (by norm_num), hm 5 0]
  · norm_num only [upperRatioNumeratorGroup, upperRatioNumeratorGroupBound,
      upperRatioNumeratorRow6]
    linarith only [hAA 6 11 (by norm_num), hm 6 10, hm 6 9, hm 6 8, hAA 6 7 (by norm_num), hm 6 6,
      hm 6 5, hAA 6 4 (by norm_num), hm 6 3, hm 6 2, hXX 6 1 (by norm_num), hm 6 0]
  · norm_num only [upperRatioNumeratorGroup, upperRatioNumeratorGroupBound,
      upperRatioNumeratorRow7]
    linarith only [hm 7 10, hm 7 9, hm 7 8, hAA 7 7 (by norm_num), hAA 7 6 (by norm_num), hm 7 5,
      hAA 7 4 (by norm_num), hAA 7 3 (by norm_num), hm 7 2, hXX 7 1 (by norm_num), hm 7 0]
  · norm_num only [upperRatioNumeratorGroup, upperRatioNumeratorGroupBound,
      upperRatioNumeratorRow8]
    linarith only [hm 8 9, hm 8 8, hAA 8 7 (by norm_num), hAA 8 6 (by norm_num), hm 8 5, hm 8 4,
      hAA 8 3 (by norm_num), hm 8 2, hXX 8 1 (by norm_num), hm 8 0]
  · norm_num only [upperRatioNumeratorGroup, upperRatioNumeratorGroupBound,
      upperRatioNumeratorRow9]
    linarith only [hm 9 8, hm 9 7, hAA 9 6 (by norm_num), hm 9 5, hm 9 4, hAA 9 3 (by norm_num),
      hm 9 2, hm 9 1, hXX 9 0 (by norm_num)]
  · norm_num only [upperRatioNumeratorGroup, upperRatioNumeratorGroupBound,
      upperRatioNumeratorRow10]
    linarith only [hm 10 7, hAA 10 6 (by norm_num), hAA 10 5 (by norm_num), hm 10 4,
      hAA 10 3 (by norm_num), hAA 10 2 (by norm_num), hm 10 1, hXX 10 0 (by norm_num)]
  · norm_num only [upperRatioNumeratorGroup, upperRatioNumeratorGroupBound,
      upperRatioNumeratorRow11]
    linarith only [hAA 11 5 (by norm_num), hm 11 4, hm 11 3, hAA 11 2 (by norm_num), hm 11 1,
      hXX 11 0 (by norm_num)]

/-- **`N₀ < 0`** (cleared form): `aB²K⁴R₀(U, V) < 0`. -/
theorem urcx_N0_neg {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    urcxN0 a (urcxl a) (1 + x) (urcK x a) (a + urcbp x a) (ssDg x (urcbp x a) a)
      (urcxDx x a) (urcxU x a) (urcxV a) < 0 := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  have decomposition :
      urcxN0 (4 / 3 - A) (urcxl (4 / 3 - A)) (1 + (13 / 6 + X))
          (urcK (13 / 6 + X) (4 / 3 - A)) (4 / 3 - A + urcbp (13 / 6 + X) (4 / 3 - A))
          (ssDg (13 / 6 + X) (urcbp (13 / 6 + X) (4 / 3 - A)) (4 / 3 - A))
          (urcxDx (13 / 6 + X) (4 / 3 - A)) (urcxU (13 / 6 + X) (4 / 3 - A))
          (urcxV (4 / 3 - A)) =
        upperRatioNumeratorBase X A + ∑ j : Fin 12, upperRatioNumeratorGroup X A j := by
    norm_num [Fin.sum_univ_succ, upperRatioNumeratorGroup,
      upperRatioNumeratorRow0, upperRatioNumeratorRow1, upperRatioNumeratorRow2,
      upperRatioNumeratorRow3, upperRatioNumeratorRow4, upperRatioNumeratorRow5,
      upperRatioNumeratorRow6, upperRatioNumeratorRow7, upperRatioNumeratorRow8,
      upperRatioNumeratorRow9, upperRatioNumeratorRow10, upperRatioNumeratorRow11]
    unfold urcxN0 urcxPa urcxP1 urcxP2 urcxG0 urcxC0 urcxH0 urcxH1 urcxE0 urcxE1
      urcxDx urcxU urcxV urcxl urcK urcbp ssDg upperRatioNumeratorBase
    ring
  rw [decomposition]
  calc
    _ ≤ upperRatioNumeratorBase X A + ∑ j : Fin 12, upperRatioNumeratorGroupBound X A j :=
      add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ upperRatioNumeratorGroup_le hX hX' hA hA' j)
    _ < 0 := by
      norm_num [Fin.sum_univ_succ, upperRatioNumeratorGroupBound, upperRatioNumeratorBase]
      linarith only [hX, hA, hX', hA', mul_nonneg hX hA, mul_nonneg hX hX, mul_nonneg hA hA,
        mul_nonneg hX (sub_nonneg.2 hA'), mul_nonneg hA (sub_nonneg.2 hA'),
        mul_nonneg hX (sub_nonneg.2 hX'), mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

/-- **`N₁ < 0`** (cleared form): `aB²K³R₁(U, V) < 0`. -/
theorem urcx_N1_neg {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    urcxN1 a (urcxl a) (1 + x) (urcK x a) (a + urcbp x a) (ssDg x (urcbp x a) a)
      (urcxDx x a) (urcxU x a) (urcxV a) < 0 := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  clear hx hx2 ha ha2
  unfold urcxN1 urcxPa urcxP1 urcxP2 urcxG1 urcxC1 urcxH0 urcxH1 urcxE0 urcxE1
    urcxDx urcxU urcxV urcxl urcK urcbp ssDg
  linarith only [hAA 10 3 (by norm_num), hAA 10 2 (by norm_num), hm 10 1, hXX 10 0 (by norm_num),
    hAA 9 5 (by norm_num), hm 9 4, hAA 9 3 (by norm_num), hm 9 2, hm 9 1, hXX 9 0 (by norm_num),
    hAA 8 6 (by norm_num), hAA 8 5 (by norm_num), hm 8 4, hAA 8 3 (by norm_num), hm 8 2,
    hXX 8 1 (by norm_num), hXX 8 0 (by norm_num), hAA 7 7 (by norm_num), hAA 7 6 (by norm_num),
    hAA 7 5 (by norm_num), hm 7 4, hAA 7 3 (by norm_num), hm 7 2, hXX 7 1 (by norm_num), hm 7 0,
    hAA 6 8 (by norm_num), hAA 6 7 (by norm_num), hAA 6 6 (by norm_num), hAA 6 5 (by norm_num),
    hm 6 4, hAA 6 3 (by norm_num), hm 6 2, hXX 6 1 (by norm_num), hm 6 0, hm 5 9,
    hAA 5 8 (by norm_num), hAA 5 7 (by norm_num), hm 5 6, hm 5 5, hAA 5 4 (by norm_num),
    hAA 5 3 (by norm_num), hm 5 2, hXX 5 1 (by norm_num), hm 5 0, hm 4 10, hm 4 9,
    hAA 4 8 (by norm_num), hAA 4 7 (by norm_num), hm 4 6, hm 4 5, hAA 4 4 (by norm_num), hm 4 3,
    hm 4 2, hXX 4 1 (by norm_num), hm 4 0, hm 3 10, hm 3 9, hm 3 8, hAA 3 7 (by norm_num), hm 3 6,
    hAA 3 5 (by norm_num), hAA 3 4 (by norm_num), hm 3 3, hAA 3 2 (by norm_num),
    hXX 3 1 (by norm_num), hm 3 0, hm 2 10, hm 2 9, hm 2 8, hAA 2 7 (by norm_num), hm 2 6,
    hAA 2 5 (by norm_num), hm 2 4, hm 2 3, hAA 2 2 (by norm_num), hXX 2 1 (by norm_num), hm 1 10,
    hm 1 9, hm 1 8, hAA 1 7 (by norm_num), hm 1 6, hAA 1 5 (by norm_num), hm 1 4,
    hAA 1 3 (by norm_num), hAA 1 2 (by norm_num), hm 0 10, hm 0 9, hAA 0 8 (by norm_num),
    hAA 0 7 (by norm_num), hm 0 6, hAA 0 5 (by norm_num), hm 0 4, hAA 0 3 (by norm_num), hX, hA,
    hX', hA', mul_nonneg hX hA, mul_nonneg hX hX, mul_nonneg hA hA,
    mul_nonneg hX (sub_nonneg.2 hA'), mul_nonneg hA (sub_nonneg.2 hA'),
    mul_nonneg hX (sub_nonneg.2 hX'), mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

/-- `C > 0` for the first test (cleared form). -/
theorem urcx_Mv0_pos {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    0 < urcxMv0 a (1 + x) (urcK x a) (a + urcbp x a) (ssDg x (urcbp x a) a) := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  clear hx hx2 ha ha2
  unfold urcxMv0 urcxG0 urcK urcbp ssDg
  linarith only [hm 7 2, hXX 7 1 (by norm_num), hm 7 0, hAA 6 4 (by norm_num), hm 6 3, hm 6 2,
    hXX 6 1 (by norm_num), hm 6 0, hAA 5 5 (by norm_num), hAA 5 4 (by norm_num), hm 5 3,
    hAA 5 2 (by norm_num), hXX 5 1 (by norm_num), hm 5 0, hm 4 6, hAA 4 5 (by norm_num), hm 4 4,
    hm 4 3, hAA 4 2 (by norm_num), hXX 4 1 (by norm_num), hm 4 0, hm 3 7, hm 3 6,
    hAA 3 5 (by norm_num), hm 3 4, hm 3 3, hAA 3 2 (by norm_num), hXX 3 1 (by norm_num), hm 3 0,
    hm 2 7, hAA 2 6 (by norm_num), hAA 2 5 (by norm_num), hm 2 4, hAA 2 3 (by norm_num),
    hAA 2 2 (by norm_num), hXX 2 1 (by norm_num), hm 1 7, hAA 1 6 (by norm_num),
    hAA 1 5 (by norm_num), hm 1 4, hAA 1 3 (by norm_num), hAA 1 2 (by norm_num), hm 0 7,
    hAA 0 6 (by norm_num), hm 0 5, hm 0 4, hAA 0 3 (by norm_num), hX, hA, hX', hA',
    mul_nonneg hX hA, mul_nonneg hX hX, mul_nonneg hA hA, mul_nonneg hX (sub_nonneg.2 hA'),
    mul_nonneg hA (sub_nonneg.2 hA'), mul_nonneg hX (sub_nonneg.2 hX'),
    mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

/-- `C_x > 0` for the first test (cleared form). -/
theorem urcx_Mu0_pos {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    0 < urcxMu0 a (urcxl a) (1 + x) (urcK x a) (a + urcbp x a) (ssDg x (urcbp x a) a)
      (urcxDx x a) := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  clear hx hx2 ha ha2
  unfold urcxMu0 urcxG0 urcxC0 urcxDx urcxl urcK urcbp ssDg
  linarith only [hm 8 2, hXX 8 1 (by norm_num), hm 8 0, hm 7 2, hXX 7 1 (by norm_num),
    hm 7 0, hm 6 5,
    hm 6 4, hAA 6 3 (by norm_num), hm 6 2, hXX 6 1 (by norm_num), hm 6 0, hAA 5 6 (by norm_num),
    hm 5 5, hAA 5 4 (by norm_num), hAA 5 3 (by norm_num), hm 5 2, hXX 5 1 (by norm_num), hm 5 0,
    hAA 4 7 (by norm_num), hAA 4 6 (by norm_num), hm 4 5, hAA 4 4 (by norm_num),
    hAA 4 3 (by norm_num), hm 4 2, hXX 4 1 (by norm_num), hm 4 0, hm 3 8, hAA 3 7 (by norm_num),
    hm 3 6, hm 3 5, hAA 3 4 (by norm_num), hm 3 3, hm 3 2, hXX 3 1 (by norm_num), hm 3 0, hm 2 9,
    hm 2 8, hAA 2 7 (by norm_num), hm 2 6, hAA 2 5 (by norm_num), hAA 2 4 (by norm_num), hm 2 3,
    hm 2 2, hXX 2 1 (by norm_num), hm 1 9, hAA 1 8 (by norm_num), hAA 1 7 (by norm_num), hm 1 6,
    hAA 1 5 (by norm_num), hAA 1 4 (by norm_num), hm 1 3, hAA 1 2 (by norm_num), hm 0 9,
    hAA 0 8 (by norm_num), hAA 0 7 (by norm_num), hm 0 6, hAA 0 5 (by norm_num), hm 0 4, hm 0 3, hX,
    hA, hX', hA', mul_nonneg hX hA, mul_nonneg hX hX, mul_nonneg hA hA,
    mul_nonneg hX (sub_nonneg.2 hA'), mul_nonneg hA (sub_nonneg.2 hA'),
    mul_nonneg hX (sub_nonneg.2 hX'), mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

/-- `C > 0` for the second test (cleared form). -/
theorem urcx_Mv1_pos {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    0 < urcxMv1 a (1 + x) (urcK x a) (a + urcbp x a) (ssDg x (urcbp x a) a) := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  clear hx hx2 ha ha2
  unfold urcxMv1 urcxG1 urcK urcbp ssDg
  linarith only [hXX 7 1 (by norm_num), hm 7 0, hAA 6 3 (by norm_num), hm 6 2,
    hXX 6 1 (by norm_num),
    hm 6 0, hAA 5 4 (by norm_num), hAA 5 3 (by norm_num), hm 5 2, hXX 5 1 (by norm_num), hm 5 0,
    hm 4 5, hAA 4 4 (by norm_num), hAA 4 3 (by norm_num), hm 4 2, hXX 4 1 (by norm_num), hm 4 0,
    hm 3 6, hm 3 5, hAA 3 4 (by norm_num), hm 3 3, hm 3 2, hXX 3 1 (by norm_num), hm 3 0, hm 2 6,
    hm 2 5, hAA 2 4 (by norm_num), hm 2 3, hm 2 2, hXX 2 1 (by norm_num), hm 1 6,
    hAA 1 5 (by norm_num), hAA 1 4 (by norm_num), hm 1 3, hm 1 2, hm 0 6, hAA 0 5 (by norm_num),
    hm 0 4, hAA 0 3 (by norm_num), hX, hA, hX', hA', mul_nonneg hX hA, mul_nonneg hX hX,
    mul_nonneg hA hA, mul_nonneg hX (sub_nonneg.2 hA'), mul_nonneg hA (sub_nonneg.2 hA'),
    mul_nonneg hX (sub_nonneg.2 hX'), mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

/-- `C_x > 0` for the second test (cleared form). -/
theorem urcx_Mu1_pos {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    0 < urcxMu1 a (urcxl a) (1 + x) (urcK x a) (a + urcbp x a) (ssDg x (urcbp x a) a)
      (urcxDx x a) := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  clear hx hx2 ha ha2
  unfold urcxMu1 urcxG1 urcxC1 urcxDx urcxl urcK urcbp ssDg
  linarith only [hm 9 2, hXX 9 1 (by norm_num), hm 9 0, hm 8 4, hAA 8 3 (by norm_num), hm 8 2,
    hXX 8 1 (by norm_num), hm 8 0, hm 7 4, hAA 7 3 (by norm_num), hm 7 2, hXX 7 1 (by norm_num),
    hm 7 0, hm 6 6, hAA 6 5 (by norm_num), hm 6 4, hAA 6 3 (by norm_num), hm 6 2,
    hXX 6 1 (by norm_num), hm 6 0, hm 5 7, hm 5 6, hAA 5 5 (by norm_num), hm 5 4,
    hAA 5 3 (by norm_num), hm 5 2, hXX 5 1 (by norm_num), hm 5 0, hAA 4 8 (by norm_num), hm 4 7,
    hm 4 6, hAA 4 5 (by norm_num), hm 4 4, hAA 4 3 (by norm_num), hm 4 2, hXX 4 1 (by norm_num),
    hm 4 0, hAA 3 9 (by norm_num), hAA 3 8 (by norm_num), hm 3 7, hAA 3 6 (by norm_num),
    hAA 3 5 (by norm_num), hm 3 4, hAA 3 3 (by norm_num), hm 3 2, hXX 3 1 (by norm_num), hm 3 0,
    hAA 2 9 (by norm_num), hAA 2 8 (by norm_num), hm 2 7, hAA 2 6 (by norm_num), hm 2 5, hm 2 4,
    hAA 2 3 (by norm_num), hm 2 2, hXX 2 1 (by norm_num), hAA 1 9 (by norm_num), hm 1 8, hm 1 7,
    hAA 1 6 (by norm_num), hm 1 5, hm 1 4, hAA 1 3 (by norm_num), hm 1 2, hAA 0 9 (by norm_num),
    hm 0 8, hm 0 7, hAA 0 6 (by norm_num), hm 0 5, hAA 0 4 (by norm_num), hAA 0 3 (by norm_num), hX,
    hA, hX', hA', mul_nonneg hX hA, mul_nonneg hX hX, mul_nonneg hA hA,
    mul_nonneg hX (sub_nonneg.2 hA'), mul_nonneg hA (sub_nonneg.2 hA'),
    mul_nonneg hX (sub_nonneg.2 hX'), mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

/-- `Z > 0`, so `T_x > 0`. -/
theorem urcx_Z_pos {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    0 < urcxZ (urcxl a) (1 + x) (urcK x a) (a + urcbp x a) := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  clear hx hx2 ha ha2
  unfold urcxZ urcxl urcK urcbp
  linarith only [hXX 2 1 (by norm_num), hm 0 3, hX, hA, hX', hA', mul_nonneg hX hA,
    mul_nonneg hX hX,
    mul_nonneg hA hA, mul_nonneg hX (sub_nonneg.2 hA'), mul_nonneg hA (sub_nonneg.2 hA'),
    mul_nonneg hX (sub_nonneg.2 hX'), mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

end SmoothedOctagon

/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LargeRatio.OuterFace.Strip.Boundaries.Circuit
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LargeRatio.OuterFace.Strip.Coordinates

import LeanPool.SmoothedOctagon.Exclusion.Mixed.PolynomialGrid
import Mathlib.Tactic.ComputeDegree -- shake: keep

/-!
# Outer-strip boundary polynomials

Set `x = 12/5 + X`, `a = (22x+20+13e)/55`. The integer coefficients
below are the expansions of the actual cleared numerators at the two
beta boundaries. Their identities are proved from the factored formulas.
-/

@[expose] public section
namespace SmoothedOctagon.S0Outer.Boundaries

/-- The quantity `55 ^ 6 * 5 ^ 10` in the outer-strip boundary polynomials. -/
noncomputable def normalizationLower : ℝ := 55 ^ 6 * 5 ^ 10

/-- The quantity `numerator2 x a (5) (5 * x + 3 * (a - 1))` in the outer-strip boundary
polynomials. -/
def clearedLower2 {R : Type*} [CommRing R] (x a : R) : R :=
  numerator2 x a (5) (5 * x + 3 * (a - 1))

/-- The expression `coefficientLower2` used in the outer-strip boundary polynomials. -/
def coefficientLower2 {R : Type*} [CommRing R] (n : ℕ) (e : R) : R :=
  match n with
  | 0 => -3355007418729525000000 * e ^ 6 + 561639846028579820937500 * e ^ 5
    + 23312412624944131410312500 * e ^ 4 + 377767451944582512356375000 * e ^ 3
    + 3015314092164901322059712500 * e ^ 2 + 9752643482306990216314441000 * e
    + 685391519955626509142275600
  | 1 => 23406777620947500000000 * e ^ 6 + 1708231299732850181250000 * e ^ 5
    + 60725785805403768684375000 * e ^ 4 + 1116395452691750890449375000 * e ^ 3
    + 10553298172014386377402125000 * e ^ 2 + 40073957148036159079141800000 * e
    + 4385341951098542357281606500
  | 2 => 22173850714299375000000 * e ^ 6 + 1525415266032477828125000 * e ^ 5
    + 59760387552991525156250000 * e ^ 4 + 1349366220461381436478125000 * e ^ 3
    + 15751904079723917331545312500 * e ^ 2 + 71889293748953446351654900000 * e
    + 12819090645718915844770552500
  | 3 => 6530129560987500000000 * e ^ 6 + 598989750456179062500000 * e ^ 5
    + 29160027523266747656250000 * e ^ 4 + 873206464490540334375000000 * e ^ 3
    + 13154217603280425465950000000 * e ^ 2 + 74002993010555151505532375000 * e
    + 21824217095488254068747900000
  | 4 => 623110874343750000000 * e ^ 6 + 110502142186391210937500 * e ^ 5
    + 7602153271452860351562500 * e ^ 4 + 330389598058201027734375000 * e ^ 3
    + 6746142926204487740898437500 * e ^ 2 + 48198693890328670396776250000 * e
    + 23585845610653026279190875000
  | 5 => 7948775427785156250000 * e ^ 5 + 1027709435863880859375000 * e ^ 4
    + 73826037977908231640625000 * e ^ 3 + 2179024040950128481484375000 * e ^ 2
    + 20587555619939760488196875000 * e + 16824520296727243533293437500
  | 6 => 57917966899482421875000 * e ^ 4 + 9094379357612376953125000 * e ^ 3
    + 432685075353648556054687500 * e ^ 2 + 5760905083595615469140625000 * e
    + 8027860937050677032904687500
  | 7 => 479254453479140625000000 * e ^ 3 + 48189648970459648437500000 * e ^ 2
    + 1017015887285842931093750000 * e + 2536973358820606333031250000
  | 8 => 2296965472774628906250000 * e ^ 2 + 102640359429070856250000000 * e
    + 509753056144887098671875000
  | 9 => 4505465584237921875000000 * e + 58970849293235971093750000
  | 10 => 2989755074630671875000000
  | _ => 0

/-- The quantity `∑ i ∈ Finset.range 11, coefficientLower2 i e * X ^ i` in the outer-strip boundary
polynomials. -/
def valueLower2 {R : Type*} [CommRing R] (X e : R) : R :=
  ∑ i ∈ Finset.range 11, coefficientLower2 i e * X ^ i

theorem valueLower2_eq (X e : ℝ) :
    normalizationLower * clearedLower2 (12 / 5 + X)
      ((22 * (12 / 5 + X) + 20 + 13 * e) / 55) = valueLower2 X e := by
  simp only [valueLower2]
  change _ = ((List.range _).map (fun i ↦ coefficientLower2 i e * X ^ i)).sum
  dsimp only [List.range, List.range.loop, List.map]
  simp only [List.sum_cons, List.sum_nil, add_zero, coefficientLower2]
  unfold normalizationLower clearedLower2 numerator2 cleared
  dsimp only
  ring

/-- The quantity `numeratorT x a (5) (5 * x + 3 * (a - 1))` in the outer-strip boundary
polynomials. -/
def clearedLowerT {R : Type*} [CommRing R] (x a : R) : R :=
  numeratorT x a (5) (5 * x + 3 * (a - 1))

/-- The expression `coefficientLowerT` used in the outer-strip boundary polynomials. -/
def coefficientLowerT {R : Type*} [CommRing R] (n : ℕ) (e : R) : R :=
  match n with
  | 0 => -14195463310367722500000 * e ^ 6 - 547493322598197793187500 * e ^ 5
    - 6214265327134767908687500 * e ^ 4 - 5524340929241179833450000 * e ^ 3
    + 268741297675222306703372500 * e ^ 2 + 1099026642878640519054255400 * e
    + 157743184535821881978905040
  | 1 => -21065439641884218750000 * e ^ 6 - 1065046816913333946250000 * e ^ 5
    - 14387821415973749729375000 * e ^ 4 + 2230859526605652566000000 * e ^ 3
    + 1065684679422510499609725000 * e ^ 2 + 4669255112691268935155905000 * e
    + 882277154626884703672862100
  | 2 => -10844864204230875000000 * e ^ 6 - 788776596041902040625000 * e ^ 5
    - 13297320042868115312500000 * e ^ 4 + 26040337645483306169375000 * e ^ 3
    + 1766691422893119582864062500 * e ^ 2 + 8540567415518368339449860000 * e
    + 2192534859522834247587088500
  | 3 => -2313137347480781250000 * e ^ 6 - 276713665466501656250000 * e ^ 5
    - 6232845956578535937500000 * e ^ 4 + 33123827786637802500000000 * e ^ 3
    + 1604314847007125890780000000 * e ^ 2 + 8850833240395340404714075000 * e
    + 3226833385831431664799060000
  | 4 => -171932444957812500000 * e ^ 6 - 45503852818319492187500 * e ^ 5
    - 1544729845853906054687500 * e ^ 4 + 19058954942796766562500000 * e ^ 3
    + 874677294201444033117187500 * e ^ 2 + 5745000505085406314340500000 * e
    + 3116867901014474262701975000
  | 5 => -2750015833073437500000 * e ^ 5 - 187597702963820703125000 * e ^ 4
    + 5717615414188490312500000 * e ^ 3 + 293603857771538861421875000 * e ^ 2
    + 2430581214957129027722500000 * e + 2052560870823925994450187500
  | 6 => -8267122079455078125000 * e ^ 4 + 867030572501452734375000 * e ^ 3
    + 59297965102551024179687500 * e ^ 2 + 672714075095607091421875000 * e
    + 926236281329494042782187500
  | 7 => 52263369360210937500000 * e ^ 3 + 6586313392243406250000000 * e ^ 2
    + 117878196184093059000000000 * e + 281065444563879151618750000
  | 8 => 307497555431472656250000 * e ^ 2 + 11907282276882269062500000 * e
    + 54676076623259692046875000
  | 9 => 529917640074590625000000 * e + 6146303862058767343750000
  | 10 => 303114258719971875000000
  | _ => 0

/-- The quantity `∑ i ∈ Finset.range 11, coefficientLowerT i e * X ^ i` in the outer-strip boundary
polynomials. -/
def valueLowerT {R : Type*} [CommRing R] (X e : R) : R :=
  ∑ i ∈ Finset.range 11, coefficientLowerT i e * X ^ i

theorem valueLowerT_eq (X e : ℝ) :
    normalizationLower * clearedLowerT (12 / 5 + X)
      ((22 * (12 / 5 + X) + 20 + 13 * e) / 55) = valueLowerT X e := by
  simp only [valueLowerT]
  change _ = ((List.range _).map (fun i ↦ coefficientLowerT i e * X ^ i)).sum
  dsimp only [List.range, List.range.loop, List.map]
  simp only [List.sum_cons, List.sum_nil, add_zero, coefficientLowerT]
  unfold normalizationLower clearedLowerT numeratorT cleared
  dsimp only
  ring

/-- The quantity `numerator8 x a (5) (5 * x + 3 * (a - 1))` in the outer-strip boundary
polynomials. -/
def clearedLower8 {R : Type*} [CommRing R] (x a : R) : R :=
  numerator8 x a (5) (5 * x + 3 * (a - 1))

/-- The expression `coefficientLower8` used in the outer-strip boundary polynomials. -/
def coefficientLower8 {R : Type*} [CommRing R] (n : ℕ) (e : R) : R :=
  match n with
  | 0 => -200214077008060830000000 * e ^ 6 - 7312435955064940753625000 * e ^ 5
    - 71094552140936163339500000 * e ^ 4 + 168952103587359919762650000 * e ^ 3
    + 5384853093650480940752405000 * e ^ 2 + 19112770189413331025634525200 * e
    + 1261535830644725346940463520
  | 1 => -287831139987885000000000 * e ^ 6 - 13967536173492433707500000 * e ^ 5
    - 159426830425349268575625000 * e ^ 4 + 780580241293290344161125000 * e ^ 3
    + 20633879134457707970804550000 * e ^ 2 + 80451589670706199037685840000 * e
    + 9018419936391667979769909800
  | 2 => -144867654449085750000000 * e ^ 6 - 10220497180225413168750000 * e ^ 5
    - 143137064722348545468750000 * e ^ 4 + 1301269890743119782639375000 * e ^ 3
    + 33271105571962109781434375000 * e ^ 2 + 146073441849038978692474680000 * e
    + 26367710299416621126112413000
  | 3 => -30304565223465000000000 * e ^ 6 - 3550123235563298875000000 * e ^ 5
    - 65020437191365388281250000 * e ^ 4 + 1090833177931977169218750000 * e ^ 3
    + 29551263705366050975421250000 * e ^ 2 + 150571262854080707353369850000 * e
    + 43547811474737737897630280000
  | 4 => -2206274058787500000000 * e ^ 6 - 576743092578429765625000 * e ^ 5
    - 15433100217354076562500000 * e ^ 4 + 510905576286348762187500000 * e ^ 3
    + 15837616497507656435796875000 * e ^ 2 + 97410401146386832431564000000 * e
    + 45616511725083463259152550000
  | 5 => -34136299585110937500000 * e ^ 5 - 1736640599788458203125000 * e ^ 4
    + 135477083427710477578125000 * e ^ 3 + 5249531330447987051218750000 * e ^ 2
    + 41154151040436446471923750000 * e + 31742298934207881120938375000
  | 6 => -63778135360113281250000 * e ^ 4 + 18952049060376854296875000 * e ^ 3
    + 1051255862616105653203125000 * e ^ 2 + 11393447263782588035281250000 * e
    + 14851580350671236126191875000
  | 7 => 1081485701291531250000000 * e ^ 3 + 116232648403214535156250000 * e ^ 2
    + 1999786843040277398250000000 * e + 4611830326345271619012500000
  | 8 => 5423719058046351562500000 * e ^ 2 + 202555466334846669687500000 * e
    + 910131159717225080593750000
  | 9 => 9045134451100068750000000 * e + 103212123420446971562500000
  | 10 => 5116781245282368750000000
  | _ => 0

/-- The quantity `∑ i ∈ Finset.range 11, coefficientLower8 i e * X ^ i` in the outer-strip boundary
polynomials. -/
def valueLower8 {R : Type*} [CommRing R] (X e : R) : R :=
  ∑ i ∈ Finset.range 11, coefficientLower8 i e * X ^ i

theorem valueLower8_eq (X e : ℝ) :
    normalizationLower * clearedLower8 (12 / 5 + X)
      ((22 * (12 / 5 + X) + 20 + 13 * e) / 55) = valueLower8 X e := by
  simp only [valueLower8]
  change _ = ((List.range _).map (fun i ↦ coefficientLower8 i e * X ^ i)).sum
  dsimp only [List.range, List.range.loop, List.map]
  simp only [List.sum_cons, List.sum_nil, add_zero, coefficientLower8]
  unfold normalizationLower clearedLower8 numerator8 cleared
  dsimp only
  ring

/-- The quantity `55 ^ 6 * 5 ^ 18` in the outer-strip boundary polynomials. -/
noncomputable def normalizationUpper : ℝ := 55 ^ 6 * 5 ^ 18

private theorem map_cleared_boundary {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e1 e2 e3 e4 c1 c2 c3 x a : R) :
    f (cleared e1 e2 e3 e4 c1 c2 c3 x a (S0Central.gapDenominator x)
      (S0Central.betaNumerator x a)) =
      cleared (f e1) (f e2) (f e3) (f e4) (f c1) (f c2) (f c3) (f x) (f a)
        (S0Central.gapDenominator (f x)) (S0Central.betaNumerator (f x) (f a)) := by
  simp only [cleared, S0Central.betaNumerator, S0Central.gapDenominator,
    map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]

/-- The factored upper-boundary numerator has degree at most 18 in the horizontal variable
and at most six in the displacement. Compare it with the coefficient table on this grid. -/
private theorem valueUpper_eq_of_grid (e1 e2 e3 e4 c1 c2 c3 : ℝ)
    (coefficient : ℕ → ℝ → ℝ) (polynomial : ℕ → Polynomial ℝ)
    (degreeCoefficient : ∀ i, (polynomial i).natDegree ≤ 6)
    (evalCoefficient : ∀ i z, (polynomial i).eval z = coefficient i z)
    (samples : ∀ (i : Fin 19) (j : Fin 7),
      let x := 12 / 5 + (i.val : ℝ)
      let a := (22 * x + 20 + 13 * (j.val : ℝ)) / 55
      normalizationUpper * cleared e1 e2 e3 e4 c1 c2 c3 x a
        (S0Central.gapDenominator x) (S0Central.betaNumerator x a) =
          ∑ n ∈ Finset.range 19, coefficient n (j.val : ℝ) * (i.val : ℝ) ^ n)
    (X e : ℝ) :
    let x := 12 / 5 + X
    let a := (22 * x + 20 + 13 * e) / 55
    normalizationUpper * cleared e1 e2 e3 e4 c1 c2 c3 x a
      (S0Central.gapDenominator x) (S0Central.betaNumerator x a) =
        ∑ n ∈ Finset.range 19, coefficient n e * X ^ n := by
  dsimp only
  apply PolynomialGrid.eq_of_nat_grid (first := 19) (second := 7) _ _ _ _ samples X e
  · intro e
    let x : Polynomial ℝ := Polynomial.C (12 / 5) + Polynomial.X
    let a : Polynomial ℝ := (22 * x + 20 + Polynomial.C (13 * e)) * Polynomial.C (1 / 55)
    refine ⟨Polynomial.C normalizationUpper * cleared (Polynomial.C e1) (Polynomial.C e2)
      (Polynomial.C e3) (Polynomial.C e4) (Polynomial.C c1) (Polynomial.C c2) (Polynomial.C c3)
      x a (S0Central.gapDenominator x) (S0Central.betaNumerator x a), ?_, ?_⟩
    · dsimp only [x, a, cleared, S0Central.gapDenominator, S0Central.betaNumerator]
      compute_degree!
    · intro z
      change (Polynomial.evalRingHom z) (Polynomial.C normalizationUpper * _) = _
      rw [map_mul, map_cleared_boundary]
      simp only [x, a, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, mul_one_div]
  · intro e
    refine ⟨∑ i ∈ Finset.range 19, Polynomial.C (coefficient i e) * Polynomial.X ^ i, ?_, ?_⟩
    · apply Nat.lt_succ_of_le
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
      intro i hi
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    · intro z
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
  · intro X
    let x : Polynomial ℝ := Polynomial.C (12 / 5 + X)
    let a : Polynomial ℝ := (22 * x + 20 + 13 * Polynomial.X) * Polynomial.C (1 / 55)
    refine ⟨Polynomial.C normalizationUpper * cleared (Polynomial.C e1) (Polynomial.C e2)
      (Polynomial.C e3) (Polynomial.C e4) (Polynomial.C c1) (Polynomial.C c2) (Polynomial.C c3)
      x a (S0Central.gapDenominator x) (S0Central.betaNumerator x a), ?_, ?_⟩
    · dsimp only [x, a, cleared, S0Central.gapDenominator, S0Central.betaNumerator]
      compute_degree!
    · intro z
      change (Polynomial.evalRingHom z) (Polynomial.C normalizationUpper * _) = _
      rw [map_mul, map_cleared_boundary]
      simp only [x, a, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, mul_one_div]
  · intro X
    refine ⟨∑ i ∈ Finset.range 19, polynomial i * Polynomial.C (X ^ i), ?_, ?_⟩
    · apply Nat.lt_succ_of_le
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
      intro i _
      exact (Polynomial.natDegree_mul_le_of_le (degreeCoefficient i)
        (Polynomial.natDegree_C _).le).trans (by norm_num : 6 + 0 ≤ 6)
    · intro z
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, evalCoefficient]

/-- The quantity `numerator2 x a (S0Central.gapDenominator x) (S0Central.betaNumerator x a)` in the
outer-strip boundary polynomials. -/
def clearedUpper2 {R : Type*} [CommRing R] (x a : R) : R :=
  numerator2 x a (S0Central.gapDenominator x) (S0Central.betaNumerator x a)

/-- The expression `coefficientUpper2` used in the outer-strip boundary polynomials. -/
def coefficientUpper2 {R : Type*} [CommRing R] (n : ℕ) (e : R) : R :=
  match n with
  | 0 => -60969206280237550291384371750000 * e ^ 6 + 2730121976787738261912194435450000
    * e ^ 5 + 148834180861282755980077512726800000 * e ^ 4
    + 2372374354253987581466964324449802500 * e ^ 3 + 16347945645796019621561132752148698000
    * e ^ 2 + 42069374312019793984866467394411638320 * e + 551068091714272592874837157200327232
  | 1 => -267844012751503022999076416562500 * e ^ 6 + 10981383155454426963844000634937500
    * e ^ 5 + 735000226924758402050276089990500000 * e ^ 4
    + 13176755633709805403993497468153625000 * e ^ 3 + 99733535542472240909035834310348245000
    * e ^ 2 + 278580789941013944372508476113090670100 * e + 6497260414593376681569889560465799440
  | 2 => -657196452893216807566433831250000 * e ^ 6 + 15908692009792570120395011141250000
    * e ^ 5 + 1625848329567055825439129557886250000 * e ^ 4
    + 33652622456827641739650830472311562500 * e ^ 3
    + 282371683690410520037538277608019125000 * e ^ 2
    + 860977436240241197727156809929646719500 * e + 35551550615664532810445309944852810600
  | 3 => -1048512361004397172984490000000000 * e ^ 6 + 6673100414984597181562786581250000
    * e ^ 5 + 2136757101885181559936155651456250000 * e ^ 4
    + 52529754351740394868803081957621875000 * e ^ 3
    + 493036522533986876542197212834995000000 * e ^ 2
    + 1650716348895610079999556534319095150000 * e + 114749214358844025382296737855793983000
  | 4 => -1118876092258721379135779687500000 * e ^ 6 - 9368400140889328383499202031250000
    * e ^ 5 + 1861734575713239775960469852843750000 * e ^ 4
    + 56143262485371831456026949032734375000 * e ^ 3
    + 594730102442774544723012116980912500000 * e ^ 2
    + 2200336155946773589738900589883055375000 * e + 244536232258415216668765581306075700000
  | 5 => -817731064527169334298620703125000 * e ^ 6 - 16891945549686508972609655234375000
    * e ^ 5 + 1133674462166085671563444257187500000 * e ^ 4
    + 43585317567921811325757127331281250000 * e ^ 3
    + 525864087047127539306517134511959375000 * e ^ 2
    + 2165053427355661417030807255106952750000 * e + 368484356397038702330382754546001150000
  | 6 => -417284831640863682520984375000000 * e ^ 6 - 13364927559046782357949710156250000
    * e ^ 5 + 494185681197752210182343892187500000 * e ^ 4
    + 25420799007353353776308043187109375000 * e ^ 3
    + 352722691150242989617259567477984375000 * e ^ 2
    + 1629059951769407467895222439492470000000 * e + 410568715491965531688912205676538000000
  | 7 => -150018584038912111571445312500000 * e ^ 6 - 6609500978812249726133503906250000
    * e ^ 5 + 154698643740111259651377632812500000 * e ^ 4
    + 11353555999002187143072291437500000000 * e ^ 3
    + 183123433745256723075880408036328125000 * e ^ 2
    + 957732905870597118164553145989040625000 * e + 348480399997459506216114369209082500000
  | 8 => -37820797309161442716308593750000 * e ^ 6 - 2216777122917185837077773437500000
    * e ^ 5 + 34081669073194311398381601562500000 * e ^ 4
    + 3917643430999521996887080141601562500 * e ^ 3 + 74377718354860569384466496263671875000
    * e ^ 2 + 445515285356605946053686909231328125000 * e + 229788756792196987766574345839756250000
  | 9 => -6537166617293154700317382812500 * e ^ 6 - 514539782021460149196899414062500 * e ^ 5
    + 4958648404287846915031835937500000 * e ^ 4 + 1044802204215195500850835693359375000
    * e ^ 3 + 23711925499098719008429278828125000000 * e ^ 2
    + 164959310432446253996062778017773437500 * e + 119156482630390131614824420149062500000
  | 10 => -736453218300724812011718750000 * e ^ 6 - 81645947634566323302734375000000 * e ^ 5
    + 383642549507635976752441406250000 * e ^ 4 + 213610590918007049041637133789062500
    * e ^ 3 + 5913141071097678429413712070312500000 * e ^ 2
    + 48628984799623200463541628878320312500 * e + 48886349499429548125412188073671875000
  | 11 => -48565686578937353515625000000 * e ^ 6 - 8460742895471067690429687500000 * e ^ 5
    - 5653750086934650358886718750000 * e ^ 4 + 32869136155336706848927001953125000 * e ^ 3
    + 1141083179392215613700523583984375000 * e ^ 2 + 11351554027873470623373486837890625000
    * e + 15877814536829944163257256123828125000
  | 12 => -1416062733534667968750000000 * e ^ 6 - 515651771365454077148437500000 * e ^ 5
    - 4513952512518324084472656250000 * e ^ 4 + 3682141550459503887475585937500000 * e ^ 3
    + 166999367488552102823690185546875000 * e ^ 2 + 2073135404268206600377661074218750000
    * e + 4061837298422462964643715597656250000
  | 13 => -13989454917007324218750000000 * e ^ 5 - 415840027990890991210937500000 * e ^ 4
    + 283176552559018884460449218750000 * e ^ 3 + 17912925986268529992724609375000000 * e ^ 2
    + 290093390928475833203248046875000000 * e + 808895219576580365873891757812500000
  | 14 => -13621807195927734375000000000 * e ^ 4 + 13346145768056768798828125000000 * e ^ 3
    + 1327579518566134381958007812500000 * e ^ 2 + 30045711658839563709902343750000000 * e
    + 122837490406420779889592773437500000
  | 15 => 289912335796230468750000000000 * e ^ 3 + 60714130175375225097656250000000 * e ^ 2
    + 2171288858430217808369140625000000 * e + 13743652427134952201085937500000000
  | 16 => 1290210537581367187500000000000 * e ^ 2 + 97791944913631467382812500000000 * e
    + 1068046726226108871816406250000000
  | 17 => 2067716348938195312500000000000 * e + 51492902118354700781250000000000
  | 18 => 1160074555945593750000000000000
  | _ => 0

/-- The quantity `∑ i ∈ Finset.range 19, coefficientUpper2 i e * X ^ i` in the outer-strip boundary
polynomials. -/
def valueUpper2 {R : Type*} [CommRing R] (X e : R) : R :=
  ∑ i ∈ Finset.range 19, coefficientUpper2 i e * X ^ i

private theorem map_coefficientUpper2 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) (e : R) :
    f (coefficientUpper2 n e) = coefficientUpper2 n (f e) := by
  cases n with
  | zero => simp only [coefficientUpper2, map_add, map_mul, map_pow, map_neg, map_ofNat]
  | succ n =>
    unfold coefficientUpper2
    split <;> simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero]

/-- The nineteen grid rows can be checked in three consecutive blocks. -/
private theorem outerStrip_row_blocks {P : Fin 19 → Prop}
    (first : ∀ i : Fin 6, P (Fin.castAdd 13 i))
    (middle : ∀ i : Fin 6, P (Fin.natAdd 6 (Fin.castAdd 7 i)))
    (last : ∀ i : Fin 7, P (Fin.natAdd 6 (Fin.natAdd 6 i))) :
    ∀ i, P i := by
  intro i
  refine Fin.addCases (m := 6) (n := 13) (motive := P) first ?_ i
  intro j
  exact Fin.addCases (m := 6) (n := 7) (motive := fun k ↦ P (Fin.natAdd 6 k)) middle last j

private theorem valueUpper2_rational_rows : ∀ (i : Fin 19) (j : Fin 7),
    let x := 12 / 5 + (i.val : ℚ)
    let a := (22 * x + 20 + 13 * (j.val : ℚ)) / 55
    (55 ^ 6 * 5 ^ 18 : ℚ) * clearedUpper2 x a = valueUpper2 (i.val : ℚ) (j.val : ℚ) := by
  refine outerStrip_row_blocks ?_ ?_ ?_ <;> decide +kernel

private theorem valueUpper2_rational_samples : ∀ (i : Fin 19) (j : Fin 7),
    let x := 12 / 5 + (i.val : ℚ)
    let a := (22 * x + 20 + 13 * (j.val : ℚ)) / 55
    (55 ^ 6 * 5 ^ 18 : ℚ) * clearedUpper2 x a = valueUpper2 (i.val : ℚ) (j.val : ℚ) := by
  as_aux_lemma => exact valueUpper2_rational_rows

theorem valueUpper2_eq (X e : ℝ) :
    normalizationUpper * clearedUpper2 (12 / 5 + X)
      ((22 * (12 / 5 + X) + 20 + 13 * e) / 55) = valueUpper2 X e := by
  simp only [valueUpper2]
  unfold clearedUpper2 numerator2
  refine valueUpper_eq_of_grid 504 180 0 3528 2268 7903 (-3528) coefficientUpper2
    (fun i ↦ coefficientUpper2 i Polynomial.X) ?_ ?_ ?_ X e
  · intro i
    unfold coefficientUpper2
    split <;> compute_degree!
  · intro i z
    have h := map_coefficientUpper2 (Polynomial.evalRingHom z) i Polynomial.X
    change (coefficientUpper2 i Polynomial.X).eval z =
      coefficientUpper2 i (Polynomial.X.eval z) at h
    simpa only [Polynomial.eval_X] using h
  · intro i j
    unfold normalizationUpper
    have h := congrArg (Rat.castHom ℝ) (valueUpper2_rational_samples i j)
    dsimp only [clearedUpper2, numerator2, valueUpper2] at h ⊢
    simpa only [map_cleared_boundary, map_sum, map_mul, map_add, map_sub, map_pow, map_neg,
      map_natCast, map_ofNat,
      map_one, map_zero, map_div₀, map_coefficientUpper2] using h

/-- The quantity `numeratorT x a (S0Central.gapDenominator x) (S0Central.betaNumerator x a)` in the
outer-strip boundary polynomials. -/
def clearedUpperT {R : Type*} [CommRing R] (x a : R) : R :=
  numeratorT x a (S0Central.gapDenominator x) (S0Central.betaNumerator x a)

/-- The expression `coefficientUpperT` used in the outer-strip boundary polynomials. -/
def coefficientUpperT {R : Type*} [CommRing R] (n : ℕ) (e : R) : R :=
  match n with
  | 0 => -130031698860444562223891403750000 * e ^ 6 - 3634263854684389755137342219875000
    * e ^ 5 - 27051992646168877097803055255500000 * e ^ 4
    + 74112305668234342181211521137837500 * e ^ 3 + 1590341260062577817396170444021510000
    * e ^ 2 + 4804146708380067804152016624678528400 * e + 433004955679270188741402042020387520
  | 1 => -559694691577638418368882676562500 * e ^ 6 - 16762219196301248205188104257812500
    * e ^ 5 - 126432548430355964544973989708750000 * e ^ 4
    + 564403436452616640881724762263250000 * e ^ 3 + 10332567273626580531396037407483175000
    * e ^ 2 + 32450042070684097138389444542697625500 * e + 3423571051858000179683868199465006000
  | 2 => -1089813244010840531396582468750000 * e ^ 6 - 35242796599359377474902463475000000
    * e ^ 5 - 268924905878557973912260597750000000 * e ^ 4
    + 1830318959673763686185933882690312500 * e ^ 3 + 30854797244240759366346750338223125000
    * e ^ 2 + 101600813295507763324496226709977767500 * e + 12751751881908174661533374278252439000
  | 3 => -1269863910238244525708156250000000 * e ^ 6 - 44731889868703510476236134281250000
    * e ^ 5 - 344536028728465011061298347562500000 * e ^ 4
    + 3460873010256363281303405511903125000 * e ^ 3 + 56305641668017017047002062912762500000
    * e ^ 2 + 196107246094793315108757908970362500000 * e + 29935559707196688502571530931929215000
  | 4 => -986349757237067541461761718750000 * e ^ 6 - 38244084684174580865610216406250000
    * e ^ 5 - 296463201246030300096210407500000000 * e ^ 4
    + 4335626409556357429301457131921875000 * e ^ 3 + 70373299485511372274345940010375000000
    * e ^ 2 + 261681147870328634078165956314944375000 * e + 49742828432723696348903171683964000000
  | 5 => -538029179323966217416876953125000 * e ^ 6 - 23259481049912357661999062109375000
    * e ^ 5 - 180797464346817112527214716406250000 * e ^ 4
    + 3846627602883128688867228827343750000 * e ^ 3 + 63947622196448966962922742905515625000
    * e ^ 2 + 256481963101791376983738845934998750000 * e + 62050029789262255323361400143912750000
  | 6 => -211301323207889486164785156250000 * e ^ 6 - 10353168779742718287376992187500000
    * e ^ 5 - 80325709401526097148142292968750000 * e ^ 4
    + 2511023188094515265885753492578125000 * e ^ 3 + 43743270432138585758511875440859375000
    * e ^ 2 + 191420164789828933869820265742100000000 * e + 60024040661379245015124451191300000000
  | 7 => -60182334468521385298242187500000 * e ^ 6 - 3415032139895159870934199218750000
    * e ^ 5 - 26297780847884384553676660156250000 * e ^ 4
    + 1232653705604198876379574730468750000 * e ^ 3 + 22995818903766226353170238998046875000
    * e ^ 2 + 111235022000180139156148028889671875000 * e + 45862650997043569783744652031862500000
  | 8 => -12332091686222050170898437500000 * e ^ 6 - 834818783624655900981396484375000
    * e ^ 5 - 6338051837084605223357128906250000 * e ^ 4
    + 459933421370691574739517690429687500 * e ^ 3 + 9395790123265722672890342177734375000
    * e ^ 2 + 51005874027370665798779536166015625000 * e + 27958346556844724515372811349093750000
  | 9 => -1772008103405477102661132812500 * e ^ 6 - 149390499043479746160278320312500 * e ^ 5
    - 1110034981421244113993164062500000 * e ^ 4 + 130661390273974131333598535156250000
    * e ^ 3 + 2995584431672083333870802929687500000 * e ^ 2
    + 18579465691370663337160835778320312500 * e + 13660429702207499406542714278125000000
  | 10 => -169357879008856103515625000000 * e ^ 6 - 19025864777231030659179687500000 * e ^ 5
    - 137503466174941131135253906250000 * e ^ 4 + 28062309138755477495344360351562500 * e ^ 3
    + 743186083138290929553474804687500000 * e ^ 2 + 5381440962182138078420810481445312500
    * e + 5351138200539217068918240023828125000
  | 11 => -9657634055925781250000000000 * e ^ 6 - 1633562920540333618164062500000 * e ^ 5
    - 11501450996688281896972656250000 * e ^ 4 + 4477611883389453056602783203125000 * e ^ 3
    + 142044039657508436989509033203125000 * e ^ 2 + 1233500630148070084513785947265625000
    * e + 1674329162995684145300872548828125000
  | 12 => -248210639567871093750000000 * e ^ 6 - 84792085371631713867187500000 * e ^ 5
    - 602601694967524719238281250000 * e ^ 4 + 513952732893460448046875000000000 * e ^ 3
    + 20513961668632925823138427734375000 * e ^ 2 + 221195859078745003131665136718750000 * e
    + 415029144008742382189598613281250000
  | 13 => -2010771868923339843750000000 * e ^ 5 - 17608120406847534179687500000 * e ^ 4
    + 40062132208004234802246093750000 * e ^ 3 + 2165175099742738230468750000000000 * e ^ 2
    + 30404841593922424109228515625000000 * e + 80367694509189006696753710937500000
  | 14 => -241472935107421875000000000 * e ^ 4 + 1895547424034459228515625000000 * e ^ 3
    + 157587490941899346313476562500000 * e ^ 2 + 3095875571346063616601562500000000 * e
    + 11889718142646209632260742187500000
  | 15 => 41007719668652343750000000000 * e ^ 3 + 7070167669353781738281250000000 * e ^ 2
    + 220161047046338214501953125000000 * e + 1296896623526072812031250000000000
  | 16 => 147382537003710937500000000000 * e ^ 2 + 9767571559095657226562500000000 * e
    + 98243915191758332519531250000000
  | 17 => 203615187663164062500000000000 * e + 4613890781274457031250000000000
  | 18 => 101139247909218750000000000000
  | _ => 0

/-- The quantity `∑ i ∈ Finset.range 19, coefficientUpperT i e * X ^ i` in the outer-strip boundary
polynomials. -/
def valueUpperT {R : Type*} [CommRing R] (X e : R) : R :=
  ∑ i ∈ Finset.range 19, coefficientUpperT i e * X ^ i

private theorem map_coefficientUpperT {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) (e : R) :
    f (coefficientUpperT n e) = coefficientUpperT n (f e) := by
  cases n with
  | zero => simp only [coefficientUpperT, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  | succ n =>
    unfold coefficientUpperT
    split <;> simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero]

private theorem valueUpperT_rational_rows : ∀ (i : Fin 19) (j : Fin 7),
    let x := 12 / 5 + (i.val : ℚ)
    let a := (22 * x + 20 + 13 * (j.val : ℚ)) / 55
    (55 ^ 6 * 5 ^ 18 : ℚ) * clearedUpperT x a = valueUpperT (i.val : ℚ) (j.val : ℚ) := by
  refine outerStrip_row_blocks ?_ ?_ ?_ <;> decide +kernel

private theorem valueUpperT_rational_samples : ∀ (i : Fin 19) (j : Fin 7),
    let x := 12 / 5 + (i.val : ℚ)
    let a := (22 * x + 20 + 13 * (j.val : ℚ)) / 55
    (55 ^ 6 * 5 ^ 18 : ℚ) * clearedUpperT x a = valueUpperT (i.val : ℚ) (j.val : ℚ) := by
  as_aux_lemma => exact valueUpperT_rational_rows

theorem valueUpperT_eq (X e : ℝ) :
    normalizationUpper * clearedUpperT (12 / 5 + X)
      ((22 * (12 / 5 + X) + 20 + 13 * e) / 55) = valueUpperT X e := by
  simp only [valueUpperT]
  unfold clearedUpperT numeratorT
  refine valueUpper_eq_of_grid 56 4 56 392 336 (-189) 2352 coefficientUpperT
    (fun i ↦ coefficientUpperT i Polynomial.X) ?_ ?_ ?_ X e
  · intro i
    unfold coefficientUpperT
    split <;> compute_degree!
  · intro i z
    have h := map_coefficientUpperT (Polynomial.evalRingHom z) i Polynomial.X
    change (coefficientUpperT i Polynomial.X).eval z =
      coefficientUpperT i (Polynomial.X.eval z) at h
    simpa only [Polynomial.eval_X] using h
  · intro i j
    unfold normalizationUpper
    have h := congrArg (Rat.castHom ℝ) (valueUpperT_rational_samples i j)
    dsimp only [clearedUpperT, numeratorT, valueUpperT] at h ⊢
    simpa only [map_cleared_boundary, map_sum, map_mul, map_add, map_sub, map_pow, map_neg,
      map_natCast, map_ofNat,
      map_one, map_zero, map_div₀, map_coefficientUpperT] using h

/-- The quantity `numerator8 x a (S0Central.gapDenominator x) (S0Central.betaNumerator x a)` in the
outer-strip boundary polynomials. -/
def clearedUpper8 {R : Type*} [CommRing R] (x a : R) : R :=
  numerator8 x a (S0Central.gapDenominator x) (S0Central.betaNumerator x a)

/-- The expression `coefficientUpper8` used in the outer-strip boundary polynomials. -/
def coefficientUpper8 {R : Type*} [CommRing R] (n : ℕ) (e : R) : R :=
  match n with
  | 0 => -1810770434017327263594439092000000 * e ^ 6 - 46893375733519305403020097038575000
    * e ^ 5 - 252176428521029911989414815141300000 * e ^ 4
    + 2582017990372786460566195231474185000 * e ^ 3 + 30538559270776263440084538986053892000
    * e ^ 2 + 82718107581590808336336190920231200480 * e + 752743291079386215272031886988362368
  | 1 => -7759957385205710956394523822500000 * e ^ 6 - 214843558805965890422857490115250000
    * e ^ 5 - 1105121152780580233817190415181750000 * e ^ 4
    + 16622343244628653009854363892596250000 * e ^ 3
    + 194887129090730612462816283054445330000 * e ^ 2
    + 555290474139001274411757162825695595400 * e + 13486132214256225688203505102688108960
  | 2 => -15076079975794198076043283028125000 * e ^ 6 - 449610347957499807859419826785000000
    * e ^ 5 - 2175856899651306629407008131386250000 * e ^ 4
    + 48257497878588128095956114220110625000 * e ^ 3
    + 573094298570887699052079560904005250000 * e ^ 2
    + 1729521388608495881484994403400133683000 * e + 76191222006018854562269764384150656400
  | 3 => -17559314927779805558373628750000000 * e ^ 6 - 569028751037758200481161388675000000
    * e ^ 5 - 2529071710305072597244048551550000000 * e ^ 4
    + 84311764779556305202823923667443750000 * e ^ 3
    + 1032105726739523121693128217308030000000 * e ^ 2
    + 3323772661711127369439093198321465100000 * e + 235974428034817614911080880617316582000
  | 4 => -13654384612390187439349610937500000 * e ^ 6 - 485885708955414913282178801093750000
    * e ^ 5 - 1910990413818066435225708208625000000 * e ^ 4
    + 99526507247419579085335497426593750000 * e ^ 3
    + 1275438719582352738108881716773775000000 * e ^ 2
    + 4419637885707946814524688922792397750000 * e + 478974269314529477428144975630169800000
  | 5 => -7466804675688384518152232812500000 * e ^ 6 - 295581261508103689807677295937500000
    * e ^ 5 - 966359112863009523972444857187500000 * e ^ 4
    + 84310271545624948916231652198562500000 * e ^ 3
    + 1147795029305888216857446062567993750000 * e ^ 2
    + 4320138565997686906154873905799313500000 * e + 692842942294068639691430641738445100000
  | 6 => -2943464196140035707549464843750000 * e ^ 6 - 131791737545475681859385809375000000
    * e ^ 5 - 316821322543700979190770329687500000 * e ^ 4
    + 53045698408511678543077442746093750000 * e ^ 3
    + 778694417000783547445958657773343750000 * e ^ 2
    + 3218006457462704335163006188349380000000 * e + 748142060457276484915837119094792000000
  | 7 => -842469179274369871441445312500000 * e ^ 6 - 43609316970753782460853468750000000
    * e ^ 5 - 55140967338355109709364546875000000 * e ^ 4
    + 25274895043228020030308200687500000000 * e ^ 3
    + 406520569028244083398225126219531250000 * e ^ 2
    + 1867719714111696836551624881845756250000 * e + 620160877556370170309510453420505000000
  | 8 => -173671037038003962120117187500000 * e ^ 6 - 10710303932560852768723935546875000
    * e ^ 5 + 2794094694924147348498476562500000 * e ^ 4
    + 9203544611040696898113507197265625000 * e ^ 3 + 165140427688958950050224416167968750000
    * e ^ 2 + 855959264128149871976020303662031250000 * e + 401506618847768995358911426542462500000
  | 9 => -25132103919087005166015625000000 * e ^ 6 - 1928677900881111387090332031250000
    * e ^ 5 + 4548696660608251406903222656250000 * e ^ 4
    + 2562774938922265819802104589843750000 * e ^ 3 + 52402664081773124827580855937500000000
    * e ^ 2 + 311815587497667663046208761205859375000 * e + 205078053903108827643180743555625000000
  | 10 => -2421638632904511290283203125000 * e ^ 6 - 247615437976375391736328125000000
    * e ^ 5 + 1331552960249238465063964843750000 * e ^ 4
    + 541438321967193617230642041015625000 * e ^ 3 + 12952426560727538375705541640625000000
    * e ^ 2 + 90372910362321104905013056386328125000 * e + 83007319155722750118812482107968750000
  | 11 => -139378531189620874023437500000 * e ^ 6 - 21474308484615348349609375000000 * e ^ 5
    + 216742321679712594365234375000000 * e ^ 4 + 85242985998147507095471191406250000 * e ^ 3
    + 2468652372459516834254100683593750000 * e ^ 2 + 20738093263256404400302938660156250000
    * e + 26608006762473035499494986569531250000
  | 12 => -3619668377698242187500000000 * e ^ 6 - 1128325275857832177734375000000 * e ^ 5
    + 21167068281878668017578125000000 * e ^ 4 + 9680150055345405420458984375000000 * e ^ 3
    + 355834719998007012072800292968750000 * e ^ 2 + 3724593129508404744349810898437500000
    * e + 6714715540033043672522450164062500000
  | 13 => -27149988058971679687500000000 * e ^ 5 + 1153744053784762451171875000000 * e ^ 4
    + 748327555871588511596679687500000 * e ^ 3 + 37515716111776784494335937500000000 * e ^ 2
    + 512937580715721634364632812500000000 * e + 1317678123115503253006635390625000000
  | 14 => 26701338064628906250000000000 * e ^ 4 + 35195245902310285644531250000000 * e ^ 3
    + 2729649741607918349365234375000000 * e ^ 2 + 52340188254890200692929687500000000 * e
    + 196883367973432831829982421875000000
  | 15 => 758557229413242187500000000000 * e ^ 3 + 122520533112059811523437500000000 * e ^ 2
    + 3730729768672072804472656250000000 * e + 21635676010588804628406250000000000
  | 16 => 2557017788961796875000000000000 * e ^ 2 + 165910905316389883203125000000000 * e
    + 1648163783390710991367187500000000
  | 17 => 3466821026264578125000000000000 * e + 77732544303606912500000000000000
  | 18 => 1709474762471437500000000000000
  | _ => 0

/-- The quantity `∑ i ∈ Finset.range 19, coefficientUpper8 i e * X ^ i` in the outer-strip boundary
polynomials. -/
def valueUpper8 {R : Type*} [CommRing R] (X e : R) : R :=
  ∑ i ∈ Finset.range 19, coefficientUpper8 i e * X ^ i

private theorem map_coefficientUpper8 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) (e : R) :
    f (coefficientUpper8 n e) = coefficientUpper8 n (f e) := by
  cases n with
  | zero => simp only [coefficientUpper8, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  | succ n =>
    unfold coefficientUpper8
    split <;> simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero]

private theorem valueUpper8_rational_rows : ∀ (i : Fin 19) (j : Fin 7),
    let x := 12 / 5 + (i.val : ℚ)
    let a := (22 * x + 20 + 13 * (j.val : ℚ)) / 55
    (55 ^ 6 * 5 ^ 18 : ℚ) * clearedUpper8 x a = valueUpper8 (i.val : ℚ) (j.val : ℚ) := by
  refine outerStrip_row_blocks ?_ ?_ ?_ <;> decide +kernel

private theorem valueUpper8_rational_samples : ∀ (i : Fin 19) (j : Fin 7),
    let x := 12 / 5 + (i.val : ℚ)
    let a := (22 * x + 20 + 13 * (j.val : ℚ)) / 55
    (55 ^ 6 * 5 ^ 18 : ℚ) * clearedUpper8 x a = valueUpper8 (i.val : ℚ) (j.val : ℚ) := by
  as_aux_lemma => exact valueUpper8_rational_rows

theorem valueUpper8_eq (X e : ℝ) :
    normalizationUpper * clearedUpper8 (12 / 5 + X)
      ((22 * (12 / 5 + X) + 20 + 13 * e) / 55) = valueUpper8 X e := by
  simp only [valueUpper8]
  unfold clearedUpper8 numerator8
  refine valueUpper_eq_of_grid 1008 72 896 7056 5922 (-2618) 36848 coefficientUpper8
    (fun i ↦ coefficientUpper8 i Polynomial.X) ?_ ?_ ?_ X e
  · intro i
    unfold coefficientUpper8
    split <;> compute_degree!
  · intro i z
    have h := map_coefficientUpper8 (Polynomial.evalRingHom z) i Polynomial.X
    change (coefficientUpper8 i Polynomial.X).eval z =
      coefficientUpper8 i (Polynomial.X.eval z) at h
    simpa only [Polynomial.eval_X] using h
  · intro i j
    unfold normalizationUpper
    have h := congrArg (Rat.castHom ℝ) (valueUpper8_rational_samples i j)
    dsimp only [clearedUpper8, numerator8, valueUpper8] at h ⊢
    simpa only [map_cleared_boundary, map_sum, map_mul, map_add, map_sub, map_pow, map_neg,
      map_natCast, map_ofNat,
      map_one, map_zero, map_div₀, map_coefficientUpper8] using h

end SmoothedOctagon.S0Outer.Boundaries

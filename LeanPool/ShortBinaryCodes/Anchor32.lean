/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Proj32Defs
public import LeanPool.ShortBinaryCodes.Clique32Rows
import Mathlib.Data.Nat.Bits

/-! Reduction to fourteen anchored rows. A certificate names two small
permutations by packed digits, gives their inverses explicitly and
records a translation. Each candidate is independently checked. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Proj32

namespace Anchor

/-- Read a packed three-bit entry as a position among the six indices. -/
private def six (s : ℕ) (i : Fin 6) : Fin 6 :=
  ⟨((s >>> (3 * i.val)) % 8) % 6, Nat.mod_lt _ (by decide)⟩

/-- Read a packed five-bit entry as a position among the twenty columns. -/
private def twenty (t : ℕ) (j : Fin 20) : Fin 20 :=
  ⟨((t >>> (5 * j.val)) % 32) % 20, Nat.mod_lt _ (by decide)⟩

/-- The binary coefficient at the specified bit of the translation. -/
private def digit (t : ℕ) (i : Fin 5) : ZMod 2 := if t.testBit i.val then 1 else 0

/-- Packed forward and inverse permutations together with a translation. -/
private abbrev Witness := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Check both inverse maps and the translated coordinate identities on all twenty columns. -/
private def Stable (w : Witness) : Prop :=
  (∀ i, six w.2.1 (six w.1 i) = i) ∧
  (∀ j, twenty w.2.2.2.2 (twenty w.2.2.2.1 j) = j) ∧
  ∀ (j : Fin 20) (i : Fin 5),
    pad (model (twenty w.2.2.2.1 j)) (six w.1 i.castSucc) +
      pad (model (twenty w.2.2.2.1 j)) (six w.1 5) + digit w.2.2.1 i = model j i

private instance (w : Witness) : Decidable (Stable w) := by unfold Stable; infer_instance

/-- A table of twenty indices, stored in five-bit digits starting at
the low end. Masking each digit modulo 20 agrees with twenty. -/
private def permuteDigits (r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, t => Nat.bit (r.testBit (t % 32 % 20)) (permuteDigits r n (t >>> 5))

private theorem digit_eq (r n t i : ℕ) (h : i < n) :
    (permuteDigits r n t).testBit i =
      r.testBit (((t >>> (5 * i)) % 32) % 20) := by
  induction n generalizing i t with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [permuteDigits,Nat.testBit_bit_zero]
      rfl
    | succ i =>
      rw [permuteDigits,Nat.testBit_bit_succ,ih _ i (by omega),← Nat.shiftRight_add,
        show 5 * (i + 1) = 5 + 5 * i by omega]

/-- Complement all twenty bits when the highest bit is set. -/
private def normalized (x : ℕ) : ℕ := if x.testBit 19 then x ^^^ 1048575 else x

private theorem norm_digit (x : ℕ) (i : Fin 20) :
    (if x.testBit i.val then (1 : ZMod 2) else 0) +
        (if x.testBit 19 then 1 else 0) = if (normalized x).testBit i.val then 1 else 0 := by
  have hm : Nat.testBit 1048575 i.val = true := by
    rw [show 1048575 = (2:ℕ)^20 - 1 by decide,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true i.isLt
  cases e : x.testBit 19 <;> cases h : x.testBit i.val <;>
    simp only [normalized,e,hm,h,Nat.testBit_xor, Bool.false_eq_true,ite_true,ite_false] <;> decide

/--
A change of coordinates, translation and possible complement send the row to a listed
representative.
-/
private def Anchored (r : ℕ) : Prop :=
    ∃ (σ : Equiv.Perm (Fin 6)) (t : Vec) (τ : Equiv.Perm (Fin 20)) (b : ZMod 2) (z : ℕ),
      z ∈ Clique32.reps ∧
      (∀ j i, pad (model (τ j)) (σ (Fin.castSucc i)) + pad (model (τ j)) (σ 5) +
        t i = model j i) ∧
      ∀ j : Fin 20, (if r.testBit (τ j).val then (1 : ZMod 2) else 0) + b =
        (if z.testBit j.val then 1 else 0)

private theorem sound {w : Witness} {r : ℕ} (hw : Stable w)
    (hr : normalized (permuteDigits r 20 w.2.2.2.1) ∈ Clique32.reps) : Anchored r := by
  have hinj : Function.Injective (six w.1) :=
    Function.LeftInverse.injective (f := six w.1) (g := six w.2.1) hw.1
  have htinj : Function.Injective (twenty w.2.2.2.1) :=
    Function.LeftInverse.injective (f := twenty w.2.2.2.1) (g := twenty w.2.2.2.2) hw.2.1
  let x := permuteDigits r 20 w.2.2.2.1
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj),digit w.2.2.1,
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp htinj),if x.testBit 19 then 1 else 0,
    normalized x,hr,hw.2.2,fun j => ?_⟩
  have h := norm_digit x j
  have hj : x.testBit j.val = r.testBit (twenty w.2.2.2.1 j).val := digit_eq _ _ _ _ j.isLt
  rw [hj] at h
  exact h

/-- Group 0 of packed permutation and translation certificates. -/
private def group0 : List Witness :=
  [(181896,181896,0,775628046757751184266453157920,775628046757751184266453157920),
   (88264,144712,25,8902728408304667156982319503,200667189868077910997613227411),
   (109320,109320,20,608235492042920538097024441381,608235492042920538097024441381),
   (144712,88264,14,200667189868077910997613227411,8902728408304667156982319503),
   (153168,153168,9,773154430945681725616360030306,773154430945681725616360030306),
   (51920,115816,28,88248118839690756469799043531,203140907037986103945827077451),
   (176912,174168,31,158501138224137236663069228499,5192413253794659031384997426),
   (104784,80480,10,454849398288527561267424304228,614419108762591743778874234055),
   (174168,176912,31,5192413253794659031384997426,158501138224137236663069228499),
   (137880,119456,28,85774499415520616419461377584,164684979184521746584819944879)]

/-- Group 1 of packed permutation and translation certificates. -/
private def group1 : List Witness :=
  [(54552,140008,9,727235991617967658302358884610,657828958429572624238621491493),
   (82776,82776,10,652882290135017038489522050304,652882290135017038489522050304),
   (80480,104784,20,614419108762591743778874234055,454849398288527561267424304228),
   (119456,137880,25,164684979184521746584819944879,85774499415520616419461377584),
   (169184,169184,0,737129807538337752120868210884,737129807538337752120868210884),
   (42848,71464,14,280084095747149030408720826802,277610667687012581510443616592),
   (115816,51920,7,203140907037986103945827077451,88248118839690756469799043531),
   (47272,47272,5,458559483194453717529957339431,458559483194453717529957339431),
   (140008,54552,5,657828958429572624238621491493,727235991617967658302358884610),
   (71464,42848,7,277610667687012581510443616592,280084095747149030408720826802)]

/-- Group 2 of packed permutation and translation certificates. -/
private def group2 : List Witness :=
  [(117377,117377,20,765487575843962408145364520069,765487575843962408145364520069),
   (152769,152769,25,3792600116099145473590904339,3792600116099145473590904339),
   (173825,173825,0,615967782733190539144722618496,615967782733190539144722618496),
   (80193,80193,14,205770064612283273867017169423,205770064612283273867017169423),
   (145937,120898,20,767961117314571084018997138499,769358401589382646246486836388),
   (166097,177220,0,692562909641994452659652040769,612293822887572038356954153988),
   (119057,141891,25,45958645857087382004429176243,11344639036087249934250127984),
   (18257,83525,14,126618102127568120836587368881,207985078507705717991414542832),
   (181273,180930,31,1319169733977484480757648977,80469887831530824734735877715),
   (22681,144005,9,686378983540739337275156006182,451357915523658959652933209157)]

/-- Group 3 of packed permutation and translation certificates. -/
private def group3 : List Witness :=
  [(68377,107332,28,244187307948630445023292762700,278737345515101221185140566383),
   (139609,86787,10,499527595468038892816310736160,728510196003015768188022560992),
   (87585,137026,9,609783789440891666305479999718,457436501834400480702187676834),
   (176289,170115,31,39775097766144676156409302479,86820217961117101996251658866),
   (10977,103685,28,241713885785687527372401226186,281178202054274976078308652523),
   (99681,72388,10,420185718475012461921026968801,726068130568005464685017112583),
   (108585,47874,7,199586517405640791451284028778,169872296772908240981828548171),
   (132777,54916,7,119197859375047511216559146348,168444745338755103013914392946),
   (82153,50499,5,494580414854868071932968075525,651603250051302156305304823010),
   (13609,43205,5,417712146523494074366063510787,650627383896589070641935687751)]

/-- Group 4 of packed permutation and translation certificates. -/
private def group4 : List Witness :=
  [(120898,145937,9,769358401589382646246486836388,767961117314571084018997138499),
   (180930,181273,31,80469887831530824734735877715,1319169733977484480757648977),
   (47874,108585,28,169872296772908240981828548171,199586517405640791451284028778),
   (137026,87585,10,457436501834400480702187676834,609783789440891666305479999718),
   (178186,178186,0,770595368959302494728883441665,770595368959302494728883441665),
   (133834,119820,20,687537402719077970686907720707,611056782613876817959979061409),
   (22282,140813,25,50990196259639196963453778257,209221653898510472071152648812),
   (115018,84491,14,123989896249868308386109861203,10108063866636739706117276140),
   (152090,152090,25,82943537736610570916574350865,82943537736610570916574350865),
   (19034,115221,20,690010668864220943608416570569,448884337748731941262262867075)]

/-- Group 5 of packed permutation and translation certificates. -/
private def group5 : List Witness :=
  [(168218,172579,0,578828298140966119335936659650,734693786553716637249963262086),
   (35162,78380,14,361789269420470496069579847182,284921148401450998966260186634),
   (104994,104994,28,162451868553547752923480010221,162451868553547752923480010221),
   (165474,169492,31,42333106734980142306080146926,165971045897284963158029879918),
   (53474,136235,9,568934299370879834954050767108,655313223979418489979568097449),
   (13154,71709,10,536438406543570940221252144385,646917229588310961206267550728),
   (50730,50730,5,453726089081721903852126636265,453726089081721903852126636265),
   (143466,55315,7,121516727924247796207718845835,89294027348528130867465931118),
   (6378,46117,7,358079112495068804308375452045,288598703029841774077110890061),
   (99114,43548,5,538911759045915826349171541219,729778285023852812011139243080)]

/-- Group 6 of packed permutation and translation certificates. -/
private def group6 : List Witness :=
  [(141891,119057,28,11344639036087249934250127984,45958645857087382004429176243),
   (170115,176289,31,86820217961117101996251658866,39775097766144676156409302479),
   (86787,139609,9,728510196003015768188022560992,499527595468038892816310736160),
   (50499,82153,10,651603250051302156305304823010,494580414854868071932968075525),
   (84491,115018,28,10108063866636739706117276140,123989896249868308386109861203),
   (151691,151691,9,694003676394006874541752617056,694003676394006874541752617056),
   (165131,172236,31,240209938564341967479722293745,242644750658885125114123668015),
   (10571,78093,10,493109410575864129468698370150,416541910914052084247149190341),
   (55315,143466,25,89294027348528130867465931118,121516727924247796207718845835),
   (180307,180307,0,696477218785807819445563916322,696477218785807819445563916322)]

/-- Group 7 of packed permutation and translation certificates. -/
private def group7 : List Witness :=
  [(6931,106597,20,569975328639860944700923060265,410358294415734735400980386855),
   (131923,86108,14,356650123468312482336226062705,246355211768515290875661172114),
   (172579,168218,0,734693786553716637249963262086,578828298140966119335936659650),
   (21603,135381,25,248867357336545787673091491150,362802378806867269443152986667),
   (35491,102572,20,574922292199627848913753515144,533999860351969761596118700135),
   (69987,69987,14,317186099984457481950966759762,317186099984457481950966759762),
   (136235,53474,5,655313223979418489979568097449,568934299370879834954050767108),
   (67691,45396,5,498056299904847443197662697640,537710201085172591847555570980),
   (17067,49309,7,364070731994050514227424511404,365276034461570992332238007760),
   (41259,41259,7,319659674294853232748143135152,319659674294853232748143135152)]

/-- Group 8 of packed permutation and translation certificates. -/
private def group8 : List Witness :=
  [(177220,166097,0,612293822887572038356954153988,692562909641994452659652040769),
   (54916,132777,25,168444745338755103013914392946,119197859375047511216559146348),
   (72388,99681,20,726068130568005464685017112583,420185718475012461921026968801),
   (107332,68377,14,278737345515101221185140566383,244187307948630445023292762700),
   (119820,133834,9,611056782613876817959979061409,687537402719077970686907720707),
   (14988,100493,28,49642358309447386258737837610,127556374777233828571397011050),
   (172236,165131,31,242644750658885125114123668015,240209938564341967479722293745),
   (67404,67404,10,418905471754027151818698629286,418905471754027151818698629286),
   (169492,165474,31,165971045897284963158029879918,42333106734980142306080146926),
   (100948,100948,28,48405546846650466129751353965,48405546846650466129751353965)]

/-- Group 9 of packed permutation and translation certificates. -/
private def group9 : List Witness :=
  [(21204,132189,9,567652833431944638597490088225,489660314663324975250520869897),
   (45396,67691,10,537710201085172591847555570980,498056299904847443197662697640),
   (43548,99114,20,729778285023852812011139243080,538911759045915826349171541219),
   (86108,131923,25,246355211768515290875661172114,356650123468312482336226062705),
   (164508,164508,0,573836685965361826428921087046,573836685965361826428921087046),
   (5468,66277,14,318503826838062136041813849486,323338355316101425129677337162),
   (78380,35162,7,284921148401450998966260186634,361789269420470496069579847182),
   (9836,34581,5,413958473216949701458927982696,535346640240590552757278122121),
   (102572,35491,5,533999860351969761596118700135,574922292199627848913753515144),
   (34028,34028,7,322214056593454967788293995021,322214056593454967788293995021)]

/-- Group 10 of packed permutation and translation certificates. -/
private def group10 : List Witness :=
  [(83525,18257,19,207985078507705717991414542832,126618102127568120836587368881),
   (144005,22681,18,451357915523658959652933209157,686378983540739337275156006182),
   (43205,13609,18,650627383896589070641935687751,417712146523494074366063510787),
   (103685,10977,19,281178202054274976078308652523,241713885785687527372401226186),
   (140813,22282,19,209221653898510472071152648812,50990196259639196963453778257),
   (100493,14988,19,127556374777233828571397011050,49642358309447386258737837610),
   (17613,17613,18,492133544430365127442828371139,492133544430365127442828371139),
   (78093,10571,18,416541910914052084247149190341,493109410575864129468698370150),
   (115221,19034,18,448884337748731941262262867075,690010668864220943608416570569),
   (14421,14421,19,128793259291375639971542706733,128793259291375639971542706733)]

/-- Group 11 of packed permutation and translation certificates. -/
private def group11 : List Witness :=
  [(135381,21603,19,362802378806867269443152986667,248867357336545787673091491150),
   (34581,9836,18,535346640240590552757278122121,413958473216949701458927982696),
   (71709,13154,18,646917229588310961206267550728,536438406543570940221252144385),
   (132189,21204,18,489660314663324975250520869897,567652833431944638597490088225),
   (49309,17067,19,365276034461570992332238007760,364070731994050514227424511404),
   (8989,8989,19,320864969900184915499843922380,320864969900184915499843922380),
   (46117,6378,19,288598703029841774077110890061,358079112495068804308375452045),
   (106597,6931,18,410358294415734735400980386855,569975328639860944700923060265),
   (5797,5797,18,530399676975962265058419024936,530399676975962265058419024936),
   (66277,5468,19,323338355316101425129677337162,318503826838062136041813849486)]

/-- The ordered groups of certificates for the anchor reduction. -/
private def groups : List (List Witness) := [group0,group1,group2,group3,group4,group5,group6,
    group7,group8,group9,group10,group11]

/-- All anchor certificates in their lookup order. -/
private def moves := groups.flatten

private theorem all_stable : ∀ w ∈ moves, Stable w := by
  have h0 : group0.all (fun w => decide (Stable w)) = true := by decide +kernel
  have h1 : group1.all (fun w => decide (Stable w)) = true := by decide +kernel
  have h2 : group2.all (fun w => decide (Stable w)) = true := by decide +kernel
  have h3 : group3.all (fun w => decide (Stable w)) = true := by decide +kernel
  have h4 : group4.all (fun w => decide (Stable w)) = true := by decide +kernel
  have h5 : group5.all (fun w => decide (Stable w)) = true := by decide +kernel
  have h6 : group6.all (fun w => decide (Stable w)) = true := by decide +kernel
  have h7 : group7.all (fun w => decide (Stable w)) = true := by decide +kernel
  have h8 : group8.all (fun w => decide (Stable w)) = true := by decide +kernel
  have h9 : group9.all (fun w => decide (Stable w)) = true := by decide +kernel
  have h10 : group10.all (fun w => decide (Stable w)) = true := by decide +kernel
  have h11 : group11.all (fun w => decide (Stable w)) = true := by decide +kernel
  have h : moves.all (fun w => decide (Stable w)) = true := by
    simp only [moves,groups,List.all_flatten,List.all_cons,List.all_nil,Bool.true_and,
      h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

/-- Look up a certificate by its group and position within that group. -/
private def moveAt (k : ℕ) : Option Witness :=
  match groups[k / 10]? with
  | none => none
  | some ws => ws[k % 10]?

private theorem included {k : ℕ} {w : Witness} (h : moveAt k = some w) : w ∈ moves := by
  unfold moveAt at h
  split at h
  next => contradiction
  next ws hw => exact List.mem_flatten.mpr ⟨ws,List.mem_of_getElem? hw,List.mem_of_getElem? h⟩

/-- Check whether normalizing the row after the indexed move gives a listed representative. -/
private def certifies (r k : ℕ) : Bool :=
  match moveAt k with
  | some w => Clique32.reps.contains (normalized (permuteDigits r 20 w.2.2.2.1))
  | none => false

/-- Check the indicated move for each remaining row, failing if an index is missing. -/
private def validRows : List ℕ → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | r::rs, k::ks => certifies r k && validRows rs ks

private theorem row_sound (r k : ℕ) (h : certifies r k = true) : Anchored r := by
  unfold certifies at h
  split at h
  next w hw =>
    apply sound (all_stable w (included hw))
    exact List.contains_iff_mem.mp h
  next => contradiction

private theorem sound_list (rs ks : List ℕ) (h : validRows rs ks = true)
    (r : ℕ) (hr : r ∈ rs) : Anchored r := by
  induction rs generalizing ks with
  | nil => contradiction
  | cons x xs ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      rw [validRows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hr with rfl | hr
      · exact row_sound r k h.1
      · exact ih ks h.2 hr

/-- Indices of the anchor moves for rows in table part 0. -/
private def cert0 : List ℕ :=
  [0,0,69,69,83,0,0,37,0,0,0,0,22,11,11,0,0,0,4,78,73,4,0,33,0,61,34,116,8,34,119,53,52,16,69,13,69,
    65,65,65,23,4,10,4,10,4,69,57,69,69,95,69,65,33,65,65,115,65]

private theorem ok0 : validRows (Clique32.part0.flatMap Prod.snd) cert0 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 1. -/
private def cert1 : List ℕ :=
  [96,57,4,58,60,1,0,5,1,5,4,53,37,4,65,4,65,36,37,9,58,99,4,4,53,103,4,4,41,21,44,80,44,80,22,72,
    22,72,14,50,50,14,25,25,94,94]

private theorem ok1 : validRows (Clique32.part1.flatMap Prod.snd) cert1 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 2. -/
private def cert2 : List ℕ :=
  [47,19,22,22,22,22,47,83,7,46,64,47,83,60,35,81,6,22,66,109,5,22,22,22,68,79,32,32,51,95,66,111,
    118,61,111,13,26,23,83,34,19,50,50,1,54,54,93,27,9,95,55]

private theorem ok2 : validRows (Clique32.part2.flatMap Prod.snd) cert2 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 3. -/
private def cert3 : List ℕ :=
  [6,105,50,66,64,26,67,27,5,95,50,50,27,79,50,50,73,107,46,117,107,6,8,6,34,45,45,45,45,39,39,39,
    39,103,64,59,59,59,115,5,59,107,78,107,107,107,26,24,24,66,52,24,24,71,27,89,88,16]

private theorem ok3 : validRows (Clique32.part3.flatMap Prod.snd) cert3 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 4. -/
private def cert4 : List ℕ :=
  [78,85,3,86,47,111,46,111,111,111,16,8,30,53,9,115,23,75,52,73,11,14,14,10,46,58,10,10,27,71,11,
    11,71,11,11,81,7,7,85,7,17,95,17,3,66,46,1,119,11,34,11,18,27,18,11]

private theorem ok4 : validRows (Clique32.part4.flatMap Prod.snd) cert4 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 5. -/
private def cert5 : List ℕ :=
  [38,11,11,38,2,2,2,12,115,109,12,49,49,106,106,74,8,85,74,74,74,10,54,10,54,92,92,53,92,64,92,36,
    42,78,79,10,77,77,77,9,109,77,10,10,10,66,10,100,58,75,15,34,33]

private theorem ok5 : validRows (Clique32.part5.flatMap Prod.snd) cert5 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 6. -/
private def cert6 : List ℕ :=
  [46,66,112,112,37,112,68,112,6,71,27,5,99,104,29,29,29,61,29,8,37,9,51,95,79,58,57,19,34,29,90,90,
    29,49,60,49,88,49,49,16,75,80,80,80,80,14,14,7,7,7,40]

private theorem ok6 : validRows (Clique32.part6.flatMap Prod.snd) cert6 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 7. -/
private def cert7 : List ℕ :=
  [57,48,80,84,64,84,80,14,14,23,99,14,14,21,87,42,23,75,41,86,104,14,85,113,53,93,106,106,41,1,7,
    21,7,51,7,7,5,110,7,7,98,98,104,86,48,105,1,13,20,73,15,105]

private theorem ok7 : validRows (Clique32.part7.flatMap Prod.snd) cert7 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 8. -/
private def cert8 : List ℕ :=
  [116,68,33,119,13,70,70,118,118,36,8,49,56,1,6,54,54,86,54,54,109,97,97,97,52,100,97,96,37,5,99,
    54,95,51,19,30,28,13,14,27,10,9,13,52,9,117,58,117,93,117,117,61,81]

private theorem ok8 : validRows (Clique32.part8.flatMap Prod.snd) cert8 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 9. -/
private def cert9 : List ℕ :=
  [73,113,19,113,113,113,108,48,108,108,108,99,58,30,12,2,15,15,3,3,79,78,29,85,16,116,76,30,76,76,
    76,116,90,90,90,41,90,56,104,89,56,56,56,70,42,70,70,70,28,36,44,44,71,44,44,3,89,71,31,68]

private theorem ok9 : validRows (Clique32.part9.flatMap Prod.snd) cert9 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 10. -/
private def cert10 : List ℕ :=
  [3,43,85,1,71,25,3,25,58,25,25,31,31,75,31,46,31,30,115,35,35,1,35,95,35,31,18,31,18,31,15,38,31,
    5,31,38,26,2,27,68,103,109,73,110,26,6,47,70,46,1,115]

private theorem ok10 : validRows (Clique32.part10.flatMap Prod.snd) cert10 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 11. -/
private def cert11 : List ℕ :=
  [43,36,43,75,56,64,56,55,55,55,83,55,68,43,43,76,76,42,103,26,15,43,43,43,43,104,66,46,105,13,45,
    45,113,113,8,46,115,114,39,26,61,59,103,100,87,27,87,87,87,13]

private theorem ok11 : validRows (Clique32.part11.flatMap Prod.snd) cert11 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 12. -/
private def cert12 : List ℕ :=
  [24,101,24,101,78,91,9,27,98,91,3,97,60,71,87,47,87,16,73,91,91,91,47,91,28,88,30,9,114,44,40,93,
    96,44,40,40,35,15,5,25,44,9,15,75,25,25,81,9,99,29,29,41,86,25,42,100]

private theorem ok12 : validRows (Clique32.part12.flatMap Prod.snd) cert12 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 13. -/
private def cert13 : List ℕ :=
  [112,86,102,102,48,88,21,21,45,81,23,110,35,19,35,42,51,39,39,35,59,59,35,100,103,93,41,21,20,20,
    24,24,116,114,20,92,102,102,92,74,77,16,28,13,3,111,111,74,74,45,8,45,49,119,100,49]

private theorem ok13 : validRows (Clique32.part13.flatMap Prod.snd) cert13 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 14. -/
private def cert14 : List ℕ :=
  [39,55,55,39,30,15,55,59,23,55,55,12,107,107,12,93,48,8,51,104,17,12,12,12,17,21,112,112,82,82,
    114,115,17,81,28,1,8,39,24,24,19,100,95,48,93,12,77,77,87,87]

private theorem ok14 : validRows (Clique32.part14.flatMap Prod.snd) cert14 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 15. -/
private def cert15 : List ℕ :=
  [105,85,92,104,110,82,41,82,28,17,91,91,17,114,81,21,83,41,16,18,8,36,28,16,8,11,16,89,19,37,78,
    28,119,84,84,84,84,18,18,18,119,42,18,38,38,38,110,38,85,41,30,2,2,2,2]

private theorem ok15 : validRows (Clique32.part15.flatMap Prod.snd) cert15 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 16. -/
private def cert16 : List ℕ :=
  [106,106,106,96,106,21,21,88,110,18,109,1,119,53,116,38,2,117,2,117,67,67,23,67,48,67,18,20,2,2,2,
    18,100,60,97,67,67,97,109,73,13,75,33,41,83,42,23,79]

private theorem ok16 : validRows (Clique32.part16.flatMap Prod.snd) cert16 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 17. -/
private def cert17 : List ℕ :=
  [118,36,81,118,118,118,1,86,32,32,32,32,105,88,101,13,101,101,101,79,114,34,98,98,98,98,99,64,57,
    96,16,19,51,6,7,34,19,17,6,28,81,33,108,101,68,101,94,15,78,94,94,94,9,32,32,5,29,3]

private theorem ok17 : validRows (Clique32.part17.flatMap Prod.snd) cert17 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 18. -/
private def cert18 : List ℕ :=
  [72,51,72,96,72,72,90,90,5,37,90,94,21,91,51,48,15,30,110,5,89,88,28,8,40,40,110,40,40,36,19,37,
    52,79,40,84,40,84,6,26,86,20,20,9,20,20,102,102,1,102,57,102]

private theorem ok18 : validRows (Clique32.part18.flatMap Prod.snd) cert18 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 19. -/
private def cert19 : List ℕ :=
  [64,66,96,47,3,60,83,57,61,23,20,20,108,108,63,63,63,93,63,3,77,83,67,67,57,89,3,76,52,63,63,63,
    47,23,116,68,71,6,26,56,56,63,63,103,70,74,105,70,6,33,36,15,75,53,52]

private theorem ok19 : validRows (Clique32.part19.flatMap Prod.snd) cert19 = true := by
  decide +kernel

/-- Indices of the anchor moves for rows in table part 20. -/
private def cert20 : List ℕ :=
  [12,12,12,12,89,61,32,62,62,32,62,58,19,30,16,82,5,82,82,82,33,60,17,17,105,17,17,114,62,62,62,62,
    6,60,103,42,61,33,51,63,15,34,13,62,62,42,62,72,26,36,47,3]

private theorem ok20 : validRows (Clique32.part20.flatMap Prod.snd) cert20 = true := by
  decide +kernel

end Anchor

/-- The finite certificate validates a symmetry carrying the given row,
up to complement, onto one of the fourteen representatives. The argument
uses a separate witness for each row and assumes no group size or orbit
completeness assertion. -/
theorem anchor (r : ℕ) (hr : r ∈ Clique32.rows) :
    ∃ (σ : Equiv.Perm (Fin 6)) (t : Vec) (τ : Equiv.Perm (Fin 20)) (b : ZMod 2) (z : ℕ),
      z ∈ Clique32.reps ∧
      (∀ j i, pad (model (τ j)) (σ (Fin.castSucc i)) + pad (model (τ j)) (σ 5) +
        t i = model j i) ∧
      ∀ j : Fin 20, (if r.testBit (τ j).val then (1 : ZMod 2) else 0) + b =
        (if z.testBit j.val then 1 else 0) := by
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨a,ha,hp⟩ := List.mem_flatten.mp hp
  have row : r ∈ a.flatMap Prod.snd := List.mem_flatMap.mpr ⟨p,hp,hr⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Anchor.sound_list _ _ Anchor.ok0 r row
  · exact Anchor.sound_list _ _ Anchor.ok1 r row
  · exact Anchor.sound_list _ _ Anchor.ok2 r row
  · exact Anchor.sound_list _ _ Anchor.ok3 r row
  · exact Anchor.sound_list _ _ Anchor.ok4 r row
  · exact Anchor.sound_list _ _ Anchor.ok5 r row
  · exact Anchor.sound_list _ _ Anchor.ok6 r row
  · exact Anchor.sound_list _ _ Anchor.ok7 r row
  · exact Anchor.sound_list _ _ Anchor.ok8 r row
  · exact Anchor.sound_list _ _ Anchor.ok9 r row
  · exact Anchor.sound_list _ _ Anchor.ok10 r row
  · exact Anchor.sound_list _ _ Anchor.ok11 r row
  · exact Anchor.sound_list _ _ Anchor.ok12 r row
  · exact Anchor.sound_list _ _ Anchor.ok13 r row
  · exact Anchor.sound_list _ _ Anchor.ok14 r row
  · exact Anchor.sound_list _ _ Anchor.ok15 r row
  · exact Anchor.sound_list _ _ Anchor.ok16 r row
  · exact Anchor.sound_list _ _ Anchor.ok17 r row
  · exact Anchor.sound_list _ _ Anchor.ok18 r row
  · exact Anchor.sound_list _ _ Anchor.ok19 r row
  · exact Anchor.sound_list _ _ Anchor.ok20 r row

end LeanPool.ShortBinaryCodes.General.Proj32

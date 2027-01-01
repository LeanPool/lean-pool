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

public import LeanPool.ShortBinaryCodes.Clique32Defs

/-! The 19 free bits split into 10 low bits and 9 high bits.
Five of the pair tests must hold modulo four. This gives a short
lookup table of possible low halves for each high half. The proof
checks coverage of all low halves, then tests all remaining masks. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Clique32

/-- The second least significant bit of a low-half weight. -/
private def lowFlag (n : ℕ) : ℕ := (n / 2) % 2
/-- The corresponding bit of the target weight twelve minus the high-half weight. -/
private def highFlag (n : ℕ) : ℕ := ((12-n) / 2) % 2

/-- Bucket index combining the low weight and the five translated weight flags. -/
private def lowTag (l : ℕ) : ℕ :=
  (if pop10 l = 4 then 0 else 32) +
  1 * lowFlag (pop10 (l ^^^ (181689 % 1024))) +
  2 * lowFlag (pop10 (l ^^^ (805547 % 1024))) +
  4 * lowFlag (pop10 (l ^^^ (430894 % 1024))) +
  8 * lowFlag (pop10 (l ^^^ (582604 % 1024))) +
  16 * lowFlag (pop10 (l ^^^ (984048 % 1024)))

/-- Bucket index required by the high weight and its five translated weight flags. -/
private def highTag (h : ℕ) : ℕ :=
  (if pop10 h = 6 then 0 else 32) +
  1 * highFlag (pop10 (h ^^^ (181689 / 1024))) +
  2 * highFlag (pop10 (h ^^^ (805547 / 1024))) +
  4 * highFlag (pop10 (h ^^^ (430894 / 1024))) +
  8 * highFlag (pop10 (h ^^^ (582604 / 1024))) +
  16 * highFlag (pop10 (h ^^^ (984048 / 1024)))

private theorem split (r s : ℕ) :
    pop (r ^^^ s) = pop10 (r % 1024 ^^^ s % 1024) + pop10 (r / 1024 ^^^ s / 1024) := by
  change pop10 ((r ^^^ s) % 2^10) + pop10 ((r ^^^ s) / 2^10) = _
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow]

private theorem sameTag {r : ℕ} (hr : Valid r) :
    lowTag (r % 1024) = highTag (r / 1024) := by
  have hf (s : ℕ) (hs : s ∈ masks) :
      lowFlag (pop10 (r % 1024 ^^^ s % 1024)) =
      highFlag (pop10 (r / 1024 ^^^ s / 1024)) := by
    have hm := hr.2.2.2 s hs
    rw [split] at hm
    unfold lowFlag highFlag
    omega
  have total : pop10 (r % 1024) + pop10 (r / 1024) = 10 := hr.2.1
  have base : pop10 (r % 1024) = 4 ↔ pop10 (r / 1024) = 6 := by omega
  unfold lowTag highTag
  simp only [base, hf 181689 (by decide),
    hf 805547 (by decide),
    hf 430894 (by decide),
    hf 582604 (by decide),
    hf 984048 (by decide)]

private theorem weights {r : ℕ} (hr : Valid r) :
    (pop10 (r % 1024) = 4 ∨ pop10 (r % 1024) = 6) ∧
    (pop10 (r / 1024) = 4 ∨ pop10 (r / 1024) = 6) := by
  have inv : ∀ i : Fin 512, pop10 (i.val ^^^ 1023) + pop10 i.val = 10 := by decide +kernel
  have small := hr.1
  have eq : pop (r ^^^ 1047552) = pop10 (r % 1024) + pop10 (r / 1024 ^^^ 1023) := by
    rw [split]
    change pop10 (r % 1024 ^^^ 0) + pop10 (r / 1024 ^^^ 1023) = _
    rw [Nat.xor_zero]
  have tt : pop10 (r % 1024) + pop10 (r / 1024) = 10 := hr.2.1
  have comp : pop10 (r / 1024 ^^^ 1023) + pop10 (r / 1024) = 10 := inv ⟨_,by omega⟩
  have hh := hr.2.2.1
  omega

/-- Lists of candidate low halves indexed by their compatibility flags. -/
private def buckets : List (List ℕ) :=
  [[],
   [39,142,177,212,356,424,525,562,616,676,705,788,898],
   [43,78,113,216,269,306,360,420,449,612,680,792,834],
   [],
   [27,141,178,232,344,404,526,561,596,664,706,808,897],
   [],
   [],
   [23,77,114,228,270,305,340,408,450,600,660,804,833],
   [45,225,267,308,337,418,519,568,610,657,801,836,904],
   [],
   [],
   [30,210,263,312,354,401,523,564,593,674,786,840,900],
   [],
   [46,75,116,135,184,226,338,417,452,609,658,712,802],
   [29,71,120,139,180,209,353,402,456,594,673,708,785],
   [],
   [58,147,172,201,284,291,326,394,464,586,646,777,928],
   [],
   [],
   [54,83,108,197,330,390,540,547,582,650,720,773,864],
   [],
   [57,92,99,202,325,393,531,556,585,645,736,778,848],
   [53,156,163,198,275,300,329,389,480,581,649,774,912],
   [],
   [],
   [15,85,106,153,166,195,278,297,332,538,549,652,771],
   [60,89,102,149,170,240,282,293,396,534,553,588,816],
   [],
   [51,86,105,154,165,277,298,368,387,537,550,579,688],
   [],
   [],
   [90,101,150,169,204,281,294,323,432,533,554,624,643,780,960],
   [63,243,380,399,469,490,591,700,729,742,819,854,873,922,933],
   [],
   [],
   [335,444,473,486,636,655,725,746,858,869,918,937,972],
   [],
   [207,435,470,489,627,730,741,783,853,874,921,934,963],
   [252,371,474,485,691,726,745,828,857,870,917,938,1008],
   [],
   [],
   [111,249,374,442,543,634,694,723,748,825,860,867,970],
   [175,245,287,378,438,467,492,630,698,821,924,931,966],
   [],
   [159,250,303,373,441,476,483,633,693,826,915,940,969],
   [],
   [],
   [95,246,377,437,559,629,697,732,739,822,851,876,965],
   [],
   [238,315,350,429,567,621,670,814,843,884,903,952,994],
   [221,311,365,414,571,606,685,797,839,888,907,948,977],
   [],
   [123,183,237,349,430,459,500,622,669,711,760,813,993],
   [],
   [],
   [119,187,222,366,413,455,504,605,686,715,756,798,978],
   [190,219,363,423,573,615,683,718,753,795,909,946,1000],
   [],
   [],
   [126,215,317,359,427,462,497,619,679,791,845,882,996],
   [],
   [189,231,343,411,574,603,663,717,754,807,910,945,980],
   [125,235,318,347,407,461,498,599,667,811,846,881,984],
   []]

/-- The requested list of low halves, defaulting to the empty list. -/
private def bucket (k : ℕ) : List ℕ := buckets[k]?.getD []

/-- Check that each low half of weight four or six occurs in its bucket. -/
private def checkLow (l : ℕ) : Bool :=
  !(pop10 l == 4 || pop10 l == 6) || (bucket (lowTag l)).contains l

private theorem low_coverage {l : ℕ} (hl : l < 1024) (h : pop10 l = 4 ∨ pop10 l = 6) :
    l ∈ bucket (lowTag l) := by
  have ok : (List.range 1024).all checkLow = true := by decide +kernel
  have hh := List.all_eq_true.mp ok l (List.mem_range.mpr hl)
  have hb : (pop10 l == 4 || pop10 l == 6) = true := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using h
  simpa only [checkLow, hb, Bool.not_true, Bool.false_or, List.contains_iff_mem] using hh

/-- Every mask gives a translated weight of eight or twelve. -/
private def passes (r : ℕ) : Bool :=
  masks.all fun s => let n := pop (r ^^^ s); n == 8 || n == 12

private theorem passes_of_valid {r : ℕ} (hr : Valid r) : passes r = true := by
  apply List.all_eq_true.mpr
  intro s hs
  simpa only [Bool.or_eq_true, beq_iff_eq] using hr.2.2.2 s hs

/-- Every passing completion of the high half occurs among the listed rows. -/
private def covered (entry : ℕ × List ℕ) : Bool :=
  (bucket (highTag entry.1)).all fun l =>
    let r := l + 1024 * entry.1
    !passes r || entry.2.contains r

/-- Part 0 of the high-half table, pairing each high half with its listed rows. -/
def part0 : List (ℕ × List ℕ) :=
  [(15, [15737,16057,16092,16236]),
   (23, [23802,23925,24028,24185,24378,24492]),
   (27, [28028,28138,28348,28390,28502,28570]),
   (29, [30067,30170,30524,30553,30566,30634,30704]),
   (30, [31347,31450,31573,31594,31641]),
   (39, [40181,40314,40428,40566,40634]),
   (43, [44284,44506,44723,44758,44777,44970,45040]),
   (45, [46323,46570,46809,46899,46953,47002]),
   (46, [47577,47740,47829,47850,47962,48041]),
   (51, [52694,52851,52954,52965,53098,53158])]

/-- Part 1 of the high-half table, pairing each high half with its listed rows. -/
def part1 : List (ℕ × List ℕ) :=
  [(53, [54758,54908,55018,55130,55141]),
   (54, [55539,55676,55996,56025,56038,56115,56150,56169]),
   (57, [58614,59107,59190,59219]),
   (58, [59642,60025,60085,60218,60307]),
   (60, [61818,61907,62070,62138,62261,62371]),
   (63, [64992,65424]),
   (71, [73070,73208,73390,73460]),
   (75, [77227,77262,77479,77796]),
   (77, [79259,79655,79758,79793]),
   (78, [80539,80683,80753,80856])]

/-- Part 2 of the high-half table, pairing each high half with its listed rows. -/
def part2 : List (ℕ × List ℕ) :=
  [(83, [85182,85415,85607,85710,85938,85992]),
   (85, [87358,87538,87851,87886,87921]),
   (86, [88638,88818,88871,89009,89044]),
   (89, [91447,91550,91975,92043,92084]),
   (90, [92727,92830,92974,93044,93063,93112,93154]),
   (92, [95006,95186]),
   (95, [97592,97634,97844,97954,98066,98120,98180]),
   (99, [101611,101874]),
   (101, [103787,103847,104039,104107,104177,104370,104424]),
   (102, [104945,105067,105127,105330,105444])]

/-- Part 3 of the high-half table, pairing each high half with its listed rows. -/
def part3 : List (ℕ × List ℕ) :=
  [(105, [107703,107950,107979,108231,108513]),
   (106, [108731,109230,109259,109300,109522]),
   (108, [110907,111159,111435,111495,111544,111586]),
   (111, [113848,113890,114081,114273,114322,114376,114466]),
   (113, [115831,116078,116167,116398,116468,116690]),
   (114, [116919,117236,117358,117447,117496,117729]),
   (116, [119095,119355,119623,119672,119732,119761]),
   (119, [121976,122036,122209,122450,122529,122564]),
   (120, [123287,123378,123479,123547,123691,123761]),
   (123, [126258,126372,126564,126632,126786])]

/-- Part 4 of the high-half table, pairing each high half with its listed rows. -/
def part4 : List (ℕ × List ℕ) :=
  [(125, [128178,128561,128706,128808,128897]),
   (126, [129138,129329,129624,129684,129828,129857]),
   (135, [138461,138605,138846,138925,139128]),
   (139, [142571,142797,143003,143182,143320]),
   (141, [144603,144747,145067,145102,145179,145293,145384]),
   (142, [146027,146253]),
   (147, [150759,151102,151245,151282,151438,151508]),
   (149, [152702,152935,153038,153195,153421,153458,153572]),
   (150, [154173,154215,154318,154353,154600]),
   (153, [156894,157038,157127,157358,157387,157470,157650])]

/-- Part 5 of the high-half table, pairing each high half with its listed rows. -/
def part5 : List (ℕ × List ℕ) :=
  [(154, [158318,158365,158407,158456]),
   (156, [160315,160350,160541,160583,160632,160651,160721]),
   (159, [162936,163272,163410,163524]),
   (163, [167038,167127,167374,167531,167591,167908]),
   (165, [169191,169563,169677,169714]),
   (166, [170109,170219,170583,170651,170865,170968]),
   (169, [173294,173726,173899,173959,174050]),
   (170, [174301,174651,174686,174765,174987,175057]),
   (172, [176251,176587,176797,176839,176888,177121]),
   (175, [179425,179768,179810,179857,180104])]

/-- Part 6 of the high-half table, pairing each high half with its listed rows. -/
def part6 : List (ℕ × List ℕ) :=
  [(177, [181854,182087]),
   (178, [182510,182839,182893,182942,183156,183266]),
   (180, [184439,184925,185035,185076,185298]),
   (183, [187602,187746,187956,187985,188066,188232]),
   (184, [188631,189035,189095,189207,189298]),
   (187, [191602,191716,191938,192088,192148]),
   (189, [194098,194152,194241,194434]),
   (190, [194673,194776,195172,195240,195352,195394]),
   (195, [199932,200165,200406,200425,200550,200618]),
   (197, [202127,202218,202319,202470,202601,202661])]

/-- Part 7 of the high-half table, pairing each high half with its listed rows. -/
def part7 : List (ℕ × List ℕ) :=
  [(198, [203388,203407,203477,203498,203621,203689,203724]),
   (201, [205983,206127,206307,206739,206764,206793]),
   (202, [207407,207545,207580,207587,207813]),
   (204, [209439,209619,209721,209763,209866]),
   (207, [212170,212361,212524,212553,212613,212704,212746]),
   (209, [214262,214575,214755,214838,214892,214981]),
   (210, [215733,215980]),
   (212, [217718,217909,218019,218054]),
   (215, [220358,220460,220640,220741,220934]),
   (216, [221875,221910,222054,222101,222122])]

/-- Part 8 of the high-half table, pairing each high half with its listed rows. -/
def part8 : List (ℕ × List ℕ) :=
  [(219, [224358,224426,224652,224790,224844]),
   (221, [226602,226691,226854,226883]),
   (222, [227861,227882,227952,227971,228108,228288]),
   (225, [230511,231094,231123,231148,231267,231370]),
   (226, [231599,231669,232054,232122,232355,232390]),
   (228, [233955,234105,234165,234387,234441]),
   (231, [236716,236745,237130,237190,237472]),
   (232, [237811,237967,238159,238297,238310,238387,238490,238501]),
   (235, [240794,240805,241027,241190,241219,241328]),
   (237, [242858,243241])]

/-- Part 9 of the high-half table, pairing each high half with its listed rows. -/
def part9 : List (ℕ × List ℕ) :=
  [(238, [243865,243907,244250,244261,244364,244483]),
   (240, [246246,246415,246485,246506,246629,246678]),
   (243, [248933,248982,249036,249126,249386,249456,249475,249792]),
   (245, [250986,251046,251075,251429,251651]),
   (246, [252006,252144,252438,252457,252492,252720]),
   (249, [255075,255178,255507,255621,255712,255754]),
   (250, [256163,256198,256581,256649,256774,256912]),
   (252, [258195,258339,258634,258694,258825,258976]),
   (263, [269550,269662,269741,269933,270196,270264]),
   (267, [273597,273819,274125,274318,274388])]

/-- Part 10 of the high-half table, pairing each high half with its listed rows. -/
def part10 : List (ℕ × List ℕ) :=
  [(269, [275773,275883,275918,275953,276301]),
   (270, [276699,277053,277233,277275,277389,277480]),
   (275, [281725,281918,282061,282098,282446,282584]),
   (277, [284011,284648]),
   (278, [284798,284989,285169,285517,285554,285668]),
   (281, [288093,288174,288203,288244]),
   (282, [288990,289181,289272,289373,289524,289566,289746]),
   (284, [291131,291166,291659,291700,291768]),
   (287, [294004,294072,294226,294340,294600]),
   (291, [298174,298203,298702,298737,298984])]

/-- Part 11 of the high-half table, pairing each high half with its listed rows. -/
def part11 : List (ℕ × List ℕ) :=
  [(293, [300157,300267,300379,300493,300530,300913,301016]),
   (294, [301245,301659,301773,301810,302001,302036]),
   (297, [304349,304542,305035,305105]),
   (298, [305822,306104]),
   (300, [307387,307613,307704,307805,307915,308178]),
   (303, [310482,310584,310673,310865,311112]),
   (305, [312558,312670,313204,313314]),
   (306, [313565,313950,314232,314292,314321]),
   (308, [315515,315741,315892,316152,316385]),
   (311, [318689,318772,318801,319032,319074,319300])]

/-- Part 12 of the high-half table, pairing each high half with its listed rows. -/
def part12 : List (ℕ × List ℕ) :=
  [(312, [319707,320241,320283,320434]),
   (315, [322738,322792,322904,322964,323156,323224,323266]),
   (317, [324721,324824,324914,324968,325057,325400,325442]),
   (318, [325809,325844,326194,326248,326337,326420]),
   (323, [330959,331222,331241,331493,331686]),
   (325, [333135,333244,333273,333286,333669,333737,333772]),
   (326, [334204,334293,334524,334553,334697,334757]),
   (329, [337333,337861]),
   (330, [338079,338361,338396,338613,338835,338860,338889]),
   (332, [340255,340435,340789,340892,340899])]

/-- Part 13 of the high-half table, pairing each high half with its listed rows. -/
def part13 : List (ℕ × List ℕ) :=
  [(335, [343196,343340,343369,343429,343520,343689,343952]),
   (337, [345391,345461,345564,345571,346028]),
   (338, [346358,346549,346741,346844,346934,346988,347077]),
   (340, [348534,348985,349020,349027]),
   (343, [351324,351557,351788,351968,352080]),
   (344, [352691,352726,353039,353109,353177,353190,353219]),
   (347, [355494,355606,355660,355980]),
   (349, [357657,357670,357699,357808,358156,358336]),
   (350, [358677,358768,358937,359088]),
   (353, [361647,361717,361910,361939,361964,362403,362438])]

/-- Part 14 of the high-half table, pairing each high half with its listed rows. -/
def part14 : List (ℕ × List ℕ) :=
  [(354, [362745,363190,363219,363244]),
   (356, [364921,364981,365173,365241,365283,365395,365509]),
   (359, [367724,367813,368336,368480]),
   (360, [369113,369295,369365,369558,369577]),
   (363, [371862,371881,371916,372144,372355,372672]),
   (365, [373913,373955,374057,374531]),
   (366, [374873,374933,375024,375337,375600]),
   (368, [377075,377301,377574,377651,377686,377765]),
   (371, [379990,380069,380272,380454,380592]),
   (373, [382054,382192,382245,382768])]

/-- Part 15 of the high-half table, pairing each high half with its listed rows. -/
def part15 : List (ℕ × List ℕ) :=
  [(374, [383061,383525]),
   (377, [386211,386246,386323,386437,386528,386822,386960]),
   (378, [387603,387717,387808,387920]),
   (380, [389203,389667,389840,389893,389984]),
   (387, [396668,396687,396757,396778,396879,396988,397017,397030]),
   (389, [398588,398810,398821,399081,399193]),
   (390, [399567,399849,400090,400101,400213,400281]),
   (393, [402607,402719,402899,402924,403356,403398]),
   (394, [403705,403999,404179,404204,404316,404426]),
   (396, [405599,405881,406201,406236,406355,406469])]

/-- Part 16 of the high-half table, pairing each high half with its listed rows. -/
def part16 : List (ℕ × List ℕ) :=
  [(399, [408684,408773,408906,409116,409226,409296]),
   (401, [410735,410998,411372,411484,411594]),
   (402, [411893,412140,412278,412572,412614]),
   (404, [414069,414172,414329,414665]),
   (407, [416940,416969,417052,417094,417232,417354]),
   (408, [418191,418261,418383,418521,418646,418714]),
   (411, [420950,421018]),
   (413, [423001,423194,423308,423500]),
   (414, [424021,424089,424268,424474,424588]),
   (417, [427103,427254,427740,427747,427973])]

/-- Part 17 of the high-half table, pairing each high half with its listed rows. -/
def part17 : List (ℕ × List ℕ) :=
  [(418, [428191,428282,428508,428665,428725,429001]),
   (420, [430325,430547]),
   (423, [433308,433350,433481,433632,433733,433801]),
   (424, [434650,434867,434902,434921,435033,435093]),
   (427, [437337,437397,437418,437488,437644,437836]),
   (429, [439401,439450,439683,439833,439875]),
   (430, [440410,440489,440524,440601,440853,440944,440963,441280]),
   (432, [442575,442838,442995,443098,443109,443221,443331]),
   (435, [445525,445546,445606,445635,445772,446092]),
   (437, [447578,447589,447692,447811,448112,448448])]

/-- Part 18 of the high-half table, pairing each high half with its listed rows. -/
def part18 : List (ℕ × List ℕ) :=
  [(438, [448598,448617,448880,449049,449091,449200]),
   (441, [451667,451781,451914,451974,452166,452234,452304]),
   (442, [452755,452809,453072,453194,453254]),
   (444, [454931,454985,455237,455305,455568]),
   (449, [459997,460141,460190,460461,460615,460683]),
   (450, [461038,461229,461421,461470,461703]),
   (452, [463261,463303,463453,463563]),
   (455, [466760,466820]),
   (456, [467159,467371,467406,467623,467735,467789]),
   (459, [470093,470244,470286,470424,470466,470676])]

/-- Part 19 of the high-half table, pairing each high half with its listed rows. -/
def part19 : List (ℕ × List ℕ) :=
  [(461, [472206,472488,472589,472769,472962]),
   (462, [473304,473357,473537,473768,473880]),
   (464, [475559,475751,475854,476045]),
   (467, [478349,478440,478612,478734,478804,478914]),
   (469, [480334,480525,480616,480676,480705,480868,481090]),
   (470, [481492,481636,481805,481896,481956,481985,482068]),
   (473, [484423,484491,484754,484808,485060]),
   (474, [485511,485828,486034,486088]),
   (476, [487687,487825,487947,488017,488210,488264,488324]),
   (480, [491755,491927,491981,492119,492187])]

/-- Part 20 of the high-half table, pairing each high half with its listed rows. -/
def part20 : List (ℕ × List ℕ) :=
  [(483, [494670,494808,495012,495041,495204,495272]),
   (485, [496781,496872,497346,497537]),
   (486, [497741,497892,498264,498324,498497]),
   (489, [500961,501003,501154,501255,501393,501640]),
   (490, [501970,502161,502283,502353,502434,502660]),
   (492, [503883,503943,504225,504417,504466,504520]),
   (497, [509138,509191,509282,509602,509828]),
   (498, [510177,510471,510562,510609,510788]),
   (500, [512071,512209,512353,512594,512673,512708,512785]),
   (504, [516545,516930])]

/-- The ordered table of high halves and their listed completions. -/
def entries : List (ℕ × List ℕ) :=
  [part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,
    part15,part16,part17,part18,part19,part20].flatten

/-- All listed rows in the order of the high-half table. -/
def rows : List ℕ := entries.flatMap Prod.snd

private theorem checked : entries.all covered = true := by
  have h0 : part0.all covered = true := by decide +kernel
  have h1 : part1.all covered = true := by decide +kernel
  have h2 : part2.all covered = true := by decide +kernel
  have h3 : part3.all covered = true := by decide +kernel
  have h4 : part4.all covered = true := by decide +kernel
  have h5 : part5.all covered = true := by decide +kernel
  have h6 : part6.all covered = true := by decide +kernel
  have h7 : part7.all covered = true := by decide +kernel
  have h8 : part8.all covered = true := by decide +kernel
  have h9 : part9.all covered = true := by decide +kernel
  have h10 : part10.all covered = true := by decide +kernel
  have h11 : part11.all covered = true := by decide +kernel
  have h12 : part12.all covered = true := by decide +kernel
  have h13 : part13.all covered = true := by decide +kernel
  have h14 : part14.all covered = true := by decide +kernel
  have h15 : part15.all covered = true := by decide +kernel
  have h16 : part16.all covered = true := by decide +kernel
  have h17 : part17.all covered = true := by decide +kernel
  have h18 : part18.all covered = true := by decide +kernel
  have h19 : part19.all covered = true := by decide +kernel
  have h20 : part20.all covered = true := by decide +kernel
  simp only [entries, List.all_flatten, List.all_cons, List.all_nil, Bool.true_and,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]

/-- Check that each high half of weight four or six has a table entry. -/
private def checkHigh (h : ℕ) : Bool :=
  !(pop10 h == 4 || pop10 h == 6) || (entries.map Prod.fst).contains h

private theorem high_coverage {h : ℕ} (hh : h < 512) (hp : pop10 h = 4 ∨ pop10 h = 6) :
    h ∈ entries.map Prod.fst := by
  have ok : (List.range 512).all checkHigh = true := by decide +kernel
  have hm := List.all_eq_true.mp ok h (List.mem_range.mpr hh)
  have hb : (pop10 h == 4 || pop10 h == 6) = true := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using hp
  simpa only [checkHigh, hb, Bool.not_true, Bool.false_or, List.contains_iff_mem] using hm

theorem mem_rows {r : ℕ} (hr : Valid r) : r ∈ rows := by
  have hs := hr.1
  obtain ⟨hl,hh⟩ := weights hr
  have h := low_coverage (Nat.mod_lt r (by decide : 0 < 1024)) hl
  rw [sameTag hr] at h
  obtain ⟨⟨x,t⟩,ht,he⟩ := List.mem_map.mp (high_coverage (by omega) hh)
  change x = r / 1024 at he
  subst x
  apply List.mem_flatMap.mpr
  refine ⟨_, ht, ?_⟩
  have hc := List.all_eq_true.mp checked _ ht
  have hu := List.all_eq_true.mp hc _ h
  change (!passes (r % 1024 + 1024 * (r / 1024)) ||
    t.contains (r % 1024 + 1024 * (r / 1024))) = true at hu
  simpa only [Nat.mod_add_div, passes_of_valid hr, Bool.not_true, Bool.false_or,
    List.contains_iff_mem] using hu

theorem rows_length : rows.length = 1120 := by decide +kernel

end LeanPool.ShortBinaryCodes.General.Clique32

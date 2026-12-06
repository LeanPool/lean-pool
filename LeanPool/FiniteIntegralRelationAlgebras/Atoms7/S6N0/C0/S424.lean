/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

-- Modified for Lean Pool, including adaptations to its Lean module layout.

module

public import LeanPool.FiniteIntegralRelationAlgebras.Atoms7.S6N0.C0.Columns
import LeanPool.FiniteIntegralRelationAlgebras.Atoms7.S6N0.C0.OrbitReplay
import LeanPool.FiniteIntegralRelationAlgebras.Cert.ChunkReplay

/-! The values of the generated certificate are paired with kernel checks. -/

@[expose] public section

namespace RACert.S6N0.C0

open RACert RACert.Problem
open scoped OrbitReplay

namespace S424

/-- Orbit minima `(α, orbit size)`, part 0. -/
private noncomputable def seg0 : List (ℕ × ℕ) :=
  [(21928659, 720), (21928660, 720), (21928661, 720), (21928662, 720), (21928663, 720), (21928664,
    720), (21928665, 720), (21928666, 720), (21928667, 720), (21928668, 720), (21928669, 720),
    (21928670, 720), (21928671, 720), (21928677, 720), (21928679, 720), (21928680, 720), (21928681,
    720), (21928682, 720), (21928683, 720), (21928684, 720), (21928685, 720), (21928686, 720),
    (21928687, 720), (21928688, 720), (21928689, 720), (21928690, 720), (21928691, 720), (21928692,
    720), (21928693, 720), (21928694, 720), (21928695, 720), (21928696, 720), (21928697, 720),
    (21928698, 720), (21928699, 720), (21928700, 720), (21928701, 720), (21928702, 720), (21928703,
    720), (21928738, 720), (21928739, 720), (21928741, 720), (21928742, 720), (21928743, 720),
    (21928746, 720), (21928747, 720), (21928749, 720), (21928750, 720), (21928751, 720), (21928753,
    720), (21928754, 720), (21928755, 720), (21928756, 720), (21928757, 720), (21928758, 720),
    (21928759, 720), (21928761, 720), (21928762, 720), (21928763, 720), (21928764, 720), (21928765,
    720), (21928766, 720), (21928767, 720), (21928770, 720), (21928771, 720), (21928773, 720),
    (21928774, 720), (21928775, 720), (21928778, 720), (21928779, 720), (21928781, 720), (21928782,
    720), (21928783, 720), (21928784, 720), (21928785, 720), (21928786, 720), (21928787, 720),
    (21928788, 720), (21928789, 720), (21928790, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev0 : List ℕ := []

-- Replay both sides of each checkpoint separately to bound the kernel's table cache.
private noncomputable def checkedSubtotals0Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg0.take 40) (ev0.take 40) 0 1382142240 = true) :=
  P.decideSumEvESplit (middle := 460907280) 19 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals0Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg0.drop 40) (ev0.drop 40) 1382142240 3193788240 = true) :=
  P.decideSumEvESplit (middle := 2295581040) 19 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount0 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg0 ev0 0 3193788240 = true) :=
  P.decideSumEvESplit (middle := 1382142240) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals0Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals0Drop rfl)

private def checkedCount0 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg0 ev0 0 total = true } :=
  ⟨3193788240, by decide +kernel⟩

private theorem sumOK0 :
    P.sumEvE 20 6 qt ow qmFlat seg0 ev0 0 3193788240 = true := checkedCount0.property

/-- Orbit minima `(α, orbit size)`, part 1. -/
private noncomputable def seg1 : List (ℕ × ℕ) :=
  [(21928791, 720), (21928792, 720), (21928793, 720), (21928794, 720), (21928795, 720), (21928796,
    720), (21928797, 720), (21928798, 720), (21928799, 720), (21928802, 720), (21928803, 720),
    (21928804, 720), (21928805, 720), (21928806, 720), (21928807, 720), (21928810, 720), (21928811,
    720), (21928812, 720), (21928813, 720), (21928814, 720), (21928815, 720), (21928816, 720),
    (21928817, 720), (21928818, 720), (21928819, 720), (21928820, 720), (21928821, 720), (21928822,
    720), (21928823, 720), (21928824, 720), (21928825, 720), (21928826, 720), (21928827, 720),
    (21928828, 720), (21928829, 720), (21928830, 720), (21928831, 720), (21928865, 720), (21928866,
    720), (21928867, 720), (21928869, 720), (21928870, 720), (21928871, 720), (21928873, 720),
    (21928874, 720), (21928875, 720), (21928877, 720), (21928878, 720), (21928879, 720), (21928881,
    720), (21928882, 720), (21928883, 720), (21928884, 720), (21928885, 720), (21928886, 720),
    (21928887, 720), (21928888, 360), (21928889, 720), (21928890, 720), (21928891, 720), (21928892,
    720), (21928893, 720), (21928894, 720), (21928895, 720), (21928897, 720), (21928898, 720),
    (21928899, 720), (21928901, 720), (21928902, 720), (21928903, 720), (21928905, 720), (21928906,
    720), (21928907, 720), (21928909, 720), (21928910, 720), (21928911, 720), (21928912, 720),
    (21928913, 720), (21928914, 720), (21928915, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev1 : List ℕ := []

private noncomputable def checkedSubtotals1Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg1.take 40) (ev1.take 40) 0 3223307520 = true) :=
  P.decideSumEvESplit (middle := 1561515840) 21 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals1Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg1.drop 40) (ev1.drop 40) 3223307520 6459208560 = true) :=
  P.decideSumEvESplit (middle := 4831911360) 20 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg1 ev1 0 6459208560 = true) :=
  P.decideSumEvESplit (middle := 3223307520) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals1Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals1Drop rfl)

private def checkedCount1 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg1 ev1 0 total = true } :=
  ⟨6459208560, by decide +kernel⟩

private theorem sumOK1 :
    P.sumEvE 20 6 qt ow qmFlat seg1 ev1 0 6459208560 = true := checkedCount1.property

/-- Orbit minima `(α, orbit size)`, part 2. -/
private noncomputable def seg2 : List (ℕ × ℕ) :=
  [(21928916, 720), (21928917, 720), (21928918, 720), (21928919, 720), (21928920, 720), (21928921,
    720), (21928922, 720), (21928923, 720), (21928924, 720), (21928925, 720), (21928926, 720),
    (21928927, 720), (21928928, 720), (21928929, 720), (21928930, 720), (21928931, 720), (21928932,
    720), (21928933, 720), (21928934, 720), (21928935, 720), (21928936, 720), (21928937, 720),
    (21928938, 720), (21928939, 720), (21928940, 720), (21928941, 720), (21928942, 720), (21928943,
    720), (21928944, 720), (21928945, 720), (21928946, 720), (21928947, 720), (21928948, 720),
    (21928949, 720), (21928950, 720), (21928951, 720), (21928952, 720), (21928953, 720), (21928954,
    720), (21928955, 720), (21928956, 720), (21928957, 720), (21928958, 720), (21928959, 720),
    (21929614, 360), (21929615, 720), (21929617, 720), (21929619, 720), (21929620, 720), (21929621,
    720), (21929622, 720), (21929623, 720), (21929624, 720), (21929625, 720), (21929626, 720),
    (21929627, 720), (21929628, 720), (21929629, 720), (21929630, 720), (21929631, 720), (21929647,
    360), (21929648, 720), (21929649, 720), (21929650, 720), (21929651, 720), (21929652, 720),
    (21929653, 720), (21929654, 720), (21929655, 720), (21929656, 720), (21929657, 720), (21929658,
    720), (21929659, 720), (21929660, 720), (21929661, 720), (21929662, 720), (21929663, 720),
    (21929669, 720), (21929671, 720), (21929672, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev2 : List ℕ := []

private noncomputable def checkedSubtotals2Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg2.take 40) (ev2.take 40) 0 4641181920 = true) :=
  P.decideSumEvESplit (middle := 1791085680) 20 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals2Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg2.drop 40) (ev2.drop 40) 4641181920 6736439520 = true) :=
  P.decideSumEvESplit (middle := 6174996480) 20 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount2 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg2 ev2 0 6736439520 = true) :=
  P.decideSumEvESplit (middle := 4641181920) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals2Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals2Drop rfl)

private def checkedCount2 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg2 ev2 0 total = true } :=
  ⟨6736439520, by decide +kernel⟩

private theorem sumOK2 :
    P.sumEvE 20 6 qt ow qmFlat seg2 ev2 0 6736439520 = true := checkedCount2.property

/-- Orbit minima `(α, orbit size)`, part 3. -/
private noncomputable def seg3 : List (ℕ × ℕ) :=
  [(21929673, 720), (21929674, 720), (21929675, 720), (21929676, 720), (21929677, 720), (21929678,
    720), (21929679, 720), (21929681, 720), (21929683, 720), (21929684, 720), (21929685, 720),
    (21929686, 720), (21929687, 720), (21929688, 720), (21929689, 720), (21929690, 720), (21929691,
    720), (21929692, 720), (21929693, 720), (21929694, 720), (21929695, 720), (21929701, 720),
    (21929703, 720), (21929704, 720), (21929705, 720), (21929706, 720), (21929707, 720), (21929708,
    720), (21929709, 720), (21929710, 720), (21929711, 720), (21929712, 720), (21929713, 720),
    (21929714, 720), (21929715, 720), (21929716, 720), (21929717, 720), (21929718, 720), (21929719,
    720), (21929720, 720), (21929721, 720), (21929722, 720), (21929723, 720), (21929724, 720),
    (21929725, 720), (21929726, 720), (21929727, 720), (21929730, 720), (21929731, 720), (21929733,
    720), (21929734, 720), (21929735, 720), (21929738, 720), (21929739, 720), (21929741, 720),
    (21929742, 720), (21929743, 720), (21929745, 720), (21929746, 720), (21929747, 720), (21929748,
    720), (21929749, 720), (21929750, 720), (21929751, 720), (21929753, 720), (21929754, 720),
    (21929755, 720), (21929756, 720), (21929757, 720), (21929758, 720), (21929759, 720), (21929762,
    720), (21929763, 720), (21929765, 720), (21929766, 720), (21929767, 720), (21929770, 720),
    (21929771, 720), (21929773, 720), (21929774, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev3 : List ℕ := []

private noncomputable def checkedSubtotals3From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg3.drop 27) (ev3.drop 27) 1307207520 4833943920 = true) :=
  P.decideSumEvESplit (middle := 2987084880) 25 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals3 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg3 ev3 0 4833943920 = true) :=
  P.decideSumEvESplit (middle := 1307207520) 27 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals3From1 rfl)

private def checkedCount3 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg3 ev3 0 total = true } :=
  ⟨4833943920, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals3 rfl⟩

private theorem sumOK3 :
    P.sumEvE 20 6 qt ow qmFlat seg3 ev3 0 4833943920 = true := checkedCount3.property

/-- Orbit minima `(α, orbit size)`, part 4. -/
private noncomputable def seg4 : List (ℕ × ℕ) :=
  [(21929775, 720), (21929776, 720), (21929777, 720), (21929778, 720), (21929779, 720), (21929780,
    720), (21929781, 720), (21929782, 720), (21929783, 720), (21929784, 720), (21929785, 720),
    (21929786, 720), (21929787, 720), (21929788, 720), (21929789, 720), (21929790, 720), (21929791,
    720), (21929794, 720), (21929795, 720), (21929796, 720), (21929797, 720), (21929798, 720),
    (21929799, 720), (21929802, 720), (21929803, 720), (21929804, 720), (21929805, 720), (21929806,
    720), (21929807, 720), (21929808, 720), (21929809, 720), (21929810, 720), (21929811, 720),
    (21929812, 720), (21929813, 720), (21929814, 720), (21929815, 720), (21929816, 720), (21929817,
    720), (21929818, 720), (21929819, 720), (21929820, 720), (21929821, 720), (21929822, 720),
    (21929823, 720), (21929826, 720), (21929827, 720), (21929828, 720), (21929829, 720), (21929830,
    720), (21929831, 720), (21929834, 720), (21929835, 720), (21929836, 720), (21929837, 720),
    (21929838, 720), (21929839, 720), (21929840, 720), (21929841, 720), (21929842, 720), (21929843,
    720), (21929844, 720), (21929845, 720), (21929846, 720), (21929847, 720), (21929848, 720),
    (21929849, 720), (21929850, 720), (21929851, 720), (21929852, 720), (21929853, 720), (21929854,
    720), (21929855, 720), (21929857, 720), (21929858, 720), (21929859, 720), (21929861, 720),
    (21929862, 720), (21929863, 720), (21929865, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev4 : List ℕ := []

private noncomputable def checkedSubtotals4From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg4.drop 25) (ev4.drop 25) 2157441120 9812479680 = true) :=
  P.decideSumEvESplit (middle := 5088756240) 26 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals4 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg4 ev4 0 9812479680 = true) :=
  P.decideSumEvESplit (middle := 2157441120) 25 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals4From1 rfl)

private def checkedCount4 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg4 ev4 0 total = true } :=
  ⟨9812479680, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals4 rfl⟩

private theorem sumOK4 :
    P.sumEvE 20 6 qt ow qmFlat seg4 ev4 0 9812479680 = true := checkedCount4.property

/-- Orbit minima `(α, orbit size)`, part 5. -/
private noncomputable def seg5 : List (ℕ × ℕ) :=
  [(21929866, 720), (21929867, 720), (21929869, 720), (21929870, 720), (21929871, 720), (21929872,
    720), (21929873, 720), (21929874, 720), (21929875, 720), (21929876, 720), (21929877, 720),
    (21929878, 720), (21929879, 720), (21929880, 720), (21929881, 720), (21929882, 720), (21929883,
    720), (21929884, 720), (21929885, 720), (21929886, 720), (21929887, 720), (21929889, 720),
    (21929890, 720), (21929891, 720), (21929893, 720), (21929894, 720), (21929895, 720), (21929897,
    720), (21929898, 720), (21929899, 720), (21929901, 720), (21929902, 720), (21929903, 720),
    (21929904, 720), (21929905, 720), (21929906, 720), (21929907, 720), (21929908, 720), (21929909,
    720), (21929910, 720), (21929911, 720), (21929912, 720), (21929913, 720), (21929914, 720),
    (21929915, 720), (21929916, 720), (21929917, 720), (21929918, 720), (21929919, 720), (21929920,
    720), (21929921, 720), (21929922, 720), (21929923, 720), (21929924, 720), (21929925, 720),
    (21929926, 720), (21929927, 720), (21929928, 720), (21929929, 720), (21929930, 720), (21929931,
    720), (21929932, 720), (21929933, 720), (21929934, 720), (21929935, 720), (21929936, 720),
    (21929937, 720), (21929938, 720), (21929939, 720), (21929940, 720), (21929941, 720), (21929942,
    720), (21929943, 720), (21929944, 720), (21929945, 720), (21929946, 720), (21929947, 720),
    (21929948, 720), (21929949, 720), (21929950, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev5 : List ℕ := []

private noncomputable def checkedSubtotals5From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg5.drop 27) (ev5.drop 27) 2511583200 10106156160 = true) :=
  P.decideSumEvESplit (middle := 5949583200) 26 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals5 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg5 ev5 0 10106156160 = true) :=
  P.decideSumEvESplit (middle := 2511583200) 27 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals5From1 rfl)

private def checkedCount5 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg5 ev5 0 total = true } :=
  ⟨10106156160, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals5 rfl⟩

private theorem sumOK5 :
    P.sumEvE 20 6 qt ow qmFlat seg5 ev5 0 10106156160 = true := checkedCount5.property

/-- Orbit minima `(α, orbit size)`, part 6. -/
private noncomputable def seg6 : List (ℕ × ℕ) :=
  [(21929951, 720), (21929952, 720), (21929953, 720), (21929954, 720), (21929955, 720), (21929956,
    720), (21929957, 720), (21929958, 720), (21929959, 720), (21929960, 720), (21929961, 720),
    (21929962, 720), (21929963, 720), (21929964, 720), (21929965, 720), (21929966, 720), (21929967,
    720), (21929968, 720), (21929969, 720), (21929970, 720), (21929971, 720), (21929972, 720),
    (21929973, 720), (21929974, 720), (21929975, 720), (21929976, 720), (21929977, 720), (21929978,
    720), (21929979, 720), (21929980, 720), (21929981, 720), (21929982, 720), (21929983, 720),
    (21930649, 720), (21930651, 720), (21930653, 720), (21930655, 720), (21930673, 360), (21930675,
    720), (21930676, 720), (21930677, 720), (21930678, 720), (21930679, 720), (21930680, 720),
    (21930681, 720), (21930682, 720), (21930683, 720), (21930684, 720), (21930685, 720), (21930686,
    720), (21930687, 720), (21930697, 720), (21930699, 720), (21930701, 720), (21930703, 720),
    (21930713, 720), (21930715, 720), (21930717, 720), (21930719, 720), (21930725, 720), (21930727,
    720), (21930728, 720), (21930729, 720), (21930730, 720), (21930731, 720), (21930732, 720),
    (21930733, 720), (21930734, 720), (21930735, 720), (21930737, 720), (21930739, 720), (21930740,
    720), (21930741, 720), (21930742, 720), (21930743, 720), (21930744, 720), (21930745, 720),
    (21930746, 720), (21930747, 720), (21930748, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev6 : List ℕ := []

private noncomputable def checkedSubtotals6Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg6.take 40) (ev6.take 40) 0 8178194880 = true) :=
  P.decideSumEvESplit (middle := 4166975520) 21 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals6Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg6.drop 40) (ev6.drop 40) 8178194880 8710518240 = true) :=
  P.decideSumEvESplit (middle := 8321065920) 19 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount6 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg6 ev6 0 8710518240 = true) :=
  P.decideSumEvESplit (middle := 8178194880) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals6Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals6Drop rfl)

private def checkedCount6 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg6 ev6 0 total = true } :=
  ⟨8710518240, by decide +kernel⟩

private theorem sumOK6 :
    P.sumEvE 20 6 qt ow qmFlat seg6 ev6 0 8710518240 = true := checkedCount6.property

/-- Orbit minima `(α, orbit size)`, part 7. -/
private noncomputable def seg7 : List (ℕ × ℕ) :=
  [(21930749, 720), (21930750, 720), (21930751, 720), (21930755, 720), (21930759, 720), (21930762,
    720), (21930763, 720), (21930766, 720), (21930767, 720), (21930769, 720), (21930771, 720),
    (21930773, 720), (21930775, 720), (21930777, 720), (21930778, 720), (21930779, 720), (21930781,
    720), (21930782, 720), (21930783, 720), (21930786, 720), (21930787, 720), (21930789, 720),
    (21930790, 720), (21930791, 720), (21930794, 720), (21930795, 720), (21930797, 720), (21930798,
    720), (21930799, 720), (21930800, 720), (21930801, 720), (21930802, 720), (21930803, 720),
    (21930804, 720), (21930805, 720), (21930806, 720), (21930807, 720), (21930808, 720), (21930809,
    720), (21930810, 720), (21930811, 720), (21930812, 720), (21930813, 720), (21930814, 720),
    (21930815, 720), (21930819, 720), (21930821, 720), (21930822, 720), (21930823, 720), (21930826,
    720), (21930827, 720), (21930828, 720), (21930829, 720), (21930830, 720), (21930831, 720),
    (21930833, 720), (21930835, 720), (21930837, 720), (21930838, 720), (21930839, 720), (21930841,
    720), (21930842, 720), (21930843, 720), (21930844, 720), (21930845, 720), (21930846, 720),
    (21930847, 720), (21930850, 720), (21930851, 720), (21930852, 720), (21930853, 720), (21930854,
    720), (21930855, 720), (21930858, 720), (21930859, 720), (21930860, 720), (21930861, 720),
    (21930862, 720), (21930863, 720), (21930864, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev7 : List ℕ := []

private noncomputable def checkedSubtotals7From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg7.drop 24) (ev7.drop 24) 202980960 873618480 = true) :=
  P.decideSumEvESplit (middle := 524737440) 31 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals7 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg7 ev7 0 873618480 = true) :=
  P.decideSumEvESplit (middle := 202980960) 24 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals7From1 rfl)

private def checkedCount7 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg7 ev7 0 total = true } :=
  ⟨873618480, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals7 rfl⟩

private theorem sumOK7 :
    P.sumEvE 20 6 qt ow qmFlat seg7 ev7 0 873618480 = true := checkedCount7.property

/-- Orbit minima `(α, orbit size)`, part 8. -/
private noncomputable def seg8 : List (ℕ × ℕ) :=
  [(21930865, 720), (21930866, 720), (21930867, 720), (21930868, 720), (21930869, 720), (21930870,
    720), (21930871, 720), (21930872, 720), (21930873, 720), (21930874, 720), (21930875, 720),
    (21930876, 720), (21930877, 720), (21930878, 720), (21930879, 720), (21930883, 720), (21930887,
    720), (21930890, 720), (21930891, 720), (21930894, 720), (21930895, 720), (21930897, 720),
    (21930899, 720), (21930901, 720), (21930903, 720), (21930905, 720), (21930906, 720), (21930907,
    720), (21930909, 720), (21930910, 720), (21930911, 720), (21930913, 720), (21930914, 720),
    (21930915, 720), (21930917, 720), (21930918, 720), (21930919, 720), (21930921, 720), (21930922,
    720), (21930923, 720), (21930925, 720), (21930926, 720), (21930927, 720), (21930928, 720),
    (21930929, 720), (21930930, 720), (21930931, 720), (21930932, 720), (21930933, 720), (21930934,
    720), (21930935, 720), (21930936, 720), (21930937, 720), (21930938, 720), (21930939, 720),
    (21930940, 720), (21930941, 720), (21930942, 720), (21930943, 720), (21930945, 720), (21930947,
    720), (21930949, 720), (21930950, 720), (21930951, 720), (21930953, 720), (21930954, 720),
    (21930955, 720), (21930956, 720), (21930957, 720), (21930958, 720), (21930959, 720), (21930961,
    720), (21930963, 720), (21930965, 720), (21930966, 720), (21930967, 720), (21930969, 720),
    (21930970, 720), (21930971, 720), (21930972, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev8 : List ℕ := []

private noncomputable def checkedSubtotals8From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg8.drop 25) (ev8.drop 25) 482443200 1933536960 = true) :=
  P.decideSumEvESplit (middle := 1258828560) 26 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals8 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg8 ev8 0 1933536960 = true) :=
  P.decideSumEvESplit (middle := 482443200) 25 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals8From1 rfl)

private def checkedCount8 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg8 ev8 0 total = true } :=
  ⟨1933536960, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals8 rfl⟩

private theorem sumOK8 :
    P.sumEvE 20 6 qt ow qmFlat seg8 ev8 0 1933536960 = true := checkedCount8.property

/-- Orbit minima `(α, orbit size)`, part 9. -/
private noncomputable def seg9 : List (ℕ × ℕ) :=
  [(21930973, 720), (21930974, 720), (21930975, 720), (21930976, 720), (21930977, 720), (21930978,
    720), (21930979, 720), (21930980, 720), (21930981, 720), (21930982, 720), (21930983, 720),
    (21930984, 720), (21930985, 720), (21930986, 720), (21930987, 720), (21930988, 720), (21930989,
    720), (21930990, 720), (21930991, 720), (21930992, 720), (21930993, 720), (21930994, 720),
    (21930995, 720), (21930996, 720), (21930997, 720), (21930998, 720), (21930999, 720), (21931000,
    720), (21931001, 720), (21931002, 720), (21931003, 720), (21931004, 720), (21931005, 720),
    (21931006, 720), (21931007, 720), (21931673, 720), (21931675, 720), (21931677, 720), (21931679,
    720), (21931699, 360), (21931700, 720), (21931701, 720), (21931702, 720), (21931703, 720),
    (21931704, 720), (21931705, 720), (21931706, 720), (21931707, 720), (21931708, 720), (21931709,
    720), (21931710, 720), (21931711, 720), (21931721, 720), (21931723, 720), (21931725, 720),
    (21931727, 720), (21931737, 720), (21931739, 720), (21931741, 720), (21931743, 720), (21931749,
    720), (21931751, 720), (21931752, 720), (21931753, 720), (21931754, 720), (21931755, 720),
    (21931756, 720), (21931757, 720), (21931758, 720), (21931759, 720), (21931761, 720), (21931763,
    720), (21931764, 720), (21931765, 720), (21931766, 720), (21931767, 720), (21931768, 720),
    (21931769, 720), (21931770, 720), (21931771, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev9 : List ℕ := []

private noncomputable def checkedSubtotals9Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg9.take 40) (ev9.take 40) 0 2435782320 = true) :=
  P.decideSumEvESplit (middle := 1023500160) 19 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals9Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg9.drop 40) (ev9.drop 40) 2435782320 3462629040 = true) :=
  P.decideSumEvESplit (middle := 2783710080) 20 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount9 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg9 ev9 0 3462629040 = true) :=
  P.decideSumEvESplit (middle := 2435782320) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals9Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals9Drop rfl)

private def checkedCount9 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg9 ev9 0 total = true } :=
  ⟨3462629040, by decide +kernel⟩

private theorem sumOK9 :
    P.sumEvE 20 6 qt ow qmFlat seg9 ev9 0 3462629040 = true := checkedCount9.property

/-- Orbit minima `(α, orbit size)`, part 10. -/
private noncomputable def seg10 : List (ℕ × ℕ) :=
  [(21931772, 720), (21931773, 720), (21931774, 720), (21931775, 720), (21931779, 720), (21931781,
    720), (21931782, 720), (21931783, 720), (21931786, 720), (21931787, 720), (21931789, 720),
    (21931790, 720), (21931791, 720), (21931793, 720), (21931795, 720), (21931796, 720), (21931797,
    720), (21931798, 720), (21931799, 720), (21931801, 720), (21931802, 720), (21931803, 720),
    (21931804, 720), (21931805, 720), (21931806, 720), (21931807, 720), (21931810, 720), (21931811,
    720), (21931813, 720), (21931814, 720), (21931815, 720), (21931818, 720), (21931819, 720),
    (21931821, 720), (21931822, 720), (21931823, 720), (21931824, 720), (21931825, 720), (21931826,
    720), (21931827, 720), (21931828, 720), (21931829, 720), (21931830, 720), (21931831, 720),
    (21931832, 720), (21931833, 720), (21931834, 720), (21931835, 720), (21931836, 720), (21931837,
    720), (21931838, 720), (21931839, 720), (21931843, 720), (21931844, 720), (21931845, 720),
    (21931846, 720), (21931847, 720), (21931850, 720), (21931851, 720), (21931852, 720), (21931853,
    720), (21931854, 720), (21931855, 720), (21931857, 720), (21931859, 720), (21931860, 720),
    (21931861, 720), (21931862, 720), (21931863, 720), (21931864, 720), (21931865, 720), (21931866,
    720), (21931867, 720), (21931868, 720), (21931869, 720), (21931870, 720), (21931871, 720),
    (21931874, 720), (21931875, 720), (21931876, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev10 : List ℕ := []

private noncomputable def checkedSubtotals10From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg10.drop 26) (ev10.drop 26) 395294400 1372142880 = true) :=
  P.decideSumEvESplit (middle := 998462880) 26 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals10 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg10 ev10 0 1372142880 = true) :=
  P.decideSumEvESplit (middle := 395294400) 26 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals10From1 rfl)

private def checkedCount10 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg10 ev10 0 total = true } :=
  ⟨1372142880, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals10 rfl⟩

private theorem sumOK10 :
    P.sumEvE 20 6 qt ow qmFlat seg10 ev10 0 1372142880 = true := checkedCount10.property

/-- Orbit minima `(α, orbit size)`, part 11. -/
private noncomputable def seg11 : List (ℕ × ℕ) :=
  [(21931877, 720), (21931878, 720), (21931879, 720), (21931882, 720), (21931883, 720), (21931884,
    720), (21931885, 720), (21931886, 720), (21931887, 720), (21931888, 720), (21931889, 720),
    (21931890, 720), (21931891, 720), (21931892, 720), (21931893, 720), (21931894, 720), (21931895,
    720), (21931896, 720), (21931897, 720), (21931898, 720), (21931899, 720), (21931900, 720),
    (21931901, 720), (21931902, 720), (21931903, 720), (21931905, 720), (21931907, 720), (21931909,
    720), (21931910, 720), (21931911, 720), (21931913, 720), (21931914, 720), (21931915, 720),
    (21931917, 720), (21931918, 720), (21931919, 720), (21931921, 720), (21931923, 720), (21931924,
    720), (21931925, 720), (21931926, 720), (21931927, 720), (21931928, 720), (21931929, 720),
    (21931930, 720), (21931931, 720), (21931932, 720), (21931933, 720), (21931934, 720), (21931935,
    720), (21931937, 720), (21931938, 720), (21931939, 720), (21931941, 720), (21931942, 720),
    (21931943, 720), (21931945, 720), (21931946, 720), (21931947, 720), (21931949, 720), (21931950,
    720), (21931951, 720), (21931952, 720), (21931953, 720), (21931954, 720), (21931955, 720),
    (21931956, 720), (21931957, 720), (21931958, 720), (21931959, 720), (21931960, 720), (21931961,
    720), (21931962, 720), (21931963, 720), (21931964, 720), (21931965, 720), (21931966, 720),
    (21931967, 720), (21931969, 720), (21931971, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev11 : List ℕ := []

private noncomputable def checkedSubtotals11From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg11.drop 25) (ev11.drop 25) 1171941840 3552453360 = true) :=
  P.decideSumEvESplit (middle := 1742200560) 28 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals11 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg11 ev11 0 3552453360 = true) :=
  P.decideSumEvESplit (middle := 1171941840) 25 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals11From1 rfl)

private def checkedCount11 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg11 ev11 0 total = true } :=
  ⟨3552453360, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals11 rfl⟩

private theorem sumOK11 :
    P.sumEvE 20 6 qt ow qmFlat seg11 ev11 0 3552453360 = true := checkedCount11.property

/-- Orbit minima `(α, orbit size)`, part 12. -/
private noncomputable def seg12 : List (ℕ × ℕ) :=
  [(21931972, 720), (21931973, 720), (21931974, 720), (21931975, 720), (21931976, 720), (21931977,
    720), (21931978, 720), (21931979, 720), (21931980, 720), (21931981, 720), (21931982, 720),
    (21931983, 720), (21931985, 720), (21931987, 720), (21931988, 720), (21931989, 720), (21931990,
    720), (21931991, 720), (21931992, 720), (21931993, 720), (21931994, 720), (21931995, 720),
    (21931996, 720), (21931997, 720), (21931998, 720), (21931999, 720), (21932000, 720), (21932001,
    720), (21932002, 720), (21932003, 720), (21932004, 720), (21932005, 720), (21932006, 720),
    (21932007, 720), (21932008, 720), (21932009, 720), (21932010, 720), (21932011, 720), (21932012,
    720), (21932013, 720), (21932014, 720), (21932015, 720), (21932016, 720), (21932017, 720),
    (21932018, 720), (21932019, 720), (21932020, 720), (21932021, 720), (21932022, 720), (21932023,
    720), (21932024, 720), (21932025, 720), (21932026, 720), (21932027, 720), (21932028, 720),
    (21932029, 720), (21932030, 720), (21932031, 720), (21932693, 720), (21932695, 720), (21932697,
    720), (21932698, 720), (21932699, 720), (21932701, 720), (21932702, 720), (21932703, 720),
    (21932725, 360), (21932726, 720), (21932727, 720), (21932728, 720), (21932729, 720), (21932730,
    720), (21932731, 720), (21932732, 720), (21932733, 720), (21932734, 720), (21932735, 720),
    (21932745, 720), (21932746, 720), (21932747, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev12 : List ℕ := []

private noncomputable def checkedSubtotals12Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg12.take 40) (ev12.take 40) 0 2092388400 = true) :=
  P.decideSumEvESplit (middle := 586728000) 18 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals12Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg12.drop 40) (ev12.drop 40) 2092388400 4986334800 = true) :=
  P.decideSumEvESplit (middle := 4767057360) 18 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount12 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg12 ev12 0 4986334800 = true) :=
  P.decideSumEvESplit (middle := 2092388400) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals12Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals12Drop rfl)

private def checkedCount12 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg12 ev12 0 total = true } :=
  ⟨4986334800, by decide +kernel⟩

private theorem sumOK12 :
    P.sumEvE 20 6 qt ow qmFlat seg12 ev12 0 4986334800 = true := checkedCount12.property

/-- Orbit minima `(α, orbit size)`, part 13. -/
private noncomputable def seg13 : List (ℕ × ℕ) :=
  [(21932749, 720), (21932750, 720), (21932751, 720), (21932753, 720), (21932755, 720), (21932757,
    720), (21932759, 720), (21932761, 720), (21932762, 720), (21932763, 720), (21932764, 360),
    (21932765, 720), (21932766, 720), (21932767, 720), (21932773, 720), (21932775, 720), (21932776,
    720), (21932777, 720), (21932778, 720), (21932779, 720), (21932780, 720), (21932781, 720),
    (21932782, 720), (21932783, 720), (21932785, 720), (21932787, 720), (21932788, 720), (21932789,
    720), (21932790, 720), (21932791, 720), (21932792, 720), (21932793, 720), (21932794, 720),
    (21932795, 720), (21932796, 720), (21932797, 720), (21932798, 720), (21932799, 720), (21932803,
    720), (21932807, 720), (21932810, 720), (21932811, 720), (21932813, 720), (21932814, 720),
    (21932815, 720), (21932817, 720), (21932818, 360), (21932819, 720), (21932821, 720), (21932822,
    720), (21932823, 720), (21932825, 720), (21932826, 720), (21932827, 720), (21932829, 720),
    (21932830, 720), (21932831, 720), (21932834, 720), (21932835, 720), (21932837, 720), (21932838,
    720), (21932839, 720), (21932842, 720), (21932843, 720), (21932845, 720), (21932846, 720),
    (21932847, 720), (21932848, 720), (21932849, 720), (21932850, 720), (21932851, 720), (21932852,
    720), (21932853, 720), (21932854, 720), (21932855, 720), (21932856, 720), (21932857, 720),
    (21932858, 720), (21932859, 720), (21932860, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev13 : List ℕ := []

private noncomputable def checkedSubtotals13From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg13.drop 24) (ev13.drop 24) 470713680 1479764160 = true) :=
  P.decideSumEvESplit (middle := 1033038720) 27 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals13 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg13 ev13 0 1479764160 = true) :=
  P.decideSumEvESplit (middle := 470713680) 24 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals13From1 rfl)

private def checkedCount13 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg13 ev13 0 total = true } :=
  ⟨1479764160, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals13 rfl⟩

private theorem sumOK13 :
    P.sumEvE 20 6 qt ow qmFlat seg13 ev13 0 1479764160 = true := checkedCount13.property

/-- Orbit minima `(α, orbit size)`, part 14. -/
private noncomputable def seg14 : List (ℕ × ℕ) :=
  [(21932861, 720), (21932862, 720), (21932863, 720), (21932866, 720), (21932867, 720), (21932869,
    720), (21932870, 720), (21932871, 720), (21932874, 720), (21932875, 720), (21932876, 720),
    (21932877, 720), (21932878, 720), (21932879, 720), (21932881, 720), (21932882, 720), (21932883,
    720), (21932885, 720), (21932886, 720), (21932887, 720), (21932888, 720), (21932889, 720),
    (21932890, 720), (21932891, 720), (21932892, 720), (21932893, 720), (21932894, 720), (21932895,
    720), (21932898, 720), (21932899, 720), (21932900, 720), (21932901, 720), (21932902, 720),
    (21932903, 720), (21932906, 720), (21932907, 720), (21932908, 720), (21932909, 720), (21932910,
    720), (21932911, 720), (21932912, 720), (21932913, 720), (21932914, 720), (21932915, 720),
    (21932916, 720), (21932917, 720), (21932918, 720), (21932919, 720), (21932920, 720), (21932921,
    720), (21932922, 720), (21932923, 720), (21932924, 720), (21932925, 720), (21932926, 720),
    (21932927, 720), (21932931, 720), (21932935, 720), (21932938, 720), (21932939, 720), (21932941,
    360), (21932942, 720), (21932943, 720), (21932945, 720), (21932947, 720), (21932949, 720),
    (21932950, 360), (21932951, 720), (21932953, 720), (21932954, 720), (21932955, 720), (21932957,
    720), (21932958, 720), (21932959, 720), (21932961, 720), (21932962, 720), (21932963, 720),
    (21932965, 720), (21932966, 720), (21932967, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev14 : List ℕ := []

private noncomputable def checkedSubtotals14From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg14.drop 28) (ev14.drop 28) 350683920 2008134720 = true) :=
  P.decideSumEvESplit (middle := 1097228160) 24 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals14 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg14 ev14 0 2008134720 = true) :=
  P.decideSumEvESplit (middle := 350683920) 28 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals14From1 rfl)

private def checkedCount14 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg14 ev14 0 total = true } :=
  ⟨2008134720, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals14 rfl⟩

private theorem sumOK14 :
    P.sumEvE 20 6 qt ow qmFlat seg14 ev14 0 2008134720 = true := checkedCount14.property

/-- Orbit minima `(α, orbit size)`, part 15. -/
private noncomputable def seg15 : List (ℕ × ℕ) :=
  [(21932969, 720), (21932970, 720), (21932971, 720), (21932973, 720), (21932974, 720), (21932975,
    720), (21932976, 720), (21932977, 720), (21932978, 720), (21932979, 720), (21932980, 720),
    (21932981, 720), (21932982, 720), (21932983, 720), (21932984, 720), (21932985, 720), (21932986,
    720), (21932987, 720), (21932988, 720), (21932989, 720), (21932990, 720), (21932991, 720),
    (21932993, 720), (21932994, 720), (21932995, 720), (21932997, 720), (21932998, 720), (21932999,
    720), (21933000, 720), (21933001, 720), (21933002, 720), (21933003, 720), (21933004, 720),
    (21933005, 720), (21933006, 720), (21933007, 720), (21933009, 720), (21933010, 720), (21933011,
    720), (21933013, 720), (21933014, 720), (21933015, 720), (21933016, 720), (21933017, 720),
    (21933018, 720), (21933019, 720), (21933020, 720), (21933021, 720), (21933022, 720), (21933023,
    720), (21933024, 720), (21933025, 720), (21933026, 720), (21933027, 720), (21933028, 720),
    (21933029, 720), (21933030, 720), (21933031, 720), (21933032, 720), (21933033, 720), (21933034,
    720), (21933035, 720), (21933036, 720), (21933037, 720), (21933038, 720), (21933039, 720),
    (21933040, 720), (21933041, 720), (21933042, 720), (21933043, 720), (21933044, 720), (21933045,
    720), (21933046, 720), (21933047, 720), (21933048, 720), (21933049, 720), (21933050, 720),
    (21933051, 720), (21933052, 720), (21933053, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev15 : List ℕ := []

private noncomputable def checkedSubtotals15From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg15.drop 28) (ev15.drop 28) 1568101680 5318253360 = true) :=
  P.decideSumEvESplit (middle := 2398223520) 26 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals15 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg15 ev15 0 5318253360 = true) :=
  P.decideSumEvESplit (middle := 1568101680) 28 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals15From1 rfl)

private def checkedCount15 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg15 ev15 0 total = true } :=
  ⟨5318253360, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals15 rfl⟩

private theorem sumOK15 :
    P.sumEvE 20 6 qt ow qmFlat seg15 ev15 0 5318253360 = true := checkedCount15.property

/-- Orbit minima `(α, orbit size)`, part 16. -/
private noncomputable def seg16 : List (ℕ × ℕ) :=
  [(21933054, 720), (21933055, 720), (21933719, 720), (21933720, 720), (21933721, 720), (21933722,
    720), (21933723, 720), (21933724, 720), (21933725, 720), (21933726, 720), (21933727, 720),
    (21933751, 360), (21933752, 720), (21933753, 720), (21933754, 720), (21933755, 720), (21933756,
    720), (21933757, 720), (21933758, 720), (21933759, 720), (21933768, 720), (21933769, 720),
    (21933770, 720), (21933771, 720), (21933772, 720), (21933773, 720), (21933774, 720), (21933775,
    720), (21933777, 720), (21933779, 720), (21933781, 720), (21933783, 720), (21933784, 720),
    (21933785, 720), (21933786, 720), (21933787, 720), (21933788, 720), (21933789, 720), (21933790,
    720), (21933791, 720), (21933797, 720), (21933799, 720), (21933800, 720), (21933801, 720),
    (21933802, 720), (21933803, 720), (21933804, 720), (21933805, 720), (21933806, 720), (21933807,
    720), (21933809, 720), (21933811, 720), (21933812, 720), (21933813, 720), (21933814, 720),
    (21933815, 720), (21933816, 720), (21933817, 720), (21933818, 720), (21933819, 720), (21933820,
    720), (21933821, 720), (21933822, 720), (21933823, 720), (21933826, 720), (21933827, 720),
    (21933829, 720), (21933830, 720), (21933831, 720), (21933834, 720), (21933835, 720), (21933837,
    720), (21933838, 720), (21933839, 720), (21933841, 720), (21933842, 720), (21933843, 720),
    (21933844, 720), (21933845, 720), (21933846, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev16 : List ℕ := []

private noncomputable def checkedSubtotals16From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg16.drop 28) (ev16.drop 28) 1142547840 3302549280 = true) :=
  P.decideSumEvESplit (middle := 2222475840) 24 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals16 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg16 ev16 0 3302549280 = true) :=
  P.decideSumEvESplit (middle := 1142547840) 28 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals16From1 rfl)

private def checkedCount16 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg16 ev16 0 total = true } :=
  ⟨3302549280, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals16 rfl⟩

private theorem sumOK16 :
    P.sumEvE 20 6 qt ow qmFlat seg16 ev16 0 3302549280 = true := checkedCount16.property

/-- Orbit minima `(α, orbit size)`, part 17. -/
private noncomputable def seg17 : List (ℕ × ℕ) :=
  [(21933847, 720), (21933849, 720), (21933850, 720), (21933851, 720), (21933852, 720), (21933853,
    720), (21933854, 720), (21933855, 720), (21933858, 720), (21933859, 720), (21933861, 720),
    (21933862, 720), (21933863, 720), (21933866, 720), (21933867, 720), (21933869, 720), (21933870,
    720), (21933871, 720), (21933872, 720), (21933873, 720), (21933874, 720), (21933875, 720),
    (21933876, 720), (21933877, 720), (21933878, 720), (21933879, 720), (21933880, 720), (21933881,
    720), (21933882, 720), (21933883, 720), (21933884, 720), (21933885, 720), (21933886, 720),
    (21933887, 720), (21933890, 720), (21933891, 720), (21933892, 720), (21933893, 720), (21933894,
    720), (21933895, 720), (21933898, 720), (21933899, 720), (21933900, 720), (21933901, 720),
    (21933902, 720), (21933903, 720), (21933904, 720), (21933905, 720), (21933906, 720), (21933907,
    720), (21933908, 720), (21933909, 720), (21933910, 720), (21933911, 720), (21933912, 720),
    (21933913, 720), (21933914, 720), (21933915, 720), (21933916, 720), (21933917, 720), (21933918,
    720), (21933919, 720), (21933922, 720), (21933923, 720), (21933924, 720), (21933925, 720),
    (21933926, 720), (21933927, 720), (21933930, 720), (21933931, 720), (21933932, 720), (21933933,
    720), (21933934, 720), (21933935, 720), (21933936, 720), (21933937, 720), (21933938, 720),
    (21933939, 720), (21933940, 720), (21933941, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev17 : List ℕ := []

private noncomputable def checkedSubtotals17From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg17.drop 26) (ev17.drop 26) 775851840 2929936320 = true) :=
  P.decideSumEvESplit (middle := 1705229280) 28 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals17 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg17 ev17 0 2929936320 = true) :=
  P.decideSumEvESplit (middle := 775851840) 26 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals17From1 rfl)

private def checkedCount17 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg17 ev17 0 total = true } :=
  ⟨2929936320, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals17 rfl⟩

private theorem sumOK17 :
    P.sumEvE 20 6 qt ow qmFlat seg17 ev17 0 2929936320 = true := checkedCount17.property

/-- Orbit minima `(α, orbit size)`, part 18. -/
private noncomputable def seg18 : List (ℕ × ℕ) :=
  [(21933942, 720), (21933943, 720), (21933944, 720), (21933945, 720), (21933946, 720), (21933947,
    720), (21933948, 720), (21933949, 720), (21933950, 720), (21933951, 720), (21933953, 720),
    (21933954, 720), (21933955, 720), (21933957, 720), (21933958, 720), (21933959, 720), (21933961,
    720), (21933962, 720), (21933963, 720), (21933965, 720), (21933966, 720), (21933967, 720),
    (21933968, 720), (21933969, 720), (21933970, 720), (21933971, 720), (21933972, 720), (21933973,
    720), (21933974, 720), (21933975, 720), (21933976, 720), (21933977, 720), (21933978, 720),
    (21933979, 720), (21933980, 720), (21933981, 720), (21933982, 720), (21933983, 720), (21933985,
    720), (21933986, 720), (21933987, 720), (21933989, 720), (21933990, 720), (21933991, 720),
    (21933993, 720), (21933994, 720), (21933995, 720), (21933997, 720), (21933998, 720), (21933999,
    720), (21934000, 720), (21934001, 720), (21934002, 720), (21934003, 720), (21934004, 720),
    (21934005, 720), (21934006, 720), (21934007, 720), (21934008, 720), (21934009, 720), (21934010,
    720), (21934011, 720), (21934012, 720), (21934013, 720), (21934014, 720), (21934015, 720),
    (21934016, 720), (21934017, 720), (21934018, 720), (21934019, 720), (21934020, 720), (21934021,
    720), (21934022, 720), (21934023, 720), (21934024, 720), (21934025, 720), (21934026, 720),
    (21934027, 720), (21934028, 720), (21934029, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev18 : List ℕ := []

private noncomputable def checkedSubtotals18From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg18.drop 26) (ev18.drop 26) 1643431680 6154767360 = true) :=
  P.decideSumEvESplit (middle := 3742529760) 28 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals18 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg18 ev18 0 6154767360 = true) :=
  P.decideSumEvESplit (middle := 1643431680) 26 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals18From1 rfl)

private def checkedCount18 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg18 ev18 0 total = true } :=
  ⟨6154767360, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals18 rfl⟩

private theorem sumOK18 :
    P.sumEvE 20 6 qt ow qmFlat seg18 ev18 0 6154767360 = true := checkedCount18.property

/-- Orbit minima `(α, orbit size)`, part 19. -/
private noncomputable def seg19 : List (ℕ × ℕ) :=
  [(21934030, 720), (21934031, 720), (21934032, 720), (21934033, 720), (21934034, 720), (21934035,
    720), (21934036, 720), (21934037, 720), (21934038, 720), (21934039, 720), (21934040, 720),
    (21934041, 720), (21934042, 720), (21934043, 720), (21934044, 720), (21934045, 720), (21934046,
    720), (21934047, 720), (21934048, 720), (21934049, 720), (21934050, 720), (21934051, 720),
    (21934052, 720), (21934053, 720), (21934054, 720), (21934055, 720), (21934056, 720), (21934057,
    720), (21934058, 720), (21934059, 720), (21934060, 720), (21934061, 720), (21934062, 720),
    (21934063, 720), (21934064, 720), (21934065, 720), (21934066, 720), (21934067, 720), (21934068,
    720), (21934069, 720), (21934070, 720), (21934071, 720), (21934072, 720), (21934073, 720),
    (21934074, 720), (21934075, 720), (21934076, 720), (21934077, 720), (21934078, 720), (21934079,
    720), (21934745, 720), (21934746, 720), (21934747, 720), (21934749, 720), (21934750, 720),
    (21934751, 720), (21934777, 360), (21934778, 720), (21934779, 720), (21934780, 720), (21934781,
    720), (21934782, 720), (21934783, 720), (21934789, 720), (21934791, 720), (21934793, 720),
    (21934794, 720), (21934795, 720), (21934796, 720), (21934797, 720), (21934798, 720), (21934799,
    720), (21934801, 720), (21934803, 720), (21934804, 720), (21934805, 720), (21934806, 720),
    (21934807, 720), (21934809, 720), (21934810, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev19 : List ℕ := []

private noncomputable def checkedSubtotals19Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg19.take 40) (ev19.take 40) 0 5127380640 = true) :=
  P.decideSumEvESplit (middle := 2254055040) 18 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals19Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg19.drop 40) (ev19.drop 40) 5127380640 8061220080 = true) :=
  P.decideSumEvESplit (middle := 7812306000) 19 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount19 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg19 ev19 0 8061220080 = true) :=
  P.decideSumEvESplit (middle := 5127380640) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals19Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals19Drop rfl)

private def checkedCount19 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg19 ev19 0 total = true } :=
  ⟨8061220080, by decide +kernel⟩

private theorem sumOK19 :
    P.sumEvE 20 6 qt ow qmFlat seg19 ev19 0 8061220080 = true := checkedCount19.property

/-- Orbit minima `(α, orbit size)`, part 20. -/
private noncomputable def seg20 : List (ℕ × ℕ) :=
  [(21934811, 720), (21934812, 720), (21934813, 720), (21934814, 720), (21934815, 720), (21934821,
    720), (21934823, 720), (21934824, 720), (21934825, 720), (21934826, 720), (21934827, 720),
    (21934828, 720), (21934829, 720), (21934830, 720), (21934831, 720), (21934832, 720), (21934833,
    720), (21934834, 720), (21934835, 720), (21934836, 720), (21934837, 720), (21934838, 720),
    (21934839, 720), (21934840, 720), (21934841, 720), (21934842, 720), (21934843, 720), (21934844,
    720), (21934845, 720), (21934846, 720), (21934847, 720), (21934850, 720), (21934851, 720),
    (21934854, 720), (21934855, 720), (21934858, 720), (21934859, 720), (21934862, 720), (21934863,
    720), (21934865, 720), (21934866, 720), (21934867, 720), (21934869, 720), (21934870, 720),
    (21934871, 720), (21934873, 720), (21934874, 720), (21934875, 720), (21934877, 720), (21934878,
    720), (21934879, 720), (21934882, 720), (21934883, 720), (21934885, 720), (21934886, 720),
    (21934887, 720), (21934890, 720), (21934891, 720), (21934893, 720), (21934894, 720), (21934895,
    720), (21934896, 720), (21934897, 720), (21934898, 720), (21934899, 720), (21934900, 720),
    (21934901, 720), (21934902, 720), (21934903, 720), (21934904, 720), (21934905, 720), (21934906,
    720), (21934907, 720), (21934908, 720), (21934909, 720), (21934910, 720), (21934911, 720),
    (21934914, 720), (21934915, 720), (21934916, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev20 : List ℕ := []

private noncomputable def checkedSubtotals20Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg20.take 40) (ev20.take 40) 0 1107151920 = true) :=
  P.decideSumEvESplit (middle := 496999440) 19 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals20Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg20.drop 40) (ev20.drop 40) 1107151920 2379733200 = true) :=
  P.decideSumEvESplit (middle := 1714780080) 21 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount20 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg20 ev20 0 2379733200 = true) :=
  P.decideSumEvESplit (middle := 1107151920) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals20Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals20Drop rfl)

private def checkedCount20 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg20 ev20 0 total = true } :=
  ⟨2379733200, by decide +kernel⟩

private theorem sumOK20 :
    P.sumEvE 20 6 qt ow qmFlat seg20 ev20 0 2379733200 = true := checkedCount20.property

/-- Orbit minima `(α, orbit size)`, part 21. -/
private noncomputable def seg21 : List (ℕ × ℕ) :=
  [(21934917, 720), (21934918, 720), (21934919, 720), (21934922, 720), (21934923, 720), (21934924,
    720), (21934925, 720), (21934926, 720), (21934927, 720), (21934929, 720), (21934930, 720),
    (21934931, 720), (21934932, 720), (21934933, 720), (21934934, 720), (21934935, 720), (21934937,
    720), (21934938, 720), (21934939, 720), (21934940, 720), (21934941, 720), (21934942, 720),
    (21934943, 720), (21934946, 720), (21934947, 720), (21934948, 720), (21934949, 720), (21934950,
    720), (21934951, 720), (21934954, 720), (21934955, 720), (21934956, 720), (21934957, 720),
    (21934958, 720), (21934959, 720), (21934960, 720), (21934961, 720), (21934962, 720), (21934963,
    720), (21934964, 720), (21934965, 720), (21934966, 720), (21934967, 720), (21934968, 720),
    (21934969, 720), (21934970, 720), (21934971, 720), (21934972, 720), (21934973, 720), (21934974,
    720), (21934975, 720), (21934978, 720), (21934979, 720), (21934982, 720), (21934983, 720),
    (21934986, 720), (21934987, 720), (21934990, 720), (21934991, 720), (21934993, 720), (21934994,
    720), (21934995, 720), (21934997, 720), (21934998, 720), (21934999, 720), (21935001, 720),
    (21935002, 720), (21935003, 720), (21935005, 720), (21935006, 720), (21935007, 720), (21935009,
    720), (21935010, 720), (21935011, 720), (21935013, 720), (21935014, 720), (21935015, 720),
    (21935017, 720), (21935018, 720), (21935019, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev21 : List ℕ := []

private noncomputable def checkedSubtotals21Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg21.take 40) (ev21.take 40) 0 1726158240 = true) :=
  P.decideSumEvESplit (middle := 442833840) 19 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals21Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg21.drop 40) (ev21.drop 40) 1726158240 3911214960 = true) :=
  P.decideSumEvESplit (middle := 3146152320) 19 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount21 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg21 ev21 0 3911214960 = true) :=
  P.decideSumEvESplit (middle := 1726158240) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals21Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals21Drop rfl)

private def checkedCount21 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg21 ev21 0 total = true } :=
  ⟨3911214960, by decide +kernel⟩

private theorem sumOK21 :
    P.sumEvE 20 6 qt ow qmFlat seg21 ev21 0 3911214960 = true := checkedCount21.property

/-- Orbit minima `(α, orbit size)`, part 22. -/
private noncomputable def seg22 : List (ℕ × ℕ) :=
  [(21935021, 720), (21935022, 720), (21935023, 720), (21935024, 720), (21935025, 720), (21935026,
    720), (21935027, 720), (21935028, 720), (21935029, 720), (21935030, 720), (21935031, 720),
    (21935032, 720), (21935033, 720), (21935034, 720), (21935035, 720), (21935036, 720), (21935037,
    720), (21935038, 720), (21935039, 720), (21935041, 720), (21935042, 720), (21935043, 720),
    (21935044, 720), (21935045, 720), (21935046, 720), (21935047, 720), (21935049, 720), (21935050,
    720), (21935051, 720), (21935052, 720), (21935053, 720), (21935054, 720), (21935055, 720),
    (21935057, 720), (21935058, 720), (21935059, 720), (21935060, 720), (21935061, 720), (21935062,
    720), (21935063, 720), (21935065, 720), (21935066, 720), (21935067, 720), (21935068, 720),
    (21935069, 720), (21935070, 720), (21935071, 720), (21935072, 720), (21935073, 720), (21935074,
    720), (21935075, 720), (21935076, 720), (21935077, 720), (21935078, 720), (21935079, 720),
    (21935080, 720), (21935081, 720), (21935082, 720), (21935083, 720), (21935084, 720), (21935085,
    720), (21935086, 720), (21935087, 720), (21935088, 720), (21935089, 720), (21935090, 720),
    (21935091, 720), (21935092, 720), (21935093, 720), (21935094, 720), (21935095, 720), (21935096,
    720), (21935097, 720), (21935098, 720), (21935099, 720), (21935100, 720), (21935101, 720),
    (21935102, 720), (21935103, 720), (21935770, 360)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev22 : List ℕ := []

private noncomputable def checkedSubtotals22From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg22.drop 26) (ev22.drop 26) 1629773280 6498975240 = true) :=
  P.decideSumEvESplit (middle := 3046621680) 29 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals22 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg22 ev22 0 6498975240 = true) :=
  P.decideSumEvESplit (middle := 1629773280) 26 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals22From1 rfl)

private def checkedCount22 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg22 ev22 0 total = true } :=
  ⟨6498975240, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals22 rfl⟩

private theorem sumOK22 :
    P.sumEvE 20 6 qt ow qmFlat seg22 ev22 0 6498975240 = true := checkedCount22.property

/-- Orbit minima `(α, orbit size)`, part 23. -/
private noncomputable def seg23 : List (ℕ × ℕ) :=
  [(21935771, 720), (21935772, 720), (21935773, 720), (21935774, 720), (21935775, 720), (21935803,
    360), (21935804, 720), (21935805, 720), (21935806, 720), (21935807, 720), (21935813, 720),
    (21935815, 720), (21935816, 720), (21935817, 720), (21935818, 720), (21935819, 720), (21935820,
    720), (21935821, 720), (21935822, 720), (21935823, 720), (21935825, 720), (21935827, 720),
    (21935828, 720), (21935829, 720), (21935830, 720), (21935831, 720), (21935832, 720), (21935833,
    720), (21935834, 720), (21935835, 720), (21935836, 720), (21935837, 720), (21935838, 720),
    (21935839, 720), (21935845, 720), (21935847, 720), (21935848, 720), (21935849, 720), (21935850,
    720), (21935851, 720), (21935852, 720), (21935853, 720), (21935854, 720), (21935855, 720),
    (21935856, 720), (21935857, 720), (21935858, 720), (21935859, 720), (21935860, 720), (21935861,
    720), (21935862, 720), (21935863, 720), (21935864, 720), (21935865, 720), (21935866, 720),
    (21935867, 720), (21935868, 720), (21935869, 720), (21935870, 720), (21935871, 720), (21935874,
    720), (21935875, 720), (21935877, 720), (21935878, 720), (21935879, 720), (21935882, 720),
    (21935883, 720), (21935885, 720), (21935886, 720), (21935887, 720), (21935889, 720), (21935890,
    720), (21935891, 720), (21935892, 720), (21935893, 720), (21935894, 720), (21935895, 720),
    (21935897, 720), (21935898, 720), (21935899, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev23 : List ℕ := []

private noncomputable def checkedSubtotals23Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg23.take 40) (ev23.take 40) 0 1593541440 = true) :=
  P.decideSumEvESplit (middle := 716618160) 20 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals23Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg23.drop 40) (ev23.drop 40) 1593541440 3748485600 = true) :=
  P.decideSumEvESplit (middle := 2877579360) 20 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount23 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg23 ev23 0 3748485600 = true) :=
  P.decideSumEvESplit (middle := 1593541440) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals23Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals23Drop rfl)

private def checkedCount23 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg23 ev23 0 total = true } :=
  ⟨3748485600, by decide +kernel⟩

private theorem sumOK23 :
    P.sumEvE 20 6 qt ow qmFlat seg23 ev23 0 3748485600 = true := checkedCount23.property

/-- All orbit minima of this file. -/
private noncomputable def seg : List (ℕ × ℕ) :=
  seg0 ++ (seg1 ++ (seg2 ++ (seg3 ++ (seg4 ++ (seg5 ++ (seg6 ++ (seg7 ++
  (seg8 ++ (seg9 ++ (seg10 ++ (seg11 ++ (seg12 ++ (seg13 ++ (seg14 ++ (seg15 ++ (seg16 ++ (seg17 ++
  (seg18 ++ (seg19 ++ (seg20 ++ (seg21 ++ (seg22 ++ (seg23)))))))))))))))))))))))

private theorem segOK : checkSeg 30 perms 21928659 21935900 seg = true :=
  checkSeg_of_columns orbitGroupSize orbitColumnsChecked (by decide +kernel)

theorem total : OrbitSeg 30 perms (P.leaf (20 + 6)) 21928659 21935900 1377360 111826284120 :=
  OrbitSeg.of_checkSum segOK (by decide +kernel)
    ((sumEvE_sum check rows elimOK flatOK sumOK0).append ((sumEvE_sum check rows elimOK flatOK
      sumOK1).append ((sumEvE_sum check rows elimOK flatOK sumOK2).append ((sumEvE_sum check rows
      elimOK flatOK sumOK3).append ((sumEvE_sum check rows elimOK flatOK sumOK4).append ((sumEvE_sum
      check rows elimOK flatOK sumOK5).append ((sumEvE_sum check rows elimOK flatOK sumOK6).append
      ((sumEvE_sum check rows elimOK flatOK sumOK7).append ((sumEvE_sum check rows elimOK flatOK
      sumOK8).append ((sumEvE_sum check rows elimOK flatOK sumOK9).append ((sumEvE_sum check rows
      elimOK flatOK sumOK10).append ((sumEvE_sum check rows elimOK flatOK sumOK11).append
      ((sumEvE_sum check rows elimOK flatOK sumOK12).append ((sumEvE_sum check rows elimOK flatOK
      sumOK13).append ((sumEvE_sum check rows elimOK flatOK sumOK14).append ((sumEvE_sum check rows
      elimOK flatOK sumOK15).append ((sumEvE_sum check rows elimOK flatOK sumOK16).append
      ((sumEvE_sum check rows elimOK flatOK sumOK17).append ((sumEvE_sum check rows elimOK flatOK
      sumOK18).append ((sumEvE_sum check rows elimOK flatOK sumOK19).append ((sumEvE_sum check rows
      elimOK flatOK sumOK20).append ((sumEvE_sum check rows elimOK flatOK sumOK21).append
      ((sumEvE_sum check rows elimOK flatOK sumOK22).append (sumEvE_sum check rows elimOK flatOK
      sumOK23))))))))))))))))))))))))
    (by decide +kernel)

end S424

end RACert.S6N0.C0

/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B025.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 10 through 14 of parameter rectangle B025. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B025

open FixedPoint

-- Use the direct evaluator for the kernel-checked block sums in this file.
@[instance_reducible] private def replayBlockDecision
    (count row : ℕ) (column : ℕ → ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (fun j ↦ term row (column j)) = some result) :=
  directSumDecision 52 22 masks params
    (directCell_eq 52 22 masks params) count row column result

@[instance_reducible] private def replayPrefixDecision (count row : ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (term row) = some result) :=
  replayBlockDecision count row id result

attribute [local instance] replayPrefixDecision replayBlockDecision

private theorem b10_0 : sumRange 4 (term 10) = some ⟨164732187337, 175208384681, 167118281303,
    178025733790⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨164732187337, 175208384681, 167118281303,
    178025733790⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨161863310403, 172278953434,
    164285339937, 175133873795⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨326595497740, 347487338115, 331403621240,
    353159607585⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨156279078716, 166574701498,
    158769842027, 169501358591⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨482874576456, 514062039613, 490173463267,
    522660966176⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨148213782409, 158331991654,
    150800101773, 161358080320⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨631088358865, 672394031267, 640973565040,
    684019046496⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 4 (fun j ↦ term 10 (16 + j)) = some ⟨137996473966, 147882773202,
    140696933930, 151027102976⟩ := by
  decide +kernel
private theorem part10_20 : sumRange 20 (term 10) = some ⟨769084832831, 820276804469, 781670498970,
    835046149472⟩ := appendBlock (f := term 10) (n := 16) (k := 4) part10_16 b10_16
private theorem b10_20 : sumRange 2 (fun j ↦ term 10 (20 + j)) = some ⟨64602239524, 69442353407,
    65998449592, 71061911411⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨833687072355, 889719157876, 847668948562, 906108060883⟩ :=
    appendBlock (f := term 10) (n := 20) (k := 2) part10_20 b10_20
private theorem b11_0 : sumRange 4 (term 11) = some ⟨158327684469, 169678573647, 161305566097,
    173161665604⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨158327684469, 169678573647, 161305566097,
    173161665604⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨155216999896, 166469486473,
    158215829180, 169974325282⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨313544684365, 336148060120, 319521395277,
    343135990886⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨149173270100, 160233275889,
    152212053876, 163779341475⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨462717954465, 496381336009, 471733449153,
    506915332361⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨140468009798, 151249391253,
    143561878796, 154851705359⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨603185964263, 647630727262, 615295327949,
    661767037720⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 4 (fun j ↦ term 11 (16 + j)) = some ⟨129483412157, 139910394468,
    132641800756, 143577561055⟩ := by
  decide +kernel
private theorem part11_20 : sumRange 20 (term 11) = some ⟨732669376420, 787541121730, 747937128705,
    805344598775⟩ := appendBlock (f := term 11) (n := 16) (k := 4) part11_16 b11_16
private theorem b11_20 : sumRange 2 (fun j ↦ term 11 (20 + j)) = some ⟨60035718008, 65095776417,
    61640124832, 66954235042⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨792705094428, 852636898147, 809577253537, 872298833817⟩ :=
    appendBlock (f := term 11) (n := 20) (k := 2) part11_20 b11_20
private theorem b12_0 : sumRange 4 (term 12) = some ⟨148204042440, 160288180944, 151765438742,
    164434238972⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨148204042440, 160288180944, 151765438742,
    164434238972⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨145018544861, 156958069970,
    148577395773, 161100742264⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨293222587301, 317246250914, 300342834515,
    325534981236⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨138832144942, 150491994006,
    142386757451, 154628435122⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨432054732243, 467738244920, 442729591966,
    480163416358⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨129923000249, 141185280568,
    133472619352, 145313053944⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨561977732492, 608923525488, 576202211318,
    625476470302⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 4 (fun j ↦ term 12 (16 + j)) = some ⟨118689072513, 129457539554,
    122232877153, 133573545280⟩ := by
  decide +kernel
private theorem part12_20 : sumRange 20 (term 12) = some ⟨680666805005, 738381065042, 698435088471,
    759050015582⟩ := appendBlock (f := term 12) (n := 16) (k := 4) part12_16 b12_16
private theorem b12_20 : sumRange 2 (fun j ↦ term 12 (20 + j)) = some ⟨54535622167, 59710868625,
    56304630202, 61762885959⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨735202427172, 798091933667, 754739718673, 820812901541⟩ :=
    appendBlock (f := term 12) (n := 20) (k := 2) part12_20 b12_20
private theorem b13_0 : sumRange 4 (term 13) = some ⟨134828900632, 147461800816, 138932326516,
    152233840287⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨134828900632, 147461800816, 138932326516,
    152233840287⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨131771041268, 144207381705,
    135840619508, 148942038969⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨266599941900, 291669182521, 274772946024,
    301175879256⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨125819383710, 137879468722,
    129826845593, 142544796015⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨392419325610, 429548651243, 404599791617,
    443720675271⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨117211080798, 128745004928,
    121137076221, 133317773998⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨509630406408, 558293656171, 525736867838,
    577038449269⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 4 (fun j ↦ term 13 (16 + j)) = some ⟨106300636226, 117194932215,
    110134740674, 121660713488⟩ := by
  decide +kernel
private theorem part13_20 : sumRange 20 (term 13) = some ⟨615931042634, 675488588386, 635871608512,
    698699162757⟩ := appendBlock (f := term 13) (n := 16) (k := 4) part13_16 b13_16
private theorem b13_20 : sumRange 2 (fun j ↦ term 13 (20 + j)) = some ⟨48462269406, 53644244222,
    50343378554, 55834284899⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨664393312040, 729132832608, 686214987066, 754533447656⟩ :=
    appendBlock (f := term 13) (n := 20) (k := 2) part13_20 b13_20
private theorem b14_0 : sumRange 4 (term 14) = some ⟨118767198456, 131720697967, 123336169398,
    137045440092⟩ := by
  decide +kernel
private theorem part14_4 : sumRange 4 (term 14) = some ⟨118767198456, 131720697967, 123336169398,
    137045440092⟩ := b14_0
private theorem b14_4 : sumRange 4 (fun j ↦ term 14 (4 + j)) = some ⟨116061162901, 128764875025,
    120559206402, 134011150873⟩ := by
  decide +kernel
private theorem part14_8 : sumRange 8 (term 14) = some ⟨234828361357, 260485572992, 243895375800,
    271056590965⟩ := appendBlock (f := term 14) (n := 4) (k := 4) part14_4 b14_4
private theorem b14_8 : sumRange 4 (fun j ↦ term 14 (8 + j)) = some ⟨110755250260, 122985214611,
    115123698736, 128087111989⟩ := by
  decide +kernel
private theorem part14_12 : sumRange 12 (term 14) = some ⟨345583611617, 383470787603, 359019074536,
    399143702954⟩ := appendBlock (f := term 14) (n := 8) (k := 4) part14_8 b14_8
private theorem b14_12 : sumRange 4 (fun j ↦ term 14 (12 + j)) = some ⟨102981095672, 114558266439,
    107181247810, 119470428901⟩ := by
  decide +kernel
private theorem part14_16 : sumRange 16 (term 14) = some ⟨448564707289, 498029054042, 466200322346,
    518614131855⟩ := appendBlock (f := term 14) (n := 12) (k := 4) part14_12 b14_12
private theorem b14_16 : sumRange 4 (fun j ↦ term 14 (16 + j)) = some ⟨92978997602, 103777802929,
    96993060201, 108476640450⟩ := by
  decide +kernel
private theorem part14_20 : sumRange 20 (term 14) = some ⟨541543704891, 601806856971, 563193382547,
    627090772305⟩ := appendBlock (f := term 14) (n := 16) (k := 4) part14_16 b14_16
private theorem b14_20 : sumRange 2 (fun j ↦ term 14 (20 + j)) = some ⟨42132598280, 47215247492,
    44068872406, 49482168454⟩ := by
  decide +kernel
theorem row14 : row 14 = some ⟨583676303171, 649022104463, 607262254953, 676572940759⟩ :=
    appendBlock (f := term 14) (n := 20) (k := 2) part14_20 b14_20

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B025

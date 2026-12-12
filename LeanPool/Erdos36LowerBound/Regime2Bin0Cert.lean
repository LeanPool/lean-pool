/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Regime2Eval

/-!
# Pure-Kernel Certificate for Regime II Bin 0
-/

@[expose] public section

open Erdos36.Regime2Eval

namespace Erdos36.Regime2Bin0Cert

/-- Sine coefficients for Regime II bin 0. -/
def bin0GamSin : List (Nat × Int) := [
  (1, Int.ofNat 284163488),
  (2, Int.negSucc 126927431),
  (3, Int.ofNat 32822963),
  (4, Int.negSucc 6187531),
  (5, Int.ofNat 19767773),
  (6, Int.ofNat 6220230),
  (7, Int.negSucc 13891986),
  (8, Int.negSucc 10499780),
  (9, Int.negSucc 11944400),
  (10, Int.negSucc 7744346),
  (11, Int.negSucc 6218851),
  (12, Int.negSucc 2888881),
  (13, Int.negSucc 912524)
]

/-- Frequency data for Regime II bin 0. -/
def bin0Freqs : List FreqItem := [
  ⟨false, Int.ofNat 40927273, Int.ofNat 9863, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 44837931, Int.ofNat 8876, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 47966458, Int.ofNat 74114, Int.ofNat 0⟩,
  ⟨true, Int.ofNat 13, Int.ofNat 509499, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 5887774, Int.ofNat 378530575, Int.ofNat 411545684⟩,
  ⟨false, Int.ofNat 26536050, Int.ofNat 1816189, Int.ofNat 600452011⟩,
  ⟨false, Int.ofNat 26692476, Int.ofNat 1503250, Int.ofNat 630568506⟩,
  ⟨false, Int.ofNat 8390596, Int.ofNat 157473412, Int.negSucc 325792521⟩,
  ⟨false, Int.ofNat 8547022, Int.ofNat 14771649, Int.negSucc 373201941⟩,
  ⟨false, Int.ofNat 12301254, Int.ofNat 24345465, Int.ofNat 1546770556⟩,
  ⟨false, Int.ofNat 15429781, Int.ofNat 15508922, Int.negSucc 1359352679⟩,
  ⟨false, Int.ofNat 19184013, Int.ofNat 5174354, Int.negSucc 399007008⟩,
  ⟨false, Int.ofNat 19184013, Int.ofNat 2042411, Int.negSucc 783314117⟩,
  ⟨false, Int.ofNat 26692476, Int.ofNat 470539, Int.ofNat 412524981⟩,
  ⟨false, Int.ofNat 33731661, Int.ofNat 1611260, Int.ofNat 974966620⟩,
  ⟨false, Int.ofNat 47027900, Int.ofNat 1029, Int.ofNat 62792046709⟩,
  ⟨false, Int.ofNat 47966458, Int.ofNat 28436, Int.negSucc 5562315989⟩,
  ⟨false, Int.ofNat 50000000, Int.ofNat 786, Int.negSucc 79337658314⟩
]

/-- Fixed-point data for Regime II bin 0. -/
def bin0Data : BinData where
  muLoNum := Int.ofNat 81
  muLoDen := Int.ofNat 25000
  muHiNum := Int.ofNat 149
  muHiDen := Int.ofNat 20000
  c0Num := Int.ofNat 601572274
  c1Num := Int.ofNat 123254609
  c2Num := Int.negSucc 326568788
  gamSin := bin0GamSin
  freqs := bin0Freqs
  b2Int := Int.ofNat 130

/-- Certified numerator lower bound for Regime II bin 0. -/
def bin0NumLo : Int := Int.ofNat 26163565673
/-- Certified denominator upper bound for Regime II bin 0. -/
def bin0DenHi : Int := Int.ofNat 68744970680

theorem h_bin0_b2 : checkB2 bin0Data = true := by decide +kernel
theorem h_bin0_numLo : checkNumLo bin0Data bin0NumLo = true := by decide +kernel
theorem h_bin0_ratio : 0 < bin0DenHi ∧ 38058 * bin0DenHi ≤ 100000 * bin0NumLo := by decide +kernel

/-- Fixed-point sample points for chunk 0 of Regime II bin 0. -/
def bin0Nodes0 : List Int := [Int.negSucc 1023, Int.negSucc 959, Int.negSucc 927, Int.negSucc 911,
  Int.negSucc 903, Int.negSucc 895, Int.negSucc 891, Int.negSucc 887, Int.negSucc 883]
theorem h_bin0_c0 : checkChunk bin0Data (Int.negSucc 1023) (Int.negSucc 883) bin0Nodes0 (Int.ofNat
  0) = true := by decide +kernel
/-- Fixed-point sample points for chunk 1 of Regime II bin 0. -/
def bin0Nodes1 : List Int := [Int.negSucc 883, Int.negSucc 879, Int.negSucc 875, Int.negSucc 873,
  Int.negSucc 871, Int.negSucc 869, Int.negSucc 867, Int.negSucc 865, Int.negSucc 863]
theorem h_bin0_c1 : checkChunk bin0Data (Int.negSucc 883) (Int.negSucc 863) bin0Nodes1 (Int.ofNat
  412348) = true := by decide +kernel
/-- Fixed-point sample points for chunk 2 of Regime II bin 0. -/
def bin0Nodes2 : List Int := [Int.negSucc 863, Int.negSucc 861, Int.negSucc 859, Int.negSucc 857,
  Int.negSucc 855, Int.negSucc 853, Int.negSucc 851, Int.negSucc 849, Int.negSucc 847]
theorem h_bin0_c2 : checkChunk bin0Data (Int.negSucc 863) (Int.negSucc 847) bin0Nodes2 (Int.ofNat
  525260) = true := by decide +kernel
/-- Fixed-point sample points for chunk 3 of Regime II bin 0. -/
def bin0Nodes3 : List Int := [Int.negSucc 847, Int.negSucc 845, Int.negSucc 843, Int.negSucc 841,
  Int.negSucc 839, Int.negSucc 837, Int.negSucc 835, Int.negSucc 833, Int.negSucc 831]
theorem h_bin0_c3 : checkChunk bin0Data (Int.negSucc 847) (Int.negSucc 831) bin0Nodes3 (Int.ofNat
  530823) = true := by decide +kernel
/-- Fixed-point sample points for chunk 4 of Regime II bin 0. -/
def bin0Nodes4 : List Int := [Int.negSucc 831, Int.negSucc 829, Int.negSucc 827, Int.negSucc 825,
  Int.negSucc 823, Int.negSucc 821, Int.negSucc 819, Int.negSucc 817, Int.negSucc 815]
theorem h_bin0_c4 : checkChunk bin0Data (Int.negSucc 831) (Int.negSucc 815) bin0Nodes4 (Int.ofNat
  532100) = true := by decide +kernel
/-- Fixed-point sample points for chunk 5 of Regime II bin 0. -/
def bin0Nodes5 : List Int := [Int.negSucc 815, Int.negSucc 813, Int.negSucc 811, Int.negSucc 809,
  Int.negSucc 807, Int.negSucc 805, Int.negSucc 803, Int.negSucc 801, Int.negSucc 799]
theorem h_bin0_c5 : checkChunk bin0Data (Int.negSucc 815) (Int.negSucc 799) bin0Nodes5 (Int.ofNat
  532374) = true := by decide +kernel
/-- Fixed-point sample points for chunk 6 of Regime II bin 0. -/
def bin0Nodes6 : List Int := [Int.negSucc 799, Int.negSucc 797, Int.negSucc 795, Int.negSucc 793,
  Int.negSucc 791, Int.negSucc 789, Int.negSucc 787, Int.negSucc 785, Int.negSucc 783]
theorem h_bin0_c6 : checkChunk bin0Data (Int.negSucc 799) (Int.negSucc 783) bin0Nodes6 (Int.ofNat
  532516) = true := by decide +kernel
/-- Fixed-point sample points for chunk 7 of Regime II bin 0. -/
def bin0Nodes7 : List Int := [Int.negSucc 783, Int.negSucc 781, Int.negSucc 779, Int.negSucc 777,
  Int.negSucc 775, Int.negSucc 773, Int.negSucc 771, Int.negSucc 769, Int.negSucc 767]
theorem h_bin0_c7 : checkChunk bin0Data (Int.negSucc 783) (Int.negSucc 767) bin0Nodes7 (Int.ofNat
  531587) = true := by decide +kernel
/-- Fixed-point sample points for chunk 8 of Regime II bin 0. -/
def bin0Nodes8 : List Int := [Int.negSucc 767, Int.negSucc 765, Int.negSucc 763, Int.negSucc 761,
  Int.negSucc 759, Int.negSucc 757, Int.negSucc 755, Int.negSucc 753, Int.negSucc 751]
theorem h_bin0_c8 : checkChunk bin0Data (Int.negSucc 767) (Int.negSucc 751) bin0Nodes8 (Int.ofNat
  531372) = true := by decide +kernel
/-- Fixed-point sample points for chunk 9 of Regime II bin 0. -/
def bin0Nodes9 : List Int := [Int.negSucc 751, Int.negSucc 749, Int.negSucc 747, Int.negSucc 745,
  Int.negSucc 743, Int.negSucc 741, Int.negSucc 739, Int.negSucc 737, Int.negSucc 735]
theorem h_bin0_c9 : checkChunk bin0Data (Int.negSucc 751) (Int.negSucc 735) bin0Nodes9 (Int.ofNat
  532569) = true := by decide +kernel
/-- Fixed-point sample points for chunk 10 of Regime II bin 0. -/
def bin0Nodes10 : List Int := [Int.negSucc 735, Int.negSucc 733, Int.negSucc 731, Int.negSucc 729,
  Int.negSucc 727, Int.negSucc 725, Int.negSucc 723, Int.negSucc 721, Int.negSucc 719]
theorem h_bin0_c10 : checkChunk bin0Data (Int.negSucc 735) (Int.negSucc 719) bin0Nodes10
  (Int.ofNat 531775) = true := by decide +kernel
/-- Fixed-point sample points for chunk 11 of Regime II bin 0. -/
def bin0Nodes11 : List Int := [Int.negSucc 719, Int.negSucc 717, Int.negSucc 715, Int.negSucc 713,
  Int.negSucc 711, Int.negSucc 709, Int.negSucc 707, Int.negSucc 705, Int.negSucc 703]
theorem h_bin0_c11 : checkChunk bin0Data (Int.negSucc 719) (Int.negSucc 703) bin0Nodes11
  (Int.ofNat 530558) = true := by decide +kernel
/-- Fixed-point sample points for chunk 12 of Regime II bin 0. -/
def bin0Nodes12 : List Int := [Int.negSucc 703, Int.negSucc 701, Int.negSucc 699, Int.negSucc 697,
  Int.negSucc 695, Int.negSucc 693, Int.negSucc 691, Int.negSucc 689, Int.negSucc 687]
theorem h_bin0_c12 : checkChunk bin0Data (Int.negSucc 703) (Int.negSucc 687) bin0Nodes12
  (Int.ofNat 532111) = true := by decide +kernel
/-- Fixed-point sample points for chunk 13 of Regime II bin 0. -/
def bin0Nodes13 : List Int := [Int.negSucc 687, Int.negSucc 685, Int.negSucc 683, Int.negSucc 681,
  Int.negSucc 679, Int.negSucc 677, Int.negSucc 675, Int.negSucc 673, Int.negSucc 671]
theorem h_bin0_c13 : checkChunk bin0Data (Int.negSucc 687) (Int.negSucc 671) bin0Nodes13
  (Int.ofNat 532968) = true := by decide +kernel
/-- Fixed-point sample points for chunk 14 of Regime II bin 0. -/
def bin0Nodes14 : List Int := [Int.negSucc 671, Int.negSucc 669, Int.negSucc 667, Int.negSucc 665,
  Int.negSucc 663, Int.negSucc 661, Int.negSucc 659, Int.negSucc 657, Int.negSucc 655]
theorem h_bin0_c14 : checkChunk bin0Data (Int.negSucc 671) (Int.negSucc 655) bin0Nodes14
  (Int.ofNat 531116) = true := by decide +kernel
/-- Fixed-point sample points for chunk 15 of Regime II bin 0. -/
def bin0Nodes15 : List Int := [Int.negSucc 655, Int.negSucc 653, Int.negSucc 651, Int.negSucc 649,
  Int.negSucc 647, Int.negSucc 645, Int.negSucc 643, Int.negSucc 641, Int.negSucc 639]
theorem h_bin0_c15 : checkChunk bin0Data (Int.negSucc 655) (Int.negSucc 639) bin0Nodes15
  (Int.ofNat 531748) = true := by decide +kernel
/-- Fixed-point sample points for chunk 16 of Regime II bin 0. -/
def bin0Nodes16 : List Int := [Int.negSucc 639, Int.negSucc 637, Int.negSucc 635, Int.negSucc 633,
  Int.negSucc 631, Int.negSucc 629, Int.negSucc 627, Int.negSucc 625, Int.negSucc 623]
theorem h_bin0_c16 : checkChunk bin0Data (Int.negSucc 639) (Int.negSucc 623) bin0Nodes16
  (Int.ofNat 534637) = true := by decide +kernel
/-- Fixed-point sample points for chunk 17 of Regime II bin 0. -/
def bin0Nodes17 : List Int := [Int.negSucc 623, Int.negSucc 621, Int.negSucc 619, Int.negSucc 617,
  Int.negSucc 615, Int.negSucc 613, Int.negSucc 611, Int.negSucc 609, Int.negSucc 607]
theorem h_bin0_c17 : checkChunk bin0Data (Int.negSucc 623) (Int.negSucc 607) bin0Nodes17
  (Int.ofNat 533094) = true := by decide +kernel
/-- Fixed-point sample points for chunk 18 of Regime II bin 0. -/
def bin0Nodes18 : List Int := [Int.negSucc 607, Int.negSucc 605, Int.negSucc 603, Int.negSucc 601,
  Int.negSucc 599, Int.negSucc 597, Int.negSucc 595, Int.negSucc 593, Int.negSucc 591]
theorem h_bin0_c18 : checkChunk bin0Data (Int.negSucc 607) (Int.negSucc 591) bin0Nodes18
  (Int.ofNat 531393) = true := by decide +kernel
/-- Fixed-point sample points for chunk 19 of Regime II bin 0. -/
def bin0Nodes19 : List Int := [Int.negSucc 591, Int.negSucc 589, Int.negSucc 587, Int.negSucc 585,
  Int.negSucc 583, Int.negSucc 581, Int.negSucc 579, Int.negSucc 577, Int.negSucc 575]
theorem h_bin0_c19 : checkChunk bin0Data (Int.negSucc 591) (Int.negSucc 575) bin0Nodes19
  (Int.ofNat 536691) = true := by decide +kernel
/-- Fixed-point sample points for chunk 20 of Regime II bin 0. -/
def bin0Nodes20 : List Int := [Int.negSucc 575, Int.negSucc 573, Int.negSucc 571, Int.negSucc 569,
  Int.negSucc 567, Int.negSucc 565, Int.negSucc 563, Int.negSucc 561, Int.negSucc 559]
theorem h_bin0_c20 : checkChunk bin0Data (Int.negSucc 575) (Int.negSucc 559) bin0Nodes20
  (Int.ofNat 537777) = true := by decide +kernel
/-- Fixed-point sample points for chunk 21 of Regime II bin 0. -/
def bin0Nodes21 : List Int := [Int.negSucc 559, Int.negSucc 557, Int.negSucc 555, Int.negSucc 553,
  Int.negSucc 551, Int.negSucc 549, Int.negSucc 547, Int.negSucc 545, Int.negSucc 543]
theorem h_bin0_c21 : checkChunk bin0Data (Int.negSucc 559) (Int.negSucc 543) bin0Nodes21
  (Int.ofNat 530412) = true := by decide +kernel
/-- Fixed-point sample points for chunk 22 of Regime II bin 0. -/
def bin0Nodes22 : List Int := [Int.negSucc 543, Int.negSucc 541, Int.negSucc 539, Int.negSucc 537,
  Int.negSucc 535, Int.negSucc 533, Int.negSucc 531, Int.negSucc 529, Int.negSucc 527]
theorem h_bin0_c22 : checkChunk bin0Data (Int.negSucc 543) (Int.negSucc 527) bin0Nodes22
  (Int.ofNat 536421) = true := by decide +kernel
/-- Fixed-point sample points for chunk 23 of Regime II bin 0. -/
def bin0Nodes23 : List Int := [Int.negSucc 527, Int.negSucc 525, Int.negSucc 523, Int.negSucc 521,
  Int.negSucc 519, Int.negSucc 517, Int.negSucc 515, Int.negSucc 513, Int.negSucc 511]
theorem h_bin0_c23 : checkChunk bin0Data (Int.negSucc 527) (Int.negSucc 511) bin0Nodes23
  (Int.ofNat 547233) = true := by decide +kernel
/-- Fixed-point sample points for chunk 24 of Regime II bin 0. -/
def bin0Nodes24 : List Int := [Int.negSucc 511, Int.negSucc 509, Int.negSucc 507, Int.negSucc 505,
  Int.negSucc 503, Int.negSucc 501, Int.negSucc 499, Int.negSucc 497, Int.negSucc 495]
theorem h_bin0_c24 : checkChunk bin0Data (Int.negSucc 511) (Int.negSucc 495) bin0Nodes24
  (Int.ofNat 535937) = true := by decide +kernel
/-- Fixed-point sample points for chunk 25 of Regime II bin 0. -/
def bin0Nodes25 : List Int := [Int.negSucc 495, Int.negSucc 493, Int.negSucc 491, Int.negSucc 489,
  Int.negSucc 487, Int.negSucc 485, Int.negSucc 483, Int.negSucc 481, Int.negSucc 479]
theorem h_bin0_c25 : checkChunk bin0Data (Int.negSucc 495) (Int.negSucc 479) bin0Nodes25
  (Int.ofNat 582884) = true := by decide +kernel
/-- Fixed-point sample points for chunk 26 of Regime II bin 0. -/
def bin0Nodes26 : List Int := [Int.negSucc 479, Int.negSucc 477, Int.negSucc 475, Int.negSucc 473,
  Int.negSucc 471, Int.negSucc 469, Int.negSucc 467, Int.negSucc 465, Int.negSucc 463]
theorem h_bin0_c26 : checkChunk bin0Data (Int.negSucc 479) (Int.negSucc 463) bin0Nodes26
  (Int.ofNat 725825) = true := by decide +kernel
/-- Fixed-point sample points for chunk 27 of Regime II bin 0. -/
def bin0Nodes27 : List Int := [Int.negSucc 463, Int.negSucc 461, Int.negSucc 459, Int.negSucc 457,
  Int.negSucc 455, Int.negSucc 453, Int.negSucc 451, Int.negSucc 449, Int.negSucc 447]
theorem h_bin0_c27 : checkChunk bin0Data (Int.negSucc 463) (Int.negSucc 447) bin0Nodes27
  (Int.ofNat 659296) = true := by decide +kernel
/-- Fixed-point sample points for chunk 28 of Regime II bin 0. -/
def bin0Nodes28 : List Int := [Int.negSucc 447, Int.negSucc 445, Int.negSucc 443, Int.negSucc 441,
  Int.negSucc 439, Int.negSucc 437, Int.negSucc 435, Int.negSucc 433, Int.negSucc 431]
theorem h_bin0_c28 : checkChunk bin0Data (Int.negSucc 447) (Int.negSucc 431) bin0Nodes28
  (Int.ofNat 725206) = true := by decide +kernel
/-- Fixed-point sample points for chunk 29 of Regime II bin 0. -/
def bin0Nodes29 : List Int := [Int.negSucc 431, Int.negSucc 429, Int.negSucc 427, Int.negSucc 423,
  Int.negSucc 419, Int.negSucc 415, Int.negSucc 407, Int.negSucc 399, Int.negSucc 383]
theorem h_bin0_c29 : checkChunk bin0Data (Int.negSucc 431) (Int.negSucc 383) bin0Nodes29
  (Int.ofNat 111702018) = true := by decide +kernel
/-- Fixed-point sample points for chunk 30 of Regime II bin 0. -/
def bin0Nodes30 : List Int := [Int.negSucc 383, Int.negSucc 367, Int.negSucc 351, Int.negSucc 319,
  Int.negSucc 255, Int.negSucc 191, Int.negSucc 127, Int.negSucc 95, Int.negSucc 63]
theorem h_bin0_c30 : checkChunk bin0Data (Int.negSucc 383) (Int.negSucc 63) bin0Nodes30 (Int.ofNat
  17544247191) = true := by decide +kernel
/-- Fixed-point sample points for chunk 31 of Regime II bin 0. -/
def bin0Nodes31 : List Int := [Int.negSucc 63, Int.negSucc 47, Int.negSucc 31, Int.negSucc 23,
  Int.negSucc 15, Int.negSucc 11, Int.negSucc 7, Int.negSucc 5, Int.negSucc 3]
theorem h_bin0_c31 : checkChunk bin0Data (Int.negSucc 63) (Int.negSucc 3) bin0Nodes31 (Int.ofNat
  290717466) = true := by decide +kernel
/-- Fixed-point sample points for chunk 32 of Regime II bin 0. -/
def bin0Nodes32 : List Int := [Int.negSucc 3, Int.ofNat 0, Int.ofNat 4, Int.ofNat 6, Int.ofNat 8,
  Int.ofNat 12, Int.ofNat 16, Int.ofNat 32, Int.ofNat 64]
theorem h_bin0_c32 : checkChunk bin0Data (Int.negSucc 3) (Int.ofNat 64) bin0Nodes32 (Int.ofNat
  1216415190) = true := by decide +kernel
/-- Fixed-point sample points for chunk 33 of Regime II bin 0. -/
def bin0Nodes33 : List Int := [Int.ofNat 64, Int.ofNat 128, Int.ofNat 192, Int.ofNat 256,
  Int.ofNat 320, Int.ofNat 384, Int.ofNat 416, Int.ofNat 448, Int.ofNat 464]
theorem h_bin0_c33 : checkChunk bin0Data (Int.ofNat 64) (Int.ofNat 464) bin0Nodes33 (Int.ofNat
  49276751645) = true := by decide +kernel
/-- Fixed-point sample points for chunk 34 of Regime II bin 0. -/
def bin0Nodes34 : List Int := [Int.ofNat 464, Int.ofNat 480, Int.ofNat 496, Int.ofNat 504,
  Int.ofNat 508, Int.ofNat 512, Int.ofNat 516, Int.ofNat 518, Int.ofNat 520]
theorem h_bin0_c34 : checkChunk bin0Data (Int.ofNat 464) (Int.ofNat 520) bin0Nodes34 (Int.ofNat
  278468415) = true := by decide +kernel
/-- Fixed-point sample points for chunk 35 of Regime II bin 0. -/
def bin0Nodes35 : List Int := [Int.ofNat 520, Int.ofNat 522, Int.ofNat 524, Int.ofNat 526,
  Int.ofNat 528, Int.ofNat 530, Int.ofNat 532, Int.ofNat 534, Int.ofNat 536]
theorem h_bin0_c35 : checkChunk bin0Data (Int.ofNat 520) (Int.ofNat 536) bin0Nodes35 (Int.ofNat
  831506) = true := by decide +kernel
/-- Fixed-point sample points for chunk 36 of Regime II bin 0. -/
def bin0Nodes36 : List Int := [Int.ofNat 536, Int.ofNat 538, Int.ofNat 540, Int.ofNat 542,
  Int.ofNat 544, Int.ofNat 546, Int.ofNat 548, Int.ofNat 550, Int.ofNat 552]
theorem h_bin0_c36 : checkChunk bin0Data (Int.ofNat 536) (Int.ofNat 552) bin0Nodes36 (Int.ofNat
  602812) = true := by decide +kernel
/-- Fixed-point sample points for chunk 37 of Regime II bin 0. -/
def bin0Nodes37 : List Int := [Int.ofNat 552, Int.ofNat 554, Int.ofNat 556, Int.ofNat 558,
  Int.ofNat 560, Int.ofNat 562, Int.ofNat 564, Int.ofNat 566, Int.ofNat 568]
theorem h_bin0_c37 : checkChunk bin0Data (Int.ofNat 552) (Int.ofNat 568) bin0Nodes37 (Int.ofNat
  645014) = true := by decide +kernel
/-- Fixed-point sample points for chunk 38 of Regime II bin 0. -/
def bin0Nodes38 : List Int := [Int.ofNat 568, Int.ofNat 570, Int.ofNat 572, Int.ofNat 574,
  Int.ofNat 576, Int.ofNat 578, Int.ofNat 580, Int.ofNat 582, Int.ofNat 584]
theorem h_bin0_c38 : checkChunk bin0Data (Int.ofNat 568) (Int.ofNat 584) bin0Nodes38 (Int.ofNat
  539546) = true := by decide +kernel
/-- Fixed-point sample points for chunk 39 of Regime II bin 0. -/
def bin0Nodes39 : List Int := [Int.ofNat 584, Int.ofNat 586, Int.ofNat 588, Int.ofNat 590,
  Int.ofNat 592, Int.ofNat 594, Int.ofNat 596, Int.ofNat 598, Int.ofNat 600]
theorem h_bin0_c39 : checkChunk bin0Data (Int.ofNat 584) (Int.ofNat 600) bin0Nodes39 (Int.ofNat
  539923) = true := by decide +kernel
/-- Fixed-point sample points for chunk 40 of Regime II bin 0. -/
def bin0Nodes40 : List Int := [Int.ofNat 600, Int.ofNat 602, Int.ofNat 604, Int.ofNat 606,
  Int.ofNat 608, Int.ofNat 610, Int.ofNat 612, Int.ofNat 614, Int.ofNat 616]
theorem h_bin0_c40 : checkChunk bin0Data (Int.ofNat 600) (Int.ofNat 616) bin0Nodes40 (Int.ofNat
  540301) = true := by decide +kernel
/-- Fixed-point sample points for chunk 41 of Regime II bin 0. -/
def bin0Nodes41 : List Int := [Int.ofNat 616, Int.ofNat 618, Int.ofNat 620, Int.ofNat 622,
  Int.ofNat 624, Int.ofNat 626, Int.ofNat 628, Int.ofNat 630, Int.ofNat 632]
theorem h_bin0_c41 : checkChunk bin0Data (Int.ofNat 616) (Int.ofNat 632) bin0Nodes41 (Int.ofNat
  528811) = true := by decide +kernel
/-- Fixed-point sample points for chunk 42 of Regime II bin 0. -/
def bin0Nodes42 : List Int := [Int.ofNat 632, Int.ofNat 634, Int.ofNat 636, Int.ofNat 638,
  Int.ofNat 640, Int.ofNat 642, Int.ofNat 644, Int.ofNat 646, Int.ofNat 648]
theorem h_bin0_c42 : checkChunk bin0Data (Int.ofNat 632) (Int.ofNat 648) bin0Nodes42 (Int.ofNat
  539189) = true := by decide +kernel
/-- Fixed-point sample points for chunk 43 of Regime II bin 0. -/
def bin0Nodes43 : List Int := [Int.ofNat 648, Int.ofNat 650, Int.ofNat 652, Int.ofNat 654,
  Int.ofNat 656, Int.ofNat 658, Int.ofNat 660, Int.ofNat 662, Int.ofNat 664]
theorem h_bin0_c43 : checkChunk bin0Data (Int.ofNat 648) (Int.ofNat 664) bin0Nodes43 (Int.ofNat
  532502) = true := by decide +kernel
/-- Fixed-point sample points for chunk 44 of Regime II bin 0. -/
def bin0Nodes44 : List Int := [Int.ofNat 664, Int.ofNat 666, Int.ofNat 668, Int.ofNat 670,
  Int.ofNat 672, Int.ofNat 674, Int.ofNat 676, Int.ofNat 678, Int.ofNat 680]
theorem h_bin0_c44 : checkChunk bin0Data (Int.ofNat 664) (Int.ofNat 680) bin0Nodes44 (Int.ofNat
  526287) = true := by decide +kernel
/-- Fixed-point sample points for chunk 45 of Regime II bin 0. -/
def bin0Nodes45 : List Int := [Int.ofNat 680, Int.ofNat 682, Int.ofNat 684, Int.ofNat 686,
  Int.ofNat 688, Int.ofNat 690, Int.ofNat 692, Int.ofNat 694, Int.ofNat 696]
theorem h_bin0_c45 : checkChunk bin0Data (Int.ofNat 680) (Int.ofNat 696) bin0Nodes45 (Int.ofNat
  543549) = true := by decide +kernel
/-- Fixed-point sample points for chunk 46 of Regime II bin 0. -/
def bin0Nodes46 : List Int := [Int.ofNat 696, Int.ofNat 698, Int.ofNat 700, Int.ofNat 702,
  Int.ofNat 704, Int.ofNat 706, Int.ofNat 708, Int.ofNat 710, Int.ofNat 712]
theorem h_bin0_c46 : checkChunk bin0Data (Int.ofNat 696) (Int.ofNat 712) bin0Nodes46 (Int.ofNat
  531034) = true := by decide +kernel
/-- Fixed-point sample points for chunk 47 of Regime II bin 0. -/
def bin0Nodes47 : List Int := [Int.ofNat 712, Int.ofNat 714, Int.ofNat 716, Int.ofNat 718,
  Int.ofNat 720, Int.ofNat 722, Int.ofNat 724, Int.ofNat 726, Int.ofNat 728]
theorem h_bin0_c47 : checkChunk bin0Data (Int.ofNat 712) (Int.ofNat 728) bin0Nodes47 (Int.ofNat
  507785) = true := by decide +kernel
/-- Fixed-point sample points for chunk 48 of Regime II bin 0. -/
def bin0Nodes48 : List Int := [Int.ofNat 728, Int.ofNat 730, Int.ofNat 732, Int.ofNat 734,
  Int.ofNat 736, Int.ofNat 738, Int.ofNat 740, Int.ofNat 742, Int.ofNat 744]
theorem h_bin0_c48 : checkChunk bin0Data (Int.ofNat 728) (Int.ofNat 744) bin0Nodes48 (Int.ofNat
  538644) = true := by decide +kernel
/-- Fixed-point sample points for chunk 49 of Regime II bin 0. -/
def bin0Nodes49 : List Int := [Int.ofNat 744, Int.ofNat 746, Int.ofNat 748, Int.ofNat 750,
  Int.ofNat 752, Int.ofNat 754, Int.ofNat 756, Int.ofNat 758, Int.ofNat 760]
theorem h_bin0_c49 : checkChunk bin0Data (Int.ofNat 744) (Int.ofNat 760) bin0Nodes49 (Int.ofNat
  523171) = true := by decide +kernel
/-- Fixed-point sample points for chunk 50 of Regime II bin 0. -/
def bin0Nodes50 : List Int := [Int.ofNat 760, Int.ofNat 762, Int.ofNat 764, Int.ofNat 766,
  Int.ofNat 768, Int.ofNat 770, Int.ofNat 772, Int.ofNat 774, Int.ofNat 776]
theorem h_bin0_c50 : checkChunk bin0Data (Int.ofNat 760) (Int.ofNat 776) bin0Nodes50 (Int.ofNat
  410517) = true := by decide +kernel
/-- Fixed-point sample points for chunk 51 of Regime II bin 0. -/
def bin0Nodes51 : List Int := [Int.ofNat 776, Int.ofNat 778, Int.ofNat 780, Int.ofNat 782,
  Int.ofNat 784, Int.ofNat 786, Int.ofNat 788, Int.ofNat 790, Int.ofNat 792]
theorem h_bin0_c51 : checkChunk bin0Data (Int.ofNat 776) (Int.ofNat 792) bin0Nodes51 (Int.ofNat
  443026) = true := by decide +kernel
/-- Fixed-point sample points for chunk 52 of Regime II bin 0. -/
def bin0Nodes52 : List Int := [Int.ofNat 792, Int.ofNat 794, Int.ofNat 796, Int.ofNat 798,
  Int.ofNat 800, Int.ofNat 802, Int.ofNat 804, Int.ofNat 806, Int.ofNat 808]
theorem h_bin0_c52 : checkChunk bin0Data (Int.ofNat 792) (Int.ofNat 808) bin0Nodes52 (Int.ofNat
  566053) = true := by decide +kernel
/-- Fixed-point sample points for chunk 53 of Regime II bin 0. -/
def bin0Nodes53 : List Int := [Int.ofNat 808, Int.ofNat 810, Int.ofNat 812, Int.ofNat 814,
  Int.ofNat 816, Int.ofNat 818, Int.ofNat 820, Int.ofNat 822, Int.ofNat 824]
theorem h_bin0_c53 : checkChunk bin0Data (Int.ofNat 808) (Int.ofNat 824) bin0Nodes53 (Int.ofNat
  219920) = true := by decide +kernel
/-- Fixed-point sample points for chunk 54 of Regime II bin 0. -/
def bin0Nodes54 : List Int := [Int.ofNat 824, Int.ofNat 826, Int.ofNat 828, Int.ofNat 832,
  Int.ofNat 834, Int.ofNat 836, Int.ofNat 838, Int.ofNat 840, Int.ofNat 842]
theorem h_bin0_c54 : checkChunk bin0Data (Int.ofNat 824) (Int.ofNat 842) bin0Nodes54 (Int.ofNat
  344001) = true := by decide +kernel
/-- Fixed-point sample points for chunk 55 of Regime II bin 0. -/
def bin0Nodes55 : List Int := [Int.ofNat 842, Int.ofNat 844, Int.ofNat 846, Int.ofNat 848,
  Int.ofNat 850, Int.ofNat 852, Int.ofNat 854, Int.ofNat 856, Int.ofNat 858]
theorem h_bin0_c55 : checkChunk bin0Data (Int.ofNat 842) (Int.ofNat 858) bin0Nodes55 (Int.ofNat
  618464) = true := by decide +kernel
/-- Fixed-point sample points for chunk 56 of Regime II bin 0. -/
def bin0Nodes56 : List Int := [Int.ofNat 858, Int.ofNat 860, Int.ofNat 864, Int.ofNat 868,
  Int.ofNat 872, Int.ofNat 880, Int.ofNat 888, Int.ofNat 896, Int.ofNat 912]
theorem h_bin0_c56 : checkChunk bin0Data (Int.ofNat 858) (Int.ofNat 912) bin0Nodes56 (Int.ofNat
  228669) = true := by decide +kernel
/-- Fixed-point sample points for chunk 57 of Regime II bin 0. -/
def bin0Nodes57 : List Int := [Int.ofNat 912, Int.ofNat 928, Int.ofNat 960, Int.ofNat 1024]
theorem h_bin0_c57 : checkChunk bin0Data (Int.ofNat 912) (Int.ofNat 1024) bin0Nodes57 (Int.ofNat
  0) = true := by decide +kernel

/-- Consecutive sampling chunks in group 0 of Regime II bin 0. -/
def bin0Group0 : List (Int × Int × List Int × Int) := [
  (Int.negSucc 1023, Int.negSucc 883, bin0Nodes0, Int.ofNat 0),
  (Int.negSucc 883, Int.negSucc 863, bin0Nodes1, Int.ofNat 412348),
  (Int.negSucc 863, Int.negSucc 847, bin0Nodes2, Int.ofNat 525260),
  (Int.negSucc 847, Int.negSucc 831, bin0Nodes3, Int.ofNat 530823),
  (Int.negSucc 831, Int.negSucc 815, bin0Nodes4, Int.ofNat 532100),
  (Int.negSucc 815, Int.negSucc 799, bin0Nodes5, Int.ofNat 532374),
  (Int.negSucc 799, Int.negSucc 783, bin0Nodes6, Int.ofNat 532516),
  (Int.negSucc 783, Int.negSucc 767, bin0Nodes7, Int.ofNat 531587),
  (Int.negSucc 767, Int.negSucc 751, bin0Nodes8, Int.ofNat 531372),
  (Int.negSucc 751, Int.negSucc 735, bin0Nodes9, Int.ofNat 532569),
  (Int.negSucc 735, Int.negSucc 719, bin0Nodes10, Int.ofNat 531775),
  (Int.negSucc 719, Int.negSucc 703, bin0Nodes11, Int.ofNat 530558),
  (Int.negSucc 703, Int.negSucc 687, bin0Nodes12, Int.ofNat 532111),
  (Int.negSucc 687, Int.negSucc 671, bin0Nodes13, Int.ofNat 532968),
  (Int.negSucc 671, Int.negSucc 655, bin0Nodes14, Int.ofNat 531116),
  (Int.negSucc 655, Int.negSucc 639, bin0Nodes15, Int.ofNat 531748),
  (Int.negSucc 639, Int.negSucc 623, bin0Nodes16, Int.ofNat 534637),
  (Int.negSucc 623, Int.negSucc 607, bin0Nodes17, Int.ofNat 533094),
  (Int.negSucc 607, Int.negSucc 591, bin0Nodes18, Int.ofNat 531393),
  (Int.negSucc 591, Int.negSucc 575, bin0Nodes19, Int.ofNat 536691)
]
theorem h_bin0_g0_ok : ∀ c ∈ bin0Group0, checkChunk bin0Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin0Group0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin0_c0
  · exact h_bin0_c1
  · exact h_bin0_c2
  · exact h_bin0_c3
  · exact h_bin0_c4
  · exact h_bin0_c5
  · exact h_bin0_c6
  · exact h_bin0_c7
  · exact h_bin0_c8
  · exact h_bin0_c9
  · exact h_bin0_c10
  · exact h_bin0_c11
  · exact h_bin0_c12
  · exact h_bin0_c13
  · exact h_bin0_c14
  · exact h_bin0_c15
  · exact h_bin0_c16
  · exact h_bin0_c17
  · exact h_bin0_c18
  · exact h_bin0_c19

/-- Consecutive sampling chunks in group 1 of Regime II bin 0. -/
def bin0Group1 : List (Int × Int × List Int × Int) := [
  (Int.negSucc 575, Int.negSucc 559, bin0Nodes20, Int.ofNat 537777),
  (Int.negSucc 559, Int.negSucc 543, bin0Nodes21, Int.ofNat 530412),
  (Int.negSucc 543, Int.negSucc 527, bin0Nodes22, Int.ofNat 536421),
  (Int.negSucc 527, Int.negSucc 511, bin0Nodes23, Int.ofNat 547233),
  (Int.negSucc 511, Int.negSucc 495, bin0Nodes24, Int.ofNat 535937),
  (Int.negSucc 495, Int.negSucc 479, bin0Nodes25, Int.ofNat 582884),
  (Int.negSucc 479, Int.negSucc 463, bin0Nodes26, Int.ofNat 725825),
  (Int.negSucc 463, Int.negSucc 447, bin0Nodes27, Int.ofNat 659296),
  (Int.negSucc 447, Int.negSucc 431, bin0Nodes28, Int.ofNat 725206),
  (Int.negSucc 431, Int.negSucc 383, bin0Nodes29, Int.ofNat 111702018),
  (Int.negSucc 383, Int.negSucc 63, bin0Nodes30, Int.ofNat 17544247191),
  (Int.negSucc 63, Int.negSucc 3, bin0Nodes31, Int.ofNat 290717466),
  (Int.negSucc 3, Int.ofNat 64, bin0Nodes32, Int.ofNat 1216415190),
  (Int.ofNat 64, Int.ofNat 464, bin0Nodes33, Int.ofNat 49276751645),
  (Int.ofNat 464, Int.ofNat 520, bin0Nodes34, Int.ofNat 278468415),
  (Int.ofNat 520, Int.ofNat 536, bin0Nodes35, Int.ofNat 831506),
  (Int.ofNat 536, Int.ofNat 552, bin0Nodes36, Int.ofNat 602812),
  (Int.ofNat 552, Int.ofNat 568, bin0Nodes37, Int.ofNat 645014),
  (Int.ofNat 568, Int.ofNat 584, bin0Nodes38, Int.ofNat 539546),
  (Int.ofNat 584, Int.ofNat 600, bin0Nodes39, Int.ofNat 539923)
]
theorem h_bin0_g1_ok : ∀ c ∈ bin0Group1, checkChunk bin0Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin0Group1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin0_c20
  · exact h_bin0_c21
  · exact h_bin0_c22
  · exact h_bin0_c23
  · exact h_bin0_c24
  · exact h_bin0_c25
  · exact h_bin0_c26
  · exact h_bin0_c27
  · exact h_bin0_c28
  · exact h_bin0_c29
  · exact h_bin0_c30
  · exact h_bin0_c31
  · exact h_bin0_c32
  · exact h_bin0_c33
  · exact h_bin0_c34
  · exact h_bin0_c35
  · exact h_bin0_c36
  · exact h_bin0_c37
  · exact h_bin0_c38
  · exact h_bin0_c39

/-- Consecutive sampling chunks in group 2 of Regime II bin 0. -/
def bin0Group2 : List (Int × Int × List Int × Int) := [
  (Int.ofNat 600, Int.ofNat 616, bin0Nodes40, Int.ofNat 540301),
  (Int.ofNat 616, Int.ofNat 632, bin0Nodes41, Int.ofNat 528811),
  (Int.ofNat 632, Int.ofNat 648, bin0Nodes42, Int.ofNat 539189),
  (Int.ofNat 648, Int.ofNat 664, bin0Nodes43, Int.ofNat 532502),
  (Int.ofNat 664, Int.ofNat 680, bin0Nodes44, Int.ofNat 526287),
  (Int.ofNat 680, Int.ofNat 696, bin0Nodes45, Int.ofNat 543549),
  (Int.ofNat 696, Int.ofNat 712, bin0Nodes46, Int.ofNat 531034),
  (Int.ofNat 712, Int.ofNat 728, bin0Nodes47, Int.ofNat 507785),
  (Int.ofNat 728, Int.ofNat 744, bin0Nodes48, Int.ofNat 538644),
  (Int.ofNat 744, Int.ofNat 760, bin0Nodes49, Int.ofNat 523171),
  (Int.ofNat 760, Int.ofNat 776, bin0Nodes50, Int.ofNat 410517),
  (Int.ofNat 776, Int.ofNat 792, bin0Nodes51, Int.ofNat 443026),
  (Int.ofNat 792, Int.ofNat 808, bin0Nodes52, Int.ofNat 566053),
  (Int.ofNat 808, Int.ofNat 824, bin0Nodes53, Int.ofNat 219920),
  (Int.ofNat 824, Int.ofNat 842, bin0Nodes54, Int.ofNat 344001),
  (Int.ofNat 842, Int.ofNat 858, bin0Nodes55, Int.ofNat 618464),
  (Int.ofNat 858, Int.ofNat 912, bin0Nodes56, Int.ofNat 228669),
  (Int.ofNat 912, Int.ofNat 1024, bin0Nodes57, Int.ofNat 0)
]
theorem h_bin0_g2_ok : ∀ c ∈ bin0Group2, checkChunk bin0Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin0Group2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  · exact h_bin0_c40
  · exact h_bin0_c41
  · exact h_bin0_c42
  · exact h_bin0_c43
  · exact h_bin0_c44
  · exact h_bin0_c45
  · exact h_bin0_c46
  · exact h_bin0_c47
  · exact h_bin0_c48
  · exact h_bin0_c49
  · exact h_bin0_c50
  · exact h_bin0_c51
  · exact h_bin0_c52
  · exact h_bin0_c53
  · exact h_bin0_c54
  · exact h_bin0_c55
  · exact h_bin0_c56
  · exact h_bin0_c57

/-- Assembled sampling chunks for Regime II bin 0. -/
def bin0Chunks : List (Int × Int × List Int × Int) := bin0Group0 ++ (bin0Group1 ++ (bin0Group2))

theorem h_bin0_chunks_ok : ∀ c ∈ bin0Chunks, checkChunk bin0Data c.1 c.2.1 c.2.2.1 c.2.2.2 =
  true := by
  intro c hc
  simp only [bin0Chunks, List.mem_append] at hc
  rcases hc with h0 | h1 | h2
  · exact h_bin0_g0_ok c h0
  · exact h_bin0_g1_ok c h1
  · exact h_bin0_g2_ok c h2

theorem h_bin0_g0_chain : checkGroupChain (Int.negSucc 1023) (Int.negSucc 575) bin0Group0 =
  true := by decide +kernel
theorem h_bin0_g0_sum : sumGroupBounds bin0Group0 = Int.ofNat 9987040 := by decide +kernel
theorem h_bin0_g1_chain : checkGroupChain (Int.negSucc 575) (Int.ofNat 600) bin0Group1 = true :=
  by decide +kernel
theorem h_bin0_g1_sum : sumGroupBounds bin0Group1 = Int.ofNat 68726841717 := by decide +kernel
theorem h_bin0_g2_chain : checkGroupChain (Int.ofNat 600) (Int.ofNat 1024) bin0Group2 = true := by
  decide
theorem h_bin0_g2_sum : sumGroupBounds bin0Group2 = Int.ofNat 8141923 := by decide +kernel

theorem h_bin0_chain : checkGroupChain (-2 * D2) (2 * D2) bin0Chunks = true := by
  unfold bin0Chunks
  refine checkGroupChain_append _ (Int.negSucc 575) _ _ _ h_bin0_g0_chain ?_
  refine checkGroupChain_append _ (Int.ofNat 600) _ _ _ h_bin0_g1_chain ?_
  exact h_bin0_g2_chain

theorem h_bin0_sum : sumGroupBounds bin0Chunks = bin0DenHi := by
  unfold bin0Chunks
  simp only [sumGroupBounds_append, h_bin0_g0_sum , h_bin0_g1_sum , h_bin0_g2_sum]
  decide

end Erdos36.Regime2Bin0Cert

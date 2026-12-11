/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Regime2Bin1Data

/-!
# Regime II bin 1 certificate chunks on the left interval
-/

@[expose] public section

open Erdos36.Regime2Eval

namespace Erdos36.Regime2Bin1Cert

/-- Fixed-point sample points for chunk 0 of Regime II bin 1. -/
def bin1Nodes0 : List Int := [Int.negSucc 1023, Int.negSucc 991, Int.negSucc 959, Int.negSucc 943,
  Int.negSucc 927, Int.negSucc 919, Int.negSucc 911, Int.negSucc 907, Int.negSucc 903]
theorem h_bin1_c0 : checkChunk bin1Data (Int.negSucc 1023) (Int.negSucc 903) bin1Nodes0 (Int.ofNat
  0) = true := by decide +kernel
/-- Fixed-point sample points for chunk 1 of Regime II bin 1. -/
def bin1Nodes1 : List Int := [Int.negSucc 903, Int.negSucc 899, Int.negSucc 895, Int.negSucc 893,
  Int.negSucc 891, Int.negSucc 889, Int.negSucc 887, Int.negSucc 885, Int.negSucc 883]
theorem h_bin1_c1 : checkChunk bin1Data (Int.negSucc 903) (Int.negSucc 883) bin1Nodes1 (Int.ofNat
  230011) = true := by decide +kernel
/-- Fixed-point sample points for chunk 2 of Regime II bin 1. -/
def bin1Nodes2 : List Int := [Int.negSucc 883, Int.negSucc 881, Int.negSucc 879, Int.negSucc 877,
  Int.negSucc 875, Int.negSucc 873, Int.negSucc 871, Int.negSucc 869, Int.negSucc 868]
theorem h_bin1_c2 : checkChunk bin1Data (Int.negSucc 883) (Int.negSucc 868) bin1Nodes2 (Int.ofNat
  1777217) = true := by decide +kernel
/-- Fixed-point sample points for chunk 3 of Regime II bin 1. -/
def bin1Nodes3 : List Int := [Int.negSucc 868, Int.negSucc 867, Int.negSucc 866, Int.negSucc 865,
  Int.negSucc 863, Int.negSucc 861, Int.negSucc 859, Int.negSucc 857, Int.negSucc 855]
theorem h_bin1_c3 : checkChunk bin1Data (Int.negSucc 868) (Int.negSucc 855) bin1Nodes3 (Int.ofNat
  833816) = true := by decide +kernel
/-- Fixed-point sample points for chunk 4 of Regime II bin 1. -/
def bin1Nodes4 : List Int := [Int.negSucc 855, Int.negSucc 853, Int.negSucc 851, Int.negSucc 849,
  Int.negSucc 847, Int.negSucc 845, Int.negSucc 844, Int.negSucc 843, Int.negSucc 841]
theorem h_bin1_c4 : checkChunk bin1Data (Int.negSucc 855) (Int.negSucc 841) bin1Nodes4 (Int.ofNat
  1033136) = true := by decide +kernel
/-- Fixed-point sample points for chunk 5 of Regime II bin 1. -/
def bin1Nodes5 : List Int := [Int.negSucc 841, Int.negSucc 839, Int.negSucc 837, Int.negSucc 835,
  Int.negSucc 833, Int.negSucc 831, Int.negSucc 829, Int.negSucc 827, Int.negSucc 825]
theorem h_bin1_c5 : checkChunk bin1Data (Int.negSucc 841) (Int.negSucc 825) bin1Nodes5 (Int.ofNat
  1873526) = true := by decide +kernel
/-- Fixed-point sample points for chunk 6 of Regime II bin 1. -/
def bin1Nodes6 : List Int := [Int.negSucc 825, Int.negSucc 823, Int.negSucc 821, Int.negSucc 819,
  Int.negSucc 817, Int.negSucc 815, Int.negSucc 814, Int.negSucc 813, Int.negSucc 812]
theorem h_bin1_c6 : checkChunk bin1Data (Int.negSucc 825) (Int.negSucc 812) bin1Nodes6 (Int.ofNat
  1316162) = true := by decide +kernel
/-- Fixed-point sample points for chunk 7 of Regime II bin 1. -/
def bin1Nodes7 : List Int := [Int.negSucc 812, Int.negSucc 811, Int.negSucc 810, Int.negSucc 809,
  Int.negSucc 808, Int.negSucc 807, Int.negSucc 806, Int.negSucc 805, Int.negSucc 804]
theorem h_bin1_c7 : checkChunk bin1Data (Int.negSucc 812) (Int.negSucc 804) bin1Nodes7 (Int.ofNat
  200593) = true := by decide +kernel
/-- Fixed-point sample points for chunk 8 of Regime II bin 1. -/
def bin1Nodes8 : List Int := [Int.negSucc 804, Int.negSucc 803, Int.negSucc 802, Int.negSucc 801,
  Int.negSucc 800, Int.negSucc 799, Int.negSucc 798, Int.negSucc 797, Int.negSucc 796]
theorem h_bin1_c8 : checkChunk bin1Data (Int.negSucc 804) (Int.negSucc 796) bin1Nodes8 (Int.ofNat
  182330) = true := by decide +kernel
/-- Fixed-point sample points for chunk 9 of Regime II bin 1. -/
def bin1Nodes9 : List Int := [Int.negSucc 796, Int.negSucc 795, Int.negSucc 794, Int.negSucc 793,
  Int.negSucc 792, Int.negSucc 791, Int.negSucc 790, Int.negSucc 789, Int.negSucc 788]
theorem h_bin1_c9 : checkChunk bin1Data (Int.negSucc 796) (Int.negSucc 788) bin1Nodes9 (Int.ofNat
  193637) = true := by decide +kernel
/-- Fixed-point sample points for chunk 10 of Regime II bin 1. -/
def bin1Nodes10 : List Int := [Int.negSucc 788, Int.negSucc 787, Int.negSucc 786, Int.negSucc 785,
  Int.negSucc 783, Int.negSucc 781, Int.negSucc 779, Int.negSucc 777, Int.negSucc 775]
theorem h_bin1_c10 : checkChunk bin1Data (Int.negSucc 788) (Int.negSucc 775) bin1Nodes10
  (Int.ofNat 1279953) = true := by decide +kernel
/-- Fixed-point sample points for chunk 11 of Regime II bin 1. -/
def bin1Nodes11 : List Int := [Int.negSucc 775, Int.negSucc 773, Int.negSucc 771, Int.negSucc 769,
  Int.negSucc 767, Int.negSucc 765, Int.negSucc 763, Int.negSucc 761, Int.negSucc 760]
theorem h_bin1_c11 : checkChunk bin1Data (Int.negSucc 775) (Int.negSucc 760) bin1Nodes11
  (Int.ofNat 1735968) = true := by decide +kernel
/-- Fixed-point sample points for chunk 12 of Regime II bin 1. -/
def bin1Nodes12 : List Int := [Int.negSucc 760, Int.negSucc 759, Int.negSucc 758, Int.negSucc 757,
  Int.negSucc 756, Int.negSucc 755, Int.negSucc 754, Int.negSucc 753, Int.negSucc 752]
theorem h_bin1_c12 : checkChunk bin1Data (Int.negSucc 760) (Int.negSucc 752) bin1Nodes12
  (Int.ofNat 234213) = true := by decide +kernel
/-- Fixed-point sample points for chunk 13 of Regime II bin 1. -/
def bin1Nodes13 : List Int := [Int.negSucc 752, Int.negSucc 751, Int.negSucc 750, Int.negSucc 749,
  Int.negSucc 748, Int.negSucc 747, Int.negSucc 746, Int.negSucc 745, Int.negSucc 744]
theorem h_bin1_c13 : checkChunk bin1Data (Int.negSucc 752) (Int.negSucc 744) bin1Nodes13
  (Int.ofNat 225451) = true := by decide +kernel
/-- Fixed-point sample points for chunk 14 of Regime II bin 1. -/
def bin1Nodes14 : List Int := [Int.negSucc 744, Int.negSucc 743, Int.negSucc 742, Int.negSucc 741,
  Int.negSucc 740, Int.negSucc 739, Int.negSucc 738, Int.negSucc 737, Int.negSucc 736]
theorem h_bin1_c14 : checkChunk bin1Data (Int.negSucc 744) (Int.negSucc 736) bin1Nodes14
  (Int.ofNat 225637) = true := by decide +kernel
/-- Fixed-point sample points for chunk 15 of Regime II bin 1. -/
def bin1Nodes15 : List Int := [Int.negSucc 736, Int.negSucc 735, Int.negSucc 734, Int.negSucc 733,
  Int.negSucc 732, Int.negSucc 731, Int.negSucc 730, Int.negSucc 729, Int.negSucc 728]
theorem h_bin1_c15 : checkChunk bin1Data (Int.negSucc 736) (Int.negSucc 728) bin1Nodes15
  (Int.ofNat 233626) = true := by decide +kernel
/-- Fixed-point sample points for chunk 16 of Regime II bin 1. -/
def bin1Nodes16 : List Int := [Int.negSucc 728, Int.negSucc 727, Int.negSucc 725, Int.negSucc 723,
  Int.negSucc 721, Int.negSucc 719, Int.negSucc 717, Int.negSucc 715, Int.negSucc 713]
theorem h_bin1_c16 : checkChunk bin1Data (Int.negSucc 728) (Int.negSucc 713) bin1Nodes16
  (Int.ofNat 1733720) = true := by decide +kernel
/-- Fixed-point sample points for chunk 17 of Regime II bin 1. -/
def bin1Nodes17 : List Int := [Int.negSucc 713, Int.negSucc 711, Int.negSucc 709, Int.negSucc 708,
  Int.negSucc 707, Int.negSucc 706, Int.negSucc 705, Int.negSucc 704, Int.negSucc 703]
theorem h_bin1_c17 : checkChunk bin1Data (Int.negSucc 713) (Int.negSucc 703) bin1Nodes17
  (Int.ofNat 671039) = true := by decide +kernel
/-- Fixed-point sample points for chunk 18 of Regime II bin 1. -/
def bin1Nodes18 : List Int := [Int.negSucc 703, Int.negSucc 702, Int.negSucc 701, Int.negSucc 700,
  Int.negSucc 699, Int.negSucc 698, Int.negSucc 697, Int.negSucc 696, Int.negSucc 695]
theorem h_bin1_c18 : checkChunk bin1Data (Int.negSucc 703) (Int.negSucc 695) bin1Nodes18
  (Int.ofNat 239693) = true := by decide +kernel
/-- Fixed-point sample points for chunk 19 of Regime II bin 1. -/
def bin1Nodes19 : List Int := [Int.negSucc 695, Int.negSucc 694, Int.negSucc 693, Int.negSucc 692,
  Int.negSucc 691, Int.negSucc 690, Int.negSucc 689, Int.negSucc 688, Int.negSucc 687]
theorem h_bin1_c19 : checkChunk bin1Data (Int.negSucc 695) (Int.negSucc 687) bin1Nodes19
  (Int.ofNat 236277) = true := by decide +kernel
/-- Fixed-point sample points for chunk 20 of Regime II bin 1. -/
def bin1Nodes20 : List Int := [Int.negSucc 687, Int.negSucc 686, Int.negSucc 685, Int.negSucc 684,
  Int.negSucc 683, Int.negSucc 682, Int.negSucc 681, Int.negSucc 680, Int.negSucc 679]
theorem h_bin1_c20 : checkChunk bin1Data (Int.negSucc 687) (Int.negSucc 679) bin1Nodes20
  (Int.ofNat 237425) = true := by decide +kernel
/-- Fixed-point sample points for chunk 21 of Regime II bin 1. -/
def bin1Nodes21 : List Int := [Int.negSucc 679, Int.negSucc 678, Int.negSucc 677, Int.negSucc 676,
  Int.negSucc 675, Int.negSucc 674, Int.negSucc 673, Int.negSucc 672, Int.negSucc 671]
theorem h_bin1_c21 : checkChunk bin1Data (Int.negSucc 679) (Int.negSucc 671) bin1Nodes21
  (Int.ofNat 241924) = true := by decide +kernel
/-- Fixed-point sample points for chunk 22 of Regime II bin 1. -/
def bin1Nodes22 : List Int := [Int.negSucc 671, Int.negSucc 670, Int.negSucc 669, Int.negSucc 668,
  Int.negSucc 667, Int.negSucc 665, Int.negSucc 663, Int.negSucc 661, Int.negSucc 659]
theorem h_bin1_c22 : checkChunk bin1Data (Int.negSucc 671) (Int.negSucc 659) bin1Nodes22
  (Int.ofNat 1097907) = true := by decide +kernel
/-- Fixed-point sample points for chunk 23 of Regime II bin 1. -/
def bin1Nodes23 : List Int := [Int.negSucc 659, Int.negSucc 657, Int.negSucc 656, Int.negSucc 655,
  Int.negSucc 654, Int.negSucc 653, Int.negSucc 652, Int.negSucc 651, Int.negSucc 650]
theorem h_bin1_c23 : checkChunk bin1Data (Int.negSucc 659) (Int.negSucc 650) bin1Nodes23
  (Int.ofNat 458585) = true := by decide +kernel
/-- Fixed-point sample points for chunk 24 of Regime II bin 1. -/
def bin1Nodes24 : List Int := [Int.negSucc 650, Int.negSucc 649, Int.negSucc 648, Int.negSucc 647,
  Int.negSucc 646, Int.negSucc 645, Int.negSucc 644, Int.negSucc 643, Int.negSucc 642]
theorem h_bin1_c24 : checkChunk bin1Data (Int.negSucc 650) (Int.negSucc 642) bin1Nodes24
  (Int.ofNat 241681) = true := by decide +kernel
/-- Fixed-point sample points for chunk 25 of Regime II bin 1. -/
def bin1Nodes25 : List Int := [Int.negSucc 642, Int.negSucc 641, Int.negSucc 640, Int.negSucc 639,
  Int.negSucc 638, Int.negSucc 637, Int.negSucc 636, Int.negSucc 635, Int.negSucc 634]
theorem h_bin1_c25 : checkChunk bin1Data (Int.negSucc 642) (Int.negSucc 634) bin1Nodes25
  (Int.ofNat 238393) = true := by decide +kernel
/-- Fixed-point sample points for chunk 26 of Regime II bin 1. -/
def bin1Nodes26 : List Int := [Int.negSucc 634, Int.negSucc 633, Int.negSucc 632, Int.negSucc 631,
  Int.negSucc 630, Int.negSucc 629, Int.negSucc 628, Int.negSucc 627, Int.negSucc 626]
theorem h_bin1_c26 : checkChunk bin1Data (Int.negSucc 634) (Int.negSucc 626) bin1Nodes26
  (Int.ofNat 238221) = true := by decide +kernel
/-- Fixed-point sample points for chunk 27 of Regime II bin 1. -/
def bin1Nodes27 : List Int := [Int.negSucc 626, Int.negSucc 625, Int.negSucc 624, Int.negSucc 623,
  Int.negSucc 622, Int.negSucc 621, Int.negSucc 620, Int.negSucc 619, Int.negSucc 618]
theorem h_bin1_c27 : checkChunk bin1Data (Int.negSucc 626) (Int.negSucc 618) bin1Nodes27
  (Int.ofNat 241141) = true := by decide +kernel
/-- Fixed-point sample points for chunk 28 of Regime II bin 1. -/
def bin1Nodes28 : List Int := [Int.negSucc 618, Int.negSucc 617, Int.negSucc 616, Int.negSucc 615,
  Int.negSucc 614, Int.negSucc 613, Int.negSucc 612, Int.negSucc 611, Int.negSucc 610]
theorem h_bin1_c28 : checkChunk bin1Data (Int.negSucc 618) (Int.negSucc 610) bin1Nodes28
  (Int.ofNat 244889) = true := by decide +kernel
/-- Fixed-point sample points for chunk 29 of Regime II bin 1. -/
def bin1Nodes29 : List Int := [Int.negSucc 610, Int.negSucc 609, Int.negSucc 607, Int.negSucc 605,
  Int.negSucc 603, Int.negSucc 601, Int.negSucc 600, Int.negSucc 599, Int.negSucc 598]
theorem h_bin1_c29 : checkChunk bin1Data (Int.negSucc 610) (Int.negSucc 598) bin1Nodes29
  (Int.ofNat 1097945) = true := by decide +kernel
/-- Fixed-point sample points for chunk 30 of Regime II bin 1. -/
def bin1Nodes30 : List Int := [Int.negSucc 598, Int.negSucc 597, Int.negSucc 596, Int.negSucc 595,
  Int.negSucc 594, Int.negSucc 593, Int.negSucc 592, Int.negSucc 591, Int.negSucc 590]
theorem h_bin1_c30 : checkChunk bin1Data (Int.negSucc 598) (Int.negSucc 590) bin1Nodes30
  (Int.ofNat 244267) = true := by decide +kernel
/-- Fixed-point sample points for chunk 31 of Regime II bin 1. -/
def bin1Nodes31 : List Int := [Int.negSucc 590, Int.negSucc 589, Int.negSucc 588, Int.negSucc 587,
  Int.negSucc 586, Int.negSucc 585, Int.negSucc 584, Int.negSucc 583, Int.negSucc 582]
theorem h_bin1_c31 : checkChunk bin1Data (Int.negSucc 590) (Int.negSucc 582) bin1Nodes31
  (Int.ofNat 241358) = true := by decide +kernel
/-- Fixed-point sample points for chunk 32 of Regime II bin 1. -/
def bin1Nodes32 : List Int := [Int.negSucc 582, Int.negSucc 581, Int.negSucc 580, Int.negSucc 579,
  Int.negSucc 578, Int.negSucc 577, Int.negSucc 576, Int.negSucc 575, Int.negSucc 574]
theorem h_bin1_c32 : checkChunk bin1Data (Int.negSucc 582) (Int.negSucc 574) bin1Nodes32
  (Int.ofNat 240243) = true := by decide +kernel
/-- Fixed-point sample points for chunk 33 of Regime II bin 1. -/
def bin1Nodes33 : List Int := [Int.negSucc 574, Int.negSucc 573, Int.negSucc 572, Int.negSucc 571,
  Int.negSucc 570, Int.negSucc 569, Int.negSucc 568, Int.negSucc 567, Int.negSucc 566]
theorem h_bin1_c33 : checkChunk bin1Data (Int.negSucc 574) (Int.negSucc 566) bin1Nodes33
  (Int.ofNat 241845) = true := by decide +kernel
/-- Fixed-point sample points for chunk 34 of Regime II bin 1. -/
def bin1Nodes34 : List Int := [Int.negSucc 566, Int.negSucc 565, Int.negSucc 564, Int.negSucc 563,
  Int.negSucc 562, Int.negSucc 561, Int.negSucc 560, Int.negSucc 559, Int.negSucc 558]
theorem h_bin1_c34 : checkChunk bin1Data (Int.negSucc 566) (Int.negSucc 558) bin1Nodes34
  (Int.ofNat 244934) = true := by decide +kernel
/-- Fixed-point sample points for chunk 35 of Regime II bin 1. -/
def bin1Nodes35 : List Int := [Int.negSucc 558, Int.negSucc 557, Int.negSucc 556, Int.negSucc 555,
  Int.negSucc 554, Int.negSucc 553, Int.negSucc 552, Int.negSucc 551, Int.negSucc 549]
theorem h_bin1_c35 : checkChunk bin1Data (Int.negSucc 558) (Int.negSucc 549) bin1Nodes35
  (Int.ofNat 460048) = true := by decide +kernel

end Erdos36.Regime2Bin1Cert

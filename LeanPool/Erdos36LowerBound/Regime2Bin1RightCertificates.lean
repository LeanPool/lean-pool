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
# Regime II bin 1 certificate chunks on the right interval
-/

@[expose] public section

open Erdos36.Regime2Eval

namespace Erdos36.Regime2Bin1Cert

/-- Fixed-point sample points for chunk 72 of Regime II bin 1. -/
def bin1Nodes72 : List Int := [Int.ofNat 534, Int.ofNat 535, Int.ofNat 536, Int.ofNat 537,
  Int.ofNat 538, Int.ofNat 539, Int.ofNat 540, Int.ofNat 542, Int.ofNat 543]
theorem h_bin1_c72 : checkChunk bin1Data (Int.ofNat 534) (Int.ofNat 543) bin1Nodes72 (Int.ofNat
  558663) = true := by decide +kernel
/-- Fixed-point sample points for chunk 73 of Regime II bin 1. -/
def bin1Nodes73 : List Int := [Int.ofNat 543, Int.ofNat 544, Int.ofNat 545, Int.ofNat 546,
  Int.ofNat 547, Int.ofNat 548, Int.ofNat 549, Int.ofNat 550, Int.ofNat 551]
theorem h_bin1_c73 : checkChunk bin1Data (Int.ofNat 543) (Int.ofNat 551) bin1Nodes73 (Int.ofNat
  430639) = true := by decide +kernel
/-- Fixed-point sample points for chunk 74 of Regime II bin 1. -/
def bin1Nodes74 : List Int := [Int.ofNat 551, Int.ofNat 552, Int.ofNat 553, Int.ofNat 554,
  Int.ofNat 555, Int.ofNat 556, Int.ofNat 557, Int.ofNat 558, Int.ofNat 559]
theorem h_bin1_c74 : checkChunk bin1Data (Int.ofNat 551) (Int.ofNat 559) bin1Nodes74 (Int.ofNat
  476960) = true := by decide +kernel
/-- Fixed-point sample points for chunk 75 of Regime II bin 1. -/
def bin1Nodes75 : List Int := [Int.ofNat 559, Int.ofNat 560, Int.ofNat 561, Int.ofNat 562,
  Int.ofNat 563, Int.ofNat 564, Int.ofNat 565, Int.ofNat 566, Int.ofNat 567]
theorem h_bin1_c75 : checkChunk bin1Data (Int.ofNat 559) (Int.ofNat 567) bin1Nodes75 (Int.ofNat
  369601) = true := by decide +kernel
/-- Fixed-point sample points for chunk 76 of Regime II bin 1. -/
def bin1Nodes76 : List Int := [Int.ofNat 567, Int.ofNat 568, Int.ofNat 569, Int.ofNat 570,
  Int.ofNat 571, Int.ofNat 572, Int.ofNat 573, Int.ofNat 574, Int.ofNat 575]
theorem h_bin1_c76 : checkChunk bin1Data (Int.ofNat 567) (Int.ofNat 575) bin1Nodes76 (Int.ofNat
  339286) = true := by decide +kernel
/-- Fixed-point sample points for chunk 77 of Regime II bin 1. -/
def bin1Nodes77 : List Int := [Int.ofNat 575, Int.ofNat 576, Int.ofNat 577, Int.ofNat 578,
  Int.ofNat 579, Int.ofNat 580, Int.ofNat 581, Int.ofNat 582, Int.ofNat 583]
theorem h_bin1_c77 : checkChunk bin1Data (Int.ofNat 575) (Int.ofNat 583) bin1Nodes77 (Int.ofNat
  217847) = true := by decide +kernel
/-- Fixed-point sample points for chunk 78 of Regime II bin 1. -/
def bin1Nodes78 : List Int := [Int.ofNat 583, Int.ofNat 584, Int.ofNat 585, Int.ofNat 586,
  Int.ofNat 587, Int.ofNat 588, Int.ofNat 589, Int.ofNat 590, Int.ofNat 591]
theorem h_bin1_c78 : checkChunk bin1Data (Int.ofNat 583) (Int.ofNat 591) bin1Nodes78 (Int.ofNat
  217349) = true := by decide +kernel
/-- Fixed-point sample points for chunk 79 of Regime II bin 1. -/
def bin1Nodes79 : List Int := [Int.ofNat 591, Int.ofNat 592, Int.ofNat 593, Int.ofNat 594,
  Int.ofNat 596, Int.ofNat 598, Int.ofNat 600, Int.ofNat 602, Int.ofNat 604]
theorem h_bin1_c79 : checkChunk bin1Data (Int.ofNat 591) (Int.ofNat 604) bin1Nodes79 (Int.ofNat
  1403148) = true := by decide +kernel
/-- Fixed-point sample points for chunk 80 of Regime II bin 1. -/
def bin1Nodes80 : List Int := [Int.ofNat 604, Int.ofNat 606, Int.ofNat 608, Int.ofNat 610,
  Int.ofNat 612, Int.ofNat 614, Int.ofNat 616, Int.ofNat 618, Int.ofNat 620]
theorem h_bin1_c80 : checkChunk bin1Data (Int.ofNat 604) (Int.ofNat 620) bin1Nodes80 (Int.ofNat
  2124894) = true := by decide +kernel
/-- Fixed-point sample points for chunk 81 of Regime II bin 1. -/
def bin1Nodes81 : List Int := [Int.ofNat 620, Int.ofNat 621, Int.ofNat 622, Int.ofNat 623,
  Int.ofNat 624, Int.ofNat 625, Int.ofNat 626, Int.ofNat 627, Int.ofNat 628]
theorem h_bin1_c81 : checkChunk bin1Data (Int.ofNat 620) (Int.ofNat 628) bin1Nodes81 (Int.ofNat
  263537) = true := by decide +kernel
/-- Fixed-point sample points for chunk 82 of Regime II bin 1. -/
def bin1Nodes82 : List Int := [Int.ofNat 628, Int.ofNat 629, Int.ofNat 630, Int.ofNat 631,
  Int.ofNat 632, Int.ofNat 633, Int.ofNat 634, Int.ofNat 635, Int.ofNat 636]
theorem h_bin1_c82 : checkChunk bin1Data (Int.ofNat 628) (Int.ofNat 636) bin1Nodes82 (Int.ofNat
  224216) = true := by decide +kernel
/-- Fixed-point sample points for chunk 83 of Regime II bin 1. -/
def bin1Nodes83 : List Int := [Int.ofNat 636, Int.ofNat 637, Int.ofNat 638, Int.ofNat 639,
  Int.ofNat 640, Int.ofNat 641, Int.ofNat 642, Int.ofNat 643, Int.ofNat 644]
theorem h_bin1_c83 : checkChunk bin1Data (Int.ofNat 636) (Int.ofNat 644) bin1Nodes83 (Int.ofNat
  223944) = true := by decide +kernel
/-- Fixed-point sample points for chunk 84 of Regime II bin 1. -/
def bin1Nodes84 : List Int := [Int.ofNat 644, Int.ofNat 645, Int.ofNat 646, Int.ofNat 647,
  Int.ofNat 648, Int.ofNat 649, Int.ofNat 650, Int.ofNat 652, Int.ofNat 654]
theorem h_bin1_c84 : checkChunk bin1Data (Int.ofNat 644) (Int.ofNat 654) bin1Nodes84 (Int.ofNat
  687126) = true := by decide +kernel
/-- Fixed-point sample points for chunk 85 of Regime II bin 1. -/
def bin1Nodes85 : List Int := [Int.ofNat 654, Int.ofNat 656, Int.ofNat 658, Int.ofNat 660,
  Int.ofNat 662, Int.ofNat 664, Int.ofNat 666, Int.ofNat 668, Int.ofNat 670]
theorem h_bin1_c85 : checkChunk bin1Data (Int.ofNat 654) (Int.ofNat 670) bin1Nodes85 (Int.ofNat
  2036248) = true := by decide +kernel
/-- Fixed-point sample points for chunk 86 of Regime II bin 1. -/
def bin1Nodes86 : List Int := [Int.ofNat 670, Int.ofNat 672, Int.ofNat 674, Int.ofNat 675,
  Int.ofNat 676, Int.ofNat 677, Int.ofNat 678, Int.ofNat 679, Int.ofNat 680]
theorem h_bin1_c86 : checkChunk bin1Data (Int.ofNat 670) (Int.ofNat 680) bin1Nodes86 (Int.ofNat
  686264) = true := by decide +kernel
/-- Fixed-point sample points for chunk 87 of Regime II bin 1. -/
def bin1Nodes87 : List Int := [Int.ofNat 680, Int.ofNat 681, Int.ofNat 682, Int.ofNat 683,
  Int.ofNat 684, Int.ofNat 685, Int.ofNat 686, Int.ofNat 687, Int.ofNat 688]
theorem h_bin1_c87 : checkChunk bin1Data (Int.ofNat 680) (Int.ofNat 688) bin1Nodes87 (Int.ofNat
  222127) = true := by decide +kernel
/-- Fixed-point sample points for chunk 88 of Regime II bin 1. -/
def bin1Nodes88 : List Int := [Int.ofNat 688, Int.ofNat 689, Int.ofNat 690, Int.ofNat 691,
  Int.ofNat 692, Int.ofNat 693, Int.ofNat 694, Int.ofNat 695, Int.ofNat 696]
theorem h_bin1_c88 : checkChunk bin1Data (Int.ofNat 688) (Int.ofNat 696) bin1Nodes88 (Int.ofNat
  212771) = true := by decide +kernel
/-- Fixed-point sample points for chunk 89 of Regime II bin 1. -/
def bin1Nodes89 : List Int := [Int.ofNat 696, Int.ofNat 697, Int.ofNat 698, Int.ofNat 699,
  Int.ofNat 700, Int.ofNat 701, Int.ofNat 702, Int.ofNat 703, Int.ofNat 704]
theorem h_bin1_c89 : checkChunk bin1Data (Int.ofNat 696) (Int.ofNat 704) bin1Nodes89 (Int.ofNat
  229223) = true := by decide +kernel
/-- Fixed-point sample points for chunk 90 of Regime II bin 1. -/
def bin1Nodes90 : List Int := [Int.ofNat 704, Int.ofNat 706, Int.ofNat 708, Int.ofNat 710,
  Int.ofNat 712, Int.ofNat 714, Int.ofNat 716, Int.ofNat 718, Int.ofNat 720]
theorem h_bin1_c90 : checkChunk bin1Data (Int.ofNat 704) (Int.ofNat 720) bin1Nodes90 (Int.ofNat
  1977657) = true := by decide +kernel
/-- Fixed-point sample points for chunk 91 of Regime II bin 1. -/
def bin1Nodes91 : List Int := [Int.ofNat 720, Int.ofNat 722, Int.ofNat 724, Int.ofNat 726,
  Int.ofNat 728, Int.ofNat 730, Int.ofNat 731, Int.ofNat 732, Int.ofNat 733]
theorem h_bin1_c91 : checkChunk bin1Data (Int.ofNat 720) (Int.ofNat 733) bin1Nodes91 (Int.ofNat
  1297998) = true := by decide +kernel
/-- Fixed-point sample points for chunk 92 of Regime II bin 1. -/
def bin1Nodes92 : List Int := [Int.ofNat 733, Int.ofNat 734, Int.ofNat 735, Int.ofNat 736,
  Int.ofNat 737, Int.ofNat 738, Int.ofNat 739, Int.ofNat 740, Int.ofNat 741]
theorem h_bin1_c92 : checkChunk bin1Data (Int.ofNat 733) (Int.ofNat 741) bin1Nodes92 (Int.ofNat
  191728) = true := by decide +kernel
/-- Fixed-point sample points for chunk 93 of Regime II bin 1. -/
def bin1Nodes93 : List Int := [Int.ofNat 741, Int.ofNat 742, Int.ofNat 743, Int.ofNat 744,
  Int.ofNat 745, Int.ofNat 746, Int.ofNat 747, Int.ofNat 748, Int.ofNat 749]
theorem h_bin1_c93 : checkChunk bin1Data (Int.ofNat 741) (Int.ofNat 749) bin1Nodes93 (Int.ofNat
  176813) = true := by decide +kernel
/-- Fixed-point sample points for chunk 94 of Regime II bin 1. -/
def bin1Nodes94 : List Int := [Int.ofNat 749, Int.ofNat 750, Int.ofNat 751, Int.ofNat 752,
  Int.ofNat 753, Int.ofNat 754, Int.ofNat 755, Int.ofNat 756, Int.ofNat 757]
theorem h_bin1_c94 : checkChunk bin1Data (Int.ofNat 749) (Int.ofNat 757) bin1Nodes94 (Int.ofNat
  195845) = true := by decide +kernel
/-- Fixed-point sample points for chunk 95 of Regime II bin 1. -/
def bin1Nodes95 : List Int := [Int.ofNat 757, Int.ofNat 758, Int.ofNat 760, Int.ofNat 762,
  Int.ofNat 764, Int.ofNat 766, Int.ofNat 768, Int.ofNat 770, Int.ofNat 772]
theorem h_bin1_c95 : checkChunk bin1Data (Int.ofNat 757) (Int.ofNat 772) bin1Nodes95 (Int.ofNat
  1736335) = true := by decide +kernel
/-- Fixed-point sample points for chunk 96 of Regime II bin 1. -/
def bin1Nodes96 : List Int := [Int.ofNat 772, Int.ofNat 774, Int.ofNat 776, Int.ofNat 778,
  Int.ofNat 780, Int.ofNat 782, Int.ofNat 784, Int.ofNat 786, Int.ofNat 787]
theorem h_bin1_c96 : checkChunk bin1Data (Int.ofNat 772) (Int.ofNat 787) bin1Nodes96 (Int.ofNat
  1687919) = true := by decide +kernel
/-- Fixed-point sample points for chunk 97 of Regime II bin 1. -/
def bin1Nodes97 : List Int := [Int.ofNat 787, Int.ofNat 788, Int.ofNat 789, Int.ofNat 790,
  Int.ofNat 791, Int.ofNat 792, Int.ofNat 793, Int.ofNat 794, Int.ofNat 795]
theorem h_bin1_c97 : checkChunk bin1Data (Int.ofNat 787) (Int.ofNat 795) bin1Nodes97 (Int.ofNat
  118985) = true := by decide +kernel
/-- Fixed-point sample points for chunk 98 of Regime II bin 1. -/
def bin1Nodes98 : List Int := [Int.ofNat 795, Int.ofNat 796, Int.ofNat 797, Int.ofNat 798,
  Int.ofNat 799, Int.ofNat 800, Int.ofNat 801, Int.ofNat 802, Int.ofNat 803]
theorem h_bin1_c98 : checkChunk bin1Data (Int.ofNat 795) (Int.ofNat 803) bin1Nodes98 (Int.ofNat
  71959) = true := by decide +kernel
/-- Fixed-point sample points for chunk 99 of Regime II bin 1. -/
def bin1Nodes99 : List Int := [Int.ofNat 803, Int.ofNat 804, Int.ofNat 805, Int.ofNat 806,
  Int.ofNat 807, Int.ofNat 808, Int.ofNat 809, Int.ofNat 810, Int.ofNat 811]
theorem h_bin1_c99 : checkChunk bin1Data (Int.ofNat 803) (Int.ofNat 811) bin1Nodes99 (Int.ofNat
  96001) = true := by decide +kernel
/-- Fixed-point sample points for chunk 100 of Regime II bin 1. -/
def bin1Nodes100 : List Int := [Int.ofNat 811, Int.ofNat 812, Int.ofNat 813, Int.ofNat 814,
  Int.ofNat 815, Int.ofNat 816, Int.ofNat 818, Int.ofNat 820, Int.ofNat 822]
theorem h_bin1_c100 : checkChunk bin1Data (Int.ofNat 811) (Int.ofNat 822) bin1Nodes100 (Int.ofNat
  822826) = true := by decide +kernel
/-- Fixed-point sample points for chunk 101 of Regime II bin 1. -/
def bin1Nodes101 : List Int := [Int.ofNat 822, Int.ofNat 824, Int.ofNat 826, Int.ofNat 828,
  Int.ofNat 830, Int.ofNat 832, Int.ofNat 834, Int.ofNat 836, Int.ofNat 838]
theorem h_bin1_c101 : checkChunk bin1Data (Int.ofNat 822) (Int.ofNat 838) bin1Nodes101 (Int.ofNat
  1932803) = true := by decide +kernel
/-- Fixed-point sample points for chunk 102 of Regime II bin 1. -/
def bin1Nodes102 : List Int := [Int.ofNat 838, Int.ofNat 840, Int.ofNat 842, Int.ofNat 844,
  Int.ofNat 846, Int.ofNat 848, Int.ofNat 850, Int.ofNat 852, Int.ofNat 854]
theorem h_bin1_c102 : checkChunk bin1Data (Int.ofNat 838) (Int.ofNat 854) bin1Nodes102 (Int.ofNat
  1137955) = true := by decide +kernel
/-- Fixed-point sample points for chunk 103 of Regime II bin 1. -/
def bin1Nodes103 : List Int := [Int.ofNat 854, Int.ofNat 856, Int.ofNat 858, Int.ofNat 860,
  Int.ofNat 862, Int.ofNat 864, Int.ofNat 866, Int.ofNat 868, Int.ofNat 870]
theorem h_bin1_c103 : checkChunk bin1Data (Int.ofNat 854) (Int.ofNat 870) bin1Nodes103 (Int.ofNat
  774157) = true := by decide +kernel
/-- Fixed-point sample points for chunk 104 of Regime II bin 1. -/
def bin1Nodes104 : List Int := [Int.ofNat 870, Int.ofNat 872, Int.ofNat 874, Int.ofNat 876,
  Int.ofNat 878, Int.ofNat 880, Int.ofNat 882, Int.ofNat 884, Int.ofNat 886]
theorem h_bin1_c104 : checkChunk bin1Data (Int.ofNat 870) (Int.ofNat 886) bin1Nodes104 (Int.ofNat
  1839839) = true := by decide +kernel
/-- Fixed-point sample points for chunk 105 of Regime II bin 1. -/
def bin1Nodes105 : List Int := [Int.ofNat 886, Int.ofNat 888, Int.ofNat 890, Int.ofNat 892,
  Int.ofNat 894, Int.ofNat 896, Int.ofNat 900, Int.ofNat 904, Int.ofNat 908]
theorem h_bin1_c105 : checkChunk bin1Data (Int.ofNat 886) (Int.ofNat 908) bin1Nodes105 (Int.ofNat
  181429) = true := by decide +kernel
/-- Fixed-point sample points for chunk 106 of Regime II bin 1. -/
def bin1Nodes106 : List Int := [Int.ofNat 908, Int.ofNat 912, Int.ofNat 920, Int.ofNat 928,
  Int.ofNat 944, Int.ofNat 960, Int.ofNat 976, Int.ofNat 992, Int.ofNat 1024]
theorem h_bin1_c106 : checkChunk bin1Data (Int.ofNat 908) (Int.ofNat 1024) bin1Nodes106 (Int.ofNat
  0) = true := by decide +kernel

end Erdos36.Regime2Bin1Cert

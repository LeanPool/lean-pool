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
# Regime II bin 1 certificate chunks on the middle interval
-/

@[expose] public section

open Erdos36.Regime2Eval

namespace Erdos36.Regime2Bin1Cert

/-- Fixed-point sample points for chunk 36 of Regime II bin 1. -/
def bin1Nodes36 : List Int := [Int.negSucc 549, Int.negSucc 548, Int.negSucc 547, Int.negSucc 545,
  Int.negSucc 544, Int.negSucc 543, Int.negSucc 542, Int.negSucc 541, Int.negSucc 540]
theorem h_bin1_c36 : checkChunk bin1Data (Int.negSucc 549) (Int.negSucc 540) bin1Nodes36
  (Int.ofNat 459134) = true := by decide +kernel
/-- Fixed-point sample points for chunk 37 of Regime II bin 1. -/
def bin1Nodes37 : List Int := [Int.negSucc 540, Int.negSucc 539, Int.negSucc 538, Int.negSucc 537,
  Int.negSucc 536, Int.negSucc 535, Int.negSucc 534, Int.negSucc 533, Int.negSucc 532]
theorem h_bin1_c37 : checkChunk bin1Data (Int.negSucc 540) (Int.negSucc 532) bin1Nodes37
  (Int.ofNat 243387) = true := by decide +kernel
/-- Fixed-point sample points for chunk 38 of Regime II bin 1. -/
def bin1Nodes38 : List Int := [Int.negSucc 532, Int.negSucc 531, Int.negSucc 530, Int.negSucc 529,
  Int.negSucc 528, Int.negSucc 527, Int.negSucc 526, Int.negSucc 525, Int.negSucc 524]
theorem h_bin1_c38 : checkChunk bin1Data (Int.negSucc 532) (Int.negSucc 524) bin1Nodes38
  (Int.ofNat 241253) = true := by decide +kernel
/-- Fixed-point sample points for chunk 39 of Regime II bin 1. -/
def bin1Nodes39 : List Int := [Int.negSucc 524, Int.negSucc 523, Int.negSucc 522, Int.negSucc 521,
  Int.negSucc 520, Int.negSucc 519, Int.negSucc 518, Int.negSucc 517, Int.negSucc 516]
theorem h_bin1_c39 : checkChunk bin1Data (Int.negSucc 524) (Int.negSucc 516) bin1Nodes39
  (Int.ofNat 241857) = true := by decide +kernel
/-- Fixed-point sample points for chunk 40 of Regime II bin 1. -/
def bin1Nodes40 : List Int := [Int.negSucc 516, Int.negSucc 515, Int.negSucc 514, Int.negSucc 513,
  Int.negSucc 512, Int.negSucc 511, Int.negSucc 510, Int.negSucc 509, Int.negSucc 508]
theorem h_bin1_c40 : checkChunk bin1Data (Int.negSucc 516) (Int.negSucc 508) bin1Nodes40
  (Int.ofNat 245189) = true := by decide +kernel
/-- Fixed-point sample points for chunk 41 of Regime II bin 1. -/
def bin1Nodes41 : List Int := [Int.negSucc 508, Int.negSucc 507, Int.negSucc 506, Int.negSucc 505,
  Int.negSucc 504, Int.negSucc 503, Int.negSucc 501, Int.negSucc 499, Int.negSucc 497]
theorem h_bin1_c41 : checkChunk bin1Data (Int.negSucc 508) (Int.negSucc 497) bin1Nodes41
  (Int.ofNat 889008) = true := by decide +kernel
/-- Fixed-point sample points for chunk 42 of Regime II bin 1. -/
def bin1Nodes42 : List Int := [Int.negSucc 497, Int.negSucc 495, Int.negSucc 493, Int.negSucc 492,
  Int.negSucc 491, Int.negSucc 490, Int.negSucc 489, Int.negSucc 488, Int.negSucc 487]
theorem h_bin1_c42 : checkChunk bin1Data (Int.negSucc 497) (Int.negSucc 487) bin1Nodes42
  (Int.ofNat 676303) = true := by decide +kernel
/-- Fixed-point sample points for chunk 43 of Regime II bin 1. -/
def bin1Nodes43 : List Int := [Int.negSucc 487, Int.negSucc 486, Int.negSucc 485, Int.negSucc 484,
  Int.negSucc 483, Int.negSucc 482, Int.negSucc 481, Int.negSucc 480, Int.negSucc 479]
theorem h_bin1_c43 : checkChunk bin1Data (Int.negSucc 487) (Int.negSucc 479) bin1Nodes43
  (Int.ofNat 246036) = true := by decide +kernel
/-- Fixed-point sample points for chunk 44 of Regime II bin 1. -/
def bin1Nodes44 : List Int := [Int.negSucc 479, Int.negSucc 478, Int.negSucc 477, Int.negSucc 476,
  Int.negSucc 475, Int.negSucc 474, Int.negSucc 473, Int.negSucc 472, Int.negSucc 471]
theorem h_bin1_c44 : checkChunk bin1Data (Int.negSucc 479) (Int.negSucc 471) bin1Nodes44
  (Int.ofNat 242561) = true := by decide +kernel
/-- Fixed-point sample points for chunk 45 of Regime II bin 1. -/
def bin1Nodes45 : List Int := [Int.negSucc 471, Int.negSucc 470, Int.negSucc 469, Int.negSucc 468,
  Int.negSucc 467, Int.negSucc 466, Int.negSucc 465, Int.negSucc 464, Int.negSucc 463]
theorem h_bin1_c45 : checkChunk bin1Data (Int.negSucc 471) (Int.negSucc 463) bin1Nodes45
  (Int.ofNat 242387) = true := by decide +kernel
/-- Fixed-point sample points for chunk 46 of Regime II bin 1. -/
def bin1Nodes46 : List Int := [Int.negSucc 463, Int.negSucc 462, Int.negSucc 461, Int.negSucc 460,
  Int.negSucc 459, Int.negSucc 458, Int.negSucc 457, Int.negSucc 456, Int.negSucc 455]
theorem h_bin1_c46 : checkChunk bin1Data (Int.negSucc 463) (Int.negSucc 455) bin1Nodes46
  (Int.ofNat 246345) = true := by decide +kernel
/-- Fixed-point sample points for chunk 47 of Regime II bin 1. -/
def bin1Nodes47 : List Int := [Int.negSucc 455, Int.negSucc 454, Int.negSucc 453, Int.negSucc 452,
  Int.negSucc 451, Int.negSucc 450, Int.negSucc 449, Int.negSucc 447, Int.negSucc 445]
theorem h_bin1_c47 : checkChunk bin1Data (Int.negSucc 455) (Int.negSucc 445) bin1Nodes47
  (Int.ofNat 679510) = true := by decide +kernel
/-- Fixed-point sample points for chunk 48 of Regime II bin 1. -/
def bin1Nodes48 : List Int := [Int.negSucc 445, Int.negSucc 443, Int.negSucc 441, Int.negSucc 439,
  Int.negSucc 437, Int.negSucc 435, Int.negSucc 433, Int.negSucc 432, Int.negSucc 431]
theorem h_bin1_c48 : checkChunk bin1Data (Int.negSucc 445) (Int.negSucc 431) bin1Nodes48
  (Int.ofNat 1535515) = true := by decide +kernel
/-- Fixed-point sample points for chunk 49 of Regime II bin 1. -/
def bin1Nodes49 : List Int := [Int.negSucc 431, Int.negSucc 430, Int.negSucc 429, Int.negSucc 428,
  Int.negSucc 427, Int.negSucc 426, Int.negSucc 425, Int.negSucc 424, Int.negSucc 423]
theorem h_bin1_c49 : checkChunk bin1Data (Int.negSucc 431) (Int.negSucc 423) bin1Nodes49
  (Int.ofNat 246372) = true := by decide +kernel
/-- Fixed-point sample points for chunk 50 of Regime II bin 1. -/
def bin1Nodes50 : List Int := [Int.negSucc 423, Int.negSucc 422, Int.negSucc 421, Int.negSucc 420,
  Int.negSucc 419, Int.negSucc 418, Int.negSucc 417, Int.negSucc 416, Int.negSucc 415]
theorem h_bin1_c50 : checkChunk bin1Data (Int.negSucc 423) (Int.negSucc 415) bin1Nodes50
  (Int.ofNat 242292) = true := by decide +kernel
/-- Fixed-point sample points for chunk 51 of Regime II bin 1. -/
def bin1Nodes51 : List Int := [Int.negSucc 415, Int.negSucc 414, Int.negSucc 413, Int.negSucc 412,
  Int.negSucc 411, Int.negSucc 410, Int.negSucc 409, Int.negSucc 408, Int.negSucc 407]
theorem h_bin1_c51 : checkChunk bin1Data (Int.negSucc 415) (Int.negSucc 407) bin1Nodes51
  (Int.ofNat 245153) = true := by decide +kernel
/-- Fixed-point sample points for chunk 52 of Regime II bin 1. -/
def bin1Nodes52 : List Int := [Int.negSucc 407, Int.negSucc 406, Int.negSucc 405, Int.negSucc 404,
  Int.negSucc 403, Int.negSucc 402, Int.negSucc 401, Int.negSucc 400, Int.negSucc 399]
theorem h_bin1_c52 : checkChunk bin1Data (Int.negSucc 407) (Int.negSucc 399) bin1Nodes52
  (Int.ofNat 254881) = true := by decide +kernel
/-- Fixed-point sample points for chunk 53 of Regime II bin 1. -/
def bin1Nodes53 : List Int := [Int.negSucc 399, Int.negSucc 397, Int.negSucc 395, Int.negSucc 393,
  Int.negSucc 391, Int.negSucc 389, Int.negSucc 387, Int.negSucc 385, Int.negSucc 383]
theorem h_bin1_c53 : checkChunk bin1Data (Int.negSucc 399) (Int.negSucc 383) bin1Nodes53
  (Int.ofNat 1986943) = true := by decide +kernel
/-- Fixed-point sample points for chunk 54 of Regime II bin 1. -/
def bin1Nodes54 : List Int := [Int.negSucc 383, Int.negSucc 381, Int.negSucc 379, Int.negSucc 378,
  Int.negSucc 377, Int.negSucc 376, Int.negSucc 375, Int.negSucc 374, Int.negSucc 373]
theorem h_bin1_c54 : checkChunk bin1Data (Int.negSucc 383) (Int.negSucc 373) bin1Nodes54
  (Int.ofNat 681843) = true := by decide +kernel
/-- Fixed-point sample points for chunk 55 of Regime II bin 1. -/
def bin1Nodes55 : List Int := [Int.negSucc 373, Int.negSucc 372, Int.negSucc 371, Int.negSucc 370,
  Int.negSucc 369, Int.negSucc 368, Int.negSucc 367, Int.negSucc 366, Int.negSucc 365]
theorem h_bin1_c55 : checkChunk bin1Data (Int.negSucc 373) (Int.negSucc 365) bin1Nodes55
  (Int.ofNat 243286) = true := by decide +kernel
/-- Fixed-point sample points for chunk 56 of Regime II bin 1. -/
def bin1Nodes56 : List Int := [Int.negSucc 365, Int.negSucc 364, Int.negSucc 363, Int.negSucc 362,
  Int.negSucc 361, Int.negSucc 360, Int.negSucc 359, Int.negSucc 358, Int.negSucc 357]
theorem h_bin1_c56 : checkChunk bin1Data (Int.negSucc 365) (Int.negSucc 357) bin1Nodes56
  (Int.ofNat 256441) = true := by decide +kernel
/-- Fixed-point sample points for chunk 57 of Regime II bin 1. -/
def bin1Nodes57 : List Int := [Int.negSucc 357, Int.negSucc 356, Int.negSucc 355, Int.negSucc 354,
  Int.negSucc 353, Int.negSucc 352, Int.negSucc 351, Int.negSucc 350, Int.negSucc 349]
theorem h_bin1_c57 : checkChunk bin1Data (Int.negSucc 357) (Int.negSucc 349) bin1Nodes57
  (Int.ofNat 302069) = true := by decide +kernel
/-- Fixed-point sample points for chunk 58 of Regime II bin 1. -/
def bin1Nodes58 : List Int := [Int.negSucc 349, Int.negSucc 347, Int.negSucc 345, Int.negSucc 343,
  Int.negSucc 341, Int.negSucc 339, Int.negSucc 337, Int.negSucc 335, Int.negSucc 333]
theorem h_bin1_c58 : checkChunk bin1Data (Int.negSucc 349) (Int.negSucc 333) bin1Nodes58
  (Int.ofNat 2211247) = true := by decide +kernel
/-- Fixed-point sample points for chunk 59 of Regime II bin 1. -/
def bin1Nodes59 : List Int := [Int.negSucc 333, Int.negSucc 331, Int.negSucc 329, Int.negSucc 327,
  Int.negSucc 325, Int.negSucc 324, Int.negSucc 323, Int.negSucc 322, Int.negSucc 321]
theorem h_bin1_c59 : checkChunk bin1Data (Int.negSucc 333) (Int.negSucc 321) bin1Nodes59
  (Int.ofNat 1215723) = true := by decide +kernel
/-- Fixed-point sample points for chunk 60 of Regime II bin 1. -/
def bin1Nodes60 : List Int := [Int.negSucc 321, Int.negSucc 320, Int.negSucc 319, Int.negSucc 318,
  Int.negSucc 317, Int.negSucc 316, Int.negSucc 315, Int.negSucc 314, Int.negSucc 313]
theorem h_bin1_c60 : checkChunk bin1Data (Int.negSucc 321) (Int.negSucc 313) bin1Nodes60
  (Int.ofNat 255650) = true := by decide +kernel
/-- Fixed-point sample points for chunk 61 of Regime II bin 1. -/
def bin1Nodes61 : List Int := [Int.negSucc 313, Int.negSucc 312, Int.negSucc 311, Int.negSucc 310,
  Int.negSucc 309, Int.negSucc 308, Int.negSucc 307, Int.negSucc 306, Int.negSucc 305]
theorem h_bin1_c61 : checkChunk bin1Data (Int.negSucc 313) (Int.negSucc 305) bin1Nodes61
  (Int.ofNat 434167) = true := by decide +kernel
/-- Fixed-point sample points for chunk 62 of Regime II bin 1. -/
def bin1Nodes62 : List Int := [Int.negSucc 305, Int.negSucc 304, Int.negSucc 303, Int.negSucc 301,
  Int.negSucc 299, Int.negSucc 297, Int.negSucc 295, Int.negSucc 293, Int.negSucc 291]
theorem h_bin1_c62 : checkChunk bin1Data (Int.negSucc 305) (Int.negSucc 291) bin1Nodes62
  (Int.ofNat 4566039) = true := by decide +kernel
/-- Fixed-point sample points for chunk 63 of Regime II bin 1. -/
def bin1Nodes63 : List Int := [Int.negSucc 291, Int.negSucc 287, Int.negSucc 283, Int.negSucc 279,
  Int.negSucc 271, Int.negSucc 263, Int.negSucc 255, Int.negSucc 239, Int.negSucc 223]
theorem h_bin1_c63 : checkChunk bin1Data (Int.negSucc 291) (Int.negSucc 223) bin1Nodes63
  (Int.ofNat 607682913) = true := by decide +kernel
/-- Fixed-point sample points for chunk 64 of Regime II bin 1. -/
def bin1Nodes64 : List Int := [Int.negSucc 223, Int.negSucc 207, Int.negSucc 191, Int.negSucc 159,
  Int.negSucc 127, Int.negSucc 111, Int.negSucc 95, Int.negSucc 79, Int.negSucc 63]
theorem h_bin1_c64 : checkChunk bin1Data (Int.negSucc 223) (Int.negSucc 63) bin1Nodes64 (Int.ofNat
  4923567684) = true := by decide +kernel
/-- Fixed-point sample points for chunk 65 of Regime II bin 1. -/
def bin1Nodes65 : List Int := [Int.negSucc 63, Int.negSucc 47, Int.negSucc 31, Int.negSucc 23,
  Int.negSucc 15, Int.negSucc 11, Int.negSucc 9, Int.negSucc 7, Int.negSucc 6]
theorem h_bin1_c65 : checkChunk bin1Data (Int.negSucc 63) (Int.negSucc 6) bin1Nodes65 (Int.ofNat
  540430515) = true := by decide +kernel
/-- Fixed-point sample points for chunk 66 of Regime II bin 1. -/
def bin1Nodes66 : List Int := [Int.negSucc 6, Int.negSucc 5, Int.negSucc 3, Int.negSucc 1,
  Int.ofNat 0, Int.ofNat 2, Int.ofNat 4, Int.ofNat 6, Int.ofNat 7]
theorem h_bin1_c66 : checkChunk bin1Data (Int.negSucc 6) (Int.ofNat 7) bin1Nodes66 (Int.ofNat
  759089) = true := by decide +kernel
/-- Fixed-point sample points for chunk 67 of Regime II bin 1. -/
def bin1Nodes67 : List Int := [Int.ofNat 7, Int.ofNat 8, Int.ofNat 12, Int.ofNat 16, Int.ofNat 24,
  Int.ofNat 32, Int.ofNat 48, Int.ofNat 64, Int.ofNat 96]
theorem h_bin1_c67 : checkChunk bin1Data (Int.ofNat 7) (Int.ofNat 96) bin1Nodes67 (Int.ofNat
  4280297899) = true := by decide +kernel
/-- Fixed-point sample points for chunk 68 of Regime II bin 1. -/
def bin1Nodes68 : List Int := [Int.ofNat 96, Int.ofNat 128, Int.ofNat 192, Int.ofNat 256,
  Int.ofNat 320, Int.ofNat 352, Int.ofNat 384, Int.ofNat 416, Int.ofNat 448]
theorem h_bin1_c68 : checkChunk bin1Data (Int.ofNat 96) (Int.ofNat 448) bin1Nodes68 (Int.ofNat
  57256864460) = true := by decide +kernel
/-- Fixed-point sample points for chunk 69 of Regime II bin 1. -/
def bin1Nodes69 : List Int := [Int.ofNat 448, Int.ofNat 464, Int.ofNat 480, Int.ofNat 488,
  Int.ofNat 496, Int.ofNat 504, Int.ofNat 508, Int.ofNat 512, Int.ofNat 514]
theorem h_bin1_c69 : checkChunk bin1Data (Int.ofNat 448) (Int.ofNat 514) bin1Nodes69 (Int.ofNat
  1099902313) = true := by decide +kernel
/-- Fixed-point sample points for chunk 70 of Regime II bin 1. -/
def bin1Nodes70 : List Int := [Int.ofNat 514, Int.ofNat 516, Int.ofNat 518, Int.ofNat 520,
  Int.ofNat 522, Int.ofNat 523, Int.ofNat 524, Int.ofNat 525, Int.ofNat 526]
theorem h_bin1_c70 : checkChunk bin1Data (Int.ofNat 514) (Int.ofNat 526) bin1Nodes70 (Int.ofNat
  3000949) = true := by decide +kernel
/-- Fixed-point sample points for chunk 71 of Regime II bin 1. -/
def bin1Nodes71 : List Int := [Int.ofNat 526, Int.ofNat 527, Int.ofNat 528, Int.ofNat 529,
  Int.ofNat 530, Int.ofNat 531, Int.ofNat 532, Int.ofNat 533, Int.ofNat 534]
theorem h_bin1_c71 : checkChunk bin1Data (Int.ofNat 526) (Int.ofNat 534) bin1Nodes71 (Int.ofNat
  227724) = true := by decide +kernel

end Erdos36.Regime2Bin1Cert

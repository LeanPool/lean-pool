/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2Q31Masks

/-! # Candidate 25 bundled grouped 1426 genus 2 q31 chart data

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels words genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsWords (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x68df90007c3dc8f3,
            0x74005e00000000000006d0531219700000000000015f000a53190c2b80076d7c],
          freelyPackedNat%[0xe35,
            0xd1330e800000006e147000690010179000002020002c000000d8bb000ed00193],
          freelyPackedNat%[0x16c34d545d4007,
            0x8d0e0001483c9f0000000059680cb0006c090004e12b000002b400000000017e],
          freelyPackedNat%[0xdc1b800290384,
            0xc4006d482000700000008122000ef000000000025c0052de500000448007cdb3],
          freelyPackedNat%[0x79c40111ce50c006,
            0xe52631c00178f8001d8535a400000429fc0012e000002d800000002740000196],
          freelyPackedNat%[0x35be00000000000,
            0x00008200000019000830005500000000c40009c000bd000001cc000016e6bd7f],
          freelyPackedNat%[0x13918c002,
            0x68002400000000000006a4860e4621a84c7ac004a00000149001687d4fe3f190],
          freelyPackedNat%[0x710000053e090,
            0x0000754003380009c00469530020100104000b40b8003e5640000000198379d0],
          freelyPackedNat%[0x2fc004bc00118000,
            0x00000890f0002f001a200057000003a13d2e0c50296217000001d7001c90018d],
          freelyPackedNat%[0x76800000e90,
            0x000000094000003d800001df00000000b0001700001026c9882dbf6b11e41585],
          freelyPackedNat%[0x130001f6001520,
            0x00001d110000006ac00009fe528a950163421210a879001ba000da0000000189],
          freelyPackedNat%[0x1ac003440045c001,
            0x9c25001d66a0000011900058001730005d00000749c80fc7b3919d0740000191],
          freelyPackedNat%[0x4d80000000000001,
            0x1c000000000000830000016d2bd3200000001bb12c007c4fd001560003400192],
          freelyPackedNat%[0x1f70003c000005,
            0x40000019f5dc8e3acba300b907d460d5ca001090000038800694ab455e203981],
          freelyPackedNat%[0x4088700023798003,
            0xa876584000011c2f800704564f1f00000049c00000df000c800003000000018b],
          freelyPackedNat%[0x3cc0000125000a05,
            0x9400678047e8ac714004e8c9000001040000000818000019c0003155c0000194],
          freelyPackedNat%[0x265a8800,
            0x014c1a00071de900000168000000052000000e13fc007780000000000210018a],
          freelyPackedNat%[0x10359c00000003,
            0x09a76d8b2000000013e1dc0007800000003600000072668003b1290008b4fe0d],
          freelyPackedNat%[0x5800000000000007,
            0x0c00810854743e000f2150a8000e77b12a81c000009e0004d0000019551001ee],
          freelyPackedNat%[0x47c5f6f0007,
            0xbcfb560000007a5102b2580035c000000002428001ae00000000000012d22982],
          freelyPackedNat%[0xfa72c00000002,
            0xd4003280b114000007d13cd9001f4000000000000000000001380006e055bd7d],
          freelyPackedNat%[0x6dc0000000001aa7,
            0xc8000000018137001e1380990011b0015a0001869866000177a8005e4005398c],
          freelyPackedNat%[0x24dd4000002c4750,
            0x00070015e00043001131480000081284116b4000003d418005c8f40000000184],
          freelyPackedNat%[0x1160011166c000,
            0x000000000504a2354003d5f8248610008477166000005a4000020a000007098f],
          freelyPackedNat%[0x8d2dc0080c640,
            0x00007a037000d6128001400000000001b2554cf000124b000000007006d00195],
          freelyPackedNat%[0xd23c599000000,
            0x00000013456c001bc0042c00481710000000000001c47fc13734000000000180],
          freelyPackedNat%[0x5640022400434000,
            0x5800460d400000335fd145ed0000068400001c6000004d47e0a40074ca60c983],
          freelyPackedNat%[0x48c00839d9000000,
            0x003350800000000016b29c0000000245bd0015c014c300100000883b80000186],
          freelyPackedNat%[0x7000000d0004060,
            0x00e5000000017a0b40016d14001d10007803c00841450000000042000001258e],
          freelyPackedNat%[0x2a9b105400001073,
            0x6d3b001767760000000331cc0c0080008c000000000000000000002cc002f17b],
          freelyPackedNat%[0x1fc0000000000000,
            0x0000000c10000c0edb025400001e07ed5d0012428cf000000069cf3998800187],
          1024] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels at genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsAt (n : ℕ) : Fin 529 :=
  ⟨(((candidate25BundledGrouped1426Genus2Q31KernelsWords (n / 32)) >>> (10 * (n % 32))) %
        1024) %
      529,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels id genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsId : SplitPrimeChart 31 → Fin 529
  | .inl (a, b) => candidate25BundledGrouped1426Genus2Q31KernelsAt (31 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped1426Genus2Q31KernelsAt (961 + z.val)
  | .inr (.inr b) =>
    candidate25BundledGrouped1426Genus2Q31KernelsAt (if b then 992 else 993)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels position part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsPositionPart0 : Array ℕ :=
  #[0, 0, 1, 0, 2, 1, 2, 3, 3, 4, 5, 4, 6, 7, 8, 9, 5, 10, 11, 12, 13, 14, 6, 15, 16, 17,
    18, 19, 20, 7, 21, 22, 23, 24, 25, 26, 27, 8, 28, 29, 30, 31, 32, 33, 34, 35, 9, 36,
    37, 38, 39, 40, 41, 42, 43, 44, 10, 45, 46, 47, 48, 49, 50, 51]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels position part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsPositionPart1 : Array ℕ :=
  #[52, 53, 54, 11, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 12, 66, 67, 68, 69, 70,
    71, 72, 73, 74, 75, 76, 77, 13, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90,
    14, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 15, 105, 106, 107,
    108, 109, 110]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels position part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsPositionPart2 : Array ℕ :=
  #[111, 112, 113, 114, 115, 116, 117, 118, 119, 16, 120, 121, 122, 123, 124, 125, 126,
    127, 128, 129, 130, 131, 132, 133, 134, 135, 17, 136, 137, 138, 139, 140, 141, 142,
    143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 18, 153, 154, 155, 156, 157, 158,
    159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 19]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels position part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsPositionPart3 : Array ℕ :=
  #[171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187,
    188, 189, 20, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203,
    204, 205, 206, 207, 208, 209, 21, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219,
    220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 22, 231]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels position part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsPositionPart4 : Array ℕ :=
  #[232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248,
    249, 250, 251, 252, 23, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264,
    265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 24, 276, 277, 278, 279, 280,
    281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels position part 5 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsPositionPart5 : Array ℕ :=
  #[294, 295, 296, 297, 298, 299, 25, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309,
    310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 26, 325,
    326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342,
    343, 344, 345, 346, 347, 348, 349, 475, 27, 350, 351, 352, 353]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels position part 6 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsPositionPart6 : Array ℕ :=
  #[354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370,
    371, 372, 373, 374, 476, 477, 28, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384,
    385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 478, 479,
    480, 29, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels position part 7 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsPositionPart7 : Array ℕ :=
  #[411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 481, 482, 483,
    484, 30, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439,
    440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 485, 486, 487, 488, 489, 31, 450,
    451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels position part 8 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsPositionPart8 : Array ℕ :=
  #[464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 490, 491, 492, 493, 494, 495]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels position genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsPosition (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped1426Genus2Q31KernelsPositionPart0
    | 1 => candidate25BundledGrouped1426Genus2Q31KernelsPositionPart1
    | 2 => candidate25BundledGrouped1426Genus2Q31KernelsPositionPart2
    | 3 => candidate25BundledGrouped1426Genus2Q31KernelsPositionPart3
    | 4 => candidate25BundledGrouped1426Genus2Q31KernelsPositionPart4
    | 5 => candidate25BundledGrouped1426Genus2Q31KernelsPositionPart5
    | 6 => candidate25BundledGrouped1426Genus2Q31KernelsPositionPart6
    | 7 => candidate25BundledGrouped1426Genus2Q31KernelsPositionPart7
    | 8 => candidate25BundledGrouped1426Genus2Q31KernelsPositionPart8
    | _ => #[]
  part.getD (j % 64) 0

local instance candidate25BundledGrouped1426Genus2Q31KernelsPrime : Fact (Nat.Prime 31) :=
  ⟨by decide⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31
kernels test genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31KernelsTest (v : SplitPrimeChart 31) : Bool :=
  let x := splitPrimeChartVector v
  let k : ZMod 31 := matrixValue (detFiftyEightFamilySources 2) x
  groupedMaskChunkCheck
      (candidate25BundledGrouped1426Genus2Q31ChunkSet
        (candidate25BundledGrouped1426Genus2Q31Code k.val))
      32
      (candidate25BundledGrouped1426Genus2Q31KernelsPosition
        (candidate25BundledGrouped1426Genus2Q31KernelsId v).val)
      (candidate25BundledGrouped1426Genus2Q31KernelsM.mask
        (candidate25BundledGrouped1426Genus2Q31KernelsId v)) &&
    candidate25BundledGrouped1426Genus2Q31KernelsM.check
      (candidate25BundledGrouped1426Genus2Q31KernelsId v) x

end Freely290

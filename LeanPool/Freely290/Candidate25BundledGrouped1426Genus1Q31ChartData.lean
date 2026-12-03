/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus1Q31Masks

/-! # Candidate 25 bundled grouped 1426 genus 1 q31 chart data

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels words genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsWords (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x35018006fc008,
            0x15780000000000000f742c8700000000000009568000364007915f2c0000017c],
          freelyPackedNat%[0x12c72000d5050522,
            0x25a70000000139001f8000000014f0016a00000000ce45510741dd00000174fb],
          freelyPackedNat%[0xb407d060,
            0xd94e080c7474210b4db19023075bc3c0407e5832459f288244d4577681e20568],
          freelyPackedNat%[0xdc7f000000ea2,
            0xcc92744004b43b5bc00000006480014c0000000214e50b8003160951de000000],
          freelyPackedNat%[0x1b84300000580000,
            0x4800000b90018532d231f0000000053400000002a4f96c931000ff000007c000],
          freelyPackedNat%[0x7b80000000000006,
            0x2d0055db081c0039800000000001300000001c600000000000e400194c9471df],
          freelyPackedNat%[0x39dea6f800000000,
            0x0000024000007170800000d247e0c42400274003804c4f998000003b95600000],
          freelyPackedNat%[0xf377856000000,
            0x00004cc8b688000005b000ec000002d55800088000197c800001890017700000],
          freelyPackedNat%[0x1e6494008,
            0x28370015d588e10008200000000003451b000b65fd2e001c5668000000000200],
          freelyPackedNat%[0x10005a400758007,
            0x2800000622619900000000006ed8d00000450d3584002e0381a4000000a53000],
          freelyPackedNat%[0x46001eb6,
            0x3d220fd5b43c005f4007f4002685a00000554c0514000000024daa2000000113],
          freelyPackedNat%[0xf98e00000000007,
            0x54001e000000f866c300017200000000001e9f700000000f600000001bd2ec00],
          freelyPackedNat%[0x10500201500000,
            0x01ed000c27308f6a400270000000000008725343f80032121001718380013d50],
          freelyPackedNat%[0x1b800000134000,
            0x00ba79c0082ca74042c00045000000bc73001530000019c0001c005ec003f400],
          freelyPackedNat%[0x5e80015543000000,
            0x00750a5d22f800341af000000e8e9000005e4000018100000000cf499a600000],
          freelyPackedNat%[0x107000001,
            0x8c00000a478800658b26d44701402834e3000000006672c00128000000000000],
          freelyPackedNat%[0x7c4004f400001c00,
            0x01903e800001ec0008a6b8cc4a0001b1300000057000001fe00000000e46ad20],
          freelyPackedNat%[0x15a64c000416e1,
            0xde03000000000074c001080000142000180000017c3c00166000001d00009400],
          freelyPackedNat%[0x13700000001022,
            0x94000000000017001e88099d1d970720002b8000000000028438f46d0002359e],
          freelyPackedNat%[0x6b40000000335273,
            0x7c00001c4004005280076c0051000000594785e0015900000000003598800000],
          freelyPackedNat%[0x73479524002846a0,
            0xd000000265b40000000001e36b00064460000007cc00608002b070000005ac8c],
          freelyPackedNat%[0x2f5a4000a87e8eb0,
            0x01124580000000001860013c76449000000000032917000000000042a0400000],
          freelyPackedNat%[0x27973000de0,
            0x00445f800001fb001ce00000265ef4300000000001cf52083000d70000000000],
          freelyPackedNat%[0xab6959570c002,
            0xb4001fc1a3f118000004e975000008400000000000003d4c1490000001c00136],
          freelyPackedNat%[0x2a80000000000500,
            0x00000011100000000001b4000c89768dd810416000005180009c000004e42000],
          freelyPackedNat%[0x1ff241a1350000,
            0x00005b000000002dd41578f1001b7000007a4000007d62800819b65d12b65000],
          freelyPackedNat%[0x4b0003a06b544000,
            0x000083c000ac0000000368bc17000259b358ddc00000000000000014400000a0],
          freelyPackedNat%[0x185650308e6702a0,
            0x3c7e0cc5402d034c86f601f63111a2c4483b41575c0e3614b06c3d0012f298c3],
          freelyPackedNat%[0x160112fd2a000000,
            0x00ef00187000000016400154000000009465dc7821e1000000c53f0009f035b9],
          freelyPackedNat%[0xc0043400631b10,
            0x000000000001386e8dd0000000000000c646400218007957628c00001f40007b],
          freelyPackedNat%[0xaf00000001f50,
            0x00003890459c000013b6a1293c800001527048400000610000000026c0075068],
          1058] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels at genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsAt (n : ℕ) : Fin 529 :=
  ⟨(((candidate25BundledGrouped1426Genus1Q31KernelsWords (n / 32)) >>> (10 * (n % 32))) %
        1024) %
      529,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels id genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsId : SplitPrimeChart 31 → Fin 529
  | .inl (a, b) => candidate25BundledGrouped1426Genus1Q31KernelsAt (31 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped1426Genus1Q31KernelsAt (961 + z.val)
  | .inr (.inr b) =>
    candidate25BundledGrouped1426Genus1Q31KernelsAt (if b then 992 else 993)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels position part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsPositionPart0 : Array ℕ :=
  #[0, 0, 1, 0, 2, 1, 2, 3, 3, 4, 5, 4, 6, 7, 8, 9, 5, 10, 11, 12, 13, 14, 6, 15, 16, 17,
    18, 19, 20, 7, 21, 22, 23, 24, 25, 26, 27, 8, 28, 29, 30, 31, 32, 33, 34, 35, 9, 36,
    37, 38, 39, 40, 41, 42, 43, 44, 10, 45, 46, 47, 48, 49, 50, 51]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels position part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsPositionPart1 : Array ℕ :=
  #[52, 53, 54, 11, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 12, 66, 67, 68, 69, 70,
    71, 72, 73, 74, 75, 76, 77, 13, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90,
    14, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 15, 105, 106, 107,
    108, 109, 110]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels position part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsPositionPart2 : Array ℕ :=
  #[111, 112, 113, 114, 115, 116, 117, 118, 119, 16, 120, 121, 122, 123, 124, 125, 126,
    127, 128, 129, 130, 131, 132, 133, 134, 135, 17, 136, 137, 138, 139, 140, 141, 142,
    143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 18, 153, 154, 155, 156, 157, 158,
    159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 19]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels position part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsPositionPart3 : Array ℕ :=
  #[171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187,
    188, 189, 20, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203,
    204, 205, 206, 207, 208, 209, 21, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219,
    220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 22, 231]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels position part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsPositionPart4 : Array ℕ :=
  #[232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248,
    249, 250, 251, 441, 23, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263,
    264, 265, 266, 267, 268, 269, 270, 271, 272, 442, 443, 24, 273, 274, 275, 276, 277,
    278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels position part 5 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsPositionPart5 : Array ℕ :=
  #[291, 292, 293, 444, 445, 446, 27, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345,
    346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 456, 457, 458, 459, 28, 357,
    358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374,
    375, 376, 377, 460, 461, 462, 463, 486, 29, 378, 379, 380, 381]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels position part 6 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsPositionPart6 : Array ℕ :=
  #[382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398,
    464, 465, 466, 467, 487, 488, 25, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303,
    304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 447, 448, 449, 450, 468, 469,
    470, 26, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels position part 7 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsPositionPart7 : Array ℕ :=
  #[326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 451, 452, 453, 454, 471, 472, 473,
    455, 30, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413,
    414, 415, 416, 417, 418, 419, 474, 475, 476, 477, 489, 490, 491, 478, 479, 31, 420,
    421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels position part 8 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsPositionPart8 : Array ℕ :=
  #[434, 435, 436, 437, 438, 439, 440, 480, 481, 482, 483, 492, 493, 494, 484, 485, 495]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels position genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsPosition (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped1426Genus1Q31KernelsPositionPart0
    | 1 => candidate25BundledGrouped1426Genus1Q31KernelsPositionPart1
    | 2 => candidate25BundledGrouped1426Genus1Q31KernelsPositionPart2
    | 3 => candidate25BundledGrouped1426Genus1Q31KernelsPositionPart3
    | 4 => candidate25BundledGrouped1426Genus1Q31KernelsPositionPart4
    | 5 => candidate25BundledGrouped1426Genus1Q31KernelsPositionPart5
    | 6 => candidate25BundledGrouped1426Genus1Q31KernelsPositionPart6
    | 7 => candidate25BundledGrouped1426Genus1Q31KernelsPositionPart7
    | 8 => candidate25BundledGrouped1426Genus1Q31KernelsPositionPart8
    | _ => #[]
  part.getD (j % 64) 0

local instance candidate25BundledGrouped1426Genus1Q31KernelsPrime : Fact (Nat.Prime 31) :=
  ⟨by decide⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31
kernels test genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31KernelsTest (v : SplitPrimeChart 31) : Bool :=
  let x := splitPrimeChartVector v
  let k : ZMod 31 := matrixValue (detFiftyEightFamilySources 1) x
  groupedMaskChunkCheck
      (candidate25BundledGrouped1426Genus1Q31ChunkSet
        (candidate25BundledGrouped1426Genus1Q31Code k.val))
      32
      (candidate25BundledGrouped1426Genus1Q31KernelsPosition
        (candidate25BundledGrouped1426Genus1Q31KernelsId v).val)
      (candidate25BundledGrouped1426Genus1Q31KernelsM.mask
        (candidate25BundledGrouped1426Genus1Q31KernelsId v)) &&
    candidate25BundledGrouped1426Genus1Q31KernelsM.check
      (candidate25BundledGrouped1426Genus1Q31KernelsId v) x

end Freely290

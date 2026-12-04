/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus2Q23Masks

/-! # Candidate 25 bundled grouped 1426 genus 2 q23 chart data

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23
kernels words genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23KernelsWords (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x42dba7,
            0xd6201636a13c0000036003061c0f0016c00e47d000ce0009c915a00160000000],
          freelyPackedNat%[0x3726466a,
            0x86500000b40000000000009c0000223800000002e00000740b51200000e80000],
          freelyPackedNat%[0x10,
            0x6600003000464a8b03e00000006a7f00000002399154ed002d8001995c100000],
          freelyPackedNat%[0xbf1,
            0x5002795cd9001e4a80000000008a2e0694a005e03a2e006f8d09efc00000e600],
          freelyPackedNat%[0x272f80ef,
            0x5001ac00801100000000000000288f80224004b8413000001083cc8250000114],
          freelyPackedNat%[0x12c31f27,
            0x70eadc00a400000000015802265e178018cb95480042000000000953e469e6d5],
          freelyPackedNat%[0x9400000a,
            0x600001d2320e34000006f000007b05801851900000000000000fe0c003680045],
          freelyPackedNat%[0x668010a0,
            0x06b800004d0131dee0029494c20087899583f00001400000000007234c1c0004],
          freelyPackedNat%[0x678f5b80,
            0x0002888d16363bc000081ac9e2000000134d3000000091049b64000280006a00],
          freelyPackedNat%[0x67270000,
            0x00025800001c0508600003d8000000399fe208e14c0000000000062000012711],
          freelyPackedNat%[0x400000,
            0x000154000031b5a3a005e8021475003a800824f96400c500000000000021062a],
          freelyPackedNat%[0x9,
            0xd8f00102d8000000000331d98600519e89090003c877296d800c000000017600],
          1868854885578000840089980787028222287801552700507525899217883069745417464832,
          839498424541033106654848833464052728143884746181270051114289571098416455238797,
          freelyPackedNat%[0x75c9c003,
            0x0002fcca5700801660071a3800001e0021a009180000865892c0000763500105],
          freelyPackedNat%[0xdc08001,
            0xf0000000000000110150002a580000000000355890005a340006efd691240000],
          freelyPackedNat%[0x5d440527,
            0xe003240000003d000004a00000005380000e10000000b5001c063266580072f8],
          2417852053579670277890560] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23
kernels at genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23KernelsAt (n : ℕ) : Fin 301 :=
  ⟨(((candidate25BundledGrouped1426Genus2Q23KernelsWords (n / 32)) >>> (9 * (n % 32))) %
        512) %
      301,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23
kernels id genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23KernelsId : SplitPrimeChart 23 → Fin 301
  | .inl (a, b) => candidate25BundledGrouped1426Genus2Q23KernelsAt (23 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped1426Genus2Q23KernelsAt (529 + z.val)
  | .inr (.inr b) =>
    candidate25BundledGrouped1426Genus2Q23KernelsAt (if b then 552 else 553)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23
kernels position part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23KernelsPositionPart0 : Array ℕ :=
  #[0, 0, 1, 0, 2, 1, 2, 3, 3, 4, 5, 4, 6, 7, 8, 9, 5, 10, 11, 12, 13, 14, 6, 15, 16, 17,
    18, 19, 20, 7, 21, 22, 23, 24, 25, 26, 27, 8, 28, 29, 30, 31, 32, 33, 34, 35, 9, 36,
    37, 38, 39, 40, 41, 42, 43, 44, 10, 45, 46, 47, 48, 49, 50, 51]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23
kernels position part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23KernelsPositionPart1 : Array ℕ :=
  #[52, 53, 54, 11, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 12, 66, 67, 68, 69, 70,
    71, 72, 73, 74, 75, 76, 77, 13, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90,
    14, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 15, 105, 106, 107,
    108, 109, 110]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23
kernels position part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23KernelsPositionPart2 : Array ℕ :=
  #[111, 112, 113, 114, 115, 116, 117, 118, 119, 16, 120, 121, 122, 123, 124, 125, 126,
    127, 128, 129, 130, 131, 132, 133, 134, 135, 17, 136, 137, 138, 139, 140, 141, 142,
    143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 18, 153, 154, 155, 156, 157, 158,
    159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 19]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23
kernels position part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23KernelsPositionPart3 : Array ℕ :=
  #[171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187,
    188, 189, 20, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203,
    204, 205, 206, 207, 208, 209, 21, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219,
    220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 22, 231]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23
kernels position part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23KernelsPositionPart4 : Array ℕ :=
  #[232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248,
    249, 250, 251, 252, 23, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264,
    265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23
kernels position genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23KernelsPosition (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped1426Genus2Q23KernelsPositionPart0
    | 1 => candidate25BundledGrouped1426Genus2Q23KernelsPositionPart1
    | 2 => candidate25BundledGrouped1426Genus2Q23KernelsPositionPart2
    | 3 => candidate25BundledGrouped1426Genus2Q23KernelsPositionPart3
    | 4 => candidate25BundledGrouped1426Genus2Q23KernelsPositionPart4
    | _ => #[]
  part.getD (j % 64) 0

local instance candidate25BundledGrouped1426Genus2Q23KernelsPrime : Fact (Nat.Prime 23) :=
  ⟨by decide⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23
kernels test genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23KernelsTest (v : SplitPrimeChart 23) : Bool :=
  let x := splitPrimeChartVector v
  let k : ZMod 23 := matrixValue (detFiftyEightFamilySources 2) x
  groupedMaskChunkCheck
      (candidate25BundledGrouped1426Genus2Q23ChunkSet
        (candidate25BundledGrouped1426Genus2Q23Code k.val))
      32
      (candidate25BundledGrouped1426Genus2Q23KernelsPosition
        (candidate25BundledGrouped1426Genus2Q23KernelsId v).val)
      (candidate25BundledGrouped1426Genus2Q23KernelsM.mask
        (candidate25BundledGrouped1426Genus2Q23KernelsId v)) &&
    candidate25BundledGrouped1426Genus2Q23KernelsM.check
      (candidate25BundledGrouped1426Genus2Q23KernelsId v) x

end Freely290

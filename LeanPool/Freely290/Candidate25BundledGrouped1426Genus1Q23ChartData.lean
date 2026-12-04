/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate25BundledGrouped1426Genus1Q23Masks

/-! # Candidate 25 bundled grouped 1426 genus 1 q23 chart data

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23
kernels words genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23KernelsWords (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x4b0ac008,
            0x30000226ec001c400c70a001fe00000340000002e1f31834b8c0000000dc0000],
          freelyPackedNat%[0x3bc000,
            0x0001300106290c24c6e001f8000000174000002c7000000019176000011400c4],
          freelyPackedNat%[0x889ec00f,
            0x0589b4000096370000000128003266001ec004787c007a0000000007380000b2],
          freelyPackedNat%[0x2a44800d,
            0x4002cc0070490000087003200000000002a6000135c400278640000004591200],
          freelyPackedNat%[0x1d2000,
            0x00012400002b8055e0032801da00950591a000033c0c07000003b1f003d00000],
          freelyPackedNat%[0x12,
            0x41b171a0007c0000000001a22ead2c0019c00000004200000020800473686200],
          freelyPackedNat%[0x7046800b,
            0xf00000bc0000001e4000004000285e80100d85a91000002aba01301000000000],
          freelyPackedNat%[0x980000a,
            0xb7d29954a853a8942a04eb95529f5226938a3882fa4ed14da78001e871d83400],
          freelyPackedNat%[0x338f07e3,
            0x81c901e6de65480743d00254000043000000094c506a2d00001cc000003c0678],
          freelyPackedNat%[0x7aa5c660,
            0x05e30c011500000d600000020a000001000236f93a12942d1d50841210ec7cb7],
          freelyPackedNat%[0x1d60,
            0x023ad838002cac1b68b00000f8fe063b8000000000000000334586a908000027],
          freelyPackedNat%[0x1040,
            0x26c800e40081001a42e2400001228580000000026180d5408024600000005400],
          freelyPackedNat%[0x41c220,
            0xb000004ac60043c00003ecac00ae00374005f25800007700000006374800008c],
          freelyPackedNat%[0x928021a0,
            0x023098005100000011d000000000051bc00905d000f2340000000c121801fa50],
          freelyPackedNat%[0x358010,
            0x8000000091003c4fe1765984005300000006c6b98800007e2d000000024c001b],
          260532200783965222836925413672263786364939262772172529189631521212485511303168,
          freelyPackedNat%[0x1851,
            0xb000021800000a5582f0016c0066004781c007500000080000000e48531510b9],
          3198453285683317893497079] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23
kernels at genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23KernelsAt (n : ℕ) : Fin 301 :=
  ⟨(((candidate25BundledGrouped1426Genus1Q23KernelsWords (n / 32)) >>> (9 * (n % 32))) %
        512) %
      301,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23
kernels id genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23KernelsId : SplitPrimeChart 23 → Fin 301
  | .inl (a, b) => candidate25BundledGrouped1426Genus1Q23KernelsAt (23 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped1426Genus1Q23KernelsAt (529 + z.val)
  | .inr (.inr b) =>
    candidate25BundledGrouped1426Genus1Q23KernelsAt (if b then 552 else 553)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23
kernels position part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23KernelsPositionPart0 : Array ℕ :=
  #[0, 0, 1, 0, 2, 1, 2, 3, 3, 4, 5, 4, 6, 7, 8, 9, 5, 10, 11, 12, 13, 14, 6, 15, 16, 17,
    18, 19, 20, 7, 21, 22, 23, 24, 25, 26, 27, 8, 28, 29, 30, 31, 32, 33, 34, 35, 9, 36,
    37, 38, 39, 40, 41, 42, 43, 44, 10, 45, 46, 47, 48, 49, 50, 51]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23
kernels position part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23KernelsPositionPart1 : Array ℕ :=
  #[52, 53, 54, 11, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 12, 66, 67, 68, 69, 70,
    71, 72, 73, 74, 75, 76, 77, 13, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90,
    14, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 15, 105, 106, 107,
    108, 109, 110]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23
kernels position part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23KernelsPositionPart2 : Array ℕ :=
  #[111, 112, 113, 114, 115, 116, 117, 118, 119, 16, 120, 121, 122, 123, 124, 125, 126,
    127, 128, 129, 130, 131, 132, 133, 134, 135, 17, 136, 137, 138, 139, 140, 141, 142,
    143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 18, 153, 154, 155, 156, 157, 158,
    159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 19]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23
kernels position part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23KernelsPositionPart3 : Array ℕ :=
  #[171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187,
    188, 261, 20, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202,
    203, 204, 205, 206, 262, 263, 21, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216,
    217, 218, 219, 220, 221, 222, 223, 224, 264, 265, 266, 22, 225]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23
kernels position part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23KernelsPositionPart4 : Array ℕ :=
  #[226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242,
    267, 268, 269, 270, 23, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254,
    255, 256, 257, 258, 259, 260, 271, 272, 273, 274, 275]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23
kernels position genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23KernelsPosition (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped1426Genus1Q23KernelsPositionPart0
    | 1 => candidate25BundledGrouped1426Genus1Q23KernelsPositionPart1
    | 2 => candidate25BundledGrouped1426Genus1Q23KernelsPositionPart2
    | 3 => candidate25BundledGrouped1426Genus1Q23KernelsPositionPart3
    | 4 => candidate25BundledGrouped1426Genus1Q23KernelsPositionPart4
    | _ => #[]
  part.getD (j % 64) 0

local instance candidate25BundledGrouped1426Genus1Q23KernelsPrime : Fact (Nat.Prime 23) :=
  ⟨by decide⟩

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23
kernels test genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23KernelsTest (v : SplitPrimeChart 23) : Bool :=
  let x := splitPrimeChartVector v
  let k : ZMod 23 := matrixValue (detFiftyEightFamilySources 1) x
  groupedMaskChunkCheck
      (candidate25BundledGrouped1426Genus1Q23ChunkSet
        (candidate25BundledGrouped1426Genus1Q23Code k.val))
      32
      (candidate25BundledGrouped1426Genus1Q23KernelsPosition
        (candidate25BundledGrouped1426Genus1Q23KernelsId v).val)
      (candidate25BundledGrouped1426Genus1Q23KernelsM.mask
        (candidate25BundledGrouped1426Genus1Q23KernelsId v)) &&
    candidate25BundledGrouped1426Genus1Q23KernelsM.check
      (candidate25BundledGrouped1426Genus1Q23KernelsId v) x

end Freely290

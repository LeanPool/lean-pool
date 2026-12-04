/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.BalancedFiniteBool
public import LeanPool.Freely290.Candidate21FullUpgradeTargets
public import LeanPool.Freely290.DetFortySixNaturalCases
public import LeanPool.Freely290.DetFortySixShiftWord11FastMultiple
public import LeanPool.Freely290.DetFortySixShiftWord11FastUnit
public import LeanPool.Freely290.PeriodicShiftMaskInitial

/-! # Candidate 21 fast mask group 091

Finite checks and representation data for escalation candidate 21.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 21 grouped fast mask 539 computation. -/
def candidate21GroupedFastMask539Matrix : ShiftQuaternary :=
  ![![1, 0, -2, 0], ![0, 2, -3, 0], ![0, 0, 5, 0], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 539 embedding. -/
def candidate21GroupedFastMask539Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 0], ![0, 1, 1, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem candidate21GroupedFastMask539Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask539Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 23)
        candidate21GroupedFastMask539Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 539 local. -/
abbrev candidate21GroupedFastMask539Local :=
  detFortySixShiftWord11

/-- The packed integer data used for candidate 21 grouped fast mask 539 unit guard. -/
def candidate21GroupedFastMask539UnitGuard (r : Fin 132) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 539 unit masks. -/
def candidate21GroupedFastMask539UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeeeeaeee6ee6ee6eaeea6eaeee⟩, ⟨1, 0x4800000004000800800804004804000⟩]
private def candidate21GroupedFastMask539UnitShiftCost (w : ℕ) :=
  23 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 539 unit. -/
def candidate21GroupedFastMask539UnitRows (r : Fin 132) :=
  ShiftMaskRow.select candidate21GroupedFastMask539UnitMasks r.val
private theorem candidate21GroupedFastMask539UnitCover :
    detFortySixShiftWord11FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask539UnitMasks =
      detFortySixShiftWord11FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask539UnitGood (r : Fin 132)
    (hr : candidate21GroupedFastMask539UnitGuard r = true) :
    candidate21GroupedFastMask539Local.localGood
        ((r.val : ℤ) - (23 : ℤ) * (candidate21GroupedFastMask539UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 132) (by decide) detFortySixShiftWord11.localGood
      (detFortySixShiftWord11.localGood_mod (P := 132) (by decide) (by decide))
      detFortySixShiftWord11FastUnitValues candidate21GroupedFastMask539UnitShiftCost
      candidate21GroupedFastMask539UnitMasks candidate21GroupedFastMask539UnitCover
      (by decide +kernel) r ((detFortySixShiftWord11FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask539UnitShiftCost,
    candidate21GroupedFastMask539UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 539 unit. -/
def candidate21GroupedFastMask539Unit :
    NaturalShiftCase candidate21GroupedFastMask539Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 23 132
    where
  period_pos := by decide
  change := candidate21GroupedFastMask539Embedding
  change_checked := candidate21GroupedFastMask539Embedding_checked
  rows := candidate21GroupedFastMask539UnitRows
  guard := candidate21GroupedFastMask539UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask539Local.localGood
  good_mod :=
    candidate21GroupedFastMask539Local.localGood_mod (P := 132) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask539Local.represents_unit_of_multiple_shift (c := 23) (w :=
        w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask539UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 539 multiple guard. -/
def candidate21GroupedFastMask539MultipleGuard (r : Fin 3036) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 539 multiple masks. -/
def candidate21GroupedFastMask539MultipleMasks : List ShiftMaskRow :=
  [⟨0,
      freelyPackedNat%[0xa66ac04cc68288ae00204e0a64ac04cc28288ae04224a0a26a804c,
        0xc48288ae04024e0a66ac04c868288ae04200e0a66ac00cc682888e04224a0a26,
        0x8c048c48288ac04224e0a46ac04c868288ae00204e0a64ac04cc68088aa04224,
        0xa08668804cc68288ae04224c0a62ac04c868288ae04224e0a66ac04cc68288aa,
        0x04224e08268c04cc48288ae04024e0a62ac04cc68288ae04200e0a66ac04cc28,
        0x288aa04224a0866ac048c68288ac04224e0a62ac04c868288ae00224e0a64ac0,
        0x0cc282888e04224e0a668804cc68288ae04224e0a46ac04cc68288ae04224e0a,
        0x66ac00cc280888a04224e0826ac04cc48288ae04224c0a42ac04cc68288ae042,
        0x04e0a66ac00cc680888e04224a0a66ac04cc68288ae04024c0a46ac04c868288,
        0xae04220e0a66ac04cc28088ae04224e0a668c048c68288ac04024c0a66ac04cc,
        0x68288ae00220e0a64ac00cc682888a04224e0866a8048c68288ac04024e0a42a,
        0xc04cc68288ae00220e0a64ac04cc68088ae04224e0a26a8048c48288ac04224c]⟩,
    ⟨1,
      freelyPackedNat%[0x48840280280422400242a0048840280240422400a44a4044840280,
        0x2a0422400a24a0048840280280422400a4220048840200280422000a44a40448,
        0x202802a0422420a44a0048840280280422400242a0048840280280022440a44a,
        0x4008820280280422400a44a0048440280280422400a44a004884028028042244,
        0x0a44a00048202802a0422400a24a0048440280280422400a4220048840280240,
        0x422440a44a4008840280280422420a44a0048440280280422400244a00488402,
        0x00240422000a44a0048820280280422400a44a0048840280280422400a44a004,
        0x8840200240022040a44a00048402802a0422400a44a0048440280280422400a4,
        0x2a0048840200280022000a44a4048840280280422400a24a0048840280280422,
        0x400a4420048840280240022400a44a0048820280280422420a24a00488402802,
        0x8042240024420048840200280422040a44a0008840280280422420a24a004844,
        0x028028042240024420048840280280022400a44a00448402802a0422420a44a0]⟩,
    ⟨2,
      freelyPackedNat%[0xa0000040000280000000400a0020040008280000400000a00000400,
        0x00280000400000a00000400402800004000c0a000000c000280060400000a000,
        0x4040400280000400000a0200040040280000000400a002004000008000040000,
        0x086000040000280000400000a0080040040280000400000a0000040000280000,
        0x40000082004040000280000400000a00800400002800004000c0a00000400082,
        0x8000040000086000040400280000400000a0080040040280000000000a002000,
        0xc008280060400000a0000040000280000400000a0200040000280000400000a0,
        0x00000c00808002040000082000040000280000400000a0280040000280000400,
        0x400a000000c000080060400000a0000040000280000400000a02000400402800,
        0x004000c0a0000040008080000400000a0004040400280000400000a000004000,
        0x02800000000c0a002000c00028002040000086000040400280000400000a0280,
        0x0400002800000000c0a0020040000080000400000a0000040400280000400000]⟩,
    ⟨3,
      freelyPackedNat%[0x4000008220000440060880040000082200004400208000400000822,
        0x0000440020880040000082200004400200c00400000822000004002080004000,
        0x0002200004000208800000000822000044006088004000008220022440020800,
        0x0400000822000044002088004000008220000440020880040000082200004400,
        0x2088004400008220000440020880040000082200004400200c00400000822000,
        0x0440020800040000002200004000208800400000822000044006488004000008,
        0x2200000400208800400000822000044002088000000008220000440020880040,
        0x0000822002204002088004400008220000440020880000000082200004400208,
        0x8004000008220022040020800040000082200004400208800000000822000044,
        0x0020080040000082200224400208800400000022000040002088004000008220,
        0x0004400640800400000822000004002088004000000220000400020880000000,
        0x0822000044006408004000008220022440020880040000002200004000208800]⟩,
    ⟨4,
      freelyPackedNat%[0xc000000000000000000000000800000004000,
        0x0000000000000000000000000000000000000000000400000000000008000000,
        0x0000000000400000000000000000000000000c00000000000000000000000080,
        0x0000044000000000000000020000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000080020000000000000400000000000000000000000000800000000000,
        0x0000000000000000000044000000000000000000000000000000000000000000,
        0x0000000000000000000002000000000000000000000200000000000000000000,
        0x0000000004000004000000080000000000000000000000002000000000000000,
        0x0000000000000000000040000000000000000000000004000000020000000000,
        0x0000000080000000000400000000000000002000040000000040000000000000,
        0x0000000000000800000000000000004000000000000000400000000400000002]⟩,
    ⟨5,
      freelyPackedNat%[0x8000000,
        0x0000000000400000000000000000000008000000000000000040000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0200000000000000000000000000000000000000000000000000000000000000,
        0x0000002080000000000000000400000000000000000000008000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000004,
        0x0000004000000000000000000000000000000000000000000000000000000000,
        0x0000000000040000000000080000000000000000000000000000000000000000,
        0x0000000000000000400000000000000000000000000000000000000000000000,
        0x0000800000000000000000000000000000000000000000000040000000000000,
        0x0000000008000000000000000040000000000000000000000000000000000000,
        0x0000000000000080000000000000000000000000000000000000000000000000]⟩,
    ⟨6,
      freelyPackedNat%[
        0x80,
        0x0080000000000000000000000000000000000000000000000000004000000000,
        2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000080000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000004000000000000000000000000,
        0x0000000000400000000000000000000000000000000040000000000000000000,
        0x0000000000000000000000000000000000000000000004000000000000000000,
        0x0000000000000000000000000000000000000800000000000000000000000000,
        0x0000000000000000000000000000000000000000008000000000000400040000,
        0x0000000000000000000000000000000000000000000800080000000000000000
  ]⟩,
    ⟨7,
      freelyPackedNat%[
        0x400000000000000000000000000000000000000000000,
        4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000400000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000400000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000400000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩,
    ⟨8,
      freelyPackedNat%[
        0x400000000000000000000000000000000000000000000000000000000000,
        4 × 0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask539MultipleShiftCost (w : ℕ) :=
  1 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 539 multiple. -/
def candidate21GroupedFastMask539MultipleRows (r : Fin 3036) :=
  ShiftMaskRow.select candidate21GroupedFastMask539MultipleMasks r.val
private theorem candidate21GroupedFastMask539MultipleCover :
    detFortySixShiftWord11FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask539MultipleMasks =
      detFortySixShiftWord11FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask539MultipleGood (r : Fin 3036)
    (hr : candidate21GroupedFastMask539MultipleGuard r = true) :
    candidate21GroupedFastMask539Local.quotientGood
        ((r.val : ℤ) - (1 : ℤ) * (candidate21GroupedFastMask539MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 3036) (by decide) detFortySixShiftWord11.quotientGood
      (detFortySixShiftWord11.quotientGood_mod (P := 3036) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord11FastMultipleValues
      candidate21GroupedFastMask539MultipleShiftCost
      candidate21GroupedFastMask539MultipleMasks
      candidate21GroupedFastMask539MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord11FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask539MultipleShiftCost,
    candidate21GroupedFastMask539MultipleRows, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    Nat.cast_one] using h

/-- The packed integer data used for candidate 21 grouped fast mask 539 multiple. -/
def candidate21GroupedFastMask539Multiple :
    NaturalShiftCase candidate21GroupedFastMask539Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 1 3036
    where
  period_pos := by decide
  change := candidate21GroupedFastMask539Embedding
  change_checked := candidate21GroupedFastMask539Embedding_checked
  rows := candidate21GroupedFastMask539MultipleRows
  guard := candidate21GroupedFastMask539MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask539Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask539Local.quotientGood_mod (P := 3036) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask539Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask539MultipleGood

private def candidate21GroupedFastMask539Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, 0, -3, 0, 0⟩

private def candidate21GroupedFastMask539UnitPoints : BitPlane.Vector :=
  ⟨⟨[0, 1], []⟩, ⟨[1, 1], []⟩, ⟨[1], []⟩, ⟨[], [2]⟩⟩
private def candidate21GroupedFastMask539UnitValues : BitPlane.Words :=
  [2, 3, 3, 1, 2]
private def candidate21GroupedFastMask539UnitEdges : ℕ :=
  0
private def candidate21GroupedFastMask539UnitStep : List Bool :=
  [false, false, true, false, false, false, false, true]

private def candidate21GroupedFastMask539UnitStartPacked : Array ℕ :=
  #[8388608, 0, 0, 0, 0]
private def candidate21GroupedFastMask539UnitStart (r : Fin 132) : ℕ :=
  ((candidate21GroupedFastMask539UnitStartPacked.getD (r.val / 32) 0) >>>
      (1 * (r.val % 32))) %
    2

private theorem candidate21GroupedFastMask539UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask539Coeffs
            candidate21GroupedFastMask539UnitPoints).check
        ⟨candidate21GroupedFastMask539UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask539UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask539UnitValues
        candidate21GroupedFastMask539UnitEdges candidate21GroupedFastMask539UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask539UnitActive : List ℕ :=
  [14, 23]
private def candidate21GroupedFastMask539UnitActiveMask : ℕ :=
  0x804000
private def candidate21GroupedFastMask539UnitR (r : Fin 132) :=
  BitPlane.rangeCheck 1 132 (candidate21GroupedFastMask539Unit.cost r) r.val
    (candidate21GroupedFastMask539UnitStart r) candidate21GroupedFastMask539UnitEdges
    candidate21GroupedFastMask539UnitValues
private theorem candidate21GroupedFastMask539UnitRanges (r : Fin 132)
    (hg : candidate21GroupedFastMask539Unit.guard r = true) :
    BitPlane.rangeCheck 1 132 (candidate21GroupedFastMask539Unit.cost r) r.val
        (candidate21GroupedFastMask539UnitStart r) candidate21GroupedFastMask539UnitEdges
        candidate21GroupedFastMask539UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask539UnitShiftCost
      candidate21GroupedFastMask539UnitMasks candidate21GroupedFastMask539UnitCover
      candidate21GroupedFastMask539UnitActive candidate21GroupedFastMask539UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask539UnitR _
      (by decide +kernel) r ((detFortySixShiftWord11FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask539Unit.cost v = 0 ∨
      candidate21GroupedFastMask539Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask539UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask539MultiplePoints : BitPlane.Vector :=
  ⟨⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩, ⟨[], [1]⟩⟩
private def candidate21GroupedFastMask539MultipleValues : BitPlane.Words :=
  [1, 1, 1, 0, 1]
private def candidate21GroupedFastMask539MultipleEdges : ℕ :=
  0
private def candidate21GroupedFastMask539MultipleStep : List Bool :=
  [false, false, true, false, false, false, true, true, false, false, false, false, true,
    false, false, false, true]

private def candidate21GroupedFastMask539MultipleStartPacked : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]
private def candidate21GroupedFastMask539MultipleStart (r : Fin 3036) : ℕ :=
  ((candidate21GroupedFastMask539MultipleStartPacked.getD (r.val / 32) 0) >>>
      (1 * (r.val % 32))) %
    2

private theorem candidate21GroupedFastMask539MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask539Coeffs
            candidate21GroupedFastMask539MultiplePoints).check
        ⟨candidate21GroupedFastMask539MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask539MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask539MultipleValues
        candidate21GroupedFastMask539MultipleEdges
        candidate21GroupedFastMask539MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask539MultipleActive : List ℕ :=
  [1]
private def candidate21GroupedFastMask539MultipleActiveMask : ℕ :=
  0x2
private def candidate21GroupedFastMask539MultipleR (r : Fin 3036) :=
  BitPlane.rangeCheck 23 3036 (candidate21GroupedFastMask539Multiple.cost r) r.val
    (candidate21GroupedFastMask539MultipleStart r)
    candidate21GroupedFastMask539MultipleEdges candidate21GroupedFastMask539MultipleValues
private theorem candidate21GroupedFastMask539MultipleRanges (r : Fin 3036)
    (hg : candidate21GroupedFastMask539Multiple.guard r = true) :
    BitPlane.rangeCheck 23 3036 (candidate21GroupedFastMask539Multiple.cost r) r.val
        (candidate21GroupedFastMask539MultipleStart r)
        candidate21GroupedFastMask539MultipleEdges
        candidate21GroupedFastMask539MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask539MultipleShiftCost
      candidate21GroupedFastMask539MultipleMasks
      candidate21GroupedFastMask539MultipleCover
      candidate21GroupedFastMask539MultipleActive
      candidate21GroupedFastMask539MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask539MultipleR _ (by decide +kernel) r
      ((detFortySixShiftWord11FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask539Multiple.cost v = 0 ∨
      candidate21GroupedFastMask539Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask539MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask539_universal :
    Universal candidate21GroupedFastMask539Matrix.toQuadraticForm' := by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  have hn4 : n % 4 ≠ 0 := by
    have hd := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    exact fun h ↦ hd (by simpa using Nat.dvd_of_mod_eq_zero h)
  by_cases p : n % 23 = 0
  · let k := n / 23
    have heq : 23*k = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero p)
    have hk : 0 < k := by omega
    have hk4 : k % 4 ≠ 0 := by omega
    have hk23 : k % 23 ≠ 0 := by
      have hd := Nat.squarefree_iff_prime_squarefree.mp hs 23 (by decide)
      intro hz; apply hd
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hz
      exact ⟨j, by rw [← heq, hj]; ring⟩
    have hRep := candidate21GroupedFastMask539Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask539Coeffs (by decide +kernel)
        candidate21GroupedFastMask539MultiplePoints candidate21GroupedFastMask539MultipleValues
        candidate21GroupedFastMask539MultipleEdges candidate21GroupedFastMask539MultipleStep
        candidate21GroupedFastMask539MultipleStart candidate21GroupedFastMask539MultipleNumbers
        candidate21GroupedFastMask539MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask539MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 3036) % 4 ≠ 0 ∧ (k % 3036) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 3036),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 3036)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask539Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask539Coeffs (by decide +kernel)
        candidate21GroupedFastMask539UnitPoints candidate21GroupedFastMask539UnitValues
        candidate21GroupedFastMask539UnitEdges candidate21GroupedFastMask539UnitStep
        candidate21GroupedFastMask539UnitStart candidate21GroupedFastMask539UnitNumbers
        candidate21GroupedFastMask539UnitSteps (by decide +kernel)
        candidate21GroupedFastMask539UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 132) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 132)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask539_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 539).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 539) (B :=
      candidate21GroupedFastMask539Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask539_universal

/-- The integral matrix for the candidate 21 grouped fast mask 177 computation. -/
def candidate21GroupedFastMask177Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -6], ![0, 2, -3, -7], ![0, 0, 5, 13], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 177 embedding. -/
def candidate21GroupedFastMask177Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 62], ![0, 1, 1, 35], ![0, 0, 1, -7], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask177Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask177Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 4025)
        candidate21GroupedFastMask177Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 177 local. -/
abbrev candidate21GroupedFastMask177Local :=
  detFortySixShiftWord11

/-- The packed integer data used for candidate 21 grouped fast mask 177 unit guard. -/
def candidate21GroupedFastMask177UnitGuard (r : Fin 132) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 177 unit masks. -/
def candidate21GroupedFastMask177UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeeeeaeee6ee6ee6eaeea6eaeee⟩, ⟨1, 0x4800000004000800800804004804000⟩]
private def candidate21GroupedFastMask177UnitShiftCost (w : ℕ) :=
  4025 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 177 unit. -/
def candidate21GroupedFastMask177UnitRows (r : Fin 132) :=
  ShiftMaskRow.select candidate21GroupedFastMask177UnitMasks r.val
private theorem candidate21GroupedFastMask177UnitCover :
    detFortySixShiftWord11FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask177UnitMasks =
      detFortySixShiftWord11FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask177UnitGood (r : Fin 132)
    (hr : candidate21GroupedFastMask177UnitGuard r = true) :
    candidate21GroupedFastMask177Local.localGood
        ((r.val : ℤ) - (4025 : ℤ) * (candidate21GroupedFastMask177UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 132) (by decide) detFortySixShiftWord11.localGood
      (detFortySixShiftWord11.localGood_mod (P := 132) (by decide) (by decide))
      detFortySixShiftWord11FastUnitValues candidate21GroupedFastMask177UnitShiftCost
      candidate21GroupedFastMask177UnitMasks candidate21GroupedFastMask177UnitCover
      (by decide +kernel) r ((detFortySixShiftWord11FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask177UnitShiftCost,
    candidate21GroupedFastMask177UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 177 unit. -/
def candidate21GroupedFastMask177Unit :
    NaturalShiftCase candidate21GroupedFastMask177Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 4025 132
    where
  period_pos := by decide
  change := candidate21GroupedFastMask177Embedding
  change_checked := candidate21GroupedFastMask177Embedding_checked
  rows := candidate21GroupedFastMask177UnitRows
  guard := candidate21GroupedFastMask177UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask177Local.localGood
  good_mod :=
    candidate21GroupedFastMask177Local.localGood_mod (P := 132) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask177Local.represents_unit_of_multiple_shift (c := 4025)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask177UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 177 multiple guard. -/
def candidate21GroupedFastMask177MultipleGuard (r : Fin 3036) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 177 multiple masks. -/
def candidate21GroupedFastMask177MultipleMasks : List ShiftMaskRow :=
  [⟨0,
      freelyPackedNat%[0xa66ac04cc68288ae00204e0a64ac04cc28288ae04224a0a26a804c,
        0xc48288ae04024e0a66ac04c868288ae04200e0a66ac00cc682888e04224a0a26,
        0x8c048c48288ac04224e0a46ac04c868288ae00204e0a64ac04cc68088aa04224,
        0xa08668804cc68288ae04224c0a62ac04c868288ae04224e0a66ac04cc68288aa,
        0x04224e08268c04cc48288ae04024e0a62ac04cc68288ae04200e0a66ac04cc28,
        0x288aa04224a0866ac048c68288ac04224e0a62ac04c868288ae00224e0a64ac0,
        0x0cc282888e04224e0a668804cc68288ae04224e0a46ac04cc68288ae04224e0a,
        0x66ac00cc280888a04224e0826ac04cc48288ae04224c0a42ac04cc68288ae042,
        0x04e0a66ac00cc680888e04224a0a66ac04cc68288ae04024c0a46ac04c868288,
        0xae04220e0a66ac04cc28088ae04224e0a668c048c68288ac04024c0a66ac04cc,
        0x68288ae00220e0a64ac00cc682888a04224e0866a8048c68288ac04024e0a42a,
        0xc04cc68288ae00220e0a64ac04cc68088ae04224e0a26a8048c48288ac04224c]⟩,
    ⟨1,
      freelyPackedNat%[0xa4000048020284040468280a400004a0240840404280808400004a0,
        0x02284040428080a400004a020284040428280a400004e020084040428080a400,
        0x204a022284040408080a4000048020284040468280a400004a0200a404442808,
        0x0a600204a020284040408080a404004a020284040428080a400004a020284044,
        0x4280808600204a022284040408080a404004a020284040428280a400004a0240,
        0x84044428080a600004a000284040428080a4040048020284040468080a400004,
        0xe024284040428080a400204a000284040408080a400004a020284040428080a4,
        0x00004e0242a4044428080a600004a002284040428080a404004a020284040428,
        0x280a400004e0200a40404280808400004a020284040428080a400004a0202840,
        0x40428080a400004a0242a40404280808400204a000284040408080a400004802,
        0x0284040468080a400004e0202840444280808600004a020284040428080a4040,
        0x048020284040468080a400004a0202a4040428080a400004a022284040428080]⟩,
    ⟨2,
      freelyPackedNat%[0x8040202080400000848200080402000820240008482000c040202,
        0x08042400086820008040202080404000848200080402020820240008482000c0,
        0x400060804240008082000a040202080424000848200080402020820240008482,
        0x0008000202080424000808200080402020804000008482000804020208042400,
        0x08482000c0402020804240008280000804020208042400084820008040200080,
        0x0240008482000804000608042400084800008040202080424000848200080402,
        0x00080424000848200080402020804240008080000a0402020804040008482000,
        0x80402000804240008482000c0002020804240008482000a04020208042000084,
        0x820008040202080024000848200080002020804240008680000a040202080420,
        0x0008482000804020008042400084820008000006080424000828200080402020,
        0x8042000084820008040202080424000848200080400060804240008682000a04,
        0x0202080404000848200080402020804240008482000c00000608042400084800]⟩,
    ⟨3,
      freelyPackedNat%[0x200000200000000000000000000040000000000200004000,
        0x0000000000000000000000000002000000040000000000000400200000000000,
        0x0020000000000024000000000020000000000000000000000000004000000000,
        0x0000004000000000000240020000000000000200000000000000000000000000,
        0x0000002000000000000000002400000000000000000000000040000000000000,
        0x4000000000000000020000000000000000000000020000000000000000000000,
        0x0000000000000000000004000000000000240000000000000000200000000000,
        0x0000000000000200000000000000000000000000000000000000000000000000,
        0x0000000000000004000000000020000000000000000000002000000000000000,
        0x0000004000000000000000000000000200000200000000000240000000000200,
        0x0000000000040000000000000000200000002000042000000000000000000000,
        0x0020000020000000400000000000000000000000000000420000000000000002]⟩,
    ⟨4,
      freelyPackedNat%[0x4008008000000020020040040080080000000200200404400800800,
        0x2000020020040040080080000000200200400000800800000002002004044008,
        0x0080000000202200400400800800000002002000004008008000000020000040,
        0x4400800800000002002004004008008000000020020040040080080000000000,
        0x0004004008008000000020020040040080080000000200200400400800800000,
        0x0000000040440080080000000202200400400800800000002002004000008008,
        0x0000000020200400400800800200002002004004008008000000020020000000,
        0x0800800000002000004004008008002000020020040040080080000000200200,
        0x0000008008000000002020040440080080000000200200400400800800000002,
        0x0020000040080080000000200200400400800800000002022004004008008000,
        0x0000200200400000800800000002000004004008008000000020220040040080,
        0x0800000002002000004008008000000000020040040080080000000202200400]⟩,
    ⟨5,
      freelyPackedNat%[0x40000000000020000200000000000000000000000,
        0x0000000000000000000000040000000000000400000000000000000000000000,
        0x0000000000000000000000000000400000000000000002000000000000000000,
        0x0000000000000000000000000000000004000040000000000000000000000000,
        0x2000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000020000000000000000000000400000000000004002000,
        0x0000000000000000000000000000000000000000000000000000000000000040,
        0x0000002000000002000000000000000000000000000000000000000000400000,
        0x0004000000000000000000000000000000000000000000000000000000400004,
        0x0000000000000000200000000000000000000000000000000000000000000000,
        0x0000400000000400200000000000002000000000000000000000000000000000,
        0x0000000000000000000002000000000000000000000000000000000000000000]⟩,
    ⟨6,
      freelyPackedNat%[0x4000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000200,
        0x0000000000000000000000000000000000000000000000000000000000002002,
        0x0020000000000000000000000000000000000000000000000000000000000000,
        0x0200000200000000000000000000000000000000000000000000000000040000,
        0x0000000000000000000000000000000000000000000200000000000000000000,
        0x4000000000000020020000000000000000000000000000000000000000000000,
        0x0000040000000000000000000000000000000000200000000000020000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000004000000000000000020000000000000000000000000000000]⟩,
    ⟨7,
      freelyPackedNat%[
        0x40000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000002000000000000000000000000000000000000,
        2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000400000000000000000000000000000000000000,
        0x0000000000000000000000000000004000000000000000020000000000000000,
        0x0000000000000000000000000000000000040000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000004000000000000000020
  ]⟩,
    ⟨8,
      freelyPackedNat%[
        0x200000000000000000000000000,
        5 × 0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩,
    ⟨10,
      freelyPackedNat%[
        0x20000000000000000000000000000000000000000000000000000000000,
        6 × 0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩,
    ⟨11,
      freelyPackedNat%[
        0x20000,
        2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000020000000000000000000000000000000,
        6 × 0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask177MultipleShiftCost (w : ℕ) :=
  175 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 177 multiple. -/
def candidate21GroupedFastMask177MultipleRows (r : Fin 3036) :=
  ShiftMaskRow.select candidate21GroupedFastMask177MultipleMasks r.val
private theorem candidate21GroupedFastMask177MultipleCover :
    detFortySixShiftWord11FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask177MultipleMasks =
      detFortySixShiftWord11FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask177MultipleGood (r : Fin 3036)
    (hr : candidate21GroupedFastMask177MultipleGuard r = true) :
    candidate21GroupedFastMask177Local.quotientGood
        ((r.val : ℤ) -
          (175 : ℤ) * (candidate21GroupedFastMask177MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 3036) (by decide) detFortySixShiftWord11.quotientGood
      (detFortySixShiftWord11.quotientGood_mod (P := 3036) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord11FastMultipleValues
      candidate21GroupedFastMask177MultipleShiftCost
      candidate21GroupedFastMask177MultipleMasks
      candidate21GroupedFastMask177MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord11FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask177MultipleShiftCost,
    candidate21GroupedFastMask177MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 177 multiple. -/
def candidate21GroupedFastMask177Multiple :
    NaturalShiftCase candidate21GroupedFastMask177Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 175 3036
    where
  period_pos := by decide
  change := candidate21GroupedFastMask177Embedding
  change_checked := candidate21GroupedFastMask177Embedding_checked
  rows := candidate21GroupedFastMask177MultipleRows
  guard := candidate21GroupedFastMask177MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask177Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask177Local.quotientGood_mod (P := 3036) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask177Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask177MultipleGood

private def candidate21GroupedFastMask177Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -6, -3, -7, 13⟩

private def candidate21GroupedFastMask177UnitPoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x3212741388cb2,
          0xdaa6712264bda8f9fb3ae6c4befb1bcdb4ea0dd04d4200c1fdd5fef700bdb440],
        freelyPackedNat%[0x2a8b8d8262363,
          0xf1d5f417331fadeaf79283e59a01145b4a60e6a7e93462ab7db817484cd5d04d],
        freelyPackedNat%[0x21b02616f6eff,
          0x1a4f98cddb4179203792220c534ca8c4d35333a1688a1f25242b957179411f06],
        freelyPackedNat%[0x124ca16fd545d,
          0xf40a9bc3e83018847b7e239333ffcb29259e2b004d4a4231ae477e643727c3f2],
        freelyPackedNat%[0x1ff74bf85fb81,
          0xc93de41364f2868702e5983742a440a9853ea3169365aa3e39f082ba536704b0],
        freelyPackedNat%[0x369bb400d6772,
          0x001f616800b7f27002e1fd0807fcb950057994c813cbd5c039f1000055e87800],
        10633823966279326983230456482242756608],
      []⟩,
    ⟨[freelyPackedNat%[0x100002000400,
          0x001000140015080018000000000000450810800d82140c082080008111000099],
        freelyPackedNat%[0x310542311209,
          0x0410111600411a0400c1083a000400414488840dc2520cc04280000001251499],
        freelyPackedNat%[0x310500311408,
          0x0000500000010000000100100004004444100005005400c00080008000251088],
        freelyPackedNat%[0x440010008,
          0x001000140051000018800822000000004480000502000c002200000100051488],
        freelyPackedNat%[0x500000409,
          0x041001160001100400c10030000000040410040002020c080080008010050000],
        freelyPackedNat%[0x100000001000,
          0x0000100000440800000000000000000000800000001400000200000000000000]],
      [freelyPackedNat%[0xced8bcc888b2,
          0xda898ec99ba8a0f9e33ae6c4befb1b88b305722230a9f3361d55fe766e424b26],
        freelyPackedNat%[0x20c7219cee9d4,
          0x63e62ca9e4a2e5c3e43cf18563f8e5ba32621bf20d814013892ff97a6898ea64],
        freelyPackedNat%[0x100ca340ce182,
          0x4b4924806d2025d1431ab7054d2a76902042082011a96123881241044e82c320],
        freelyPackedNat%[0x1c848954a2084,
          0x4aa324c90aa8c559612062c421504608024320421c80e0141c73fc1c248a8804],
        freelyPackedNat%[0x40c0a80800a4,
          0xb00604a09082658a810046c08158f6a200633b30108832001102ff40448aa340],
        freelyPackedNat%[0x2860000028800,
          0x00208a0000080000001e000004030000020440000c200000040c00002a100000]]⟩,
    ⟨[freelyPackedNat%[0x231a76137f71d,
          0x7776b736e6f75f565ddd79fd5744e5765cfecdd5cfde0ccde2fa1bab10bdbdd9],
        freelyPackedNat%[0x2002341013244,
          0x1002340080014a100585087a140420404c1800c04084000840f8030810181800],
        freelyPackedNat%[0x21210804000,
          0x20040060208000010100040000151011040000080000c4000802a00009210400],
        24519928653854221733816791443418352282803651351305781248, 1024],
      []⟩,
    ⟨[],
      [freelyPackedNat%[0x1000002000040,
          0x0000400000000000000000020080000000000000000000000000000080000000]]⟩⟩
private def candidate21GroupedFastMask177UnitValues : BitPlane.Words :=
  [freelyPackedNat%[0xfffff,
      0xffc0000000fffffffffffffffffffffff0000000000000003fffffff80000000],
    freelyPackedNat%[0x3ffffffffffff,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
    freelyPackedNat%[0x2aaaaaaa55555,
      0x555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaad5555555],
    freelyPackedNat%[0x3333333399999,
      0x99a666666699999999999999999999999cccccccccccccccf333333319999999],
    freelyPackedNat%[0x3c3c3c31e1e1,
      0xe1c7878787e1e1e1e21e1e1e19e1e1e1ef0f0f0f10f0f0f0c3c3c3c39e1e1e1e],
    freelyPackedNat%[0x3c03fc03e01fe,
      0x01c7f807f8fe01fe03e01fe01e01fe01f00ff00fe0ff00ff03fc03fc1fe01fe0],
    freelyPackedNat%[0x3ffc0003ffe00,
      0x01f80007ff0001fffc001fffe001fffe000ffff000ffff0003fffc001fffe000],
    freelyPackedNat%[0x1555555655555,
      0x54955552aa5554aaaaaab5555554aaaaaaa5555555aaaaaaa95555554aaaaaaa],
    freelyPackedNat%[0x2666666499999,
      0x99266664cc999933333326666666ccccccc9999999333333326666666ccccccc],
    freelyPackedNat%[0x38787878e1e1e,
      0x1e387878f0e1e1c3c3c3c78787870f0f0f0e1e1e1e3c3c3c3c78787870f0f0f0],
    freelyPackedNat%[0x3f807f80fe01f,
      0xe03f807f00fe01fc03fc07f807f80ff00ff01fe01fc03fc03f807f807f00ff00],
    freelyPackedNat%[0x3fff8000fffe0,
      0x003fff8000fffe0003fff80007fff0000fffe0001fffc0003fff80007fff0000]]
private def candidate21GroupedFastMask177UnitEdges : ℕ :=
  freelyPackedNat%[0x1fffffff7ffff,
    0xffdfffffff7ffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff]
private def candidate21GroupedFastMask177UnitStep : List Bool :=
  [false, false, true, false, false, false, false, true]

private def candidate21GroupedFastMask177UnitStartPacked : Array ℕ :=
  #[1711633100380389978903492867195207894617608231906357345010427977978085376,
    2190890360325196568683288900921224360587807801261059598754236185689282576384,
    86774654389985474879265952986422780536200677211469668094574592,
    7619528017456047558955056268219138463144552333495234625132007541044150272, 0]
private def candidate21GroupedFastMask177UnitStart (r : Fin 132) : ℕ :=
  ((candidate21GroupedFastMask177UnitStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask177UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask177Coeffs
            candidate21GroupedFastMask177UnitPoints).check
        ⟨candidate21GroupedFastMask177UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask177UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask177UnitValues
        candidate21GroupedFastMask177UnitEdges candidate21GroupedFastMask177UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask177UnitActive : List ℕ :=
  [14, 23, 26, 38, 47, 59, 71, 86, 119, 122]
private def candidate21GroupedFastMask177UnitActiveMask : ℕ :=
  0x4800000004000800800804004804000
private def candidate21GroupedFastMask177UnitR (r : Fin 132) :=
  BitPlane.rangeCheck 1 132 (candidate21GroupedFastMask177Unit.cost r) r.val
    (candidate21GroupedFastMask177UnitStart r) candidate21GroupedFastMask177UnitEdges
    candidate21GroupedFastMask177UnitValues
private theorem candidate21GroupedFastMask177UnitRanges (r : Fin 132)
    (hg : candidate21GroupedFastMask177Unit.guard r = true) :
    BitPlane.rangeCheck 1 132 (candidate21GroupedFastMask177Unit.cost r) r.val
        (candidate21GroupedFastMask177UnitStart r) candidate21GroupedFastMask177UnitEdges
        candidate21GroupedFastMask177UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask177UnitShiftCost
      candidate21GroupedFastMask177UnitMasks candidate21GroupedFastMask177UnitCover
      candidate21GroupedFastMask177UnitActive candidate21GroupedFastMask177UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask177UnitR _
      (by decide +kernel) r ((detFortySixShiftWord11FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask177Unit.cost v = 0 ∨
      candidate21GroupedFastMask177Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask177UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask177MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x22003ab254474c1749e7818b104af494f7699d89facb331,
          0xda0d8e3543f1d9d3e45c4f9840c4626c78d540393ff72f3c1f4cb2fc653cffa2],
        freelyPackedNat%[0xfad7ceb629f0ee700f3371ccece3f190103ee25f36fe326,
          0xee1d60f92079c008df24e6d76107648015eb975682f1d2de094c9856d1846784],
        freelyPackedNat%[0xc25c0bb7c1b074342c76509f2c0489dd95c08ce3e840407,
          0x32cfbf10f197095766ccb8e7c3e827d03d1181e9b65076c601fda8d915a45c08],
        freelyPackedNat%[0xccd91ce6c780e2f945749336bc077dcf6f28d550e12e774,
          0x4219419c40c5f4409c9a7d3b213023f613c89335c87ddb61b15f7fac29fb2fe8],
        freelyPackedNat%[0xef00747cc5927ca5298dcd557186bbf2bb971d6a0db87d5,
          0xf43406a06db113f6db14124b3a75a2737c7e6847825169be5f7202c03dfff00c],
        freelyPackedNat%[0xaece5c884a0c8984e5140ed0a18d43ae7bff4b951b8b860,
          0x489287acff79ff7ac59f4fb6d09edbac00401043825979fe7f0dfd17c200000c],
        freelyPackedNat%[0x7bfc58f1aa3de72f39eab86d06500254100001024148404,
          0x40b605a89b5c7fb6adefff7dcfff185b6d3fefbc758080000000000400000004],
        freelyPackedNat%[0x5eefff7daf61f7ffd8fe51aedb7de5bbfbfffcdd3635bb9,
          0x1659fc4b00000001800002001000000000000000000000000000000400000004],
        freelyPackedNat%[0x402c1800040180111c00480004000e008886042,
          0x2800081000820001020000000000400000000000000604000180000800000008],
        freelyPackedNat%[0xc000000000000020001000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]],
      [170141183460469231731687303715884105744,
        452312848583266388373324160190187140221977061060627685010818491246794768400]⟩,
    ⟨[freelyPackedNat%[0x24000200004280500824a009010840072301250802042a2,
          0xe62440044f0000000c040400103210485010024020808850203c105320012812],
        freelyPackedNat%[0x4005606800880500820e8000100001b200024200100086,
          0x2660c000cc2002000a8620401422100042001644800008516034125304432010],
        freelyPackedNat%[0x200000914148100820010101484112010112090004605,
          0x40554000890002011e022040043000480210444020848041680a10c04000081a],
        freelyPackedNat%[0x200604828848400a24a9002108400c080215280101682,
          0xc68080048a2002001c8000c01202001052000604809008104032030304060008],
        freelyPackedNat%[0x400480601c14850022409892940410b010031290304405,
          0x6234c004ce20020902820400143010085200840080008040203202c120400008],
        freelyPackedNat%[0x24200406918208500004c8000900400c000016280000082,
          0xc05400008b000001020000400600000012000040000000010000000000000000],
        freelyPackedNat%[0x4201404010908500000498008084005000023200104426,
          0xa0b4000444200008180020800000000000001000000400000000000800000000],
        freelyPackedNat%[0x20000202100a00000200200000000000000000000000000,
          0x0080000008000000000000001000000000000000000400000000000800000008],
        freelyPackedNat%[0xa000000000000000004000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0x82cd20a8640410213111004210a2b420d474884278fa110,
          0x19080030308d888620484b3849416ba4008c00a81a6206ac17416400813087c0],
        freelyPackedNat%[0x51402130080024050110122210b6924040cc80d08cc0940,
          0x0008351b10030d1080491b1500002b26256601221349142c05c10c2011289244],
        freelyPackedNat%[0x80c681916010208ee51a1002d49790a050600050589a910,
          0x090238311043d444e028523920006ba4a90821b05a4a570406c0802019808044],
        freelyPackedNat%[0x1d421e12c0022a391430040d230364040a4c08254e8040,
          0x19020412300f545640111a3ce0cd6d82054a289a5342770292c12404821887a0],
        freelyPackedNat%[0x9acd8029640424800518067404109660d05840529492110,
          0x08080ca110caa90401084104890463a0292401880a2336880140c02418000000],
        freelyPackedNat%[0xd1dc00284c100400c5c3004642243860406808c4c472040,
          0x090036e210d86c2480011209094523a100410003082a04008080000000000000],
        freelyPackedNat%[0x500000596410028ad51100529021924080008002e048008,
          0x01020f10200780c0e07082022000840480800000000000000000000400000004],
        freelyPackedNat%[0x8113a180000010002001060450822200140008020000000,
          0x0000001820000000000000000004000400000000000000000100000000000000],
        freelyPackedNat%[0x1000000000000040002c00000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x488010e30c0000048000000002251010012800504100060,
          0x0804808a00a22424090022340100480800481904400242809280202104400000],
        freelyPackedNat%[0x400051822e0000000000000000000018020000000040000,
          0x0000a000000008008200000900005000000010080080020010000a0000021200],
        freelyPackedNat%[0x40000002040080040000000000820010010000000100040,
          0x0000000200200000080403000010400800480004000082000000000104002000],
        freelyPackedNat%[0x40400002040000040000000000000010400000000000040,
          0x0004800230000000000022000010600000400100000086001000002100000000],
        freelyPackedNat%[0x1080000000040000000000000010000000000000000,
          0x0000800000000000080000000010000000081004000080000000000004000000],
        freelyPackedNat%[0x40000000000000000000800000000020,
          0x0004000000000000000001000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0x1301a0184008240810529044000082e0045400808002810,
          0x11000621001c415000414800e001812220a200820001300000014408908800c0],
        freelyPackedNat%[0x14028000800002010104420200000005008080020c00208,
          0x8460000406010000040200002420000714000200210000100400000000100944],
        freelyPackedNat%[0x40040000000,
          0x0000000000080000100000000000000000000000000000000020000000000000]]⟩,
    ⟨[freelyPackedNat%[0x40f41800040100157c006e0010000e000004000,
          0x0000081000000001000000000000000000000000000400000100000000000008],
        freelyPackedNat%[0x40c010000000000130005800040000000000000,
          0x0000081000000000000000000000000000000000000000000100000800000008],
        freelyPackedNat%[0x800000000800000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0xbfbfef7dbb0367fbfbfe7fea837d81efaaf7f1fffefbf9f,
          0xfffb77edcfdffffef7fbdcffffef9ff7ffb7eefbfffb79ffeeffffd6fbbfdff7]]⟩⟩
private def candidate21GroupedFastMask177MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x79b3c7cd8ffe23999f3dde7ffe3f7f6cff97cf7c3fc8f6c,
      0xc3de31dec30faeae37afb76fa749ef5f5736bdaefae85ebfd5cf5d50bbf2af5f],
    freelyPackedNat%[0xfe7cf9f3f5ffdde7e7cfe79fffcfff9f5febff9fcff77f3,
      0xfcffeeff3ff37d79df7eef977ebe76febcddfb7577d7e76ebffaabaf6f6ffaaf],
    freelyPackedNat%[0xd555b4552caa5754aaa56d532a56aa552a5aa5a9a955aaa,
      0x65a99455664a253d7edd9922329b5fb561408b3dddad0a1a8cb99f6ae6d9a665],
    freelyPackedNat%[0xbfea10d5bfcd3802abfb901c32ddb3facd02a9bdf3ae043,
      0x452b57bab4a335b47bebcdfec534e2284404dabdcef17bb9a8d725bd5a353148],
    freelyPackedNat%[0x2c99723159f0e1359d960b263dc443d98f33ae651ce7d87,
      0x34c8d89fba1b8f8a6746da1942f078a6a0e1c1784ba6fc6916f50bf02e92f54f],
    freelyPackedNat%[0x50a183941a00623eb1e633d83fa5830e56c33f2a1200e07,
      0x85f07103fc3ff41254b20bb5ba26f74e2996096b10e7575c58fc3dce5c44fc7e],
    freelyPackedNat%[0x3f01ec97a054ebc4ba06bc156b70561fad0995c29a7d425,
      0xd2b4f5f6189d98e119676afb8c5c24c3afa6618c46d56d9593a65165695e99ea],
    freelyPackedNat%[0x9ffe1017ff339804bff98015677dcee00503dced6403407,
      0xff4b8c0c38bf5edb2c3c7152a09d758f3d356dde931c55191da799827198de78],
    freelyPackedNat%[0xea955ac32da52d53ed552aa635aeeb5ace50e6b65855d31,
      0x9a8d16a8aed6671db247819cd31e390c31c671ef1b999e1e1ec7e1f47e1f1f8c],
    freelyPackedNat%[0xd3269d1a3039d064c997cb3846370c6cf79d08d8639e63a,
      0x1cf1e82f30e787e03f87fe1f03e03e0fc1f87e0fe3e61fe01ef801f7801fe000],
    freelyPackedNat%[0x63c71e1c3ec1fe78f1e7f3c007c78f8f07e1ff1f83e07c3,
      0xe0fe00d03f07f8003ff8001ffc003ff001ff800ffc001fffe10001f7ffe00000],
    freelyPackedNat%[0x9c07e01fc001ff80fe07fc0007f8700ff801ffe003ff803,
      0xff0000ffc007ffffc000001fffffc00001fffff000001ffffffffe0800000000],
    freelyPackedNat%[0x1ff8001fbfaa0800fbf8801553ffd5f01401f5fd7482041,
      0xd76ffb082885ffff7dfffde01004400401fffffffffde4000080000400000004],
    freelyPackedNat%[0x1fffffe040cc1000fbfeffffe40066000001f9fd77fbffe,
      0x28900c100005fffe7dfffdfffffffffffe000000000600000100000800000008],
    freelyPackedNat%[0x1fffffffff0fffff04010000780078000001f1fd77fbfff,
      0xfffffffffffa0001820002000000000000000000000000000000000000000000],
    freelyPackedNat%[0x1fffffffff0ffffffffffffffffffffffffe0e028804000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xe000000040a408000400801554002a0014000a028882042,
      0x2890040828820000820002001004400400000000000204000080000400000004],
    freelyPackedNat%[0xc810000001000018004c0000000c000004000,
      0x0000081000000001000000000000000000000000000400000100000800000008],
    freelyPackedNat%[0xf000000000000060007000000000000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000]]
private def candidate21GroupedFastMask177MultipleEdges : ℕ :=
  freelyPackedNat%[0x207e0c000200c00abe003f000a0007014443021,
    0x1448060c14410000c100010008022002000000000003020000c0000600000006]
private def candidate21GroupedFastMask177MultipleStep : List Bool :=
  [false, false, true, false, false, false, true, true, false, false, false, false, true,
    false, false, false, true]

private def candidate21GroupedFastMask177MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x38000,
      0x0000001a000003016000500012000401c0000030140000020000200000000000],
    freelyPackedNat%[0xe000360,
      0x00006832000000030000b8002c00000002a000a04c0000000482200000401e00],
    594794656962159826898356314933095082376575737967640522595687875914289920512,
    freelyPackedNat%[0xe46c0,
      0x0000d40000000000000000d06600190006200180bc0000170b40000160005600],
    freelyPackedNat%[0x239188a0,
      0x0220008600000008400000008200200000000000007e001f0f47800000ec7400],
    freelyPackedNat%[0x13c9c0,
      0x0000000000001340000000000000260000000258009200001200000000000000],
    freelyPackedNat%[0xb20,
      0x000160ae0000000000000000000000000ac002a8000000001500000299400000],
    1342808837701545587774895172884072613142092980334744716889195390833240047616,
    freelyPackedNat%[0x33998000,
      0x000000ca0000000000000190000000000000031800c400308000000001800000],
    freelyPackedNat%[0x1c0000,
      0x000000de00001b8da0000000000000000d80000000d600350000000001a4d000],
    freelyPackedNat%[0x1dc000,
      0x0001d800003a800e800000000000001cce400000000000388000000000000000],
    freelyPackedNat%[0x1fc000,
      0x03f1f4000000000f800000000000001ecf4000000000003c80000003c0000000],
    3726943027267009586669614918577011553408664762243464674279158242992979968,
    freelyPackedNat%[0x478011a0,
      0x0002300000000000000458011400000000000000011200000000000440000000],
    freelyPackedNat%[0x4c000000,
      0x00025c00004b2540000002512600000000000002440000000000000480000000],
    freelyPackedNat%[0x4f800000,
      0x0000000000002780000000013a000026d3400000000000000000000000013200],
    freelyPackedNat%[0x53000000,
      0x0528000000002900000000000000518014400000014200000014000000000000],
    freelyPackedNat%[0x1620,
      0x0580015e00002b95a00562ac00000000154000000150000029c0000000000000],
    freelyPackedNat%[0x1700,
      0x05b8000000000000000002d80000000016a00002d16600000000000000016400],
    2742146644575750276958652927661242539579669043477578267814091419126355293184,
    10891859796830861173516484557305881307516523375715329713518438503253504,
    freelyPackedNat%[0x1a00,
      0x0000000000678000000000000000003380000000019a00003319600000000000],
    freelyPackedNat%[0x350000,
      0x0000000000000000000698000000000000000000000000690000000000000000],
    169481746855440380623566314426871912403174505446239864094720,
    88381592434244465154807915078763943138721164658053605998834176,
    freelyPackedNat%[0x1c20,
      0x00038000000000000000000000006f80000000000000000000000006f0000000],
    freelyPackedNat%[0x1ce0,
      0x000000000000000000000001cc0000000000000000000000394000000001c400],
    freelyPackedNat%[0x74000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    6598069507627577753559947356149211712299371462133364592412223042362540032,
    13102534080425093267703616425397613180433057119032485705199082633428992,
    3505424576520314509893262241473950335401728051401228012913275358720155713536,
    freelyPackedNat%[0x3f0000,
      0x0000000000000000000003e800000000000000000000007c8000000000000000],
    103044117450390828084032839697699151542568570546122653310124032,
    53067521973608894859497756137474553785693231666682950592992641024,
    7260637156823673104381366147208635264376648149424475985926303350307946496,
    3025765108536634947843566255232938977805654294528,
    freelyPackedNat%[0x87800000,
      0x0004300000000000000858000000000000000000000000000021400000000000],
    109673521520676086305738912802284684341831039949110383571107840,
    46024519354720039151721594766644880384,
    3971872201621807972903252781670093019300214246610921945203310876333948534784,
    freelyPackedNat%[0x23c0,
      0x0000000000000000000004700000000000000000000000004680000000000000],
    47852207848950894844995851316373749760,
    59649540202893719028117632867704138981135908108365786320000253952,
    16122048107189904638590292825664915860827625672254987687250881028030464,
    16229887893624685156389543082385817665529560942369424644179684996677632,
    freelyPackedNat%[0x4c4000,
      0x0000000000000000000980000000000000000004bc0000970000000000000000],
    freelyPackedNat%[0x2680,
      0x0000000000000026600000000000000000000004c80000000000000000000000],
    16769086826967697952282883384126210279002303830820236083246445575170560,
    8723807382343272627317531409931880409104652814228159881371506671181889536,
    freelyPackedNat%[0x27e0,
      0x0000000000000000000000027c00000000000000000000004f40000000000000],
    freelyPackedNat%[0xa0800000,
      0x0000000000000000000005000000000000000000000000000000000000000000],
    freelyPackedNat%[0x2880,
      0x00000000000050c0000000000000000000000a10000000000000000000000000],
    18009244373656627382841368265982537130074576822088441380413537004552192,
    4749284910124297077919903681996964970599938137125157111608724389723801387008,
    freelyPackedNat%[0x550000,
      0x00000000000054c0000005480000000000000000000000a88000000000000000],
    272269287772397278131377366231633355285848644580724646608896,
    72607888591798216610088015238662969347426403994736246240057670144,
    9828086797829762833307092347882514444350443409659262829047844111632039936,
    4087637391909869099350931016503366631421022044160,
    freelyPackedNat%[0xb4000000,
      0x0000000000000000000b38000000000000000000000000000000000000000000],
    146633096538636995952522117385947079172672730942874049239318528,
    60978334306633015669462148890360994816,
    5215732535225790540929894222193111487383343907462210143172489972225646002176,
    freelyPackedNat%[0x2e80,
      0x0000000000000000000005cc0000000000000000000000005c80000000000000],
    901858661432513364330807296,
    77338714194096683981283551580195711418676128477791034209235632128,
    20435639573700184964357597435993036734290984157083042841078838763716608,
    10545868417895981467200306957559294891345294509476350663165192907471716352,
    freelyPackedNat%[0x604000,
      0x0000000000000000000c00000000000000000000000000bf8000000000000000],
    303654796449330681950556313348148707734115601412058731511808, 198656,
    freelyPackedNat%[0x62c000,
      0x0006280000000000000000000000c48000000006180000000000000c28000000],
    freelyPackedNat%[0x3280,
      0x0000000000000000000000031a00000000000000000000006300000000000000],
    freelyPackedNat%[0xca800000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    163907680514417008105280133419056553336058915576128338164449280,
    22214996053732127190805620431704243964165290454226402157517096855273472,
    5851797478546008899579881322460546159554781051038946341892187956011224530944,
    freelyPackedNat%[0x684000,
      0x0000000000000000000006800000000000000000000000cf8000000000000000],
    329547841107800740101448563034682732476202195559134049337344,
    86594677329028467968405253232080570324716474928967140308720549888,
    11732968789543958438641563672647892465376460591408455211642363608179933184,
    4875478118283558953695104871639490374425972310016,
    freelyPackedNat%[0xd6800000,
      0x0000000000000000000d60000000000000000000000000000000000000000000],
    173147574268906202189646415449760802735984265293614134627139584,
    71944465271858571620918557137673871360,
    6162762561947004541586541682591318730128453990155804566626304230962785419264,
    freelyPackedNat%[0x36e0,
      0x0000000000000000000006d80000000000000000000000006d40000000000000],
    1063854721260873673741434880, 0, 0,
    freelyPackedNat%[0x3720,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    5046747841408274139422099187973414802249392062464, 0, 116129792, 0]
private def candidate21GroupedFastMask177MultipleStart (r : Fin 3036) : ℕ :=
  ((candidate21GroupedFastMask177MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask177MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask177Coeffs
            candidate21GroupedFastMask177MultiplePoints).check
        ⟨candidate21GroupedFastMask177MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask177MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask177MultipleValues
        candidate21GroupedFastMask177MultipleEdges
        candidate21GroupedFastMask177MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask177MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 49, 51,
    53, 57, 58, 61, 63, 65, 66, 67, 70, 74, 79, 82, 83, 86, 89, 90, 91, 97, 99, 102, 103,
    106, 107, 109, 111, 113, 114, 122, 125, 126, 129, 130, 133, 134, 135, 137, 143, 145,
    149, 153, 155, 157]
private def candidate21GroupedFastMask177MultipleActivePart1 : List ℕ :=
  [158, 159, 166, 169, 171, 175, 182, 189, 190, 194, 195, 198, 203, 205, 217, 218, 221,
    226, 235, 241, 245, 249, 251, 258, 263, 265, 267, 274, 281, 286, 287, 289, 290, 295,
    297, 301, 309, 310, 313, 318, 327, 333, 334, 341, 343, 346, 350, 355, 359, 365, 366,
    373, 378, 379, 382, 387, 389, 397, 401, 402, 405, 410, 419, 425]
private def candidate21GroupedFastMask177MultipleActivePart2 : List ℕ :=
  [433, 435, 442, 445, 447, 451, 458, 465, 466, 470, 471, 474, 479, 481, 493, 494, 497,
    502, 511, 517, 521, 525, 527, 534, 539, 543, 550, 553, 557, 562, 563, 565, 566, 569,
    571, 573, 577, 585, 586, 589, 594, 603, 605, 609, 610, 617, 619, 626, 631, 635, 641,
    642, 649, 654, 655, 658, 663, 665, 677, 678, 681, 686, 695, 701]
private def candidate21GroupedFastMask177MultipleActivePart3 : List ℕ :=
  [711, 723, 734, 742, 746, 757, 769, 770, 790, 803, 815, 826, 829, 833, 838, 849, 861,
    895, 902, 907, 917, 918, 922, 930, 941, 949, 953, 962, 965, 987, 999, 1010, 1022,
    1033, 1045, 1046, 1079, 1091, 1102, 1105, 1114, 1125, 1137, 1157, 1171, 1178, 1183,
    1194, 1206, 1217, 1225, 1229, 1253, 1263, 1275, 1286, 1298, 1309, 1321, 1325, 1355,
    1367, 1378, 1385]
private def candidate21GroupedFastMask177MultipleActivePart4 : List ℕ :=
  [1390, 1394, 1397, 1401, 1413, 1433, 1447, 1450, 1459, 1470, 1482, 1493, 1501, 1505,
    1529, 1539, 1549, 1551, 1562, 1574, 1585, 1597, 1618, 1631, 1643, 1654, 1661, 1666,
    1677, 1681, 1689, 1709, 1723, 1735, 1746, 1750, 1758, 1769, 1781, 1793, 1805, 1815,
    1827, 1838, 1850, 1861, 1873, 1907, 1919, 1930, 1937, 1942, 1953, 1965, 1999, 2011,
    2022, 2034, 2045, 2057, 2091, 2103, 2114, 2126]
private def candidate21GroupedFastMask177MultipleActivePart5 : List ℕ :=
  [2137, 2149, 2150, 2170, 2183, 2195, 2206, 2218, 2229, 2241, 2275, 2282, 2287, 2298,
    2302, 2310, 2321, 2333, 2367, 2377, 2379, 2390, 2402, 2413, 2425, 2446, 2459, 2471,
    2482, 2494, 2505, 2509, 2517, 2551, 2563, 2574, 2578, 2586, 2597, 2609, 2643, 2655,
    2666, 2678, 2689, 2701, 2722, 2735, 2747, 2758, 2770, 2781, 2793, 2909, 2929, 2978]
private def candidate21GroupedFastMask177MultipleActive : List ℕ :=
  candidate21GroupedFastMask177MultipleActivePart0 ++
            candidate21GroupedFastMask177MultipleActivePart1 ++
          candidate21GroupedFastMask177MultipleActivePart2 ++
        candidate21GroupedFastMask177MultipleActivePart3 ++
      candidate21GroupedFastMask177MultipleActivePart4 ++
    candidate21GroupedFastMask177MultipleActivePart5
private def candidate21GroupedFastMask177MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x40000000000020000200000000000000000000000,
    0x0000020020040040080080040000200200400400800800000002002004044008,
    0x008000000020220040040080080040000200200400400a008000000020020040,
    0x4400840800000002002004004008008004000060020040040080080000000200,
    0x2004004008008000000020020042040080080000000200200400400800802002,
    0x002002004044008008002000020220042040080080040000200200400400a008,
    0x0200000220200400400804800200002002244204008008000000220020040040,
    0x0800802000002202004004008408002000020020040240080080000000600200,
    0x4004008008000024022020040460084080000000200200422400800800400006,
    0x0020044040080080208042600284c20608840a06280426022a6c22408840a220,
    0x8042600284c60408a40a0208042620284c20608844a0608042602286c2040a84,
    0x0a2208042600284c60408a40ea2282e66406acca0e4c844ea62a2c66426acca2]
private def candidate21GroupedFastMask177MultipleR (r : Fin 3036) :=
  BitPlane.rangeCheck 23 3036 (candidate21GroupedFastMask177Multiple.cost r) r.val
    (candidate21GroupedFastMask177MultipleStart r)
    candidate21GroupedFastMask177MultipleEdges candidate21GroupedFastMask177MultipleValues
private def candidate21GroupedFastMask177MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 3036 then candidate21GroupedFastMask177MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask177MultipleActivePart0Valid :
    candidate21GroupedFastMask177MultipleActivePart0.all
        candidate21GroupedFastMask177MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask177MultipleActivePart1Valid :
    candidate21GroupedFastMask177MultipleActivePart1.all
        candidate21GroupedFastMask177MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask177MultipleActivePart2Valid :
    candidate21GroupedFastMask177MultipleActivePart2.all
        candidate21GroupedFastMask177MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask177MultipleActivePart3Valid :
    candidate21GroupedFastMask177MultipleActivePart3.all
        candidate21GroupedFastMask177MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask177MultipleActivePart4Valid :
    candidate21GroupedFastMask177MultipleActivePart4.all
        candidate21GroupedFastMask177MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask177MultipleActivePart5Valid :
    candidate21GroupedFastMask177MultipleActivePart5.all
        candidate21GroupedFastMask177MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask177MultipleActiveValid :
    candidate21GroupedFastMask177MultipleActive.all
        candidate21GroupedFastMask177MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask177MultipleActive, List.all_append,
    candidate21GroupedFastMask177MultipleActivePart0Valid,
    candidate21GroupedFastMask177MultipleActivePart1Valid,
    candidate21GroupedFastMask177MultipleActivePart2Valid,
    candidate21GroupedFastMask177MultipleActivePart3Valid,
    candidate21GroupedFastMask177MultipleActivePart4Valid,
    candidate21GroupedFastMask177MultipleActivePart5Valid, Bool.true_and]
private theorem candidate21GroupedFastMask177MultipleRanges (r : Fin 3036)
    (hg : candidate21GroupedFastMask177Multiple.guard r = true) :
    BitPlane.rangeCheck 23 3036 (candidate21GroupedFastMask177Multiple.cost r) r.val
        (candidate21GroupedFastMask177MultipleStart r)
        candidate21GroupedFastMask177MultipleEdges
        candidate21GroupedFastMask177MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask177MultipleShiftCost
      candidate21GroupedFastMask177MultipleMasks
      candidate21GroupedFastMask177MultipleCover
      candidate21GroupedFastMask177MultipleActive
      candidate21GroupedFastMask177MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask177MultipleR _
      candidate21GroupedFastMask177MultipleActiveValid r
      ((detFortySixShiftWord11FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask177Multiple.cost v = 0 ∨
      candidate21GroupedFastMask177Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask177MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask177_universal :
    Universal candidate21GroupedFastMask177Matrix.toQuadraticForm' := by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  have hn4 : n % 4 ≠ 0 := by
    have hd := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    exact fun h ↦ hd (by simpa using Nat.dvd_of_mod_eq_zero h)
  by_cases p : n % 23 = 0
  · let k := n / 23
    have heq : 23*k = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero p)
    have hk : 0 < k := by omega
    have hk4 : k % 4 ≠ 0 := by omega
    have hk23 : k % 23 ≠ 0 := by
      have hd := Nat.squarefree_iff_prime_squarefree.mp hs 23 (by decide)
      intro hz; apply hd
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hz
      exact ⟨j, by rw [← heq, hj]; ring⟩
    have hRep := candidate21GroupedFastMask177Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask177Coeffs (by decide +kernel)
        candidate21GroupedFastMask177MultiplePoints candidate21GroupedFastMask177MultipleValues
        candidate21GroupedFastMask177MultipleEdges candidate21GroupedFastMask177MultipleStep
        candidate21GroupedFastMask177MultipleStart candidate21GroupedFastMask177MultipleNumbers
        candidate21GroupedFastMask177MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask177MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 3036) % 4 ≠ 0 ∧ (k % 3036) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 3036),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 3036)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask177Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask177Coeffs (by decide +kernel)
        candidate21GroupedFastMask177UnitPoints candidate21GroupedFastMask177UnitValues
        candidate21GroupedFastMask177UnitEdges candidate21GroupedFastMask177UnitStep
        candidate21GroupedFastMask177UnitStart candidate21GroupedFastMask177UnitNumbers
        candidate21GroupedFastMask177UnitSteps (by decide +kernel)
        candidate21GroupedFastMask177UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 132) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 132)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask177_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 177).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 177) (B :=
      candidate21GroupedFastMask177Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask177_universal

/-- The integral matrix for the candidate 21 grouped fast mask 186 computation. -/
def candidate21GroupedFastMask186Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -2], ![0, 2, -3, -9], ![0, 0, 5, 2], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 186 embedding. -/
def candidate21GroupedFastMask186Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 50], ![0, 1, 1, 72], ![0, 0, 1, 27], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask186Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask186Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 4186)
        candidate21GroupedFastMask186Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 186 local. -/
abbrev candidate21GroupedFastMask186Local :=
  detFortySixShiftWord11

/-- The packed integer data used for candidate 21 grouped fast mask 186 unit guard. -/
def candidate21GroupedFastMask186UnitGuard (r : Fin 132) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 186 unit masks. -/
def candidate21GroupedFastMask186UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeeeeaeee6ee6ee6eaeea6eaeee⟩, ⟨1, 0x4800000004000800800804004804000⟩]
private def candidate21GroupedFastMask186UnitShiftCost (w : ℕ) :=
  4186 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 186 unit. -/
def candidate21GroupedFastMask186UnitRows (r : Fin 132) :=
  ShiftMaskRow.select candidate21GroupedFastMask186UnitMasks r.val
private theorem candidate21GroupedFastMask186UnitCover :
    detFortySixShiftWord11FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask186UnitMasks =
      detFortySixShiftWord11FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask186UnitGood (r : Fin 132)
    (hr : candidate21GroupedFastMask186UnitGuard r = true) :
    candidate21GroupedFastMask186Local.localGood
        ((r.val : ℤ) - (4186 : ℤ) * (candidate21GroupedFastMask186UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 132) (by decide) detFortySixShiftWord11.localGood
      (detFortySixShiftWord11.localGood_mod (P := 132) (by decide) (by decide))
      detFortySixShiftWord11FastUnitValues candidate21GroupedFastMask186UnitShiftCost
      candidate21GroupedFastMask186UnitMasks candidate21GroupedFastMask186UnitCover
      (by decide +kernel) r ((detFortySixShiftWord11FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask186UnitShiftCost,
    candidate21GroupedFastMask186UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 186 unit. -/
def candidate21GroupedFastMask186Unit :
    NaturalShiftCase candidate21GroupedFastMask186Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 4186 132
    where
  period_pos := by decide
  change := candidate21GroupedFastMask186Embedding
  change_checked := candidate21GroupedFastMask186Embedding_checked
  rows := candidate21GroupedFastMask186UnitRows
  guard := candidate21GroupedFastMask186UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask186Local.localGood
  good_mod :=
    candidate21GroupedFastMask186Local.localGood_mod (P := 132) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask186Local.represents_unit_of_multiple_shift (c := 4186)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask186UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 186 multiple guard. -/
def candidate21GroupedFastMask186MultipleGuard (r : Fin 3036) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 186 multiple masks. -/
def candidate21GroupedFastMask186MultipleMasks : List ShiftMaskRow :=
  [⟨0,
      freelyPackedNat%[0xa66ac04cc68288ae00204e0a64ac04cc28288ae04224a0a26a804c,
        0xc48288ae04024e0a66ac04c868288ae04200e0a66ac00cc682888e04224a0a26,
        0x8c048c48288ac04224e0a46ac04c868288ae00204e0a64ac04cc68088aa04224,
        0xa08668804cc68288ae04224c0a62ac04c868288ae04224e0a66ac04cc68288aa,
        0x04224e08268c04cc48288ae04024e0a62ac04cc68288ae04200e0a66ac04cc28,
        0x288aa04224a0866ac048c68288ac04224e0a62ac04c868288ae00224e0a64ac0,
        0x0cc282888e04224e0a668804cc68288ae04224e0a46ac04cc68288ae04224e0a,
        0x66ac00cc280888a04224e0826ac04cc48288ae04224c0a42ac04cc68288ae042,
        0x04e0a66ac00cc680888e04224a0a66ac04cc68288ae04024c0a46ac04c868288,
        0xae04220e0a66ac04cc28088ae04224e0a668c048c68288ac04024c0a66ac04cc,
        0x68288ae00220e0a64ac00cc682888a04224e0866a8048c68288ac04024e0a42a,
        0xc04cc68288ae00220e0a64ac04cc68088ae04224e0a26a8048c48288ac04224c]⟩,
    ⟨1,
      freelyPackedNat%[0x8088000022020264040448080880000224202640404c04808804002,
        0x20202640404c8080880000220202640404cc080800004220202660404c048088,
        0x2000220202642404c8080080000220202640404c8000880000220202640404c8,
        0x482882400220202640404c828008000022020264040448080880000220202640,
        0x404c0082882000220202640404c8080080000220202640404cc0808800002242,
        0x02640404c8482880000220202642404c8080880000220202640404c808080000,
        0x4224202660404c8080882400220202640404c8080080000220202640404c8000,
        0x800004224202660404c0082880000220202640404c8280880000220202640404,
        0x48000800004220202660404c8480880000220202640404c82808800002202026,
        0x404044c000880000224202640404c8080882000220202642404c828008000022,
        0x02026404044c080800004220202660404c8082880400220202642404c8080880,
        0x000220202640404cc000880000220202640404c0080880400220202642404c82]⟩,
    ⟨2,
      freelyPackedNat%[0x400040880080400002e0020440240a80080400002a0020440040a80,
        0x080400002a0020440000880480400002a0000440840a80080400002a00200400,
        0x40a80080000002a0020400040a80480400002c0020440240a80080600002a002,
        0x0440040a80080000000a0020440040880480400002a0020440040a8008040000,
        0x2a0020440040a80080000000a0020440000a80080400002a0020440040a80080,
        0x400002a0020440040a80080400000a0020400040a80480400002e0000440a40a,
        0x80080400002a0020040040a80080000002a00204400408800804000028000044,
        0x0840a80080600002a0020040040a80080400000a0020440040a8008040000280,
        0x000440840a80080600002a0020040040a80080400002a0020440000a80480400,
        0x00280020440040a80080600002a0020440040a80080000002a0020400000a800,
        0x80400002e0000440a40a80080400002a0020040040a80080400000a002040000,
        0x0880080400002c0020440240a80080600002a0020440040a80080400002a0020]⟩,
    ⟨3,
      freelyPackedNat%[0x4000000000000000000a0000000000000000000000080004000000,
        0x0000000000200000000000000000000000200000000000000000000000804040,
        0x0000000000000000000048000000000000000202000000000000000000000000,
        0x0000000000000000002000000084000000000000000080000000000000000000,
        0x0000800040000000000000020200000840000000000000000200000000000000,
        0x0000000000000000000000000000200000040400000000000000000000000000,
        0x0000000000000000400000000000000000000000080000000000000002000000,
        0x0000000000000000000804040000000000000020000000040000000000000020,
        0xa000000000000000000000000040000000000000000002000000000000000000,
        0x0002080000000000000000000000000000000000000000000020000480000000,
        0x0000000000800000000000000000000000004000000000000000020200004040,
        0x0000000000000200000000000000000000000008000400000000000000000000]⟩,
    ⟨4,
      freelyPackedNat%[0x2000004200008000000800020000040000084000008000200000420,
        0x0208400000800020000042000080000008000200000420000840000080002000,
        0x000200208400000800000000042000084000008000a000004200008400400800,
        0x0200000420000840000080002000004200008000000800020000040000084004,
        0x0080002000004200208400000800020000042000084000008000200000420000,
        0x8400400800020000002000084000008000200000420000840000080002000004,
        0x20000840000080002000004200008400000800000000042000080000008000a0,
        0x0000420000840040080002000004200208400000800000000042000084000008,
        0x000a000004000008400000800020000042000084000008000000000420000840,
        0x00008000a0000040000084000008000200000020000840000080002000004200,
        0x0084000008000200000400000840040080002000000200008400000800000000,
        0x042000080000008000a000004200008400000800020000002002084000008000]⟩,
    ⟨5,
      freelyPackedNat%[0x4000000000000000020000000000000000000000000000,
        0x0040400000000000000202000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000004000000000000000000000000000000,
        0x0000000000000000040400000000000000000000000000000000000200000000,
        0x0000000000000000000000000000000000000002020000000000000000002000,
        0x0000000000000000000000000000000000000000000020200000000000000000,
        0x0200000000000000000000000000000000000000000000000202040000000000,
        0x0000000000000000000000000000000000000404000000000000000000400000,
        0x0000000000020000000000000000000000000000004040000000000000020204,
        0x0000000000000000000000000000000000000000000000040400000000000000]⟩,
    ⟨6,
      freelyPackedNat%[
        0x400000000000000002000000000000000000000000,
        0x0000000000000000000000000004000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000400000000000000002000000000,
        2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000400000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000200000000000000000000000000000000000000000000000000000,
        0x0000000000000002000000000000000000000000000000000000000000000000,
        0x0000000000000000000020000000000000000000000000000000000000000000,
        0x0000000040000000000000000000000000000000000000000000000000000000
  ]⟩,
    ⟨7,
      freelyPackedNat%[
        0x2000000000000000000000000000000000000000000000000,
        0x0000000000000000000020000000000000000000000000000000000000000000,
        0x0000000040000000000000000000000000000000000000000000000000000000,
        0x0000000000000400000000000000002000000000000000000000000000000000,
        0x0000000000000000004000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000400000000000000002000000000000000000,
        2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000400000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0200000000000000000000000000000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask186MultipleShiftCost (w : ℕ) :=
  182 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 186 multiple. -/
def candidate21GroupedFastMask186MultipleRows (r : Fin 3036) :=
  ShiftMaskRow.select candidate21GroupedFastMask186MultipleMasks r.val
private theorem candidate21GroupedFastMask186MultipleCover :
    detFortySixShiftWord11FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask186MultipleMasks =
      detFortySixShiftWord11FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask186MultipleGood (r : Fin 3036)
    (hr : candidate21GroupedFastMask186MultipleGuard r = true) :
    candidate21GroupedFastMask186Local.quotientGood
        ((r.val : ℤ) -
          (182 : ℤ) * (candidate21GroupedFastMask186MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 3036) (by decide) detFortySixShiftWord11.quotientGood
      (detFortySixShiftWord11.quotientGood_mod (P := 3036) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord11FastMultipleValues
      candidate21GroupedFastMask186MultipleShiftCost
      candidate21GroupedFastMask186MultipleMasks
      candidate21GroupedFastMask186MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord11FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask186MultipleShiftCost,
    candidate21GroupedFastMask186MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 186 multiple. -/
def candidate21GroupedFastMask186Multiple :
    NaturalShiftCase candidate21GroupedFastMask186Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 182 3036
    where
  period_pos := by decide
  change := candidate21GroupedFastMask186Embedding
  change_checked := candidate21GroupedFastMask186Embedding_checked
  rows := candidate21GroupedFastMask186MultipleRows
  guard := candidate21GroupedFastMask186MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask186Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask186Local.quotientGood_mod (P := 3036) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask186Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask186MultipleGood

private def candidate21GroupedFastMask186Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -2, -3, -9, 2⟩

private def candidate21GroupedFastMask186UnitPoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x31093a09a233cb6a,
          0x263122642f6a3e7ee75cd897efb1bcdb27506e82b50803077babfdee00bdb440],
        freelyPackedNat%[0x3d45c6c1188d8fc7,
          0x55f4173347eb7abdf2507cf3201145b45307353f24d18aadfb702e90ccd5d04d],
        freelyPackedNat%[0x18d8130b7dbafc69,
          0x8f98cddb905e480df244418ab4ca8c4d9a999d0b22287c9448572ae279411f06],
        freelyPackedNat%[0x292650a7f55177d0,
          0x8a9bc3e84c06211eefc472663ffcb292acf15802b52908c65c8efcc8b727c3f2],
        freelyPackedNat%[0x27fba5fc57ee0724,
          0xbde41364fca1a1c0dcb306e8aa440a9829f518b4cd96a8f8f3e10574d36704b0],
        freelyPackedNat%[0x1b4dda00759dc800,
          0x9f616800adfc9c005c3fa1007fcb9500abcca640cf2f5700f3e20000d5e87800],
        28948022309329048855892746252171976963402566758140375625730239653836224462848],
      [4294967296, 4294967296]⟩,
    ⟨[freelyPackedNat%[0x80000000100000,
          0x500014000542000680000000000004504084006c085030204100010211000099],
        freelyPackedNat%[0x21882a01c4482410,
          0x501116005046810018210700004004142444206e094833018500000001251499],
        freelyPackedNat%[0x188280184502000,
          0x4010000080400000802002000040044420800028015003008100010000251088],
        freelyPackedNat%[0x2000220004002000,
          0x500014005440000690010400000000042400002808003000c400000200051488],
        freelyPackedNat%[0x280040102410,
          0x1001160080440100182006000000004020802000080830208100010010050000],
        freelyPackedNat%[0x2080000000400000,
          0x0010000051020000800000000000000004000000005000000400000000000000]],
      [freelyPackedNat%[0x676c5e62223cb6a,
          0x89cec99b2a283e78675cd897efb1b88b982b911142a7ccd83aabfcecee424b26],
        freelyPackedNat%[0x186390de3ba7518f,
          0x262ca9e428b970f9079e30acbf8e5ba31310df90b605004e125ff2f56898ea64],
        freelyPackedNat%[0x80651a03386092d,
          0x0964806d080974506356e0e952a7690202104100c6a5848e10248209ce82c320],
        freelyPackedNat%[0xe4244aa2883112a,
          0x2364c90a2a315658240c588495046080121902107203805038e7f838248a8804],
        freelyPackedNat%[0xa060550200292c0,
          0x8604a090209962a02008d810158f6a200319d980c220c8002205fe80c48aa340],
        freelyPackedNat%[0x143000000a200000,
          0x208a00000200000003c00000c03000009022000030800000081800002a100000]]⟩,
    ⟨[freelyPackedNat%[0x318d3b09dfdc75dd,
          0x76b736e67dd7d597bbaf3faa744e5765e7f66eaebf783337c5f4375690bdbdd9],
        freelyPackedNat%[0x10011a0804c81040,
          0x023400800052840130a10f024042040460c006028210002101f0061010181800],
        freelyPackedNat%[0x10908401000080,
          0x4400602020000040a00080000151011020000040000310001005400089210400],
        784637716923335095480139589973065469214053221423569174528, 1024],
      [freelyPackedNat%[0x800001000000000,
          0x0000000000000000000000000000000000000000000000000000000100000000],
        freelyPackedNat%[0x800001000010000,
          0x0040000080000000000000400800000000000000000000000000000100000000]]⟩,
    ⟨[],
      [freelyPackedNat%[0x800001000010000,
          0x0040000080000000000000400800000000000000000000000000000100000000]]⟩⟩
private def candidate21GroupedFastMask186UnitValues : BitPlane.Words :=
  [freelyPackedNat%[0x7fffffff,
      0x00000000ffffffffffffffffffffffff0000000000000000ffffffff00000000],
    freelyPackedNat%[0x3fffffffffffffff,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
    freelyPackedNat%[0x1555555555555555,
      0x5555555555555555aaaaaaaa5555555555555555aaaaaaaa5555555555555555],
    freelyPackedNat%[0x19999999e6666666,
      0x6666666666666666333333339999999966666666333333336666666699999999],
    freelyPackedNat%[0x21e1e1e187878787,
      0x8787878778787878c3c3c3c31e1e1e1e78787878c3c3c3c3878787871e1e1e1e],
    freelyPackedNat%[0x3e01fe01f807f807,
      0x07f807f87f807f80fc03fc03e01fe01f807f807f03fc03fc07f807f81fe01fe0],
    freelyPackedNat%[0x3ffe0001fff80007,
      0xf80007ff80007fff0003fffc001fffe0007fff8003fffc0007fff8001fffe000],
    freelyPackedNat%[0x2aaaaaab55555552,
      0x555552aa55552aaa5556aaaa554aaaaa552aaaaa56aaaaaa52aaaaaa4aaaaaaa],
    freelyPackedNat%[0x3333333266666664,
      0x666664cc66664ccc6664cccc666ccccc664ccccc64cccccc64cccccc6ccccccc],
    freelyPackedNat%[0x3c3c3c3c78787878,
      0x787878f0787870f07878f0f07870f0f07870f0f078f0f0f078f0f0f070f0f0f0],
    freelyPackedNat%[0x3fc03fc07f807f80,
      0x7f807f007f807f007f80ff007f80ff007f80ff007f00ff007f00ff007f00ff00],
    freelyPackedNat%[0x3fffc0007fff8000,
      0x7fff80007fff80007fff00007fff00007fff00007fff00007fff00007fff0000],
    57896044632138071048499363270101552670898295023844613168406440321120011812864]
private def candidate21GroupedFastMask186UnitEdges : ℕ :=
  freelyPackedNat%[0x1fffffffbfffffff,
    0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff]
private def candidate21GroupedFastMask186UnitStep : List Bool :=
  [false, false, true, false, false, false, false, true]

private def candidate21GroupedFastMask186UnitStartPacked : Array ℕ :=
  #[1766847071360402558868121669362795246056885916806562420655925654687055872,
    2261564242916331941866620800950941275445479020656577650326953482001840078848,
    89988530478503455430349877171105105741245138539267474893832192,
    7923204858771713062253693078853039061249089259499151465601133436077080576, 0]
private def candidate21GroupedFastMask186UnitStart (r : Fin 132) : ℕ :=
  ((candidate21GroupedFastMask186UnitStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask186UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask186Coeffs
            candidate21GroupedFastMask186UnitPoints).check
        ⟨candidate21GroupedFastMask186UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask186UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask186UnitValues
        candidate21GroupedFastMask186UnitEdges candidate21GroupedFastMask186UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask186UnitActive : List ℕ :=
  [14, 23, 26, 38, 47, 59, 71, 86, 119, 122]
private def candidate21GroupedFastMask186UnitActiveMask : ℕ :=
  0x4800000004000800800804004804000
private def candidate21GroupedFastMask186UnitR (r : Fin 132) :=
  BitPlane.rangeCheck 1 132 (candidate21GroupedFastMask186Unit.cost r) r.val
    (candidate21GroupedFastMask186UnitStart r) candidate21GroupedFastMask186UnitEdges
    candidate21GroupedFastMask186UnitValues
private theorem candidate21GroupedFastMask186UnitRanges (r : Fin 132)
    (hg : candidate21GroupedFastMask186Unit.guard r = true) :
    BitPlane.rangeCheck 1 132 (candidate21GroupedFastMask186Unit.cost r) r.val
        (candidate21GroupedFastMask186UnitStart r) candidate21GroupedFastMask186UnitEdges
        candidate21GroupedFastMask186UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask186UnitShiftCost
      candidate21GroupedFastMask186UnitMasks candidate21GroupedFastMask186UnitCover
      candidate21GroupedFastMask186UnitActive candidate21GroupedFastMask186UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask186UnitR _
      (by decide +kernel) r ((detFortySixShiftWord11FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask186Unit.cost v = 0 ∨
      candidate21GroupedFastMask186Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask186UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask186MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x9bc79773ce17d5eb86a33b78deabfadecbc5d71956d12,
          0x58ccf7b75a3f9ac45e84c0afcff7519ec0f97948285258eb5d77d24c0d282a5c],
        freelyPackedNat%[0xaffb3bd3cadcd5249c50a56a27777754c136d67a57ca3,
          0xadc2132d0f09bdb037157955fb7fc5b228664b8ff0cb5df05c844a844ac1bcb8],
        freelyPackedNat%[0xc6b92fee9ff7d2afe621cbf7d8b8b116095eccc9dd92d,
          0x090946c9567ab8dca2173a9cf2a1834d2101a2ebb28d9e75763a3817e3cd30f8],
        freelyPackedNat%[0x995dc097112906473f4f80df2b21b5c029f06b7003162,
          0xb514c012827402802f206a17a8a1995e44be7aaf790bd8ba8f37b2a804fc8804],
        freelyPackedNat%[0x2d4a641a7482465b1abcc28142e973d4d683c1ab1f56b,
          0xf43c6108017b537fdfc400952ee1d31f4a06240f140b43c6b1e0080027dfff00],
        freelyPackedNat%[0x93bb6eaaeff8b1a07584143c22e7575ef73fb75cc8390,
          0x44550a06cd3dbf5fb099cb6b711e204480280081301a4bdfffdfb677c8000000],
        freelyPackedNat%[0xb5fe7facf779f7eb0a7942e6bd0a40000003014208304,
          0x846413058b7d7bdfbdff6f7eddbef93b66c5df34d3f420000000000000000000],
        freelyPackedNat%[0x17bff73efb39b3fbab773f7e9de53ffeffb8763557cea,
          0x718aa4e030808000420000800000040000000009080800000000000000000000],
        freelyPackedNat%[0xc800188000c00000c1884008000000000084880800001,
          0x0001000a00000000002000000040020001080000101000000000000002000000]],
      [freelyPackedNat%[0x80000000000000000010000000000000,
          0x0200000000000000000000000000000010000000000000000000000010000003],
        21267647932558653966460912964753948675]⟩,
    ⟨[freelyPackedNat%[0x208110201804e00120000200208711050904200908800,
          0x020851210201000001208004010000001c410003002200004011c08100000830],
        freelyPackedNat%[0x208900201c00403028000200211711042108200a28480,
          0x400040000140202083002104040000480c4a0005428000000000459101140920],
        freelyPackedNat%[0x9000003404400109400200018619002800080f08c00,
          0x0020312002502000010235040410044014424001420002000014c50000440028],
        freelyPackedNat%[0x130028140080110940400031900006280c280800800,
          0x422001210001201001029584040000001c490006022000004035c19101000000],
        freelyPackedNat%[0x11900209800e03008400000208610020104282928880,
          0x400910200001002000020504000000491c434002041202004020458100100000],
        freelyPackedNat%[0x41300209c04201020404000308308022008082720800,
          0x4211400101002000002204800000004018020002041000000000000000000000],
        freelyPackedNat%[0x48108000800001021000000200608000804080228400,
          0x02305101024000200300b0000400000000000000001000000000000000000000],
        freelyPackedNat%[0x404400000000000001000010000000000000,
          0x0020000000000000022000800000000000000001000000000000000000000000],
        freelyPackedNat%[0x200000000000000000000000000000000000000000000,
          0x0000000000000000000000000000040000000000000000000000000000000000]],
      [freelyPackedNat%[0x8a44479342c21a8444aa9536c42040f89431d710c7000,
          0x1cc284d6a82a90ce3c90406388e3f186c1249118884ccdeb15c83a465e2a3446],
        freelyPackedNat%[0x8042396438a0b0a54352044804024681201d7d046079,
          0xb904005294a8140514d14a5b0821190062103748084120531842224cf0296047],
        freelyPackedNat%[0x9a64004240731646160ba8e0806846a810b0829015161,
          0x1402044ca4868cca74c000388201f13401848b48a149c1f414ca204ad403a045],
        freelyPackedNat%[0x8264c51201d00dc89426b9dd482000400430d1808710e,
          0x01808a52340ad4072844480a0263339262243500380d21f00bca122678211642],
        freelyPackedNat%[0x1000a44103ab1708149fa951c600e2800690438091014,
          0xa8c20052242e1a4b6ccc4208c0299a2402203b88800055342e08004874224080],
        freelyPackedNat%[0x8844014702100a4e00b33d0e84204230d0e3c44096259,
          0x09828c82400489004c4d007088c1482420a0a09028019c090000080042000000],
        freelyPackedNat%[0x102403060081000000863d10004064a8004301c080315,
          0x8c440a1ccc024480001000012200008081100040000000000000000000000000],
        freelyPackedNat%[0xa40805100820c04d4008085420880000040008000004,
          0x0000000080008000401000000000000000000048080800000000000040000000],
        freelyPackedNat%[0x100000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x800000602002000040000000420801020400008481,
          0xc0400013000004000300200004000008000c020e000000200100000903100000],
        29061100521501199953655393624877941386183037466795703386976379673167884451840,
        freelyPackedNat%[0x2000000000000000020000000400000000,
          0xc0400002004000000300000000000000000c000e000080200000000101000800],
        freelyPackedNat%[0x400000000000420000000000000000000401,
          0x0000001100000400000020000001000000000200000080200100000902000000],
        freelyPackedNat%[0x402000000000420000020000000400000001,
          0x80000003000000000300000000000000000c000c000000000000000003000000],
        28948022309329048855892746252194812926400791524507073585375587924160406355968],
      [freelyPackedNat%[0x8020a41400a0050a102931d508404228060094d001332,
          0x308688c01402904730084a7aa2c280242010b9c0000018541a0200246c016245],
        freelyPackedNat%[0x56a3e67fb134d59c2e738bc23fc2db3bef1a2667d186e,
          0x1637eb486eb6e3fffc4695c6727cf9a6dfb2e9b1af8f279eeededaf2f44bf7ab],
        freelyPackedNat%[0x14001000809080100001000403100440001010024000,
          0x0800140c01090000001100110900425120410000006040410021200000a00010],
        freelyPackedNat%[0x4000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0xa800188000400000c188400c0000000000c4188000000,
          0x0000000000000000002000000000040000000000101000000000000000000000],
        freelyPackedNat%[0x88000000000c0800000000000000000800000000,
          0x0000000000000000002000000000000000000000001000000000000000000000],
        freelyPackedNat%[0x80000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0x57f7e77ff93dffdf3e77bbd3fffbdfffff3b277ff7b7e,
          0x3fbfffecfffffbfffcdfdffffbfefbf7fff3fdf1efef7fdffefffff6fceff7ff]]⟩⟩
private def candidate21GroupedFastMask186MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0xcedd9f3b6b0edd9b0df37370cdb356ddab0fdf3f669df,
      0x9bfdd5bf1bebf5f49cc3f52f9beb5fc7d2733f6c5fc37aebfd53d7549cfcabd7],
    freelyPackedNat%[0xfd7afedebef7a76ef7ededef7aedebaf5ef6feedd9fb7,
      0xf677af5ff636cf5f773ebeda767db73d7ddcebffbd3ed736ebfeaaeb77dbfeab],
    freelyPackedNat%[0x65ec0a7d085f415da0a7d445f42bb0be825b75a857ec5,
      0x551f41756a81433db1e982863138f2eb093867a4f4e9c161a8ce67dab1b66999],
    freelyPackedNat%[0xba084e6ff182017fdf180467dfd020b7ed85442c5cf6e,
      0x68d00976bde49519d18b9bef6b4f2b50918121c6c4b355fb9a95c96d2e8d4c50],
    freelyPackedNat%[0xceddd14492f12b3b0df373373248a99dbb0e5b31322b1,
      0xa65a2b2419a2f1a7864ac4e4f681ec3507a0cb89269d1dc6917d42fc57a4bd53],
    freelyPackedNat%[0x3d72a29a2ce68431e9d21639b75ebdef4e1762efc0907,
      0xd2e58c2b0b0a396910f248cdb513b8dca5e36701ba5fb9b5c59f0f726f113f1e],
    freelyPackedNat%[0x587f488fc4a5f83e515ba83be85f61f80fbcc889fd003,
      0x7f990fc9492c6252596b6d7706a5327eb73a0a5534763f59592994593657a67a],
    freelyPackedNat%[0x35e4a582ca7d4eb2d8f591a9ab71b2b96d62e58a5c5af,
      0x68cf4178de3f1d8ca32061c72765b9e77ac9b2af500c319191c9e6627a66379c],
    freelyPackedNat%[0x95f7b7ed334000129977bbf2748420b16fbbb7f3a9ad4,
      0x40d001719faf5feebe4f8e79d839c28845020347989421e1e1f1f87c3f87c7e0],
    freelyPackedNat%[0xd946d9c9a3766cdbec6aa2ccb966c5224933d9c331ce7,
      0x8cdc6dbe13cf61f0bfb3f07e1fc1fb0f87fc3c07ff07c1fe01fe007fc007f800],
    freelyPackedNat%[0xee78fe0e3c878f1c0f834300c187063c713c01fc3e0f8,
      0x0f2071c01c0f7e00bffc007fe001fbf007ffc007fff801fffe00007ffff80000],
    freelyPackedNat%[0xf07f000fc007f01ff003fc00fe07f83f813ffe003ff00,
      0x0fff81ffe00f7fff4000007ffffe040007fffff8000001ffffffff8000000000],
    freelyPackedNat%[0xa87ff7700047ffe0408bbffb0007ffc0017b7777c0005,
      0x0fdefe0a800fffffbdefff000040020006f7ffb6f7f7fe000000000042000000],
    freelyPackedNat%[0x7fe77fff7800008103bff3fff8000001bb6777fffff,
      0xf0210000000f7fffbdcfff7ffffffbfff9080049181800000000000000000000],
    freelyPackedNat%[0x7fe77fff7ffffffffc400c00000000013b6777fffff,
      0xfffffffffff08000423000800000040000000000000000000000000000000000],
    freelyPackedNat%[0x7fe77fff7ffffffffffffffffffffffec4988800000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x5780100000c0000040884004000000000044888800005,
      0x0021000a80008000421000800040020001080049080800000000000042000000],
    freelyPackedNat%[0xa80018800080000081000008000000000080100000000,
      0x0000000000000000002000000000040000000000101000000000000000000000]]
private def candidate21GroupedFastMask186MultipleEdges : ℕ :=
  freelyPackedNat%[0x54000c400060000060c420060000000000624c4400002,
    0x80108005400040002118004000200300008400248c0c00000000000021000000]
private def candidate21GroupedFastMask186MultipleStep : List Bool :=
  [false, false, true, false, false, false, true, true, false, false, false, false, true,
    false, false, false, true]

private def candidate21GroupedFastMask186MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x30000,
      0x0000001600000281200040000e000301400000200c0000010000200000000000],
    freelyPackedNat%[0xd800340,
      0x0000602e00000002c000a8002800000002600090440000000401e00000381a00],
    566469782115143881043136770708392357722285281933174190660101890209140193280,
    freelyPackedNat%[0xd4680,
      0x0000cc0000000000000000c86200180005e00170b40000160ac0000150005200],
    freelyPackedNat%[0x21908820,
      0x0200007e00000007c00000007a001e00000000000076001d0e47000000dc6c00],
    freelyPackedNat%[0x980,
      0x0000000000259289200001200000238000000230008a00001100000000000000],
    freelyPackedNat%[0x148000,
      0x000000000000000000000000000000000a2002813c9c00268000000000000000],
    1331241295163057499939045996274619875253735192469173521168077351235435626496,
    5607668906767333077894031028824628657173362984566909629287760291168256,
    freelyPackedNat%[0x381bc000,
      0x0001b8000000000000000000000000000000000000da0036000d60035000d200],
    freelyPackedNat%[0x1e8000,
      0x00000000003c9dcec003a800e800001c80000000000000388000000000000000],
    freelyPackedNat%[0x3f800000,
      0x000000000000000fc00000000000001f4f800001ec0000000000000000000000],
    1897731782498973610203670757594232911256813985951911546598892532833785544704,
    freelyPackedNat%[0x48801200,
      0x00023c0000000000000472351800458011000000000000000000000438000000],
    freelyPackedNat%[0x4da69320,
      0x04c00000004b8000000000012a00000000000002512600002480000000000000],
    freelyPackedNat%[0x50000000,
      0x00000000004fa780000002740000000000000000000000000000000000013800],
    freelyPackedNat%[0x54000000,
      0x000000000000298000000000000052a914600510014200000000000000000000],
    freelyPackedNat%[0x1620,
      0x0580015e00570015a00000000000000015800000000000002ad5400002a40000],
    2586664102835554658510493341797097222670610755515815340136458056726120235008,
    freelyPackedNat%[0x304000,
      0x00000000000000000000030000000000000005faf578005d8017400002e00000],
    10784019598941478140469529579547971938558927300649023192229586345493504,
    42166054281355904830229988059090274615362656648053633018885046272,
    freelyPackedNat%[0x6b001aa0,
      0x000000000000000000000000000000350000000000000069b49a200680019c00],
    2477711402664427119896261802880130491183553052672,
    freelyPackedNat%[0x1b80,
      0x00000000000000000000000000000000000006d8000000003680000000000000],
    12185895893552089187192048447198202144591120550134313611164257378107392,
    145146544996306010742276183031808,
    freelyPackedNat%[0x3a4000,
      0x000001d000000000000000000000000000000000000000738000000003980000],
    94591215325975739100432469765672127140850419781489652083458048,
    freelyPackedNat%[0x3b4000,
      0x0000000000000000000000000000000000000000000000760000000000000000],
    6653283478306291019501449328322872130371887378206433697045576746717413376,
    freelyPackedNat%[0x7b801ec0,
      0x000001e80000000000079801e400000000000000000000000000000000000000],
    freelyPackedNat%[0x7d800000,
      0x0003e8000000000000000000000000000000000000000000001f2007c0000000],
    101638831299384012259377597555698748114043749538956594450006016,
    freelyPackedNat%[0x81800000,
      0x000000000000000000000000000000002020000000000000001fe00003f80000],
    3703311447775598407513979460672636322200931508711111909968240073078577561600,
    1549191735570800957819766824903065826468277747060224,
    3816389659921310151900727760394729236575838646002311839369750209553502830592,
    56152843018587746302319739377144591591633856735553200487447658496,
    23394412725815181854456153077721803522048,
    15151547619598165806814337902826468136524603087052237200735886372765696,
    850056120324071716027513542784111293198343296495124480,
    4127370380091372741277663868604208124358793093003667136626415621193328492544,
    882980829209838307061938228533869549155328205164530176,
    13092108855508283108157368962543078250381312,
    freelyPackedNat%[0x4c25e0,
      0x0000000000000000000000000000000000000000000000004b80000000025a00],
    13284623604593437613610144674136230975242240,
    freelyPackedNat%[0x2680,
      0x0000000000000000000000000000000000000998000000004c80000000000000],
    16715166933633396672693549353952171017655029541975154938284238435516416,
    197753493635603786633485700197888,
    freelyPackedNat%[0x4f0000,
      0x00000276000000000000000000000000000000000000009d0000000004e40000],
    248730156264697225266993155894603781738055834486887367573504,
    freelyPackedNat%[0x4fc000,
      0x00000000000000000000000000000000000000000000009f0000000000000000],
    8917056280053661066712430456064994154438090431942595256473859234872688640,
    3699426019493848011703077232813091393504079249408,
    freelyPackedNat%[0xa4000000,
      0x00051c0000000000000000000000005180000000000000000000000a28000000],
    132572388651370454248139074704552860116753338058279368301477888,
    freelyPackedNat%[0xa6000000,
      0x0000000000000000000000000000000029600000000000000000000000000000],
    4721015357087976706238755482925517142635224374238313829500164187357418881024,
    9303554075473679985464015160550003099087582970394203938584420876258639872,
    4791689239678978301829902822014795014924136328327495848279855507227686207488,
    freelyPackedNat%[0x2b20,
      0x0000000000ac5540000005500000000000000000000000000000000000000000],
    29519495330392248282114920518094789017600,
    71785136313137613589010530589064415779871852138277165700069982208,
    1053590684345328449899060893516006474859685284253532160,
    439468713946322417672536457216,
    1068556461111567036003769313852852301859159895741483008,
    15680211467717287578926366076594293070364672,
    freelyPackedNat%[0x2dc0,
      0x0000000000000000000000000000000000000000000000005b6d40000002d200],
    15985104468478005259655485558714743501357056,
    freelyPackedNat%[0x2ea0,
      0x0000000000000000000000000000000000000ba5c40000005c00000000000000],
    20219960000362979846000261315264723005227858316905429360827707784953856,
    151453910671409833469829927203392893600560539291509604929765376,
    freelyPackedNat%[0x5f4000,
      0x000002f800000000000000000000000000000000000000bd8000000005e80000],
    78778830413360603982175622773878113592119848454680109115462647808,
    freelyPackedNat%[0x604000,
      0x0000000000000000000000000000000000000000000000c00000000000000000],
    10711510330219258652895190428935894058517468795671318885056863594814111744,
    4453012801242594828902792768970085007012090871808,
    freelyPackedNat%[0xc6624000,
      0x0006200000000000000000000000000000000000000000000000000c38000000],
    160693804425903583328865184753565231678149387954162273913667584,
    freelyPackedNat%[0xc9000000,
      0x0000000000000000000000000000000032200000000000000000000000000000],
    5710449713363900052221176615671373495835231326834204584600654858955903729664,
    2373478659025453631330070779697309379153661142237184,
    5781123595954873526396549427089365852779780362352254700874213923930947715072,
    84743484702044508033666135582489405049736551784281598691823845376,
    167925025625064483794170581873951782666355419426825680940171264,
    86388989259363317213135882084260901511593632945777685077707194368,
    22808114880409442529399853836711254744059291738792741932203483737358336,
    526124516696301535005893459968,
    1278077335839325278357449571471058635557034385102558208,
    18685585332363102744037640586050912852639744, 220160, 0, 7782220156096217088, 222208]
private def candidate21GroupedFastMask186MultipleStart (r : Fin 3036) : ℕ :=
  ((candidate21GroupedFastMask186MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask186MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask186Coeffs
            candidate21GroupedFastMask186MultiplePoints).check
        ⟨candidate21GroupedFastMask186MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask186MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask186MultipleValues
        candidate21GroupedFastMask186MultipleEdges
        candidate21GroupedFastMask186MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask186MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 49, 51,
    53, 57, 58, 61, 63, 65, 66, 67, 70, 74, 79, 82, 83, 86, 89, 90, 91, 97, 99, 102, 103,
    106, 107, 109, 111, 113, 114, 122, 125, 126, 129, 130, 133, 134, 135, 137, 143, 145,
    149, 153, 155, 157]
private def candidate21GroupedFastMask186MultipleActivePart1 : List ℕ :=
  [158, 159, 166, 169, 171, 175, 178, 181, 182, 183, 189, 199, 201, 202, 203, 205, 222,
    226, 227, 235, 245, 247, 249, 250, 251, 258, 262, 265, 270, 273, 274, 281, 289, 291,
    293, 295, 297, 314, 318, 319, 327, 334, 337, 339, 341, 342, 343, 350, 362, 365, 366,
    373, 383, 385, 387, 389, 394, 406, 410, 411, 419, 429, 431, 433]
private def candidate21GroupedFastMask186MultipleActivePart2 : List ℕ :=
  [434, 435, 442, 445, 447, 454, 457, 458, 465, 471, 475, 477, 478, 479, 481, 498, 502,
    503, 511, 521, 523, 525, 526, 527, 534, 543, 546, 549, 550, 557, 565, 567, 569, 571,
    573, 590, 594, 595, 603, 610, 613, 615, 617, 618, 619, 626, 638, 641, 642, 649, 659,
    661, 663, 665, 682, 685, 686, 687, 695, 705, 707, 709, 710, 711]
private def candidate21GroupedFastMask186MultipleActivePart3 : List ℕ :=
  [718, 733, 735, 747, 751, 753, 774, 779, 797, 802, 810, 817, 825, 841, 843, 866, 871,
    889, 894, 917, 918, 935, 958, 963, 981, 986, 1009, 1011, 1017, 1021, 1023, 1027, 1029,
    1050, 1055, 1073, 1078, 1090, 1093, 1101, 1119, 1125, 1142, 1147, 1153, 1165, 1170,
    1186, 1193, 1194, 1203, 1211, 1222, 1234, 1239, 1257, 1262, 1285, 1287, 1293, 1303,
    1305, 1326, 1331]
private def candidate21GroupedFastMask186MultipleActivePart4 : List ℕ :=
  [1349, 1353, 1354, 1369, 1371, 1377, 1395, 1418, 1422, 1423, 1441, 1446, 1469, 1470,
    1487, 1510, 1515, 1533, 1538, 1561, 1569, 1579, 1602, 1607, 1625, 1630, 1653, 1671,
    1694, 1699, 1714, 1717, 1722, 1745, 1763, 1774, 1786, 1791, 1809, 1814, 1837, 1855,
    1878, 1883, 1901, 1906, 1914, 1929, 1947, 1970, 1974, 1975, 1981, 1993, 1998, 2021,
    2039, 2050, 2062, 2067, 2085, 2090, 2113, 2131]
private def candidate21GroupedFastMask186MultipleActivePart5 : List ℕ :=
  [2154, 2159, 2177, 2181, 2182, 2205, 2223, 2246, 2250, 2251, 2269, 2274, 2297, 2315,
    2326, 2338, 2343, 2361, 2366, 2389, 2391, 2407, 2430, 2435, 2453, 2458, 2473, 2481,
    2499, 2522, 2526, 2527, 2533, 2542, 2545, 2550, 2573, 2591, 2614, 2619, 2637, 2642,
    2665, 2673, 2683, 2706, 2711, 2729, 2733, 2734, 2742, 2757, 2775, 2798, 2803, 2809,
    2821, 2826, 2849, 2867, 2890, 2895, 2913, 2982]
private def candidate21GroupedFastMask186MultipleActivePart6 : List ℕ :=
  [3009]
private def candidate21GroupedFastMask186MultipleActive : List ℕ :=
  candidate21GroupedFastMask186MultipleActivePart0 ++
              candidate21GroupedFastMask186MultipleActivePart1 ++
            candidate21GroupedFastMask186MultipleActivePart2 ++
          candidate21GroupedFastMask186MultipleActivePart3 ++
        candidate21GroupedFastMask186MultipleActivePart4 ++
      candidate21GroupedFastMask186MultipleActivePart5 ++
    candidate21GroupedFastMask186MultipleActivePart6
private def candidate21GroupedFastMask186MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x2000000400000000000000002000084000008000200000420,
    0x0208400000800020004062000084000008020200000420000840000080002000,
    0x00424020c400000800020200042000084000008000a000004200008400400800,
    0x0200000420000c40000080002000006200008400000800020000042000084004,
    0x008000200000420020c400000800020004042000084000008000200000420000,
    0x8400400800020000042400084000008000200000420000840000080202000004,
    0x2000084000008000600000420000c400000800020a00062000084000028020a0,
    0x0000420000840040080806040004200208400020800020240042000084000028,
    0xa20a00000420000840000080006000004200008400000a000202040420000840,
    0x00028800a00040ea0080e40002a8020640040ea4080c40002aa020648040ea00,
    0x80c40002e8820640a40ea0080c40042a8020640040ea4080c40002aa02064244,
    0x0ea0080c40002e8020e48a40ea2282e66406acca0e4c844ea62a2c66426acca2]
private def candidate21GroupedFastMask186MultipleR (r : Fin 3036) :=
  BitPlane.rangeCheck 23 3036 (candidate21GroupedFastMask186Multiple.cost r) r.val
    (candidate21GroupedFastMask186MultipleStart r)
    candidate21GroupedFastMask186MultipleEdges candidate21GroupedFastMask186MultipleValues
private def candidate21GroupedFastMask186MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 3036 then candidate21GroupedFastMask186MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask186MultipleActivePart0Valid :
    candidate21GroupedFastMask186MultipleActivePart0.all
        candidate21GroupedFastMask186MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask186MultipleActivePart1Valid :
    candidate21GroupedFastMask186MultipleActivePart1.all
        candidate21GroupedFastMask186MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask186MultipleActivePart2Valid :
    candidate21GroupedFastMask186MultipleActivePart2.all
        candidate21GroupedFastMask186MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask186MultipleActivePart3Valid :
    candidate21GroupedFastMask186MultipleActivePart3.all
        candidate21GroupedFastMask186MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask186MultipleActivePart4Valid :
    candidate21GroupedFastMask186MultipleActivePart4.all
        candidate21GroupedFastMask186MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask186MultipleActivePart5Valid :
    candidate21GroupedFastMask186MultipleActivePart5.all
        candidate21GroupedFastMask186MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask186MultipleActivePart6Valid :
    candidate21GroupedFastMask186MultipleActivePart6.all
        candidate21GroupedFastMask186MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask186MultipleActiveValid :
    candidate21GroupedFastMask186MultipleActive.all
        candidate21GroupedFastMask186MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask186MultipleActive, List.all_append,
    candidate21GroupedFastMask186MultipleActivePart0Valid,
    candidate21GroupedFastMask186MultipleActivePart1Valid,
    candidate21GroupedFastMask186MultipleActivePart2Valid,
    candidate21GroupedFastMask186MultipleActivePart3Valid,
    candidate21GroupedFastMask186MultipleActivePart4Valid,
    candidate21GroupedFastMask186MultipleActivePart5Valid,
    candidate21GroupedFastMask186MultipleActivePart6Valid, Bool.true_and]
private theorem candidate21GroupedFastMask186MultipleRanges (r : Fin 3036)
    (hg : candidate21GroupedFastMask186Multiple.guard r = true) :
    BitPlane.rangeCheck 23 3036 (candidate21GroupedFastMask186Multiple.cost r) r.val
        (candidate21GroupedFastMask186MultipleStart r)
        candidate21GroupedFastMask186MultipleEdges
        candidate21GroupedFastMask186MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask186MultipleShiftCost
      candidate21GroupedFastMask186MultipleMasks
      candidate21GroupedFastMask186MultipleCover
      candidate21GroupedFastMask186MultipleActive
      candidate21GroupedFastMask186MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask186MultipleR _
      candidate21GroupedFastMask186MultipleActiveValid r
      ((detFortySixShiftWord11FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask186Multiple.cost v = 0 ∨
      candidate21GroupedFastMask186Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask186MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask186_universal :
    Universal candidate21GroupedFastMask186Matrix.toQuadraticForm' := by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  have hn4 : n % 4 ≠ 0 := by
    have hd := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    exact fun h ↦ hd (by simpa using Nat.dvd_of_mod_eq_zero h)
  by_cases p : n % 23 = 0
  · let k := n / 23
    have heq : 23*k = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero p)
    have hk : 0 < k := by omega
    have hk4 : k % 4 ≠ 0 := by omega
    have hk23 : k % 23 ≠ 0 := by
      have hd := Nat.squarefree_iff_prime_squarefree.mp hs 23 (by decide)
      intro hz; apply hd
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hz
      exact ⟨j, by rw [← heq, hj]; ring⟩
    have hRep := candidate21GroupedFastMask186Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask186Coeffs (by decide +kernel)
        candidate21GroupedFastMask186MultiplePoints candidate21GroupedFastMask186MultipleValues
        candidate21GroupedFastMask186MultipleEdges candidate21GroupedFastMask186MultipleStep
        candidate21GroupedFastMask186MultipleStart candidate21GroupedFastMask186MultipleNumbers
        candidate21GroupedFastMask186MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask186MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 3036) % 4 ≠ 0 ∧ (k % 3036) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 3036),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 3036)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask186Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask186Coeffs (by decide +kernel)
        candidate21GroupedFastMask186UnitPoints candidate21GroupedFastMask186UnitValues
        candidate21GroupedFastMask186UnitEdges candidate21GroupedFastMask186UnitStep
        candidate21GroupedFastMask186UnitStart candidate21GroupedFastMask186UnitNumbers
        candidate21GroupedFastMask186UnitSteps (by decide +kernel)
        candidate21GroupedFastMask186UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 132) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 132)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask186_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 186).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 186) (B :=
      candidate21GroupedFastMask186Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask186_universal

end Freely290

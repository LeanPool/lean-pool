/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Defs
public import LeanPool.Collatz.PackedOrbit

/-!
# Residue sieve for bounded Collatz descent

A residue certificate at modulus `2^level` covers every integer in its class above the
representative. Checking the representative separately lets the sieve use a single tree for the
whole range, including numbers smaller than the leaf modulus.
-/

@[expose] public section

namespace Collatz

/-- Test both the representative and the symbolic trajectory above it. -/
def certifiesClass (fuel level residue : Nat) : Bool :=
  cert level residue && (residue.blt 2 || kdesc residue fuel residue)

/-- The power of three and the constant term of an affine accelerated orbit state. -/
def orbitPrefix (length residue : Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat) (1, residue)
    (fun _ state =>
      (bif state.2 % 2 == 0 then state.1 else 3 * state.1, kstepT state.2)) length

/-- Test the remaining trajectories together after their common initial orbit segment. -/
def checkAfterPrefix (blocks fuel level residue : Nat) : Bool :=
  let data := orbitPrefix level residue
  ((blocks == 434) && Nat.ble level 24 && Nat.blt residue (2 ^ level) && Nat.ble 2 residue) &&
    Packed.vectorCheck (2 ^ level * Packed.laneIndices + residue * Packed.laneRepunit)
      (fuel - level) (data.1 * Packed.laneIndices + data.2 * Packed.laneRepunit)

/-- Replay the affine descent certificate once per class. Bisect only classes for which it fails. -/
def boundedSieve (blocks fuel : Nat) (depth : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun level residue =>
      certifiesClass fuel level residue || checkAfterPrefix blocks fuel level residue)
    (fun _ check level residue =>
      certifiesClass fuel level residue ||
        (check (level + 1) residue && check (level + 1) (residue + 2 ^ level))) depth

/-- Descending on both child classes certifies their parent without replaying its test. -/
theorem boundedSieve_of_children {blocks fuel depth level residue : Nat}
    (even : boundedSieve blocks fuel depth (level + 1) residue = true)
    (odd : boundedSieve blocks fuel depth (level + 1) (residue + 2 ^ level) = true) :
    boundedSieve blocks fuel (depth + 1) level residue = true := by
  change (certifiesClass fuel level residue ||
    (boundedSieve blocks fuel depth (level + 1) residue &&
      boundedSieve blocks fuel depth (level + 1) (residue + 2 ^ level))) = true
  simp only [even, odd, Bool.and_true, Bool.or_true]

end Collatz

namespace Collatz.Certificate
namespace Replay

/-- Accept a strict descent, or certify the affine bound for representatives below two. -/
def offsetAccepted (residue offset : Nat) : Bool :=
  offset.blt residue || (residue.blt 2 && offset.ble residue)

private theorem offsetAccepted_le {residue offset : Nat}
    (accepted : offsetAccepted residue offset = true) : offset ≤ residue := by
  rw [offsetAccepted, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at accepted
  exact accepted.elim Nat.le_of_lt And.right

/--
Check the affine slope after accelerated steps. The numerator counts a factor of three for
each odd step, and the denominator counts a factor of two for every step. The common power
of two contributed by the unprocessed residue bits cancels from the slope comparison.
-/
def affineDescent (residue : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | steps + 1, denominator, numerator, offset =>
    let nextNumerator := bif offset % 2 == 0 then numerator else 3 * numerator
    let nextDenominator := 2 * denominator
    let nextOffset := kstepT offset
    (nextNumerator.blt nextDenominator && offsetAccepted residue nextOffset) ||
      affineDescent residue steps nextDenominator nextNumerator nextOffset

private theorem certAux_step {modulus residue fuel scale offset : Nat}
    (even : scale % 2 = 0)
    (accepted : ((next scale offset).1 < modulus ∧ (next scale offset).2 ≤ residue) ∨
      certAux modulus residue fuel (next scale offset).1 (next scale offset).2 = true) :
    certAux modulus residue (fuel + 1) scale offset = true := by
  rw [certAux, ite_eq_left even]
  rcases accepted with comparison | recurse
  · exact ite_eq_left comparison
  · split
    · rfl
    · exact recurse

private theorem affineDescent_certificate (residue steps extra denominator numerator offset : Nat)
    (accepted : affineDescent residue steps denominator numerator offset = true) :
    certAux (denominator * 2 ^ steps) residue (2 * steps + extra)
      (numerator * 2 ^ steps) offset = true := by
  induction steps generalizing extra denominator numerator offset with
  | zero => simp [affineDescent] at accepted
  | succ steps inductionHypothesis =>
    have fuelSplit : 2 * (steps + 1) + extra = 2 * steps + extra + 1 + 1 := by
      rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2 extra, ← Nat.add_assoc]
    have modulusStep : denominator * 2 ^ (steps + 1) = (2 * denominator) * 2 ^ steps := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ steps) 2, ← Nat.mul_assoc, Nat.mul_comm denominator 2]
    have scaleHalf : (numerator * 2 ^ (steps + 1)) / 2 = numerator * 2 ^ steps := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    have scaleEven : (numerator * 2 ^ (steps + 1)) % 2 = 0 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
    rw [fuelSplit, modulusStep]
    apply certAux_step scaleEven
    rcases Nat.mod_two_eq_zero_or_one offset with evenOffset | oddOffset
    · simp only [affineDescent, kstepT, evenOffset, beq_self_eq_true, Bool.cond_true,
        Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at accepted
      simp only [next, ite_eq_left evenOffset, scaleHalf]
      rcases accepted with ⟨scaleBound, offsetBound⟩ | recurse
      · exact .inl ⟨Nat.mul_lt_mul_of_pos_right scaleBound (Nat.two_pow_pos _),
          offsetAccepted_le offsetBound⟩
      · exact .inr (inductionHypothesis (extra + 1) _ _ _ recurse)
    · have notEven : ¬offset % 2 = 0 := by rw [oddOffset]; decide
      have oddBit : ((1 : Nat) == 0) = false := rfl
      simp only [affineDescent, kstepT, oddOffset, oddBit, Bool.cond_false,
        Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at accepted
      right
      simp only [next, ite_eq_right notEven]
      have nextScaleEven : (3 * (numerator * 2 ^ (steps + 1))) % 2 = 0 := by
        rw [Nat.mul_mod, scaleEven, Nat.mul_zero, Nat.zero_mod]
      have nextOffsetEven : (3 * offset + 1) % 2 = 0 := by
        rw [Nat.add_mod, Nat.mul_mod, oddOffset]
      have nextScaleHalf : (3 * (numerator * 2 ^ (steps + 1))) / 2 =
          (3 * numerator) * 2 ^ steps := by
        rw [Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero scaleEven), scaleHalf, Nat.mul_assoc]
      apply certAux_step nextScaleEven
      simp only [next, ite_eq_left nextOffsetEven, nextScaleHalf]
      rcases accepted with ⟨scaleBound, offsetBound⟩ | recurse
      · exact .inl ⟨Nat.mul_lt_mul_of_pos_right scaleBound (Nat.two_pow_pos _),
          offsetAccepted_le offsetBound⟩
      · exact .inr (inductionHypothesis extra _ _ _ recurse)

private theorem affineDescent_representative
    (residue steps extra denominator numerator offset : Nat)
    (accepted : affineDescent residue steps denominator numerator offset = true) :
    (residue.blt 2 || kdesc residue (steps + extra) offset) = true := by
  induction steps generalizing denominator numerator offset with
  | zero => simp [affineDescent] at accepted
  | succ steps inductionHypothesis =>
    let nextNumerator := bif offset % 2 == 0 then numerator else 3 * numerator
    let nextOffset := kstepT offset
    change (nextNumerator.blt (2 * denominator) && offsetAccepted residue nextOffset ||
      affineDescent residue steps (2 * denominator) nextNumerator nextOffset) = true at accepted
    rw [Bool.or_eq_true, Bool.and_eq_true] at accepted
    rw [Nat.add_right_comm steps 1 extra]
    change (residue.blt 2 || (nextOffset.blt residue ||
      kdesc residue (steps + extra) nextOffset)) = true
    rw [Bool.or_eq_true, Bool.or_eq_true]
    rcases accepted with ⟨_, offsetBound⟩ | recurse
    · rw [offsetAccepted, Bool.or_eq_true, Bool.and_eq_true] at offsetBound
      exact offsetBound.elim (fun smaller => .inr (.inl smaller)) (fun small => .inl small.1)
    · have descent := inductionHypothesis _ _ _ recurse
      rw [Bool.or_eq_true] at descent
      exact descent.imp id Or.inr

/-- Check both the affine bound and the trajectory of the representative in one pass. -/
def classCheck (fuel level residue : Nat) : Bool :=
  level.ble fuel && affineDescent residue level 1 1 residue

private theorem classCheck_sound (fuel level residue : Nat)
    (checked : classCheck fuel level residue = true) :
    certifiesClass fuel level residue = true := by
  rw [classCheck, Bool.and_eq_true, Nat.ble_eq] at checked
  -- Leave the original equation theorem to be realized by BoundedSieveSound.
  change (cert level residue && (residue.blt 2 || kdesc residue fuel residue)) = true
  rw [Bool.and_eq_true]
  constructor
  · have certificate := affineDescent_certificate _ _ 1 _ _ _ checked.2
    simpa only [cert, Nat.one_mul] using certificate
  · obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le checked.1
    exact affineDescent_representative _ _ extra _ _ _ checked.2

/-- Divide after adding parity, then add the extra copy of each odd lane. -/
def packedStep (lanes : Nat) : Nat :=
  let parity := lanes &&& Packed.laneRepunit
  let oddValues := lanes &&& (parity * (Packed.laneBase - 1))
  ((lanes + parity) >>> 1) + oddValues

private theorem packedStep_eq (lanes : Nat) : packedStep lanes = Packed.vectorStep lanes := by
  simp only [packedStep, Packed.vectorStep, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [Nat.add_right_comm lanes, Nat.add_mul_div_left _ _ (by decide)]

/-- Reuse the lane masks and the shifted comparison offset throughout the search. -/
def packedLoop (safeMask marker difference : Nat) : Nat → Nat → Bool
  | 0, lanes => (lanes &&& safeMask == 0) && ((lanes + difference) &&& marker == 0)
  | fuel + 1, lanes =>
    (lanes &&& safeMask == 0) &&
      (((lanes + difference) &&& marker == 0) ||
        packedLoop safeMask marker difference fuel (packedStep lanes))

private theorem packedLoop_eq (starts fuel lanes : Nat)
    (bound : starts ≤ Packed.laneRepunit * 2 ^ 63) :
    packedLoop (Packed.laneRepunit * (Packed.laneBase - 2 ^ 62))
      (Packed.laneRepunit * 2 ^ 63) (Packed.laneRepunit * 2 ^ 63 - starts) fuel lanes =
        Packed.vectorCheck starts fuel lanes := by
  induction fuel generalizing lanes with
  | zero =>
    simp only [packedLoop, Packed.vectorCheck, Packed.safe, Packed.allDescend,
      Nat.add_sub_assoc bound]
    rfl
  | succ fuel inductionHypothesis =>
    simp only [packedLoop, Packed.vectorCheck, Packed.safe, Packed.allDescend,
      ← Nat.add_sub_assoc bound, inductionHypothesis, packedStep_eq]

/-- Reuse the comparison offset when the starting vector is at most the marker. -/
def packedCheck (starts fuel lanes : Nat) : Bool :=
  let marker := Packed.laneRepunit * 2 ^ 63
  if starts.ble marker then
    packedLoop (Packed.laneRepunit * (Packed.laneBase - 2 ^ 62))
      marker (marker - starts) fuel lanes
  else
    Packed.vectorCheck starts fuel lanes

private theorem packedCheck_eq (starts fuel lanes : Nat) :
    packedCheck starts fuel lanes = Packed.vectorCheck starts fuel lanes := by
  simp only [packedCheck, Nat.ble_eq]
  split
  · exact packedLoop_eq _ _ _ (by assumption)
  · rfl

/-- Initialize the packed orbit from the affine prefix shared by the whole residue class. -/
def packedPrefix (blocks fuel modulus level residue : Nat) : Bool :=
  let data := orbitPrefix level residue
  ((blocks == 434) && Nat.ble level 24 && Nat.blt residue modulus && Nat.ble 2 residue) &&
    packedCheck (modulus * Packed.laneIndices + residue * Packed.laneRepunit)
      (fuel - level) (data.1 * Packed.laneIndices + data.2 * Packed.laneRepunit)

private theorem packedPrefix_eq (blocks fuel level residue : Nat) :
    packedPrefix blocks fuel (2 ^ level) level residue =
      checkAfterPrefix blocks fuel level residue := by
  delta checkAfterPrefix
  simp only [packedPrefix, packedCheck_eq]

/-- Traverse the residue tree with a modulus that doubles on each descent. -/
def checkSieve (blocks fuel : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec
    (fun modulus level residue =>
      classCheck fuel level residue || packedPrefix blocks fuel modulus level residue)
    (fun _ recur modulus level residue =>
      classCheck fuel level residue ||
        (recur (modulus * 2) (level + 1) residue &&
          recur (modulus * 2) (level + 1) (residue + modulus)))

/-- Transfer a successful replay at the exact residue modulus to the original sieve. -/
theorem checkSieve_sound (blocks fuel depth level residue : Nat)
    (checked : checkSieve blocks fuel depth (2 ^ level) level residue = true) :
    boundedSieve blocks fuel depth level residue = true := by
  induction depth generalizing level residue with
  | zero =>
    change (classCheck fuel level residue ||
      packedPrefix blocks fuel (2 ^ level) level residue) = true at checked
    change (certifiesClass fuel level residue || checkAfterPrefix blocks fuel level residue) = true
    rw [packedPrefix_eq, Bool.or_eq_true] at checked
    rw [Bool.or_eq_true]
    exact (checked.imp (classCheck_sound _ _ _) id)
  | succ depth inductionHypothesis =>
    change (classCheck fuel level residue ||
      (checkSieve blocks fuel depth (2 ^ (level + 1)) (level + 1) residue &&
        checkSieve blocks fuel depth (2 ^ (level + 1)) (level + 1) (residue + 2 ^ level))) =
      true at checked
    rw [Bool.or_eq_true, Bool.and_eq_true] at checked
    rcases checked with classAccepted | ⟨even, odd⟩
    · change (certifiesClass fuel level residue || _) = true
      rw [Bool.or_eq_true]
      exact .inl (classCheck_sound _ _ _ classAccepted)
    · exact boundedSieve_of_children (inductionHypothesis _ _ even)
        (inductionHypothesis _ _ odd)

end Replay

/--
The generated residue certificates use this scoped instance within `Collatz.Certificate`.
The kernel checks the faster sufficient test and transfers its result to `boundedSieve`.
If that test fails, the decision procedure evaluates the original sieve.
-/
scoped instance (priority := high) instDecidableBoundedReplay (depth level residue : Nat) :
    Decidable (boundedSieve 434 1000 depth level residue = true) :=
  if checked : Replay.checkSieve 434 1000 depth (2 ^ level) level residue = true then
    .isTrue (Replay.checkSieve_sound _ _ _ _ _ checked)
  else
    instDecidableEqBool _ _

end Collatz.Certificate

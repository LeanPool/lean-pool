/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200FusedBinaryPrice

/-! # Attach the paid binary decoder to the original unblocked depth -/
@[expose] public section
namespace C200.Protected.ArrayCore

-- Every operation in these caps is nonnegative addition or multiplication.
local macro "cost_mono" : tactic =>
  `(tactic| repeat first | assumption | exact Nat.le_refl _ |
      apply Nat.add_le_add | apply Nat.mul_le_mul)

private theorem capsRead {w W n N : Nat} (h : w ≤ W) (q : n ≤ N) :
    readCap w n ≤ readCap W N := by unfold readCap; cost_mono
private theorem capsWidth {w W n N : Nat} (h : w ≤ W) (q : n ≤ N) :
    rowWidth w n ≤ rowWidth W N := by unfold rowWidth; cost_mono
private theorem capsCopy {w W n N m M : Nat} (h : w ≤ W) (q : n ≤ N) (r : m ≤ M) :
    copyCap w n m ≤ copyCap W N M := by unfold copyCap readCap; cost_mono
private theorem capsStage {w W n N r R : Nat} (h : w ≤ W) (q : n ≤ N) (s : r ≤ R) :
    stageCap w n r ≤ stageCap W N R := by
  unfold stageCap pivotCap sweepCap backCap copyCap dotCap rowWidth readCap
  dsimp only [rowReductionCap]
  unfold readCap
  cost_mono
private theorem capsPower {w W n N : Nat} (h : w ≤ W) (q : n ≤ N) :
    powerStage w n ≤ powerStage W N := by unfold powerStage copyCap readCap; cost_mono
private theorem capsMake {w W b B t T : Nat} (h : w ≤ W) (q : b ≤ B) (r : t ≤ T) :
    makeCap w b t ≤ makeCap W B T := by
  unfold makeCap powerStage copyCap readCap
  cost_mono
private theorem capsMatrix {w W k K t T n N : Nat}
    (h : w ≤ W) (a : k ≤ K) (b : t ≤ T) (c : n ≤ N) :
    matrixCap w k t n ≤ matrixCap W K T N := by
  have row := capsMake h (Nat.add_le_add a b) b
  have rd := capsRead h c
  have sz := capsWidth h (Nat.add_le_add (Nat.add_le_add a b) b)
  unfold matrixCap
  cost_mono
private theorem capsQuot {w W k K t T : Nat} (h : w ≤ W) (a : k ≤ K) (b : t ≤ T) :
    quotStageCap w k t ≤ quotStageCap W K T := by
  unfold quotStageCap copyCap
  dsimp only [lowerCap]
  unfold readCap
  cost_mono

/-- Every memory bill is monotone in the field-word width, RS dimension,
locator degree and number of received symbols. -/
theorem outerCap_mono {w W k K t T n N : Nat}
    (h : w ≤ W) (a : k ≤ K) (b : t ≤ T) (c : n ≤ N) : outerCap w k t n ≤ outerCap W K T N := by
  have dim := Nat.add_le_add (Nat.add_le_add a b) b
  have mat := capsMatrix h a b c
  have elim := capsStage h dim c
  have lc := capsCopy h b dim
  have nc := capsCopy h (Nat.add_le_add a b) dim
  have q := capsQuot h a b
  have copy := capsWidth h c
  unfold outerCap
  dsimp only
  cost_mono

/-- Field-score polynomial is also monotone in each native decoder dimension. -/
theorem scalarCap_mono {k K t T n N : Nat}
    (a : k ≤ K) (b : t ≤ T) (c : n ≤ N) : scalarCap k t n ≤ scalarCap K T N := by
  unfold scalarCap scalarStage matrixScalars monicScalars
  cost_mono

/-- Same inverse bound with the cardinality supplied as a separate parameter.
This permits a polynomial substitute for the actual binary q=2^w. -/
def inverseCapAt (q w : Nat) := q * (10 * w * w + w + 1)

/-- Bit work for a binary primitive, expressed as a polynomial in q and w. -/
def primitiveCapAt (q w : Nat) := w + 1 + inverseCapAt q w + 10 * w * w + w + 1

/-- Bound for the actual exhaustive field construction, as a polynomial in q and w. -/
def setupCapAt (q w : Nat) := q * (q * (w + 1 + inverseCapAt q w + 1) + 1 + 1)

private theorem primitiveCap_mono {q Q w W : Nat} (h : q ≤ Q) (b : w ≤ W) :
    primitiveCapAt q w ≤ primitiveCapAt Q W := by
  unfold primitiveCapAt inverseCapAt
  cost_mono
private theorem setupCap_mono {q Q w W : Nat} (h : q ≤ Q) (b : w ≤ W) :
    setupCapAt q w ≤ setupCapAt Q W := by
  unfold setupCapAt inverseCapAt
  cost_mono

/-- One fixed exponent M from the native logarithmic block geometry.
When q≤(2(D+1))^M and the matrix dimensions are ≤D, a single polynomial
in physical depth D prices both field operations and word/address traffic. -/
def originalDepthOuterCap (M D : Nat) : Nat :=
  let q := (2 * (D + 1)) ^ M
  outerCap q D D D + setupCapAt q q + scalarCap D D D * primitiveCapAt q q

private theorem width_card (w : Nat) : w ≤ 2 ^ w := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [Nat.pow_succ]
    have h : 0 < 2 ^ w := Nat.pow_pos (by decide)
    omega

/-- The actual paid receiver has its same unaltered output, and the
polynomial is in the *original* physical depth, not in a freely growing alphabet. -/
theorem binaryPaid_original_depth (M D w k t : Nat) (op : Ops A)
    {n : Nat} (nodes samples : Vector A n) (hq : 2 ^ w ≤ (2 * (D + 1)) ^ M)
    (hk : k ≤ D) (ht : t ≤ D) (hn : n ≤ D) :
    (binaryPaid w op k t nodes samples).1 = outerReference op k t nodes samples ∧
      (binaryPaid w op k t nodes samples).2 ≤ originalDepthOuterCap M D := by
  have h := binaryPaid_ok w k t op nodes samples
  have hw := Nat.le_trans (width_card w) hq
  have mem := outerCap_mono hw hk ht hn
  have setup := setupCap_mono hq hw
  have field := Nat.mul_le_mul (scalarCap_mono hk ht hn) (primitiveCap_mono hq hw)
  refine ⟨h.1, Nat.le_trans h.2 ?_⟩
  change outerCap w k t n + setupCapAt (2 ^ w) w + scalarCap k t n * primitiveCapAt (2 ^ w) w ≤ _
  dsimp only [originalDepthOuterCap]
  cost_mono

end C200.Protected.ArrayCore
end

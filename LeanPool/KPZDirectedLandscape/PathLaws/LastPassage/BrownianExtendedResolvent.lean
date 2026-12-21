/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFredholmControls
public import Mathlib.LinearAlgebra.Matrix.Block

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Finset.SuccPred
public import Mathlib.Tactic

/-! # Brownian extended resolvent -/

@[expose] public section

open Matrix
open scoped Matrix BigOperators

namespace PathLaws

/-- The upper-triangular resolvent equation reduces to adjacent masked
transitions, splitting the time sum using `Finset.insert_Ioc_succ_left_eq_Ioc`. -/
theorem extendedKernel_resolvent_step {X V : Type*} [Fintype X] [DecidableEq X]
    (last i : ℕ) (hi : i < last)
    (P : ℕ → ℕ → Matrix X X ℝ) (D : ℕ → Matrix X X ℝ)
    (A Y : ℕ → Matrix X V ℝ)
    (hA : A i = P i (i + 1) * A (i + 1))
    (hP : ∀ j ∈ Finset.Ioc (i + 1) last, P i j = P i (i + 1) * P (i + 1) j)
    (hYi : Y i = A i - ∑ j ∈ Finset.Ioc i last, P i j * D j * Y j)
    (hYi' : Y (i + 1) = A (i + 1) -
      ∑ j ∈ Finset.Ioc (i + 1) last, P (i + 1) j * D j * Y j) :
    Y i = P i (i + 1) * (1 - D (i + 1)) * Y (i + 1) := by
  -- Split the sum at the adjacent time and factor its remaining terms.
  have hsplit : Finset.Ioc i last = insert (i + 1) (Finset.Ioc (i + 1) last) :=
    (Finset.insert_Ioc_succ_left_eq_Ioc hi).symm
  have hnot : i+1 ∉ Finset.Ioc (i + 1) last := by simp
  have hsum : (∑ j ∈ Finset.Ioc (i + 1) last, P i j * D j * Y j) =
      P i (i + 1) * (∑ j ∈ Finset.Ioc (i + 1) last, P (i + 1) j * D j * Y j) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hP j hj]
    simp only [Matrix.mul_assoc]
  rw [hYi, hsplit, Finset.sum_insert hnot, hsum, hA,
    Matrix.mul_assoc (P i (i + 1)) (D (i + 1)) (Y (i + 1)),
    ← Matrix.mul_add, ← Matrix.mul_sub, sub_add_eq_sub_sub_swap, ← hYi',
    Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul]

/-- Left contracting the resolvent equation at the first time gives the
initial mask, including its own time term, using `Finset.insert_left_Ioc`. -/
theorem extendedKernel_resolvent_contract {X V : Type*}
    [Fintype X] [DecidableEq X] (last : ℕ)
    (P : ℕ → ℕ → Matrix X X ℝ) (D : ℕ → Matrix X X ℝ)
    (A Y : ℕ → Matrix X V ℝ) (B : ℕ → Matrix V X ℝ)
    (hB : ∀ j ∈ Finset.Ioc 0 last, B j = B 0 * P 0 j)
    (hY : Y 0 = A 0 - ∑ j ∈ Finset.Ioc 0 last, P 0 j * D j * Y j) :
    B 0 * A 0 - ∑ j ∈ Finset.Icc 0 last, B j * D j * Y j =
      B 0 * (1 - D 0) * Y 0 := by
  -- Separate the initial time and factor the propagated row matrices.
  have hsum : (∑ j ∈ Finset.Ioc 0 last, B j * D j * Y j) =
      B 0 * (∑ j ∈ Finset.Ioc 0 last, P 0 j * D j * Y j) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hB j hj]
    simp only [Matrix.mul_assoc]
  rw [← Finset.insert_left_Ioc (Nat.zero_le last), Finset.sum_insert (by simp), hsum,
    sub_add_eq_sub_sub_swap, ← Matrix.mul_sub, ← hY, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, Matrix.mul_assoc]

end PathLaws

namespace PathLaws

/-- A strictly upper time-block matrix has determinant one after adding the identity,
by `Matrix.BlockTriangular.det_fintype`. -/
theorem det_one_add_strictTime {T X : Type*} [Fintype T] [LinearOrder T]
    [Fintype X] [DecidableEq X] (N : Matrix (T × X) (T × X) ℝ)
    (hN : ∀ i j, j.1 ≤ i.1 → N i j = 0) : (1 + N).det = 1 := by
  classical
  -- The matrix is block triangular in time, with identity diagonal blocks.
  have htri : (1 + N).BlockTriangular Prod.fst := by
    intro i j h
    have hij : i ≠ j := fun he => (ne_of_gt h) (congrArg Prod.fst he)
    simp [hN i j (le_of_lt h), hij]
  rw [htri.det_fintype]
  apply Finset.prod_eq_one
  intro t _
  have hblock : (1 + N).toSquareBlock Prod.fst t = 1 := by
    ext i j
    simp [Matrix.toSquareBlock_def, hN i.val j.val (by simp [i.property, j.property]),
      Matrix.one_apply, Subtype.ext_iff]
  rw [hblock, Matrix.det_one]

end PathLaws

namespace PathLaws

/-- Multiplying a strictly upper time-block matrix by a block diagonal matrix
preserves strict upper time triangularity; compare `Matrix.mul_apply`. -/
theorem mul_strictTime_blockDiagonal {T X : Type*} [Fintype T] [LinearOrder T]
    [Fintype X] (W D : Matrix (T × X) (T × X) ℝ)
    (hW : ∀ i j, j.1 ≤ i.1 → W i j = 0)
    (hD : ∀ i j, i.1 ≠ j.1 → D i j = 0) :
    ∀ i j, j.1 ≤ i.1 → (W * D) i j = 0 := by
  classical
  -- Each summand vanishes either by the time diagonal or strict triangularity.
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases h : z.1 = j.1
  · rw [hW i z (h ▸ hij), zero_mul]
  · rw [hD z j h, mul_zero]

end PathLaws

namespace PathLaws

/-- The propagation determinant in `det_extendedKernel_reduce` is one when
propagation is strictly upper in time and the multiplier is block diagonal. -/
theorem det_one_add_propagation {T X : Type*} [Fintype T] [LinearOrder T]
    [Fintype X] [DecidableEq X] (W D : Matrix (T × X) (T × X) ℝ)
    (hW : ∀ i j, j.1 ≤ i.1 → W i j = 0)
    (hD : ∀ i j, i.1 ≠ j.1 → D i j = 0) :
    (1 + W * D).det = 1 := by
  -- The multiplier preserves strict upper time triangularity.
  exact det_one_add_strictTime (W * D) (mul_strictTime_blockDiagonal W D hW hD)

end PathLaws

namespace PathLaws

/-- Eliminate strictly upper time propagation from the extended-kernel
 determinant using `det_extendedKernel_reduce`. -/
theorem det_extendedKernel_reduce_time {T X V : Type*} [Fintype T] [LinearOrder T]
    [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    (A : Matrix (T × X) V ℝ) (B : Matrix V (T × X) ℝ)
    (W D : Matrix (T × X) (T × X) ℝ)
    (hW : ∀ i j, j.1 ≤ i.1 → W i j = 0)
    (hD : ∀ i j, i.1 ≠ j.1 → D i j = 0) :
    (1 - (A * B - W) * D).det =
      (1 - (B * D) * ((1 + W * D)⁻¹ * A)).det := by
  -- The propagation determinant is one, so the checked reduction applies.
  exact det_extendedKernel_reduce A B W D (det_one_add_propagation W D hW hD)

end PathLaws

namespace PathLaws

/-- Lift time-indexed column blocks to the product grid. -/
def timeColumn {T X V : Type*} (A : T → Matrix X V ℝ) : Matrix (T × X) V ℝ :=
  fun i v => A i.1 i.2 v

/-- A matrix on the product grid assembled from time blocks. -/
def timeMatrix {T X : Type*} (W : T → T → Matrix X X ℝ) :
    Matrix (T × X) (T × X) ℝ := fun i j => W i.1 j.1 i.2 j.2

/-- Product-grid multiplication is time-block multiplication, by
`Fintype.sum_prod_type` and `Matrix.mul_apply`. -/
theorem timeMatrix_mul_timeColumn {T X V : Type*} [Fintype T] [Fintype X]
    (W : T → T → Matrix X X ℝ) (Y : T → Matrix X V ℝ) :
    timeMatrix W * timeColumn Y = timeColumn (fun i => ∑ j, W i j * Y j) := by
  -- Split the product-grid sum into time and spatial sums.
  ext ⟨i, x⟩ v
  simp [timeMatrix, timeColumn, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

end PathLaws

namespace PathLaws

/-- Lift time-indexed matrices to a block-diagonal product-grid matrix. -/
def timeDiagonal {T X : Type*} [DecidableEq T] (D : T → Matrix X X ℝ) :
    Matrix (T × X) (T × X) ℝ :=
  timeMatrix (fun i j => if i = j then D i else 0)

/-- Block diagonal multiplication acts separately on each time block, by
`Finset.sum_eq_single` on the time-block sum. -/
theorem timeDiagonal_mul_timeColumn {T X V : Type*} [Fintype T] [DecidableEq T]
    [Fintype X] (D : T → Matrix X X ℝ) (Y : T → Matrix X V ℝ) :
    timeDiagonal D * timeColumn Y = timeColumn (fun i => D i * Y i) := by
  -- Only the diagonal time contributes to each block sum.
  rw [timeDiagonal, timeMatrix_mul_timeColumn]
  ext ⟨i, x⟩ v
  simp only [timeColumn, Matrix.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

/-- The inverse equation gives the exact time-block resolvent equation; the
matrix inverse cancellation is `Matrix.mul_nonsing_inv_cancel_left`. -/
theorem extendedKernel_resolvent_blocks {T X V : Type*} [Fintype T] [LinearOrder T]
    [Fintype X] [DecidableEq X] (W : T → T → Matrix X X ℝ)
    (D : T → Matrix X X ℝ) (A : T → Matrix X V ℝ)
    (hW : ∀ i j, j ≤ i → W i j = 0) :
    let Y := (1 + timeMatrix W * timeDiagonal D)⁻¹ * timeColumn A
    ∀ i, (fun x v => Y (i, x) v) =
      A i - ∑ j, W i j * D j * (show Matrix X V ℝ from fun x v => Y (j, x) v) := by
  classical
  dsimp only
  let W' := timeMatrix W
  let D' := timeDiagonal D
  let Y := (1 + W' * D')⁻¹ * timeColumn A
  let Yb : T → Matrix X V ℝ := fun i x v => Y (i, x) v
  have hW' : ∀ i j : T × X, j.1 ≤ i.1 → W' i j = 0 := by
    intro i j h
    simp [W', timeMatrix, hW i.1 j.1 h]
  have hD' : ∀ i j : T × X, i.1 ≠ j.1 → D' i j = 0 := by
    intro i j h
    simp [D', timeDiagonal, timeMatrix, h]
  have hdet : (1 + W' * D').det = 1 := det_one_add_propagation W' D' hW' hD'
  -- Cancel the inverse and identify the lifted time blocks of Y.
  have heq : (1 + W' * D') * Y = timeColumn A := by
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (hdet ▸ isUnit_one)
  have hY : timeColumn Yb = Y := by rfl
  have hblocks : timeColumn (fun i => Yb i + ∑ j, W i j * (D j * Yb j)) =
      timeColumn A := by
    rw [← hY, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
      show D' = timeDiagonal D from rfl, timeDiagonal_mul_timeColumn,
      show W' = timeMatrix W from rfl, timeMatrix_mul_timeColumn] at heq
    ext ⟨i, x⟩ v
    exact congrFun (congrFun heq (i, x)) v
  intro i
  have hi : Yb i + ∑ j, W i j * (D j * Yb j) = A i := by
    ext x v
    exact congrFun (congrFun hblocks (i, x)) v
  change Yb i = A i - ∑ j, W i j * D j * Yb j
  rw [eq_sub_iff_add_eq]
  simpa only [Matrix.mul_assoc] using hi

end PathLaws

namespace PathLaws

/-- The ordered product of adjacent transitions and subsequent time masks. -/
def maskedPropagation {X : Type*} [Fintype X] [DecidableEq X]
    (Q D : ℕ → Matrix X X ℝ) (i : ℕ) : ℕ → Matrix X X ℝ
  | 0 => 1
  | n + 1 => Q i * (1 - D (i + 1)) * maskedPropagation Q D (i + 1) n

/-- Iterating the adjacent identity gives the ordered masked propagation
product, with factors regrouped by `Matrix.mul_assoc`. -/
theorem extendedKernel_resolvent_iterate {X V : Type*} [Fintype X] [DecidableEq X]
    (Q D : ℕ → Matrix X X ℝ) (Y : ℕ → Matrix X V ℝ) (last : ℕ)
    (hstep : ∀ i < last, Y i = Q i * (1 - D (i + 1)) * Y (i + 1))
    (i n : ℕ) (hbound : i + n ≤ last) :
    Y i = maskedPropagation Q D i n * Y (i+n) := by
  -- Apply the adjacent recursion and retain the order of its matrix factors.
  induction n generalizing i with
  | zero => simp [maskedPropagation]
  | succ n ih =>
    have hi : i < last := by omega
    have hn : i + 1 + n ≤ last := by omega
    rw [hstep i hi, ih (i + 1) hn, maskedPropagation]
    simp only [Matrix.mul_assoc, Nat.add_comm, Nat.add_left_comm]

end PathLaws

namespace PathLaws

/-- The time-block contraction in `det_extendedKernel_reduce` becomes the
ordered masked propagation product by iterating the adjacent equations. -/
theorem extendedKernel_resolvent_masked {X V : Type*} [Fintype X] [DecidableEq X]
    (last : ℕ) (P : ℕ → ℕ → Matrix X X ℝ) (D : ℕ → Matrix X X ℝ)
    (A Y : ℕ → Matrix X V ℝ) (B : ℕ → Matrix V X ℝ)
    (hA : ∀ i < last, A i = P i (i + 1) * A (i + 1))
    (hP : ∀ i < last, ∀ j ∈ Finset.Ioc (i + 1) last,
      P i j = P i (i + 1) * P (i + 1) j)
    (hB : ∀ j ∈ Finset.Ioc 0 last, B j = B 0 * P 0 j)
    (hY : ∀ i ≤ last, Y i = A i - ∑ j ∈ Finset.Ioc i last, P i j * D j * Y j) :
    B 0 * A 0 - ∑ j ∈ Finset.Icc 0 last, B j * D j * Y j =
      B 0 * (1 - D 0) * maskedPropagation (fun i => P i (i + 1)) D 0 last * A last := by
  -- Adjacent reduction applies at every nonterminal time.
  have hstep : ∀ i < last, Y i = P i (i + 1) * (1 - D (i + 1)) * Y (i + 1) := by
    intro i hi
    exact extendedKernel_resolvent_step last i hi P D A Y (hA i hi) (hP i hi)
      (hY i (by omega)) (hY (i + 1) (by omega))
  -- At the terminal time the upper sum is empty; iterate back to time zero.
  have hlast : Y last = A last := by simpa using hY last le_rfl
  have hfirst : Y 0 = maskedPropagation (fun i => P i (i + 1)) D 0 last * A last := by
    simpa [hlast] using extendedKernel_resolvent_iterate
      (fun i => P i (i + 1)) D Y last hstep 0 last (by simp)
  -- Contract the first block and insert the masked product.
  rw [extendedKernel_resolvent_contract last P D A Y B hB (hY 0 (Nat.zero_le last)),
    hfirst]
  simp only [Matrix.mul_assoc]

end PathLaws

namespace PathLaws

/-- Summing over finite times agrees with summing over their natural values;
this is `Fin.sum_univ_eq_sum_range`. -/
theorem sum_fin_times {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    (∑ j : Fin (k + 1), f j.val) = ∑ j ∈ Finset.Icc 0 k, f j := by
  -- The values of `Fin (k+1)` are precisely the interval from zero to k.
  rw [Fin.sum_univ_eq_sum_range, Nat.range_succ_eq_Icc_zero]

/-- The strictly later finite-time sum is the natural `Ioc` sum, by
`Fin.sum_univ_eq_sum_range` through `sum_fin_times`, then `Finset.sum_filter`. -/
theorem sum_fin_later {M : Type*} [AddCommMonoid M] (k i : ℕ) (f : ℕ → M) :
    (∑ j : Fin (k + 1), if i < j.val then f j.val else 0) =
      ∑ j ∈ Finset.Ioc i k, f j := by
  -- Restrict the full interval to times strictly after i.
  change (∑ j : Fin (k + 1), (fun n : ℕ => if i < n then f n else 0) j.val) = _
  rw [sum_fin_times k (fun n => if i < n then f n else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and]
  tauto

end PathLaws

namespace PathLaws

/-- The product of n adjacent propagation matrices, starting at time i. -/
def adjacentPropagation {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℕ → Matrix X X ℝ) (i : ℕ) : ℕ → Matrix X X ℝ
  | 0 => 1
  | n + 1 => Q i * adjacentPropagation Q (i + 1) n

/-- Split the propagator from i to j into the first step and the tail.
This gives the adjacent factorization premise of `extendedKernel_resolvent_step`. -/
theorem adjacentPropagation_step {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℕ → Matrix X X ℝ) {i j : ℕ} (h : i < j) :
    adjacentPropagation Q i (j-i) = Q i * adjacentPropagation Q (i + 1) (j-(i + 1)) := by
  -- The distance to j is one plus the remaining distance.
  have hd : j - i = (j - (i + 1)) + 1 := by omega
  rw [hd, adjacentPropagation]

end PathLaws

namespace PathLaws

/-- Lift time-indexed row blocks to the product grid. -/
def timeRow {T X V : Type*} (B : T → Matrix V X ℝ) : Matrix V (T × X) ℝ :=
  fun v j => B j.1 v j.2

/-- Product-grid row-column multiplication is the sum of time-block products,
by `Fintype.sum_prod_type` and `Matrix.mul_apply`. -/
theorem timeRow_mul_timeColumn {T X V U : Type*} [Fintype T] [Fintype X]
    (B : T → Matrix V X ℝ) (Y : T → Matrix X U ℝ) :
    timeRow B * timeColumn Y = ∑ j, B j * Y j := by
  -- Split the product-grid sum into time and space.
  ext v u
  simp [timeRow, timeColumn, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

end PathLaws

namespace PathLaws

/-- Reduce the extended-kernel determinant to the ordered masked overlap
using `det_extendedKernel_reduce`, the block determinant identity
`Matrix.BlockTriangular.det_fintype`, and the time-block equations. -/
theorem det_extendedKernel_masked {X V : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] (k : ℕ) (Q D : ℕ → Matrix X X ℝ)
    (Ak : Matrix X V ℝ) (B0 : Matrix V X ℝ) :
    let P := fun i j => adjacentPropagation Q i (j-i)
    let A := fun i : Fin (k+1) => P i.val k * Ak
    let B := fun i : Fin (k+1) => B0 * P 0 i.val
    let W := fun i j : Fin (k+1) => if i < j then P i.val j.val else 0
    let DD := fun i : Fin (k+1) => D i.val
    (1 - (timeColumn A * timeRow B - timeMatrix W) * timeDiagonal DD).det =
      (1 - B0 * P 0 k * Ak +
        B0 * (1 - D 0) * maskedPropagation Q D 0 k * Ak).det := by
  classical
  dsimp only
  let P : ℕ → ℕ → Matrix X X ℝ := fun i j => adjacentPropagation Q i (j-i)
  let A : ℕ → Matrix X V ℝ := fun i => P i k * Ak
  let B : ℕ → Matrix V X ℝ := fun i => B0 * P 0 i
  let W : Fin (k+1) → Fin (k+1) → Matrix X X ℝ :=
    fun i j => if i < j then P i.val j.val else 0
  let DD : Fin (k+1) → Matrix X X ℝ := fun i => D i.val
  let AA : Fin (k+1) → Matrix X V ℝ := fun i => A i.val
  let BB : Fin (k+1) → Matrix V X ℝ := fun i => B i.val
  let Yg := (1 + timeMatrix W * timeDiagonal DD)⁻¹ * timeColumn AA
  let Y : ℕ → Matrix X V ℝ := fun i => if h : i < k+1 then
    fun x v => Yg (⟨i, h⟩, x) v else 0
  have hYval (j : Fin (k+1)) : Y j.val = (fun x v => Yg (j, x) v) := by
    ext x v
    simp [Y, j.isLt]
  have hW : ∀ i j, j ≤ i → W i j = 0 := by
    intro i j h
    simp [W, not_lt_of_ge h]
  have hWgrid : ∀ i j : Fin (k+1) × X, j.1 ≤ i.1 → timeMatrix W i j = 0 := by
    intro i j h
    simp [timeMatrix, hW i.1 j.1 h]
  have hDgrid : ∀ i j : Fin (k+1) × X, i.1 ≠ j.1 → timeDiagonal DD i j = 0 := by
    intro i j h
    simp [timeDiagonal, timeMatrix, h]
  -- Reduce the determinant using strict upper time propagation.
  have hdet := det_extendedKernel_reduce_time (timeColumn AA) (timeRow BB)
    (timeMatrix W) (timeDiagonal DD) hWgrid hDgrid
  -- The inverse equation supplies the later-time block equations.
  have hblock := extendedKernel_resolvent_blocks W DD AA hW
  have hYn : ∀ i ≤ k, Y i = A i - ∑ j ∈ Finset.Ioc i k, P i j * D j * Y j := by
    intro i hi
    let ii : Fin (k+1) := ⟨i, by omega⟩
    have h := hblock ii
    change Y i = A i - _
    rw [show Y i = (fun x v => Yg (ii, x) v) from hYval ii]
    rw [h]
    congr 1
    calc
      (∑ j : Fin (k+1), W ii j * DD j * (show Matrix X V ℝ from fun x v => Yg (j, x) v)) =
          ∑ j : Fin (k+1), if i < j.val then P i j.val * D j.val * Y j.val else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj' : i < j.val
            · have hjfin : ii < j := hj'
              simp [W, DD, ii, hjfin, hj', ← hYval j]
            · have hjfin : ¬ii < j := hj'
              simp [W, DD, ii, hjfin, hj', ← hYval j]
      _ = _ := sum_fin_later k i (fun j => P i j * D j * Y j)
  -- Establish the adjacent propagation and factor relations.
  have hP : ∀ i < k, ∀ j ∈ Finset.Ioc (i + 1) k,
      P i j = P i (i + 1) * P (i + 1) j := by
    intro i hi j hj
    have hij : i < j := by simp only [Finset.mem_Ioc] at hj; omega
    have hs := adjacentPropagation_step Q hij
    simpa [P, adjacentPropagation] using hs
  have hA : ∀ i < k, A i = P i (i + 1) * A (i + 1) := by
    intro i hi
    have hs := adjacentPropagation_step Q hi
    simp only [A, P] at ⊢
    rw [hs, Matrix.mul_assoc]
    simp [adjacentPropagation]
  have hB : ∀ j ∈ Finset.Ioc 0 k, B j = B 0 * P 0 j := by
    intro j _
    simp [B, P, adjacentPropagation]
  have hc := extendedKernel_resolvent_masked k P D A Y B hA hP hB hYn
  -- The product-grid row contraction is the same sum over finite times.
  have hrow : (timeRow BB * timeDiagonal DD) * Yg =
      ∑ j ∈ Finset.Icc 0 k, B j * D j * Y j := by
    rw [Matrix.mul_assoc]
    have hYg : timeColumn (fun j => Y j.val) = Yg := by
      ext ⟨j, x⟩ v
      exact congrFun (congrFun (hYval j) x) v
    rw [← hYg, timeDiagonal_mul_timeColumn, timeRow_mul_timeColumn]
    simpa only [BB, DD, Matrix.mul_assoc] using
      (sum_fin_times k (fun j => B j * D j * Y j))
  have hQ (i : ℕ) : P i (i + 1) = Q i := by simp [P, adjacentPropagation]
  simp only [hQ] at hc
  have h00 : B 0 * A 0 = B0 * P 0 k * Ak := by
    simp [A, B, P, adjacentPropagation, Matrix.mul_assoc]
  have hterm : A k = Ak := by simp [A, P, adjacentPropagation]
  have hbase : B 0 = B0 := by simp [B, P, adjacentPropagation]
  rw [h00, hterm, hbase] at hc
  change (1 - (timeColumn AA * timeRow BB - timeMatrix W) * timeDiagonal DD).det = _
  rw [hdet, hrow]
  congr 1
  rw [← hc]
  noncomm_ring

end PathLaws

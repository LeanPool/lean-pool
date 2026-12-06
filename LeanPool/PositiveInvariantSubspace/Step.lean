/-
Copyright (c) 2026 Pedro Tradacete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro Tradacete
-/
module

public import LeanPool.PositiveInvariantSubspace.Finite
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Polynomial

/-! The two coordinate copies and the quantitative perturbation in Proposition 2.2. -/

@[expose] public section

noncomputable section
open Polynomial
open scoped ComplexOrder

namespace PositiveInvariantSubspace

variable {d D : ℕ}

/-- §2. Extension by zero along an injection of coordinate sets. -/
def coordMap {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ↪ κ) :
    Vec ι →L[ℂ] Vec κ := ∑ i, (EuclideanSpace.proj i).smulRight (basisVector (e i))

/-- §2. Two disjoint coordinate copies in a chosen ordering of the larger space. -/
structure Copies (d D : ℕ) where
  /-- The coordinate inclusion for the first copy. -/
  minus : Fin d ↪ Fin D
  /-- The coordinate inclusion for the second copy. -/
  plus : Fin d ↪ Fin D
  separate : ∀ i j, minus i ≠ plus j

/-- §2. The two inclusions, indexed by false for minus and true for plus. -/
def Copies.J (c : Copies d D) (s : Bool) : K d →L[ℂ] K D :=
  if s then coordMap c.plus else coordMap c.minus

theorem coordMap_basis {d D : ℕ} (e : Fin d ↪ Fin D) (i : Fin d) :
    coordMap e (basisVector i) = basisVector (e i) := by
  classical
  simp [coordMap, sum_apply, basisVector, EuclideanSpace.proj, PiLp.single_apply]

theorem coordMap_pull {d D : ℕ} (e : Fin d ↪ Fin D) (z : K D) (i : Fin d) :
    (coordMap e).adjoint z i = z (e i) := by
  have h := (coordMap e).adjoint_inner_right (basisVector i) z
  rw [coordMap_basis] at h
  simpa [basisVector, EuclideanSpace.inner_single_left] using h

theorem coordMap_push {d D : ℕ} (e : Fin d ↪ Fin D) (x : K d) (i : Fin D) :
    coordMap e x i = ∑ j : Fin d, if e j = i then x j else 0 := by
  classical
  simp [coordMap, basisVector, sum_apply, EuclideanSpace.proj,
    Pi.single_apply, mul_ite, eq_comm]

theorem copies_cross {d D : ℕ} (c : Copies d D) (s t : Bool) :
    (c.J s).adjoint.comp (c.J t) = if s = t then 1 else 0 := by
  classical
  have hsep (i j : Fin d) : c.plus i ≠ c.minus j := (c.separate _ _).symm
  ext x i
  cases s <;> cases t <;>
    simp [Copies.J, coordMap_pull, coordMap_push, c.separate, hsep]

/-- §2. One operator supported on the range of an isometric inclusion. -/
def corner {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : E →L[ℂ] F) (A : Op ℂ E) : Op ℂ F := J.comp (A.comp J.adjoint)

/-- §2. The operators D(A₋,A₊) and α(A) of the paper. -/
def Copies.dualBlock (c : Copies d D) (A B : MatrixOp d) : MatrixOp D :=
  corner (c.J false) A + corner (c.J true) B

/-- Act as the given operator on both copies and as zero on their orthogonal complement. -/
def Copies.alpha (c : Copies d D) (A : MatrixOp d) := c.dualBlock A A

private theorem same_copy {d D : ℕ} (c : Copies d D) (s : Bool) (x : K d) :
    (c.J s).adjoint (c.J s x) = x := by
  simpa using DFunLike.congr_fun (copies_cross c s s) x

private theorem other_copy {d D : ℕ} (c : Copies d D) (s t : Bool) (hst : s ≠ t) (x : K d) :
    (c.J s).adjoint (c.J t x) = 0 := by
  simpa [hst] using DFunLike.congr_fun (copies_cross c s t) x

private theorem copy_norm {d D : ℕ} (c : Copies d D) (s : Bool) (x : K d) : ‖c.J s x‖ = ‖x‖ := by
  have hh := congrArg Complex.re ((c.J s).adjoint_inner_right x (c.J s x))
  rw [same_copy] at hh
  have hs : ‖x‖ ^ 2 = ‖c.J s x‖ ^ 2 := by simpa [inner_self_eq_norm_sq_to_K,
    ← Complex.ofReal_pow] using hh
  nlinarith [norm_nonneg x, norm_nonneg (c.J s x)]

private theorem copies_sum_sq {d D : ℕ} (c : Copies d D) (x y : K d) :
    ‖c.J false x + c.J true y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [pow_two]
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ), copy_norm, copy_norm]
  rw [← (c.J false).adjoint_inner_right, other_copy c false true (by decide), inner_zero_right]

private theorem copies_bessel {d D : ℕ} (c : Copies d D) (z : K D) :
    ‖(c.J false).adjoint z‖ ^ 2 + ‖(c.J true).adjoint z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  let x := (c.J false).adjoint z
  let y := (c.J true).adjoint z
  let u := c.J false x + c.J true y
  have he : inner ℂ u z = inner ℂ x x + inner ℂ y y := by
    simp only [u, inner_add_left, ← ContinuousLinearMap.adjoint_inner_right]; rfl
  have hu : ‖u‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := copies_sum_sq c x y
  have hineq := re_inner_le_norm (𝕜 := ℂ) u z
  rw [he] at hineq
  simp only [map_add, ← InnerProductSpace.norm_sq_eq_re_inner] at hineq
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ ‖u‖ * ‖z‖ at hineq
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ _
  rw [← hu] at hineq ⊢
  nlinarith [sq_nonneg (‖u‖ - ‖z‖), norm_nonneg z, norm_nonneg u]

/-- §2. Exact operator norm of the two-copy block sum. -/
theorem dualBlock_norm (c : Copies d D) (A B : MatrixOp d) :
    ‖c.dualBlock A B‖ = max ‖A‖ ‖B‖ := by
  let M := max ‖A‖ ‖B‖
  have hM : 0 ≤ M := le_trans (norm_nonneg A) (le_max_left _ _)
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro z
    let x := (c.J false).adjoint z
    let y := (c.J true).adjoint z
    have h₁ : ‖A x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]; apply pow_le_pow_left₀ (norm_nonneg _)
      exact (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have h₂ : ‖B y‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 := by
      rw [← mul_pow]; apply pow_le_pow_left₀ (norm_nonneg _)
      exact (B.le_opNorm y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hb : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 := copies_bessel c z
    change ‖c.J false (A x) + c.J true (B y)‖ ≤ M * ‖z‖
    have hs := copies_sum_sq c (A x) (B y)
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg M), mul_nonneg hM (norm_nonneg z)]
  · apply max_le
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      have hh := (c.dualBlock A B).le_opNorm (c.J false x)
      simpa [Copies.dualBlock, corner, same_copy, other_copy c true false (by decide),
        copy_norm] using hh
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      have hh := (c.dualBlock A B).le_opNorm (c.J true x)
      simpa [Copies.dualBlock, corner, same_copy, other_copy c false true (by decide),
        copy_norm] using hh

/-- Proposition 2.2(iii). The pairs tested by the mixing estimate. -/
def TestPair (c : Copies d D) (v w : K D) : Prop :=
  ‖v‖ ≤ 2 ∧ ‖w‖ ≤ 2 ∧ 1 / 4 ≤ ‖(c.J false).adjoint v‖ ∧ 1 / 4 ≤ ‖(c.J true).adjoint w‖

/-- Proposition 2.2. The three conclusions for specified witnesses. -/
structure StepBounds (c : Copies d D) (t : MatrixOp d) (S : MatrixOp D)
    (δ γ μ : ℝ) : Prop where
  triangular : Triangular S
  margin_pos : 0 < μ
  strict : ‖S‖ < 1
  close : ‖S - c.alpha t‖ ≤ δ
  lift : ∀ A ∈ idealBall t, ∀ B ∈ idealBall t,
    ∃ G ∈ idealBall S, ‖G - c.dualBlock A B‖ ≤ γ
  mix : ∀ v w, TestPair c v w →
    ∃ A ∈ idealBall S, μ ≤ (inner ℂ (A v) w).re

/-- Proposition 2.2. Dimension of K ⊕ ℂ ⊕ Kᵐ. -/
def stepDim (d : ℕ) := d + 1 + d * blocks d

/-- Proposition 2.2. The initial d coordinates. -/
def leftIndices (d : ℕ) : Fin d ↪ Fin (stepDim d) where
  toFun i := ⟨i.val, by unfold stepDim; omega⟩
  inj' := by intro i j h; exact Fin.ext (congrArg (fun z : Fin (stepDim d) => z.val) h)

/-- Proposition 2.2. Lexicographic order (coordinate, copy), following the extra scalar. -/
def blockIndices (d : ℕ) : (Fin (blocks d) × Fin d) ↪ Fin (stepDim d) where
  toFun a := ⟨d + 1 + a.2.val * blocks d + a.1.val, by
    have h := (finProdFinEquiv (a.2, a.1)).isLt
    change a.1.val + blocks d * a.2.val < d * blocks d at h
    simpa [stepDim, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm]
      using Nat.add_lt_add_left h (d + 1)⟩
  inj' := by
    intro a b hab
    have h := congrArg (fun z : Fin (stepDim d) => z.val) hab
    change d + 1 + a.2.val * blocks d + a.1.val = d + 1 + b.2.val * blocks d + b.1.val at h
    have h' : finProdFinEquiv (a.2, a.1) = finProdFinEquiv (b.2, b.1) := by
      apply Fin.ext
      change a.1.val + blocks d * a.2.val = b.1.val + blocks d * b.2.val
      simpa only [Nat.mul_comm (blocks d)] using (show a.1.val + a.2.val * blocks d =
        b.1.val + b.2.val * blocks d by omega)
    exact congrArg Prod.swap (finProdFinEquiv.injective h')

/-- Proposition 2.2. The plus copy is block zero. -/
def standardCopies (d : ℕ) : Copies d (stepDim d) where
  minus := leftIndices d
  plus := (⟨fun i => (⟨0, by unfold blocks; omega⟩, i), fun _ _ h => congrArg Prod.snd h⟩ :
    Fin d ↪ Fin (blocks d) × Fin d).trans (blockIndices d)
  separate := by
    intro i j h
    have hval := congrArg (fun z : Fin (stepDim d) => z.val) h
    change i.val = d + 1 + j.val * blocks d + 0 at hval
    omega

/-- Proposition 2.2. The two auxiliary operators Uη and Y. -/
def uncoupled (t : MatrixOp d) (η : ℝ) : MatrixOp (stepDim d) :=
  corner ((standardCopies d).J false) t + corner (coordMap (blockIndices d)) (companion t η)

/-- The block-diagonal operator supported on the companion coordinates. -/
def selectorTarget (t : MatrixOp d) : MatrixOp (stepDim d) :=
  corner (coordMap (blockIndices d)) (blockDiagonal t)

/-- Proposition 2.2. The forward shift annihilates the last basis vector. -/
def forwardShift (D : ℕ) : MatrixOp D :=
  matrixOperator fun i j => if i.val = j.val + 1 then 1 else 0

/-- Proposition 2.2. The actual matrix S, in the chosen coordinate order. -/
def perturbed (t : MatrixOp d) (η κ : ℝ) : MatrixOp (stepDim d) :=
  uncoupled t η + (κ : ℂ) • forwardShift (stepDim d)

private theorem coord_basis' {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ↪ κ) (i : ι) : coordMap e (basisVector i) = basisVector (e i) := by
  classical
  simp [coordMap, sum_apply, basisVector, EuclideanSpace.proj, PiLp.single_apply]
private theorem coord_pull' {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : ι ↪ κ) (z : Vec κ) (i : ι) : (coordMap e).adjoint z i = z (e i) := by
  classical
  have hh := (coordMap e).adjoint_inner_right (basisVector i) z
  rw [coord_basis'] at hh
  simpa [basisVector, EuclideanSpace.inner_single_left] using hh
private theorem coord_push' {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : ι ↪ κ) (x : Vec ι) (i : κ) : coordMap e x i = ∑ j : ι, if e j = i then x j else 0 := by
  classical
  simp [coordMap, basisVector, sum_apply, EuclideanSpace.proj, Pi.single_apply, mul_ite, eq_comm]
private theorem coord_adj_self {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : ι ↪ κ) : (coordMap e).adjoint.comp (coordMap e) = 1 := by
  classical
  ext v i
  simp [coord_pull', coord_push']
private theorem coord_adj_disjoint {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq κ] (e : ι ↪ κ) (f : τ ↪ κ) (h : ∀ i j, f i ≠ e j) :
    (coordMap e).adjoint.comp (coordMap f) = 0 := by
  classical
  ext v i
  simp [coord_pull', coord_push', h]
private theorem coord_comp {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq κ] [DecidableEq τ] (e : ι ↪ κ) (f : κ ↪ τ) :
    (coordMap f).comp (coordMap e) = coordMap (e.trans f) := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  rw [← (EuclideanSpace.basisFun ι ℂ).sum_repr v]
  simp [show ∀ j, EuclideanSpace.basisFun ι ℂ j = basisVector j from EuclideanSpace.basisFun_apply
    ι ℂ, map_sum, map_smul, coord_basis']
private def blockZero (d : ℕ) : Fin d ↪ Fin (blocks d) × Fin d :=
  ⟨fun i => (⟨0, by unfold blocks; omega⟩, i), fun _ _ h => congrArg Prod.snd h⟩
private abbrev leftJ (d : ℕ) := coordMap (leftIndices d)
private abbrev fullJ (d : ℕ) := coordMap (blockIndices d)
private abbrev firstJ (d : ℕ) := coordMap (blockZero d)
private theorem first_full (d : ℕ) : (standardCopies d).J true = (fullJ d).comp (firstJ d) :=
  (coord_comp (blockZero d) (blockIndices d)).symm
private theorem disjoint_full (d : ℕ) :
    (leftJ d).adjoint.comp (fullJ d) = 0 ∧ (fullJ d).adjoint.comp (leftJ d) = 0 := by
  have h (i : Fin d) (j : Fin (blocks d) × Fin d) : leftIndices d i ≠ blockIndices d j := by
    intro hh; have he := congrArg Fin.val hh
    change i.val = d + 1 + j.2.val * blocks d + j.1.val at he
    omega
  exact ⟨coord_adj_disjoint _ _ (fun j i => (h i j).symm), coord_adj_disjoint _ _ h⟩

private def sumCorners (t : MatrixOp d) (b : Op ℂ (BlockSpace d)) : MatrixOp (stepDim d) :=
  corner (leftJ d) t + corner (fullJ d) b
private theorem corners_mul (t t' : MatrixOp d) (b b' : Op ℂ (BlockSpace d)) :
    sumCorners t b * sumCorners t' b' = sumCorners (t * t') (b * b') := by
  have hs₁ := coord_adj_self (leftIndices d)
  have hs₂ := coord_adj_self (blockIndices d)
  obtain ⟨hc₁,hc₂⟩ := disjoint_full d
  apply ContinuousLinearMap.ext
  intro x
  have hh₁ (y : K d) : (leftJ d).adjoint (leftJ d y) = y := DFunLike.congr_fun hs₁ y
  have hh₂ (y : BlockSpace d) : (fullJ d).adjoint (fullJ d y) = y := DFunLike.congr_fun hs₂ y
  have hz₁ (y : BlockSpace d) : (leftJ d).adjoint (fullJ d y) = 0 := DFunLike.congr_fun hc₁ y
  have hz₂ (y : K d) : (fullJ d).adjoint (leftJ d y) = 0 := DFunLike.congr_fun hc₂ y
  simp [sumCorners, corner, map_add, hh₁, hh₂, hz₁, hz₂]

private theorem corners_poly (t : MatrixOp d) (b : Op ℂ (BlockSpace d)) (h : ℂ[X])
  (hh : h.eval 0 = 0) :
    aeval (sumCorners t b) h = sumCorners (aeval t h) (aeval b h) := by
  have hex (p : ℂ[X]) : aeval (sumCorners t b) (X * p) =
      sumCorners (aeval t (X * p)) (aeval b (X * p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [mul_add, map_add, hp, hq]
      ext x i
      simp [sumCorners, corner]
      abel
    | monomial n z =>
      have hpow (k : ℕ) : sumCorners t b ^ (k+1) = sumCorners (t ^ (k+1)) (b ^ (k+1)) := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ _ (k+1), ih, corners_mul, ← pow_succ, ← pow_succ]
      simp only [map_mul, aeval_X, aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, mul_smul_comm, ← pow_succ', hpow]
      ext x i
      simp [sumCorners, corner, smul_add]
  obtain ⟨p,hp⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero h).trans hh)
  rw [hp]; exact hex p


private def origin (d : ℕ) : Fin (blocks d) := ⟨0, by unfold blocks; omega⟩
private def rows {d : ℕ} (a : Fin (blocks d)) (x : BlockSpace d) : K d :=
  WithLp.toLp 2 fun i => x (a,i)
private theorem first_row (x : BlockSpace d) : (firstJ d).adjoint x = rows (origin d) x := by
  apply PiLp.ext
  exact fun i => coord_pull' (blockZero d) x i
private theorem first_push (v : K d) (a : Fin (blocks d)) (i : Fin d) :
    firstJ d v (a,i) = if a = origin d then v i else 0 := by
  rw [firstJ, coord_push']
  change (∑ j, if (origin d, j) = (a,i) then v j else 0) = _
  by_cases h : a = origin d <;> simp [h, Ne.symm]
private theorem diag_row (t : MatrixOp d) (a : Fin (blocks d)) (x : BlockSpace d) :
    rows a (blockDiagonal t x) = t (rows a x) := by
  apply PiLp.ext; intro i
  rw [apply_eq_sum_entry]
  change (∑ j : Fin (blocks d) × Fin d, (if a = j.1 then entry t i j.2 else 0) * x j) = _
  simp [Fintype.sum_prod_type, rows, ite_mul, Finset.sum_ite_irrel, mul_comm]

private theorem subCorners (t : MatrixOp d) :
    (standardCopies d).alpha t = sumCorners t (corner (firstJ d) t) := by
  rw [Copies.alpha, Copies.dualBlock, first_full]
  simp [sumCorners, corner, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
    Copies.J]; rfl
private theorem diag_products (t : MatrixOp d) :
    corner (firstJ d) t * blockDiagonal t = corner (firstJ d) (t ^ 2) := by
  apply ContinuousLinearMap.ext; intro x
  change firstJ d (t ((firstJ d).adjoint (blockDiagonal t x))) = firstJ d ((t ^ 2)
    ((firstJ d).adjoint x))
  rw [first_row, diag_row, first_row, pow_two, mul_apply_eq_comp]

private theorem corner_sq (t : MatrixOp d) :
    corner (firstJ d) t * corner (firstJ d) t = corner (firstJ d) (t ^ 2) := by
  have hh (v : K d) : (firstJ d).adjoint (firstJ d v)
    = v := DFunLike.congr_fun (coord_adj_self (blockZero d)) v
  apply ContinuousLinearMap.ext; intro x
  simp [corner, pow_two, hh]

private theorem left_right_identity (t : MatrixOp d) :
    let c := standardCopies d
    let x := c.alpha t
    let Y := selectorTarget t
    x * Y = c.dualBlock 0 (t ^ 2) ∧ x ^ 2 - x * Y = c.dualBlock (t ^ 2) 0 := by
  have hy : selectorTarget t = sumCorners 0 (blockDiagonal t) := by ext x i; simp
    [selectorTarget, sumCorners, corner]
  have hplus (p : MatrixOp d) : (standardCopies d).dualBlock 0 p = sumCorners 0 (corner (firstJ d)
    p) := by
    rw [Copies.dualBlock, first_full]
    simp [sumCorners, corner, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      Copies.J]
  have hminus (p : MatrixOp d) : (standardCopies d).dualBlock p 0 = sumCorners p 0 := by
    ext x i; simp [Copies.dualBlock, sumCorners, corner, Copies.J]; rfl
  dsimp only
  rw [subCorners, hy, corners_mul, mul_zero, diag_products, hplus, pow_two (sumCorners ..),
    corners_mul,
    corner_sq, hminus, ← pow_two]
  exact ⟨rfl, by ext x i; simp [sumCorners, corner]⟩

local instance (d : ℕ) : NeZero (blocks d) := ⟨by unfold blocks; omega⟩
private def endCopy (d : ℕ) : Fin (blocks d) := ⟨blocks d - 1, by unfold blocks; omega⟩

private theorem next_index (j : Fin (blocks d)) :
    (j + 1).val = if j = endCopy d then 0 else j.val + 1 := by
  have hm : 2 ≤ blocks d := le_max_left _ _
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < blocks d)]
  split_ifs with h
  · subst j
    rw [show (endCopy d).val + 1 = blocks d by dsimp [endCopy]; omega, Nat.mod_self]
  · have hh : j.val ≠ blocks d - 1 := fun hh => h (Fin.ext hh)
    exact Nat.mod_eq_of_lt (by omega)

private theorem companion_coeff (t : MatrixOp d) (η : ℝ) (x : BlockSpace d)
    (a : Fin (blocks d)) (i : Fin d) :
    companion t η x (a,i) =
      (if a = origin d then t (rows (origin d) x) i else 0) +
      (if a = origin d then (η : ℂ) * t (rows (endCopy d) x) i else 0) +
      ∑ b : Fin (blocks d), if a.val = b.val + 1 then (η : ℂ) * x (b,i) else 0 := by
  have origin_iff (b : Fin (blocks d)) : b.val = 0 ↔ b = origin d := ⟨fun h => Fin.ext h,
    fun h => h ▸ rfl⟩
  have last_iff (b : Fin (blocks d)) : b.val + 1 = blocks d ↔ b = endCopy d := by
    constructor
    · intro h; apply Fin.ext; change _ = blocks d - 1; omega
    · rintro rfl; change blocks d - 1 + 1 = _; unfold blocks; omega
  change (∑ j : Fin (blocks d) × Fin d, ((_ + _) + _) * x j) = _
  rw [Fintype.sum_prod_type, apply_eq_sum_entry, apply_eq_sum_entry]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, origin_iff, last_iff,
    ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, rows, WithLp.ofLp_toLp]
  simp [← Finset.mul_sum, mul_assoc, mul_comm]

private theorem residual_row (t : MatrixOp d) (η : ℝ) (x : BlockSpace d) (b : Fin (blocks d)) :
    rows (b+1) ((companion t η - corner (firstJ d) t) x) =
      if b = endCopy d then (η : ℂ) • t (rows b x) else (η : ℂ) • rows b x := by
  apply PiLp.ext
  intro i
  change companion t η x (b+1,i) - firstJ d (t ((firstJ d).adjoint x)) (b+1,i) = _
  rw [first_row, first_push, companion_coeff]
  by_cases hb : b = endCopy d
  · have hz : b+1 = origin d := Fin.ext (by simp [next_index, hb, origin])
    rw [hz]; simp [hb, origin, PiLp.smul_apply]
  · have hv : (b+1).val = b.val + 1 := by simp [next_index, hb]
    have hz : b + 1 ≠ origin d := by
      intro equality
      have values := congrArg Fin.val equality
      rw [hv] at values
      simp [origin] at values
    simp [hz,hb,hv, rows, PiLp.smul_apply, Fin.val_inj]

private theorem rows_sq (x : BlockSpace d) :
    ‖x‖ ^ 2 = ∑ b : Fin (blocks d), ‖rows b x‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, rows]

private theorem residual_norm (t : MatrixOp d) (ht : ‖t‖ < 1) (η : ℝ) (hη : 0 < η) :
    ‖companion t η - corner (firstJ d) t‖ ≤ η := by
  apply ContinuousLinearMap.opNorm_le_bound _ hη.le
  intro x
  let V := companion t η - corner (firstJ d) t
  have he (b : Fin (blocks d)) : ‖rows (b+1) (V x)‖ ≤ η * ‖rows b x‖ := by
    change ‖rows (b+1) ((companion t η - corner (firstJ d) t) x)‖ ≤ _
    rw [residual_row]
    split_ifs
    · simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left ((t.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg
        _) ht.le)) hη.le
    · simp [norm_smul, abs_of_pos hη]
  have hs : ‖V x‖ ^ 2 ≤ (η * ‖x‖) ^ 2 := by
    rw [rows_sq (V x), mul_pow, rows_sq x, Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (blocks d))) (fun b => ‖rows b (V x)‖ ^ 2)]
    exact Finset.sum_le_sum fun b _ => (pow_le_pow_left₀ (norm_nonneg _) (he b)
      2).trans_eq (mul_pow ..)
  change ‖V x‖ ≤ η * ‖x‖
  nlinarith [mul_nonneg hη.le (norm_nonneg x), norm_nonneg (V x)]

private theorem coord_contraction {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : ι ↪ κ) : ‖coordMap e‖ ≤ 1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have hs : (coordMap e).adjoint (coordMap e v) = v := DFunLike.congr_fun (coord_adj_self e) v
  have hh := congrArg Complex.re ((coordMap e).adjoint_inner_right v (coordMap e v))
  rw [hs] at hh
  have hsq : ‖v‖ ^ 2 = ‖coordMap e v‖ ^ 2 := by simpa [inner_self_eq_norm_sq_to_K,
    ← Complex.ofReal_pow] using hh
  rw [one_mul]; nlinarith [norm_nonneg v, norm_nonneg (coordMap e v)]
private theorem corner_contract {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : ι ↪ κ) (T : Op ℂ (Vec ι)) : ‖corner (coordMap e) T‖ ≤ ‖T‖ := by
  classical
  have he := coord_contraction e
  have he' : ‖(coordMap e).adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map _).le.trans he
  calc
    _ ≤ ‖coordMap e‖ * ‖T.comp (coordMap e).adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖T‖ * ‖(coordMap e).adjoint‖) := mul_le_mul he (ContinuousLinearMap.opNorm_comp_le _
      _) (norm_nonneg _) zero_le_one
    _ ≤ _ := by rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg _) he'

/-- The diagonal selector of Proposition 2.2 is a contraction. -/
theorem selectorTarget_norm_le {t : MatrixOp d} (hn : ‖t‖ < 1) : ‖selectorTarget t‖ ≤ 1 := by
  apply (corner_contract (blockIndices d) (blockDiagonal t)).trans
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have hs : ‖blockDiagonal t x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [rows_sq (blockDiagonal t x), rows_sq x]
    apply Finset.sum_le_sum
    intro b _
    rw [diag_row]
    exact pow_le_pow_left₀ (norm_nonneg _) ((t.le_opNorm _).trans (mul_le_of_le_one_left
      (norm_nonneg _) hn.le)) _
  nlinarith [norm_nonneg x, norm_nonneg (blockDiagonal t x)]

/-- The residual companion shift has norm bounded by the coupling coefficient. -/
theorem uncoupled_close {t : MatrixOp d} (hn : ‖t‖ < 1) {η : ℝ} (hη : 0 < η) :
    ‖uncoupled t η - (standardCopies d).alpha t‖ ≤ η := by
  have he : uncoupled t η - (standardCopies d).alpha t =
      corner (fullJ d) (companion t η - corner (firstJ d) t) := by
    rw [subCorners]
    ext x i
    simp [uncoupled, sumCorners, corner, Copies.J, leftJ, fullJ, standardCopies]
  rw [he]
  exact (corner_contract _ _).trans (residual_norm t hn η hη)

/-- Proposition 2.2, proof. Evaluation on Uη and the two exact identities for x and Y. -/
theorem selector_identities {t : MatrixOp d} (ht : ‖t‖ < 1) {η : ℝ} (hη : 0 < η)
    {h : ℂ[X]} (hd : X ^ blocks d ∣ h) (hz : aeval t h = 0)
    (hB : aeval (companion t η) h = blockDiagonal t) :
    let c := standardCopies d
    let x := c.alpha t
    let Y := selectorTarget t
    aeval (uncoupled t η) h = Y ∧ ‖uncoupled t η - x‖ ≤ η ∧
      x * Y = c.dualBlock 0 (t ^ 2) ∧ x ^ 2 - x * Y = c.dualBlock (t ^ 2) 0 := by
  refine ⟨?_, uncoupled_close ht hη, left_right_identity t⟩
  have hh : h.eval 0 = 0 := by
    obtain ⟨q,rfl⟩ := hd
    simp [zero_pow (by unfold blocks; omega : blocks d ≠ 0)]
  change aeval (sumCorners t (companion t η)) h = _
  rw [corners_poly t _ h hh, hz, hB]
  ext x i
  simp [sumCorners, selectorTarget, corner, fullJ]

/-- Proposition 2.2, proof. The two polynomial selectors W₊ and W₋. -/
def wPlus (S : MatrixOp D) (h : ℂ[X]) := S * aeval S h
/-- The complementary selector obtained by subtracting the second selector from the square. -/
def wMinus (S : MatrixOp D) (h : ℂ[X]) := S ^ 2 - wPlus S h

/-- Proposition 2.2, proof. Polynomial approximation before normalization. -/
def patchRaw {t : MatrixOp d} (S : MatrixOp D) (h : ℂ[X]) (A B : idealBall t) :=
  aeval S (pRep A) * wMinus S h + aeval S (pRep B) * wPlus S h

/-- Proposition 2.2, proof. Substitute the exact coordinate blocks for the two selectors. -/
def patchBlocks {t : MatrixOp d} (c : Copies d D) (S : MatrixOp D) (A B : idealBall t) :=
  aeval S (pRep A) * c.dualBlock (t ^ 2) 0 + aeval S (pRep B) * c.dualBlock 0 (t ^ 2)

/-- §2, opening observation. Any polynomial in α(t) acts by the same polynomial on both copies. -/
theorem identical_on_copies {d D : ℕ} (c : Copies d D) (t : MatrixOp d) (p : ℂ[X]) (s : Bool) :
    (aeval (c.alpha t) p).comp (c.J s) = (c.J s).comp (aeval t p) := by
  have hcross (a b : Bool) (x : K d) :
      (c.J a).adjoint (c.J b x) = if a = b then x else 0 := by
    have h := DFunLike.congr_fun (copies_cross c a b) x
    by_cases hab : a = b <;> simpa [hab] using h
  have he (x : K d) : c.alpha t (c.J s x) = c.J s (t x) := by
    cases s <;> simp [Copies.alpha, Copies.dualBlock, corner, hcross]
  suffices hh : ∀ x : K d, (aeval (c.alpha t) p) (c.J s x) = c.J s ((aeval t p) x) from
    ContinuousLinearMap.ext hh
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a ih =>
    rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by rw [pow_succ', mul_left_comm]]
    intro x
    calc
      _ = c.alpha t ((aeval (c.alpha t) (C a * X ^ n)) (c.J s x)) := by rw [map_mul, aeval_X]; rfl
      _ = c.J s (t ((aeval t (C a * X ^ n)) x)) := by rw [ih, he]
      _ = _ := by
        conv_rhs => rw [map_mul, aeval_X]
        rfl

/-- Proposition 2.2, proof. Radial normalization in the operator norm. -/
def normalize (G : MatrixOp D) : MatrixOp D := ((max 1 ‖G‖)⁻¹ : ℝ) • G

private theorem matrix_on_basis {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : κ → ι → ℂ) (i : κ) (j : ι) : matrixOperator (Matrix.of M) (basisVector j) i = M i j := by
  change (Matrix.mulVec (Matrix.of M) (Pi.single j (1 : ℂ))) i = _
  simp

private theorem corner_support {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ↪ Fin D)
    (A : Op ℂ (Vec ι)) (i j : Fin D) :
    entry (corner (coordMap e) A) i j = 0 ∨
      ∃ (a b : ι), e a = i ∧ e b = j ∧ entry (corner (coordMap e) A) i j = A (basisVector b) a := by
  classical
  by_cases hj : ∃ b, e b = j
  · obtain ⟨b, rfl⟩ := hj
    have hap : (coordMap e).adjoint (basisVector (e b)) = basisVector b := by
      ext k
      simp [coord_pull', basisVector, PiLp.single_apply]
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      right
      exact ⟨a,b,rfl,rfl, by simp [entry, corner, hap, coord_push']⟩
    · left
      push Not at hi
      simp [entry, corner, coord_push', hi]
  · left
    push Not at hj
    have hap : (coordMap e).adjoint (basisVector j) = 0 := by
      ext k
      simp [coord_pull', basisVector, hj]
    simp [entry, corner, hap]

private theorem blockIndex_forward (a b : Fin (blocks d) × Fin d) (h : b.2 < a.2) :
    blockIndices d b < blockIndices d a := by
  change d + 1 + b.2.val * blocks d + b.1.val < d + 1 + a.2.val * blocks d + a.1.val
  have hb := b.1.isLt
  have h' := Nat.mul_le_mul_right (blocks d) (show b.2.val + 1 ≤ a.2.val from h)
  rw [Nat.add_mul, one_mul] at h'
  omega

private theorem raw_triangular {t : MatrixOp d} (ht : Triangular t) {η : ℝ} (hη : 0 ≤ η) :
    (∀ i j, 0 ≤ entry (uncoupled t η) i j) ∧
    ∀ i j, i ≤ j → entry (uncoupled t η) i j = 0 := by
  have left (i j : Fin (stepDim d)) :
      0 ≤ entry (corner (coordMap (leftIndices d)) t) i j ∧
      (i ≤ j → entry (corner (coordMap (leftIndices d)) t) i j = 0) := by
    rcases corner_support (leftIndices d) t i j with h | ⟨a,b,rfl,rfl,h⟩
    · simp [h]
    · rw [h]; exact ⟨ht.nonnegative a b, fun hab => ht.lower _ _ hab⟩
  have right (i j : Fin (stepDim d)) :
      0 ≤ entry (corner (coordMap (blockIndices d)) (companion t η)) i j ∧
      (i ≤ j → entry (corner (coordMap (blockIndices d)) (companion t η)) i j = 0) := by
    rcases corner_support (blockIndices d) (companion t η) i j with h | ⟨a,b,rfl,rfl,h⟩
    · simp [h]
    · rw [h]
      rw (transparency := .default) [companion, matrix_on_basis]
      constructor
      · apply add_nonneg
        · apply add_nonneg
          · split <;> first | exact ht.nonnegative _ _ | exact le_rfl
          · split
            · exact mul_nonneg (Complex.zero_le_real.mpr hη) (ht.nonnegative _ _)
            · exact le_rfl
        · split <;> first | exact Complex.zero_le_real.mpr hη | exact le_rfl
      · intro hij
        have hle : a.2 ≤ b.2 := le_of_not_gt fun h => (not_lt_of_ge hij) (blockIndex_forward a b h)
        have hnot : ¬ (a.1.val = b.1.val + 1 ∧ a.2 = b.2) := by
          rintro ⟨hq, hp⟩
          change d + 1 + a.2.val * blocks d + a.1.val ≤ d + 1 + b.2.val * blocks d + b.1.val at hij
          rw [hp, hq] at hij
          omega
        simp [ht.lower _ _ hle, hnot]
        rfl
  have hu (i j) : entry (uncoupled t η) i j =
      entry (corner (coordMap (leftIndices d)) t) i j +
      entry (corner (coordMap (blockIndices d)) (companion t η)) i j := rfl
  exact ⟨fun i j => (hu i j).symm ▸ add_nonneg (left i j).1 (right i j).1,
    fun i j hij => by rw [hu, (left i j).2 hij, (right i j).2 hij, add_zero]⟩

private theorem forward_entry (i j : Fin D) :
    entry (forwardShift D) i j = if i.val = j.val + 1 then 1 else 0 :=
  matrix_on_basis (fun i j : Fin D => if i.val = j.val + 1 then 1 else 0) i j

private theorem forward_norm (D : ℕ) : ‖forwardShift D‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  cases D with
  | zero => simp
  | succ D =>
    have hzero : (forwardShift (D+1) v) 0 = 0 := by
      rw [apply_eq_sum_entry]
      simp [forward_entry]
    have hsucc (i : Fin D) : (forwardShift (D+1) v) i.succ = v i.castSucc := by
      rw [apply_eq_sum_entry]
      simp only [forward_entry, Fin.val_succ, Nat.add_right_cancel_iff,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i.castSucc]
      · simp
      · intro j _ hj
        simp [show i.val ≠ j.val from fun he => hj (Fin.ext he.symm)]
      · simp
    rw [Fin.sum_univ_succ (fun i => ‖(forwardShift (D+1) v) i‖ ^ 2),
      Fin.sum_univ_castSucc (fun i => ‖v i‖ ^ 2)]
    simp [hzero, hsucc]

/-- The small forward shift makes every first-subdiagonal entry positive. -/
theorem perturbed_triangular_close {t : MatrixOp d} (ht : Triangular t) (hn : ‖t‖ < 1)
    {η κ : ℝ} (hκ : 0 < κ) (hκη : κ ≤ η) :
    Triangular (perturbed t η κ) ∧ ‖perturbed t η κ - (standardCopies d).alpha t‖ ≤ 2 * η := by
  have hη := hκ.trans_le hκη
  have hu := raw_triangular ht hη.le
  have he (i j : Fin (stepDim d)) : entry (perturbed t η κ) i j =
      entry (uncoupled t η) i j + (κ : ℂ) * (if i.val = j.val + 1 then 1 else 0) := by
    change entry (uncoupled t η) i j + (κ : ℂ) * entry (forwardShift _) i j = _
    rw [forward_entry]
  have hs : Triangular (perturbed t η κ) := by
    constructor
    · intro i j
      rw [he]; apply add_nonneg (hu.1 i j)
      split <;> simp [hκ.le]
    · intro i j hij
      have notNext : i.val ≠ j.val + 1 := by
        change i.val ≤ j.val at hij
        omega
      rw [he, hu.2 i j hij, ite_eq_right notNext]
      simp
    · intro i j hij
      rw [he, ite_eq_left hij, mul_one]
      exact add_pos_of_nonneg_of_pos (hu.1 i j) (Complex.zero_lt_real.mpr hκ)
  refine ⟨hs, ?_⟩
  have hclose := uncoupled_close hn hη
  have hnorm : ‖(κ : ℂ) • forwardShift (stepDim d)‖ ≤ κ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    exact (mul_le_mul_of_nonneg_left (forward_norm _) hκ.le).trans_eq (mul_one _)
  rw [perturbed, add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith)

section

variable {h : ℂ[X]}

theorem wPlus_mem (S : MatrixOp D) (hd : X ^ blocks d ∣ h) : wPlus S h ∈ squareIdeal S := by
  obtain ⟨q,hq⟩ := (pow_dvd_pow X (show 1 ≤ blocks d by unfold blocks; omega)).trans hd
  refine ⟨q, ?_⟩
  change S ^ 2 * aeval S q = S * aeval S h
  rw [hq]
  simp [pow_two, mul_assoc]

theorem wMinus_mem (S : MatrixOp D) (hd : X ^ blocks d ∣ h) : wMinus S h ∈ squareIdeal S := by
  have hh : S ^ 2 ∈ squareIdeal S := ⟨1, by change S ^ 2 * aeval S 1 = S ^ 2; simp⟩
  exact (squareIdeal S).sub_mem hh (wPlus_mem S hd)

private theorem mul_square_mem (S : MatrixOp D) (p : ℂ[X])
  {Y : MatrixOp D} (hY : Y ∈ squareIdeal S) :
    aeval S p * Y ∈ squareIdeal S := by
  obtain ⟨q,hq⟩ := hY
  change S ^ 2 * aeval S q = Y at hq
  refine ⟨p*q, ?_⟩
  change S ^ 2 * aeval S (p*q) = aeval S p * Y
  have hc : S ^ 2 * aeval S p = aeval S p * S ^ 2 := by
    have hx : aeval S ((X : ℂ[X]) ^ 2) = S ^ 2 := by rw [map_pow, aeval_X]
    have he := congrArg (aeval (R := ℂ) S) (mul_comm ((X : ℂ[X]) ^ 2) p)
    simpa only [map_mul, hx] using he
  rw [← hq, map_mul, ← mul_assoc, hc, mul_assoc]

theorem patchRaw_mem {t : MatrixOp d} (S : MatrixOp D) (hd : X ^ blocks d ∣ h) (A B : idealBall t) :
    patchRaw S h A B ∈ squareIdeal S :=
  (squareIdeal S).add_mem (mul_square_mem S _ (wMinus_mem S hd))
    (mul_square_mem S _ (wPlus_mem S hd))

theorem normalize_norm_le (G : MatrixOp D) : ‖normalize G‖ ≤ 1 := by
  have hc : 0 < max 1 ‖G‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [normalize, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
  exact (mul_le_mul_of_nonneg_left (le_max_right 1 ‖G‖)
    (inv_nonneg.mpr hc.le)).trans_eq (inv_mul_cancel₀ hc.ne')

theorem normalize_patch_mem {t : MatrixOp d} (S : MatrixOp D) (hd : X ^ blocks d ∣ h)
  (A B : idealBall t) :
    normalize (patchRaw S h A B) ∈ idealBall S := by
  refine ⟨normalize_norm_le _, ?_⟩
  exact (squareIdeal S).smul_mem (((max 1 ‖patchRaw S h A B‖)⁻¹ : ℝ) : ℂ) (patchRaw_mem S hd A B)

theorem normalize_estimate (G F : MatrixOp D) (hF : ‖F‖ ≤ 1) :
    ‖normalize G - F‖ ≤ 2 * ‖G - F‖ := by
  by_cases hg : ‖G‖ ≤ 1
  · rw [normalize, max_eq_left hg, inv_one, one_smul]
    linarith [norm_nonneg (G-F)]
  · have hn : 1 < ‖G‖ := lt_of_not_ge hg
    have hp : 0 < ‖G‖ := zero_lt_one.trans hn
    have hi : ‖G‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn.le
    have hsep : ‖normalize G - G‖ = ‖G‖ - 1 := by
      change ‖((max 1 ‖G‖)⁻¹ : ℝ) • G - G‖ = _
      have he := sub_smul (‖G‖⁻¹ : ℝ) 1 G
      rw [one_smul] at he
      rw [max_eq_right hn.le, ← he, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hi), neg_sub, sub_mul, one_mul, inv_mul_cancel₀ hp.ne']
    have hh := dist_triangle (normalize G) G F
    simp only [dist_eq_norm] at hh
    rw [hsep] at hh
    linarith [norm_sub_norm_le G F]

end

private theorem shifted_selector {t : MatrixOp d} {η : ℝ} (hη : 0 < η) {h : ℂ[X]}
    (he : aeval (uncoupled t η) h = selectorTarget t) :
    ∃ κ > 0, κ ≤ η ∧ ‖aeval (perturbed t η κ) h - selectorTarget t‖ ≤ η := by
  have hc : Continuous (fun κ : ℝ => perturbed t η κ) := by
    unfold perturbed
    fun_prop
  have hc' := (h.continuous_aeval.comp hc).continuousAt (x := 0)
  obtain ⟨ε,hε,hball⟩ := Metric.tendsto_nhds_nhds.mp hc' η hη
  let κ := min η (ε / 2)
  have hk : 0 < κ := lt_min hη (half_pos hε)
  refine ⟨κ, hk, min_le_left .., ?_⟩
  have hlt : κ < ε := (min_le_right ..).trans_lt (half_lt_self hε)
  have hb := hball (x := κ) (by simpa [Real.dist_eq, abs_of_pos hk] using hlt)
  simpa [Function.comp_def, dist_eq_norm, perturbed, he] using hb.le

private theorem selector_errors {S x Y a b : MatrixOp D} {η : ℝ} (h : ℂ[X])
    (hs : ‖S‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    (he : ‖aeval S h - Y‖ ≤ η) (hclose : ‖S - x‖ ≤ 2 * η)
    (hb : x * Y = b) (ha : x ^ 2 - x * Y = a) :
    ‖wPlus S h - b‖ ≤ 3 * η ∧ ‖wMinus S h - a‖ ≤ 7 * η := by
  have hp : ‖wPlus S h - b‖ ≤ 3 * η := by
    rw [← hb, show wPlus S h - x * Y = S * (aeval S h - Y) + (S-x)*Y by
      unfold wPlus; rw [mul_sub, sub_mul]; abel]
    apply (norm_add_le ..).trans
    have h₁ := (norm_mul_le S (aeval S h - Y)).trans
      (mul_le_mul hs he (norm_nonneg _) zero_le_one)
    have h₂ := (norm_mul_le (S-x) Y).trans
      (mul_le_mul hclose hy (norm_nonneg _) (by linarith [norm_nonneg (S-x)]))
    linarith
  refine ⟨hp, ?_⟩
  have hsq := power_estimate S x hs hx 2
  rw [← ha, ← hb] at *
  rw [show wMinus S h - (x^2-x*Y) = (S^2-x^2)-(wPlus S h-x*Y) by unfold wMinus; abel]
  apply (norm_sub_le ..).trans
  norm_num at hsq
  linarith

private theorem patch_exact {t : MatrixOp d} (ht : Triangular t) (c : Copies d D)
    (A B : idealBall t) : patchBlocks c (c.alpha t) A B = c.dualBlock A.val B.val := by
  have hrep (Q : idealBall t) : aeval t (pRep Q) * t ^ 2 = Q.val := by
    have ⟨_,hev,hq,_,_⟩ := representative_spec ht Q
    rw [hq, mul_comm, map_mul, map_pow, aeval_X] at hev
    exact hev
  have hj (Q : idealBall t) (s : Bool) (v : K d) :
      aeval (c.alpha t) (pRep Q) (c.J s v) = c.J s ((aeval t (pRep Q)) v) :=
    DFunLike.congr_fun (identical_on_copies c t (pRep Q) s) v
  have hr (Q : idealBall t) (v : K d) :
      aeval t (pRep Q) ((t ^ 2) v) = Q.val v := DFunLike.congr_fun (hrep Q) v
  apply ContinuousLinearMap.ext; intro z
  simp only [patchBlocks, Copies.dualBlock, corner, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, add_zero, zero_add, add_apply, mul_apply_eq_comp,
    ContinuousLinearMap.comp_apply, hj, hr]

private theorem patch_errors {t : MatrixOp d} (ht : Triangular t) (c : Copies d D)
    (S : MatrixOp D) (h : ℂ[X]) {η : ℝ} (hs : ‖S‖ ≤ 1) (hn : ‖t‖ ≤ 1)
    (hclose : ‖S - c.alpha t‖ ≤ 2 * η)
    (hp : ‖wPlus S h - c.dualBlock 0 (t ^ 2)‖ ≤ 3 * η)
    (hm : ‖wMinus S h - c.dualBlock (t ^ 2) 0‖ ≤ 7 * η) (A B : idealBall t) :
    ‖patchRaw S h A B - patchBlocks c S A B‖ ≤ 10 * polyBound t * η ∧
    ‖patchBlocks c S A B - c.dualBlock A.val B.val‖ ≤ 4 * polyBound t * η ∧
    ‖patchRaw S h A B - c.dualBlock A.val B.val‖ ≤ 14 * polyBound t * η := by
  let x := c.alpha t
  let L := polyBound t
  let a := c.dualBlock (t^2) 0
  let b := c.dualBlock 0 (t^2)
  have hx : ‖x‖ ≤ 1 := by simpa [x, Copies.alpha, dualBlock_norm] using hn
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left ..)
  have hη : 0 ≤ η := by linarith [norm_nonneg (S-c.alpha t)]
  have hsquare : ‖t^2‖ ≤ 1 := by
    rw [pow_two]
    exact (norm_mul_le ..).trans (by nlinarith [mul_le_mul hn hn (norm_nonneg t) zero_le_one])
  have ha : ‖a‖ ≤ 1 := by simp [a, dualBlock_norm, hsquare]
  have hb : ‖b‖ ≤ 1 := by simp [b, dualBlock_norm, hsquare]
  have hpoly (Q : idealBall t) := polynomial_estimates ht Q S x hs hx
  have hdiff (Q : idealBall t) : ‖aeval S (pRep Q) - aeval x (pRep Q)‖ ≤ L*(2*η) :=
    ((le_max_left ..).trans (hpoly Q).2.2).trans (mul_le_mul_of_nonneg_left hclose hL)
  have h₁ : ‖patchRaw S h A B - patchBlocks c S A B‖ ≤ 10 * L * η := by
    rw [show patchRaw S h A B - patchBlocks c S A B =
      aeval S (pRep A) * (wMinus S h - a) + aeval S (pRep B) * (wPlus S h - b) by
        unfold patchRaw patchBlocks; rw [mul_sub,mul_sub]; dsimp [a,b]; abel]
    apply (norm_add_le ..).trans
    have hh := (norm_mul_le (aeval S (pRep A)) (wMinus S h - a)).trans
      (mul_le_mul (hpoly A).2.1 hm (norm_nonneg _) hL)
    have hh' := (norm_mul_le (aeval S (pRep B)) (wPlus S h - b)).trans
      (mul_le_mul (hpoly B).2.1 hp (norm_nonneg _) hL)
    linarith
  have h₂ : ‖patchBlocks c S A B - c.dualBlock A.val B.val‖ ≤ 4 * L * η := by
    rw [← patch_exact ht c A B, show patchBlocks c S A B - patchBlocks c (c.alpha t) A B =
        (aeval S (pRep A) - aeval x (pRep A)) * a + (aeval S (pRep B) - aeval x (pRep B)) * b by
          unfold patchBlocks; rw [sub_mul,sub_mul]; dsimp [a,b,x]; abel]
    apply (norm_add_le ..).trans
    have hh := (norm_mul_le _ a).trans (mul_le_mul (hdiff A) ha (norm_nonneg _) (by positivity))
    have hh' := (norm_mul_le _ b).trans (mul_le_mul (hdiff B) hb (norm_nonneg _) (by positivity))
    linarith
  refine ⟨h₁,h₂,?_⟩
  have htri := norm_sub_le_norm_sub_add_norm_sub (patchRaw S h A B) (patchBlocks c S A B)
    (c.dualBlock A.val B.val)
  linarith

/-- Proposition 2.2, proof. The choices of η, hη and κ, and the 3η, 7η and 28Lη estimates. -/
theorem perturbation_parameters {t : MatrixOp d} (ht : Triangular t) (hn : ‖t‖ < 1)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    ∃ η > 0, ∃ h : ℂ[X], ∃ κ > 0,
      let S := perturbed t η κ
      let c := standardCopies d
      2 * η < min δ (1 - ‖t‖) ∧ 28 * polyBound t * η ≤ γ ∧ κ ≤ η ∧
        X ^ blocks d ∣ h ∧ aeval t h = 0 ∧ aeval (companion t η) h = blockDiagonal t ∧
        ‖aeval S h - selectorTarget t‖ ≤ η ∧ Triangular S ∧ ‖S‖ < 1 ∧ ‖S - c.alpha t‖ ≤ 2 * η ∧
        wPlus S h ∈ squareIdeal S ∧ wMinus S h ∈ squareIdeal S ∧
        ‖wPlus S h - c.dualBlock 0 (t ^ 2)‖ ≤ 3 * η ∧
        ‖wMinus S h - c.dualBlock (t ^ 2) 0‖ ≤ 7 * η ∧
        ∀ A B : idealBall t,
          let G := patchRaw S h A B
          ‖G - patchBlocks c S A B‖ ≤ 10 * polyBound t * η ∧
          ‖patchBlocks c S A B - c.dualBlock A.val B.val‖ ≤ 4 * polyBound t * η ∧
          ‖G - c.dualBlock A.val B.val‖ ≤ 14 * polyBound t * η ∧
          normalize G ∈ idealBall S ∧
          ‖normalize G - c.dualBlock A.val B.val‖ ≤ 28 * polyBound t * η := by
  let L := polyBound t
  let m := min δ (1 - ‖t‖)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  have hden : 0 < 28 * L := by positivity
  have hm : 0 < m := lt_min hδ (sub_pos.mpr hn)
  obtain ⟨η,hη,hsmall⟩ := exists_between (lt_min (half_pos hm) (div_pos hγ hden))
  have hmargin : 2*η < m := by linarith [lt_of_lt_of_le hsmall (min_le_left ..)]
  have hcost : 28*L*η ≤ γ := by
    have := (lt_div_iff₀ hden).mp (lt_of_lt_of_le hsmall (min_le_right ..))
    linarith
  obtain ⟨h, hd, hz, hB⟩ := companion_polynomial (triangular_minpoly ht).1 hη
  obtain ⟨hsel, _, hplus, hminus⟩ := selector_identities hn hη hd hz hB
  obtain ⟨κ,hκ,hκη,he⟩ := shifted_selector hη hsel
  let c := standardCopies d
  let S := perturbed t η κ
  obtain ⟨htri,hclose⟩ := perturbed_triangular_close ht hn hκ hκη
  have hx : ‖c.alpha t‖ = ‖t‖ := by simp [Copies.alpha, dualBlock_norm]
  have hs : ‖S‖ < 1 := by
    have hdif := norm_sub_norm_le S (c.alpha t)
    rw [hx] at hdif
    change ‖S - c.alpha t‖ ≤ 2 * η at hclose
    linarith [hmargin.trans_le (min_le_right ..)]
  have ⟨hp,hm'⟩ := selector_errors h hs.le (hx.trans_lt hn).le (selectorTarget_norm_le hn)
    he hclose hplus hminus
  refine ⟨η,hη,h,κ,hκ,hmargin,hcost,hκη,hd,hz,hB,he,htri,hs,hclose,
    wPlus_mem S hd,wMinus_mem S hd,hp,hm',?_⟩
  intro A B
  obtain ⟨h₁,h₂,h₃⟩ := patch_errors ht c S h hs.le hn.le hclose hp hm' A B
  have hD : ‖c.dualBlock A.val B.val‖ ≤ 1 := by
    rw [dualBlock_norm]; exact max_le A.property.1 B.property.1
  refine ⟨h₁,h₂,h₃,normalize_patch_mem S hd A B,?_⟩
  have hnormal := normalize_estimate (patchRaw S h A B) (c.dualBlock A.val B.val) hD
  linarith

/-- Proposition 2.2, proof. The tail ideal interpolates the plus component of w exactly. -/
theorem mixing_interpolation {S : MatrixOp (stepDim d)} (hS : Triangular S)
    {v w : K (stepDim d)} (hv : (((standardCopies d).J false).adjoint v) ≠ 0) :
    ∃ A ∈ squareIdeal S, A v = (standardCopies d).J true (((standardCopies d).J true).adjoint w)
      := by
  classical
  have hex : ∃ i : Fin d, v ((leftIndices d) i) ≠ 0 := by
    by_contra! h
    apply hv
    exact PiLp.ext (fun j => (coordMap_pull (leftIndices d) v j).trans (h j))
  obtain ⟨i, hi⟩ := hex
  let supp := Finset.univ.filter fun j => v j ≠ 0
  have his : leftIndices d i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  let r := supp.min' ⟨_, his⟩
  have hr : r ∈ supp := supp.min'_mem _
  have hfirst : FirstAt v r := by
    refine ⟨(Finset.mem_filter.mp hr).2, ?_⟩
    intro j hj
    by_contra hj'
    exact (not_le_of_gt hj) (supp.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩))
  have hr_bound : r.val ≤ i.val := Fin.le_def.mp (supp.min'_le _ his)
  let c := standardCopies d
  let y := (c.J true).adjoint w
  have goal_mem : c.J true y ∈ Submodule.span ℂ
      (basisVector '' {j : Fin (stepDim d) | r.val + 2 ≤ j.val}) := by
    change (coordMap c.plus y) ∈ _
    rw [coordMap, sum_apply]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨c.plus j, ?_, rfl⟩
    change r.val + 2 ≤ d + 1 + j.val * blocks d + 0
    omega
  rw [← SetLike.mem_coe, ← tail_space hS hfirst] at goal_mem
  exact goal_mem

/-- Proposition 2.2, proof. The maximum over the compact ball as a function of the pair. -/
def mixingScore (S : MatrixOp D) (v w : K D) : ℝ :=
  sSup (Set.range fun A : idealBall S => (inner ℂ (A.val v) w).re)

/-- Proposition 2.2, proof. The minimum used for μ when the test set is nonempty. -/
def mixingMinimum (c : Copies d D) (S : MatrixOp D) : ℝ :=
  sInf ((fun p : K D × K D => mixingScore S p.1 p.2) '' {p | TestPair c p.1 p.2})

/-- Proposition 2.2, proof. Attainment, continuity, compactness of the test set and positivity. -/
theorem mixingScore_spec {S : MatrixOp (stepDim d)} (hS : Triangular S) :
    Continuous (fun p : K (stepDim d) × K (stepDim d) => mixingScore S p.1 p.2) ∧
    IsCompact {p : K (stepDim d) × K (stepDim d) | TestPair (standardCopies d) p.1 p.2} ∧
    (0 < d → 0 < mixingMinimum (standardCopies d) S ∧
      IsLeast ((fun p : K (stepDim d) × K (stepDim d) => mixingScore S p.1 p.2) ''
        {p | TestPair (standardCopies d) p.1 p.2}) (mixingMinimum (standardCopies d) S)) ∧
    ∀ v w, IsGreatest (Set.range fun A : idealBall S => (inner ℂ (A.val v) w).re)
      (mixingScore S v w) ∧ (TestPair (standardCopies d) v w → 0 < mixingScore S v w) := by
  classical
  let c := standardCopies d
  let F (p : K (stepDim d) × K (stepDim d)) (A : MatrixOp (stepDim d)) :=
    (inner ℂ (A p.1) p.2).re
  have hc : Continuous (Function.uncurry F) :=
    Complex.continuous_re.comp
      ((continuous_snd.clm_apply continuous_fst.fst).inner continuous_fst.snd)
  have hball := (ideal_compact hS).1
  have h0 : (0 : MatrixOp (stepDim d)) ∈ idealBall S := ⟨by simp, (squareIdeal S).zero_mem⟩
  have himg (v w : K (stepDim d)) : F (v, w) '' idealBall S =
      Set.range fun A : idealBall S => (inner ℂ (A.val v) w).re := by
    ext z; constructor
    · rintro ⟨A, hA, rfl⟩; exact ⟨⟨A, hA⟩, rfl⟩
    · rintro ⟨A, rfl⟩; exact ⟨A, A.property, rfl⟩
  have hcscore : Continuous (fun p : K (stepDim d) × K (stepDim d) => mixingScore S p.1 p.2) := by
    convert hball.continuous_sSup (f := F) hc using 1
    ext p
    rw [mixingScore, ← himg]
  let K₀ := {p : K (stepDim d) × K (stepDim d) | TestPair c p.1 p.2}
  have hclosed : IsClosed K₀ := by
    exact (isClosed_le (continuous_fst (X := K (stepDim d))
      (Y := K (stepDim d))).norm continuous_const).inter
      ((isClosed_le (continuous_snd (X := K (stepDim d))
        (Y := K (stepDim d))).norm continuous_const).inter
        ((isClosed_le continuous_const (((c.J false).adjoint.continuous.comp
          continuous_fst).norm)).inter
        (isClosed_le continuous_const (((c.J true).adjoint.continuous.comp continuous_snd).norm))))
  have hcompact : IsCompact K₀ := ((isCompact_closedBall (0 : K (stepDim d)) 2).prod
    (isCompact_closedBall (0 : K (stepDim d)) 2)).of_isClosed_subset hclosed
      (fun p hp => ⟨by simpa [Metric.mem_closedBall] using hp.1,
        by simpa [Metric.mem_closedBall] using hp.2.1⟩)
  have attained (v w : K (stepDim d)) : IsGreatest
      (Set.range fun A : idealBall S => (inner ℂ (A.val v) w).re) (mixingScore S v w) := by
    have cf : Continuous (F (v,w)) := hc.comp (.prodMk_right _)
    obtain ⟨A, hA, he, hm⟩ := hball.exists_sSup_image_eq_and_ge ⟨0,h0⟩ cf.continuousOn
    change IsGreatest _ (sSup _)
    rw [← himg, he]
    exact ⟨⟨A,hA,rfl⟩, fun _ ⟨B,hB,e⟩ => e ▸ hm B hB⟩
  have hpos (v w : K (stepDim d)) (hp : TestPair c v w) : 0 < mixingScore S v w := by
    obtain ⟨A,hA,hAv⟩ := mixing_interpolation hS (w := w) (v := v) (by
      intro hz; have := hp.2.2.1; rw [hz, norm_zero] at this; norm_num at this)
    let r : ℝ := (max 1 ‖A‖)⁻¹
    have hr : 0 < r := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    let B : MatrixOp (stepDim d) := (r : ℂ) • A
    have hB : B ∈ idealBall S := by
      refine ⟨?_, (squareIdeal S).smul_mem _ hA⟩
      rw [show ‖B‖ = r * ‖A‖ by simp [B, norm_smul, abs_of_pos hr]]
      exact (mul_le_mul_of_nonneg_left (le_max_right 1 ‖A‖)
        hr.le).trans_eq (inv_mul_cancel₀ (ne_of_gt (by positivity : 0 < max 1 ‖A‖)))
    apply lt_of_lt_of_le _ ((attained v w).2 ⟨⟨B,hB⟩,rfl⟩)
    have hn : 0 < ‖(c.J true).adjoint w‖ := lt_of_lt_of_le (by norm_num) hp.2.2.2
    change 0 < (inner ℂ ((r : ℂ) • A v) w).re
    rw [inner_smul_left, hAv, ← (c.J true).adjoint_inner_right]
    simpa [c, inner_self_eq_norm_sq_to_K, Complex.mul_re,
      ← Complex.ofReal_pow] using mul_pos hr (sq_pos_of_pos hn)
  refine ⟨hcscore, hcompact, ?_, fun v w => ⟨attained v w, hpos v w⟩⟩
  intro hd
  let i : Fin d := ⟨0,hd⟩
  let v := basisVector i
  have hv : ‖v‖ = 1 := by simp [v, basisVector]
  have hJ (b : Bool) : ‖c.J b v‖ = 1 := by
    cases b <;> change ‖coordMap _ (basisVector i)‖ = 1 <;> rw [coordMap_basis]
      <;> simp [basisVector]
  have hJJ (b : Bool) : (c.J b).adjoint (c.J b v) = v := by
    have hh := DFunLike.congr_fun (copies_cross c b b) v
    simpa using hh
  have hne : K₀.Nonempty := ⟨(c.J false v, c.J true v), by
    change TestPair c (c.J false v) (c.J true v); simp [TestPair, hJ, hJJ, hv]; norm_num⟩
  obtain ⟨p,hp,he,hm⟩ := hcompact.exists_sInf_image_eq_and_le hne hcscore.continuousOn
  change 0 < sInf _ ∧ IsLeast _ (sInf _)
  rw [he]
  exact ⟨hpos _ _ hp, ⟨⟨p,hp,rfl⟩, fun _ ⟨q,hq,e⟩ => e ▸ hm q hq⟩⟩

/-- Proposition 2.2, proof. Compactness makes the strictly positive maximum uniform. -/
theorem uniform_mixing {S : MatrixOp (stepDim d)} (hS : Triangular S) :
    ∃ μ > 0, ∀ v w, TestPair (standardCopies d) v w →
      ∃ A ∈ idealBall S, μ ≤ (inner ℂ (A v) w).re := by
  classical
  obtain ⟨hc, hK, _, hs⟩ := mixingScore_spec hS
  let K₀ := {p : K (stepDim d) × K (stepDim d) | TestPair (standardCopies d) p.1 p.2}
  by_cases hne : K₀.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    refine ⟨_, (hs x.1 x.2).2 hx, ?_⟩
    intro v w hvw
    obtain ⟨A, hA⟩ := (hs v w).1.1
    exact ⟨A.val, A.property, (hmin (show (v, w) ∈ K₀ from hvw)).trans_eq hA.symm⟩
  · exact ⟨1, zero_lt_one, fun v w hvw => (hne ⟨(v, w), hvw⟩).elim⟩

/-- Proposition 2.2, constructive choice of enlargement used in §3. -/
theorem standard_step {t : MatrixOp d} (ht : Triangular t) (hn : ‖t‖ < 1)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    ∃ η > 0, ∃ κ > 0, ∃ μ, StepBounds (standardCopies d) t (perturbed t η κ) δ γ μ := by
  obtain ⟨η, hη, h, κ, hκ, hdata⟩ := perturbation_parameters ht hn hδ hγ
  obtain ⟨hsmall, hγ', _, _, _, _, _, hS, hnorm, hclose, _, _, _, _, hlift⟩ := hdata
  obtain ⟨μ, hμ, hmix⟩ := uniform_mixing hS
  refine ⟨η, hη, κ, hκ, μ, hS, hμ, hnorm, hclose.trans (lt_min_iff.mp hsmall).1.le, ?_, hmix⟩
  intro A hA B hB
  obtain ⟨_, _, _, hmem, herr⟩ := hlift ⟨A, hA⟩ ⟨B, hB⟩
  exact ⟨_, hmem, herr.trans hγ'⟩

/-- Proposition 2.2 as stated, allowing any dimension and coordinate inclusions. -/
theorem two_copies_step {t : MatrixOp d} (ht : Triangular t) (hn : ‖t‖ < 1)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    ∃ D, ∃ c : Copies d D, ∃ S μ, StepBounds c t S δ γ μ := by
  obtain ⟨η, _, κ, _, μ, h⟩ := standard_step ht hn hδ hγ
  exact ⟨_, _, _, μ, h⟩

end PositiveInvariantSubspace

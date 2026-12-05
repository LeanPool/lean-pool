/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109SubdivisionContinuity

/-! The old-control entries of the physical subdivision have continuous
extensions at zero scale, preserving the ordered transfer and the actual
current and potential brackets for every control that was carried forward. -/

@[expose] public section

open Matrix C109SubdivisionMatrix C109SubdivisionContinuity
open C109IsolatedIncidence (δ)
open CXS61.PhysicalRankOne

namespace C109MarkedChart

noncomputable section

variable {H I : Type*} [Fintype H] [DecidableEq H] [DecidableEq I]

/-- The original controlled columns and rate rows. The marked edge has two
hidden endpoints, so there is no root rate component in its row. -/
structure Marked (H I : Type*) where
  /-- The old killed matrix with the marked edge contribution removed. -/
  S₀ : Matrix H H ℝ
  /-- The source endpoint of the marked edge in the chosen orientation. -/
  u : H
  /-- The target endpoint of the marked edge in the chosen orientation. -/
  v : H
  /-- The old forward rate from `u` to `v`. -/
  a : ℝ
  /-- The old reverse rate from `v` to `u`. -/
  b : ℝ
  /-- The injection vector from the root into the old hidden states. -/
  inj : H → ℝ
  /-- The old incidence columns restricted to the hidden states. -/
  U : Matrix H I ℝ
  /-- The old signed rate rows restricted to the hidden states. -/
  D : Matrix I H ℝ
  /-- The root component of each old signed rate row. -/
  root : I → ℝ
  /-- The old control label whose edge is subdivided. -/
  marked : I

variable (x : Marked H I)

/-- The original killed matrix, recovered at zero subdivision scale. -/
def S : Matrix H H ℝ := effective x.S₀ x.u x.v 0 x.a x.b

/-- The old-state part of a carried incidence column after subdivision. -/
def col (i : I) : H → ℝ := fun j ↦ if i = x.marked then δ x.v j else x.U j i

/-- The incidence coefficient at the added vertex for a carried control. -/
def source (i : I) : ℝ := if i = x.marked then -1 else 0

/-- The carried incidence columns on the subdivided hidden state space. -/
def newIncidence : Matrix (H ⊕ Unit) I ℝ :=
  fun j i ↦ Sum.elim (col x i) (fun _ ↦ source x i) j

/-- The carried signed rate rows at subdivision scale `ε`. -/
def newRates (ε : ℝ) : Matrix I (H ⊕ Unit) ℝ :=
  fun i j ↦ if i = x.marked then
    Sum.elim (fun k ↦ x.b * δ x.v k) (fun _ ↦ -x.a / ε) j
  else Sum.elim (x.D i) (fun _ ↦ 0) j

/-- The regularized killed-inverse solve for a carried incidence column. -/
def column (i : I) (ε : ℝ) : H ⊕ Unit → ℝ :=
  solve x.S₀ x.u x.v x.a x.b (col x i) (source x i) ε

/-- The regularized killed-inverse response to injection from the root. -/
def mass (ε : ℝ) : H ⊕ Unit → ℝ :=
  solve x.S₀ x.u x.v x.a x.b x.inj 0 ε

/-- The actual new rate row applied to a solved column, with all singular
factors canceled. The argument z is the new-coordinate forcing. -/
def row (i : I) (ε : ℝ) (p : H → ℝ) (z : ℝ) : ℝ :=
  if i = x.marked then
    (-x.a * p x.u + x.b * p x.v - ε * x.a * z) / (1 + ε * x.a)
  else dotProduct (x.D i) p

/-- The regularized transfer matrix between carried controls after subdivision. -/
def B (ε : ℝ) : Matrix I I ℝ :=
  fun i j ↦ row x i ε (column x j ε ∘ Sum.inl) (source x j)

/-- The sum of the solved incidence column over all subdivided hidden states. -/
def potential (ε : ℝ) (i : I) : ℝ := ∑ j, column x i ε j

/-- The regularized edge current from the normalized injection solve. -/
def current (ε : ℝ) (i : I) : ℝ :=
  -(total x.S₀ x.u x.v x.a x.b x.inj ε)⁻¹ *
    (x.root i + row x i ε (mass x ε ∘ Sum.inl) 0)

/-- The denominator matrix formed by adding the current–potential product to `B`. -/
def A (ε : ℝ) : Matrix I I ℝ := B x ε + vecMulVec (current x ε) (potential x ε)

theorem row_actual (i : I) (ε : ℝ) (p : H → ℝ) (z : ℝ)
    (hε : ε ≠ 0) (hd : 1 + ε * x.a ≠ 0) :
    dotProduct (newRates x ε i)
      (Sum.elim p (fun _ ↦ C109Subdivision.middle ε x.a x.b (p x.u) (p x.v) z)) =
      row x i ε p z := by
  by_cases hm : i = x.marked
  · simp only [newRates, row, hm, ite_true, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
    have hdv : (∑ j, x.b * δ x.v j * p j) = x.b * p x.v := by simp [δ, mul_ite, ite_mul]
    rw [hdv, neg_div, add_comm]
    exact C109Subdivision.marked_row_elimination ε x.a x.b (p x.u) (p x.v) z hε hd
  · simp [newRates, row, hm, dotProduct, Fintype.sum_sum_type]

/-- The regularized B entry, in the original orientation of every old label,
is exactly the new killed-inverse transfer at each positive subdivision. -/
theorem B_actual (ε : ℝ) (hε : ε ≠ 0) (hd : 1 + ε * x.a ≠ 0)
    (hn : IsUnit (subdivided x.S₀ x.u x.v ε x.a x.b).det)
    (he : IsUnit (effective x.S₀ x.u x.v ε x.a x.b).det) :
    B x ε = newRates x ε * (subdivided x.S₀ x.u x.v ε x.a x.b)⁻¹ * newIncidence x := by
  ext i j
  rw [Matrix.mul_assoc]
  change B x ε i j = dotProduct (newRates x ε i)
    ((subdivided x.S₀ x.u x.v ε x.a x.b)⁻¹ *ᵥ Sum.elim (col x j) (fun _ ↦ source x j))
  rw [solve_actual _ _ _ _ _ _ _ _ hε hd hn he]
  exact (row_actual x i ε _ _ hε hd).symm

theorem potential_actual (ε : ℝ) (hε : ε ≠ 0) (hd : 1 + ε * x.a ≠ 0)
    (hn : IsUnit (subdivided x.S₀ x.u x.v ε x.a x.b).det)
    (he : IsUnit (effective x.S₀ x.u x.v ε x.a x.b).det) :
    potential x ε = returnTime (subdivided x.S₀ x.u x.v ε x.a x.b) ᵥ* newIncidence x := by
  funext i
  rw [potential_eq_sum]
  change potential x ε i =
    ∑ j, ((subdivided x.S₀ x.u x.v ε x.a x.b)⁻¹ *ᵥ Sum.elim (col x i) (fun _ ↦ source x i)) j
  rw [solve_actual _ _ _ _ _ _ _ _ hε hd hn he]
  rfl

theorem current_actual (ε : ℝ) (hε : ε ≠ 0) (hd : 1 + ε * x.a ≠ 0)
    (hn : IsUnit (subdivided x.S₀ x.u x.v ε x.a x.b).det)
    (he : IsUnit (effective x.S₀ x.u x.v ε x.a x.b).det) :
    let S' := subdivided x.S₀ x.u x.v ε x.a x.b
    let inj' := Sum.elim x.inj (fun _ ↦ 0)
    current x ε =
      -(normalizer S' inj')⁻¹ • (x.root + (newRates x ε * S'⁻¹) *ᵥ inj') := by
  dsimp only
  rw [← Matrix.mulVec_mulVec, normalizer, injectionSolve]
  rw [solve_actual _ _ _ _ _ _ _ _ hε hd hn he]
  funext i
  have hr := row_actual x i ε (mass x ε ∘ Sum.inl) 0 hε hd
  change (-(total x.S₀ x.u x.v x.a x.b x.inj ε)⁻¹ *
    (x.root i + row x i ε (mass x ε ∘ Sum.inl) 0)) =
    -(total x.S₀ x.u x.v x.a x.b x.inj ε)⁻¹ *
      (x.root i + dotProduct (newRates x ε i) (mass x ε))
  rw [← hr]
  rfl

theorem column_zero (i : I)
    (hU : ∀ j, x.U j x.marked = δ x.v j - δ x.u j) :
    column x i 0 = Sum.elim ((S x)⁻¹ *ᵥ fun j ↦ x.U j i) 0 := by
  unfold column
  rw [solve_zero]
  have hi : col x i + (fun j ↦ δ x.u j * source x i) = fun j ↦ x.U j i := by
    funext j
    by_cases h : i = x.marked
    · subst i
      simp [col,source,hU]
      ring
    · simp [col,source,h]
  rw [hi]
  rfl

theorem row_zero (hD : ∀ j, x.D x.marked j = -x.a * δ x.u j + x.b * δ x.v j)
    (i : I) (p : H → ℝ) (z : ℝ) :
    row x i 0 p z = dotProduct (x.D i) p := by
  by_cases h : i = x.marked
  · subst i
    simp only [row, ite_true, zero_mul, sub_zero, add_zero, div_one, dotProduct, hD,
      add_mul, Finset.sum_add_distrib]
    simp [δ, mul_ite, ite_mul]
  · simp [row,h]

theorem B_zero (hU : ∀ j, x.U j x.marked = δ x.v j - δ x.u j)
    (hD : ∀ j, x.D x.marked j = -x.a * δ x.u j + x.b * δ x.v j) :
    B x 0 = x.D * (S x)⁻¹ * x.U := by
  ext i j
  rw [Matrix.mul_assoc]
  change row x i 0 (column x j 0 ∘ Sum.inl) (source x j) =
    dotProduct (x.D i) ((S x)⁻¹ *ᵥ fun k ↦ x.U k j)
  rw [column_zero x j hU]
  exact row_zero x hD i _ _

theorem potential_zero (hU : ∀ j, x.U j x.marked = δ x.v j - δ x.u j) :
    potential x 0 = returnTime (S x) ᵥ* x.U := by
  funext i
  rw [potential_eq_sum]
  unfold potential
  rw [column_zero x i hU, Fintype.sum_sum_type]
  simp

/-- Every actual B entry on the carried controls has the old value as
its removable limit. -/
theorem B_continuous (h0 : (S x).det ≠ 0) (i j : I) :
    ContinuousAt (fun ε ↦ B x ε i j) 0 := by
  have hc (k : H) : ContinuousAt (fun ε ↦ column x j ε (.inl k)) 0 :=
    solve_continuous _ _ _ _ _ _ _ h0 (.inl k)
  change ContinuousAt (fun ε ↦ row x i ε (column x j ε ∘ Sum.inl) (source x j)) 0
  unfold row
  by_cases ih : i = x.marked
  · simp only [ih, ite_true]
    have hε : ContinuousAt (fun ε : ℝ ↦ ε * x.a) 0 := continuousAt_id.mul continuousAt_const
    exact (((continuousAt_const.mul (hc x.u)).add (continuousAt_const.mul (hc x.v))).sub
      (hε.mul continuousAt_const)).div (continuousAt_const.add hε) (by norm_num)
  · simp only [ih, ite_false, dotProduct, Function.comp_apply]
    apply tendsto_finsetSum
    exact fun k _ ↦ continuousAt_const.mul (hc k)

theorem potential_continuous (h0 : (S x).det ≠ 0) (i : I) :
    ContinuousAt (fun ε ↦ potential x ε i) 0 := by
  unfold potential
  apply tendsto_finsetSum
  exact fun k _ ↦ solve_continuous _ _ _ _ _ _ _ h0 k

theorem current_zero (hD : ∀ j, x.D x.marked j = -x.a * δ x.u j + x.b * δ x.v j) :
    current x 0 = -(normalizer (S x) x.inj)⁻¹ • (x.root + (x.D * (S x)⁻¹) *ᵥ x.inj) := by
  rw [← Matrix.mulVec_mulVec]
  funext i
  unfold current
  rw [total_zero, row_zero x hD]
  have hm : mass x 0 ∘ Sum.inl = (S x)⁻¹ *ᵥ x.inj := by
    unfold mass
    rw [solve_zero]
    funext k
    simp only [mul_zero, Sum.elim_inl, Function.comp_apply]
    change (((S x)⁻¹ *ᵥ (x.inj + 0)) k) = _
    rw [add_zero]
  rw [hm]
  rfl

theorem current_continuous (h0 : (S x).det ≠ 0) (ht : normalizer (S x) x.inj ≠ 0) (i : I) :
    ContinuousAt (fun ε ↦ current x ε i) 0 := by
  have hm (k : H) : ContinuousAt (fun ε ↦ mass x ε (.inl k)) 0 :=
    solve_continuous _ _ _ _ _ _ _ h0 (.inl k)
  have hs := total_continuous x.S₀ x.u x.v x.a x.b x.inj h0
  have ht' : total x.S₀ x.u x.v x.a x.b x.inj 0 ≠ 0 := by
    rw [total_zero]
    exact ht
  have hr : ContinuousAt (fun ε ↦ row x i ε (mass x ε ∘ Sum.inl) 0) 0 := by
    unfold row
    by_cases hi : i = x.marked
    · simp only [hi, ite_true, mul_zero, sub_zero]
      have hε : ContinuousAt (fun ε : ℝ ↦ ε * x.a) 0 := continuousAt_id.mul continuousAt_const
      exact ((continuousAt_const.mul (hm x.u)).add (continuousAt_const.mul (hm x.v))).div
        (continuousAt_const.add hε) (by norm_num)
    · simp only [hi, ite_false, dotProduct, Function.comp_apply]
      apply tendsto_finsetSum
      exact fun k _ ↦ continuousAt_const.mul (hm k)
  exact (hs.inv₀ ht').neg.mul (continuousAt_const.add hr)

theorem A_continuous (h0 : (S x).det ≠ 0) (ht : normalizer (S x) x.inj ≠ 0) (i j : I) :
    ContinuousAt (fun ε ↦ A x ε i j) 0 :=
  (B_continuous x h0 i j).add ((current_continuous x h0 ht i).mul (potential_continuous x h0 j))

/-- The continuous extension of the exact physical oriented entry.
Only the two retained factors used by this individual entry need be nonzero. -/
def Z (ε : ℝ) (i j : I) : ℝ := B x ε i j / (current x ε i * potential x ε j)

theorem Z_continuous (h0 : (S x).det ≠ 0) (ht : normalizer (S x) x.inj ≠ 0) (i j : I)
    (hc : current x 0 i ≠ 0) (hp : potential x 0 j ≠ 0) :
    ContinuousAt (fun ε ↦ Z x ε i j) 0 :=
  (B_continuous x h0 i j).div ((current_continuous x h0 ht i).mul (potential_continuous x h0 j))
    (mul_ne_zero hc hp)

end

end C109MarkedChart

end

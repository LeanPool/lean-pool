/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZlCutGeometry

/-! The same hidden phase straddles an observation cut. The silent
propagator stitches by its exponential semigroup law; no Palm restart at
a deterministic frame. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Flow A62U12.Palm A62U12.Physical Matrix NormedSpace
open scoped ENNReal NNReal Matrix.Norms.Operator
variable {Y W : Type*} [Fintype Y] [DecidableEq Y] [Fintype W]
/-- Alternate silent propagators with marked transitions at the times listed in the route. -/
def absMatrix (S : Mat Y) (G : W → Mat Y) (a b : ℝ) : Route W→Mat Y
  | [] => propM S (b-a)
  | (x,w)::ls => propM S (x-a)*G w*absMatrix S G x b ls
omit [Fintype W] in
theorem abs_from_gaps (S : Mat Y) (G : W → Mat Y) (a b : ℝ) (l : Route W) :
    stratumM S G (b-endTime a l) (gaps a l)=absMatrix S G a b l := by
  induction l generalizing a with
  | nil => rfl
  | cons p l ih => simp [gaps,endTime,stratumM,absMatrix,ih]
theorem silent_stitch (S : Mat Y) (a h b : ℝ) :
    propM S (h-a)*propM S (b-h)=propM S (b-a) := by
  rw [propM,propM,←exp_time_add,show h-a+(b-h)=b-a by ring];rfl
omit [Fintype W] in
theorem absolute_stitch (S : Mat Y) (G : W → Mat Y) (a h b : ℝ) (l r : Route W) :
    absMatrix S G a b (l++r)=absMatrix S G a h l*absMatrix S G h b r := by
  induction l generalizing a with
  | nil => cases r with
           | nil => exact (silent_stitch ..).symm
           | cons x r => simp only [List.nil_append,absMatrix,←mul_assoc,silent_stitch]
  | cons x l ih => simp [absMatrix,ih,mul_assoc]
omit [Fintype W] in
theorem absolute_positive (S : Mat Y) (G : W → Mat Y)
    (hS : ∀ t, 0 ≤ t → positiveM (propM S t)) (hG : ∀ w, positiveM (G w)) (a b : ℝ)
    (ab : a ≤ b) (l : Route W) (ok : ordered a b l) : positiveM (absMatrix S G a b l) := by
  induction l generalizing a with
  | nil => exact hS _ (sub_nonneg.mpr ab)
  | cons x l ih =>
    exact
      nonneg_compose (nonneg_compose (hS _ (sub_nonneg.mpr ok.1.1.le)) (hG _))
        (ih _ ok.1.2 ok.2)
theorem abs_matrix_integral (S : Mat Y) (G : W → Mat Y)
    (hS : ∀ t, 0 ≤ t → positiveM (propM S t)) (hG : ∀ w, positiveM (G w)) (n : ℕ) (a b : ℝ)
    (ab : a ≤ b) (Ψ : Mat Y →L[ℝ] ℝ) (hΨ : ∀ K, positiveM K → 0 ≤ Ψ K) :
    absInt n a b (fun l => ENNReal.ofReal (Ψ (absMatrix S G a b l))) =
      ENNReal.ofReal (Ψ (partialP S (∑ w, G w) (n + 1) (b - a))) := by
  have hx := (simplex_semigroup S G hS hG n (b - a) (sub_nonneg.mpr ab) Ψ hΨ).2
  rw [simplex_absolute n a b] at hx; simp_rw [abs_from_gaps] at hx; exact hx
/-- Continuous linear functional extracting the specified matrix entry. -/
def entryTest (i j : Y) : Mat Y→L[ℝ]ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun K => K i j
    map_add' := by intro _ _;rfl
    map_smul' := by intro _ _;rfl }
theorem partial_positive (S : Mat Y) (G : W → Mat Y) (hS : ∀ t, 0 ≤ t → positiveM (propM S t))
    (hG : ∀ w, positiveM (G w)) (n : ℕ) (t : ℝ≥0) :
    positiveM (partialP S (∑ w, G w) (n + 1) t) := fun i j =>
  (simplex_semigroup S G hS hG n t t.val_nonneg (entryTest i j) (fun _ hk => hk i j)).1
/-- Push the starting row forward by the matrix, summing over all initial states. -/
def pushRow (p : Y → ℝ) (K : Mat Y) (j : Y) := ∑ i,p i*K i j
omit [DecidableEq Y] in
theorem pushed_total (p : Y → ℝ) (K B : Mat Y) : rowTotal p (K*B)=rowTotal (pushRow p K) B := by
  change (∑ i,∑ j,p i*(K*B) i j)=∑ k,∑ j,pushRow p K k*B k j
  simp only [Matrix.mul_apply,pushRow,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  conv_lhs => enter [2,i];rw [Finset.sum_comm]
  conv_rhs => enter [2,k];rw [Finset.sum_comm]
  rw [Finset.sum_comm]
theorem pushed_mask (c : Y → Bool) (e : Bool) (p : Y → ℝ) (j : Y) :
    pushRow p (colorMask c e) j=if c j=e then p j else 0 := by
  simp [pushRow,colorMask,Matrix.diagonal_apply,mul_ite]
variable {M L : Type*} [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
theorem absolute_support (a b : ℝ) (l : Route W) (x y : Site A)
    (ne : y.1.1 ≠ lastReg x.1.1 l) : absMatrix (Sblock A) (gate A) a b l x y = 0 := by
  induction l generalizing a x y with
  | nil =>
    change y.1.1 ≠ x.1.1 at ne
    change exp ((b - a) • Sblock A) x y = 0
    rw [silent_semigroup];
    exact blockDiagonal'_apply_ne _ _ _ (fun h => ne (congrArg Prod.fst h.symm))
  | cons z l ih =>
    rw [absMatrix, Matrix.mul_apply]; apply Finset.sum_eq_zero; intro v _
    by_cases h : v.1.1 = z.2
    · have neq : y.1.1 ≠ lastReg v.1.1 l := by rw [h]; exact ne
      rw [ih _ v y neq, mul_zero]
    · simp [Matrix.mul_apply, gate, h]
theorem pushed_support (u : W) (p : Site A → ℝ) (hp : ∀ x, x.1.1 ≠ u → p x = 0) (a b : ℝ)
    (l : Route W) (y : Site A) (hy : y.1.1 ≠ lastReg u l) :
    pushRow p (absMatrix (Sblock A) (gate A) a b l) y = 0 := by
  apply Finset.sum_eq_zero; intro x _; by_cases hx : x.1.1 = u
  · rw [absolute_support A a b l x y (by rwa [hx]), mul_zero]
  · rw [hp x hx, zero_mul]
end A62U12.Path

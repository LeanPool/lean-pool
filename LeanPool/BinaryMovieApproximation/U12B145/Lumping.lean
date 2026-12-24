/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B145.Normalization

/-! Exact finite-generator lumping back to the original state, including
zero-stationary-weight states outside the closed support. -/

@[expose] public section
namespace U12B145
open Finset Matrix NormedSpace MeasureTheory A62U12.Ideal A62U12.Flow A62U12.Path
open scoped Matrix.Norms.Operator ENNReal NNReal
noncomputable section


variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Indicator matrix for the graph of a map from fine to coarse states. -/
def selector (f : Y → X) : Matrix Y X ℝ :=
  fun i j=>if f i=j then 1 else 0

omit [Fintype Y] [DecidableEq Y] in
theorem select_left (f : Y → X) (A : Mat X) (i : Y) (j : X) :
    (selector f*A) i j=A (f i) j := by
  simp [Matrix.mul_apply,selector,ite_mul]

omit [Fintype X] [DecidableEq Y] in
theorem select_right (f : Y → X) (A : Mat Y) (i : Y) (j : X) :
    (A*selector f) i j=∑ v,if f v=j then A i v else 0 := by
  simp [Matrix.mul_apply,selector,mul_ite]

theorem intertwine_pow (A : Mat Y) (B : Mat X) (R : Matrix Y X ℝ) (eq : A * R = R * B)
    (n : ℕ) : A ^ n * R = R * B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, eq, Matrix.mul_assoc, pow_succ']


theorem intertwine_exp (A : Mat Y) (B : Mat X) (R : Matrix Y X ℝ) (eq : A * R = R * B) :
    exp A * R = R * exp B := by
  let L : Mat Y →L[ℝ] Matrix Y X ℝ := (mulRightLinearMap Y ℝ R).toContinuousLinearMap
  let M : Mat X →L[ℝ] Matrix Y X ℝ := (mulLeftLinearMap X ℝ R).toContinuousLinearMap
  have l := L.hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have m := M.hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) B)
  change HasSum (fun n => ((n.factorial : ℝ)⁻¹ • A ^ n) * R) (exp A * R) at l
  change HasSum (fun n => R * ((n.factorial : ℝ)⁻¹ • B ^ n)) (R * exp B) at m
  simp_rw [Matrix.smul_mul, Matrix.mul_smul, intertwine_pow _ _ _ eq] at l m
  exact l.unique m

variable (C : StationaryRates X)

theorem lift_fiber {E : Type*} [AddCommMonoid E] (F : Lifted C → E) (j : Support C) :
    (∑ v,if forget C v=j.val then F v else 0)=∑ b : Bool,F (j,b) := by
  rw [Fintype.sum_prod_type]
  have s (a : Support C) :
      (∑ b : Bool, if forget C (a,b)=j.val then F (a,b) else 0)=
        if a=j then ∑ b : Bool,F (j,b) else 0 := by
    by_cases e : a=j
    · subst a; simp [forget]
    · have er : a.val≠j.val := fun q=>e (Subtype.ext q)
      simp [forget,e,er]
  simp_rw [s]
  simp

theorem lift_fiber_empty {E : Type*} [AddCommMonoid E] (F : Lifted C → E)
    {j : X} (h : ¬0<C.π j) : (∑ v,if forget C v=j then F v else 0)=0 := by
  apply Finset.sum_eq_zero
  intro v _
  have e : forget C v≠j := fun a=>h (a ▸ v.1.property)
  rw [ite_eq_right e]

theorem lift_generator_intertwines (p : supportedReciprocal C) :
    generatorQ (liftRival C p)*selector (forget C)=selector (forget C)*rawGenerator C := by
  ext i j
  rw [select_right,select_left]
  by_cases hj : 0<C.π j
  · let u : Support C := ⟨j,hj⟩
    rw [show j=u.val from rfl,lift_fiber]
    rcases i with ⟨i,b⟩
    have e : (∑ c : Bool,generatorQ (liftRival C p) (i,b) (u,c)) =
        C.rate i u - (if i=u then ∑ y,C.rate i y else 0) := by
      let q := ∑ y,C.rate i y
      have ex : exits (liftRival C p) (i,b)=q+1 := liftRate_sum C (i,b)
      simp_rw [generator_entry,ex]
      change (∑ c : Bool, (liftRate C (i,b) (u,c) -
        (if (i,b)=(u,c) then q+1 else 0)))=_
      rw [Finset.sum_sub_distrib,liftRate_pair]
      by_cases d : i=u
      · cases b <;> simp [d,q]
      · cases b <;> simp [d]
    rw [e]
    simp [rawGenerator, forget, Subtype.ext_iff]
    by_cases h : i.val = u.val <;> simp [h]
  · rw [lift_fiber_empty C _ hj]
    have ne : i.1.val≠j := fun h=>hj (h ▸ i.1.property)
    simp [rawGenerator,forget,ne,rate_closed C i.1 hj]

theorem lift_semigroup (p : supportedReciprocal C) (t : ℝ) (i : Lifted C) (j : X) :
    (∑ v,if forget C v=j then propM (generatorQ (liftRival C p)) t i v else 0)=
      propM (rawGenerator C) t (forget C i) j := by
  have e : (t • generatorQ (liftRival C p))*selector (forget C)=
      selector (forget C)*(t • rawGenerator C) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,lift_generator_intertwines]
  have q := congrArg (fun M : Matrix (Lifted C) X ℝ=>M i j)
    (intertwine_exp _ _ _ e)
  change ((propM (generatorQ (liftRival C p)) t)*selector (forget C)) i j=
    (selector (forget C)*(propM (rawGenerator C) t)) i j at q
  rwa [select_right,select_left] at q

theorem lift_initial (p : supportedReciprocal C) (j : X) :
    (∑ v,if forget C v=j then (liftRival C p).π v else 0)=C.π j := by
  by_cases hj : 0<C.π j
  · rw [show j=(⟨j,hj⟩:Support C).val from rfl,lift_fiber]
    simp only [liftRival,Fintype.sum_bool]
    ring
  · rw [lift_fiber_empty C _ hj,weight_outside C hj]

end
end U12B145

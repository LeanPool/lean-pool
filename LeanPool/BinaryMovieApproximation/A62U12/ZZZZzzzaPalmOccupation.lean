/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzGateMass

/-! Supports the binary-movie formalization, beginning with `Inside`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X]
/-- Hidden states whose observed Boolean label is true. -/
abbrev Inside (b : X → Bool) := {i // b i=true}
/-- Stationary incoming flux from outside the true-labeled region into a particular internal
state. -/
def entering (C : Rival X) (b : X → Bool) (i : Inside b) :=
  ∑ j, if b j then 0 else flux C j i
/-- Passage inside the true region with an initial row selected by weighted crossing flux. -/
def palmPass (C : Rival X) (b : X → Bool) (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1) :
    Passage (Inside b) X :=
  colorPassage C b (fun i => ∑ j, (if b j then 0 else flux C j i) * g j i)
    (fun i =>
      Finset.sum_nonneg fun j _ =>
        mul_nonneg
          (by
            split <;>
              first
              | exact le_rfl
              | exact mul_nonneg (C.positive _).le (C.nonneg ..))
          (hg ..).1)
omit [DecidableEq X] in
theorem palette_sum (b : X → Bool) (h : X → ℝ) :
    (∑ j : Inside b,h j)+(∑ j,if b j then 0 else h j)=∑ j,h j := by
  rw [←Finset.sum_subtype (Finset.univ.filter (fun j => b j=true))
    (by simp) h,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _;cases e : b j <;> simp
variable (C : Rival X) (b : X → Bool) (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1)
local notation "P" => palmPass C b g hg
omit [DecidableEq X] in
theorem entrance_le (i : Inside b) : (P).a i ≤ entering C b i := by
  apply Finset.sum_le_sum; intro j _
  exact
    mul_le_of_le_one_right
      (by
        split <;>
          first
          | exact le_rfl
          | exact mul_nonneg (C.positive _).le (C.nonneg ..))
      (hg ..).2
theorem entrance_stationary (i : Inside b) :
    (∑ j : Inside b, C.π j * (killedQ P) j i) = -entering C b i := by
  simp only [killedQ, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  change (∑ j : Inside b, flux C j i) - C.π i * loss (colorPassage C b _ _) i = _
  rw [color_loss, exits, Finset.mul_sum, C.stationary]
  change
    (∑ j : Inside b, flux C j i) - (∑ j, flux C j i) = -(∑ j, if b j then 0 else flux C j i)
  linarith [palette_sum b (fun j => flux C j i)]
/-- Residual interior mass after evolving the stationary interior row under the killed
generator. -/
def residualPalm (T : ℝ) (i : Inside b) := ∑ j : Inside b,C.π j*propM (killedQ P) T j i
theorem residualPalm_deriv (t : ℝ) (i : Inside b) : HasDerivAt (fun s => residualPalm C b g hg s i)
    (-(∑ j,entering C b j*propM (killedQ P) t j i)) t := by
  have d := hasDerivAt_exp_smul_const' (killedQ P) t
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun (j:Inside b) _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp d j) i).const_mul (C.π j))
  change HasDerivAt (fun s => residualPalm C b g hg s i) _ t at h
  convert h using 1
  change _=∑ j : Inside b,C.π j*(((killedQ P)*propM (killedQ P) t) j i)
  simp only [Matrix.mul_apply,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm];
  simp only [←Finset.sum_mul,entrance_stationary,neg_mul,Finset.sum_neg_distrib]
theorem killed_kernel_nonneg {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E]
    (R : Passage B E) {t : ℝ} (ht : 0 ≤ t) (i j : B) : 0≤propM (killedQ R) t i j := by
  let R' := { R with a:=fun k => if k=i then 1 else 0, a0:=fun k => by split <;> norm_num }
  change 0≤propM (killedQ R') t i j
  simpa [ageRow,R',mul_ite,ite_mul] using age_nonneg R' t ht j
theorem palm_occupation (T : ℝ) (ht : 0 ≤ T) (i : Inside b) :
    (∫ t in 0..T,ageRow P t i)+residualPalm C b g hg T i ≤ C.π i := by
  let F := fun t => ∑ j,entering C b j*propM (killedQ P) t j i
  have hf : Continuous F := by
    unfold F;apply continuous_finsetSum;intro j _
    exact continuous_const.mul (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_pi.mp
      (hasDerivAt_pi.mp (hasDerivAt_exp_smul_const (killedQ P) t) j) i).continuousAt)
  have deriv := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T)
    (fun t _ => (residualPalm_deriv C b g hg t i).neg) (by simpa using hf.intervalIntegrable 0 T)
  have cont : Continuous (fun t => ageRow P t
    i) := continuous_iff_continuousAt.mpr fun t => (age_forward P t i).continuousAt
  have h := intervalIntegral.integral_mono_on (μ:=volume) ht (cont.intervalIntegrable 0
    T) (hf.intervalIntegrable 0 T)
    (fun t htt => Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (entrance_le C b g hg j)
      (killed_kernel_nonneg P htt.1 j i)))
  have init : residualPalm C b g hg 0 i=C.π i := by
    simp [residualPalm,propM,Matrix.one_apply,mul_ite]
  simp only [neg_neg,Pi.neg_apply,init] at deriv
  change (∫ t in 0..T,F t)=_ at deriv
  linarith
end A62U12.Ideal

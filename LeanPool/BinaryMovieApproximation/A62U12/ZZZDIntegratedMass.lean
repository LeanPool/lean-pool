/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZCConstructBranches
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Prove the normalized branch-selection weights from waiting-time
integrals. Exponential killing forces the surviving mass to vanish. -/

@[expose] public section
noncomputable section



namespace A62U12.Flow
open NormedSpace Matrix A62U12.Palm A62U12.Mark A62U12.Accuracy MeasureTheory Set Filter
open scoped Topology NNReal Matrix.Norms.Operator
variable {X : Type*} [Fintype X] [DecidableEq X]
/-- Distribution of the clock state at time `t` from its specified entrance law. -/
def endRow (C : Clock X) (t : ℝ) (y : X) := ∑ x,C.a x*exp (t • clockQ C) x y
/-- Clock generator with additional killing at unit rate. -/
def killed (C : Clock X) := clockQ C-1
/-- Surviving mass weighted by the harmonic potential under killed-clock evolution. -/
def alive (D : Branch X) (t : ℝ) := ∑ x,D.a x*testM (exp (t • killed D.toClock)) D.h x
theorem tested_deriv (A : Mat X) (f : X → ℝ) (x : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => testM (exp (s • A)) f x) (testM (exp (t • A)) (testM A f) x) t := by
  rw [←test_mul]
  have h := hasDerivAt_exp_smul_const A t
  apply HasDerivAt.fun_sum;intro y _
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp h x) y).mul_const (f y))
theorem kill_test (D : Branch X) (x : X) : testM (killed D.toClock) D.h x= -D.b x := by
  have h := test_clock D.toClock D.h x
  simp only [killed,testM,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [show (∑ y,(1:Mat X) x y*D.h y)=D.h x by simp [Matrix.one_apply,ite_mul] ]
  change testM (clockQ D.toClock) D.h x - D.h x = _
  rw [h,D.harmonic];ring
theorem kill_exp (C : Clock X) (t : ℝ) :
    exp (t • killed C)=Real.exp (-t) • exp (t • clockQ C) := by
  rw [killed,smul_sub,sub_eq_add_neg,←neg_smul,exp_shift]
theorem alive_repr (D : Branch X) (t : ℝ) :
    alive D t = Real.exp (-t) * ∑ y, endRow D.toClock t y * D.h y := by
  simp only [alive, testM, kill_exp, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, endRow,
    Finset.sum_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring
theorem density_repr (D : Branch X) (t : ℝ) :
    exitDensity D t=Real.exp (-t)*∑ y,endRow D.toClock t y*D.b y := by
  rw [exitDensity,branch_wait];congr 1;rw [Finset.sum_comm];simp [endRow,Finset.sum_mul]
theorem alive_deriv (D : Branch X) (t : ℝ) : HasDerivAt (alive D) (-exitDensity D t) t := by
  have hd := HasDerivAt.fun_sum (u:=Finset.univ) (fun (x:X) _ => (tested_deriv
    (killed D.toClock) D.h x t).const_mul (D.a x))
  convert hd using 1 <;> try rfl
  rw [exitDensity,branch_wait,show testM (killed D.toClock) D.h=(fun x => -D.b x) from funext
    (kill_test D)];simp only [testM,kill_exp,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro x _;apply Finset.sum_congr rfl;intro y _;ring
theorem branch_integral (D : Branch X) (law : ∀ t : ℝ≥0, Prob (endRow D.toClock t)) :
    IntegrableOn (exitDensity D) (Ioi 0) ∧ (∫ t in Ioi 0, exitDensity D t) = ∑ x, D.start x := by
  have nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ exitDensity D t := by
    rw [density_repr]; apply mul_nonneg (Real.exp_pos _).le
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((law ⟨t, ht⟩).1 i) (D.exitNonneg i)
  have hz : Tendsto (alive D) atTop (𝓝 0) := by
    apply
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun t : ℝ =>
        Real.exp (-t) * (∑ y, D.h y)) tendsto_const_nhds
        (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (∑ y, D.h y))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [alive_repr];
      exact
        mul_nonneg (Real.exp_pos _).le
          (Finset.sum_nonneg fun y _ => mul_nonneg ((law ⟨t, ht⟩).1 y) (D.pos y).le)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [alive_repr]; apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact
        Finset.sum_le_sum fun y _ =>
          mul_le_of_le_one_left (D.pos y).le (prob_unit (law ⟨t, ht⟩) y).2
  have hd' (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) :
    HasDerivAt (fun y => -alive D y) (exitDensity D x) x := by
    change HasDerivAt (-alive D) _ _; rw [← neg_neg (exitDensity D x)];
    exact (alive_deriv D x).neg
  have hneg : Tendsto (fun y => -alive D y) atTop (𝓝 0) := by simpa using hz.neg
  have ineg := fun x (hx : x ∈ Ioi (0 : ℝ)) => nonneg x hx.out.le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd' ineg hneg, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd' ineg hneg]
  simp [alive, testM, Matrix.one_apply, ite_mul, Branch.start]
variable {M : Type*} [Fintype M] [DecidableEq M]
theorem constructed_law (B J l : ℕ) (t : ℝ≥0) : Prob (endRow (baseClock B J l) t) := by
  have eq y : endRow (baseClock B J l) t y=∏ i : Fin (l+1),law B J i t (y i) := actual_endpoint ..
  constructor
  · intro y;rw [eq];exact Finset.prod_nonneg fun i _ => (mixed_law ..).1 _
  · simp only [eq];rw [←Fintype.prod_sum (fun (i : Fin (l+1)) (z : Cycle B i) => law B J i t z)]
    apply Finset.prod_eq_one;intro i _;exact (mixed_law ..).2
theorem mark_weights (B J : ℕ) {a : ℝ} (D : Finset ℝ) (g : ℝ → M → ℝ) (ha : 0 < a)
    (G : Guarantees B J D g a) (m : M) :
    (∑ l, ∑ x, (physicalBranch B J D g ha G m l).start x) = target g m := by
  let A := physicalBranch B J D g ha G m
  have h l := branch_integral (A l) (constructed_law B J l)
  change (∑ l, ∑ x, (A l).start x) = _
  simp_rw [← fun l => (h l).2]; rw [← integral_finsetSum _ (fun l _ => (h l).1)]
  apply Eq.trans _ (G.marginal_eq m); apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht; exact physical_readout B J D g ha G m ⟨t, ht.out.le⟩
end A62U12.Flow

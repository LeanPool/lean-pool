/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZTS2Upper

/-! Uniformization for an arbitrary finite clock, followed by the positive
killed Green identity for every terminal phase. No endpoint-law, tail,
resolvent integral or time-stationarity assumptions. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open A62U12.Flow A62U12.Accuracy A62U12.Palm A62U12.Mark Matrix NormedSpace MeasureTheory Set Filter
open scoped Matrix.Norms.Operator NNReal Topology
variable {X : Type*} [Fintype X] [DecidableEq X]
/-- Clock transition matrix obtained by exponentiating its time-scaled generator. -/
def tr (C : Clock X) (t : ℝ) := exp (t • clockQ C)
theorem poisson_kernel (C : Clock X) (t : ℝ≥0) (i j : X) :
    HasSum (fun n : ℕ => pm (t*⟨C.rate,C.rateNonneg⟩) n*((Matrix.of C.K :
      Mat X)^n) i j) (tr C t i j) := by
  let r : ℝ := t*C.rate
  let K : Mat X := Matrix.of C.K
  have e : (t:ℝ) • clockQ C = r • K + (-r) • (1:Mat X) := by
    simp [clockQ, r, K, smul_smul, sub_eq_add_neg]
  rw [tr, e, exp_shift, Matrix.smul_apply, smul_eq_mul]
  have h := (Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂:=ℝ)
    (r • K)) i) j).mul_left (Real.exp (-r))
  convert h using 1
  · funext n
    change Real.exp (-r) * r^n / (n.factorial : ℝ) * (K^n) i j =
      Real.exp (-r) * (((n.factorial : ℝ)⁻¹) • (r • K)^n) i j
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul]
    ring
  · rfl
theorem power_prob (C : Clock X) (n : ℕ) (i : X) : Prob (((Matrix.of C.K : Mat X)^n) i) := by
  induction n generalizing i with
  | zero =>
    constructor
    · intro j;simp [Matrix.one_apply];split <;> norm_num
    · simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    constructor
    · intro j;apply Finset.sum_nonneg;intro k _;exact mul_nonneg ((ih i).1 k) (C.nonneg k j)
    · simp only [Matrix.mul_apply,Matrix.of_apply]
      rw [Finset.sum_comm];simp only [←Finset.mul_sum,C.stochastic,mul_one];exact (ih i).2
theorem transition_prob (C : Clock X) (t : ℝ≥0) (i : X) : Prob (tr C t i) := by
  constructor
  · intro j;rw [←(poisson_kernel C t i j).tsum_eq]
    exact tsum_nonneg fun n => mul_nonneg (pm_nonneg _ _) ((power_prob C n i).1 j)
  · have h := hasSum_sum (s:=Finset.univ) (fun j _ => poisson_kernel C t i j)
    simp only [←Finset.mul_sum,fun n => (power_prob C n i).2] at h
    exact h.unique (poisson_zero _)
/-- Bilinear pairing of an entrance row and terminal observable under conditioned branch
propagation. -/
def flux (D : Branch X) (w v : X → ℝ) (t : ℝ) := ∑ x,w x*testM (exp (t • doobQ D)) v x
theorem flux_deriv (D : Branch X) (w v : X → ℝ) (t : ℝ) :
    HasDerivAt (flux D w v) (∑ x,w x*testM (doobQ D) (testM (exp (t • doobQ D)) v) x) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun (x:X) _ => (tested_deriv
    (doobQ D) v x t).const_mul (w x))
  have comm := (Commute.refl (doobQ D)).smul_right t |>.exp_right
  change HasDerivAt (fun s => ∑ x,w x*testM (exp (s • doobQ D)) v x) _ t
  simp only [←test_mul,←comm.eq] at h ⊢
  exact h
theorem killed_action (D : Branch X) (v : X → ℝ) (x : X) :
    testM (doobQ D) v x = D.motion v x - D.exit x * v x := by
  simp [testM, doobQ, Branch.motion, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, ite_mul,
    mul_sub, add_mul]
  ring
theorem occ_deriv (D : Branch X) (v : X → ℝ) (t : ℝ) :
    HasDerivAt (flux D D.occ v) (-flux D D.start v t) t := by
  simpa only [killed_action,D.weak_balance,flux] using flux_deriv D D.occ v t
theorem flux_decay (D : Branch X) (w v : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x) :
    Tendsto (flux D w v) atTop (𝓝 0) := by
  let C := ∑ x,w x*∑ y,(1*D.h y/D.h x)*v y
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h:=fun t : ℝ => Real.exp
    (-t)*C) tendsto_const_nhds
    (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const C)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    apply Finset.sum_nonneg;intro x _;apply mul_nonneg (hw x)
    apply Finset.sum_nonneg;intro y _;rw [killed_transition]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      ((transition_prob D.toClock ⟨t,ht⟩ x).1 y)) (D.pos _).le) (D.pos _).le) (hv _)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [C,flux,testM,Finset.mul_sum,killed_transition]
    apply Finset.sum_le_sum;intro x _;apply Finset.sum_le_sum;intro y _
    have h := (prob_unit (transition_prob D.toClock ⟨t,ht⟩ x) y).2
    change exp (t • clockQ D.toClock) x y≤1 at h
    calc
      _ ≤ w x*(Real.exp (-t)*1*D.h y/D.h x*v
        y) := by gcongr <;> first | exact hw _ | exact hv _ | exact (D.pos _).le
      _ = _ := by ring
/-- Stationary phase propagated for a residual time equals the tail integral
of fresh entries propagated for the full time. In particular the stationary
first-exit density is the Palm holding-time tail, not its density. -/
theorem residual_green (D : Branch X) (v : X → ℝ) (hv : ∀ x, 0 ≤ v x) (s : ℝ) (hs : 0 ≤ s) :
    IntegrableOn (flux D D.start v) (Ioi s) ∧
    (∫ t in Ioi s,flux D D.start v t)=flux D D.occ v s := by
  have hd t (_ : t∈Ici s) : HasDerivAt (fun t => -flux D D.occ v t) (flux D D.start v t) t := by
    change HasDerivAt (-flux D D.occ
      v) _ t; rw [←neg_neg (flux D D.start v t)]; exact (occ_deriv D v t).neg
  have nn t (ht : t ∈ Ioi s) : 0≤flux D D.start v t := by
    apply Finset.sum_nonneg;intro x _;apply mul_nonneg (mul_nonneg (D.startNonneg _) (D.pos _).le)
    apply Finset.sum_nonneg;intro y _;rw [killed_transition]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      ((transition_prob D.toClock ⟨t,hs.trans ht.out.le⟩ x).1 y)) (D.pos _).le) (D.pos _).le) (hv _)
  have decay := flux_decay D D.occ v
    (fun x => mul_nonneg ((green_law D.K D.a D.stochastic D.nonneg D.unitStart D.startNonneg
      D.rateNonneg).2 x) (D.pos x).le) hv
  have h0 : Tendsto (fun t => -flux D D.occ v t) atTop (𝓝 0) := by simpa using decay.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd nn h0,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd nn h0];ring
end A62U12.Path

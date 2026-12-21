/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZWCrossingStrata

/-! The unrestricted analytic propagator really is stochastic and preserves
the physical stationary occupation. Use a finite dominating Poisson rate,
not positivity postulated for a matrix exponential. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open A62U12.Flow A62U12.Palm A62U12.Physical A62U12.Mark A62U12.Accuracy NormedSpace Matrix
  MeasureTheory Set
open scoped Matrix.Norms.Operator NNReal
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
/-- Uniformization rate exceeding the sum of all physical transition rates. -/
def dom := 1+∑ x,∑ y,physical A x y
omit [DecidableEq L] [DecidableEq W] in
theorem rates_pos (x y : Site A) : 0≤physical A x y := by
  rw [physical_conjugate];
  exact div_nonneg (mul_nonneg (raw_nonneg ..) (pot_pos ..).le) (pot_pos ..).le
omit [DecidableEq L] [DecidableEq W] in
theorem dom_bound (x : Site A) : (∑ y,physical A x y)<dom A := by
  unfold dom
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun x => ∑ y,physical A x y) (fun z _ =>
    Finset.sum_nonneg fun y _ => rates_pos A z y) (Finset.mem_univ x)
  linarith
omit [DecidableEq L] [DecidableEq W] in
theorem dom_pos : 0 < dom A := by
  unfold dom
  positivity [Finset.sum_nonneg (s := Finset.univ) (f := fun x => ∑ y, physical A x y)
    (fun x _ => Finset.sum_nonneg fun y _ => rates_pos A x y)]
/-- One-step uniformization kernel obtained by rescaling the full site generator. -/
def kernel : Mat (Site A) := 1+(dom A)⁻¹ • full A
theorem kernel_prob (x : Site A) : Prob (kernel A x) := by
  have d := dom_pos A
  constructor
  · intro y; by_cases e : x = y
    · subst y
      have b := dom_bound A x
      simp [kernel, full, inv_mul_eq_div]
      have g : -1 ≤ (physical A x x - ∑ z, physical A x z) / dom A :=
        (le_div_iff₀ d).mpr (by linarith only [rates_pos A x x, b])
      linarith
    · suffices c195SimpTarget : 0 ≤ (dom A)⁻¹ * physical A x y by
        simpa [kernel, full, e] using c195SimpTarget
      exact mul_nonneg (inv_nonneg.mpr d.le) (rates_pos A x y)
  · simp [kernel, full, Matrix.one_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
/-- Clock realizing the site generator with a common jump rate and stationary entrance row. -/
def uniformClock (nm : (∑ x, rho A x) = 1) : Clock (Site A) where
  K := kernel A
  a := rho A
  rate := dom A
  stochastic x := (kernel_prob A x).2
  nonneg x := (kernel_prob A x).1
  unitStart := nm
  startNonneg x := A.pi_nonneg x.1.1 x.1.2 x.2
  rateNonneg := (dom_pos A).le
theorem genuine_clock (nm : (∑ x, rho A x) = 1) : clockQ (uniformClock A nm)=full A := by
  change dom A • (kernel A-1)=_
  simp [kernel,smul_smul,(dom_pos A).ne']
theorem full_stochastic (nm : (∑ x, rho A x) = 1) (t : ℝ≥0) (x : Site A) : Prob (exp
    ((t:ℝ) • full A) x) := by
  rw [←genuine_clock A nm];exact transition_prob ..
theorem full_expect (v : Site A → ℝ) :
    (∑ x,rho A x*testM (full A) v x)=0 := by
  have h := stationary_gradient A v
  simpa [testM,full,sub_mul,mul_sub,ite_mul,Finset.sum_sub_distrib,←Finset.sum_mul] using h
theorem ordinary_stationary (t : ℝ) (v : Site A → ℝ) :
    (∑ x,rho A x*testM (exp (t • full A)) v x)=∑ x,rho A x*v x := by
  let f (s : ℝ) := ∑ x,rho A x*testM (exp (s • full A)) v x
  have hz (s : ℝ) : HasDerivAt f 0 s := by
    have hs := HasDerivAt.fun_sum (u:=Finset.univ) (fun (x:Site A) _ => (tested_deriv
      (full A) v x s).const_mul (rho A x))
    have c := (Commute.refl (full A)).smul_right s |>.exp_right
    have hx (i : Site A) : testM (exp (s • full A)) (testM (full A) v) i=testM (full A) (testM (exp
      (s • full A)) v) i := by
      rw [←test_mul,←test_mul,c.eq]
    simp only [hx,full_expect] at hs
    exact hs
  have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) t 0
  simpa [f,testM,Matrix.one_apply,ite_mul] using h
end A62U12.Path

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B134.Path
public import LeanPool.BinaryMovieApproximation.A62U12.ZZ8PoissonMoments

/-! The actual S6 Poissonized proxy contracts native stationary entropy.
No proxy entropy bound or estimate on observable traffic is assumed. -/

@[expose] public section
namespace U12B134
open Finset Matrix A62U12 A62U12.Flow A62U12.Path A62U12.Ideal U12B105
open scoped NNReal
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem count_mixed_endpoint {π : X → ℝ} {P Q : Mat X} (πp : ∀ i, 0 < π i)
    (p : Stoch π P) (rev : ∀ i j, 0 < P i j → 0 < P j i)
    (w : ℕ → ℝ) (w0 : ∀ n, 0 ≤ w n) {m : ℝ}
    (hw : HasSum (fun n => w n * (n : ℝ)) m)
    (mix : ∀ i j, HasSum (fun n => w n * (P ^ n) i j) (Q i j)) :
    endpointKL π Q≤m*endpointKL π P := by
  let a (n : ℕ) (i j : X) := w n*endpointFlow π (P^n) i j
  let v (i j : X) := endpointFlow π Q i j
  let L (n : ℕ) (i j : X) := logLine (v i j) (v j i) (a n i j) (a n j i)
  have law (i j : X) : HasSum (fun n=>a n i j) (v i j) := by
    convert (mix i j).mul_left (π i) using 1
    · funext n
      dsimp [a,endpointFlow]
      ring
    · rfl
  have a0 (n : ℕ) (i j : X) : 0≤a n i j :=
    mul_nonneg (w0 n) (mul_nonneg (πp i).le ((stoch_pow p n).nonneg i j))
  have rr (n : ℕ) (i j : X) : 0<a n i j→0<a n j i := by
    intro h
    have wpos : 0<w n := by
      by_contra! no
      have wz := le_antisymm no (w0 n)
      simp [a,wz] at h
    have pf : 0<(P^n) i j := by
      by_contra! no
      have z := le_antisymm no ((stoch_pow p n).nonneg i j)
      simp [a,endpointFlow,z] at h
    exact mul_pos wpos (mul_pos (πp j) (ppow_reciprocal P p.nonneg rev n i j pf))
  have line (i j : X) := count_log_line (law i j) (law j i) (fun n=>a0 n i j)
    (fun n=>a0 n j i) (fun n=>rr n i j)
  have lhs : HasSum (fun n=>∑i,∑j,L n i j) (endpointKL π Q) := by
    unfold endpointKL
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j _
    exact (line i j).1
  have rhs := hw.mul_right (endpointKL π P)
  rw [←lhs.tsum_eq,←rhs.tsum_eq]
  apply Summable.tsum_le_tsum _ lhs.summable rhs.summable
  intro n
  calc
    _ ≤ ∑i,∑j,relTerm (a n i j) (a n j i) :=
      sum_le_sum (fun i _=>sum_le_sum (fun j _=>(line i j).2 n))
    _ = w n*endpointKL π (P^n) := by simp only [a,rel_scale,endpointKL,mul_sum]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (endpoint_nsteps πp p rev n) (w0 n)

theorem poisson_first {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun n=>poissonW u n*(n:ℝ)) u := by
  let U : ℝ≥0 := ⟨u,hu⟩
  have h := A62U12.Accuracy.quartic U 0 1 0 0 0
  have uc : (U:ℝ)=u := rfl
  simpa only [A62U12.Accuracy.Eval,A62U12.Accuracy.pm,poissonW,uc,
    zero_mul,one_mul,zero_add,add_zero,div_eq_mul_inv,mul_assoc] using h

theorem native_uniform_stoch (C : Rival X) : Stoch C.π (uniformStep C) := by
  refine ⟨uniformStep_nonneg C,?_,?_⟩
  · intro i
    simp only [uniformStep,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,
      (generator_sums C i).1,mul_zero,add_zero]
    exact (stoch_one C.π).row i
  · intro j
    simp only [uniformStep,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
    simp only [mul_left_comm (C.π _),←mul_sum,(generator_sums C j).2,mul_zero,add_zero]
    exact (stoch_one C.π).station j

theorem rel_diag (x : ℝ) : relTerm x x=0 := by
  by_cases h : x=0 <;> simp [relTerm,h]

theorem uniform_step_entropy (C : Rival X) :
    endpointKL C.π (uniformStep C)=(uniformRate C)⁻¹*dissipation C := by
  unfold endpointKL
  change (∑i,∑j,relTerm (endpointFlow C.π (uniformStep C) i j)
    (endpointFlow C.π (uniformStep C) j i))=(uniformRate C)⁻¹*
      (∑i,∑j,relTerm (Ideal.flux C i j) (Ideal.flux C j i))
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : i=j
  · subst j; simp only [rel_diag,mul_zero]
  · have h (i j : X) (p : i≠j) :
        endpointFlow C.π (uniformStep C) i j=(uniformRate C)⁻¹*Ideal.flux C i j := by
      rw [endpointFlow,uniformStep_off C p,Ideal.flux,mul_left_comm]
    rw [h i j e,h j i (Ne.symm e),rel_scale]

theorem proxy_endpoint_entropy (C : Rival X) {h : ℝ} (hh : 0 < h) :
    dissipation (retimedRival C h hh)=endpointKL C.π (sampledKernel C h)/h := by
  unfold endpointKL
  change (∑i,∑j,relTerm (Ideal.flux (retimedRival C h hh) i j) (Ideal.flux
    (retimedRival C h hh) j i))=
    (∑i,∑j,relTerm (endpointFlow C.π (sampledKernel C h) i j) (endpointFlow C.π
      (sampledKernel C h) j i))/h
  simp only [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : i=j
  · subst j; simp only [rel_diag,zero_div]
  · have f (i j : X) (p : i≠j) :
        Ideal.flux (retimedRival C h hh) i j=h⁻¹*endpointFlow C.π (sampledKernel C h) i j := by
      change C.π i*retimedRate C h i j=_
      simp only [retimedRate,p,ite_false,div_eq_mul_inv,endpointFlow]
      ring
    rw [f i j e,f j i (Ne.symm e),rel_scale,div_eq_mul_inv,mul_comm]

/-- Hidden stationary endpoint KL of the literal sampled rival, divided by
the time step, is at most its native entropy rate. No peak bound appears. -/
theorem actual_endpoint_entropy (C : Rival X) {h : ℝ} (hh : 0 < h) :
    endpointKL C.π (sampledKernel C h)≤h*dissipation C := by
  have Hp := mul_pos hh (uniformRate_pos C)
  have up := count_mixed_endpoint C.positive (native_uniform_stoch C)
    (uniformStep_reciprocal C) (poissonW (h*uniformRate C))
    (fun n=>(poisson_positive Hp n).le) (poisson_first Hp.le) (sampled_uniform_hasSum C h)
  apply up.trans_eq
  rw [uniform_step_entropy,←mul_assoc,mul_assoc h,
    mul_inv_cancel₀ (uniformRate_pos C).ne',mul_one]

/-- Original S6: the actual no-loop proxy at grid h contracts steady
dissipation, independently of the actual microscopic peak. -/
theorem native_poisson_proxy_entropy_contracts (C : Rival X) {h : ℝ} (hh : 0 < h) :
    dissipation (retimedRival C h hh)≤dissipation C := by
  rw [proxy_endpoint_entropy C hh,div_le_iff₀ hh,mul_comm (dissipation C)]
  exact actual_endpoint_entropy C hh

end
end U12B134

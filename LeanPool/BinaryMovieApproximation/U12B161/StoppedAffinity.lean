/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B161.RouteAffinity

/-! Retain the actual changing-color exit microstate. The sum of the
geometric affinities of all true invisible-route strata is exactly the
geometric killed semigroup followed by a geometric crossing. -/

@[expose] public section
namespace U12B161
open A62U12.Ideal A62U12.Path A62U12.Flow Matrix NormedSpace Set MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Operator
noncomputable section


variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)

/-- Symmetrized exit weight to the specified outside state, zero for an inside destination. -/
def rootExit (e : X) (j : Inside d) := if d e then 0 else symRate C j e

/-- Matrix admitting only jumps into the indicated internal state at symmetrized rates. -/
def symJump (j : Inside d) : Mat (Inside d) := fun x y=>if y=j then symRate C x j else 0

/-- Symmetrized stopped-route weight including the final dwell and outside exit. -/
def rootStop (e : X) (r : ℝ) (x : Inside d) : List (ℝ×Inside d)→ℝ
  | []=>Real.exp (-exits C x*r)*rootExit C d e x
  | (t,j)::ls=>Real.exp (-exits C x*t)*symRate C x j*rootStop e r j ls

/-- Sum over internal states of symmetrized killed propagation followed by the requested exit. -/
def rootEscape (t : ℝ) (x : Inside d) (e : X) : ℝ :=
  ∑ j,propM (U12B158.killedRoot (priorPass C d)) t x j*rootExit C d e j

/-- Indicator of one selected exit destination. -/
def oneExit (e : X) (j : X) : ℝ := if j=e then 1 else 0

theorem oneExit_pay (e : X) (j : Inside d) :
    outPay C d (oneExit e) j=(if d e then 0 else C.rate j e) := by
  simp [outPay,oneExit,mul_ite]

omit [Fintype X] [DecidableEq X] in
theorem terminal_alive_idx (x : Inside d) (ls : List (ℝ × Inside d)) :
    (ls.map Prod.snd).getLastD x=lastState x ls := by
  induction ls generalizing x with
  | nil => rfl
  | cons p ls ih => simp only [List.map_cons,List.getLastD_cons,lastState,ih]

omit [Fintype X] [DecidableEq X] in
theorem last_embed (x : Inside d) (ls : List (ℝ × Inside d)) :
    lastState (x:X) (ls.map (fun z=>(z.1,(z.2:X))))=lastState x ls := by
  induction ls generalizing x with
  | nil => rfl
  | cons p ls ih => exact ih p.2

omit [DecidableEq X] in
theorem rootStop_as_trace (e : X) (r : ℝ) (x : Inside d) (ls : List (ℝ × Inside d)) :
    rootStop C d e r x ls=
      rootTrace C r x (ls.map (fun z=>(z.1,(z.2:X))))*rootExit C d e (lastState x ls) := by
  induction ls generalizing x with
  | nil => rfl
  | cons p ls ih =>
    rcases p with ⟨t,j⟩
    simp only [rootStop,List.map_cons,rootTrace,lastState,ih,mul_assoc]

theorem exit_affinity (e : X) (j : Inside d) :
    Real.sqrt (outPay C d (oneExit e) j)*Real.sqrt (outPay (reversedRival C) d (oneExit e) j)=
      (rho C e/rho C j)*rootExit C d e j := by
  rw [oneExit_pay,oneExit_pay]
  by_cases h : d e=true
  · simp [h,rootExit]
  · simpa [h,rootExit] using rate_geometric_gauge C j e

theorem native_stopped_route_affinity (e : X) (r : ℝ) (x : Inside d) (ls : List (ℝ × Inside d)) :
    Real.sqrt (silentRoute C d (oneExit e) r x ls)*
      Real.sqrt (silentRoute (reversedRival C) d (oneExit e) r x ls)=
      (rho C e/rho C x)*rootStop C d e r x ls := by
  rw [silent_native_record, silent_native_record,terminal_alive_idx d,rootStop_as_trace]
  rw [Real.sqrt_mul (native_horizon_nonneg C ..),
    Real.sqrt_mul (native_horizon_nonneg (reversedRival C) ..)]
  rw [show ∀ A B U V : ℝ,(A*B)*(U*V)=(A*U)*(B*V) by intros;ring]
  rw [native_route_affinity C,last_embed d,exit_affinity C d]
  field_simp [(rho_pos C (↑(lastState (X:=Inside d) x ls):X)).ne',(rho_pos C x).ne']

omit [DecidableEq X] in
theorem rootStop_nonneg (e : X) (r : ℝ) (x : Inside d) (ls : List (ℝ × Inside d)) :
    0≤rootStop C d e r x ls := by
  induction ls generalizing x with
  | nil =>
    apply mul_nonneg (Real.exp_pos _).le
    unfold rootExit
    split
    · exact le_rfl
    · exact symRate_nonneg C _ _
  | cons p ls ih =>
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (symRate_nonneg C x p.2)) (ih p.2)

theorem symmetric_split_killed :
    frozen C d+(∑ j,symJump C d j)=U12B158.killedRoot (priorPass C d) := by
  ext i j
  simp only [Matrix.add_apply,Matrix.sum_apply,symJump,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  by_cases h : i=j
  · subst j
    simp only [frozen,diagonal_apply_eq,symRate,C.loop,Real.sqrt_zero,zero_mul,add_zero,
      U12B158.killedRoot,ite_true,killedQ,priorPass,color_loss]
    change -exits C i=C.rate i i-exits C i
    rw [C.loop,zero_sub]
  · simp [frozen,h,U12B158.killedRoot,priorPass,colorPassage,symRate]

theorem rootStop_stratum (e : X) (r : ℝ) (x : Inside d) (ls : List (ℝ × Inside d)) :
    atState d x (rootExit C d e) (stratumM (frozen C d)
      (symJump C d) r ls)=rootStop C d e r x ls := by
  have hold (t : ℝ) (y : Inside d) (v : Inside d→ℝ) :
      testM (propM (frozen C d) t) v y=Real.exp (-exits C y*t)*v y := by
    simp [frozen_form,testM,diagonal_apply,ite_mul]
  have jump (i j : Inside d) (v : Inside d→ℝ) : testM (symJump C d j) v i=symRate C i j*v j := by
    simp [testM,symJump,ite_mul]
  change testM _ _ _=_
  induction ls generalizing x with
  | nil => rw [stratumM,hold,rootStop]
  | cons a ls ih =>
    rcases a with ⟨t,j⟩
    simp only [stratumM,test_mul,hold,jump,ih,rootStop,mul_assoc]

theorem rootStop_exhaustion (e : X) (x : Inside d) {t : ℝ} (ht : 0 ≤ t) :
    (⨆ n,positiveSimplex n t (fun ls r=>ENNReal.ofReal (rootStop C d e r x ls)))=
      ENNReal.ofReal (rootEscape C d t x e) := by
  simp_rw [←rootStop_stratum C d]
  have p (ls : List (ℝ×Inside d)) (r : ℝ) :
      0≤atState d x (rootExit C d e) (stratumM (frozen C d) (symJump C d) r ls) :=
    rootStop_stratum C d e r x ls ▸ rootStop_nonneg C d e r x ls
  rw [exhausted_positive_test _ _ t ht _ p,symmetric_split_killed]
  rfl

theorem exact_native_exit_affinity (e : X) (x : Inside d) {t : ℝ} (ht : 0 ≤ t) :
    (⨆ n,positiveSimplex n t (fun ls r=>ENNReal.ofReal
      (Real.sqrt (silentRoute C d (oneExit e) r x ls)*
        Real.sqrt (silentRoute (reversedRival C) d (oneExit e) r x ls))))=
      ENNReal.ofReal ((rho C e/rho C x)*rootEscape C d t x e) := by
  have n0 : 0≤rho C e/rho C x := div_nonneg (rho_pos C e).le (rho_pos C x).le
  simp_rw [native_stopped_route_affinity C d e,ENNReal.ofReal_mul n0]
  simp_rw [simplex_factor _ _ _ _ ENNReal.ofReal_ne_top]
  rw [←ENNReal.mul_iSup,rootStop_exhaustion C d e x ht,←ENNReal.ofReal_mul n0]

end
end U12B161

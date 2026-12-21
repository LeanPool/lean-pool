/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B200.SingleFlankVector
public import LeanPool.BinaryMovieApproximation.U12B161.StoppedAffinity

/-! The true central geometric segment ends in its last residence
and the terminal endpoint vector, not an additional crossing hazard. -/

@[expose] public section
namespace U12B203
open Set MeasureTheory A62U12.Ideal A62U12.Flow U12B161 U12B169 U12B200 Matrix
open A62U12.Path hiding flux density
open scoped ENNReal Matrix Matrix.Norms.Operator
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem literal_core_route (C : Rival X) {n : ℕ} (z : Trace X n) :
    rootTrace C (z (Fin.last n)).2 (z 0).1 (nativeGaps z)=coreWeight C z := by
  induction n with
  | zero => simp [nativeGaps,rootTrace,coreWeight,holdProd,stepProd,Fin.last_zero]
  | succ n ih =>
    let w : Trace X n := fun i=>z i.succ
    have e : (z (Fin.last (n+1))).2=(w (Fin.last n)).2 := by simp [w]
    rw [nativeGaps_succ,e,rootTrace]
    change Real.exp (-exits C (z 0).1*(z 0).2)*symRate C (z 0).1 (z 1).1*
      rootTrace C (w (Fin.last n)).2 (w 0).1 (nativeGaps w)=_
    rw [ih]
    have hh : holdProd C z=Real.exp (-exits C (z 0).1*(z 0).2)*holdProd C w := Fin.prod_univ_succ _
    have ss : stepProd (symRate C) z=symRate C (z 0).1 (z 1).1*stepProd (symRate C) w := by
      unfold stepProd
      exact (Fin.prod_univ_succ _).trans (by simp [w,Fin.castSucc_succ])
    rw [coreWeight,coreWeight,hh,ss]
    ring

variable (C : Rival X) (c : X → Bool)

/-- Weight a route within the selected side by its root-trace factor and its final-state test
value. -/
def endRoute (w : X → ℝ) (x : Inside c) (ls : List (ℝ × Inside c)) (r : ℝ) : ℝ :=
  rootTrace C r x (ls.map fun q=>(q.1,(q.2:X)))*w ((lastState x ls:Inside c):X)

/-- Nonnegative extended-real payoff obtained from the endpoint-weighted route. -/
def endPay (w : X → ℝ) (x : Inside c) (ls : List (ℝ × Inside c)) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (endRoute C c w x ls r)

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem end_route_nonneg (w : X → ℝ) (w0 : ∀ x, 0 ≤ w x) (x : Inside c)
    (ls : List (ℝ × Inside c)) (r : ℝ) : 0≤endRoute C c w x ls r :=
  mul_nonneg (rootTrace_nonneg C ..) (w0 _)

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem end_route_nil (w : X → ℝ) (x : Inside c) (r : ℝ) :
    endRoute C c w x [] r=Real.exp (-exits C x*r)*w x := rfl

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem end_route_cons (w : X → ℝ) (x y : Inside c) (s : ℝ) (ls : List (ℝ × Inside c)) (r : ℝ) :
    endRoute C c w x ((s,y)::ls) r=
      Real.exp (-exits C x*s)*symRate C x y*endRoute C c w y ls r := by
  unfold endRoute
  simp [rootTrace,lastState,mul_assoc]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem end_route_stratum (w : X → ℝ) (x : Inside c) (ls : List (ℝ × Inside c)) (r : ℝ) :
    atState c x (fun y=>w y) (stratumM (frozen C c) (symJump C c) r ls)=
      endRoute C c w x ls r := by
  have hold (t : ℝ) (y : Inside c) (v : Inside c→ℝ) :
      testM (propM (frozen C c) t) v y=Real.exp (-exits C y*t)*v y := by
    simp [frozen_form,testM,diagonal_apply,ite_mul]
  have jump (i j : Inside c) (v : Inside c→ℝ) : testM (symJump C c j) v i=symRate C i j*v j := by
    simp [testM,symJump,ite_mul]
  change testM _ _ _=_
  induction ls generalizing x with
  | nil => rw [stratumM,hold,end_route_nil]
  | cons a ls ih =>
    rcases a with ⟨t,j⟩
    simp only [stratumM,test_mul,hold,jump,ih,end_route_cons,mul_assoc]

/-- Apply the propagator of the killed root matrix to an endpoint test at the given starting
state. -/
def endKernel (w : X → ℝ) (x : Inside c) (t : ℝ) :=
  testM (propM (U12B158.killedRoot (priorPass C c)) t) (fun j=>w j) x

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem end_kernel_continuous (w : X → ℝ) (x : Inside c) : Continuous (endKernel C c w x) := by
  exact (atState c x (fun j=>w j)).continuous.comp (continuous_prop _)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem end_kernel_nn (w : X → ℝ) (w0 : ∀ x, 0 ≤ w x) (x : Inside c) {t : ℝ} (t0 : 0 ≤ t) :
    0≤endKernel C c w x t := by
  unfold endKernel testM
  exact Finset.sum_nonneg fun j _=>mul_nonneg
    (U12B158.killed_root_semigroup (priorPass C c) t0 x j).1 (w0 j)

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Exact all-strata geometric center law with arbitrary nonnegative
terminal vector on the true central color, with no extra exit rate. -/
theorem end_route_exhaustion (w : X → ℝ) (w0 : ∀ x, 0 ≤ w x) (x : Inside c) {t : ℝ} (ht : 0 ≤ t) :
    (⨆ n,positiveSimplex n t (endPay C c w x))=ENNReal.ofReal (endKernel C c w x t) := by
  unfold endPay
  simp_rw [←end_route_stratum C c]
  have p (ls : List (ℝ×Inside c)) (r : ℝ) :
      0≤atState c x (fun y=>w y) (stratumM (frozen C c) (symJump C c) r ls) :=
    (end_route_stratum C c w x ls r).symm ▸ end_route_nonneg C c w w0 x ls r
  rw [exhausted_positive_test _ _ t ht _ p,symmetric_split_killed]
  rfl

end
end U12B203

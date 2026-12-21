/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZXStationaryKernel

/-! Right censoring and ordinary-origin residuals use the same CP10 timed
rows, not separately fitted inputs. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open A62U12.Flow A62U12.Palm A62U12.Physical A62U12.Mark A62U12.Family A62U12.Bridge
  NormedSpace Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology ENNReal NNReal
variable {Y : Type*} [Fintype Y] [DecidableEq Y]
theorem exit_tail (D : Branch Y) (w : Y → ℝ) (hw : ∀ x, 0 ≤ w x) (s : ℝ) (hs : 0 ≤ s) :
    IntegrableOn (flux D w D.exit) (Ioi s) ∧ (∫ t in Ioi s,flux D w D.exit t)=flux D w (fun _ =>
      1) s := by
  have test : testM (doobQ D) (fun _ =>
    1)=fun y => -D.exit y := by funext y;simp [killed_action,Branch.motion]
  have hd t (_ : t∈Ici s) : HasDerivAt (fun t => -flux D w
    (fun _ => 1) t) (flux D w D.exit t) t := by
    have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun (x:Y) _ => (tested_deriv (doobQ D)
      (fun _ => 1) x t).const_mul (w x))
    rw [test] at h
    change HasDerivAt (-flux D w (fun _ => 1)) _ t
    have en : (∑ x,w x * testM (exp (t • doobQ D))
      (fun y => -D.exit y) x) = -flux D w D.exit t := by
      simp only [flux,testM,mul_neg,Finset.sum_neg_distrib]
    rw [en] at h
    rw [←neg_neg (flux D w D.exit t)];exact h.neg
  have nn t (ht : t ∈ Ioi s) : 0≤flux D w D.exit t := by
    apply Finset.sum_nonneg;intro x _;apply mul_nonneg (hw x)
    apply Finset.sum_nonneg;intro y _;rw [killed_transition]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      ((transition_prob D.toClock ⟨t,hs.trans ht.out.le⟩ x).1 y)) (D.pos _).le)
      (D.pos _).le) (div_nonneg (D.exitNonneg _) (D.pos _).le)
  have h0 : Tendsto (fun t => -flux D w (fun _ => 1) t) atTop (𝓝 0) := by
    simpa using (flux_decay D w _ hw (fun _ => zero_le_one)).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd nn h0,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd nn h0];ring
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
theorem right_censor (u : W) (s : ℝ) (hs : 0 ≤ s) :
    survive A u s = ∫ t in Ioi s,density A u t := by
  let D l := A.D (A.mark u) l
  have ep l := exit_tail (D l) (A.entry u l) (fun i => div_nonneg (mul_nonneg ((D l).startNonneg _)
    ((D l).pos _).le) (A.ppos _).le) s hs
  have eq (t : ℝ) : density A u t= ∑ l,flux (D l) (A.entry u l) (D l).exit t := by
    simp only [density,enter,flux,silent_on,D,hazardVec]
  simp_rw [eq];rw [integral_finsetSum _ (fun l _ => (ep l).1)]
  simp_rw [fun l => (ep l).2]
  simp only [survive,enter,silent_on,D,flux]
theorem no_boundary_double_tail (u : W) (s : ℝ) (hs : 0 ≤ s) :
    atOrigin A u (micro A s []) = A.ν u * (∫ t in Ioi s, ∫ r in Ioi t, density A u r) := by
  rw [stationary_no_boundary A u s hs]
  congr 1; apply setIntegral_congr_fun measurableSet_Ioi; intro t ht;
  exact right_censor A u t (hs.trans ht.out.le)
variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
    (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
    (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "A0" => wordMachine k u J B ha G cal
theorem s2_timed_row (w : Reg k) (s : ℝ≥0) :
    ENNReal.ofReal (density A0 w s)=timedRow k u J B ha G cal (w,s) := by
  congr 1
  simp only [density,enter,silent_on,hazardVec,testM,Finset.mul_sum,mul_assoc]
end A62U12.Path

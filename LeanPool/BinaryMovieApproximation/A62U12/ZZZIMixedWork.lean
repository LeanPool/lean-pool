/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZHWeightedBranches

/-! Distinct stopping bands are permitted. On the second Green row, the
actual stationary internal work is exactly a convex combination of the
family-specific endpoint payments, not a sum over all counters. -/

@[expose] public section
noncomputable section


namespace A62U12.Family
open A62U12.Palm A62U12.Flow A62U12.Mark A62U12.Work A62U12.Physical
variable {C W : Type*} [Fintype C] [DecidableEq C] [Fintype W]
    {M : C → Type*} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
/-- Register that redraws its mark independently from the same probability row at every
transition. -/
def iidReg {T : Type*} [Fintype T] [DecidableEq T] (p : T → ℝ) (hp : Prob p) : Register T T p where
  m := id
  ν := p
  R _ := p
  ν0 := hp.1
  ν1 := hp.2
  r0 _ := hp.1
  r1 _ := hp.2
  inv j := by rw [←Finset.sum_mul,hp.2,one_mul]
  fiber j := by simp
variable (B J : ℕ) {a : ℝ} (D : C → Finset ℝ) (g : (i : C) → ℝ → M i → ℝ) (ha : 0 < a)
  (G : ∀ i, Guarantees B J (D i) (g i) a) (low : ∀ i m, a ≤ target (g i) m) (w : C → ℝ)
  (hw : ∀ i, 0 < w i) (R : Register W (Sigma M) (joint w g)) (hB : 0 < B)
  (hg : ∀ i t, Prob (g i t)) (mg : ∀ i m, Measurable (fun t => g i t m))
/-- Single-class machine with an independent register drawn from that class’s target mark law. -/
def localMachine (i : C) := machine B J (D i) (g i) ha (G i) (low i)
  (iidReg (target (g i)) (marginal_prob (hg i) (mg i)))
/-- Adaptive-work inputs for the standalone machine of one class. -/
def localWork (i : C) := workInputs B J (D i) (g i) ha (G i) (low i)
  (iidReg (target (g i)) (marginal_prob (hg i) (mg i))) hB (hg i) (mg i)
include hB hg mg
theorem combinedLift (sumw : ∑ i, w i = 1) :
    Lift (combine B J D g ha G low w hw R) (baseClock B J J) (cut (widthN B) (Sigma M) J) where
  init q l v := prefix_start B J (Nat.le_of_lt_succ l.isLt) v
  gen q l v z := concrete_prefix _ _ _ _ _ _ _ _ v z
  part z := by
    rw [Fintype.sum_sigma]
    have part i := (assemble (localWork B J D g ha G low hB hg mg i)).lift.part z
    change (∑ i,∑ m,∑ l,w i*(physicalBranch B J (D i) (g i) ha (G i) m l).b _) = 1
    simp only [←Finset.mul_sum]
    convert sumw using 1
    apply Finset.sum_congr rfl;intro i _;exact (congrArg (w i * ·) (part i)).trans (mul_one _)
theorem combined_mass (sumw : ∑ i, w i = 1) :
    (∑ x,rho (combine B J D g ha G low w hw R) x)=1 := by
  let P := combinedLift B J D g ha G low w hw R hB hg mg sumw
  rw [sum_site];exact (stationary_palm_certificate _ _ _ P.init P.gen P.part).1.1
theorem exact_mixed_work (sumw : ∑ i, w i = 1) :
    traffic (combine B J D g ha G low w hw R)=∑ i,w i * traffic (localMachine B J D g ha G low hg mg
      i) := by
  let A := combine B J D g ha G low w hw R
  let F := baseClock B J J
  let P := combinedLift B J D g ha G low w hw R hB hg mg sumw
  let r := fun l : Fin (J+1) => workPrefix pay l.val
  have esc (q : Sigma M) (l : Fin (J+1)) (x : states B l) :
      (∑ j,Stopped.q (A.D q l).toClock x j)=r l := by
    apply concrete_escape;intro t;dsimp [widthN];positivity
  have loc (i : C) := traffic_endpoint (assemble (localWork B J D g ha G low hB hg mg i)).lift r
      (assemble (localWork B J D g ha G low hB hg mg i)).escape
  change traffic A=_
  rw [traffic_endpoint P r esc]
  let b (i : C) (z : states B J) (l : Fin (J+1)) := ∑ m,
    (physicalBranch B J (D i) (g i) ha (G i) m l).b (restrictV (widthN B)
      (Nat.le_of_lt_succ l.isLt) z)
  have lc i : traffic (localMachine B J D g ha G low hg mg i)=
      ∑ z,(renew F).g z*∑ l,b i z l*r l := loc i
  simp_rw [lc]
  have sc (z : states B J) (l : Fin (J+1)) : (∑ q,(A.D q l).b
    (cut _ _ J q l z))=∑ i,w i*b i z l := by
    rw [Fintype.sum_sigma];simp [b,A,combine,weightBranch,cut,Finset.mul_sum]
  change (∑ z,(renew F).g z*∑ l,(∑ q,(A.D q l).b (cut _ _ J q l z))*r l)=_
  simp_rw [sc]
  let t (z : states B J) (l : Fin (J+1)) (i : C) := (renew F).g z*((w i*b i z l)*r l)
  have rearr (z : states B J) : (∑ l,∑ i,t z l i)=∑ i,∑ l,t z l i := Finset.sum_comm
  simp only [Finset.sum_mul,Finset.mul_sum]
  change (∑ z,∑ l,∑ i,t z l i)=_
  simp_rw [rearr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro z _
  apply Finset.sum_congr rfl;intro l _;dsimp [t];ring
theorem mixed_traffic_bound (sumw : ∑ i, w i = 1) :
    traffic (combine B J D g ha G low w hw R)≤
      (∑ i,w i*(3+36*(6*((D i).card:ℝ)+1)))*(2:ℝ)^J := by
  rw [exact_mixed_work B J D g ha G low w hw R hB hg mg sumw,Finset.sum_mul]
  apply Finset.sum_le_sum;intro i _;rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (actual_traffic (assemble
    (localWork B J D g ha G low hB hg mg i))) (hw i).le
end A62U12.Family

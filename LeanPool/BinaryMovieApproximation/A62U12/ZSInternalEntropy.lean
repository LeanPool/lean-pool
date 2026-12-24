/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZRRegisterExcursion
public import LeanPool.BinaryMovieApproximation.A62U12.MTelescope

/-! The actual *internal* stationary entropy numerator charges the potential
oscillation once per visit. Virtual diagonal events have zero traffic here. -/

@[expose] public section
noncomputable section
namespace A62U12.Stopped
open A62U12.Palm
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Doob tilt of the clock’s off-diagonal jump rates. -/
def trueRate (D : Branch X) := tilt (q D.toClock) D.h
/-- Log ratio of the forward and reverse rates on an oriented edge. -/
def affinity (Q : X → X → ℝ) (i j : X) := Real.log (Q i j / Q j i)
/-- Occupation-weighted total rate of jumps within the conditioned branch. -/
def internalTraffic (D : Branch X) := ∑ i, D.occ i * ∑ j, trueRate D i j
/-- Occupation-weighted internal jump rates multiplied by their log forward/reverse ratios. -/
def internalEntropy (D : Branch X) := ∑ i, D.occ i * ∑ j, trueRate D i j * affinity (trueRate D) i j

theorem trueRate_eq (D : Branch X) (i j : X) :
    trueRate D i j = if j=i then 0 else D.inside i j := by
  by_cases e : j=i <;> simp [trueRate,tilt,q,Branch.inside,e]; ring
omit [DecidableEq X] in
theorem occ_nonneg (D : Branch X) (i : X) : 0 ≤ D.occ i := by
  exact mul_nonneg ((green_law D.K D.a D.stochastic D.nonneg D.unitStart
    D.startNonneg D.rateNonneg).2 i) (D.pos i).le

/-- Primitive assumptions concern only base edge reciprocity/affinity and the
range of log h. No bound on entropy, traffic or the number of jumps is assumed. -/
theorem internal_entropy_budget (D : Branch X) (c lo B : ℝ)
    (rev : ∀ i j, 0 < q D.toClock i j → 0 < q D.toClock j i)
    (base : ∀ i j, 0 < q D.toClock i j → affinity (q D.toClock) i j ≤ c)
    (hlo : ∀ i, lo ≤ Real.log (D.h i)) (hhi : ∀ i, Real.log (D.h i) ≤ lo + B) :
    internalEntropy D ≤ c * internalTraffic D + (2*B) * mass D := by
  let v (i : X) := 2*(Real.log (D.h i)-lo)
  have v0 (i : X) : 0 ≤ v i := by dsimp [v]; linarith only [hlo i]
  have vB (i : X) : v i ≤ 2*B := by dsimp [v]; linarith only [hhi i]
  have rr (i j : X) : 0 ≤ trueRate D i j :=
    div_nonneg (mul_nonneg (q_nonneg _ _ _) (D.pos _).le) (D.pos _).le
  have grad (i j : X) : trueRate D i j * (v j-v i) = D.inside i j * (v j-v i) := by
    by_cases e : j=i <;> simp [trueRate_eq,e]
  have pt (i j : X) : trueRate D i j * affinity (trueRate D) i j ≤
      c*trueRate D i j + D.inside i j*(v j-v i) := by
    rw [←grad]
    by_cases hf : 0 < q D.toClock i j
    · have he := doob_affinity hf (rev i j hf) (D.pos i) (D.pos j)
      change affinity (trueRate D) i j = affinity (q D.toClock) i j +
        2*(Real.log (D.h j)-Real.log (D.h i)) at he
      have ha : affinity (trueRate D) i j ≤ c+(v j-v i) := by
        dsimp [v]; linarith only [he,base i j hf]
      have hm := mul_le_mul_of_nonneg_left ha (rr i j); linarith
    · have hz : q D.toClock i j = 0 := (le_of_not_gt hf).antisymm (q_nonneg _ _ _)
      simp [trueRate,tilt,hz]
  have e0 (i : X) : 0 ≤ D.occ i*D.exit i :=
    mul_nonneg (occ_nonneg _ _) (div_nonneg (D.exitNonneg _) (D.pos _).le)
  have s0 : 0 ≤ ∑ i, D.start i*v i := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (D.startNonneg i) (D.pos i).le) (v0 i))
  have em : (∑ i, D.occ i * (D.exit i * v i)) ≤ (2*B)* mass D := by
    simp only [←mul_assoc]
    calc
      _ ≤ ∑ i, (D.occ i*D.exit i)*(2*B) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (vB i) (e0 i)
      _ = _ := by rw [←Finset.sum_mul,D.exit_mass,mul_comm]; rfl
  have bal := D.weak_balance v
  simp only [mul_sub,Finset.sum_sub_distrib] at bal
  have ub : (∑ i, D.occ i * D.motion v i) ≤ (2*B)* mass D := by linarith only [bal,em,s0]
  have row (i : X) : (∑ j, trueRate D i j * affinity (trueRate D) i j) ≤
      c*(∑ j, trueRate D i j) + D.motion v i := by
    simpa only [Finset.sum_add_distrib,←Finset.mul_sum,Branch.motion] using
      (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => pt i j))
  calc
    internalEntropy D ≤ ∑ i, D.occ i * (c*(∑ j, trueRate D i j)+D.motion v i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (occ_nonneg _ _)
    _ = c*internalTraffic D + ∑ i, D.occ i*D.motion v i := by
      simp only [mul_add,Finset.sum_add_distrib,internalTraffic,Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro i _; ring_nf
    _ ≤ _ := by linarith only [ub]
end A62U12.Stopped

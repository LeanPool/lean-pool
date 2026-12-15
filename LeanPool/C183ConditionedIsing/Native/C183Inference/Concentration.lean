/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Inference.PosteriorVariance
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Concentration of conditional variance under the site-mark prior. -/

@[expose] public section
namespace C183Inference
open C183Dipole C183Posterior C183Gradient C183Unsigned C183X Finset
open MeasureTheory ProbabilityTheory unitInterval
noncomputable section

variable {L : ℕ} [NeZero L]

open scoped Classical in
private theorem postTerm_reads (p : I) (y : ZMod L) : Reads (localRows y) (posteriorTerm p y) := by
  intro a b h
  unfold posteriorTerm
  have ha : ∀ i∈rowSites y, a i=b i := fun i hi=>h i (mem_union_left _ hi)
  rw [W_reads y a b h,rowScore_read y a b ha]

open scoped Classical in
private def overlapRows (y : ZMod L) : Finset (ZMod L) := {y,y-1,y+1,y-2,y+2}

open scoped Classical in
omit [NeZero L] in
private theorem overlap_card (y : ZMod L) : (overlapRows y).card≤5 := by
  unfold overlapRows
  have h1 := card_insert_le y ({y-1,y+1,y-2,y+2} : Finset (ZMod L))
  have h2 := card_insert_le (y-1) ({y+1,y-2,y+2} : Finset (ZMod L))
  have h3 := card_insert_le (y+1) ({y-2,y+2} : Finset (ZMod L))
  have h4 := card_insert_le (y-2) ({y+2} : Finset (ZMod L))
  simp only [card_singleton] at h4
  omega

open scoped Classical in
private theorem disjoint_off_cycle {y z : ZMod L} (h : z ∉ overlapRows y) :
    Disjoint (localRows y) (localRows z) := by
  rw [Finset.disjoint_left]
  intro i hy hz
  apply h
  have a : i.2=y ∨ i.2=y-1 ∨ i.2=y+1 := by
    simpa [localRows_spec] using hy
  have b : i.2=z ∨ i.2=z-1 ∨ i.2=z+1 := by
    simpa [localRows_spec] using hz
  rcases b with b|b|b
  · rcases a with a|a|a <;> rw [←b,a] <;> simp [overlapRows]
  · have e : z=i.2+1 := by rw [b]; ring
    rw [e]
    rcases a with a|a|a
    · rw [a]
      simp [overlapRows]
    · rw [a,sub_add_cancel]
      simp [overlapRows]
    · rw [a,show y+1+1=y+2 by ring]
      simp [overlapRows]
  · have e : z=i.2-1 := by rw [b]; ring
    rw [e]
    rcases a with a|a|a
    · rw [a]
      simp [overlapRows]
    · rw [a,show y-1-1=y-2 by ring]
      simp [overlapRows]
    · rw [a,add_sub_cancel_right]
      simp [overlapRows]

open scoped Classical in
private theorem sech_bound (u : ℝ) : 0≤sechSq u ∧ sechSq u≤1 := by
  unfold sechSq
  refine ⟨by positivity,(inv_le_one₀ (by positivity)).2 ?_⟩
  rw [Real.cosh_sq']
  linarith [sq_nonneg (Real.sinh u)]

open scoped Classical in
private theorem term_variance_bound (hL : 3 ≤ L) (p : I) (y : ZMod L) :
    Var[posteriorTerm p y; iid p (Site L)] ≤ 48*Real.exp (3/8)*(L:ℝ)^2 := by
  rw [variance_eq_sub (finiteMemLp (posteriorTerm p y))]
  apply (sub_le_self _ (sq_nonneg _)).trans
  apply (le_trans ?_ (actual_row_fourth_bound hL p y))
  apply integral_mono (finiteIntegrable p _) (finiteIntegrable p _)
  intro a
  have h := sech_bound (halfLogOdds p*S y a)
  have hq : sechSq (halfLogOdds p*S y a)^2≤1 := by
    nlinarith only [h.1,h.2,mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  change (posteriorTerm p y a)^2≤(W y a)^4
  unfold posteriorTerm
  rw [mul_pow,show ((W y a)^2)^2 = (W y a)^4 by ring]
  exact mul_le_of_le_one_right (by nlinarith [sq_nonneg ((W y a)^2)]) hq

open scoped Classical in
private theorem local_cov_bound (hL : 3 ≤ L) (p : I) (y z : ZMod L) :
    cov[posteriorTerm p y,posteriorTerm p z;iid p (Site L)]≤
      48*Real.exp (3/8)*(L:ℝ)^2 := by
  let μ := iid p (Site L)
  let Y := posteriorTerm p y
  let Z := posteriorTerm p z
  let yc (a : Word L) := Y a-(∫ b,Y b ∂μ)
  let zc (a : Word L) := Z a-(∫ b,Z b ∂μ)
  have h (a : Word L) : yc a*zc a ≤ (yc a^2+zc a^2)/2 := by
    nlinarith only [sq_nonneg (yc a-zc a)]
  change (∫ a,yc a*zc a ∂μ)≤_
  apply (integral_mono (finiteIntegrable p _) (finiteIntegrable p _) h).trans
  rw [integral_div,integral_add (finiteIntegrable p _) (finiteIntegrable p _)]
  have hy := term_variance_bound hL p y
  have hz := term_variance_bound hL p z
  rw [variance_eq_integral (measurable_of_finite Y).aemeasurable] at hy
  rw [variance_eq_integral (measurable_of_finite Z).aemeasurable] at hz
  change (∫ a,yc a^2 ∂μ)≤_ at hy
  change (∫ a,zc a^2 ∂μ)≤_ at hz
  linarith only [hy,hz]

open scoped Classical in
private theorem term_sum_variance (hL : 3 ≤ L) (p : I) :
    Var[fun a : Word L=>∑ y,posteriorTerm p y a;iid p (Site L)]≤
      240*Real.exp (3/8)*(L:ℝ)^3 := by
  let K := 48*Real.exp (3/8)*(L:ℝ)^2
  let C (y z : ZMod L) := cov[posteriorTerm p y,posteriorTerm p z;iid p (Site L)]
  have hq (y z : ZMod L) : C y z ≤ (if z∈overlapRows y then K else 0) := by
    by_cases h : z∈overlapRows y
    · rw [ite_eq_left h]
      exact local_cov_bound hL p y z
    · rw [ite_eq_right h]
      unfold C
      rw [(independent p (disjoint_off_cycle h) (postTerm_reads p y)
        (postTerm_reads p z)).covariance_eq_zero
        (finiteMemLp _) (finiteMemLp _)]
  have cnt (y : ZMod L) : (∑ z : ZMod L,if z∈overlapRows y then K else 0)≤5*K := by
    rw [←sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap_card y) (by dsimp [K]; positivity)
  rw [variance_fun_sum (fun y : ZMod L=>finiteMemLp (posteriorTerm p y))]
  change (∑ y,∑ z,C y z)≤_
  calc
    _ ≤ ∑ _y : ZMod L,5*K := sum_le_sum fun y _ => (sum_le_sum (fun z _=>hq y z)).trans (cnt y)
    _ = _ := by simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,K];ring

open scoped Classical in
/-- On the actual iid torus, the posterior variance of the original full
domino current concentrates about its exact deterministic finite-size mean.
No Gaussian limit for the log odds or any distributional Gaussian
approximation is used. -/
theorem actual_posterior_variance_concentration (hL : 3 ≤ L) (p : I)
    (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ} (ht : 0 < t) :
    E p (fun a : Word L=>(normalizedPosteriorVariance p t a-noiseFraction p L/16)^2)≤
      240*Real.exp (3/8)/(L:ℝ) := by
  let F := normalizedPosteriorVariance (L:=L) p t
  rw [←actual_posterior_variance_mean hL p hp hq ht]
  change (∫ a,(F a-(∫ b,F b ∂iid p (Site L)))^2 ∂iid p (Site L))≤_
  rw [←variance_eq_integral (measurable_of_finite F).aemeasurable]
  have eq : F = fun a : Word L=>((L:ℝ)^2)⁻¹ * ∑ y,posteriorTerm p y a := by
    funext a
    simp [F,normalizedPosteriorVariance,actual_posterior_variance_sum p hp hq ht,div_eq_inv_mul]
  rw [eq,variance_const_mul]
  apply (mul_le_mul_of_nonneg_left (term_sum_variance hL p) (sq_nonneg _)).trans_eq
  have h0 : (L:ℝ)≠0 := by exact_mod_cast (NeZero.ne L)
  field_simp

end
end C183Inference

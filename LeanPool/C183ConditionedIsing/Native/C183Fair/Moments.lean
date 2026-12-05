/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Fair.Plaquette

/-! Exact unconditional covariance for any two literal sets of plaquette
origins. This does not assert spatial independence of intersecting boxes. -/

@[expose] public section

namespace C183Fair
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Dipole C183Gradient C183Screened C183Cold C183X in
/-- The sum of the cubic plaquette field over a set of torus origins. -/
def cubicSubsetSum (S : Finset (Site L)) (a : Site L → Bool) : ℝ :=
  ∑ p∈S,cubicPlaquette p a

open Classical Finset C183Dipole C183Gradient C183Screened C183Cold C183X in
omit [NeZero L] in
theorem cubic_subset_literal_weighted_walsh (S : Finset (Site L)) (a : Site L → Bool) :
    cubicSubsetSum S a =
      ∑ j∈S×ˢ(univ:Finset Corner),
        (cubicSign j.2/8)*physicalCharacter (physicalTriple j.1 j.2) a := by
  unfold cubicSubsetSum cubicPlaquette
  rw [sum_product]

open Classical Finset C183Dipole C183Gradient C183Screened C183Cold C183X in
theorem cubic_subset_exact_fair_center (L3 : 3 ≤ L) (S : Finset (Site L)) :
    fairMean (cubicSubsetSum S)=0 := by
  change fairMean (fun a=>cubicSubsetSum S a)=0
  simp_rw [cubic_subset_literal_weighted_walsh]
  rw [fair_mean_finset_sum]
  apply sum_eq_zero
  intro j _
  rw [fair_mean_const_mul,
    fair_nonempty_character_center (physicalTriple j.1 j.2)
      (card_pos.mp (by rw [physical_triple_count_three L3]; decide)),mul_zero]

open Classical Finset C183Dipole C183Gradient C183Screened C183Cold C183X in
private theorem cubic_pair_expectation (L3 : 3 ≤ L) (j k : Site L × Corner) :
    fairMean (fun a=>
      ((cubicSign j.2/8)*physicalCharacter (physicalTriple j.1 j.2) a)*
      ((cubicSign k.2/8)*physicalCharacter (physicalTriple k.1 k.2) a))=
      if j=k then (1/64:ℝ) else 0 := by
  have e (a : Site L→Bool) :
      (cubicSign j.2/8*physicalCharacter (physicalTriple j.1 j.2) a)*
        (cubicSign k.2/8*physicalCharacter (physicalTriple k.1 k.2) a) =
      (cubicSign j.2/8*(cubicSign k.2/8))*
        (physicalCharacter (physicalTriple j.1 j.2) a*
          physicalCharacter (physicalTriple k.1 k.2) a) := by ring
  simp_rw [e]
  rw [fair_mean_const_mul,fair_physical_character_orthogonality]
  by_cases h : j=k
  · subst k
    simp only [ite_true,mul_one]
    unfold cubicSign
    cases j.2.1 <;> norm_num
  · have n : physicalTriple j.1 j.2≠physicalTriple k.1 k.2 :=
      fun e=>h (true_physical_triple_label_injective L3 e)
    simp [h,n]

open Classical Finset C183Dipole C183Gradient C183Screened C183Cold C183X in
theorem exact_actual_cubic_subset_covariance (L3 : 3 ≤ L) (S T : Finset (Site L)) :
    fairMean (fun a=>cubicSubsetSum S a*cubicSubsetSum T a) =
      ((S∩T).card:ℝ)/16 := by
  simp_rw [cubic_subset_literal_weighted_walsh,sum_mul,mul_sum,fair_mean_finset_sum,
    cubic_pair_expectation L3]
  have H (j : Site L×Corner) :
      (∑ k∈T×ˢ(univ:Finset Corner),if j=k then (1/64:ℝ) else 0)=
        if j.1∈T then (1/64:ℝ) else 0 := by
    rw [sum_ite_eq]
    simp
  simp only [H]
  rw [sum_product]
  have cs : Fintype.card Corner=4 := by simp [Corner]
  change (∑ j∈S, ∑ _k : Corner, if j∈T then (1/64:ℝ) else 0)=_
  simp_rw [sum_const,card_univ,nsmul_eq_mul,cs]
  simp only [Nat.cast_ofNat,mul_ite,mul_zero,←Finset.sum_filter]
  have seteq : S.filter (fun j=>j∈T)=S∩T := by ext; simp
  rw [seteq,sum_const,nsmul_eq_mul]
  ring

open Classical Finset C183Dipole C183Gradient C183Screened C183Cold C183X in
theorem exact_actual_cubic_subset_variance (L3 : 3 ≤ L) (S : Finset (Site L)) :
    fairMean (fun a=>(cubicSubsetSum S a)^2)=((S.card:ℝ)/16) := by
  simp_rw [pow_two]
  rw [exact_actual_cubic_subset_covariance L3,inter_self]

open Classical Finset C183Dipole C183Gradient C183Screened C183Cold C183X in
theorem exact_fair_native_vertical_mean_variance (L3 : 3 ≤ L) :
    fairMean (fun a : Site L→Bool=>verticalCurrent (curryMarks a))=0 ∧
      fairMean (fun a : Site L→Bool=>(verticalCurrent (curryMarks a))^2)=(L:ℝ)^2/16 := by
  simp_rw [actual_vertical_current_is_sum_cubics L3]
  have ht := exact_actual_cubic_subset_variance L3 (univ : Finset (Site L))
  rw [card_univ,grid_card,Nat.cast_pow] at ht
  exact ⟨cubic_subset_exact_fair_center L3 univ,ht⟩

end
end C183Fair

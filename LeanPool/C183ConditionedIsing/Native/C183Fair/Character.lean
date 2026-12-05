/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183First.Tail

/-! Finite Walsh character orthogonality under the actual fair iid
periodic mark law, proved by flipping a literal changed physical site. -/

@[expose] public section

namespace C183Fair
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
/-- Expectation of a torus mark observable under the homogeneous fair product law. -/
def fairMean (F : (Site L → Bool) → ℝ) : ℝ := gridExpectation (fun _=>fairMark) F

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
theorem fair_mean_uniform_word (F : (Site L → Bool) → ℝ) :
    fairMean F=∑ a : Site L→Bool, (1/2:ℝ)^(Fintype.card (Site L))*F a := by
  unfold fairMean gridExpectation
  rw [bitExpect_actual_product]
  simp only [fair_word_mass_constant]
  let e := Equiv.arrowCongr (gridIndex L).symm (Equiv.refl Bool)
  exact e.sum_comp (fun a : Site L→Bool=>(1/2:ℝ)^(Fintype.card (Site L))*F a)

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
theorem fair_mean_const (c : ℝ) : fairMean (fun _ : Site L→Bool=>c)=c := by
  rw [fair_mean_uniform_word]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [←mul_assoc,←mul_pow]
  norm_num

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
theorem fair_mean_const_mul (c : ℝ) (F : (Site L → Bool) → ℝ) :
    fairMean (fun a=>c*F a)=c*fairMean F := by
  rw [fair_mean_uniform_word,fair_mean_uniform_word,mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
theorem fair_mean_finset_sum {ι : Type*} (S : Finset ι) (F : ι → (Site L → Bool) → ℝ) :
    fairMean (fun a=>∑ i∈S,F i a)=∑ i∈S,fairMean (F i) := by
  simp_rw [fair_mean_uniform_word,mul_sum]
  exact sum_comm

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
/-- Flip the bit at site `i` and retain the marks at all other sites. -/
def flipPhysicalBit (i : Site L) (a : Site L → Bool) (j : Site L) : Bool :=
  if j=i then !(a j) else a j

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
omit [NeZero L] in
theorem flip_physical_bit_involutive (i : Site L) : Function.Involutive (flipPhysicalBit i) := by
  intro a
  funext j
  by_cases h : j=i <;> simp [flipPhysicalBit,h]

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
theorem fair_mean_if_one_bit_odd (i : Site L) (F : (Site L → Bool) → ℝ)
    (odd : ∀ a, F (flipPhysicalBit i a) = -F a) : fairMean F=0 := by
  let e := (flip_physical_bit_involutive i).toPerm (flipPhysicalBit i)
  let c := (1/2:ℝ)^(Fintype.card (Site L))
  have h := Equiv.sum_comp (e : (Site L→Bool)≃(Site L→Bool)) (fun a=>c*F a)
  change (∑ a : Site L→Bool,c*F (flipPhysicalBit i a))=∑ a : Site L→Bool,c*F a at h
  simp_rw [odd,mul_neg,sum_neg_distrib] at h
  rw [fair_mean_uniform_word]
  change (∑ a : Site L→Bool,c*F a)=0
  linarith

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
/-- The Walsh character given by the product of spins on the selected torus sites. -/
def physicalCharacter (S : Finset (Site L)) (a : Site L → Bool) : ℝ :=
  ∏ i∈S,spin (a i)

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
private theorem physical_complement_spin (b : Bool) : spin (!b) = -spin b := by
  cases b <;> norm_num [spin]

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
omit [NeZero L] in
theorem actual_character_at_flip (S : Finset (Site L)) (a : Site L → Bool) (i : Site L) :
    physicalCharacter S (flipPhysicalBit i a)=
      if i∈S then -physicalCharacter S a else physicalCharacter S a := by
  by_cases h : i∈S
  · rw [ite_eq_left h]
    unfold physicalCharacter
    rw [←mul_prod_erase S (fun j=>spin (flipPhysicalBit i a j)) h,
      ←mul_prod_erase S
        (fun j=>spin (a j)) h,flipPhysicalBit,ite_eq_left rfl,physical_complement_spin,neg_mul]
    congr 2
    apply prod_congr rfl
    intro j hj
    simp [flipPhysicalBit,(mem_erase.mp hj).1]
  · rw [ite_eq_right h]
    unfold physicalCharacter
    apply prod_congr rfl
    intro j hj
    have no : j≠i := fun eq=>h (eq ▸ hj)
    simp [flipPhysicalBit,no]

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
theorem fair_nonempty_character_center (S : Finset (Site L)) (h : S.Nonempty) :
    fairMean (physicalCharacter S)=0 := by
  obtain ⟨i,hi⟩ := h
  apply fair_mean_if_one_bit_odd i
  intro a
  simp [actual_character_at_flip,hi]

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
omit [NeZero L] in
theorem physical_character_square (S : Finset (Site L)) (a : Site L → Bool) :
    (physicalCharacter S a)^2=1 := by
  unfold physicalCharacter
  rw [←Finset.prod_pow]
  simp only [spin_square,prod_const_one]

open Classical Finset C183Dipole C183Gradient C183Screened C183X in
theorem fair_physical_character_orthogonality (S T : Finset (Site L)) :
    fairMean (fun a=>physicalCharacter S a*physicalCharacter T a)=if S=T then 1 else 0 := by
  by_cases h : S=T
  · subst T
    simp only [ite_true,←pow_two,physical_character_square]
    exact fair_mean_const 1
  · rw [ite_eq_right h]
    have point : ∃ i : Site L,(i∈S ∧ i∉T) ∨ (i∉S ∧ i∈T) := by
      by_contra no
      apply h
      ext i
      constructor
      · intro s
        by_contra t
        exact no ⟨i,Or.inl ⟨s,t⟩⟩
      · intro t
        by_contra s
        exact no ⟨i,Or.inr ⟨s,t⟩⟩
    obtain ⟨i,hi⟩ := point
    apply fair_mean_if_one_bit_odd i
    intro a
    rcases hi with ⟨s,t⟩|⟨s,t⟩ <;> simp [actual_character_at_flip,s,t]

end
end C183Fair

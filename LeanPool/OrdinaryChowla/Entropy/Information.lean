/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Finite
public import Mathlib.Data.Fintype.BigOperators

/-! # Finite conditional mutual information

Observations need only have decidable equality for the entropy identities.
For bounds involving a sum over the full alphabet we additionally use
a finite alphabet. The sampling weights may have arbitrary total mass.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy

variable {Ω R S M N : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq S]
    [DecidableEq M] [DecidableEq N]

/-- Joint observation of two variables. -/
def joint (A : Ω → M) (B : Ω → N) : Ω → M × N := fun x => (A x, B x)

/-- Unconditional entropy in nats, multiplied by the total mass. -/
def entropy (p : Ω → ℝ) (A : Ω → M) : ℝ := ent p (fun _ => ()) A

/-- Conditional mutual information as the entropy drop after observation. -/
def cmi (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) (B : Ω → N) : ℝ :=
  ent p G A - ent p (joint G B) A

variable {p : Ω → ℝ} {G : Ω → R} {G' : Ω → S} {A : Ω → M} {B : Ω → N}
  {x : Ω}

omit [Fintype Ω] [DecidableEq M] [DecidableEq N] in
@[simp]
lemma joint_eq_iff {i j : Ω} :
    joint A B i = joint A B j ↔ A i = A j ∧ B i = B j := Prod.mk.injEq .. |>.to_iff

lemma mass_congr (h : ∀ i j, G i = G j ↔ G' i = G' j) (x : Ω) :
    mass p G x = mass p G' x := by
  unfold mass
  have he : fiber G x = fiber G' x := by
    ext i
    simp [h i x]
  rw [he]

lemma prob_hit (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) (x : Ω) :
    prob p G A x (A x) = mass p (joint G A) x / mass p G x := by
  unfold prob cond
  congr 1
  simp only [mass, fiber, sum_filter, joint_eq_iff]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : G i = G x <;> simp [h]

lemma prob_hit_pos (hp : ∀ i, 0 ≤ p i) (hx : 0 < p x) :
    0 < prob p G A x (A x) := by
  rw [prob_hit]
  exact div_pos (mass_pos hp hx) (mass_pos hp hx)

lemma ent_congr_partition (h : ∀ i j, G i = G j ↔ G' i = G' j) :
    ent p G A = ent p G' A := by
  apply sum_congr rfl
  intro i _
  have h' : ∀ i j, joint G A i = joint G A j ↔ joint G' A i = joint G' A j :=
    fun i j => by simp only [joint_eq_iff, h i j]
  rw [prob_hit, prob_hit, mass_congr h' i, mass_congr h i]

lemma ent_congr_letter (h : ∀ i j, A i = A j ↔ B i = B j) :
    ent p G A = ent p G B := by
  apply sum_congr rfl
  intro i _
  have h' : ∀ i j, joint G A i = joint G A j ↔ joint G B i = joint G B j :=
    fun i j => by simp only [joint_eq_iff, h i j]
  rw [prob_hit, prob_hit, mass_congr h' i]

lemma entropy_congr (h : ∀ i j, A i = A j ↔ B i = B j) :
    entropy p A = entropy p B := ent_congr_letter h

lemma ent_eq_sum_log_mass (hp : ∀ i, 0 ≤ p i) :
    ent p G A =
      ∑ i, p i * (Real.log (mass p G i) - Real.log (mass p (joint G A) i)) := by
  apply sum_congr rfl
  intro i _
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  rw [prob_hit, Real.log_div (mass_pos hp hi).ne' (mass_pos hp hi).ne', neg_sub]

@[simp]
lemma ent_const (hp : ∀ i, 0 ≤ p i) (m : M) : ent p G (fun _ => m) = 0 := by
  rw [ent_eq_sum_log_mass hp]
  exact sum_eq_zero fun i _ => by
    rw [mass_congr (G := joint G (fun _ => m)) (G' := G) (fun i j => by simp) i]
    simp

/-- Chain rule for an arbitrary conditioning partition. -/
lemma ent_joint (hp : ∀ i, 0 ≤ p i) :
    ent p G (joint A B) = ent p G A + ent p (joint G A) B := by
  rw [ent_eq_sum_log_mass hp, ent_eq_sum_log_mass hp, ent_eq_sum_log_mass hp,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mass_congr (G := joint G (joint A B)) (G' := joint (joint G A) B)
    (fun i j => by simp [and_assoc]) i]
  ring

lemma entropy_joint (hp : ∀ i, 0 ≤ p i) :
    entropy p (joint A B) = entropy p A + ent p A B := by
  unfold entropy
  rw [ent_joint hp, ent_congr_partition (G := joint (fun _ => ()) A) (G' := A)
    (fun i j => by simp)]

lemma cmi_eq_ent_add_sub (hp : ∀ i, 0 ≤ p i) :
    cmi p G A B = ent p G A + ent p G B - ent p G (joint A B) := by
  rw [ent_congr_letter (A := joint A B) (B := joint B A) (fun i j => by simp [and_comm]),
    ent_joint hp]
  unfold cmi
  ring

lemma cmi_comm (hp : ∀ i, 0 ≤ p i) :
    cmi p G A B = cmi p G B A := by
  rw [cmi_eq_ent_add_sub hp, ent_joint hp]
  unfold cmi
  ring

lemma entropy_nonneg (hp : ∀ i, 0 ≤ p i) : 0 ≤ entropy p A := ent_nonneg hp

lemma cmi_le_ent (hp : ∀ i, 0 ≤ p i) : cmi p G A B ≤ ent p G A :=
  sub_le_self _ (ent_nonneg hp)

lemma prob_mono {m : M} {n : N} (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, A i = m → B i = n) :
    prob p G A x m ≤ prob p G B x n := by
  unfold prob cond
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (mass_nonneg hp x)
  refine mul_le_mul_of_nonneg_left ?_ (hp i)
  by_cases hi : A i = m
  · simp [hi, h i hi]
  by_cases hj : B i = n <;> simp [hi, hj]

/-- The product of two finite laws. -/
def productLaw (u : M → ℝ) (v : N → ℝ) (mn : M × N) : ℝ := u mn.1 * v mn.2

lemma prob_joint_support (hp : ∀ i, 0 ≤ p i) (mn : M × N)
    (h : 0 < prob p G (joint A B) x mn) :
    0 < productLaw (prob p G A x) (prob p G B x) mn := by
  refine mul_pos (h.trans_le (prob_mono hp ?_)) (h.trans_le (prob_mono hp ?_))
  · exact fun i hi => congrArg Prod.fst hi
  · exact fun i hi => congrArg Prod.snd hi

section Finite

variable [Fintype M]

omit [Fintype M] in
lemma ent_le_entropy [Finite M] (hp : ∀ i, 0 ≤ p i) : ent p G A ≤ entropy p A :=
  let _ := Fintype.ofFinite M
  ent_le_of_refines hp fun _ _ _ => rfl

omit [Fintype M] in
lemma cmi_nonneg [Finite M] (hp : ∀ i, 0 ≤ p i) : 0 ≤ cmi p G A B :=
  let _ := Fintype.ofFinite M
  sub_nonneg.mpr (ent_le_of_refines hp fun _ _ h => (joint_eq_iff.mp h).1)

variable [Fintype N]

omit [Fintype M] [Fintype N] in
lemma ent_joint_le [Finite N] (hp : ∀ i, 0 ≤ p i) :
    ent p G (joint A B) ≤ ent p G A + ent p G B := by
  let _ := Fintype.ofFinite N
  rw [ent_joint hp]
  exact add_le_add le_rfl (ent_le_of_refines hp fun _ _ h => (joint_eq_iff.mp h).1)

omit [DecidableEq M] [DecidableEq N] in
lemma sum_productLaw {u : M → ℝ} {v : N → ℝ} (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1) :
    ∑ mn, productLaw u v mn = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [productLaw, ← mul_sum, hv, mul_one, hu]

/-- The conditional relative entropy of the joint law against the product law. -/
lemma cmi_eq_sum_kl (hp : ∀ i, 0 ≤ p i) :
    cmi p G A B = ∑ i, p i * kl (prob p G (joint A B) i)
      (productLaw (prob p G A i) (prob p G B i)) := by
  let F := fun i mn => Real.log (prob p G (joint A B) i mn) -
    Real.log (productLaw (prob p G A i) (prob p G B i) mn)
  have hF : ∀ i j, G i = G j → F i = F j := by
    intro i j h
    unfold F
    rw [prob_eq_of_eq (p := p) (A := joint A B) h,
      prob_eq_of_eq (p := p) (A := A) h, prob_eq_of_eq (p := p) (A := B) h]
  refine Eq.trans ?_ (sum_mul_prob (A := joint A B) hp hF)
  rw [cmi_eq_ent_add_sub hp]
  unfold ent
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  simp only [productLaw, joint]
  rw [Real.log_mul (prob_hit_pos hp hi).ne' (prob_hit_pos hp hi).ne']
  ring

/-- The expected squared distance to conditional independence is controlled by
twice the conditional mutual information, using the unhalved ℓ¹ distance. -/
lemma conditional_pinsker (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * (∑ mn, |prob p G (joint A B) i mn -
      productLaw (prob p G A i) (prob p G B i) mn|) ^ 2) ≤ 2 * cmi p G A B := by
  rw [cmi_eq_sum_kl hp, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left
    (pinsker (prob_nonneg hp i)
      (fun mn => mul_nonneg (prob_nonneg hp i mn.1) (prob_nonneg hp i mn.2))
      (sum_prob_eq_one hp hi)
      (sum_productLaw (sum_prob_eq_one hp hi) (sum_prob_eq_one hp hi))
      (prob_joint_support hp)) hi.le

end Finite
end Chowla.Entropy

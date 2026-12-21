/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Information

/-! # Entropy deficits for many residue coordinates

The sum of the individual conditional deficits from uniformity is at most
the deficit of the initial joint law plus the entropy of the revealed label.
This applies to dependent residue alphabets of different sizes.
-/

@[expose] public section
noncomputable section

/-! ## A common label chosen before the test word

This is the variational information estimate in Appendix A.4. We minimize over
a fixed finite alphabet which can encode every partition of the sample space
by its fibres. Consequently the same minimizer works for every later test.
-/

section

open Finset

namespace Chowla.Entropy

variable {Ω R S I : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq S]
  [Fintype I] {M : I → Type*} [∀ i, DecidableEq (M i)]

/-- A finite alphabet large enough to encode every partition of Ω. -/
abbrev Label (Ω : Type*) := Ω → Bool

/-- Encode a partition by the indicator functions of its fibres. -/
def encode (G : Ω → R) (x : Ω) : Label Ω := fun y => decide (G y = G x)

omit [Fintype Ω] in
@[simp]
lemma encode_eq_iff {G : Ω → R} {x y : Ω} : encode G x = encode G y ↔ G x = G y := by
  constructor
  · intro h
    have hx := congrFun h x
    simpa [encode] using hx
  · intro h
    unfold encode
    simp [h]

/-- Residual uncertainty in the labels, penalized by the entropy revealed. -/
def labelPotential (p : Ω → ℝ) (Y : ∀ i, Ω → M i) (w : I → ℝ) (θ : ℝ) (G : Ω → R) : ℝ :=
  (∑ i, w i * ent p G (Y i)) + θ * entropy p G

/-- Global minimality among encodings. The next lemma removes the restriction
on the alphabet of the comparison label. -/
def IsMinLabel (p : Ω → ℝ) (Y : ∀ i, Ω → M i) (w : I → ℝ) (θ : ℝ) (G : Ω → R) : Prop :=
  ∀ H : Ω → Label Ω, labelPotential p Y w θ G ≤ labelPotential p Y w θ H

variable {p : Ω → ℝ} {Y : ∀ i, Ω → M i} {w : I → ℝ} {θ D : ℝ} {G : Ω → R}

/-- Existence does not require a bound on the number of possible test words. -/
theorem exists_minLabel (p : Ω → ℝ) (Y : ∀ i, Ω → M i) (w : I → ℝ) (θ : ℝ) :
    ∃ G : Ω → Label Ω, IsMinLabel p Y w θ G := by
  classical
  obtain ⟨G, _, hG⟩ := Finset.exists_min_image (univ : Finset (Ω → Label Ω))
    (labelPotential p Y w θ) univ_nonempty
  exact ⟨G, fun H => hG H (mem_univ _)⟩

lemma IsMinLabel.le (hG : IsMinLabel p Y w θ G) (H : Ω → S) :
    labelPotential p Y w θ G ≤ labelPotential p Y w θ H := by
  refine (hG (encode H)).trans_eq ?_
  unfold labelPotential
  rw [entropy_congr (A := encode H) (B := H) (fun _ _ => encode_eq_iff)]
  congr 1
  exact sum_congr rfl fun i _ => congrArg (w i * ·)
    (ent_congr_partition (G := encode H) (G' := H) (fun _ _ => encode_eq_iff))

lemma IsMinLabel.entropy_bound (hG : IsMinLabel p Y w θ G) (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hY : ∀ i, entropy p (Y i) ≤ D) :
    θ * entropy p G ≤ D := by
  have h := hG.le (fun _ => ())
  have h0 : entropy p (fun _ => ()) = 0 := ent_const hp ()
  unfold labelPotential at h
  rw [h0, mul_zero, add_zero] at h
  refine (le_add_of_nonneg_left (sum_nonneg fun i _ =>
    mul_nonneg (hw i) (ent_nonneg hp))).trans (h.trans ?_)
  calc
    _ ≤ ∑ i, w i * D := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hY i) (hw i)
    _ = D := by rw [← sum_mul, hw1, one_mul]

/-- The same label controls the information gained by every extra test. -/
lemma IsMinLabel.cmi_bound (hG : IsMinLabel p Y w θ G) (hp : ∀ x, 0 ≤ p x)
    (Z : Ω → S) :
    ∑ i, w i * cmi p G (Y i) Z ≤ θ * ent p G Z := by
  have h := hG.le (joint G Z)
  unfold labelPotential at h
  rw [entropy_joint hp, mul_add] at h
  simp only [cmi, mul_sub, sum_sub_distrib]
  linarith

/-- Off-diagonal terms may subsequently be dropped by nonnegativity. -/
lemma IsMinLabel.pair_bound [∀ i, Finite (M i)]
    (hG : IsMinLabel p Y w θ G) (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hθ : 0 ≤ θ)
    (hY : ∀ i, entropy p (Y i) ≤ D) :
    (∑ j, w j * ∑ i, w i * cmi p G (Y i) (Y j)) ≤ θ * D := by
  let _ : ∀ i, Fintype (M i) := fun i => Fintype.ofFinite (M i)
  calc
    _ ≤ ∑ j, w j * (θ * D) := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
      exact (hG.cmi_bound hp (Y j)).trans (mul_le_mul_of_nonneg_left
        ((ent_le_entropy hp).trans (hY j)) hθ)
    _ = _ := by rw [← sum_mul, hw1, one_mul]

/-- Squared ℓ¹ cost of replacing each actual pair of messages by conditional
independent samples. The statement is uniform over later test alphabets. -/
lemma IsMinLabel.pinsker_bound [∀ i, Fintype (M i)] [Fintype S]
    (hG : IsMinLabel p Y w θ G) (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ i, 0 ≤ w i) (hθ : 0 ≤ θ)
    {Z : Ω → S} (hZ : ent p G Z ≤ D) :
    (∑ i, w i * ∑ x, p x * (∑ mz, |prob p G (joint (Y i) Z) x mz -
      productLaw (prob p G (Y i) x) (prob p G Z x) mz|) ^ 2) ≤ 2 * (θ * D) := by
  calc
    _ ≤ ∑ i, w i * (2 * cmi p G (Y i) Z) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (conditional_pinsker hp) (hw i)
    _ = 2 * ∑ i, w i * cmi p G (Y i) Z := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((hG.cmi_bound hp Z).trans (mul_le_mul_of_nonneg_left hZ hθ)) (by norm_num)

end Chowla.Entropy

end

open Finset

namespace Chowla.Entropy

variable {Ω R S : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq S]
  {p : Ω → ℝ} {G : Ω → R} {A : Ω → S}

/-- Mass of an atom under a possibly unnormalized distribution. -/
def atom (p : Ω → ℝ) (A : Ω → S) (s : S) : ℝ :=
  ∑ x, if A x = s then p x else 0

lemma prob_unit_eq_atom (hp1 : ∑ x, p x = 1) (x : Ω) (s : S) :
    prob p (fun _ => ()) A x s = atom p A s := by
  simp [prob, cond, mass, fiber, hp1, atom, mul_ite]

section Single
variable [Fintype S]

/-- Deficit of conditional entropy from the uniform upper bound. -/
def deficit (p : Ω → ℝ) (G : Ω → R) (A : Ω → S) : ℝ :=
  (∑ i, p i) * Real.log (Fintype.card S) - ent p G A

/-- The uniform mass function. -/
def uniformLaw (S : Type*) [Fintype S] (_ : S) : ℝ := (Fintype.card S : ℝ)⁻¹

lemma deficit_nonneg (hp : ∀ i, 0 ≤ p i) : 0 ≤ deficit p G A :=
  sub_nonneg.mpr (ent_le_card hp)

lemma deficit_eq_sum_kl (hp : ∀ i, 0 ≤ p i) :
    deficit p G A = ∑ i, p i * kl (prob p G A i) (uniformLaw S) := by
  unfold deficit
  rw [ent_eq_sum_prob hp, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  have h := sum_prob_eq_one (A := A) (G := G) hp hi
  simp only [kl, uniformLaw, Real.log_inv, mul_sub, sum_sub_distrib, mul_neg, sum_neg_distrib,
    ← sum_mul, h, one_mul]
  ring

lemma uniform_pinsker (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * (∑ s, |prob p G A i s - uniformLaw S s|) ^ 2) ≤ 2 * deficit p G A := by
  rw [deficit_eq_sum_kl hp, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  have hc : 0 < (Fintype.card S : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨A i⟩
  have hu : (∑ s, uniformLaw S s) = 1 := by
    simp only [uniformLaw, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left
    (pinsker (prob_nonneg hp i) (fun _ => (inv_pos.mpr hc).le)
      (sum_prob_eq_one hp hi) hu (fun _ _ => inv_pos.mpr hc)) hi.le

lemma deficit_le_log (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {c : ℝ}
    (hc : ∀ s, atom p A s ≤ c / Fintype.card S) :
    deficit p (fun _ => ()) A ≤ Real.log c := by
  unfold deficit ent
  rw [sum_mul, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, p i * Real.log c := by
      refine sum_le_sum fun i _ => ?_
      rcases (hp i).eq_or_lt with hi | hi
      · simp [← hi]
      have hcard : 0 < (Fintype.card S : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨A i⟩
      have hpos := prob_hit_pos (G := fun _ => ()) (A := A) hp hi
      rw [← mul_sub, sub_neg_eq_add, ← Real.log_mul hcard.ne' hpos.ne']
      apply mul_le_mul_of_nonneg_left _ hi.le
      apply Real.log_le_log (mul_pos hcard hpos)
      rw [prob_unit_eq_atom hp1, mul_comm]
      exact (le_div_iff₀ hcard).mp (hc (A i))
    _ = _ := by rw [← sum_mul, hp1, one_mul]

omit [Fintype S] in
lemma entropy_sub_ent_le (hp : ∀ i, 0 ≤ p i) :
    entropy p A - ent p G A ≤ entropy p G := by
  have he := entropy_congr (p := p) (A := joint A G) (B := joint G A)
    (fun i j => by simp [and_comm])
  rw [entropy_joint hp, entropy_joint hp] at he
  linarith [ent_nonneg (G := A) (A := G) hp]

lemma deficit_le_add_entropy (hp : ∀ i, 0 ≤ p i) :
    deficit p G A ≤ deficit p (fun _ => ()) A + entropy p G := by
  unfold deficit
  have h := entropy_sub_ent_le (G := G) (A := A) hp
  unfold entropy at *
  linarith

end Single

section Tuple

variable {I : Type*} [Fintype I] [DecidableEq I] {B : I → Type*}
  [∀ i, DecidableEq (B i)] {X : ∀ i, Ω → B i}

/-- Retain a subset of a family of observations. -/
def restrictLabel (X : ∀ i, Ω → B i) (s : Finset I) (x : Ω) : ∀ i, Option (B i) :=
  fun i => if i ∈ s then some (X i x) else none

omit [Fintype Ω] [Fintype I] [∀ i, DecidableEq (B i)] in
lemma restrictLabel_eq_iff {s : Finset I} {x y : Ω} :
    restrictLabel X s x = restrictLabel X s y ↔ ∀ i ∈ s, X i x = X i y := by
  constructor
  · intro h i hi
    simpa [restrictLabel, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ s
    · simp [restrictLabel, hi, h i hi]
    · simp [restrictLabel, hi]

variable [∀ i, Fintype (B i)]

omit [∀ i, Fintype (B i)] in
lemma ent_restrictLabel_le [∀ i, Finite (B i)] (hp : ∀ i, 0 ≤ p i) (s : Finset I) :
    ent p G (restrictLabel X s) ≤ ∑ i ∈ s, ent p G (X i) := by
  let _ : ∀ i, Fintype (B i) := fun i => Fintype.ofFinite (B i)
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, ent_congr_letter (A := restrictLabel X ∅) (B := fun _ => ())
      (fun i j => by simp [restrictLabel_eq_iff]), ent_const hp]
  | @insert i s hi ih =>
    have he : ∀ x y, restrictLabel X (insert i s) x = restrictLabel X (insert i s) y ↔
        joint (X i) (restrictLabel X s) x = joint (X i) (restrictLabel X s) y := by
      intro x y
      simp [restrictLabel_eq_iff]
    rw [sum_insert hi, ent_congr_letter he]
    exact (ent_joint_le hp).trans (add_le_add le_rfl ih)

omit [DecidableEq I] [∀ i, Fintype (B i)] in
/-- Conditional subadditivity for a family with varying alphabets. -/
lemma ent_tuple_le [∀ i, Finite (B i)] (hp : ∀ i, 0 ≤ p i) :
    ent p G (fun x i => X i x) ≤ ∑ i, ent p G (X i) := by
  classical
  let _ : ∀ i, Fintype (B i) := fun i => Fintype.ofFinite (B i)
  rw [ent_congr_letter (A := fun x i => X i x) (B := restrictLabel X univ)
    (fun x y => by simp [restrictLabel, funext_iff])]
  exact ent_restrictLabel_le hp univ

lemma sum_deficit_le (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    (∑ i, deficit p G (X i)) ≤ deficit p G (fun x i => X i x) := by
  have hex : Nonempty Ω := by
    by_contra! h
    simp [sum_of_isEmpty] at hp1
  obtain ⟨x⟩ := hex
  have hc : ∀ i ∈ (univ : Finset I), (Fintype.card (B i) : ℝ) ≠ 0 := by
    intro i _
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨X i x⟩).ne'
  unfold deficit
  rw [sum_sub_distrib, ← mul_sum, Fintype.card_pi, Nat.cast_prod, Real.log_prod hc]
  exact sub_le_sub_left (ent_tuple_le hp) _

/-- Sum of the marginal entropy deficits after revealing a label.
Only an upper bound on the density of the original joint law is needed. -/
lemma sum_deficit_le_log_add (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {c : ℝ}
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ c / Fintype.card (∀ i, B i)) :
    (∑ i, deficit p G (X i)) ≤ Real.log c + entropy p G :=
  (sum_deficit_le hp hp1).trans ((deficit_le_add_entropy hp).trans
    (add_le_add (deficit_le_log hp hp1 hc) le_rfl))

variable {M : I → Type*} [∀ i, DecidableEq (M i)]
  {Y : ∀ i, Ω → M i} {w : I → ℝ} {θ D C c : ℝ}

/-- The weighted residue estimate for the partition minimizer. -/
lemma IsMinLabel.deficit_bound (hG : IsMinLabel p Y w θ G)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C)
    (hC : 0 ≤ C) (hθ : 0 < θ) (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ c / Fintype.card (∀ i, B i)) :
    (∑ i, w i * deficit p G (X i)) ≤ C * (Real.log c + D / θ) := by
  have he : entropy p G ≤ D / θ := by
    rw [le_div_iff₀ hθ, mul_comm]
    exact hG.entropy_bound hp hw hw1 hY
  calc
    _ ≤ ∑ i, C * deficit p G (X i) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hwC i) (deficit_nonneg hp)
    _ = C * ∑ i, deficit p G (X i) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_deficit_le_log_add hp hp1 hc).trans (add_le_add le_rfl he)) hC

lemma IsMinLabel.uniform_bound (hG : IsMinLabel p Y w θ G)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C)
    (hC : 0 ≤ C) (hθ : 0 < θ) (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ c / Fintype.card (∀ i, B i)) :
    (∑ i, w i * ∑ x, p x * (∑ b, |prob p G (X i) x b - uniformLaw (B i) b|) ^ 2) ≤
      2 * (C * (Real.log c + D / θ)) := by
  calc
    _ ≤ ∑ i, w i * (2 * deficit p G (X i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (uniform_pinsker hp) (hw i)
    _ = 2 * ∑ i, w i * deficit p G (X i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hG.deficit_bound hp hp1 hw hw1 hwC hC hθ hY hc) (by norm_num)

end Tuple
end Chowla.Entropy

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BlockFamilyDefs

/-!
# Finite Shannon entropy

Elementary finite-alphabet entropy identities and the Gibbs inequality for a joint law and
the product of its marginals.
-/

@[expose] public section



namespace Agafonov

open scoped BigOperators

/-- Every coordinate of a nonnegative finite array has a nonnegative first marginal. -/
lemma finiteFstMarginal_nonneg {A B : Type*} [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) (a : A) :
    0 ≤ finiteFstMarginal p a := by
  classical
  unfold finiteFstMarginal
  exact Finset.sum_nonneg fun b _ => h0 (a, b)

/-- Every coordinate of a nonnegative finite array has a nonnegative second marginal. -/
lemma finiteSndMarginal_nonneg {A B : Type*} [Fintype A]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) (b : B) :
    0 ≤ finiteSndMarginal p b := by
  classical
  unfold finiteSndMarginal
  exact Finset.sum_nonneg fun a _ => h0 (a, b)

/-- The first marginal of a normalized finite joint law is normalized. -/
lemma finiteFstMarginal_sum {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h1 : ∑ x, p x = 1) :
    ∑ a, finiteFstMarginal p a = 1 := by
  classical
  simpa only [finiteFstMarginal, Fintype.sum_prod_type] using h1

/-- The second marginal of a normalized finite joint law is normalized. -/
lemma finiteSndMarginal_sum {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h1 : ∑ x, p x = 1) :
    ∑ b, finiteSndMarginal p b = 1 := by
  classical
  calc
    (∑ b, finiteSndMarginal p b) = ∑ b, ∑ a, p (a, b) := by rfl
    _ = ∑ a, ∑ b, p (a, b) := Finset.sum_comm
    _ = ∑ x : A × B, p x := by rw [Fintype.sum_prod_type]
    _ = 1 := h1

/-- A joint mass is bounded above by the corresponding first marginal mass. -/
lemma joint_le_finiteFstMarginal {A B : Type*} [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) (a : A) (b : B) :
    p (a, b) ≤ finiteFstMarginal p a := by
  classical
  unfold finiteFstMarginal
  exact Finset.single_le_sum
    (f := fun c : B => p (a, c))
    (fun c _ => h0 (a, c)) (Finset.mem_univ b)

/-- A joint mass is bounded above by the corresponding second marginal mass. -/
lemma joint_le_finiteSndMarginal {A B : Type*} [Fintype A]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) (a : A) (b : B) :
    p (a, b) ≤ finiteSndMarginal p b := by
  classical
  unfold finiteSndMarginal
  exact Finset.single_le_sum
    (f := fun c : A => p (c, b))
    (fun c _ => h0 (c, b)) (Finset.mem_univ a)

/-- The product of two normalized finite laws is normalized. -/
lemma finiteProductLaw_sum {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ)
    (_hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (_hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) :
    ∑ x : A × B, p x.1 * q x.2 = 1 := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    (∑ a, ∑ b, p a * q b) = ∑ a, p a * (∑ b, q b) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    _ = ∑ a, p a := by simp only [hq1, mul_one]
    _ = 1 := hp1

/-- Shannon entropy of a finite probability vector is nonnegative. -/
theorem finiteLawEntropy_nonneg {D : Type*} [Fintype D] (p : D → ℝ)
    (h0 : ∀ d, 0 ≤ p d) (h1 : ∑ d, p d = 1) :
    0 ≤ finiteLawEntropy p := by
  classical
  unfold finiteLawEntropy
  apply Finset.sum_nonneg
  intro d _
  apply Real.negMulLog_nonneg (h0 d)
  calc
    p d ≤ ∑ e, p e := Finset.single_le_sum
      (f := p) (fun e _ => h0 e) (Finset.mem_univ d)
    _ = 1 := h1

/-- Shannon entropy is additive for the product of two finite probability laws. -/
theorem finiteLawEntropy_prod {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (_hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (_hq0 : ∀ b, 0 ≤ q b)
    (hq1 : ∑ b, q b = 1) :
    finiteLawEntropy (fun x : A × B => p x.1 * q x.2) =
      finiteLawEntropy p + finiteLawEntropy q := by
  classical
  unfold finiteLawEntropy
  rw [Fintype.sum_prod_type]
  simp_rw [Real.negMulLog_mul]
  calc
    (∑ a, ∑ b,
        (q b * Real.negMulLog (p a) + p a * Real.negMulLog (q b))) =
        ∑ a, ((∑ b, q b) * Real.negMulLog (p a) +
          p a * (∑ b, Real.negMulLog (q b))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = ∑ a, (Real.negMulLog (p a) +
          p a * (∑ b, Real.negMulLog (q b))) := by
      simp only [hq1, one_mul]
    _ = (∑ a, Real.negMulLog (p a)) +
          (∑ a, p a) * (∑ b, Real.negMulLog (q b)) := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (∑ a, Real.negMulLog (p a)) +
          ∑ b, Real.negMulLog (q b) := by
      rw [hp1, one_mul]

/-- The pointwise logarithmic contribution whose sum is mutual information. -/
noncomputable def finiteInformationTerm {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (x : A × B) : ℝ :=
  p x * (Real.log (p x) - Real.log (finiteFstMarginal p x.1) -
    Real.log (finiteSndMarginal p x.2))

/-- Averaging a function of the first coordinate against the joint law uses the first marginal. -/
lemma sum_joint_mul_log_fst {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) :
    (∑ x : A × B, p x * Real.log (finiteFstMarginal p x.1)) =
      ∑ a, finiteFstMarginal p a * Real.log (finiteFstMarginal p a) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  unfold finiteFstMarginal
  rw [Finset.sum_mul]

/-- Averaging a function of the second coordinate against the joint law uses the second marginal. -/
lemma sum_joint_mul_log_snd {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) :
    (∑ x : A × B, p x * Real.log (finiteSndMarginal p x.2)) =
      ∑ b, finiteSndMarginal p b * Real.log (finiteSndMarginal p b) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  unfold finiteSndMarginal
  rw [Finset.sum_mul]

/-- Mutual information is the sum of its pointwise logarithmic contributions. -/
lemma finiteMutualInformation_eq_information_sum {A B : Type*}
    [Fintype A] [Fintype B] (p : A × B → ℝ) :
    finiteMutualInformation p = ∑ x, finiteInformationTerm p x := by
  classical
  have hfst := sum_joint_mul_log_fst p
  have hsnd := sum_joint_mul_log_snd p
  calc
    finiteMutualInformation p =
        -(∑ a, finiteFstMarginal p a * Real.log (finiteFstMarginal p a)) -
        (∑ b, finiteSndMarginal p b * Real.log (finiteSndMarginal p b)) +
        ∑ x, p x * Real.log (p x) := by
      simp only [finiteMutualInformation, finiteLawEntropy, Real.negMulLog,
        neg_mul, Finset.sum_neg_distrib]
      ring
    _ = (∑ x, p x * Real.log (p x)) -
        (∑ x, p x * Real.log (finiteFstMarginal p x.1)) -
        (∑ x, p x * Real.log (finiteSndMarginal p x.2)) := by
      rw [hfst, hsnd]
      ring
    _ = ∑ x, finiteInformationTerm p x := by
      simp only [finiteInformationTerm, mul_sub, Finset.sum_sub_distrib]

/-- The scalar Gibbs gap is strictly positive unless its two masses agree. -/
lemma gibbsGap_pos_of_ne {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsupport : 0 < u → 0 < v) (hne : u ≠ v) :
    0 < u * (Real.log u - Real.log v) - (u - v) := by
  by_cases huz : u = 0
  · subst u
    have hvpos : 0 < v := lt_of_le_of_ne hv hne
    simpa using hvpos
  · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm huz)
    have hvpos : 0 < v := hsupport hupos
    have hratio_ne : v / u ≠ 1 :=
      (div_eq_one_iff_eq huz).not.mpr hne.symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hvpos hupos) hratio_ne
    have hmul := mul_lt_mul_of_pos_left hlog hupos
    have hquot : u * (v / u - 1) = v - u := by
      field_simp [huz]
    rw [Real.log_div (ne_of_gt hvpos) huz, hquot] at hmul
    linarith

/-- The scalar Gibbs gap is nonnegative under the natural support condition. -/
lemma gibbsGap_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsupport : 0 < u → 0 < v) :
    0 ≤ u * (Real.log u - Real.log v) - (u - v) := by
  by_cases h : u = v
  · simp [h]
  · exact (gibbsGap_pos_of_ne hu hv hsupport h).le

/-- Equality in the scalar Gibbs inequality holds exactly when the two masses agree. -/
lemma gibbsGap_eq_zero_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsupport : 0 < u → 0 < v) :
    u * (Real.log u - Real.log v) - (u - v) = 0 ↔ u = v := by
  constructor
  · intro hgap
    by_contra hne
    exact (ne_of_gt (gibbsGap_pos_of_ne hu hv hsupport hne)) hgap
  · intro h
    simp [h]

/-- Positive joint mass forces positive first marginal mass. -/
lemma finiteFstMarginal_pos_of_joint_pos {A B : Type*} [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) (a : A) (b : B)
    (hp : 0 < p (a, b)) :
    0 < finiteFstMarginal p a :=
  hp.trans_le (joint_le_finiteFstMarginal p h0 a b)

/-- Positive joint mass forces positive second marginal mass. -/
lemma finiteSndMarginal_pos_of_joint_pos {A B : Type*} [Fintype A]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) (a : A) (b : B)
    (hp : 0 < p (a, b)) :
    0 < finiteSndMarginal p b :=
  hp.trans_le (joint_le_finiteSndMarginal p h0 a b)

/-- A pointwise information contribution uses the logarithm of the product of the marginals. -/
lemma finiteInformationTerm_eq_product_log {A B : Type*}
    [Fintype A] [Fintype B] (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x)
    (a : A) (b : B) :
    finiteInformationTerm p (a, b) =
      p (a, b) * (Real.log (p (a, b)) -
        Real.log (finiteFstMarginal p a * finiteSndMarginal p b)) := by
  by_cases hpz : p (a, b) = 0
  · simp [finiteInformationTerm, hpz]
  · have hppos : 0 < p (a, b) :=
      lt_of_le_of_ne (h0 (a, b)) (Ne.symm hpz)
    have hfpos := finiteFstMarginal_pos_of_joint_pos p h0 a b hppos
    have hspos := finiteSndMarginal_pos_of_joint_pos p h0 a b hppos
    unfold finiteInformationTerm
    rw [Real.log_mul (ne_of_gt hfpos) (ne_of_gt hspos)]
    ring

/-- The product of the two marginals of a normalized joint law is normalized. -/
lemma finiteMarginalProduct_sum {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) :
    ∑ x : A × B,
      finiteFstMarginal p x.1 * finiteSndMarginal p x.2 = 1 :=
  finiteProductLaw_sum (finiteFstMarginal p) (finiteSndMarginal p)
    (finiteFstMarginal_nonneg p h0) (finiteFstMarginal_sum p h1)
    (finiteSndMarginal_nonneg p h0) (finiteSndMarginal_sum p h1)

/-- Mutual information is a sum of scalar Gibbs gaps. -/
lemma finiteMutualInformation_eq_gap_sum {A B : Type*}
    [Fintype A] [Fintype B] (p : A × B → ℝ)
    (h0 : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) :
    finiteMutualInformation p =
      ∑ x, (finiteInformationTerm p x -
        (p x - finiteFstMarginal p x.1 * finiteSndMarginal p x.2)) := by
  classical
  calc
    finiteMutualInformation p = ∑ x, finiteInformationTerm p x :=
      finiteMutualInformation_eq_information_sum p
    _ = (∑ x, finiteInformationTerm p x) -
        ∑ x, (p x - finiteFstMarginal p x.1 * finiteSndMarginal p x.2) := by
      rw [Finset.sum_sub_distrib, h1, finiteMarginalProduct_sum p h0 h1,
        sub_self, sub_zero]
    _ = ∑ x, (finiteInformationTerm p x -
        (p x - finiteFstMarginal p x.1 * finiteSndMarginal p x.2)) := by
      rw [← Finset.sum_sub_distrib]

/-- Every pointwise Gibbs gap for a joint law and its marginal product is nonnegative. -/
lemma finiteInformationGap_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) (x : A × B) :
    0 ≤ finiteInformationTerm p x -
      (p x - finiteFstMarginal p x.1 * finiteSndMarginal p x.2) := by
  rcases x with ⟨a, b⟩
  rw [finiteInformationTerm_eq_product_log p h0 a b]
  apply gibbsGap_nonneg
  · exact h0 (a, b)
  · exact mul_nonneg (finiteFstMarginal_nonneg p h0 a)
      (finiteSndMarginal_nonneg p h0 b)
  · intro hp
    exact mul_pos (finiteFstMarginal_pos_of_joint_pos p h0 a b hp)
      (finiteSndMarginal_pos_of_joint_pos p h0 a b hp)

/-- A pointwise Gibbs gap vanishes exactly when joint and marginal-product masses agree. -/
lemma finiteInformationGap_eq_zero_iff {A B : Type*}
    [Fintype A] [Fintype B] (p : A × B → ℝ)
    (h0 : ∀ x, 0 ≤ p x) (x : A × B) :
    finiteInformationTerm p x -
      (p x - finiteFstMarginal p x.1 * finiteSndMarginal p x.2) = 0 ↔
      p x = finiteFstMarginal p x.1 * finiteSndMarginal p x.2 := by
  rcases x with ⟨a, b⟩
  rw [finiteInformationTerm_eq_product_log p h0 a b]
  apply gibbsGap_eq_zero_iff
  · exact h0 (a, b)
  · exact mul_nonneg (finiteFstMarginal_nonneg p h0 a)
      (finiteSndMarginal_nonneg p h0 b)
  · intro hp
    exact mul_pos (finiteFstMarginal_pos_of_joint_pos p h0 a b hp)
      (finiteSndMarginal_pos_of_joint_pos p h0 a b hp)

/-- Mutual information of a finite joint probability law is nonnegative. -/
theorem finiteMutualInformation_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) :
    0 ≤ finiteMutualInformation p := by
  classical
  rw [finiteMutualInformation_eq_gap_sum p h0 h1]
  exact Finset.sum_nonneg fun x _ => finiteInformationGap_nonneg p h0 x

/-- Mutual information vanishes exactly for a product of the two marginal laws. -/
theorem finiteMutualInformation_eq_zero_iff {A B : Type*}
    [Fintype A] [Fintype B] (p : A × B → ℝ)
    (h0 : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) :
    finiteMutualInformation p = 0 ↔
      ∀ a b, p (a, b) = finiteFstMarginal p a * finiteSndMarginal p b := by
  classical
  constructor
  · intro hzero
    rw [finiteMutualInformation_eq_gap_sum p h0 h1] at hzero
    have hnonneg :
        ∀ x ∈ (Finset.univ : Finset (A × B)),
          0 ≤ finiteInformationTerm p x -
            (p x - finiteFstMarginal p x.1 * finiteSndMarginal p x.2) := by
      intro x _
      exact finiteInformationGap_nonneg p h0 x
    have hpoint := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
    intro a b
    exact (finiteInformationGap_eq_zero_iff p h0 (a, b)).mp
      (hpoint (a, b) (Finset.mem_univ (a, b)))
  · intro hind
    rw [finiteMutualInformation_eq_gap_sum p h0 h1]
    apply Finset.sum_eq_zero
    intro x _
    rcases x with ⟨a, b⟩
    exact (finiteInformationGap_eq_zero_iff p h0 (a, b)).mpr (hind a b)

/-- Joint entropy is at most the sum of the entropies of the two marginals. -/
theorem finiteLawEntropy_le_add_marginals {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) :
    finiteLawEntropy p ≤ finiteLawEntropy (finiteFstMarginal p) +
      finiteLawEntropy (finiteSndMarginal p) := by
  simpa only [finiteMutualInformation, sub_nonneg] using
    finiteMutualInformation_nonneg p h0 h1

end Agafonov

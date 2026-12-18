/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Conditional expectation and entropy on a finite weighted space

The weights need not sum to one. Conditional means on a null fibre are zero.
Entropies use natural logarithms and are integrated against the original weights.
-/

@[expose] public section
noncomputable section

/-! ## Pinsker's inequality for finite distributions

We prove the sharp constant by a scalar quadratic lower bound on the
Kullback–Leibler integrand, followed by a single Cauchy–Schwarz inequality.
The convention at zero mass is literal multiplication by zero.
-/

section

open Finset Real

namespace Chowla.Entropy

/-- Relative entropy for finite distributions, used under absolute continuity. -/
def kl {M : Type*} [Fintype M] (u v : M → ℝ) : ℝ :=
  ∑ m, u m * (log (u m) - log (v m))

/-- Corrected summand. Its sum agrees with relative entropy for equal total masses. -/
def klTerm (x y : ℝ) : ℝ := x * (log x - log y) - x + y

private lemma mul_log_lower {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) ≤ (x + 1) * log x := by
  have h := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr hx)
  rw [show 1 + (x - 1) = x by ring, show x - 1 + 2 = x + 1 by ring,
    div_le_iff₀ (by linarith), mul_comm (log x)] at h
  exact h

private lemma mul_log_upper {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    (x + 1) * log x ≤ 2 * (x - 1) := by
  have h := mul_log_lower (one_le_inv₀ hx |>.mpr hx')
  rw [log_inv] at h
  field_simp at h
  linarith

private def rem (x : ℝ) : ℝ :=
  2 * (x + 2) * (x * log x - x + 1) - 3 * (x - 1) ^ 2

private def slope (x : ℝ) : ℝ :=
  4 * ((x + 1) * log x - 2 * (x - 1))

private lemma hasDerivAt_rem {x : ℝ} (hx : 0 < x) : HasDerivAt rem (slope x) x := by
  have h1 := ((hasDerivAt_id' x).add_const 2).const_mul 2
  have h2 := ((Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id' x)).add_const 1
  have h3 := (((hasDerivAt_id' x).sub_const 1).pow 2).const_mul 3
  unfold rem slope
  convert (h1.mul h2).sub h3 using 1
  simp only [Pi.sub_apply]
  ring

private lemma rem_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ rem x := by
  have hone : rem 1 = 0 := by norm_num [rem]
  rw [← hone]
  rcases le_total x 1 with h | h
  · have hD : ∀ t ∈ Set.Icc x 1, 0 < t := fun t ht => hx.trans_le ht.1
    have hm : AntitoneOn rem (Set.Icc x 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := slope) (convex_Icc x 1)
        (fun t ht => (hasDerivAt_rem (hD t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_rem (hD t (interior_subset ht))).hasDerivWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Icc x 1 := interior_subset ht
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr
        (mul_log_upper (hD t ht') ht'.2))
    exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
  · have hD : ∀ t ∈ Set.Icc 1 x, 0 < t := fun t ht => zero_lt_one.trans_le ht.1
    have hm : MonotoneOn rem (Set.Icc 1 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope) (convex_Icc 1 x)
        (fun t ht => (hasDerivAt_rem (hD t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_rem (hD t (interior_subset ht))).hasDerivWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Icc 1 x := interior_subset ht
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (mul_log_lower ht'.1))
    exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

/-- The scalar inequality giving the constant two in Pinsker's inequality. -/
lemma sq_sub_le_klTerm {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) :
    (x - y) ^ 2 ≤ (2 / 3 * (x + 2 * y)) * klTerm x y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [klTerm, zero_mul, sub_zero, zero_add]
    nlinarith [sq_nonneg y]
  have hy' := hs hx
  have h := rem_nonneg (div_pos hx hy')
  unfold rem at h
  rw [log_div hx.ne' hy'.ne'] at h
  field_simp at h
  unfold klTerm
  linarith

lemma klTerm_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) : 0 ≤ klTerm x y := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa [klTerm] using hy
  exact nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans (sq_sub_le_klTerm hx.le hy hs)) (by positivity)

variable {M : Type*} [Fintype M] {u v f : M → ℝ}

lemma sum_klTerm_eq_kl (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1) :
    ∑ i, klTerm (u i) (v i) = kl u v := by
  simp only [klTerm, kl, sum_add_distrib, sum_sub_distrib, hu, hv, sub_add_cancel]

lemma kl_nonneg (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (hs : ∀ i, 0 < u i → 0 < v i) : 0 ≤ kl u v := by
  rw [← sum_klTerm_eq_kl hu1 hv1]
  exact sum_nonneg fun i _ => klTerm_nonneg (hu i) (hv i) (hs i)

/-- Pinsker's inequality with the unhalved sum of absolute differences. -/
lemma pinsker (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (hs : ∀ i, 0 < u i → 0 < v i) :
    (∑ i, |u i - v i|) ^ 2 ≤ 2 * kl u v := by
  have he : (∑ i, 2 / 3 * (u i + 2 * v i)) = 2 := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, hu1, hv1]
    norm_num
  rw [← sum_klTerm_eq_kl hu1 hv1]
  calc
    _ ≤ (∑ i, 2 / 3 * (u i + 2 * v i)) * ∑ i, klTerm (u i) (v i) := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun i _ => mul_nonneg (by norm_num) (add_nonneg (hu i)
          (mul_nonneg (by norm_num) (hv i))))
        (fun i _ => klTerm_nonneg (hu i) (hv i) (hs i)) ?_
      intro i _
      rw [sq_abs]
      exact sq_sub_le_klTerm (hu i) (hv i) (hs i)
    _ = _ := by rw [he]

/-- Pinsker's inequality applied to a bounded real observable. -/
lemma pinsker_test (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (hs : ∀ i, 0 < u i → 0 < v i) (hf : ∀ i, |f i| ≤ 1) :
    ((∑ i, u i * f i) - ∑ i, v i * f i) ^ 2 ≤ 2 * kl u v := by
  refine le_trans ?_ (pinsker hu hv hu1 hv1 hs)
  rw [← sum_sub_distrib, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans ?_) 2
  exact sum_le_sum fun i _ => by
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf i)

end Chowla.Entropy

end

open Finset

namespace Chowla.Entropy

variable {Ω R R' M : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq R']
  [Fintype M] [DecidableEq M]

/-- The fibre of an observation through a given point. -/
def fiber (G : Ω → R) (x : Ω) : Finset Ω := univ.filter (fun i => G i = G x)

/-- Mass of the fibre through a point. -/
def mass (p : Ω → ℝ) (G : Ω → R) (x : Ω) : ℝ := ∑ i ∈ fiber G x, p i

/-- Mean given an observation, with default value zero. -/
def cond (p : Ω → ℝ) (G : Ω → R) (a : Ω → ℝ) (x : Ω) : ℝ :=
  (∑ i ∈ fiber G x, p i * a i) / mass p G x

/-- Conditional probability of a single letter. -/
def prob (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) (x : Ω) (m : M) : ℝ :=
  cond p G (fun i => if A i = m then 1 else 0) x

/-- Conditional Shannon entropy in nats, multiplied by the total mass. -/
def ent (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) : ℝ :=
  ∑ i, p i * (-Real.log (prob p G A i (A i)))

variable {p a z : Ω → ℝ} {G : Ω → R} {G' : Ω → R'} {A : Ω → M} {x y : Ω}

@[simp]
lemma mem_fiber : x ∈ fiber G y ↔ G x = G y := by simp [fiber]

lemma mass_nonneg (hp : ∀ i, 0 ≤ p i) (x : Ω) : 0 ≤ mass p G x :=
  sum_nonneg fun i _ => hp i

lemma mass_pos (hp : ∀ i, 0 ≤ p i) (hx : 0 < p x) : 0 < mass p G x :=
  sum_pos' (fun i _ => hp i) ⟨x, by simp, hx⟩

lemma mass_eq_of_eq (h : G x = G y) : mass p G x = mass p G y := by
  simp [mass, fiber, h]

lemma cond_eq_of_eq (h : G x = G y) : cond p G a x = cond p G a y := by
  simp [cond, mass, fiber, h]

omit [Fintype M] in
lemma prob_eq_of_eq (h : G x = G y) : prob p G A x = prob p G A y := by
  funext m
  exact cond_eq_of_eq h

lemma cond_abs_le_one (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, |a i| ≤ 1) (x : Ω) :
    |cond p G a x| ≤ 1 := by
  unfold cond
  rw [abs_div, abs_of_nonneg (mass_nonneg hp x)]
  rcases (mass_nonneg (G := G) hp x).eq_or_lt with h | h
  · simp [← h]
  rw [div_le_iff₀ h, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hp i)]
  exact mul_le_of_le_one_right (hp i) (ha i)

/-- Conditional expectation preserves pairings with functions of the observation. -/
lemma sum_mul_cond (hp : ∀ i, 0 ≤ p i) (hz : ∀ i j, G i = G j → z i = z j) :
    (∑ i, p i * a i * z i) = ∑ i, p i * cond p G a i * z i := by
  classical
  calc
    _ = ∑ i, ∑ j ∈ fiber G i, p j * (p i * a i * z i / mass p G i) := by
      apply sum_congr rfl
      intro i _
      rw [← sum_mul, ← show mass p G i = ∑ j ∈ fiber G i, p j from rfl]
      rcases (hp i).eq_or_lt with hi | hi
      · simp [← hi]
      exact (mul_div_cancel₀ _ (mass_pos (G := G) hp hi).ne').symm
    _ = ∑ j, ∑ i ∈ fiber G j, p j * (p i * a i * z j / mass p G j) := by
      simp only [fiber, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      by_cases h : G i = G j
      · simp [h, hz i j h, mass_eq_of_eq (p := p) h]
      · simp [h, Ne.symm h]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      simp only [cond, ← mul_sum, div_eq_mul_inv, ← sum_mul]
      ring

omit [Fintype M] in
lemma prob_nonneg (hp : ∀ i, 0 ≤ p i) (x : Ω) (m : M) :
    0 ≤ prob p G A x m := by
  apply div_nonneg _ (mass_nonneg hp x)
  exact sum_nonneg fun i _ => mul_nonneg (hp i) (by by_cases h : A i = m <;> simp [h])

omit [Fintype M] in
lemma prob_le_one (hp : ∀ i, 0 ≤ p i) (x : Ω) (m : M) :
    prob p G A x m ≤ 1 := by
  refine (le_abs_self _).trans (cond_abs_le_one hp ?_ x)
  intro i
  split <;> norm_num

/-- Expectation of a function of a letter under its conditional distribution. -/
lemma cond_comp_eq_sum_prob (f : M → ℝ) (x : Ω) :
    cond p G (f ∘ A) x = ∑ m, prob p G A x m * f m := by
  simp only [prob, cond, div_eq_mul_inv, sum_mul]
  rw [sum_comm (s := (univ : Finset M))]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_ite, ite_mul]
  ring

lemma sum_prob_eq_one (hp : ∀ i, 0 ≤ p i) (hx : 0 < p x) :
    ∑ m, prob p G A x m = 1 := by
  have h := cond_comp_eq_sum_prob (G := G) (p := p) (A := A) (fun _ => 1) x
  simp only [cond, Function.comp_apply, mul_one] at h
  rw [← h]
  exact div_self (mass_pos (G := G) hp hx).ne'

omit [Fintype M] in
lemma prob_pos_of_refines (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) (hx : 0 < p x)
    (m : M) (hm : 0 < prob p G' A x m) : 0 < prob p G A x m := by
  unfold prob cond at *
  rw [lt_div_iff₀ (mass_pos hp hx), zero_mul] at hm
  refine div_pos (lt_of_lt_of_le hm ?_) (mass_pos hp hx)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro i hi
    exact mem_fiber.mpr (href i x (mem_fiber.mp hi))
  · intro i _ _
    exact mul_nonneg (hp i) (by by_cases h : A i = m <;> simp [h])

/-- The rule of total expectation for a function of the letter and the label. -/
lemma sum_mul_prob {F : Ω → M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hF : ∀ i j, G i = G j → F i = F j) :
    (∑ i, p i * F i (A i)) = ∑ i, p i * ∑ m, prob p G A i m * F i m := by
  calc
    _ = ∑ i, ∑ m, p i * (if A i = m then 1 else 0) * F i m := by
      refine sum_congr rfl fun i _ => ?_
      simp [mul_ite, ite_mul]
    _ = ∑ i, ∑ m, p i * prob p G A i m * F i m := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      exact sum_mul_cond hp (z := fun i => F i m) (fun i j h => congrFun (hF i j h) m)
    _ = _ := by simp only [mul_sum, mul_assoc]

omit [Fintype M] in
lemma ent_nonneg (hp : ∀ i, 0 ≤ p i) : 0 ≤ ent p G A := by
  refine sum_nonneg fun i _ => mul_nonneg (hp i) (neg_nonneg.mpr ?_)
  exact Real.log_nonpos (prob_nonneg hp _ _) (prob_le_one hp _ _)

lemma ent_eq_sum_prob (hp : ∀ i, 0 ≤ p i) :
    ent p G A = ∑ i, p i * ∑ m, prob p G A i m * (-Real.log (prob p G A i m)) := by
  apply sum_mul_prob (F := fun i m => -Real.log (prob p G A i m)) hp
  intro i j h
  rw [prob_eq_of_eq (p := p) (A := A) h]

lemma ent_le_card (hp : ∀ i, 0 ≤ p i) :
    ent p G A ≤ (∑ i, p i) * Real.log (Fintype.card M) := by
  rw [ent_eq_sum_prob hp, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  refine mul_le_mul_of_nonneg_left ?_ hi.le
  have hc : 0 < (Fintype.card M : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨A i⟩
  have h1 : (∑ _ : M, (Fintype.card M : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have h2 := sum_prob_eq_one (G := G) (A := A) hp hi
  have h := kl_nonneg (prob_nonneg hp i) (fun _ : M => (inv_pos.mpr hc).le)
    h2 h1 (fun _ _ => inv_pos.mpr hc)
  simp only [kl, Real.log_inv, mul_sub, sum_sub_distrib, ← sum_mul, h2, one_mul] at h
  simp only [mul_neg, sum_neg_distrib]
  linarith

/-- The loss of conditional entropy under a refinement is the integrated
relative entropy of the refined law against the former law. -/
lemma ent_sub_eq_sum_kl (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) :
    ent p G A - ent p G' A = ∑ i, p i * kl (prob p G' A i) (prob p G A i) := by
  let F := fun i m => Real.log (prob p G' A i m) - Real.log (prob p G A i m)
  have hF : ∀ i j, G' i = G' j → F i = F j := by
    intro i j h
    unfold F
    rw [prob_eq_of_eq (p := p) (A := A) h,
      prob_eq_of_eq (p := p) (A := A) (href i j h)]
  refine Eq.trans ?_ (sum_mul_prob (A := A) hp hF)
  unfold ent
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype M] in
lemma ent_le_of_refines [Finite M] (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) : ent p G' A ≤ ent p G A := by
  let _ := Fintype.ofFinite M
  rw [← sub_nonneg, ent_sub_eq_sum_kl hp href]
  refine sum_nonneg fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  exact mul_nonneg hi.le (kl_nonneg (prob_nonneg hp i) (prob_nonneg hp i)
    (sum_prob_eq_one hp hi) (sum_prob_eq_one hp hi) (prob_pos_of_refines hp href hi))

omit [Fintype M] in
/-- Conditional Pinsker bound for a bounded function of a finite message.
The partition may be refined by arbitrary additional information. -/
lemma cond_sq_le_ent_sub [Finite M] {f : M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) (hf : ∀ m, |f m| ≤ 1) :
    (∑ i, p i * (cond p G' (f ∘ A) i - cond p G (f ∘ A) i) ^ 2) ≤
      2 * (ent p G A - ent p G' A) := by
  let _ := Fintype.ofFinite M
  rw [ent_sub_eq_sum_kl hp href, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  rw [mul_left_comm 2, cond_comp_eq_sum_prob, cond_comp_eq_sum_prob]
  exact mul_le_mul_of_nonneg_left
    (pinsker_test (prob_nonneg hp i) (prob_nonneg hp i) (sum_prob_eq_one hp hi)
      (sum_prob_eq_one hp hi) (prob_pos_of_refines hp href hi) hf) hi.le

end Chowla.Entropy

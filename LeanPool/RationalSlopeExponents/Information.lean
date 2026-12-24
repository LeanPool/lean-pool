/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.FixedK

/-!
Finite Shannon entropy for rational projections.
Every atom has positive mass. Distinct atoms may give the same pair.
The probabilities are real and need not be rational.
-/

@[expose] public section

noncomputable section
open Finset
namespace Slopes.Information
open Classical in
/-- A rational projection direction, with none representing the vertical direction. -/
abbrev Dir := Option ℚ
open Classical in
/-- A rational point in the plane. -/
abbrev Pt := ℚ × ℚ
open Classical in
/-- Project a rational point to its value in the specified direction. -/
def π : Dir → Pt → ℚ
 | none, z => z.2
 | some r, z => z.1 + r * z.2
open Classical in
/-- The input directions zero, one, infinity and the additional rational slopes R. -/
def dirs (R : List ℚ) : Finset Dir := insert none ((insert 0 (insert 1 R.toFinset)).image some)

open Classical in
/-- A finite probability law on rational points with strictly positive atom weights. -/
structure Law where
  /-- The finite type indexing the atoms of the probability law. -/
  Ω : Type
  fin : Fintype Ω
  /-- The rational point assigned to each atom. -/
  z : Ω → Pt
  /-- The probability weight assigned to each atom. -/
  w : Ω → ℝ
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1

attribute [instance] Law.fin

namespace Law
open Classical in
/-- The projected value of an atom. -/
def val (P : Law) (r : Dir) (i : P.Ω) := π r (P.z i)
open Classical in
/-- The total mass of atoms with a specified projected value. -/
def mass (P : Law) (r : Dir) (y : ℚ) :=
  ∑ i, if P.val r i = y then P.w i else 0
open Classical in
/-- The negative logarithm of the mass of an atom's projected value. -/
def info (P : Law) (r : Dir) (i : P.Ω) := -Real.log (P.mass r (P.val r i))
open Classical in
/-- Shannon entropy of the probability law after projection in direction r. -/
def H (P : Law) (r : Dir) := ∑ i, P.w i * P.info r i
open Classical in
/-- The variance of the projected information content. -/
def V (P : Law) (r : Dir) := ∑ i, P.w i * (P.info r i - P.H r) ^ 2

variable (P Q : Law) (r : Dir)

open Classical in
lemma mass_pos (i : P.Ω) : 0 < P.mass r (P.val r i) := by
  unfold mass
  apply sum_pos'
  · intros j _
    split
    · exact (P.pos _).le
    · exact le_rfl
  · exact ⟨i, mem_univ _, by simpa using P.pos i⟩

open Classical in
lemma mass_le (S : Finset ℚ) : ∑ y ∈ S, P.mass r y ≤ 1 := by
  unfold mass
  rw [sum_comm, ← P.total]
  apply sum_le_sum
  intro i _
  simp only [sum_ite_eq]
  split
  · exact le_rfl
  · exact (P.pos _).le

open Classical in
lemma mass_ge (T : Finset P.Ω) :
    ∑ i ∈ T, P.w i ≤ ∑ y ∈ T.image (P.val r), P.mass r y := by
  unfold mass
  rw [sum_comm]
  simp only [sum_ite_eq, mem_image]
  apply le_trans (b := ∑ i ∈ T, if ∃ a ∈ T, P.val r a = P.val r i then P.w i else 0)
  · exact le_of_eq (sum_congr rfl fun i hi ↦ (ite_eq_left ⟨i, hi, rfl⟩).symm)
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro i _ _
  split
  · exact (P.pos _).le
  · exact le_rfl

open Classical in
/-- The independent product law, mapped to a sum of points with scale factor t. -/
abbrev pair (t : ℚ) : Law where
  Ω := P.Ω × Q.Ω
  fin := inferInstance
  z i := ((P.z i.1).1 + t * (Q.z i.2).1, (P.z i.1).2 + t * (Q.z i.2).2)
  w i := P.w i.1 * Q.w i.2
  pos i := mul_pos (P.pos _) (Q.pos _)
  total := by rw [Fintype.sum_prod_type]; simp only [← mul_sum, Q.total, mul_one, P.total]

open Classical in
lemma val_pair (t : ℚ) (i : P.Ω × Q.Ω) :
    (P.pair Q t).val r i = P.val r i.1 + t * Q.val r i.2 := by
  cases r <;> simp only [val, π]; ring

open Classical in
lemma joint (S : Finset Dir) :
    ∃ t : ℚ, ∀ r ∈ S, ∀ i : P.Ω × Q.Ω,
      (P.pair Q t).info r i = P.info r i.1 + Q.info r i.2 := by
  let F (r) (j : P.Ω × Q.Ω) := (P.val r j.1, Q.val r j.2)
  let D := S.biUnion fun r ↦ univ.image (F r)
  obtain ⟨t, ht⟩ := Slopes.Total.injective_code D
  refine ⟨t, fun r hr i ↦ ?_⟩
  have hf (j) : F r j ∈ D := mem_biUnion.mpr ⟨r, hr, mem_image_of_mem _ (mem_univ j)⟩
  have eq (j : P.Ω × Q.Ω) : (P.pair Q t).val r j = (P.pair Q t).val r i ↔
      P.val r j.1 = P.val r i.1 ∧ Q.val r j.2 = Q.val r i.2 := by
    rw [val_pair, val_pair]
    constructor
    · intro h
      exact Prod.mk.inj (ht (hf j) (hf i) h)
    · rintro ⟨h, g⟩
      rw [h, g]
  have hm : (P.pair Q t).mass r ((P.pair Q t).val r i) =
      P.mass r (P.val r i.1) * Q.mass r (Q.val r i.2) := by
    unfold mass
    rw [Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    simp only [eq]
    by_cases hx : P.val r x = P.val r i.1 <;>
      by_cases hy : Q.val r y = Q.val r i.2 <;> simp [hx, hy]
  unfold info
  rw [hm, Real.log_mul (P.mass_pos r _).ne' (Q.mass_pos r _).ne', neg_add]

open Classical in
lemma factor (f : P.Ω → ℝ) (g : Q.Ω → ℝ) :
    ∑ i : P.Ω × Q.Ω, f i.1 * g i.2 = (∑ i, f i) * (∑ j, g j) := by
  rw [Fintype.sum_prod_type, sum_mul]
  simp only [mul_sum]

open Classical in
lemma centered : ∑ i, P.w i * (P.info r i - P.H r) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, P.total, one_mul, H, sub_self]

open Classical in
theorem moment (t : ℚ)
    (h : ∀ i : P.Ω × Q.Ω, (P.pair Q t).info r i = P.info r i.1 + Q.info r i.2) :
    (P.pair Q t).H r = P.H r + Q.H r ∧ (P.pair Q t).V r = P.V r + Q.V r := by
  have hh : (P.pair Q t).H r = P.H r + Q.H r := by
    trans ∑ i : P.Ω × Q.Ω, ((P.w i.1 * P.info r i.1) * Q.w i.2 + P.w i.1 * (Q.w i.2 * Q.info r i.2))
    · apply sum_congr rfl
      intro i _
      rw [h]
      simp only
      ring
    · rw [sum_add_distrib, P.factor Q (fun i ↦ P.w i * P.info r i) Q.w,
        P.factor Q P.w (fun i ↦ Q.w i * Q.info r i), P.total, Q.total, one_mul, mul_one]
      rfl
  refine ⟨hh, ?_⟩
  unfold V
  rw [hh]
  let a (i) := P.info r i - P.H r
  let b (i) := Q.info r i - Q.H r
  trans ∑ i : P.Ω × Q.Ω, ((P.w i.1 * (a i.1) ^ 2) * Q.w i.2 +
      P.w i.1 * (Q.w i.2 * (b i.2) ^ 2) + 2 * ((P.w i.1 * a i.1) * (Q.w i.2 * b i.2)))
  · apply sum_congr rfl
    intro i _
    rw [h]
    simp only [a, b]
    ring
  · rw [sum_add_distrib, sum_add_distrib, ← mul_sum,
        P.factor Q (fun i ↦ P.w i * (a i) ^ 2) Q.w,
        P.factor Q P.w (fun i ↦ Q.w i * (b i) ^ 2),
        P.factor Q (fun i ↦ P.w i * a i) (fun i ↦ Q.w i * b i), P.total, Q.total]
    dsimp only [a, b]
    rw [centered, zero_mul, mul_zero, one_mul, mul_one, add_zero]

open Classical in
theorem repeat_law (S : Finset Dir) {n : ℕ} (hn : 0 < n) :
    ∃ Q : Law, ∀ r ∈ S, Q.H r = n * P.H r ∧ Q.V r = n * P.V r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · exact ⟨P, by simp [hz]⟩
    obtain ⟨Q, hQ⟩ := ih (by omega)
    obtain ⟨t, ht⟩ := Q.joint P S
    refine ⟨Q.pair P t, fun r hr ↦ ?_⟩
    obtain ⟨h, g⟩ := Q.moment P r t (ht r hr)
    rw [h, g, (hQ r hr).1, (hQ r hr).2, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact ⟨rfl, rfl⟩

open Classical in
/-- The sum of squared deviations of projected information from its mean over S. -/
def loss (S : Finset Dir) (i : P.Ω) := ∑ r ∈ S, (P.info r i - P.H r) ^ 2

open Classical in
lemma expected (S : Finset Dir) :
    ∑ i, P.w i * P.loss S i = ∑ r ∈ S, P.V r := by
  simp only [loss, V, mul_sum]
  rw [sum_comm]

open Classical in
theorem good (S : Finset Dir) {t : ℝ} (ht : 0 < t)
    (h : 2 * (∑ r ∈ S, P.V r) < t ^ 2) :
    ∃ T : Finset P.Ω, 1 / 2 ≤ ∑ i ∈ T, P.w i ∧
      ∀ r ∈ S, ∀ i ∈ T, |P.info r i - P.H r| ≤ t := by
  let T := univ.filter fun i ↦ P.loss S i ≤ t ^ 2
  refine ⟨T, ?_, fun r hr i hi ↦ ?_⟩
  · have he : t ^ 2 * (1-∑ i ∈ T, P.w i) ≤ ∑ r ∈ S, P.V r := by
      rw [← expected, ← P.total, ← sum_sdiff (subset_univ T), add_sub_cancel_right, mul_sum]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (show univ \ T ⊆ univ from subset_univ _) (f := fun i ↦ P.w i * P.loss S i) ?_)
      · apply sum_le_sum
        intro i hi
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ (P.pos i).le
        exact le_of_not_ge fun e ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, e⟩)
      · exact fun i _ _ ↦ mul_nonneg (P.pos _).le (sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith
  · have hb := (mem_filter.mp hi).2
    have he := (single_le_sum (f := fun r ↦ (P.info r i - P.H r) ^ 2)
      (fun r _ ↦ sq_nonneg _) hr).trans hb
    nlinarith [sq_abs (P.info r i - P.H r)]

open Classical in
theorem small_image {T : Finset P.Ω} {t : ℝ}
    (hT : T.Nonempty) (ht : ∀ i ∈ T, P.info r i ≤ t) :
    Real.log (T.image (P.val r)).card ≤ t := by
  have hp : 0 < ((T.image (P.val r)).card : ℝ) := by exact_mod_cast card_pos.mpr (hT.image _)
  have he : ((T.image (P.val r)).card : ℝ) * Real.exp (-t) ≤ 1 := by
    refine le_trans ?_ (P.mass_le r (T.image (P.val r)))
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    rw [← Real.log_le_log_iff (Real.exp_pos _) (P.mass_pos r i), Real.log_exp]
    exact neg_le.mp (ht i hi)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at he
  exact (Real.log_le_iff_le_exp hp).mpr he

open Classical in
theorem large_image {T : Finset P.Ω} {t : ℝ}
    (hT : 1 / 2 ≤ ∑ i ∈ T, P.w i) (ht : ∀ i ∈ T, t ≤ P.info r i) :
    t - Real.log 2 ≤ Real.log (T.image (P.val r)).card := by
  have he : 1 / 2 ≤ ((T.image (P.val r)).card : ℝ) * Real.exp (-t) := by
    apply (hT.trans (P.mass_ge r T)).trans
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact (Real.log_le_iff_le_exp (P.mass_pos r i)).mp (le_neg.mp (ht i hi))
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at he
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_div (by norm_num)
    (by norm_num), Real.log_one, Real.log_exp] at hh
  linarith

end Law

open Classical in
/-- The entropy inequality at exponent σ for every finite probability law. -/
def AdmissibleH (R : List ℚ) (s : ℚ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ (P : Law) (b : ℝ), (∀ r ∈ dirs R, P.H r ≤ b) → P.H (some s) ≤ σ * b

variable {R : List ℚ} {s : ℚ} {σ : ℝ}

open Classical in
lemma mem_dirs (R : List ℚ) (r : ℚ) : some r ∈ dirs R ↔ r = 0 ∨ r = 1 ∨ r ∈ R := by
  simp [dirs]

open Classical in
lemma input_max {A : Points} (ha : A.Nonempty) (R : List ℚ) :
    ∃ K : ℕ, 1 ≤ K ∧ Inputs R A K ∧
      ∃ r ∈ dirs R, (A.image (π r)).card = K := by
  have hn : none ∈ dirs R := mem_insert_self ..
  obtain ⟨r, hr, he⟩ := exists_max_image (dirs R) (fun r ↦ (A.image (π r)).card) ⟨_, hn⟩
  exact ⟨_, card_pos.mpr (ha.image (π r)), ⟨he none hn,
    fun t ht ↦ he (some t) ((mem_dirs ..).mpr ht)⟩, r, hr, rfl⟩

open Classical in
lemma typical (h : Admissible R s σ) (P : Law) {a b : ℝ}
    (h₁ : a ≤ P.H (some s)) (h₂ : ∀ r ∈ dirs R, P.H r ≤ b)
    {t : ℝ} (ht : 0 < t) (hv : 2 * (∑ r ∈ insert (some s) (dirs R), P.V r) < t ^ 2) :
    a - t - Real.log 2 ≤ σ * (b + t) := by
  obtain ⟨T, hT, hg⟩ := P.good _ ht hv
  have hn : T.Nonempty := by
    by_contra! he
    rw [he, sum_empty] at hT
    norm_num at hT
  obtain ⟨K, hk, hi, r, hr, he⟩ := input_max (hn.image P.z) R
  have hc := h.2 _ K (hn.image P.z) hk hi
  unfold proj at hc
  rw [image_image] at hc he
  have hl := P.large_image (some s) (t := a - t) hT fun i hti ↦ by
    have hh := (abs_le.mp (hg (some s) (mem_insert_self ..) i hti)).1
    linarith
  apply hl.trans (hc.trans (mul_le_mul_of_nonneg_left _ h.1))
  rw [← he]
  exact P.small_image r hn fun i hti ↦ by
    have hh := (abs_le.mp (hg r (mem_insert_of_mem hr) i hti)).2
    linarith [h₂ r hr]

open Classical in
theorem to_entropy (h : Admissible R s σ) : AdmissibleH R s σ := by
  refine ⟨h.1, fun P b hb ↦ ?_⟩
  by_contra! hbad
  let δ := (P.H (some s) - σ * b) / (2 * (1 + σ))
  have hσ := h.1
  have hd : 0 < δ := div_pos (by linarith) (by linarith)
  have gap : (P.H (some s) - σ * b) = 2 * (1 + σ) * δ := by
    unfold δ
    field_simp
  let S := insert (some s) (dirs R)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * (∑ r ∈ S, P.V r) / δ ^ 2) (Real.log 2 / δ))
  obtain ⟨hu, hv⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀ hd] at hv
  rw [div_lt_iff₀ (by positivity)] at hu
  have hp : 0 < (n : ℝ) :=
    pos_of_mul_pos_left ((Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hv) hd.le
  obtain ⟨Q, hQ⟩ := P.repeat_law S (n := n) (by exact_mod_cast hp)
  have hsum : 2 * (∑ r ∈ S, Q.V r) < ((n : ℝ) * δ) ^ 2 := by
    rw [sum_congr (s₂ := S) (g := fun r ↦ n * P.V r) rfl (fun r hr ↦ (hQ r hr).2), ← mul_sum]
    nlinarith only [mul_lt_mul_of_pos_left hu hp]
  have hh := typical h Q (hQ (some s) (mem_insert_self ..)).1.ge (b := (n : ℝ) * b)
    (fun r hr ↦ (hQ r (mem_insert_of_mem hr)).1.trans_le
      (mul_le_mul_of_nonneg_left (hb r hr) hp.le)) (mul_pos hp hd) hsum
  nlinarith only [hh, hv, congrArg (fun x : ℝ ↦ (n : ℝ) * x) gap,
    mul_nonneg hσ (mul_pos hp hd).le]

namespace Law
variable (P : Law) (r : Dir)
open Classical in
lemma group_mass (g : ℚ → ℝ) :
    ∑ i, P.w i * g (P.val r i) =
      ∑ y ∈ univ.image (P.val r), P.mass r y * g y := by
  simp only [mass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul, mem_image_of_mem (P.val r) (mem_univ i)]

open Classical in
lemma entropy_le {K : ℕ} (hk : 1 ≤ K) (hi : (univ.image (P.val r)).card ≤ K) :
    P.H r ≤ Real.log K := by
  have hp : 0 < (K : ℝ) := by exact_mod_cast hk
  let S := univ.image (P.val r)
  have hw : ∑ y ∈ S, P.mass r y = 1 :=
    le_antisymm (P.mass_le r S) (P.total.symm.trans_le (P.mass_ge r _))
  have h : P.H r ≤ ∑ y ∈ S, (P.mass r y * (Real.log K - 1) + (K : ℝ)⁻¹) := by
    unfold H info
    rw [P.group_mass r (fun y ↦ -Real.log (P.mass r y))]
    apply sum_le_sum
    intro y hy
    have hu : 0 < P.mass r y := by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact P.mass_pos r i
    have e := Real.log_le_sub_one_of_pos (by positivity : 0 < (P.mass r y * K)⁻¹)
    rw [Real.log_inv, Real.log_mul hu.ne' hp.ne'] at e
    have hc : P.mass r y * (P.mass r y * K)⁻¹ = (K : ℝ)⁻¹ := by field_simp
    nlinarith only [hc, mul_le_mul_of_nonneg_left e hu.le]
  rw [sum_add_distrib, ← sum_mul, hw, one_mul, sum_const, nsmul_eq_mul] at h
  have hc : (S.card : ℝ) * (K : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hp]
    exact_mod_cast hi
  linarith

open Classical in
/-- The uniform probability law on a nonempty finite set of rational points. -/
def uniform (F : Points) (hf : F.Nonempty) : Law where
  Ω := ↥F
  fin := inferInstance
  z i := i.val
  w _ := (F.card : ℝ)⁻¹
  pos _ := inv_pos.mpr (by exact_mod_cast card_pos.mpr hf)
  total := by
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast (card_pos.mpr hf).ne'

open Classical in
lemma output_uniform (F : Points) (hf : F.Nonempty)
    (hinj : Set.InjOn (π r) ↑F) :
    (uniform F hf).H r = Real.log F.card := by
  let P := uniform F hf
  have hw (i : P.Ω) : P.info r i = Real.log F.card := by
    have hm : P.mass r (P.val r i) = (F.card : ℝ)⁻¹ := by
      unfold mass
      rw [sum_eq_single i]
      · rw [ite_eq_left rfl]; rfl
      · intro j _ hj
        exact ite_eq_right (fun e ↦ hj (Subtype.ext (hinj j.property i.property e)))
      · simp
    rw [info, hm, Real.log_inv, neg_neg]
  change ∑ i, P.w i * P.info r i = _
  simp_rw [hw]
  rw [← sum_mul, P.total, one_mul]

end Law

open Classical in
theorem to_card (h : AdmissibleH R s σ) : Admissible R s σ := by
  refine ⟨h.1, fun A K hA hk hi ↦ ?_⟩
  obtain ⟨F, hF, hf, hj⟩ := Slopes.Total.reps A s
  have hn : F.Nonempty := card_pos.mp (hf.symm ▸ card_pos.mpr (hA.image _) : 0 < F.card)
  rw [← hf, ← Law.output_uniform (some s) _ hn hj]
  apply h.2
  intro r hr
  apply Law.entropy_le _ _ hk
  have hh : univ.image ((Law.uniform F hn).val r) ⊆ A.image (π r) := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (hF i.property)
  apply (card_le_card hh).trans
  cases r with
  | none => exact hi.1
  | some r => exact hi.2 r ((mem_dirs ..).mp hr)

open Classical in
theorem iff_card : AdmissibleH R s σ ↔ Admissible R s σ :=
  ⟨to_card, to_entropy⟩

open Classical in
/-- The infimum of admissible exponents in the entropy formulation. -/
def entropySD (R : List ℚ) (s : ℚ) := sInf {σ | AdmissibleH R s σ}
open Classical in
theorem entropySD_eq (R : List ℚ) (s : ℚ) : entropySD R s = Total.SD R s := by
  simp only [entropySD, Total.SD, iff_card]

open Classical in
theorem fixed_k (k : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ (R : List ℚ) (s : ℚ) (D : ℕ),
      Strips.Instance k D R s →
      2 - C / D ≤ entropySD R s ∧ entropySD R s ≤ 2 - c / D := by
  simp only [entropySD_eq]
  exact Interpolation.fixed_k k
end Slopes.Information

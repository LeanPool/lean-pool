/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Padding
public import LeanPool.OrdinaryChowla.Direct.Periodic

/-! # Using a high-moment detector with an ambient cyclic cube estimate -/

@[expose] public section

/-! ## Controlling discarded entries by high moments

This comparison permits a large pointwise input in a direct test when
its values above the chosen truncation level have a small moment.
-/

section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A moment bound without any supremum assumption. -/
theorem norm_gowersMoment_le_moment (s : ℕ) (v : G → ℂ) :
    ‖gowersMoment s v‖ ≤ 𝔼 x, ‖v x‖ ^ (2 ^ s) := by
  induction s generalizing v with
  | zero =>
    simp only [gowersMoment, pow_zero, pow_one]
    exact RCLike.norm_expect_le (K := ℂ)
  | succ s ih =>
    let a (x : G) := ‖v x‖ ^ (2 ^ s)
    have hstep (h : G) : (𝔼 x, a x * a (x + h)) ≤ 𝔼 x, a x ^ 2 := by
      have he : (𝔼 x, a (x + h) ^ 2) = 𝔼 x, a x ^ 2 :=
        Fintype.expect_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
      have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ a (fun x => a (x + h))
      rw [he, ← pow_two] at hcs
      exact le_of_sq_le_sq hcs (Finset.expect_nonneg fun x _ => sq_nonneg (a x))
    calc
      _ ≤ 𝔼 h, ‖gowersMoment s (multiplicativeDerivative v h)‖ :=
        RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 _h : G, 𝔼 x, a x ^ 2 := by
        apply Finset.expect_le_expect
        intro h _
        apply (ih _).trans
        simpa only [a, multiplicativeDerivative, norm_mul, norm_star, mul_pow] using hstep h
      _ = _ := by simp only [a, Fintype.expect_const, pow_succ (2 : ℕ) s, pow_mul]

theorem gowersNorm_pow_le_moment (s : ℕ) (v : G → ℂ) :
    gowersNorm (s + 1) v ^ (2 ^ (s + 1)) ≤ 𝔼 x, ‖v x‖ ^ (2 ^ (s + 1)) := by
  rw [gowersNorm_pow, ← norm_gowersMoment]
  exact norm_gowersMoment_le_moment _ v

/-- An embedding into a larger group preserves unnormalized moments. -/
theorem sum_imageExtension_norm_pow {A : Type*} [AddCommGroup A]
     (φ : A →+ G) (Q : Finset A) (hφ : Set.InjOn φ (Q : Set A))
    (v : A → ℂ) {k : ℕ} (hk : k ≠ 0) :
    ∑ y, ‖imageExtension φ Q v y‖ ^ k = ∑ x ∈ Q, ‖v x‖ ^ k := by
  classical
  calc
    _ = ∑ y ∈ Q.image φ, ‖imageExtension φ Q v y‖ ^ k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      rw [imageExtension_eq_zero v (by simpa using hy), norm_zero, zero_pow hk]
    _ = _ := by
      rw [Finset.sum_image hφ]
      exact Finset.sum_congr rfl fun x hx => by rw [imageExtension_apply hφ _ hx]

/-- Uniformly over all positive interval lengths, the normalized Gowers
norm is at most twice the normalized moment norm. -/
theorem finiteSupportGowersNorm_le_of_moment (s : ℕ) {M : ℕ} [NeZero M] (v : ℤ → ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (h : (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (s + 1))) ≤ η ^ (2 ^ (s + 1))) :
    finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v ≤ 2 * η := by
  let Q := Finset.Ico 0 (M : ℤ)
  let φ := integerCyclicMap (2 * M)
  let k := 2 ^ (s + 1)
  have hk : k ≠ 0 := pow_ne_zero _ (by decide)
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hcard : Q.card = M := by simp [Q]
  have hφ : ReflectsPairSums φ (Q : Set ℤ) :=
    integerInterval_reflectsPairSums (2 * M) 0 M (by omega)
  have hp : (𝔼 y, ‖imageExtension φ Q v y‖ ^ k) ≤ η ^ k := by
    refine le_trans ?_ h
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
      sum_imageExtension_norm_pow φ Q hφ.injOn v hk, ZMod.card]
    apply div_le_div_of_nonneg_left
    · exact Finset.sum_nonneg fun _ _ => by positivity
    · exact_mod_cast hQ.card_pos
    · exact_mod_cast hcard.trans_le (by omega : M ≤ 2 * M)
  have hg := le_of_pow_le_pow_left₀ hk hη
    ((gowersNorm_pow_le_moment s (imageExtension φ Q v)).trans hp)
  have hden := (density_mul_finiteSupportGowersNorm_le s φ Q hQ hφ v).trans hg
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hratio : (Q.card : ℝ) / Fintype.card (ZMod (2 * M)) = 1 / 2 := by
    rw [hcard, ZMod.card]
    push_cast
    field_simp
  rw [hratio] at hden
  change finiteSupportGowersNorm (s + 1) Q v ≤ 2 * η
  linarith

end Chowla.Direct

end

/-! ## A direct estimate under a high moment hypothesis

A bounded-input detector can be applied to a truncated and rescaled
input. A single higher moment controls both the error in the correlation
and the error in the normalized Gowers norm.
-/

section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

/-- Scalar homogeneity with the supported-cube normalization. -/
theorem finiteSupportGowersNorm_const_mul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite B] {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (s : ℕ) (c : ℂ) (v : A → ℂ) :
    finiteSupportGowersNorm (s + 1) Q (fun x => c * v x) =
      ‖c‖ * finiteSupportGowersNorm (s + 1) Q v := by
  classical
  let _ := Fintype.ofFinite B
  have he : imageExtension φ Q (fun x => c * v x) = fun y => c * imageExtension φ Q v y := by
    funext y
    by_cases hy : y ∈ φ '' (Q : Set A)
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [imageExtension_apply hφ.injOn _ hx, imageExtension_apply hφ.injOn _ hx]
    · rw [imageExtension_eq_zero _ hy, imageExtension_eq_zero _ hy, mul_zero]
  rw [finiteSupportGowersNorm_eq_restricted hφ, finiteSupportGowersNorm_eq_restricted hφ,
    restrictedGowersNorm, restrictedGowersNorm, restrictTo_imageExtension,
    restrictTo_imageExtension, he, gowersNorm_const_mul, mul_div_assoc]

/-- Signed correction which deletes all entries of modulus greater
than the cap. -/
noncomputable def correction (A : ℝ) (v : ℤ → ℂ) (x : ℤ) :=
  if ‖v x‖ ≤ A then 0 else -v x

theorem correction_moment {A R : ℝ} (hA : 1 ≤ A) (Q : Finset ℤ) (v : ℤ → ℂ)
    {k D : ℕ} (hm : (𝔼 x ∈ Q, ‖v x‖ ^ (D + k)) ≤ R * A ^ k)
    {j : ℕ} (hj : j ≠ 0) (hjD : j ≤ D) :
    (𝔼 x ∈ Q, ‖correction A v x‖ ^ j) ≤ R := by
  have hpos : 0 < A := zero_lt_one.trans_le hA
  apply le_of_mul_le_mul_right _ (pow_pos hpos k)
  rw [Finset.expect_mul]
  apply le_trans _ hm
  apply Finset.expect_le_expect
  intro x _
  unfold correction
  split_ifs with hx
  · rw [norm_zero, zero_pow hj, zero_mul]
    positivity
  · rw [norm_neg, pow_add]
    exact mul_le_mul (pow_le_pow_right₀ (hA.trans ((lt_of_not_ge hx).le)) hjD)
      (pow_le_pow_left₀ hpos.le ((lt_of_not_ge hx).le) k) (by positivity) (by positivity)

/-- Transfer a bounded detector to inputs controlled only in a higher
moment. The final error is independent of the length. -/
theorem detector_of_moment (s : ℕ) {M : ℕ} [NeZero M] (u v : ℤ → ℂ)
    {A ε δ η : ℝ} {k : ℕ} (hA : 1 ≤ A) (hε : 0 ≤ ε)
    (hu : ∀ x ∈ Finset.Ico 0 (M : ℤ), ‖u x‖ ≤ 1)
    (hm : (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (s + 1) + k)) ≤
      ε ^ (2 ^ (s + 1)) * A ^ k)
    (hc : A * δ + ε ^ (2 ^ (s + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v u‖)
    (hdet : ∀ g : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖g x‖ ≤ 1) →
      δ ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) g u‖ →
      η ≤ finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) g) :
    A * η ≤ finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v + 2 * ε := by
  let Q := Finset.Ico 0 (M : ℤ)
  let t := correction A v
  let f (x : ℤ) := v x + t x
  let g (x : ℤ) := (A : ℂ)⁻¹ * f x
  have hpos : 0 < A := zero_lt_one.trans_le hA
  have hscale : ‖(A : ℂ)⁻¹‖ = A⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hg (x) (_hx : x ∈ Q) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [norm_mul, hscale, inv_mul_le_iff₀ hpos, mul_one]
    unfold f t correction
    split_ifs with h
    · simpa using h
    · simpa using hpos.le
  have ht : ‖finiteCorrelation Q t u‖ ≤ ε ^ (2 ^ (s + 1)) := by
    have h1 := correction_moment hA Q v hm (one_ne_zero : (1 : ℕ) ≠ 0) Nat.one_le_two_pow
    simp only [pow_one] at h1
    apply le_trans _ h1
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x hx
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu x hx)
  have he : finiteCorrelation Q v u = finiteCorrelation Q f u - finiteCorrelation Q t u := by
    simp only [finiteCorrelation, f, add_mul, Finset.expect_add_distrib, add_sub_cancel_right]
  have hc' : δ ≤ ‖finiteCorrelation Q g u‖ := by
    have hcg : finiteCorrelation Q g u = (A : ℂ)⁻¹ * finiteCorrelation Q f u := by
      simp only [finiteCorrelation, g, mul_assoc, Finset.mul_expect]
    rw [hcg, norm_mul, hscale, le_inv_mul_iff₀ hpos]
    rw [he] at hc
    linarith [norm_sub_le (finiteCorrelation Q f u) (finiteCorrelation Q t u)]
  have hdet' := hdet g hg hc'
  have hφ := integerInterval_reflectsPairSums (2 * M) 0 M (by omega)
  rw [finiteSupportGowersNorm_const_mul hφ s (A : ℂ)⁻¹ f, hscale, le_inv_mul_iff₀ hpos] at hdet'
  have ht' : finiteSupportGowersNorm (s + 1) Q t ≤ 2 * ε :=
    finiteSupportGowersNorm_le_of_moment s t hε
      (correction_moment hA Q v hm (pow_ne_zero _ (by decide)) le_rfl)
  exact hdet'.trans ((finiteSupportGowersNorm_add_of_embedding hφ s v t).trans
    (add_le_add le_rfl ht'))

end Chowla.Direct

end

/-! ## A detector with periodic weights and high moments

This variant is useful when the tested sequence is an unbounded
sieve weight. The cap, moment, and tolerance may all vary with the
length. The detector exponent is independent of these parameters.
-/

section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

/-- Take a periodic and interval cut of the test, and truncate the input
using one higher moment. This result also applies when the period is
longer than the interval. -/
theorem exists_weighted_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u → (∀ x, ‖u x‖ ≤ 1) →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ (v : ℤ → ℂ) (A ε : ℝ) (k : ℕ), 1 ≤ A → 0 ≤ ε →
      (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (d + 1) + k)) ≤
        ε ^ (2 ^ (d + 1)) * A ^ k →
      A * Real.exp (-p) + ε ^ (2 ^ (d + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      A * Real.exp (-((p + C) ^ C + B)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v + 2 * ε := by
  obtain ⟨C, hC, hdet⟩ := exists_periodic_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu hunit q _ w B hw hB M _ a b hab hb v A ε k hA hε hm hc
  refine detector_of_moment d _ v hA hε ?_ hm hc (hdet p hp u hu q w B hw hB M a b hab hb)
  intro x _
  rw [norm_mul, norm_mul]
  apply (mul_le_of_le_one_right (by positivity) (hw _)).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one _ x)).trans (hunit x)

end Chowla.Direct

end

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {D M : ℕ} [NeZero D] [NeZero M]

/-- Zero extension via canonical nonnegative representatives. -/
noncomputable def padded (D M : ℕ) (v : ℤ → ℂ) (x : ZMod D) : ℂ :=
  if x.val < M then v (x.val : ℤ) else 0

omit [NeZero M] in
theorem padded_eq_imageExtension (hMD : 2 * M ≤ D) (v : ℤ → ℂ) :
    padded D M v = imageExtension (integerCyclicMap D) (Finset.Ico 0 (M : ℤ)) v := by
  have hφ := integerInterval_reflectsPairSums D 0 M (by omega)
  have hv (y : ℤ) (hy : y ∈ Finset.Ico 0 (M : ℤ)) :
      (((integerCyclicMap D y).val : ℕ) : ℤ) = y := by
    obtain ⟨hy0, hyM⟩ := Finset.mem_Ico.mp hy
    change (((y : ZMod D).val : ℕ) : ℤ) = y
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hy0 (by omega)]
  funext x
  by_cases h : x.val < M
  · have hx : (x.val : ℤ) ∈ Finset.Ico 0 (M : ℤ) := Finset.mem_Ico.mpr (by omega)
    have he := imageExtension_apply hφ.injOn v hx
    have he' : integerCyclicMap D (x.val : ℤ) = x := by
      change ((x.val : ℤ) : ZMod D) = x
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [he'] at he
    rw [padded, ite_eq_left h, he]
  · rw [padded, ite_eq_right h]
    symm
    apply imageExtension_eq_zero
    rintro ⟨y, hy, rfl⟩
    have := hv y hy
    have := (Finset.mem_Ico.mp hy).2
    omega

/-- Comparison with a cube average on any sufficiently large cyclic group. -/
theorem density_mul_norm_le_padded (hMD : 2 * M ≤ D) (s : ℕ) (v : ℤ → ℂ) :
    ((M : ℝ) / D) * finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v ≤
      gowersNorm (s + 1) (padded D M v) := by
  rw [padded_eq_imageExtension hMD]
  have hQ : (Finset.Ico 0 (M : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hφ := integerInterval_reflectsPairSums D 0 M (by omega)
  simpa using density_mul_finiteSupportGowersNorm_le s _ _ hQ hφ v

/-- The weighted direct proof can end with a cyclic Gowers norm.
No compatibility between the period q and the modulus D is required. -/
theorem exists_weighted_cyclic_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u → (∀ x, ‖u x‖ ≤ 1) →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (D M : ℕ) [NeZero D] [NeZero M] (a b : ℕ), 2 * M ≤ D → a ≤ b → b ≤ M →
      ∀ (v : ℤ → ℂ) (A ε : ℝ) (k : ℕ), 1 ≤ A → 0 ≤ ε →
      (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (d + 1) + k)) ≤
        ε ^ (2 ^ (d + 1)) * A ^ k →
      A * Real.exp (-p) + ε ^ (2 ^ (d + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      ((M : ℝ) / D) * (A * Real.exp (-((p + C) ^ C + B)) - 2 * ε) ≤
        gowersNorm (d + 1) (padded D M v) := by
  obtain ⟨C, hC, hdet⟩ := exists_weighted_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu hunit q _ w B hw hB D M _ _ a b hMD hab hb v A ε k hA hε hm hc
  have hh := hdet p hp u hu hunit q w B hw hB M a b hab hb v A ε k hA hε hm hc
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hh)
    (by positivity : 0 ≤ (M : ℝ) / D)).trans (density_mul_norm_le_padded hMD d v)

end Chowla.Direct

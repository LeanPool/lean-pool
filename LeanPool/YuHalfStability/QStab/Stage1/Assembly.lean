/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage1.Compression
public import LeanPool.YuHalfStability.QStab.Stage1.Bulk
public import LeanPool.YuHalfStability.QStab.Stage1.NearDictator
public import LeanPool.YuHalfStability.QStab.Stage1.Hull

/-!
# Assembly for low correlation

Theorem 4.6 and Appendix C of [arXiv:2612.11578v1](https://arxiv.org/abs/2612.11578v1) give the
Boolean inequality and its equality case for `0 < |ρ| ≤ 1/4`. Proposition 4.2(2) gives equality
at `ρ = 0`. The proof at nonzero correlation combines compression with the estimates away from
and near a dictator. The generic reduction `spec_of_boolean` uses the
balanced Boolean hull and treats `N = 0` separately to obtain `Spec.DictatorInequality R` and
`Spec.EqualityOnlyDictators R` for `R ≤ 1`.
-/

@[expose] public section

namespace QStab

/-- Boolean functions are bounded. -/
theorem isBounded_of_isBoolean_A {ι : Type*} {f : (ι → Bool) → ℝ} (hf : IsBoolean f) : IsBounded f
  := by
  intro x
  rcases hf x with h | h <;> simp [h]

/-- Reflecting twice in the same mask is the identity. -/
theorem reflectMask_invol_A {ι : Type*} (m x : ι → Bool) : reflectMask m (reflectMask m x) = x := by
  funext i
  simp only [reflectMask]
  cases x i <;> cases m i <;> rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `T_0 f` is the constant `E f`. -/
theorem T_zero_A (f : (ι → Bool) → ℝ) (x : ι → Bool) : T 0 f x = E f := by
  have h : ∀ y : ι → Bool, (∏ i, kfac 0 (x i) (y i)) = (1 / 2) ^ Fintype.card ι := by
    intro y
    rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [kfac]
  simp only [T, h, E, ← Finset.mul_sum]
  rw [one_div, inv_pow, inv_mul_eq_div]

/-- Reduction to `ρ ≥ 0`: `E D(T_ρ f) = E D(T_{|ρ|} f)`. -/
theorem E_D_T_abs (f : (ι → Bool) → ℝ) (ρ : ℝ) :
    E (fun x => Spec.D (T ρ f x)) = E (fun x => Spec.D (T |ρ| f x)) := by
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    have hT : ∀ x, T ρ f x = T (-ρ) f (fun i => !x i) := by
      intro x
      have := T_neg (-ρ) f x
      rwa [neg_neg] at this
    simp_rw [hT]
    exact E_comp_not (fun y => Spec.D (T (-ρ) f y))

/-- Dictators attain equality: `E D(T_ρ (±x_i)) = D(|ρ|)` for `|ρ| ≤ 1`. -/
theorem dictator_eq {f : (ι → Bool) → ℝ} (hf : IsDictator f) {ρ : ℝ} (_hρ : |ρ| ≤ 1) :
    E (fun x => Spec.D (T ρ f x)) = Spec.D |ρ| := by
  have key : ∀ x, Spec.D (T ρ f x) = Spec.D |ρ| := by
    intro x
    obtain ⟨i, hi | hi⟩ := hf
    · have hfe : f = fun y => sgn (y i) := funext hi
      rw [hfe, T_sgn, D_abs]
      unfold sgn
      split_ifs <;> simp [D_neg]
    · have hfe : f = fun y => (-1) * sgn (y i) := funext fun y => by rw [hi]; ring
      rw [hfe, T_smul, T_sgn, D_abs]
      unfold sgn
      split_ifs <;> simp [D_neg]
  simp_rw [key]
  exact E_const _

/-- Stage A for `0 < ρ ≤ 1/4` and Boolean balanced inputs: the inequality, and equality only for
dictators. -/
theorem quarter_pos {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) :
    Spec.D ρ ≤ E (fun x => Spec.D (T ρ f x)) ∧
      (E (fun x => Spec.D (T ρ f x)) = Spec.D ρ → IsDictator f) := by
  obtain ⟨g, hgB, hgmono, hgE, hgle, hgeq⟩ := compression_main hB hρ0.le (by linarith)
  have hgbal : E g = 0 := hgE.trans hbal
  -- the index type is nonempty: on a one-point cube no Boolean function is balanced
  have hne : Nonempty ι := by
    by_contra hne
    have : IsEmpty ι := not_nonempty_iff.mp hne
    have hE : E g = g default := by
      simp only [E, Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
      exact congrArg g (Subsingleton.elim _ _)
    rcases hgB default with h1 | h1 <;> rw [hE, h1] at hgbal <;> norm_num at hgbal
  obtain ⟨i0, -, hi0⟩ :=
    Finset.exists_max_image Finset.univ (fun j => fc g {j}) Finset.univ_nonempty
  have hmax : ∀ j, fc g {j} ≤ fc g {i0} := fun j => hi0 j (Finset.mem_univ j)
  have ha1 : fc g {i0} ≤ 1 := (abs_le.mp (abs_fc_le_one (isBounded_of_isBoolean_A hgB) {i0})).2
  by_cases hA : fc g {i0} = 1
  · -- `g` is the dictator `x_{i0}`
    have hgd : ∀ x, g x = sgn (x i0) := eq_sgn_of_fc_singleton_eq_one hgB hA
    have hEg : E (fun x => Spec.D (T ρ g x)) = Spec.D ρ := by
      rw [dictator_eq ⟨i0, Or.inl hgd⟩ (by rw [abs_of_pos hρ0]; linarith), abs_of_pos hρ0]
    refine ⟨hEg.symm.le.trans hgle, fun heq => ?_⟩
    obtain ⟨m, hm⟩ := hgeq hρ0 (by linarith) (hEg.trans heq.symm)
    have hf : ∀ x, f x = sgn (xor (x i0) (m i0)) := by
      intro x
      have h := hm (reflectMask m x)
      rw [reflectMask_invol_A, hgd] at h
      exact h.symm
    refine ⟨i0, ?_⟩
    cases hmi : m i0
    · left
      intro x
      rw [hf x, hmi, Bool.xor_false]
    · right
      intro x
      rw [hf x, hmi, Bool.xor_true]
      cases x i0 <;> simp [sgn]
  · -- strict inequality in the bulk and near-dictator regimes
    have hlt : fc g {i0} < 1 := lt_of_le_of_ne ha1 hA
    have hstrict : Spec.D ρ < E (fun x => Spec.D (T ρ g x)) := by
      rcases le_or_gt (fc g {i0}) (9 / 10) with h9 | h9
      · exact bulk_main hgB hgbal hgmono hmax h9 hρ0 hρ1
      · exact near_dictator hgB hgbal hgmono hmax h9.le hlt hρ0 hρ1
    have hlt' := hstrict.trans_le hgle
    exact ⟨hlt'.le, fun heq => absurd heq hlt'.ne'⟩

/-- The Boolean inequality for `|ρ| ≤ 1/4` from Theorem 4.6 and Proposition 4.2(2). -/
theorem boolean_quarter_ineq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hρ : |ρ| ≤ 1 / 4) :
    Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) := by
  rw [E_D_T_abs]
  rcases (abs_nonneg ρ).eq_or_lt with h0 | h0
  · rw [← h0]
    have hT : ∀ x, T 0 f x = 0 := fun x => by rw [T_zero_A, hbal]
    simp_rw [hT, E_const, le_refl]
  · exact (quarter_pos hB hbal h0 hρ).1

/-- Theorem 4.6: equality for a balanced Boolean input at `0 < |ρ| ≤ 1/4` requires a dictator. -/
theorem boolean_quarter_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hρ0 : 0 < |ρ|) (hρ : |ρ| ≤ 1 / 4) (heq : E (fun x => Spec.D (T ρ f x)) = Spec.D |ρ|) :
    IsDictator f := by
  rw [E_D_T_abs] at heq
  exact (quarter_pos hB hbal hρ0 hρ).2 heq

/-- The generic reduction from Boolean inputs on `Fin N` to the Spec schemes, for any radius `R ≤
1`. -/
theorem spec_of_boolean {R : ℝ} (hR : R ≤ 1)
    (hineq : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ), IsBoolean f → E f = 0 → |ρ| ≤ R →
      Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)))
    (heq : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ), IsBoolean f → E f = 0 → 0 < |ρ| → |ρ| ≤ R →
      E (fun x => Spec.D (T ρ f x)) = Spec.D |ρ| → IsDictator f) :
    Spec.DictatorInequality R ∧ Spec.EqualityOnlyDictators R := by
  have key : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ), Spec.IsBalanced f → Spec.IsBounded f →
      |ρ| ≤ R → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) ∧
        (ρ ≠ 0 → (E (fun x => Spec.D (T ρ f x)) = Spec.D |ρ| ↔ IsDictator f)) := by
    intro N f ρ hbal hbd hρ
    rw [spec_isBalanced_iff] at hbal
    have hρ1 : |ρ| ≤ 1 := hρ.trans hR
    rcases Nat.eq_zero_or_pos N with hN | hN
    · -- the one-point cube: `f = 0`, so `E D(T_ρ f) = √2`
      subst hN
      have hf0 : ∀ x, f x = 0 := by
        intro x
        have hE : E f = f x := by
          simp only [E, Fintype.card_fin, pow_zero, div_one, Fintype.sum_unique]
          exact congrArg f (Subsingleton.elim _ _)
        rw [← hE, hbal]
      have hT : ∀ x, T ρ f x = 0 := by
        intro x
        rw [show f = fun _ => 0 from funext hf0, T_const]
      have hE : E (fun x => Spec.D (T ρ f x)) = Real.sqrt 2 := by
        simp_rw [hT, D_zero, E_const]
      rw [hE]
      refine ⟨by rw [D_abs]; exact D_le_sqrt_two ρ, fun hρ0 => ⟨fun h => ?_, ?_⟩⟩
      · have hlt : Spec.D |ρ| < Real.sqrt 2 :=
          D_lt_sqrt_two (by rw [abs_abs]; exact abs_pos.mpr hρ0) (by rw [abs_abs]; exact hρ1)
        exact absurd h hlt.ne'
      · rintro ⟨i, _⟩
        exact i.elim0
    · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      have hBool : ∀ g : (Fin N → Bool) → ℝ, IsBoolean g → E g = 0 →
          Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g x)) :=
        fun g hg hgb => hineq N g ρ hg hgb hρ
      refine ⟨hull_ineq hρ1 hBool hbd hbal, fun hρ0 => ⟨fun h => ?_, fun hd => dictator_eq hd hρ1⟩⟩
      by_cases hfB : IsBoolean f
      · exact heq N f ρ hfB hbal (abs_pos.mpr hρ0) hρ h
      · exact absurd h (hull_strict hρ1 hρ0 hBool hbd hbal hfB).ne'
  constructor
  · intro N f ρ hbal hbd hρ
    have h := (key N f ρ hbal hbd hρ).1
    rw [Spec.deficit, spec_expect_eq]
    simp_rw [spec_noiseOp_eq]
    linarith
  · intro N f ρ hbal hbd hρ0 hρ
    have h := (key N f ρ hbal hbd hρ).2 (abs_pos.mp hρ0)
    rw [Spec.deficit, spec_expect_eq, spec_isDictator_iff, sub_eq_zero]
    simp_rw [spec_noiseOp_eq]
    exact h

end QStab

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Fourier.Basic
public import LeanPool.YuHalfStability.QStab.Analysis.DFun

/-!
# From Boolean to bounded inputs ((C) Lemma `hull`; blueprint A9)

A balanced `[-1,1]`-valued function on a nonempty cube is reduced to balanced Boolean functions: if
`f` has two
coordinates with values in `(-1, 1)`, move along `e_x - e_y`; `t ↦ E D(T_ρ (f + t(e_x - e_y)))` is
concave
(strictly if `ρ ≠ 0`, since `T_ρ` is injective and `D` strictly concave), so one endpoint, which has
fewer
fractional values, is no larger. A balanced function with exactly one fractional value does not
exist
(parity of `Σ_x f x` when `2^n` is even). Induction on the number of fractional values.
-/

@[expose] public section

namespace QStab

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
## Proof plan

* `Hull.fracPts f` is the finset of points `x` with `|f x| < 1`. A bounded `f` with no fractional
point is
  Boolean (`Hull.isBoolean_of_fracPts_eq_empty`).
* Parity (`Hull.card_fracPts_ne_one`): if `x₀` is the only fractional point of a balanced bounded
`f`, then all
  other `2^n - 1` values are `±1`, so `f x₀ = 2^n - 1 - 2c` (`c` = number of `+1` values) is an odd
  integer, which
  contradicts `|f x₀| < 1`.
* Splitting (`Hull.exists_split`): for two fractional points `x ≠ y`, `f_t = f + t (1_x - 1_y)` is
balanced and
  bounded for `t ∈ [t₋, t₊]`, `t₋ = max(-1 - f x, f y - 1) < 0 < t₊ = min(1 - f x, 1 + f y)`; at
  each endpoint
  `x` or `y` takes a value `±1`, so `f_{t±}` have strictly fewer fractional points, and
  `f = a f_{t₋} + b f_{t₊}` with `a = t₊/(t₊ - t₋)`, `b = -t₋/(t₊ - t₋)`.
* Concavity (`Hull.E_D_comb`, `Hull.E_D_comb_strict`): `T_ρ` is linear and maps bounded functions to
  `[-1,1]`-valued ones, and `D` is (strictly) concave on `[-1,1]`; for `ρ ≠ 0` and `f₁ ≠ f₂`, `T_ρ
  f₁ ≠ T_ρ f₂`
  (`T_injective`), which gives a point of strict inequality.
* `hull_ineq` by induction on the number of fractional points; `hull_strict` by one splitting step,
using
  `hull_ineq` at the two endpoints and strict concavity.
-/

namespace Hull

/-- The fractional points of `f`: those `x` with `|f x| < 1`. -/
noncomputable def fracPts (f : (ι → Bool) → ℝ) : Finset (ι → Bool) :=
  Finset.univ.filter (fun x => |f x| < 1)

theorem mem_fracPts {f : (ι → Bool) → ℝ} {x : ι → Bool} : x ∈ fracPts f ↔ |f x| < 1 := by
  simp [fracPts]

/-- A bounded function without fractional points is Boolean. -/
theorem isBoolean_of_fracPts_eq_empty {f : (ι → Bool) → ℝ} (hf : IsBounded f) (h : fracPts f = ∅) :
    IsBoolean f := by
  intro x
  have hx : x ∉ fracPts f := by rw [h]; exact Finset.notMem_empty x
  rw [mem_fracPts, not_lt] at hx
  exact (abs_eq zero_le_one).mp (le_antisymm (hf x) hx)

/-- `Σ_x f x = 0` for balanced `f`. -/
theorem sum_eq_zero_of_E_eq_zero {f : (ι → Bool) → ℝ} (hbal : E f = 0) : ∑ x, f x = 0 := by
  unfold E at hbal
  rcases div_eq_zero_iff.mp hbal with h | h
  · exact h
  · exact absurd h (by positivity)

/-- Parity: a balanced bounded function on a nonempty cube cannot have exactly one fractional point.
-/
theorem card_fracPts_ne_one [Nonempty ι] {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0) :
    (fracPts f).card ≠ 1 := by
  intro h1
  obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp h1
  have hx0f : |f x0| < 1 := mem_fracPts.mp (by rw [hx0]; exact Finset.mem_singleton_self x0)
  have hpm : ∀ z, z ≠ x0 → f z = 1 ∨ f z = -1 := by
    intro z hz
    have hz' : z ∉ fracPts f := by rw [hx0]; simpa using hz
    rw [mem_fracPts, not_lt] at hz'
    exact (abs_eq zero_le_one).mp (le_antisymm (hf z) hz')
  have hsum := sum_eq_zero_of_E_eq_zero hbal
  set s := (Finset.univ : Finset (ι → Bool)).erase x0 with hs_def
  -- every value off `x₀` is `2 [f z = 1] - 1`
  have hrest : ∑ z ∈ s, f z = ∑ z ∈ s, (2 * (if f z = 1 then (1 : ℝ) else 0) - 1) := by
    apply Finset.sum_congr rfl
    intro z hz
    rcases hpm z (Finset.ne_of_mem_erase hz) with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hrest
  have hcard : (s.card : ℝ) + 1 = 2 ^ Fintype.card ι := by
    have := Finset.card_erase_add_one (Finset.mem_univ x0) (s := (Finset.univ : Finset (ι → Bool)))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at this
    rw [hs_def]
    exact_mod_cast this
  have htot := Finset.add_sum_erase (Finset.univ : Finset (ι → Bool)) f (Finset.mem_univ x0)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  rw [hm, pow_succ] at hcard
  set c := (s.filter (fun z => f z = 1)).card
  -- `f x₀ = 2^{m+1} - 1 - 2c` is an odd integer
  have key : f x0 = 2 * 2 ^ m - 1 - 2 * (c : ℝ) := by linarith
  rcases Nat.lt_or_ge c (2 ^ m) with hc | hc
  · have : (c : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hc
    have := (abs_lt.mp hx0f).2
    linarith
  · have : (2 : ℝ) ^ m ≤ c := by exact_mod_cast hc
    have := (abs_lt.mp hx0f).1
    linarith

/-! ### The perturbation `f + t (1_x - 1_y)` -/

/-- The perturbation `f + t (1_x - 1_y)`. -/
noncomputable def pert (f : (ι → Bool) → ℝ) (x y : ι → Bool) (t : ℝ) (z : ι → Bool) : ℝ :=
  f z + t * ((if z = x then 1 else 0) - (if z = y then 1 else 0))

omit [DecidableEq ι] in
theorem pert_x {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : x ≠ y) (t : ℝ) :
    pert f x y t x = f x + t := by
  simp [pert, hxy]

omit [DecidableEq ι] in
theorem pert_y {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : x ≠ y) (t : ℝ) :
    pert f x y t y = f y - t := by
  simp [pert, hxy.symm]
  ring

omit [DecidableEq ι] in
theorem pert_of_ne {f : (ι → Bool) → ℝ} {x y z : ι → Bool} (hzx : z ≠ x) (hzy : z ≠ y) (t : ℝ) :
    pert f x y t z = f z := by
  simp [pert, hzx, hzy]

theorem E_pert (f : (ι → Bool) → ℝ) (x y : ι → Bool) (t : ℝ) : E (pert f x y t) = E f := by
  unfold E pert
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

omit [DecidableEq ι] in
theorem isBounded_pert {f : (ι → Bool) → ℝ} (hf : IsBounded f) {x y : ι → Bool} (hxy : x ≠ y) {t :
  ℝ}
    (hx : |f x + t| ≤ 1) (hy : |f y - t| ≤ 1) : IsBounded (pert f x y t) := by
  intro z
  by_cases hzx : z = x
  · subst hzx; rw [pert_x hxy]; exact hx
  by_cases hzy : z = y
  · subst hzy; rw [pert_y hxy]; exact hy
  rw [pert_of_ne hzx hzy]; exact hf z

theorem fracPts_pert_subset {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hx : x ∈ fracPts f)
    (hy : y ∈ fracPts f) (t : ℝ) : fracPts (pert f x y t) ⊆ fracPts f := by
  intro z hz
  by_cases hzx : z = x
  · rw [hzx]; exact hx
  by_cases hzy : z = y
  · rw [hzy]; exact hy
  rw [mem_fracPts, pert_of_ne hzx hzy] at hz
  exact mem_fracPts.mpr hz

theorem fracPts_pert_ssubset {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hx : x ∈ fracPts f)
    (hy : y ∈ fracPts f) {t : ℝ} (h : ¬ |pert f x y t x| < 1 ∨ ¬ |pert f x y t y| < 1) :
    fracPts (pert f x y t) ⊂ fracPts f := by
  rw [Finset.ssubset_iff_of_subset (fracPts_pert_subset hx hy t)]
  rcases h with h | h
  · exact ⟨x, hx, fun hm => h (mem_fracPts.mp hm)⟩
  · exact ⟨y, hy, fun hm => h (mem_fracPts.mp hm)⟩

/-- A balanced bounded function with at least two fractional points is a proper convex combination
of two
distinct balanced bounded functions with fewer fractional points. -/
theorem exists_split {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0)
    (h2 : 1 < (fracPts f).card) :
    ∃ f₁ f₂ : (ι → Bool) → ℝ, IsBounded f₁ ∧ E f₁ = 0 ∧ fracPts f₁ ⊂ fracPts f ∧
      IsBounded f₂ ∧ E f₂ = 0 ∧ fracPts f₂ ⊂ fracPts f ∧ f₁ ≠ f₂ ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ ∀ z, f z = a * f₁ z + b * f₂ z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
  have hfx := abs_lt.mp (mem_fracPts.mp hx)
  have hfy := abs_lt.mp (mem_fracPts.mp hy)
  set tp := min (1 - f x) (1 + f y) with htp
  set tm := max (-1 - f x) (f y - 1) with htm
  have htp0 : 0 < tp := lt_min (by linarith) (by linarith)
  have htm0 : tm < 0 := max_lt (by linarith) (by linarith)
  have htp1 : tp ≤ 1 - f x := min_le_left _ _
  have htp2 : tp ≤ 1 + f y := min_le_right _ _
  have htm1 : -1 - f x ≤ tm := le_max_left _ _
  have htm2 : f y - 1 ≤ tm := le_max_right _ _
  refine ⟨pert f x y tm, pert f x y tp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isBounded_pert hf hxy (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [E_pert]; exact hbal
  · apply fracPts_pert_ssubset hx hy
    rw [pert_x hxy, pert_y hxy]
    rcases max_choice (-1 - f x) (f y - 1) with h | h
    · left; rw [← htm] at h; rw [h, show f x + (-1 - f x) = -1 by ring]; norm_num
    · right; rw [← htm] at h; rw [h, show f y - (f y - 1) = 1 by ring]; norm_num
  · exact isBounded_pert hf hxy (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [E_pert]; exact hbal
  · apply fracPts_pert_ssubset hx hy
    rw [pert_x hxy, pert_y hxy]
    rcases min_choice (1 - f x) (1 + f y) with h | h
    · left; rw [← htp] at h; rw [h, show f x + (1 - f x) = 1 by ring]; norm_num
    · right; rw [← htp] at h; rw [h, show f y - (1 + f y) = -1 by ring]; norm_num
  · intro heq
    have := congrFun heq x
    rw [pert_x hxy, pert_x hxy] at this
    linarith
  · have hd : 0 < tp - tm := by linarith
    refine ⟨tp / (tp - tm), -tm / (tp - tm), div_pos htp0 hd, div_pos (by linarith) hd, ?_, ?_⟩
    · field_simp
      ring
    · intro z
      have hab : tp / (tp - tm) + -tm / (tp - tm) = 1 := by field_simp; ring
      have hab0 : tp / (tp - tm) * tm + -tm / (tp - tm) * tp = 0 := by field_simp; ring
      simp only [pert]
      linear_combination (-f z) * hab -
        ((if z = x then (1 : ℝ) else 0) - (if z = y then (1 : ℝ) else 0)) * hab0

/-! ### Concavity of `g ↦ E D(T_ρ g)` on bounded functions -/

theorem T_comb (ρ : ℝ) (f₁ f₂ : (ι → Bool) → ℝ) (a b : ℝ) (x : ι → Bool) :
    T ρ (fun y => a * f₁ y + b * f₂ y) x = a * T ρ f₁ x + b * T ρ f₂ x := by
  rw [T_add, T_smul, T_smul]

theorem E_D_comb {ρ : ℝ} (hρ : |ρ| ≤ 1) {f₁ f₂ : (ι → Bool) → ℝ} (h₁ : IsBounded f₁)
    (h₂ : IsBounded f₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) ≤
      E (fun x => Spec.D (T ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  rw [← E_smul, ← E_smul, ← E_add]
  apply E_mono
  intro x
  rw [T_comb]
  have hx1 : T ρ f₁ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_T_le_one hρ h₁ x)
  have hx2 : T ρ f₂ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_T_le_one hρ h₂ x)
  simpa only [smul_eq_mul] using D_strictConcaveOn.concaveOn.2 hx1 hx2 ha hb hab

theorem E_D_comb_strict {ρ : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0) {f₁ f₂ : (ι → Bool) → ℝ}
    (h₁ : IsBounded f₁) (h₂ : IsBounded f₂) (hne : f₁ ≠ f₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) <
      E (fun x => Spec.D (T ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, T ρ f₁ x ≠ T ρ f₂ x := by
    by_contra h
    exact hne (T_injective hρ0 fun x => not_not.mp (not_exists.mp h x))
  have hI : ∀ g : (ι → Bool) → ℝ, IsBounded g → ∀ x, T ρ g x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun g hg x => abs_le.mp (abs_T_le_one hρ hg x)
  rw [← E_smul, ← E_smul, ← E_add]
  refine E_lt_of_le_of_lt (fun x => ?_) x₀ ?_
  · rw [T_comb]
    simpa only [smul_eq_mul] using
      D_strictConcaveOn.concaveOn.2 (hI f₁ h₁ x) (hI f₂ h₂ x) ha.le hb.le hab
  · rw [T_comb]
    simpa only [smul_eq_mul] using D_strictConcaveOn.2 (hI f₁ h₁ x₀) (hI f₂ h₂ x₀) hx₀ ha hb hab

/-! ### Induction on the number of fractional points -/

theorem ineq_aux [Nonempty ι] {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (ι → Bool) → ℝ, IsBoolean g → E g = 0 → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g
      x))) :
    ∀ n : ℕ, ∀ f : (ι → Bool) → ℝ, IsBounded f → E f = 0 → (fracPts f).card ≤ n →
      Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) := by
  intro n
  induction n with
  | zero =>
    intro f hf hbal hn
    exact hBool f (isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp (Nat.le_zero.mp hn)))
      hbal
  | succ n ih =>
    intro f hf hbal hn
    by_cases h1 : (fracPts f).card ≤ 1
    · have h0 : (fracPts f).card = 0 := by
        have := card_fracPts_ne_one hf hbal
        omega
      exact hBool f (isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp h0)) hbal
    · replace h1 : 1 < (fracPts f).card := not_le.mp h1
      obtain ⟨f₁, f₂, hf₁, hb₁, hs₁, hf₂, hb₂, hs₂, -, a, b, ha, hb, hab, hcomb⟩ :=
        exists_split hf hbal h1
      have e₁ := ih f₁ hf₁ hb₁ (by have := Finset.card_lt_card hs₁; omega)
      have e₂ := ih f₂ hf₂ hb₂ (by have := Finset.card_lt_card hs₂; omega)
      have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
      rw [hfeq]
      calc Spec.D |ρ| = a * Spec.D |ρ| + b * Spec.D |ρ| := by rw [← add_mul, hab, one_mul]
        _ ≤ a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) :=
          add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
        _ ≤ _ := E_D_comb hρ hf₁ hf₂ ha.le hb.le hab

end Hull

/-- (C) Lemma `hull`, inequality: a lower bound `D(|ρ|)` for all balanced Boolean inputs extends to
balanced
bounded inputs (nonempty index type, `|ρ| ≤ 1`). -/
theorem hull_ineq [Nonempty ι] {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (ι → Bool) → ℝ, IsBoolean g → E g = 0 → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g
      x)))
    {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0) :
    Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) :=
  Hull.ineq_aux hρ hBool _ f hf hbal le_rfl

/-- (C) Lemma `hull`, strictness: for `ρ ≠ 0`, a non-Boolean balanced bounded input is strictly
above the
bound. -/
theorem hull_strict [Nonempty ι] {ρ : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0)
    (hBool : ∀ g : (ι → Bool) → ℝ, IsBoolean g → E g = 0 → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g
      x)))
    {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0) (hnb : ¬ IsBoolean f) :
    Spec.D |ρ| < E (fun x => Spec.D (T ρ f x)) := by
  have h1 : 1 < (Hull.fracPts f).card := by
    have hne : (Hull.fracPts f).card ≠ 0 := fun h0 =>
      hnb (Hull.isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp h0))
    have := Hull.card_fracPts_ne_one hf hbal
    omega
  obtain ⟨f₁, f₂, hf₁, hb₁, -, hf₂, hb₂, -, hne, a, b, ha, hb, hab, hcomb⟩ :=
    Hull.exists_split hf hbal h1
  have e₁ := hull_ineq hρ hBool hf₁ hb₁
  have e₂ := hull_ineq hρ hBool hf₂ hb₂
  have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
  rw [hfeq]
  calc Spec.D |ρ| = a * Spec.D |ρ| + b * Spec.D |ρ| := by rw [← add_mul, hab, one_mul]
    _ ≤ a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) :=
      add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
    _ < _ := Hull.E_D_comb_strict hρ hρ0 hf₁ hf₂ hne ha hb hab

end QStab

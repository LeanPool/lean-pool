/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Fourier.Hypercontractive
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.IntervalCases

/-!
# Fourier facts and moment bounds for balanced (monotone) Boolean functions
((M) Lemmas 7.3 and 7.4; blueprint A2, A3)

Notation in the contracts: `f` Boolean, balanced (`E f = 0`), `a_i = f̂({i}) = fc f {i}`, `W = W1
f`,
`u = T_ρ f`, `L = radSum (fun i => fc f {i}) = Σ_i a_i x_i`; for monotone `f`, `i0` is a coordinate
with the
largest level-one coefficient `a = a_{i0}`, and `α = 1 - a`.
-/

@[expose] public section

/-!
## Proof infrastructure

Auxiliary lemmas live in the namespace `QStab.FF`: elementary facts about `E`, reflections in one
coordinate (`FF.Inv i g`: `g` does not depend on `x_i`), the sections `secS`/`secD`, the noise
operator
(`FF.T_sgn_mul`, `FF.E_T_sq_le`), Rademacher sums, a Hölder inequality (`FF.E_holder`), and the
explicit forms `FF.Pk_two`, `FF.Pk_three` of the polynomials `Pk`.
-/

namespace QStab

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace FF

/-! ### Elementary facts about `E` -/

theorem E_congr {f g : (ι → Bool) → ℝ} (h : ∀ x, f x = g x) : E f = E g := by
  rw [show f = g from funext h]

theorem E_sub (f g : (ι → Bool) → ℝ) : E (fun x => f x - g x) = E f - E g := by
  unfold E; rw [Finset.sum_sub_distrib, sub_div]

theorem E_neg (f : (ι → Bool) → ℝ) : E (fun x => -f x) = -E f := by
  unfold E; rw [Finset.sum_neg_distrib, neg_div]

theorem E_sum {κ : Type*} (s : Finset κ) (g : κ → (ι → Bool) → ℝ) :
    E (fun x => ∑ k ∈ s, g k x) = ∑ k ∈ s, E (g k) := by
  unfold E; rw [Finset.sum_comm, Finset.sum_div]

theorem E_nonneg {f : (ι → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ E f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

theorem eq_zero_of_E_le_zero {f : (ι → Bool) → ℝ} (h0 : ∀ x, 0 ≤ f x) (h : E f ≤ 0)
    (x : ι → Bool) : f x = 0 := by
  have hs : ∑ y, f y ≤ 0 := by
    unfold E at h
    rwa [div_le_iff₀ (by positivity), zero_mul] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => h0 y)).1
    (le_antisymm hs (Finset.sum_nonneg fun y _ => h0 y)) x (Finset.mem_univ x)

/-- Cauchy–Schwarz for `E`. -/
theorem E_mul_sq_le (g h : (ι → Bool) → ℝ) :
    E (fun x => g x * h x) ^ 2 ≤ E (fun x => g x ^ 2) * E (fun x => h x ^ 2) := by
  unfold E
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

/-! ### Signs, characters and reflections -/

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

omit [Fintype ι] [DecidableEq ι] in
theorem chi_singleton (i : ι) (x : ι → Bool) : chi {i} x = sgn (x i) := by simp [chi]

theorem fc_singleton (f : (ι → Bool) → ℝ) (i : ι) : fc f {i} = E (fun x => f x * sgn (x i)) := by
  unfold fc; simp only [chi_singleton]

/-- The mask of the single coordinate `i`. -/
def maskAt (i : ι) : ι → Bool := fun j => decide (j = i)

omit [Fintype ι] in
theorem reflect_self (i : ι) (x : ι → Bool) : reflectMask (maskAt i) x i = !x i := by
  simp [reflectMask, maskAt]

omit [Fintype ι] in
theorem reflect_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) : reflectMask (maskAt i) x j = x j := by
  simp [reflectMask, maskAt, h]

omit [Fintype ι] in
theorem update_reflect (i : ι) (x : ι → Bool) (b : Bool) :
    Function.update (reflectMask (maskAt i) x) i b = Function.update x i b := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h, reflect_ne h]

/-- Reflection in a mask, as an involutive equivalence. -/
def reflEquiv (m : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun := reflectMask m
  invFun := reflectMask m
  left_inv x := by funext j; simp [reflectMask]
  right_inv x := by funext j; simp [reflectMask]

/-- `g` does not depend on the coordinate `i`. -/
def Inv (i : ι) (g : (ι → Bool) → ℝ) : Prop := ∀ x, g (reflectMask (maskAt i) x) = g x

omit [Fintype ι] in
theorem Inv.mul {i : ι} {g h : (ι → Bool) → ℝ} (hg : Inv i g) (hh : Inv i h) :
    Inv i (fun x => g x * h x) := fun x => by simp only [hg x, hh x]

omit [Fintype ι] in
theorem Inv.add {i : ι} {g h : (ι → Bool) → ℝ} (hg : Inv i g) (hh : Inv i h) :
    Inv i (fun x => g x + h x) := fun x => by simp only [hg x, hh x]

omit [Fintype ι] in
theorem Inv.pow {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) (n : ℕ) :
    Inv i (fun x => g x ^ n) := fun x => by simp only [hg x]

omit [Fintype ι] in
theorem Inv.const_mul {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) (c : ℝ) :
    Inv i (fun x => c * g x) := fun x => by simp only [hg x]

omit [Fintype ι] in
theorem inv_sgn {i j : ι} (h : j ≠ i) : Inv i (fun x => sgn (x j)) := fun x => by
  simp only [reflect_ne h]

/-- The key symmetry fact: `E[x_i g] = 0` if `g` does not depend on `x_i`. -/
theorem E_sgn_mul_eq_zero {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) :
    E (fun x => sgn (x i) * g x) = 0 := by
  have h := E_comp_reflectMask (maskAt i) (fun x => sgn (x i) * g x)
  have hg' : ∀ x, g (reflectMask (maskAt i) x) = g x := hg
  simp only [reflect_self, sgn_not, hg'] at h
  have h2 : E (fun x => -sgn (x i) * g x) = -E (fun x => sgn (x i) * g x) := by
    rw [← E_neg]; exact E_congr fun x => by ring
  linarith

theorem E_sgn (i : ι) : E (fun x : ι → Bool => sgn (x i)) = 0 := by
  have := E_sgn_mul_eq_zero (i := i) (g := fun _ => 1) (fun _ => rfl)
  simpa using this

theorem E_sgn_mul_sgn (i j : ι) :
    E (fun x : ι → Bool => sgn (x j) * sgn (x i)) = if j = i then 1 else 0 := by
  have := E_chi_mul_chi ({j} : Finset ι) {i}
  simpa only [chi_singleton, Finset.singleton_inj] using this

/-! ### Sections -/

omit [Fintype ι] in
theorem decomp (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = secS i f x + sgn (x i) * secD i f x := by
  unfold secS secD
  cases hx : x i
  · have : Function.update x i false = x := by rw [← hx]; exact Function.update_eq_self i x
    rw [this]; simp [sgn]; ring
  · have : Function.update x i true = x := by rw [← hx]; exact Function.update_eq_self i x
    rw [this]; simp [sgn]; ring

omit [Fintype ι] in
theorem inv_secS (i : ι) (f : (ι → Bool) → ℝ) : Inv i (secS i f) := fun x => by
  simp only [secS, update_reflect]

omit [Fintype ι] in
theorem inv_secD (i : ι) (f : (ι → Bool) → ℝ) : Inv i (secD i f) := fun x => by
  simp only [secD, update_reflect]

omit [Fintype ι] in
theorem update_false_le_true (i : ι) (x : ι → Bool) :
    Function.update x i false ≤ Function.update x i true := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

omit [Fintype ι] in
theorem secD_nonneg {f : (ι → Bool) → ℝ} (hmono : Monotone f) (i : ι) (x : ι → Bool) :
    0 ≤ secD i f x := by
  unfold secD
  have := hmono (update_false_le_true i x)
  linarith

omit [Fintype ι] in
theorem secSD_cases {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f) (i : ι)
    (x : ι → Bool) :
    (secD i f x = 0 ∧ (secS i f x = 1 ∨ secS i f x = -1)) ∨
      (secD i f x = 1 ∧ secS i f x = 0) := by
  have hle := hmono (update_false_le_true i x)
  unfold secS secD
  rcases hB (Function.update x i true) with h1 | h1 <;>
    rcases hB (Function.update x i false) with h2 | h2 <;>
    rw [h1, h2] at hle ⊢
  · left; norm_num
  · right; norm_num
  · norm_num at hle
  · left; norm_num

theorem E_secD (f : (ι → Bool) → ℝ) (i : ι) : E (secD i f) = fc f {i} := by
  rw [fc_singleton]
  have : ∀ x, f x * sgn (x i) = sgn (x i) * secS i f x + secD i f x := fun x => by
    linear_combination sgn (x i) * decomp i f x + secD i f x * sgn_sq (x i)
  rw [E_congr this, E_add, E_sgn_mul_eq_zero (inv_secS i f), zero_add]

theorem E_secS (f : (ι → Bool) → ℝ) (i : ι) : E (secS i f) = E f := by
  rw [E_congr (decomp i f), E_add, E_sgn_mul_eq_zero (inv_secD i f), add_zero]

theorem E_secS_mul_sgn (f : (ι → Bool) → ℝ) {i j : ι} (h : j ≠ i) :
    E (fun x => secS i f x * sgn (x j)) = fc f {j} := by
  rw [fc_singleton]
  have : ∀ x, f x * sgn (x j) = secS i f x * sgn (x j) + sgn (x i) * (secD i f x * sgn (x j)) :=
    fun x => by linear_combination sgn (x j) * decomp i f x
  rw [E_congr this, E_add, E_sgn_mul_eq_zero ((inv_secD i f).mul (inv_sgn h)), add_zero]

/-! ### The noise operator -/

theorem T_sum {κ : Type*} (ρ : ℝ) (s : Finset κ) (g : κ → (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => ∑ k ∈ s, g k y) x = ∑ k ∈ s, T ρ (g k) x := by
  unfold T
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem T_sub (ρ : ℝ) (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => f y - g y) x = T ρ f x - T ρ g x := by
  unfold T; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]

theorem T_radSum (ρ : ℝ) (b : ι → ℝ) (x : ι → Bool) : T ρ (radSum b) x = ρ * radSum b x := by
  have h : radSum b = fun y => ∑ i, b i * sgn (y i) := rfl
  rw [h, T_sum]
  simp_rw [T_smul, T_sgn]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem inv_T (ρ : ℝ) {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) : Inv i (T ρ g) := by
  intro x
  rw [← T_comp_reflectMask]
  have hg' : ∀ y, g (reflectMask (maskAt i) y) = g y := hg
  simp only [hg']

theorem kfac_sum (ρ : ℝ) (a b : Bool) : kfac ρ a b + kfac ρ a (!b) = 1 := by
  cases a <;> cases b <;> simp [kfac] <;> ring

theorem kfac_diff (ρ : ℝ) (a b : Bool) : sgn b * (kfac ρ a b - kfac ρ a (!b)) = ρ * sgn a := by
  cases a <;> cases b <;> simp [kfac, sgn] <;> ring

theorem kernel_reflect (ρ : ℝ) (i : ι) (x y : ι → Bool) :
    (∏ j, kfac ρ (x j) (reflectMask (maskAt i) y j)) =
      kfac ρ (x i) (!y i) * ∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j) := by
  rw [Fintype.prod_eq_mul_prod_compl i, reflect_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [reflect_ne (by simpa using hj)]

/-- `T_ρ (x_i g) = ρ x_i T_ρ g` if `g` does not depend on `x_i`. -/
theorem T_sgn_mul (ρ : ℝ) {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) (x : ι → Bool) :
    T ρ (fun y => sgn (y i) * g y) x = ρ * sgn (x i) * T ρ g x := by
  let K : (ι → Bool) → ℝ := fun y => ∏ j, kfac ρ (x j) (y j)
  let r := reflEquiv (maskAt i)
  have hT1 : T ρ (fun y => sgn (y i) * g y) x = ∑ y, K y * (sgn (y i) * g y) := rfl
  have hT2 : T ρ g x = ∑ y, K y * g y := rfl
  rw [hT1, hT2]
  have h1 : ∑ y, K y * (sgn (y i) * g y) = ∑ y, K (r y) * (sgn ((r y) i) * g (r y)) :=
    (Equiv.sum_comp r (fun y => K y * (sgn (y i) * g y))).symm
  have h2 : ∑ y, K y * g y = ∑ y, K (r y) * g (r y) :=
    (Equiv.sum_comp r (fun y => K y * g y)).symm
  have h3 : ∀ y, K y * (sgn (y i) * g y) + K (r y) * (sgn ((r y) i) * g (r y)) =
      ρ * sgn (x i) * (K y * g y + K (r y) * g (r y)) := by
    intro y
    have hr : r y = reflectMask (maskAt i) y := rfl
    rw [hr, hg y, reflect_self, sgn_not]
    have eK : K y = kfac ρ (x i) (y i) * ∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j) :=
      Fintype.prod_eq_mul_prod_compl i _
    have eK' : K (reflectMask (maskAt i) y) =
        kfac ρ (x i) (!y i) * ∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j) := kernel_reflect ρ i x y
    rw [eK, eK']
    linear_combination (∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j)) * g y * kfac_diff ρ (x i) (y i) -
      ρ * sgn (x i) * (∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j)) * g y * kfac_sum ρ (x i) (y i)
  have h4 : 2 * ∑ y, K y * (sgn (y i) * g y) = ρ * sgn (x i) * (2 * ∑ y, K y * g y) := by
    calc 2 * ∑ y, K y * (sgn (y i) * g y)
        = ∑ y, K y * (sgn (y i) * g y) + ∑ y, K (r y) * (sgn ((r y) i) * g (r y)) := by
          rw [← h1]; ring
      _ = ∑ y, (K y * (sgn (y i) * g y) + K (r y) * (sgn ((r y) i) * g (r y))) := by
          rw [Finset.sum_add_distrib]
      _ = ∑ y, ρ * sgn (x i) * (K y * g y + K (r y) * g (r y)) :=
          Finset.sum_congr rfl fun y _ => h3 y
      _ = ρ * sgn (x i) * (∑ y, K y * g y + ∑ y, K (r y) * g (r y)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = ρ * sgn (x i) * (2 * ∑ y, K y * g y) := by rw [← h2]; ring
  linarith

theorem T_mem_Icc {ρ : ℝ} (hρ : |ρ| ≤ 1) {g : (ι → Bool) → ℝ} (h0 : ∀ x, 0 ≤ g x)
    (h1 : ∀ x, g x ≤ 1) (x : ι → Bool) : 0 ≤ T ρ g x ∧ T ρ g x ≤ 1 := by
  have hb : IsBounded (fun y => 2 * g y - 1) := fun y => by
    rw [abs_le]; constructor <;> linarith [h0 y, h1 y]
  have := abs_T_le_one hρ hb x
  have e : T ρ (fun y => 2 * g y - 1) x = 2 * T ρ g x - 1 := by
    rw [T_sub ρ (fun y => 2 * g y) (fun _ => 1), T_smul, T_const]
  rw [e, abs_le] at this
  constructor <;> linarith [this.1, this.2]

/-! ### Parseval -/

theorem E_sq_eq (g : (ι → Bool) → ℝ) : E (fun x => g x ^ 2) = ∑ S, fc g S ^ 2 := by
  rw [E_congr (g := fun x => g x * g x) (fun x => sq (g x)), plancherel]
  exact Finset.sum_congr rfl fun S _ => (sq (fc g S)).symm

theorem E_T_sq (ρ : ℝ) (g : (ι → Bool) → ℝ) :
    E (fun x => T ρ g x ^ 2) = ∑ S, (ρ ^ 2) ^ S.card * fc g S ^ 2 := by
  rw [E_sq_eq]
  exact Finset.sum_congr rfl fun S _ => by rw [fc_T]; ring

theorem E_T_sq_le {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {g : (ι → Bool) → ℝ} (hg : E g = 0) :
    E (fun x => T ρ g x ^ 2) ≤ ρ ^ 2 * E (fun x => g x ^ 2) := by
  rw [E_T_sq, E_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  rcases Nat.eq_zero_or_pos S.card with h | h
  · rw [Finset.card_eq_zero.1 h, fc_empty, hg]; simp
  · exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (sq_nonneg ρ) hρ (by omega)) (sq_nonneg _)

omit [DecidableEq ι] in
theorem sum_card_one (c : Finset ι → ℝ) :
    ∑ S, (if S.card = 1 then c S else 0) = ∑ i, c {i} := by
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun S : Finset ι => S.card = 1) = Finset.univ.powersetCard 1 := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [this, Finset.powersetCard_one, Finset.sum_map]
  rfl

/-! ### Rademacher sums -/

theorem E_radSum_mul_sgn (b : ι → ℝ) (i : ι) : E (fun x => radSum b x * sgn (x i)) = b i := by
  have h : ∀ x, radSum b x * sgn (x i) = ∑ j, b j * (sgn (x j) * sgn (x i)) := fun x => by
    unfold radSum; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [E_congr h, E_sum]
  simp_rw [E_smul, E_sgn_mul_sgn]
  simp

theorem E_mul_radSum (f : (ι → Bool) → ℝ) (b : ι → ℝ) :
    E (fun x => f x * radSum b x) = ∑ i, b i * fc f {i} := by
  have h : ∀ x, f x * radSum b x = ∑ j, b j * (f x * sgn (x j)) := fun x => by
    unfold radSum; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [E_congr h, E_sum]
  simp_rw [E_smul, ← fc_singleton]

theorem E_radSum (b : ι → ℝ) : E (radSum b) = 0 := by
  have h : ∀ x, radSum b x = ∑ j, b j * sgn (x j) := fun x => rfl
  rw [E_congr h, E_sum]
  simp_rw [E_smul, E_sgn]
  simp

omit [DecidableEq ι] in
theorem radSum_not (b : ι → ℝ) (x : ι → Bool) : radSum b (fun i => !x i) = -radSum b x := by
  unfold radSum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [sgn_not]; ring

theorem E_sq_of_isBoolean {f : (ι → Bool) → ℝ} (hB : IsBoolean f) : E (fun x => f x ^ 2) = 1 := by
  rw [E_congr (g := fun _ => 1) (fun x => by rcases hB x with h | h <;> rw [h] <;> norm_num),
    E_const]

end FF

/-- Monotone functions have nonnegative level-one coefficients. -/
theorem fc_singleton_nonneg_of_monotone {f : (ι → Bool) → ℝ} (hmono : Monotone f) (i : ι) :
    0 ≤ fc f {i} := by
  rw [← FF.E_secD]
  exact FF.E_nonneg (FF.secD_nonneg hmono i)

/-- `|f̂(S)| ≤ 1` for bounded `f`. -/
theorem abs_fc_le_one {f : (ι → Bool) → ℝ} (hf : IsBounded f) (S : Finset ι) : |fc f S| ≤ 1 := by
  have hchi : ∀ x, |chi S x| = 1 := fun x => by
    unfold chi; rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => FF.abs_sgn _
  have hb : ∀ x, |f x * chi S x| ≤ 1 := fun x => by
    rw [abs_mul, hchi, mul_one]; exact hf x
  unfold fc
  rw [abs_le]
  constructor
  · calc (-1 : ℝ) = E (fun _ : ι → Bool => (-1 : ℝ)) := (E_const _).symm
      _ ≤ _ := E_mono fun x => (abs_le.1 (hb x)).1
  · calc E _ ≤ E (fun _ : ι → Bool => (1 : ℝ)) := E_mono fun x => (abs_le.1 (hb x)).2
      _ = 1 := E_const 1

/-- `W₁(f) ≤ 1` for Boolean `f`. -/
theorem W1_le_one {f : (ι → Bool) → ℝ} (hf : IsBoolean f) : W1 f ≤ 1 := by
  unfold W1
  rw [← FF.sum_card_one (fun S => fc f S ^ 2), ← sum_fc_sq_of_isBoolean hf]
  apply Finset.sum_le_sum; intro S _
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

namespace FF

/-! ### Arithmetic helpers for (M) Lemma 7.3 -/

theorem le_of_sq_le_mul {V α : ℝ} (hV : 0 ≤ V) (hα : 0 ≤ α) (h : V ^ 2 ≤ α * V) : V ≤ α := by
  rcases eq_or_lt_of_le hV with h0 | hpos
  · rw [← h0]; exact hα
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h) hpos

theorem var_le_sq_sub (m2 m c : ℝ) : m2 - m ^ 2 ≤ m2 - 2 * c * m + c ^ 2 := by
  nlinarith [sq_nonneg (m - c)]

theorem iii_arith {ρ a X1 X2 X3 : ℝ} (h1 : X1 ≤ 9 * ρ ^ 4 * (1 - a) ^ 2)
    (h2 : X2 ≤ ρ ^ 2 * (a - a ^ 2)) (h3 : X3 ≤ ρ ^ 2 * (1 - a)) :
    2 * X1 + 8 * ρ ^ 4 * X2 + 4 * ρ ^ 2 * X3 ≤
      ρ ^ 4 * (1 - a) * (4 + 18 * (1 - a) + 8 * ρ ^ 2) := by
  have hfin : a - a ^ 2 ≤ 1 - a := by nlinarith [sq_nonneg (1 - a)]
  have e2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 8 * ρ ^ 4)
  have e3 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 4 * ρ ^ 2)
  have e4 := mul_le_mul_of_nonneg_left hfin (by positivity : (0:ℝ) ≤ 8 * ρ ^ 6)
  nlinarith [e2, e3, e4]

theorem iii_pt_A {us ud a ρ : ℝ} (hud0 : 0 ≤ ud) (hud1 : ud ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (us ^ 2 + ρ ^ 2 * ud ^ 2 - ρ ^ 2 * a ^ 2) ^ 2 ≤ 2 * us ^ 4 + 8 * ρ ^ 4 * (ud - a) ^ 2 := by
  have e : us ^ 2 + ρ ^ 2 * ud ^ 2 - ρ ^ 2 * a ^ 2 = us ^ 2 + ρ ^ 2 * ((ud - a) * (ud + a)) := by
    ring
  rw [e]
  have hb : ((ud - a) * (ud + a)) ^ 2 ≤ 4 * (ud - a) ^ 2 := by
    rw [mul_pow]
    have : (ud + a) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (ud - a)]
  nlinarith [sq_nonneg (us ^ 2 - ρ ^ 2 * ((ud - a) * (ud + a))),
    mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ ρ ^ 4)]

theorem iii_pt_B {us ud ρ : ℝ} (hud0 : 0 ≤ ud) (hud1 : ud ≤ 1) :
    (2 * ρ * us * ud) ^ 2 ≤ 4 * ρ ^ 2 * us ^ 2 := by
  have : ud ^ 2 ≤ 1 := by nlinarith
  have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * ρ ^ 2 * us ^ 2)
  nlinarith [h]

end FF

/-- (M) Lemma 7.3(i): `W ≤ a² + min{α, √3 α^{3/2}}`, written as two bounds. -/
theorem fourierFacts_i {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (_hbal : E f = 0) (hmono : Monotone
  f)
    {i0 : ι} (_hmax : ∀ j, fc f {j} ≤ fc f {i0}) :
    W1 f ≤ 1 - fc f {i0} + fc f {i0} ^ 2 ∧
      W1 f ≤ fc f {i0} ^ 2 + Real.sqrt (3 * (1 - fc f {i0}) ^ 3) := by
  clear _hmax _hbal
  have hcases := FF.secSD_cases hB hmono i0
  have hEd : E (secD i0 f) = fc f {i0} := FF.E_secD f i0
  set a := fc f {i0} with ha_def
  set s := secS i0 f with hs_def
  set d := secD i0 f with hd_def
  have hs2 : ∀ x, s x ^ 2 = 1 - d x := fun x => by
    rcases hcases x with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  have hd1 : ∀ x, d x ≤ 1 := fun x => by
    rcases hcases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have ha1 : a ≤ 1 := by
    rw [← hEd]
    calc E d ≤ E (fun _ : ι → Bool => (1 : ℝ)) := E_mono hd1
      _ = 1 := E_const 1
  have hα : 0 ≤ 1 - a := by linarith
  have hEs2 : E (fun x => s x ^ 2) = 1 - a := by
    rw [FF.E_congr hs2, FF.E_sub, E_const, hEd]
  set b : ι → ℝ := fun j => if j = i0 then 0 else fc f {j} with hb_def
  set Y := radSum b with hY_def
  set V := powSum b 2 with hV_def
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsY : E (fun x => s x * Y x) = V := by
    rw [FF.E_mul_radSum]
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : j = i0
    · simp [b, hj]
    · rw [FF.fc_singleton, FF.E_secS_mul_sgn f hj]
      simp [b, hj, sq]
  have hY2 : E (fun x => Y x ^ 2) = V := E_radSum_pow_two b
  have hY4 : E (fun x => Y x ^ 4) ≤ 3 * V ^ 2 := by
    rw [E_radSum_pow_four]
    have : 0 ≤ powSum b 4 := Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hW : W1 f = a ^ 2 + V := by
    have hpt : ∀ j, fc f {j} ^ 2 = (if j = i0 then a ^ 2 else 0) + b j ^ 2 := fun j => by
      by_cases hj : j = i0
      · rw [hj]; simp [b, ha_def]
      · simp [b, hj]
    unfold W1
    rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib]
    simp [V, powSum]
  constructor
  · -- `V ≤ α` by Cauchy–Schwarz
    have cs := FF.E_mul_sq_le s Y
    rw [hsY, hEs2, hY2] at cs
    have hVa : V ≤ 1 - a := FF.le_of_sq_le_mul hV0 hα cs
    rw [hW]; linarith
  · have hs3 : ∀ x, s x ^ 2 * (s x * Y x) = s x * Y x := fun x => by
      rcases hcases x with ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> ring
    have hs4 : ∀ x, (s x ^ 2) ^ 2 = s x ^ 2 := fun x => by
      rcases hcases x with ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> ring
    set Z := E (fun x => s x ^ 2 * Y x ^ 2) with hZ_def
    have cs2 := FF.E_mul_sq_le (fun x => s x ^ 2) (fun x => s x * Y x)
    rw [FF.E_congr hs3, hsY, FF.E_congr hs4, hEs2,
      FF.E_congr (fun x => mul_pow (s x) (Y x) 2)] at cs2
    have cs3 := FF.E_mul_sq_le (fun x => s x ^ 2) (fun x => Y x ^ 2)
    rw [FF.E_congr hs4, hEs2, ← hZ_def,
      FF.E_congr (fun x => (pow_mul (Y x) 2 2).symm)] at cs3
    -- `V⁴ ≤ α² Z² ≤ 3 α³ V²`
    have h4 : V ^ 2 * V ^ 2 ≤ (3 * (1 - a) ^ 3) * V ^ 2 := by
      have e1 : (V ^ 2) ^ 2 ≤ ((1 - a) * Z) ^ 2 := pow_le_pow_left₀ (sq_nonneg V) cs2 2
      have e2 : (1 - a) ^ 2 * Z ^ 2 ≤ (1 - a) ^ 2 * ((1 - a) * (3 * V ^ 2)) :=
        mul_le_mul_of_nonneg_left (cs3.trans (mul_le_mul_of_nonneg_left hY4 hα)) (sq_nonneg _)
      calc V ^ 2 * V ^ 2 = (V ^ 2) ^ 2 := by ring
        _ ≤ ((1 - a) * Z) ^ 2 := e1
        _ = (1 - a) ^ 2 * Z ^ 2 := by ring
        _ ≤ (1 - a) ^ 2 * ((1 - a) * (3 * V ^ 2)) := e2
        _ = (3 * (1 - a) ^ 3) * V ^ 2 := by ring
    rw [hW]
    rcases eq_or_lt_of_le hV0 with hV | hV
    · rw [← hV]; simp
    · have : V ^ 2 ≤ 3 * (1 - a) ^ 3 := le_of_mul_le_mul_right h4 (by positivity)
      have := Real.abs_le_sqrt this
      rw [abs_of_nonneg hV0] at this
      linarith

namespace FF

/-! ### The level-`≥ 2` part `f - L` and the FKN-type bound -/

/-- For balanced `f`, `f - L` has no Fourier weight on levels `0` and `1`. -/
theorem fc_sub_radSum_eq_zero {f : (ι → Bool) → ℝ} (hbal : E f = 0) (S : Finset ι)
    (hS : S.card ≤ 1) : fc (fun x => f x - radSum (fun i => fc f {i}) x) S = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h0 | h1
  · rw [Finset.card_eq_zero.1 h0, fc_empty, E_sub, hbal, E_radSum]; simp
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
    rw [fc_singleton, E_congr (fun x => sub_mul (f x) (radSum _ x) (sgn (x i))), E_sub,
      ← fc_singleton, E_radSum_mul_sgn]
    simp

/-- For Boolean `f`, `E (f - L)² = 1 - W`. -/
theorem E_sub_radSum_sq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    E (fun x => (f x - radSum (fun i => fc f {i}) x) ^ 2) = 1 - W1 f := by
  have e : ∀ x, (f x - radSum (fun i => fc f {i}) x) ^ 2 =
      f x ^ 2 + (-2) * (f x * radSum (fun i => fc f {i}) x) +
        radSum (fun i => fc f {i}) x ^ 2 := fun x => by ring
  rw [E_congr e, E_add, E_add, E_smul, E_sq_of_isBoolean hB, E_mul_radSum, E_radSum_pow_two]
  have : ∑ i, fc f {i} * fc f {i} = W1 f := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [this]
  unfold powSum W1
  ring

theorem radSum_reflect (b : ι → ℝ) (i : ι) (x : ι → Bool) :
    radSum b (reflectMask (maskAt i) x) = radSum b x - 2 * b i * sgn (x i) := by
  have h : radSum b (reflectMask (maskAt i) x) - radSum b x = -2 * b i * sgn (x i) := by
    unfold radSum
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [reflect_self, sgn_not]; ring
    · intro j _ hj; rw [reflect_ne hj]; ring
    · intro h; exact absurd (Finset.mem_univ i) h
  linarith

/-- `E[L³ x_i] = 3 b_i σ₂ - 2 b_i³`. -/
theorem E_radSum_cube_mul_sgn (b : ι → ℝ) (i : ι) :
    E (fun x => radSum b x ^ 3 * sgn (x i)) = 3 * b i * powSum b 2 - 2 * b i ^ 3 := by
  set L := radSum b with hL
  set Li : (ι → Bool) → ℝ := fun x => L x - b i * sgn (x i) with hLi
  have hInv : Inv i Li := fun x => by
    simp only [Li, L, radSum_reflect, reflect_self, sgn_not]; ring
  have hLi2 : E (fun x => Li x ^ 2) = powSum b 2 - b i ^ 2 := by
    have e : ∀ x, Li x ^ 2 = L x ^ 2 + (-2 * b i) * (L x * sgn (x i)) + b i ^ 2 := fun x => by
      simp only [Li]; linear_combination b i ^ 2 * sgn_sq (x i)
    rw [E_congr e, E_add, E_add, E_smul, E_const, E_radSum_pow_two, E_radSum_mul_sgn]; ring
  have e : ∀ x, L x ^ 3 * sgn (x i) =
      sgn (x i) * (Li x ^ 3 + 3 * b i ^ 2 * Li x) + (3 * b i * Li x ^ 2 + b i ^ 3) := fun x => by
    have hL' : L x = Li x + b i * sgn (x i) := by simp only [Li]; ring
    rw [hL']
    linear_combination (3 * Li x ^ 2 * b i + 3 * Li x * b i ^ 2 * sgn (x i) +
      b i ^ 3 * (sgn (x i) ^ 2 + 1)) * sgn_sq (x i)
  rw [E_congr e, E_add, E_sgn_mul_eq_zero ((hInv.pow 3).add (hInv.const_mul (3 * b i ^ 2))),
    zero_add, E_add, E_smul, E_const, hLi2]
  ring

/-- Arithmetic of the FKN-type bound: from `V - X ≤ -2Q`, `Q² ≤ 3XV` deduce `X ≥ (c'/2) V`. -/
theorem ii_arith {W a V X Q : ℝ} (hX0 : 0 ≤ X)
    (hVa : 2 * W * (W - a ^ 2) ≤ V) (hVQ : V - X ≤ -2 * Q) (hQ : Q ^ 2 ≤ 3 * X * V) :
    (1435 / 10000 : ℝ) * W * (W - a ^ 2) ≤ X := by
  by_contra hcon
  rw [not_le] at hcon
  have hκ : X < 287 / 4000 * V := by nlinarith
  have hVpos : 0 < V := by nlinarith
  have h1 : 3713 / 4000 * V < V - X := by linarith
  have h2 : (V - X) ^ 2 ≤ 4 * Q ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) hVQ 2
    linarith [show (-2 * Q) ^ 2 = 4 * Q ^ 2 by ring]
  have h3 : (3713 / 4000 * V) ^ 2 < (V - X) ^ 2 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  have h4 : X * V < 287 / 4000 * V * V := mul_lt_mul_of_pos_right hκ hVpos
  nlinarith

end FF

/-- (M) Lemma 7.3(ii) (FKN-type bound) with `c' = 1435/10000 < c_⋆ = 2(7 - 4√3)`:
`c' W (W - a²) ≤ 1 - W`, where `a = max_i |a_i|`. -/
theorem fourierFacts_ii {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {a : ℝ} (ha : ∀ j, |fc f {j}| ≤ a) :
    (1435 / 10000 : ℝ) * W1 f * (W1 f - a ^ 2) ≤ 1 - W1 f := by
  have hW1 : W1 f ≤ 1 := W1_le_one hB
  have hR2 := FF.E_sub_radSum_sq hB
  have hRi : ∀ i, E (fun x => (f x - radSum (fun i => fc f {i}) x) * sgn (x i)) = 0 := fun i => by
    have := FF.fc_sub_radSum_eq_zero hbal {i} (by simp)
    rwa [FF.fc_singleton] at this
  set b : ι → ℝ := fun i => fc f {i} with hb_def
  set L := radSum b with hL_def
  set W := W1 f with hW_def
  have hWb : W = powSum b 2 := rfl
  set R : (ι → Bool) → ℝ := fun x => f x - L x with hR_def
  set σ4 := powSum b 4 with hσ4_def
  set σ6 := powSum b 6 with hσ6_def
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => sq_nonneg _
  -- `m_i = E[L³ x_i]`
  set m : ι → ℝ := fun i => 3 * b i * W - 2 * b i ^ 3 with hm_def
  have hLm : ∀ i, E (fun x => L x ^ 3 * sgn (x i)) = m i := fun i => FF.E_radSum_cube_mul_sgn b i
  set M : (ι → Bool) → ℝ := fun x => L x ^ 3 - radSum m x with hM_def
  -- `E[R L³] = E[R M]`
  have hRm : E (fun x => R x * radSum m x) = 0 := by
    rw [FF.E_mul_radSum]
    exact Finset.sum_eq_zero fun i _ => by rw [FF.fc_singleton, hRi, mul_zero]
  have hRL3 : E (fun x => R x * L x ^ 3) = E (fun x => R x * M x) := by
    have e : ∀ x, R x * L x ^ 3 = R x * M x + R x * radSum m x := fun x => by
      simp only [M]; ring
    rw [FF.E_congr e, E_add, hRm, add_zero]
  -- `E M² = 6W³ - 18Wσ₄ + 12σ₆`
  have hsum_m : powSum m 2 = 9 * W ^ 3 - 12 * W * σ4 + 4 * σ6 := by
    have e : ∀ i, m i ^ 2 = 9 * W ^ 2 * b i ^ 2 + (-12 * W) * b i ^ 4 + 4 * b i ^ 6 :=
      fun i => by simp only [m]; ring
    unfold powSum
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hσ4_def, hσ6_def, hWb]
    unfold powSum
    ring
  have hL3m : E (fun x => L x ^ 3 * radSum m x) = powSum m 2 := by
    rw [FF.E_mul_radSum]
    unfold powSum
    exact Finset.sum_congr rfl fun i _ => by rw [FF.fc_singleton, hLm, sq]
  have hM2 : E (fun x => M x ^ 2) = 6 * W ^ 3 - 18 * W * σ4 + 12 * σ6 := by
    have e : ∀ x, M x ^ 2 = L x ^ 6 + (-2) * (L x ^ 3 * radSum m x) + radSum m x ^ 2 :=
      fun x => by simp only [M]; ring
    rw [FF.E_congr e, E_add, E_add, E_smul, E_radSum_pow_six, E_radSum_pow_two, hL3m, hsum_m,
      ← hWb]
    ring
  -- power-sum inequalities
  have hb2W : ∀ i, b i ^ 2 ≤ W := fun i =>
    Finset.single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hσ6 : σ6 ≤ W * σ4 := by
    rw [hσ6_def, hσ4_def]; unfold powSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      calc b i ^ 6 = b i ^ 2 * b i ^ 4 := by ring
        _ ≤ W * b i ^ 4 := mul_le_mul_of_nonneg_right (hb2W i) (by positivity)
  have hσ4a : σ4 ≤ a ^ 2 * W := by
    rw [hσ4_def, hWb]; unfold powSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have : b i ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
      calc b i ^ 4 = b i ^ 2 * b i ^ 2 := by ring
        _ ≤ a ^ 2 * b i ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hσ4W : σ4 ≤ W ^ 2 := by
    rw [hσ4_def, sq, hWb]; unfold powSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      calc b i ^ 4 = b i ^ 2 * b i ^ 2 := by ring
        _ ≤ (∑ j, b j ^ 2) * b i ^ 2 := mul_le_mul_of_nonneg_right (hb2W i) (sq_nonneg _)
  -- the identity `W = E L⁴ + 2 E[R L³] + E[R² L²]`
  have hid : W = (3 * W ^ 2 - 2 * σ4) + 2 * E (fun x => R x * L x ^ 3) +
      E (fun x => R x ^ 2 * L x ^ 2) := by
    have e : ∀ x, L x ^ 2 = L x ^ 4 + 2 * (R x * L x ^ 3) + R x ^ 2 * L x ^ 2 := fun x => by
      simp only [R]
      have hf2 : f x ^ 2 = 1 := by rcases hB x with h | h <;> rw [h] <;> norm_num
      linear_combination (-(L x ^ 2)) * hf2
    have h := FF.E_congr e
    rw [E_radSum_pow_two, E_add, E_add, E_smul, E_radSum_pow_four] at h
    rw [hWb]; linarith
  have hRRLL : 0 ≤ E (fun x => R x ^ 2 * L x ^ 2) := FF.E_nonneg fun x => by positivity
  set Q := E (fun x => R x * L x ^ 3) with hQ_def
  have hCS : Q ^ 2 ≤ (1 - W) * (6 * W ^ 3 - 18 * W * σ4 + 12 * σ6) := by
    have := FF.E_mul_sq_le R M
    rw [← hRL3, hR2, hM2] at this
    exact this
  -- assemble
  have hX0 : 0 ≤ 1 - W := by linarith
  have hV0 : 0 ≤ 2 * (W ^ 2 - σ4) := by linarith
  have hVa : 2 * W * (W - a ^ 2) ≤ 2 * (W ^ 2 - σ4) := by nlinarith
  have hVQ : 2 * (W ^ 2 - σ4) - (1 - W) ≤ -2 * Q := by nlinarith [sq_nonneg (1 - W)]
  have hM2le : 6 * W ^ 3 - 18 * W * σ4 + 12 * σ6 ≤ 3 * (2 * (W ^ 2 - σ4)) := by
    nlinarith [mul_nonneg hV0 hX0]
  have hQ : Q ^ 2 ≤ 3 * (1 - W) * (2 * (W ^ 2 - σ4)) := by
    calc Q ^ 2 ≤ (1 - W) * (6 * W ^ 3 - 18 * W * σ4 + 12 * σ6) := hCS
      _ ≤ (1 - W) * (3 * (2 * (W ^ 2 - σ4))) := mul_le_mul_of_nonneg_left hM2le hX0
      _ = 3 * (1 - W) * (2 * (W ^ 2 - σ4)) := by ring
  exact FF.ii_arith hX0 hVa hVQ hQ

/-- (M) Lemma 7.3(iii): for `0 ≤ ρ ≤ 1/√3`, `Var(u²) ≤ ρ⁴ α (4 + 18α + 8ρ²)`. -/
theorem fourierFacts_iii {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) (hmono : Monotone
  f)
    {i0 : ι} (_hmax : ∀ j, fc f {j} ≤ fc f {i0}) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : 3 * ρ ^ 2 ≤ 1) :
    Var (fun x => T ρ f x ^ 2) ≤
      ρ ^ 4 * (1 - fc f {i0}) * (4 + 18 * (1 - fc f {i0}) + 8 * ρ ^ 2) := by
  clear _hmax
  have hcases := FF.secSD_cases hB hmono i0
  have hEd : E (secD i0 f) = fc f {i0} := FF.E_secD f i0
  have hEs : E (secS i0 f) = 0 := by rw [FF.E_secS, hbal]
  have ha0 : 0 ≤ fc f {i0} := fc_singleton_nonneg_of_monotone hmono i0
  have hdec : ∀ x, T ρ f x = T ρ (secS i0 f) x + ρ * sgn (x i0) * T ρ (secD i0 f) x := fun x => by
    calc T ρ f x = T ρ (fun y => secS i0 f y + sgn (y i0) * secD i0 f y) x := by
          congr 1; funext y; exact FF.decomp i0 f y
      _ = T ρ (secS i0 f) x + T ρ (fun y => sgn (y i0) * secD i0 f y) x := T_add ρ _ _ x
      _ = _ := by rw [FF.T_sgn_mul ρ (FF.inv_secD i0 f)]
  have hIs : FF.Inv i0 (T ρ (secS i0 f)) := FF.inv_T ρ (FF.inv_secS i0 f)
  have hId : FF.Inv i0 (T ρ (secD i0 f)) := FF.inv_T ρ (FF.inv_secD i0 f)
  set a := fc f {i0} with ha_def
  set s := secS i0 f with hs_def
  set d := secD i0 f with hd_def
  set Us := T ρ s with hUs_def
  set Ud := T ρ d with hUd_def
  have hρ' : |ρ| ≤ 1 := by rw [abs_of_nonneg hρ0]; nlinarith
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have hs2 : ∀ x, s x ^ 2 = 1 - d x := fun x => by
    rcases hcases x with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  have hd2 : ∀ x, d x ^ 2 = d x := fun x => by
    rcases hcases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have hd0 : ∀ x, 0 ≤ d x := fun x => by
    rcases hcases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have hd1 : ∀ x, d x ≤ 1 := fun x => by
    rcases hcases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have ha1 : a ≤ 1 := by
    rw [← hEd]
    calc E d ≤ E (fun _ : ι → Bool => (1 : ℝ)) := E_mono hd1
      _ = 1 := E_const 1
  have hEs2 : E (fun x => s x ^ 2) = 1 - a := by
    rw [FF.E_congr hs2, FF.E_sub, E_const, hEd]
  have hUd01 : ∀ x, 0 ≤ Ud x ∧ Ud x ≤ 1 := FF.T_mem_Icc hρ' hd0 hd1
  -- moments of `Us`
  have hUs4 : E (fun x => Us x ^ 4) ≤ 9 * ρ ^ 4 * (1 - a) ^ 2 := by
    have h := hypercontractive_four_level hρ1 1 s (fun S hS => by
      rw [Finset.card_eq_zero.1 (show S.card = 0 by omega), fc_empty, hEs])
    rw [hEs2] at h
    calc E (fun x => Us x ^ 4) ≤ (3 * ρ ^ 2) ^ (2 * 1) * (1 - a) ^ 2 := h
      _ = 9 * ρ ^ 4 * (1 - a) ^ 2 := by ring
  have hUs2 : E (fun x => Us x ^ 2) ≤ ρ ^ 2 * (1 - a) := by
    have := FF.E_T_sq_le hρ2 hEs
    rwa [hEs2] at this
  -- variance of `Ud`
  have hUd2 : E (fun x => (Ud x - a) ^ 2) ≤ ρ ^ 2 * (a - a ^ 2) := by
    have hsub : ∀ x, Ud x - a = T ρ (fun y => d y - a) x := fun x => by
      rw [FF.T_sub, T_const]
    have hE0 : E (fun y => d y - a) = 0 := by rw [FF.E_sub, E_const, hEd]; ring
    have h := FF.E_T_sq_le hρ2 hE0
    have hvar : E (fun y => (d y - a) ^ 2) = a - a ^ 2 := by
      have : ∀ y, (d y - a) ^ 2 = (1 - 2 * a) * d y + a ^ 2 := fun y => by
        linear_combination hd2 y
      rw [FF.E_congr this, E_add, E_smul, E_const, hEd]; ring
    rw [hvar] at h
    rw [FF.E_congr (fun x => by rw [hsub x])]
    exact h
  -- decomposition of `u²`
  set A : (ι → Bool) → ℝ := fun x => Us x ^ 2 + ρ ^ 2 * Ud x ^ 2 with hA_def
  set B : (ι → Bool) → ℝ := fun x => 2 * ρ * Us x * Ud x with hB_def
  have hIA : FF.Inv i0 A := fun x => by simp only [A, hIs x, hId x]
  have hIB : FF.Inv i0 B := fun x => by simp only [B, hIs x, hId x]
  have hu2 : ∀ x, T ρ f x ^ 2 = A x + sgn (x i0) * B x := fun x => by
    rw [hdec x]; simp only [A, B]
    linear_combination ρ ^ 2 * Ud x ^ 2 * FF.sgn_sq (x i0)
  have hu4 : ∀ x, (T ρ f x ^ 2) ^ 2 = (A x ^ 2 + B x ^ 2) + sgn (x i0) * (2 * (A x * B x)) :=
    fun x => by rw [hu2 x]; linear_combination B x ^ 2 * FF.sgn_sq (x i0)
  have hEu2 : E (fun x => T ρ f x ^ 2) = E A := by
    rw [FF.E_congr hu2, E_add, FF.E_sgn_mul_eq_zero hIB, add_zero]
  have hEu4 : E (fun x => (T ρ f x ^ 2) ^ 2) = E (fun x => A x ^ 2) + E (fun x => B x ^ 2) := by
    rw [FF.E_congr hu4, E_add, FF.E_sgn_mul_eq_zero ((hIA.mul hIB).const_mul 2), add_zero, E_add]
  unfold Var
  rw [hEu4, hEu2]
  -- `Var A ≤ E (A - ρ²a²)²`
  set c := ρ ^ 2 * a ^ 2 with hc_def
  have hvarA : E (fun x => A x ^ 2) - E A ^ 2 ≤ E (fun x => (A x - c) ^ 2) := by
    have : E (fun x => (A x - c) ^ 2) = E (fun x => A x ^ 2) - 2 * c * E A + c ^ 2 := by
      have e : ∀ x, (A x - c) ^ 2 = A x ^ 2 + (-2 * c) * A x + c ^ 2 := fun x => by ring
      rw [FF.E_congr e, E_add, E_add, E_smul, E_const]; ring
    rw [this]; exact FF.var_le_sq_sub _ _ _
  have hEAc : E (fun x => (A x - c) ^ 2) ≤ 2 * E (fun x => Us x ^ 4) +
      8 * ρ ^ 4 * E (fun x => (Ud x - a) ^ 2) := by
    rw [← E_smul, ← E_smul, ← E_add]
    exact E_mono fun x => FF.iii_pt_A (hUd01 x).1 (hUd01 x).2 ha0 ha1
  have hEB : E (fun x => B x ^ 2) ≤ 4 * ρ ^ 2 * E (fun x => Us x ^ 2) := by
    rw [← E_smul]
    exact E_mono fun x => FF.iii_pt_B (hUd01 x).1 (hUd01 x).2
  have := FF.iii_arith hUs4 hUd2 hUs2
  linarith

/-- (M) Lemma 7.3(iv): `E u² ≤ ρ² W + ρ⁴ (1 - W)` for `|ρ| ≤ 1`. -/
theorem fourierFacts_iv {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) :
    E (fun x => T ρ f x ^ 2) ≤ ρ ^ 2 * W1 f + ρ ^ 4 * (1 - W1 f) := by
  have hρ2 : ρ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg ρ) hρ
  have hsum := sum_fc_sq_of_isBoolean hB
  have hW : W1 f = ∑ S, (if S.card = 1 then fc f S ^ 2 else 0) := by
    unfold W1; rw [FF.sum_card_one (fun S => fc f S ^ 2)]
  rw [FF.E_T_sq]
  have key : ∀ S : Finset ι, (ρ ^ 2) ^ S.card * fc f S ^ 2 ≤
      ρ ^ 4 * fc f S ^ 2 + (ρ ^ 2 - ρ ^ 4) * (if S.card = 1 then fc f S ^ 2 else 0) := by
    intro S
    rcases Nat.lt_or_ge S.card 2 with h | h
    · interval_cases hc : S.card
      · rw [Finset.card_eq_zero.1 hc, fc_empty, hbal]; simp
      · simp only [pow_one, ite_true]; ring_nf; exact le_rfl
    · have : S.card ≠ 1 := by omega
      rw [ite_eq_right this, mul_zero, add_zero]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ 2 := pow_le_pow_of_le_one (sq_nonneg _) hρ2 h
        _ = ρ ^ 4 := by ring
  calc ∑ S, (ρ ^ 2) ^ S.card * fc f S ^ 2
      ≤ ∑ S, (ρ ^ 4 * fc f S ^ 2 + (ρ ^ 2 - ρ ^ 4) * (if S.card = 1 then fc f S ^ 2 else 0)) :=
        Finset.sum_le_sum fun S _ => key S
    _ = ρ ^ 4 * ∑ S, fc f S ^ 2 +
          (ρ ^ 2 - ρ ^ 4) * ∑ S, (if S.card = 1 then fc f S ^ 2 else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = ρ ^ 2 * W1 f + ρ ^ 4 * (1 - W1 f) := by rw [hsum, ← hW]; ring

/-- (M) Lemma 7.4, first part: `E L⁴ ≤ E₂(a, W)` and `E L⁶ ≤ E₃(a, W)` for `a = max_i |a_i|`
(attained). -/
theorem moments_L {f : (ι → Bool) → ℝ} (_hB : IsBoolean f) {a : ℝ} (ha : ∀ j, |fc f {j}| ≤ a)
    (hatt : ∃ i, |fc f {i}| = a) :
    E (fun x => radSum (fun i => fc f {i}) x ^ 4) ≤ E2 a (W1 f) ∧
      E (fun x => radSum (fun i => fc f {i}) x ^ 6) ≤ E3 a (W1 f) := by
  clear _hB
  obtain ⟨i0, hi0⟩ := hatt
  set b : ι → ℝ := fun i => fc f {i} with hb
  have hW : W1 f = powSum b 2 := rfl
  have hb2 : ∀ j, b j ^ 2 ≤ a ^ 2 := fun j => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
  have hai : b i0 ^ 2 = a ^ 2 := by rw [← sq_abs]; exact congrArg (· ^ 2) hi0
  have hs4 : a ^ 4 ≤ powSum b 4 := by
    unfold powSum
    have : a ^ 4 = b i0 ^ 4 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, hai]
    rw [this]
    exact Finset.single_le_sum (f := fun j => b j ^ 4) (fun j _ => by positivity)
      (Finset.mem_univ i0)
  have hs6 : powSum b 6 ≤ a ^ 2 * powSum b 4 := by
    unfold powSum; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    calc b j ^ 6 = b j ^ 2 * b j ^ 4 := by ring
      _ ≤ a ^ 2 * b j ^ 4 := mul_le_mul_of_nonneg_right (hb2 j) (by positivity)
  have hW2 : a ^ 2 ≤ powSum b 2 := by
    unfold powSum; rw [← hai]
    exact Finset.single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i0)
  constructor
  · rw [E_radSum_pow_four, E2, hW]
    linarith
  · rw [E_radSum_pow_six, E3, hW]
    have h1 : 0 ≤ 30 * powSum b 2 - 16 * a ^ 2 := by nlinarith [sq_nonneg a]
    nlinarith [mul_nonneg (sub_nonneg.2 hs4) h1]

namespace FF

/-! ### Tools for (M) Lemma 7.4 -/

omit [Fintype ι] [DecidableEq ι] in
theorem chi_not (S : Finset ι) (x : ι → Bool) :
    chi S (fun i => !x i) = (-1) ^ S.card * chi S x := by
  unfold chi
  simp_rw [sgn_not]
  rw [Finset.prod_neg]

/-- Odd functions have no Fourier weight on even levels. -/
theorem fc_eq_zero_of_odd {h : (ι → Bool) → ℝ} (hodd : ∀ x, h (fun i => !x i) = -h x)
    {S : Finset ι} (hS : Even S.card) : fc h S = 0 := by
  unfold fc
  have e := E_comp_not (fun x => h x * chi S x)
  simp only [hodd, chi_not, hS.neg_one_pow, one_mul] at e
  have : E (fun x => -h x * chi S x) = -E (fun x => h x * chi S x) := by
    rw [← E_neg]; exact E_congr fun x => by ring
  linarith

/-- The `j = 1` term: if `g` has no weight on levels `≤ 1` and `h` none on levels `0, 2`, then
`E[h T_ρ g]² ≤ ρ⁶ E h² E g²` (only levels `≥ 3` contribute). -/
theorem E_mul_T_sq_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {g h : (ι → Bool) → ℝ}
    (hg : ∀ S : Finset ι, S.card ≤ 1 → fc g S = 0)
    (hh : ∀ S : Finset ι, S.card = 0 ∨ S.card = 2 → fc h S = 0) :
    E (fun x => h x * T ρ g x) ^ 2 ≤ ρ ^ 6 * (E (fun x => h x ^ 2) * E (fun x => g x ^ 2)) := by
  rw [plancherel, E_sq_eq, E_sq_eq]
  have hpt : ∀ S : Finset ι, |fc h S * fc (T ρ g) S| ≤ ρ ^ 3 * (|fc h S| * |fc g S|) := by
    intro S
    rw [fc_T, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ0 _)]
    rcases Nat.lt_or_ge S.card 3 with h3 | h3
    · interval_cases hc : S.card
      · rw [hg S (by omega)]; simp
      · rw [hg S (by omega)]; simp
      · rw [hh S (Or.inr hc)]; simp
    · have : ρ ^ S.card ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ0 hρ1 h3
      have h0 : 0 ≤ |fc h S| * |fc g S| := by positivity
      nlinarith
  have h1 : |∑ S, fc h S * fc (T ρ g) S| ≤ ρ ^ 3 * ∑ S, |fc h S| * |fc g S| := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => hpt S)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun S => |fc h S|) (fun S => |fc g S|)
  simp only [sq_abs] at h2
  calc (∑ S, fc h S * fc (T ρ g) S) ^ 2 = |∑ S, fc h S * fc (T ρ g) S| ^ 2 := (sq_abs _).symm
    _ ≤ (ρ ^ 3 * ∑ S, |fc h S| * |fc g S|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = ρ ^ 6 * (∑ S, |fc h S| * |fc g S|) ^ 2 := by ring
    _ ≤ ρ ^ 6 * ((∑ S, fc h S ^ 2) * ∑ S, fc g S ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Weighted AM–GM with natural weights: `(p+q) x^p y^q ≤ p x^{p+q} + q y^{p+q}`. -/
theorem young_nat {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p q : ℕ) (hn : 0 < p + q) :
    ((p + q : ℕ) : ℝ) * (x ^ p * y ^ q) ≤ p * x ^ (p + q) + q * y ^ (p + q) := by
  have hn' : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast hn
  have hw : (p : ℝ) / ((p + q : ℕ) : ℝ) + (q : ℝ) / ((p + q : ℕ) : ℝ) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hn'.ne']; push_cast; ring
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (p : ℝ) / ((p + q : ℕ) : ℝ))
    (w₂ := (q : ℝ) / ((p + q : ℕ) : ℝ)) (p₁ := x ^ (p + q)) (p₂ := y ^ (p + q))
    (by positivity) (by positivity) (by positivity) (by positivity) hw
  have e1 : (x ^ (p + q)) ^ ((p : ℝ) / ((p + q : ℕ) : ℝ)) = x ^ p := by
    rw [← Real.rpow_natCast x (p + q), ← Real.rpow_mul hx,
      show ((p + q : ℕ) : ℝ) * ((p : ℝ) / ((p + q : ℕ) : ℝ)) = p by field_simp, Real.rpow_natCast]
  have e2 : (y ^ (p + q)) ^ ((q : ℝ) / ((p + q : ℕ) : ℝ)) = y ^ q := by
    rw [← Real.rpow_natCast y (p + q), ← Real.rpow_mul hy,
      show ((p + q : ℕ) : ℝ) * ((q : ℝ) / ((p + q : ℕ) : ℝ)) = q by field_simp, Real.rpow_natCast]
  rw [e1, e2] at h
  calc ((p + q : ℕ) : ℝ) * (x ^ p * y ^ q)
      ≤ ((p + q : ℕ) : ℝ) * ((p : ℝ) / ((p + q : ℕ) : ℝ) * x ^ (p + q) +
          (q : ℝ) / ((p + q : ℕ) : ℝ) * y ^ (p + q)) := mul_le_mul_of_nonneg_left h hn'.le
    _ = p * x ^ (p + q) + q * y ^ (p + q) := by field_simp

/-- Hölder's inequality for `E` in the form needed by (M) Lemma 7.4. -/
theorem E_holder {X Y : (ι → Bool) → ℝ} {p q : ℕ} (hn : 0 < p + q) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hX : E (fun x => |X x| ^ (p + q)) ≤ A ^ (p + q))
    (hY : E (fun x => |Y x| ^ (p + q)) ≤ B ^ (p + q)) :
    E (fun x => |X x| ^ p * |Y x| ^ q) ≤ A ^ p * B ^ q := by
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have h0 : E (fun x => |X x| ^ (p + q)) ≤ 0 := by
      rw [← hA0, zero_pow hn.ne'] at hX; exact hX
    have hX0 : ∀ x, X x = 0 := fun x => by
      have := eq_zero_of_E_le_zero (fun x => by positivity) h0 x
      exact abs_eq_zero.1 ((pow_eq_zero_iff hn.ne').1 this)
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simpa using hY
    · have e : ∀ x, |X x| ^ p * |Y x| ^ q = 0 := fun x => by rw [hX0 x]; simp [hp.ne']
      rw [E_congr e, E_const, ← hA0, zero_pow hp.ne', zero_mul]
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have h0 : E (fun x => |Y x| ^ (p + q)) ≤ 0 := by
      rw [← hB0, zero_pow hn.ne'] at hY; exact hY
    have hY0 : ∀ x, Y x = 0 := fun x => by
      have := eq_zero_of_E_le_zero (fun x => by positivity) h0 x
      exact abs_eq_zero.1 ((pow_eq_zero_iff hn.ne').1 this)
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simpa using hX
    · have e : ∀ x, |X x| ^ p * |Y x| ^ q = 0 := fun x => by rw [hY0 x]; simp [hq.ne']
      rw [E_congr e, E_const, ← hB0, zero_pow hq.ne', mul_zero]
  have hpt : ∀ x, ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) * (|X x| ^ p * |Y x| ^ q) ≤
      (p * B ^ (p + q)) * |X x| ^ (p + q) + (q * A ^ (p + q)) * |Y x| ^ (p + q) := fun x => by
    have := young_nat (mul_nonneg (abs_nonneg (X x)) hB) (mul_nonneg (abs_nonneg (Y x)) hA)
      p q hn
    calc ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) * (|X x| ^ p * |Y x| ^ q)
        = ((p + q : ℕ) : ℝ) * ((|X x| * B) ^ p * (|Y x| * A) ^ q) := by ring
      _ ≤ p * (|X x| * B) ^ (p + q) + q * (|Y x| * A) ^ (p + q) := this
      _ = (p * B ^ (p + q)) * |X x| ^ (p + q) + (q * A ^ (p + q)) * |Y x| ^ (p + q) := by ring
  have hE := E_mono hpt
  rw [E_smul, E_add, E_smul, E_smul] at hE
  have h2 : (p * B ^ (p + q)) * E (fun x => |X x| ^ (p + q)) +
      (q * A ^ (p + q)) * E (fun x => |Y x| ^ (p + q)) ≤
      ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) * (A ^ p * B ^ q) := by
    calc _ ≤ (p * B ^ (p + q)) * A ^ (p + q) + (q * A ^ (p + q)) * B ^ (p + q) :=
          add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
            (mul_le_mul_of_nonneg_left hY (by positivity))
      _ = _ := by push_cast; ring
  have hpos : 0 < ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) := by
    have : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast hn
    positivity
  exact le_of_mul_le_mul_left (hE.trans h2) hpos

/-- Hölder with even total exponent `n = p + q`. -/
theorem E_mul_pow_le {X Y : (ι → Bool) → ℝ} {p q n : ℕ} (hpq : p + q = n) (hn : Even n)
    (hn0 : 0 < n) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : E (fun x => X x ^ n) ≤ A ^ n) (hY : E (fun x => Y x ^ n) ≤ B ^ n) :
    E (fun x => X x ^ p * Y x ^ q) ≤ A ^ p * B ^ q := by
  subst hpq
  have hX' : E (fun x => |X x| ^ (p + q)) ≤ A ^ (p + q) := by
    simpa only [hn.pow_abs] using hX
  have hY' : E (fun x => |Y x| ^ (p + q)) ≤ B ^ (p + q) := by
    simpa only [hn.pow_abs] using hY
  calc E (fun x => X x ^ p * Y x ^ q) ≤ E (fun x => |X x| ^ p * |Y x| ^ q) := E_mono fun x => by
        rw [← abs_pow, ← abs_pow, ← abs_mul]; exact le_abs_self _
    _ ≤ A ^ p * B ^ q := E_holder hn0 hA hB hX' hY'

/-- The `j = 1` term of (M) Lemma 7.4 for `L^{2k+1}` against `R = T_ρ (f - L)`. -/
theorem E_Lpow_mul_R_le {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) {D : ℝ}
    (hD : E (fun x => radSum (fun i => fc f {i}) x ^ (2 * (2 * k + 1))) ≤ D) :
    E (fun x => radSum (fun i => fc f {i}) x ^ (2 * k + 1) *
        T ρ (fun y => f y - radSum (fun i => fc f {i}) y) x) ≤
      ρ ^ 3 * Real.sqrt (D * (1 - W1 f)) := by
  set L := radSum (fun i => fc f {i}) with hL
  have hpar : ∀ S : Finset ι, S.card = 0 ∨ S.card = 2 →
      fc (fun x => L x ^ (2 * k + 1)) S = 0 := by
    intro S hS
    apply fc_eq_zero_of_odd
    · intro x; simp only [L, radSum_not]; exact Odd.neg_pow ⟨k, rfl⟩ _
    · rcases hS with h | h <;> rw [h]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h := E_mul_T_sq_le hρ0 hρ1 (fc_sub_radSum_eq_zero hbal) hpar
  rw [E_sub_radSum_sq hB] at h
  have hW1 : 0 ≤ 1 - W1 f := sub_nonneg.2 (W1_le_one hB)
  have e : E (fun x => (L x ^ (2 * k + 1)) ^ 2) = E (fun x => L x ^ (2 * (2 * k + 1))) :=
    E_congr fun x => by rw [← pow_mul, mul_comm]
  rw [e] at h
  have h' : E (fun x => L x ^ (2 * k + 1) * T ρ (fun y => f y - L y) x) ^ 2 ≤
      (ρ ^ 3) ^ 2 * (D * (1 - W1 f)) := by
    calc _ ≤ ρ ^ 6 * (E (fun x => L x ^ (2 * (2 * k + 1))) * (1 - W1 f)) := h
      _ ≤ ρ ^ 6 * (D * (1 - W1 f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD hW1) (by positivity)
      _ = _ := by ring
  calc _ ≤ |E (fun x => L x ^ (2 * k + 1) * T ρ (fun y => f y - L y) x)| := le_abs_self _
    _ ≤ Real.sqrt ((ρ ^ 3) ^ 2 * (D * (1 - W1 f))) := Real.abs_le_sqrt h'
    _ = ρ ^ 3 * Real.sqrt (D * (1 - W1 f)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem Pk_two (Ek ρ W : ℝ) : Pk 2 Ek ρ W =
    Ek + 4 * ρ ^ 2 * Real.sqrt (15 * W ^ 3 * (1 - W)) +
      (6 * (Ek ^ ((1 : ℝ) / 4)) ^ 2 * (3 * ρ * Real.sqrt (1 - W)) ^ 2 +
        4 * (Ek ^ ((1 : ℝ) / 4)) ^ 1 * (3 * ρ * Real.sqrt (1 - W)) ^ 3 +
        (3 * ρ * Real.sqrt (1 - W)) ^ 4) := by
  unfold Pk dfac
  rw [show Finset.Icc 2 (2 * 2) = {2, 3, 4} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [Nat.choose]
  ring

theorem Pk_three (Ek ρ W : ℝ) : Pk 3 Ek ρ W =
    Ek + 6 * ρ ^ 2 * Real.sqrt (945 * W ^ 5 * (1 - W)) +
      (15 * (Ek ^ ((1 : ℝ) / 6)) ^ 4 * (5 * ρ * Real.sqrt (1 - W)) ^ 2 +
        20 * (Ek ^ ((1 : ℝ) / 6)) ^ 3 * (5 * ρ * Real.sqrt (1 - W)) ^ 3 +
        15 * (Ek ^ ((1 : ℝ) / 6)) ^ 2 * (5 * ρ * Real.sqrt (1 - W)) ^ 4 +
        6 * (Ek ^ ((1 : ℝ) / 6)) ^ 1 * (5 * ρ * Real.sqrt (1 - W)) ^ 5 +
        (5 * ρ * Real.sqrt (1 - W)) ^ 6) := by
  unfold Pk dfac
  rw [show Finset.Icc 2 (2 * 3) = {2, 3, 4, 5, 6} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num [Nat.choose]
  ring

end FF

/-- (M) Lemma 7.4, `k = 2`: for `0 ≤ ρ`, `3ρ² ≤ 1`, `E u⁴ ≤ ρ⁴ P₂`. -/
theorem moments_u_four {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {a : ℝ}
    (ha : ∀ j, |fc f {j}| ≤ a) (hatt : ∃ i, |fc f {i}| = a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : 3 * ρ ^ 2
      ≤ 1) :
    E (fun x => T ρ f x ^ 4) ≤ ρ ^ 4 * Pk 2 (E2 a (W1 f)) ρ (W1 f) := by
  have hL4 := (moments_L hB ha hatt).1
  have hW1 : W1 f ≤ 1 := W1_le_one hB
  have hg2 := FF.E_sub_radSum_sq hB
  have hρ1' : ρ ≤ 1 := by nlinarith
  have hD : E (fun x => radSum (fun i => fc f {i}) x ^ (2 * (2 * 1 + 1))) ≤ 15 * W1 f ^ 3 := by
    have := E_radSum_pow_le (fun i => fc f {i}) 3
    have h15 : ((2 * 3 - 1).doubleFactorial : ℝ) = 15 := by
      rw [show Nat.doubleFactorial (2 * 3 - 1) = 15 from by decide]; norm_num
    rw [h15] at this
    exact this
  have hj1 := FF.E_Lpow_mul_R_le hB hbal hρ0 hρ1' 1 hD
  set b : ι → ℝ := fun i => fc f {i} with hb_def
  set L := radSum b with hL_def
  set W := W1 f with hW_def
  set g : (ι → Bool) → ℝ := fun y => f y - L y with hg_def
  set R := T ρ g with hR_def
  have hu : ∀ x, T ρ f x = ρ * L x + R x := fun x => by
    calc T ρ f x = T ρ (fun y => L y + g y) x := by congr 1; funext y; simp only [g]; ring
      _ = T ρ L x + T ρ g x := T_add ρ _ _ x
      _ = ρ * L x + R x := by rw [FF.T_radSum]
  -- moments of `R`
  set r := 3 * ρ * Real.sqrt (1 - W) with hr_def
  have hR4 : E (fun x => R x ^ 4) ≤ (ρ * r) ^ 4 := by
    have h := hypercontractive_four_level hρ1 2 g
      (fun S hS => FF.fc_sub_radSum_eq_zero hbal S (by omega))
    rw [hg2] at h
    have hs : Real.sqrt (1 - W) ^ 2 = 1 - W := Real.sq_sqrt (by linarith)
    calc E (fun x => R x ^ 4) ≤ (3 * ρ ^ 2) ^ (2 * 2) * (1 - W) ^ 2 := h
      _ = (ρ * r) ^ 4 := by
          rw [hr_def, show (ρ * (3 * ρ * Real.sqrt (1 - W))) ^ 4 =
            (3 * ρ ^ 2) ^ (2 * 2) * (Real.sqrt (1 - W) ^ 2) ^ 2 by ring, hs]
  -- moments of `L`
  have hE2 : 0 ≤ E2 a W := le_trans (FF.E_nonneg fun x => by positivity) hL4
  set ℓ := E2 a W ^ ((1 : ℝ) / 4) with hℓ_def
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg hE2 _
  have hℓ4 : ℓ ^ 4 = E2 a W := by
    rw [hℓ_def, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hE2 (by norm_num)
  have hL4' : E (fun x => L x ^ 4) ≤ ℓ ^ 4 := by rw [hℓ4]; exact hL4
  have hBr : 0 ≤ ρ * r := by positivity
  have hj2 : E (fun x => L x ^ 2 * R x ^ 2) ≤ ℓ ^ 2 * (ρ * r) ^ 2 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL4' hR4
  have hj3 : E (fun x => L x ^ 1 * R x ^ 3) ≤ ℓ ^ 1 * (ρ * r) ^ 3 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL4' hR4
  have hexp : ∀ x, T ρ f x ^ 4 = ρ ^ 4 * L x ^ 4 + 4 * ρ ^ 3 * (L x ^ (2 * 1 + 1) * R x) +
      6 * ρ ^ 2 * (L x ^ 2 * R x ^ 2) + 4 * ρ * (L x ^ 1 * R x ^ 3) + R x ^ 4 := fun x => by
    rw [hu x]; ring
  rw [FF.E_congr hexp, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul, FF.Pk_two]
  calc ρ ^ 4 * E (fun x => L x ^ 4) + 4 * ρ ^ 3 * E (fun x => L x ^ (2 * 1 + 1) * R x) +
        6 * ρ ^ 2 * E (fun x => L x ^ 2 * R x ^ 2) + 4 * ρ * E (fun x => L x ^ 1 * R x ^ 3) +
        E (fun x => R x ^ 4)
      ≤ ρ ^ 4 * E2 a W + 4 * ρ ^ 3 * (ρ ^ 3 * Real.sqrt (15 * W ^ 3 * (1 - W))) +
        6 * ρ ^ 2 * (ℓ ^ 2 * (ρ * r) ^ 2) + 4 * ρ * (ℓ ^ 1 * (ρ * r) ^ 3) + (ρ * r) ^ 4 := by
        gcongr
    _ = _ := by ring

/-- (M) Lemma 7.4, `k = 3`: for `0 ≤ ρ`, `5ρ² ≤ 1`, `E u⁶ ≤ ρ⁶ P₃`. -/
theorem moments_u_six {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {a : ℝ}
    (ha : ∀ j, |fc f {j}| ≤ a) (hatt : ∃ i, |fc f {i}| = a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : 5 * ρ ^ 2
      ≤ 1) :
    E (fun x => T ρ f x ^ 6) ≤ ρ ^ 6 * Pk 3 (E3 a (W1 f)) ρ (W1 f) := by
  have hL6 := (moments_L hB ha hatt).2
  have hW1 : W1 f ≤ 1 := W1_le_one hB
  have hg2 := FF.E_sub_radSum_sq hB
  have hρ1' : ρ ≤ 1 := by nlinarith
  have hD : E (fun x => radSum (fun i => fc f {i}) x ^ (2 * (2 * 2 + 1))) ≤ 945 * W1 f ^ 5 := by
    have := E_radSum_pow_le (fun i => fc f {i}) 5
    have h945 : ((2 * 5 - 1).doubleFactorial : ℝ) = 945 := by
      rw [show Nat.doubleFactorial (2 * 5 - 1) = 945 from by decide]; norm_num
    rw [h945] at this
    exact this
  have hj1 := FF.E_Lpow_mul_R_le hB hbal hρ0 hρ1' 2 hD
  set b : ι → ℝ := fun i => fc f {i} with hb_def
  set L := radSum b with hL_def
  set W := W1 f with hW_def
  set g : (ι → Bool) → ℝ := fun y => f y - L y with hg_def
  set R := T ρ g with hR_def
  have hu : ∀ x, T ρ f x = ρ * L x + R x := fun x => by
    calc T ρ f x = T ρ (fun y => L y + g y) x := by congr 1; funext y; simp only [g]; ring
      _ = T ρ L x + T ρ g x := T_add ρ _ _ x
      _ = ρ * L x + R x := by rw [FF.T_radSum]
  -- moments of `R`
  set r := 5 * ρ * Real.sqrt (1 - W) with hr_def
  have hR6 : E (fun x => R x ^ 6) ≤ (ρ * r) ^ 6 := by
    have h := hypercontractive_six_level hρ1 2 g
      (fun S hS => FF.fc_sub_radSum_eq_zero hbal S (by omega))
    rw [hg2] at h
    have hs : Real.sqrt (1 - W) ^ 2 = 1 - W := Real.sq_sqrt (by linarith)
    calc E (fun x => R x ^ 6) ≤ (5 * ρ ^ 2) ^ (3 * 2) * (1 - W) ^ 3 := h
      _ = (ρ * r) ^ 6 := by
          rw [hr_def, show (ρ * (5 * ρ * Real.sqrt (1 - W))) ^ 6 =
            (5 * ρ ^ 2) ^ (3 * 2) * (Real.sqrt (1 - W) ^ 2) ^ 3 by ring, hs]
  -- moments of `L`
  have hE3 : 0 ≤ E3 a W := le_trans (FF.E_nonneg fun x => by positivity) hL6
  set ℓ := E3 a W ^ ((1 : ℝ) / 6) with hℓ_def
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg hE3 _
  have hℓ6 : ℓ ^ 6 = E3 a W := by
    rw [hℓ_def, show (1 : ℝ) / 6 = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hE3 (by norm_num)
  have hL6' : E (fun x => L x ^ 6) ≤ ℓ ^ 6 := by rw [hℓ6]; exact hL6
  have hBr : 0 ≤ ρ * r := by positivity
  have hj2 : E (fun x => L x ^ 4 * R x ^ 2) ≤ ℓ ^ 4 * (ρ * r) ^ 2 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hj3 : E (fun x => L x ^ 3 * R x ^ 3) ≤ ℓ ^ 3 * (ρ * r) ^ 3 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hj4 : E (fun x => L x ^ 2 * R x ^ 4) ≤ ℓ ^ 2 * (ρ * r) ^ 4 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hj5 : E (fun x => L x ^ 1 * R x ^ 5) ≤ ℓ ^ 1 * (ρ * r) ^ 5 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hexp : ∀ x, T ρ f x ^ 6 = ρ ^ 6 * L x ^ 6 + 6 * ρ ^ 5 * (L x ^ (2 * 2 + 1) * R x) +
      15 * ρ ^ 4 * (L x ^ 4 * R x ^ 2) + 20 * ρ ^ 3 * (L x ^ 3 * R x ^ 3) +
      15 * ρ ^ 2 * (L x ^ 2 * R x ^ 4) + 6 * ρ * (L x ^ 1 * R x ^ 5) + R x ^ 6 := fun x => by
    rw [hu x]; ring
  rw [FF.E_congr hexp, E_add, E_add, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul,
    E_smul, E_smul, FF.Pk_three]
  calc ρ ^ 6 * E (fun x => L x ^ 6) + 6 * ρ ^ 5 * E (fun x => L x ^ (2 * 2 + 1) * R x) +
        15 * ρ ^ 4 * E (fun x => L x ^ 4 * R x ^ 2) + 20 * ρ ^ 3 * E (fun x => L x ^ 3 * R x ^ 3) +
        15 * ρ ^ 2 * E (fun x => L x ^ 2 * R x ^ 4) + 6 * ρ * E (fun x => L x ^ 1 * R x ^ 5) +
        E (fun x => R x ^ 6)
      ≤ ρ ^ 6 * E3 a W + 6 * ρ ^ 5 * (ρ ^ 3 * Real.sqrt (945 * W ^ 5 * (1 - W))) +
        15 * ρ ^ 4 * (ℓ ^ 4 * (ρ * r) ^ 2) + 20 * ρ ^ 3 * (ℓ ^ 3 * (ρ * r) ^ 3) +
        15 * ρ ^ 2 * (ℓ ^ 2 * (ρ * r) ^ 4) + 6 * ρ * (ℓ ^ 1 * (ρ * r) ^ 5) + (ρ * r) ^ 6 := by
        gcongr
    _ = _ := by ring

end QStab

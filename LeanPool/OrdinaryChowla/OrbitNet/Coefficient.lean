/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Polynomial.VectorPolynomialReconstruction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The real coordinate array of a vector polynomial -/

@[expose] public section
noncomputable section

/-! ## Covering a polynomially sensitive family of sequences

A bounded finite array of real parameters can be rounded simultaneously.
Polynomial growth of the coordinate sensitivity up to time h then costs
only logarithmically many bits in h and the target accuracy.
-/

section

open Real

namespace Chowla.OrbitNet

variable {X ι : Type*} [Fintype ι] {M δ : ℝ}

omit [Fintype ι] in
private theorem scalar_labels (hδ : 0 < δ)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ M) :
    ∃ code : X → Fin (⌊2 * M / δ⌋₊+1), ∀ x y, code x = code y → |f x - f y| ≤ δ := by
  let r (x : X) := (f x + M) / δ
  have hr (x : X) : 0 ≤ r x := div_nonneg (by linarith [(abs_le.mp (hf x)).1]) hδ.le
  have hu (x : X) : r x ≤ 2 * M / δ := by
    refine div_le_div_of_nonneg_right ?_ hδ.le
    linarith [(abs_le.mp (hf x)).2]
  let c (x : X) : Fin (⌊2 * M / δ⌋₊+1) := ⟨⌊r x⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hu x))⟩
  have hd (x y : X) (h : c x = c y) : f x - f y ≤ δ := by
    have he : ⌊r x⌋₊ = ⌊r y⌋₊ := congrArg Fin.val h
    have hh := Nat.lt_floor_add_one (r x)
    rw [he] at hh
    have ht : r x - r y ≤ 1 := by linarith [Nat.floor_le (hr y)]
    rw [show r x - r y = (f x - f y) / δ by unfold r; rw [← sub_div]; ring,
      div_le_one hδ] at ht
    exact ht
  exact ⟨c, fun x y h => abs_le.mpr ⟨by linarith [hd y x h.symm], hd x y h⟩⟩

theorem array_labels (hM : 0 < M) (hδ : 0 < δ)
    (f : X → ι → ℝ) (hf : ∀ x i, |f x i| ≤ M) :
    ∃ n : ℕ, log n ≤ Fintype.card ι * log (2 * M / δ + 1) ∧
      ∃ code : X → Fin n, ∀ x y, code x = code y → ∀ i, |f x i - f y i| ≤ δ := by
  classical
  choose c hc using fun i => scalar_labels hδ (fun x => f x i) (fun x => hf x i)
  let N := ⌊2 * M / δ⌋₊+1
  let tag (x : X) : ι → Fin N := fun i => c i x
  refine ⟨Fintype.card (ι → Fin N), ?_, (Fintype.equivFin _) ∘ tag, ?_⟩
  · have hn : 0 < N := Nat.succ_pos _
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply log_le_log (by positivity)
    unfold N
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  · intro x y h i
    have ht : tag x = tag y := (Fintype.equivFin _).injective h
    exact hc i x y (congrFun ht i)

omit [Fintype ι] in
/-- Parameter differences at scale δ permit an error A h^k δ in each
of the first h observations. -/
theorem polynomial_labels [Finite ι] (v : X → ℤ → ℂ) (f : X → ι → ℝ)
    (hM : 0 < M) (hf : ∀ x i, |f x i| ≤ M) {A : ℝ} (hA : 1 ≤ A) (k : ℕ)
    (hs : ∀ (h : ℕ), 2 ≤ h → ∀ δ : ℝ, 0 < δ → ∀ x y,
      (∀ i, |f x i - f y i| ≤ δ) →
      ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ A * (h : ℝ) ^ k * δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, log n ≤ C * (1 + log h + log (1 / η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  let _ := Fintype.ofFinite ι
  let B := 2 * M * A + 1
  have ha := zero_lt_one.trans_le hA
  have hb : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hbl := log_nonneg hb
  let d := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨d * (log B + k + 1) + 1, by positivity, ?_⟩
  intro h hh η hη hη1
  have h1 : 1 ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have hh' := zero_lt_one.trans_le h1
  have hh1 : 1 ≤ 1 / η := (one_le_div hη).mpr hη1
  let δ := η / (A * h ^ k)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : 2 * M / δ + 1 ≤ B * h ^ k * (1 / η) := by
    calc
      _ ≤ 2 * M / δ + (h : ℝ) ^ k * (1 / η) := add_le_add le_rfl
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) hh1)
      _ = _ := by unfold B δ; field_simp
  obtain ⟨n, hn, c, hc⟩ := array_labels hM hδ f hf
  refine ⟨n, hn.trans ?_, c, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ht) hd).trans ?_
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow]
    have hhl := log_nonneg h1
    have hηl := log_nonneg hh1
    have he : log B + (k : ℝ) * log h + log (1 / η) ≤
        (log B + k + 1) * (1 + log h + log (1 / η)) := by
      nlinarith [mul_nonneg hbl hhl, mul_nonneg hbl hηl,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hηl]
    exact (mul_le_mul_of_nonneg_left he hd).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  · intro x y he t ht'
    refine (hs _ hh δ hδ x y (hc _ _ he) t ht').trans_eq ?_
    exact mul_div_cancel₀ η (by positivity)

end Chowla.OrbitNet

end

/-! ## Polynomial trajectories in real coordinates

Here the dependence of the observable on the radius of the coordinate
box is allowed to be polynomial. This accommodates the BCH metric.
-/

section

open Real Finset
open scoped BigOperators

namespace Chowla.OrbitNet

variable {X ι : Type*} [Fintype ι] {M : ℝ} {s h t : ℕ}

/-- Scalar trajectory at a fixed coordinate from an array of polynomial coefficients. -/
def trajectory (f : Fin (s + 1) × ι → ℝ) (t : ℕ) (i : ι) :=
  ∑ j : Fin (s + 1), (t : ℝ) ^ j.val * f (j, i)

omit [Fintype ι] in
theorem trajectory_bound (hh : 2 ≤ h) (ht : t < h)
    {f : Fin (s + 1) × ι → ℝ} (hf : ∀ j, |f j| ≤ M) (i : ι) :
    |trajectory f t i| ≤ (s + 1 : ℝ) * (h : ℝ) ^ s * M := by
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (s + 1), (h : ℝ) ^ s * M := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t : ℝ) ^ j.val)]
      have hj : j.val ≤ s := by omega
      exact mul_le_mul ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht.le) _).trans
        (pow_le_pow_right₀ hh' hj)) (hf _) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

omit [Fintype ι] in
theorem trajectory_close (hh : 2 ≤ h) (ht : t < h) {δ : ℝ}
    {f g : Fin (s + 1) × ι → ℝ} (hf : ∀ j, |f j - g j| ≤ δ) (i : ι) :
    |trajectory f t i - trajectory g t i| ≤ (s + 1 : ℝ) * (h : ℝ) ^ s * δ := by
  have hfg := trajectory_bound hh ht (f := fun j => f j - g j) hf i
  simpa only [trajectory, mul_sub, sum_sub_distrib] using hfg

omit [Fintype ι] in
/-- A box of radius B contributes a factor of at most A B^r to the
observable error. Both the dimension and the degree are fixed. -/
theorem trajectory_labels [Finite ι] (v : X → ℤ → ℂ) (f : X → Fin (s + 1) × ι → ℝ)
    (hM : 0 < M) (hf : ∀ x j, |f x j| ≤ M) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hv : ∀ x y (t : ℕ) (B ε : ℝ), 1 ≤ B → 0 < ε →
      (∀ i, |trajectory (f x) t i| ≤ B) → (∀ i, |trajectory (f y) t i| ≤ B) →
      (∀ i, |trajectory (f x) t i - trajectory (f y) t i| ≤ ε) →
      ‖v x t - v y t‖ ≤ A * B ^ r * ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, log n ≤ C * (1 + log h + log (1 / η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  let _ := Fintype.ofFinite ι
  let L : ℝ := (s + 1 : ℝ) * M + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  let A' := A * L ^ r * (s + 1)
  have hL' := zero_lt_one.trans_le hL
  have ha : 0 ≤ A' := by unfold A'; positivity
  refine polynomial_labels v f hM hf (A := A' + 1)
    (le_add_of_nonneg_left ha) (s * r + s) ?_
  intro h hh δ hδ x y hxy t ht
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have hh₀ := zero_lt_one.trans_le hh'
  have hb : 1 ≤ L * (h : ℝ) ^ s := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hh')
  have hu (z : X) (i : ι) : |trajectory (f z) t i| ≤ L * (h : ℝ) ^ s := by
    refine (trajectory_bound hh ht (hf z) i).trans ?_
    unfold L
    linarith only [pow_nonneg hh₀.le s]
  refine (hv x y t _ _ hb (by positivity : 0 < (s + 1 : ℝ) * (h : ℝ) ^ s * δ)
    (hu x) (hu y) (trajectory_close hh ht hxy)).trans ?_
  calc
    _ = A' * (h : ℝ) ^ (s * r + s) * δ := by
      unfold A'
      rw [pow_add, pow_mul, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hδ.le

end Chowla.OrbitNet

end

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped BigOperators

namespace Chowla.OrbitNet

variable {V ι X : Type*} [AddCommGroup V] [Module ℚ V] {s : ℕ}

private theorem unit_single (α : Unit →₀ ℕ) : Finsupp.single () (α ()) = α := by
  apply Finsupp.ext
  intro i
  cases i
  simp

theorem univariate_sum (p : VectorPolynomial Unit ℚ V)
    (hp : DegreeLE (fun _ => 1) s p) :
    p = ∑ j : Fin (s + 1), monomial (R := ℚ) (Finsupp.single () j.val)
      (coefficients p (Finsupp.single () j.val)) := by
  apply coefficients.injective
  rw [map_sum]
  ext α
  simp only [coefficients_monomial, Finsupp.finsetSum_apply]
  have hne (j : Fin (s + 1)) (hj : j.val ≠ α ()) : Finsupp.single () j.val ≠ α := by
    intro h
    exact hj (by simpa using DFunLike.congr_fun h ())
  by_cases h : α () ≤ s
  · let i : Fin (s + 1) := ⟨α (), by omega⟩
    rw [sum_eq_single i]
    · change coefficients p α = Finsupp.single (Finsupp.single () (α ()))
        (coefficients p (Finsupp.single () (α ()))) α
      rw [unit_single, Finsupp.single_eq_same]
    · intro j _ hj
      exact Finsupp.single_eq_of_ne (hne j (fun e => hj (Fin.ext e))).symm
    · simp
  · have hw : s < Finsupp.weight (fun _ : Unit => 1) α := by
      conv_rhs => rw [← unit_single α, Finsupp.weight_single]
      simpa using lt_of_not_ge h
    rw [hp _ hw]
    symm
    exact sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hne j (by omega)).symm

variable [Module ℝ V]

/-- Array of polynomial coefficients in the given basis indexed by degree and coordinate. -/
def coeffArray (s : ℕ) (e : Module.Basis ι ℝ V) (p : VectorPolynomial Unit ℚ V)
    (j : Fin (s + 1) × ι) : ℝ :=
  e.repr (coefficients p (Finsupp.single () j.1.val)) j.2

theorem eval_coordinates (e : Module.Basis ι ℝ V) (p : VectorPolynomial Unit ℚ V)
    (hp : DegreeLE (fun _ => 1) s p) (t : ℕ) (i : ι) :
    e.repr (eval (fun _ => ((t : ℤ) : ℚ)) p) i = trajectory (coeffArray s e p) t i := by
  conv_lhs => rw [univariate_sum p hp]
  simp only [map_sum, Finsupp.finsetSum_apply, trajectory, coeffArray]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_monomial, Finsupp.prod_single_index (by simp), map_rat_smul, Finsupp.smul_apply,
    Rat.smul_def, Rat.cast_pow, Rat.cast_intCast, Int.cast_natCast]

/-- Sequence families represented by one polynomially Lipschitz
observable and uniformly bounded univariate vector polynomials. The
representatives can be chosen separately for every parameter. -/
theorem labels_of_representatives [Finite ι] (e : Module.Basis ι ℝ V)
    (v : X → ℤ → ℂ) (F : V → ℂ) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hF : ∀ x y : V, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |e.repr x i| ≤ B) → (∀ i, |e.repr y i| ≤ B) →
      (∀ i, |e.repr x i - e.repr y i| ≤ ε) → ‖F x - F y‖ ≤ A * B ^ r * ε)
    {M : ℝ} (hM : 0 < M)
    (hp : ∀ x : X, ∃ p : VectorPolynomial Unit ℚ V,
      DegreeLE (fun _ => 1) s p ∧ (∀ t : ℤ, v x t = F (eval (fun _ => (t : ℚ)) p)) ∧
      ∀ α : Unit →₀ ℕ, ∀ i : ι, |e.repr (coefficients p α) i| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1 / η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  let _ := Fintype.ofFinite ι
  choose p hdeg hval hcoeff using hp
  refine trajectory_labels v (fun x => coeffArray s e (p x)) hM
    (fun x j => hcoeff x _ _) hA r ?_
  intro x y t B ε hB hε hx hy hxy
  rw [hval, hval]
  refine hF _ _ _ _ hB hε ?_ ?_ ?_
  · intro i
    rw [eval_coordinates _ _ (hdeg x)]
    exact hx i
  · intro i
    rw [eval_coordinates _ _ (hdeg y)]
    exact hy i
  · intro i
    rw [eval_coordinates _ _ (hdeg x), eval_coordinates _ _ (hdeg y)]
    exact hxy i

end Chowla.OrbitNet

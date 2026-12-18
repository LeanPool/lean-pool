/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Band
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacing of the nontrivial prime frequencies -/

@[expose] public section
noncomputable section

/-! ## A finite dual large sieve estimate

A square of side twice the length gives a triangular majorant for the
interval. The scalar product on this square is the nonnegative square
of a geometric sum, so a uniform row sum bound suffices.
-/

section

open Finset
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

/-- The nonnegative kernel obtained by averaging on a square. -/
def kernel (m : ℕ) (x y : ℂ) : ℝ :=
  ‖∑ k ∈ range m, (x * conj y) ^ k‖^2

theorem kernel_nonneg (m : ℕ) (x y : ℂ) : 0 ≤ kernel m x y := sq_nonneg _

theorem kernel_symm (m : ℕ) (x y : ℂ) : kernel m x y = kernel m y x := by
  unfold kernel
  rw [← Complex.norm_conj (∑ k ∈ range m, (x * conj y) ^ k)]
  simp only [map_sum, map_pow, map_mul, starRingEnd_self_apply, mul_comm (conj x)]

variable {ι : Type*} [Fintype ι]

private def wave (z c : ι → ℂ) (u : ℕ × ℕ) : ℂ :=
  ∑ i, c i * (z i) ^ u.1 * conj ((z i) ^ u.2)

private theorem square_expand (c : ι → ℂ) :
    ‖∑ i, c i‖^2 = ∑ a : ι × ι, (c a.1 * conj (c a.2)).re := by
  rw [Fintype.sum_prod_type]
  simp only [← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem grid_eq (m : ℕ) (z c : ι → ℂ) :
    ∑ u ∈ range m ×ˢ range m, ‖wave z c u‖^2 =
      ∑ i, ∑ j, (c i * conj (c j)).re * kernel m (z i) (z j) := by
  simp only [wave, square_expand]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let w := z i * conj (z j)
  have h : ∀ k l : ℕ,
      (c i * (z i) ^ k * conj ((z i) ^ l)) * conj (c j * (z j) ^ k * conj ((z j) ^ l)) =
        c i * conj (c j) * (w ^ k * conj (w ^ l)) := by
    intro k l
    simp only [w, map_mul, map_pow, mul_pow, starRingEnd_self_apply]
    ring
  rw [sum_product]
  simp only [h, ← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul]
  rw [Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.normSq_eq_norm_sq]
  rfl

private theorem grid_lower (N : ℕ) (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (N : ℝ) * (∑ n ∈ range N, ‖∑ i, c i * z i ^ n‖^2) ≤
      ∑ u ∈ range (2 * N) ×ˢ range (2 * N), ‖wave z c u‖^2 := by
  let f : ℕ × ℕ → ℕ × ℕ := fun u => (u.1 + u.2, u.2)
  have hi : Function.Injective f := by
    rintro ⟨n, l⟩ ⟨n', l'⟩ h
    obtain ⟨he, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (Nat.add_right_cancel he) rfl
  have hs : (range N ×ˢ range N).image f ⊆ range (2 * N) ×ˢ range (2 * N) := by
    intro u hu
    obtain ⟨⟨n, l⟩, hnl, rfl⟩ := mem_image.mp hu
    have hn : n < N := mem_range.mp (mem_product.mp hnl).1
    have hl : l < N := mem_range.mp (mem_product.mp hnl).2
    simp only [f, mem_product, mem_range]
    omega
  have he (n l : ℕ) : wave z c (f (n, l)) = ∑ i, c i * z i ^ n := by
    refine sum_congr rfl fun i _ => ?_
    change c i * z i ^ (n + l) * conj (z i ^ l) = _
    rw [pow_add, ← mul_assoc, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_pow, hz, one_pow, one_pow, Complex.ofReal_one, mul_one]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (f := fun u => ‖wave z c u‖^2) (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi.injOn, sum_product, mul_sum]
  simp only [he, sum_const, card_range, nsmul_eq_mul, le_refl]

private theorem grid_upper (m : ℕ) (z c : ι → ℂ) (A : ℝ)
    (hA : ∀ i, (∑ j, kernel m (z i) (z j)) ≤ A) :
    (∑ u ∈ range m ×ˢ range m, ‖wave z c u‖^2) ≤ A * ∑ i, ‖c i‖^2 := by
  let f (i j : ι) := ‖c i‖^2 * kernel m (z i) (z j)
  have h (i j : ι) :
      2 * ((c i * conj (c j)).re * kernel m (z i) (z j)) ≤ f i j + f j i := by
    have he := Complex.re_le_norm (c i * conj (c j))
    rw [norm_mul, Complex.norm_conj] at he
    unfold f
    rw [kernel_symm m (z j) (z i), ← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (kernel_nonneg ..)
    nlinarith only [he, sq_nonneg (‖c i‖ - ‖c j‖)]
  have hu : ∑ i, ∑ j, f i j ≤ A * ∑ i, ‖c i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold f
    rw [← mul_sum, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hA i) (sq_nonneg _)
  have hc := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => h i j))
  simp only [← mul_sum, sum_add_distrib] at hc
  rw [sum_comm (f := fun i j => f j i)] at hc
  rw [grid_eq]
  linarith only [hc, hu]

/-- Duality for the finite matrix of powers. -/
theorem large_sieve_of_kernel {N : ℕ} (hN : 0 < N) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ i, (∑ j, kernel (2 * N) (z i) (z j)) ≤ (N : ℝ) * A)
    (f : ℕ → ℂ) :
    (∑ i, ‖∑ n ∈ range N, f n * z i ^ n‖^2) ≤ A * ∑ n ∈ range N, ‖f n‖^2 := by
  let u := fun i => ∑ n ∈ range N, f n * z i ^ n
  let S := ∑ i, ‖u i‖^2
  let c := fun i => conj (u i)
  let g := fun n : ℕ => ∑ i, c i * z i ^ n
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have he : (S : ℂ) = ∑ n ∈ range N, f n * g n := by
    unfold S
    rw [Complex.ofReal_sum]
    simp only [g, mul_sum]
    rw [sum_comm (s := range N)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    change (∑ n ∈ range N, f n * z i ^ n) * c i = _
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hg : (∑ n ∈ range N, ‖g n‖^2) ≤ A * S := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
    rw [← mul_assoc]
    have h := (grid_lower N z c hz).trans (grid_upper (2 * N) z c _ hA)
    simpa only [c, Complex.norm_conj] using h
  have hh : S ≤ ∑ n ∈ range N, ‖f n‖ * ‖g n‖ := by
    rw [← abs_of_nonneg hs, ← Real.norm_eq_abs, ← Complex.norm_real, he]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)
  change S ≤ _
  rcases hs.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hA₀ (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_right _ h
  calc
    S * S ≤ (∑ n ∈ range N, ‖f n‖ * ‖g n‖) ^ 2 :=
      (sq S).symm.le.trans (pow_le_pow_left₀ hs hh _)
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ (fun n => ‖f n‖) (fun n => ‖g n‖)
    _ ≤ (∑ n ∈ range N, ‖f n‖^2) * (A * S) :=
      mul_le_mul_of_nonneg_left hg (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by ring

end Chowla.LocalSieve

end

/-! ## A large sieve for spaced real frequencies

The square of the geometric sum is bounded by a multiple of
(m / (1 + m |t|))², where t is reduced to the nearest integer.
In either direction the sum telescopes by a reciprocal difference.
-/

section

open Finset
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

/-- Additive character, with frequencies measured in turns. -/
def e (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem e_sub (x y : ℝ) : e (x - y) = e x * conj (e y) := by
  rw [e, e, e, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem e_int (k : ℤ) : e k = 1 := by
  unfold e
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem e_lower {x : ℝ} (hx : |x| ≤ 1 / 2) :
    4 * |x| ≤ ‖e x - 1‖ := by
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ)<2)]
  have he : |2 * Real.pi * x / 2| = Real.pi*|x| := by
    rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring, abs_mul, abs_of_pos Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin (x := 2 * Real.pi * x / 2) (by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le])
  rw [he, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hsin
  linarith only [hsin]

variable {ι : Type*}

private def weight (m t : ℝ) : ℝ := m / (1 + m * t)

private theorem kernel_bound (m : ℕ) (x y : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 2)
    (he : e t = e x * conj (e y)) :
    kernel m (e x) (e y) ≤ 4 * weight m |t| ^ 2 := by
  let W := ∑ k ∈ range m, e t ^ k
  have h₁ : ‖W‖ ≤ m := by
    unfold W
    exact (norm_sum_le _ _).trans (by simp)
  have h₂ : ‖W‖ * ‖e t - 1‖ ≤ 2 := by
    rw [← norm_mul, show W * (e t - 1) = e t ^ m - 1 from geom_sum_mul _ _]
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  have h₃ : ‖W‖ * |t| ≤ 1 := by
    linarith only [h₂, mul_le_mul_of_nonneg_left (e_lower ht) (norm_nonneg W)]
  have h : ‖W‖ ≤ 2 * weight m |t| := by
    rw [weight, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [h₁, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [kernel, ← he, show (4 : ℝ) = 2 ^ 2 by norm_num, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

private theorem weight_gap {m D x y : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hgap : 1 ≤ D * (y - x)) :
    weight m y ^ 2 ≤ D * (weight m x - weight m y) := by
  have hy := hx.trans hxy
  have hw : 0 ≤ weight m y := by unfold weight; positivity
  have h : weight m y ≤ weight m x := div_le_div_of_nonneg_left hm (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hm))
  have he : weight m x - weight m y = (y - x) * (weight m x * weight m y) := by
    unfold weight
    field_simp
    ring
  rw [he, ← mul_assoc, sq]
  exact (mul_le_mul_of_nonneg_right h hw).trans
    (le_mul_of_one_le_left (mul_nonneg (hw.trans h) hw) hgap)

private theorem weight_sum_max (t : ι → ℝ) {D m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
    (S : Finset ι) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ D * |t i - t j|)
    (i : ι) (hi : i ∈ S) (hmax : ∀ j ∈ S, t j ≤ t i) :
    (∑ j ∈ S, weight m (t j) ^ 2) + D * weight m (t i) ≤ m ^ 2 + D * m := by
  classical
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    rw [← sum_erase_add _ _ hi]
    rcases (S.erase i).eq_empty_or_nonempty with h | h
    · have hp := ht i hi
      have hw : weight m (t i) ≤ m :=
        div_le_self hm (le_add_of_nonneg_right (mul_nonneg hm hp))
      rw [h, sum_empty, zero_add]
      exact add_le_add (pow_le_pow_left₀ (by unfold weight; positivity) hw _)
        (mul_le_mul_of_nonneg_left hw hD)
    · obtain ⟨j, hj, hj'⟩ := exists_max_image (S.erase i) t h
      have hsub : S.erase i ⊆ S := erase_subset _ _
      have hu := ih _ (erase_ssubset hi) (fun a ha => ht a (hsub ha))
        (fun a ha b hb => hg a (hsub ha) b (hsub hb)) j hj hj'
      have hij := hmax j (hsub hj)
      have hgap := hg i hi j (hsub hj) (mem_erase.mp hj).1.symm
      rw [abs_of_nonneg (sub_nonneg.mpr hij)] at hgap
      linarith only [hu, weight_gap hm (ht j (hsub hj)) hij hgap]

private theorem weight_sum (t : ι → ℝ) {D m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
    (S : Finset ι) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ D * |t i - t j|) :
    (∑ j ∈ S, weight m (t j) ^ 2) ≤ m ^ 2 + D * m := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    positivity
  obtain ⟨i, hi, hmax⟩ := exists_max_image S t h
  have h₁ := ht i hi
  exact (le_add_of_nonneg_right
    (mul_nonneg hD (show 0 ≤ weight m (t i) by unfold weight; positivity))).trans
      (weight_sum_max t hD hm S ht hg i hi hmax)

private theorem weight_sum_both [Fintype ι] (t : ι → ℝ) {D m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
    (hg : ∀ i j, i ≠ j → 1 ≤ D * |t i - t j|) :
    (∑ j, weight m |t j| ^ 2) ≤ 2 * (m ^ 2 + D * m) := by
  rw [← sum_filter_add_sum_filter_not univ (fun j => 0 ≤ t j), two_mul]
  refine add_le_add (weight_sum _ hD hm _ (fun _ _ => abs_nonneg _) ?_)
    (weight_sum _ hD hm _ (fun _ _ => abs_nonneg _) ?_)
  · intro i hi j hj hij
    rw [abs_of_nonneg (mem_filter.mp hi).2, abs_of_nonneg (mem_filter.mp hj).2]
    exact hg i j hij
  · intro i hi j hj hij
    rw [abs_of_neg (not_le.mp (mem_filter.mp hi).2), abs_of_neg (not_le.mp (mem_filter.mp hj).2),
      neg_sub_neg]
    exact hg j i hij.symm

/-- A separated set of frequencies, with D the reciprocal spacing. -/
def Spaced (D : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ k : ℤ, 1 ≤ D * |x i - x j - k|

theorem large_sieve [Fintype ι] {D : ℝ} (hD : 0 ≤ D) {x : ι → ℝ} (hs : Spaced D x)
    {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    (∑ i, ‖∑ n ∈ range N, f n * e (x i) ^ n‖^2) ≤
      (32 * N + 16 * D) * ∑ n ∈ range N, ‖f n‖^2 := by
  refine large_sieve_of_kernel hN (fun i => e (x i)) (fun _ => norm_e _) (by positivity) ?_ f
  intro i
  let t (j : ι) := x i - x j - round (x i - x j)
  have hg (j k : ι) (hjk : j ≠ k) : 1 ≤ D * |t j - t k| := by
    have he : t j - t k = x k - x j - ((round (x i - x j) - round (x i - x k) : ℤ) : ℝ) := by
      unfold t
      push_cast
      ring
    rw [he]
    exact hs k j hjk.symm _
  have he (j : ι) : e (t j) = e (x i) * conj (e (x j)) := by
    rw [show t j = _ from rfl, e_sub, e_int, map_one, mul_one, e_sub]
  calc
    _ ≤ ∑ j, 4 * weight (2 * N : ℕ) |t j| ^ 2 :=
      sum_le_sum fun j _ => kernel_bound _ _ _ (abs_sub_round _) (he j)
    _ ≤ 4 * (2 * (((2 * N : ℕ) : ℝ) ^ 2 + D * (2 * N : ℕ))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weight_sum_both t hD (by positivity) hg) (by norm_num)
    _ = _ := by push_cast; ring

end Chowla.LocalSieve

end

open Finset Chowla.Law
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

/-- The prime character of index a. -/
def root (p a : ℕ) : ℂ := e ((a : ℝ) / p)

private abbrev Index (P : ℕ) :=
  (p : primes P) × ↥((range p.val).erase 0)

private def frequency {P : ℕ} (i : Index P) : ℝ := (i.2.val : ℝ) / i.1.val

private theorem fraction_eq {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a < p) (hb : b < q) (ha₀ : a ≠ 0) (k : ℤ)
    (h : (a : ℤ) * q - b * p - k * p * q = 0) : p = q ∧ a = b := by
  have hd : (p : ℤ) ∣ (a : ℤ) * q := ⟨b + k * q, by linarith only [h]⟩
  have hd' : p ∣ a * q := by exact_mod_cast hd
  have hnp : ¬ p ∣ a := fun h => ha.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ha₀) h)
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp hd').resolve_left hnp)
  subst q
  have he : (a : ℤ) - b = p * k := by
    apply mul_right_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linarith only [h]
  have hmod : b ≡ a [MOD p] := Nat.modEq_iff_dvd.mpr ⟨k, he⟩
  exact ⟨rfl, (hmod.eq_of_lt_of_lt hb ha).symm⟩

private theorem prime_spacing (P : ℕ) :
    Spaced (4 * (P : ℝ) ^ 2) (frequency (P := P)) := by
  rintro ⟨p, a⟩ ⟨q, b⟩ hne k
  obtain ⟨⟨_, hp⟩, hp'⟩ := mem_primes.mp p.property
  obtain ⟨⟨_, hq⟩, hq'⟩ := mem_primes.mp q.property
  obtain ⟨ha₀, ha⟩ := mem_erase.mp a.property
  have hb := mem_range.mp (mem_erase.mp b.property).2
  let num := (a.val : ℤ) * q.val - b.val * p.val - k * p.val * q.val
  have hnum : num ≠ 0 := by
    intro he
    obtain ⟨hpq, hab⟩ := fraction_eq hp' hq' (mem_range.mp ha) hb ha₀ k he
    have h : p = q := Subtype.ext hpq
    subst q
    exact hne (Sigma.ext rfl (heq_of_eq (Subtype.ext hab)))
  have hnum' := abs_pos.mpr hnum
  have hn : (1 : ℝ) ≤ |(num : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |num| by omega)
  have hp₀ : (0 : ℝ) < p.val := by exact_mod_cast hp'.pos
  have hq₀ : (0 : ℝ) < q.val := by exact_mod_cast hq'.pos
  have hfrac : (num : ℝ) = ((p.val : ℝ) * q.val) *
      ((a.val : ℝ) / p.val - (b.val : ℝ) / q.val - k) := by
    unfold num
    push_cast
    field_simp
  have hu : (p.val : ℝ) * q.val ≤ 4 * (P : ℝ) ^ 2 := by
    have hb' : (p.val : ℝ) * q.val ≤ 2 * (P : ℝ) * (2 * P) :=
      by exact_mod_cast Nat.mul_le_mul hp.le hq.le
    linarith only [hb']
  rw [hfrac, abs_mul, abs_of_pos (mul_pos hp₀ hq₀)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

/-- The finite large sieve over all prime denominators in one dyadic band.
The zero frequency is omitted for each prime. -/
theorem prime_sieve (P : ℕ) {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    (∑ p : primes P, ∑ a ∈ (range p.val).erase 0,
      ‖∑ n ∈ range N, f n * root p.val a ^ n‖^2) ≤
      (32 * (N : ℝ) + 64 * (P : ℝ) ^ 2) * ∑ n ∈ range N, ‖f n‖^2 := by
  have h := large_sieve (by positivity) (prime_spacing P) hN f
  rw [Fintype.sum_sigma, show (16 : ℝ) * (4 * (P : ℝ) ^ 2) = 64 * P ^ 2 by ring] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun p _ => ?_
  exact (sum_coe_sort ((range p.val).erase 0)
    (fun a => ‖∑ n ∈ range N, f n * root p.val a ^ n‖^2)).symm

end Chowla.LocalSieve

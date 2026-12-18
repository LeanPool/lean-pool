/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalSieve.Intervals
public import LeanPool.OrdinaryChowla.LocalSieve.Parseval
public import LeanPool.OrdinaryChowla.Minimax.Exceptions
public import LeanPool.OrdinaryChowla.Sieve.PrimeCount
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exceptional fraction in terms of the original lengths

The prime count is supplied by the elementary dyadic lower bound.
All constants and numerical size hypotheses are explicit.
-/

@[expose] public section
noncomputable section

/-! ## Simultaneous comparison of all weights on a finite partition

Sum the large sieve bound over the indicators before discarding any
line. The energies of the disjoint cells sum to N. A single exceptional
set then handles every possible choice of bounded weights.
-/

section

open Finset Chowla.Law Chowla.Minimax
open scoped BigOperators
namespace Chowla.LocalSieve

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p P N : ℕ}

/-- Indicator of one cell along the fixed trajectory. -/
def indicator (c : ℕ → ι) (j : ι) (n : ℕ) : ℝ := if c n = j then 1 else 0

/-- Total absolute difference between the empirical cell masses. -/
def variation (N : ℕ) (c : ℕ → ι) (b : Fin p) : ℝ :=
  ∑ j, |error N (indicator c j) b|

theorem error_weighted (N : ℕ) (c : ℕ → ι) (b : Fin p) (w : ι → ℝ) (hw : ∀ j, |w j| ≤ 1) :
    |error N (fun n => w (c n)) b| ≤ variation N c b := by
  have he : (fun n => w (c n)) = fun n => ∑ j, indicator c j n * w j := by
    funext n
    simp [indicator, ite_mul]
  rw [he]
  simp only [error, expect_sum_comm, ← expect_mul, ← sum_sub_distrib, ← sub_mul, variation]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw j))

private theorem indicator_energy (N : ℕ) (c : ℕ → ι) :
    (∑ j, ∑ n ∈ range N, indicator c j n ^ 2) = (N : ℝ) := by
  rw [sum_comm]
  simp [indicator, ite_pow]

private theorem variation_sq (N : ℕ) (c : ℕ → ι) (b : Fin p) :
    variation N c b ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, error N (indicator c j) b ^ 2 := by
  simpa only [variation, one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs]
    using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ))
      (fun j => |error N (indicator c j) b|)

private theorem swap_energies (N : ℕ) (c : ℕ → ι) (p : ℕ) :
    (∑ b : Fin p, variation N c b ^ 2) / p ≤
      (Fintype.card ι : ℝ) *
      ∑ j, ((∑ b : Fin p, error N (indicator c j) b ^ 2) / p) := by
  rw [← sum_div, ← mul_div_assoc, sum_comm (s := (univ : Finset ι)), mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun b _ => variation_sq N c b)
    (Nat.cast_nonneg _)

/-- Weighted second moment of the entire variation, using the exact
length at each residue. Only one factor of the number of cells is lost. -/
theorem variation_sieve (hN : 0 < N) (hPN : 2 * P ≤ N) (c : ℕ → ι) :
    (N : ℝ) * ∑ p : primes P, ((∑ b : Fin p.val, variation N c b ^ 2) / p.val) ≤
      (Fintype.card ι : ℝ) * (128 * (N : ℝ) + 256 * (P : ℝ) ^ 2) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
  rw [← mul_assoc, ← sq]
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := (univ : Finset ↥(primes P))) fun p _ => swap_energies N c p.val)
      (sq_nonneg (N : ℝ))).trans
  rw [← mul_sum, sum_comm, mul_left_comm, mul_sum]
  have h := sum_le_sum (s := univ) (fun j _ => line_sieve hN hPN (indicator c j))
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card ι))).trans
  rw [← mul_sum, indicator_energy]
  exact le_of_eq (by ring)

private def over (N : ℕ) (c : ℕ → ι) (τ : ℝ) (p : ℕ) : Finset (Fin p) :=
  univ.filter fun b => τ < variation N c b

private theorem over_le (N : ℕ) (c : ℕ → ι) {τ : ℝ} (hτ : 0 ≤ τ) (p : ℕ) :
    τ ^ 2 * ((over N c τ p).card / (p : ℝ)) ≤
      (∑ b : Fin p, variation N c b ^ 2) / p := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ _ ∈ over N c τ p, τ ^ 2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ b ∈ over N c τ p, variation N c b ^ 2 :=
      sum_le_sum fun b hb => pow_le_pow_left₀ hτ (mem_filter.mp hb).2.le _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- The cost per cell after thresholding at a prescribed total variation. -/
def cost (P N : ℕ) (τ : ℝ) : ℝ :=
  (128 * (N : ℝ) + 256 * (P : ℝ) ^ 2) / (N * τ ^ 2) / (primes P).card

theorem cell_selection (hN : 0 < N) (hPN : 2 * P ≤ N) (c : ℕ → ι)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤
      Fintype.card ι * cost P N τ ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → variation N c b ≤ τ := by
  refine ⟨fun p => over N c τ p.val, ?_, fun p b hb =>
    not_lt.mp fun h => hb (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
  rw [fraction, cost, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity), mul_comm, mul_assoc, mul_sum (a := τ ^ 2)]
  exact (mul_le_mul_of_nonneg_left
    (sum_le_sum fun p _ => over_le N c hτ.le p.val) (Nat.cast_nonneg _)).trans
      (variation_sieve hN hPN c)

/-- A whole list of finite partitions can be handled at once. -/
theorem simultaneous {σ : Type*} [Fintype σ] (hN : 0 < N) (hPN : 2 * P ≤ N)
    (c : σ → ℕ → ι) {τ : ℝ} (hτ : 0 < τ) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤
      Fintype.card σ * (Fintype.card ι * cost P N τ) ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ a, variation N (c a) b ≤ τ := by
  classical
  let E := fun a => (cell_selection hN hPN (c a) hτ).choose
  refine ⟨Minimax.union E, (fraction_union _ E).trans ?_, ?_⟩
  · calc
      _ ≤ ∑ _a : σ, Fintype.card ι * cost P N τ :=
        sum_le_sum fun a _ => (cell_selection hN hPN (c a) hτ).choose_spec.1
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  · intro p b hb a
    exact (cell_selection hN hPN (c a) hτ).choose_spec.2 p b
      (fun h => hb (mem_biUnion.mpr ⟨a, mem_univ _, h⟩))

end Chowla.LocalSieve

end

/-! ## Uniform comparison along a fixed trajectory

We maximize the real part on each occupied cell after choosing the test.
This bounds the local mean from above. Consequently the endpoint error
is charged only to the full interval, where its mass is deterministic.
-/

section

open Finset Chowla.Law Chowla.Minimax
open scoped BigOperators
namespace Chowla.LocalSieve

variable {ι X : Type*} {N J Q p P : ℕ} {r τ ε : ℝ}

/-- A partition of the trajectory into cells with a given diameter. -/
def Cover (N : ℕ) (d : X → X → ℝ) (traj : ℕ → X) (y : ℕ → ι) (r : ℝ) : Prop :=
  ∀ n < N, ∀ m < N, y n = y m → d (traj n) (traj m) ≤ r

/-- Cell of a trajectory position, including the real mesh and the
residue modulo the selected period a+1. -/
def key (N : ℕ) (hJ : 0 < J) (y : ℕ → ι) (a : Fin Q) (n : ℕ) :
    ι × Fin J × Fin Q :=
  (y n, grid N hJ n, ⟨n % (a.val + 1), (Nat.mod_lt _ (Nat.succ_pos _)).trans_le a.isLt⟩)

private theorem majorant (c : ℕ → ι) (f : ℕ → ℝ) (hf : ∀ n < N, |f n| ≤ 1) :
    ∃ w : ι → ℝ, (∀ i, |w i| ≤ 1) ∧
    ∀ n < N, f n ≤ w (c n) ∧ ∃ m < N, c n = c m ∧ w (c n) = f m := by
  classical
  have h (i : ι) : ∃ t : ℝ, |t| ≤ 1 ∧ ∀ n < N, c n = i →
      f n ≤ t ∧ ∃ m < N, c n = c m ∧ t = f m := by
    let S := (range N).filter (fun n => c n = i)
    by_cases hs : S.Nonempty
    · obtain ⟨m, hm, hm'⟩ := exists_max_image S f hs
      have hmN := mem_range.mp (mem_filter.mp hm).1
      exact ⟨f m, hf m hmN, fun n hn he =>
        ⟨hm' _ (mem_filter.mpr ⟨mem_range.mpr hn, he⟩), m, hmN,
          he.trans (mem_filter.mp hm).2.symm, rfl⟩⟩
    · exact ⟨0, by norm_num, fun n hn he =>
        (hs ⟨n, mem_filter.mpr ⟨mem_range.mpr hn, he⟩⟩).elim⟩
  choose w hw hw' using h
  exact ⟨w, hw, fun n hn => hw' (c n) n hn rfl⟩

private theorem compare_cells [Fintype ι] [DecidableEq ι] (b : Fin p)
    (c : ℕ → ι) (f B : ℕ → ℝ) (hf : ∀ n < N, |f n| ≤ 1)
    (hc : ∀ n < N, ∀ m < N, c n = c m → f m - f n ≤ B n)
    (hv : variation N c b ≤ τ) :
    error N f b ≤ τ + (𝔼 n ∈ range N, B n) := by
  obtain ⟨w, hw, h⟩ := majorant c f hf
  have hu : (𝔼 i ∈ range (length N b), f (b.val + p * i)) ≤
      𝔼 i ∈ range (length N b), w (c (b.val + p * i)) :=
    expect_le_expect fun i hi => (h _ (lt_length.mp (mem_range.mp hi))).1
  have ht : (𝔼 n ∈ range N, w (c n)) - (𝔼 n ∈ range N, f n) ≤
      𝔼 n ∈ range N, B n := by
    rw [← expect_sub_distrib]
    refine expect_le_expect fun n hn => ?_
    obtain ⟨m, hm, he, hf⟩ := (h n (mem_range.mp hn)).2
    rw [hf]
    exact hc n (mem_range.mp hn) m hm he
  have hw' := (abs_le.mp ((error_weighted N c b w hw).trans hv)).2
  unfold error at hw' ⊢
  linarith only [hu, ht, hw']

/-- Deterministic cost of the mesh, trajectory cover, and endpoints. -/
def approximation (N Q J : ℕ) (r : ℝ) : ℝ :=
  Q * (1 / (J : ℝ) + r) + 2 * (Q * (1 / (J : ℝ) + 1 / (N : ℝ)))

variable {d : X → X → ℝ} {traj : ℕ → X} {y : ℕ → ι}

private theorem allowed_compare [Fintype ι] [DecidableEq ι]
    (hN : 0 < N) (hJ : 0 < J) (hr : 0 ≤ r) (cov : Cover N d traj y r)
    (b : Fin p) (hv : ∀ a : Fin Q, variation N (key N hJ y a) b ≤ τ)
    {F : ℕ → X → ℂ} (hF : Allowed N Q d F) :
    error N (fun n => (F n (traj n)).re) b ≤ τ + approximation N Q J r := by
  obtain ⟨hf, q, hq, hq', c, hc, hL⟩ := hF
  let a : Fin Q := ⟨q - 1, by omega⟩
  have ha : a.val + 1 = q := Nat.sub_add_cancel hq
  let f := fun n => (F n (traj n)).re
  have hf' (n : ℕ) (hn : n < N) : |f n| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hf n hn _)
  let A := Q * (1 / (J : ℝ) + r)
  let B (n : ℕ) := A + 2 * (if grid N hJ n ∈ boundaries N hJ c then (1 : ℝ) else 0)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB (n : ℕ) (hn : n < N) (m : ℕ) (hm : m < N)
      (he : key N hJ y a n = key N hJ y a m) : f m - f n ≤ B n := by
    unfold B
    split
    next =>
      linarith only [hA, (abs_le.mp (hf' n hn)).1, (abs_le.mp (hf' m hm)).2]
    next hg =>
      obtain ⟨hy, ht⟩ := Prod.mk.inj he
      obtain ⟨hmesh, hr'⟩ := Prod.mk.inj ht
      have hq' : n % q = m % q := by
        rw [← ha]
        exact congrArg Fin.val hr'
      have he' := agree_off_boundaries hJ c hc hn hm hmesh hg
      rw [mul_zero, add_zero]
      calc
        _ ≤ ‖F m (traj m) - F n (traj n)‖ :=
          Complex.re_le_norm (F m (traj m) - F n (traj n))
        _ ≤ _ := (hL m hm n hn he'.symm hq'.symm _ _).trans
          (mul_le_mul_of_nonneg_left
            (add_le_add (grid_width hJ hm hn hmesh.symm) (cov m hm n hn hy.symm))
            (Nat.cast_nonneg _))
  apply (compare_cells b _ f B hf' hB (hv a)).trans
  apply add_le_add le_rfl
  unfold B
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr hN.ne'), ← mul_expect]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (boundary_mass hN hJ c) (by norm_num))

/-- A simple upper bound on the total exceptional fraction. -/
def price (P N Q J C : ℕ) (τ : ℝ) : ℝ :=
  Q * ((C * ((J : ℝ) * Q)) * cost P N τ)

/-- A single set of exceptional lines works for all the test families.
Only the trajectory and the mesh are fixed in advance. -/
theorem comparison [Fintype ι] (hN : 0 < N) (hPN : 2 * P ≤ N)
    (hJ : 0 < J) (hτ : 0 < τ) (hr : 0 ≤ r) (cov : Cover N d traj y r) (Q : ℕ) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤ price P N Q J (Fintype.card ι) τ ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ F : ℕ → X → ℂ, Allowed N Q d F →
        (𝔼 i ∈ range (length N b), (F (b.val + p.val * i) (traj (b.val + p.val * i))).re) ≤
          (𝔼 n ∈ range N, (F n (traj n)).re) + (τ + approximation N Q J r) := by
  classical
  obtain ⟨E, he, hgood⟩ := simultaneous hN hPN (key (Q := Q) N hJ y) hτ
  refine ⟨E, ?_, fun p b hb F hF => ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, price] using he
  · have hu := allowed_compare hN hJ hr cov b (hgood p b hb) hF
    unfold error at hu
    exact (sub_le_iff_le_add'.mp hu)

theorem approximation_le (hJ : 0 < J) (hJN : J ≤ N)
    (hmesh : 20 * (Q : ℝ) ≤ ε * J) (hr : 4 * Q * r ≤ ε) :
    approximation N Q J r ≤ ε / 2 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hm : 20 * (Q * (1 / (J : ℝ))) ≤ ε := by
    rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ hJ']
    exact hmesh
  have ht := mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le hJ' (Nat.cast_le.mpr hJN)) (Nat.cast_nonneg Q)
  unfold approximation
  linarith only [hm, hr, ht]

/-- Base case of the local-to-global lift argument. When the kernel has
dimension zero, the fixed trajectory is the unique lift and every local
lift is its restriction. The inverse tolerance is 1/ε. -/
theorem zero_kernel [Fintype ι] (hPN : 2 * P ≤ N) (hε : 0 < ε)
    (hJ : 0 < J) (hJN : J ≤ N) (hmesh : 20 * (Q : ℝ) ≤ ε * J)
    (hr : 0 ≤ r) (hd : 4 * Q * r ≤ ε) (cov : Cover N d traj y r)
    (hcost : price P N Q J (Fintype.card ι) (ε / 2) ≤ ε) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤ ε ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ F : ℕ → X → ℂ, Allowed N Q d F →
        (𝔼 i ∈ range (length N b), (F (b.val + p.val * i) (traj (b.val + p.val * i))).re) ≤
          (𝔼 n ∈ range N, (F n (traj n)).re) + ε := by
  obtain ⟨E, he, h⟩ := comparison (hJ.trans_le hJN) hPN hJ (half_pos hε) hr cov Q
  exact ⟨E, he.trans hcost, fun p b hb F hF =>
    (h p b hb F hF).trans (add_le_add le_rfl
      ((add_le_add le_rfl (approximation_le hJ hJN hmesh hd)).trans_eq (add_halves _)))⟩

end Chowla.LocalSieve

end

open Finset Chowla.Law Chowla.Minimax
open scoped BigOperators
namespace Chowla.LocalSieve

variable {P N Q J H H₀ C : ℕ} {T : ℝ}

private theorem card_pos (hP : 200 ^ 4 ≤ P) : (0 : ℝ) < (primes P).card := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hc := Sieve.prime_count hP
  by_contra! h
  have he := le_antisymm h (Nat.cast_nonneg _)
  rw [he, mul_zero] at hc
  exact hp.not_ge hc

/-- The large sieve contribution per cell has order
log P / P + log P / H before thresholding. -/
theorem cost_bound (hP : 200 ^ 4 ≤ P) (hH : 0 < H) (hT : 0 < T) :
    cost P (P * H) (T⁻¹ / 2) ≤
      8192 * T ^ 2 * (Real.log P / P + Real.log P / H) := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hh : (0 : ℝ) < H := by exact_mod_cast hH
  have hc := card_pos hP
  have h₁ : 1 / ((primes P).card : ℝ) ≤ 8 * Real.log P / P := by
    rw [div_le_div_iff₀ hc hp, one_mul]
    exact Sieve.prime_count hP
  have h₂ : (0 : ℝ) ≤ Real.log P :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
  calc
    _ = ((512 + 1024 * ((P : ℝ) / H)) * T ^ 2) * (1 / ((primes P).card : ℝ)) := by
      rw [cost, Nat.cast_mul]
      field_simp
      ring
    _ ≤ ((512 + 1024 * ((P : ℝ) / H)) * T ^ 2) * (8 * Real.log P / P) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [mul_nonneg hh.le h₂]

theorem price_bound (hP : 200 ^ 4 ≤ P) (h₀ : 0 < H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hT : 0 < T) (Q J C : ℕ) :
    price P (P * H) Q J C (T⁻¹ / 2) ≤
      16384 * (Q : ℝ) ^ 2 * J * C * T ^ 2 * Real.log P / H₀ := by
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega) : (1 : ℝ) ≤ P)
  have h₀' : (0 : ℝ) < H₀ := by exact_mod_cast h₀
  have h₁ := div_le_div_of_nonneg_left hl h₀' (Nat.cast_le.mpr hp)
  have h₂ := div_le_div_of_nonneg_left hl h₀' (Nat.cast_le.mpr hh)
  have hc := (cost_bound hP (h₀.trans_le hh) hT).trans
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity))
  unfold price
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ C * ((J : ℝ) * Q)))
      (Nat.cast_nonneg Q)).trans_eq (by ring)

theorem price_small (hP : 200 ^ 4 ≤ P) (h₀ : 0 < H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hT : 0 < T) {C' : ℝ} (hC : (C : ℝ) ≤ C')
    (hs : 16384 * (Q : ℝ) ^ 2 * J * C' * T ^ 3 * Real.log P ≤ H₀) :
    price P (P * H) Q J C (T⁻¹ / 2) ≤ T⁻¹ := by
  apply (price_bound hP h₀ hp hh hT Q J C).trans
  rw [← one_div, div_le_div_iff₀ (by positivity) hT, one_mul]
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega) : (1 : ℝ) ≤ P)
  apply le_trans _ hs
  rw [mul_right_comm _ (Real.log P), mul_assoc _ (T ^ 2) T, ← pow_succ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity))
      (by positivity)) hl

/-- Sufficient numerical room when the trajectory has at most C cells
of diameter 1/(4QT). -/
def Room (P H₀ Q : ℕ) (C T : ℝ) : Prop :=
  524288 * (Q : ℝ) ^ 3 * C * T ^ 4 * Real.log P ≤ H₀

private theorem mesh_room (hP : 200 ^ 4 ≤ P) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    {C' : ℝ} (hC : 1 ≤ C') (hs : Room P H₀ Q C' T) :
    let J := ⌈20 * (Q : ℝ) * T⌉₊
    J ≤ H₀ ∧ 16384 * (Q : ℝ) ^ 2 * J * C' * T ^ 3 * Real.log P ≤ H₀ := by
  let J := ⌈20 * (Q : ℝ) * T⌉₊
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hc : 0 < C' := zero_lt_one.trans_le hC
  have hl : 1 ≤ Real.log P := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < P by omega))).mpr
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ P by omega))
  have hu : (J : ℝ) ≤ 32 * Q * T := by
    have hu' : (J : ℝ) < 20 * Q * T + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hu', one_le_mul_of_one_le_of_one_le hq hT]
  have he : 16384 * (Q : ℝ) ^ 2 * J * C' * T ^ 3 * Real.log P ≤ H₀ := by
    apply le_trans _ hs
    calc
      _ ≤ 16384 * (Q : ℝ) ^ 2 * (32 * Q * T) * C' * T ^ 3 * Real.log P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
            hc.le) (by positivity)) (zero_le_one.trans hl)
      _ = _ := by ring
  have h₁ : 1 ≤ 16384 * (Q : ℝ) ^ 2 * C' * T ^ 3 * Real.log P :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hq)) hC)
      (one_le_pow₀ hT)) hl
  have hj : (J : ℝ) ≤ H₀ := by
    linarith only [he, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg J)]
  exact ⟨Nat.cast_le.mp hj, he⟩

/-- The comparison statement for all admissible tests on a fixed path. -/
def Uniform {X : Type*} (P N Q : ℕ) (T : ℝ) (d : X → X → ℝ) (traj : ℕ → X) : Prop :=
  ∃ E : Exceptions (primes P), fraction (primes P).card E ≤ T⁻¹ ∧
    ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ F : ℕ → X → ℂ, Allowed N Q d F →
      (𝔼 i ∈ range (length N b), (F (b.val + p.val * i) (traj (b.val + p.val * i))).re) ≤
        (𝔼 n ∈ range N, (F n (traj n)).re) + T⁻¹

theorem uniform_of_cover {X ι : Type*} [Fintype ι] {d : X → X → ℝ} {traj : ℕ → X}
    {y : ℕ → ι} {C' : ℝ} (hP : 200 ^ 4 ≤ P) (h₀ : 2 ≤ H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hC : (Fintype.card ι : ℝ) ≤ C')
    (hs : Room P H₀ Q C' T)
    (cov : Cover (P * H) d traj y (1 / (4 * (Q : ℝ) * T))) :
    Uniform P (P * H) Q T d traj := by
  let J := ⌈20 * (Q : ℝ) * T⌉₊
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hq : 0 < Q := hQ
  have hj : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hC₀ : 1 ≤ C' := by
    have : Nonempty ι := ⟨y 0⟩
    exact le_trans (by exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)) hC
  obtain ⟨hJ, hb⟩ := mesh_room hP hQ hT hC₀ hs
  have h₁ : 2 * P ≤ P * H := (mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (h₀.trans hh))
  have h₂ : J ≤ P * H := hJ.trans (hp.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    h₁))
  have hmesh : 20 * (Q : ℝ) ≤ T⁻¹ * J := by
    rw [inv_mul_eq_div, le_div_iff₀ ht]
    exact Nat.le_ceil _
  exact zero_kernel h₁ (inv_pos.mpr ht) hj h₂ hmesh (by positivity)
    (by field_simp; exact le_rfl) cov (price_small hP (by omega) hp hh ht hC hb)

end Chowla.LocalSieve

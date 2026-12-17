/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Statements
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Affine Möbius correlations from affine Liouville correlations

An affine squarefree indicator can be approximated uniformly in the length of
the mean by a periodic indicator. For positive slope `a` and nonnegative
intercept `b`, the mean absolute error at cutoff `B ≥ 1` is at most
`(a + b) / B`. The proof counts all the omitted square divisors and uses
the injectivity of the form. Repeated insertions give the mixed result
`AffineChowla.mobius`.
-/

@[expose] public section

open Filter
open scoped Topology
namespace Chowla

/-- The real-valued Möbius function. -/
noncomputable def Mobius (n : ℕ) : ℝ := ArithmeticFunction.moebius n

/-- Orthogonality to every real periodic sequence. -/
def PeriodicOrthogonal (f : ℕ → ℝ) : Prop :=
  ∀ (c : ℕ → ℝ) (d : ℕ), 0 < d → Function.Periodic c d →
    Tendsto (fun N => mean N (fun n => c n * f n)) atTop (𝓝 0)

/-- The indicator of the squarefree integers. -/
noncomputable def squarefreeIndicator (n : ℕ) : ℝ :=
  if Squarefree n then 1 else 0

section MobiusProof

private def Avoids (B n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ B → ¬ p * p ∣ n

private noncomputable def mask (B n : ℕ) : ℝ := by
  classical
  exact if Avoids B n then 1 else 0

private theorem mask_periodic (B a b : ℕ) :
    Function.Periodic (fun n => mask B (a * n + b)) (B.factorial * B.factorial) := by
  intro n
  change mask B (a * (n + _) + b) = mask B (a * n + b)
  rw [Nat.mul_add, Nat.add_right_comm]
  let step := a * (B.factorial * B.factorial)
  have hequiv : Avoids B (a * n + b + step) ↔ Avoids B (a * n + b) := by
    have aux (p : ℕ) (hp : p.Prime) (h : p ≤ B) : p * p ∣ step := by
      have hpd := Nat.dvd_factorial hp.pos h
      exact dvd_mul_of_dvd_right (mul_dvd_mul hpd hpd) a
    constructor
    · intro h p hp hpB hd
      exact h p hp hpB ((Nat.dvd_add_iff_left (aux p hp hpB)).mp hd)
    · intro h p hp hpB hd
      exact h p hp hpB ((Nat.dvd_add_iff_left (aux p hp hpB)).mpr hd)
  change mask B (a * n + b + step) = _
  by_cases h : Avoids B (a * n + b)
  · rw [mask, mask, ite_eq_left (hequiv.mpr h), ite_eq_left h]
  · rw [mask, mask, ite_eq_right (mt hequiv.mp h), ite_eq_right h]

private theorem affine_le {i N : ℕ} (hi : i < N) (a b : ℕ) :
    a * (i + 1) + b ≤ (a + b) * N := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left a hi)
    (Nat.le_mul_of_pos_right b (by omega))

private theorem count_multiples {a : ℕ} (ha : 0 < a) (b N d : ℕ) :
    (∑ i ∈ Finset.range N, if d ∣ a * (i + 1) + b then (1 : ℝ) else 0)
      ≤ (↑((a + b) * N) : ℝ) / d := by
  rw [Finset.sum_boole]
  have cardLe :
      ((Finset.range N).filter (fun i => d ∣ a * (i + 1) + b)).card ≤
      ((Finset.range ((a + b) * N)).filter (fun j => d ∣ j + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun i => a * (i + 1) + b - 1)
    · intro i hi
      obtain ⟨hiN, hd⟩ := Finset.mem_filter.mp hi
      have h := affine_le (Finset.mem_range.mp hiN) a b
      have hpos : 0 < a * (i + 1) + b := by positivity
      dsimp only
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rwa [Nat.sub_add_cancel hpos]
    · intro i _ j _ h
      have hi : 0 < a * (i + 1) + b := by positivity
      have hj : 0 < a * (j + 1) + b := by positivity
      change a * (i + 1) + b - 1 = a * (j + 1) + b - 1 at h
      have he : a * (i + 1) + b = a * (j + 1) + b := by omega
      exact Nat.add_right_cancel (Nat.mul_left_cancel ha (Nat.add_right_cancel he))
  rw [Nat.card_multiples] at cardLe
  exact (Nat.cast_le.mpr cardLe).trans Nat.cast_div_le

/-- The telescope majorizes the tail without requiring a prime counting estimate. -/
private theorem tail_sum {B : ℕ} (hB : 0 < B) (M : ℕ) :
    (∑ j ∈ Finset.range M, (1 : ℝ) / (↑(B + j + 1) : ℝ) ^ 2) ≤ 1 / (B : ℝ) := by
  let u : ℕ → ℝ := fun j => 1 / (↑(B + j) : ℝ)
  have cmp (x : ℝ) (hx : 0 < x) : 1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
    field_simp
    linarith
  calc
    _ ≤ ∑ j ∈ Finset.range M, (u j - u (j + 1)) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [u, Nat.cast_add, Nat.cast_one, ← add_assoc]
      apply cmp
      positivity
    _ = u 0 - u M := Finset.sum_range_sub' u M
    _ ≤ 1 / (B : ℝ) := by
      have hu : 0 ≤ u M := by unfold u; positivity
      simpa [u] using sub_le_self (u 0) hu

private theorem mask_error {B y M : ℕ} (hy : 0 < y) (hM : y ≤ M) :
    |squarefreeIndicator y - mask B y| ≤
      ∑ j ∈ Finset.range M, if (B + j + 1) * (B + j + 1) ∣ y then (1 : ℝ) else 0 := by
  have hnonneg (j : ℕ) (_ : j ∈ Finset.range M) :
      0 ≤ if (B + j + 1) * (B + j + 1) ∣ y then (1 : ℝ) else 0 := by
    split <;> simp
  by_cases hs : Squarefree y
  · have hA : Avoids B y := fun p hp _ => Nat.squarefree_iff_prime_squarefree.mp hs p hp
    rw [squarefreeIndicator, ite_eq_left hs, mask, ite_eq_left hA, sub_self, abs_zero]
    exact Finset.sum_nonneg hnonneg
  rw [squarefreeIndicator, ite_eq_right hs, mask]
  by_cases hA : Avoids B y
  · rw [ite_eq_left hA, zero_sub, abs_neg, abs_one]
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, hd⟩ := hs
    have hlarge : B < p := lt_of_not_ge (fun h => hA p hp h hd)
    have hle : p ≤ M := (Nat.le_of_dvd hy (dvd_trans (dvd_mul_right p p) hd)).trans hM
    have hm : p - (B + 1) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have heq : B + (p - (B + 1)) + 1 = p := by omega
    have hh := Finset.single_le_sum hnonneg hm
    rwa [heq, ite_eq_left hd] at hh
  · rw [ite_eq_right hA, sub_self, abs_zero]
    exact Finset.sum_nonneg hnonneg

private theorem total_error {a B : ℕ} (ha : 0 < a) (hB : 0 < B) (b N : ℕ) :
    (∑ i ∈ Finset.range N, |squarefreeIndicator (a * (i + 1) + b) -
      mask B (a * (i + 1) + b)|) ≤ (↑((a + b) * N) : ℝ) / B := by
  let M := (a + b) * N
  calc
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
        if (B + j + 1) * (B + j + 1) ∣ a * (i + 1) + b then (1 : ℝ) else 0 := by
      exact Finset.sum_le_sum fun i hi =>
        mask_error (by positivity) (affine_le (Finset.mem_range.mp hi) a b)
    _ ≤ ∑ j ∈ Finset.range M, (M : ℝ) * (1 / (↑(B + j + 1) : ℝ) ^ 2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      simpa only [M, Nat.cast_mul, pow_two, mul_one_div] using
        count_multiples ha b N ((B + j + 1) * (B + j + 1))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa only [M, mul_one_div] using
        mul_le_mul_of_nonneg_left (tail_sum hB M) (Nat.cast_nonneg (α := ℝ) M)

private theorem periodic_bound {c : ℕ → ℝ} {d : ℕ} (hd : 0 < d)
    (hc : Function.Periodic c d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |c n| ≤ C := by
  refine ⟨∑ j ∈ Finset.range d, |c j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro n
  have h : c n = c (n % d) := by
    have h := hc.nsmul (n / d) (n % d)
    rwa [nsmul_eq_mul, Nat.cast_id, mul_comm (n / d), Nat.mod_add_div] at h
  rw [h]
  exact Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.mod_lt n hd))

private theorem weighted_error {c f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C) (hf : ∀ n, |f n| ≤ 1)
    {a B N : ℕ} (ha : 0 < a) (b : ℕ) (hB : 0 < B) (hN : 0 < N) :
    |mean N (fun n => c n * (f n * squarefreeIndicator (a * n + b))) -
      mean N (fun n => (c n * mask B (a * n + b)) * f n)| ≤
        C * (↑(a + b) : ℝ) / B := by
  let err := fun i => |squarefreeIndicator (a * (i + 1) + b) - mask B (a * (i + 1) + b)|
  unfold mean
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  have hN' : 0 < (N : ℝ) := by positivity
  apply (div_le_iff₀ hN').mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range N, C * err i := by
      apply Finset.sum_le_sum
      intro i _
      let n := i + 1
      let y := a * n + b
      change |c n * (f n * squarefreeIndicator y) - c n * mask B y * f n| ≤ _
      rw [show c n * (f n * squarefreeIndicator y) - c n * mask B y * f n =
         (c n * f n) * (squarefreeIndicator y - mask B y) by ring, abs_mul, abs_mul]
      have bound : |c n| * |f n| ≤ C := by
        simpa only [mul_one] using mul_le_mul (hc n) (hf n) (abs_nonneg _) hC
      exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)
    _ ≤ C * ((↑((a + b) * N) : ℝ) / B) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (total_error ha hB b N) hC
    _ = _ := by rw [Nat.cast_mul]; ring

private theorem squarefree_le_one (n : ℕ) : |squarefreeIndicator n| ≤ 1 := by
  unfold squarefreeIndicator
  split <;> simp

private theorem abs_l_le_one (n : ℕ) : |L n| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, L]
  · simp [L, ArithmeticFunction.liouville_apply hn, abs_pow]

private theorem bounded_mul {f g : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) :
    ∀ n, |f n * g n| ≤ 1 := by
  intro n
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul (hf n) (hg n) (abs_nonneg _) zero_le_one

private theorem bounded_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i n, |f i n| ≤ 1) : ∀ n, |∏ i ∈ s, f i n| ≤ 1 := by
  intro n
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hf i n

private theorem mobius_pow_odd {r : ℕ} (hr : Odd r) (n : ℕ) :
    Mobius n ^ r = L n * squarefreeIndicator n := by
  obtain ⟨m, rfl⟩ := hr.exists_bit1
  by_cases hs : Squarefree n
  · have hsq : Mobius n ^ 2 = 1 := by
      unfold Mobius
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
    rw [pow_succ, pow_mul, hsq, one_pow, one_mul, squarefreeIndicator, ite_eq_left hs, mul_one]
    simp only [Mobius, L, ArithmeticFunction.liouville_apply hs.ne_zero,
      ArithmeticFunction.moebius_apply_of_squarefree hs]
  · simp [Mobius, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs,
      squarefreeIndicator, hs]

private theorem mobius_pow_even {r : ℕ} (hr : Even r) (hpos : 0 < r) (n : ℕ) :
    Mobius n ^ r = squarefreeIndicator n := by
  by_cases hs : Squarefree n
  · have hsq : Mobius n ^ 2 = 1 := by
      unfold Mobius
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hr
    rw [pow_mul, hsq, one_pow, squarefreeIndicator, ite_eq_left hs]
  · simp [Mobius, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs,
      squarefreeIndicator, hs, zero_pow hpos.ne']

private theorem odd_replacements {k : ℕ} (a b : Fin k → ℕ) (s : Finset (Fin k))
    (r : Fin k → ℕ) (hr : ∀ i ∈ s, Odd (r i)) (n : ℕ) :
    (∏ i, if i ∈ s then Mobius (a i * n + b i) ^ r i else L (a i * n + b i)) =
      (∏ i, L (a i * n + b i)) * ∏ i ∈ s, squarefreeIndicator (a i * n + b i) := by
  calc
    _ = ∏ i, L (a i * n + b i) *
        (if i ∈ s then squarefreeIndicator (a i * n + b i) else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi, ite_eq_left hi, mobius_pow_odd (hr i hi)]
      · rw [ite_eq_right hi, ite_eq_right hi, mul_one]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]

end MobiusProof

/-- A squarefree restriction on any additional affine form preserves orthogonality.
The form may coincide with one already occurring in the sequence. -/
theorem PeriodicOrthogonal.mul_squarefree {f : ℕ → ℝ}
    (hf : PeriodicOrthogonal f) (hf1 : ∀ n, |f n| ≤ 1)
    {a : ℕ} (ha : 0 < a) (b : ℕ) :
    PeriodicOrthogonal (fun n => f n * squarefreeIndicator (a * n + b)) := by
  intro c d hd hc
  obtain ⟨C, hC, hc1⟩ := periodic_bound hd hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (max 0 (C * (↑(a + b) : ℝ) / (ε / 2)))
  obtain ⟨hB', hs⟩ := max_lt_iff.mp hB
  have hBnat : 0 < B := by exact_mod_cast hB'
  have hs' : C * (↑(a + b) : ℝ) / B < ε / 2 := by
    rw [div_lt_iff₀ hB', mul_comm (ε / 2)]
    exact (div_lt_iff₀ he).mp hs
  let D := B.factorial * B.factorial
  let g := fun n => c n * mask B (a * n + b)
  have hg : Function.Periodic g (D * d) := by
    have h₁ : Function.Periodic c (D * d) := by
      simpa only [nsmul_eq_mul, Nat.cast_id] using hc.nsmul D
    have h₂ : Function.Periodic (fun n => mask B (a * n + b)) (D * d) := by
      simpa only [nsmul_eq_mul, Nat.cast_id, D, mul_comm d] using (mask_periodic B a b).nsmul d
    exact h₁.mul h₂
  have hD : 0 < D := Nat.mul_pos (Nat.factorial_pos B) (Nat.factorial_pos B)
  have hlim := hf g (D * d) (Nat.mul_pos hD hd) hg
  filter_upwards [eventually_gt_atTop 0, Metric.tendsto_nhds.mp hlim (ε / 2) he] with N hN hnear
  rw [Real.dist_eq, sub_zero] at hnear ⊢
  let x := mean N (fun n => c n * (f n * squarefreeIndicator (a * n + b)))
  let y := mean N (fun n => g n * f n)
  have hxy : |x - y| < ε / 2 := (weighted_error hC hc1 hf1 ha b hBnat hN).trans_lt hs'
  calc
    |x| ≤ |x - y| + |y| := by simpa only [sub_add_cancel] using abs_add_le (x - y) y
    _ < ε := by linarith

/-- Squarefree restrictions on a finite family of positive-slope affine forms. -/
theorem PeriodicOrthogonal.mul_squarefree_prod {f : ℕ → ℝ}
    (hf : PeriodicOrthogonal f) (hf1 : ∀ n, |f n| ≤ 1)
    {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (ha : ∀ i, 0 < a i) :
    PeriodicOrthogonal (fun n => f n * ∏ i ∈ s, squarefreeIndicator (a i * n + b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | @insert i s hi ih =>
    have heq : (fun n => f n * ∏ j ∈ insert i s, squarefreeIndicator (a j * n + b j)) =
        (fun n => (f n * ∏ j ∈ s, squarefreeIndicator (a j * n + b j)) *
          squarefreeIndicator (a i * n + b i)) := by
      funext n
      rw [Finset.prod_insert hi]
      ring
    rw [heq]
    exact ih.mul_squarefree (bounded_mul hf1 (bounded_prod s
      (fun j n => squarefreeIndicator (a j * n + b j)) (fun _ _ => squarefree_le_one _)))
      (ha i) (b i)

/-- The mixed Möbius and Liouville form of ordinary Chowla.
Replace any subset of the original factors by odd powers of Möbius and
include positive even powers on any further affine forms. Only the original
forms have to be pairwise nonproportional. Intercepts are nonnegative. -/
theorem AffineChowla.mobius (h : AffineChowla) {k m : ℕ} (hk : 0 < k)
    (a b : Fin k → ℕ) (ha : ∀ i, 0 < a i)
    (hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i)
    (s : Finset (Fin k)) (r : Fin k → ℕ) (hr : ∀ i ∈ s, Odd (r i))
    (a' b' : Fin m → ℕ) (ha' : ∀ j, 0 < a' j)
    (e : Fin m → ℕ) (he : ∀ j, Even (e j)) (hepos : ∀ j, 0 < e j)
    (c : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (hc : Function.Periodic c d) :
    Tendsto (fun N => mean N (fun n => c n *
      (∏ i, if i ∈ s then Mobius (a i * n + b i) ^ r i else L (a i * n + b i)) *
      ∏ j, Mobius (a' j * n + b' j) ^ e j)) atTop (𝓝 0) := by
  let f := fun n => ∏ i, L (a i * n + b i)
  have hf : PeriodicOrthogonal f := h k hk a b ha hab
  have hf1 : ∀ n, |f n| ≤ 1 :=
    bounded_prod Finset.univ (fun i n => L (a i * n + b i)) (fun _ _ => abs_l_le_one _)
  let g := fun n => f n * ∏ i ∈ s, squarefreeIndicator (a i * n + b i)
  have hg : PeriodicOrthogonal g := hf.mul_squarefree_prod hf1 s a b ha
  have hg1 : ∀ n, |g n| ≤ 1 :=
    bounded_mul hf1 (bounded_prod s (fun i n => squarefreeIndicator (a i * n + b i))
      (fun _ _ => squarefree_le_one _))
  have hlast := hg.mul_squarefree_prod hg1 Finset.univ a' b' ha' c d hd hc
  have heq : (fun n => c n *
      (∏ i, if i ∈ s then Mobius (a i * n + b i) ^ r i else L (a i * n + b i)) *
      ∏ j, Mobius (a' j * n + b' j) ^ e j) =
      (fun n => c n * (g n * ∏ j, squarefreeIndicator (a' j * n + b' j))) := by
    funext n
    have heven : (∏ j, Mobius (a' j * n + b' j) ^ e j) =
        ∏ j, squarefreeIndicator (a' j * n + b' j) :=
      Finset.prod_congr rfl fun j _ => mobius_pow_even (he j) (hepos j) _
    rw [odd_replacements a b s r hr, heven, mul_assoc (c n)]
  rw [heq]
  exact hlast

/-- The all-Möbius special case. -/
theorem AffineChowla.all_mobius (h : AffineChowla) {k : ℕ} (hk : 0 < k)
    (a b : Fin k → ℕ) (ha : ∀ i, 0 < a i)
    (hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i)
    (c : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (hc : Function.Periodic c d) :
    Tendsto (fun N => mean N (fun n => c n *
      ∏ i, Mobius (a i * n + b i))) atTop (𝓝 0) := by
  simpa using h.mobius (m := 0) hk a b ha hab Finset.univ (fun _ => 1)
    (fun _ _ => odd_one) (fun _ => 1) (fun _ => 0) (fun _ => Nat.one_pos)
    (fun _ => 2) (fun _ => even_two) (fun _ => Nat.zero_lt_succ 1) c d hd hc

end Chowla

/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Join.CRT
public import LeanPool.OrdinaryChowla.Join.Measure
public import LeanPool.OrdinaryChowla.Witness.Iterate
public import LeanPool.OrdinaryChowla.Witness.Split

/-! # Boundary error when transferring row powers

The distribution of differences of two multiples differs from the
constant density on centered multiples by O((N/L)^2) in total variation
on the short window. Keeping the support factor at each step supplies
an extra N/L in the final estimate.
-/

@[expose] public section
noncomputable section

/-! ## The coprime step estimate on a cyclic group -/

section

open scoped BigOperators NNRat
open OAI.Erdos3

namespace Chowla.Witness

open Chowla.Join

variable {L P p q : ℕ} [NeZero L] {S : Finset ℕ}

/-- A cyclic direction sampled using multiples in canonical representatives. -/
def grid (L : ℕ) [NeZero L] (p : ℕ) : Dir (ZMod L) :=
  ⟨multiples L p, multiples_nonempty L p⟩

theorem shifted_crt (hP : 0 < P) (hL : 4 * P ≤ L)
    (hp : P ≤ p) (hp' : p < 2 * P) (hq : P ≤ q) (hq' : q < 2 * P)
    (hpq : p.Coprime q) (F : ZMod L → ℝ) (hF : ∀ x, |F x| ≤ 1) (b d : ZMod L) :
    (𝔼 a ∈ multiples L p, 𝔼 c ∈ multiples L q, F (d - c - (b - a))) ≤
      (𝔼 t, F t) + 32 * (P : ℝ) ^ 2 / L := by
  have h := crt_mean_sub hP hL hp hp' hq hq' hpq (fun t => (F (t + (d - b)) : ℂ))
    (fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hF _)
  have hr := (Complex.re_le_norm _).trans h
  simp only [Complex.sub_re, re_avg, Complex.ofReal_re] at hr
  have hshift : (𝔼 t, F (t + (d - b))) = 𝔼 t, F t :=
    Fintype.expect_equiv (Equiv.addRight (d - b)) _ _ (fun _ => rfl)
  rw [hshift] at hr
  refine le_trans (le_of_eq ?_) ((sub_le_iff_le_add'.mp hr))
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro c _
  congr 1
  abel

theorem coprime_mixing (hP : 0 < P) (hL : 4 * P ≤ L)
    (hband : ∀ i ∈ S, P ≤ i ∧ i < 2 * P)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.Coprime j) :
    Mixing S (grid L) (32 * (P : ℝ) ^ 2 / L) := by
  intro i hi j hj hne F hF
  obtain ⟨hi₁, hi₂⟩ := hband i hi
  obtain ⟨hj₁, hj₂⟩ := hband j hj
  simp only [pairs, grid, Finset.expect_product, step]
  rw [Finset.expect_comm]
  apply Finset.expect_le (multiples_nonempty L i)
  intro b _
  rw [← avg_cycle (multiples L j) (multiples L i) (multiples L j)]
  exact Finset.expect_le (multiples_nonempty L j) fun d _ =>
    shifted_crt hP hL hi₁ hi₂ hj₁ hj₂ (hc i hi j hj hne) F hF b d

/-- Concatenate all the local cyclic directions. The resulting Gowers
    order is exactly 2^s − 1. -/
theorem cyclic_join (hP : 0 < P) (hL : 4 * P ≤ L) (hS : S.Nonempty)
    (hband : ∀ i ∈ S, P ≤ i ∧ i < 2 * P)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.Coprime j)
    {s : ℕ} (hs : 0 < s) {f : ZMod L → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ S, box (List.replicate s (grid L p)) f) ^ (2 ^ depth s) ≤
      gowersNorm (2 ^ s - 1) f ^ (2 ^ (2 ^ s - 1)) +
        cost s * (32 * (P : ℝ) ^ 2 / L + 1 / S.card) :=
  (coprime_mixing hP hL hband hc).concat (by positivity) hS hs hf

end Chowla.Witness

end

/-! ## Two recursions for the local powers

The exact row expression and the box with sampled steps agree at order
zero. At higher orders their recursions differ only by the step weights
on the central window.
-/

section

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Join

namespace Chowla.Witness

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

/-- Sum of Gowers moments of the residue strands scaled by `p ^ s`. -/
def rowPower (s L : ℕ) [NeZero L] (p : ℕ) (f : ℤ → ℂ) : ℝ :=
  (p : ℝ) ^ s * ∑ a ∈ Finset.range p, (gowersMoment s (placed L (strand p a f))).re

/-- Box moment with the grid direction repeated in all coordinates. -/
def gridPower (s L : ℕ) [NeZero L] (p : ℕ) (f : ℤ → ℂ) : ℝ :=
  box (List.replicate s (grid L p)) (placed L f)

theorem power_zero (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) :
    gridPower 0 L p f = rowPower 0 L p f := by
  rw [gridPower, rowPower, List.replicate_zero, box_nil, pow_zero, one_mul,
    ← placed_zero_moment hf hL hp, gowersMoment, expect_re]

theorem rowPower_succ (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) (s : ℕ) :
    rowPower (s + 1) L p f = ∑ h ∈ short L N, ideal L p h *
      rowPower s L p (multiplicativeDerivative f h.valMinAbs) := by
  simp only [ideal, ite_mul, zero_mul]
  rw [← Finset.sum_filter, sum_short_multiples hL hp (fun t =>
    (p : ℝ) / L * rowPower s L p (multiplicativeDerivative f t))]
  unfold rowPower
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := scaled L N p)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [strand_moment_succ hf hL (Finset.mem_range.mp ha), ← Finset.mul_sum, ← Finset.mul_sum,
    pow_succ]
  ring

theorem box_zero {G : Type*} [AddCommGroup G] [Fintype G] (A : List (Dir G)) :
    box A (fun _ => 0) = 0 := by
  induction A with
  | nil => simp
  | cons Q A ih =>
    rw [box_cons]
    simp [derivative_zero, ih]

theorem gridPower_succ (hf : Supported N f) (hL : 10 * N ≤ L) (p s : ℕ) :
    gridPower (s + 1) L p f = ∑ h ∈ short L N, mu L p h *
      gridPower s L p (multiplicativeDerivative f h.valMinAbs) := by
  let A := List.replicate s (grid L p)
  let F := fun h => box A (multiplicativeDerivative (placed L f) h)
  unfold gridPower
  rw [List.replicate_succ, box_cons, pairs, Finset.expect_product]
  change (𝔼 a ∈ multiples L p, 𝔼 b ∈ multiples L p, F (b - a)) = _
  rw [mu_expect]
  have hzero (h : ZMod L) (_ : h ∈ Finset.univ) (hh : h ∉ short L N) :
      mu L p h * F h = 0 := by
    have hn : ¬ |h.valMinAbs| < (N : ℤ) := by simpa [short] using hh
    unfold F
    rw [placed_diff_zero hf hL hn, box_zero, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (short L N)) hzero]
  apply Finset.sum_congr rfl
  intro h hh
  unfold F
  rw [placed_derivative hf hL (Finset.mem_filter.mp hh).2]

end Chowla.Witness

end

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Join

namespace Chowla.Witness

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

theorem ideal_abs_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L) :
    (∑ h ∈ short L N, |ideal L p h|) ≤ 3 * ((N : ℝ) / L) := by
  refine le_trans (le_of_eq ?_) (ideal_mass hp hpn hl)
  apply Finset.sum_congr rfl
  intro h _
  exact abs_of_nonneg (by unfold ideal; split <;> positivity)

theorem mu_abs_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L) :
    (∑ h ∈ short L N, |mu L p h|) ≤ 103 * ((N : ℝ) / L) := by
  have hu : (N : ℝ) / L ≤ 1 := by
    rw [div_le_one (by exact_mod_cast NeZero.pos L)]
    exact_mod_cast (by omega : N ≤ L)
  calc
    _ ≤ ∑ h ∈ short L N, (|mu L p h - ideal L p h| + |ideal L p h|) := by
      apply Finset.sum_le_sum
      intro h _
      exact le_trans (le_of_eq (by rw [sub_add_cancel])) (abs_add_le _ _)
    _ ≤ 100 * ((N : ℝ) / L) ^ 2 + 3 * ((N : ℝ) / L) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (mu_distance hp hpn hl) (ideal_abs_mass hp hpn hl)
    _ ≤ _ := by nlinarith [show 0 ≤ (N : ℝ) / L by positivity]

omit [NeZero L] in
theorem abs_sum_weights {X : Type*} (A : Finset X) (w v : X → ℝ) {a b : ℝ}
    (ha : (∑ i ∈ A, |w i|) ≤ a) (hb : 0 ≤ b) (hv : ∀ i ∈ A, |v i| ≤ b) :
    |∑ i ∈ A, w i * v i| ≤ a * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv i hi) (abs_nonneg _)

theorem grid_bound (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) :
    |gridPower s L p f| ≤ 103 ^ s * ((N : ℝ) / L) ^ (s + 1) := by
  induction s generalizing f with
  | zero =>
    rw [gridPower, List.replicate_zero, box_nil, Fintype.expect_eq_sum_div_card, ZMod.card,
      placed_sum hf hl, abs_div, abs_of_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L), pow_zero, one_mul,
        pow_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (Complex.abs_re_le_norm _).trans (hu i)
      _ = N := by simp
  | succ s ih =>
    rw [gridPower_succ hf hl]
    refine le_trans (abs_sum_weights _ _ _ (mu_abs_mass hp hpn hl)
      (b := 103 ^ s * ((N : ℝ) / L) ^ (s + 1)) (by positivity) (fun h _ =>
        ih (support_derivative hf _) (multiplicativeDerivative_norm_le_one f hu _))) ?_
    rw [pow_succ 103, pow_succ _ (s + 1)]
    exact le_of_eq (by ring)

/-- Recursive allowance for boundary terms in comparing the cube averages. -/
def leakage : ℕ → ℝ
  | 0 => 0
  | s + 1 => 100 * 103 ^ s + 3 * leakage s

omit [NeZero L] in
theorem leakage_nonneg (s : ℕ) : 0 ≤ leakage s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => rw [leakage]; positivity

/-- Compare local row moments and the cyclic box at the same order. -/
theorem power_error (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) :
    |gridPower s L p f - rowPower s L p f| ≤ leakage s * ((N : ℝ) / L) ^ (s + 2) := by
  induction s generalizing f with
  | zero => simp only [power_zero hf hl hp, sub_self, abs_zero, leakage, zero_mul, le_refl]
  | succ s ih =>
    let g : ZMod L → ℝ := fun h => gridPower s L p (multiplicativeDerivative f h.valMinAbs)
    let r : ZMod L → ℝ := fun h => rowPower s L p (multiplicativeDerivative f h.valMinAbs)
    have he : gridPower (s + 1) L p f - rowPower (s + 1) L p f =
        (∑ h ∈ short L N, (mu L p h - ideal L p h) * g h) +
        ∑ h ∈ short L N, ideal L p h * (g h - r h) := by
      rw [gridPower_succ hf hl, rowPower_succ hf hl hp, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      unfold g r
      ring
    rw [he]
    have hn := leakage_nonneg s
    have h₁ := abs_sum_weights (short L N) (fun h => mu L p h - ideal L p h) g
      (mu_distance hp hpn hl) (b := 103 ^ s * ((N : ℝ) / L) ^ (s + 1)) (by positivity)
      (fun h _ => grid_bound hp hpn hl (support_derivative hf _)
        (multiplicativeDerivative_norm_le_one f hu _) s)
    have h₂ := abs_sum_weights (short L N) (ideal L p) (fun h => g h - r h)
      (ideal_abs_mass hp hpn hl) (b := leakage s * ((N : ℝ) / L) ^ (s + 2)) (by positivity)
      (fun h _ => ih (support_derivative hf _) (multiplicativeDerivative_norm_le_one f hu _))
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [leakage]
    exact le_of_eq (by ring)

end Chowla.Witness

/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.FixedK
public import LeanPool.RationalSlopeExponents.LongRows

/-! # Polynomial dependence on the number of slopes

A row of length z b against a polynomial of degree below b has z b+b
samples. The loss factor is 1+1/z. We set z at least four times the
number of variables and allow the log-height to grow as variables are
eliminated.
-/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Interpolation
open Slopes.Total Slopes.Dilation Slopes.Strips

variable {A : Finset ℚ} {f : ℚ → ℚ} {b n d h i z p : ℕ} {K : ℝ} {r : ℚ}

open Classical in
lemma long_nodes (r : ℚ) (hz : z + 1 ≤ 2 ^ p) (b : ℕ) :
    ∃ u : Fin (z * b + b) → ℤ,
      Function.Injective (fun i ↦ (u i : ℚ)) ∧
      (∀ i, (u i : ℚ) ≠ r) ∧
      ∀ i, |u i| ≤ 2 ^ (p + b) := by
  let f (i : Fin (z * b + b)) : ℤ := (i.val : ℤ) + 1
  have hp (i : Fin (z * b + b)) : 0 < (f i : ℚ) := by unfold f; positivity
  have hm (i : Fin (z * b + b)) : |f i| ≤ 2 ^ (p + b) := by
    unfold f
    rw [abs_of_pos (by positivity)]
    have hh : i.val + 1 ≤ 2 ^ (p + b) := by
      rw [pow_add]
      apply le_trans i.isLt
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul hz (Nat.lt_two_pow_self.le)
    exact_mod_cast hh
  have hi : Function.Injective (fun i ↦ (f i : ℚ)) := by
    intro i j he
    change (f i : ℚ) = (f j : ℚ) at he
    have hh : f i = f j := by exact_mod_cast he
    unfold f at hh
    exact Fin.ext (by omega)
  by_cases h : r ≤ 0
  · exact ⟨f, hi, fun i ↦ ne_of_gt (lt_of_le_of_lt h (hp i)), hm⟩
  refine ⟨fun i ↦ -f i, ?_, ?_, ?_⟩
  · intro i j he
    apply hi
    simpa using he
  · intro i
    rw [Int.cast_neg]
    linarith [hp i]
  · intro i
    simpa using hm i

open Classical in
/-- The budget for the interpolation induction over i remaining variable stages. -/
def fuel (z i h b p : ℕ) :=
  (z + 2 * i) * (16 * (h + 1) + 200 * i * (b * (p + b + 1)))

open Classical in
lemma fuel_next (hz : 0 < z) (hi : 2 * i ≤ z) (b h p : ℕ) :
    (fuel z i (h + b * (p + b + 1)) b p +
      (z * b + b + z * b) * (15 * (p + b) + 15 + 3)) * (z * b + b) ≤ fuel z (i + 1) h b p * (z *
        b) := by
  let F := b * (p + b + 1)
  let u := 16 * (h + F + 1) + 200 * i * F
  have hs : (z * b + b + z * b) * (15 * (p + b) + 15 + 3) ≤ 54 * z * F := by
    unfold F
    calc
      _ ≤ (3 * z * b) * (18 * (p + b + 1)) := by
        apply Nat.mul_le_mul
        · nlinarith
        · omega
      _ = _ := by ring
  have hu : (z + 2 * i) * (z + 1) ≤ (z + 2 * (i + 1)) * z := by linarith
  have hv : z + 1 ≤ z + 2 * (i + 1) := by omega
  have hw : 54 * z * F * (z + 1) ≤ (z + 2 * (i + 1)) * (184 * F) * z := by
    calc
      _ ≤ 54 * z * F * (z + 2 * (i + 1)) := Nat.mul_le_mul_left _ hv
      _ = (z + 2 * (i + 1)) * (54 * F) * z := by ring
      _ ≤ _ := by gcongr; norm_num
  unfold fuel
  change ((z + 2 * i) * u + _) * (z * b + b) ≤ (z + 2 * (i + 1)) * (16 * (h + 1) + 200 *
    (i + 1) * F) * (z * b)
  rw [show 16 * (h + 1) + 200 * (i + 1) * F = u + 184 * F by unfold u; ring]
  calc
    _ ≤ ((z + 2 * i) * u + 54 * z * F) * (z * b + b) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left hs _)
    _ = (((z + 2 * i) * (z + 1)) * u + 54 * z * F * (z + 1)) * b := by ring
    _ ≤ (((z + 2 * (i + 1)) * z) * u + (z + 2 * (i + 1)) * (184 * F) * z) * b := by gcongr
    _ = _ := by ring

open Classical in
lemma longer_pass (hA : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hb : 0 < b) (hr : Good A r (K ^ (b + 1))) (hf : Low b f)
    (hz : 0 < z) (hpp : z + 1 ≤ 2 ^ p) (hi : 2 * i ≤ z)
    (hx : ∀ u : ℤ, |u| ≤ 2 ^ (p + b) →
      Good A (f u) (K ^ (fuel z i (h + b * (p + b + 1)) b p))) :
    Good A (f r) (K ^ (fuel z (i + 1) h b p)) := by
  obtain ⟨u, hu, hn, hm⟩ := long_nodes r hpp b
  have hnode (j : Fin (z * b + b)) : Good A ((u j : ℚ) - r) (K ^ (15 * (p + b) + 15)) := by
    have ha := integer hA hk h1 (hm j)
    have ht := mult hA hk (negone hA hk h1) hr
    rw [neg_one_mul] at ht
    rw [sub_eq_add_neg]
    exact Good.raise hk (by omega) (Dilation.add hA hk h1 ha ht)
  exact interpolate_long hA hk h1 (by positivity) hf hu hn hnode (fun j ↦ hx _ (hm j))
    (fuel_next hz hi b h p)

open Classical in
lemma specialized {R : List ℚ} {a : ℕ → ℚ} (ha : ∀ i < b * b, Eval R (d - i) h (a i))
    {u v : ℤ} (hu : |u| ≤ 2 ^ (p + b)) (hv : |v| ≤ 2 ^ (p + b)) :
    Eval R d (h + b * (p + b + 1) + b * (p + b + 1)) (twoDigits a b u v) := by
  apply eval_at _ hu
  intro j hj
  apply eval_at _ hv
  intro i hi
  have he : j * b + i < b * b := by
    calc
      _ < j * b + b := Nat.add_lt_add_left hi _
      _ = (j + 1) * b := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right b hj
  exact grow_eval (ha _ he) (Nat.sub_le ..) le_rfl

open Classical in
theorem long_eval {R : List ℚ} {x : ℚ} (he : Eval R d h x) (hb : 0 < b) (hd : d < b * b)
    (hz : 0 < z) (hpp : z + 1 ≤ 2 ^ p) (hi : 4 * R.length ≤ z) :
    Bound R x (fuel z (2 * R.length) h b p) := by
  induction R generalizing h x with
  | nil =>
    rw [Eval] at he
    obtain ⟨a, ha, rfl⟩ := he
    intro A hA K hk h1 _
    apply Good.raise hk _ (integer hA hk h1 ha)
    simp only [fuel, List.length_nil, mul_zero, zero_mul, add_zero]
    nlinarith
  | cons r R ih =>
    obtain ⟨a, ha, rfl⟩ := expand_eval he hd
    intro A hA K hk h1 hg
    have hpow := bound_power r b R A hA K hk h1 hg
    have hr' : Good A r (K ^ (b + 1)) := (hg r (by simp)).mono (le_self_pow₀ hk (by omega))
    have hf : Low b (fun u ↦ twoDigits a b u r) :=
      low_poly (fun j ↦ poly r b (fun i ↦ a (j * b + i))) hb
    rw [List.length_cons] at hi ⊢
    rw [regroup, show 2 * (R.length + 1) = 2 * R.length + 1 + 1 by omega]
    apply longer_pass hA hk h1 hb hpow hf hz hpp (by omega)
    intro u hu
    have hu' : Low b (fun v ↦ twoDigits a b u v) := by
      simp_rw [transpose]
      exact low_poly _ hb
    apply longer_pass hA hk h1 hb hr' hu' hz hpp (by omega)
    intro v hv
    exact ih (specialized ha hu hv) (by omega) A hA K hk h1
      (fun t ht ↦ hg t (List.mem_cons_of_mem r ht))

end Slopes.Interpolation

namespace Slopes.Interpolation
open Slopes.Total Slopes.Dilation Slopes.Strips

variable {R : List ℚ} {s : ℚ} {k D : ℕ}

open Classical in
/-- The binary logarithmic bound used for coefficients in the interpolation cost. -/
def bits (k : ℕ) := Nat.log 2 (4 * k + 2) + 1
open Classical in
/-- The total shared sampling cost at complexity D with k additional slopes. -/
def rowBudget (k D : ℕ) :=
  (8 * k + 1) * (16 * (D + 1) + 400 * k * (D.sqrt + 1) * (bits k + (D.sqrt + 1) + 1))

open Classical in
lemma bits_spec (k : ℕ) : 4 * k + 1 + 1 ≤ 2 ^ bits k := by
  unfold bits
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4 * k + 2)).le

open Classical in
theorem polynomial_rows (he : Eval R D D s) :
    Bound R s (rowBudget R.length D) := by
  have hh := long_eval he (Nat.succ_pos _) (Nat.lt_succ_sqrt D)
    (Nat.succ_pos (4 * R.length)) (bits_spec R.length) (Nat.le_succ _)
  unfold rowBudget
  convert hh using 1
  unfold fuel
  simp only [Nat.succ_eq_add_one]
  ring

open Classical in
theorem ratio_rows (he : Ratio R s D) :
    Bound R s (2 * rowBudget R.length D) := by
  obtain ⟨x, y, hx, hy, hn, rfl⟩ := he
  intro A ha K hk h1 hr
  rw [two_mul]
  exact quotient ha hk hn (polynomial_rows hx A ha K hk h1 hr)
    (polynomial_rows hy A ha K hk h1 hr)

open Classical in
theorem row_gap (hc : Ratio R s D) :
    1 / (28 * (rowBudget R.length D : ℝ) + 8) ≤ 2 - SD R s := by
  have h := scalar_upper (ratio_rows hc)
  push_cast at h
  rw [le_sub_comm]
  convert h using 1
  congr 3
  ring

open Classical in
lemma budget_upper (k : ℕ) (hD : 0 < D) :
    28 * rowBudget k D + 8 ≤ 360000 * ((k + 1) ^ 2) * (bits k + 2) * D := by
  let b := D.sqrt + 1
  have hh : b * b ≤ 4 * D := by
    unfold b
    nlinarith [Nat.sqrt_le D, Nat.sqrt_le_self D]
  have hb : b ≤ 4 * D := by nlinarith
  have h1 : b * (bits k + b + 1) ≤ (bits k + 2) * (4 * D) := by
    linarith [Nat.mul_le_mul_left (bits k) hb]
  have h2 : 16 * (D + 1) + 400 * k * b * (bits k + b + 1) ≤ 1600 * (k + 1) * (bits k + 2) * D := by
    linarith [Nat.mul_le_mul_left (400 * k) h1, Nat.zero_le (bits k * D)]
  have h3 : rowBudget k D ≤ 12800 * (k + 1) ^ 2 * (bits k + 2) * D := by
    have hv : 8 * k + 1 ≤ 8 * (k + 1) := by omega
    unfold rowBudget
    apply (Nat.mul_le_mul hv h2).trans_eq
    ring
  have h4 : 0 < (k + 1) ^ 2 * (bits k + 2) * D := by positivity
  linarith

open Classical in
theorem uniform_gap (hc : PositiveComplexity R s D) :
    1 / (360000 * ((R.length : ℝ) + 1) ^ 2 * ((bits R.length : ℝ) + 2) * D) ≤ 2 - SD R s := by
  apply le_trans _ (row_gap hc.2.1)
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast budget_upper R.length hc.1

open Classical in
theorem uniform_lower (k : ℕ) (hD : 0 < D) :
    1 / (360000 * ((k : ℝ) + 1) ^ 2 * ((bits k : ℝ) + 2) * D) ≤ sInf (deficits k D) := by
  have hne : (deficits k D).Nonempty := by
    by_cases hk : k = 0
    · subst k
      exact ⟨_, [], _, dyadic hD, rfl⟩
    obtain ⟨z, hz⟩ := power_nonempty (show 0 < k by omega) hD
    exact ⟨z, power_subset k D hz⟩
  apply le_csInf hne
  rintro z ⟨R, s, hr, rfl⟩
  rw [← hr.length]
  exact uniform_gap hr.complexity

end Slopes.Interpolation

/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.WindowRules
public import LeanPool.SetsOfUniqueness.Abel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cells of frequencies and the multipliers of 5.2 (PROOF.md, 5.1, 5.2)

For `d > 0` the frequencies `n ∈ ℤ` are divided into cells: `cell d n` is the integer nearest to
`n d / 2π`, and every cell is an interval of integers (5.1). The second part, for
`Uniq/CellBounds.lean`, has the multipliers that turn `exp (i t) - 1` into `(i t) ^ ν exp (i t v)`
on `[-π, π]`, with their bounds, and the total variation of a sequence cut off to a cell (5.2).
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-! ### 5.1 The cells -/

/-- (5.1) The cell of `n`: the integer nearest to `n d / 2π`, with ties rounded away from `0`. -/
noncomputable def cell (d : ℝ) (n : ℤ) : ℤ :=
  n.sign * ⌊|(n : ℝ)| * d / (2 * Real.pi) + 1 / 2⌋

/-- The cells are symmetric: the cell of `-n` is minus the cell of `n`. -/
theorem cell_neg (d : ℝ) (n : ℤ) : cell d (-n) = -cell d n := by
  unfold cell; rw [Int.sign_neg]; push_cast; rw [abs_neg, neg_mul]

/-- For `n ≥ 0` the cell of `n` is `⌊n d / 2π + 1 / 2⌋`. -/
theorem cell_of_nonneg (d : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    cell d n = ⌊(n : ℝ) * d / (2 * Real.pi) + 1 / 2⌋ := by
  unfold cell
  rcases hn.eq_or_lt with rfl | h
  · simp; norm_num
  · rw [Int.sign_eq_one_of_pos h, one_mul, abs_of_nonneg (by exact_mod_cast hn)]

/-- If `j` is the cell of `n`, then `|n d - 2π j| ≤ π`: `n` is within `π / d` of `2π j / d`. -/
theorem cell_bound (d : ℝ) (n : ℤ) : |(n : ℝ) * d - 2 * Real.pi * cell d n| ≤ Real.pi := by
  have key : ∀ n : ℤ, 0 ≤ n → |(n : ℝ) * d - 2 * Real.pi * cell d n| ≤ Real.pi := by
    intro n hn
    rw [cell_of_nonneg d hn]
    set x := (n : ℝ) * d / (2 * Real.pi) with hx
    have h1 := Int.floor_le (x + 1 / 2)
    have h2 := Int.lt_floor_add_one (x + 1 / 2)
    have hpi := Real.pi_pos
    have e : (n : ℝ) * d = 2 * Real.pi * x := by rw [hx]; field_simp
    rw [e, ← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
    have : |x - ⌊x + 1 / 2⌋| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  rcases le_total 0 n with h | h
  · exact key n h
  · have := key (-n) (by omega)
    rw [cell_neg] at this
    push_cast at this
    rw [show -(n : ℝ) * d - 2 * Real.pi * -(cell d n : ℝ) =
      -((n : ℝ) * d - 2 * Real.pi * cell d n) by ring, abs_neg] at this
    exact this

/-- The cell of `n` does not decrease when `n` increases. -/
theorem cell_mono {d : ℝ} (hd : 0 < d) : Monotone (cell d) := by
  have hpi := Real.two_pi_pos
  have key : ∀ m n : ℤ, 0 ≤ m → m ≤ n → cell d m ≤ cell d n := by
    intro m n hm hmn
    rw [cell_of_nonneg d hm, cell_of_nonneg d (hm.trans hmn)]
    refine Int.floor_le_floor ?_
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    gcongr
  have c0 : cell d 0 = 0 := by simp [cell]
  intro m n hmn
  rcases le_total 0 m with hm | hm
  · exact key m n hm hmn
  · rcases le_total 0 n with hn | hn
    · have h1 := key 0 n le_rfl hn
      have h2 := key 0 (-m) le_rfl (by omega)
      rw [cell_neg] at h2
      rw [c0] at h1 h2
      omega
    · have := key (-n) (-m) (by omega) (by omega)
      rw [cell_neg, cell_neg] at this
      omega

/-- Every cell is an interval `p ≤ n ≤ q` of integers, possibly empty. -/
theorem exists_fibre {d : ℝ} (hd : 0 < d) (j : ℤ) :
    ∃ p q : ℤ, ∀ n, cell d n = j ↔ p ≤ n ∧ n ≤ q := by
  classical
  set T := (Finset.Icc ⌈(2 * Real.pi * j - Real.pi) / d⌉ ⌊(2 * Real.pi * j + Real.pi) / d⌋).filter
    fun n => cell d n = j with hT
  have hmem : ∀ n, n ∈ T ↔ cell d n = j := by
    intro n
    rw [hT, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have := abs_le.mp (cell_bound d n)
    rw [h] at this
    exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hd).mpr (by linarith)),
      Int.le_floor.mpr ((le_div_iff₀ hd).mpr (by linarith))⟩
  rcases T.eq_empty_or_nonempty with h | h
  · refine ⟨1, 0, fun n => ⟨fun hn => ?_, fun hn => by omega⟩⟩
    have := (hmem n).mpr hn
    rw [h] at this; simp at this
  · refine ⟨T.min' h, T.max' h, fun n => ⟨fun hn => ?_, fun hn => ?_⟩⟩
    · exact ⟨T.min'_le n ((hmem n).mpr hn), T.le_max' n ((hmem n).mpr hn)⟩
    · have h1 := (hmem _).mp (T.min'_mem h)
      have h2 := (hmem _).mp (T.max'_mem h)
      have h3 := cell_mono hd hn.1
      have h4 := cell_mono hd hn.2
      omega

/-! ### 5.2 The multipliers -/

/-- The function `E(t) = ∫₀¹ exp (i τ t) dτ` of (5.2). -/
noncomputable def EE (t : ℝ) : ℂ := ∫ τ in (0 : ℝ)..1, Complex.exp ((Complex.I * t) * τ)

/-- The integral in closed form: `E(t) i t = exp (i t) - 1`. -/
theorem EE_mul (t : ℝ) : EE t * (Complex.I * t) = Complex.exp (Complex.I * t) - 1 := by
  by_cases h : t = 0
  · subst h; simp
  · have hc : Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    unfold EE
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    exact div_mul_cancel₀ _ hc

/-- `|E(t)| ≥ 1 / 2` for `|t| ≤ π`. -/
theorem EE_lower {t : ℝ} (h : |t| ≤ Real.pi) : 1 / 2 ≤ ‖EE t‖ := by
  by_cases h0 : t = 0
  · subst h0; unfold EE; simp; norm_num
  · have h1 : ‖EE t‖ * |t| = ‖2 * Real.sin (t / 2)‖ := by
      rw [← Complex.norm_exp_I_mul_ofReal_sub_one, ← EE_mul, norm_mul, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : 2 / Real.pi * |t / 2| ≤ |Real.sin (t / 2)| :=
      Real.mul_abs_le_abs_sin (by rw [abs_div, abs_two]; linarith)
    have h3 : 0 < |t| := abs_pos.mpr h0
    have h4 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two] at h1
    rw [abs_div, abs_two] at h2
    have h5 : 1 / 2 * |t| ≤ ‖EE t‖ * |t| := by
      rw [h1]
      have : 1 / 2 * (|t| / 2) ≤ 2 / Real.pi * (|t| / 2) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      linarith
    exact le_of_mul_le_mul_right h5 h3

/-- The function `x ↦ exp (i x)` is Lipschitz with constant `1`. -/
theorem norm_exp_sub_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [this, norm_mul, mul_comm Complex.I (y : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The function `E` is Lipschitz with constant `1`. -/
theorem EE_lip (t t' : ℝ) : ‖EE t - EE t'‖ ≤ |t - t'| := by
  unfold EE
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := |t - t'|)
    (f := fun τ : ℝ => Complex.exp ((Complex.I * t) * τ) - Complex.exp ((Complex.I * t') * τ)) ?_
  · simpa using this
  · intro τ hτ
    rw [uIoc_of_le zero_le_one] at hτ
    have h1 := norm_exp_sub_le (t * τ) (t' * τ)
    push_cast at h1
    rw [← mul_assoc, ← mul_assoc] at h1
    refine h1.trans ?_
    rw [← sub_mul, abs_mul, abs_of_pos hτ.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hτ.2

/-- The multipliers of (5.2), for `|v| ≤ 1` and `ν = 1, 2`: a function `g` such that
`g(t) (exp (i t) - 1) = (i t) ^ ν exp (i t v)` on `[-π, π]`, where `g` is at most `8` and has the
Lipschitz constant `26`. -/
theorem mult_bounds (v : ℝ) (hv : |v| ≤ 1) (ν : ℕ) (hν : ν = 1 ∨ ν = 2) :
    ∃ g : ℝ → ℂ, (∀ t, |t| ≤ Real.pi → g t * (Complex.exp (Complex.I * t) - 1) =
        (Complex.I * t) ^ ν * Complex.exp (Complex.I * (t * v))) ∧
      (∀ t, |t| ≤ Real.pi → ‖g t‖ ≤ 8) ∧
      ∀ t t', |t| ≤ Real.pi → |t'| ≤ Real.pi → ‖g t - g t'‖ ≤ 26 * |t - t'| := by
  have hpi := Real.pi_le_four
  have ne : ∀ t : ℝ, |t| ≤ Real.pi → EE t ≠ 0 := fun t ht h => by
    have := EE_lower ht; rw [h, norm_zero] at this; norm_num at this
  have inv_le : ∀ t : ℝ, |t| ≤ Real.pi → ‖(EE t)⁻¹‖ ≤ 2 := fun t ht => by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [EE_lower ht])
  let g1 : ℝ → ℂ := fun t => (EE t)⁻¹ * Complex.exp (Complex.I * ((t * v : ℝ) : ℂ))
  have nexp : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := fun x => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
  have b1 : ∀ t, |t| ≤ Real.pi → ‖g1 t‖ ≤ 2 := fun t ht => by
    simp only [g1]; rw [norm_mul, nexp, mul_one]; exact inv_le t ht
  have l1 : ∀ t t', |t| ≤ Real.pi → |t'| ≤ Real.pi → ‖g1 t - g1 t'‖ ≤ 6 * |t - t'| := by
    intro t t' ht ht'
    have e : g1 t - g1 t' = ((EE t)⁻¹ * (EE t')⁻¹ * (EE t' - EE t)) *
        Complex.exp (Complex.I * ((t * v : ℝ) : ℂ)) +
        (EE t')⁻¹ * (Complex.exp (Complex.I * ((t * v : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((t' * v : ℝ) : ℂ))) := by
      simp only [g1]
      have := ne t ht; have := ne t' ht'
      field_simp; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, nexp, mul_one]
    have a1 := EE_lip t' t
    rw [abs_sub_comm] at a1
    have a2 : ‖Complex.exp (Complex.I * ((t * v : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((t' * v : ℝ) : ℂ))‖ ≤ |t - t'| := by
      refine (norm_exp_sub_le _ _).trans ?_
      rw [← sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hv
    calc _ ≤ 2 * 2 * |t - t'| + 2 * |t - t'| := by
          have := inv_le t ht; have := inv_le t' ht'
          gcongr
      _ = _ := by ring
  have m1 : ∀ t, |t| ≤ Real.pi → g1 t * (Complex.exp (Complex.I * t) - 1) =
      (Complex.I * t) * Complex.exp (Complex.I * (t * v)) := fun t ht => by
    simp only [g1]; rw [← EE_mul]
    have := ne t ht
    push_cast; field_simp
  rcases hν with rfl | rfl
  · exact ⟨g1, fun t ht => by rw [m1 t ht, pow_one], fun t ht => (b1 t ht).trans (by norm_num),
      fun t t' ht ht' => (l1 t t' ht ht').trans (by nlinarith [abs_nonneg (t - t')])⟩
  · have nIt : ∀ t : ℝ, ‖Complex.I * (t : ℂ)‖ = |t| := fun t => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨fun t => (Complex.I * t) * g1 t, fun t ht => ?_, fun t ht => ?_, fun t t' ht ht' => ?_⟩
    · simp only []
      rw [mul_assoc, m1 t ht]; ring
    · simp only []
      rw [norm_mul, nIt]
      calc _ ≤ 4 * 2 := mul_le_mul (ht.trans hpi) (b1 t ht) (norm_nonneg _) (by norm_num)
        _ = 8 := by norm_num
    · simp only []
      have e : Complex.I * (t : ℂ) * g1 t - Complex.I * (t' : ℂ) * g1 t' =
          (Complex.I * ((t - t' : ℝ) : ℂ)) * g1 t + (Complex.I * (t' : ℂ)) * (g1 t - g1 t') := by
        push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (Complex.I * _) (g1 t), norm_mul (Complex.I * _) (g1 t - g1 t'), nIt, nIt]
      calc _ ≤ |t - t'| * 2 + 4 * (6 * |t - t'|) := by
            have := b1 t ht; have := l1 t t' ht ht'; have := ht'.trans hpi
            gcongr
        _ = _ := by ring

/-- Let `|g| ≤ K` for `p ≤ n ≤ q`, with consecutive differences at most `η`. Cut off to this
interval, `g` has total variation `≤ 2 K + (q - p) η` and `ℓ¹` norm `≤ (q - p + 1) K`. -/
theorem cut_sums (g : ℤ → ℂ) (p q : ℤ) (hpq : p ≤ q) (K η : ℝ) (hη : 0 ≤ η)
    (h1 : ∀ n, p ≤ n → n ≤ q → ‖g n‖ ≤ K)
    (h2 : ∀ n, p ≤ n → n < q → ‖g (n + 1) - g n‖ ≤ η) (s : Finset ℤ) :
    (∑ n ∈ s, ‖(if p ≤ n + 1 ∧ n + 1 ≤ q then g (n + 1) else 0) -
      (if p ≤ n ∧ n ≤ q then g n else 0)‖ ≤ 2 * K + (q - p) * η) ∧
    ∑ n ∈ s, ‖(if p ≤ n ∧ n ≤ q then g n else 0)‖ ≤ (q - p + 1) * K := by
  classical
  have hK : 0 ≤ K := (norm_nonneg _).trans (h1 p le_rfl hpq)
  have hcard : ((Finset.Icc p q).card : ℝ) = q - p + 1 := by
    rw [Int.card_Icc]
    have : ((q + 1 - p).toNat : ℤ) = q + 1 - p := Int.toNat_of_nonneg (by omega)
    have : (((q + 1 - p).toNat : ℤ) : ℝ) = ((q + 1 - p : ℤ) : ℝ) := by rw [this]
    push_cast at this; rw [this]; ring
  have hcard' : ((Finset.Ico p q).card : ℝ) = q - p := by
    rw [Int.card_Ico]
    have : ((q - p).toNat : ℤ) = q - p := Int.toNat_of_nonneg (by omega)
    have : (((q - p).toNat : ℤ) : ℝ) = ((q - p : ℤ) : ℝ) := by rw [this]
    push_cast at this; exact this
  have ind : ∀ (t : Finset ℤ) (c : ℝ), 0 ≤ c → ∑ n ∈ s, (if n ∈ t then c else 0) ≤ t.card * c := by
    intro t c hc
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hc
    exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
  constructor
  · have pt : ∀ n ∈ s, ‖(if p ≤ n + 1 ∧ n + 1 ≤ q then g (n + 1) else 0) -
        (if p ≤ n ∧ n ≤ q then g n else 0)‖ ≤ (if n ∈ ({p - 1} : Finset ℤ) then K else 0) +
          (if n ∈ ({q} : Finset ℤ) then K else 0) + (if n ∈ Finset.Ico p q then η else 0) := by
      intro n _
      simp only [Finset.mem_singleton, Finset.mem_Ico]
      by_cases c1 : p ≤ n + 1 ∧ n + 1 ≤ q
      · by_cases c2 : p ≤ n ∧ n ≤ q
        · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
          simpa using h2 n (by omega) (by omega)
        · rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
          simpa using h1 (n + 1) c1.1 c1.2
      · by_cases c2 : p ≤ n ∧ n ≤ q
        · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right (by omega)]
          simpa using h1 n c2.1 c2.2
        · rw [ite_eq_right c1, ite_eq_right c2]
          simp only [sub_zero, norm_zero]
          split_ifs <;> positivity
    refine (Finset.sum_le_sum pt).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have a1 := ind {p - 1} K hK
    have a2 := ind {q} K hK
    have a3 := ind (Finset.Ico p q) η hη
    rw [Finset.card_singleton, Nat.cast_one, one_mul] at a1 a2
    rw [hcard'] at a3
    linarith
  · have pt : ∀ n ∈ s, ‖(if p ≤ n ∧ n ≤ q then g n else 0)‖ ≤
        (if n ∈ Finset.Icc p q then K else 0) := by
      intro n _
      by_cases c2 : p ≤ n ∧ n ≤ q
      · rw [ite_eq_left c2, ite_eq_left (Finset.mem_Icc.mpr c2)]; exact h1 n c2.1 c2.2
      · rw [ite_eq_right c2, norm_zero]; split_ifs <;> positivity
    refine (Finset.sum_le_sum pt).trans ?_
    have := ind (Finset.Icc p q) K hK
    rwa [hcard] at this

end Uniq

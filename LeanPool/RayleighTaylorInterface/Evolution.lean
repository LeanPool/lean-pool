/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RayleighTaylorInterface.Basic

/-! # Rayleigh-Taylor interface: evolution

A squared-wavenumber ramp crosses the cutoff in
finite steps and stays past it: the margin falls
by exactly the declared increment each step,
turns negative at the crossing, and accumulated
margin has an exact quadratic closed form. A
width ramp crosses the elimination threshold in
finite steps and stays stable. Amplitude
multiplies by a declared step factor: growth
past every target, decay below every tolerance.
Candidate only, no added numbers, declared inputs
only. Greg D. Partin C19 credited distinctly in
the card and formalization, not a coauthor, no
C19 result used.
-/

namespace LeanPool.RayleighTaylorInterface

public section

theorem uRamp_closed (u0 d : Rat) (n : Nat) :
    uRamp u0 d n = u0 + n * d := rfl

theorem widthRamp_closed (s0 d : Rat) (n : Nat) :
    widthRamp s0 d n = s0 + n * d := rfl

theorem uRamp_step (u0 d : Rat) (n : Nat) :
    uRamp u0 d (n + 1) = uRamp u0 d n + d := by
  rw [uRamp_def, uRamp_def]
  have hcast : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  rw [hcast]
  grind

theorem widthRamp_step (s0 d : Rat) (n : Nat) :
    widthRamp s0 d (n + 1) = widthRamp s0 d n + d := by
  rw [widthRamp_def, widthRamp_def]
  have hcast : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  rw [hcast]
  grind

theorem ramp_crossing {x0 d bound : Rat}
    (hd : 0 < d) :
    ∃ n : Nat, bound < x0 + n * d
      ∧ ∀ m : Nat, n ≤ m → bound < x0 + m * d := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((bound - x0) / d)
  refine ⟨n, ?_, ?_⟩
  · have h2 : bound - x0 < n * d := by
      have h3 := (Rat.div_lt_iff hd).mp hn
      grind
    grind
  · intro m hm
    have h2 : bound - x0 < n * d := by
      have h3 := (Rat.div_lt_iff hd).mp hn
      grind
    have hcast : (n : Rat) ≤ m := by
      obtain ⟨dd, rfl⟩ := Nat.le.dest hm
      simp
      have hnn := nat_cast_nonneg dd
      grind
    have hp : n * d ≤ m * d :=
      Rat.mul_le_mul_of_nonneg_right hcast (by grind)
    grind

theorem uRamp_crossing {u0 d bound : Rat}
    (hd : 0 < d) :
    ∃ n : Nat, bound < uRamp u0 d n
      ∧ ∀ m : Nat, n ≤ m → bound < uRamp u0 d m := by
  obtain ⟨n, hn, hm⟩ := ramp_crossing (x0 := u0) hd
  exact ⟨n, hn, hm⟩

theorem widthRamp_crossing {s0 d bound : Rat}
    (hd : 0 < d) :
    ∃ n : Nat, bound < widthRamp s0 d n
      ∧ ∀ m : Nat, n ≤ m → bound < widthRamp s0 d m := by
  obtain ⟨n, hn, hm⟩ := ramp_crossing (x0 := s0) hd
  exact ⟨n, hn, hm⟩

theorem ampIter_closed (a0 f : Rat) (n : Nat) :
    ampIter a0 f n = a0 * f ^ n := by
  induction n with
  | zero =>
    show a0 = a0 * f ^ 0
    grind
  | succ k ih =>
    show ampIter a0 f k * f = a0 * f ^ (k + 1)
    rw [ih]
    have hpow : f ^ (k + 1) = f ^ k * f :=
      Rat.pow_succ f k
    rw [hpow]
    grind

theorem ampIter_pos {a0 f : Rat}
    (ha : 0 < a0) (hf : 0 < f) (n : Nat) :
    0 < ampIter a0 f n := by
  induction n with
  | zero => exact ha
  | succ k ih =>
    show 0 < ampIter a0 f k * f
    exact Rat.mul_pos ih hf

theorem pow_ge_one_add {f : Rat} (hf : 1 < f)
    (n : Nat) :
    1 + n * (f - 1) ≤ f ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    have hpow : f ^ (k + 1) = f ^ k * f :=
      Rat.pow_succ f k
    rw [hcast, hpow]
    have hknn := nat_cast_nonneg k
    have hp : 0 ≤ (k : Rat) * (f - 1) * (f - 1) := by
      apply Rat.mul_nonneg _ (by grind)
      exact Rat.mul_nonneg hknn (by grind)
    have key : (1 + (k : Rat) * (f - 1)) * f
        ≤ f ^ k * f :=
      Rat.mul_le_mul_of_nonneg_right ih (by grind)
    grind

theorem amp_growth_exceeds {a0 f target : Rat}
    (ha : 0 < a0) (hf : 1 < f) :
    ∃ n : Nat, target < ampIter a0 f n := by
  obtain ⟨n, hn⟩ := ramp_crossing
    (x0 := a0) (d := a0 * (f - 1))
    (bound := target)
    (Rat.mul_pos ha (by grind))
  refine ⟨n, ?_⟩
  have hpow := pow_ge_one_add hf n
  have hknn := nat_cast_nonneg n
  rw [ampIter_closed]
  have key : a0 * (1 + n * (f - 1)) ≤ a0 * f ^ n :=
    Rat.mul_le_mul_of_nonneg_left hpow (by grind)
  grind

theorem pow_mul_pow_inv {f : Rat} (hf : f ≠ 0)
    (n : Nat) :
    f ^ n * (f⁻¹) ^ n = 1 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h1 : f ^ (k + 1) = f ^ k * f :=
      Rat.pow_succ f k
    have h2 : (f⁻¹) ^ (k + 1) = (f⁻¹) ^ k * f⁻¹ :=
      Rat.pow_succ (f⁻¹) k
    rw [h1, h2]
    have h3 : f * f⁻¹ = 1 := by grind
    grind

theorem amp_decay_below {a0 f tol : Rat}
    (ha : 0 < a0) (hf0 : 0 < f) (hf1 : f < 1)
    (htol : 0 < tol) :
    ∃ n : Nat, ampIter a0 f n < tol := by
  have hinv : 1 < f⁻¹ := by
    have hfinv : f⁻¹ = 1 / f := by grind
    rw [hfinv, lt_div_iff_of_pos hf0]
    grind
  obtain ⟨n, hn⟩ := amp_growth_exceeds
    (a0 := (1 : Rat)) (f := f⁻¹)
    (target := a0 / tol) (by grind) hinv
  refine ⟨n, ?_⟩
  rw [ampIter_closed] at hn
  rw [ampIter_closed]
  have hprod := pow_mul_pow_inv (f := f) (by grind) n
  have hpowpos : 0 < f ^ n := by
    have h := ampIter_pos ha hf0 n
    rw [ampIter_closed] at h
    by_cases hc : 0 < f ^ n
    · exact hc
    · have hp : a0 * f ^ n ≤ 0 := by
        by_cases he : f ^ n = 0
        · rw [he]; grind
        · have hp2 : 0 < a0 * (-(f ^ n)) :=
            Rat.mul_pos ha (by grind)
          grind
      grind
  have h2 : a0 / tol < (f⁻¹) ^ n := by grind
  have h3 : a0 < tol * (f⁻¹) ^ n := by
    rw [div_lt_iff_of_pos htol] at h2
    grind
  have h4 : a0 * f ^ n < tol := by
    have key : (a0 * f ^ n) * (f⁻¹) ^ n
        < tol * (f⁻¹) ^ n := by
      have h5 : a0 * (f ^ n * (f⁻¹) ^ n)
          < tol * (f⁻¹) ^ n := by
        rw [hprod]
        grind
      grind
    by_cases hc : a0 * f ^ n < tol
    · exact hc
    · have hge : tol ≤ a0 * f ^ n := by grind
      have hpos2 : 0 < (f⁻¹) ^ n := by
        have h := ampIter_pos (a0 := (1 : Rat))
          (f := f⁻¹) (by grind) (by grind) n
        rw [ampIter_closed] at h
        grind
      have hle : tol * (f⁻¹) ^ n
          ≤ (a0 * f ^ n) * (f⁻¹) ^ n :=
        Rat.mul_le_mul_of_nonneg_right hge (by grind)
      grind
  exact h4

theorem marginSum_closed
    (h l g T H sigma u0 d : Rat) (n : Nat) :
    2 * marginSum h l g T H sigma u0 d n
      = 2 * n * (critKsq h l g T H sigma - u0)
        - d * n * ((n : Rat) - 1) := by
  induction n with
  | zero =>
    show 2 * (0 : Rat)
      = 2 * ((0 : Nat) : Rat)
          * (critKsq h l g T H sigma - u0)
        - d * ((0 : Nat) : Rat)
          * (((0 : Nat) : Rat) - 1)
    grind
  | succ k ih =>
    show 2 * (marginSum h l g T H sigma u0 d k
        + (critKsq h l g T H sigma - uRamp u0 d k))
      = 2 * ((k + 1 : Nat) : Rat)
          * (critKsq h l g T H sigma - u0)
        - d * ((k + 1 : Nat) : Rat)
          * (((k + 1 : Nat) : Rat) - 1)
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast, uRamp_def]
    grind

theorem evolution_closed_form
    {h l g T H sigma k s0 d u0 du a0 f : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (_hs : 0 < sigma) (hk : 0 < k)
    (hs0 : 0 < s0) (hd : 0 < d) (hdu : 0 < du)
    (ha0 : 0 < a0) (hf : 0 < f) :
    (∃ n : Nat, critKsq h l g T H sigma < uRamp u0 du n
      ∧ ∀ m : Nat, n ≤ m
        → critKsq h l g T H sigma < uRamp u0 du m)
      ∧ (∃ n : Nat,
          H * (sharpBuoy h l g / (T * k * k) - 1)
            < widthRamp s0 d n
          ∧ ∀ m : Nat, n ≤ m
            → growthSq h l g T H (widthRamp s0 d m) k
              < 0)
      ∧ (∀ n : Nat, ampIter a0 f n = a0 * f ^ n)
      ∧ (∀ n : Nat, 0 < ampIter a0 f n)
      ∧ (∀ n : Nat,
          uRamp u0 du (n + 1) = uRamp u0 du n + du) := by
  refine ⟨uRamp_crossing hdu, ?_,
    fun n => ampIter_closed a0 f n,
    fun n => ampIter_pos ha0 hf n,
    fun n => uRamp_step u0 du n⟩
  obtain ⟨n, hn, hm⟩ := widthRamp_crossing
    (s0 := s0) (d := d)
    (bound := H * (sharpBuoy h l g / (T * k * k) - 1)) hd
  refine ⟨n, hn, fun m hnm => ?_⟩
  have hwm : 0 < widthRamp s0 d m := by
    rw [widthRamp_def]
    have hcast := nat_cast_nonneg m
    have hp : 0 ≤ (m : Rat) * d :=
      Rat.mul_nonneg hcast (by grind)
    grind
  exact (growthSq_neg_iff_width_gt hh hl hlt hg hT
    hH hwm hk).mpr (hm m hnm)

theorem accumulation_exact
    {h l g T H sigma u0 d a0 f target tol : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hT : 0 < T)
    (_hH : 0 < H) (_hs : 0 < sigma)
    (hd : 0 < d) (ha0 : 0 < a0)
    (hf : 1 < f) (htol : 0 < tol) :
    (∀ n : Nat,
      2 * marginSum h l g T H sigma u0 d n
        = 2 * n * (critKsq h l g T H sigma - u0)
          - d * n * ((n : Rat) - 1))
      ∧ (∃ n : Nat, marginSum h l g T H sigma u0 d n < 0)
      ∧ (∃ n : Nat, target < ampIter a0 f n)
      ∧ (∃ n : Nat, ampIter a0 (f⁻¹) n < tol) := by
  refine ⟨fun n => marginSum_closed h l g T H sigma u0 d n,
    ?_, amp_growth_exceeds ha0 hf, ?_⟩
  · obtain ⟨n, hn⟩ := ramp_crossing
      (x0 := (0 : Rat)) (d := d)
      (bound := 2 * (critKsq h l g T H sigma - u0) + d)
      hd
    refine ⟨n + 1, ?_⟩
    have hclosed := marginSum_closed h l g T H sigma
      u0 d (n + 1)
    have hcast : (((n + 1 : Nat)) : Rat)
        = (n : Rat) + 1 := by simp
    rw [hcast] at hclosed
    have hknn := nat_cast_nonneg n
    have hp : 0 ≤ (n : Rat) * d :=
      Rat.mul_nonneg hknn (by grind)
    have hp2 : 0 < ((n : Rat) + 1)
        * ((n : Rat) * d - d
          - 2 * (critKsq h l g T H sigma - u0)) :=
      Rat.mul_pos (by grind) (by grind)
    grind
  · have hfinv0 : 0 < f⁻¹ := by
      have h : f⁻¹ = 1 / f := by grind
      rw [h]
      exact div_pos_of_pos_of_pos (by grind) (by grind)
    have hfinv1 : f⁻¹ < 1 := by
      have h : f⁻¹ = 1 / f := by grind
      rw [h, div_lt_iff_of_pos (by grind)]
      grind
    exact amp_decay_below ha0 hfinv0 hfinv1 htol

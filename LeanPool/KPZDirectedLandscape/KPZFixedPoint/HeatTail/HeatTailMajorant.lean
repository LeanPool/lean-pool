/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatLocal.LocalLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A two-sided pointwise bound from the exact ratios of tilted geometric masses. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem heatTail_mass_eq (n : ℕ) (p q : ℤ) :
    TASEP.qPower n p q = TASEP.qPower n (p - q) 0 := by
  by_cases hn : n = 0
  · simp [hn, TASEP.qPower, sub_eq_zero]
  · simp [TASEP.qPower, hn, neg_sub]

private theorem heatTail_mass_nat (n s : ℕ) (hn : 0 < n) (hs : n ≤ s) :
    TASEP.qPower n (s : ℤ) 0 = (2 : ℝ) ^ (-(s : ℤ)) * ((s - 1).choose (n - 1) : ℝ) := by
  have hh := heatLocal_qPower_binomial n (s - n) hn (s : ℤ) 0 (by omega)
  rwa [Nat.add_sub_cancel' hs] at hh

private theorem heatTail_mass_zero (n s : ℕ) (hn : 0 < n) (hs : s < n) :
    TASEP.qPower n (s : ℤ) 0 = 0 := by
  have hh : ¬ (n : ℤ) ≤ (s : ℤ) - 0 := by omega
  simp only [TASEP.qPower, hn.ne', hh, ite_false]

private theorem heatTail_mass_nonneg (n s : ℕ) (hn : 0 < n) :
    0 ≤ TASEP.qPower n (s : ℤ) 0 := by
  by_cases hs : n ≤ s
  · rw [heatTail_mass_nat n s hn hs]
    positivity
  · rw [heatTail_mass_zero n s hn (by omega)]

private theorem heatTail_mass_step (n s : ℕ) (hn : 0 < n) (hs : n ≤ s) :
    2 * ((s : ℝ) + 1 - n) * TASEP.qPower n ((s + 1 : ℕ) : ℤ) 0 =
      (s : ℝ) * TASEP.qPower n (s : ℤ) 0 := by
  have h₀ : 0 < s := hn.trans_le hs
  have hc := Nat.choose_mul_succ_eq (s - 1) (n - 1)
  have he : s - 1 + 1 = s := by omega
  have hd : (s - 1 + 1 - (n - 1) : ℕ) = s + 1 - n := by omega
  rw [hd, he] at hc
  have hcR : (((s - 1).choose (n - 1) : ℕ) : ℝ) * (s : ℝ) =
      (s.choose (n - 1) : ℝ) * ((s : ℝ) + 1 - n) := by
    have hr := congrArg (fun x : ℕ => (x : ℝ)) hc
    push_cast [Nat.cast_sub (show n ≤ s + 1 by omega)] at hr
    exact hr
  rw [heatTail_mass_nat n _ hn (by omega), heatTail_mass_nat n _ hn hs, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [show (2 : ℝ) ^ (-1 : ℤ) = 2⁻¹ by norm_num]
  linear_combination (2 : ℝ) ^ (-(s : ℤ)) * (-hcR)

private theorem heatTail_tilted_mode (n s : ℕ) (hn₂ : 2 ≤ n) {a : ℝ}
    (ha : Real.exp a < 2) :
    let M := ⌈2 * ((n : ℝ) - 1) / (2 - Real.exp a)⌉₊
    TASEP.qPower n (s : ℤ) 0 * Real.exp (a * ((s : ℝ) - 2 * n)) ≤
      TASEP.qPower n (M : ℤ) 0 * Real.exp (a * ((M : ℝ) - 2 * n)) := by
  have hn : 0 < n := by omega
  let L : ℝ := 2 * ((n : ℝ) - 1) / (2 - Real.exp a)
  let M := ⌈L⌉₊
  let f := fun u : ℕ => TASEP.qPower n (u : ℤ) 0 * Real.exp (a * ((u : ℝ) - 2 * n))
  change f s ≤ f M
  have he : 0 < 2 - Real.exp a := sub_pos.mpr ha
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ L := div_nonneg (by linarith) he.le
  have hM : n ≤ M := by
    have hlt : (n : ℝ) - 1 < L := by
      apply (lt_div_iff₀ he).mpr
      have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
      nlinarith only [mul_pos (show 0 < (n : ℝ) - 1 by linarith) (Real.exp_pos a)]
    by_contra! h
    have hcast : (M : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith only [hcast, hlt, Nat.le_ceil L]
  have hf (u : ℕ) : 0 ≤ f u := mul_nonneg (heatTail_mass_nonneg n u hn) (Real.exp_nonneg _)
  have hstep (u : ℕ) (hu : n ≤ u) :
      2 * ((u : ℝ) + 1 - n) * f (u + 1) = ((u : ℝ) * Real.exp a) * f u := by
    have hex : a * (((u + 1 : ℕ) : ℝ) - 2 * n) = a + a * ((u : ℝ) - 2 * n) := by
      push_cast
      ring
    dsimp only [f]
    rw [hex, Real.exp_add]
    linear_combination Real.exp a * Real.exp (a * ((u : ℝ) - 2 * n)) *
      heatTail_mass_step n u hn hu
  rcases le_total s M with hs | hs
  · have hm : Monotone (fun u : ℕ => f (min u M)) := by
      apply monotone_nat_of_le_succ
      intro u
      by_cases hu : u < M
      · rw [min_eq_left hu.le, min_eq_left (Nat.succ_le_of_lt hu)]
        by_cases hnu : n ≤ u
        · have huc : (u : ℝ) < L := by
            have huc' : (u : ℝ) + 1 ≤ M := by exact_mod_cast hu
            linarith only [huc', Nat.ceil_lt_add_one hL]
          have h := (lt_div_iff₀ he).mp huc
          have hh : 2 * ((u : ℝ) + 1 - n) ≤ (u : ℝ) * Real.exp a := by
            linarith only [h]
          have hpos : 0 < 2 * ((u : ℝ) + 1 - n) := by
            have : (n : ℝ) ≤ u := by exact_mod_cast hnu
            linarith
          apply (mul_le_mul_iff_right₀ hpos).mp
          rw [hstep u hnu]
          exact mul_le_mul_of_nonneg_right hh (hf u)
        · dsimp only [f] at ⊢
          rw [heatTail_mass_zero n u hn (by omega), zero_mul]
          exact hf (u + 1)
      · simp only [min_eq_right (by omega : M ≤ u), min_eq_right (by omega : M ≤ u + 1), le_refl]
    simpa only [min_eq_left hs, min_self] using hm hs
  · apply (antitoneOn_nat_Ici_of_succ_le (k := M) (f := f) ?_) (le_refl M) hs hs
    intro u hu
    have hnu := hM.trans hu
    have huc : L ≤ (u : ℝ) := (Nat.le_ceil L).trans (by exact_mod_cast hu)
    have h := (div_le_iff₀ he).mp huc
    have hh : (u : ℝ) * Real.exp a ≤ 2 * ((u : ℝ) + 1 - n) := by
      linarith only [h]
    have hpos : 0 < 2 * ((u : ℝ) + 1 - n) := by
      have : (n : ℝ) ≤ u := by exact_mod_cast hnu
      linarith
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [hstep u hnu]
    exact mul_le_mul_of_nonneg_right hh (hf u)

private theorem heatTail_tilted_scaled_bound {α : Type*} {F : Filter α}
    {d : α → ℝ} (hd : ∀ i, 0 < d i) (hd₀ : Tendsto d F (𝓝 0))
    (t : TASEP.Positive) (n : α → ℕ)
    (hn : Tendsto (fun i => d i ^ 2 * (n i : ℝ)) F (𝓝 t.val))
    (a : ℝ) (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in F, ∀ s : ℕ,
      (d i)⁻¹ * TASEP.qPower (n i) (s : ℤ) 0 *
        Real.exp (a * (d i * ((s : ℝ) - 2 * n i))) ≤ C := by
  let E := fun i => Real.exp (a * d i)
  let L : α → ℝ := fun i => 2 * ((n i : ℝ) - 1) / (2 - E i)
  let M := fun i => ⌈L i⌉₊
  have he₀ : Tendsto E F (𝓝 1) := by
    have ht := (Real.continuous_exp.tendsto (a * 0)).comp (hd₀.const_mul a)
    rw [mul_zero, Real.exp_zero] at ht
    exact ht
  have he : ∀ᶠ i in F, E i < 2 := he₀.eventually_lt_const (by norm_num)
  have hn₂ : ∀ᶠ i in F, 2 ≤ n i := by
    have h := heatLocal_length_tendsto (d := fun i => d i ^ 2) (fun _ => sq_nonneg _)
      (by simpa using hd₀.pow 2) t.property hn
    exact h.eventually_ge_atTop 2
  have hne : Tendsto (fun i => a * d i) F (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨by simpa using hd₀.const_mul a, ?_⟩
    exact Eventually.of_forall fun i => mul_ne_zero ha (hd i).ne'
  have hex : Tendsto (fun i => (d i)⁻¹ * (E i - 1)) F (𝓝 a) := by
    have h := ((Real.hasDerivAt_exp 0).tendsto_slope_zero.comp hne).const_mul a
    simp only [Real.exp_zero, mul_one, Function.comp_apply, zero_add, smul_eq_mul] at h
    apply h.congr
    intro i
    dsimp [E]
    field_simp [ha, (hd i).ne']
  have hraw : Tendsto (fun i => d i * (L i - 2 * (n i : ℝ))) F (𝓝 (2 * t.val * a)) := by
    have h := (((hn.const_mul 2).mul hex).sub (hd₀.const_mul 2)).div
      (tendsto_const_nhds.sub he₀) (show (2 : ℝ) - 1 ≠ 0 by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards [he] with i hi
    have hi' : 2 - E i ≠ 0 := (sub_pos.mpr hi).ne'
    dsimp [L]
    field_simp [(hd i).ne', hi']
    ring
  have hround : Tendsto (fun i => d i * ((M i : ℝ) - L i)) F (𝓝 0) := by
    apply squeeze_zero' _ _ hd₀
    · filter_upwards [] with i
      exact mul_nonneg (hd i).le (sub_nonneg.mpr (Nat.le_ceil _))
    · filter_upwards [he, hn₂] with i hei hni
      have hn' : (2 : ℝ) ≤ n i := by exact_mod_cast hni
      have hL : 0 ≤ L i := div_nonneg (by linarith) (sub_pos.mpr hei).le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show (M i : ℝ) - L i ≤ 1 by linarith only [Nat.ceil_lt_add_one hL]) (hd i).le
  have hcoord : Tendsto (fun i => d i * ((M i : ℝ) - 2 * (n i : ℝ))) F
      (𝓝 (2 * t.val * a)) := by
    have h := hraw.add hround
    rw [add_zero] at h
    apply h.congr
    intro i
    ring
  have hm := heatLocal_qPower_tendsto hd hd₀ t n (fun i => (M i : ℤ)) (fun _ => 0)
    (2 * t.val * a) hn (by simpa using hcoord)
  have h := hm.mul ((Real.continuous_exp.tendsto _).comp (hcoord.const_mul a))
  let C₀ := (Real.exp (-((2 * t.val * a) ^ 2) / (4 * t.val)) /
    Real.sqrt (4 * Real.pi * t.val)) * Real.exp (a * (2 * t.val * a))
  have hC : 0 < C₀ + 1 := by dsimp [C₀]; positivity
  refine ⟨C₀ + 1, hC, ?_⟩
  filter_upwards [h.eventually_lt_const (show C₀ < C₀ + 1 by linarith), he, hn₂]
    with i hi hei hni s
  apply le_trans _ hi.le
  have hh := mul_le_mul_of_nonneg_left (heatTail_tilted_mode (n i) s hni hei)
    (inv_nonneg.mpr (hd i).le)
  simpa only [M, L, E, mul_assoc, Function.comp_apply] using hh

theorem heatTail_qPower_majorant {α : Type*} {F : Filter α}
    {d : α → ℝ} (hd : ∀ i, 0 < d i) (hd₀ : Tendsto d F (𝓝 0))
    (t : TASEP.Positive) (n : α → ℕ)
    (hn : Tendsto (fun i => d i ^ 2 * (n i : ℝ)) F (𝓝 t.val)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in F, ∀ p q : ℤ,
      0 ≤ (d i)⁻¹ * TASEP.qPower (n i) p q ∧
        (d i)⁻¹ * TASEP.qPower (n i) p q ≤
          C * Real.exp (-|d i * ((p : ℝ) - q - 2 * n i)|) := by
  obtain ⟨C₁, hC₁, h₁⟩ := heatTail_tilted_scaled_bound hd hd₀ t n hn 1 one_ne_zero
  obtain ⟨C₂, hC₂, h₂⟩ := heatTail_tilted_scaled_bound hd hd₀ t n hn (-1) (by norm_num)
  have hn₁ : ∀ᶠ i in F, 0 < n i := by
    filter_upwards [hn.eventually_const_lt t.property] with i hi
    exact_mod_cast pos_of_mul_pos_right hi (sq_nonneg _)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [h₁, h₂, hn₁] with i hi₁ hi₂ hni p q
  rw [heatTail_mass_eq]
  by_cases hp : p - q < 0
  · have hnot : ¬ (n i : ℤ) ≤ p - q - 0 := by omega
    simp only [TASEP.qPower, hni.ne', hnot, ite_false, mul_zero, le_refl, true_and]
    positivity
  · let s := (p - q).toNat
    have hs : (s : ℤ) = p - q := Int.toNat_of_nonneg (by omega)
    rw [← hs]
    have hs' : (s : ℝ) = (p : ℝ) - q := by exact_mod_cast hs
    rw [← hs']
    let x := d i * ((s : ℝ) - 2 * n i)
    refine ⟨mul_nonneg (inv_nonneg.mpr (hd i).le) (heatTail_mass_nonneg _ _ hni), ?_⟩
    apply (mul_le_mul_iff_left₀ (Real.exp_pos |x|)).mp
    rw [mul_assoc C, ← Real.exp_add, show -|x| + |x| = 0 by ring, Real.exp_zero, mul_one]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact (by simpa only [one_mul] using hi₁ s : _ ≤ C₁).trans (le_max_left _ _)
    · rw [abs_of_nonpos hx]
      exact (by simpa only [neg_one_mul] using hi₂ s : _ ≤ C₂).trans (le_max_right _ _)


end KPZDirectedLandscape.KPZFixedPoint

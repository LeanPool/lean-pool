/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetDisjointRowScaling
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Airy sheet rounded row aspect -/

@[expose] public section

open Filter
open scoped Topology

namespace PathLaws.DL


/-- Arithmetic implementation of the printed row proportions in DOV
Proposition 9.2: `s` denotes the first proportion (the paper's `s³`), while
Lean supplies its integer realization by the eventual floor rule at total
count `n+2`. -/
theorem roundedRowAspect (s : ℝ) (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ a b : ℕ → ℕ,
      (∀ n, a n + b n = n) ∧
      (∀ᶠ n in atTop, a n + 1 = ⌊s * (n + 2 : ℝ)⌋₊) ∧
      Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n => (a n + 1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 s) ∧
      Tendsto (fun n => (b n + 1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 (1 - s)) := by
  let F : ℕ → ℕ := fun n => ⌊s * (n + 2 : ℝ)⌋₊
  let a : ℕ → ℕ := fun n => max 1 (F n) - 1
  let b : ℕ → ℕ := fun n => n - a n

  have hF_le (n : ℕ) : (F n : ℝ) ≤ s * (n + 2 : ℝ) := by
    apply Nat.floor_le
    positivity

  have hF_lt (n : ℕ) : F n < n + 2 := by
    have hmul : s * (n + 2 : ℝ) < (n + 2 : ℝ) := by
      have hx : 0 < (n + 2 : ℝ) := by positivity
      nlinarith
    have hreal : (F n : ℝ) < (n + 2 : ℝ) :=
      (hF_le n).trans_lt hmul
    exact_mod_cast hreal

  have ha_le (n : ℕ) : a n ≤ n := by
    have h := hF_lt n
    dsimp [a]
    omega

  have ha_le_F (n : ℕ) : a n ≤ F n := by
    dsimp [a]
    omega

  have hab (n : ℕ) : a n + b n = n := by
    have h := ha_le n
    dsimp [b]
    omega
  have h_event : ∀ᶠ n in atTop, a n + 1 = F n := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / s)
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hNreal : 1 < s * (N : ℝ) := by
      have h := (div_lt_iff₀ hs₀).mp hN
      nlinarith
    have hnreal : (N : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    have hx : 1 ≤ s * (n + 2 : ℝ) := by
      calc
        1 ≤ s * (N : ℝ) := hNreal.le
        _ ≤ s * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hnreal hs₀.le
        _ ≤ s * (n + 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hs₀.le
          norm_num
    have hFf : 1 ≤ F n := by
      apply Nat.le_floor
      exact_mod_cast hx
    dsimp [a]
    omega

  have ha_top : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro k
    obtain ⟨N, hN⟩ := exists_nat_gt ((k + 2 : ℝ) / s)
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hNreal : (k + 2 : ℝ) < s * (N : ℝ) := by
      have h := (div_lt_iff₀ hs₀).mp hN
      nlinarith
    have hnreal : (N : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    have hle : s * (N : ℝ) ≤ s * (n + 2 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hs₀.le
      linarith
    have hx : (k + 2 : ℝ) ≤ s * (n + 2 : ℝ) :=
      hNreal.le.trans hle
    have hFbig : k + 2 ≤ F n := by
      apply Nat.le_floor
      simpa using hx
    dsimp [a]
    omega

  have hb_top : Tendsto b atTop atTop := by
    have hpos : 0 < 1 - s := sub_pos.mpr hs₁
    refine tendsto_atTop.2 ?_
    intro k
    obtain ⟨N, hN⟩ := exists_nat_gt ((k + 2 : ℝ) / (1 - s))
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hNreal : (k + 2 : ℝ) < (N : ℝ) * (1 - s) :=
      (div_lt_iff₀ hpos).mp hN
    have hnreal : (N : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    have hmono : (N : ℝ) * (1 - s) ≤ (n : ℝ) * (1 - s) :=
      mul_le_mul_of_nonneg_right hnreal hpos.le
    have hacast : (a n : ℝ) ≤ (F n : ℝ) := by
      exact_mod_cast ha_le_F n
    have hFcast : (a n : ℝ) ≤ s * (n + 2 : ℝ) :=
      hacast.trans (hF_le n)
    have hbound : (k : ℝ) + (a n : ℝ) ≤ (n : ℝ) := by
      nlinarith
    have hnatbound : k + a n ≤ n := by
      exact_mod_cast hbound
    dsimp [b]
    omega

  have hden : Tendsto (fun n : ℕ => (n + 2 : ℝ)) atTop atTop := by
    exact tendsto_atTop_add_const_right _ 2
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hratioA :
      Tendsto (fun n => (a n + 1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 s) := by
    have hfloor := (tendsto_nat_floor_mul_div_atTop hs₀.le).comp hden
    have hfloor' : Tendsto (fun n : ℕ => (F n : ℝ) / (n + 2 : ℝ))
        atTop (𝓝 s) := by
      convert hfloor using 1
      ext n
      simp [F, Function.comp_apply]
    apply hfloor'.congr'
    filter_upwards [h_event] with n hn
    have hn' : (a n + 1 : ℝ) = (F n : ℝ) := by exact_mod_cast hn
    exact (congrArg (fun x : ℝ => x / (n + 2 : ℝ)) hn').symm

  have hfun :
      (fun n => (b n + 1 : ℝ) / (n + 2 : ℝ)) =
        (fun n => 1 - (a n + 1 : ℝ) / (n + 2 : ℝ)) := by
    funext n
    have hn : (a n : ℝ) + (b n : ℝ) = (n : ℝ) := by
      exact_mod_cast hab n
    have h0 : (n + 2 : ℝ) ≠ 0 := by positivity
    field_simp [h0]
    nlinarith

  refine ⟨a, b, hab, ?_, ha_top, hb_top, hratioA, ?_⟩
  · filter_upwards [h_event] with n hn
    simpa [F] using hn
  · rw [hfun]
    have h := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hratioA
    simpa using h

/-- The same rounded witnesses from DOV Proposition 9.2 provide the literal
floor split, cofinal block sizes, and positive subtype clocks used by the
disjoint row scaling. -/
theorem roundedRowAspect_positiveClocks (s : ℝ) (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ a b : ℕ → ℕ,
      (∀ n, a n + b n = n) ∧
      (∀ᶠ n in atTop, a n + 1 = ⌊s * (n + 2 : ℝ)⌋₊) ∧
      Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n => (⟨(a n + 1 : ℝ) / (a n + b n + 2), by positivity⟩ :
        {r : ℝ // 0 < r})) atTop (𝓝 ⟨s, hs₀⟩) ∧
      Tendsto (fun n => (⟨(b n + 1 : ℝ) / (a n + b n + 2), by positivity⟩ :
        {r : ℝ // 0 < r})) atTop (𝓝 ⟨1 - s, sub_pos.mpr hs₁⟩) := by
  obtain ⟨a, b, hab, h_event, ha_top, hb_top, hratioA, hratioB⟩ :=
    roundedRowAspect s hs₀ hs₁
  have hdenom (n : ℕ) : (a n + b n + 2 : ℝ) = (n + 2 : ℝ) := by
    exact_mod_cast congrArg (fun x : ℕ => x + 2) (hab n)
  have hratioA' : Tendsto (fun n => (a n + 1 : ℝ) / (a n + b n + 2))
      atTop (𝓝 s) := by
    apply hratioA.congr'
    filter_upwards with n
    rw [hdenom n]
  have hratioB' : Tendsto (fun n => (b n + 1 : ℝ) / (a n + b n + 2))
      atTop (𝓝 (1 - s)) := by
    apply hratioB.congr'
    filter_upwards with n
    rw [hdenom n]
  refine ⟨a, b, hab, h_event, ha_top, hb_top, ?_, ?_⟩
  · exact tendsto_subtype_rng.mpr hratioA'
  · exact tendsto_subtype_rng.mpr hratioB'


end PathLaws.DL

end

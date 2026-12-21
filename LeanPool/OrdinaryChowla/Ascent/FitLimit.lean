/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ascent.Word
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Simultaneous refinement of the ordinary fit

Use one ultrafilter on bounded predictions which eventually satisfies
every fixed finite precision requirement. All codes are independent of
this choice. After taking the finite stage estimates, an ordinary fit
can satisfy all of the finitely many resulting bounds simultaneously.
-/

@[expose] public section
noncomputable section
open Finset Filter Chowla.Law
open scoped Topology
namespace Chowla.Ascent

variable (u : Cut)

/-- An exterior predictor whose approximation tolerance is `1/(j+1)`. -/
def prediction (j : ℕ) : Obs :=
  Classical.choose (exists_fit u j (show 0 < 1 / ((j : ℝ) + 1) by positivity))

/-- The ultrafilter induced by the sequence of increasingly accurate predictors. -/
def fits : Ultrafilter Obs := u.U.map (prediction u)

theorem eventually_fit (b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ f in (fits u : Filter Obs), Fit u b f δ := by
  change ∀ᶠ j in (u.U : Filter ℕ), Fit u b (prediction u j) δ
  filter_upwards [(eventually_ge_atTop b).filter_mono u.large,
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)).filter_mono
      u.large] with j hj h
  have hfit : Fit u j (prediction u j) (1 / ((j : ℝ) + 1)) :=
    Classical.choose_spec (exists_fit u j (show 0 < 1 / ((j : ℝ) + 1) by positivity))
  exact (hfit.restrict hj).weaken (le_of_lt h)

theorem eventually_unit : ∀ᶠ f in (fits u : Filter Obs), UnitBound f :=
  (eventually_fit u 0 zero_lt_one).mono (fun _ h => h.bound)

/-- A finite family of ordinary statistics can be evaluated after
arbitrarily accurate fits. -/
def value (F : Obs → ℝ) : ℝ := limUnder (fits u : Filter Obs) F

theorem tendsto_value {F : Obs → ℝ} {C : ℝ} (hC : ∀ f, UnitBound f → |F f| ≤ C) :
    Tendsto F (fits u : Filter Obs) (𝓝 (value u F)) := by
  apply tendsto_nhds_limUnder
  have hm : Set.Icc (-C) C ∈ (fits u).map F := by
    change ∀ᶠ f in (fits u : Filter Obs), F f ∈ Set.Icc _ _
    exact (eventually_unit u).mono (fun f hf => abs_le.mp (hC f hf))
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨x, hx⟩

variable {H : ℕ} {W : ℕ → ℝ} {f g : Obs}

/-- Limiting error of the weighted dictionary over the chosen predictors. -/
def risk (t : ℕ) (W : ℕ → ℝ) (a : Code H) : ℝ :=
  value u (fun f => err u t f W a)

theorem letter_sq_le (a : Code H) (hf : UnitBound f) (X n : ℕ) (i : Fin H) :
    (f X (n + i) - a.read X n i) ^ 2 ≤ 4 := by
  rw [← sq_abs]
  have h := (abs_sub _ _).trans (add_le_add (hf X (n + i)) (a.abs_le X n i))
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)

theorem tendsto_err (t : ℕ) (hW : Bdd (fun _ n => W n)) (a : Code H) :
    Tendsto (fun f => err u t f W a) (fits u : Filter Obs) (𝓝 (risk u t W a)) := by
  obtain ⟨c, hc⟩ := hW
  have hc' : 0 ≤ c := (abs_nonneg _).trans (hc 0 0)
  refine tendsto_value u (C := t * ((H : ℝ) * (c * 4)) / (t * (H : ℝ))) fun f hf => ?_
  rw [err, abs_div, abs_of_nonneg (show 0 ≤ t * (H : ℝ) by positivity)]
  refine div_le_div_of_nonneg_right (I_abs_bound u t (fun X n => ?_)) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (H : ℝ) * (c * 4) = ∑ _i : Fin H, c * 4 := by simp
  rw [he]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_pow, sq_abs]
  exact mul_le_mul (hc X (n + i)) (letter_sq_le a hf X n i) (sq_nonneg _) hc'

theorem risk_nonneg (t : ℕ) (hW : Bdd (fun _ n => W n)) (hW₀ : ∀ z, 0 ≤ W z)
    (a : Code H) : 0 ≤ risk u t W a := by
  refine ge_of_tendsto (tendsto_err u t hW a) ?_
  exact (eventually_unit u).mono (fun _ hf => err_nonneg u t a hf.bdd hW hW₀)

theorem risk_mixture {ι : Type*} [Fintype ι] (t : ℕ) (w : ι → ℝ)
    (W : ι → ℕ → ℝ) (a : Code H) (hW : ∀ i, Bdd (fun _ n => W i n)) :
    (∑ i, w i * risk u t (W i) a) = risk u t (Entropy.Haar.mixture w W) a := by
  apply tendsto_nhds_unique (f := fun f => ∑ i, w i * err u t f (W i) a)
    (tendsto_finsetSum _ (fun i _ => (tendsto_err u t (hW i) a).const_mul (w i)))
  have hb : Bdd (fun _ n => Entropy.Haar.mixture w W n) :=
    bdd_sum univ (fun i _ n => w i * W i n) fun i _ => (bdd_const _).mul (hW i)
  apply (tendsto_err u t hb a).congr'
  exact (eventually_unit u).mono (fun _ hf => (err_mixture u t w W a hf.bdd hW).symm)

end Chowla.Ascent

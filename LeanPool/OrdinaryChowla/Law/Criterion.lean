/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Reduction
public import LeanPool.OrdinaryChowla.Erase.Waves
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The ordinary correlation estimate at a prime scale -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

variable {u : Cut} {s : Finset ℕ} {P : ℕ} {f g C : Obs}
  {t η r ε K : ℝ} {D : Finset (Fin P → ℝ)}

/-- Limiting ordinary correlation of the Liouville shifts in `s`. -/
def correlation (u : Cut) (s : Finset ℕ) : ℝ :=
  I u 1 (fun _ n => ∏ h ∈ s, L (n + h))

theorem unmarked_small {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hne : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D)
    (W : J → Fin P → ℂ) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (hw : I u (2 * P) (waveMax W (markMean P) C) ≤ 16 * η * P ^ 2)
    (hr : 0 < r) (hr' : r ≤ 1 / 3)
    (hp : Erase.price (primes P).card D.card r ≤ η)
    (hK : 0 < K) (h : ∀ X n, |unmarked P s C X n| ≤
       ε + K / P * waveMax W (fun _ _ => 1) C X n) :
    |I u (2 * P) (unmarked P s C)| ≤ (2 * ε + 18 * K * η) * P := by
  have hdiff := I_waveMax_sub_markMean u (2 * P) hP hne hC hD W hW hr hr'
  push_cast at hdiff
  have h₁ : I u (2 * P) (waveMax W (fun _ _ => 1) C) ≤ 18 * η * P ^ 2 := by
    have hp' := mul_le_mul_of_nonneg_left hp (sq_nonneg (P : ℝ))
    linarith only [hdiff, hw, hp']
  have hb := bdd_unmarked P s hC
  have hv := (bdd_const 1).waveMax hC.bdd W
  have ha := (bdd_const (K / P)).mul hv
  apply (abs_I_le _ _ hb).trans
  apply (I_mono u (2 * P) hb.abs ((bdd_const ε).add ha) h).trans
  rw [I_add _ _ (bdd_const ε) ha, I_const, I_const_mul _ _ _ hv, Nat.cast_mul, Nat.cast_ofNat]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ K / P by positivity))).trans
  exact le_of_eq (by field_simp)

theorem marked_small (hP : 0 < P) (hne : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D)
    (hr : 0 < r) (hr' : r ≤ 1 / 3)
    (hp : Erase.price (primes P).card ((2 * P + 2) * D.card ^ (2 * s.sup id + 1)) r ≤ η)
    (hu : |I u (2 * P) (unmarked P s C)| ≤ (2 * ε + 18 * K * η) * P) :
    |I u (2 * P) (marked P s C) / (P : ℝ)| ≤ 2 * ε + (18 * K + 2) * η := by
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : (0 : ℝ) < P)]
  have hm := I_marked_sub_unmarked u s hP hne hC hD hr hr'
  have h := abs_sub_abs_le_abs_sub (I u (2 * P) (marked P s C)) (I u (2 * P) (unmarked P s C))
  have hb := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg P : (0 : ℝ) ≤ P)
  linarith only [h, hm, hu, hb]

theorem bound_at_scale {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hne : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D)
    (hη : 0 < η) (hg : Fit u 2 g (η ^ 2)) (hcost : recoveryCost u P g C ≤ η)
    (hr : 0 < r) (hr' : r ≤ 1 / 3)
    (hp : Erase.price (primes P).card D.card r ≤ η)
    (hp' : Erase.price (primes P).card ((2 * P + 2) * D.card ^ (2 * s.sup id + 1)) r ≤ η)
    (W : J → Fin P → ℂ) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (hw : I u (2 * P) (waveMax W (markMean P) (fun _ n => L n)) ≤ η * P ^ 2)
    (hK : 0 < K)
    (h : ∀ X n, |unmarked P s C X n| ≤ ε + K / P * waveMax W (fun _ _ => 1) C X n) :
    |correlation u s| ≤ 2 * ε + (5 * s.card + 18 * K + 2) * η := by
  let t := η / (8 * (P : ℝ) ^ 3 + 1)
  have ht : 0 < t := by unfold t; positivity
  have htη : t ≤ η :=
    div_le_self hη.le (le_add_of_nonneg_left (by positivity))
  have hb : t * (8 * (P : ℝ) ^ 3 + 1) ≤ η :=
    (div_mul_cancel₀ _ (by positivity : 8 * (P : ℝ) ^ 3 + 1 ≠ 0)).le
  obtain ⟨f, hf, hfS, hfP, hc⟩ := refine_prediction s hP ht htη hg hC hcost
  have hpred := hf.wave_prediction hP ht htη hb hfP hC hc W hW hw
  have hclear := unmarked_small hP hne hC hD W hW hpred hr hr' hp hK h
  have hmark := marked_small hP hne hC hD hr hr' hp' hclear
  have hl := (hf.restrict (show 1 ≤ 4 * P by omega)).products ht s
    (Exterior.shift_of_differences hfS)
  have ha := product_recovery u s hP hne hf.bound hC
  have ha' := (abs_sub_abs_le_abs_sub _ _).trans ha
  have hl' := (abs_sub_abs_le_abs_sub _ _).trans hl
  have h₁ := mul_le_mul_of_nonneg_left htη (Nat.cast_nonneg s.card : (0 : ℝ) ≤ _)
  have h₂ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg s.card : (0 : ℝ) ≤ _)
  unfold correlation
  push_cast at hl'
  linarith only [hmark, ha', hl', h₁, h₂]

end Chowla.Law

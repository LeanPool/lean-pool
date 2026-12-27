/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Exponent
public import LeanPool.LeeApex.Sharp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The extremal number and the quantifiers of the proposed lower bound. -/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology
namespace Apex

variable {n t : ℕ}

open scoped Classical in
/-- All five-uniform hosts on the fixed vertex set avoiding the specified cone. -/
def eligible (n t : ℕ) : Finset (Host n) :=
  univ.filter (fun G => Uniform 5 G ∧ ¬Cone G t)

/-- Maximum number of edges among the eligible hosts. -/
def extremal (n t : ℕ) : ℕ := (eligible n t).sup Finset.card

open scoped Classical in
theorem card_le_extremal {G : Host n} (hu : Uniform 5 G) (hc : ¬Cone G t) :
    G.card ≤ extremal n t := le_sup (mem_filter.mpr ⟨mem_univ _, hu, hc⟩)

open scoped Classical in
theorem attained (n : ℕ) (ht : 0 < t) :
    ∃ G : Host n, Uniform 5 G ∧ ¬Cone G t ∧ G.card = extremal n t := by
  have hn : (eligible n t).Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Uniform], ?_⟩⟩
    rintro ⟨f, b, _, he⟩
    exact notMem_empty _ (he {0, 1, 3, 4} (by simp [triangle, row]) ⟨0, ht⟩)
  obtain ⟨G, hg, hmax⟩ := (eligible n t).exists_mem_eq_sup hn Finset.card
  exact ⟨G, (mem_filter.mp hg).2.1, (mem_filter.mp hg).2.2, hmax.symm⟩

theorem finite_bound (n : ℕ) (ht : 0 < t) :
    120 * (extremal n t : ℝ) ≤ ((t - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (14 / 3 : ℝ)
      + 84 * (n : ℝ) ^ 4 := by
  obtain ⟨G, hu, hc, he⟩ := attained n ht
  rw [← he]
  exact upper hu (show ¬Cone G (t - 1 + 1) from by rwa [Nat.sub_add_cancel ht])

/-- Coefficient of the pure power upper bound for a fixed number of apices. -/
def extremalBoundConstant (t : ℕ) : ℝ := (((t - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) + 84) / 120

theorem power_bound (hn : 0 < n) (ht : 0 < t) :
    (extremal n t : ℝ) ≤ extremalBoundConstant t * (n : ℝ) ^ (14 / 3 : ℝ) := by
  have h4 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ (14 / 3 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  unfold extremalBoundConstant
  linarith only [h4, finite_bound n ht]

theorem exponent_gap : (5 - 1 / sidorenko) - 14 / 3 = 1 / 21 := by
  rw [sidorenko_exact]
  norm_num

theorem vanishing (ht : 0 < t) :
    Tendsto (fun n : ℕ => (extremal n t : ℝ) / (n : ℝ) ^ (5 - 1 / sidorenko)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => extremalBoundConstant t * (n : ℝ) ^ (-(1 / 21 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 21)).comp
        tendsto_natCast_atTop_atTop).const_mul (extremalBoundConstant t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by positivity
  rw [show -(1 / 21 : ℝ) = 14 / 3 - (5 - 1 / sidorenko) by linarith only [exponent_gap],
    Real.rpow_sub hn' (14 / 3) (5 - 1 / sidorenko), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (power_bound hn ht) (by positivity)

/-- The proposed asymptotic lower bound with exponent determined by the base triangle. -/
def Prediction : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (5 - 1 / sidorenko) ≤ (extremal n t : ℝ)

theorem counterexample : Uniform 4 triangle ∧ Partite ∧ sidorenko = 7 / 2 ∧ ¬Prediction := by
  refine ⟨?_, partite, sidorenko_exact, ?_⟩
  · unfold Uniform triangle
    decide +kernel
  rintro ⟨T, hT⟩
  obtain ⟨c, hc, hbound⟩ := hT (T + 1) (Nat.le_succ _)
  have hv := (vanishing (Nat.succ_pos T)).eventually (gt_mem_nhds hc)
  obtain ⟨n, hn, hl, hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hbound.and hv)).exists
  exact (not_lt_of_ge hl) ((div_lt_iff₀ (by positivity : 0 < (n : ℝ) ^ (5 - 1 / sidorenko))).mp hs)

end Apex

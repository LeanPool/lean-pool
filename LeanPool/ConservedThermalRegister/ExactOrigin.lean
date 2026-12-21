/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.OverlapBound
public import Mathlib.Topology.Order.IsLUB

/-! # Exact Origin -/

@[expose] public section
namespace C200.Physical
open Finset U3 Filter
open scoped ENNReal Topology
noncomputable section

/-- Candidate diagonal flag mass (twice the edge mass); the set is over the
entire countable matching polytope, not finite matchings alone. -/
def flagMasses (w : ℤ → ℝ≥0∞) (K : ℕ) : Set ℝ :=
  {x |
    ∃ t : (Fin K → ℤ) → ℝ≥0∞,
      (∀ v, t (v - 1) + t v ≤ colMass w K v) ∧ x = 2 * (∑' v, t v).toReal}

/-- The manuscript's optimal fraction ρ_K of hidden common fair bits. -/
def rho (w : ℤ → ℝ≥0∞) (K : ℕ) : ℝ :=
  sSup (flagMasses w K)

/-- The two inequalities of the ideal exact-origin equation, with the
infinite matching supremum on the one side and an explicitly constructed
successive decoder on the other. Neither a maximizer nor a cutoff is assumed. -/
theorem integer_exact_origin (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (d K : ℕ)
    (D : (Fin K → G d) → G d → ℝ≥0∞) (hn : ∀ y, ∑ g, D y g ≤ 1) :
    experiment K (chargeMass w d) (fun g y => (D y g).toReal) ≤ (1 - rho w K / 2) ^ d ∧
      experiment K (chargeMass w d)
          (fun g y => chargeLoss g (originDecoder K d (chargeMass w d) y)) ≤
        d * (Real.sqrt (1 - (integerCapacity w) ^ 2) ^ K / 2) :=
  by
  classical
  refine ⟨?_, integer_origin_capacity_bound w hw K d⟩
  have colnorm : ∑' v, colMass w K v = 1 := by
    unfold colMass
    rw [product_tsum K (fun _ n => w n)]; simp [hw]
  have peak (t : (Fin K → ℤ) → ℝ≥0∞) (ok : ∀ v, t (v - 1) + t v ≤ colMass w K v) :
    (∑' v, t v) ≤ 1 := by
    rw [← colnorm]
    exact tsum_le_tsum (fun v => le_add_self.trans (ok v))
  have ne : (flagMasses w K).Nonempty := ⟨0, fun _ => 0, by simp, by simp⟩
  have bd : BddAbove (flagMasses w K) :=
    by
    refine ⟨2, ?_⟩; rintro _ ⟨t, ok, rfl⟩
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (peak t ok)
    rw [ENNReal.toReal_one] at h; linarith
  obtain ⟨a, _, lim, mem⟩ := exists_seq_tendsto_sSup ne bd
  apply
    ge_of_tendsto' (((tendsto_const_nhds (x := (1 : ℝ))).sub (lim.div_const (2 : ℝ))).pow d)
  intro i
  obtain ⟨t, ok, hi⟩ := mem i
  have h := matching_converse w hw d K t ok D hn
  rw [ENNReal.toReal_sub_of_le (peak t ok) ENNReal.one_ne_top, ENNReal.toReal_one] at h
  change _ ≤ (1 - a i / 2) ^ d
  rw [hi, show 2 * (∑' v, t v).toReal / 2 = (∑' v, t v).toReal by ring]; exact h

end
end C200.Physical

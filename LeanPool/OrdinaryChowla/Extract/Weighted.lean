/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Extract.Finite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transposed progressions from a finite weighted prime average -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve Chowla.Raise
open Chowla.Entropy.Row Chowla.Levels

variable {s P : ℕ} {S : Finset ℕ} {D : ℝ}

/-- The reciprocal weights have density at most twice the inverse
proportion of retained primes. -/
theorem band_weight_cap (hS : S ⊆ primes P) (hD : 0 < D)
    (hcount : 2 * ((primes P).card : ℝ) ≤ D * S.card) (p : S) :
    ((primes P).card : ℝ) * Band.weight S p.val ≤ D := by
  have hprime : ∀ q ∈ S, Nat.Prime q := fun q hq => (mem_primes.mp (hS hq)).2
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr (hprime _ p.property).pos
  have hm := Band.mass_pos hprime ⟨p, p.property⟩
  have he : (S.card : ℝ) ≤ 2 * (p.val : ℝ) * Band.mass S := by
    calc
      _ = ∑ q ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ q ∈ S, 2 * (p.val : ℝ) * (1 / (q : ℝ)) := by
        refine sum_le_sum fun q hq => ?_
        rw [← mul_div_assoc, mul_one, one_le_div (Nat.cast_pos.mpr (hprime q hq).pos)]
        exact_mod_cast ((mem_primes.mp (hS hq)).1.2.le).trans
          (Nat.mul_le_mul_left 2 (mem_primes.mp (hS p.property)).1.1)
      _ = _ := by rw [← mul_sum, Band.mass]
  rw [Band.weight, ← mul_div_assoc, mul_one, div_le_iff₀ (mul_pos hp hm)]
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  exact hcount.trans ((mul_le_mul_of_nonneg_left he hD.le).trans_eq (by ring))

/-- Quantitative weighted first-scale extraction. The support of the
prime measure may be a strict subset of the full dyadic band. -/
theorem high_finite (hs : 0 < s) :
    ∃ c : ℕ, 0 < c ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P * H) → ℂ} {v : ∀ _p : S, Fin (P * H) → ℂ},
      let d := orderOffset s
      let K := shortLength d u
      let J := auxStep H K
      let R := transposeDepth c d u
      200 ^ 4 * (4 * K) ≤ H → 200 ^ 4 ≤ P → threshold (2 ^ s) R ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card : ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹ : ℝ) ^ u ≤ τ ^ (2 ^ s) * δ → Direct W s K δ τ →
      LocalRows W.toWaves S (P * H) 1 v →
      4 * D * δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      transposeGain s c d u < rows (2 ^ s) (padded (P * H) J) (primes J) (padWord B) := by
  obtain ⟨c, hc, h⟩ := high_zero hs
  refine ⟨c, hc, ?_⟩
  intro u P H W D δ τ S w B v d K J R hH hp hP hS hD hw hcap hB hδ hτ hcost hd hv hcorr
  refine h hH hp hP (padWord_supported B) (padWord_bound hB) hδ hτ hcost hd
    (dilute_localRows hD hw hcap hv) ?_
  apply (mul_le_mul_iff_right₀ hD).mp
  rw [dilute_pair hD hS (band_nonempty hp), show D * (4 * δ) = 4 * D * δ by ring]
  exact hcorr

end Chowla.Extract

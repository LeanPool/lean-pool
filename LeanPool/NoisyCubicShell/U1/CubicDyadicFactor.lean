/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicPrimeValuations
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Cubic Dyadic Factor -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

/-- Dyadic resolution of the two-scale sieve. -/
def resolution (n : ℕ) : ℤ :=
  (((2 : ℕ) ^ n : ℕ) : ℤ)

/-- Signed coordinates are reduced with Euclidean remainder, including negative exponents. -/
def siteResidue (n : ℕ) (p : Site) : Site :=
  (p.1 % resolution n, p.2.1 % resolution n, p.2.2 % resolution n)

/-- The coarse lifts left after revealing a site's residues. -/
def siteQuotient (n : ℕ) (p : Site) : Site :=
  (p.1 / resolution n, p.2.1 / resolution n, p.2.2 / resolution n)

theorem coordinate_power_split (x : RF) (hx : x ≠ 0) (n : ℕ) (a : ℤ) :
    x ^ a = x ^ (a % resolution n) * (x ^ (a / resolution n)) ^ ((2 : ℕ) ^ n) :=
  by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hx]
  congr 1
  rw [mul_comm (a / resolution n)]
  exact (Int.emod_add_mul_ediv a (resolution n)).symm

/-- The exact field label factors as the known residue direction times a nonzero scalar
in the genuine dyadic Frobenius image, at every ordinary integer coordinate. -/
theorem shell_label_dyadic_factor (n : ℕ) (p : Site) :
    siteM p = siteM (siteResidue n p) * (siteM (siteQuotient n p)) ^ ((2 : ℕ) ^ n) :=
  by
  have hx := coordinate_power_split (primeLabel .x) (primeLabel_ne_zero .x) n p.1
  have hy := coordinate_power_split (primeLabel .y) (primeLabel_ne_zero .y) n p.2.1
  have hz := coordinate_power_split (primeLabel .z) (primeLabel_ne_zero .z) n p.2.2
  simp only [siteM_primeLabels, siteResidue, siteQuotient, mul_pow]
  rw [hx, hy, hz]
  ring

theorem lift_scalar_in_frobenius (n : ℕ) (p : Site) :
    siteM (siteQuotient n p) ^ ((2 : ℕ) ^ n) ∈ frobeniusSubfield (K := RF) n :=
  RingHom.mem_fieldRange.mpr ⟨siteM (siteQuotient n p), rfl⟩

theorem lift_scalar_nonzero (n : ℕ) (p : Site) :
    siteM (siteQuotient n p) ^ ((2 : ℕ) ^ n) ≠ 0 :=
  pow_ne_zero _ (siteM_nonzero _)

/-- Conditional on the revealed residues, the next lift scalar distinguishes all the
distinct physical sites with those residues. -/
theorem lift_scalar_inj_if_residue (n : ℕ) {p q : Site}
    (hr : siteResidue n p = siteResidue n q)
    (h :
      siteM (siteQuotient n p) ^ ((2 : ℕ) ^ n) = siteM (siteQuotient n q) ^ ((2 : ℕ) ^ n)) :
    p = q :=
  by
  have hQ : siteQuotient n p = siteQuotient n q :=
    siteM_injective ((iterateFrobenius RF 2 n).injective h)
  have hR₁ := congrArg Prod.fst hr
  have hR₂ := congrArg (fun z : Site => z.2.1) hr
  have hR₃ := congrArg (fun z : Site => z.2.2) hr
  have hQ₁ := congrArg Prod.fst hQ
  have hQ₂ := congrArg (fun z : Site => z.2.1) hQ
  have hQ₃ := congrArg (fun z : Site => z.2.2) hQ
  simp only [siteResidue, siteQuotient] at *
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [← Int.emod_add_mul_ediv p.1 (resolution n), ←
      Int.emod_add_mul_ediv q.1 (resolution n), hR₁, hQ₁]
  · rw [← Int.emod_add_mul_ediv p.2.1 (resolution n), ←
      Int.emod_add_mul_ediv q.2.1 (resolution n), hR₂, hQ₂]
  · rw [← Int.emod_add_mul_ediv p.2.2 (resolution n), ←
      Int.emod_add_mul_ediv q.2.2 (resolution n), hR₃, hQ₃]

/-- The exact set of residues attained by nonzero vectors of the given dyadic scalar subspace.
-/
def realizedValuationResidues {K : Type*} [Field K] [CharP K 2]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (n : ℕ)
    (W : Submodule (frobeniusSubfield (K := K) n) K) : Finset ℕ := by
  classical
    exact
    (range (2 ^ n)).filter
      (fun a => ∃ w : W, (w : K) ≠ 0 ∧ valLog v (w : K) % resolution n = (a : ℤ))

/-- The paper's b-dimensional valuation residue count, with no distributional hypothesis. -/
theorem realizedValuationResidues_card_le {K : Type*} [Field K] [CharP K 2]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (n : ℕ)
    (W : Submodule (frobeniusSubfield (K := K) n) K)
    [Module.Finite (frobeniusSubfield (K := K) n) W] :
    (realizedValuationResidues v n W).card ≤
      Module.finrank (frobeniusSubfield (K := K) n) W :=
  by
  classical
  let A := realizedValuationResidues v n W
  have hh (a : ↥A) : ∃ w : W, (w : K) ≠ 0 ∧ valLog v (w : K) % resolution n = (a.val : ℤ) :=
    (mem_filter.mp a.property).2
  choose w hw using hh
  have hv : LinearIndependent (frobeniusSubfield (K := K) n) (W.subtype ∘ w) :=
    by
    apply dyadic_residues_linearIndependent v n _ (fun i => (hw i).1)
    intro i j h e
    have e' : (i.val : ℤ) = (j.val : ℤ) := (hw i).2.symm.trans (e.trans (hw j).2)
    exact h (Subtype.ext (by exact_mod_cast e'))
  have hl := (LinearIndependent.of_comp W.subtype hv).fintype_card_le_finrank
  simpa [A] using hl

end
end U1.Chi

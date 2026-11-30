/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.EdgeSamples

/-!
# Partition of unity for tensor Lagrange indicators

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.3, lines 217–250;
coord/PROOF_ROUTE.md, Section 2, item 3.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.EdgeSampling

open Set

/-- On a finite grid partitioned by the sets E, the sum of their ordinary tensor
Lagrange indicators is one everywhere. Expand both finite sums, sum the indicator
coefficients at each node, and apply the Lagrange partition of unity twice. -/
theorem indicator_partition {n : ℕ} {ι : Type*}
    (B : Finset ι) (h : Fin n → ℝ) (R : Fin n → Finset ℝ)
    (E : ι → Set (ℝ × ℝ)) (hn : 0 < n) (hh : Function.Injective h)
    (hR : ∀ i, (R i).Nonempty)
    (hpart : ∀ i, ∀ x ∈ R i,
      ∑ b ∈ B, @ite ℝ ((x, h i) ∈ E b) (Classical.propDecidable _) 1 0 = 1) :
    ∑ b ∈ B, indicatorPolynomial h R (E b) = 1 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold indicatorPolynomial
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Finset.sum_comm (s := B), ← Finset.sum_mul]
  have hinner (i : Fin n) :
      (∑ x ∈ R i, (∑ b ∈ B, MvPolynomial.C
        (if (x, h i) ∈ E b then (1 : ℝ) else 0)) *
        (Lagrange.basis (R i) id x).eval₂ MvPolynomial.C
        (MvPolynomial.X 0)) = (1 : MvPolynomial (Fin 2) ℝ) := by
    calc
      (∑ x ∈ R i, (∑ b ∈ B, MvPolynomial.C
        (if (x, h i) ∈ E b then (1 : ℝ) else 0)) *
        (Lagrange.basis (R i) id x).eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2))) =
          ∑ x ∈ R i, (Lagrange.basis (R i) id x).eval₂ MvPolynomial.C
          (MvPolynomial.X 0) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← map_sum, hpart i x hx, map_one, one_mul]
      _ = 1 := by
        rw [← Polynomial.eval₂_finsetSum, Lagrange.sum_basis Function.injective_id.injOn
          (hR i), Polynomial.eval₂_one]
  simp_rw [hinner, mul_one]
  rw [← Polynomial.eval₂_finsetSum, Lagrange.sum_basis hh.injOn Finset.univ_nonempty,
    Polynomial.eval₂_one]

end Hilbert16.EdgeSampling
